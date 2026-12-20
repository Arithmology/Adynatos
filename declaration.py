"""Nietslov v1 scalar declarations. Only emit Lean from a closed grammar."""
import json
import re

IDENT = re.compile(r'[A-Za-z][A-Za-z0-9_]{0,23}')
TOKEN = re.compile(r'[A-Za-z][A-Za-z0-9_]*|[0-9]+|!=|<=|>=|[-+*^(),=<>]|\S')
PRECEDENCE = {'or':1, 'and':2, '=':4, '!=':4, '<':4, '>':4, '<=':4, '>=':4,
              '+':5, '-':5, '*':6, '^':8}
LEAN = {'and':'∧', 'or':'∨', '!=':'≠', '>=':'≥', '<=':'≤'}
PREDICATES = {'even':'Even', 'odd':'Odd', 'prime':'Nat.Prime', 'divides':'Dvd.dvd'}
LIMIT = 2 * 1024 * 1024


def check(ok, message):
    if not ok:
        raise ValueError(message)


def unique(pairs):
    result = {}
    for key, value in pairs:
        check(type(key) is str and key not in result, 'duplicate or non-string key')
        result[key] = value
    return result


def read(path, *, artifact=False):
    if not artifact:
        check(path.stat().st_size <= LIMIT, 'input exceeds 2 MiB')
    text = path.read_text(encoding='utf-8')
    if path.suffix.lower() not in ('.yaml', '.yml'):
        return json.loads(text, object_pairs_hook=unique)
    try:
        import yaml
    except ImportError as exc:
        raise ValueError('YAML requires PyYAML with site packages enabled') from exc

    class Loader(yaml.SafeLoader):
        # Resolve JSON scalars only. Do not reinterpret names like "on" or "no".
        yaml_implicit_resolvers = {}

        def compose_node(self, parent, index):
            event = self.peek_event()
            check(not event.anchor and not event.tag, 'anchors and tags are unsupported')
            return super().compose_node(parent, index)

        def construct_mapping(self, node, deep=False):
            return unique(self.construct_pairs(node, deep=True))

    Loader.add_implicit_resolver('tag:yaml.org,2002:int', re.compile(r'^-?(0|[1-9][0-9]*)$'), None)
    Loader.add_implicit_resolver('tag:yaml.org,2002:bool', re.compile(r'^(true|false)$'), None)
    try:
        return yaml.load(text, Loader=Loader)
    except yaml.YAMLError as exc:
        raise ValueError('invalid YAML document') from exc


def numeral(value, domain):
    check(type(value) is int and abs(value) < 2**63, 'expected an integer constant')
    check(domain == 'ℤ' or value >= 0, 'negative natural number')
    return f'({value} : {domain})'


class Formula:
    def __init__(self, source, symbols, domain):
        check(type(source) is str, 'expected a formula string')
        self.tokens = TOKEN.findall(source)
        check(0 < len(self.tokens) <= 256, 'expected 1 to 256 tokens')
        self.tokens.reverse()
        self.symbols = symbols
        self.domain = domain

    def take(self, expected=None):
        check(self.tokens, 'incomplete formula')
        token = self.tokens.pop()
        check(expected is None or token == expected, f'expected {expected}, found {token}')
        return token

    def expression(self, minimum=1):
        token = self.take()
        prop = False
        if token == '(':
            left, prop = self.expression()
            self.take(')')
        elif token in ('-', 'not'):
            prop = token == 'not'
            check(prop or self.domain == 'ℤ', 'negation needs integer arithmetic')
            arg, kind = self.expression(3 if prop else 7)
            check(kind == prop, 'wrong operand type')
            left = f'(¬ {arg})' if prop else f'(-{arg})'
        elif token in PREDICATES:
            check(token != 'prime' or self.domain == 'ℕ', 'prime requires natural numbers')
            self.take('(')
            args = []
            for i in range(2 if token == 'divides' else 1):
                if i:
                    self.take(',')
                arg, kind = self.expression()
                check(not kind, 'expected an arithmetic argument')
                args.append(arg)
            self.take(')')
            left, prop = f"({PREDICATES[token]} {' '.join(args)})", True
        elif token.isascii() and token.isdigit():
            left = numeral(int(token), self.domain)
        else:
            check(token in self.symbols, f'unknown symbol {token}')
            left = self.symbols[token]
            if type(left) is int:
                left = numeral(left, self.domain)
        while self.tokens and (prec := PRECEDENCE.get(self.tokens[-1], 0)) >= minimum:
            op = self.take()
            check(prop == (prec <= 2), f'wrong left operand for {op}')
            if op == '^':
                n = self.take()
                if type(self.symbols.get(n)) is int:
                    n = str(self.symbols[n])
                check(n.isascii() and n.isdigit() and int(n) <= 32, 'expected exponent 0..32')
                check(not self.tokens or self.tokens[-1] != '^', 'parenthesize chained powers')
                right = str(int(n))
            else:
                check(op != '-' or self.domain == 'ℤ', 'subtraction needs integer arithmetic')
                right, kind = self.expression(prec if prec <= 2 else prec + 1)
                check(kind == prop, f'wrong right operand for {op}')
            check(len(left) + len(right) < 65536, 'expression expansion too large')
            left, prop = f'({left} {LEAN.get(op, op)} {right})', prec <= 4
        return left, prop

    def parse(self, proposition=True):
        result, kind = self.expression()
        check(not self.tokens and kind == proposition, 'unexpected formula or trailing input')
        return result


def finite_domain(value, given):
    if type(value) is list:
        check(0 < len(value) <= 256, 'expected 1 to 256 finite choices')
        return [numeral(i, 'ℤ') for i in value]
    check(type(value) is str and value.count('..') == 1, 'unsupported domain')
    bounds = []
    for endpoint in value.split('..'):
        n = int(endpoint) if re.fullmatch('-?[0-9]+', endpoint) else given.get(endpoint)
        numeral(n, 'ℤ')
        bounds.append(n)
    check(bounds[0] <= bounds[1], 'empty range')
    return tuple(bounds)


def compile_manifest(doc):
    check(type(doc) is dict and doc.keys() <= {
        'version','given','unknowns','definitions','constraints','goal'}, 'unknown manifest field')
    check(type(doc.get('version')) is int and doc['version'] == 1, 'expected version 1')
    given, unknowns, defs = (doc.get(k, {}) for k in ('given','unknowns','definitions'))
    symbols, coords, hypotheses = {}, [], []
    names = set()
    for group in (given, unknowns, defs):
        check(type(group) is dict, 'expected a name mapping')
        for name in group:
            check(type(name) is str and IDENT.fullmatch(name) and name not in names
                  and name not in PREDICATES and name not in ('not','and','or'), 'invalid or repeated name')
            names.add(name)
    check(len(names) <= 256, 'too many names')
    domains = {'natural':'ℕ', 'integer':'ℤ', 'positive_integer':'ℤ'}
    check(not domains.keys() & names, 'reserved domain name')
    domain = 'ℕ' if 'natural' in unknowns.values() else 'ℤ'
    sets = {}
    for name, value in given.items():
        if type(value) is int:
            numeral(value, domain)
            symbols[name] = value
        else:
            sets[name] = finite_domain(value, given)
    for name, value in sorted(unknowns.items()):
        symbol = f'v{len(coords)}'
        symbols[name] = symbol
        coords.append(dict(object=name, indices=[], symbol=symbol))
        if type(value) is str and value in domains:
            check(domains[value] == domain, 'mixed natural and integer arithmetic')
            if value == 'positive_integer':
                hypotheses.append(f'(0 < {symbol})')
        else:
            check(domain == 'ℤ', 'finite choices require integer arithmetic')
            choices = sets[value] if type(value) is str and value in sets else finite_domain(value, given)
            if type(choices) is tuple:
                lo, hi = choices
                hypotheses.extend([f'({lo} ≤ {symbol})', f'({symbol} ≤ {hi})'])
            else:
                hypotheses.append('(' + ' ∨ '.join(f'{symbol} = {n}' for n in choices) + ')')
    for name, definition in defs.items():
        check(type(definition) is dict and definition.keys() == {'value'}, 'expected a scalar definition')
        symbols[name] = Formula(definition['value'], symbols, domain).parse(False)
    constraints = doc.get('constraints', [])
    check(type(constraints) is list and len(constraints) <= 256, 'invalid constraints')
    for item in constraints:
        hypotheses.append(Formula(item, symbols, domain).parse())
    goal = doc.get('goal')
    check(type(goal) is dict and len(goal) == 1, 'expected one goal')
    if 'prove' in goal:
        hypotheses.append('(¬ ' + Formula(goal['prove'], symbols, domain).parse() + ')')
    else:
        check(goal.get('impossible') is True and constraints, 'expected prove or impossible: true with constraints')
    binders = ' '.join(c['symbol'] for c in coords)
    prefix = f'∀ {binders} : {domain}, ' if coords else ''
    compiled = prefix + ' → '.join([*hypotheses, 'False'])
    check(len(compiled.encode()) <= LIMIT, 'compiled statement exceeds 2 MiB')
    return dict(manifest=doc, coordinates=coords, compiled=compiled)
