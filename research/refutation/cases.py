"""Source constraints and nearby controls. No case supplies a proof tree."""


def schur(n):
    return [('mono',[a,b,a+b]) for a in range(1,n+1) for b in range(a,n-a+1)]


def cycle(n):
    return [(i,(i+1)%n) for i in range(n)]


def groetzsch():
    edges = cycle(5)
    return [('mono',[a,b]) for a,b in edges+[(i,j+5) for a,b in edges
             for i,j in [(a,b),(b,a)]]+[(i+5,10) for i in range(5)]]


def parity(charged):
    edges = cycle(5)+[(i,i+5) for i in range(5)]+[(i+5,(i+2)%5+5) for i in range(5)]
    return [('odd' if i==0 and charged else 'even',
            [j for j,e in enumerate(edges) if i in e]) for i in range(10)]


def domino(n,holes):
    cells = [i for i in range(n*n) if i not in holes]
    edges = [(i,j) for i in cells for j in cells if j-i==n or (j-i==1 and i//n==j//n)]
    return [('one',[j for j,e in enumerate(edges) if i in e]) for i in cells]


def finite():
    _,frames24 = frames()
    return dict(geometry=(2,[('one',row) for row in frames24]),
                basis=(2,[('one',row) for row in frames24[:3]]),
                schur14=(3,schur(14)),schur13=(3,schur(13)),
                groetzsch3=(3,groetzsch()),groetzsch4=(4,groetzsch()),
                petersen=(2,parity(True)),evenCharge=(2,parity(False)),
                board=(2,domino(5,[7])),center=(2,domino(5,[12])))


def frames():
    from itertools import combinations,product
    vectors = [v for v in product((-1,0,1),repeat=4)
               if sum(x*x for x in v) in (1,2,4) and next(x for x in v if x)==1]
    def orthogonal(i,j):
        return sum(x*y for x,y in zip(vectors[i],vectors[j]))==0
    rows = [list(row) for row in combinations(range(len(vectors)),4)
            if all(orthogonal(i,j) for i,j in combinations(row,2))]
    return vectors,rows
