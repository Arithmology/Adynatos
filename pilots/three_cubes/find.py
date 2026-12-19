"""Find two rational witnesses with relatively prime denominators."""
import math,json
targets=[114,390,627,633,732,921,975]
results={}
for limit in [350,1200,3800]:
    cubes={i**3:i for i in range(-limit,limit+1)}
    for k in targets:
        if k in results:continue
        found=[]
        for d in range(2,limit//10+1):
            if found and math.gcd(d,found[0][0])>1:continue
            val=k*d**3
            # At least one of the three coordinates is positive.
            for x in range(1,limit+1):
                rest=val-x**3
                for y in range(-limit,x+1):
                    z=cubes.get(rest-y**3)
                    if z!=None and math.gcd(x,y,z,d)==1:
                        assert (x+y+z)%3==0
                        a=-(y+z);b=-(x+z);t=(x+y+z)//3
                        assert a*b*(a+b+6*t)==9*t**3-k//3*d**3
                        found.append([d,x,y,z,t,a,b])
                        break
                else: continue
                break
            if len(found)==2:
                results[k]=found
                print(k,found,flush=True)
                break
    if len(results)==len(targets):break
json.dump(results,open('points.json','w'),indent=2)
