import pickle, json
rows = pickle.load(open('/home/sprite/w6/work/counts_43.pkl','rb'))
out = pickle.load(open('/home/sprite/w6/work/gcomb_43.pkl','rb'))
for cls in (1,-1):
    coef, g = out[cls]
    print(cls)
    for j,(G,mu,v,S) in enumerate(rows):
        if coef[j]: print("   ", G, mu, v, str(coef[j]))
