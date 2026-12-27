def block_step(n):
    a = []
    for _ in range(3):
        y = 3*n + 1
        v = (y & -y).bit_length() - 1
        a.append(v)
        n = y >> v
    return tuple(a), n

allowed = {(1,1,2), (1,2,1), (2,1,1)}

def residues(m):
    R, q = [1], 2
    for k in range(1, m+1):
        new = []
        for r in R:
            for t in range(16):
                n = r + t*q
                x = n
                for _ in range(k):
                    a, x = block_step(x)
                    if a not in allowed:
                        break
                else:
                    new.append(n)
        q *= 16
        R = sorted(new)
        assert len(R) == 3**k
    return R, q

def survivors(X, m):
    R, q = residues(m)
    return sorted(n for r in R if r <= X
                  for n in range(r, X+1, q))
