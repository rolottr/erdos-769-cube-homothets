# A prime subsequence

The finite checks sample smooth counts through <!-- const:limit -->4096<!-- /const -->. They check a weighted incidence bound, the log factorial estimate at y=2,3, progression exclusions and grid substitutions. They do not prove an asymptotic estimate. Run verify.py --fault for the tightened lower bound, or --self-test for failure and restoration.

Fix y≥2. Write M=y^<!-- const:degree -->10<!-- /const -->. If a positive multiplicatively closed set S contains [1,M], put F(x)=#(S∩[1,x]). Counting multiples weighted by the von Mangoldt function gives

    F(x) log x ≥ Σ_{y<r≤M} Λ(r) F(⌊x/r⌋).

Indeed each counted product has total weight at most the log of the product. Also W(z)=Σ_{r≤z} Λ(r)/r lies between log(z!)/z and 2 log z, by counting multiples up to z and comparing floors. The factors above y^5 show W(M)≥4 log y. Hence W(M)−W(y)≥2 log y. For x≤y^t, induction on t gives t! F(x)≥x. When x>M use ⌊x/r⌋≥x/(2r), the induction hypothesis, and log x≤t log y. Otherwise all positive integers through x qualify.

Take K=t!+1 and arbitrarily large prime p congruent to one modulo (K+1)!. A common prime q dividing all a^p−1 for 2≤a≤M has p dividing q−1 by the order of 2. But kp+1 is composite for 1≤k≤K since k+1 divides it. Thus q>Kp. Take the least y with Kp≤y^t. More than p elements of [1,Kp] would give distinct p-th roots of unity modulo q. The contradiction gives collective gcd one. For fixed t and large p, y^t≤2^t Kp≤p². Regular substitutions and bounded Bezout residues now give arbitrarily small normalized cutoffs by increasing t.
