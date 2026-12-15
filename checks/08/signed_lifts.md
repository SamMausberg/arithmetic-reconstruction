# The signed actions in the two quadratic examples


Run `python3 signed_lifts.py` from this folder to reproduce signed_lifts.txt. The inputs are the action on conjugate square roots of the following S-units at S={2}. Both fields have class number one by Minkowski and one dyadic prime. The unit theorem gives dimensions two and three.

- For K=Q(i) take i and 1+i. The odd dyadic valuation of 1+i and the nonsquareness of i show independence. Write b²=i and c²=1+i. Conjugate roots can be taken as 1/b and c/b. Complex conjugation permutes the two roots in each pair. The independent flips of b,c supply the other generators over K.
- For K=Q(√2) take −1, √2 and 1+√2. Their classes are independent, since every nontrivial product involving either of the last two has norm −2, −1 or 2, and −1 is not a square. Write b²=−1, c²=√2 and d²=1+√2. Take conjugate roots b, bc and b/d. A lift of the swap fixing b and taking c to bc and d to b/d squares to the flip of c. Independent flips of b,c,d supply the generators over K.

For each of the five subgroups projecting onto the two-letter quotient, the code compares the character solutions of the linear test to direct subgroup containment up to sign conjugation. There are two cyclic-quartic character classes in the real example and none in the imaginary example. These finite examples do not test all number fields, the asymptotic estimates or the removal of arbitrary ramification.
