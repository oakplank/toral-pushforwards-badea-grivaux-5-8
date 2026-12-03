# Three exact checks

All three scripts use Python's standard library. The proofs of the limiting statements are mathematical. The finite checks below can be repeated on any Python 3.10+ installation.

## Two laws on the same line

Section 6 of the paper uses $A(x,y,z,w)=(x+2y,y+3z,z,2w)$ and $B(x,y,z,w)=(2x,x+2y,y+2z,z+2w)$. Their determinants are 2 and 16. The neutral kernel has six components and $B$ moves its identity component. Uniform length on the first coordinate circle converges to Haar under the powers of $B$. Each nonzero Fourier character survives at most three times because its restriction is controlled by a nonzero polynomial of degree at most three.

The script verifies the matrix formula through time 32, including a character surviving exactly three times. For the contrasting probability built from alternating zero binary digits, it checks all 256 eight-digit base-four prefixes and bounds their infinite tails. The first marginal of every image lies in $[0,2/3]$. The script also checks the finite visit estimate on grids of orders 180 and 240. The maximum frequency outside the neutral kernel is $1/45$ and $1/60$, respectively. A final control checks removal of the full factor 6 from a matrix determinant when the matrix is singular modulo both 2 and 3. [Python source](line_measures.py) · [Paper, Section 6](../paper.pdf#page=6)

## A subsequence with an explicit limit

Take $A(x,y,z)=(-x+y,-y+z,2z)$ and $B(x,y,z)=(y,z,2x)$. Then $Ae_1=-e_1$ and $B^3=2I$. Set $m_j=6\cdot4^{j-1}$, $q_j=2^{m_j}-1$. Let $\sigma$ be the law of $e_1\sum_j\xi_j/q_j$ for independent fair signs $\xi_j$. Every tail after term $j$ has magnitude at most $2^{2-4m_j}<1/q_j$. Thus distinct sign strings give distinct points, even after reduction modulo one, and $\sigma$ is atomless. Its sign symmetry gives $A_*\sigma=\sigma$.

The points $p=(0,1/2,0)$ and $p'=(1/2,1/2,0)$ form an $A$-cycle. Let $\eta=\sigma*(\delta_p+\delta_{p'})/2$ and $\mu=(\sigma+2\eta)/3$. At time $3m_j$, the matrix $B^{3m_j}$ kills both two-torsion translations and fixes each signed prefix modulo one because $q_i\mid q_j$ for $i\le j$. Coupling with the same sign string bounds the distance to the original line law by $q_j2^{2-4m_j}<2^{2-3m_j}$. Therefore $(B^{3m_j})_*\mu$ converges to $\sigma$. This limit lives on a line, and the two-component translate has positive mass off that line. The script checks the first three signed-prefix returns and enumerates full finite orbits on grids of orders 30 and 36. [Python source](jordan_subsequence.py)

## A Jordan block at a nonperiodic unit eigenvalue

Use the companion matrix $S$ of $x^4-x^3-x^2-x+1$ and $C=\left(\begin{smallmatrix}S&I\\0&S\end{smallmatrix}\right)$. The repeated block has unit-modulus eigenvalues that are not roots of unity. For the input $(1,2,3,4,6,7,8,9)/11$, the first period in the tested range meeting the modular and angular conditions is 64,001. Ordinary coordinate rounding leaves a central coordinate error above $10^{-3}$. Rounding in the basis $(C^3-I)^{40}$ gives both tested central coordinates error below $10^{-6}$. The central multiplier here is below $3/5$. Proposition 4 chooses $1/2$ for convenience. Both values give exponential contraction even with the Jordan block. The code compares squared magnitudes in the real quadratic field exactly. [Python source](salem_rounding.py)
