# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Erdős and Graham’s divisor-prefix first-occurrence question for all sufficiently large integers

## Original statement

    For an integer $n\ge 2$, list its divisors as $1<d_1<\cdots<d_r=n$, leaving out the divisor $1$. Let $D_n$ consist of the nonempty prefix sums $\sum_{i=1}^{j}d_i$ for $1\le j\le r$. When $N$ belongs to some $D_n$, let $f(N)$ be the least such $n$. Otherwise $f(N)$ is undefined.
    
    Is $f(N)$ defined for all sufficiently large $N$, with $f(N)=o(N)$ as $N\to\infty$? Equivalently, for every $\varepsilon>0$ there is an integer $N_0\ge 2$ such that each integer $N\ge N_0$ has a witness $n\ge 2$ with $N\in D_n$ and $n\le\varepsilon N$.

## Source or original work

    Paul Erdős and Ronald L. Graham, Old and New Problems and Results in Combinatorial Number Theory, Monograph 28, 1980, printed page 93, PDF page 89.

## Definitions and assumptions

    The threshold $N_0$ may depend on $\varepsilon$.
