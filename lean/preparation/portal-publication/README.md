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

## Source attribution

Authors: Paul Erdős, Ronald L. Graham

Location: Section 9, printed page 93, PDF page 89, paragraph starting “For a given n”, the question about the growth of the least index for all sufficiently large integers.

Terence Tao gave the original counting obstruction in 2025. Vjekoslav Kovač drew the density consequence and gave a strengthened written proof in 2026.

Previous manuscript commit: `1dc5e9d9874fb805c26088c11b86f4d43cde5a90`

## 中文题名

埃尔德什与格雷厄姆的约数前缀和首次出现问题（所有充分大的整数）

## 中文题面

对每个整数 $n\ge 2$，将其大于 $1$ 的约数递增排列为 $1<d_1<\cdots<d_r=n$。令 $D_n$ 为所有非空约数前缀的和，即 $1\le j\le r$ 时的 $\sum_{i=1}^{j}d_i$。若 $N$ 属于某个 $D_n$，令 $f(N)$ 为最小的此类 $n$。若没有这样的 $n$，则 $f(N)$ 无定义。

对所有充分大的 $N$，$f(N)$ 是否都有定义且在 $N\to\infty$ 时满足 $f(N)=o(N)$？等价地，对每个 $\varepsilon>0$，存在整数 $N_0\ge 2$，使得每个满足 $N\ge N_0$ 的整数 $N$ 都有某个见证 $n\ge 2$，满足 $N\in D_n$ 且 $n\le\varepsilon N$。

## 中文假设

阈值 $N_0$ 可以依赖于 $\varepsilon$。

## 中文来源说明

保罗·埃尔德什与罗纳德·格雷厄姆，《组合数论中的新老问题和结果》，专著第 28 卷，1980 年，印刷第 93 页（PDF 第 89 页）。

## Mathematical value

Determines whether every sufficiently large integer has a divisor-prefix representation whose defining modulus is sublinear in that integer.

## 中文价值说明

判定每个充分大的整数是否都有约数前缀和表示，且所需的最小整数相对于该整数是次线性的。
