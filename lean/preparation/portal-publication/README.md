# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Counting mutually abelian-bordered binary word pairs of unequal length

## Original statement

    For each pair of distinct lengths $m,n$, determine the number $M(m,n)$ of mutually abelian-bordered ordered pairs of binary words of those lengths.
    
    The Lean formulation asks for a proof of a coefficient formula for $M(m,n)$. Set $h=\min(m,n)$, $R=\{r\in\mathbb{N}_0:0<r<h\}$, and $d=2h+1$. For nonempty subsets $S,T\subseteq R$, and positions $0\le i<m$, $0\le j<n$, define
    
    $$
    \begin{aligned}
     a_i(S,T) &= \sum_{\substack{r\in S\\m-r\le i}} d^r + \sum_{\substack{r\in T\\i<r}} d^{h+r}, \\
     b_j(S,T) &= \sum_{\substack{r\in S\\j<r}} d^r + \sum_{\substack{r\in T\\n-r\le j}} d^{h+r}, \\
     e(S,T) &= \sum_{r\in S} r d^r + \sum_{r\in T} r d^{h+r}.
    \end{aligned}
    $$
    
    Prove the following equality.
    
    $$
     M(m,n)=
     \sum_{\substack{\varnothing\ne S\subseteq R\\\varnothing\ne T\subseteq R}}
     (-1)^{|S|+|T|}
     [X^{e(S,T)}]\!
     \left(\prod_{i=0}^{m-1}(1+X^{a_i(S,T)})\prod_{j=0}^{n-1}(1+X^{b_j(S,T)})\right).
    $$
    
    Here $[X^k]P$ denotes the coefficient of $X^k$ in the integer polynomial $P$. Empty sums have value zero and empty products have value one.

## Source or original work

    Anuran Maity and K. V. Krishna. Mutually Abelian-Bordered Binary Words. Preprint, 2025. Section Four, Conclusion, Question Two, page twenty-nine.

## Definitions and assumptions

    Let $m,n\in\mathbb{N}_0$ with $m\ne n$. Use the alphabet $\{0,1\}$ and count ordered pairs $(u,v)$ with $|u|=m$ and $|v|=n$.
    
    Two words $x,y$ are abelian equivalent if $|x|_c=|y|_c$ for each $c\in\{0,1\}$, where $|x|_c$ is the number of occurrences of $c$ in $x$. Write $\operatorname{pref}_r(w)$ and $\operatorname{suff}_r(w)$ for the prefix and suffix of length $r$. An internal abelian border is given by a length $r$ with $0<r<\min(m,n)$ at which $\operatorname{suff}_r(u)$ and $\operatorname{pref}_r(v)$ are abelian equivalent. An external abelian border is given by a length $q$ with $0<q<\min(m,n)$ at which $\operatorname{pref}_q(u)$ and $\operatorname{suff}_q(v)$ are abelian equivalent. The pair is mutually abelian-bordered if both lengths exist. They are chosen independently, and the border segments may overlap.

## Source attribution

Authors: Anuran Maity, K. V. Krishna

Location: Section Four, Conclusion, Question Two, page twenty-nine. Abelian equivalence is defined on page one and mutual abelian borders in Definition One dot One on page two.

Anuran Maity and K. V. Krishna posed the unequal-length counting question in the conclusion of their preprint. The coefficient formula is supplied for this Lean formulation.

Previous manuscript commit: `9086605e5773c3f63a4b653d8912eba59af489ab`

## 中文题面

对任意两个不同的词长 $m,n$，求相应的有序二元词对中互为阿贝尔有边界的词对个数 $M(m,n)$。

本次 Lean 形式化要求证明一个求 $M(m,n)$ 的系数公式。设 $h=\min(m,n)$、$R=\{r\in\mathbb{N}_0:0<r<h\}$、$d=2h+1$。对非空子集 $S,T\subseteq R$ 和位置 $0\le i<m$、$0\le j<n$，定义如下各量。

$$
\begin{aligned}
 a_i(S,T) &= \sum_{\substack{r\in S\\m-r\le i}} d^r + \sum_{\substack{r\in T\\i<r}} d^{h+r}, \\
 b_j(S,T) &= \sum_{\substack{r\in S\\j<r}} d^r + \sum_{\substack{r\in T\\n-r\le j}} d^{h+r}, \\
 e(S,T) &= \sum_{r\in S} r d^r + \sum_{r\in T} r d^{h+r}.
\end{aligned}
$$

证明下式。

$$
 M(m,n)=
 \sum_{\substack{\varnothing\ne S\subseteq R\\\varnothing\ne T\subseteq R}}
 (-1)^{|S|+|T|}
 [X^{e(S,T)}]\!
 \left(\prod_{i=0}^{m-1}(1+X^{a_i(S,T)})\prod_{j=0}^{n-1}(1+X^{b_j(S,T)})\right).
$$

其中 $[X^k]P$ 表示整系数多项式 $P$ 的 $X^k$ 项的系数。空和为零，空积为一。
