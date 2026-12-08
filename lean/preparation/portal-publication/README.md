# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hooshmand’s Problem 3.22 on iterated differences and infinite difference length of square tails

## Original statement

    For each nonnegative integer $n_0$, set $A_{n_0}=\{n^2:n\in\mathbb{Z},\ n\ge n_0\}$. For $S\subseteq\mathbb{Z}$ define
    $$
    \operatorname{Dif}^0(S)=S,\qquad
    \operatorname{Dif}^{k+1}(S)=\{a-b:a,b\in\operatorname{Dif}^k(S)\}.
    $$
    The infinite difference set is $\operatorname{Dif}^{\infty}(S)=\bigcup_{k\ge 1}\operatorname{Dif}^k(S)$. The infinite difference length is the least nonnegative $k$ for which $\operatorname{Dif}^k(S)=\operatorname{Dif}^{k+1}(S)$. If no such $k$ exists, the length is $\infty$.
    
    Determine all iterated differences and the infinite difference length of $A_{n_0}$. The zeroth iterate is $A_{n_0}$. Show that the first iterate is given by
    $$
    \operatorname{Dif}^1(A_{n_0})=
    \{0\}\cup
    \{z\in\mathbb{Z}: z\equiv 1\pmod 2,\ |z|\ge 2n_0+1\}\cup
    \{z\in\mathbb{Z}: z\equiv 0\pmod 4,\ |z|\ge 4(n_0+1)\}.
    $$
    Show that for every $k\ge 2$, $\operatorname{Dif}^k(A_{n_0})=\mathbb{Z}$, that $\operatorname{Dif}^{\infty}(A_{n_0})=\mathbb{Z}$, and that the infinite difference length is $2$.

## Source or original work

    Mohammad Hadi Hooshmand, Subindices and subfactors of infinite groups and numbers, arXiv:2604.08724v1 (9 April 2026), DOI 10.48550/arXiv.2604.08724. Section 3.1, printed and PDF p. 23, Problem 3.22, iterated differences and infinite difference length. The same numbered problem also asks for right subindices.

## Definitions and assumptions

    $n_0\in\mathbb{Z}$ and $n_0\ge 0$. The ambient group is $(\mathbb{Z},+)$.
