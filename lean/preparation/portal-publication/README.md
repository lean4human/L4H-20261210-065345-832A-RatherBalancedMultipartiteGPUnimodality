# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Unimodality of General Position Polynomials of Balanced Complete Multipartite Graphs (Rather)

## Original statement

    For integers $r\ge 1$ and $t\ge 2$, let $G_{r,t}=K_{r,\ldots,r}$ be the finite simple undirected complete $t$-partite graph with $r$ vertices in each part. Which pairs $(r,t)$ make the general position polynomial of $G_{r,t}$ unimodal?
    
    Prove the following proposed classification. The polynomial is unimodal if and only if
    $$
    r\le 2t+3 \quad\text{or}\quad r^t+t\binom{r}{t}\le t\binom{r}{t+1}.
    $$

## Source or original work

    Bilal Ahmad Rather, Explicit Formulas and Unimodality Phenomena for General Position Polynomials, arXiv:2603.06930v3 (24 June 2026), DOI 10.48550/arXiv.2603.06930. §4, final paragraph, printed and PDF p. 13. §8, item 2, printed and PDF p. 29.

## Definitions and assumptions

    A vertex set is in general position if no member lies on a shortest path between two other distinct members. Let $\alpha_k$ count the general position sets of size $k$ in $G_{r,t}$. Then $\psi(G_{r,t};x)=\sum_{k=0}^{d}\alpha_k x^k$ with $d=\max\{r,t\}$. Example 3.5 gives
    $$
    \alpha_0=1,\qquad \alpha_1=tr,\qquad
    \alpha_k=\binom{t}{k}r^k+t\binom{r}{k}\quad (2\le k\le d),
    $$
    where $\binom{n}{k}=0$ for $k>n$. The polynomial is unimodal if there is an integer $m$ with $0\le m\le d$ such that
    $$
    \alpha_0\le\cdots\le\alpha_m\ge\cdots\ge\alpha_d.
    $$
