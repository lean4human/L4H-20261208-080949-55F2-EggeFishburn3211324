# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Egge’s Conjecture 10.17, equation (39), on Fishburn permutations avoiding 321 and 1324

## Original statement

    A permutation $\pi=\pi_1\cdots\pi_n$ of length $n$ lists each integer $1,\ldots,n$ once. It is Fishburn if there are no indices $1\le i<i+1<j\le n$ with $\pi_i=\pi_j+1<\pi_{i+1}$. A permutation avoids a classical pattern if none of its subsequences has the same relative order as the pattern.
    
    Let $F_n(321,1324)$ be the set of length-$n$ Fishburn permutations avoiding both classical patterns $321$ and $1324$. Egge conjectured that for every integer $n\ge 3$,
    
    $$
    \lvert F_n(321,1324)\rvert=\frac{3n^2-13n+20}{2}.
    $$

## Source or original work

    Eric S. Egge. Pattern-Avoiding Fishburn Permutations and Ascent Sequences. arXiv:2208.01484v1 (2022). DOI 10.48550/arXiv.2208.01484. §10, Conjecture 10.17, equation (39), p. 39. §1, pp. 1 and 3, defines Fishburn permutations and classical pattern avoidance.

## Definitions and assumptions

    $n$ is an integer with $n\ge 3$. The underlying set is $\{1,\ldots,n\}$. The Fishburn condition uses the adjacent positions $i,i+1$ and the consecutive values $\pi_j,\pi_j+1$. Occurrences of $321$ and $1324$ use subsequences whose positions may have gaps.
