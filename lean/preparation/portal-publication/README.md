# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hardin’s OEIS A229581 recurrence for width-3 one-defect colorings

## Original statement

    For each positive integer $n$, consider arrays of $n$ rows and $3$ columns with colors in $\{0,1,2\}$. With zero-based indices, the bonds join $(i,j)$ to $(i,j+1)$ when $0\le i<n$ and $0\le j<2$, and join $(i,j+1)$ to $(i+1,j)$ when $0\le i<n-1$ and $0\le j<2$. A defect is a bond whose two cells have the same color.
    
    Call an array normalized if, for each cell of color $c$, every color smaller than $c$ occurs in an earlier cell when read row by row from left to right. Let $a(n)$ be the number of normalized arrays with exactly one defect.
    
    Does the following recurrence hold for every integer $n\ge 3$?
    $$a(n)=12a(n-1)-36a(n-2).$$

## Source or original work

    R. H. Hardin, The On-Line Encyclopedia of Integer Sequences, A229581 (entry dated 26 September 2013). OEIS A229581, first FORMULA line (“Empirical: a(n) = 12*a(n-1) - 36*a(n-2).”). The entry name gives the coloring rule, OFFSET is 1,1, and the first listed terms are 2 and 28.

## Definitions and assumptions

    The OEIS sequence starts at $n=1$. The recurrence is an equality of integers and starts at $n=3$, when all three indices are positive.
