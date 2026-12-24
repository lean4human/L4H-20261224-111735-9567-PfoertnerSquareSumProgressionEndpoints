# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Least endpoints for the first thirty three lengths of progressions of sums of two squares

## Original statement

    For a positive integer $n$ consider the arithmetic progressions
    $$a,\ a+d,\ \ldots,\ a+(n-1)d$$
    with integers $a\ge 0$ and $d\ge 1$. Each term must have a representation $x^2+y^2$ with nonnegative integers $x,y$. The pair may vary from term to term. Write $E(n)$ for the smallest possible last term.
    
    The values of $E(1)$ through $E(33)$, read across successive rows, are
    
    $0,1,2,13,17,61$
    
    $73,85,97,109,121,961$
    
    $2225,2309,2393,2477,2561,2645$
    
    $2729,2813,2897,71633,479581,664445$
    
    $685697,1141625,1184129,4281133,4344889,4408645$
    
    $25371361,26143825,33344305$
    
    At length $12$ a progression attaining the minimum starts at $37$ with common difference $84$. Its terms are
    
    $37,121,205,289,373,457,541,625,709,793,877,961$.
    
    No progression of this length has a smaller last term under the same conditions. Continuing with the same difference would give $961+84=1045$, which cannot be written as a sum of two squares of nonnegative integers.

## Source or original work

    Hugo Pfoertner reported the table and the example in OEIS A398603. The companion A398604 gives the steps. The Open Math Agents comparison includes lower bounds for lengths thirteen through thirty, due in part to thread3d. Beyond thirty its comparison allows some smaller endpoints and does not certify the whole table.

## Definitions and assumptions

    Zero is allowed as a coordinate and as the first term. A singleton has last term $a$ for every positive step.
