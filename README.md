# Least endpoints for the first thirty three lengths of progressions of sums of two squares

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

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Least endpoints of arithmetic progressions of sums of two squares

https://raw.githubusercontent.com/oeis/oeisdata/9b59c758280f870fb681f548fc4827e5ee2fc91c/seq/A398/A398603.seq

Paper 6b2b9e1c48baa47a9b8b4270 / 3 / root

SHA-256: 1b00bc392cb3e0472ba3cad7e74d7df91a78dbb2fba1e5a182309c7508b7b512

Hugo Pfoertner, OEIS A398603, revision seven, lines two through seven. The table and the twelve term example.

%S A398603 0,1,2,13,17,61,73,85,97,109,121,961,2225,2309,2393,2477,2561,2645,
%T A398603 2729,2813,2897,71633,479581,664445,685697,1141625,1184129,4281133,
%U A398603 4344889,4408645,25371361,26143825,33344305
%N A398603 a(n) is the least number which is the end of an arithmetic progression of n numbers that are the sums of two squares (A001481).
%C A398603 Conjecture: a(n) = A093365(n) for n >= 13.
%e A398603 a(12) = 961 is the end of the arithmetic progression 37, 121, 205, 289, 373, 457, 541, 625, 709, 793, 877, 961 with steps A398604(12) = 84. The continuation of the progression 961 + 84 = 1045 is not a term of A001481. No 12-term progression with smaller end exists.
