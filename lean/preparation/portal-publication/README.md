# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The signed difference and an even-length recurrence for Thue–Morse reduced abelian complexity

## Original statement

    Determine the sign of the integer difference $\Delta(n)=\rho(4n+2)-\rho(4n)$ when it is nonzero, and give a recurrence for $\rho(4n)$ that uses a smaller length for every positive integer $n$.
    
    Prove the following explicit solution. Set $A(0)=(0,0,0,1)$. Compute $A(n)=(a(n),b(n),c(n),d(n))$ by starting with this state and reading the binary digits of $n$ from most significant to least significant, using the transitions
    $$
    (a,b,c,d)\xrightarrow{\,0\,}(b,a,1-d,1-a),
    \qquad
    (a,b,c,d)\xrightarrow{\,1\,}(1-d,1-a,d,c).
    $$
    
    For every integer $n>0$, prove that
    $$
    \Delta(n)=b(n)-a(n)\quad\text{in }\mathbb Z,
    \qquad
    \rho(4n)=\rho(n+1)+1+a(n).
    $$
    Thus a nonzero difference is positive for $(a(n),b(n))=(0,1)$ and negative for $(a(n),b(n))=(1,0)$. Adding the difference to the recurrence gives $\rho(4n+2)=\rho(n+1)+1+b(n)$. At $n=0$ the base values are $\rho(0)=1$ and $\rho(2)=3$, so $\Delta(0)=2$.

## Source or original work

    John M. Campbell, James Currie, and Narad Rampersad. Reduced complexities for sequences over finite alphabets. arXiv:2509.16034v1, September 19, 2025. Section Three, Conclusion, page fifteen. The two questions immediately after Equation Eleven ask how to evaluate the nonzero sign and how to obtain a recursion at lengths divisible by four.

## Definitions and assumptions

    Let $t=t_1t_2\cdots$ be the binary Thue–Morse word, where $t_i$ is the parity of the number of ones in the binary expansion of $i-1$. For each $m\ge 0$, take all contiguous factors of length $m$ starting at any position. Reduce each factor by replacing every maximal run of equal letters by one copy of its letter. Two factors of the same length are equivalent if their reduced words have the same number of zeros and the same number of ones. Let $\rho(m)$ count the equivalence classes. At length zero the sole factor is the empty word, whose reduction is empty.
