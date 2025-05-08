
\Huge{\sffamily

\clearpage

\begin{center}
\fbox{\fbox{{\bf Solving Recurrences}}}
\end{center}

\bigskip
\ducap{Ref:} Chapter 4 of text
% (omit Section 4.4).

\bigskip
\ducap{Assumptions:}

\begin{itemize}
\item Usual goal: To obtain an asymptotic (big-O) estimate.
\item For small values of $n$, function values are constants.
\end{itemize}

\bigskip
\ducap{Substitution method:}

\begin{itemize}
\item Uses induction to prove the solution. 
\item Common to use second form of induction.
\end{itemize}

\bigskip
\noindent
{\bf Example 1:} Prove by the substitution method that the
solution to the recurrence 
\begin{center}
$T(n) = 2\,T(\flr{n/2}) +n$ for $n \geq 4$ 
\end{center}
with $T(1) = 0$ ~and~ $T(2) = 4$ ~and~ $T(3) = 5$ is 
\begin{center}
$T(n) = O(n \log{n})$.
\end{center}

\clearpage
\ducap{Basic Method''} 
Prove by induction that for some constant
$c > 0$, $T(n) \leq cn\log_2{n}$.
\begin{itemize}
\item Proof Easier {\it but Sloppier} if we only
eaxmine powers of 2.
\item The value of constant $c$ is identified after going through
      the proof.
\end{itemize}

\bigskip
\noindent
{\bf Example 2:} Prove by the substitution method that the
solution to the recurrence
\begin{center}
$T(n) = T(\flr{n/2}) + T(\cei{n/2}) +1$ for $n \geq 2$ 
\end{center}
with $T(1) = c_1$ is:~~ $T(n) = O(n)$.

\bigskip
\ducap{Notes:} 
\begin{itemize}
\item If we try to prove that $T(n) \leq cn$ for some constant $c > 0$,
the attempt will fail.  (Details in class.)

\item \dunder{Remedy:} Strengthen the inductive hypothesis.  We prove
that for some constants $c$ and $b$, $T(n) \leq cn-b$.
(Details in class.)

\item The values of constants $c$ and $b$ are identified 
      after going through the proof.
\end{itemize}

\clearpage
\ducap{A pitfall to avoid:} For the recurrence \\
\begin{center}
$T(n) = 2\,T(\flr{n/2}) +n$ for $n \geq 4$ 
\end{center}

\noindent
consider the following ``proof'' that $T(n) = O(n)$:

\bigskip

Verify basis as usual; assume that $T(k) \leq ck$ for $3 \leq k < n$.
Now, consider $k = n$. 

\begin{center}
\begin{tabular}{lcll}
$T(n)$ & = & $2(c \flr{n/2}) + n$ & (by ind. hyp.)\\
       & = & $cn + n$ & \\
       & = & $O(n)$ & (defn. of big-O)\\
\end{tabular}
\end{center}

\bigskip\bigskip

\begin{itemize}
\item The above ``proof'' is INCORRECT. What is assumed as the hypothesis
for $k < n$, must be proven for $k = n$ as well.

\item That is, we must prove that $T(n) \leq cn$ for $k = n$. 
      We can't use big-O at that point. 
\end{itemize}
We mentioned these points twice before and therefore do not
need to repeat them in detail.

\medskip
i.e. see slides 1.12--1.14 and 3.14--3.16

\clearpage
\ducap{Changing variables:} May help in converting an unfamiliar
recurrence into a familiar one.

\bigskip
\noindent
{\bf Example 3:} Solve the recurrence 
\begin{center}
$T(n)$ = $2\,T(\sqrt{n}) + \log_2{n}$
\end{center}

\bigskip\bigskip
\noindent
Let $m = \log_2{n}$; that is, $n = 2^m$.
The recurrence becomes
\begin{center}
$T(2^m)$ = $2\,T(2^{m/2}) + m$.
\end{center}

\bigskip
Let $S(m) = T(2^m)$. 
Now, the recurrence becomes familiar: 
\begin{center}
$S(m)$ = $2\,S(m/2) + m$.
\end{center}

\ducap{Solution:} $S(m) = O(m \log{m})$.

\ducap{Solution in terms of $T(n)$:} 

\bigskip
\begin{center}
$T(n) = O(\log{n} \log{(\log{n})})$.
\end{center}
\clearpage
\ducap{Master Theorem:} (MT)

\medskip
\noindent
Let $a \geq 1$ and $b > 1$ be constants,
let $f(n)$ be a function and let $T(n)$ be defined by
\begin{center}
$T(n) = a\,T(n/b) + f(n)$
\end{center}
where $n/b$ may be either 
$\flr{n/b}$ or $\cei{n/b}$. 

\bigskip 

\noindent
\ducap{Part 1:} If $f(n) = O(n^{\log_b{a}-\epsilon})$ for
some $\epsilon > 0$, then $T(n) = \Theta(n^{\log_b{a}})$. 

\medskip
\ducap{Part 2:} If $f(n) = \Theta(n^{\log_b{a}})$ 
 then $T(n)$ = \\
 $\Theta(n^{\log_b{a}}\,\log{n})$. 

\medskip
\ducap{Part 3:} If $f(n) = \Omega(n^{\log_b{a}+\epsilon})$ for
some $\epsilon > 0$ and $a\,f(n/b) \leq c\,f(n)$ for
some $c < 1$ and for sufficiently large $n$,
then $T(n) = \Theta(f(n))$. 

\bigskip\bigskip

\ducap{Notes:}

\begin{itemize}
\item In all parts, $f(n)$ is compared with $n^{\log_b{a}}$.
      The ``larger'' function determines the solution.

\item In Part~1, $f(n)$ must be \emph{polynomially}
      smaller than $n^{\log_b{a}}$.

\clearpage
\item In Part~3: 
      \begin{itemize}
        \item $f(n)$ must be \emph{polynomially}
              larger than $n^{\log_b{a}}$.
        \item $f(n)$ must satisfy the \emph{regularity}
              condition $a\,f(n/b) \leq c\,f(n)$ as stated
              in MT.
      \end{itemize}
\item MT does \emph{not} cover all possible cases.
\end{itemize}

\ducap{Example 1:} $T(n) = 4T(n/2) + n$.

\medskip
Here $a = 4$, $b = 2$. So, $\log_b{a} = 2$.

\medskip
$f(n) = n = O(n^{2-\epsilon})$ with $\epsilon = 1$.

\medskip
So, Part~1 of MT applies and $T(n) = \Theta(n^2)$.

\ducap{Example 2:} $T(n) = 3T(n/2) + n$.

\medskip
Here $a = 3$, $b = 2$. So, $\log_b{a} = \log_2{3}$.

\medskip
$f(n) = n = O(n^{\log_2{3}-\epsilon})$ with \\
$\epsilon = \log_2{3} - 1 \approx 0.59$.

\medskip
So, Part~1 of MT applies and $T(n) = \Theta(n^{\log_2{3}})$.


\ducap{Example 3:} $T(n) = 2T(n/2) + n$.

\medskip
Here $a = 2$, $b = 2$. So, $\log_b{a} = 1$.

\medskip
$f(n) = n = \Theta(n)$.

\medskip
So, Part~2 of MT applies and $T(n) = \Theta(n\,\log{n})$.


\clearpage
\ducap{Example 4:} $T(n) = T(2n/3) + 1$.

\medskip
Here $a = 1$, $b = 3/2$. So, $\log_b{a} = 0$.

\medskip
$f(n) = 1 = \Theta(1)$.

\medskip
So, Part~2 of MT applies and $T(n) = \Theta(\log{n})$.


\ducap{Example 5:} $T(n) = 2\,T(n/2) + n^2$.

\medskip
Here $a = 2$, $b = 2$. So, $\log_b{a} = 1$.

\medskip
$f(n) = n^2 = \Omega(n^{1+\epsilon})$ with $\epsilon = 1$.

\medskip
So, Part~3 of MT can be used if regularity condition holds.

\medskip
$a\,f(n/b) = 2f(n/2) = 2(n/2)^2 = \frac{1}{2} n^2$.
So, regularity condition holds with $c = 1/2$.

\medskip
So, Part~3 of MT applies and $T(n) = \Theta(n^2)$.


\ducap{Example 6:} $T(n) = 3\,T(n/4) + n\,\log_2{n}$.

\medskip
Here $a = 3$, $b = 4$. So, $\log_b{a} = \log_4{3} < 1$.

\medskip
$f(n) = n\log_2{n} = \Omega(n^{\log_4{3}+\epsilon})$ \\
with $\epsilon = 1-\log_4{3}$.

\medskip
So, Part~3 of MT can be used if regularity condition holds.

\clearpage
$a\,f(n/b) = 3f(n/4) = 3(n/4)\log_2{(n/4)} < \frac{3}{4} n\log_2{n}$.
So, regularity condition holds \\
with $c = 3/4$.

\medskip
So, Part~3 of MT applies and $T(n) = \Theta(n\,\log{n})$.

\ducap{A case where MT does not apply:}

\medskip

\ducap{Example 7:} $T(n) = 2\,T(n/2) + n\,\log_2{n}$.

\medskip
Here $a = 2$, $b = 2$. So, $\log_b{a} = 1$.

\medskip
$f(n) = n\log_2{n}$.

\medskip
Thus, $f(n) \neq O(n^{\log_b{a}-\epsilon})$ for any $\epsilon > 0$.
So, Part~1 of MT does not apply.

\bigskip
Similarly, Part~2 also does not apply.

\bigskip
Also, $f(n) \neq \Omega(n^{1+\epsilon})$ for
any $\epsilon > 0$ (since $\log_2{n} = o(n^\epsilon)$
for every $\epsilon > 0$).
So, Part~3 also does not apply.

\bigskip\bigskip

\ducap{Optional Exercise that May be Too Hard for You:} 

\medskip

Use the iteration or the 
substitution method
to show that for the recurrence of Example~7, the
solution is $T(n) = O(n\,\log^{2}{n})$.

\clearpage

\ducap{Homework 2}

Page 75 of Texbook. First four problems, i.e.

\begin{itemize}
\item Problem 4-3-1
\item Problem 4-3-2
\item Problem 4-3-3
\item Problem 4-3-4
\end{itemize}

}



