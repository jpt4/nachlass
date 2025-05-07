%dean's slides feb5,2005

 \Huge{\sffamily




\clearpage
 \begin{center}
 \ducap{Generalizations and  Some} 
 \end{center}
 \begin{center}
 \ducap{Boundary-Case Exceptions for the}
 \end{center}


 \begin{center}
 \ducap{Incompleteness Theorem}
 \end{center}


 \bigskip

 \begin{center}
 by
 \end{center}


 \bigskip

 \begin{center}
 Dan E. Willard
 \end{center}


 \begin{center}
SUNY Computer Science Department
 \end{center}


 %\begin{center}
 %University at Albany
 %\end{center}

\bigskip
\bigskip
\bigskip
\bigskip


\bigskip
\bigskip
\bigskip
\bigskip

\bigskip
\bigskip
\bigskip
\bigskip

A 60-Minute Summary of 10 years of research in 
nine logic papers at a rate of 6 minutes per
discussed year $~(~$or $~7 ~\frac{1}{2}~$ minutes per paper).






 \clearpage
 \baselineskip = 0.9\normalbaselineskip
 \baselineskip = 1.2\normalbaselineskip

\begin{center}
\fbox{\fbox{{\bf G\"{o}del's  1931  Paper Had Two Results:$~$}}}
\end{center}

\smallskip
\begin{description}
\item
{\bf FIRST  INCOMPLETENESS THEOREM:$~$}
		No algorithm can list all True Statements of
		Arithmetic

\item
{\bf SECOND  INCOMPLETENESS THEOREM:}
		No Axiom System of Conventional Strength
		Can Prove a Theorem Formally Confirming
		Its Own  Self-Consistency.
\end{description}

\bigskip

% \baselineskip = 1.1\normalbaselineskip

\noindent
\fbox{\fbox{{\bf Goals of Our Reseach$~$}}}

\bigskip

\noindent
Develop Boundary-Case Exceptions and Generalizations for
the Second Incompleteness Theorem
% to Help Clarify its Meaning
%and Explore its Limitations.

\begin{quote}
Research has produced nine published papers including two articles
in JSL and one invited paper in APAL.
\end{quote}
These our Logic's Two Main Research Journals, and our JSL-2001
article was the longest
of 100+ papers published that year.

\clearpage

 \baselineskip = 1.2\normalbaselineskip

\begin{center}
\fbox{\fbox{{\bf Definition$~$}}}
\end{center}

\noindent
Axiom system $\alpha$ called
\fbox{\fbox{{\bf Self-Justifying$~$}}}
iff:
\begin{enumerate}
\item  System  $~\alpha~$  can prove the theorem of its
	own self-consistency, under some reasonable
	definition of ``consistency''.
\item The System    $~\alpha~$  is actually consistent.
\end{enumerate}

\bigskip
\bigskip

\noindent
\fbox{\fbox{{\bf Second Incompleteness Theorem implies$~$}}}
\begin{itemize}
\item	Sufficiently Strong Axiom Systems    $~\alpha~$  CANNOT
	Satisfy  Conditions (1) and (2) Simultaneously.
\end{itemize}


\bigskip
\bigskip

\noindent
\fbox{\fbox{Our  JSL-2001 Article}}
Documents Examples of weak systems  $~\alpha~$  that 
can satisfy Conditions (1) and (2) 
and recognize validity of all 
Peano Arithmetic's $~\Pi_1$          Theorems Simultaneously !
\begin{quote}
\fbox{\fbox{Two Tricks}} are to Use Semantic Tableaux Definition of
Consistency and to Treat Multiplication as Non-Total
Function.
\end{quote}


 \clearpage

 \baselineskip = 1.4\normalbaselineskip


 \ducap{Relationship Between Hilbert and}

%\newline

\ducap{Semantic Tableaux Deduction}
\begin{itemize}
\item Both produce the identical set of theorems from an
initially specified axiom system $~\alpha~$
\item Hilbert Proofs can be thought of as
Semantic Tableaux proofs with two additional
functionalities, corresponding to the
use of  Modus Ponens  and
 the Law of Excluded Middle or Modus Ponens as
an intermediate steps that will help shorten the
proof's total length. 
\item Hilbert proofs are SHORTER than Semantic Tableaux
Proofs, but Hilbert Deduction
\fbox{\fbox{Does Not}} Produce More Theorems.
\end{itemize}
Moreover in certain well defined cases, Semantic Tableaux
posssess Hilbert-like efficiencies.

 \clearpage

semantiv tableaux slide

\clearpage

 \ducap{Contrast Between Hilbert}
\newline
\ducap{ and Semantic Tableaux Proofs}
\begin{itemize}
\item
Hilbert proofs can be super-exponentially shorter than
Tableaux proofs in the extreme best case
(because of their added functionality).
\item
Semantic Tableaux proofs have a more natural structure
for many problems, as was noted already in the 1940's.
\item
Essentially all computerized automated
theorem provers rely upon Tableaux formalisms because
the ``$SEARCH$'' for the target proof runs sharply faster
under tableaux --- although the target itself can
be longer. 
\item
If P=NP (unlikely), Hilbert proofs are inherently
more efficient.
\end{itemize}

 \clearpage

 \baselineskip = 2.0\normalbaselineskip


\begin{center}
\fbox{\fbox{{\bf GOALS of Talk}}}
\end{center}

Describe Boundary-Case Exceptions to Second Incompleteness
Theorem and Its Generalizations from the Perspectives
of Hilbert Deduction and Tableaux Deduction



\bigskip
\bigskip
\bigskip

\fbox{\fbox{{\bf One of this Talk's Themes}}}

The nature of the generalizations and exceptions for the
 Second Incompleteness
Theorem are quite different under
Hilbert Deduction and Semantic Tableaux.


 \clearpage

 \baselineskip = 4.2\normalbaselineskip


\begin{center}
\fbox{\fbox{{\bf Part 1 of Talk}}}
\end{center}

ANALYSIS of SEMANTIC TABLEAUX


\medskip


 \clearpage

 \baselineskip = 1.2\normalbaselineskip

 {\bf Definition 1 :} $~$ Bounded Quantifier is
expression of form $~\forall x<t~$ or
$~\exists x<t~$.

\bigskip

 {\bf Definition 2 :} $~$ Let $~A(x,y,z)~$ and  $~M(x,y,z)~$ 
denote two atoms specifying that $~x+y=z~$  and  $~x*y=z.~$
Then using this AM-notation, a formula $~\Psi~$ is $~\Delta_0~$
when it is built out of the  $~A(x,y,z)~$ and  $~M(x,y,z)~$
combined in an arbitrary manner with logical connectives and
bounded quantifiers.
 
{\bf Example:}

\noindent
 $\forall x \leq 50 ~\exists y \leq x ~\exists z \leq x
 ~~~A(y,y,z)~ \wedge ~z \leq x$

\medskip

 
 {\bf Definition 3:} Suppose $~\Psi~$ is $\Delta_0$. Then
\begin{itemize}
\item $~\forall ~v~ \Psi~$ is called $~\Pi_1$
\item $~\forall ~v~\exists w~ \Psi~$ is called $~\Pi_2$
\item $~~$ ....
\item Logical negation of $\Pi_i$ sentence called $\Sigma_i$ 
\end{itemize}


\clearpage
Next 4 slides from old talk entitled

Definition of Semantic Tableaux

Notation Let A(x,y.z) and M(x,y,z)

Let A= an axiom system (which is definition of IS(A)

page 11


\clearpage
blank 12


\clearpage
blank 13


\clearpage
blank 14


\clearpage

 \baselineskip = 1.5\normalbaselineskip

\noindent
Preceding Results in  JSL 2001 \& 2002 Papers

\bigskip
\bigskip

\noindent
Tableaux-2002 and 
FOL-75 Conference Proceedings
contain new stronger  results.

 \ducap{Topic of Latter Papers} ``Level-i Hybrids'' between
Semantic Tableaux and Hilbert proof formalisms that allow
for the use
of a Modus Ponens rule for $\Pi_i$ and $\Sigma_i$ sentences.

\medskip

\ducap{Two Main Results:}
\begin{itemize}
\item All our boundary-case exceptions to the Second Incompleteness
Theorem   generalize 
when Level-1 Hybridized Deduction  employed.
\item Full force of Second Incompleteness Theorem returns
under  Level-2 Hybridized Deduction.
\end{itemize}



 \clearpage

 \baselineskip = 1.2\normalbaselineskip


\begin{center}
\fbox{\fbox{{\bf Part 2 of Talk}}}
\end{center}

\noindent
Full Hilbert Deduction where an Unlimited Modus Ponens Principle is
allowed.

\bigskip


\fbox{\fbox{ $~$Background Literature$ ~$}}
\begin{itemize}
\item Successor  operation that maps  $~x~$ onto $x+1$
\item Q denotes Robinson's axiom system that recognizes Addition and
Multiply as total functions, but does not recognize the validity of
the Principle of Induction (or contain any other axiom not known
to a 7-year old child).
\item
\fbox{{\bf Pudlak's  Incompleteness Theorem}} No consistent extension
of $~Q~$ can verify its own Hilbert consistency (1985).
\item
\fbox{{\bf Solovay's 1994  Theorem}} No 
axiom system recognizing successor as a total function and
treating Addition and Multiply as 3-way relations can
recognize its own Hilbert consistency.
\end{itemize}

\clearpage
\noindent
Main Goal of our forthcoming APAL paper:
\begin{itemize}
\item
Determine what are Hilbert
Deduction's  analogs for the Semantic Tableaux's
Boundary-Case Exceptions to the Second Incompleteness
Theorem --- when  Solovay's Theorem indicates any
axiom system recognizing Successor as Total is unable
to recognize its own Hilbert consistency.
\end{itemize}
Summary of APAL paper's Result:
\begin{itemize}
\item
Naming Convention is to Hilbert Deduction what an
axiom recognizing Addition and Multiply as
``Total Functions'' is for Semantic Tableaux.
\item
``Additive'' naming convention had 
sequence of ``Named Constant Symbols''
$~C_1~,~C_2~,~C_3~,~~...~$ satisfy
$C_{i+1}=C_i+C_i$
\item
``Multiply'' Convention had $C_{i+1}=C_i*C_i$
\end{itemize}
\fbox{\fbox{
{\bf ONLY }}} the Additive rule generates
exceptions to  Inc. Theorem under Hilbert deduction.




\clearpage
 \baselineskip = 1.7\normalbaselineskip

More Detailed Summary of APAL paper's theorems:
\begin{enumerate}
\item	
Axiom systems can simultaneously recognize their own
Hilbert consistency and
the validity of all Peano Arithmetic $\Pi_1$
theorems when they employ an  Additive Naming convention.

\bigskip
\bigskip


\item
The above result breaks down
when the Multiplicative
Naming convention is present.Then
the conventional force
of the of the Second Incompleteness
Theorem precludes an axiom system from recognizing its own
Hilbert consistency. 
\end{enumerate}
\clearpage
3 concluding slides xxxx

\clearpage

 {\bf Definition 1 :} $~$
 Let $A(x,y,z)$ and $M(x,y,z)$ denote
  predicates indicating
 $~x+y=z~$ and 

 \noindent
 $x*y=z~$. $~$An
 axiom system $\alpha$ 
 defined to

 \noindent
 {\it recognize} Addition and Multiplication
 as 

 \noindent
 {\bf `` TOTAL FUNCTIONS ''} iff it can
 prove:

 \bigskip
 \bigskip

 $ \forall x \forall y \exists z ~A(x,y,z)~
 ~~\mbox{  {\bf AND}  } ~~  \forall x \forall y \exists z ~M(x,y,z)$

 \bigskip
 \bigskip



 {\bf Definition 2 :} $~$ Assume constant symbol $~C_i~$ has
a ``name'' that can be encoded in $~O(~$Log~i~) bits. A
sequence of ``Named Constant Symbols''
$~C_1~,~C_2~,~C_3~,~~...~$ satisfies the
\begin{itemize}
\item
Additive Convention when $C_{i+1}=C_i+C_i$
\item
Multiply Convention when $C_{i+1}=C_i*C_i$
\end{itemize}


 \bigskip
 \bigskip

 {\bf Goal :} $~$ Study how these definitions are related to
generalizations and exceptions for Incompleteness 
Theorem.

\clearpage





where an axiom system contains a formal axiom sentence stating:
\begin{quote}
		``I am consistent''  $~~$ i.e. the union of the
other axioms with
\fbox{\fbox{{\bf THIS STATEMENT$~$}}} $~$ (looking
at itself) is consistent.
\end{quote}
\fbox{\fbox{{\bf MAIN RESULT$~$}}} $~$ OF JSL 2001 AND Tableaux 2002
Papers was that such Constructions are Reasonable Under Properly and
Tightly Controlled Circumstances.
\clearpage


zzzzz
}

