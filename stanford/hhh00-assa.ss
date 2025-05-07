
 \Huge{\sffamily

\clearpage
 \begin{center}
 \ducap{A Version of the Second Incompleteness}
 \end{center}
 \begin{center}
 \ducap{Theorem For Axiom
 Systems}
 \end{center}


 \begin{center}
 \ducap{Recognizing  Addition 
 But NOT}
 \end{center}


 \begin{center}
 \ducap{ Multiplication As ``Total'' Functions}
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
University at Albany
\end{center}

 \bigskip

This talk summarizes a 32-paper published in
{\it First Order Logic Revisited}, edited by Hendricks et, al.,
pp. 337-368, published  (2004) by Logos Verlag (of Berlin).

 \bigskip

{\it Primary Goal:} $~$ To develop generalizations of the Second Incompleteness
Theorem that {\it tightly complement against} boundary-cases exceptions
to this theorem that were published by Willard at the Tableaux-2002 
Conference Proceedings (i.e. pages 281-297 of 
Springer-Verlag LNCS \# 2381).


 \clearpage
 \baselineskip = 1.25\normalbaselineskip


%%%%% \baselineskip = 1.3\normalbaselineskip
 {\bf Definition:} $~$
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

 \smallskip

 $ \forall x \forall y \exists z ~A(x,y,z)~
 ~~\mbox{  {\bf AND}  } ~~  \forall x \forall y \exists z ~M(x,y,z)$

 \smallskip

\noindent
We shall study axiom systems that view Addition
{\bf BUT NOT} Multiplication as total.

\bigskip

 \ducap{Main Themes of Two Recent Papers:}

 \begin{enumerate}
 \item There are several different possible definitions
 of {\bf ``Semantic Tableaux Consistency''.}
 \item If a definition is sufficiently strong then the
 Second Incompleteness Theorem is valid for
 axiom systems recognizing Addition as total.
 \item BOUNDARY-CASE EXCEPTIONS for Second Incompleteness
 Theorem  Exist for Weaker 
 Definitions of Tableaux Consistency.
 \end{enumerate} 



 \clearpage
 \baselineskip = 1.2\normalbaselineskip
\noindent
\fbox{\fbox{{\bf Definition $~$}}}
Semantic Tableaux Proof of $~\Psi~$ is a tree where:
\begin{itemize}
\item Root is $~\neg ~ \Psi~$
\item All Branches Conclude with  Contradicting Nodes
\item Every Non-Root Node is {\it  either} an axiom
{\it or} an inference from its ancestor using one of the
following deduction rules
\begin{enumerate}
\item
$~~ \neg ~\neg ~\Phi ~~~~\Longrightarrow ~~~~ \Phi$
\item
$~~\Phi~\wedge~\Upsilon ~~~\Longrightarrow ~~~ \Phi~~~(~~$ or $~\Upsilon~~)$
\item
$~~\Phi~\vee  ~\Upsilon ~~~\Longrightarrow ~~~ \Phi~~$ Branch $~~\Upsilon~~$
%\item
%$~~\Phi~\supset  ~\Upsilon ~~~\Longrightarrow ~~~\neg~ \Phi~$ Branch $~~\Upsilon~~$
\item
$~~ \forall ~x ~\Phi(x) ~~~\Longrightarrow ~~~ \Phi(t)$ where $t$ is a term
\item
$~~ \exists ~x ~\Phi(x) ~~  \Longrightarrow ~~ \Phi(c)$ for new constant $c$
\end{enumerate} 
\end{itemize}
\fbox{\fbox{{\bf Fact. $~$}}} Sem Tableaux and Hilbert Deduction
produce {\it Similar Proof Lengths}
when $~\Phi~\vee ~\neg~\Phi~$ is added axiom for every $~\Phi~$.
\begin{center}
{\it Always Both} produce {\it SAME} theorems.
\end{center}
Semantic Tableaux $\cong$ Cut-Free Sequent Calculus 



 \clearpage
 \baselineskip = 0.9\normalbaselineskip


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
		No Axioms System of Conventional Strength
		Can Prove a Theorem Formally Confirming
		Its Own  Self-Consistency.
\end{description}

\bigskip

 \baselineskip = 1.1\normalbaselineskip

\noindent
\fbox{\fbox{{\bf Our JSL 2001 Papers Explored:$~$}}}

\medskip
		Boundary-Case Exceptions to
the Second Incompleteness Effect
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
 \baselineskip = 1.1\normalbaselineskip

{\bf Notation:} $~$
%\begin{enumerate}
{\it U-Grounding Language} has a function symbol for Addition but
treats Muliplication as a 3-way relation $M(x,y,z)$ instead of as
a ``Total Function''.
\begin{itemize}
\item
$\Pi_i^*$ and $\Sigma_i^*$  have {\it defintions} $\, \cong \,$
$\Pi_i$ and $\Sigma_i$ sentences except  former uses the symbols of
the U-Grounding Language.
\begin{center}
i.e. NO Mult Function Symbol
\end{center}
\item
Tier-K sentence $\,=\,$ a Boolean Combination of 
$\Pi_i^*$ and $\Sigma_i^*$  sentences.
\item
Axiom system $\, \alpha\,$ recognizes its ``Tier-K Consistency'' iff
it knows
$\, \alpha \,$ unable to have a semantic tableaux proof of both 
$~\Psi~$ and $~\neg \Psi~$ for any
Tier-K sentence $~\Psi~$.
\end{itemize} 
{\bf Main Results} of 2002 and 2004 papers:
\begin{enumerate}
\item Some U-grounding axiom systems 
are able to recognize their Tier-1 consistency.
\item Essentially no  
 U-grounding axiom system can recognize its Tier-2 consistency.
\end{enumerate}

\clearpage
Next 3 slides from old talk entitled

Definition of Semantic Tableaux

Notation Let A(x,y.z) and M(x,y,z)

Let A= an axiom system (which is definition of IS(A)


\clearpage

 \baselineskip = 1.0\normalbaselineskip

%\begin{center}
%\fbox{\fbox{{\bf Definition$~$}}}
%\end{center}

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
\item	Sufficiently Strong Axiom Systems    $~\alpha~$  
\fbox{\fbox{CANNOT}}
 Satisfy \fbox{\fbox{ BOTH}}  Conditions (1) and (2) 
\end{itemize}


\bigskip
\bigskip

\noindent
\fbox{\fbox{Three Examples of Such Prohibitions}}
\begin{itemize}
\item
Pudl\'{a}k 1985 showed 
showed $\alpha$ cannot recognize its Hilbert
Consistency 
and Multiply and Addition as total.
\item
Solovay 1994
showed $\alpha$ cannot recognize its Hilbert
Consistency and Successor as total.
\item
Willard (JSL 2002) constructed $\Pi_1$ sentence $~V~$
such that no $~ \alpha ~ \supset ~~V~$ Can
recognize its Semantic Tableaux
Consistency 
and Multiply and Addition as total. 
\end{itemize}
\fbox{\fbox{Yet Nevertheless IS(A) is Self- Justifying}}


\clearpage
 \baselineskip = 1.0\normalbaselineskip
\ducap{How Pudl\'{a}k and Solovay Proved Their}
\ducap{Versions 
Second Incompleteness Theorem}
\begin{enumerate}
\item
Define $~\phi(x)~$ to be \fbox{{\bf Definable Cut}}  for an
axiom system $~\alpha~$ iff $~\alpha~$ can prove:
\begin{center}
$\phi(0) ~$ AND $~\forall x~~\phi(x)~\supset \phi(x+1)~$
\end{center}
Many Authors
(Adamowicz, Buss  Dimitracopoulos, Friedman,
H\'{a}jek,   Kaye,
 Kraj\'{i}cek,
 Nelson,
Paris,  Pudl\'{a}k, Solovay,  \v{S}vejdar, Visser,
Vop\v{e}nka  and Wilkie)
Investigated Definable Cuts.
\item
Pudl\'{a}k and Solovay Proved Their Incompleteness Results
by constructing cuts $~\phi~$ where fast-growing functions
had ranges locally closed within these cuts, so that a conventional
G\"{o}del-like Diagonalization Argument would provide the
usual contradictions when applied locally within these cuts.
\item
Such Proof Methods Only Applicable to Hilbert-like
Definitions of Consistency Because they Require Use of
a Gentzen-like Cut Rule.
\end{enumerate}
Different Style of Analysis Therefore Needed  to
Analyze Semantic Tableaux Consistency.

\clearpage


\begin{center}
\fbox{\fbox{{\bf Part 2 of Talk:  New Results}}}
\end{center}

\bigskip
\bigskip
\bigskip

Next Two Slides Introduce Notation and Then Announce
Our Main New Theorem.
\clearpage


 \baselineskip = 1.1\normalbaselineskip
 {\bf Notation:} $~$
 Let $A(x,y,z)$ and $M(x,y,z)$ denote
  predicates indicating
 $~x+y=z~$ and 

 \noindent
 $x*y=z~$. Our language employs
the  $A(x,y,z)$ and $M(x,y,z)$ predicate symbols instead of
function symbols. Then a Sentence $~\Psi~$ is called:
\begin{enumerate}
\item {\bf BOTH } $\Pi_0$ and $\Sigma_0$ iff all
its quantifiers are bounded (i.e. Of
form $\forall v \leq x$ or $\exists v \leq x~$.)
\item $~\Pi_n$ iff it is of form $\forall x \phi(x)$ where
$\phi(x)$ is $\Sigma_n$
\item $\Sigma_n$ iff it is of form $\forall x \phi(x)$ where
$\phi(x)$ is  $~\Pi_n$
\item $~Q_n~$ iff it is Boolean Combination of  $~\Pi_n$ and
$\Sigma_n$ sentences.
\end{enumerate}

\ducap{Different Possible Definitions of an  Axiom}
\ducap{System's 
Semantic Tableaux Consistency}
\begin{description}
\item {\bf Level 0$ ~=~$}No proof of 0=1 from $\alpha$.
\item {\bf Level N$ ~=~$}No two proofs exist of a $\Pi_N$ sentence and its
negation from $\alpha$.
\item {\bf Level N+$ ~=~$}No two proofs exist of a  $Q_N$ sentence and its
negation from $\alpha$.
\end{description}
\clearpage


\ducap{Different Possible Definitions of an  Axiom}
\ducap{System's 
Semantic Tableaux Consistency}
\begin{description}
\item {\bf Level 0$ ~=~$}No proof of 0=1 from $\alpha$.
\item {\bf Level N$ ~=~$}No two proofs exist of a $\Pi_N$ sentence and its
negation from $\alpha$.
\item {\bf Level N+$ ~=~$}No two proofs exist of a  $Q_N$ sentence and its
negation from $\alpha$.
\end{description}


\bigskip

\noindent
\ducap{Difference Between Our  JSL 2001 and}

\noindent
\ducap{Tableaux 2002 and  Papers:}

Former's IS(A) System Verifies \fbox{ \bf ONLY} Its
Level-O Consistency Whereas Latter's IS*(A) system
Verifies Its Level-1 Tableaux Consistency.

\bigskip

\noindent
\ducap{\bf MAIN GOAL OF OUR FOL-75 PAPER}

Prove Tableaux 2002 Result is Near Optimal By
Showing There Exists $\Pi_1$ Sentence $~W~$
such that No Consistent $~\alpha \supset W~$
Can Simultaneously Recognize Addition as a
Total Function and Prove Its Level 2+
Tableaux Consistency.


\clearpage
 \baselineskip = 1.15\normalbaselineskip
%\begin{center}
%\fbox{\fbox{{\bf Notation: }}} 
%\end{center}
\noindent
$D(\, \alpha \,)~=~ $ G\"{o}del Sentence declaring
\begin{quote}
 ``No Semantic Tableaux
Proof from axiom system $~\alpha~$ of me''
\end{quote}
\noindent
Log$^2x~=~$LogLog$(x),~$
Log$^3x~=~$LogLogLog$(x),~$etc.

\noindent
Integer $~i~$ called $~\lambda~$Short$~$ iff $\exists y ~~i~ <~ $log$^\lambda j$

\bigskip
\noindent
$D^{\lambda}(\, \alpha \,)~=~ $ G\"{o}del Sentence declaring
\begin{quote}
 ``No $\lambda -$ Short Semantic Tableaux
Proof from axiom system $~\alpha~$ of me''
\end{quote}

\ducap{Three Uses of $D^\lambda(\, \alpha \,)$ in Prior Literature}
\begin{enumerate}
\item Takeuti used it to connect Buss Arithmetic to Open Questions
about NP.
\item
Adamowicz used it to prove Sem Tab generalization of Second
Incompleteness Theorem for I$\Sigma_0 ~+~\Omega_1$
\item
Willard used it to prove Sem Tab generalization of Second
Incompleteness Theorem for I$\Sigma_0$ and for his $Q+V$ Theorem.
\end{enumerate}
Item 3 \fbox{\fbox{Confirms}} Paris-Wilkie 1981 Conjecture

\clearpage
 \baselineskip = 1.0\normalbaselineskip
\noindent
$D^{\lambda}(\, \alpha \,)~=~ $ G\"{o}del Sentence declaring
\begin{quote}
 ``No $\lambda -$ Short Semantic Tableaux
Proof from axiom system $~\alpha~$ of me''
\end{quote}

\bigskip


\noindent
\fbox{\fbox{ Difference Between}} Our New FOL 75 Version of Second 
Incomp Theorem and JSL 2002 Paper:
\begin{enumerate}
\item 
Axiom Systems in JSL 2002 Paper Viewed \fbox{\fbox{ BOTH}}
Multiply and Addition as Total Funct
\item
JSL 2002 Paper could use a Level-0 Definition of Semantic
Tableaux Consistency to Trigger Incomp Theorem
Because Multiply Present
\item
FOL-75 result does not assume Multiply Total Function, and Its Version
of Incompleteness Theorem Thus Only Holds when $~\alpha~$ Proves
Its Level-2+ Tab Consistency.
\item
Cannot Do Much Better than Item 3 Because Tableaux 2002
Paper showed Existence of 
\newline
Boundary-Case
Exceptions to Second Incompleteness
Theorem at Level-1.
\end{enumerate}

\bigskip

\noindent
\fbox{\fbox{Common Approach}} in Both Papers:
\begin{quote}
Use $D^\lambda( \alpha)$ G\"{o}del Sentence To Do Proofs.
\end{quote}

\clearpage
 \baselineskip = 1.5\normalbaselineskip

NEXT SEVEN SLIDES SUMMARIZE 

PROOF OF NEW VARIANT OF 


THE SECOND INCOMPLETENESS

THEOREM

\bigskip
\bigskip
\bigskip
\bigskip

Also Discuss Cousin of this New Theorem.


\clearpage
 \baselineskip = 1.2\normalbaselineskip



%\noindent
\fbox{\fbox{Definition.}} $~$ Prf$(T,p)$ denotes $~p~$ is  
a Semantic Tableaux proof of theorem $~T~$.

\bigskip

\fbox{\fbox{Definition}} $~$ 
ShortPrf$^\lambda(T,p,e)$
designates that   Prf$(T,p)$ and
Log$^\lambda e > p~$ are both true.

\bigskip

\fbox{\fbox{Definition}} $~$ 
$D^{\lambda}(\, \alpha \,)~=~ $ G\"{o}del Sentence declaring: $~~$
 ``No $\lambda -$ Short Semantic Tableaux
Proof from axiom system $~\alpha~$ of me''

\bigskip

\fbox{\fbox{Theorem 1.}} There exists a $\Pi_1$ Sentence
$~V~$ such that no consistent 
$~\alpha~ \supset ~V~$ recognizing Addition as a total
function can  \fbox{\fbox{PROVE BOTH}}
\begin{enumerate}
\item $~\alpha$ is Level 2+ Tableaux consistent.
\item $\forall p ~~\forall e~~$ If 
ShortPrf$^\lambda(~D^\lambda(\alpha)~,~p~,~e~)$ Then
$\exists r<e~~\exists s<e~~$ that are Semantic Tableaux Proofs of
some $~Q_2~$ sentence and its negation.
\end{enumerate}

\bigskip
\fbox{\fbox{Proof Sketch}}
Diagonalization Argument
implies if $~\alpha~$ proved 1+2 then it would
also prove $~D^\lambda(\alpha),$ and
thereby be inconsistent.

\clearpage

 \baselineskip = 1.2\normalbaselineskip

\fbox{\fbox{Theorem 1.}} There exists a $\Pi_1$ Sentence
$~V~$ such that no consistent 
$~\alpha~ \supset ~V~$ recognizing Addition as a total
function can  \fbox{\fbox{PROVE BOTH}}
\begin{enumerate}
\item $~\alpha$ is Level 2+ Tableaux consistent.
\item $\forall p ~~\forall e~~$ If 
ShortPrf$^2(~D^2(\alpha)~,~p~,~e~)$ Then
$\exists r<e~~\exists s<e~~$ that are Semantic Tableaux Proofs of
some $~Q_2~$ sentence and its negation.
\end{enumerate}

\bigskip

\fbox{\fbox{Theorem 2.}} There exists a $\Pi_1$ Sentence
$~W~$ such that no consistent axiom system 
$~\alpha~ \supset ~W~$ recognizing Addition as a total
function can verify its own
Level 2+ Tableaux consistency.



\bigskip

\fbox{\fbox{Structure of Theorem 2's Proof}} 
Will Roughly follow from Theorem 1 by constructing a
$\Pi_1$ Sentence $~W~\supset ~V~$ 
{\it $~$Capable $~$of $~$Proving}
\newline
Sentence (2) from
Theorem 1's Hypothesis. 

Theorem 1 implies such a $~W~$
automatically implies Theorem 2's Correctness. However,
$~W$'s Construction and Analysis is
complicated.

\clearpage

 \baselineskip = 1.4\normalbaselineskip

REMAINDER of TALK WILL OFFER
 
AN INTUITIVE JUSTIFICATION, 

{\it BUT NOT FORMAL PROOF}

FOR THEOREM 2.

\bigskip
\bigskip

 \baselineskip = 1.3\normalbaselineskip

More precisely, let $~\Theta_{p,\alpha}~$
{\it HENCEFORTH} 
\newline
denote a $~Q_2~$
sentence satisfying the needs of Item 2 of
Theorem 1 (below). Remainder of Talk will explore
what types of Sentences   $~\Theta_{p,\alpha}~$
will enable us to deduce the validity of Theorem 2 from Theorem 1.

\bigskip

 \baselineskip = 1.1\normalbaselineskip
\fbox{\fbox{Theorem 1.}} There exists a $\Pi_1$ Sentence
$~V~$ such that no consistent 
$~\alpha~ \supset ~V~$ recognizing Addition as a total
function can  \fbox{\fbox{PROVE BOTH}}
\begin{enumerate}
\item $~\alpha$ is Level 2+ Tableaux consistent.
\item $\forall p ~~\forall e~~$ If 
ShortPrf$^2(~D^2(\alpha)~,~p~,~e~)$ Then
$\exists r<e~~\exists s<e~~$ that are Semantic Tableaux Proofs of
some $~Q_2~$ sentence,
called  $~\Theta_{p,\alpha}~$,
 and its negation.
\end{enumerate}


\clearpage  
 \baselineskip = 1.2\normalbaselineskip
\noindent
For fixed  $i$,
let  $~G_i(x)~$ denote 
scalar-multiplication
operation  that maps
integer $~x~$ onto
$~ 2^{2^i}\cdot x~$. Let $~\Lambda(i,x,y)~$
denote  $~\Sigma_0$ formula 
indicating $~y=G_i(x)~$.
Then Equation 1 is a $\Pi_2$ sentence,
and Equations 2 \& 3 are $~Q_2~$ Sentences.
\begin{equation}
\label{def0}
\Upsilon_i~
 ~~~~~~ =_{\mbox{def}}~~~~~~[~~ 
\forall x ~ \exists y~~~~\Lambda (~ \overline{\, i \,}~ , ~x~,~y~)~~~~]
\end{equation}
\begin{equation}
\label{def1}
\Psi_m ~~~~~~ =_{\mbox{def}}~~~~~~[~~ \Upsilon_{m-1} \,
 \rightarrow \, \Upsilon_m ~~]
\end{equation}
\begin{equation}
\label{def2}
\Phi_n ~~ =_{\mbox{def}}~~ 
%\Xi~~\wedge~~ 
\Upsilon_0~~\wedge~~
\Psi_1~\wedge~\Psi_2~\wedge~...~\wedge \Psi_n
\end{equation}
\fbox{ \fbox{ Structure of Theorem 2's Proof: }} Will
Rest on Applying Theorem 1 where Item 2's
\fbox{ \fbox{ Needed }}
 Sentence
 $~\Theta_{p,\alpha}~$
corresponds to Equation 3's $~\Phi_n~$ sentence with
$~n~=~$LogLog $e~).$

\bigskip

 \baselineskip = 1.0\normalbaselineskip
\fbox{\fbox{Theorem 1.}} There exists a $\Pi_1$ Sentence
$~V~$ such that no consistent 
$~\alpha~ \supset ~V~$ recognizing Addition as a total
function can  \fbox{\fbox{PROVE BOTH}}
\begin{enumerate}
\item $~\alpha$ is Level 2+ Tableaux consistent.
\item $\forall p ~~\forall e~~$ If 
ShortPrf$^2(~D^2(\alpha)~,~p~,~e~)$ Then
$\exists r<e~~\exists s<e~~$ that are Tableaux Proofs of
$~Q_2~$ sentence,
called  $\Theta_{p,\alpha}$,
 and its negation.
\end{enumerate}

\clearpage  
 \baselineskip = 1.2\normalbaselineskip
\noindent
For fixed  $i$,
$~G_i(x)~$ is 
scalar-multiplication
operation  mapping
integer $~x~$ onto
$~ 2^{2^i}\cdot x~$. Again, $~\Lambda(i,x,y)~$
is  $~\Sigma_0$ formula 
indicating $~y=G_i(x)~$.
\begin{equation}
\label{def0}
\Upsilon_i~
 ~~~~~~ =_{\mbox{def}}~~~~~~[~~ 
\forall x ~ \exists y~~~~\Lambda (~ \overline{\, i \,}~ , ~x~,~y~)~~~~]
\end{equation}
\begin{equation}
\label{def1}
\Psi_m ~~~~~~ =_{\mbox{def}}~~~~~~[~~ \Upsilon_{m-1} \,
 \rightarrow \, \Upsilon_m ~~]
\end{equation}
\begin{equation}
\label{def2}
\Phi_n ~~ =_{\mbox{def}}~~ 
%\Xi~~\wedge~~ 
\Upsilon_0~~\wedge~~
\Psi_1~\wedge~\Psi_2~\wedge~...~\wedge \Psi_n
\end{equation}

\bigskip

Prior Slide's Mechanical Proof Translation 
\fbox{\fbox{ Needs }} that
$~\Psi_n~$ and $~\Phi_n~$ Both Have Tableaux Proofs
with Polynomial$(~n~)~$ Lengths. Two Observations
are Sufficient to Verify this Property: 
\begin{description}
\item{ I.   }
Since $~G_{i+1}(x)~=~G_i(~G_i~(x))~,~$ Needed Short Proof of
$~\Psi_n~$ Obviously Exists.
\item{ II.  } Since $~\Phi_n$'s Proof Approximately $~n~$ times
longer than $~\Psi_n$'s Proof, Latter Proof Length Obviously
Also Adequately Short.
\end{description}
Observation II \fbox{\fbox{ Crucial }} for Proving Theorem 2
Because Prior Slide's Intermediate Step Required $~\Phi_n$
To Have Short Proof.

\clearpage  
 \baselineskip = 1.1\normalbaselineskip
\noindent
For fixed  $i$,
$~G_i(x)~$ is 
scalar-multiplication
operation  mapping
integer $~x~$ onto
$~ 2^{2^i}\cdot x~$. Again, $~\Lambda(i,x,y)~$
is  $~\Sigma_0$ formula 
indicating $~y=G_i(x)~$.
\begin{equation}
\label{def0}
\Upsilon_i~
 ~~~~~~ =_{\mbox{def}}~~~~~~[~~ 
\forall x ~ \exists y~~~~\Lambda (~ \overline{\, i \,}~ , ~x~,~y~)~~~~]
\end{equation}
\begin{equation}
\label{def1}
\Psi_m ~~~~~~ =_{\mbox{def}}~~~~~~[~~ \Upsilon_{m-1} \,
 \rightarrow \, \Upsilon_m ~~]
\end{equation}
\begin{equation}
\label{def2}
\Phi_n ~~ =_{\mbox{def}}~~ 
%\Xi~~\wedge~~ 
\Upsilon_0~~\wedge~~
\Psi_1~\wedge~\Psi_2~\wedge~...~\wedge \Psi_n
\end{equation}

\bigskip
\fbox{\fbox{ Second Requirement }} for Proving Theorem 2
is that $~ \neg~\Phi_n~$ 
\fbox{\fbox{ ALSO HAVE }} 
Polynomial$(~n~)~$ Length Proof.
Since Semantic Tableaux Proof of $~ \neg~\Phi_n~$ 
treats $~\Phi_n~$ as an axiom (to be contradicted),  
 latter Proof has 3 parts
\begin{description}
\item{ A. } Short and Simple Proof of
$~\Psi_n~$ from $~\Phi_n~$
\item{ B. } Short proof $~e~=~2^{2^n}~$ Exists from $\Psi_n$
\item{ C. } Combination of Fact B and Item 2 of Theorem 1's
Assumption that G\"{o}del Sentence  $~D^2(~\alpha~)$
Has Proof of    Length $<~$Log$~e~$ Will Be Sufficient
for Tableaux Proof of  $~ \neg~\Phi_n~$ to exist and
be adequately short to apply Theorem 1's machinery for proving
Theorem 2.
\end{description}
\clearpage  
 \baselineskip = 1.2\normalbaselineskip

\noindent
Diagonalization Proofs Using Sentences stating
\begin{quote}
``There is No Proof of Me''
\end{quote}
are {\bf DIFFICULT TO SUMMARIZE}
in a talk. However, the intuition behind our Diagonalization Proof 
can be Partially
Summarized by the following observations:
\begin{description}
\item{ 1. } 
Last Slide Showed that the sentence $~\Psi_n~$ provides an 
obviously  {\bf SHORT PROOF} of the existence of an
integer  $~e~=~2^{2^n}~.~$  
\item{ 2. } 
This fact enables us to
show that a proof of the inherently contradictory
G\"{o}del 
Sentence   $~D^2(~\alpha~)$ will lead to
a {\bf SHORT PROOF} of    $~\neg ~\Psi_n~~.~$
Using Theorem 1 as an intermediate step,
this {\bf SHORTNESS}  condition implies:
\end{description}

\bigskip

\fbox{\fbox{Theorem 2.}} There exists a $\Pi_1$ Sentence
$~W~$ such that no consistent axiom system 
$~\alpha~ \supset ~W~$ recognizing Addition as a total
function can verify its own
Level 2+ Tableaux consistency.

\clearpage

\baselineskip = 1.0\normalbaselineskip

\noindent
\fbox{\fbox{Further Related Results}}

{\bf Definition:} $~$ Let  $~(p_1,\phi_1)~(p_2,\phi_2)~...~(p_n,\phi_n)~$
be a sequence of ordered pairs,  such that
\begin{enumerate}
\item $~p_i~$ is Semantic Tableaux Proof of $~\phi_i$ 
\item Axioms used in proof $~p_i~$ either come from base axiom system
$~\alpha~$ or one of  $~\phi_1, ~\phi_2,~...~\phi_n~$
\end{enumerate}
Above Sequence called  R$_M$Tab Proof of ``Final Result''   $~\phi_n$
iff each
 $~\phi_1, ~\phi_2,~...~\phi_{n-1}~$ is either $\Pi_M$ or
$\Sigma_M$ sentence.  

%\bigskip
\bigskip

{\bf Two More Definitions:} $~$ 
Above Sequence called an R$_{\Pi_M}$Tab Proof iff 
 ``Intermediate Lemmas'' are  $\Pi_M$
sentences, and a    
R$_{\Sigma_M}$Tab Proof iff 
 ``Intermediate Lemmas'' are $\Sigma_M$ sentences.

\bigskip
\bigskip

{\bf Generalization of Tableaux 2002 Theorem:} $~$
Stronger Form of IS(A) can recognize Level-1
consistency of  R$_1$Tab Proofs {\it from itself.}



\bigskip

{\bf Matching FOL75 Negative  Theorem:} 
\newline
 There
Exists $\Pi_1$ Sentence $~W~$ such that no consistent
$~\alpha \, \supset \, W~$ can recognize Addition as
a total function and its
Level-0 consistency under either of 
 R$_{\Pi_2}$Tab or
R$_{\Sigma_2}$Tab Deduction.


\clearpage

 \baselineskip = 1.4\normalbaselineskip

SUMMARY OF OUR RESULTS --- TWO NEW VARIATIONS OF
SECOND INCOMPLETENESS THEOREM : 

\begin{enumerate}
\item 
A Variation that Indicates Axiom Systems Recognizing Addition as
a Total Function Cannot Recognize Their
Level 2+ Tableaux Consistency.
\item 
A Variation that Indicates Axiom Systems Recognizing Addition as
a Total Function Cannot Recognize Their
Level-0 consistency under either of 
 R$_{\Pi_2}$Tab or
R$_{\Sigma_2}$Tab Deduction.
\end{enumerate}

\bigskip

Both Results 1 and 2 are Close to Maixmal Because
Axiom Systems Recongizing Addition as a Total Function
Are Indeed Capable of Recognizing their Level 1 Consistency
Under {\it EITHER OF} $~$ Semantic Tableaux or
R$_{1}$Tab Deduction. 

\clearpage
Final Slide

\clearpage
 \baselineskip = 1.0\normalbaselineskip
\ducap{How Pudl\'{a}k and Solovay Proved Their}
\ducap{Versions 
Second Incompleteness Theorem}
\begin{enumerate}
\item
Define $~\phi(x)~$ to be \fbox{{\bf Definable Cut}}  for an
axiom system $~\alpha~$ iff $~\alpha~$ can prove:
\begin{center}
$\phi(0) ~$ AND $~\forall x~~\phi(x)~\supset \phi(x+1)~$
\end{center}
Many Authors
(Adamowicz, Buss  Dimitracopoulos, Friedman,
H\'{a}jek,   Kaye,
 Kraj\'{i}cek,
 Nelson,
Paris,  Pudl\'{a}k, Solovay,  \v{S}vejdar, Visser,
Vop\v{e}nka  and Wilkie)
Investigated Definable Cuts.
\item
Pudl\'{a}k and Solovay Proved Their Incompleteness Results
by constructing cuts $~\phi~$ where fast-growing functions
had ranges locally closed within these cuts, so that a conventional
G\"{o}del-like Diagonalization Argument would provide the
usual contradictions when applied locally within these cuts.
\item
Such Proof Methods Only Applicable to Hilbert-like
Definitions of Consistency Because they Require Use of
a Gentzen-like Cut Rule.
\end{enumerate}
Different Style of Analysis Therefore Needed  to
Analyze Semantic Tableaux Consistency.


\clearpage
 \baselineskip = 1.0\normalbaselineskip
\ducap{How Pudl\'{a}k and Solovay Proved Their}
\ducap{Versions 
Second Incompleteness Theorem}
\begin{enumerate}
\item
Define $~\phi(x)~$ to be \fbox{{\bf Definable Cut}}  for an
axiom system $~\alpha~$ iff $~\alpha~$ can prove:
\begin{center}
$\phi(0) ~$ AND $~\forall x~~\phi(x)~\supset \phi(x+1)~$
\end{center}
Many Logicians
(Adamowicz,  Dimitracopoulos, Friedman,
H\'{a}jek,   Kaye,
 Kraj\'{i}cek,
 Nelson,
Paris,  Pudl\'{a}k, Solovay,  \v{S}vejdar, Visser,
Vop\v{e}nka  and Wilkie)
Have Researched Definable Cuts.
\item
Pudl\'{a}k and Solovay Proved Their Incompleteness Results
by constructing cuts $~\phi~$ where fast-growing functions
had ranges locally closed within these cuts, so that a conventional
G\"{o}del-like Diagonalization Argument would provide the
usual contradictions when applied locally within these cuts.
\item
Such Proof Methods Only Applicable to Hilbert-like
Definitions of Consistency Because they Require Use of
a Gentzen-like Cut Rule.
\end{enumerate}
Different Style of Analysis Therefore Needed  to
Analyze Semantic Tableaux Consistency.


\clearpage


\begin{center}
\fbox{\fbox{{\bf Part 4 of Talk}}}
\end{center}

\bigskip
\bigskip
\bigskip
SUMMARY OF RESULTS FROM OUR TABLEAUX 2002 CONFERENCE PAPER
(in Copenhagen)
and OUR FOL 75 PAPER (in Berlin).
\bigskip
 \begin{enumerate}
 \item First paper in Springer Verlag LNCS 2381 pp.281-298
 \item Second Part to appear in Logos Verlag (January 2004).
\end{enumerate}
\bigskip

These two papers concern Semantic Tableaux Deduction rather than
Hilbert Deduction. Therefore, Useful to Review definition of
Latter.


}


\clearpage
 \medskip
 \ducap{Organization of This Talk}
 \begin{itemize}
 \item Topic 2 is our main new result.
 Talk spends 35 minutes on this topic.
 \item Topic 3 is Background Information from our
 JSL 2001 \& Tableaux 2002 Papers. Talk  spends 10
 minutes on Topic 3 because {\bf CONTRAST} between
 Topics 2 and 3 is FASCINATING.
 \end{itemize}
 \ducap{Topic 3 discussed First} because It Motivates Topic 2
