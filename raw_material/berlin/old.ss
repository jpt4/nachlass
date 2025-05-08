From me  Sun Sep 14 10:59:10 2003
Return-Path: <me@localhost.localdomain>
Received: (from me@localhost)
	by localhost.localdomain (8.11.2/8.11.2) id h8EExAb06914
	for me; Sun, 14 Sep 2003 10:59:10 -0400
Date: Sun, 14 Sep 2003 10:59:10 -0400
From: me@localhost.localdomain
Message-Id: <200309141459.h8EExAb06914@localhost.localdomain>
To: me@localhost.localdomain
Subject: ss.tex
Status: RO


\Huge{\sffamily


\bigskip
\bigskip


\begin{center}
\ducap{On the Interface Between Math Logic} 
\end{center}

\bigskip

\begin{center}
\ducap{And Computerized Database Theory}
\end{center}


\bigskip
\bigskip

\begin{center}
by
\end{center}



\bigskip
\bigskip

\begin{center}
Dan E. Willard
\end{center}



\begin{center}
University at Albany
\end{center}


\bigskip
\bigskip

\bigskip
\bigskip

This talk will be a summary of

an article that I published in the

Journal of Computer and System Sciences 

65(2002) pp. 295-331, entitled:



\bigskip
\bigskip

\begin{center}
``An Algorithm for Handling Many
\end{center}

\bigskip


\begin{center}
Relational Calculus Queries Efficiently''
\end{center}


\clearpage

\ducap{Definition:} Relational Calculus is a language 



similar to Logic's Predicate Calculus except that:

\begin{itemize}

\item Each variable ranges over a set of finite size

whose domain is specified in advance.

\item Language includes equality, greater-than and

membership relations {\bf BUT NO} Function symbols.

\end{itemize}

\bigskip
\bigskip

\ducap{35-Year Old Question in Comp Science:}

\bigskip
\begin{center}
Devise Some Type of Procedure for Executing
\end{center}

\bigskip
\begin{center}
Most (if not all) Rel. Calc. Queries Efficiently
\end{center}

\bigskip
\ducap{If $~P~\neq~ NP~$ Then no  Algorithm Runs In }


\ducap{Polynomial {\bf WORST CASE} Time}

\begin{itemize}

\item However, our JCSS 2002 paper shows that

A Broad Class of Pragmatic Queries Can Be

Processed in Almost Linear Time

\end{itemize}

\noindent
Formal Statement of Main JCSS Result Given in this Talk.

\clearpage

\ducap{4 Types of Atoms in Rel Calc Language}
\begin{itemize}
\item
\ducap{Equality Atoms} i.e.$~ X.A~ =~ Y.B$
\item
\ducap{Order Atoms} i.e. $~ X.A~ >~ Y.B$
\item
\ducap{List Atoms} i.e. $~X\, \in \, L~$ where $~L~$ is
a pre-specified list.
\item
\ducap{Tabular Atoms} i.e. $~(X,Y)\, \in \, T~$ where $~T~$ is
a pre-specified table enumerating a list of ordered pairs.
\end{itemize}

\bigskip
\ducap{General Form of Rel Calc Query:}
\begin{itemize}
\item
Any type of Predicate Calculus Query using the above
4 atoms and universal and existential quantifiers where
variables range over finite-sized sets.
\end{itemize}

\bigskip

\begin{center}
\fbox{\fbox{{\bf Example}}}
\end{center}

\noindent
Find $(X,Y)\in E \times F$ where $\exists    Z   \in G \,   \,   \,  
\forall    V   \in   H$

\noindent
With $X.A=Y.B \, \wedge  \, (Y,Z) \in T  \, \wedge X.C > V.D$



\noindent
Or $X.A \neq Y.B \, \wedge  \, (Y,Z) \in T  \, \wedge V \in L$


\clearpage

\noindent
\ducap{Definitions:}
\begin{itemize}
\item
$~I~=~$ Combined Size of all Input Sets.
\item
$~U~=~$ Combined Size of ``Output'' produced by Find Clause.
\end{itemize}

\bigskip
\noindent
\ducap{Main Theorem:}

There exists a well defined set of relational calculus
queries, called the RCS class, having the property that
each RCS query $~Q~$ can be associated with a constant $~k~$
such that $~Q$'s output set can be constructed in Time
$~O~(~I~$(Log$~I~)^k~+~U~)$



\bigskip
\begin{center}
\ducap{Why Result Above Significant ? }
\end{center}

\begin{itemize}
\item 
RCS is fairly broad set of queries.
\item
Tables searched are initially unindexed.
\item
If $~P~\neq~ NP~$ Then No  Algorithm Can Process all
Rel Calc Queries in 
$~O~(~I^k~+~U~)$ Time, for any fixed $~k$.
\end{itemize}

\bigskip
\noindent
Thus, our RCS Search Algorithm, defined on  

\noindent
Next Slide, Will Be
A Good Heuristic

\clearpage

\noindent
\ducap{Definition of ``Edge'' in Relational Graph}
\begin{itemize}
\item A ``Directed Edge'' exists from Y to X in 
graph of Relational Calculus Query Q iff
X is quantified to left of Y in Q and there exists some
atomic predicate using variables X and Y.
\end{itemize}

\bigskip

\noindent
\ducap{Definition of ``RCS'' Condition}
\begin{itemize}
\item A query Q satisfies the ``RCS condition'' iff the
edges in its relational graph form a tree or forest
with all leaves lying at the bottoms of directed paths that
point to the tree roots.
\end{itemize}

\bigskip



\fbox{\fbox{{\bf Example. }}} Query below satisfies the RCS
condition because its edges point from Y to X, Z to Y and
V to X. 

\bigskip

\noindent
Find $(X,Y)\in E \times F$ where $\exists    Z   \in G \,   \,   \,  
\forall    V   \in   H$

\noindent
With $X.A=Y.B \, \wedge  \, (Y,Z) \in T  \, \wedge X.C > V.D$



\noindent
Or $X.A \neq Y.B \, \wedge  \, (Y,Z) \in T  \, \wedge V \in L$


% (omit Section 4.4).

\bigskip
\bigskip

\ducap{Main Result:  }
Every RCS query executable in time 
$~O~(~I~$(Log$~I~)^k~+~U~)$, for some constant $~k~$ depending on
query and usually equal to zero or one.



\clearpage

\noindent
\ducap{Definitions:}
\begin{itemize}
\item
$~I~=~$ Combined Size of all Input Sets.
\item
$~U~=~$ Combined Size of ``Output'' produced by Find Clause.
\end{itemize}

\bigskip
\noindent
\ducap{Main Theorem:}

There exists a well defined set of relational calculus
queries, called the RCS class, having the property that
each RCS query $~Q~$ can be associated with a constant $~k~$
such that $~Q$'s output set can be constructed in Time
$~O~(~I~$(Log$~I~)^k~+~U~)$



\bigskip
\begin{center}
\ducap{Comments about Result}
\end{center}

\begin{itemize}
\item
Proof is 50 pages long because it requires my 1996 JCSS
paper to handle the case about how 2-variable RCS queries
are processed, and my 2002 JCSS paper to describe procedure
for decomposing a j-variable RCS query into an 
\fbox{\fbox{efficient sequence}} of 2-variable queries
\item
A very large number of commercial database queries are
either in RCS form or can be translated into equivalent
RCS formats.
\end{itemize}

\clearpage

\noindent
\ducap{Example of Non-RCS Query Which Is}

\noindent
\ducap{ Equivalent to RCS query:  }

\bigskip

\noindent
Find $(X,Y)\in E \times F$ where $\exists    Z$ 

\noindent
With $X >Y. \, \wedge  ~ X=Z.A ~\wedge~ Y=Z.B$ 

\bigskip

Above NOT RCS because edges from Y to X, Z to X and Z to Y.
However, if we think of Z as a table, denoted as T, then
we can rewrite the above as:

\bigskip

\noindent
Find$(X,Y)\in E \times F$ 
With $X >Y  \wedge   (X,Y) \in T $ 

\bigskip
\bigskip

\noindent
Second query is RCS because sole edge is (X,Y).

\bigskip
\bigskip

\noindent
\fbox{\fbox{{\bf MAJOR POINT: }}} In a context where there
is no known efficient algorithm for processing all Relational
Calc queries, a good heuristic for processing all queries
equivalent to RCS formats is potentially pragmatic.

\begin{itemize}
\item Virtue of RCS queries and their equivalents is
their assured worst-case processing time
\newline
$~O~(~I~$(Log$~I~)^k~+~U~)$ where $~k~$ usually
equals zero or one.
\end{itemize}
\clearpage 

\noindent
\fbox{\fbox{{\bf Concluding Remarks:  }}}
\begin{itemize}
\item
No Proofs or Algorithm
is Presented in this Talk because
the combined 50-page length of our two
JCSS papers are too difficult
to summarize in detail  
\item
Our algorithm should be a useful
heuristic for improving
several automated
theorem provers, presented at recent logic conferences.
\item
Our Heuristic Approach for improving the efficiency of
some BUT NOT ALL Relational Calculus Queries is Justified
by the fact that if $~P \neq NP~$ then NOT POSSIBLE to
perform all Rel Calc Queries in Time 
$~O~(~I~$(Log$~I~)^k~+~U~)$.
\item
Our algorithm is Especially Pragmatic When an Entire Database
can be Stored Inside Core Memory.  This configuration is becoming
increasingly common with Modern Computers.
%, and our alogirithm will
%then often require only a minute or two to run
\end{itemize}

%\bigskip

\bigskip

\begin{center}
\fbox{\fbox{{\bf Ending Remark  }}}
\end{center}

\bigskip

\noindent
Hope the Cartoon Sketched Here Might Encourage Some in Audience
to Read the two JCSS articles summarized in this talk.


}



