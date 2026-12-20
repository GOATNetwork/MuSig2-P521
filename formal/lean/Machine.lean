import Std
namespace Audit
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

-- Resource semantics: registers and data values are erased. One charged
-- instruction per lexical position at most. Unused positions are silent.
inductive Op where
 | load | select | store | arithmetic | branch | jump | call | io | alloc | sample | ret | silent
 deriving DecidableEq, Repr
def fee : Op → Nat | .silent => 0 | _ => 1
def step (clock : Nat) (o : Op) := clock + fee o
def exec (clock : Nat) : List Op → Nat
 | [] => clock
 | o::os => exec (step clock o) os
theorem instrBound (os : List Op) (c : Nat) : exec c os ≤ c + os.length := by
 induction os generalizing c with
 | nil => simp [exec]
 | cons o os ih =>
   have h := ih (step c o)
   have hx : fee o ≤ 1 := by cases o <;> decide
   simp only [exec,List.length_cons]; unfold step at *; omega

-- ASCII token count, independently computed inside the kernel.
def ident (x : Char) := x.isAlphanum || x == '_'
def toks : List Char → Bool → Nat
 | [], _ => 0
 | x::xs, prev =>
   (if x.isWhitespace || (prev && ident x) then 0 else 1) + toks xs (ident x)
def price (s : String) := toks (s.toList.drop 2) false
def source := include_str "Program.txt"
def rows : List String := ["A main: bad=0; r=0; a=0",
 "A Lroot=new(); Mroot=new(); Wroot=new(); unitX[1]=1",
 "A Broot=new(); Croot=new(); Delivered=new()",
 "A for i=1..d:",
 "A   Y[i]=Ch(); bad=bad or (Y[i]==0)",
 "A if bad: fail",
 "A X=Y[1]; send(X)",
 "A repeat:",
 "A   q=receive()",
 "A   if q.tag==start:",
 "A     a=a+1; live[a]=1; send(a,Y[2*a],Y[2*a+1]); continue",
 "A   if q.tag==finish:",
 "A     k=q.k; if k<1 or k>a or not live[k]: send(error); continue",
 "A     live[k]=0",
 "A   if q.hasM: m=intern(Mroot,q.msg)",
 "A   if q.hasL: l=intern(Lroot,q.points); L=list(l,q)",
 "A   if q.tag==hashL: send(L.word); continue",
 "A   if q.tag==hashW: send(weight(q.h,q.P)); continue",
 "A   if q.tag==hashB:",
 "A     z=bind(q.U,q.V,q.Q,m,q.u,q.v); send(z.word); continue",
 "A   if q.tag==hashC:",
 "A     z=chal(q.R,q.Q,m,q.w); send(z.word); continue",
 "A   g=path(Delivered,l,m); Q=L.Q",
 "A   if q.tag==finish:",
 "A     if not L.ok or Q==0 or q.U==0 or q.V==0:",
 "A       send(error); continue",
 "A     z=bind(q.U,q.V,Q,m,q.u,q.v)",
 "A     if z.R==0: send(error); continue",
 "A     r=r+1; e=L.alpha*z.c; b=z.b",
 "A     F[r,1]=e; F[r,2*k]=1; F[r,2*k+1]=b",
 "A     P=Y[2*k]+b*Y[2*k+1]+e*X",
 "A     F[r,p]=Log(P,F[r]); g.used=1; send(F[r,p]); continue",
 "A   if not L.ok or Q==0 or q.R==0 or g.used: fail",
 "A   z=chal(q.R,Q,m,q.w); c=z.word",
 "A   if q.sig*G!=q.R+c*Q: fail",
 "A   r=r+1",
 "V   for j=1..d:",
 "V     F[r,j]=z.w[j]+c*L.v[j]",
 "A   F[r,p]=q.sig-z.w[0]-c*L.v[0]; break",
 "A intern(t,S):",
 "A   for i=1..S.length:",
 "A     t=path(t,S[i])",
 "A   return t",
 "A weight(h,P):",
 "A   z=path(Wroot,h,P)",
 "A   if not z.set: z.word=random(528); z.set=1",
 "A   return z.word",
 "A list(l,q):",
 "A   if l.set: return l",
 "A   l.set=1; l.word=random(512)",
 "A   for i=1..q.size:",
 "A     if q.points[i]==X: l.ok=1",
 "A   if not l.ok: return l",
 "A   for i=1..q.size:",
 "A     P=q.points[i]; v=q.vec[i]; u=1",
 "A     if i!=2: u=weight(l.word,P) mod n",
 "A     if P==X: l.alpha=u; v=unitX",
 "A     l.Q=l.Q+u*P",
 "V     for j=0..d:",
 "V       l.v[j]=l.v[j]+u*v[j]",
 "A   return l",
 "A chal(R,Q,m,w):",
 "A   z=path(Croot,R,Q,m)",
 "A   if not z.set: z.set=1; z.word=random(256); z.w=w",
 "A   return z",
 "A bind(U,V,Q,m,u,v):",
 "A   z=path(Broot,U,V,Q,m)",
 "A   if z.set: return z",
 "A   z.set=1; z.word=random(528); z.b=z.word mod n",
 "A   z.R=U+z.b*V",
 "V   for j=0..d:",
 "V     z.w[j]=u[j]+z.b*v[j]",
 "A   y=chal(z.R,Q,m,z.w); z.c=y.word; return z",
 "T path(t,x[1..b]):",
 "T   for i=1..b:",
 "T     for j=1..w:",
 "T       e=bit(x[i],j)",
 "T       if t.child[e]==0: t.child[e]=new()",
 "T       t=t.child[e]",
 "T   return t",
 "S for pass=1..2:",
 "S   for i=1..r:",
 "S     for j=1..p:",
 "S       A[i,j]=F[i,j]",
 "S   h=0",
 "S   for j=1..d:",
 "S     i=h+1",
 "S     while i<=r and A[i,j]==0: i=i+1",
 "S     if i>r: continue",
 "S     h=h+1; pivot[pass,j]=1",
 "S     for k=1..p:",
 "S       t=A[h,k]; A[h,k]=A[i,k]; A[i,k]=t",
 "S     t=inverse(A[h,j])",
 "S     for k=1..p:",
 "S       A[h,k]=t*A[h,k]",
 "S     for i=1..r:",
 "S       if i==h: continue",
 "S       t=A[i,j]",
 "S       for k=1..p:",
 "S         A[i,k]=A[i,k]-t*A[h,k]",
 "S   if h!=r: fail",
 "S   if pass==1:",
 "S     for j=1..d:",
 "S       if not pivot[1,j]:",
 "S         r=r+1; F[r,j]=1; F[r,p]=Log(Y[j],F[r])",
 "S for j=1..d:",
 "S   emit(A[j,p])",
 "S halt"]
theorem linked : String.join (rows.map (· ++ "\n")) = source := by decide +kernel
def cell (i : Nat) := price (rows[i-1]?.getD "")
def slice (i j : Nat) := ((rows.drop (i-1)).take (j+1-i)).map price
def sum (i j : Nat) := (slice i j).sum
-- Each phase is a list of indexed opcode slots. The loop driver below
-- separately pays initialization, guard, increment, and the final test.
-- A cost-only front end. Unused punctuation, declarations and destination
-- registers can be overcharged. Each token generates at most one unit.
def flush (acc : List Char) (out : List String) :=
 if acc.isEmpty then out else String.mk acc.reverse :: out
def lex : List Char → List Char → List String → List String
 | [], a, out => (flush a out).reverse
 | x::xs, a, out =>
   if ident x then lex xs (x::a) out else
    let tail := flush a out
    lex xs [] (if x.isWhitespace then tail else String.singleton x :: tail)
def wordsOf (s : String) := lex (s.toList.drop 2) [] []
def op (x : String) : Op :=
 match x with
 | "if" | "while" | "and" | "or" => .branch
 | "repeat" | "break" | "continue" | "halt" | "fail" => .jump
 | "return" => .ret
 | "emit" | "Ch" | "Log" | "receive" | "send" => .io
 | "new" => .alloc
 | "random" => .sample
 | "intern" | "weight" | "bind" | "list" | "path" | "chal" => .call
 | "." | "[" => .select
 | "=" => .store
 | "!" | ">" | "<" | "not" | "mod" | "+" | "-" | "*" | "bit" | "inverse" => .arithmetic
 | ":" => .jump
 | "(" | ")" | "," | ";" | "]" => .silent
 | _ => .load
inductive Phase where | init | test | advance
def compile (phase : Phase) (s : String) : List Op :=
 let ts := wordsOf s
 if ts.head? == some "for" then
   match phase with
   | .init => [.load,.load,.select,.store,.store]
   | .test => [.load,.load,.arithmetic,.branch]
   | .advance => [.load,.load,.arithmetic,.store,.jump]
 else ts.map op

def segment (i j : Nat) := (rows.drop (i-1)).take (j+1-i)
def safe (s : String) := (wordsOf s).length == price s &&
  ((wordsOf s).head? != some "for" || 5 ≤ price s)
theorem allSafe : rows.all safe = true := by decide +kernel
theorem compileBound (ph : Phase) (s : String) (h : s ∈ rows) :
 (compile ph s).length ≤ price s := by
 have h0 := List.all_eq_true.mp allSafe s h
 unfold safe at h0
 simp only [Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq] at h0
 by_cases hx : (wordsOf s).head? = some "for"
 · have hz : 5 ≤ price s := h0.2.resolve_left (by exact fun h => h hx)
   cases ph <;> simp [compile,hx] <;> omega
 · simp [compile,hx,h0.1]

inductive Lines : List String → List Op → Prop where
 | nil : Lines [] []
 | more {s ss os tail} (ph : Phase) :
    List.Sublist os (compile ph s) → Lines ss tail → Lines (s::ss) (os++tail)

theorem linesBound {ss os} (h : Lines ss os) (hs : ∀ s ∈ ss, s ∈ rows) :
 os.length ≤ (ss.map price).sum := by
 induction h with
 | nil => simp
 | @more s ss os tail ph sub _ ih =>
    have a := Nat.le_trans sub.length_le (compileBound ph s (hs s (by simp)))
    have b := ih (fun t ht => hs t (List.mem_cons_of_mem s ht))
    simp only [List.length_append,List.map_cons,List.sum_cons]
    exact Nat.add_le_add a b

inductive Plan where
 | block (i j : Nat)
 | seq (x y : Plan)
 | loop (bound : Nat) (body : Plan)
 | alt (x y : Plan)
def wc : Plan → Nat
 | .block i j => sum i j
 | .seq x y => wc x + wc y
 | .loop n x => n * wc x
 | .alt x y => max (wc x) (wc y)
inductive Run : Plan → Nat → Nat → Prop where
 | block {i j c os} : Lines (segment i j) os → Run (.block i j) c (exec c os)
 | seq {x y a b c} : Run x a b → Run y b c → Run (.seq x y) a c
 | left {x y a b} : Run x a b → Run (.alt x y) a b
 | right {x y a b} : Run y a b → Run (.alt x y) a b
 | exit {n x a} : Run (.loop n x) a a
 | next {n x a b c} : Run x a b → Run (.loop n x) b c → Run (.loop (n+1) x) a c
theorem sound {x a b} (h : Run x a b) : b ≤ a + wc x := by
 induction h with
 | @block i j c os h =>
   have hx := linesBound h (by
     intro s hs
     exact List.mem_of_mem_drop (List.mem_of_mem_take hs))
   exact Nat.le_trans (instrBound os c) (Nat.add_le_add_left hx c)
 | seq _ _ hi hj => simp only [wc]; omega
 | left _ ih | right _ ih => simp only [wc]; omega
 | exit => omega
 | next _ _ hi hj => simp only [wc,Nat.succ_mul] at *; omega
end Audit
