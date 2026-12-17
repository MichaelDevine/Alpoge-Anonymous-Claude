module
public import Mathlib

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956
open Encodable

abbrev AuxNs44 : Type := List (Bool × List ℕ)

namespace AuxNs44
def val {R : Type} [CommRing R] (x : ℕ → R) (p : AuxNs44) : R :=
  (p.map fun m => (if m.1 then -1 else 1) * (m.2.map x).prod).sum
def aux_sym_60 (p q : AuxNs44) : AuxNs44 := p ++ q.map fun m => (!m.1, m.2)
def mul (p q : AuxNs44) : AuxNs44 := p.flatMap fun m => q.map fun m' => (xor m.1 m'.1, m.2 ++ m'.2)
def aux_decl_81 (l : ℕ) (p : AuxNs44) : AuxNs44 := p.flatMap fun m => List.replicate (m.2.count l) (m.1, m.2.erase l)
def aux_decl_262 (p q : List AuxNs44) : AuxNs44 := (List.zipWith mul p q).flatten
def auxDef_130 (p : AuxNs44) : Bool := p.all fun m =>
  p.countP (fun m' => m'.1 && m'.2.isPerm m.2) == p.countP fun m' => !m'.1 && m'.2.isPerm m.2
def listDef_72 (a : ℕ) (L : List ℕ) (p : AuxNs44) : Bool := p.all fun m => m.2.all fun i => i < a || L.contains i
def auxDef_159 (a : ℕ) (p : AuxNs44) : Bool := p.listDef_72 a [] && !p.auxDef_130
def aux_decl_332 (N : ℕ) (w : List AuxNs44) : AuxNs44 := (false, List.replicate w.length N) ::
  w.zipIdx.flatMap fun c => c.1.map fun m => (m.1, m.2.filter (· < N) ++ List.replicate c.2 N)
end AuxNs44

abbrev AuxNs4737 : Type := List ℕ × List ℕ × List AuxNs44 × List (List AuxNs44) × List (ℕ × ℕ × ℕ)

namespace AuxNs4737
variable (C : AuxNs4737)
def aux_sym_1281 : List ℕ := C.1 ++ C.2.1
def aux_sym_16 (a N : ℕ) : Bool := C.1.length + a == N && C.2.2.1.length == C.2.1.length &&
  C.2.2.2.1.length == C.2.1.length && C.2.2.2.2.length == N + 1 && C.aux_sym_1281.all (fun i => N < i && C.aux_sym_1281.count i == 1) &&
  C.2.2.1.all (AuxNs44.listDef_72 a C.aux_sym_1281) && C.2.2.2.1.all (fun c => c.all (AuxNs44.listDef_72 a C.aux_sym_1281)) &&
  C.2.2.2.2.all fun t => C.aux_sym_1281.contains t.1 && C.aux_sym_1281.contains t.2.1 && C.aux_sym_1281.contains t.2.2
def listDef_88 : List AuxNs44 := C.aux_sym_1281.map (fun i => [(false, [i, i + 1]), (true, [])]) ++ C.2.2.1 ++
  (C.2.2.1.zipIdx.flatMap fun r => C.2.2.2.1.zipIdx.map fun c =>
    (AuxNs44.aux_decl_262 (C.2.1.map fun l => r.1.aux_decl_81 l) c.1).aux_sym_60 (if r.2 = c.2 then [(false, [])] else [])) ++
  C.2.2.2.2.zipIdx.map fun t => [(false, [t.1.2.1, t.2]), (true, [t.1.1]), (false, [t.1.2.2])]
end AuxNs4737

abbrev AuxNs5049 : Type := AuxNs44 × List (AuxNs44 × AuxNs44) × List AuxNs4737 × List (AuxNs44 × AuxNs44) × List (AuxNs44 × List AuxNs44)

namespace AuxNs5049
variable (P : AuxNs5049)
def equations (N : ℕ) : List AuxNs44 := P.1 :: P.2.1.zipIdx.map fun d => (d.1.1.mul [(false, [N + 1 + d.2])]).aux_sym_60 d.1.2
def auxDef_10059 : List (List ℕ) := (P.2.2.1.map fun C => C.aux_sym_1281.map (· + 1)).sections
def listDef_88 : List AuxNs44 := P.2.2.1.flatMap AuxNs4737.listDef_88 ++ P.2.2.2.1.map fun c => c.1.aux_sym_60 c.2
def check (a N : ℕ) : Bool := P.1.listDef_72 (N + 1) [] && P.2.1.all (fun d => d.1.auxDef_159 N && d.2.listDef_72 (N + 1) []) &&
  P.2.2.1.all (·.aux_sym_16 a N) && P.2.2.2.1.length == P.auxDef_10059.length &&
  (P.2.2.2.1.zip P.auxDef_10059).all (fun c => c.1.1.auxDef_159 a && c.1.2.listDef_72 a c.2 && c.1.2.all fun m => m.2.any (a ≤ ·)) &&
  P.2.2.2.2.length == P.listDef_88.length && (P.2.2.2.2.zip P.listDef_88).all fun q =>
    q.1.1.auxDef_159 N && ((q.1.1.mul q.2).aux_sym_60 (AuxNs44.aux_decl_262 q.1.2 (P.equations N))).auxDef_130
end AuxNs5049

def listDef_16 (i : ℕ × ℕ × List AuxNs44) (c : List AuxNs5049) : Bool :=
  ((AuxNs44.aux_decl_332 (i.1 + i.2.1) i.2.2).aux_sym_60 (c.foldr (fun P q => P.1.mul q) [(false, [])])).auxDef_130 &&
    c.all (·.check i.1 (i.1 + i.2.1))
def listOptionDef (i c : ℕ) : Bool :=
  (decode i : Option (ℕ × ℕ × List AuxNs44)).all fun i => (decode₂ (List AuxNs5049) c).any (listDef_16 i)
def auxDef_5887 : Prop := ∀ i, ∃ c, listOptionDef i c = true
def finsetSumDef_18 (h : auxDef_5887) (g : ℕ) : ℕ := ∑ i ∈ Finset.range (g + 1), Nat.find (h i)

def mvpolyCoeffMultisetDef : Prop := ∀ p q : AuxNs44, let ev := AuxNs44.val (MvPolynomial.X : ℕ → MvPolynomial ℕ ℤ)
  ev (p ++ q) = ev p + ev q ∧ ev (p.aux_sym_60 q) = ev p - ev q ∧ ev (p.mul q) = ev p * ev q ∧
    (∀ l, ev (p.aux_decl_81 l) = MvPolynomial.pderiv l (ev p)) ∧ (p.auxDef_130 = true ↔ ev p = 0) ∧
    (∀ (R : Type) [CommRing R] (x : ℕ → R), p.val x = MvPolynomial.aeval x (ev p)) ∧
    ∀ f : MvPolynomial ℕ ℤ, ∃ r : AuxNs44, ev r = f ∧ r.length = ∑ m ∈ f.support, (f.coeff m).natAbs ∧
      ∀ m ∈ r, (m.2 : Multiset ℕ).toFinsupp ∈ f.support
def computableDef_18 : Prop := Primrec₂ listOptionDef
def computableDef_150 : Prop := computableDef_18 → ∀ h, Computable (finsetSumDef_18 h)

end aux_sym_5167.V.aux_sym_956
