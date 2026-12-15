module
public import Mathlib

@[expose] public section

namespace Arithmetic2.V.SchemeSetting
open Encodable

abbrev SearchProcedure : Type := List (Bool × List ℕ)

namespace SearchProcedure
def val {R : Type} [CommRing R] (x : ℕ → R) (p : SearchProcedure) : R :=
  (p.map fun m => (if m.1 then -1 else 1) * (m.2.map x).prod).sum
def core_arithmetic_prop_lem_12 (p q : SearchProcedure) : SearchProcedure := p ++ q.map fun m => (!m.1, m.2)
def mul (p q : SearchProcedure) : SearchProcedure := p.flatMap fun m => q.map fun m' => (xor m.1 m'.1, m.2 ++ m'.2)
def tendsto_exists_lem (l : ℕ) (p : SearchProcedure) : SearchProcedure := p.flatMap fun m => List.replicate (m.2.count l) (m.1, m.2.erase l)
def sum_eq_lem_42 (p q : List SearchProcedure) : SearchProcedure := (List.zipWith mul p q).flatten
def polynomialRingsDef_22 (p : SearchProcedure) : Bool := p.all fun m =>
  p.countP (fun m' => m'.1 && m'.2.isPerm m.2) == p.countP fun m' => !m'.1 && m'.2.isPerm m.2
def IsAbsLtPred28 (a : ℕ) (L : List ℕ) (p : SearchProcedure) : Bool := p.all fun m => m.2.all fun i => i < a || L.contains i
def polynomialRingsDef_24 (a : ℕ) (p : SearchProcedure) : Bool := p.IsAbsLtPred28 a [] && !p.polynomialRingsDef_22
def coeff_le_lem_2 (N : ℕ) (w : List SearchProcedure) : SearchProcedure := (false, List.replicate w.length N) ::
  w.zipIdx.flatMap fun c => c.1.map fun m => (m.1, m.2.filter (· < N) ++ List.replicate c.2 N)
end SearchProcedure

abbrev PolynomialRingsNs1598 : Type := List ℕ × List ℕ × List SearchProcedure × List (List SearchProcedure) × List (ℕ × ℕ × ℕ)

namespace PolynomialRingsNs1598
variable (C : PolynomialRingsNs1598)
def complex_analytic_eq_lem_98 : List ℕ := C.1 ++ C.2.1
def combinatoricsGraphDef (a N : ℕ) : Bool := C.1.length + a == N && C.2.2.1.length == C.2.1.length &&
  C.2.2.2.1.length == C.2.1.length && C.2.2.2.2.length == N + 1 && C.complex_analytic_eq_lem_98.all (fun i => N < i && C.complex_analytic_eq_lem_98.count i == 1) &&
  C.2.2.1.all (SearchProcedure.IsAbsLtPred28 a C.complex_analytic_eq_lem_98) && C.2.2.2.1.all (fun c => c.all (SearchProcedure.IsAbsLtPred28 a C.complex_analytic_eq_lem_98)) &&
  C.2.2.2.2.all fun t => C.complex_analytic_eq_lem_98.contains t.1 && C.complex_analytic_eq_lem_98.contains t.2.1 && C.complex_analytic_eq_lem_98.contains t.2.2
def polynomialRingsDef_1160 : List SearchProcedure := C.complex_analytic_eq_lem_98.map (fun i => [(false, [i, i + 1]), (true, [])]) ++ C.2.2.1 ++
  (C.2.2.1.zipIdx.flatMap fun r => C.2.2.2.1.zipIdx.map fun c =>
    (SearchProcedure.sum_eq_lem_42 (C.2.1.map fun l => r.1.tendsto_exists_lem l) c.1).core_arithmetic_prop_lem_12 (if r.2 = c.2 then [(false, [])] else [])) ++
  C.2.2.2.2.zipIdx.map fun t => [(false, [t.1.2.1, t.2]), (true, [t.1.1]), (false, [t.1.2.2])]
end PolynomialRingsNs1598

abbrev PolynomialRingsNs1712 : Type := SearchProcedure × List (SearchProcedure × SearchProcedure) × List PolynomialRingsNs1598 × List (SearchProcedure × SearchProcedure) × List (SearchProcedure × List SearchProcedure)

namespace PolynomialRingsNs1712
variable (P : PolynomialRingsNs1712)
def equations (N : ℕ) : List SearchProcedure := P.1 :: P.2.1.zipIdx.map fun d => (d.1.1.mul [(false, [N + 1 + d.2])]).core_arithmetic_prop_lem_12 d.1.2
def polynomialRingsDef_906 : List (List ℕ) := (P.2.2.1.map fun C => C.complex_analytic_eq_lem_98.map (· + 1)).sections
def polynomialRingsDef_1160 : List SearchProcedure := P.2.2.1.flatMap PolynomialRingsNs1598.polynomialRingsDef_1160 ++ P.2.2.2.1.map fun c => c.1.core_arithmetic_prop_lem_12 c.2
def check (a N : ℕ) : Bool := P.1.IsAbsLtPred28 (N + 1) [] && P.2.1.all (fun d => d.1.polynomialRingsDef_24 N && d.2.IsAbsLtPred28 (N + 1) []) &&
  P.2.2.1.all (·.combinatoricsGraphDef a N) && P.2.2.2.1.length == P.polynomialRingsDef_906.length &&
  (P.2.2.2.1.zip P.polynomialRingsDef_906).all (fun c => c.1.1.polynomialRingsDef_24 a && c.1.2.IsAbsLtPred28 a c.2 && c.1.2.all fun m => m.2.any (a ≤ ·)) &&
  P.2.2.2.2.length == P.polynomialRingsDef_1160.length && (P.2.2.2.2.zip P.polynomialRingsDef_1160).all fun q =>
    q.1.1.polynomialRingsDef_24 N && ((q.1.1.mul q.2).core_arithmetic_prop_lem_12 (SearchProcedure.sum_eq_lem_42 q.1.2 (P.equations N))).polynomialRingsDef_22
end PolynomialRingsNs1712

def polynomialRingsDef_118 (i : ℕ × ℕ × List SearchProcedure) (c : List PolynomialRingsNs1712) : Bool :=
  ((SearchProcedure.coeff_le_lem_2 (i.1 + i.2.1) i.2.2).core_arithmetic_prop_lem_12 (c.foldr (fun P q => P.1.mul q) [(false, [])])).polynomialRingsDef_22 &&
    c.all (·.check i.1 (i.1 + i.2.1))
def polynomialRingsDef_86 (i c : ℕ) : Bool :=
  (decode i : Option (ℕ × ℕ × List SearchProcedure)).all fun i => (decode₂ (List PolynomialRingsNs1712) c).any (polynomialRingsDef_118 i)
def IsPolynomialRingsExistsPred194 : Prop := ∀ i, ∃ c, polynomialRingsDef_86 i c = true
def sumDef_120 (h : IsPolynomialRingsExistsPred194) (g : ℕ) : ℕ := ∑ i ∈ Finset.range (g + 1), Nat.find (h i)

def IsMvpolyPolyDerivIffPred : Prop := ∀ p q : SearchProcedure, let ev := SearchProcedure.val (MvPolynomial.X : ℕ → MvPolynomial ℕ ℤ)
  ev (p ++ q) = ev p + ev q ∧ ev (p.core_arithmetic_prop_lem_12 q) = ev p - ev q ∧ ev (p.mul q) = ev p * ev q ∧
    (∀ l, ev (p.tendsto_exists_lem l) = MvPolynomial.pderiv l (ev p)) ∧ (p.polynomialRingsDef_22 = true ↔ ev p = 0) ∧
    (∀ (R : Type) [CommRing R] (x : ℕ → R), p.val x = MvPolynomial.aeval x (ev p)) ∧
    ∀ f : MvPolynomial ℕ ℤ, ∃ r : SearchProcedure, ev r = f ∧ r.length = ∑ m ∈ f.support, (f.coeff m).natAbs ∧
      ∀ m ∈ r, (m.2 : Multiset ℕ).toFinsupp ∈ f.support
def IsPolynomialRingsEqPred100 : Prop := Primrec₂ polynomialRingsDef_86
def IsComputableEqPred120 : Prop := IsPolynomialRingsEqPred100 → ∀ h, Computable (sumDef_120 h)

end Arithmetic2.V.SchemeSetting
