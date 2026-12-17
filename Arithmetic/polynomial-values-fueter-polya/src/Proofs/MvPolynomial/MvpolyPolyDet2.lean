import Proofs.MvPolynomial.MvpolyPolyFinset24

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs3954
open MvPolynomial aux_sym_5167.AuxNs288.AuxNs4518 aux_sym_5167.AuxNs288.AuxNs3840
open scoped Polynomial

def aux_decl_645 (s t : ℝ) : Set (ℝ × ℝ) :=
  {z | ∃ r θ : ℝ, 0 ≤ r ∧ s ≤ θ ∧ θ ≤ t ∧ z = (r * Real.cos θ, r * Real.sin θ)}

def DegreeTwoInternal : Prop := ∀ (s t : ℝ) (f : MvPolynomial (Fin 2) ℝ), s < t →
  Set.BijOn (fun z : ℤ × ℤ => eval ![(z.1 : ℝ), (z.2 : ℝ)] f) {z | ((z.1 : ℝ), (z.2 : ℝ)) ∈ aux_decl_645 s t}
    (Set.range (Nat.cast : ℕ → ℝ)) → f.totalDegree = 2

structure AuxStruct203 where
  (a b c d : ℤ)
  α : ℝ
  det : a * d - b * c = 1 ∨ a * d - b * c = -1
  pos : 0 < α

def AuxStruct203.set (p : AuxStruct203) : Set (ℚ × ℚ) := {z | (p.a * z.1 + p.b * z.2, p.c * z.1 + p.d * z.2) ∈ auxDef_2651 p.α}

def AuxNs4072 (S : Set (ℚ × ℚ)) : Prop := ∃ P : List AuxStruct203, P ≠ [] ∧ ∀ z, z ∈ S ↔ ∃ p ∈ P, z ∈ p.set

def auxDef_6045 (f : aux_sym_3199) (S : Set (ℚ × ℚ)) : Prop :=
  Set.BijOn (val f) {z | ((z.1 : ℚ), (z.2 : ℚ)) ∈ S} (Set.range (Nat.cast : ℕ → ℚ))

def AuxNs200 : Prop := ∀ s t : ℝ, s < t → AuxNs4072 {z | ((z.1 : ℝ), (z.2 : ℝ)) ∈ aux_decl_645 s t}

def mvpolyDef_274 : Prop := ∀ (f : aux_sym_3199) (S : Set (ℚ × ℚ)), AuxNs4072 S → auxDef_6045 f S → 3 ≤ f.totalDegree → auxDef_10555 f S

def auxDef_13017 : Prop :=
  auxDef_6153 → auxDef_181 → mvpolyDef_169 → AuxNs465 → auxDef_12494 → auxDef_9652 → auxDef_12867 → mvpolyDef_274

def polyFinsetEvalDef_2 : Prop := ∀ (f : aux_sym_3199) (S : Set (ℚ × ℚ)), AuxNs4072 S → auxDef_6045 f S → auxDef_10555 f S →
  ∃ (L : Finset (ℚ[X] × ℚ[X])) (n₀ : ℕ), ∀ n : ℕ, n₀ ≤ n → ∃ l ∈ L, ∃ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ∧
    val f z = n ∧ (l.1.eval (n : ℚ), l.2.eval (n : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ))

def auxDef_7522 : Prop := polyFinsetCardDef_2 → polyFinsetEvalDef_2

def mvpolyDef_314 : Prop := ∀ (f : aux_sym_3199) (S : Set (ℚ × ℚ)), AuxNs4072 S → auxDef_6045 f S → f.totalDegree = 2

def auxDef_11234 : Prop := polyFinsetEvalDef_6 → mvpolyDef_274 → polyFinsetEvalDef_2 → mvpolyDef_314

def auxDef_7356 : Prop := AuxNs200 → mvpolyDef_314 → DegreeTwoInternal

end aux_sym_5167.AuxNs288.AuxNs3954
