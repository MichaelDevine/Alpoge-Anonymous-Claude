import Proofs.NumberField.NumberFieldMatrixDet7
import Proofs.NumberField.NumberFieldMvpolyMatrix40

namespace AuxNs4304

open AuxNs2092.K Matrix MvPolynomial Filter Topology

variable {g M : ℕ} {ι : Type} [Fintype ι] {f f' : (Fin g → ℂ) → ι → ℂ} {Λ Λ' : AddSubgroup (Fin g → ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

def auxDef_170 (Ω : Matrix (Fin g) (Fin g) ℂ) : AddSubgroup (Fin g → ℂ) :=
  ((fromCols Ω (1 : Matrix (Fin g) (Fin g) ℂ)).mulVecLin.toAddMonoidHom.comp ((Int.castAddHom ℂ).compLeft _)).range

def linearMapComplexDef_27 (Λ Λ' : AddSubgroup (Fin g → ℂ)) : Prop :=
  ∃ T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ), ∀ v, T v ∈ Λ' ↔ v ∈ Λ

structure AuxNs1173 (f : (Fin g → ℂ) → ι → ℂ) (Λ : AddSubgroup (Fin g → ℂ)) : Prop where
  differentiable : Differentiable ℂ f
  ne_zero : ∀ z, f z ≠ 0
  complex_fld_17 : ∀ z t (c : ℂ), fderiv ℂ f z t = c • f z → t = 0
  fibre : ∀ z w, (∃ c : ℂ, f z = c • f w) ↔ z - w ∈ Λ
  compact : ∃ K, IsCompact K ∧ ∀ z, ∃ w ∈ K, z - w ∈ Λ

def auxDef_8533 (g : ℕ) : ℕ := 2 * ((4 ^ g + 1) * auxDef_10764 g 2).factorial

def numberFieldMatrixDetDef_4 (n : ℕ) (Λ : AddSubgroup (Fin g → ℂ)) : Prop := open SchemeGaloisNs NumberField in
  ∃ (K : AuxStruct297) (_ : NumberField K) (A : AuxNs4256 K) (σ : K →+* ℂ) (U : _) (t : Fin (dim A) → _) (u : _ →+ aux_sym_3628 A σ)
    (Ω N : Matrix (Fin (dim A)) (Fin (dim A)) ℂ) (h : dim A = g), (Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n) ∧
    (∀ (w : AuxNs5604 K) (E : AuxNs79 w), n < E.p → AuxNs6688 A w) ∧ RingHomComplexDerivStruct (U := U) t u ∧ aux_sym_4990 Ω ∧ N.det ≠ 0 ∧
    (∀ z, u (N *ᵥ z) = 0 → z ∈ auxDef_170 Ω) ∧ (∀ z ∈ auxDef_170 Ω, n.factorial • u (N *ᵥ z) = 0) ∧ Λ = h ▸ u.ker

def auxDef_3656 : Prop := ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, ∀ g ≤ n, ∃ S : Finset (AddSubgroup (Fin g → ℂ)),
  S.card ≤ B n ∧ ∀ Λ, numberFieldMatrixDetDef_4 n Λ → ∃ Λ' ∈ S, linearMapComplexDef_27 Λ Λ'

end AuxNs4304
