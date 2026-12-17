module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix23
public import Proofs.NumberField.NumberFieldMvpolyMatrixIff2
public import Proofs.Weierstrass.WeierstrassValuationMvpoly2
public import Proofs.NumberField.NumberFieldMvpolyPoly74
public import Proofs.Topology.ComplexFilter
public import Proofs.Matrix.MatrixDetZmodEqZero3
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrixEq6
public import Proofs.Weierstrass.WeierstrassNumberFieldPolyNeZero3
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix25

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

private lemma det_eq_lem_14 {p : ℕ} (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have h := (Int.castRingHom (ZMod p)).map_det g.1
  rw [g.2, map_one] at h
  exact h.symm

private lemma eq_of_matrix_det_lem_69 {p : ℕ} {ε : ZMod p} (hε : ε = 1 ∨ ε = -1)
    {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (hM : M.det = 1) : (ε • M)⁻¹ = ε • M⁻¹ := by
  have hu : IsUnit M.det := by rw [hM]; exact isUnit_one
  have h_step_13664 : ε * ε = 1 := by rcases hε with rfl | rfl <;> ring
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h_step_13664, one_smul, Matrix.nonsing_inv_mul _ hu]

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem alg_hom_zmod_le_of_weierstrass_lem
    (h_step_8035 : matrixZmodDef_19) (h_step_25124 : zmodComplexDef_3) (h_step_30533 : ringHomZmodComplexDef) (aux_sym_7253 : zmodDef_293)
    (h_step_18403 : zmodComplexDef_18) (h_step_19722 : mvpolyPolyRingHomDef) (h_step_8352 : matrixZmodFinsetDef) (h_step_40867 : complexDef_569)
    (h_step_23508 : complexDef_539) (aux_sym_5952 : auxDef_3268) (h_step_23143 : valuationMvpolyPolyDef_2) (h_step_8187 : polyIdealAlgHomDef_3)
    (h_step_22712 : polyIdealAlgHomDef) (h_step_21208 : mvpolyIdealAlgHomDef_6)
    {W₁ W₂ : WeierstrassCurve F} (hΔ₁ : W₁.Δ ≠ 0) (h_step_12010 : W₂.Δ ≠ 0) {p : ℕ} [Fact p.Prime]
    (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P₁ : aux_decl_720 F L W₁ p ι ζ)
    (P₂ : aux_decl_720 F L W₂ p ι ζ) {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → aux_sym_540 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → aux_sym_540 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : AuxNs1031 t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ρ : L) (hρ : ι ρ = R ψ P₁.τ P₂.τ)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)} (hwv : algHomComapDef_4 w v)
    (h_step_35262 : aux_sym_7900 v (6 * p : F) = 0)
    (h₁ : 0 < -aux_sym_7900 v (aux_sym_4971 W₁) ∧ -aux_sym_7900 v (aux_sym_4971 W₁) < p)
    (h₂ : 0 < -aux_sym_7900 v (aux_sym_4971 W₂) ∧ -aux_sym_7900 v (aux_sym_4971 W₂) < p)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra L Ω] (ν : AddValuation Ω (WithTop ℝ))
    (hν : ∀ y : L, y ≠ 0 → ν (algebraMap L Ω y) = ((aux_sym_7900 w y : ℝ) : WithTop ℝ))
    (κ : aux_sym_540 p →+* L) (hκ : ∀ z, ι (κ z) = z) (Λ : ℝ) :
    ∃ Λ' : ℝ, ∀ (x₁ x₂ : Ω) (g₁ g₂ : SL(2, ℤ)),
      ν x₁ = (((auxDef_3039 (F := F) w : ℝ) * (-aux_sym_7900 v (aux_sym_4971 W₁) : ℤ) / p : ℝ) :
        WithTop ℝ) →
      ν x₂ = (((auxDef_3039 (F := F) w : ℝ) * (-aux_sym_7900 v (aux_sym_4971 W₂) : ℤ) / p : ℝ) :
        WithTop ℝ) →
      AuxNs1099 P₁.e ν κ x₁ g₁ Λ' → AuxNs1099 P₂.e ν κ x₂ g₂ Λ' →
      ∃ D₀ : ℕ, ∀ D, D₀ ≤ D → ((Λ : ℝ) : WithTop ℝ) ≤
        ν (algebraMap L Ω ((n : L) * ρ) * x₁ ^ A * x₂ ^ A -
          ringHomPrimeFinsetDef ((algebraMap L Ω).comp κ) (fun a b' => ∑ i, ∑ i',
            m (g₂.1.map ((↑) : ℤ → ZMod p) * ψ * (g₁.1.map ((↑) : ℤ → ZMod p))⁻¹) i i' *
              β i a * β i' b') x₁ x₂ D) := by
  obtain ⟨c, -, hc⟩ := aux_lem_18593
  obtain ⟨h_step_30574, hB₁⟩ := zmod_eq_of_weierstrass_ring_hom_lem h_step_25124 h_step_8352 hΔ₁ hp P₁ h_step_35262 h₁.1 ν hν
    κ ((auxDef_3039 (F := F) w : ℝ) * (-aux_sym_7900 v (aux_sym_4971 W₁) : ℤ) / p)
  obtain ⟨h_step_12307, hB₂⟩ := zmod_eq_of_weierstrass_ring_hom_lem h_step_25124 h_step_8352 h_step_12010 hp P₂ h_step_35262 h₂.1 ν hν
    κ ((auxDef_3039 (F := F) w : ℝ) * (-aux_sym_7900 v (aux_sym_4971 W₂) : ℤ) / p)
  obtain ⟨h_step_35992, hJt⟩ := alg_hom_zmod_le_of_weierstrass_lem_2 h_step_8035 h_step_25124 aux_sym_5952 h_step_21208 hΔ₁ h_step_12010 hp P₁ P₂ hR ψ hψ ρ hρ hwv
    h_step_35262 h₁ h₂ ν hν κ hκ hc (max Λ (max h_step_30574 h_step_12307))
  obtain ⟨Λ₁, hJ₁⟩ := alg_hom_finset_le_of_weierstrass_lem h_step_25124 aux_sym_7253 h_step_18403 aux_sym_5952 hΔ₁ hp P₁ hwv h_step_35262 h₁ ν hν κ hc h_step_35992
  obtain ⟨Λ₂, h_step_18401⟩ := alg_hom_finset_le_of_weierstrass_lem h_step_25124 aux_sym_7253 h_step_18403 aux_sym_5952 h_step_12010 hp P₂ hwv h_step_35262 h₂ ν hν κ hc h_step_35992
  refine ⟨max (max Λ₁ Λ₂) (max h_step_30574 h_step_12307), fun x₁ x₂ g₁ g₂ hx₁ hx₂ hm₁ hm₂ => ?_⟩
  obtain ⟨k₁, k₂, hk₁, hk₂, D₀, hD⟩ := hJt x₁ x₂ hx₁ hx₂
    (hJ₁ x₁ g₁ hx₁ (hm₁.mono (le_trans (le_max_left _ _) (le_max_left _ _))))
    (h_step_18401 x₂ g₂ hx₂ (hm₂.mono (le_trans (le_max_right _ _) (le_max_left _ _))))
  obtain ⟨ε₁, hε₁, he₁⟩ := hB₁ x₁ g₁ k₁ hx₁
    (hm₁.mono (le_trans (le_max_left _ _) (le_max_right _ _)))
    (hk₁.mono (le_trans (le_max_left _ _) (le_max_right _ _)))
  obtain ⟨ε₂, hε₂, he₂⟩ := hB₂ x₂ g₂ k₂ hx₂
    (hm₂.mono (le_trans (le_max_right _ _) (le_max_right _ _)))
    (hk₂.mono (le_trans (le_max_right _ _) (le_max_right _ _)))
  set G₁ := g₁.1.map ((↑) : ℤ → ZMod p) with hG₁
  set G₂ := g₂.1.map ((↑) : ℤ → ZMod p) with hG₂
  have hψ' : (G₂ * ψ * G₁⁻¹).det = t := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, hG₁, hG₂, det_eq_lem_14,
      det_eq_lem_14, Ring.inverse_one, hψ, one_mul, mul_one]
  have h_step_47478 : k₂.1.map ((↑) : ℤ → ZMod p) * ψ * (k₁.1.map ((↑) : ℤ → ZMod p))⁻¹ =
      G₂ * ψ * G₁⁻¹ ∨
      k₂.1.map ((↑) : ℤ → ZMod p) * ψ * (k₁.1.map ((↑) : ℤ → ZMod p))⁻¹ = -(G₂ * ψ * G₁⁻¹) := by
    rw [he₁, he₂, eq_of_matrix_det_lem_69 (M := G₁) hε₁ (det_eq_lem_14 g₁)]
    rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl
    · left
      simp
    · right
      simp
    · right
      simp
    · left
      simp
  refine ⟨D₀, fun D h_step_19176 => le_trans (WithTop.coe_le_coe.2 (le_max_left Λ (max h_step_30574 h_step_12307))) ?_⟩
  have hΛ := hD D h_step_19176
  rcases h_step_47478 with h_step_47478 | h_step_47478
  · rwa [h_step_47478] at hΛ
  · rw [h_step_47478] at hΛ
    simpa only [hR.sum_eq_of_matrix_det_lem_6 hψ'] using hΛ

end AuxNs3019
