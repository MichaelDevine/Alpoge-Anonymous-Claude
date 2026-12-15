import Proofs.PolynomialRings.MilnorWoodComp

noncomputable section

open Set

namespace Arithmetic2.MilnorWood.Core

open Hyperbolic (Space2)
open MatrixLinearNs110 (PolynomialRingsNs1702 PolynomialRingsNs1702.val)

private lemma mvpoly_poly_mem_lem_148 {K : Type} [Field K] [Algebra ℂ K] {n : ℕ} {R : Subalgebra ℂ K} (u : Fin n → K)
    (hu : ∀ l, u l ∈ R) (P : MvPolynomial (Fin n) ℂ) (φ : PolynomialRingsNs1702 R) :
    MvPolynomial.aeval u P ∈ R ∧
      MvPolynomial.eval (fun l => PolynomialRingsNs1702.val (u l) φ) P = PolynomialRingsNs1702.val (MvPolynomial.aeval u P) φ := by
  set w : Fin n → R := fun l => ⟨u l, hu l⟩
  have hw : MvPolynomial.aeval u P = (MvPolynomial.aeval w P : K) := by
    rw [← Subalgebra.coe_val, MvPolynomial.comp_aeval_apply]
    rfl
  have hmem : MvPolynomial.aeval u P ∈ R := hw ▸ (MvPolynomial.aeval w P).2
  refine ⟨hmem, ?_⟩
  have hφ : ∀ l, PolynomialRingsNs1702.val (u l) φ = (show R →ₐ[ℂ] ℂ from φ) (w l) := fun l => by
    simp [PolynomialRingsNs1702.val, hu l, w]
  have hP : PolynomialRingsNs1702.val (MvPolynomial.aeval u P) φ = (show R →ₐ[ℂ] ℂ from φ) (MvPolynomial.aeval w P) := by
    simp only [PolynomialRingsNs1702.val, hmem, ↓reduceDIte]
    congr 1
    exact Subtype.ext hw
  rw [hP, funext hφ, ← MvPolynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply]
  rfl

private lemma convex_measure_eq_of_cont_lem_2 {K : Type} [Field K] [Algebra ℂ K] {R : Subalgebra ℂ K} (s : K) :
    Continuous (PolynomialRingsNs1702.val s : PolynomialRingsNs1702 R → ℂ) := by
  have h : Continuous fun φ : PolynomialRingsNs1702 R => fun t : K => PolynomialRingsNs1702.val t φ := continuous_induced_dom
  exact (continuous_apply s).comp h

private lemma artin_galois_nonempty_lem_14 {K : Type} [Field K] [Algebra ℂ K] {n : ℕ} (u : Fin n → K)
    (hu : IntermediateField.adjoin ℂ (range u) = ⊤) : Nonempty (Arithmetic2.V.SchemeSetting.ArtinGaloisNs80 ℂ K) := by
  classical
  let v : Fin n → K := fun j => if u j = 0 then 1 else u j
  refine ⟨⟨n, Fin.cons 1 v, rfl, ?_, ?_⟩⟩
  · intro b
    refine Fin.cases one_ne_zero (fun j => ?_) b
    simp only [Fin.cons_succ, v]
    split_ifs with h
    · exact one_ne_zero
    · exact h
  · refine eq_top_iff.2 (hu ▸ IntermediateField.adjoin_le_iff.2 ?_)
    rintro _ ⟨j, rfl⟩
    by_cases h : u j = 0
    · rw [h]
      exact zero_mem _
    · apply IntermediateField.subset_adjoin
      exact ⟨j.succ, by simp [v, h]⟩

theorem artin_galois_eq_lem_1752 : IsPolynomialRingsEqPred1082 := by
  intro E hcf n I Δ hinf
  obtain ⟨K, _, _, u, i, matrix_linear_mem_lem_1702, hadj, hΔ, hI⟩ := hcf n I Δ hinf
  obtain ⟨D, hD⟩ := ((E.val_fld_500 ℂ K 1).1) ![u i] matrix_linear_mem_lem_1702
  let w : Option (Fin n) → K := fun o => o.elim (MvPolynomial.aeval u Δ)⁻¹ u
  obtain ⟨R, U, hU, hw⟩ := E.core_arithmetic_eq_lem_5708 ℂ K (Option (Fin n)) 1 ![u i] D w (artin_galois_nonempty_lem_14 u hadj) matrix_linear_mem_lem_1702 hD
  have hu : ∀ l, u l ∈ R := fun l => hw (some l)
  refine ⟨PolynomialRingsNs1702 R, inferInstance, U, fun φ l => PolynomialRingsNs1702.val (u l) φ, i, hU.core_arithmetic_prop_lem_162,
    continuous_pi fun l => convex_measure_eq_of_cont_lem_2 (u l), fun l => hU.matrix_linear_prop_of_norm_lem_16 _ (hu l), fun φ => ⟨?_, ?_, ?_⟩⟩
  · rw [hU.proj]
    rfl
  · obtain ⟨hmem, he⟩ := mvpoly_poly_mem_lem_148 u hu Δ φ
    rw [he]
    intro h0
    have hinv : (MvPolynomial.aeval u Δ)⁻¹ ∈ R := hw none
    have hmul := map_mul (show R →ₐ[ℂ] ℂ from φ) ⟨_, hmem⟩ ⟨_, hinv⟩
    have h1 : (⟨_, hmem⟩ : R) * ⟨_, hinv⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hΔ)
    rw [h1, map_one] at hmul
    simp only [PolynomialRingsNs1702.val, hmem, ↓reduceDIte] at h0
    rw [h0, zero_mul] at hmul
    exact one_ne_zero hmul
  · intro Q hQ
    obtain ⟨hmem, he⟩ := mvpoly_poly_mem_lem_148 u hu Q φ
    rw [he]
    simp only [PolynomialRingsNs1702.val, hmem, ↓reduceDIte]
    have : (⟨_, hmem⟩ : R) = 0 := Subtype.ext (hI Q hQ)
    rw [this]
    exact map_zero (show R →ₐ[ℂ] ℂ from φ)

end Arithmetic2.MilnorWood.Core
