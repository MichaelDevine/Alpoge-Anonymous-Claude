import Proofs.Measure.MeasureIntermediateFieldMvpoly8

noncomputable section

open Set

namespace aux_sym_5167.aux_sym_7962.Core

open AuxNs5459 (AuxStruct22)
open aux_sym_279 (aux_sym_7939 aux_sym_7939.val)

private lemma mvpoly_aeval_eq_of_subalgebra_lem {K : Type} [Field K] [Algebra ℂ K] {n : ℕ} {R : Subalgebra ℂ K} (u : Fin n → K)
    (hu : ∀ l, u l ∈ R) (P : MvPolynomial (Fin n) ℂ) (φ : aux_sym_7939 R) :
    MvPolynomial.aeval u P ∈ R ∧
      MvPolynomial.eval (fun l => aux_sym_7939.val (u l) φ) P = aux_sym_7939.val (MvPolynomial.aeval u P) φ := by
  set w : Fin n → R := fun l => ⟨u l, hu l⟩
  have hw : MvPolynomial.aeval u P = (MvPolynomial.aeval w P : K) := by
    rw [← Subalgebra.coe_val, MvPolynomial.comp_aeval_apply]
    rfl
  have hmem : MvPolynomial.aeval u P ∈ R := hw ▸ (MvPolynomial.aeval w P).2
  refine ⟨hmem, ?_⟩
  have hφ : ∀ l, aux_sym_7939.val (u l) φ = (show R →ₐ[ℂ] ℂ from φ) (w l) := fun l => by
    simp [aux_sym_7939.val, hu l, w]
  have hP : aux_sym_7939.val (MvPolynomial.aeval u P) φ = (show R →ₐ[ℂ] ℂ from φ) (MvPolynomial.aeval w P) := by
    simp only [aux_sym_7939.val, hmem, ↓reduceDIte]
    congr 1
    exact Subtype.ext hw
  rw [hP, funext hφ, ← MvPolynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply]
  rfl

private lemma aux_sym_380 {K : Type} [Field K] [Algebra ℂ K] {R : Subalgebra ℂ K} (s : K) :
    Continuous (aux_sym_7939.val s : aux_sym_7939 R → ℂ) := by
  have h : Continuous fun φ : aux_sym_7939 R => fun t : K => aux_sym_7939.val t φ := continuous_induced_dom
  exact (continuous_apply s).comp h

private lemma aux_nonempty_lem_40 {K : Type} [Field K] [Algebra ℂ K] {n : ℕ} (u : Fin n → K)
    (hu : IntermediateField.adjoin ℂ (range u) = ⊤) : Nonempty (aux_sym_5167.V.aux_sym_956.AuxNs400 ℂ K) := by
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

theorem aux_lem_5649 : auxDef_9263 := by
  intro E hcf n I Δ hinf
  obtain ⟨K, _, _, u, i, aux_sym_6778, hadj, hΔ, hI⟩ := hcf n I Δ hinf
  obtain ⟨D, hD⟩ := ((E.aux_sym_1170 ℂ K 1).1) ![u i] aux_sym_6778
  let w : Option (Fin n) → K := fun o => o.elim (MvPolynomial.aeval u Δ)⁻¹ u
  obtain ⟨R, U, hU, hw⟩ := E.aux_sym_2615 ℂ K (Option (Fin n)) 1 ![u i] D w (aux_nonempty_lem_40 u hadj) aux_sym_6778 hD
  have hu : ∀ l, u l ∈ R := fun l => hw (some l)
  refine ⟨aux_sym_7939 R, inferInstance, U, fun φ l => aux_sym_7939.val (u l) φ, i, hU.aux_sym_645,
    continuous_pi fun l => aux_sym_380 (u l), fun l => hU.aux_sym_11016 _ (hu l), fun φ => ⟨?_, ?_, ?_⟩⟩
  · rw [hU.proj]
    rfl
  · obtain ⟨hmem, he⟩ := mvpoly_aeval_eq_of_subalgebra_lem u hu Δ φ
    rw [he]
    intro h0
    have hinv : (MvPolynomial.aeval u Δ)⁻¹ ∈ R := hw none
    have hmul := map_mul (show R →ₐ[ℂ] ℂ from φ) ⟨_, hmem⟩ ⟨_, hinv⟩
    have h1 : (⟨_, hmem⟩ : R) * ⟨_, hinv⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hΔ)
    rw [h1, map_one] at hmul
    simp only [aux_sym_7939.val, hmem, ↓reduceDIte] at h0
    rw [h0, zero_mul] at hmul
    exact one_ne_zero hmul
  · intro Q hQ
    obtain ⟨hmem, he⟩ := mvpoly_aeval_eq_of_subalgebra_lem u hu Q φ
    rw [he]
    simp only [aux_sym_7939.val, hmem, ↓reduceDIte]
    have : (⟨_, hmem⟩ : R) = 0 := Subtype.ext (hI Q hQ)
    rw [this]
    exact map_zero (show R →ₐ[ℂ] ℂ from φ)

end aux_sym_5167.aux_sym_7962.Core
