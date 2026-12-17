import Proofs.General.AuxLemmas941

namespace aux_sym_5167.aux_sym_7962.aux_sym_279
open AuxNs5459

section
variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {R : Subalgebra k K}

private theorem alg_hom_complex_eq_lem_8 (φ : aux_sym_7939 R) {a : K} (ha : a ∈ R) :
    φ.val a = (show R →ₐ[k] ℂ from φ) ⟨a, ha⟩ := by
  simp [aux_sym_7939.val, ha]

private theorem aux_eq_lem_2131 (φ : aux_sym_7939 R) {a b : K} (ha : a ∈ R) (hb : b ∈ R) :
    φ.val (a * b) = φ.val a * φ.val b := by
  rw [alg_hom_complex_eq_lem_8 φ (R.mul_mem ha hb), alg_hom_complex_eq_lem_8 φ ha, alg_hom_complex_eq_lem_8 φ hb]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨a, ha⟩ ⟨b, hb⟩

private theorem aux_eq_lem_13522 (φ : aux_sym_7939 R) {a : K} (ha : a ∈ R) (e : ℕ) : φ.val (a ^ e) = φ.val a ^ e := by
  induction e with
  | zero =>
    rw [pow_zero, pow_zero, alg_hom_complex_eq_lem_8 φ R.one_mem]
    exact map_one (show R →ₐ[k] ℂ from φ)
  | succ e ih => rw [pow_succ, aux_eq_lem_2131 φ (R.pow_mem ha e) ha, ih, pow_succ]

private theorem aux_ne_zero_lem_858 (φ : aux_sym_7939 R) {a : K} (ha : a ∈ R) (ha' : a⁻¹ ∈ R) (h0 : a ≠ 0) : φ.val a ≠ 0 := by
  intro h
  have h1 := aux_eq_lem_2131 φ ha ha'
  rw [mul_inv_cancel₀ h0, h, zero_mul] at h1
  rw [alg_hom_complex_eq_lem_8 φ R.one_mem] at h1
  exact one_ne_zero ((map_one (show R →ₐ[k] ℂ from φ)).symm.trans h1)

omit [Algebra k ℂ] in
private theorem aux_lem_5997 {κ : Type} (g : κ → K) (f c : K) (h : AuxNs4911 k g f) :
    AuxNs4911 k (fun j => c * g j) (c * f) := by
  intro O hO
  obtain ⟨j, hj⟩ := h O hO
  exact ⟨j, by rw [map_mul, map_mul]; gcongr⟩

end

theorem aux_lem_21787 : auxDef_5039 := by
  intro aux_sym_7917 hcp k K _ _ _ _ n ξ t Δ Z aux_sym_5944 ι _ g f hg hf hdom
  obtain ⟨-, hrange, aux_sym_6035, aux_sym_1515, aux_sym_398⟩ := hcp k K n ξ t Δ Z aux_sym_5944
  set R := mvpolySubalgebraAevalDef_3 ξ t Δ
  set δ := MvPolynomial.aeval ξ Δ
  have hδ : δ ∈ R := by
    have h1 : δ ∈ Algebra.adjoin k (Set.range ξ) := by
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨Δ, rfl⟩
    exact Algebra.adjoin_mono ((Set.subset_insert _ _).trans (Set.subset_insert _ _)) h1
  have aux_sym_5513 : δ⁻¹ ∈ R := Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have aux_sym_3246 : ∀ᶠ e : ℕ in Filter.atTop, (∃ S : Polynomial (MvPolynomial (Fin n) k), auxDef_7241 ξ t S = δ ^ e * f) ∧
      ∀ i, ∃ S : Polynomial (MvPolynomial (Fin n) k), auxDef_7241 ξ t S = δ ^ e * g i :=
    (aux_sym_398 f hf).and (Filter.eventually_all.2 fun i => aux_sym_398 (g i) (hg i))
  obtain ⟨e, ⟨F, hF⟩, hG⟩ := aux_sym_3246.exists
  choose G hG using hG
  obtain ⟨B, hB⟩ := aux_sym_7917 k K ι n ξ t Δ Z F G aux_sym_5944 (by
    simp only [hF, hG]
    exact aux_lem_5997 g f _ hdom)
  refine ⟨B, fun φ => ?_⟩
  have hp : (φ.aux_sym_317 ξ, φ.val t) ∈ Z.aux_sym_8060 := hrange ▸ ⟨φ, rfl⟩
  have hB' := hB _ hp
  have h_step_47924 : δ ^ e ∈ R := R.pow_mem hδ e
  rw [← (aux_sym_1515 F).2 φ, hF, aux_eq_lem_2131 φ h_step_47924 hf, aux_eq_lem_13522 φ hδ] at hB'
  have h_step_204 : (fun j => aux_sym_636 (aux_sym_4501 (G j)) (φ.aux_sym_317 ξ, φ.val t)) = fun j => φ.val δ ^ e * φ.val (g j) := by
    funext j
    rw [← (aux_sym_1515 (G j)).2 φ, hG, aux_eq_lem_2131 φ h_step_47924 (hg j), aux_eq_lem_13522 φ hδ]
  rw [h_step_204] at hB'
  have aux_sym_8036 : 0 < ‖φ.val δ ^ e‖ ^ 2 := by
    have := aux_ne_zero_lem_858 φ hδ aux_sym_5513 aux_sym_6035
    exact pow_pos (norm_pos_iff.2 (pow_ne_zero _ this)) 2
  have h_step_36865 : aux_sym_1914 (fun j => φ.val δ ^ e * φ.val (g j)) = ‖φ.val δ ^ e‖ ^ 2 * aux_sym_1914 (φ.aux_sym_317 g) := by
    simp only [aux_sym_1914, aux_sym_7939.aux_sym_317, norm_mul, mul_pow, Finset.mul_sum]
  rw [h_step_36865, norm_mul, mul_pow, mul_left_comm] at hB'
  exact le_of_mul_le_mul_left hB' aux_sym_8036

end aux_sym_5167.aux_sym_7962.aux_sym_279
