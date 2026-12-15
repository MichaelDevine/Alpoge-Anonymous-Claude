import Proofs.PolynomialRings.ArtinGaloisNs2148Flat

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148

namespace ArtinGaloisNs2770

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem ideal_abs_exists_lem_18 (P : Place k F) : P.nat_deg_exists_lem (0 : F) = 0 := by
  have h_closed_hyp_32 : {n : ℕ | ∃ h : (0 : F) ∈ P.R,
      (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = Set.univ := by
    ext n
    exact ⟨fun _ => trivial, fun _ => ⟨P.R.zero_mem, Ideal.zero_mem _⟩⟩
  have hn : P.IsIdealAbsExistsPred6 0 = 0 := by
    unfold Place.IsIdealAbsExistsPred6
    rw [h_closed_hyp_32]
    exact Nat.sSup_of_not_bddAbove not_bddAbove_univ
  simp [Place.nat_deg_exists_lem, P.R.zero_mem, hn]

theorem artin_galois_ne_lem_116 [MatrixLinearNs232 k F] (hL : LinearRecurrenceNs64) (P : Place k F) {z : F}
    (hz : P.nat_deg_exists_lem z = 1) (c : k) : z ≠ algebraMap k F c := by
  rintro rfl
  by_cases hc : c = 0
  · subst hc
    rw [map_zero, ideal_abs_exists_lem_18] at hz
    exact absurd hz (by norm_num)
  · rw [hL.val_fld_270 k F P c hc] at hz
    exact absurd hz (by norm_num)

theorem artin_galois_ne_zero_lem_548 [MatrixLinearNs232 k F] (hL : LinearRecurrenceNs64) (X : Frame k F) (P : Place k F)
    {z : F} (hz : P.nat_deg_exists_lem z = 1) : X.D z ≠ 0 := by
  intro h0
  obtain ⟨D', hD'⟩ := hL.val_fld_2444 k F z (artin_galois_ne_lem_116 hL P hz)
  have hD := hL.val_fld_2134 k F D' X.D z hD'
  rw [h0, zero_smul] at hD
  have := X.hD
  rw [hD] at this
  simp at this

def coreArithmeticDef_2374 (j : F ≃ₐ[k] F) (D : Derivation k F F) : Derivation k F F :=
  Derivation.mk' (j.toLinearMap ∘ₗ D.toLinearMap ∘ₗ j.symm.toLinearMap) fun a b => by
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgEquiv.toLinearMap_apply,
      Derivation.coeFn_coe, map_mul]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    rfl

theorem core_arithmetic_eq_lem_11412 (j : F ≃ₐ[k] F) (D : Derivation k F F) (f : F) :
    coreArithmeticDef_2374 j D f = j (D (j.symm f)) := rfl

theorem artin_galois_eq_lem_7462 [MatrixLinearNs232 k F] (hL : LinearRecurrenceNs64) (X : Frame k F) (j : F ≃ₐ[k] F) (f : F) :
    X.D (j f) = X.D (j X.x) * j (X.D f) := by
  have h1 : coreArithmeticDef_2374 j X.D (j X.x) = 1 := by
    rw [core_arithmetic_eq_lem_11412, AlgEquiv.symm_apply_apply, X.hD, map_one]
  have hD := hL.val_fld_2134 k F (coreArithmeticDef_2374 j X.D) X.D (j X.x) h1
  conv_lhs => rw [hD]
  rw [Derivation.smul_apply, core_arithmetic_eq_lem_11412, AlgEquiv.symm_apply_apply, smul_eq_mul]

theorem artin_galois_ne_zero_lem_514 [MatrixLinearNs232 k F] (hL : LinearRecurrenceNs64) (X : Frame k F) (j : F ≃ₐ[k] F) :
    X.D (j X.x) ≠ 0 := by
  intro h0
  have h := artin_galois_eq_lem_7462 hL X j (j.symm X.x)
  rw [AlgEquiv.apply_symm_apply, X.hD, h0, zero_mul] at h
  exact one_ne_zero h

theorem artin_galois_mem_lem_1010 [MatrixLinearNs232 k F] (hL : LinearRecurrenceNs64) (X : Frame k F) (j : F ≃ₐ[k] F) {q : F}
    (hq : q ∈ X.R 2 0) : j q * X.D (j X.x) ^ 2 ∈ X.R 2 0 := by
  unfold Frame.R at hq ⊢
  rw [hL.val_fld_2362] at hq ⊢
  intro Q
  let ψ : CoreArithmeticValuesNs2 k F F := ⟨j.symm.toRingEquiv, RingEquiv.refl k, fun c => by simp⟩
  set P := Q.convex_measure_le_lem_14 ψ
  have h_step_hyp_30152 : ∀ g, Q.nat_deg_exists_lem g = P.nat_deg_exists_lem (j.symm g) := fun g =>
    ((hL.val_fld_4910 k F F ψ Q g).1).symm
  obtain ⟨z, hz⟩ := hL.val_fld_3306 k F P
  have hz' : Q.nat_deg_exists_lem (j z) = 1 := by rw [h_step_hyp_30152, AlgEquiv.symm_apply_apply, hz]
  have h_step_hyp_35326 := hL.val_fld_2682 k F X Q (j z) hz'
  have hKP := hL.val_fld_2682 k F X P z hz
  set c := X.D (j X.x)
  have hc0 : c ≠ 0 := artin_galois_ne_zero_lem_514 hL X j
  set u := j.symm c with hu
  have hu0 : u ≠ 0 := by simpa [hu] using hc0
  have hDz := artin_galois_ne_zero_lem_548 hL X P hz
  have h_ideal_hyp_104 := hq P
  by_cases polynomial_rings_eq_lem_1442 : q = 0
  · left
    simp [polynomial_rings_eq_lem_1442]
  right
  have e1 : Q.nat_deg_exists_lem (X.D (j z)) = P.nat_deg_exists_lem u + P.nat_deg_exists_lem (X.D z) := by
    rw [artin_galois_eq_lem_7462 hL X j z, h_step_hyp_30152, map_mul, AlgEquiv.symm_apply_apply,
      hL.val_eq_lem_308 k F P _ _ hu0 hDz]
  have e2 : Q.nat_deg_exists_lem (j q * c ^ 2) = P.nat_deg_exists_lem q + 2 * P.nat_deg_exists_lem u := by
    rw [h_step_hyp_30152, map_mul, map_pow, AlgEquiv.symm_apply_apply, pow_two,
      hL.val_eq_lem_308 k F P _ _ polynomial_rings_eq_lem_1442 (mul_ne_zero hu0 hu0), hL.val_eq_lem_308 k F P _ _ hu0 hu0]
    ring
  rcases h_ideal_hyp_104 with h | h
  · exact absurd h polynomial_rings_eq_lem_1442
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, add_zero] at h ⊢
  rw [e2]
  rw [hKP] at h
  rw [h_step_hyp_35326, e1]
  linarith

theorem artin_galois_eq_lem_2658 [MatrixLinearNs232 k F] (hL : LinearRecurrenceNs64) (hP : MatrixLinearStruct8) (X : Frame k F) (hV : IsMatrixLinearEqZeroPred32 X)
    (j : F ≃ₐ[k] F) {q : F} (hq : q ∈ X.R 2 0) : j q * X.D (j X.x) ^ 2 = q := by
  obtain ⟨-, θ, matrix_linear_exists_of_surj_lem, -, -, hlast⟩ := hP k F X
  have hq' := artin_galois_mem_lem_1010 hL X j hq
  have hθ : ∀ d : Derivation ℤ k k,
      θ d ⟨j q * X.D (j X.x) ^ 2, hq'⟩ = θ d ⟨q, hq⟩ := fun d =>
    hlast j.toRingEquiv (RingEquiv.refl k) (fun c => by simp) d d (fun c => rfl) ⟨q, hq⟩
      ⟨j q * X.D (j X.x) ^ 2, hq'⟩ rfl
  have hsub := Submodule.sub_mem _ hq' hq
  have h0 := hV _ hsub fun d a ha => by
    rw [matrix_linear_exists_of_surj_lem d a ha ⟨_, hsub⟩]
    have : (⟨j q * X.D (j X.x) ^ 2 - q, hsub⟩ : X.R 2 0) =
        ⟨j q * X.D (j X.x) ^ 2, hq'⟩ - ⟨q, hq⟩ := rfl
    rw [this, map_sub, hθ, sub_self]
  exact sub_eq_zero.mp h0

end ArtinGaloisNs2770

open ArtinGaloisNs2770 in
theorem artin_galois_ne_zero_lem_850 : IsPolynomialRingsEqPred684 := by
  intro hL hP k F _ _ _ _ X hg hV j
  have norm_le_lem_26 : X.D (j X.x) ^ 2 ≠ 0 := pow_ne_zero 2 (artin_galois_ne_zero_lem_514 hL X j)
  have hgen := hL.val_fld_4056 k F X 2 (Or.inl ⟨rfl, hg⟩)
  have key : ∀ f ∈ IntermediateField.adjoin k
      {f : F | ∃ q ∈ X.R 2 0, ∃ q' ∈ X.R 2 0, q' ≠ 0 ∧ f = q / q'}, j f = f := fun f hf => by
    induction hf using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨q, hq, q', hq', -, rfl⟩ := hx
      rw [map_div₀, eq_div_of_mul_eq norm_le_lem_26 (artin_galois_eq_lem_2658 hL hP X hV j hq),
        eq_div_of_mul_eq norm_le_lem_26 (artin_galois_eq_lem_2658 hL hP X hV j hq'), div_div_div_cancel_right₀ norm_le_lem_26]
    | algebraMap x => exact j.commutes x
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]
  ext f
  rw [AlgEquiv.one_apply]
  exact key f (hgen ▸ IntermediateField.mem_top)

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148
