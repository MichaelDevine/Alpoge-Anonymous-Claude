import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382

namespace Arithmetic2.CoreArithmeticNs3662

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]

private theorem matrix_linear_mem_lem_1580 (S : Finset (Place k F)) (α : Place k F → F)
    (hα : ∀ P ∉ S, α P = 0) : α ∈ submoduleDef_68 k F := by
  apply Submodule.subset_span
  refine (S.finite_toSet).subset fun P hP => ?_
  by_contra hS
  exact hP (by rw [hα P hS]; exact P.matrix_linear_le_lem_2294 0)

private theorem matrix_linear_prop_lem_286 (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412)
    {E : SchemesCurvesNs8 k F} {α : Place k F → F} (hα : α ∈ submoduleDef_54 E) (P : Place k F) :
    P.suppSumProdDef (-(E P)) (α P) := by
  induction hα using Submodule.span_induction with
  | mem x hx => exact hx P
  | zero => exact P.matrix_linear_le_lem_2294 _
  | add x y _ _ hx hy => exact hA k F P _ _ _ hx hy
  | smul c x _ hx =>
    have h := P.matrix_linear_le_lem_176 hM (P.artin_galois_eq_lem_1500 hC c) hx
    rw [zero_add, ← Algebra.smul_def] at h
    exact h

private theorem matrix_linear_prop_lem_976 (hI : ArtinGaloisStruct230) (Φ : Frame k F) (E : SchemesCurvesNs8 k F) (q : F) :
    q ∈ Φ.R 1 (-E) ↔ ∀ P : Place k F, P.suppSumProdDef (E P - Φ.K P) q := by
  unfold Frame.R
  rw [hI k F]
  refine forall_congr' fun P => ?_
  have : -(((1 : ℤ) • Φ.K + -E) P) = E P - Φ.K P := by
    simp only [one_smul, Finsupp.add_apply, Finsupp.neg_apply]
    ring
  rw [this]

private theorem matrix_linear_ne_zero_lem_430 (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hP : ArtinGaloisStruct334)
    (hV : ArtinGaloisStruct298) (Φ : Frame k F) (P : Place k F) : ∃ z : F, P.nat_deg_exists_lem z = 1 ∧ Φ.D z ≠ 0 := by
  by_cases h0 : Φ.D P.polynomial_rings_exists_lem_18 ≠ 0
  · exact ⟨P.polynomial_rings_exists_lem_18, P.matrix_linear_exists_lem_1188 hP, h0⟩
  push Not at h0
  obtain ⟨y, hy1, h_step_hyp_13630⟩ : ∃ y : F, P.suppSumProdDef 1 y ∧ Φ.D y ≠ 0 := by
    by_cases hx : P.suppSumProdDef 0 Φ.x
    · refine ⟨Φ.x - algebraMap k F (P.val Φ.x), P.matrix_linear_prop_lem_254 hV hx, ?_⟩
      rw [map_sub, Derivation.map_algebraMap, Φ.hD, sub_zero]
      exact one_ne_zero
    · have hx0 : Φ.x ≠ 0 := fun h => hx (by rw [h]; exact P.matrix_linear_le_lem_2294 0)
      have h_step_hyp_30152 : P.nat_deg_exists_lem Φ.x < 0 := by
        by_contra hle
        exact hx (Or.inr (by omega))
      refine ⟨Φ.x⁻¹, Or.inr (by rw [P.artin_galois_eq_lem_9850 hM hx0]; omega), fun hD0 => ?_⟩
      have h1 := Φ.D.leibniz Φ.x Φ.x⁻¹
      rw [mul_inv_cancel₀ hx0, Derivation.map_one_eq_zero, hD0, Φ.hD, smul_zero, zero_add,
        smul_eq_mul, mul_one] at h1
      exact inv_ne_zero hx0 h1.symm
  have hy0 : y ≠ 0 := fun h => h_step_hyp_13630 (by rw [h, map_zero])
  have h_le_hyp_4302 : 1 ≤ P.nat_deg_exists_lem y := (P.matrix_linear_iff_lem_570 hy0).mp hy1
  have hu0 : (1 : F) + y ≠ 0 := by
    intro h
    have : y = -1 := by linear_combination h
    rw [this, P.matrix_linear_eq_zero_lem_22 hM] at h_le_hyp_4302
    omega
  have hu : P.nat_deg_exists_lem (1 + y) = 0 := by
    have IsSumExistsPred28 : P.suppSumProdDef 0 (1 + y) :=
      hA k F P 0 1 y (Or.inr (by rw [P.artin_galois_eq_zero_lem_10 hM])) (P.sum_mem_lem_1812 (by norm_num) hy1)
    have h_le_hyp_9718 : 0 ≤ P.nat_deg_exists_lem (1 + y) := (P.matrix_linear_iff_lem_570 hu0).mp IsSumExistsPred28
    by_contra coeff_ne_zero_of_val_lem
    have h1 : P.suppSumProdDef 1 (1 + y) := Or.inr (by omega)
    have h2 := P.matrix_linear_eq_lem_4472 hM hA h1 hy1
    rw [add_sub_cancel_right] at h2
    rcases h2 with h2 | h2
    · exact one_ne_zero h2
    · rw [P.artin_galois_eq_zero_lem_10 hM] at h2
      omega
  have h_step_hyp_21172 : P.polynomial_rings_exists_lem_18 ≠ 0 := P.matrix_linear_ne_zero_lem_230 hP
  refine ⟨P.polynomial_rings_exists_lem_18 * (1 + y), ?_, ?_⟩
  · rw [hM k F P _ _ h_step_hyp_21172 hu0, P.matrix_linear_exists_lem_1188 hP, hu, add_zero]
  · rw [Derivation.leibniz, h0, smul_zero, add_zero, map_add, Derivation.map_one_eq_zero,
      zero_add, smul_eq_mul]
    exact mul_ne_zero h_step_hyp_21172 h_step_hyp_13630

private theorem polynomial_rings_ne_zero_of_prime_lem_8 (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hP : ArtinGaloisStruct334) (hV : ArtinGaloisStruct298)
    (hK : ArtinGaloisStruct500) (hS : ArtinGaloisStruct148) (Φ : Frame k F) (P : Place k F) {g : F} (hg : g ≠ 0)
    (h_step_hyp_30152 : P.nat_deg_exists_lem g = -(Φ.K P) - 1) : Φ.tensor_liouville_le_lem_2 P g ≠ 0 := by
  obtain ⟨z, hz, hDz⟩ := matrix_linear_ne_zero_lem_430 hM hA hP hV Φ P
  have h_step_hyp_21172 : z ≠ 0 := fun h => hDz (by rw [h, map_zero])
  rw [hS k F Φ P z g hz (Or.inr (by omega))]
  have hKP := hK k F Φ P z hz
  have ha0 : g * z / Φ.D z ≠ 0 := div_ne_zero (mul_ne_zero hg h_step_hyp_21172) hDz
  have h_step_hyp_48152 : P.nat_deg_exists_lem (g * z / Φ.D z) = 0 := by
    rw [P.sum_prod_ne_zero_lem_10 hM (mul_ne_zero hg h_step_hyp_21172) hDz, hM k F P g z hg h_step_hyp_21172, h_step_hyp_30152, hz]
    omega
  intro zmodDef_48
  have h1 := P.matrix_linear_prop_lem_254 hV (Or.inr (by omega) : P.suppSumProdDef 0 (g * z / Φ.D z))
  rw [zmodDef_48, map_zero, sub_zero] at h1
  rcases h1 with h1 | h1
  · exact ha0 h1
  · omega

private noncomputable def matrixLinearDef_1098 (P : Place k F) (g : F) : Place k F → F :=
  fun Q => if Q = P then g else 0

private theorem sum_mem_lem_730 (P : Place k F) (g : F) : matrixLinearDef_1098 P g ∈ submoduleDef_68 k F :=
  matrix_linear_mem_lem_1580 {P} _ fun Q hQ => by
    rw [Finset.mem_singleton] at hQ
    simp [matrixLinearDef_1098, hQ]

private theorem matrix_linear_eq_of_sum_lem_62 (Φ : Frame k F) (lam : (Place k F → F) →ₗ[k] k)
    (val_fld_4140 : ∀ α ∈ submoduleDef_68 k F, ∀ S : Finset (Place k F), (∀ P ∉ S, P.suppSumProdDef (-(Φ.K P)) (α P)) →
      lam α = ∑ P ∈ S, Φ.tensor_liouville_le_lem_2 P (α P)) (P : Place k F) (g : F) :
    lam (matrixLinearDef_1098 P g) = Φ.tensor_liouville_le_lem_2 P g := by
  rw [val_fld_4140 _ (sum_mem_lem_730 P g) {P} fun Q hQ => by
    rw [Finset.mem_singleton] at hQ
    simp only [matrixLinearDef_1098, hQ, ↓reduceIte]
    exact Q.matrix_linear_le_lem_2294 _]
  simp [matrixLinearDef_1098]

theorem matrix_linear_eq_lem_10448 : IsArtinGaloisEqPred1302 := by
  intro hW h_step_hyp_32752 _ h_step_hyp_21180 h_eq_hyp_1778 hRS hK hI _ _ hM hA hC _ hP hV k F _ _ _ _ Φ E S h
  obtain ⟨lam, val_fld_4140, hdiag⟩ := h_step_hyp_32752 k F Φ
  constructor
  · rintro ⟨f, artin_galois_exists_lem_314, h_step_hyp_56594⟩ q hq
    rw [matrix_linear_prop_lem_976 hI] at hq
    have hfq : ∀ P ∉ S, P.suppSumProdDef (-(Φ.K P)) (f * q) := fun P h_step_hyp_36616 => by
      have := P.matrix_linear_le_lem_176 hM (h_step_hyp_56594 P h_step_hyp_36616) (hq P)
      rwa [show -(E P) + (E P - Φ.K P) = -(Φ.K P) by ring] at this
    have hmem : (fun _ : Place k F => f * q) ∈ submoduleDef_68 k F := by
      apply Submodule.subset_span
      refine ((S ∪ Φ.K.support).finite_toSet).subset fun P hP => ?_
      by_contra h_step_hyp_36616
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, not_or,
        Finsupp.mem_support_iff, not_not] at h_step_hyp_36616
      have := hfq P h_step_hyp_36616.1
      rw [h_step_hyp_36616.2, neg_zero] at this
      exact hP this
    have hsum : ∑ P ∈ S, Φ.tensor_liouville_le_lem_2 P (f * q) = 0 := by
      rw [← val_fld_4140 _ hmem S hfq]
      exact hdiag _ ⟨f * q, rfl⟩
    rw [← hsum]
    refine Finset.sum_congr rfl fun P h_step_hyp_36616 => ?_
    have hsplit : h P * q = (h P - f) * q + f * q := by ring
    rw [hsplit, (h_step_hyp_21180 k F Φ P _ _ 1).1]
    have hreg : P.suppSumProdDef (-(Φ.K P)) ((h P - f) * q) := by
      have h1 : P.suppSumProdDef (-(E P)) (h P - f) := by
        have := P.matrix_linear_eq_lem_9004 hM (artin_galois_exists_lem_314 P h_step_hyp_36616)
        rwa [neg_sub] at this
      have := P.matrix_linear_le_lem_176 hM h1 (hq P)
      rwa [show -(E P) + (E P - Φ.K P) = -(Φ.K P) by ring] at this
    rw [h_eq_hyp_1778 k F Φ P _ hreg, zero_add]
  · intro h_step_hyp_18170
    by_contra hno
    set β : Place k F → F := fun P => if P ∈ S then h P else 0 with hβ
    set W := submoduleDef_54 E ⊔ prod_eq_lem_8 k F with h_eq_hyp_5796
    have h_step_hyp_1226 : β ∉ W := by
      intro hmem
      obtain ⟨a, ha, d, hd, matrix_det_le_of_cont_lem⟩ := Submodule.mem_sup.mp hmem
      obtain ⟨g, rfl⟩ := hd
      apply hno
      refine ⟨g, fun P h_step_hyp_36616 => ?_, fun P h_step_hyp_36616 => ?_⟩
      · have hPa := congrFun matrix_det_le_of_cont_lem P
        simp only [hβ, h_step_hyp_36616, ↓reduceIte, Pi.add_apply, LinearMap.pi_apply, LinearMap.id_apply] at hPa
        have : g - h P = -(a P) := by rw [← hPa]; ring
        rw [this]
        exact P.matrix_linear_eq_lem_9004 hM (matrix_linear_prop_lem_286 hM hA hC ha P)
      · have hPa := congrFun matrix_det_le_of_cont_lem P
        simp only [hβ, h_step_hyp_36616, ↓reduceIte, Pi.add_apply, LinearMap.pi_apply, LinearMap.id_apply] at hPa
        have : g = -(a P) := by linear_combination hPa
        rw [this]
        exact P.matrix_linear_eq_lem_9004 hM (matrix_linear_prop_lem_286 hM hA hC ha P)
    obtain ⟨μ, h_step_hyp_18784, hμβ⟩ : ∃ μ : (Place k F → F) →ₗ[k] k, (∀ α ∈ W, μ α = 0) ∧ μ β ≠ 0 := by
      have hq : W.mkQ β ≠ 0 := by
        rwa [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
      have := mt (Module.forall_dual_apply_eq_zero_iff k (W.mkQ β)).mp hq
      push Not at this
      obtain ⟨φ, hφ⟩ := this
      refine ⟨φ ∘ₗ W.mkQ, fun α hα => ?_, hφ⟩
      simp [(Submodule.Quotient.mk_eq_zero W).mpr hα]
    have h_ne_zero_hyp_1696 : β ≠ 0 := fun h0 => hμβ (by rw [h0, map_zero])
    obtain ⟨P0, -⟩ := Function.ne_iff.mp h_ne_zero_hyp_1696
    have h_mem_hyp_1598 : ∀ α ∈ submoduleDef_54 Φ.K ⊔ prod_eq_lem_8 k F, lam α = 0 := by
      intro α hα
      have hle : submoduleDef_54 Φ.K ⊔ prod_eq_lem_8 k F ≤ LinearMap.ker lam := by
        refine sup_le (Submodule.span_le.mpr fun x hx => ?_) fun x hx => hdiag x hx
        have hxa : x ∈ submoduleDef_68 k F := by
          apply Submodule.subset_span
          refine (Φ.K.support.finite_toSet).subset fun P hP => ?_
          by_contra hPK
          simp only [Finset.mem_coe, Finsupp.mem_support_iff, not_not] at hPK
          have := hx P
          rw [hPK, neg_zero] at this
          exact hP this
        change lam x = 0
        rw [val_fld_4140 x hxa ∅ fun P _ => hx P, Finset.sum_empty]
      exact hle hα
    have h_exists_hyp_332 : ∃ α ∈ submoduleDef_68 k F, lam α ≠ 0 := by
      obtain ⟨z, hz, hDz⟩ := matrix_linear_ne_zero_lem_430 hM hA hP hV Φ P0
      have h_step_hyp_21172 : z ≠ 0 := fun h0 => hDz (by rw [h0, map_zero])
      refine ⟨matrixLinearDef_1098 P0 (z ^ (-(Φ.K P0) - 1)), sum_mem_lem_730 _ _, ?_⟩
      rw [matrix_linear_eq_of_sum_lem_62 Φ lam val_fld_4140]
      refine polynomial_rings_ne_zero_of_prime_lem_8 hM hA hP hV hK hRS Φ P0 (zpow_ne_zero _ h_step_hyp_21172) ?_
      rw [P0.artin_galois_eq_zero_lem_668 hM h_step_hyp_21172, hz, mul_one]
    obtain ⟨f, hf⟩ := hW k F lam μ Φ.K E h_mem_hyp_1598 h_step_hyp_18784 h_exists_hyp_332
    have hfR : f ∈ Φ.R 1 (-E) := by
      rw [matrix_linear_prop_lem_976 hI]
      intro P
      by_contra IsSumExistsPred28
      have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := fun h0 => IsSumExistsPred28 (Or.inl h0)
      have hlt : P.nat_deg_exists_lem f < E P - Φ.K P := by
        by_contra hle
        exact IsSumExistsPred28 (Or.inr (by omega))
      obtain ⟨z, hz, hDz⟩ := matrix_linear_ne_zero_lem_430 hM hA hP hV Φ P
      have h_step_hyp_21172 : z ≠ 0 := fun h0 => hDz (by rw [h0, map_zero])
      set v : F := z ^ (-(P.nat_deg_exists_lem f) - Φ.K P - 1) with core_arithmetic_eq_lem_15176
      have abs_sum_le_lem_246 : v ≠ 0 := zpow_ne_zero _ h_step_hyp_21172
      have h_step_hyp_55986 : P.nat_deg_exists_lem v = -(P.nat_deg_exists_lem f) - Φ.K P - 1 := by
        rw [core_arithmetic_eq_lem_15176, P.artin_galois_eq_zero_lem_668 hM h_step_hyp_21172, hz, mul_one]
      have h_mem_hyp_134 : matrixLinearDef_1098 P v ∈ submoduleDef_54 E := by
        apply Submodule.subset_span
        intro Q
        by_cases hQ : Q = P
        · simp only [matrixLinearDef_1098, hQ, ↓reduceIte]
          exact Or.inr (by omega)
        · simp only [matrixLinearDef_1098, hQ, ↓reduceIte]
          exact Q.matrix_linear_le_lem_2294 _
      have h1 : μ (matrixLinearDef_1098 P v) = 0 := h_step_hyp_18784 _ (Submodule.mem_sup_left h_mem_hyp_134)
      rw [hf _ (sum_mem_lem_730 P v)] at h1
      have hloc : (fun Q => f * matrixLinearDef_1098 P v Q) = matrixLinearDef_1098 P (f * v) := by
        funext Q
        simp only [matrixLinearDef_1098]
        split_ifs <;> simp
      rw [hloc, matrix_linear_eq_of_sum_lem_62 Φ lam val_fld_4140] at h1
      refine polynomial_rings_ne_zero_of_prime_lem_8 hM hA hP hV hK hRS Φ P (mul_ne_zero core_arithmetic_eq_zero_lem_46 abs_sum_le_lem_246) ?_ h1
      rw [hM k F P f v core_arithmetic_eq_zero_lem_46 abs_sum_le_lem_246, h_step_hyp_55986]
      ring
    apply hμβ
    have h_mem_hyp_2266 : β ∈ submoduleDef_68 k F := matrix_linear_mem_lem_1580 S β fun P hP => by simp [hβ, hP]
    have h_mem_hyp_1650 : (fun P => f * β P) ∈ submoduleDef_68 k F :=
      matrix_linear_mem_lem_1580 S _ fun P hP => by simp [hβ, hP]
    rw [hf β h_mem_hyp_2266, val_fld_4140 _ h_mem_hyp_1650 S fun P hP => by
      simp only [hβ, hP, ↓reduceIte, mul_zero]
      exact P.matrix_linear_le_lem_2294 _]
    rw [← h_step_hyp_18170 f hfR]
    refine Finset.sum_congr rfl fun P hP => ?_
    simp only [hβ, hP, ↓reduceIte, mul_comm]

end Arithmetic2.CoreArithmeticNs3662
