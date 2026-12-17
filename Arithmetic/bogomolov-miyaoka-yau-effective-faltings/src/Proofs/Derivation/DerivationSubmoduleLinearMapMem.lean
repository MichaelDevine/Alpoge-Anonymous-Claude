import Proofs.IntermediateField.IntermediateFieldDerivationTrace

namespace aux_sym_5167.AuxNs6291

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]

private theorem mem_of_finset_lem_72 (S : Finset (aux_sym_9762 k F)) (α : aux_sym_9762 k F → F)
    (hα : ∀ P ∉ S, α P = 0) : α ∈ submoduleDef_28 k F := by
  apply Submodule.subset_span
  refine (S.finite_toSet).subset fun P hP => ?_
  by_contra hS
  exact hP (by rw [hα P hS]; exact P.aux_sym_10205 0)

private theorem aux_lem_3987 (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173)
    {E : AuxNs84 k F} {α : aux_sym_9762 k F → F} (hα : α ∈ submoduleDef_21 E) (P : aux_sym_9762 k F) :
    P.aux_decl_218 (-(E P)) (α P) := by
  induction hα using Submodule.span_induction with
  | mem x hx => exact hx P
  | zero => exact P.aux_sym_10205 _
  | add x y _ _ hx hy => exact hA k F P _ _ _ hx hy
  | smul c x _ hx =>
    have h := P.aux_sym_1014 hM (P.aux_sym_1816 hC c) hx
    rw [zero_add, ← Algebra.smul_def] at h
    exact h

private theorem aux_iff_lem_886 (hI : auxDef_4706) (Φ : Frame k F) (E : AuxNs84 k F) (q : F) :
    q ∈ Φ.R 1 (-E) ↔ ∀ P : aux_sym_9762 k F, P.aux_decl_218 (E P - Φ.K P) q := by
  unfold Frame.R
  rw [hI k F]
  refine forall_congr' fun P => ?_
  have : -(((1 : ℤ) • Φ.K + -E) P) = E P - Φ.K P := by
    simp only [one_smul, Finsupp.add_apply, Finsupp.neg_apply]
    ring
  rw [this]

private theorem aux_ne_zero_lem_592 (hM : auxDef_6758) (hA : auxDef_4433) (hP : auxDef_7035)
    (hV : algHomDef_121) (Φ : Frame k F) (P : aux_sym_9762 k F) : ∃ z : F, P.aux_sym_61 z = 1 ∧ Φ.D z ≠ 0 := by
  by_cases h0 : Φ.D P.aux_sym_350 ≠ 0
  · exact ⟨P.aux_sym_350, P.aux_eq_lem_12895 hP, h0⟩
  push Not at h0
  obtain ⟨y, hy1, h_step_12033⟩ : ∃ y : F, P.aux_decl_218 1 y ∧ Φ.D y ≠ 0 := by
    by_cases hx : P.aux_decl_218 0 Φ.x
    · refine ⟨Φ.x - algebraMap k F (P.val Φ.x), P.aux_sym_1310 hV hx, ?_⟩
      rw [map_sub, Derivation.map_algebraMap, Φ.hD, sub_zero]
      exact one_ne_zero
    · have hx0 : Φ.x ≠ 0 := fun h => hx (by rw [h]; exact P.aux_sym_10205 0)
      have h_step_26621 : P.aux_sym_61 Φ.x < 0 := by
        by_contra hle
        exact hx (Or.inr (by omega))
      refine ⟨Φ.x⁻¹, Or.inr (by rw [P.aux_eq_lem_15486 hM hx0]; omega), fun hD0 => ?_⟩
      have h1 := Φ.D.leibniz Φ.x Φ.x⁻¹
      rw [mul_inv_cancel₀ hx0, Derivation.map_one_eq_zero, hD0, Φ.hD, smul_zero, zero_add,
        smul_eq_mul, mul_one] at h1
      exact inv_ne_zero hx0 h1.symm
  have hy0 : y ≠ 0 := fun h => h_step_12033 (by rw [h, map_zero])
  have h_step_15764 : 1 ≤ P.aux_sym_61 y := (P.aux_iff_lem_967 hy0).mp hy1
  have hu0 : (1 : F) + y ≠ 0 := by
    intro h
    have : y = -1 := by linear_combination h
    rw [this, P.aux_eq_zero_lem_41 hM] at h_step_15764
    omega
  have hu : P.aux_sym_61 (1 + y) = 0 := by
    have aux_sym_1561 : P.aux_decl_218 0 (1 + y) :=
      hA k F P 0 1 y (Or.inr (by rw [P.aux_lem_603 hM])) (P.aux_lem_27824 (by norm_num) hy1)
    have h_step_34619 : 0 ≤ P.aux_sym_61 (1 + y) := (P.aux_iff_lem_967 hu0).mp aux_sym_1561
    by_contra aux_sym_8036
    have h1 : P.aux_decl_218 1 (1 + y) := Or.inr (by omega)
    have h2 := P.aux_sym_3675 hM hA h1 hy1
    rw [add_sub_cancel_right] at h2
    rcases h2 with h2 | h2
    · exact one_ne_zero h2
    · rw [P.aux_lem_603 hM] at h2
      omega
  have h_step_18726 : P.aux_sym_350 ≠ 0 := P.aux_ne_zero_lem_266 hP
  refine ⟨P.aux_sym_350 * (1 + y), ?_, ?_⟩
  · rw [hM k F P _ _ h_step_18726 hu0, P.aux_eq_lem_12895 hP, hu, add_zero]
  · rw [Derivation.leibniz, h0, smul_zero, add_zero, map_add, Derivation.map_one_eq_zero,
      zero_add, smul_eq_mul]
    exact mul_ne_zero h_step_18726 h_step_12033

private theorem aux_lem_15880 (hM : auxDef_6758) (hA : auxDef_4433) (hP : auxDef_7035) (hV : algHomDef_121)
    (hK : auxDef_10702) (hS : auxDef_2947) (Φ : Frame k F) (P : aux_sym_9762 k F) {g : F} (hg : g ≠ 0)
    (h_step_26621 : P.aux_sym_61 g = -(Φ.K P) - 1) : Φ.aux_sym_81 P g ≠ 0 := by
  obtain ⟨z, hz, hDz⟩ := aux_ne_zero_lem_592 hM hA hP hV Φ P
  have h_step_18726 : z ≠ 0 := fun h => hDz (by rw [h, map_zero])
  rw [hS k F Φ P z g hz (Or.inr (by omega))]
  have hKP := hK k F Φ P z hz
  have ha0 : g * z / Φ.D z ≠ 0 := div_ne_zero (mul_ne_zero hg h_step_18726) hDz
  have h_step_42602 : P.aux_sym_61 (g * z / Φ.D z) = 0 := by
    rw [P.aux_eq_lem_10546 hM (mul_ne_zero hg h_step_18726) hDz, hM k F P g z hg h_step_18726, h_step_26621, hz]
    omega
  intro aux_sym_1515
  have h1 := P.aux_sym_1310 hV (Or.inr (by omega) : P.aux_decl_218 0 (g * z / Φ.D z))
  rw [aux_sym_1515, map_zero, sub_zero] at h1
  rcases h1 with h1 | h1
  · exact ha0 h1
  · omega

private noncomputable def auxDef_9603 (P : aux_sym_9762 k F) (g : F) : aux_sym_9762 k F → F :=
  fun Q => if Q = P then g else 0

private theorem aux_mem_lem_1010 (P : aux_sym_9762 k F) (g : F) : auxDef_9603 P g ∈ submoduleDef_28 k F :=
  mem_of_finset_lem_72 {P} _ fun Q hQ => by
    rw [Finset.mem_singleton] at hQ
    simp [auxDef_9603, hQ]

private theorem eq_of_linear_map_finset_lem (Φ : Frame k F) (lam : (aux_sym_9762 k F → F) →ₗ[k] k)
    (aux_sym_6910 : ∀ α ∈ submoduleDef_28 k F, ∀ S : Finset (aux_sym_9762 k F), (∀ P ∉ S, P.aux_decl_218 (-(Φ.K P)) (α P)) →
      lam α = ∑ P ∈ S, Φ.aux_sym_81 P (α P)) (P : aux_sym_9762 k F) (g : F) :
    lam (auxDef_9603 P g) = Φ.aux_sym_81 P g := by
  rw [aux_sym_6910 _ (aux_mem_lem_1010 P g) {P} fun Q hQ => by
    rw [Finset.mem_singleton] at hQ
    simp only [auxDef_9603, hQ, ↓reduceIte]
    exact Q.aux_sym_10205 _]
  simp [auxDef_9603]

theorem aux_lem_24652 : auxDef_8438 := by
  intro hW h_step_28865 _ h_step_18731 h_step_10213 hRS hK hI _ _ hM hA hC _ hP hV k F _ _ _ _ Φ E S h
  obtain ⟨lam, aux_sym_6910, hdiag⟩ := h_step_28865 k F Φ
  constructor
  · rintro ⟨f, aux_sym_3593, h_step_50096⟩ q hq
    rw [aux_iff_lem_886 hI] at hq
    have hfq : ∀ P ∉ S, P.aux_decl_218 (-(Φ.K P)) (f * q) := fun P h_step_32314 => by
      have := P.aux_sym_1014 hM (h_step_50096 P h_step_32314) (hq P)
      rwa [show -(E P) + (E P - Φ.K P) = -(Φ.K P) by ring] at this
    have hmem : (fun _ : aux_sym_9762 k F => f * q) ∈ submoduleDef_28 k F := by
      apply Submodule.subset_span
      refine ((S ∪ Φ.K.support).finite_toSet).subset fun P hP => ?_
      by_contra h_step_32314
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, not_or,
        Finsupp.mem_support_iff, not_not] at h_step_32314
      have := hfq P h_step_32314.1
      rw [h_step_32314.2, neg_zero] at this
      exact hP this
    have hsum : ∑ P ∈ S, Φ.aux_sym_81 P (f * q) = 0 := by
      rw [← aux_sym_6910 _ hmem S hfq]
      exact hdiag _ ⟨f * q, rfl⟩
    rw [← hsum]
    refine Finset.sum_congr rfl fun P h_step_32314 => ?_
    have hsplit : h P * q = (h P - f) * q + f * q := by ring
    rw [hsplit, (h_step_18731 k F Φ P _ _ 1).1]
    have hreg : P.aux_decl_218 (-(Φ.K P)) ((h P - f) * q) := by
      have h1 : P.aux_decl_218 (-(E P)) (h P - f) := by
        have := P.aux_sym_7075 hM (aux_sym_3593 P h_step_32314)
        rwa [neg_sub] at this
      have := P.aux_sym_1014 hM h1 (hq P)
      rwa [show -(E P) + (E P - Φ.K P) = -(Φ.K P) by ring] at this
    rw [h_step_10213 k F Φ P _ hreg, zero_add]
  · intro h_step_16059
    by_contra hno
    set β : aux_sym_9762 k F → F := fun P => if P ∈ S then h P else 0 with hβ
    set W := submoduleDef_21 E ⊔ aux_decl_431 k F with h_step_33335
    have h_step_1049 : β ∉ W := by
      intro hmem
      obtain ⟨a, ha, d, hd, aux_sym_5150⟩ := Submodule.mem_sup.mp hmem
      obtain ⟨g, rfl⟩ := hd
      apply hno
      refine ⟨g, fun P h_step_32314 => ?_, fun P h_step_32314 => ?_⟩
      · have hPa := congrFun aux_sym_5150 P
        simp only [hβ, h_step_32314, ↓reduceIte, Pi.add_apply, LinearMap.pi_apply, LinearMap.id_apply] at hPa
        have : g - h P = -(a P) := by rw [← hPa]; ring
        rw [this]
        exact P.aux_sym_7075 hM (aux_lem_3987 hM hA hC ha P)
      · have hPa := congrFun aux_sym_5150 P
        simp only [hβ, h_step_32314, ↓reduceIte, Pi.add_apply, LinearMap.pi_apply, LinearMap.id_apply] at hPa
        have : g = -(a P) := by linear_combination hPa
        rw [this]
        exact P.aux_sym_7075 hM (aux_lem_3987 hM hA hC ha P)
    obtain ⟨μ, h_step_16591, hμβ⟩ : ∃ μ : (aux_sym_9762 k F → F) →ₗ[k] k, (∀ α ∈ W, μ α = 0) ∧ μ β ≠ 0 := by
      have hq : W.mkQ β ≠ 0 := by
        rwa [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
      have := mt (Module.forall_dual_apply_eq_zero_iff k (W.mkQ β)).mp hq
      push Not at this
      obtain ⟨φ, hφ⟩ := this
      refine ⟨φ ∘ₗ W.mkQ, fun α hα => ?_, hφ⟩
      simp [(Submodule.Quotient.mk_eq_zero W).mpr hα]
    have h_step_45916 : β ≠ 0 := fun h0 => hμβ (by rw [h0, map_zero])
    obtain ⟨P0, -⟩ := Function.ne_iff.mp h_step_45916
    have h_step_19902 : ∀ α ∈ submoduleDef_21 Φ.K ⊔ aux_decl_431 k F, lam α = 0 := by
      intro α hα
      have hle : submoduleDef_21 Φ.K ⊔ aux_decl_431 k F ≤ LinearMap.ker lam := by
        refine sup_le (Submodule.span_le.mpr fun x hx => ?_) fun x hx => hdiag x hx
        have hxa : x ∈ submoduleDef_28 k F := by
          apply Submodule.subset_span
          refine (Φ.K.support.finite_toSet).subset fun P hP => ?_
          by_contra hPK
          simp only [Finset.mem_coe, Finsupp.mem_support_iff, not_not] at hPK
          have := hx P
          rw [hPK, neg_zero] at this
          exact hP this
        change lam x = 0
        rw [aux_sym_6910 x hxa ∅ fun P _ => hx P, Finset.sum_empty]
      exact hle hα
    have h_step_41051 : ∃ α ∈ submoduleDef_28 k F, lam α ≠ 0 := by
      obtain ⟨z, hz, hDz⟩ := aux_ne_zero_lem_592 hM hA hP hV Φ P0
      have h_step_18726 : z ≠ 0 := fun h0 => hDz (by rw [h0, map_zero])
      refine ⟨auxDef_9603 P0 (z ^ (-(Φ.K P0) - 1)), aux_mem_lem_1010 _ _, ?_⟩
      rw [eq_of_linear_map_finset_lem Φ lam aux_sym_6910]
      refine aux_lem_15880 hM hA hP hV hK hRS Φ P0 (zpow_ne_zero _ h_step_18726) ?_
      rw [P0.aux_eq_lem_11419 hM h_step_18726, hz, mul_one]
    obtain ⟨f, hf⟩ := hW k F lam μ Φ.K E h_step_19902 h_step_16591 h_step_41051
    have hfR : f ∈ Φ.R 1 (-E) := by
      rw [aux_iff_lem_886 hI]
      intro P
      by_contra aux_sym_1561
      have aux_sym_706 : f ≠ 0 := fun h0 => aux_sym_1561 (Or.inl h0)
      have hlt : P.aux_sym_61 f < E P - Φ.K P := by
        by_contra hle
        exact aux_sym_1561 (Or.inr (by omega))
      obtain ⟨z, hz, hDz⟩ := aux_ne_zero_lem_592 hM hA hP hV Φ P
      have h_step_18726 : z ≠ 0 := fun h0 => hDz (by rw [h0, map_zero])
      set v : F := z ^ (-(P.aux_sym_61 f) - Φ.K P - 1) with aux_sym_6589
      have aux_sym_10642 : v ≠ 0 := zpow_ne_zero _ h_step_18726
      have h_step_49580 : P.aux_sym_61 v = -(P.aux_sym_61 f) - Φ.K P - 1 := by
        rw [aux_sym_6589, P.aux_eq_lem_11419 hM h_step_18726, hz, mul_one]
      have h_step_1497 : auxDef_9603 P v ∈ submoduleDef_21 E := by
        apply Submodule.subset_span
        intro Q
        by_cases hQ : Q = P
        · simp only [auxDef_9603, hQ, ↓reduceIte]
          exact Or.inr (by omega)
        · simp only [auxDef_9603, hQ, ↓reduceIte]
          exact Q.aux_sym_10205 _
      have h1 : μ (auxDef_9603 P v) = 0 := h_step_16591 _ (Submodule.mem_sup_left h_step_1497)
      rw [hf _ (aux_mem_lem_1010 P v)] at h1
      have hloc : (fun Q => f * auxDef_9603 P v Q) = auxDef_9603 P (f * v) := by
        funext Q
        simp only [auxDef_9603]
        split_ifs <;> simp
      rw [hloc, eq_of_linear_map_finset_lem Φ lam aux_sym_6910] at h1
      refine aux_lem_15880 hM hA hP hV hK hRS Φ P (mul_ne_zero aux_sym_706 aux_sym_10642) ?_ h1
      rw [hM k F P f v aux_sym_706 aux_sym_10642, h_step_49580]
      ring
    apply hμβ
    have h_step_29591 : β ∈ submoduleDef_28 k F := mem_of_finset_lem_72 S β fun P hP => by simp [hβ, hP]
    have h_step_20565 : (fun P => f * β P) ∈ submoduleDef_28 k F :=
      mem_of_finset_lem_72 S _ fun P hP => by simp [hβ, hP]
    rw [hf β h_step_29591, aux_sym_6910 _ h_step_20565 S fun P hP => by
      simp only [hβ, hP, ↓reduceIte, mul_zero]
      exact P.aux_sym_10205 _]
    rw [← h_step_16059 f hfR]
    refine Finset.sum_congr rfl fun P hP => ?_
    simp only [hβ, hP, ↓reduceIte, mul_comm]

end aux_sym_5167.AuxNs6291
