import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

namespace Arithmetic2.CoreArithmeticNs3662

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private theorem submodule_le_lem_108 {V : Type} [AddCommGroup V] [Module k V]
    (A B X : Submodule k V) (h_log_hyp_334 : A ≤ X) (hQ : FiniteDimensional k (V ⧸ (A ⊔ B)))
    (hXB : FiniteDimensional k ↥(X ⊓ B)) :
    ∃ W : Submodule k V, FiniteDimensional k W ∧ X ≤ A ⊔ W := by
  set p : Submodule k X := Submodule.comap X.subtype (A ⊔ B) with hp
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl p
  have det_exists_lem_30 : LinearMap.ker ((A ⊔ B).mkQ ∘ₗ X.subtype) = p := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have hfin : FiniteDimensional k (X ⧸ p) := by
    rw [← det_exists_lem_30]
    exact Module.Finite.equiv (LinearMap.quotKerEquivRange _).symm
  have h_finite_hyp_54 : FiniteDimensional k q := Module.Finite.equiv (Submodule.quotientEquivOfIsCompl p q hq)
  refine ⟨q.map X.subtype ⊔ (X ⊓ B), inferInstance, ?_⟩
  intro x hx
  have htop : (⟨x, hx⟩ : X) ∈ p ⊔ q := by rw [hq.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp htop
  have h_step_hyp_50516 : (y : V) ∈ (A ⊔ B) ⊓ X := ⟨hy, y.2⟩
  rw [sup_inf_assoc_of_le B h_log_hyp_334] at h_step_hyp_50516
  have hx' : x = (y : V) + (z : V) := by rw [← Submodule.coe_add, hyz]
  rw [hx']
  refine Submodule.add_mem _ ?_ ?_
  · refine (sup_le_sup_left ?_ A) h_step_hyp_50516
    exact le_trans (by rw [inf_comm]) le_sup_right
  · exact Submodule.mem_sup_right (Submodule.mem_sup_left ⟨z, hz, rfl⟩)

private theorem matrix_linear_eq_lem_1436 (C : ↥(submoduleDef_68 k F) →ₗ[k] ↥(submoduleDef_68 k F))
    (c : Place k F → F →ₗ[k] F)
    (hC : ∀ v P, (C v : Place k F → F) P = c P ((v : Place k F → F) P)) (j : ℕ)
    (v : ↥(submoduleDef_68 k F)) (P : Place k F) :
    ((C ^ j) v : Place k F → F) P = (c P ^ j) ((v : Place k F → F) P) := by
  induction j generalizing v with
  | zero => simp
  | succ j ih => rw [pow_succ, Module.End.mul_apply, ih, hC, pow_succ, Module.End.mul_apply]

private theorem matrix_linear_mem_lem_2602 (P : Place k F) (w : F) :
    (Pi.single P w : Place k F → F) ∈ submoduleDef_68 k F := by
  apply Submodule.subset_span
  refine (Set.finite_singleton P).subset fun Q hQ => ?_
  by_contra coeff_ne_zero_of_val_lem
  exact hQ (by rw [Pi.single_eq_of_ne coeff_ne_zero_of_val_lem]; exact Or.inl rfl)

private theorem sum_mem_lem_600 (hT : SubmoduleStruct26) (C : ↥(submoduleDef_68 k F) →ₗ[k] ↥(submoduleDef_68 k F))
    (c : Place k F → F →ₗ[k] F)
    (hC : ∀ v P, (C v : Place k F → F) P = c P ((v : Place k F → F) P))
    (S : Finset (Place k F)) (hS : ∀ P ∉ S, c P * c P = 0) (hP : ∀ P ∈ S, IsArtinGaloisExistsPred216 (c P)) :
    IsArtinGaloisExistsPred216 C ∧ artinGaloisDef_1542 C = ∑ P ∈ S, artinGaloisDef_1542 (c P) := by
  choose n hn using hP
  let m : Place k F → ℕ := fun P => if h : P ∈ S then n P h else 0
  let CoreArithmeticNs2910 : Place k F → Submodule k F :=
    fun P => if P ∈ S then LinearMap.range (c P ^ m P) else ⊥
  have h_le_hyp_5492 : ∀ P (h : P ∈ S), m P = n P h := fun P h => by simp [m, h]
  have h_mem_hyp_2714 : ∀ P ∈ S, CoreArithmeticNs2910 P = LinearMap.range (c P ^ m P) := fun P h => by simp [CoreArithmeticNs2910, h]
  have h_step_hyp_62136 : ∀ P ∉ S, CoreArithmeticNs2910 P = ⊥ := fun P h => by simp [CoreArithmeticNs2910, h]
  have h_mem_hyp_1172 : ∀ P ∈ S, FiniteDimensional k ↥(CoreArithmeticNs2910 P) := fun P h => by
    rw [h_mem_hyp_2714 P h, h_le_hyp_5492 P h]; exact hn P h
  have h_mem_hyp_2724 : ∀ P, ∀ w ∈ CoreArithmeticNs2910 P, c P w ∈ CoreArithmeticNs2910 P := by
    intro P w hw
    by_cases h : P ∈ S
    · rw [h_mem_hyp_2714 P h] at hw ⊢
      obtain ⟨u, rfl⟩ := hw
      refine ⟨c P u, ?_⟩
      have := congrArg (fun φ : F →ₗ[k] F => φ u) ((Commute.refl (c P)).pow_left (m P)).eq
      simpa using this
    · rw [h_step_hyp_62136 P h, Submodule.mem_bot] at hw ⊢
      rw [hw, map_zero]
  let W : Submodule k ↥(submoduleDef_68 k F) := (Submodule.pi Set.univ CoreArithmeticNs2910).comap (submoduleDef_68 k F).subtype
  have h_iff_hyp_44 : ∀ v, v ∈ W ↔ ∀ P, (v : Place k F → F) P ∈ CoreArithmeticNs2910 P := by
    intro v; simp [W, Submodule.mem_pi]
  have hinv : ∀ v ∈ W, C v ∈ W := by
    intro v core_arithmetic_eq_lem_15176
    rw [h_iff_hyp_44] at core_arithmetic_eq_lem_15176 ⊢
    intro P
    rw [hC]
    exact h_mem_hyp_2724 P _ (core_arithmetic_eq_lem_15176 P)
  have deriv_coeff_nat_deg_le_lem_6 : ∀ v, (C ^ ((∑ P ∈ S, m P) + 2)) v ∈ W := by
    intro v
    rw [h_iff_hyp_44]
    intro P
    rw [matrix_linear_eq_lem_1436 C c hC]
    by_cases h : P ∈ S
    · rw [h_mem_hyp_2714 P h]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le
        ((Finset.single_le_sum (fun Q _ => Nat.zero_le (m Q)) h).trans (Nat.le_add_right _ 2))
      rw [hd, pow_add, Module.End.mul_apply]
      exact LinearMap.mem_range_self _ _
    · rw [h_step_hyp_62136 P h, Submodule.mem_bot, pow_add, pow_two, hS P h, mul_zero, LinearMap.zero_apply]
  let pr : ∀ P, ↥W →ₗ[k] ↥(CoreArithmeticNs2910 P) := fun P => LinearMap.codRestrict (CoreArithmeticNs2910 P)
    ((LinearMap.proj P).comp ((submoduleDef_68 k F).subtype.comp W.subtype)) (fun v => (h_iff_hyp_44 v.1).1 v.2 P)
  have h_step_hyp_750 : ∀ P (w : ↥(CoreArithmeticNs2910 P)), (⟨Pi.single P (w : F), matrix_linear_mem_lem_2602 P w⟩ : ↥(submoduleDef_68 k F)) ∈ W := by
    intro P w
    rw [h_iff_hyp_44]
    intro Q
    by_cases hQ : Q = P
    · subst hQ; simp
    · simp only [Pi.single_eq_of_ne hQ]; exact (CoreArithmeticNs2910 Q).zero_mem
  let ι : ∀ P, ↥(CoreArithmeticNs2910 P) →ₗ[k] ↥W := fun P => LinearMap.codRestrict W
    (LinearMap.codRestrict (submoduleDef_68 k F) ((LinearMap.single k (fun _ : Place k F => F) P).comp
      (CoreArithmeticNs2910 P).subtype) (fun w => matrix_linear_mem_lem_2602 P w)) (fun w => h_step_hyp_750 P w)
  have h_step_hyp_7992 : ∀ P (w : ↥(CoreArithmeticNs2910 P)), (((ι P w : ↥(submoduleDef_68 k F))) : Place k F → F) = Pi.single P (w : F) :=
    fun P w => rfl
  have h_step_hyp_47380 : ∀ P (v : ↥W), ((pr P v : F)) = ((v : ↥(submoduleDef_68 k F)) : Place k F → F) P :=
    fun P v => rfl
  have hsum : ∀ v : ↥W, ∑ P ∈ S, ι P (pr P v) = v := by
    intro v
    apply Subtype.ext; apply Subtype.ext; funext Q
    simp only [Submodule.coe_sum, Finset.sum_apply, h_step_hyp_7992, h_step_hyp_47380]
    rw [Finset.sum_pi_single]
    split_ifs with hQ
    · rfl
    · have := (h_iff_hyp_44 v.1).1 v.2 Q
      rw [h_step_hyp_62136 Q hQ, Submodule.mem_bot] at this
      exact this.symm
  have : ∀ P : ↥S, FiniteDimensional k ↥(CoreArithmeticNs2910 (P : Place k F)) := fun P => h_mem_hyp_1172 P.1 P.2
  have h_finite_hyp_42 : FiniteDimensional k ↥W := by
    refine FiniteDimensional.of_injective (LinearMap.pi fun P : ↥S => pr P.1) ?_
    intro v w hvw
    rw [← hsum v, ← hsum w]
    refine Finset.sum_congr rfl fun P hP => ?_
    have := congrFun hvw ⟨P, hP⟩
    simp only [LinearMap.pi_apply] at this
    rw [this]
  obtain ⟨hfin, matrix_linear_mem_lem_1702⟩ := hT k _ C W _ hinv h_finite_hyp_42 deriv_coeff_nat_deg_le_lem_6
  refine ⟨hfin, matrix_linear_mem_lem_1702.trans ?_⟩
  have hsplit : C.restrict hinv = ∑ P ∈ S, (C.restrict hinv ∘ₗ ι P) ∘ₗ pr P := by
    refine LinearMap.ext fun v => ?_
    conv_lhs => rw [← hsum v]
    rw [map_sum, LinearMap.sum_apply]
    rfl
  rw [hsplit, map_sum]
  refine Finset.sum_congr rfl fun P hP => ?_
  have := h_mem_hyp_1172 P hP
  rw [LinearMap.trace_comp_comm']
  have h_step_hyp_51134 : ∀ w, (c P ^ m P) w ∈ CoreArithmeticNs2910 P := by
    intro w; rw [h_mem_hyp_2714 P hP]; exact LinearMap.mem_range_self _ _
  rw [(hT k F (c P) (CoreArithmeticNs2910 P) (m P) (h_mem_hyp_2724 P) (h_mem_hyp_1172 P hP) h_step_hyp_51134).2]
  congr 1
  refine LinearMap.ext fun w => Subtype.ext ?_
  change ((C ((ι P w : ↥(submoduleDef_68 k F)))) : Place k F → F) P = c P w
  rw [hC, h_step_hyp_7992, Pi.single_eq_same]

private def submoduleDef_320 (P : Place k F) : Submodule k F where
  carrier := P.R
  add_mem' := P.R.add_mem _ _
  zero_mem' := P.R.zero_mem
  smul_mem' c a ha := by
    rw [Algebra.smul_def]
    exact P.R.mul_mem _ _ (P.prop_fld_770 c) ha

private noncomputable def submoduleDef_102 (P : Place k F) : F →ₗ[k] F :=
  (submoduleDef_320 P).subtype ∘ₗ
    Submodule.projectionOnto _ _ (Submodule.exists_isCompl (submoduleDef_320 P)).choose_spec

private theorem submodule_mem_lem_238 (P : Place k F) (v : F) : submoduleDef_102 P v ∈ P.R := by
  simp only [submoduleDef_102]
  exact (Submodule.projectionOnto _ _ (Submodule.exists_isCompl (submoduleDef_320 P)).choose_spec v).2

private theorem matrix_linear_eq_lem_11000 (P : Place k F) {v : F} (core_arithmetic_eq_lem_15176 : v ∈ P.R) : submoduleDef_102 P v = v := by
  have := Submodule.projectionOnto_apply_left
    (Submodule.exists_isCompl (submoduleDef_320 P)).choose_spec
    ⟨v, show v ∈ submoduleDef_320 P from core_arithmetic_eq_lem_15176⟩
  simpa [submoduleDef_102] using congrArg Subtype.val this

private theorem matrix_linear_mem_of_abs_lem_14 {α : Place k F → F}
    (h : {P : Place k F | ¬ P.suppSumProdDef 0 (α P)}.Finite) : α ∈ submoduleDef_68 k F :=
  Submodule.subset_span h

private theorem submodule_eq_lem_122 {α : Place k F → F} : α ∈ prod_eq_lem_8 k F ↔ ∃ h : F, ∀ P, α P = h := by
  simp only [prod_eq_lem_8, LinearMap.mem_range]
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨h, fun _ => rfl⟩
  · rintro ⟨h, hh⟩
    exact ⟨h, funext fun P => (hh P).symm⟩

private def submoduleDef_142 : Submodule k (Place k F → F) where
  carrier := {α | ∀ P, α P ∈ P.R}
  add_mem' ha hb P := P.R.add_mem _ _ (ha P) (hb P)
  zero_mem' P := P.R.zero_mem
  smul_mem' c α hα P := by
    show c • α P ∈ P.R
    rw [Algebra.smul_def]
    exact P.R.mul_mem _ _ (P.prop_fld_770 c) (hα P)

section ArtinGaloisNs760

variable [MatrixLinearNs232 k F]


private theorem abs_not_lem (IsConvexMeasureExistsPred82 : AbsStruct76) (c : F) :
    {P : Place k F | ¬ P.suppSumProdDef 0 c}.Finite := by
  by_cases hc : c = 0
  · exact Set.Finite.subset Set.finite_empty fun P hP => hP (Or.inl hc)
  · exact (IsConvexMeasureExistsPred82 k F c hc).subset fun P hP h => hP (Or.inr (le_of_eq h.symm))

private theorem matrix_linear_mem_lem_1634 (hM : ArtinGaloisStruct316) (IsConvexMeasureExistsPred82 : AbsStruct76) (c : F) {α : Place k F → F}
    (hα : α ∈ submoduleDef_68 k F) : (fun P => c * α P) ∈ submoduleDef_68 k F := by
  have h : submoduleDef_68 k F ≤ (submoduleDef_68 k F).comap
      (LinearMap.pi fun P : Place k F => LinearMap.mulLeft k c ∘ₗ LinearMap.proj P) := by
    refine Submodule.span_le.mpr fun β hβ => ?_
    refine matrix_linear_mem_of_abs_lem_14 (((abs_not_lem IsConvexMeasureExistsPred82 c).union hβ).subset fun P hP => ?_)
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hP (by simpa using P.matrix_linear_le_lem_176 hM h.1 h.2)
  exact h hα

private noncomputable def matrixLinearDef_924 (hR : ArtinGaloisStruct296) : ↥(submoduleDef_68 k F) →ₗ[k] ↥(submoduleDef_68 k F) :=
  (LinearMap.pi fun P : Place k F => submoduleDef_102 P ∘ₗ LinearMap.proj P).restrict fun _ _ =>
    matrix_linear_mem_of_abs_lem_14 (Set.finite_empty.subset fun P hP =>
      hP ((hR k F P _).mp (submodule_mem_lem_238 P _)))

private noncomputable def matrixLinearDef_986 (hM : ArtinGaloisStruct316) (IsConvexMeasureExistsPred82 : AbsStruct76) (c : F) :
    ↥(submoduleDef_68 k F) →ₗ[k] ↥(submoduleDef_68 k F) :=
  (LinearMap.pi fun P : Place k F => LinearMap.mulLeft k c ∘ₗ LinearMap.proj P).restrict
    fun _ hα => matrix_linear_mem_lem_1634 hM IsConvexMeasureExistsPred82 c hα


private def submoduleDef_214 (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412) (E : SchemesCurvesNs8 k F) :
    Submodule k (Place k F → F) where
  carrier := {α | ∀ P, P.suppSumProdDef (-(E P)) (α P)}
  add_mem' ha hb P := hA k F P _ _ _ (ha P) (hb P)
  zero_mem' P := Or.inl rfl
  smul_mem' c α hα P := by
    show P.suppSumProdDef _ (c • α P)
    rw [Algebra.smul_def]
    simpa using P.matrix_linear_le_lem_176 hM (P.artin_galois_eq_lem_1500 hC c) (hα P)


private noncomputable def matrixLinearDef_760 (hI : ArtinGaloisStruct230) (E : SchemesCurvesNs8 k F) :
    ↥(matrixDef_200 k E) →ₗ[k] ↥(submoduleDef_68 k F) :=
  LinearMap.codRestrict (submoduleDef_68 k F) (LinearMap.pi fun _ : Place k F => (matrixDef_200 k E).subtype)
    fun h => matrix_linear_mem_of_abs_lem_14 (E.support.finite_toSet.subset fun P hP => by
      by_contra hE
      have h_exp_le_hyp_114 : E P = 0 := by simpa using hE
      have := (hI k F E h).mp h.2 P
      rw [h_exp_le_hyp_114, neg_zero] at this
      exact hP this)


private theorem matrix_linear_eq_lem_11414 (hR : ArtinGaloisStruct296) (v : ↥(submoduleDef_68 k F)) (P : Place k F) :
    ((matrixLinearDef_924 hR v : ↥(submoduleDef_68 k F)) : Place k F → F) P = submoduleDef_102 P ((v : Place k F → F) P) :=
  rfl

private theorem matrix_linear_eq_lem_9438 (hM : ArtinGaloisStruct316) (IsConvexMeasureExistsPred82 : AbsStruct76) (c : F) (v : ↥(submoduleDef_68 k F))
    (P : Place k F) :
    ((matrixLinearDef_986 hM IsConvexMeasureExistsPred82 c v : ↥(submoduleDef_68 k F)) : Place k F → F) P = c * (v : Place k F → F) P :=
  rfl

private theorem submodule_le_lem_256 (hR : ArtinGaloisStruct296) :
    submoduleDef_54 (0 : SchemesCurvesNs8 k F) ≤ (submoduleDef_142 : Submodule k (Place k F → F)) :=
  Submodule.span_le.mpr fun _ hα P => (hR k F P _).mpr (by simpa using hα P)

private theorem submodule_le_lem_104 (hR : ArtinGaloisStruct296) :
    (submoduleDef_142 : Submodule k (Place k F → F)) ≤ submoduleDef_68 k F :=
  fun _ hα => matrix_linear_mem_of_abs_lem_14 (Set.finite_empty.subset fun P hP => hP ((hR k F P _).mp (hα P)))

private theorem matrix_linear_eq_lem_7246 (IsConvexMeasureExistsPred82 : AbsStruct76) (c : F) (P : Place k F) :
    matrixLinearDef_1382 k c P = max 0 (-(P.nat_deg_exists_lem c)) := by
  unfold matrixLinearDef_1382
  refine SchemesCurvesNs8.matrix_linear_eq_of_supp_lem_20 _ ?_ P
  by_cases hc : c = 0
  · subst hc
    simp [Place.artin_galois_eq_zero_lem_4]
  · exact (IsConvexMeasureExistsPred82 k F c hc).subset fun Q hQ h => hQ (by simp [h])

private theorem matrix_linear_mem_lem_2798 (hI : ArtinGaloisStruct230) (E : SchemesCurvesNs8 k F) {v : ↥(submoduleDef_68 k F)}
    (core_arithmetic_eq_lem_15176 : ∀ P : Place k F, P.suppSumProdDef (-(E P)) ((v : Place k F → F) P)) (hd : (v : Place k F → F) ∈ prod_eq_lem_8 k F) :
    v ∈ LinearMap.range (matrixLinearDef_760 hI E) := by
  obtain ⟨h, hh⟩ := submodule_eq_lem_122.mp hd
  have hL : h ∈ matrixDef_200 k E := (hI k F E h).mpr fun P => hh P ▸ core_arithmetic_eq_lem_15176 P
  exact ⟨⟨h, hL⟩, Subtype.ext (funext fun P => (hh P).symm)⟩

private theorem matrix_linear_mem_lem_612 (hM : ArtinGaloisStruct316) (IsConvexMeasureExistsPred82 : AbsStruct76) (c : F) {v : ↥(submoduleDef_68 k F)}
    (core_arithmetic_eq_lem_15176 : (v : Place k F → F) ∈ prod_eq_lem_8 k F) :
    ((matrixLinearDef_986 hM IsConvexMeasureExistsPred82 c v : ↥(submoduleDef_68 k F)) : Place k F → F) ∈ prod_eq_lem_8 k F := by
  obtain ⟨h, hh⟩ := submodule_eq_lem_122.mp core_arithmetic_eq_lem_15176
  exact submodule_eq_lem_122.mpr ⟨c * h, fun P => by rw [matrix_linear_eq_lem_9438, hh P]⟩

private theorem submodule_mem_lem_438 (hI : ArtinGaloisStruct230) (hF : ArtinGaloisStruct182) (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216)
    (hC : ArtinGaloisStruct412) (hR : ArtinGaloisStruct296) (IsConvexMeasureExistsPred82 : AbsStruct76) (c : F)
    (hQ : FiniteDimensional k (↥(submoduleDef_68 k F) ⧸ ((submoduleDef_142 : Submodule k (Place k F → F)).comap
      (submoduleDef_68 k F).subtype ⊔ (prod_eq_lem_8 k F).comap (submoduleDef_68 k F).subtype))) :
    ∃ W : Submodule k ↥(submoduleDef_68 k F), FiniteDimensional k W ∧
      ∀ a ∈ (submoduleDef_142 : Submodule k (Place k F → F)).comap (submoduleDef_68 k F).subtype,
        matrixLinearDef_986 hM IsConvexMeasureExistsPred82 c a ∈ (submoduleDef_142 : Submodule k (Place k F → F)).comap (submoduleDef_68 k F).subtype ⊔ W := by
  have hE : ∀ P, matrixLinearDef_1382 k c P = max 0 (-(P.nat_deg_exists_lem c)) := matrix_linear_eq_lem_7246 IsConvexMeasureExistsPred82 c
  let X := (submoduleDef_214 hM hA hC (matrixLinearDef_1382 k c)).comap (submoduleDef_68 k F).subtype
  have h_log_hyp_334 : (submoduleDef_142 : Submodule k (Place k F → F)).comap (submoduleDef_68 k F).subtype ≤ X := by
    intro v core_arithmetic_eq_lem_15176
    have hv' : ∀ P : Place k F, (v : Place k F → F) P ∈ P.R := core_arithmetic_eq_lem_15176
    show ∀ P : Place k F, P.suppSumProdDef (-(matrixLinearDef_1382 k c P)) ((v : Place k F → F) P)
    intro P
    exact P.sum_mem_lem_1812 (by rw [hE]; exact neg_nonpos.mpr (le_max_left _ _)) ((hR k F P _).mp (hv' P))
  have := hF k F (matrixLinearDef_1382 k c)
  have hXB : FiniteDimensional k ↥(X ⊓ (prod_eq_lem_8 k F).comap (submoduleDef_68 k F).subtype) :=
    Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (matrixLinearDef_760 hI (matrixLinearDef_1382 k c)))
      fun v core_arithmetic_eq_lem_15176 => matrix_linear_mem_lem_2798 hI _ core_arithmetic_eq_lem_15176.1 core_arithmetic_eq_lem_15176.2
  obtain ⟨W, hW, h_le_hyp_4652⟩ := submodule_le_lem_108 _ _ X h_log_hyp_334 hQ hXB
  refine ⟨W, hW, fun a ha => h_le_hyp_4652 ?_⟩
  have ha' : ∀ P : Place k F, (a : Place k F → F) P ∈ P.R := ha
  show ∀ P : Place k F, P.suppSumProdDef (-(matrixLinearDef_1382 k c P)) (c * (a : Place k F → F) P)
  intro P
  have h := P.matrix_linear_le_lem_176 hM (Or.inr le_rfl : P.suppSumProdDef (P.nat_deg_exists_lem c) c) ((hR k F P _).mp (ha' P))
  refine P.sum_mem_lem_1812 ?_ h
  rw [hE]
  have := le_max_right 0 (-(P.nat_deg_exists_lem c))
  omega

private noncomputable def matrixLinearDef_1470 (P : Place k F) (f g : F) : F →ₗ[k] F :=
  submoduleDef_102 P ∘ₗ LinearMap.mulLeft k f ∘ₗ submoduleDef_102 P ∘ₗ LinearMap.mulLeft k g -
    submoduleDef_102 P ∘ₗ LinearMap.mulLeft k g ∘ₗ submoduleDef_102 P ∘ₗ LinearMap.mulLeft k f

omit [MatrixLinearNs232 k F] in
private theorem matrix_linear_eq_zero_lem_44 (P : Place k F) (f g u : F) : matrixLinearDef_1470 P f g u ∈ P.R := by
  simp only [matrixLinearDef_1470, LinearMap.sub_apply, LinearMap.comp_apply]
  exact sub_mem (submodule_mem_lem_238 P _) (submodule_mem_lem_238 P _)

omit [MatrixLinearNs232 k F] in
private theorem matrix_linear_eq_zero_lem_446 (P : Place k F) {f g u : F} (hf : f ∈ P.R) (hg : g ∈ P.R)
    (hu : u ∈ P.R) : matrixLinearDef_1470 P f g u = 0 := by
  simp only [matrixLinearDef_1470, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
  rw [matrix_linear_eq_lem_11000 P (mul_mem hg hu), matrix_linear_eq_lem_11000 P (mul_mem hf (mul_mem hg hu)),
    matrix_linear_eq_lem_11000 P (mul_mem hf hu), matrix_linear_eq_lem_11000 P (mul_mem hg (mul_mem hf hu))]
  ring

omit [MatrixLinearNs232 k F] in
private theorem matrix_linear_eq_zero_lem_1120 (P : Place k F) {f g : F} (hf : f ∈ P.R) (hg : g ∈ P.R) :
    matrixLinearDef_1470 P f g * matrixLinearDef_1470 P f g = 0 := by
  refine LinearMap.ext fun v => ?_
  rw [Module.End.mul_apply, LinearMap.zero_apply]
  exact matrix_linear_eq_zero_lem_446 P hf hg (matrix_linear_eq_zero_lem_44 P f g v)

omit [MatrixLinearNs232 k F] in
private theorem matrix_linear_eq_zero_lem_530 (hT : SubmoduleStruct26) (φ : F →ₗ[k] F) (h : φ * φ = 0) :
    artinGaloisDef_1542 φ = 0 := by
  have deriv_coeff_nat_deg_le_lem_6 : ∀ v, (φ ^ 2) v ∈ (⊥ : Submodule k F) := fun v => by simp [pow_two, h]
  have hinv : ∀ v ∈ (⊥ : Submodule k F), φ v ∈ (⊥ : Submodule k F) := fun v core_arithmetic_eq_lem_15176 => by
    rw [Submodule.mem_bot] at core_arithmetic_eq_lem_15176 ⊢
    rw [core_arithmetic_eq_lem_15176, map_zero]
  rw [(hT k F φ ⊥ 2 hinv inferInstance deriv_coeff_nat_deg_le_lem_6).2, Subsingleton.elim (φ.restrict hinv) 0, map_zero]

end ArtinGaloisNs760

theorem submodule_eq_lem_348 : AbsStruct76 → IsArtinGaloisEqPred1230 := by
  intro IsConvexMeasureExistsPred82 hV hL hT h_eq_hyp_1778 _ hI hF hM hA hC hR _ _ _ k F _ _ _ _ Φ f
  let A : Submodule k ↥(submoduleDef_68 k F) :=
    (submoduleDef_142 : Submodule k (Place k F → F)).comap (submoduleDef_68 k F).subtype
  let B : Submodule k ↥(submoduleDef_68 k F) := (prod_eq_lem_8 k F).comap (submoduleDef_68 k F).subtype
  let π := matrixLinearDef_924 (k := k) (F := F) hR
  let mF := matrixLinearDef_986 (k := k) hM IsConvexMeasureExistsPred82 f
  let mvpolyPolyProdDef_8 := matrixLinearDef_986 (k := k) hM IsConvexMeasureExistsPred82 Φ.x
  have h_mem_hyp_3446 : ∀ v, π v ∈ A := fun v P => submodule_mem_lem_238 P _
  have h_mem_hyp_314 : ∀ v ∈ A, π v = v := fun v core_arithmetic_eq_lem_15176 => Subtype.ext (funext fun P => matrix_linear_eq_lem_11000 P (core_arithmetic_eq_lem_15176 P))
  have := hF k F 0
  have hAB : FiniteDimensional k ↥(A ⊓ B) :=
    Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (matrixLinearDef_760 hI (0 : SchemesCurvesNs8 k F)))
      fun v core_arithmetic_eq_lem_15176 => matrix_linear_mem_lem_2798 hI _ (fun P => by simpa using (hR k F P _).mp (core_arithmetic_eq_lem_15176.1 P)) core_arithmetic_eq_lem_15176.2
  obtain ⟨γ, hγ⟩ := h_eq_hyp_1778 k F
  have h_eq_hyp_7572 := (hγ 0).1
  have hle : Submodule.comap (submoduleDef_68 k F).subtype (submoduleDef_54 (0 : SchemesCurvesNs8 k F) ⊔ prod_eq_lem_8 k F) ≤ A ⊔ B := by
    intro v core_arithmetic_eq_lem_15176
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp core_arithmetic_eq_lem_15176
    have ha' : a ∈ (submoduleDef_142 : Submodule k (Place k F → F)) := submodule_le_lem_256 hR ha
    have h_le_hyp_12114 : a ∈ submoduleDef_68 k F := submodule_le_lem_104 hR ha'
    have h_mvpoly_poly_mem_hyp_4 : b ∈ submoduleDef_68 k F := by
      have hb' : b = (v : Place k F → F) - a := eq_sub_of_add_eq' hab
      rw [hb']
      exact sub_mem v.2 h_le_hyp_12114
    exact Submodule.mem_sup.mpr ⟨⟨a, h_le_hyp_12114⟩, ha', ⟨b, h_mvpoly_poly_mem_hyp_4⟩, hb, Subtype.ext hab⟩
  have hQ : FiniteDimensional k (↥(submoduleDef_68 k F) ⧸ (A ⊔ B)) :=
    Module.Finite.of_surjective (Submodule.mapQ _ (A ⊔ B) LinearMap.id fun v core_arithmetic_eq_lem_15176 => hle core_arithmetic_eq_lem_15176)
      fun y => Submodule.Quotient.induction_on _ y fun x => ⟨Submodule.Quotient.mk x, rfl⟩
  have hcomm : mF ∘ₗ mvpolyPolyProdDef_8 = mvpolyPolyProdDef_8 ∘ₗ mF := LinearMap.ext fun v => Subtype.ext (funext fun P => by
    simp only [LinearMap.comp_apply]
    rw [matrix_linear_eq_lem_9438, matrix_linear_eq_lem_9438, matrix_linear_eq_lem_9438, matrix_linear_eq_lem_9438]
    ring)
  obtain ⟨-, h_mem_hyp_1406⟩ := hV k ↥(submoduleDef_68 k F) A B π mF mvpolyPolyProdDef_8 h_mem_hyp_3446 h_mem_hyp_314 hAB hQ
    (fun _ core_arithmetic_eq_lem_15176 => matrix_linear_mem_lem_612 hM IsConvexMeasureExistsPred82 f core_arithmetic_eq_lem_15176) (fun _ core_arithmetic_eq_lem_15176 => matrix_linear_mem_lem_612 hM IsConvexMeasureExistsPred82 Φ.x core_arithmetic_eq_lem_15176) hcomm
    (submodule_mem_lem_438 hI hF hM hA hC hR IsConvexMeasureExistsPred82 f hQ) (submodule_mem_lem_438 hI hF hM hA hC hR IsConvexMeasureExistsPred82 Φ.x hQ)
  have h_compact_hyp_6 : ∀ v P, ((π ∘ₗ mF ∘ₗ π ∘ₗ mvpolyPolyProdDef_8 - π ∘ₗ mvpolyPolyProdDef_8 ∘ₗ π ∘ₗ mF) v : Place k F → F) P =
      matrixLinearDef_1470 P f Φ.x ((v : Place k F → F) P) := fun _ _ => rfl
  have hfin := (abs_not_lem (k := k) IsConvexMeasureExistsPred82 f).union (abs_not_lem (k := k) IsConvexMeasureExistsPred82 Φ.x)
  have hnS : ∀ P ∉ hfin.toFinset, f ∈ P.R ∧ Φ.x ∈ P.R := fun P hP => by
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hP
    exact ⟨(hR k F P f).mpr hP.1, (hR k F P _).mpr hP.2⟩
  have hres : ∀ P, artinGaloisDef_1542 (matrixLinearDef_1470 P f Φ.x) = Φ.tensor_liouville_le_lem_2 P f := fun P => by
    have h := (hL k F Φ P f Φ.x (submoduleDef_102 P) (submodule_mem_lem_238 P) fun _ core_arithmetic_eq_lem_15176 => matrix_linear_eq_lem_11000 P core_arithmetic_eq_lem_15176).2
    rw [Φ.hD, mul_one] at h
    exact h
  obtain ⟨-, hsum⟩ := sum_mem_lem_600 hT _ (fun P => matrixLinearDef_1470 P f Φ.x) h_compact_hyp_6 hfin.toFinset
    (fun P hP => matrix_linear_eq_zero_lem_1120 P (hnS P hP).1 (hnS P hP).2)
    (fun P _ => (hL k F Φ P f Φ.x (submoduleDef_102 P) (submodule_mem_lem_238 P) fun _ core_arithmetic_eq_lem_15176 => matrix_linear_eq_lem_11000 P core_arithmetic_eq_lem_15176).1)
  refine ⟨hfin.toFinset, fun P hP => ?_, ?_⟩
  · rw [← hres P]
    exact matrix_linear_eq_zero_lem_530 hT _ (matrix_linear_eq_zero_lem_1120 P (hnS P hP).1 (hnS P hP).2)
  · calc ∑ P ∈ hfin.toFinset, Φ.tensor_liouville_le_lem_2 P f
        = ∑ P ∈ hfin.toFinset, artinGaloisDef_1542 (matrixLinearDef_1470 P f Φ.x) :=
          (Finset.sum_congr rfl fun P _ => hres P).symm
      _ = artinGaloisDef_1542 (π ∘ₗ mF ∘ₗ π ∘ₗ mvpolyPolyProdDef_8 - π ∘ₗ mvpolyPolyProdDef_8 ∘ₗ π ∘ₗ mF) := hsum.symm
      _ = 0 := h_mem_hyp_1406

end Arithmetic2.CoreArithmeticNs3662
