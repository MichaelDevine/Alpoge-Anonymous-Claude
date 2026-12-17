import Proofs.IntermediateField.IntermediateFieldDerivationTrace
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

namespace aux_sym_5167.AuxNs6291

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private theorem submodule_le_lem_16 {V : Type} [AddCommGroup V] [Module k V]
    (A B X : Submodule k V) (h_step_34477 : A ≤ X) (hQ : FiniteDimensional k (V ⧸ (A ⊔ B)))
    (hXB : FiniteDimensional k ↥(X ⊓ B)) :
    ∃ W : Submodule k V, FiniteDimensional k W ∧ X ≤ A ⊔ W := by
  set p : Submodule k X := Submodule.comap X.subtype (A ⊔ B) with hp
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl p
  have aux_sym_5181 : LinearMap.ker ((A ⊔ B).mkQ ∘ₗ X.subtype) = p := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have hfin : FiniteDimensional k (X ⧸ p) := by
    rw [← aux_sym_5181]
    exact Module.Finite.equiv (LinearMap.quotKerEquivRange _).symm
  have h_step_16312 : FiniteDimensional k q := Module.Finite.equiv (Submodule.quotientEquivOfIsCompl p q hq)
  refine ⟨q.map X.subtype ⊔ (X ⊓ B), inferInstance, ?_⟩
  intro x hx
  have htop : (⟨x, hx⟩ : X) ∈ p ⊔ q := by rw [hq.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp htop
  have h_step_44705 : (y : V) ∈ (A ⊔ B) ⊓ X := ⟨hy, y.2⟩
  rw [sup_inf_assoc_of_le B h_step_34477] at h_step_44705
  have hx' : x = (y : V) + (z : V) := by rw [← Submodule.coe_add, hyz]
  rw [hx']
  refine Submodule.add_mem _ ?_ ?_
  · refine (sup_le_sup_left ?_ A) h_step_44705
    exact le_trans (by rw [inf_comm]) le_sup_right
  · exact Submodule.mem_sup_right (Submodule.mem_sup_left ⟨z, hz, rfl⟩)

private theorem eq_of_linear_map_lem_8 (C : ↥(submoduleDef_28 k F) →ₗ[k] ↥(submoduleDef_28 k F))
    (c : aux_sym_9762 k F → F →ₗ[k] F)
    (hC : ∀ v P, (C v : aux_sym_9762 k F → F) P = c P ((v : aux_sym_9762 k F → F) P)) (j : ℕ)
    (v : ↥(submoduleDef_28 k F)) (P : aux_sym_9762 k F) :
    ((C ^ j) v : aux_sym_9762 k F → F) P = (c P ^ j) ((v : aux_sym_9762 k F → F) P) := by
  induction j generalizing v with
  | zero => simp
  | succ j ih => rw [pow_succ, Module.End.mul_apply, ih, hC, pow_succ, Module.End.mul_apply]

private theorem aux_mem_lem_2565 (P : aux_sym_9762 k F) (w : F) :
    (Pi.single P w : aux_sym_9762 k F → F) ∈ submoduleDef_28 k F := by
  apply Submodule.subset_span
  refine (Set.finite_singleton P).subset fun Q hQ => ?_
  by_contra aux_sym_8036
  exact hQ (by rw [Pi.single_eq_of_ne aux_sym_8036]; exact Or.inl rfl)

private theorem sum_eq_of_linear_map_finset_lem_2 (hT : traceSubmoduleLinearMapDef) (C : ↥(submoduleDef_28 k F) →ₗ[k] ↥(submoduleDef_28 k F))
    (c : aux_sym_9762 k F → F →ₗ[k] F)
    (hC : ∀ v P, (C v : aux_sym_9762 k F → F) P = c P ((v : aux_sym_9762 k F → F) P))
    (S : Finset (aux_sym_9762 k F)) (hS : ∀ P ∉ S, c P * c P = 0) (hP : ∀ P ∈ S, linearMapDef_57 (c P)) :
    linearMapDef_57 C ∧ traceLinearMapDef_3 C = ∑ P ∈ S, traceLinearMapDef_3 (c P) := by
  choose n hn using hP
  let m : aux_sym_9762 k F → ℕ := fun P => if h : P ∈ S then n P h else 0
  let aux_sym_7879 : aux_sym_9762 k F → Submodule k F :=
    fun P => if P ∈ S then LinearMap.range (c P ^ m P) else ⊥
  have h_step_19773 : ∀ P (h : P ∈ S), m P = n P h := fun P h => by simp [m, h]
  have h_step_35186 : ∀ P ∈ S, aux_sym_7879 P = LinearMap.range (c P ^ m P) := fun P h => by simp [aux_sym_7879, h]
  have h_step_55007 : ∀ P ∉ S, aux_sym_7879 P = ⊥ := fun P h => by simp [aux_sym_7879, h]
  have h_step_14563 : ∀ P ∈ S, FiniteDimensional k ↥(aux_sym_7879 P) := fun P h => by
    rw [h_step_35186 P h, h_step_19773 P h]; exact hn P h
  have h_step_35370 : ∀ P, ∀ w ∈ aux_sym_7879 P, c P w ∈ aux_sym_7879 P := by
    intro P w hw
    by_cases h : P ∈ S
    · rw [h_step_35186 P h] at hw ⊢
      obtain ⟨u, rfl⟩ := hw
      refine ⟨c P u, ?_⟩
      have := congrArg (fun φ : F →ₗ[k] F => φ u) ((Commute.refl (c P)).pow_left (m P)).eq
      simpa using this
    · rw [h_step_55007 P h, Submodule.mem_bot] at hw ⊢
      rw [hw, map_zero]
  let W : Submodule k ↥(submoduleDef_28 k F) := (Submodule.pi Set.univ aux_sym_7879).comap (submoduleDef_28 k F).subtype
  have h_step_23287 : ∀ v, v ∈ W ↔ ∀ P, (v : aux_sym_9762 k F → F) P ∈ aux_sym_7879 P := by
    intro v; simp [W, Submodule.mem_pi]
  have hinv : ∀ v ∈ W, C v ∈ W := by
    intro v aux_sym_6589
    rw [h_step_23287] at aux_sym_6589 ⊢
    intro P
    rw [hC]
    exact h_step_35370 P _ (aux_sym_6589 P)
  have aux_sym_5406 : ∀ v, (C ^ ((∑ P ∈ S, m P) + 2)) v ∈ W := by
    intro v
    rw [h_step_23287]
    intro P
    rw [eq_of_linear_map_lem_8 C c hC]
    by_cases h : P ∈ S
    · rw [h_step_35186 P h]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le
        ((Finset.single_le_sum (fun Q _ => Nat.zero_le (m Q)) h).trans (Nat.le_add_right _ 2))
      rw [hd, pow_add, Module.End.mul_apply]
      exact LinearMap.mem_range_self _ _
    · rw [h_step_55007 P h, Submodule.mem_bot, pow_add, pow_two, hS P h, mul_zero, LinearMap.zero_apply]
  let pr : ∀ P, ↥W →ₗ[k] ↥(aux_sym_7879 P) := fun P => LinearMap.codRestrict (aux_sym_7879 P)
    ((LinearMap.proj P).comp ((submoduleDef_28 k F).subtype.comp W.subtype)) (fun v => (h_step_23287 v.1).1 v.2 P)
  have h_step_620 : ∀ P (w : ↥(aux_sym_7879 P)), (⟨Pi.single P (w : F), aux_mem_lem_2565 P w⟩ : ↥(submoduleDef_28 k F)) ∈ W := by
    intro P w
    rw [h_step_23287]
    intro Q
    by_cases hQ : Q = P
    · subst hQ; simp
    · simp only [Pi.single_eq_of_ne hQ]; exact (aux_sym_7879 Q).zero_mem
  let ι : ∀ P, ↥(aux_sym_7879 P) →ₗ[k] ↥W := fun P => LinearMap.codRestrict W
    (LinearMap.codRestrict (submoduleDef_28 k F) ((LinearMap.single k (fun _ : aux_sym_9762 k F => F) P).comp
      (aux_sym_7879 P).subtype) (fun w => aux_mem_lem_2565 P w)) (fun w => h_step_620 P w)
  have h_step_7016 : ∀ P (w : ↥(aux_sym_7879 P)), (((ι P w : ↥(submoduleDef_28 k F))) : aux_sym_9762 k F → F) = Pi.single P (w : F) :=
    fun P w => rfl
  have h_step_41876 : ∀ P (v : ↥W), ((pr P v : F)) = ((v : ↥(submoduleDef_28 k F)) : aux_sym_9762 k F → F) P :=
    fun P v => rfl
  have hsum : ∀ v : ↥W, ∑ P ∈ S, ι P (pr P v) = v := by
    intro v
    apply Subtype.ext; apply Subtype.ext; funext Q
    simp only [Submodule.coe_sum, Finset.sum_apply, h_step_7016, h_step_41876]
    rw [Finset.sum_pi_single]
    split_ifs with hQ
    · rfl
    · have := (h_step_23287 v.1).1 v.2 Q
      rw [h_step_55007 Q hQ, Submodule.mem_bot] at this
      exact this.symm
  have : ∀ P : ↥S, FiniteDimensional k ↥(aux_sym_7879 (P : aux_sym_9762 k F)) := fun P => h_step_14563 P.1 P.2
  have h_step_11382 : FiniteDimensional k ↥W := by
    refine FiniteDimensional.of_injective (LinearMap.pi fun P : ↥S => pr P.1) ?_
    intro v w hvw
    rw [← hsum v, ← hsum w]
    refine Finset.sum_congr rfl fun P hP => ?_
    have := congrFun hvw ⟨P, hP⟩
    simp only [LinearMap.pi_apply] at this
    rw [this]
  obtain ⟨hfin, aux_sym_6778⟩ := hT k _ C W _ hinv h_step_11382 aux_sym_5406
  refine ⟨hfin, aux_sym_6778.trans ?_⟩
  have hsplit : C.restrict hinv = ∑ P ∈ S, (C.restrict hinv ∘ₗ ι P) ∘ₗ pr P := by
    refine LinearMap.ext fun v => ?_
    conv_lhs => rw [← hsum v]
    rw [map_sum, LinearMap.sum_apply]
    rfl
  rw [hsplit, map_sum]
  refine Finset.sum_congr rfl fun P hP => ?_
  have := h_step_14563 P hP
  rw [LinearMap.trace_comp_comm']
  have h_step_45280 : ∀ w, (c P ^ m P) w ∈ aux_sym_7879 P := by
    intro w; rw [h_step_35186 P hP]; exact LinearMap.mem_range_self _ _
  rw [(hT k F (c P) (aux_sym_7879 P) (m P) (h_step_35370 P) (h_step_14563 P hP) h_step_45280).2]
  congr 1
  refine LinearMap.ext fun w => Subtype.ext ?_
  change ((C ((ι P w : ↥(submoduleDef_28 k F)))) : aux_sym_9762 k F → F) P = c P w
  rw [hC, h_step_7016, Pi.single_eq_same]

private def submoduleDef_151 (P : aux_sym_9762 k F) : Submodule k F where
  carrier := P.R
  add_mem' := P.R.add_mem _ _
  zero_mem' := P.R.zero_mem
  smul_mem' c a ha := by
    rw [Algebra.smul_def]
    exact P.R.mul_mem _ _ (P.alg_hom_fld_13 c) ha

private noncomputable def submoduleLinearMapDef_5 (P : aux_sym_9762 k F) : F →ₗ[k] F :=
  (submoduleDef_151 P).subtype ∘ₗ
    Submodule.projectionOnto _ _ (Submodule.exists_isCompl (submoduleDef_151 P)).choose_spec

private theorem aux_mem_lem_1378 (P : aux_sym_9762 k F) (v : F) : submoduleLinearMapDef_5 P v ∈ P.R := by
  simp only [submoduleLinearMapDef_5]
  exact (Submodule.projectionOnto _ _ (Submodule.exists_isCompl (submoduleDef_151 P)).choose_spec v).2

private theorem aux_eq_lem_12939 (P : aux_sym_9762 k F) {v : F} (aux_sym_6589 : v ∈ P.R) : submoduleLinearMapDef_5 P v = v := by
  have := Submodule.projectionOnto_apply_left
    (Submodule.exists_isCompl (submoduleDef_151 P)).choose_spec
    ⟨v, show v ∈ submoduleDef_151 P from aux_sym_6589⟩
  simpa [submoduleLinearMapDef_5] using congrArg Subtype.val this

private theorem aux_mem_lem_2321 {α : aux_sym_9762 k F → F}
    (h : {P : aux_sym_9762 k F | ¬ P.aux_decl_218 0 (α P)}.Finite) : α ∈ submoduleDef_28 k F :=
  Submodule.subset_span h

private theorem aux_iff_lem_548 {α : aux_sym_9762 k F → F} : α ∈ aux_decl_431 k F ↔ ∃ h : F, ∀ P, α P = h := by
  simp only [aux_decl_431, LinearMap.mem_range]
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨h, fun _ => rfl⟩
  · rintro ⟨h, hh⟩
    exact ⟨h, funext fun P => (hh P).symm⟩

private def aux_sym_4617 : Submodule k (aux_sym_9762 k F → F) where
  carrier := {α | ∀ P, α P ∈ P.R}
  add_mem' ha hb P := P.R.add_mem _ _ (ha P) (hb P)
  zero_mem' P := P.R.zero_mem
  smul_mem' c α hα P := by
    show c • α P ∈ P.R
    rw [Algebra.smul_def]
    exact P.R.mul_mem _ _ (P.alg_hom_fld_13 c) (hα P)

section AuxNs1830

variable [AuxNs699 k F]


private theorem aux_lem_8206 (aux_sym_5944 : auxDef_9554) (c : F) :
    {P : aux_sym_9762 k F | ¬ P.aux_decl_218 0 c}.Finite := by
  by_cases hc : c = 0
  · exact Set.Finite.subset Set.finite_empty fun P hP => hP (Or.inl hc)
  · exact (aux_sym_5944 k F c hc).subset fun P hP h => hP (Or.inr (le_of_eq h.symm))

private theorem aux_mem_lem_1617 (hM : auxDef_6758) (aux_sym_5944 : auxDef_9554) (c : F) {α : aux_sym_9762 k F → F}
    (hα : α ∈ submoduleDef_28 k F) : (fun P => c * α P) ∈ submoduleDef_28 k F := by
  have h : submoduleDef_28 k F ≤ (submoduleDef_28 k F).comap
      (LinearMap.pi fun P : aux_sym_9762 k F => LinearMap.mulLeft k c ∘ₗ LinearMap.proj P) := by
    refine Submodule.span_le.mpr fun β hβ => ?_
    refine aux_mem_lem_2321 (((aux_lem_8206 aux_sym_5944 c).union hβ).subset fun P hP => ?_)
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hP (by simpa using P.aux_sym_1014 hM h.1 h.2)
  exact h hα

private noncomputable def linearMapDef_79 (hR : auxDef_6227) : ↥(submoduleDef_28 k F) →ₗ[k] ↥(submoduleDef_28 k F) :=
  (LinearMap.pi fun P : aux_sym_9762 k F => submoduleLinearMapDef_5 P ∘ₗ LinearMap.proj P).restrict fun _ _ =>
    aux_mem_lem_2321 (Set.finite_empty.subset fun P hP =>
      hP ((hR k F P _).mp (aux_mem_lem_1378 P _)))

private noncomputable def linearMapDef_84 (hM : auxDef_6758) (aux_sym_5944 : auxDef_9554) (c : F) :
    ↥(submoduleDef_28 k F) →ₗ[k] ↥(submoduleDef_28 k F) :=
  (LinearMap.pi fun P : aux_sym_9762 k F => LinearMap.mulLeft k c ∘ₗ LinearMap.proj P).restrict
    fun _ hα => aux_mem_lem_1617 hM aux_sym_5944 c hα


private def submoduleDef_91 (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173) (E : AuxNs84 k F) :
    Submodule k (aux_sym_9762 k F → F) where
  carrier := {α | ∀ P, P.aux_decl_218 (-(E P)) (α P)}
  add_mem' ha hb P := hA k F P _ _ _ (ha P) (hb P)
  zero_mem' P := Or.inl rfl
  smul_mem' c α hα P := by
    show P.aux_decl_218 _ (c • α P)
    rw [Algebra.smul_def]
    simpa using P.aux_sym_1014 hM (P.aux_sym_1816 hC c) (hα P)


private noncomputable def linearMapDef_65 (hI : auxDef_4706) (E : AuxNs84 k F) :
    ↥(aux_sym_2217 k E) →ₗ[k] ↥(submoduleDef_28 k F) :=
  LinearMap.codRestrict (submoduleDef_28 k F) (LinearMap.pi fun _ : aux_sym_9762 k F => (aux_sym_2217 k E).subtype)
    fun h => aux_mem_lem_2321 (E.support.finite_toSet.subset fun P hP => by
      by_contra hE
      have h_step_42058 : E P = 0 := by simpa using hE
      have := (hI k F E h).mp h.2 P
      rw [h_step_42058, neg_zero] at this
      exact hP this)


private theorem aux_eq_lem_13458 (hR : auxDef_6227) (v : ↥(submoduleDef_28 k F)) (P : aux_sym_9762 k F) :
    ((linearMapDef_79 hR v : ↥(submoduleDef_28 k F)) : aux_sym_9762 k F → F) P = submoduleLinearMapDef_5 P ((v : aux_sym_9762 k F → F) P) :=
  rfl

private theorem aux_eq_lem_11126 (hM : auxDef_6758) (aux_sym_5944 : auxDef_9554) (c : F) (v : ↥(submoduleDef_28 k F))
    (P : aux_sym_9762 k F) :
    ((linearMapDef_84 hM aux_sym_5944 c v : ↥(submoduleDef_28 k F)) : aux_sym_9762 k F → F) P = c * (v : aux_sym_9762 k F → F) P :=
  rfl

private theorem submodule_le_lem_39 (hR : auxDef_6227) :
    submoduleDef_21 (0 : AuxNs84 k F) ≤ (aux_sym_4617 : Submodule k (aux_sym_9762 k F → F)) :=
  Submodule.span_le.mpr fun _ hα P => (hR k F P _).mpr (by simpa using hα P)

private theorem submodule_le_lem_15 (hR : auxDef_6227) :
    (aux_sym_4617 : Submodule k (aux_sym_9762 k F → F)) ≤ submoduleDef_28 k F :=
  fun _ hα => aux_mem_lem_2321 (Set.finite_empty.subset fun P hP => hP ((hR k F P _).mp (hα P)))

private theorem aux_eq_lem_8429 (aux_sym_5944 : auxDef_9554) (c : F) (P : aux_sym_9762 k F) :
    auxDef_12060 k c P = max 0 (-(P.aux_sym_61 c)) := by
  unfold auxDef_12060
  refine AuxNs84.aux_eq_lem_7444 _ ?_ P
  by_cases hc : c = 0
  · subst hc
    simp [aux_sym_9762.aux_sym_210]
  · exact (aux_sym_5944 k F c hc).subset fun Q hQ h => hQ (by simp [h])

private theorem linear_map_mem_lem_10 (hI : auxDef_4706) (E : AuxNs84 k F) {v : ↥(submoduleDef_28 k F)}
    (aux_sym_6589 : ∀ P : aux_sym_9762 k F, P.aux_decl_218 (-(E P)) ((v : aux_sym_9762 k F → F) P)) (hd : (v : aux_sym_9762 k F → F) ∈ aux_decl_431 k F) :
    v ∈ LinearMap.range (linearMapDef_65 hI E) := by
  obtain ⟨h, hh⟩ := aux_iff_lem_548.mp hd
  have hL : h ∈ aux_sym_2217 k E := (hI k F E h).mpr fun P => hh P ▸ aux_sym_6589 P
  exact ⟨⟨h, hL⟩, Subtype.ext (funext fun P => (hh P).symm)⟩

private theorem aux_mem_lem_615 (hM : auxDef_6758) (aux_sym_5944 : auxDef_9554) (c : F) {v : ↥(submoduleDef_28 k F)}
    (aux_sym_6589 : (v : aux_sym_9762 k F → F) ∈ aux_decl_431 k F) :
    ((linearMapDef_84 hM aux_sym_5944 c v : ↥(submoduleDef_28 k F)) : aux_sym_9762 k F → F) ∈ aux_decl_431 k F := by
  obtain ⟨h, hh⟩ := aux_iff_lem_548.mp aux_sym_6589
  exact aux_iff_lem_548.mpr ⟨c * h, fun P => by rw [aux_eq_lem_11126, hh P]⟩

private theorem submodule_comap_mem_lem (hI : auxDef_4706) (hF : auxDef_3804) (hM : auxDef_6758) (hA : auxDef_4433)
    (hC : algHomDef_173) (hR : auxDef_6227) (aux_sym_5944 : auxDef_9554) (c : F)
    (hQ : FiniteDimensional k (↥(submoduleDef_28 k F) ⧸ ((aux_sym_4617 : Submodule k (aux_sym_9762 k F → F)).comap
      (submoduleDef_28 k F).subtype ⊔ (aux_decl_431 k F).comap (submoduleDef_28 k F).subtype))) :
    ∃ W : Submodule k ↥(submoduleDef_28 k F), FiniteDimensional k W ∧
      ∀ a ∈ (aux_sym_4617 : Submodule k (aux_sym_9762 k F → F)).comap (submoduleDef_28 k F).subtype,
        linearMapDef_84 hM aux_sym_5944 c a ∈ (aux_sym_4617 : Submodule k (aux_sym_9762 k F → F)).comap (submoduleDef_28 k F).subtype ⊔ W := by
  have hE : ∀ P, auxDef_12060 k c P = max 0 (-(P.aux_sym_61 c)) := aux_eq_lem_8429 aux_sym_5944 c
  let X := (submoduleDef_91 hM hA hC (auxDef_12060 k c)).comap (submoduleDef_28 k F).subtype
  have h_step_34477 : (aux_sym_4617 : Submodule k (aux_sym_9762 k F → F)).comap (submoduleDef_28 k F).subtype ≤ X := by
    intro v aux_sym_6589
    have hv' : ∀ P : aux_sym_9762 k F, (v : aux_sym_9762 k F → F) P ∈ P.R := aux_sym_6589
    show ∀ P : aux_sym_9762 k F, P.aux_decl_218 (-(auxDef_12060 k c P)) ((v : aux_sym_9762 k F → F) P)
    intro P
    exact P.aux_lem_27824 (by rw [hE]; exact neg_nonpos.mpr (le_max_left _ _)) ((hR k F P _).mp (hv' P))
  have := hF k F (auxDef_12060 k c)
  have hXB : FiniteDimensional k ↥(X ⊓ (aux_decl_431 k F).comap (submoduleDef_28 k F).subtype) :=
    Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (linearMapDef_65 hI (auxDef_12060 k c)))
      fun v aux_sym_6589 => linear_map_mem_lem_10 hI _ aux_sym_6589.1 aux_sym_6589.2
  obtain ⟨W, hW, h_step_16836⟩ := submodule_le_lem_16 _ _ X h_step_34477 hQ hXB
  refine ⟨W, hW, fun a ha => h_step_16836 ?_⟩
  have ha' : ∀ P : aux_sym_9762 k F, (a : aux_sym_9762 k F → F) P ∈ P.R := ha
  show ∀ P : aux_sym_9762 k F, P.aux_decl_218 (-(auxDef_12060 k c P)) (c * (a : aux_sym_9762 k F → F) P)
  intro P
  have h := P.aux_sym_1014 hM (Or.inr le_rfl : P.aux_decl_218 (P.aux_sym_61 c) c) ((hR k F P _).mp (ha' P))
  refine P.aux_lem_27824 ?_ h
  rw [hE]
  have := le_max_right 0 (-(P.aux_sym_61 c))
  omega

private noncomputable def linearMapDef_121 (P : aux_sym_9762 k F) (f g : F) : F →ₗ[k] F :=
  submoduleLinearMapDef_5 P ∘ₗ LinearMap.mulLeft k f ∘ₗ submoduleLinearMapDef_5 P ∘ₗ LinearMap.mulLeft k g -
    submoduleLinearMapDef_5 P ∘ₗ LinearMap.mulLeft k g ∘ₗ submoduleLinearMapDef_5 P ∘ₗ LinearMap.mulLeft k f

omit [AuxNs699 k F] in
private theorem aux_mem_lem_120 (P : aux_sym_9762 k F) (f g u : F) : linearMapDef_121 P f g u ∈ P.R := by
  simp only [linearMapDef_121, LinearMap.sub_apply, LinearMap.comp_apply]
  exact sub_mem (aux_mem_lem_1378 P _) (aux_mem_lem_1378 P _)

omit [AuxNs699 k F] in
private theorem aux_eq_zero_lem_614 (P : aux_sym_9762 k F) {f g u : F} (hf : f ∈ P.R) (hg : g ∈ P.R)
    (hu : u ∈ P.R) : linearMapDef_121 P f g u = 0 := by
  simp only [linearMapDef_121, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
  rw [aux_eq_lem_12939 P (mul_mem hg hu), aux_eq_lem_12939 P (mul_mem hf (mul_mem hg hu)),
    aux_eq_lem_12939 P (mul_mem hf hu), aux_eq_lem_12939 P (mul_mem hg (mul_mem hf hu))]
  ring

omit [AuxNs699 k F] in
private theorem aux_eq_zero_lem_1424 (P : aux_sym_9762 k F) {f g : F} (hf : f ∈ P.R) (hg : g ∈ P.R) :
    linearMapDef_121 P f g * linearMapDef_121 P f g = 0 := by
  refine LinearMap.ext fun v => ?_
  rw [Module.End.mul_apply, LinearMap.zero_apply]
  exact aux_eq_zero_lem_614 P hf hg (aux_mem_lem_120 P f g v)

omit [AuxNs699 k F] in
private theorem eq_zero_of_linear_map_lem_5 (hT : traceSubmoduleLinearMapDef) (φ : F →ₗ[k] F) (h : φ * φ = 0) :
    traceLinearMapDef_3 φ = 0 := by
  have aux_sym_5406 : ∀ v, (φ ^ 2) v ∈ (⊥ : Submodule k F) := fun v => by simp [pow_two, h]
  have hinv : ∀ v ∈ (⊥ : Submodule k F), φ v ∈ (⊥ : Submodule k F) := fun v aux_sym_6589 => by
    rw [Submodule.mem_bot] at aux_sym_6589 ⊢
    rw [aux_sym_6589, map_zero]
  rw [(hT k F φ ⊥ 2 hinv inferInstance aux_sym_5406).2, Subsingleton.elim (φ.restrict hinv) 0, map_zero]

end AuxNs1830

theorem aux_lem_24626 : auxDef_9554 → auxDef_8080 := by
  intro aux_sym_5944 hV hL hT h_step_10213 _ hI hF hM hA hC hR _ _ _ k F _ _ _ _ Φ f
  let A : Submodule k ↥(submoduleDef_28 k F) :=
    (aux_sym_4617 : Submodule k (aux_sym_9762 k F → F)).comap (submoduleDef_28 k F).subtype
  let B : Submodule k ↥(submoduleDef_28 k F) := (aux_decl_431 k F).comap (submoduleDef_28 k F).subtype
  let π := linearMapDef_79 (k := k) (F := F) hR
  let mF := linearMapDef_84 (k := k) hM aux_sym_5944 f
  let aux_sym_1718 := linearMapDef_84 (k := k) hM aux_sym_5944 Φ.x
  have h_step_44733 : ∀ v, π v ∈ A := fun v P => aux_mem_lem_1378 P _
  have h_step_3551 : ∀ v ∈ A, π v = v := fun v aux_sym_6589 => Subtype.ext (funext fun P => aux_eq_lem_12939 P (aux_sym_6589 P))
  have := hF k F 0
  have hAB : FiniteDimensional k ↥(A ⊓ B) :=
    Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (linearMapDef_65 hI (0 : AuxNs84 k F)))
      fun v aux_sym_6589 => linear_map_mem_lem_10 hI _ (fun P => by simpa using (hR k F P _).mp (aux_sym_6589.1 P)) aux_sym_6589.2
  obtain ⟨γ, hγ⟩ := h_step_10213 k F
  have h_step_43385 := (hγ 0).1
  have hle : Submodule.comap (submoduleDef_28 k F).subtype (submoduleDef_21 (0 : AuxNs84 k F) ⊔ aux_decl_431 k F) ≤ A ⊔ B := by
    intro v aux_sym_6589
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp aux_sym_6589
    have ha' : a ∈ (aux_sym_4617 : Submodule k (aux_sym_9762 k F → F)) := submodule_le_lem_39 hR ha
    have h_step_43564 : a ∈ submoduleDef_28 k F := submodule_le_lem_15 hR ha'
    have h_step_11398 : b ∈ submoduleDef_28 k F := by
      have hb' : b = (v : aux_sym_9762 k F → F) - a := eq_sub_of_add_eq' hab
      rw [hb']
      exact sub_mem v.2 h_step_43564
    exact Submodule.mem_sup.mpr ⟨⟨a, h_step_43564⟩, ha', ⟨b, h_step_11398⟩, hb, Subtype.ext hab⟩
  have hQ : FiniteDimensional k (↥(submoduleDef_28 k F) ⧸ (A ⊔ B)) :=
    Module.Finite.of_surjective (Submodule.mapQ _ (A ⊔ B) LinearMap.id fun v aux_sym_6589 => hle aux_sym_6589)
      fun y => Submodule.Quotient.induction_on _ y fun x => ⟨Submodule.Quotient.mk x, rfl⟩
  have hcomm : mF ∘ₗ aux_sym_1718 = aux_sym_1718 ∘ₗ mF := LinearMap.ext fun v => Subtype.ext (funext fun P => by
    simp only [LinearMap.comp_apply]
    rw [aux_eq_lem_11126, aux_eq_lem_11126, aux_eq_lem_11126, aux_eq_lem_11126]
    ring)
  obtain ⟨-, h_step_17180⟩ := hV k ↥(submoduleDef_28 k F) A B π mF aux_sym_1718 h_step_44733 h_step_3551 hAB hQ
    (fun _ aux_sym_6589 => aux_mem_lem_615 hM aux_sym_5944 f aux_sym_6589) (fun _ aux_sym_6589 => aux_mem_lem_615 hM aux_sym_5944 Φ.x aux_sym_6589) hcomm
    (submodule_comap_mem_lem hI hF hM hA hC hR aux_sym_5944 f hQ) (submodule_comap_mem_lem hI hF hM hA hC hR aux_sym_5944 Φ.x hQ)
  have h_step_10688 : ∀ v P, ((π ∘ₗ mF ∘ₗ π ∘ₗ aux_sym_1718 - π ∘ₗ aux_sym_1718 ∘ₗ π ∘ₗ mF) v : aux_sym_9762 k F → F) P =
      linearMapDef_121 P f Φ.x ((v : aux_sym_9762 k F → F) P) := fun _ _ => rfl
  have hfin := (aux_lem_8206 (k := k) aux_sym_5944 f).union (aux_lem_8206 (k := k) aux_sym_5944 Φ.x)
  have hnS : ∀ P ∉ hfin.toFinset, f ∈ P.R ∧ Φ.x ∈ P.R := fun P hP => by
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hP
    exact ⟨(hR k F P f).mpr hP.1, (hR k F P _).mpr hP.2⟩
  have hres : ∀ P, traceLinearMapDef_3 (linearMapDef_121 P f Φ.x) = Φ.aux_sym_81 P f := fun P => by
    have h := (hL k F Φ P f Φ.x (submoduleLinearMapDef_5 P) (aux_mem_lem_1378 P) fun _ aux_sym_6589 => aux_eq_lem_12939 P aux_sym_6589).2
    rw [Φ.hD, mul_one] at h
    exact h
  obtain ⟨-, hsum⟩ := sum_eq_of_linear_map_finset_lem_2 hT _ (fun P => linearMapDef_121 P f Φ.x) h_step_10688 hfin.toFinset
    (fun P hP => aux_eq_zero_lem_1424 P (hnS P hP).1 (hnS P hP).2)
    (fun P _ => (hL k F Φ P f Φ.x (submoduleLinearMapDef_5 P) (aux_mem_lem_1378 P) fun _ aux_sym_6589 => aux_eq_lem_12939 P aux_sym_6589).1)
  refine ⟨hfin.toFinset, fun P hP => ?_, ?_⟩
  · rw [← hres P]
    exact eq_zero_of_linear_map_lem_5 hT _ (aux_eq_zero_lem_1424 P (hnS P hP).1 (hnS P hP).2)
  · calc ∑ P ∈ hfin.toFinset, Φ.aux_sym_81 P f
        = ∑ P ∈ hfin.toFinset, traceLinearMapDef_3 (linearMapDef_121 P f Φ.x) :=
          (Finset.sum_congr rfl fun P _ => hres P).symm
      _ = traceLinearMapDef_3 (π ∘ₗ mF ∘ₗ π ∘ₗ aux_sym_1718 - π ∘ₗ aux_sym_1718 ∘ₗ π ∘ₗ mF) := hsum.symm
      _ = 0 := h_step_17180

end aux_sym_5167.AuxNs6291
