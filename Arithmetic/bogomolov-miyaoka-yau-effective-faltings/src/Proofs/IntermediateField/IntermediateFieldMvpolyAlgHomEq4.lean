import Proofs.General.AuxLemmas639

noncomputable section

open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_956

namespace aux_sym_5167.AuxNs5216.IntermediateFieldMvpolyNs66

section Homogeneous

variable {σ k F : Type} [Field k] [Field F] [Algebra k F]

theorem aeval_lem_22 {φ : MvPolynomial σ k} {n : ℕ} (hφ : φ.IsHomogeneous n) (c : F)
    (v : σ → F) : aeval (fun i => c * v i) φ = c ^ n * aeval v φ := by
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have aux_sym_8921 : ∑ i ∈ d.support, d i = n := by
    have := hφ (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [← aux_sym_8921, ← Finset.prod_pow_eq_pow_sum]
  simp only [mul_pow, Finset.prod_mul_distrib]
  ring

variable {M : ℕ}

def mvpolyFinsetSumDef_6 (P : MvPolynomial (Fin (M + 1)) k) : MvPolynomial (Fin (M + 1)) k :=
  ∑ e ∈ Finset.range (P.totalDegree + 1), X 0 ^ (P.totalDegree - e) * homogeneousComponent e P

theorem mvpoly_lem_298 (P : MvPolynomial (Fin (M + 1)) k) :
    (mvpolyFinsetSumDef_6 P).IsHomogeneous P.totalDegree := by
  refine IsHomogeneous.sum _ _ _ fun e he => ?_
  have h := (isHomogeneous_X_pow (R := k) (0 : Fin (M + 1)) (P.totalDegree - e)).mul
    (homogeneousComponent_isHomogeneous e P)
  rwa [Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp he))] at h

theorem aeval_eq_of_mvpoly_lem_19 {v : Fin (M + 1) → F} (aux_sym_6589 : v 0 = 1) (P : MvPolynomial (Fin (M + 1)) k) :
    aeval v (mvpolyFinsetSumDef_6 P) = aeval v P := by
  conv_rhs => rw [← sum_homogeneousComponent P]
  simp [mvpolyFinsetSumDef_6, aux_sym_6589, map_sum]

theorem mvpoly_aeval_eq_lem_74 (y : Fin (M + 1) → F) (h0 : y 0 ≠ 0) (P : MvPolynomial (Fin (M + 1)) k) :
    aeval (fun i => (y 0)⁻¹ * y i) P = (y 0)⁻¹ ^ P.totalDegree * aeval y (mvpolyFinsetSumDef_6 P) := by
  rw [← aeval_eq_of_mvpoly_lem_19 (v := fun i => (y 0)⁻¹ * y i) (inv_mul_cancel₀ h0),
    aeval_lem_22 (mvpoly_lem_298 P)]

end Homogeneous

section Fractions

variable {σ k K F : Type} [Field k] [Field K] [Field F] [Algebra k K] [Algebra k F]
  {x : σ → K} {v : σ → F}

variable (x v) in
def AuxNs6069 (a : K) (PQ : MvPolynomial σ k × MvPolynomial σ k) : Prop :=
  aeval v PQ.2 ≠ 0 ∧ aeval x PQ.2 * a = aeval x PQ.1

theorem of_mvpoly_lem_206 {a b : K} {PQ h_step_2447 : MvPolynomial σ k × MvPolynomial σ k} (ha : AuxNs6069 x v a PQ)
    (hb : AuxNs6069 x v b h_step_2447) :
    AuxNs6069 x v (a + b) (PQ.1 * h_step_2447.2 + h_step_2447.1 * PQ.2, PQ.2 * h_step_2447.2) := by
  refine ⟨by simpa using mul_ne_zero ha.1 hb.1, ?_⟩
  simp only [map_mul, map_add]
  linear_combination aeval x h_step_2447.2 * ha.2 + aeval x PQ.2 * hb.2

theorem aux_lem_31086 {a b : K} {PQ h_step_2447 : MvPolynomial σ k × MvPolynomial σ k} (ha : AuxNs6069 x v a PQ)
    (hb : AuxNs6069 x v b h_step_2447) : AuxNs6069 x v (a * b) (PQ.1 * h_step_2447.1, PQ.2 * h_step_2447.2) := by
  refine ⟨by simpa using mul_ne_zero ha.1 hb.1, ?_⟩
  simp only [map_mul]
  linear_combination (aeval x h_step_2447.2 * b) * ha.2 + aeval x PQ.1 * hb.2

theorem of_mvpoly_lem_51 {a : K} {PQ : MvPolynomial σ k × MvPolynomial σ k} (ha : AuxNs6069 x v a PQ) :
    AuxNs6069 x v (-a) (-PQ.1, PQ.2) := by
  refine ⟨ha.1, ?_⟩
  simp only [map_neg]
  linear_combination -ha.2

theorem alg_hom_lem_177 (c : k) : AuxNs6069 x v (algebraMap k K c) (C c, 1) := by
  simp [AuxNs6069]

theorem mvpoly_lem_177 (i : σ) : AuxNs6069 x v (x i) ((X i : MvPolynomial σ k), 1) := by
  simp [AuxNs6069]

variable (k x v) in
def auxDef_3397 : Prop := ∀ P : MvPolynomial σ k, aeval x P = 0 → aeval v P = 0

theorem aeval_eq_of_mvpoly_lem_50 (aux_sym_6589 : auxDef_3397 k x v) {a : K} {PQ h_step_2447 : MvPolynomial σ k × MvPolynomial σ k}
    (h : AuxNs6069 x v a PQ) (h' : AuxNs6069 x v a h_step_2447) :
    aeval v PQ.1 / aeval v PQ.2 = aeval v h_step_2447.1 / aeval v h_step_2447.2 := by
  rw [div_eq_div_iff h.1 h'.1]
  have := aux_sym_6589 (PQ.1 * h_step_2447.2 - h_step_2447.1 * PQ.2) (by simp only [map_sub, map_mul, ← h.2, ← h'.2]; ring)
  simpa [map_sub, map_mul, sub_eq_zero] using this

variable (k x v) in
def mvpolySubringDef_2 : Subring K where
  carrier := {a | ∃ PQ : MvPolynomial σ k × MvPolynomial σ k, AuxNs6069 x v a PQ}
  mul_mem' := fun ⟨_, ha⟩ ⟨_, hb⟩ => ⟨_, aux_lem_31086 ha hb⟩
  one_mem' := ⟨(1, 1), by simp [AuxNs6069]⟩
  add_mem' := fun ⟨_, ha⟩ ⟨_, hb⟩ => ⟨_, of_mvpoly_lem_206 ha hb⟩
  zero_mem' := ⟨(0, 1), by simp [AuxNs6069]⟩
  neg_mem' := fun ⟨_, ha⟩ => ⟨_, of_mvpoly_lem_51 ha⟩

theorem mvpoly_iff_lem_3 {a : K} :
    a ∈ mvpolySubringDef_2 k x v ↔ ∃ PQ : MvPolynomial σ k × MvPolynomial σ k, AuxNs6069 x v a PQ :=
  Iff.rfl

variable (k x v) in
def aux_decl_9 (a : mvpolySubringDef_2 k x v) : MvPolynomial σ k × MvPolynomial σ k :=
  (mvpoly_iff_lem_3.mp a.2).choose

theorem aux_lem_14844 (a : mvpolySubringDef_2 k x v) : AuxNs6069 x v a (aux_decl_9 k x v a) :=
  (mvpoly_iff_lem_3.mp a.2).choose_spec

variable (k x v) in
def aevalDef_17 (a : mvpolySubringDef_2 k x v) : F := aeval v (aux_decl_9 k x v a).1 / aeval v (aux_decl_9 k x v a).2

theorem aeval_eq_of_mvpoly_lem_70 (aux_sym_6589 : auxDef_3397 k x v) {a : mvpolySubringDef_2 k x v}
    {PQ : MvPolynomial σ k × MvPolynomial σ k} (h : AuxNs6069 x v a PQ) :
    aevalDef_17 k x v a = aeval v PQ.1 / aeval v PQ.2 :=
  aeval_eq_of_mvpoly_lem_50 aux_sym_6589 (aux_lem_14844 a) h

def auxDef_11758 (aux_sym_6589 : auxDef_3397 k x v) : AuxStruct13 K F where
  A := mvpolySubringDef_2 k x v
  φ :=
    { toFun := aevalDef_17 k x v
      map_one' := by
        rw [aeval_eq_of_mvpoly_lem_70 aux_sym_6589 (a := 1) (PQ := (1, 1)) (by simp [AuxNs6069])]
        simp
      map_mul' := fun a b => by
        rw [aeval_eq_of_mvpoly_lem_70 aux_sym_6589 (aux_lem_31086 (aux_lem_14844 a) (aux_lem_14844 b)), aevalDef_17,
          aevalDef_17, map_mul, map_mul, mul_div_mul_comm]
      map_zero' := by
        rw [aeval_eq_of_mvpoly_lem_70 aux_sym_6589 (a := 0) (PQ := (0, 1)) (by simp [AuxNs6069])]
        simp
      map_add' := fun a b => by
        rw [aeval_eq_of_mvpoly_lem_70 aux_sym_6589 (of_mvpoly_lem_206 (aux_lem_14844 a) (aux_lem_14844 b)), aevalDef_17,
          aevalDef_17, div_add_div _ _ (aux_lem_14844 a).1 (aux_lem_14844 b).1]
        simp only [map_mul, map_add]
        ring }

theorem aeval_eq_of_mvpoly_lem_159 (aux_sym_6589 : auxDef_3397 k x v) {a : K} {PQ : MvPolynomial σ k × MvPolynomial σ k}
    (h : AuxNs6069 x v a PQ) : (auxDef_11758 aux_sym_6589).val a = aeval v PQ.1 / aeval v PQ.2 := by
  have ha : a ∈ (auxDef_11758 aux_sym_6589).A := ⟨PQ, h⟩
  simp only [AuxStruct13.val, ha, ↓reduceDIte]
  exact aeval_eq_of_mvpoly_lem_70 aux_sym_6589 (a := ⟨a, ha⟩) h

end Fractions

end aux_sym_5167.AuxNs5216.IntermediateFieldMvpolyNs66

namespace aux_sym_5167.AuxNs5216

open IntermediateFieldMvpolyNs66

theorem aux_lem_11377 : mvpolyAlgHomFinsetDef_2 := by
  intro k K _ _ _ Y T
  classical
  have hT : ∀ t : K, ∃ PQ : MvPolynomial (Fin (Y.M + 1)) k × MvPolynomial (Fin (Y.M + 1)) k,
      aeval Y.x PQ.2 ≠ 0 ∧ aeval Y.x PQ.2 * t = aeval Y.x PQ.1 := by
    intro t
    have ht : t ∈ IntermediateField.adjoin k (Set.range Y.x) := Y.intermediate_field_fld_3 ▸ IntermediateField.mem_top
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_range_iff k Y.x t).mp ht
    by_cases hs : aeval Y.x s = 0
    · exact ⟨(0, 1), by simp, by simp [hrs, hs]⟩
    · exact ⟨(r, s), hs, by rw [hrs]; field_simp⟩
  choose PQ hPQ using hT
  refine ⟨X 0 * ∏ t ∈ T, mvpolyFinsetSumDef_6 (PQ t).2, 1 + ∑ t ∈ T, (PQ t).2.totalDegree,
    (isHomogeneous_X _ _).mul (IsHomogeneous.prod _ _ _ fun t _ => mvpoly_lem_298 _), ?_, ?_⟩
  · simp only [map_mul, map_prod, aeval_X, Y.x_zero, one_mul, aeval_eq_of_mvpoly_lem_19 Y.x_zero]
    exact Finset.prod_ne_zero_iff.mpr fun t _ => (hPQ t).1
  · intro F _ _ y hy hG
    simp only [map_mul, map_prod, aeval_X] at hG
    have h0 : y 0 ≠ 0 := left_ne_zero_of_mul hG
    have aux_sym_4786 := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hG)
    have aux_sym_6589 : auxDef_3397 k Y.x fun i => (y 0)⁻¹ * y i := by
      intro P hP
      rw [mvpoly_aeval_eq_lem_74 y h0, hy.2 _ _ (mvpoly_lem_298 P)
        (by rw [aeval_eq_of_mvpoly_lem_19 Y.x_zero]; exact hP), mul_zero]
    refine ⟨auxDef_11758 aux_sym_6589, fun t ht => mvpoly_iff_lem_3.mpr ⟨PQ t, And.intro ?_ (hPQ t).2⟩, fun c => ?_,
      fun i => ⟨mvpoly_iff_lem_3.mpr ⟨_, mvpoly_lem_177 i⟩, ?_⟩⟩
    · rw [mvpoly_aeval_eq_lem_74 y h0]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h0)) (aux_sym_4786 t ht)
    · rw [aeval_eq_of_mvpoly_lem_159 aux_sym_6589 (alg_hom_lem_177 c)]
      simp
    · rw [aeval_eq_of_mvpoly_lem_159 aux_sym_6589 (mvpoly_lem_177 i)]
      simp [h0]

end aux_sym_5167.AuxNs5216
