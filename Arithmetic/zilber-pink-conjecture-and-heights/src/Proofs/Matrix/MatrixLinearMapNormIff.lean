import Proofs.Matrix.MatrixSubmoduleLinearMap31
import Proofs.Matrix.MatrixNormFinsetEq
import Proofs.Convex.ConvexIntermediateFieldMatrix

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.L
open Matrix Finset
variable {n : ℕ} {L : MatrixSumStruct n} {y b v : Fin n → ℝ} {ι : Type} [Fintype ι] {e : ι → Fin n → ℝ}

theorem aux_iff_lem_1629 : b ∈ Lie.pp L y ↔ aux_sym_8204 L y b := by
  rw [aux_iff_lem_1984, Lie.pp, LinearMap.mem_ker, mulVecLin_apply, add_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, add_comm,
    add_eq_zero_iff_eq_neg]
theorem aux_sym_9333.aux_lem_21098 {κ : Type} [Fintype κ] (o : aux_sym_9333 L y e) (σ : κ ≃ ι) : aux_sym_9333 L y (e ∘ σ) :=
  ⟨fun i j => ⟨(o.aux_sym_1126 _ _).1, fun d => (o.aux_sym_1126 _ _).2 (σ.injective.ne d)⟩, fun i => by
    have := o.aux_sym_5108 (σ i)
    rwa [← σ.sum_comp] at this, fun i => o.sl2 _⟩
theorem aux_eq_lem_10755 [DecidableEq ι] (i : ι) : aux_sym_4240 L y e (Pi.single i 1) = aux_decl_24 L y (e i) := by
  rw [aux_sym_4240, sum_eq_single i (fun j _ d => by rw [Pi.single_eq_of_ne d, zero_smul]) (by simp), Pi.single_eq_same, one_smul]
variable (h : y ∈ aux_sym_8060 L) (o : aux_sym_9333 L y e)
include h o
theorem aux_sym_9333.aux_eq_lem_9998 (i : ι) : ad L ℝ (aux_decl_24 L y (e i)) *ᵥ aux_sym_2332 L y *ᵥ e i = -(aux_sym_2332 L y *ᵥ e i) :=
  ((aux_lem_27353 h _).aux_sym_7358 h ((o.aux_sym_173 i).trans (one_smul ℝ _).symm)).trans (neg_one_smul _ _)
theorem aux_sym_9333.aux_eq_zero_lem_1891 {i j : ι} (d : i ≠ j) : ad L ℝ (aux_decl_24 L y (e i)) *ᵥ aux_sym_2332 L y *ᵥ e j = 0 :=
  ((aux_lem_27353 h _).aux_sym_7358 h ((o.aux_decl_363 d).trans (zero_smul ℝ _).symm)).trans (by rw [neg_zero, zero_smul])
theorem aux_sym_9333.aux_eq_lem_11369 (i : ι) : ad L ℝ (aux_decl_24 L y (e i)) *ᵥ y = e i - aux_sym_2332 L y *ᵥ e i := by
  classical
  have := o.aux_sym_284 h (Pi.single i 1)
  rw [aux_eq_lem_10755, zero_smul, aux_sym_3129, mulVec_sub, sub_eq_zero, mulVec_sum] at this
  rw [this, sum_eq_single i (fun j _ d => by rw [mulVec_add, o.aux_decl_363 d.symm, o.aux_eq_zero_lem_1891 h d.symm, add_zero]) (by simp),
    mulVec_add, o.aux_sym_173, o.aux_eq_lem_9998 h, sub_eq_add_neg]
theorem aux_sym_9333.aux_eq_lem_10609 {ε : ι → ℝ} (t : ∀ i, ε i = 1 ∨ ε i = -1) {m : ℝ} (k : ad L ℝ (aux_sym_4240 L y e ε) *ᵥ v = m • v) (d : v ≠ 0) :
    ∃ z : ℤ, 2 * m = z := by
  classical
  let u : ι → Fin n → ℝ := fun i => if ε i = 1 then e i else aux_sym_2332 L y *ᵥ e i
  let w : ι → Fin n → ℝ := fun i => if ε i = 1 then aux_sym_2332 L y *ᵥ e i else e i
  have aux_sym_8253 := disjoint_filter_filter_not univ univ fun i => ε i = 1
  refine (aux_ne_zero_lem_1155 (L := L) (e := ∑ i, u i) (f := ∑ i, w i) (k := -(2 : ℝ)⁻¹ • aux_sym_4240 L y e ε) ?_ ?_ ?_ ?_ ?_ d ?_).2.1
  · rw [sum_eq_lem_772 fun i j d => ?_, aux_sym_4240, smul_sum]
    · refine sum_congr rfl fun i _ => ?_
      simp only [u, w, aux_decl_24]
      split_ifs with a
      · rw [a]; module
      · rw [(t i).resolve_left a, aux_eq_lem_10312]; module
    · simp only [u, w]
      split_ifs
      exacts [(o.aux_sym_1126 i j).2 d, (o.aux_sym_1126 i j).1, by rw [← (aux_lem_19859 h.1).aux_sym_1028, (o.aux_sym_1126 i j).1, mulVec_zero],
        by rw [aux_eq_lem_10312, (o.aux_sym_1126 j i).2 d.symm, neg_zero]]
  · rw [aux_sym_8511, smul_mulVec, mulVec_sum, smul_sum, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [w]
    split_ifs with a
    · rw [o.aux_sym_106 h, a]; module
    · rw [o.aux_lem_311, (t i).resolve_left a]; module
  · rw [sum_ite, add_comm]; exact o.aux_sym_209 h _ _ aux_sym_8253.symm
  · rw [aux_sym_8511, smul_mulVec, mulVec_sum, smul_sum, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [u]
    split_ifs with a
    · rw [o.aux_lem_311, a]; module
    · rw [o.aux_sym_106 h, (t i).resolve_left a]; module
  · rw [sum_ite]; exact o.aux_sym_209 h _ _ aux_sym_8253
  · rw [aux_sym_8511, smul_mulVec, k]; module
theorem aux_sym_9333.aux_eq_zero_lem_651 {ε : ι → ℝ} (t : ∀ i, ε i = 1 ∨ ε i = -1) : ad L ℝ (aux_sym_4240 L y e ε) * (ad L ℝ (aux_sym_4240 L y e ε) ^ 2 - 1) *
    ((4 : ℝ) • ad L ℝ (aux_sym_4240 L y e ε) ^ 2 - 1) = 0 := by
  obtain ⟨c⟩ := aux_nonempty_lem_25 (aux_lem_13689 h) ((aux_lem_14953 (e := e) h ε).sym h)
  have := c.ext (id * (id ^ 2 - 1) * ((4 : ℝ) • id ^ 2 - 1)) 0 fun m q => by
    obtain ⟨v, d, k⟩ := c.aux_sym_7358 m q
    have t' : ∀ i, |ε i| ≤ 1 := fun i => by rcases t i with a | a <;> simp [a]
    obtain ⟨z, hz⟩ := o.aux_eq_lem_10609 h t k d
    have aux_sym_7014 : z ≤ 2 := by exact_mod_cast (by linarith [o.le h ε zero_le_one t' k d] : (z : ℝ) ≤ 2)
    have aux_sym_619 : -2 ≤ z := by exact_mod_cast (by linarith [o.aux_decl_218 h ε zero_le_one t' k d] : -2 ≤ (z : ℝ))
    show m * (m ^ 2 - 1) * (4 * m ^ 2 - 1) = 0
    rw [show m = z / 2 by linarith]
    interval_cases z <;> norm_num
  simpa only [map_mul, map_sub, map_pow, map_smul, map_one, map_zero, c.id] using this
omit h o

theorem aux_lem_14089 : Lie.auxDef_12162 := by
  intro n L y h b hb
  have p := aux_iff_lem_1629.1 hb
  obtain ⟨c⟩ := aux_nonempty_lem_25 (aux_lem_13689 h) (p.sym h)
  obtain ⟨T, t1, o, t2⟩ := spec h p c
  replace o := o.aux_lem_21098 T.equivFin.symm
  rw [← T.equivFin.symm.sum_comp] at t2
  have aux_sym_9222 := fun a => t1 _ (T.equivFin.symm a).2
  generalize hτ : (fun a => (T.equivFin.symm a).1) = τ
  replace hτ := congrFun hτ
  simp only [Function.comp_def, hτ] at o t2 aux_sym_9222
  have he := fun a => c.aux_eq_lem_5794 (τ a) y
  refine ⟨_, τ, fun a => aux_decl_24 L y (c.E (τ a) *ᵥ y), ⟨t2, fun a => ⟨(aux_sym_9222 a).1, fun z => (aux_sym_9222 a).2 ?_, aux_iff_lem_1629.2 (aux_lem_27353 h _), ?_⟩,
    fun a a' d => ⟨?_, ?_⟩, fun ε => ?_⟩, ⟨fun m a => ?_, fun m => ⟨hb, ?_⟩⟩, fun U s hU m a => ?_⟩
  · rw [← o.aux_sym_173 a, z, aux_eq_zero_lem_1359, zero_mulVec]
  · rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, o.aux_eq_lem_11369 h, mulVec_sub, o.aux_sym_173, o.aux_eq_lem_9998 h, mulVec_sub, mulVec_neg, o.aux_sym_173,
      o.aux_eq_lem_9998 h, neg_neg]
  · have := o.aux_sym_260 h (Pi.single a 1) (Pi.single a' 1)
    rwa [aux_eq_lem_10755, aux_eq_lem_10755] at this
  · rw [Lie.aux_sym_1028, Lie.aux_sym_1028, o.aux_eq_lem_11369 h, mulVec_sub, o.aux_decl_363 d, o.aux_eq_zero_lem_1891 h d, sub_self]
  · have := o.aux_eq_zero_lem_651 h (ε := fun a => ((ε a : ℤ) : ℝ)) fun a => by rcases Int.units_eq_one_or (ε a) with q | q <;> simp [q]
    simpa only [aux_sym_4240, Int.cast_smul_eq_zsmul, Units.smul_def] using this
  · have := aux_lt_lem_806 (aux_lem_13689 h) m.2 (a := 1 - τ a * τ a) (by
      rw [sub_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, he, mulVec_smul, he, smul_smul, sub_smul, one_smul]) (aux_sym_9222 a).2
    nlinarith [(aux_sym_9222 a).1]
  · have := c.pos (1 - id ^ 2) fun a q => by
      obtain ⟨v, d, k⟩ := c.aux_sym_7358 a q
      replace k := (congrArg (ad L ℝ · *ᵥ v) t2).symm.trans k
      have n1 : ‖τ‖ < 1 := (pi_norm_lt_iff one_pos).2 fun i => (abs_of_pos (aux_sym_9222 i).1).trans_lt (m i)
      have aux_sym_5336 := o.le h τ (norm_nonneg τ) (norm_le_pi_norm τ) k d
      have aux_sym_5555 := o.aux_decl_218 h τ (norm_nonneg τ) (norm_le_pi_norm τ) k d
      show 0 < 1 - a ^ 2
      nlinarith
    rwa [map_sub, map_one, map_pow, c.id] at this
  · have cm : c.E (τ a) * ad L ℝ b = ad L ℝ b * c.E (τ a) := by
      have := (Commute.all (fun x => by classical exact if x = τ a then (1 : ℝ) else 0) id).map c.F
      rwa [c.id] at this
    have e1 : c.E (τ a) *ᵥ y ∈ U := by
      rw [← U.smul_mem_iff (aux_sym_9222 a).1.ne', ← he, mulVec_mulVec, ← cm, ← mulVec_mulVec, aux_eq_lem_10312]
      exact c.aux_sym_472 (s b m) _ _ (neg_mem (hU b m))
    refine U.smul_mem _ (s _ e1 _ ?_)
    rw [aux_sym_2332, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
    exact add_mem e1 (U.smul_mem _ (hU _ (hU _ e1)))

end aux_sym_6671.L
