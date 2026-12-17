import Proofs.Matrix.MatrixSubmoduleLinearMap13

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.L
open Matrix Finset
open NormedSpace (exp)
variable {n : ℕ} {L : MatrixSumStruct n} {y y' z Y Y' b v : Fin n → ℝ} {m μ : ℝ} {ι : Type} [Fintype ι] {e : ι → Fin n → ℝ}

variable (L) in
def aux_sym_4240 (y : Fin n → ℝ) (e : ι → Fin n → ℝ) (τ : ι → ℝ) : Fin n → ℝ := ∑ i, τ i • aux_decl_24 L y (e i)
variable (L) in
def aux_sym_3129 (y : Fin n → ℝ) (e : ι → Fin n → ℝ) : Fin n → ℝ := y - ∑ j, (e j + aux_sym_2332 L y *ᵥ e j)
theorem aux_sym_9333.aux_sym_173 (o : aux_sym_9333 L y e) (i : ι) : ad L ℝ (aux_decl_24 L y (e i)) *ᵥ e i = e i := by
  rw [aux_decl_24, aux_sym_8511, smul_mulVec, o.sl2]; module
theorem aux_sym_9333.aux_decl_363 (o : aux_sym_9333 L y e) {i j : ι} (d : i ≠ j) : ad L ℝ (aux_decl_24 L y (e i)) *ᵥ e j = 0 := by
  rw [aux_decl_24, aux_sym_8511, smul_mulVec, aux_eq_lem_5927, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, (o.aux_sym_1126 i j).1, aux_eq_lem_10312 _ (e j),
    (o.aux_sym_1126 j i).2 d.symm]
  simp
theorem aux_sym_9333.aux_lem_311 (o : aux_sym_9333 L y e) (τ : ι → ℝ) (j : ι) : ad L ℝ (aux_sym_4240 L y e τ) *ᵥ e j = τ j • e j := by
  rw [aux_sym_4240, sum_eq_of_finset_lem_161, sum_mulVec, sum_eq_single j (fun i _ d => by rw [aux_sym_8511, smul_mulVec, o.aux_decl_363 d, smul_zero]) (by simp), aux_sym_8511,
    smul_mulVec, o.aux_sym_173]
variable (h : y ∈ aux_sym_8060 L)
include h
theorem aux_lem_14953 (τ : ι → ℝ) : aux_sym_8204 L y (aux_sym_4240 L y e τ) := by
  rw [aux_sym_8204, aux_sym_4240, mulVec_sum, ← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by rw [mulVec_smul, aux_lem_27353 h, smul_neg]
theorem aux_eq_lem_12563 : aux_sym_2332 L y *ᵥ aux_sym_3129 L y e = aux_sym_3129 L y e := by
  simp only [aux_sym_3129, mulVec_sub, aux_eq_lem_13542, mulVec_sum, mulVec_add, aux_decl_268 h, add_comm]
namespace aux_sym_9333
variable (o : aux_sym_9333 L y e) (τ : ι → ℝ)
include o
theorem aux_sym_106 (j : ι) : ad L ℝ (aux_sym_4240 L y e τ) *ᵥ aux_sym_2332 L y *ᵥ e j = -τ j • aux_sym_2332 L y *ᵥ e j := (aux_lem_14953 h τ).aux_sym_7358 h (o.aux_lem_311 τ j)
theorem aux_lem_50 (i : ι) : ad L ℝ (aux_sym_3129 L y e) *ᵥ aux_sym_2332 L y *ᵥ e i = 0 := by
  rw [← aux_eq_lem_12563 h, ← (aux_lem_19859 h.1).aux_sym_1028, show ad L ℝ (aux_sym_3129 L y e) *ᵥ e i = 0 from o.aux_sym_5108 i, mulVec_zero]
theorem aux_sym_284 : ad L ℝ (aux_sym_4240 L y e τ) *ᵥ aux_sym_3129 L y e = (0 : ℝ) • aux_sym_3129 L y e := by
  rw [aux_eq_lem_10312, aux_sym_4240, mulVec_sum, sum_eq_zero, neg_zero, zero_smul]
  intro i _
  rw [aux_decl_24, mulVec_smul, mulVec_smul, aux_sym_211, o.aux_lem_50 h, show ad L ℝ (aux_sym_3129 L y e) *ᵥ e i = 0 from o.aux_sym_5108 i, aux_eq_zero_lem_1359]
  simp
theorem aux_sym_260 (τ' : ι → ℝ) : ad L ℝ (aux_sym_4240 L y e τ) *ᵥ aux_sym_4240 L y e τ' = 0 := by
  nth_rw 2 [aux_sym_4240]
  rw [mulVec_sum]
  exact sum_eq_zero fun i _ => by rw [aux_decl_24, mulVec_smul, mulVec_smul, aux_eq_lem_9069 (o.aux_lem_311 τ i) (o.aux_sym_106 h τ i)]; simp
theorem aux_sym_387 (c : aux_sym_6941 (aux_sym_9137 L y) (ad L ℝ (aux_sym_4240 L y e τ))) (f : ℝ → ℝ) :
    c.F f *ᵥ y = f 0 • aux_sym_3129 L y e + ∑ i, (f (τ i) • e i + f (-τ i) • aux_sym_2332 L y *ᵥ e i) := by
  rw [← c.aux_sym_387 (o.aux_sym_284 h τ), aux_sym_3129, mulVec_sub, mulVec_sum]
  simp only [mulVec_add, c.aux_sym_387 (o.aux_lem_311 τ _), c.aux_sym_387 (o.aux_sym_106 h τ _), sub_add_cancel]
theorem le (z : 0 ≤ μ) (t : ∀ i, |τ i| ≤ μ) (k : ad L ℝ (aux_sym_4240 L y e τ) *ᵥ v = m • v) (d : v ≠ 0) : m ≤ μ :=
  (aux_lem_14953 h τ).le h z (Set.mem_of_eq_of_mem (sub_add_cancel y _).symm (add_mem
    (Submodule.subset_span ⟨0, neg_nonpos.2 z, o.aux_sym_284 h τ⟩) (sum_mem fun i _ => add_mem
      (Submodule.subset_span ⟨_, (abs_le.1 (t i)).1, o.aux_lem_311 τ i⟩)
      (Submodule.subset_span ⟨_, neg_le_neg (abs_le.1 (t i)).2, o.aux_sym_106 h τ i⟩)))) k d
theorem aux_decl_218 (z : 0 ≤ μ) (t : ∀ i, |τ i| ≤ μ) (k : ad L ℝ (aux_sym_4240 L y e τ) *ᵥ v = m • v) (d : v ≠ 0) : -m ≤ μ :=
  o.le h τ z t ((aux_lem_14953 h τ).aux_sym_7358 h k) fun q => d (by rw [← aux_decl_268 h v, q, mulVec_zero])
theorem nil' (t : ∀ i, |τ i| ≤ 1) (k : ad L ℝ (aux_sym_4240 L y e τ) *ᵥ v = (1 : ℝ) • v) : ad L ℝ v ^ 3 = 0 := by
  obtain ⟨c⟩ := aux_nonempty_lem_25 (aux_lem_13689 h) ((aux_lem_14953 (e := e) h τ).sym h)
  refine c.ext' fun a _ u q => by_contra fun d => ?_
  rw [zero_mulVec, pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at d
  linarith [o.le h τ zero_le_one t (aux_eq_lem_9069 k (aux_eq_lem_9069 k (aux_eq_lem_9069 k q))) d,
    o.aux_decl_218 h τ zero_le_one t q fun w => d (by simp only [w, mulVec_zero])]
theorem aux_sym_209 (s t : Finset ι) (d : Disjoint s t) : ad L ℝ (∑ i ∈ s, e i + ∑ i ∈ t, aux_sym_2332 L y *ᵥ e i) ^ 3 = 0 := by
  classical
  refine o.nil' h (fun i => if i ∈ s then 1 else -1) (fun i => by split_ifs <;> simp) ?_
  rw [mulVec_add, mulVec_sum, mulVec_sum, one_smul]
  exact congrArg₂ (· + ·) (sum_congr rfl fun i a => by rw [o.aux_lem_311, if_pos a, one_smul])
    (sum_congr rfl fun i a => by rw [o.aux_sym_106 h, if_neg (disjoint_right.1 d a), neg_neg, one_smul])
theorem aux_sym_9349 (t : ∀ i, |τ i| < 1) : (aux_sym_9137 L y * (1 - ad L ℝ (aux_sym_4240 L y e τ))).PosDef := by
  obtain ⟨c⟩ := aux_nonempty_lem_25 (aux_lem_13689 h) ((aux_lem_14953 (e := e) h τ).sym h)
  have := c.pos (1 - id) fun a q => by
    obtain ⟨v, d, k⟩ := c.aux_sym_7358 a q
    exact sub_pos.2 ((o.le h τ (norm_nonneg τ) (norm_le_pi_norm τ) k d).trans_lt ((pi_norm_lt_iff one_pos).2 t))
  rwa [map_sub, map_one, c.id] at this
end aux_sym_9333
omit h in
theorem aux_eq_lem_10596 {Q : Matrix (Fin n) (Fin n) ℝ} (c : aux_sym_6941 Q (ad L ℝ Y)) :
    exp (ad L ℝ Y) = c.F Real.exp ∧ exp (-ad L ℝ Y) = c.F (Real.exp ∘ Neg.neg) :=
  ⟨(congrArg exp c.id.symm).trans (c.exp id), (congrArg exp (by rw [map_neg, c.id])).trans (c.exp (-id))⟩
omit h in
theorem aux_eq_lem_7269 (A : Matrix (Fin n) (Fin n) ℝ) : exp A * exp (-A) = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_right, add_neg_cancel, NormedSpace.exp_zero]
theorem aux_sym_9333.aux_sym_110 (o : aux_sym_9333 L y e) (τ l : ι → ℝ) (t : ∀ i, (1 - τ i) * Real.exp (l i) = 1 + τ i) :
    (1 - ad L ℝ (aux_sym_4240 L y e τ)) *ᵥ exp (ad L ℝ (aux_sym_4240 L y e l)) *ᵥ y = (1 + ad L ℝ (aux_sym_4240 L y e τ)) *ᵥ y := by
  obtain ⟨c⟩ := aux_nonempty_lem_25 (aux_lem_13689 h) ((aux_lem_14953 (e := e) h l).sym h)
  have := o.aux_sym_387 h l c 1
  rw [map_one, one_mulVec] at this
  rw [(aux_eq_lem_10596 c).1, o.aux_sym_387 h, congrArg (1 + ad L ℝ (aux_sym_4240 L y e τ)).mulVec this]
  simp only [sub_mulVec, add_mulVec, one_mulVec, mulVec_add, mulVec_sum, mulVec_smul, o.aux_lem_311, o.aux_sym_106 h, o.aux_sym_284 h, Real.exp_zero,
    Pi.one_apply, one_smul, zero_smul, add_zero, sub_zero]
  refine congrArg _ (sum_congr rfl fun i _ => ?_)
  have k : (1 + τ i) * Real.exp (-l i) = 1 - τ i := by rw [← t, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  linear_combination (norm := module) t i • e i + k • aux_sym_2332 L y *ᵥ e i
theorem aux_sym_8204.ex (p : aux_sym_8204 L y Y) : aux_sym_10576 L (exp (ad L ℝ Y)) ∧ exp (ad L ℝ Y) * aux_sym_2332 L y = aux_sym_2332 L y * exp (-ad L ℝ Y) ∧
    (aux_sym_9137 L y * exp (-ad L ℝ Y)).PosDef ∧ ∀ b, ad L ℝ Y *ᵥ b = 0 → exp (ad L ℝ Y) *ᵥ b = b := by
  obtain ⟨c⟩ := aux_nonempty_lem_25 (aux_lem_13689 h) (p.sym h)
  rw [(aux_eq_lem_10596 c).1, (aux_eq_lem_10596 c).2]
  refine ⟨c.aux_sym_294 (f := (AddMonoidHom.mulLeft (c.F Real.exp)).comp (aux_sym_5248 L ℝ).toAddMonoidHom)
    (g := (AddMonoidHom.mulRight (c.F Real.exp)).comp (aux_sym_5248 L ℝ ∘ₗ mulVecLin (c.F Real.exp)).toAddMonoidHom) fun a _ u k => ?_,
    c.aux_sym_8248 c (fun _ _ _ k => p.aux_sym_7358 h k) _, c.pos _ fun _ _ => Real.exp_pos _, fun b k => by
      rw [c.aux_sym_387 (k.trans (zero_smul ℝ b).symm), Real.exp_zero, one_smul]⟩
  change _ * ad L ℝ u = ad L ℝ (_ *ᵥ u) * _
  rw [c.aux_sym_8248 c (φ := (a + ·)) fun _ _ _ k' => aux_eq_lem_9069 k k', c.aux_sym_387 k, aux_sym_8511, smul_mul_assoc, ← mul_smul_comm, ← map_smul]
  exact congrArg _ (c.ext _ _ fun x _ => Real.exp_add a x)
theorem aux_sym_8204.exp_mem_lem_19 (p : aux_sym_8204 L y Y) : exp (ad L ℝ Y) *ᵥ y ∈ aux_sym_8060 L := (p.ex h).1.aux_sym_8060 (aux_eq_lem_7269 _) h
theorem aux_sym_1814 (h' : y' ∈ aux_sym_8060 L) : ∃ Y, aux_sym_8204 L y Y ∧ ∃ z ∈ aux_sym_8060 L, aux_sym_2332 L z = aux_sym_2332 L y ∧ y' = exp (ad L ℝ Y) *ᵥ z := by
  have q : (aux_sym_9137 L y * (aux_sym_2332 L y' * aux_sym_2332 L y)).PosDef := by
    have := (aux_lem_13689 h').conjTranspose_mul_mul_same (B := aux_sym_2332 L y) (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ (aux_eq_lem_5418 h.1)))
    change ((aux_sym_2332 L y)ᵀ * _ * _).PosDef at this
    convert this using 1
    simp only [aux_sym_9137]
    linear_combination (norm := noncomm_ring) aux_eq_lem_3989 h * aux_sym_2332 L y' * aux_sym_2332 L y
  obtain ⟨c⟩ := aux_nonempty_lem_25 (aux_lem_13689 h) (T := aux_sym_2332 L y' * aux_sym_2332 L y) (by
    have : (aux_sym_9137 L y * _)ᵀ = _ := q.1
    rwa [transpose_mul, show (aux_sym_9137 L y)ᵀ = _ from (aux_lem_13689 h).1] at this)
  have aux_sym_6886 : ∀ a ∈ c.s, 0 < a := fun a m => let ⟨_, d, k⟩ := c.aux_sym_7358 a m; aux_lt_lem_806 (aux_lem_13689 h) q k d
  let f : ℝ → ℝ := fun x => Real.log x / 2
  obtain ⟨Y, hY⟩ := eq_of_matrix_lem_467 h (δ := c.F f) (c.aux_sym_294 (f := (aux_sym_5248 L ℝ ∘ₗ mulVecLin (c.F f)).toAddMonoidHom)
    (g := ((LinearMap.mulLeft ℝ (c.F f) - LinearMap.mulRight ℝ (c.F f)) ∘ₗ aux_sym_5248 L ℝ).toAddMonoidHom) fun a m u k => by
      change ad L ℝ (_ *ᵥ u) = _ * ad L ℝ u - ad L ℝ u * _
      rw [c.aux_sym_8248 c (φ := (a * ·)) fun _ _ _ k' => by
          rw [((aux_lem_19859 h'.1).mul (aux_lem_19859 h.1)).aux_sym_1028, k, k', aux_sym_8511, smul_mulVec, mulVec_smul, smul_smul],
        c.aux_sym_387 k, aux_sym_8511, ← mul_sub, ← map_sub, c.ext _ (f a • 1) fun x w => by
          simp [f, Real.log_mul (aux_sym_6886 a m).ne' (aux_sym_6886 x w).ne', add_div], map_smul, map_one, mul_smul_comm, mul_one])
  have p : aux_sym_8204 L y Y := aux_injective_lem_139 h (by
    have := c.aux_sym_8248 c (M := aux_sym_2332 L y) (φ := Inv.inv) (fun a m u k => by
      rw [← mulVec_mulVec, aux_decl_268 h, eq_inv_smul_iff₀ (aux_sym_6886 a m).ne', ← mulVec_smul, ← k, ← mulVec_mulVec, aux_decl_268 h']) f
    rw [c.ext (f ∘ Inv.inv) (-f) fun x _ => by simp [f, neg_div], map_neg, hY] at this
    rw [(aux_lem_19859 h.1).aux_eq_lem_13733 (aux_eq_lem_5418 h.1), aux_eq_lem_14178, mul_assoc, this, ← mul_assoc, aux_eq_lem_5418 h.1, one_mul])
  have g : exp (ad L ℝ Y) * exp (ad L ℝ Y) = aux_sym_2332 L y' * aux_sym_2332 L y := by
    rw [← hY, c.exp, ← map_mul]
    exact (c.ext _ id fun x w => (Real.exp_add _ _).symm.trans (by rw [add_halves]; exact Real.exp_log (aux_sym_6886 x w))).trans c.id
  have i := aux_eq_lem_7269 (ad L ℝ Y)
  have i' := mul_eq_one_comm.1 i
  refine ⟨Y, p, _, ((p.ex h).1.aux_decl_130 i).aux_sym_8060 i' h', ?_, by rw [mulVec_mulVec, i, one_mulVec]⟩
  rw [((p.ex h).1.aux_decl_130 i).aux_sym_2332 i']
  linear_combination (norm := noncomm_ring) i' * exp (ad L ℝ Y) * aux_sym_2332 L y * exp (ad L ℝ Y) + (p.ex h).2.1 * exp (ad L ℝ Y) +
    aux_sym_2332 L y * i' - exp (-ad L ℝ Y) * g * aux_sym_2332 L y * exp (ad L ℝ Y) - exp (-ad L ℝ Y) * aux_sym_2332 L y' * aux_eq_lem_5418 h.1 * exp (ad L ℝ Y)
theorem aux_sym_8204.aux_sym_273 (p : aux_sym_8204 L y Y) (t : aux_sym_2332 L z = aux_sym_2332 L y) : aux_sym_2332 L y * aux_sym_2332 L (exp (ad L ℝ Y) *ᵥ z) = exp (-ad L ℝ Y) * exp (-ad L ℝ Y) := by
  rw [(p.ex h).1.aux_sym_2332 (aux_eq_lem_7269 _), t, (p.ex h).2.1, ← mul_assoc, ← mul_assoc, aux_eq_lem_5418 h.1, one_mul]
theorem eq_of_exp_lem_6 (p : aux_sym_8204 L y Y) (p' : aux_sym_8204 L y Y') (t : aux_sym_2332 L z = aux_sym_2332 L y) (k : exp (ad L ℝ Y) *ᵥ y = exp (ad L ℝ Y') *ᵥ z) :
    z = y := by
  obtain ⟨c⟩ := aux_nonempty_lem_25 (aux_lem_13689 h) (p.sym h)
  have s := (p.aux_sym_273 h rfl).symm.trans (k ▸ p'.aux_sym_273 h t)
  have : exp (-ad L ℝ Y) = exp (-ad L ℝ Y') := c.ext' fun a _ u w => by_contra fun d => by
    have w' := c.aux_sym_387 w (Real.exp ∘ Neg.neg)
    rw [← (aux_eq_lem_10596 c).2] at w'
    refine (aux_lt_lem_806 (aux_lem_13689 h) (p'.ex h).2.2.1 (a := -Real.exp (-a)) ?_ (sub_ne_zero.2 d)).not_gt (neg_neg_of_pos (Real.exp_pos _))
    rw [mulVec_sub, mulVec_mulVec u (exp (-ad L ℝ Y')) (exp (-ad L ℝ Y')), ← s, ← mulVec_mulVec, w', mulVec_smul, mulVec_smul, w']
    simp only [Function.comp]
    module
  rw [← one_mulVec z, ← mul_eq_one_comm.1 (aux_eq_lem_7269 (ad L ℝ Y')), ← mulVec_mulVec, ← k, ← this, mulVec_mulVec,
    mul_eq_one_comm.1 (aux_eq_lem_7269 _), one_mulVec]

end aux_sym_6671.L
