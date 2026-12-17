import Proofs.Matrix.MatrixDetTrace37
import Proofs.Matrix.MatrixLinearMapRingHom12
import Proofs.Polynomial.PolyMatrixTraceDefs
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10665.G
open Matrix Complex Filter Topology Metric
open aux_sym_6671.L NormedSpace
theorem eq_zero_of_matrix_exp_lem {a : Type} [Fintype a] [DecidableEq a] {M x : Matrix a a ℝ} (hM : M.PosDef) (h : xᵀ * M = M * x)
    {v : a → ℝ} (e : exp x *ᵥ v = v) : x *ᵥ v = 0 := by
  by_contra h0
  have hd := exp_lem_50 x (M *ᵥ x *ᵥ v) v
  obtain ⟨t, -, ht⟩ := exists_hasDerivAt_eq_zero (f := fun s : ℝ => (M *ᵥ x *ᵥ v) ⬝ᵥ exp (s • x) *ᵥ v) one_pos
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (by simp only [zero_smul, NormedSpace.exp_zero, one_mulVec, one_smul, e]) fun t _ => hd t
  have h1 : exp (t • x) = exp ((t / 2) • x) * exp ((t / 2) • x) := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul, add_halves]
  have h2 : (exp ((t / 2) • x))ᵀ * M = M * exp ((t / 2) • x) := by
    rw [← Matrix.exp_transpose, show ((t / 2) • x)ᵀ = M * ((t / 2) • x) * M⁻¹ by
      rw [Matrix.mul_smul, ← h, Matrix.smul_mul, mul_nonsing_inv_cancel_right _ _ hM.det_pos.ne'.isUnit, transpose_smul],
      Matrix.exp_conj _ _ hM.isUnit, nonsing_inv_mul_cancel_right _ _ hM.det_pos.ne'.isUnit]
  have h4 := mulVec_injective_iff_isUnit.2 (Matrix.isUnit_exp ((t / 2) • x))
  rw [h1] at ht
  clear hd h1 e
  generalize exp ((t / 2) • x) = g at h2 h4 ht
  generalize x *ᵥ v = w at h0 ht
  have h3 := hM.dotProduct_mulVec_pos (x := g *ᵥ w) fun h5 => h0 (h4 (h5.trans (mulVec_zero _).symm))
  rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h2, ← mulVec_mulVec, dotProduct_comm] at ht
  exact h3.ne' ht
variable {n : ℕ} {L : MatrixSumStruct n} {x y h u v : Fin n → ℝ} {a b : ℝ}
variable (L) in
abbrev aux_sym_7418 (h : Fin n → ℝ) (a : ℝ) : Submodule ℝ (Fin n → ℝ) := Module.End.eigenspace (ad L ℝ h).mulVecLin a
theorem aux_iff_lem_1556 : v ∈ aux_sym_7418 L h a ↔ ad L ℝ h *ᵥ v = a • v := Module.End.mem_eigenspace_iff
theorem aux_mem_lem_1383 (hu : u ∈ aux_sym_7418 L h a) (aux_sym_6589 : v ∈ aux_sym_7418 L h b) : ad L ℝ u *ᵥ v ∈ aux_sym_7418 L h (a + b) := by
  rw [aux_iff_lem_1556] at *
  rw [aux_sym_211, hu, aux_sym_6589, aux_sym_8511, smul_mulVec, mulVec_smul, add_smul]
theorem aux_eq_zero_lem_949 (hu : u ∈ aux_sym_7418 L h a) (aux_sym_6589 : v ∈ aux_sym_7418 L h b) (e : a + b ≠ 0) : u ⬝ᵥ aux_sym_9261 L ℝ *ᵥ v = 0 := by
  have := aux_eq_lem_8861 (L := L) h u v
  rw [aux_iff_lem_1556.1 hu, aux_iff_lem_1556.1 aux_sym_6589, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
  exact (mul_eq_zero.1 (by linear_combination this)).resolve_left e
theorem aux_lem_12857 (hy : y ∈ aux_sym_8060 L) (e : v ⬝ᵥ aux_sym_9261 L ℝ *ᵥ aux_sym_2332 L y *ᵥ v = 0) : v = 0 := by_contra fun h0 => by
  have := hy.2.dotProduct_mulVec_pos h0
  rw [star_trivial, neg_mulVec, ← mulVec_mulVec, dotProduct_neg] at this
  exact this.ne' (neg_eq_zero.2 e)
theorem aux_sym_3763 (hy : y ∈ aux_sym_8060 L) (W : Submodule ℝ (Fin n → ℝ)) (v : Fin n → ℝ) :
    ∃ w ∈ W, ∀ u ∈ W, u ⬝ᵥ aux_sym_9261 L ℝ *ᵥ aux_sym_2332 L y *ᵥ (v - w) = 0 := by
  let B : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ := (Matrix.toLinearMap₂' ℝ (aux_sym_9261 L ℝ * aux_sym_2332 L y)).flip
  have hB : ∀ w u, B w u = u ⬝ᵥ aux_sym_9261 L ℝ *ᵥ aux_sym_2332 L y *ᵥ w := fun w u => by
    rw [mulVec_mulVec]; exact Matrix.toLinearMap₂'_apply' (aux_sym_9261 L ℝ * aux_sym_2332 L y) u w
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := B.domRestrict₁₂ W W)
    Subspace.dual_finrank_eq.symm).1 ((injective_iff_map_eq_zero _).2 fun w hw =>
      Subtype.ext (aux_lem_12857 hy ((hB _ _).symm.trans (LinearMap.congr_fun hw w)))) ((B v).domRestrict W)
  exact ⟨w, w.2, fun u hu => by
    rw [← hB, map_sub, LinearMap.sub_apply, sub_eq_zero]; exact (LinearMap.congr_fun hw ⟨u, hu⟩).symm⟩
theorem aux_eq_lem_7499 (hy : y ∈ aux_sym_8060 L) (v : Fin n → ℝ) : aux_sym_2332 L y *ᵥ aux_sym_2332 L y *ᵥ v = v := by
  rw [mulVec_mulVec, aux_eq_lem_5418 hy.1, one_mulVec]
theorem aux_eq_lem_5542 (hy : y ∈ aux_sym_8060 L) (e : aux_sym_2332 L y *ᵥ h = -h) :
    (ad L ℝ h)ᵀ * -(aux_sym_9261 L ℝ * aux_sym_2332 L y) = -(aux_sym_9261 L ℝ * aux_sym_2332 L y) * ad L ℝ h := by
  rw [mul_neg, neg_mul, ← mul_assoc, aux_eq_lem_351, mul_assoc (aux_sym_9261 L ℝ) (aux_sym_2332 L y), aux_lem_19859 hy.1 h, e, aux_eq_lem_14178]
  simp only [neg_mul, mul_neg, mul_assoc]
theorem aux_sym_2411 (hy : y ∈ aux_sym_8060 L) (e : aux_sym_2332 L y *ᵥ h = -h) (aux_sym_6589 : v ∈ aux_sym_7418 L h a) : aux_sym_2332 L y *ᵥ v ∈ aux_sym_7418 L h (-a) := by
  have := (aux_lem_19859 hy.1).aux_sym_1028 h v
  rw [aux_iff_lem_1556.1 aux_sym_6589, e, aux_eq_lem_14178, neg_mulVec, mulVec_smul] at this
  rw [aux_iff_lem_1556, neg_smul, this, neg_neg]

theorem exp_eq_lem_93 (hy : y ∈ aux_sym_8060 L) (e : aux_sym_2332 L y *ᵥ v = -v) : aux_sym_2332 L y * exp (-ad L ℝ v) * aux_sym_2332 L y = exp (ad L ℝ v) := by
  have h2 := aux_eq_lem_5418 hy.1
  have := Matrix.exp_conj (aux_sym_2332 L y) (-ad L ℝ v) (IsUnit.of_mul_eq_one _ h2)
  rw [inv_eq_right_inv h2] at this
  rw [← this, ← aux_eq_lem_14178, ← (aux_lem_19859 hy.1).aux_eq_lem_13733 h2, mulVec_neg, e, neg_neg]

variable (L) in
structure AuxNs2322 (x h : Fin n → ℝ) : Prop where
  mem : x ∈ aux_sym_8060 L
  p : aux_sym_2332 L x *ᵥ h = -h
  aux_sym_9805 : ad L ℝ h ^ 3 *ᵥ x = ad L ℝ h *ᵥ x
  aux_sym_7837 : ad L ℝ h * (ad L ℝ h ^ 2 - 1) * ((4 : ℝ) • ad L ℝ h ^ 2 - 1) = 0
variable (L) in
def aux_sym_5578 (h : Fin n → ℝ) : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ {w | ∃ u ∈ aux_sym_7418 L h 1, ∃ z, w = ad L ℝ u *ᵥ z}
namespace AuxNs2322
variable (t : AuxNs2322 L x h)
include t
theorem up (aux_sym_6589 : v ∈ aux_sym_7418 L h a) (ha : 0 < a) : v = 0 ∨ a = 1 ∨ a = 2⁻¹ := by
  have h1 := congrArg (· *ᵥ v) t.aux_sym_7837
  have h2 : (a * (a + 1) * (2 * a + 1) * ((a - 1) * (2 * a - 1))) • v = 0 := by
    simp only [← mulVec_mulVec, sub_mulVec, smul_mulVec, sq, one_mulVec, aux_iff_lem_1556.1 aux_sym_6589, mulVec_smul, mulVec_sub,
      zero_mulVec] at h1
    rw [← h1]
    module
  rcases smul_eq_zero.1 h2 with h3 | h3
  · exact Or.inr ((mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (by positivity))).imp (fun h => by linarith)
      fun h => by linarith)
  · exact Or.inl h3
theorem aux_sym_7269 (aux_sym_6589 : v ∈ aux_sym_7418 L h a) (ha : 1 < a) : v = 0 :=
  (t.up aux_sym_6589 (by linarith)).resolve_right (by rintro (h | h) <;> linarith)
theorem aux_sym_7870 (aux_sym_6589 : v ∈ aux_sym_7418 L h a) (ha : 0 < a) : v ∈ aux_sym_7418 L h 1 ⊔ aux_sym_7418 L h 2⁻¹ := by
  rcases t.up aux_sym_6589 ha with rfl | rfl | rfl
  exacts [zero_mem _, Submodule.mem_sup_left aux_sym_6589, Submodule.mem_sup_right aux_sym_6589]
theorem aux_sym_273 : ad L ℝ x *ᵥ ad L ℝ h *ᵥ x = h := by
  have := t.p
  rw [aux_sym_2332, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, aux_eq_lem_10312 x h, mulVec_neg] at this
  linear_combination (norm := module) (-2⁻¹ : ℝ) • this
theorem aux_sym_74 : ∃ p ∈ aux_sym_7418 L h 1, ∃ m ∈ aux_sym_7418 L h (-1), ad L ℝ h *ᵥ x = p + m ∧ h = (2 : ℝ) • ad L ℝ p *ᵥ m := by
  have h1 := t.aux_sym_9805
  have h2 := t.aux_sym_273
  rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at h1
  set r := ad L ℝ h *ᵥ x with hr
  have hp : (2⁻¹ : ℝ) • (r + ad L ℝ h *ᵥ r) ∈ aux_sym_7418 L h 1 := by
    rw [aux_iff_lem_1556, mulVec_smul, mulVec_add, h1]; module
  have hm : (2⁻¹ : ℝ) • (r - ad L ℝ h *ᵥ r) ∈ aux_sym_7418 L h (-1) := by
    rw [aux_iff_lem_1556, mulVec_smul, mulVec_sub, h1]; module
  refine ⟨_, hp, _, hm, by module, ?_⟩
  have h3 := aux_sym_211 (L := L) h x r
  rw [h2, ← hr, aux_sym_6513, aux_sym_6513, zero_add] at h3
  have h4 := aux_sym_211 (L := L) h x (ad L ℝ h *ᵥ r)
  rw [← h3, mulVec_zero, h1, h2, ← hr] at h4
  simp only [aux_sym_8511, aux_sym_5935, smul_mulVec, add_mulVec, mulVec_smul, mulVec_sub, aux_sym_6513, aux_eq_lem_10312 (ad L ℝ h *ᵥ r) r]
  linear_combination (norm := module) (-1 : ℝ) • h4
theorem aux_sym_8482 (aux_sym_6589 : v ∈ aux_sym_7418 L h 2⁻¹) : v ∈ aux_sym_5578 L h := by
  obtain ⟨p, hp, m, hm, -, e⟩ := t.aux_sym_74
  have h1 := aux_sym_211 (L := L) p m v
  have h2 := aux_iff_lem_1556.1 aux_sym_6589
  rw [t.aux_sym_7269 (aux_mem_lem_1383 hp aux_sym_6589) (by norm_num), mulVec_zero, add_zero] at h1
  rw [e, aux_sym_8511, smul_mulVec, ← h1] at h2
  exact (Submodule.smul_mem_iff _ (by norm_num : (2⁻¹ : ℝ) ≠ 0)).1
    (h2 ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, hp, _, rfl⟩))
theorem aux_sym_2804 (hy : y ∈ aux_sym_8060 L) (e : ad L ℝ h *ᵥ aux_sym_2332 L y *ᵥ h = 0) : aux_sym_2332 L y *ᵥ h = -h := by
  obtain ⟨c⟩ := aux_nonempty_lem_25 t.mem.2 (aux_eq_lem_5542 t.mem t.p)
  refine aux_injective_lem_139 hy ((c.ext' fun a _ v aux_sym_6589 => ?_).trans (aux_eq_lem_14178 h).symm)
  rw [neg_mulVec, aux_sym_6589, ← add_eq_zero_iff_eq_neg]
  have h1 : ad L ℝ (aux_sym_2332 L y *ᵥ h) *ᵥ v + a • v ∈ aux_sym_7418 L h a := add_mem
    (by simpa using aux_mem_lem_1383 (aux_iff_lem_1556.2 (e.trans (zero_smul ℝ _).symm)) (aux_iff_lem_1556.2 aux_sym_6589)) (Submodule.smul_mem _ _ (aux_iff_lem_1556.2 aux_sym_6589))
  refine aux_lem_12857 hy ?_
  have h2 := aux_eq_lem_8861 (L := L) h (ad L ℝ (aux_sym_2332 L y *ᵥ h) *ᵥ v + a • v) (aux_sym_2332 L y *ᵥ v)
  rw [aux_iff_lem_1556.1 h1, smul_dotProduct] at h2
  rw [mulVec_add, (aux_lem_19859 hy.1).aux_sym_1028, aux_eq_lem_7499 hy, mulVec_smul, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, h2,
    add_neg_cancel]
theorem aux_sym_8472 (hy : y ∈ aux_sym_94 L x) : ∃ b ∈ aux_sym_5578 L h, ∃ a ∈ aux_sym_5578 L h, ∃ y' ∈ aux_sym_94 L x, aux_sym_2332 L y' *ᵥ h = -h ∧
    y = exp (ad L ℝ b) *ᵥ exp (ad L ℝ a) *ᵥ y' := by
  have hy0 : y ∈ aux_sym_8060 L := connectedComponentIn_subset _ _ hy
  obtain ⟨c⟩ := aux_nonempty_lem_25 t.mem.2 (aux_eq_lem_5542 t.mem t.p)
  obtain ⟨_, hw, hk⟩ := aux_sym_3763 hy0 (aux_sym_7418 L h 1 ⊔ aux_sym_7418 L h 2⁻¹) h
  obtain ⟨b, hb, a, ha, rfl⟩ := Submodule.mem_sup.1 hw
  set k := aux_sym_2332 L y *ᵥ (h - (b + a)) with hk'
  have h1 : ∀ s, s < 0 → c.E s *ᵥ k = 0 := fun s hs => aux_lem_12857 t.mem (by
    have h2 := aux_sym_2411 t.mem t.p (aux_iff_lem_1556.2 (c.aux_eq_lem_5794 s k))
    have h3 := hk _ (t.aux_sym_7870 h2 (neg_pos.2 hs))
    rw [← c.sum_eq_lem_80 k, mulVec_sum (aux_sym_9261 L ℝ), dotProduct_sum, c.sum_eq_lem_80, Finset.sum_eq_single s
      (fun s' _ e => aux_eq_zero_lem_949 h2 (aux_iff_lem_1556.2 (c.aux_eq_lem_5794 s' k)) fun h => e (by linarith))
      fun e => by rw [c.aux_eq_zero_lem_605 e, zero_mulVec, mulVec_zero (aux_sym_9261 L ℝ), dotProduct_zero]] at h3
    rwa [aux_eq_lem_3627])
  have h2 : ad L ℝ (h - (b + a)) *ᵥ k ∈ aux_sym_7418 L h 1 ⊔ aux_sym_7418 L h 2⁻¹ := by
    rw [← c.sum_eq_lem_80 k, mulVec_sum]
    refine sum_mem fun s _ => ?_
    have h3 := aux_iff_lem_1556.2 (c.aux_eq_lem_5794 s k)
    rcases lt_or_ge s 0 with hs | hs
    · rw [h1 s hs, mulVec_zero]
      exact zero_mem _
    rw [aux_sym_6328, aux_sym_5935, sub_mulVec, add_mulVec, c.aux_eq_lem_5794]
    refine sub_mem ?_ (add_mem (t.aux_sym_7870 (aux_mem_lem_1383 hb h3) (by linarith)) (t.aux_sym_7870 (aux_mem_lem_1383 ha h3) (by linarith)))
    rcases hs.eq_or_lt with rfl | hs
    exacts [by rw [zero_smul]; exact zero_mem _, Submodule.smul_mem _ _ (t.aux_sym_7870 h3 hs)]
  have h3 : ad L ℝ (h - (b + a)) *ᵥ k = 0 := aux_lem_12857 hy0 (by
    rw [(aux_lem_19859 hy0.1).aux_sym_1028, ← hk', show aux_sym_2332 L y *ᵥ k = _ from aux_eq_lem_7499 hy0 _, aux_eq_lem_10312 k]
    obtain ⟨p, hp, q, hq, e⟩ := Submodule.mem_sup.1 h2
    rw [← e]
    simp only [mulVec_neg, dotProduct_neg, mulVec_add, add_dotProduct, dotProduct_add, aux_eq_zero_lem_949 hp hp (by norm_num),
      aux_eq_zero_lem_949 hp hq (by norm_num), aux_eq_zero_lem_949 hq hp (by norm_num), aux_eq_zero_lem_949 hq hq (by norm_num), add_zero, neg_zero])
  have e1 : ad L ℝ ((2 : ℝ) • a) *ᵥ h = -a := by rw [aux_eq_lem_10312, mulVec_smul, aux_iff_lem_1556.1 ha]; module
  have e2 : ad L ℝ b *ᵥ (h + -a) = -b := by
    rw [mulVec_add, mulVec_neg, t.aux_sym_7269 (aux_mem_lem_1383 hb ha) (by norm_num), aux_eq_lem_10312, aux_iff_lem_1556.1 hb]; module
  have aux_sym_7858 : (exp (ad L ℝ b) * exp (ad L ℝ ((2 : ℝ) • a))) *ᵥ h = h - (b + a) := by
    rw [← mulVec_mulVec, aux_lem_14521 (v := h) (by rw [e1, mulVec_neg, aux_sym_8511, smul_mulVec, aux_sym_6513]; simp), e1,
      aux_lem_14521 (by rw [e2, mulVec_neg, aux_sym_6513, neg_zero]), e2]
    abel
  have hν := (exp_lem_16 (L := L) b).mul (exp_lem_16 ((2 : ℝ) • a))
  have aux_sym_755 : exp (ad L ℝ b) * exp (ad L ℝ ((2 : ℝ) • a)) * (exp (ad L ℝ (-((2 : ℝ) • a))) * exp (ad L ℝ (-b))) = 1 := by
    rw [aux_eq_lem_14178, aux_eq_lem_14178, mul_assoc, ← mul_assoc (exp (ad L ℝ ((2 : ℝ) • a))), exp_eq_lem_88, one_mul, exp_eq_lem_88]
  have hy' := exp_mem_lem_9 (-((2 : ℝ) • a)) (exp_mem_lem_9 (-b) hy)
  have hy1 := connectedComponentIn_subset _ _ hy'
  refine ⟨b, Submodule.subset_span ⟨b, hb, -h, by rw [mulVec_neg, aux_eq_lem_10312, aux_iff_lem_1556.1 hb]; module⟩, _,
    Submodule.smul_mem _ 2 (t.aux_sym_8482 ha), _, hy', t.aux_sym_2804 hy1 ?_, by simp only [mulVec_mulVec, ← mul_assoc] at aux_sym_755 ⊢; rw [aux_sym_755, one_mulVec]⟩
  have aux_sym_6595 := mul_eq_one_comm.1 aux_sym_755
  have aux_sym_8197 := (hν.aux_decl_130 aux_sym_755).aux_sym_1028 (h - (b + a)) k
  rw [h3, mulVec_zero, ← aux_sym_7858, mulVec_mulVec h, aux_sym_6595, one_mulVec] at aux_sym_8197
  rw [mulVec_mulVec y, (hν.aux_decl_130 aux_sym_755).aux_sym_2332 aux_sym_6595, ← mulVec_mulVec h, ← mulVec_mulVec, aux_sym_7858, ← hk', ← aux_sym_8197]
theorem aux_sym_5282 (hc : ∀ y ∈ aux_sym_94 L x, ∃ Y, aux_sym_2332 L x *ᵥ Y = -Y ∧ y = exp (ad L ℝ Y) *ᵥ x) (hy : y ∈ aux_sym_94 L x) :
    ∃ b ∈ aux_sym_5578 L h, ∃ a ∈ aux_sym_5578 L h, ∃ l ∈ aux_sym_5578 L h, ∃ Y, aux_sym_2332 L x *ᵥ Y = -Y ∧ (∀ u ∈ aux_sym_7418 L h 1, ad L ℝ Y *ᵥ u = 0) ∧
      ad L ℝ Y *ᵥ h = 0 ∧ ad L ℝ Y *ᵥ ad L ℝ h *ᵥ x = 0 ∧
      y = (exp (ad L ℝ b) * exp (ad L ℝ a) * exp (ad L ℝ l) * exp (ad L ℝ Y)) *ᵥ x := by
  obtain ⟨b, hb, a, ha, y', hy', e, rfl⟩ := t.aux_sym_8472 hy
  obtain ⟨Z, aux_sym_5944, rfl⟩ := hc y' hy'
  have hθ := aux_lem_19859 t.mem.1
  have h_step_14488 := aux_eq_lem_5418 t.mem.1
  have h1 := exp_eq_lem_93 t.mem aux_sym_5944
  have h2 : Z ∈ aux_sym_7418 L h 0 := by
    have h3 := eq_zero_of_matrix_exp_lem t.mem.2 (x := ad L ℝ (Z + Z)) (v := h) (aux_eq_lem_5542 t.mem (by rw [mulVec_add, aux_sym_5944, neg_add])) (by
      rw [aux_sym_5935, Matrix.exp_add_of_commute _ _ (Commute.refl _)]
      nth_rw 2 [← h1]
      rw [← mul_assoc, ← mul_assoc, ← (exp_lem_16 Z).aux_sym_2332 (exp_eq_lem_88 _), ← mulVec_mulVec, t.p, mulVec_neg, e, neg_neg])
    rw [aux_eq_lem_10312, mulVec_add] at h3
    rw [aux_iff_lem_1556]
    linear_combination (norm := module) (-2⁻¹ : ℝ) • h3
  let 𝔩 := Submodule.span ℝ {w | ∃ u ∈ aux_sym_7418 L h 1, ∃ z ∈ aux_sym_7418 L h 1, w = ad L ℝ u *ᵥ aux_sym_2332 L x *ᵥ z}
  have l1 : 𝔩 ≤ 𝔩.comap (aux_sym_2332 L x).mulVecLin ⊓ (aux_sym_7418 L h 0 ⊓ aux_sym_5578 L h) := Submodule.span_le.2 (by
    rintro _ ⟨u, hu, z, hz, rfl⟩
    refine ⟨?_, by simpa using aux_mem_lem_1383 hu (aux_sym_2411 t.mem t.p hz), Submodule.subset_span ⟨u, hu, _, rfl⟩⟩
    show aux_sym_2332 L x *ᵥ _ ∈ 𝔩
    rw [hθ.aux_sym_1028, aux_eq_lem_7499 t.mem, aux_eq_lem_10312]
    exact neg_mem (Submodule.subset_span ⟨z, hz, u, hu, rfl⟩))
  obtain ⟨l, hl, h3⟩ := aux_sym_3763 t.mem 𝔩 Z
  have h_step_13968 : ∀ u v, (aux_sym_2332 L x *ᵥ u) ⬝ᵥ aux_sym_9261 L ℝ *ᵥ aux_sym_2332 L x *ᵥ v = u ⬝ᵥ aux_sym_9261 L ℝ *ᵥ v := fun u v => by
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hθ.aux_sym_9261 h_step_14488]
  have h4 : ∀ u ∈ 𝔩, u ⬝ᵥ aux_sym_9261 L ℝ *ᵥ (Z - l) = 0 := fun u hu => (h_step_13968 _ _).symm.trans (h3 _ (l1 hu).1)
  have h5 : aux_sym_2332 L x *ᵥ (Z - l) = -(Z - l) := eq_neg_of_add_eq_zero_left (aux_lem_12857 t.mem (by
    have hm : aux_sym_2332 L x *ᵥ (Z - l) + (Z - l) ∈ 𝔩 := by
      rw [mulVec_sub, aux_sym_5944, show -Z - aux_sym_2332 L x *ᵥ l + (Z - l) = -(aux_sym_2332 L x *ᵥ l + l) by abel]
      exact neg_mem (add_mem (l1 hl).1 hl)
    rw [mulVec_add, aux_eq_lem_7499 t.mem, mulVec_add, dotProduct_add, h4 _ hm, h3 _ hm, add_zero]))
  have aux_sym_10106 : ∀ u ∈ aux_sym_7418 L h 1, ad L ℝ (Z - l) *ᵥ u = 0 := fun u hu => aux_lem_12857 t.mem (by
    have h7 := h4 _ (Submodule.subset_span ⟨u, hu, _, zero_add (1 : ℝ) ▸ aux_mem_lem_1383 (sub_mem h2 (l1 hl).2.1) hu, rfl⟩)
    rw [aux_eq_lem_8861, aux_eq_lem_3627, aux_eq_lem_10312 u, neg_dotProduct, neg_neg] at h7
    exact h7)
  have h7 : ∀ u ∈ aux_sym_7418 L h 1, ad L ℝ (Z - l) *ᵥ aux_sym_2332 L x *ᵥ u = 0 := fun u hu => by
    have := hθ.aux_sym_1028 (Z - l) u
    rwa [aux_sym_10106 u hu, mulVec_zero, h5, aux_eq_lem_14178, neg_mulVec, eq_comm, neg_eq_zero] at this
  have h_step_21241 : ad L ℝ (Z - l) *ᵥ l = 0 := Submodule.span_le (p := LinearMap.ker (ad L ℝ (Z - l)).mulVecLin) |>.2 (by
    rintro _ ⟨u, hu, z, hz, rfl⟩
    show ad L ℝ (Z - l) *ᵥ _ = 0
    rw [aux_sym_211, aux_sym_10106 u hu, h7 z hz, aux_eq_zero_lem_1359, zero_mulVec, mulVec_zero, add_zero]) hl
  obtain ⟨p, hp, m, hm, e1, -⟩ := t.aux_sym_74
  refine ⟨b, hb, a, ha, l, (l1 hl).2.2, Z - l, h5, aux_sym_10106, ?_, ?_, ?_⟩
  · rw [aux_eq_lem_10312, aux_iff_lem_1556.1 (sub_mem h2 (l1 hl).2.1), zero_smul, neg_zero]
  · rw [e1, mulVec_add, aux_sym_10106 p hp, ← aux_eq_lem_7499 t.mem m, h7 _ (neg_neg (1 : ℝ) ▸ aux_sym_2411 t.mem t.p hm), add_zero]
  · rw [mul_assoc _ (exp (ad L ℝ l)), ← Matrix.exp_add_of_commute _ _
      (sub_eq_zero.1 ((aux_eq_lem_5927 (Z - l) l).symm.trans (by rw [h_step_21241, aux_eq_zero_lem_1359]))).symm, ← aux_sym_5935, add_sub_cancel, mulVec_mulVec,
      mulVec_mulVec]
end AuxNs2322

end aux_sym_6671.aux_sym_10665.G
