import Proofs.CoreArithmetic.AbelianHeightsStateNsCoreArithmeticStruct36

noncomputable section

namespace Arithmetic2.SmoothCurve.AbelianHeightsStateNs



namespace PolynomialRingsNs1124
open NumberField

variable {E : Type} [Field E] [NumberField E]

theorem fin_place_log_eq_zero_of_inf_place_lem_10 {x : E} (hx : x ≠ 0) :
    ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (v x) +
      ∑ᶠ v : FinitePlace E, Real.log (v x) = 0 := by
  have hi : ∀ v : InfinitePlace E, 0 < v x := fun v => InfinitePlace.pos_iff.2 hx
  have hf : ∀ v : FinitePlace E, 0 < v x := fun v => FinitePlace.pos_iff.2 hx
  have h := congrArg Real.log (prod_abs_eq_one hx)
  rw [Real.log_mul (Finset.prod_pos fun v _ => pow_pos (hi v) _).ne'
    (finprod_induction (0 < ·) one_pos (fun _ _ => mul_pos) fun v => hf v).ne',
    Real.log_prod fun v _ => (pow_pos (hi v) _).ne', Real.log_finprod fun v => hf v,
    Real.log_one] at h
  simpa only [Real.log_pow] using h

omit [NumberField E] in
theorem matrix_linear_exists_lem_8 {n : ℕ} (w : AbsoluteValue E ℝ) {x : Fin n → E} (hx : x ≠ 0) :
    ∃ i, x i ≠ 0 ∧ ⨆ j, w (x j) = w (x i) := by
  obtain ⟨i₀, h₀⟩ := Function.ne_iff.1 hx
  have : Nonempty (Fin n) := ⟨i₀⟩
  obtain ⟨i, e⟩ := exists_eq_ciSup_of_finite (f := fun i => w (x i))
  exact ⟨i, w.pos_iff.1 ((w.pos h₀).trans_le (e ▸ Finite.le_ciSup (fun i => w (x i)) i₀)), e.symm⟩

theorem fin_place_log_finite_of_inf_place_log_height_lem_4 {n : ℕ} {x : Fin n → E} (hx : x ≠ 0) (I : AbsoluteValue E ℝ → Fin n)
    (hI : ∀ w : AbsoluteValue E ℝ, x (I w) ≠ 0)
    (hs : ∀ w : AbsoluteValue E ℝ, ⨆ j, w (x j) = w (x (I w))) :
    Height.logHeight x = ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (v (x (I v.1))) +
      ∑ᶠ v : FinitePlace E, Real.log (v (x (I v.1))) := by
  have hi : ∀ v : InfinitePlace E, 0 < v (x (I v.1)) := fun v => InfinitePlace.pos_iff.2 (hI _)
  have hf : ∀ v : FinitePlace E, 0 < v (x (I v.1)) := fun v => FinitePlace.pos_iff.2 (hI _)
  have e₁ : ∀ v : InfinitePlace E, ⨆ j, v (x j) = v (x (I v.1)) := fun v => hs v.1
  have e₂ : ∀ v : FinitePlace E, ⨆ j, v (x j) = v (x (I v.1)) := fun v => hs v.1
  rw [Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hx]
  simp only [e₁, e₂]
  rw [Real.log_mul (Finset.prod_pos fun v _ => pow_pos (hi v) _).ne'
    (finprod_induction (0 < ·) one_pos (fun _ _ => mul_pos) fun v => hf v).ne',
    Real.log_prod fun v _ => (pow_pos (hi v) _).ne', Real.log_finprod fun v => hf v]
  simp only [Real.log_pow]

theorem fin_place_log_eq_lem_2 {f : FinitePlace E → E} (hf : (Set.range f).Finite) (h0 : ∀ v, f v ≠ 0) :
    (fun v : FinitePlace E => Real.log (v (f v))).HasFiniteSupport := by
  refine ((hf.inter_of_left {x | x ≠ 0}).biUnion fun x hx =>
    FinitePlace.hasFiniteMulSupport hx.2).subset fun v core_arithmetic_eq_lem_15176 =>
      Set.mem_biUnion (x := f v) (⟨⟨v, rfl⟩, h0 v⟩ : f v ∈ Set.range f ∩ {x | x ≠ 0}) ?_
  intro e
  exact core_arithmetic_eq_lem_15176 (by simp [e])

theorem log_le_lem_222 {p q r s t : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (m k : ℕ) (h : p * q ^ m ≤ r * s ^ m * t ^ k) :
    Real.log p + m * Real.log q ≤ Real.log r + m * Real.log s + k * Real.log t := by
  have := Real.log_le_log (by positivity) h
  rwa [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow] at this

theorem witt_subspace_eq_of_fin_place_lem_26 {f : FinitePlace E → ℝ} (c : ℝ) (hf : f.HasFiniteSupport) :
    (fun v => c * f v).HasFiniteSupport :=
  hf.subset fun v core_arithmetic_eq_lem_15176 e => core_arithmetic_eq_lem_15176 (by simp only [e, mul_zero])

theorem tensor_liouville_eq_lem_102 {f g : FinitePlace E → ℝ} (hf : f.HasFiniteSupport) (hg : g.HasFiniteSupport) :
    (fun v => f v + g v).HasFiniteSupport :=
  (hf.union hg).subset (Function.support_add f g)

end PolynomialRingsNs1124

theorem PolynomialRingsNs1124 : IsCoreArithmeticEqPred2288 := open NumberField Arithmetic2.SmoothCurve.AbelianHeightsStateNs.PolynomialRingsNs1124 in by
  intro _ E _ _ n n' m k N a b l α α' hm hN ha hb hl hα' hinf hfin
  choose Ia h_integrable_hyp_130 hsa using fun w => matrix_linear_exists_lem_8 (E := E) w ha
  choose h_eq_hyp_2410 h_le_hyp_2164 finrank_le_lem_260 using fun w => matrix_linear_exists_lem_8 (E := E) w hb
  rw [fin_place_log_finite_of_inf_place_log_height_lem_4 ha Ia h_integrable_hyp_130 hsa, fin_place_log_finite_of_inf_place_log_height_lem_4 hb h_eq_hyp_2410 h_le_hyp_2164 finrank_le_lem_260]
  have top : ∀ (w : AbsoluteValue E ℝ) j, w (b j) ≤ w (b (h_eq_hyp_2410 w)) := fun w j =>
    finrank_le_lem_260 w ▸ le_ciSup (f := fun j => w (b j)) (Set.finite_range _).bddAbove j
  have val_fld_4070 : (N : E) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hI : ∀ v : InfinitePlace E, Real.log (v l) + m * Real.log (v (a (Ia v.1))) ≤
      Real.log N + m * Real.log (v (b (h_eq_hyp_2410 v.1))) + k * Real.log (v (α v)) := by
    intro v
    obtain ⟨hα0, j, hj⟩ := hinf v
    obtain ⟨G, hG, e⟩ := hj (Ia v.1)
    refine log_le_lem_222 (InfinitePlace.pos_iff.2 hl) (InfinitePlace.pos_iff.2 (h_integrable_hyp_130 _))
      (Nat.cast_pos.2 hN) (InfinitePlace.pos_iff.2 (h_le_hyp_2164 _)) (InfinitePlace.pos_iff.2 hα0) m k ?_
    have e' := congrArg v e
    simp only [map_mul, map_pow] at e'
    rw [e']
    gcongr
    exact top v.1 j
  have hF : ∀ v : FinitePlace E, Real.log (v N) + Real.log (v l) + m * Real.log (v (a (Ia v.1)))
      ≤ m * Real.log (v (b (h_eq_hyp_2410 v.1))) + k * Real.log (v (α' v)) := by
    intro v
    obtain ⟨hα0, j, hj⟩ := hfin v
    obtain ⟨G, hG, e⟩ := hj (Ia v.1)
    have p : ∀ {x : E}, x ≠ 0 → 0 < v x := fun hx => FinitePlace.pos_iff.2 hx
    have h := log_le_lem_222 (mul_pos (p val_fld_4070) (p hl)) (p (h_integrable_hyp_130 v.1)) one_pos (p (h_le_hyp_2164 v.1)) (p hα0) m k ?_
    · rw [Real.log_mul (p val_fld_4070).ne' (p hl).ne', Real.log_one] at h
      linarith
    have e' := congrArg v e
    simp only [map_mul, map_pow] at e' hG
    calc v N * v l * v (a (Ia v.1)) ^ m = v N * (v l * v (a (Ia v.1)) ^ m) := by ring
      _ = (v N * v G) * (v (b j) ^ m * v (α' v) ^ k) := by rw [e']; ring
      _ ≤ 1 * (v (b (h_eq_hyp_2410 v.1)) ^ m * v (α' v) ^ k) := by
        gcongr
        exact top v.1 j
      _ = 1 * v (b (h_eq_hyp_2410 v.1)) ^ m * v (α' v) ^ k := by ring
  have sl := fin_place_log_eq_lem_2 (f := fun _ => l)
    ((Set.finite_singleton l).subset Set.range_const_subset) fun _ => hl
  have convexMeasureDef_132 := fin_place_log_eq_lem_2 (f := fun _ => (N : E))
    ((Set.finite_singleton _).subset Set.range_const_subset) fun _ => val_fld_4070
  have polynomialRingsDef_692 := fin_place_log_eq_lem_2 (f := fun v => a (Ia v.1)) ((Set.finite_range a).subset
    (Set.range_subset_iff.2 fun _ => ⟨_, rfl⟩)) fun _ => h_integrable_hyp_130 _
  have artin_galois_le_lem_2234 := fin_place_log_eq_lem_2 (f := fun v => b (h_eq_hyp_2410 v.1)) ((Set.finite_range b).subset
    (Set.range_subset_iff.2 fun _ => ⟨_, rfl⟩)) fun _ => h_le_hyp_2164 _
  have sα := fin_place_log_eq_lem_2 (f := α') hα' fun v => (hfin v).1
  have matrix_eq_lem_2602 := witt_subspace_eq_of_fin_place_lem_26 (m : ℝ) polynomialRingsDef_692
  have coreArithmeticDef_2492 := witt_subspace_eq_of_fin_place_lem_26 (m : ℝ) artin_galois_le_lem_2234
  have h_eq_hyp_7096 := witt_subspace_eq_of_fin_place_lem_26 (k : ℝ) sα
  have sF := finsum_le_finsum (tensor_liouville_eq_lem_102 (tensor_liouville_eq_lem_102 convexMeasureDef_132 sl) matrix_eq_lem_2602)
    (tensor_liouville_eq_lem_102 coreArithmeticDef_2492 h_eq_hyp_7096) hF
  rw [finsum_add_distrib (tensor_liouville_eq_lem_102 convexMeasureDef_132 sl) matrix_eq_lem_2602, finsum_add_distrib convexMeasureDef_132 sl,
    finsum_add_distrib coreArithmeticDef_2492 h_eq_hyp_7096, ← mul_finsum, ← mul_finsum, ← mul_finsum] at sF
  have h_step_hyp_15034 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hI v) (Nat.cast_nonneg (α := ℝ) v.mult)
  simp only [mul_add, Finset.sum_add_distrib] at h_step_hyp_15034
  have c1 : ∀ c : ℝ, ∀ g : InfinitePlace E → ℝ,
      ∑ v, (v.mult : ℝ) * (c * g v) = c * ∑ v, (v.mult : ℝ) * g v := fun c g => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [c1, c1, c1] at h_step_hyp_15034
  have hd : ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log N =
      Module.finrank ℚ E * Real.log N := by
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have hN' : ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (v (N : E)) =
      Module.finrank ℚ E * Real.log N := by
    simp only [InfinitePlace.map_natCast]; exact hd
  have pl := fin_place_log_eq_zero_of_inf_place_lem_10 hl
  have matrix_linear_eq_lem_1198 := fin_place_log_eq_zero_of_inf_place_lem_10 val_fld_4070
  rw [hd] at h_step_hyp_15034
  linarith

end Arithmetic2.SmoothCurve.AbelianHeightsStateNs
