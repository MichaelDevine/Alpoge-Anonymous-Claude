import Proofs.Measure.MeasureMvpolySubmoduleExists
import Proofs.MvPolynomial.MvpolyPolyMatrix44

set_option autoImplicit false
noncomputable section
namespace aux_sym_10601.AuxNs2002.Le
open MvPolynomial Filter Topology aux_sym_10601.A MvpolyPolyNs15 Submodule
variable {ι R : Type} [Fintype ι] [CommRing R] [Algebra ℂ R] (x : ι → R)

omit [Fintype ι] in
theorem aux_lem_22980 {P : aux_sym_360 ι} {k : ℕ} (h : P.IsHomogeneous k) : aeval x P ∈ span ℂ (Set.range x) ^ k := by
  have := mem_map_of_mem (f := (aeval x : aux_sym_360 ι →ₐ[ℂ] R).toLinearMap) ((homogeneousSubmodule_one_pow (σ := ι) (R := ℂ) k).ge h)
  rwa [Submodule.map_pow, homogeneousSubmodule_one_eq_span_X, map_span, ← Set.range_comp, show (aeval x : aux_sym_360 ι →ₐ[ℂ] R).toLinearMap ∘ X = x from funext fun i => aeval_X x i] at this
omit [Fintype ι] in
theorem complex_aeval_mem_of_mvpoly_lem (o : 1 ∈ span ℂ (Set.range x)) {P : aux_sym_360 ι} {k : ℕ} (h : P.totalDegree ≤ k) : aeval x P ∈ span ℂ (Set.range x) ^ k := by
  rw [← sum_homogeneousComponent P, map_sum]
  exact sum_mem fun i m => pow_le_pow_right' (one_le.2 o) ((Nat.lt_succ_iff.1 (Finset.mem_range.1 m)).trans h) (aux_lem_22980 x (homogeneousComponent_isHomogeneous i P))
theorem aux_sym_4680 {P : ι → aux_sym_360 ι} {k : ℕ} (h : ∀ i, (P i).IsHomogeneous k) (z : ∀ y, ev P y = 0 → y = 0) : ∃ b, ∀ n,
    span ℂ (Set.range fun φ : (Fin n → ι) × (Fin b → ι) => aeval x ((∏ s, P (φ.1 s)) * ∏ s, X (φ.2 s))) = span ℂ (Set.range x) ^ (b + n * k) := by
  obtain ⟨b, M, e⟩ := aux_sym_1793 ⟨ι, ⊥, P, h, fun _ _ _ => bot_le (α := Ideal _), fun _ _ => bot_le (α := Ideal _), fun y _ => z y⟩
  obtain ⟨W, hW⟩ : ∃ W, W = span ℂ (Set.range fun i => aeval x (P i)) := ⟨_, rfl⟩
  have w : W * span ℂ (Set.range x) ^ b = span ℂ (Set.range x) ^ (b + k) := by
    refine le_antisymm (by
      rw [pow_add, mul_comm, hW]; exact mul_le_mul_right (span_le.2 (Set.range_subset_iff.2 fun i => aux_lem_22980 x (h i))) _) ?_
    rw [MvpolyPolyNs15.submodule_complex_eq_lem, MvpolyPolyNs15.submodule_complex_eq_lem]
    refine span_le.2 (Set.range_subset_iff.2 fun u => ?_)
    have : aux_sym_176 (b + k) (X : ι → aux_sym_360 ι) u = ∑ j, M u j • (P j.2 * aux_sym_176 b X j.1) := MvPolynomial.funext fun y => by
      simpa [aux_sym_176, Matrix.mulVec, dotProduct, ev, smul_eval, mul_comm] using congrFun (e y (bot_le (α := Ideal _))) u
    have := congrArg (aeval x) this
    simp only [aux_sym_176, map_prod, map_sum, map_smul, map_mul, aeval_X] at this
    rw [aux_sym_176, this]
    exact sum_mem fun j _ => smul_mem _ _ (mul_mem_mul (hW ▸ subset_span ⟨j.2, rfl⟩) (subset_span ⟨j.1, rfl⟩))
  refine ⟨b, fun n => Eq.trans (b := W ^ n * span ℂ (Set.range x) ^ b) ?_ ?_⟩
  · rw [hW, MvpolyPolyNs15.submodule_complex_eq_lem, MvpolyPolyNs15.submodule_complex_eq_lem, span_mul_span]
    refine congrArg _ (Set.ext fun a => ⟨?_, ?_⟩)
    · rintro ⟨φ, rfl⟩
      exact ⟨_, ⟨φ.1, rfl⟩, _, ⟨φ.2, rfl⟩, by simp [aux_sym_176]⟩
    · rintro ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, rfl⟩
      exact ⟨(u, v), by simp [aux_sym_176]⟩
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_assoc, w, pow_add, ← mul_assoc, ih, ← pow_add, add_mul, one_mul, add_assoc]
omit [Fintype ι] in
theorem aux_decl_128 {p : Ideal (aux_sym_360 ι)} {V : aux_sym_5898 p} {r δ : ℕ} (f : V.FG) (h : AuxNs5324 V r δ) : ∀ᶠ T : ℕ in atTop, (Module.finrank ℂ ↥(V ^ T) : ℝ) ≤ (δ + 1) * T ^ r := by
  obtain ⟨-, b, fb, h⟩ := h
  have f' : (b ⊔ 1).FG := fb.sup ⟨{1}, by simp [one_eq_span]⟩
  filter_upwards [(h _ f' le_sup_left).eventually (gt_mem_nhds (lt_add_one _)), eventually_gt_atTop 0] with T a aux_sym_8380
  have := Module.Finite.iff_fg.2 ((f.pow T).mul f')
  refine (Nat.cast_le.2 (finrank_mono (le_mul_of_one_le_right' (le_sup_right : 1 ≤ b ⊔ 1)))).trans (le_trans ?_ ((div_lt_iff₀ (by positivity)).1 a).le)
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.2 r.factorial_pos)
theorem le_of_eventually_filter_lem_5 {α β γ : ℝ} (h : ∀ᶠ m : ℕ in atTop, α * m ≤ β + γ * Real.log m) : α ≤ 0 := by
  have t := (tendsto_const_div_atTop_nhds_zero_nat β).add ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul γ)
  rw [mul_zero, add_zero] at t
  refine ge_of_tendsto t ((h.and (eventually_gt_atTop 0)).mono fun m a => ?_)
  rw [Function.comp_apply, id, ← mul_div_assoc, ← add_div]
  exact (le_div_iff₀ (Nat.cast_pos.2 a.2)).2 a.1
theorem aux_sym_105 {d e : ℕ} (hd : 2 ≤ d) (he : 2 ≤ e) {α β γ : ℝ} (h : ∀ l, α * (d ^ l * e ^ l) ≤ β * d ^ l + γ * e ^ l) : α ≤ 0 := by
  have d1 : (1 : ℝ) < d := by exact_mod_cast hd
  have e1 : (1 : ℝ) < e := by exact_mod_cast he
  have t := ((tendsto_pow_atTop_atTop_of_one_lt e1).const_div_atTop β).add ((tendsto_pow_atTop_atTop_of_one_lt d1).const_div_atTop γ)
  rw [add_zero] at t
  refine ge_of_tendsto' t fun l => ?_
  rw [div_add_div _ _ (by positivity) (by positivity), le_div_iff₀ (by positivity)]
  linarith [h l]
theorem box (r M : ℕ) : ∃ α : Fin (M ^ r) → Fin r →₀ ℕ, (∀ j i, α j i ≤ M) ∧ ∀ a : Fin (M ^ r) → ℂ, a ≠ 0 →
    (∑ j, a j • monomial (α j) 1 : aux_sym_360 (Fin r)) ≠ 0 ∧ (∑ j, a j • monomial (α j) 1 : aux_sym_360 (Fin r)).totalDegree ≤ r * M := by
  let α := fun j : Fin (M ^ r) => Finsupp.equivFunOnFinite.symm fun i => (finFunctionFinEquiv.symm j i : ℕ)
  have i : Function.Injective α := fun j k e => finFunctionFinEquiv.symm.injective (funext fun i => Fin.ext (DFunLike.congr_fun e i))
  have l : ∀ j i, α j i ≤ M := fun j i => (finFunctionFinEquiv.symm j i).2.le
  refine ⟨α, l, fun a n => ⟨fun z => n (funext fun j => by simpa [coeff_sum, i.eq_iff] using congrArg (·.coeff (α j)) z),
    totalDegree_finsetSum_le fun j _ => (totalDegree_smul_le _ _).trans ((totalDegree_monomial_le _ _).trans ?_)⟩⟩
  rw [Finsupp.sum_fintype _ _ fun _ => rfl]
  exact (Finset.sum_le_card_nsmul _ _ M fun i _ => l j i).trans_eq (by simp)
theorem aux_decl_448 {r : ℕ} {M n C η z : ℝ} (aux_sym_1090 : 1 ≤ M) (C1 : 1 ≤ C) (n0 : 0 ≤ n) (aux_sym_5940 : 0 ≤ η) (l : n ≤ C * M ^ r) (h : M ^ r * z ≤ n * (η + Real.log n)) :
    z ≤ C * (η + Real.log C + r * Real.log M) := by
  have a := Real.log_nonneg (one_le_mul_of_one_le_of_one_le C1 (one_le_pow₀ (n := r) aux_sym_1090))
  have b : Real.log n ≤ Real.log (C * M ^ r) := n0.eq_or_lt.elim (fun e => by rwa [← e, Real.log_zero]) fun e => Real.log_le_log e l
  refine le_of_mul_le_mul_left (h.trans ((mul_le_mul_of_nonneg_left (add_le_add_right b η) n0).trans
    ((mul_le_mul_of_nonneg_right l (add_nonneg aux_sym_5940 a)).trans_eq ?_))) (by positivity : 0 < M ^ r)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; ring
end aux_sym_10601.AuxNs2002.Le
