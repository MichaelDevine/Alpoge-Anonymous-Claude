import Proofs.General.AuxLemmas1362
import Proofs.General.Exp4
import Proofs.Measure.MeasureZmodEventuallyDefs4
import Proofs.Topology.FilterNnreal5
import Proofs.Measure.MeasureZmodTendsto
import Proofs.NumberField.NumberFieldPolyFinsetLe6
import Proofs.NumberField.NumberFieldMvpolyFinsetLe8

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs5399
open NumberField Module Height
open scoped nonZeroDivisors

namespace AuxNs866

variable {F : Type} [Field F] [NumberField F]

def finsetOptionDef_7 {ι : Type} (s : Finset ι) (x : ι → F) : Option s → F :=
  fun o => o.elim 1 fun i => x i

theorem prod_le_of_finset_lem_7 {ι : Type} (s : Finset ι) (x : ι → F) :
    mulHeight (finsetOptionDef_7 s x) ≤ ∏ i ∈ s, mulHeight₁ (x i) := by
  classical
  let T : (s → Fin 2) → F := fun f => ∏ i : s, ![x i, 1] (f i)
  let g : Option s → (s → Fin 2) := fun o => o.elim (fun _ => 1) fun i j => if j = i then 0 else 1
  have hT : mulHeight T = ∏ i : s, mulHeight ![x i, 1] := by
    refine mulHeight_fun_prod_eq (x := fun i : s => ![x i, 1]) fun i h => ?_
    simpa using congrFun h 1
  have hg : finsetOptionDef_7 s x = T ∘ g := by
    funext o
    rcases o with _ | i
    · simp [finsetOptionDef_7, T, g]
    · simp only [finsetOptionDef_7, Option.elim_some, Function.comp_apply, T, g]
      rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
      simp
  rw [hg, ← Finset.prod_coe_sort s]
  calc mulHeight (T ∘ g) ≤ mulHeight T := mulHeight_comp_le g T
    _ = ∏ i : s, mulHeight₁ (x i) := by rw [hT]; simp [mulHeight₁_eq_mulHeight]

theorem aux_lem_26279 {ι : Type} (s : Finset ι) (x : ι → F) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ i ∈ s, IsIntegral ℤ ((n : F) * x i) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert a s ha ih =>
    obtain ⟨n, hn, h⟩ := ih
    obtain ⟨m, hm, -, aux_sym_10627⟩ := NumberField.exists_nat_le_mulHeight₁ (x a)
    have aux_sym_1276 : ∀ k : ℕ, IsIntegral ℤ (k : F) := fun k => by
      simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ F k))
    refine ⟨m * n, mul_ne_zero hm hn, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · have e : ((m * n : ℕ) : F) * x i = (n : F) * ((m : F) * x i) := by push_cast; ring
      rw [e]
      exact (aux_sym_1276 n).mul aux_sym_10627
    · have e : ((m * n : ℕ) : F) * x i = (m : F) * ((n : F) * x i) := by push_cast; ring
      rw [e]
      exact (aux_sym_1276 m).mul (h i hi)

theorem aux_le_lem_1985 {a : F} {B : ℝ} (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w a ≤ B) :
    house a ≤ B := by
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  have := h (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply] at this

theorem aux_le_lem_1575 {a : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (h : ∀ w : InfinitePlace F, w (a : F) ≤ B) :
    aux_sym_349.aux_sym_2211 a ≤ Real.log B :=
  Real.log_le_log (by positivity) (max_le hB (aux_le_lem_1985 (by linarith) h))

theorem aux_le_lem_9731 : 0 ≤ aux_sym_10058.numberFieldFinrankLogDef_102 F := by
  unfold aux_sym_10058.numberFieldFinrankLogDef_102
  refine div_nonneg (Real.log_nonneg ?_) (by positivity)
  have := Int.one_le_abs (NumberField.discr_ne_zero F)
  exact_mod_cast this

theorem aux_le_lem_8728 : 1 ≤ aux_sym_10058.finrankExpDef F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have he : 1 ≤ Real.exp (aux_sym_10058.numberFieldFinrankLogDef_102 F) := Real.one_le_exp aux_le_lem_9731
  unfold aux_sym_10058.finrankExpDef
  nlinarith [mul_le_mul hd hd zero_le_one (by linarith)]

theorem log_le_lem_607 : Real.log (3 * aux_sym_10058.finrankExpDef F) ≤
    2 * aux_sym_10058.aux_sym_7889 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hL : 0 ≤ aux_sym_10058.numberFieldFinrankLogDef_102 F := aux_le_lem_9731
  have hl : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have aux_sym_10106 : Real.log 6 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num), show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  have e : Real.log (3 * aux_sym_10058.finrankExpDef F) =
      Real.log 6 + 2 * Real.log (finrank ℚ F) + aux_sym_10058.numberFieldFinrankLogDef_102 F := by
    unfold aux_sym_10058.finrankExpDef
    rw [show 3 * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (aux_sym_10058.numberFieldFinrankLogDef_102 F)) =
      6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (aux_sym_10058.numberFieldFinrankLogDef_102 F) by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_exp]
    push_cast; ring
  rw [e]
  unfold aux_sym_10058.aux_sym_7889
  nlinarith [mul_nonneg hl hL]

theorem place_finrank_of_finset_lem {ι : Type} (s : Finset ι) (x : ι → F) {n : ℕ} (hn : n ≠ 0)
    (y : Option s → 𝓞 F)
    (hy : ∀ o, (y o : F) = n * finsetOptionDef_7 s x o) :
    (n : ℝ) ^ finrank ℚ F * ∏ w : InfinitePlace F, (⨆ o, w (finsetOptionDef_7 s x o)) ^ w.mult =
      mulHeight (finsetOptionDef_7 s x) * (Ideal.span (Set.range y)).absNorm := by
  have hn' : (n : F) ≠ 0 := by exact_mod_cast hn
  have hy0 : y ≠ 0 := fun h => by
    have := hy none
    rw [h] at this
    simp [finsetOptionDef_7] at this
    exact hn' this.symm
  have key := NumberField.absNorm_mul_finprod_finitePlace_eq_one hy0
  have hyz : (fun o => (y o : F)) = (n : F) • finsetOptionDef_7 s x := by funext o; simp [hy]
  have aux_sym_8036 : (fun o => (y o : F)) ≠ 0 := fun h => hy0 (by funext o; simpa using congrFun h o)
  have hm := NumberField.mulHeight_eq aux_sym_8036
  rw [hyz, mulHeight_smul_eq_mulHeight _ hn'] at hm
  have hw : ∀ w : InfinitePlace F, (⨆ o, w (y o : F)) = n * ⨆ o, w (finsetOptionDef_7 s x o) := by
    intro w
    simp_rw [hy, map_mul, InfinitePlace.map_natCast]
    exact (Real.mul_iSup_of_nonneg (Nat.cast_nonneg n) _).symm
  rw [hm, mul_assoc, mul_comm (∏ᶠ v : FinitePlace F, _), key, mul_one]
  simp_rw [hw, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      InfinitePlace.sum_mult_eq]

theorem finrank_eq_of_ideal_lem (n : ℕ) (A : Ideal (𝓞 F)) :
    ((FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F)⁻¹) *
      (A : FractionalIdeal (𝓞 F)⁰ F))⁻¹ : ℚ) : ℝ) = (n : ℝ) ^ finrank ℚ F / A.absNorm := by
  rw [map_inv₀, map_mul, FractionalIdeal.absNorm_span_singleton, FractionalIdeal.coeIdeal_absNorm,
    show ((n : F)⁻¹) = algebraMap ℚ F ((n : ℚ)⁻¹) by simp, Algebra.norm_algebraMap,
    abs_of_nonneg (by positivity)]
  push_cast
  rw [mul_inv, inv_pow, inv_inv, div_eq_mul_inv]

end AuxNs866

open AuxNs866 in
theorem aux_lem_8192 : auxDef_13287 := by
  intro hE F _ _ ι s x
  classical
  obtain ⟨n, hn, hint⟩ := aux_lem_26279 s x
  have hn' : (n : F) ≠ 0 := by exact_mod_cast hn
  set z := finsetOptionDef_7 s x
  have hzint : ∀ o, IsIntegral ℤ ((n : F) * z o) := by
    rintro (_ | i)
    · simpa [z, finsetOptionDef_7] using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ F n))
    · exact hint i i.2
  let y : Option s → 𝓞 F := fun o => ⟨(n : F) * z o, hzint o⟩
  have hy : ∀ o, (y o : F) = n * z o := fun o => rfl
  set A := Ideal.span (Set.range y)
  have h_step_37854 : A ≠ ⊥ := by
    intro h
    have hmem : y none ∈ A := Ideal.subset_span ⟨none, rfl⟩
    rw [h, Ideal.mem_bot] at hmem
    have := hy none
    rw [hmem] at this
    simp [z, finsetOptionDef_7] at this
    exact hn' this.symm
  set J : FractionalIdeal (𝓞 F)⁰ F := FractionalIdeal.spanSingleton _ ((n : F)⁻¹) *
      (A : FractionalIdeal (𝓞 F)⁰ F) with aux_sym_5952
  have h_step_35628 : J ≠ 0 := by
    rw [aux_sym_5952]
    refine mul_ne_zero (by rw [ne_eq, FractionalIdeal.spanSingleton_eq_zero_iff]; exact
                             inv_ne_zero hn') ?_
    exact (FractionalIdeal.coeIdeal_ne_zero).2 h_step_37854
  have hzJ : ∀ o, z o ∈ J := fun o => by
    refine FractionalIdeal.mem_singleton_mul.2
        ⟨(y o : F), (FractionalIdeal.mem_coeIdeal _).2 ⟨y o, Ideal.subset_span ⟨o, rfl⟩, rfl⟩, ?_⟩
    rw [hy, ← mul_assoc, inv_mul_cancel₀ hn', one_mul]
  set M : InfinitePlace F → ℝ := fun w => ⨆ o, w (z o) with hM
  have h_step_35219 : ∀ w o, w (z o) ≤ M w := fun w o =>
      le_ciSup (f := fun o => w (z o)) (Set.finite_range _).bddAbove o
  have hM1 : ∀ w, 1 ≤ M w := fun w => by simpa [z, finsetOptionDef_7] using h_step_35219 w none
  set H := ∑ i ∈ s, aux_sym_4157.ht (x i) with hH
  set N : InfinitePlace F → ℝ := fun w => Real.exp H / M w with hN
  have h_step_7190 : ∀ w, 0 < N w := fun w => div_pos (Real.exp_pos H) (by linarith [hM1 w])
  have hd : 0 < finrank ℚ F := Module.finrank_pos
  have aux_sym_4200 : Real.exp H ^ finrank ℚ F = ∏ i ∈ s, mulHeight₁ (x i) := by
    rw [← Real.exp_nat_mul, hH, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [aux_sym_4157.ht, mul_div_cancel₀ _ (by positivity), logHeight₁, Real.exp_log (mulHeight₁_pos _)]
  have hnorm : ((FractionalIdeal.absNorm J⁻¹ : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult := by
    rw [aux_sym_5952, finrank_eq_of_ideal_lem]
    have hP : 0 < ∏ w : InfinitePlace F, M w ^ w.mult :=
      Finset.prod_pos fun w _ => pow_pos (by linarith [hM1 w]) _
    have h_step_35558 : (0 : ℝ) < A.absNorm := by
      exact_mod_cast Nat.pos_of_ne_zero fun h => h_step_37854 (Ideal.absNorm_eq_zero_iff.1 h)
    have aux_sym_8200 : ∏ w, N w ^ w.mult = Real.exp H ^ finrank ℚ F / ∏ w : InfinitePlace F,
        M w ^ w.mult := by
      simp_rw [hN, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum,
          InfinitePlace.sum_mult_eq]
    rw [aux_sym_8200, div_le_div_iff₀ h_step_35558 hP, place_finrank_of_finset_lem s x hn y hy, aux_sym_4200]
    exact mul_le_mul_of_nonneg_right (prod_le_of_finset_lem_7 s x) h_step_35558.le
  obtain ⟨u, hu, aux_sym_7917⟩ := hE F J⁻¹ N (inv_ne_zero h_step_35628) h_step_7190 hnorm
  have h_step_29459 : ∀ o, ∃ b : 𝓞 F, (b : F) = u * z o := fun o => by
    obtain ⟨b, hb⟩ := (FractionalIdeal.mem_one_iff _).1
        (((FractionalIdeal.mem_inv_iff h_step_35628).1 hu) (z o) (hzJ o))
    exact ⟨b, hb⟩
  choose b hb using h_step_29459
  have hμ : 1 ≤ aux_sym_10058.finrankExpDef F := aux_le_lem_8728
  have hH : 0 ≤ H := Finset.sum_nonneg fun i _ =>
      div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hwu : ∀ w : InfinitePlace F, w u * M w ≤ 3 * aux_sym_10058.finrankExpDef F * Real.exp H :=
      fun w => by
    have aux_sym_7333 : 0 < M w := by linarith [hM1 w]
    calc w u * M w ≤ 3 * aux_sym_10058.finrankExpDef F * N w * M w :=
          mul_le_mul_of_nonneg_right (aux_sym_7917 w).2 aux_sym_7333.le
      _ = 3 * aux_sym_10058.finrankExpDef F * Real.exp H := by rw [hN]; field_simp
  have hB1 : 1 ≤ 3 * aux_sym_10058.finrankExpDef F * Real.exp H := by
    nlinarith [Real.one_le_exp hH]
  have aux_sym_5417 : Real.log (3 * aux_sym_10058.finrankExpDef F * Real.exp H) ≤
      H + 2 * aux_sym_10058.aux_sym_7889 F := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp]
    linarith [log_le_lem_607 (F := F)]
  have aux_sym_989 : (b none : F) = u := by rw [hb]; simp [z, finsetOptionDef_7]
  refine ⟨b none, fun i => if h : i ∈ s then b (some ⟨i, h⟩) else 0, ?_, ?_, ?_⟩
  · intro h0
    have hu0 : u = 0 := by rw [← aux_sym_989, h0]; simp
    let w : InfinitePlace F := Classical.arbitrary _
    have := (aux_sym_7917 w).1
    rw [hu0, map_zero] at this
    exact absurd this (not_le.2 (mul_pos (by linarith) (h_step_7190 w)))
  · refine (aux_le_lem_1575 hB1 fun w => ?_).trans aux_sym_5417
    rw [aux_sym_989]
    exact (le_mul_of_one_le_right (by positivity) (hM1 w)).trans (hwu w)
  · intro i hi
    simp only [hi, dite_true]
    have hxi : (b (some ⟨i, hi⟩) : F) = u * x i := by rw [hb]; simp [z, finsetOptionDef_7]
    refine ⟨by rw [hxi, aux_sym_989], (aux_le_lem_1575 hB1 fun w => ?_).trans aux_sym_5417⟩
    rw [hxi, map_mul]
    have := h_step_35219 w (some ⟨i, hi⟩)
    simp only [z, finsetOptionDef_7, Option.elim_some] at this
    exact (mul_le_mul_of_nonneg_left this (by positivity)).trans (hwu w)

end aux_sym_5167.AuxNs105.AuxNs5399
