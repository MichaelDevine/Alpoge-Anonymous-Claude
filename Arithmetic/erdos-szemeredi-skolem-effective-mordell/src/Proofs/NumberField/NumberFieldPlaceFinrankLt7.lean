module

public import Proofs.NumberField.NumberFieldPlacePoly33
public import Proofs.NumberField.NumberFieldFinrankEq

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

variable {K : Type} [Field K] [NumberField K]

private lemma finrank_lt_lem_12 : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
  exact_mod_cast Module.finrank_pos

private lemma finrank_eq_lem_18 (x : K) :
    (Module.finrank ℚ K : ℝ) * numberFieldDef_78 x = Height.logHeight₁ x := by
  have hd := (finrank_lt_lem_12 (K := K)).ne'
  rw [aux_lem_2895.1 K x]
  field_simp

private lemma log_le_lem_46 (n : ℕ) : Real.log n ≤ n * Real.log 2 := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · simp [h0]
  · rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast (Nat.lt_two_pow_self).le)

private lemma log_card_le_of_finset_lem_35 (ι : Type) (S : Finset ι) (x : ι → K) :
    numberFieldDef_78 (∑ i ∈ S, x i) ≤ ∑ i ∈ S, numberFieldDef_78 (x i) + S.card * Real.log 2 := by
  have hd := finrank_lt_lem_12 (K := K)
  have h := Height.logHeight₁_sum_le S x
  rw [totalWeight_eq_finrank K] at h
  refine le_of_mul_le_mul_left ?_ hd
  rw [finrank_eq_lem_18]
  calc Height.logHeight₁ (∑ i ∈ S, x i)
      ≤ (Module.finrank ℚ K : ℝ) * Real.log S.card + ∑ i ∈ S, Height.logHeight₁ (x i) := h
    _ = (Module.finrank ℚ K : ℝ) * (Real.log S.card + ∑ i ∈ S, numberFieldDef_78 (x i)) := by
        simp_rw [← finrank_eq_lem_18, mul_add, Finset.mul_sum]
    _ ≤ _ := by
        have := log_le_lem_46 S.card
        exact mul_le_mul_of_nonneg_left (by linarith) hd.le

private lemma sum_prod_le_of_finset_lem_17 (ι : Type) (S : Finset ι) (x : ι → K) :
    numberFieldDef_78 (∏ i ∈ S, x i) ≤ ∑ i ∈ S, numberFieldDef_78 (x i) := by
  refine le_of_mul_le_mul_left ?_ (finrank_lt_lem_12 (K := K))
  rw [finrank_eq_lem_18, Finset.mul_sum]
  simp_rw [finrank_eq_lem_18]
  exact Height.logHeight₁_prod_le S x

private lemma aux_le_lem_5498 (x : K) : 0 ≤ numberFieldDef_78 x := by
  rw [aux_lem_2895.1 K x]
  exact div_nonneg (Height.zero_le_logHeight₁ x) (finrank_lt_lem_12 (K := K)).le

private lemma le_of_place_lem_102 (v : FinitePlace K) (z : ℤ) : v (z : K) ≤ 1 := by
  rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply, map_intCast]
  exact IsUltrametricDist.norm_intCast_le_one _ z

private lemma log_le_lem_455 (z : ℤ) : numberFieldDef_78 (z : K) ≤ Real.log (|(z : ℝ)| + 1) := by
  have hd := finrank_lt_lem_12 (K := K)
  have hfin : ∑ᶠ v : FinitePlace K, Real.posLog (v (z : K)) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg v _)]
    exact le_of_place_lem_102 v z
  have hinf : ∀ w : InfinitePlace K, w (z : K) = |(z : ℝ)| := fun w => by
    rw [InfinitePlace.map_intCast, Int.norm_eq_abs]
  refine le_of_mul_le_mul_left ?_ hd
  rw [finrank_eq_lem_18, logHeight₁_eq, hfin, add_zero]
  simp_rw [hinf]
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  refine mul_le_mul_of_nonneg_left ?_ hd.le
  rw [add_comm]
  exact Real.posLog_le_log_one_add (abs_nonneg _)

private lemma bijective_of_ring_hom_lem (τ : K →+* K) : Function.Bijective τ :=
  Algebra.IsAlgebraic.algHom_bijective τ.toRatAlgHom

omit [NumberField K] in
private lemma ring_hom_comap_eq_lem_2 (e : K ≃+* K) (w : InfinitePlace K) :
    (w.comap (e : K →+* K)).comap (e.symm : K →+* K) = w := by
  ext x
  simp

omit [NumberField K] in
private lemma ring_hom_comap_eq_lem (e : K ≃+* K) (w : InfinitePlace K) :
    (w.comap (e.symm : K →+* K)).comap (e : K →+* K) = w := by
  ext x
  simp

private def placeRingHomComapDef (e : K ≃+* K) : InfinitePlace K ≃ InfinitePlace K where
  toFun w := w.comap (e : K →+* K)
  invFun w := w.comap (e.symm : K →+* K)
  left_inv w := ring_hom_comap_eq_lem_2 e w
  right_inv w := ring_hom_comap_eq_lem e w

omit [NumberField K] in
private lemma ring_hom_comap_eq_of_place_lem (e : K ≃+* K) (w : InfinitePlace K) :
    (w.comap (e : K →+* K)).mult = w.mult := by
  refine le_antisymm (InfinitePlace.mult_comap_le _ w) ?_
  calc w.mult = ((w.comap (e : K →+* K)).comap (e.symm : K →+* K)).mult := by
        rw [ring_hom_comap_eq_lem_2]
    _ ≤ _ := InfinitePlace.mult_comap_le _ _

private lemma eq_of_ideal_ring_hom_lem_8 (e : 𝓞 K ≃+* 𝓞 K) (I : Ideal (𝓞 K)) :
    (I.map e).absNorm = I.absNorm := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply,
    Submodule.cardQuot_apply]
  exact Nat.card_congr (Ideal.quotientEquiv I (I.map e) e rfl).toEquiv.symm

private lemma ideal_i_sup_lem (y : Fin 2 → 𝓞 K) (hy : y ≠ 0) :
    Height.mulHeight (fun i => (y i : K)) * ((Ideal.span (Set.range y)).absNorm : ℝ) =
      ∏ w : InfinitePlace K, (⨆ i, w (y i)) ^ w.mult := by
  have hy' : (fun i => (y i : K)) ≠ 0 := fun h =>
    hy (funext fun i => by simpa using congrFun h i)
  rw [mulHeight_eq hy', mul_assoc, mul_comm (∏ᶠ _ : FinitePlace K, _),
    absNorm_mul_finprod_finitePlace_eq_one hy, mul_one]

private lemma eq_of_ring_hom_lem_50 (e : K ≃+* K) (x : K) :
    Height.mulHeight₁ (e x) = Height.mulHeight₁ x := by
  obtain ⟨n, hn, a, ha, -⟩ := exists_nat_ne_zero_exists_integer_mul_eq_and_absNorm_span_eq_pow x
  set aux_sym_2833 := RingOfIntegers.mapRingEquiv e with h_step_32639
  set y : Fin 2 → 𝓞 K := ![a, (n : 𝓞 K)] with h_step_11123
  have h_step_53006 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h_step_15471 : (fun i => (y i : K)) = (n : K) • ![x, 1] := by
    ext i
    fin_cases i <;> simp [y, ha]
  have h_step_43403 : (fun i => ((aux_sym_2833 (y i) : 𝓞 K) : K)) = (n : K) • ![e x, 1] := by
    ext i
    fin_cases i <;> simp [y, aux_sym_2833, RingOfIntegers.mapRingEquiv_apply, ← ha]
  have hy : y ≠ 0 := fun h => h_step_53006 (by simpa [y] using congrArg (fun f => ((f 1 : 𝓞 K) : K)) h)
  have hz : (fun i => aux_sym_2833 (y i)) ≠ 0 := fun h =>
    h_step_53006 (by simpa [y, aux_sym_2833, RingOfIntegers.mapRingEquiv_apply] using
      congrArg   (fun f => ((f 1 : 𝓞 K) : K)) h)
  have hN : ((Ideal.span (Set.range y)).absNorm : ℝ) ≠ 0 :=
    left_ne_zero_of_mul_eq_one (absNorm_mul_finprod_finitePlace_eq_one hy)
  have h_step_26873 : Ideal.span (Set.range fun i => aux_sym_2833 (y i)) = (Ideal.span (Set.range y)).map aux_sym_2833 := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  rw [Height.mulHeight₁_eq_mulHeight, Height.mulHeight₁_eq_mulHeight,
    ← Height.mulHeight_smul_eq_mulHeight ![e x, 1] h_step_53006,
    ← Height.mulHeight_smul_eq_mulHeight ![x, 1] h_step_53006, ← h_step_15471, ← h_step_43403]
  refine mul_right_cancel₀ hN ?_
  rw [ideal_i_sup_lem y hy, ← eq_of_ideal_ring_hom_lem_8 aux_sym_2833, ← h_step_26873,
    ideal_i_sup_lem _ hz]
  refine Fintype.prod_equiv (placeRingHomComapDef e) _ _ fun w => ?_
  simp [placeRingHomComapDef, ring_hom_comap_eq_of_place_lem, aux_sym_2833, RingOfIntegers.mapRingEquiv_apply]

private lemma eq_of_ring_hom_lem_116 (τ : K →+* K) (x : K) : numberFieldDef_78 (τ x) = numberFieldDef_78 x := by
  set e := RingEquiv.ofBijective τ (bijective_of_ring_hom_lem τ)
  have hτ : τ x = e x := rfl
  rw [hτ, aux_lem_2895.1 K, aux_lem_2895.1 K x, Height.logHeight₁_eq_log_mulHeight₁,
    Height.logHeight₁_eq_log_mulHeight₁, eq_of_ring_hom_lem_50]

private lemma finrank_norm_le_of_ring_hom_lem_3 (σ : K →+* ℂ) (x : K) :
    ‖σ x‖ ≤ Real.exp (Module.finrank ℚ K * numberFieldDef_78 x) := by
  rw [finrank_eq_lem_18, logHeight₁_eq]
  set w := InfinitePlace.mk σ
  have hw : w x = ‖σ x‖ := InfinitePlace.apply σ x
  have h1 : Real.posLog (w x) ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.posLog (v x) := by
    calc Real.posLog (w x) ≤ (w.mult : ℝ) * Real.posLog (w x) :=
          le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
      _ ≤ _ := Finset.single_le_sum
          (f := fun v : InfinitePlace K => (v.mult : ℝ) * Real.posLog (v x))
          (fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ w)
  have h2 : 0 ≤ ∑ᶠ v : FinitePlace K, Real.posLog (v x) :=
    finsum_nonneg fun _ => Real.posLog_nonneg
  calc ‖σ x‖ ≤ max 1 ‖σ x‖ := le_max_right _ _
    _ = Real.exp (Real.posLog (w x)) := by
        rw [hw, Real.posLog_eq_log_max_one (norm_nonneg _), Real.exp_log (by positivity)]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

theorem aux_lem_11096 : numberFieldFinrankRingHomDef_34 := fun _ _ _ =>
  ⟨log_card_le_of_finset_lem_35, sum_prod_le_of_finset_lem_17, aux_le_lem_5498, log_le_lem_455,
    eq_of_ring_hom_lem_116, finrank_norm_le_of_ring_hom_lem_3⟩

end aux_sym_5167.AuxNs191.AuxNs380
