import Proofs.WittSubspace.WittSubspaceNs696InfPlaceFin
import Proofs.CoreArithmetic.WittSubspaceNs696Kappa32
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open Arithmetic2 Arithmetic2.Roth.Subspace2
open _root_.NumberField NumberField.mixedEmbedding

namespace WittSubspaceNs202

variable {K : Type} [Field K] [NumberField K]

theorem discr_abs_le_lem_36 : 1 ≤ |(discr K : ℝ)| := by
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero K)

def wittSubspaceDef_882 (K : Type) [Field K] [NumberField K] : ℝ := (minkowskiBound K 1).toReal

def infPlaceDiscrFinrankDef (K : Type) [Field K] [NumberField K] : ℝ :=
  (wittSubspaceDef_882 K + 1) / (convexBodyLTFactor K : ℝ)

theorem inf_place_discr_finrank_eq_lem : wittSubspaceDef_882 K =
    (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces K * √|(discr K : ℝ)| * 2 ^ Module.finrank ℚ K := by
  rw [wittSubspaceDef_882, minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_latticeBasis, mixedEmbedding.finrank]
  simp [ENNReal.toReal_mul, ENNReal.toReal_pow, Int.norm_eq_abs]

theorem inf_place_discr_finrank_le_lem_4 : wittSubspaceDef_882 K ≤ 2 ^ Module.finrank ℚ K * √|(discr K : ℝ)| := by
  rw [inf_place_discr_finrank_eq_lem]
  have h1 : (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces K ≤ 1 := pow_le_one₀ (by norm_num) (by
      norm_num)
  calc (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces K * √|(discr K : ℝ)| * 2 ^ Module.finrank ℚ K
      ≤ 1 * √|(discr K : ℝ)| * 2 ^ Module.finrank ℚ K := by gcongr
    _ = 2 ^ Module.finrank ℚ K * √|(discr K : ℝ)| := by ring

theorem witt_subspace_le_lem_768 : 0 ≤ wittSubspaceDef_882 K := ENNReal.toReal_nonneg

theorem witt_subspace_lt_lem_66 : 0 < (convexBodyLTFactor K : ℝ) := by
  have := convexBodyLTFactor_ne_zero K
  positivity

theorem witt_subspace_lt_lem_186 : 0 < infPlaceDiscrFinrankDef K := by
  unfold infPlaceDiscrFinrankDef
  have := witt_subspace_lt_lem_66 (K := K)
  have := witt_subspace_le_lem_768 (K := K)
  positivity

theorem discr_finrank_log_le_lem_10 : infPlaceDiscrFinrankDef K ≤
    Real.exp (((Module.finrank ℚ K : ℝ) + 1) * (1 + Real.log |(discr K : ℝ)|)) := by
  have hD1 := discr_abs_le_lem_36 (K := K)
  set D := |(discr K : ℝ)| with hD
  set e := Module.finrank ℚ K with he
  have hfac : (1 : ℝ) ≤ (convexBodyLTFactor K : ℝ) := by
    exact_mod_cast one_le_convexBodyLTFactor K
  have hm0 := witt_subspace_le_lem_768 (K := K)
  have hL : 0 ≤ Real.log D := Real.log_nonneg hD1
  have hsq : √D ≤ D := by
    calc √D ≤ √(D ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = D := Real.sqrt_sq (by linarith)
  have hp : (1 : ℝ) ≤ 2 ^ e := one_le_pow₀ (by norm_num)
  have h1 : infPlaceDiscrFinrankDef K ≤ wittSubspaceDef_882 K + 1 := div_le_self (by linarith) hfac
  have h2 : wittSubspaceDef_882 K + 1 ≤ 2 ^ (e + 1) * D := by
    have := inf_place_discr_finrank_le_lem_4 (K := K)
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 2 ^ e)]
  have h3 : (2 : ℝ) ^ (e + 1) ≤ Real.exp ((e : ℝ) + 1) := by
    have h_step_hyp_2120 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    calc (2 : ℝ) ^ (e + 1) ≤ Real.exp 1 ^ (e + 1) := pow_le_pow_left₀ (by norm_num) h_step_hyp_2120 _
      _ = Real.exp ((e : ℝ) + 1) := by
          rw [← Real.exp_nat_mul]
          push_cast
          ring_nf
  have h4 : D ≤ Real.exp (((e : ℝ) + 1) * Real.log D) := by
    calc D = Real.exp (Real.log D) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (((e : ℝ) + 1) * Real.log D) := by
          apply Real.exp_le_exp.mpr
          have : (0 : ℝ) ≤ e := Nat.cast_nonneg e
          nlinarith
  calc infPlaceDiscrFinrankDef K ≤ 2 ^ (e + 1) * D := h1.trans h2
    _ ≤ Real.exp ((e : ℝ) + 1) * Real.exp (((e : ℝ) + 1) * Real.log D) :=
        mul_le_mul h3 h4 (by linarith) (Real.exp_pos _).le
    _ = Real.exp (((e : ℝ) + 1) * (1 + Real.log D)) := by
        rw [← Real.exp_add]
        ring_nf

theorem ideal_norm_ideal_eq_lem_24 (I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
    minkowskiBound K I = ENNReal.ofReal
      (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
        minkowskiBound K 1 := by
  unfold minkowskiBound
  rw [volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_fractionalIdealLatticeBasis]
  simp [mul_assoc]

theorem ideal_norm_ideal_lt_lem_4 (I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
    0 < (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) := by
  have h1 : FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 :=
    (map_ne_zero _).mpr I.ne_zero
  have h2 := FractionalIdeal.absNorm_nonneg (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
  have : (0 : ℚ) < FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) :=
    lt_of_le_of_ne h2 (Ne.symm h1)
  exact_mod_cast this

theorem inf_place_lt_of_ideal_norm_lem (I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ)
    (f : InfinitePlace K → NNReal)
    (h : (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
        (wittSubspaceDef_882 K + 1) ≤ (convexBodyLTFactor K : ℝ) * ∏ w, (f w : ℝ) ^ w.mult) :
    ∃ a ∈ (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K), a ≠ 0 ∧
      ∀ w : InfinitePlace K, w a < f w := by
  apply exists_ne_zero_mem_ideal_lt
  rw [ideal_norm_ideal_eq_lem_24, convexBodyLT_volume]
  have hfin : minkowskiBound K 1 = ENNReal.ofReal (wittSubspaceDef_882 K) :=
    (ENNReal.ofReal_toReal (minkowskiBound_lt_top K 1).ne).symm
  have hN := ideal_norm_ideal_lt_lem_4 I
  rw [hfin, ← ENNReal.ofReal_mul hN.le]
  rw [show (convexBodyLTFactor K : ENNReal) * ((∏ w, f w ^ w.mult : NNReal) : ENNReal) =
      ENNReal.ofReal ((convexBodyLTFactor K : ℝ) * ∏ w, (f w : ℝ) ^ w.mult) by
    rw [show (convexBodyLTFactor K : ℝ) * ∏ w, (f w : ℝ) ^ w.mult =
        ((convexBodyLTFactor K * ∏ w, f w ^ w.mult : NNReal) : ℝ) by push_cast; ring,
      ENNReal.ofReal_coe_nnreal]
    simp [ENNReal.coe_mul, convexBodyLTFactor]]
  have hlt : (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
      wittSubspaceDef_882 K <
      (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
        (wittSubspaceDef_882 K + 1) := by nlinarith
  rw [ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt' h (lt_of_le_of_lt (by
    have := witt_subspace_le_lem_768 (K := K); positivity) hlt))]
  exact lt_of_lt_of_le hlt h

theorem inf_place_ideal_norm_ideal_lt_lem (I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ)
    (g : InfinitePlace K → ℝ) (hg : ∀ w, 0 < g w) :
    ∃ a ∈ (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K), a ≠ 0 ∧ ∀ w : InfinitePlace K,
      w a * g w < (infPlaceDiscrFinrankDef K *
        (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
          ∏ w, g w ^ w.mult) ^ ((Module.finrank ℚ K : ℝ)⁻¹) := by
  set X := infPlaceDiscrFinrankDef K *
    (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
      ∏ w, g w ^ w.mult with hX
  have hN := ideal_norm_ideal_lt_lem_4 I
  have hK := witt_subspace_lt_lem_186 (K := K)
  have hG : 0 < ∏ w, g w ^ w.mult := Finset.prod_pos (fun w _ => pow_pos (hg w) _)
  have h_norm_lt_hyp_42 : 0 < X := mul_pos (mul_pos hK hN) hG
  set ρ := X ^ ((Module.finrank ℚ K : ℝ)⁻¹) with h_step_hyp_49854
  have hρ : 0 < ρ := Real.rpow_pos_of_pos h_norm_lt_hyp_42 _
  have hd : Module.finrank ℚ K ≠ 0 := Module.finrank_pos.ne'
  have h_step_hyp_29196 : ρ ^ Module.finrank ℚ K = X := Real.rpow_inv_natCast_pow h_norm_lt_hyp_42.le hd
  have h_diff_on_diff_eventually_hyp : (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
      (wittSubspaceDef_882 K + 1) ≤
      (convexBodyLTFactor K : ℝ) * ∏ w, (((ρ / g w).toNNReal : NNReal) : ℝ) ^ w.mult := by
    have mvpoly_poly_tot_deg_le_lem_206 : ∏ w, (((ρ / g w).toNNReal : NNReal) : ℝ) ^ w.mult =
        infPlaceDiscrFinrankDef K *
          (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) := by
      simp_rw [Real.coe_toNNReal _ (div_pos hρ (hg _)).le, div_pow]
      rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, h_step_hyp_29196, hX]
      field_simp
    rw [mvpoly_poly_tot_deg_le_lem_206]
    apply le_of_eq
    have := witt_subspace_lt_lem_66 (K := K)
    unfold infPlaceDiscrFinrankDef
    field_simp
  obtain ⟨a, ha, ha0, hw⟩ := inf_place_lt_of_ideal_norm_lem I (fun w => (ρ / g w).toNNReal) h_diff_on_diff_eventually_hyp
  refine ⟨a, ha, ha0, fun w => ?_⟩
  have := hw w
  rw [Real.coe_toNNReal _ (div_pos hρ (hg w)).le] at this
  rwa [lt_div_iff₀ (hg w)] at this

theorem ideal_norm_ideal_abs_exists_lem_2 (I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
    ∃ a ∈ (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K), a ≠ 0 ∧
      |((Algebra.norm ℚ a : ℚ) : ℝ)| ≤ infPlaceDiscrFinrankDef K *
        (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) := by
  obtain ⟨a, ha, ha0, hw⟩ := inf_place_ideal_norm_ideal_lt_lem I (fun _ => 1) (fun _ => one_pos)
  refine ⟨a, ha, ha0, ?_⟩
  simp only [one_pow, Finset.prod_const_one, mul_one] at hw
  have hN := ideal_norm_ideal_lt_lem_4 I
  have hK := witt_subspace_lt_lem_186 (K := K)
  have hd : Module.finrank ℚ K ≠ 0 := Module.finrank_pos.ne'
  have h1 : ∏ w : InfinitePlace K, w a ^ w.mult ≤
      ∏ w : InfinitePlace K, ((infPlaceDiscrFinrankDef K *
        (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ)) ^
          ((Module.finrank ℚ K : ℝ)⁻¹)) ^ w.mult :=
    Finset.prod_le_prod₀ (fun w _ => pow_nonneg (apply_nonneg w a) _)
      (fun w _ => pow_le_pow_left₀ (apply_nonneg w a) (hw w).le _)
  rw [InfinitePlace.prod_eq_abs_norm, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
    Real.rpow_inv_natCast_pow (mul_pos hK hN).le hd] at h1
  rw [← Rat.cast_abs]
  exact h1

theorem submodule_iff_of_lin_indep_lem_2 {n : ℕ} (x : Fin n → K) (z : K) :
    z ∈ FractionalIdeal.spanFinset (𝓞 K) Finset.univ x ↔
      ∃ c : Fin n → 𝓞 K, ∑ i, c i • x i = z := by
  rw [← Submodule.mem_span_range_iff_exists_fun]
  show z ∈ Submodule.span (𝓞 K) (x '' ↑(Finset.univ : Finset (Fin n))) ↔ _
  rw [Finset.coe_univ, Set.image_univ]

theorem artin_galois_mem_of_prime_lem_42 {n : ℕ} (x : Fin n → K) (i : Fin n) :
    x i ∈ FractionalIdeal.spanFinset (𝓞 K) Finset.univ x :=
  (submodule_iff_of_lin_indep_lem_2 x _).2 ⟨Pi.single i 1, by simp [Pi.single_apply]⟩

theorem ideal_ne_zero_lem {n : ℕ} (x : Fin n → K) (hx : x ≠ 0) :
    FractionalIdeal.spanFinset (𝓞 K) Finset.univ x ≠ 0 := by
  rw [Ne, FractionalIdeal.spanFinset_eq_zero]
  intro h
  exact hx (funext fun i => h i (Finset.mem_univ i))

omit [NumberField K] in
theorem witt_subspace_lt_of_inf_place_lem_6 {n : ℕ} (w : InfinitePlace K) (x : Fin n → K) (hx : x ≠ 0) :
    0 < infiniteNorm w x := by
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (w.pos_iff.2 hj)
    (le_ciSup (f := fun i => w (x i)) (Set.finite_range _).bddAbove j)

omit [NumberField K] in
theorem witt_subspace_eq_of_inf_place_lem_42 {n : ℕ} (w : InfinitePlace K) (x : Fin n → K) (t : K) :
    infiniteNorm w (t • x) = w t * infiniteNorm w x := by
  unfold infiniteNorm
  rw [Real.mul_iSup_of_nonneg (apply_nonneg _ _)]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]

theorem witt_subspace_eq_of_fin_place_lem_74 {n : ℕ} (v : FinitePlace K) (x : Fin n → K) (t : K) :
    finiteNorm v (t • x) = v t * finiteNorm v x := by
  unfold finiteNorm
  rw [Real.mul_iSup_of_nonneg (apply_nonneg _ _)]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]

theorem inf_place_le_of_fin_place_lem_6 {n : ℕ} (v : FinitePlace K) (x : Fin n → K) : 0 ≤ finiteNorm v x :=
  Real.iSup_nonneg (fun _ => apply_nonneg v _)

theorem fin_place_ne_zero_lem_8 {n : ℕ} (v : FinitePlace K) (x : Fin n → K) (i : Fin n) : v (x i) ≤ finiteNorm v x :=
  le_ciSup (f := fun i => v (x i)) (Set.finite_range _).bddAbove i

theorem fin_place_ideal_sum_le_lem (v : FinitePlace K) (c : 𝓞 K) : v (algebraMap (𝓞 K) K c) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one K v.maximalIdeal c

theorem sum_le_of_fin_place_lem_26 {n : ℕ} (v : FinitePlace K) (x : Fin n → K) (c : Fin n → 𝓞 K) :
    v (∑ i, c i • x i) ≤ finiteNorm v x := by
  classical
  have key : ∀ s : Finset (Fin n), v (∑ i ∈ s, c i • x i) ≤ finiteNorm v x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [inf_place_le_of_fin_place_lem_6]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj]
      refine le_trans (FinitePlace.add_le v _ _) (max_le ?_ ih)
      rw [Algebra.smul_def, map_mul]
      calc v (algebraMap (𝓞 K) K (c j)) * v (x j) ≤ 1 * v (x j) :=
            mul_le_mul_of_nonneg_right (fin_place_ideal_sum_le_lem v _) (apply_nonneg _ _)
        _ = v (x j) := one_mul _
        _ ≤ finiteNorm v x := fin_place_ne_zero_lem_8 v x j
  exact key Finset.univ

theorem fin_place_eq_lem_32 {n : ℕ} (x : Fin n → K) (hx : x ≠ 0) :
    Function.HasFiniteMulSupport (fun v : FinitePlace K => finiteNorm v x) := by
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
  have hsub : Function.mulSupport (fun v : FinitePlace K => finiteNorm v x) ⊆
      ⋃ i : {i : Fin n // x i ≠ 0}, Function.mulSupport (fun v : FinitePlace K => v (x i.1)) := by
    intro v core_arithmetic_eq_lem_15176
    by_contra hnot
    simp only [Set.mem_iUnion, Function.mem_mulSupport, not_exists, not_not] at hnot
    apply core_arithmetic_eq_lem_15176
    have h1 : ∀ i, v (x i) ≤ 1 := by
      intro i
      by_cases hi : x i = 0
      · rw [hi, map_zero]; exact zero_le_one
      · exact (hnot ⟨i, hi⟩).le
    apply le_antisymm (Real.iSup_le h1 zero_le_one)
    rw [← hnot ⟨j, hj⟩]
    exact fin_place_ne_zero_lem_8 v x j
  exact Set.Finite.subset (Set.finite_iUnion (fun i => FinitePlace.hasFiniteMulSupport i.2)) hsub

theorem fin_place_finite_of_abs_sum_lem {n : ℕ} (x : Fin n → K) (c : Fin n → 𝓞 K)
    (hz : ∑ i, c i • x i ≠ 0) :
    1 ≤ |((Algebra.norm ℚ (∑ i, c i • x i) : ℚ) : ℝ)| * ∏ᶠ v : FinitePlace K, finiteNorm v x := by
  have hx : x ≠ 0 := by
    rintro rfl
    simp at hz
  have hpf := prod_abs_eq_one hz
  rw [InfinitePlace.prod_eq_abs_norm] at hpf
  rw [← hpf, Rat.cast_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact finprod_le_finprod₀ (FinitePlace.hasFiniteMulSupport hz) (fun v => apply_nonneg v _)
    (fin_place_eq_lem_32 x hx) (fun v => sum_le_of_fin_place_lem_26 v x c)

theorem inf_place_finrank_ne_zero_lem {n : ℕ} (x : Fin n → K) (hx : x ≠ 0) :
    ∃ μ : K, μ ≠ 0 ∧ (∀ i, IsIntegral ℤ (μ * x i)) ∧ (∀ w : InfinitePlace K,
      w μ * infiniteNorm w x ≤ (infPlaceDiscrFinrankDef K ^ 2 * relativeLogHeight x) ^ ((Module.finrank ℚ K : ℝ)⁻¹)) ∧
      0 < relativeLogHeight x := by
  set a := FractionalIdeal.spanFinset (𝓞 K) Finset.univ x with ha
  have ha0 : a ≠ 0 := ideal_ne_zero_lem x hx
  set artinGaloisDef_260 : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ := Units.mk0 a ha0 with hau
  set cont_eq_lem_28 : ℝ := (FractionalIdeal.absNorm a : ℝ) with h_step_hyp_28108
  have h_step_hyp_62530 : 0 < cont_eq_lem_28 := ideal_norm_ideal_lt_lem_4 artinGaloisDef_260
  set P : ℝ := ∏ᶠ v : FinitePlace K, finiteNorm v x with h_step_hyp_50862
  have hP : 0 ≤ P := finprod_nonneg (fun v => inf_place_le_of_fin_place_lem_6 v x)
  set m : InfinitePlace K → ℝ := fun w => infiniteNorm w x with h_step_hyp_22828
  have hm : ∀ w, 0 < m w := fun w => witt_subspace_lt_of_inf_place_lem_6 w x hx
  have hG : 0 < ∏ w, m w ^ w.mult := Finset.prod_pos (fun w _ => pow_pos (hm w) _)
  have hK := witt_subspace_lt_lem_186 (K := K)
  have h1 : 1 ≤ infPlaceDiscrFinrankDef K * cont_eq_lem_28 * P := by
    obtain ⟨z, hz, h_step_hyp_21172, h_le_hyp_13008⟩ := ideal_norm_ideal_abs_exists_lem_2 artinGaloisDef_260
    obtain ⟨c, rfl⟩ := (submodule_iff_of_lin_indep_lem_2 x z).1 hz
    exact (fin_place_finite_of_abs_sum_lem x c h_step_hyp_21172).trans (mul_le_mul_of_nonneg_right h_le_hyp_13008 hP)
  have h_lt_hyp_200 : 0 < P := pos_of_mul_pos_right (lt_of_lt_of_le one_pos h1) (mul_pos hK h_step_hyp_62530).le
  have h_step_hyp_7586 : relativeLogHeight x = (∏ w, m w ^ w.mult) * P := rfl
  obtain ⟨t, ht, matrix_linear_exists_lem_1318, h_step_hyp_57022⟩ := inf_place_ideal_norm_ideal_lt_lem artinGaloisDef_260⁻¹ m hm
  have h_step_hyp_8998 : (FractionalIdeal.absNorm
      ((artinGaloisDef_260⁻¹ : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) = cont_eq_lem_28⁻¹ := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, Rat.cast_inv]
    rfl
  rw [h_step_hyp_8998] at h_step_hyp_57022
  set X := infPlaceDiscrFinrankDef K * cont_eq_lem_28⁻¹ * ∏ w, m w ^ w.mult with hX
  have h_norm_lt_hyp_42 : 0 < X := mul_pos (mul_pos hK (inv_pos.2 h_step_hyp_62530)) hG
  have h_log_le_hyp_1170 : X ≤ infPlaceDiscrFinrankDef K ^ 2 * relativeLogHeight x := by
    rw [h_step_hyp_7586]
    have hinv : cont_eq_lem_28⁻¹ ≤ infPlaceDiscrFinrankDef K * P := by
      rw [inv_eq_one_div, div_le_iff₀ h_step_hyp_62530]
      calc 1 ≤ infPlaceDiscrFinrankDef K * cont_eq_lem_28 * P := h1
        _ = infPlaceDiscrFinrankDef K * P * cont_eq_lem_28 := by ring
    calc X = infPlaceDiscrFinrankDef K * (∏ w, m w ^ w.mult) * cont_eq_lem_28⁻¹ := by rw [hX]; ring
      _ ≤ infPlaceDiscrFinrankDef K * (∏ w, m w ^ w.mult) * (infPlaceDiscrFinrankDef            K * P) :=
          mul_le_mul_of_nonneg_left hinv (mul_pos hK hG).le
      _ = infPlaceDiscrFinrankDef K ^ 2 * ((∏ w, m w ^ w.mult) * P) := by ring
  have hint : ∀ i, IsIntegral ℤ (t * x i) := by
    intro i
    have hmem : t * x i ∈ ((artinGaloisDef_260⁻¹ : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) *
          (artinGaloisDef_260 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) :=
      FractionalIdeal.mul_mem_mul ht (artin_galois_mem_of_prime_lem_42 x i)
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one] at hmem
    obtain ⟨c, hc⟩ := (FractionalIdeal.mem_one_iff _).1 hmem
    rw [← hc]
    exact RingOfIntegers.isIntegral_coe c
  refine ⟨t, matrix_linear_exists_lem_1318, hint, fun w => ?_, by rw [h_step_hyp_7586]; exact mul_pos hG h_lt_hyp_200⟩
  exact (h_step_hyp_57022 w).le.trans (Real.rpow_le_rpow h_norm_lt_hyp_42.le h_log_le_hyp_1170 (by positivity))

end WittSubspaceNs202

theorem witt_subspace_eq_lem_1466 : IsInfPlaceFinPlaceDiscrExistsPred4 kappa36 := by
  intro n d K _ _ hd x hx
  subst hd
  obtain ⟨μ, hμ0, hint, hw, hR⟩ := WittSubspaceNs202.inf_place_finrank_ne_zero_lem x hx
  set s : ℝ := 1 + Real.log |(discr K : ℝ)| with hs
  set κ := WittSubspaceNs202.infPlaceDiscrFinrankDef K with h_step_hyp_31482
  have h_le_hyp_5262 : 0 < κ := WittSubspaceNs202.witt_subspace_lt_lem_186
  have hD1 := WittSubspaceNs202.discr_abs_le_lem_36 (K := K)
  have hs0 : 0 ≤ s := by
    have := Real.log_nonneg hD1
    rw [hs]
    linarith
  have h_step_hyp_22132 : κ ≤ Real.exp (((Module.finrank ℚ K : ℝ) + 1) * s) :=
    WittSubspaceNs202.discr_finrank_log_le_lem_10
  have hC : ((kappa36 (Module.finrank ℚ K) : ℕ) : ℝ) * s =
      ((Module.finrank ℚ K : ℝ) + 1) * s + ((Module.finrank ℚ K : ℝ) + 1) * s := by
    simp only [kappa36]
    push_cast
    ring
  have h_step_hyp_44066 : κ ^ 2 ≤ Real.exp ((kappa36 (Module.finrank ℚ K) : ℝ) * s) := by
    rw [hC, Real.exp_add, sq]
    exact mul_le_mul h_step_hyp_22132 h_step_hyp_22132 h_le_hyp_5262.le (Real.exp_pos _).le
  have val_fld_2826 : 1 ≤ Real.exp ((kappa36 (Module.finrank ℚ K) : ℝ) * s) :=
    Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hs0)
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.one_le_cast.mpr Module.finrank_pos
  refine ⟨μ, hμ0, hint, fun w => ?_, ?_⟩
  · rw [WittSubspaceNs202.witt_subspace_eq_of_inf_place_lem_42, Real.exp_add]
    have h_step_hyp_9392 : relativeLogHeight x ^ ((Module.finrank ℚ K : ℝ)⁻¹) = Real.exp (affineHeight x) := by
      rw [Real.rpow_def_of_pos hR]
      unfold affineHeight
      rw [div_eq_mul_inv]
    have h_finrank_le_hyp_86 : (κ ^ 2) ^ ((Module.finrank ℚ K : ℝ)⁻¹) ≤
        Real.exp ((kappa36 (Module.finrank ℚ K) : ℝ) * s) := by
      calc (κ ^ 2) ^ ((Module.finrank ℚ K : ℝ)⁻¹)
          ≤ (Real.exp ((kappa36 (Module.finrank ℚ K) : ℝ) * s)) ^
              ((Module.finrank ℚ K : ℝ)⁻¹) :=
            Real.rpow_le_rpow (by positivity) h_step_hyp_44066 (by positivity)
        _ ≤ (Real.exp ((kappa36 (Module.finrank ℚ K) : ℝ) * s)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le val_fld_2826 (inv_le_one_of_one_le₀ core_arithmetic_eq_lem_3242)
        _ = Real.exp ((kappa36 (Module.finrank ℚ K) : ℝ) * s) := Real.rpow_one _
    calc w μ * infiniteNorm w x ≤ (κ ^ 2 * relativeLogHeight x) ^ ((Module.finrank ℚ K : ℝ)⁻¹) := hw w
      _ = relativeLogHeight x ^ ((Module.finrank ℚ K : ℝ)⁻¹) * (κ ^ 2) ^ ((Module.finrank ℚ K : ℝ)⁻¹) := by
          rw [Real.mul_rpow (by positivity) hR.le, mul_comm]
      _ ≤ Real.exp (affineHeight x) * Real.exp ((kappa36 (Module.finrank ℚ K) : ℝ) * s) :=
          mul_le_mul (le_of_eq h_step_hyp_9392) h_finrank_le_hyp_86 (by positivity) (Real.exp_pos _).le
  · have hfin : ∏ᶠ v : FinitePlace K, finiteNorm v (μ • x) =
        (∏ᶠ v : FinitePlace K, v μ) * ∏ᶠ v : FinitePlace K, finiteNorm v x := by
      simp_rw [WittSubspaceNs202.witt_subspace_eq_of_fin_place_lem_74]
      exact finprod_mul_distrib (f := fun v : FinitePlace K => v μ)
        (g := fun v : FinitePlace K => finiteNorm v x) (FinitePlace.hasFiniteMulSupport hμ0)
        (WittSubspaceNs202.fin_place_eq_lem_32 x hx)
    have hpf := prod_abs_eq_one hμ0
    have h_ne_zero_hyp_1506 : 0 < ∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult :=
      Finset.prod_pos fun w _ => pow_pos (WittSubspaceNs202.witt_subspace_lt_of_inf_place_lem_6 w x hx) _
    have hP0 : 0 ≤ ∏ᶠ v : FinitePlace K, finiteNorm v x :=
      finprod_nonneg fun v => WittSubspaceNs202.inf_place_le_of_fin_place_lem_6 v x
    have polynomial_rings_eq_lem_1442 : 0 ≤ ∏ᶠ v : FinitePlace K, v μ := finprod_nonneg fun v => apply_nonneg v μ
    have h_step_hyp_53516 : relativeLogHeight x = (∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult) *
        ∏ᶠ v : FinitePlace K, finiteNorm v x := rfl
    have h_dvd_hyp_186 : (∏ w : InfinitePlace K, w μ ^ w.mult) * ∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult ≤
        κ ^ 2 * relativeLogHeight x := by
      calc (∏ w : InfinitePlace K, w μ ^ w.mult) * ∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult
          = ∏ w : InfinitePlace K, (w μ * infiniteNorm w x) ^ w.mult := by
            rw [← Finset.prod_mul_distrib]
            simp_rw [mul_pow]
        _ ≤ ∏ w : InfinitePlace K, ((κ ^ 2 * relativeLogHeight x) ^ ((Module.finrank ℚ K : ℝ)⁻¹)) ^ w.mult :=
            Finset.prod_le_prod₀
              (fun w _ => pow_nonneg (mul_nonneg (apply_nonneg _ _)
                (WittSubspaceNs202.witt_subspace_lt_of_inf_place_lem_6 w x hx).le) _)
              (fun w _ => pow_le_pow_left₀ (mul_nonneg (apply_nonneg _ _)
                (WittSubspaceNs202.witt_subspace_lt_of_inf_place_lem_6 w x hx).le) (hw w) _)
        _ = κ ^ 2 * relativeLogHeight x := by
            rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
              Real.rpow_inv_natCast_pow (mul_pos (pow_pos h_le_hyp_5262 2) hR).le Module.finrank_pos.ne']
    have h_abs_le_hyp_192 : ∏ w : InfinitePlace K, w μ ^ w.mult ≤ κ ^ 2 * ∏ᶠ v : FinitePlace K, finiteNorm v x := by
      refine le_of_mul_le_mul_right ?_ h_ne_zero_hyp_1506
      calc (∏ w : InfinitePlace K, w μ ^ w.mult) * ∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult
          ≤ κ ^ 2 * relativeLogHeight x := h_dvd_hyp_186
        _ = κ ^ 2 * (∏ᶠ v : FinitePlace K, finiteNorm v x) *
            ∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult := by rw [h_step_hyp_53516]; ring
    have hE : Real.exp (-((kappa36 (Module.finrank ℚ K) : ℝ) * s)) * κ ^ 2 ≤ 1 := by
      rw [Real.exp_neg]
      calc (Real.exp ((kappa36 (Module.finrank ℚ K) : ℝ) * s))⁻¹ * κ ^ 2
          ≤ (Real.exp ((kappa36 (Module.finrank ℚ K) : ℝ) * s))⁻¹ *
              Real.exp ((kappa36 (Module.finrank ℚ K) : ℝ) * s) :=
            mul_le_mul_of_nonneg_left h_step_hyp_44066 (inv_nonneg.2 (Real.exp_pos _).le)
        _ = 1 := inv_mul_cancel₀ (Real.exp_pos _).ne'
    rw [hfin]
    calc Real.exp (-((kappa36 (Module.finrank ℚ K) : ℝ) * s))
        = Real.exp (-((kappa36 (Module.finrank ℚ K) : ℝ) * s)) *
            ((∏ w : InfinitePlace K, w μ ^ w.mult) * ∏ᶠ v : FinitePlace K, v μ) := by
          rw [hpf, mul_one]
      _ ≤ Real.exp (-((kappa36 (Module.finrank ℚ K) : ℝ) * s)) *
            (κ ^ 2 * (∏ᶠ v : FinitePlace K, finiteNorm v x) * ∏ᶠ v : FinitePlace K, v μ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_abs_le_hyp_192 polynomial_rings_eq_lem_1442) (Real.exp_pos _).le
      _ = (Real.exp (-((kappa36 (Module.finrank ℚ K) : ℝ) * s)) * κ ^ 2) *
            ((∏ᶠ v : FinitePlace K, finiteNorm v x) * ∏ᶠ v : FinitePlace K, v μ) := by ring
      _ ≤ 1 * ((∏ᶠ v : FinitePlace K, finiteNorm v x) * ∏ᶠ v : FinitePlace K, v μ) :=
          mul_le_mul_of_nonneg_right hE (mul_nonneg hP0 polynomial_rings_eq_lem_1442)
      _ = (∏ᶠ v : FinitePlace K, v μ) * ∏ᶠ v : FinitePlace K, finiteNorm v x := by ring

end ExplicitBounds.WittSubspaceNs696
