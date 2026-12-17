import Proofs.Galois.GaloisNumberFieldPlace7
import Proofs.General.AuxLemmas1315
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_5167 aux_sym_5167.AuxNs191.AuxNs380
open _root_.NumberField NumberField.mixedEmbedding

namespace AuxNs1305

variable {K : Type} [Field K] [NumberField K]

theorem aux_le_lem_7352 : 1 ≤ |(discr K : ℝ)| := by
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero K)

def numberFieldDef_191 (K : Type) [Field K] [NumberField K] : ℝ := (minkowskiBound K 1).toReal

def numberFieldDef_233 (K : Type) [Field K] [NumberField K] : ℝ :=
  (numberFieldDef_191 K + 1) / (convexBodyLTFactor K : ℝ)

theorem place_finrank_lem_5 : numberFieldDef_191 K =
    (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces K * √|(discr K : ℝ)| * 2 ^ Module.finrank ℚ K := by
  rw [numberFieldDef_191, minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_latticeBasis, mixedEmbedding.finrank]
  simp [ENNReal.toReal_mul, ENNReal.toReal_pow, Int.norm_eq_abs]

theorem finrank_le_lem_32 : numberFieldDef_191 K ≤ 2 ^ Module.finrank ℚ K * √|(discr K : ℝ)| := by
  rw [place_finrank_lem_5]
  have h1 : (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces K ≤ 1 := pow_le_one₀ (by norm_num) (by
      norm_num)
  calc (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces K * √|(discr K : ℝ)| * 2 ^ Module.finrank ℚ K
      ≤ 1 * √|(discr K : ℝ)| * 2 ^ Module.finrank ℚ K := by gcongr
    _ = 2 ^ Module.finrank ℚ K * √|(discr K : ℝ)| := by ring

theorem aux_le_lem_6079 : 0 ≤ numberFieldDef_191 K := ENNReal.toReal_nonneg

theorem aux_lt_lem_430 : 0 < (convexBodyLTFactor K : ℝ) := by
  have := convexBodyLTFactor_ne_zero K
  positivity

theorem aux_lt_lem_1289 : 0 < numberFieldDef_233 K := by
  unfold numberFieldDef_233
  have := aux_lt_lem_430 (K := K)
  have := aux_le_lem_6079 (K := K)
  positivity

theorem finrank_exp_le_lem_4 : numberFieldDef_233 K ≤
    Real.exp (((Module.finrank ℚ K : ℝ) + 1) * (1 + Real.log |(discr K : ℝ)|)) := by
  have hD1 := aux_le_lem_7352 (K := K)
  set D := |(discr K : ℝ)| with hD
  set e := Module.finrank ℚ K with he
  have hfac : (1 : ℝ) ≤ (convexBodyLTFactor K : ℝ) := by
    exact_mod_cast one_le_convexBodyLTFactor K
  have hm0 := aux_le_lem_6079 (K := K)
  have hL : 0 ≤ Real.log D := Real.log_nonneg hD1
  have hsq : √D ≤ D := by
    calc √D ≤ √(D ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = D := Real.sqrt_sq (by linarith)
  have hp : (1 : ℝ) ≤ 2 ^ e := one_le_pow₀ (by norm_num)
  have h1 : numberFieldDef_233 K ≤ numberFieldDef_191 K + 1 := div_le_self (by linarith) hfac
  have h2 : numberFieldDef_191 K + 1 ≤ 2 ^ (e + 1) * D := by
    have := finrank_le_lem_32 (K := K)
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 2 ^ e)]
  have h3 : (2 : ℝ) ^ (e + 1) ≤ Real.exp ((e : ℝ) + 1) := by
    have h_step_1831 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    calc (2 : ℝ) ^ (e + 1) ≤ Real.exp 1 ^ (e + 1) := pow_le_pow_left₀ (by norm_num) h_step_1831 _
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
  calc numberFieldDef_233 K ≤ 2 ^ (e + 1) * D := h1.trans h2
    _ ≤ Real.exp ((e : ℝ) + 1) * Real.exp (((e : ℝ) + 1) * Real.log D) :=
        mul_le_mul h3 h4 (by linarith) (Real.exp_pos _).le
    _ = Real.exp (((e : ℝ) + 1) * (1 + Real.log D)) := by
        rw [← Real.exp_add]
        ring_nf

theorem ennreal_eq_lem_18 (I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
    minkowskiBound K I = ENNReal.ofReal
      (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
        minkowskiBound K 1 := by
  unfold minkowskiBound
  rw [volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_fractionalIdealLatticeBasis]
  simp [mul_assoc]

theorem aux_lt_lem_892 (I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
    0 < (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) := by
  have h1 : FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 :=
    (map_ne_zero _).mpr I.ne_zero
  have h2 := FractionalIdeal.absNorm_nonneg (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
  have : (0 : ℚ) < FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) :=
    lt_of_le_of_ne h2 (Ne.symm h1)
  exact_mod_cast this

theorem place_ne_zero_lem_3 (I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ)
    (f : InfinitePlace K → NNReal)
    (h : (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
        (numberFieldDef_191 K + 1) ≤ (convexBodyLTFactor K : ℝ) * ∏ w, (f w : ℝ) ^ w.mult) :
    ∃ a ∈ (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K), a ≠ 0 ∧
      ∀ w : InfinitePlace K, w a < f w := by
  apply exists_ne_zero_mem_ideal_lt
  rw [ennreal_eq_lem_18, convexBodyLT_volume]
  have hfin : minkowskiBound K 1 = ENNReal.ofReal (numberFieldDef_191 K) :=
    (ENNReal.ofReal_toReal (minkowskiBound_lt_top K 1).ne).symm
  have hN := aux_lt_lem_892 I
  rw [hfin, ← ENNReal.ofReal_mul hN.le]
  rw [show (convexBodyLTFactor K : ENNReal) * ((∏ w, f w ^ w.mult : NNReal) : ENNReal) =
      ENNReal.ofReal ((convexBodyLTFactor K : ℝ) * ∏ w, (f w : ℝ) ^ w.mult) by
    rw [show (convexBodyLTFactor K : ℝ) * ∏ w, (f w : ℝ) ^ w.mult =
        ((convexBodyLTFactor K * ∏ w, f w ^ w.mult : NNReal) : ℝ) by push_cast; ring,
      ENNReal.ofReal_coe_nnreal]
    simp [ENNReal.coe_mul, convexBodyLTFactor]]
  have hlt : (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
      numberFieldDef_191 K <
      (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
        (numberFieldDef_191 K + 1) := by nlinarith
  rw [ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt' h (lt_of_le_of_lt (by
    have := aux_le_lem_6079 (K := K); positivity) hlt))]
  exact lt_of_lt_of_le hlt h

theorem place_finrank_ne_zero_lem_4 (I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ)
    (g : InfinitePlace K → ℝ) (hg : ∀ w, 0 < g w) :
    ∃ a ∈ (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K), a ≠ 0 ∧ ∀ w : InfinitePlace K,
      w a * g w < (numberFieldDef_233 K *
        (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
          ∏ w, g w ^ w.mult) ^ ((Module.finrank ℚ K : ℝ)⁻¹) := by
  set X := numberFieldDef_233 K *
    (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
      ∏ w, g w ^ w.mult with hX
  have hN := aux_lt_lem_892 I
  have hK := aux_lt_lem_1289 (K := K)
  have hG : 0 < ∏ w, g w ^ w.mult := Finset.prod_pos (fun w _ => pow_pos (hg w) _)
  have h_step_24650 : 0 < X := mul_pos (mul_pos hK hN) hG
  set ρ := X ^ ((Module.finrank ℚ K : ℝ)⁻¹) with h_step_44124
  have hρ : 0 < ρ := Real.rpow_pos_of_pos h_step_24650 _
  have hd : Module.finrank ℚ K ≠ 0 := Module.finrank_pos.ne'
  have h_step_25798 : ρ ^ Module.finrank ℚ K = X := Real.rpow_inv_natCast_pow h_step_24650.le hd
  have h_step_28198 : (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
      (numberFieldDef_191 K + 1) ≤
      (convexBodyLTFactor K : ℝ) * ∏ w, (((ρ / g w).toNNReal : NNReal) : ℝ) ^ w.mult := by
    have aux_sym_8200 : ∏ w, (((ρ / g w).toNNReal : NNReal) : ℝ) ^ w.mult =
        numberFieldDef_233 K *
          (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) := by
      simp_rw [Real.coe_toNNReal _ (div_pos hρ (hg _)).le, div_pow]
      rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, h_step_25798, hX]
      field_simp
    rw [aux_sym_8200]
    apply le_of_eq
    have := aux_lt_lem_430 (K := K)
    unfold numberFieldDef_233
    field_simp
  obtain ⟨a, ha, ha0, hw⟩ := place_ne_zero_lem_3 I (fun w => (ρ / g w).toNNReal) h_step_28198
  refine ⟨a, ha, ha0, fun w => ?_⟩
  have := hw w
  rw [Real.coe_toNNReal _ (div_pos hρ (hg w)).le] at this
  rwa [lt_div_iff₀ (hg w)] at this

theorem norm_ne_zero_lem_10 (I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
    ∃ a ∈ (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K), a ≠ 0 ∧
      |((Algebra.norm ℚ a : ℚ) : ℝ)| ≤ numberFieldDef_233 K *
        (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) := by
  obtain ⟨a, ha, ha0, hw⟩ := place_finrank_ne_zero_lem_4 I (fun _ => 1) (fun _ => one_pos)
  refine ⟨a, ha, ha0, ?_⟩
  simp only [one_pow, Finset.prod_const_one, mul_one] at hw
  have hN := aux_lt_lem_892 I
  have hK := aux_lt_lem_1289 (K := K)
  have hd : Module.finrank ℚ K ≠ 0 := Module.finrank_pos.ne'
  have h1 : ∏ w : InfinitePlace K, w a ^ w.mult ≤
      ∏ w : InfinitePlace K, ((numberFieldDef_233 K *
        (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ)) ^
          ((Module.finrank ℚ K : ℝ)⁻¹)) ^ w.mult :=
    Finset.prod_le_prod₀ (fun w _ => pow_nonneg (apply_nonneg w a) _)
      (fun w _ => pow_le_pow_left₀ (apply_nonneg w a) (hw w).le _)
  rw [InfinitePlace.prod_eq_abs_norm, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
    Real.rpow_inv_natCast_pow (mul_pos hK hN).le hd] at h1
  rw [← Rat.cast_abs]
  exact h1

theorem aux_iff_lem_991 {n : ℕ} (x : Fin n → K) (z : K) :
    z ∈ FractionalIdeal.spanFinset (𝓞 K) Finset.univ x ↔
      ∃ c : Fin n → 𝓞 K, ∑ i, c i • x i = z := by
  rw [← Submodule.mem_span_range_iff_exists_fun]
  show z ∈ Submodule.span (𝓞 K) (x '' ↑(Finset.univ : Finset (Fin n))) ↔ _
  rw [Finset.coe_univ, Set.image_univ]

theorem aux_mem_lem_1708 {n : ℕ} (x : Fin n → K) (i : Fin n) :
    x i ∈ FractionalIdeal.spanFinset (𝓞 K) Finset.univ x :=
  (aux_iff_lem_991 x _).2 ⟨Pi.single i 1, by simp [Pi.single_apply]⟩

theorem finset_ne_zero_lem_4 {n : ℕ} (x : Fin n → K) (hx : x ≠ 0) :
    FractionalIdeal.spanFinset (𝓞 K) Finset.univ x ≠ 0 := by
  rw [Ne, FractionalIdeal.spanFinset_eq_zero]
  intro h
  exact hx (funext fun i => h i (Finset.mem_univ i))

omit [NumberField K] in
theorem lt_of_place_lem_13 {n : ℕ} (w : InfinitePlace K) (x : Fin n → K) (hx : x ≠ 0) :
    0 < placeISupDef_2 w x := by
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (w.pos_iff.2 hj)
    (le_ciSup (f := fun i => w (x i)) (Set.finite_range _).bddAbove j)

omit [NumberField K] in
theorem eq_of_place_lem_82 {n : ℕ} (w : InfinitePlace K) (x : Fin n → K) (t : K) :
    placeISupDef_2 w (t • x) = w t * placeISupDef_2 w x := by
  unfold placeISupDef_2
  rw [Real.mul_iSup_of_nonneg (apply_nonneg _ _)]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]

theorem eq_of_place_lem_81 {n : ℕ} (v : FinitePlace K) (x : Fin n → K) (t : K) :
    placeISupDef v (t • x) = v t * placeISupDef v x := by
  unfold placeISupDef
  rw [Real.mul_iSup_of_nonneg (apply_nonneg _ _)]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]

theorem le_of_place_lem_122 {n : ℕ} (v : FinitePlace K) (x : Fin n → K) : 0 ≤ placeISupDef v x :=
  Real.iSup_nonneg (fun _ => apply_nonneg v _)

theorem le_of_place_lem_87 {n : ℕ} (v : FinitePlace K) (x : Fin n → K) (i : Fin n) : v (x i) ≤ placeISupDef v x :=
  le_ciSup (f := fun i => v (x i)) (Set.finite_range _).bddAbove i

theorem alg_hom_le_of_place_lem_2 (v : FinitePlace K) (c : 𝓞 K) : v (algebraMap (𝓞 K) K c) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one K v.maximalIdeal c

theorem sum_le_of_place_lem_7 {n : ℕ} (v : FinitePlace K) (x : Fin n → K) (c : Fin n → 𝓞 K) :
    v (∑ i, c i • x i) ≤ placeISupDef v x := by
  classical
  have key : ∀ s : Finset (Fin n), v (∑ i ∈ s, c i • x i) ≤ placeISupDef v x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [le_of_place_lem_122]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj]
      refine le_trans (FinitePlace.add_le v _ _) (max_le ?_ ih)
      rw [Algebra.smul_def, map_mul]
      calc v (algebraMap (𝓞 K) K (c j)) * v (x j) ≤ 1 * v (x j) :=
            mul_le_mul_of_nonneg_right (alg_hom_le_of_place_lem_2 v _) (apply_nonneg _ _)
        _ = v (x j) := one_mul _
        _ ≤ placeISupDef v x := le_of_place_lem_87 v x j
  exact key Finset.univ

theorem place_lem_10 {n : ℕ} (x : Fin n → K) (hx : x ≠ 0) :
    Function.HasFiniteMulSupport (fun v : FinitePlace K => placeISupDef v x) := by
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
  have hsub : Function.mulSupport (fun v : FinitePlace K => placeISupDef v x) ⊆
      ⋃ i : {i : Fin n // x i ≠ 0}, Function.mulSupport (fun v : FinitePlace K => v (x i.1)) := by
    intro v aux_sym_6589
    by_contra hnot
    simp only [Set.mem_iUnion, Function.mem_mulSupport, not_exists, not_not] at hnot
    apply aux_sym_6589
    have h1 : ∀ i, v (x i) ≤ 1 := by
      intro i
      by_cases hi : x i = 0
      · rw [hi, map_zero]; exact zero_le_one
      · exact (hnot ⟨i, hi⟩).le
    apply le_antisymm (Real.iSup_le h1 zero_le_one)
    rw [← hnot ⟨j, hj⟩]
    exact le_of_place_lem_87 v x j
  exact Set.Finite.subset (Set.finite_iUnion (fun i => FinitePlace.hasFiniteMulSupport i.2)) hsub

theorem place_norm_le_lem {n : ℕ} (x : Fin n → K) (c : Fin n → 𝓞 K)
    (hz : ∑ i, c i • x i ≠ 0) :
    1 ≤ |((Algebra.norm ℚ (∑ i, c i • x i) : ℚ) : ℝ)| * ∏ᶠ v : FinitePlace K, placeISupDef v x := by
  have hx : x ≠ 0 := by
    rintro rfl
    simp at hz
  have hpf := prod_abs_eq_one hz
  rw [InfinitePlace.prod_eq_abs_norm] at hpf
  rw [← hpf, Rat.cast_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact finprod_le_finprod₀ (FinitePlace.hasFiniteMulSupport hz) (fun v => apply_nonneg v _)
    (place_lem_10 x hx) (fun v => sum_le_of_place_lem_7 v x c)

theorem place_finrank_ne_zero_lem_5 {n : ℕ} (x : Fin n → K) (hx : x ≠ 0) :
    ∃ μ : K, μ ≠ 0 ∧ (∀ i, IsIntegral ℤ (μ * x i)) ∧ (∀ w : InfinitePlace K,
      w μ * placeISupDef_2 w x ≤ (numberFieldDef_233 K ^ 2 * auxDef_2074 x) ^ ((Module.finrank ℚ K : ℝ)⁻¹)) ∧
      0 < auxDef_2074 x := by
  set a := FractionalIdeal.spanFinset (𝓞 K) Finset.univ x with ha
  have ha0 : a ≠ 0 := finset_ne_zero_lem_4 x hx
  set aux_sym_1524 : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ := Units.mk0 a ha0 with hau
  set aux_sym_696 : ℝ := (FractionalIdeal.absNorm a : ℝ) with h_step_24850
  have h_step_55367 : 0 < aux_sym_696 := aux_lt_lem_892 aux_sym_1524
  set P : ℝ := ∏ᶠ v : FinitePlace K, placeISupDef v x with h_step_45036
  have hP : 0 ≤ P := finprod_nonneg (fun v => le_of_place_lem_122 v x)
  set m : InfinitePlace K → ℝ := fun w => placeISupDef_2 w x with h_step_20199
  have hm : ∀ w, 0 < m w := fun w => lt_of_place_lem_13 w x hx
  have hG : 0 < ∏ w, m w ^ w.mult := Finset.prod_pos (fun w _ => pow_pos (hm w) _)
  have hK := aux_lt_lem_1289 (K := K)
  have h1 : 1 ≤ numberFieldDef_233 K * aux_sym_696 * P := by
    obtain ⟨z, hz, h_step_18726, h_step_46842⟩ := norm_ne_zero_lem_10 aux_sym_1524
    obtain ⟨c, rfl⟩ := (aux_iff_lem_991 x z).1 hz
    exact (place_norm_le_lem x c h_step_18726).trans (mul_le_mul_of_nonneg_right h_step_46842 hP)
  have h_step_5230 : 0 < P := pos_of_mul_pos_right (lt_of_lt_of_le one_pos h1) (mul_pos hK h_step_55367).le
  have h_step_6652 : auxDef_2074 x = (∏ w, m w ^ w.mult) * P := rfl
  obtain ⟨t, ht, aux_sym_9449, h_step_50472⟩ := place_finrank_ne_zero_lem_4 aux_sym_1524⁻¹ m hm
  have h_step_7920 : (FractionalIdeal.absNorm
      ((aux_sym_1524⁻¹ : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) = aux_sym_696⁻¹ := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, Rat.cast_inv]
    rfl
  rw [h_step_7920] at h_step_50472
  set X := numberFieldDef_233 K * aux_sym_696⁻¹ * ∏ w, m w ^ w.mult with hX
  have h_step_24650 : 0 < X := mul_pos (mul_pos hK (inv_pos.2 h_step_55367)) hG
  have h_step_53387 : X ≤ numberFieldDef_233 K ^ 2 * auxDef_2074 x := by
    rw [h_step_6652]
    have hinv : aux_sym_696⁻¹ ≤ numberFieldDef_233 K * P := by
      rw [inv_eq_one_div, div_le_iff₀ h_step_55367]
      calc 1 ≤ numberFieldDef_233 K * aux_sym_696 * P := h1
        _ = numberFieldDef_233 K * P * aux_sym_696 := by ring
    calc X = numberFieldDef_233 K * (∏ w, m w ^ w.mult) * aux_sym_696⁻¹ := by rw [hX]; ring
      _ ≤ numberFieldDef_233 K * (∏ w, m w ^ w.mult) * (numberFieldDef_233            K * P) :=
          mul_le_mul_of_nonneg_left hinv (mul_pos hK hG).le
      _ = numberFieldDef_233 K ^ 2 * ((∏ w, m w ^ w.mult) * P) := by ring
  have hint : ∀ i, IsIntegral ℤ (t * x i) := by
    intro i
    have hmem : t * x i ∈ ((aux_sym_1524⁻¹ : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) *
          (aux_sym_1524 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) :=
      FractionalIdeal.mul_mem_mul ht (aux_mem_lem_1708 x i)
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one] at hmem
    obtain ⟨c, hc⟩ := (FractionalIdeal.mem_one_iff _).1 hmem
    rw [← hc]
    exact RingOfIntegers.isIntegral_coe c
  refine ⟨t, aux_sym_9449, hint, fun w => ?_, by rw [h_step_6652]; exact mul_pos hG h_step_5230⟩
  exact (h_step_50472 w).le.trans (Real.rpow_le_rpow h_step_24650.le h_step_53387 (by positivity))

end AuxNs1305

theorem aux_lem_13854 : numberFieldPlaceFinrankDef_83 aux_decl_523 := by
  intro n d K _ _ hd x hx
  subst hd
  obtain ⟨μ, hμ0, hint, hw, hR⟩ := AuxNs1305.place_finrank_ne_zero_lem_5 x hx
  set s : ℝ := 1 + Real.log |(discr K : ℝ)| with hs
  set κ := AuxNs1305.numberFieldDef_233 K with h_step_27772
  have h_step_18868 : 0 < κ := AuxNs1305.aux_lt_lem_1289
  have hD1 := AuxNs1305.aux_le_lem_7352 (K := K)
  have hs0 : 0 ≤ s := by
    have := Real.log_nonneg hD1
    rw [hs]
    linarith
  have h_step_19575 : κ ≤ Real.exp (((Module.finrank ℚ K : ℝ) + 1) * s) :=
    AuxNs1305.finrank_exp_le_lem_4
  have hC : ((aux_decl_523 (Module.finrank ℚ K) : ℕ) : ℝ) * s =
      ((Module.finrank ℚ K : ℝ) + 1) * s + ((Module.finrank ℚ K : ℝ) + 1) * s := by
    simp only [aux_decl_523]
    push_cast
    ring
  have h_step_38926 : κ ^ 2 ≤ Real.exp ((aux_decl_523 (Module.finrank ℚ K) : ℝ) * s) := by
    rw [hC, Real.exp_add, sq]
    exact mul_le_mul h_step_19575 h_step_19575 h_step_18868.le (Real.exp_pos _).le
  have aux_sym_4735 : 1 ≤ Real.exp ((aux_decl_523 (Module.finrank ℚ K) : ℝ) * s) :=
    Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hs0)
  have aux_sym_1538 : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.one_le_cast.mpr Module.finrank_pos
  refine ⟨μ, hμ0, hint, fun w => ?_, ?_⟩
  · rw [AuxNs1305.eq_of_place_lem_82, Real.exp_add]
    have h_step_8248 : auxDef_2074 x ^ ((Module.finrank ℚ K : ℝ)⁻¹) = Real.exp (aux_decl_372 x) := by
      rw [Real.rpow_def_of_pos hR]
      unfold aux_decl_372
      rw [div_eq_mul_inv]
    have h_step_27920 : (κ ^ 2) ^ ((Module.finrank ℚ K : ℝ)⁻¹) ≤
        Real.exp ((aux_decl_523 (Module.finrank ℚ K) : ℝ) * s) := by
      calc (κ ^ 2) ^ ((Module.finrank ℚ K : ℝ)⁻¹)
          ≤ (Real.exp ((aux_decl_523 (Module.finrank ℚ K) : ℝ) * s)) ^
              ((Module.finrank ℚ K : ℝ)⁻¹) :=
            Real.rpow_le_rpow (by positivity) h_step_38926 (by positivity)
        _ ≤ (Real.exp ((aux_decl_523 (Module.finrank ℚ K) : ℝ) * s)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le aux_sym_4735 (inv_le_one_of_one_le₀ aux_sym_1538)
        _ = Real.exp ((aux_decl_523 (Module.finrank ℚ K) : ℝ) * s) := Real.rpow_one _
    calc w μ * placeISupDef_2 w x ≤ (κ ^ 2 * auxDef_2074 x) ^ ((Module.finrank ℚ K : ℝ)⁻¹) := hw w
      _ = auxDef_2074 x ^ ((Module.finrank ℚ K : ℝ)⁻¹) * (κ ^ 2) ^ ((Module.finrank ℚ K : ℝ)⁻¹) := by
          rw [Real.mul_rpow (by positivity) hR.le, mul_comm]
      _ ≤ Real.exp (aux_decl_372 x) * Real.exp ((aux_decl_523 (Module.finrank ℚ K) : ℝ) * s) :=
          mul_le_mul (le_of_eq h_step_8248) h_step_27920 (by positivity) (Real.exp_pos _).le
  · have hfin : ∏ᶠ v : FinitePlace K, placeISupDef v (μ • x) =
        (∏ᶠ v : FinitePlace K, v μ) * ∏ᶠ v : FinitePlace K, placeISupDef v x := by
      simp_rw [AuxNs1305.eq_of_place_lem_81]
      exact finprod_mul_distrib (f := fun v : FinitePlace K => v μ)
        (g := fun v : FinitePlace K => placeISupDef v x) (FinitePlace.hasFiniteMulSupport hμ0)
        (AuxNs1305.place_lem_10 x hx)
    have hpf := prod_abs_eq_one hμ0
    have h_step_41509 : 0 < ∏ w : InfinitePlace K, placeISupDef_2 w x ^ w.mult :=
      Finset.prod_pos fun w _ => pow_pos (AuxNs1305.lt_of_place_lem_13 w x hx) _
    have hP0 : 0 ≤ ∏ᶠ v : FinitePlace K, placeISupDef v x :=
      finprod_nonneg fun v => AuxNs1305.le_of_place_lem_122 v x
    have aux_sym_2439 : 0 ≤ ∏ᶠ v : FinitePlace K, v μ := finprod_nonneg fun v => apply_nonneg v μ
    have h_step_47376 : auxDef_2074 x = (∏ w : InfinitePlace K, placeISupDef_2 w x ^ w.mult) *
        ∏ᶠ v : FinitePlace K, placeISupDef v x := rfl
    have h_step_41074 : (∏ w : InfinitePlace K, w μ ^ w.mult) * ∏ w : InfinitePlace K, placeISupDef_2 w x ^ w.mult ≤
        κ ^ 2 * auxDef_2074 x := by
      calc (∏ w : InfinitePlace K, w μ ^ w.mult) * ∏ w : InfinitePlace K, placeISupDef_2 w x ^ w.mult
          = ∏ w : InfinitePlace K, (w μ * placeISupDef_2 w x) ^ w.mult := by
            rw [← Finset.prod_mul_distrib]
            simp_rw [mul_pow]
        _ ≤ ∏ w : InfinitePlace K, ((κ ^ 2 * auxDef_2074 x) ^ ((Module.finrank ℚ K : ℝ)⁻¹)) ^ w.mult :=
            Finset.prod_le_prod₀
              (fun w _ => pow_nonneg (mul_nonneg (apply_nonneg _ _)
                (AuxNs1305.lt_of_place_lem_13 w x hx).le) _)
              (fun w _ => pow_le_pow_left₀ (mul_nonneg (apply_nonneg _ _)
                (AuxNs1305.lt_of_place_lem_13 w x hx).le) (hw w) _)
        _ = κ ^ 2 * auxDef_2074 x := by
            rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
              Real.rpow_inv_natCast_pow (mul_pos (pow_pos h_step_18868 2) hR).le Module.finrank_pos.ne']
    have h_step_41110 : ∏ w : InfinitePlace K, w μ ^ w.mult ≤ κ ^ 2 * ∏ᶠ v : FinitePlace K, placeISupDef v x := by
      refine le_of_mul_le_mul_right ?_ h_step_41509
      calc (∏ w : InfinitePlace K, w μ ^ w.mult) * ∏ w : InfinitePlace K, placeISupDef_2 w x ^ w.mult
          ≤ κ ^ 2 * auxDef_2074 x := h_step_41074
        _ = κ ^ 2 * (∏ᶠ v : FinitePlace K, placeISupDef v x) *
            ∏ w : InfinitePlace K, placeISupDef_2 w x ^ w.mult := by rw [h_step_47376]; ring
    have hE : Real.exp (-((aux_decl_523 (Module.finrank ℚ K) : ℝ) * s)) * κ ^ 2 ≤ 1 := by
      rw [Real.exp_neg]
      calc (Real.exp ((aux_decl_523 (Module.finrank ℚ K) : ℝ) * s))⁻¹ * κ ^ 2
          ≤ (Real.exp ((aux_decl_523 (Module.finrank ℚ K) : ℝ) * s))⁻¹ *
              Real.exp ((aux_decl_523 (Module.finrank ℚ K) : ℝ) * s) :=
            mul_le_mul_of_nonneg_left h_step_38926 (inv_nonneg.2 (Real.exp_pos _).le)
        _ = 1 := inv_mul_cancel₀ (Real.exp_pos _).ne'
    rw [hfin]
    calc Real.exp (-((aux_decl_523 (Module.finrank ℚ K) : ℝ) * s))
        = Real.exp (-((aux_decl_523 (Module.finrank ℚ K) : ℝ) * s)) *
            ((∏ w : InfinitePlace K, w μ ^ w.mult) * ∏ᶠ v : FinitePlace K, v μ) := by
          rw [hpf, mul_one]
      _ ≤ Real.exp (-((aux_decl_523 (Module.finrank ℚ K) : ℝ) * s)) *
            (κ ^ 2 * (∏ᶠ v : FinitePlace K, placeISupDef v x) * ∏ᶠ v : FinitePlace K, v μ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_step_41110 aux_sym_2439) (Real.exp_pos _).le
      _ = (Real.exp (-((aux_decl_523 (Module.finrank ℚ K) : ℝ) * s)) * κ ^ 2) *
            ((∏ᶠ v : FinitePlace K, placeISupDef v x) * ∏ᶠ v : FinitePlace K, v μ) := by ring
      _ ≤ 1 * ((∏ᶠ v : FinitePlace K, placeISupDef v x) * ∏ᶠ v : FinitePlace K, v μ) :=
          mul_le_mul_of_nonneg_right hE (mul_nonneg hP0 aux_sym_2439)
      _ = (∏ᶠ v : FinitePlace K, v μ) * ∏ᶠ v : FinitePlace K, placeISupDef v x := by ring

end aux_sym_4781.AuxNs4098
