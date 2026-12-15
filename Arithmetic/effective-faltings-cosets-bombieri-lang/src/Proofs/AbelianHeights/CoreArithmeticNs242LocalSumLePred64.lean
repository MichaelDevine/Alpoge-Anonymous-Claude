module
public import Proofs.CoreArithmetic.CoreArithmeticNs242FinPlaceLog
public import Proofs.AbelianHeights.CorollariesLocalLePrimeSpectrum
import Proofs.ArtinGalois.CorollariesHelpersIdealNormIdeal

@[expose] public section

namespace CoreArithmeticNs242

open NumberField IsDedekindDomain Module AbcStatement Corollaries Polynomial

def IsSumLePred64 (c : ℕ → ℕ) (d k : ℕ) : ℕ :=
  (∑ j ∈ Finset.range (d * k ^ 2 + 1), c j) * (30 * (d * k ^ 2) ^ 6) + 1

theorem abelian_heights_le_lem_90 {c c' : ℕ → ℕ} (h : ∀ d, c d ≤ c' d) (d k : ℕ) :
    IsSumLePred64 c d k ≤ IsSumLePred64 c' d k :=
  Nat.add_le_add_right (Nat.mul_le_mul_right _ (Finset.sum_le_sum fun j _ => h j)) 1

private theorem sum_mem_lem_1504 (c : ℕ → ℕ) (n : ℕ) :
    ∑ j ∈ Finset.range n, c j = Nat.rec (motive := fun _ => ℕ) 0 (fun y s => s + c y) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]

theorem computable_prop_lem_114 {c : ℕ → ℕ} (hc : Computable c) :
    Computable₂ (IsSumLePred64 c) := by
  have hmul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
  have matrix_linear_le_lem_250 : Computable₂ ((· + ·) : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
  have hB : Computable fun p : ℕ × ℕ => p.1 * p.2 ^ 2 :=
    (hmul.comp Computable.fst (hmul.comp Computable.snd Computable.snd)).of_eq fun p => by ring
  have hS : Computable fun p : ℕ × ℕ =>
      Nat.rec (motive := fun _ => ℕ) 0 (fun y s => s + c y) (p.1 * p.2 ^ 2 + 1) :=
    Computable.nat_rec (matrix_linear_le_lem_250.comp hB (Computable.const 1)) (Computable.const 0)
      (matrix_linear_le_lem_250.comp (Computable.snd.comp Computable.snd)
        (hc.comp (Computable.fst.comp Computable.snd))).to₂
  have val_fld_2436 : Computable fun p : ℕ × ℕ => p.1 * p.2 ^ 2 * (p.1 * p.2 ^ 2) :=
    hmul.comp hB hB
  have h_eq_hyp_5020 : Computable fun p : ℕ × ℕ => 30 * (p.1 * p.2 ^ 2) ^ 6 :=
    (hmul.comp (Computable.const 30) (hmul.comp (hmul.comp val_fld_2436 val_fld_2436) val_fld_2436)).of_eq fun p => by ring
  refine (matrix_linear_le_lem_250.comp (hmul.comp hS h_eq_hyp_5020) (Computable.const 1)).of_eq fun p => ?_
  simp only [IsSumLePred64, sum_mem_lem_1504]
section Local

variable {L : Type} [Field L] [NumberField L] (v : HeightOneSpectrum (𝓞 L))

private theorem val_le_of_prime_spectrum_lem_26 {z : L} (hz : IsIntegral ℤ z) :
    v.valuation L z ≤ 1 :=
  v.valuation_le_one (K := L) (⟨z, hz⟩ : 𝓞 L)

private theorem val_le_lem_128 (n : ℕ) : v.valuation L (n : L) ≤ 1 := by
  simpa using v.valuation_le_one (K := L) (n : 𝓞 L)

private theorem mvpoly_poly_val_le_lem_4 {p : L[X]} (hp : ∀ i, v.valuation L (p.coeff i) ≤ 1)
    {z : L} (hz : v.valuation L z ≤ 1) : v.valuation L (p.eval z) ≤ 1 := by
  rw [eval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul, map_pow]
  exact mul_le_one' (hp i) (pow_le_one' hz _)

private theorem val_eq_of_deriv_coeff_lem {p : L[X]}
    (hp : ∀ i, v.valuation L (p.coeff i) ≤ 1) {e x : L} (he : v.valuation L e ≤ 1)
    (hpe : p.eval e = 0) (hd : v.valuation L (p.derivative.eval e) = 1)
    (hxe : v.valuation L (x - e) < 1) : v.valuation L (p.eval x) = v.valuation L (x - e) := by
  set q := taylor e p
  set t := x - e
  have hq : ∀ i, v.valuation L (q.coeff i) ≤ 1 := fun i => by
    rw [taylor_coeff]
    refine mvpoly_poly_val_le_lem_4 v (fun n => ?_) he
    rw [hasseDeriv_coeff, map_mul]
    exact mul_le_one' (val_le_lem_128 v _) (hp _)
  have h0 : q.coeff 0 = 0 := by rw [taylor_coeff_zero, hpe]
  have h1 : (divX q).coeff 0 = p.derivative.eval e := by rw [coeff_divX, taylor_coeff_one]
  have hx : p.eval x = q.eval t := by rw [taylor_eval, sub_add_cancel]
  have e1 : q.eval t = t * (divX q).eval t := by
    conv_lhs => rw [← X_mul_divX_add q]
    simp [h0]
  have e2 : (divX q).eval t = t * (divX (divX q)).eval t + p.derivative.eval e := by
    conv_lhs => rw [← X_mul_divX_add (divX q)]
    simp [h1]
  have hr : v.valuation L ((divX (divX q)).eval t) ≤ 1 :=
    mvpoly_poly_val_le_lem_4 v (fun i => by simpa [coeff_divX] using hq (i + 1 + 1)) hxe.le
  have hlt : v.valuation L (t * (divX (divX q)).eval t) < v.valuation L (p.derivative.eval e) := by
    rw [hd, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hr) hxe
  rw [hx, e1, e2, map_mul, Valuation.map_add_eq_of_lt_right _ hlt, hd, mul_one]


private theorem abelian_heights_prop_of_prime_spectrum_deriv_lem {T : Finset (HeightOneSpectrum (𝓞 L))} {p : L[X]}
    (hp : ∀ i, IsIntegral ℤ (p.coeff i)) {e x y : L} (he : IsIntegral ℤ e) (hpe : p.eval e = 0)
    (hd : ∀ v ∉ T, v.valuation L (p.derivative.eval e) = 1) (hx : WittSubspaceNs1100 T x) {m : ℕ}
    (hy : y ≠ 0) (hxy : y ^ m = p.eval x) : AbelianHeightsNs528 T m (x - e) := by
  intro v core_arithmetic_eq_lem_15176
  have hxe : x - e ≠ 0 := by
    rintro h
    rw [sub_eq_zero.mp h, hpe] at hxy
    exact hy (pow_eq_zero_iff'.mp hxy).1
  have hle : v.valuation L (x - e) ≤ 1 :=
    Valuation.map_sub_le _ (hx v core_arithmetic_eq_lem_15176) (val_le_of_prime_spectrum_lem_26 v he)
  rcases hle.lt_or_eq with hlt | heq
  · refine ⟨y, hy, ?_⟩
    have key := val_eq_of_deriv_coeff_lem v
      (fun i => val_le_of_prime_spectrum_lem_26 v (hp i)) (val_le_of_prime_spectrum_lem_26 v he)
      hpe (hd v core_arithmetic_eq_lem_15176) hlt
    rw [← hxy] at key
    rw [map_div₀, key, div_self]
    exact (Valuation.ne_zero_iff _).mpr hxe
  · exact ⟨1, one_ne_zero, by simpa using heq⟩

end Local

section Heights

private theorem log_sum_le_lem_126 {L : Type} [Field L] [NumberField L] {ι : Type} (s : Finset ι)
    (g : ι → L) : ht (∑ i ∈ s, g i) ≤ ∑ i ∈ s, (ht (g i) + Real.log 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [log_le_lem_156 (g a) (∑ i ∈ s, g i)]

private theorem log_le_lem_392 {L : Type} [Field L] [NumberField L] (n : ℕ) :
    ht (n : L) ≤ n := by
  have h := log_abs_le_lem_132 (F := L) (n : ℤ)
  push_cast at h
  rw [h]
  have : (0 : ℝ) < max (n : ℝ) 1 := lt_max_of_lt_right one_pos
  calc Real.log (max |(n : ℝ)| 1) = Real.log (max (n : ℝ) 1) := by rw [Nat.abs_cast]
    _ ≤ max (n : ℝ) 1 - 1 := Real.log_le_sub_one_of_pos this
    _ ≤ n := by
      have := (n.cast_nonneg : (0 : ℝ) ≤ n)
      rw [sub_le_iff_le_add]
      exact max_le (by linarith) (by linarith)

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private theorem coeff_le_lem_114 (f : F[X]) : 0 ≤ coeffNatDegSumDef_6 f :=
  Finset.sum_nonneg fun _ _ => log_height_le_lem_88 _

private theorem log_coeff_le_of_mvpoly_poly_lem (f : F[X]) (i : ℕ) : ht (f.coeff i) ≤ coeffNatDegSumDef_6 f := by
  rcases le_or_gt i f.natDegree with h | h
  · exact Finset.single_le_sum (f := fun j => ht (f.coeff j)) (fun j _ => log_height_le_lem_88 _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
  · rw [coeff_eq_zero_of_natDegree_lt h, mvpoly_poly_sum_ne_zero_lem_2]
    exact coeff_le_lem_114 f

private theorem deriv_le_of_nat_deg_lem_2 {f : F[X]} (hf : f.Monic) {k : ℕ} (hk : f.natDegree = k)
    (schemes_curves_mem_lem_272 : 1 ≤ k) {ρ : L} (hρ : aeval ρ f = 0) :
    ht (aeval ρ (derivative f)) ≤ 3 * k ^ 2 * (1 + coeffNatDegSumDef_6 f) := by
  set H := coeffNatDegSumDef_6 f
  have hH := coeff_le_lem_114 f
  have h_step_hyp_11380 : ht ρ ≤ H + 1 := by
    linarith [log_le_lem_1480 hf hρ, Real.log_two_lt_d9]
  have hlt : (derivative f).natDegree < k := hk ▸ natDegree_derivative_lt (by omega)
  rw [aeval_eq_sum_range' hlt]
  refine (log_sum_le_lem_126 _ _).trans ?_
  have h_abs_hyp_36 : ∀ i ∈ Finset.range k,
      ht ((derivative f).coeff i • ρ ^ i) + Real.log 2 ≤ H + k + k * (H + 1) + 1 := by
    intro i hi
    have hi' : (i : ℝ) ≤ k := by exact_mod_cast (Finset.mem_range.mp hi).le
    rw [Algebra.smul_def, coeff_derivative]
    have h1 := log_height_le_lem_132 (algebraMap F L (f.coeff (i + 1) * (i + 1))) (ρ ^ i)
    rw [witt_subspace_eq_lem_1570, finrank_ne_zero_lem_20] at h1
    have h2 := log_height_le_lem_132 (f.coeff (i + 1)) ((i : F) + 1)
    have h3 : ht ((i : F) + 1) ≤ k := by
      have := log_le_lem_392 (L := F) (i + 1)
      push_cast at this
      have : ((i + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Finset.mem_range.mp hi
      push_cast at this
      linarith
    have h4 := log_coeff_le_of_mvpoly_poly_lem f (i + 1)
    have h5 : (i : ℝ) * ht ρ ≤ k * (H + 1) :=
      mul_le_mul hi' h_step_hyp_11380 (log_height_le_lem_88 ρ) (by positivity)
    linarith [Real.log_two_lt_d9]
  refine (Finset.sum_le_sum h_abs_hyp_36).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast schemes_curves_mem_lem_272
  have h_le_hyp_916 : (k : ℝ) ≤ k ^ 2 := by nlinarith
  have h_le_hyp_1824 : (k : ℝ) * H ≤ k ^ 2 * H := mul_le_mul_of_nonneg_right h_le_hyp_916 hH
  nlinarith

end Heights

section WittSubspaceWeightNs6

variable {F : Type} [Field F] [NumberField F]

private theorem discr_abs_le_lem_22 (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have := Int.one_le_abs (discr_ne_zero K)
  exact_mod_cast this

omit [NumberField F] in
private theorem abelian_heights_prop_of_coeff_nat_deg_lem {L : Type} [Field L] [NumberField L] [Algebra F L]
    {f : F[X]} (h_step_hyp_18768 : f.Monic) (IsPolyCoeffNatDegLePred6 : f.natDegree ≠ 0) (hint : ∀ i, IsIntegral ℤ (f.coeff i))
    {ρ : L} (hρ : aeval ρ f = 0) : IsIntegral ℤ ρ :=
  IsIntegral.of_aeval_monic_of_isIntegral_coeff (p := f.map (algebraMap F L)) (h_step_hyp_18768.map _)
    (by rwa [natDegree_map]) (by rw [eval_map_algebraMap, hρ]; exact isIntegral_zero)
    (fun i => by rw [coeff_map]; exact (hint i).algebraMap)

private theorem combinatorics_graph_le_lem_1816 {lL h_step_hyp_62784 h H₁ : ℝ} {n abelianHeightsDef_568 B : ℕ} (hn : n ≤ B) (hd : abelianHeightsDef_568 ≤ B)
    (hB : 1 ≤ B) (h_eq_hyp_1922 : 0 ≤ h_step_hyp_62784) (infPlaceFinPlaceDiscrDef : 0 ≤ h) (hh : h ≤ H₁) (hH₁ : 1 ≤ H₁)
    (core_arithmetic_exists_lem_630 : lL ≤ n * h_step_hyp_62784 + 2 * abelianHeightsDef_568 * (n : ℝ) ^ 2 * ((abelianHeightsDef_568 * n + 1) * h + 1)) :
    lL ≤ B * h_step_hyp_62784 + 6 * (B : ℝ) ^ 5 * H₁ := by
  have hn' : (n : ℝ) ≤ B := by exact_mod_cast hn
  have hd' : (abelianHeightsDef_568 : ℝ) ≤ B := by exact_mod_cast hd
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have h1 : (n : ℝ) * h_step_hyp_62784 ≤ B * h_step_hyp_62784 := mul_le_mul_of_nonneg_right hn' h_eq_hyp_1922
  have h2 : 2 * abelianHeightsDef_568 * (n : ℝ) ^ 2 * ((abelianHeightsDef_568 * n + 1) * h + 1) ≤
      2 * B * (B : ℝ) ^ 2 * ((B * B + 1) * H₁ + 1) := by
    gcongr
  have h3 : (B * B + 1 : ℝ) * H₁ + 1 ≤ 3 * (B : ℝ) ^ 2 * H₁ := by
    have h_nat_deg_eq_hyp_30 : (1 : ℝ) ≤ (B : ℝ) ^ 2 := one_le_pow₀ hB'
    have := le_mul_of_one_le_left (by linarith : (0 : ℝ) ≤ H₁) h_nat_deg_eq_hyp_30
    nlinarith
  have h4 : 2 * B * (B : ℝ) ^ 2 * ((B * B + 1) * H₁ + 1) ≤ 2 * B * (B : ℝ) ^ 2 * (3 * B ^ 2 * H₁) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  nlinarith

private theorem finrank_abs_exists_of_prime_spectrum_coeff_lem (h_step_hyp_53560 : DiscrFinrankLogStruct48) {c : ℕ → ℝ}
    (hc : ∀ D, PrimeSpectrumDiscrFinrankStruct14 D (c D)) {k : ℕ} (hk : 2 ≤ k) {f : F[X]} (h_step_hyp_18768 : f.Monic)
    (IsPolyCoeffNatDegLePred6 : f.natDegree = k) (hsq : Squarefree f) (hint : ∀ i, IsIntegral ℤ (f.coeff i))
    (S : Finset (HeightOneSpectrum (𝓞 F))) {m : ℕ} (hm : 3 ≤ m) {x y : F}
    (hx : WittSubspaceNs1100 S x) (hy : y ≠ 0) (hxy : y ^ m = f.eval x) :
    ∃ D ≤ finrank ℚ F * k ^ 2, ht x ≤ |c D| * (30 * ((finrank ℚ F * k ^ 2 : ℕ) : ℝ) ^ 6 *
      (1 + coeffNatDegSumDef_6 f + Real.log |(discr F : ℝ)| + primeSpectrumIdealNormIdealDef_10 S)) := by
  classical
  set d := finrank ℚ F with hd
  set H := coeffNatDegSumDef_6 f with h_step_hyp_47006
  set discrLogAbsDef_6 := Real.log |(discr F : ℝ)| with h_le_hyp_15032
  set B := d * k ^ 2 with h_step_hyp_21066
  have hH : 0 ≤ H := coeff_le_lem_114 f
  have h_le_hyp_11648 : 0 ≤ discrLogAbsDef_6 := discr_abs_le_lem_22 F
  have core_arithmetic_eq_lem_3242 : 1 ≤ d := Module.finrank_pos
  have h_le_hyp_916 : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
  have hB1 : 1 ≤ B := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hsep : f.Separable := PerfectField.separable_iff_squarefree.mpr hsq
  have core_arithmetic_exists_lem_758 : f.natDegree ≠ 0 := by omega
  obtain ⟨L₁, _, _, _, e₁, he₁, h_mem_hyp_636, hn₁⟩ := FinrankNatDegNatDegStruct (f := f) (by omega)
  have h_step_hyp_46450 : IsRoot (f.map (algebraMap F L₁)) e₁ := by
    simpa [IsRoot] using he₁
  set g := f.map (algebraMap F L₁) /ₘ (X - C e₁) with hg
  have hfg : (X - C e₁) * g = f.map (algebraMap F L₁) := mul_divByMonic_eq_iff_isRoot.mpr h_step_hyp_46450
  have h_nat_deg_le_hyp_24 : g.natDegree = k - 1 := by
    rw [hg, natDegree_divByMonic _ (monic_X_sub_C e₁), natDegree_map, IsPolyCoeffNatDegLePred6, natDegree_X_sub_C]
  have IsSumExistsPred28 : g.eval e₁ ≠ 0 := by
    have h := hsep.aeval_derivative_ne_zero he₁
    rw [← eval_map_algebraMap, ← derivative_map, ← hfg] at h
    simpa [derivative_mul] using h
  obtain ⟨L, _, _, _, e₂, he₂, h_step_hyp_52454, hn₂⟩ := FinrankNatDegNatDegStruct (f := g) (by omega)
  let _ : Algebra F L := ((algebraMap L₁ L).comp (algebraMap F L₁)).toAlgebra
  have : IsScalarTower F L₁ L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  set E₁ := algebraMap L₁ L e₁ with h_step_hyp_26742
  have h_step_hyp_23638 : aeval E₁ f = 0 := by rw [aeval_algebraMap_apply, he₁, map_zero]
  have h_step_hyp_29610 : aeval e₂ f = 0 := by
    rw [← aeval_map_algebraMap L₁, ← hfg, map_mul, he₂, mul_zero]
  have coeff_ne_zero_of_val_lem : E₁ ≠ e₂ := by
    intro h
    apply IsSumExistsPred28
    have h' : aeval E₁ g = 0 := h ▸ he₂
    rw [aeval_algebraMap_apply, coe_aeval_eq_eval] at h'
    exact (map_eq_zero _).mp h'
  have h_step_hyp_35086 : IsIntegral ℤ E₁ := abelian_heights_prop_of_coeff_nat_deg_lem h_step_hyp_18768 core_arithmetic_exists_lem_758 hint h_step_hyp_23638
  have h_step_hyp_8936 : IsIntegral ℤ e₂ := abelian_heights_prop_of_coeff_nat_deg_lem h_step_hyp_18768 core_arithmetic_exists_lem_758 hint h_step_hyp_29610
  have h_finrank_hyp_8 : finrank ℚ L₁ = d * finrank F L₁ := (Module.finrank_mul_finrank ℚ F L₁).symm
  have h_finrank_le_hyp_120 : finrank ℚ L = finrank ℚ L₁ * finrank L₁ L :=
    (Module.finrank_mul_finrank ℚ L₁ L).symm
  have h_finrank_le_hyp_162 : finrank F L₁ ≤ k := IsPolyCoeffNatDegLePred6 ▸ hn₁
  have h_finrank_le_hyp_72 : finrank L₁ L ≤ k := by omega
  have h_finrank_le_hyp_166 : finrank ℚ L₁ ≤ B := by
    rw [h_finrank_hyp_8, h_step_hyp_21066]; exact Nat.mul_le_mul_left d (h_finrank_le_hyp_162.trans h_le_hyp_916)
  have h_step_hyp_40508 : finrank ℚ L ≤ B := by
    rw [h_finrank_le_hyp_120, h_finrank_hyp_8, h_step_hyp_21066, pow_two, ← mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left d h_finrank_le_hyp_162) h_finrank_le_hyp_72
  have hH₁ : 1 ≤ H + 1 := by linarith
  have h_le_hyp_13266 : ht e₁ ≤ H + 1 := by
    linarith [log_le_lem_1480 h_step_hyp_18768 he₁, Real.log_two_lt_d9]
  have h_le_hyp_15362 : ht E₁ ≤ H + 1 := by
    linarith [log_le_lem_1480 h_step_hyp_18768 h_step_hyp_23638, Real.log_two_lt_d9]
  have h_le_hyp_15436 : ht e₂ ≤ H + 1 := by
    linarith [log_le_lem_1480 h_step_hyp_18768 h_step_hyp_29610, Real.log_two_lt_d9]
  have h_log_abs_hyp_8 : Real.log |(discr L₁ : ℝ)| ≤ B * discrLogAbsDef_6 + 6 * (B : ℝ) ^ 5 * (H + 1) :=
    combinatorics_graph_le_lem_1816 (h_finrank_le_hyp_162.trans (h_le_hyp_916.trans (Nat.le_mul_of_pos_left _ core_arithmetic_eq_lem_3242)))
      (Nat.le_mul_of_pos_right d (by positivity)) hB1 h_le_hyp_11648 (log_height_le_lem_88 _) h_le_hyp_13266 hH₁
      (h_step_hyp_53560 F L₁ e₁ h_mem_hyp_636)
  have hDL : Real.log |(discr L : ℝ)| ≤
      B * Real.log |(discr L₁ : ℝ)| + 6 * (B : ℝ) ^ 5 * (H + 1) :=
    combinatorics_graph_le_lem_1816 (h_finrank_le_hyp_72.trans (h_le_hyp_916.trans (Nat.le_mul_of_pos_left _ core_arithmetic_eq_lem_3242))) h_finrank_le_hyp_166 hB1
      (discr_abs_le_lem_22 L₁) (log_height_le_lem_88 _) h_le_hyp_15436 hH₁ (h_step_hyp_53560 L₁ L e₂ h_step_hyp_52454)
  set d₁ := aeval E₁ (derivative f)
  set d₂ := aeval e₂ (derivative f)
  have hd₁ : d₁ ≠ 0 := hsep.aeval_derivative_ne_zero h_step_hyp_23638
  have hd₂ : d₂ ≠ 0 := hsep.aeval_derivative_ne_zero h_step_hyp_29610
  set T := primeSpectrumPrimeSpectrumDef_6 L S ∪ (primeSpectrumFinPlaceValDef d₁ ∪ primeSpectrumFinPlaceValDef d₂) with hT
  have h_eq_hyp_5880 : primeSpectrumIdealNormIdealDef_10 T ≤ primeSpectrumIdealNormIdealDef_10 S + 2 * ht d₁ + 2 * ht d₂ := by
    have := (witt_subspace_le_of_prime_spectrum_lem (primeSpectrumPrimeSpectrumDef_6 L S) (primeSpectrumFinPlaceValDef d₁ ∪ primeSpectrumFinPlaceValDef d₂)).trans
      (add_le_add (abelian_heights_le_of_prime_spectrum_lem_12 S) ((witt_subspace_le_of_prime_spectrum_lem _ _).trans
        (add_le_add (abs_le_lem_1994 d₁) (abs_le_lem_1994 d₂))))
    linarith
  have h_eq_hyp_9314 := deriv_le_of_nat_deg_lem_2 h_step_hyp_18768 IsPolyCoeffNatDegLePred6 (by omega) h_step_hyp_23638
  have h_eq_hyp_3852 := deriv_le_of_nat_deg_lem_2 h_step_hyp_18768 IsPolyCoeffNatDegLePred6 (by omega) h_step_hyp_29610
  set p := f.map (algebraMap F L)
  have h_step_hyp_29282 : ∀ i, IsIntegral ℤ (p.coeff i) := fun i => by
    rw [coeff_map]; exact (hint i).algebraMap
  have hxL : WittSubspaceNs1100 T (algebraMap F L x) := fun v core_arithmetic_eq_lem_15176 =>
    WittSubspaceNs1100.abelian_heights_prop_of_prime_spectrum_lem hx v fun h => core_arithmetic_eq_lem_15176 (Finset.mem_union_left _ h)
  have hyL : algebraMap F L y ≠ 0 := (_root_.map_ne_zero _).mpr hy
  have h_step_hyp_7676 : algebraMap F L y ^ m = p.eval (algebraMap F L x) := by
    rw [← map_pow, hxy, eval_map_algebraMap, aeval_algebraMap_apply, coe_aeval_eq_eval]
  have hunit : ∀ {z : L} (hz : z ≠ 0), ∀ v ∉ primeSpectrumFinPlaceValDef z, v.valuation L z = 1 :=
    fun hz v core_arithmetic_eq_lem_15176 => not_not.mp fun h => core_arithmetic_eq_lem_15176 ((val_iff_of_prime_spectrum_lem_14 hz).mpr h)
  have h_step_hyp_49032 : AbelianHeightsNs528 T m (algebraMap F L x - E₁) :=
    abelian_heights_prop_of_prime_spectrum_deriv_lem h_step_hyp_29282 h_step_hyp_35086 (by rw [eval_map_algebraMap, h_step_hyp_23638])
      (fun v core_arithmetic_eq_lem_15176 => by
        rw [derivative_map, eval_map_algebraMap]
        exact hunit hd₁ v fun h => core_arithmetic_eq_lem_15176 (Finset.mem_union_right _ (Finset.mem_union_left _ h)))
      hxL hyL h_step_hyp_7676
  have h_step_hyp_47492 : AbelianHeightsNs528 T m (algebraMap F L x - e₂) :=
    abelian_heights_prop_of_prime_spectrum_deriv_lem h_step_hyp_29282 h_step_hyp_8936 (by rw [eval_map_algebraMap, h_step_hyp_29610])
      (fun v core_arithmetic_eq_lem_15176 => by
        rw [derivative_map, eval_map_algebraMap]
        exact hunit hd₂ v fun h => core_arithmetic_eq_lem_15176 (Finset.mem_union_right _ (Finset.mem_union_right _ h)))
      hxL hyL h_step_hyp_7676
  have h_step_hyp_18298 : ∀ {e : L}, aeval e f = 0 → algebraMap F L x ≠ e := by
    intro e he h
    rw [h, eval_map_algebraMap, he] at h_step_hyp_7676
    exact hyL (pow_eq_zero_iff'.mp h_step_hyp_7676).1
  have htwo := hc (finrank ℚ L) L rfl T m E₁ e₂ (algebraMap F L x) hm h_step_hyp_35086 h_step_hyp_8936 coeff_ne_zero_of_val_lem hxL
    (h_step_hyp_18298 h_step_hyp_23638) (h_step_hyp_18298 h_step_hyp_29610) h_step_hyp_49032 h_step_hyp_47492
  rw [witt_subspace_eq_lem_1570] at htwo
  refine ⟨finrank ℚ L, h_step_hyp_40508, ?_⟩
  set Q := 1 + ht E₁ + ht e₂ + Real.log |(discr L : ℝ)| + primeSpectrumIdealNormIdealDef_10 T
  have h_ne_zero_hyp_604 : 0 ≤ Q := by
    have := prime_spectrum_log_le_lem_4 T
    have := discr_abs_le_lem_22 L
    have := log_height_le_lem_88 E₁
    have := log_height_le_lem_88 e₂
    positivity
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have core_arithmetic_eq_lem_1694 : ((k : ℝ)) ^ 2 ≤ B := by
    have : k ^ 2 ≤ B := Nat.le_mul_of_pos_left _ core_arithmetic_eq_lem_3242
    exact_mod_cast this
  have val_fld_2436 : (B : ℝ) ≤ B ^ 6 := le_self_pow₀ hB' (by norm_num)
  have h_le_hyp_9532 : (B : ℝ) ^ 2 ≤ B ^ 6 := pow_le_pow_right₀ hB' (by norm_num)
  have val_fld_2448 : (B : ℝ) ^ 5 ≤ B ^ 6 := pow_le_pow_right₀ hB' (by norm_num)
  have hN := prime_spectrum_log_le_lem_4 S
  have hQ : Q ≤ 30 * (B : ℝ) ^ 6 * (1 + H + discrLogAbsDef_6 + primeSpectrumIdealNormIdealDef_10 S) := by
    have h1 : (B : ℝ) * Real.log |(discr L₁ : ℝ)| ≤ B * (B * discrLogAbsDef_6 + 6 * (B : ℝ) ^ 5 * (H + 1)) :=
      mul_le_mul_of_nonneg_left h_log_abs_hyp_8 (by positivity)
    have h2 : (B : ℝ) ^ 2 * discrLogAbsDef_6 ≤ B ^ 6 * discrLogAbsDef_6 := mul_le_mul_of_nonneg_right h_le_hyp_9532 h_le_hyp_11648
    have h3 : (B : ℝ) ^ 5 * (H + 1) ≤ B ^ 6 * (H + 1) := mul_le_mul_of_nonneg_right val_fld_2448 (by linarith)
    have h4 : (k : ℝ) ^ 2 * (1 + H) ≤ B ^ 6 * (1 + H) :=
      mul_le_mul_of_nonneg_right (core_arithmetic_eq_lem_1694.trans val_fld_2436) (by linarith)
    have h5 : primeSpectrumIdealNormIdealDef_10 S ≤ B ^ 6 * primeSpectrumIdealNormIdealDef_10 S := le_mul_of_one_le_left hN (hB'.trans val_fld_2436)
    have core_arithmetic_eq_lem_23628 : (1 : ℝ) ≤ B ^ 6 := hB'.trans val_fld_2436
    nlinarith
  calc ht x ≤ c (finrank ℚ L) * Q := htwo
    _ ≤ |c (finrank ℚ L)| * Q := mul_le_mul_of_nonneg_right (le_abs_self _) h_ne_zero_hyp_604
    _ ≤ _ := by
      rw [show ((d * k ^ 2 : ℕ) : ℝ) = B from rfl]
      exact mul_le_mul_of_nonneg_left hQ (abs_nonneg _)

end WittSubspaceWeightNs6

theorem abelian_heights_prop_lem_734 {c : ℕ → ℕ} (hc : IsCoreArithmeticEqPred1934 c) :
    IsAbsLePred122 (IsSumLePred64 c) := by
  intro d k hk F _ _ hF f h_step_hyp_18768 IsPolyCoeffNatDegLePred6 hsq hint S m x y hm hx _ hxy
  subst hF
  have hc' : ∀ D, PrimeSpectrumDiscrFinrankStruct14 D ((c D : ℕ) : ℝ) := hc
  set B := finrank ℚ F * k ^ 2 with h_step_hyp_21066
  set sc := ∑ j ∈ Finset.range (B + 1), ((c j : ℕ) : ℝ) with mvpoly_poly_supp_mem_lem_114
  have hconst : ((IsSumLePred64 c (finrank ℚ F) k : ℕ) : ℝ) =
      sc * (30 * ((B : ℕ) : ℝ) ^ 6) + 1 := by
    simp only [IsSumLePred64, mvpoly_poly_supp_mem_lem_114, h_step_hyp_21066]
    push_cast
    ring
  rw [hconst]
  set R := 1 + coeffNatDegSumDef_6 f + Real.log |(discr F : ℝ)| + primeSpectrumIdealNormIdealDef_10 S
  have hR : 1 ≤ R := by
    have := coeff_le_lem_114 f
    have := discr_abs_le_lem_22 F
    have := prime_spectrum_log_le_lem_4 S
    linarith
  have hC : 0 ≤ sc * (30 * ((B : ℕ) : ℝ) ^ 6) :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
  rcases eq_or_ne y 0 with rfl | hy
  · have witt_subspace_prop_of_mvpoly_poly_lem_138 : aeval x f = 0 := by
      have prop_fld_212 : 3 ≤ m := hm
      rw [coe_aeval_eq_eval, ← hxy, zero_pow (by omega)]
    have h := log_le_lem_1480 (L := F) h_step_hyp_18768 witt_subspace_prop_of_mvpoly_poly_lem_138
    have : ht x ≤ R := by linarith [Real.log_two_lt_d9, discr_abs_le_lem_22 F, prime_spectrum_log_le_lem_4 S]
    nlinarith
  · obtain ⟨D, hD, hb⟩ := finrank_abs_exists_of_prime_spectrum_coeff_lem artin_galois_eq_lem_9402 (c := fun j => ((c j : ℕ) : ℝ)) hc' hk h_step_hyp_18768
      IsPolyCoeffNatDegLePred6 hsq hint S hm hx hy hxy
    rw [Nat.abs_cast] at hb
    have h_step_hyp_41072 : ((c D : ℕ) : ℝ) ≤ sc :=
      Finset.single_le_sum (f := fun j => ((c j : ℕ) : ℝ)) (fun _ _ => Nat.cast_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hD))
    have h_le_hyp_10858 : 0 ≤ 30 * ((B : ℕ) : ℝ) ^ 6 * R := by
      have : (0 : ℝ) ≤ R := by linarith
      positivity
    calc ht x ≤ ((c D : ℕ) : ℝ) * (30 * ((B : ℕ) : ℝ) ^ 6 * R) := hb
      _ ≤ sc * (30 * ((B : ℕ) : ℝ) ^ 6 * R) := mul_le_mul_of_nonneg_right h_step_hyp_41072 h_le_hyp_10858
      _ ≤ _ := by nlinarith

end CoreArithmeticNs242
