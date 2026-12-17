module
public import Proofs.Polynomial.PolyPrimeComplex
public import Proofs.NumberField.NumberFieldValuationPolyLe10
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace93

@[expose] public section

namespace AuxNs482

open NumberField IsDedekindDomain Module aux_sym_4157 AuxNs3019 Polynomial

def finsetSumDef_91 (c : ℕ → ℕ) (d k : ℕ) : ℕ :=
  (∑ j ∈ Finset.range (d * k ^ 2 + 1), c j) * (30 * (d * k ^ 2) ^ 6) + 1

theorem aux_le_lem_750 {c c' : ℕ → ℕ} (h : ∀ d, c d ≤ c' d) (d k : ℕ) :
    finsetSumDef_91 c d k ≤ finsetSumDef_91 c' d k :=
  Nat.add_le_add_right (Nat.mul_le_mul_right _ (Finset.sum_le_sum fun j _ => h j)) 1

private theorem finset_sum_lem_6 (c : ℕ → ℕ) (n : ℕ) :
    ∑ j ∈ Finset.range n, c j = Nat.rec (motive := fun _ => ℕ) 0 (fun y s => s + c y) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]

theorem computable_lem_587 {c : ℕ → ℕ} (hc : Computable c) :
    Computable₂ (finsetSumDef_91 c) := by
  have hmul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
  have aux_sym_1264 : Computable₂ ((· + ·) : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
  have hB : Computable fun p : ℕ × ℕ => p.1 * p.2 ^ 2 :=
    (hmul.comp Computable.fst (hmul.comp Computable.snd Computable.snd)).of_eq fun p => by ring
  have hS : Computable fun p : ℕ × ℕ =>
      Nat.rec (motive := fun _ => ℕ) 0 (fun y s => s + c y) (p.1 * p.2 ^ 2 + 1) :=
    Computable.nat_rec (aux_sym_1264.comp hB (Computable.const 1)) (Computable.const 0)
      (aux_sym_1264.comp (Computable.snd.comp Computable.snd)
        (hc.comp (Computable.fst.comp Computable.snd))).to₂
  have aux_sym_4104 : Computable fun p : ℕ × ℕ => p.1 * p.2 ^ 2 * (p.1 * p.2 ^ 2) :=
    hmul.comp hB hB
  have h_step_29065 : Computable fun p : ℕ × ℕ => 30 * (p.1 * p.2 ^ 2) ^ 6 :=
    (hmul.comp (Computable.const 30) (hmul.comp (hmul.comp aux_sym_4104 aux_sym_4104) aux_sym_4104)).of_eq fun p => by ring
  refine (aux_sym_1264.comp (hmul.comp hS h_step_29065) (Computable.const 1)).of_eq fun p => ?_
  simp only [finsetSumDef_91, finset_sum_lem_6]
section Local

variable {L : Type} [Field L] [NumberField L] (v : HeightOneSpectrum (𝓞 L))

private theorem aux_le_lem_4310 {z : L} (hz : IsIntegral ℤ z) :
    v.valuation L z ≤ 1 :=
  v.valuation_le_one (K := L) (⟨z, hz⟩ : 𝓞 L)

private theorem aux_sym_5099 (n : ℕ) : v.valuation L (n : L) ≤ 1 := by
  simpa using v.valuation_le_one (K := L) (n : 𝓞 L)

private theorem eval_le_of_coeff_lem {p : L[X]} (hp : ∀ i, v.valuation L (p.coeff i) ≤ 1)
    {z : L} (hz : v.valuation L z ≤ 1) : v.valuation L (p.eval z) ≤ 1 := by
  rw [eval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul, map_pow]
  exact mul_le_one' (hp i) (pow_le_one' hz _)

private theorem eval_eq_of_poly_coeff_lem {p : L[X]}
    (hp : ∀ i, v.valuation L (p.coeff i) ≤ 1) {e x : L} (he : v.valuation L e ≤ 1)
    (hpe : p.eval e = 0) (hd : v.valuation L (p.derivative.eval e) = 1)
    (hxe : v.valuation L (x - e) < 1) : v.valuation L (p.eval x) = v.valuation L (x - e) := by
  set q := taylor e p
  set t := x - e
  have hq : ∀ i, v.valuation L (q.coeff i) ≤ 1 := fun i => by
    rw [taylor_coeff]
    refine eval_le_of_coeff_lem v (fun n => ?_) he
    rw [hasseDeriv_coeff, map_mul]
    exact mul_le_one' (aux_sym_5099 v _) (hp _)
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
    eval_le_of_coeff_lem v (fun i => by simpa [coeff_divX] using hq (i + 1 + 1)) hxe.le
  have hlt : v.valuation L (t * (divX (divX q)).eval t) < v.valuation L (p.derivative.eval e) := by
    rw [hd, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hr) hxe
  rw [hx, e1, e2, map_mul, Valuation.map_add_eq_of_lt_right _ hlt, hd, mul_one]


private theorem of_poly_finset_lem_5 {T : Finset (HeightOneSpectrum (𝓞 L))} {p : L[X]}
    (hp : ∀ i, IsIntegral ℤ (p.coeff i)) {e x y : L} (he : IsIntegral ℤ e) (hpe : p.eval e = 0)
    (hd : ∀ v ∉ T, v.valuation L (p.derivative.eval e) = 1) (hx : AuxNs6231 T x) {m : ℕ}
    (hy : y ≠ 0) (hxy : y ^ m = p.eval x) : AuxNs6262 T m (x - e) := by
  intro v aux_sym_6589
  have hxe : x - e ≠ 0 := by
    rintro h
    rw [sub_eq_zero.mp h, hpe] at hxy
    exact hy (pow_eq_zero_iff'.mp hxy).1
  have hle : v.valuation L (x - e) ≤ 1 :=
    Valuation.map_sub_le _ (hx v aux_sym_6589) (aux_le_lem_4310 v he)
  rcases hle.lt_or_eq with hlt | heq
  · refine ⟨y, hy, ?_⟩
    have key := eval_eq_of_poly_coeff_lem v
      (fun i => aux_le_lem_4310 v (hp i)) (aux_le_lem_4310 v he)
      hpe (hd v aux_sym_6589) hlt
    rw [← hxy] at key
    rw [map_div₀, key, div_self]
    exact (Valuation.ne_zero_iff _).mpr hxe
  · exact ⟨1, one_ne_zero, by simpa using heq⟩

end Local

section AuxNs1028

private theorem sum_le_of_finset_lem_83 {L : Type} [Field L] [NumberField L] {ι : Type} (s : Finset ι)
    (g : ι → L) : ht (∑ i ∈ s, g i) ≤ ∑ i ∈ s, (ht (g i) + Real.log 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [aux_le_lem_992 (g a) (∑ i ∈ s, g i)]

private theorem aux_sym_2843 {L : Type} [Field L] [NumberField L] (n : ℕ) :
    ht (n : L) ≤ n := by
  have h := log_lem_44 (F := L) (n : ℤ)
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

private theorem le_of_poly_lem_81 (f : F[X]) : 0 ≤ polyFinsetCoeffDef_5 f :=
  Finset.sum_nonneg fun _ _ => aux_sym_6339 _

private theorem coeff_le_lem_3 (f : F[X]) (i : ℕ) : ht (f.coeff i) ≤ polyFinsetCoeffDef_5 f := by
  rcases le_or_gt i f.natDegree with h | h
  · exact Finset.single_le_sum (f := fun j => ht (f.coeff j)) (fun j _ => aux_sym_6339 _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
  · rw [coeff_eq_zero_of_natDegree_lt h, aux_sym_2091]
    exact le_of_poly_lem_81 f

private theorem aeval_le_of_poly_lem_9 {f : F[X]} (hf : f.Monic) {k : ℕ} (hk : f.natDegree = k)
    (aux_sym_6640 : 1 ≤ k) {ρ : L} (hρ : aeval ρ f = 0) :
    ht (aeval ρ (derivative f)) ≤ 3 * k ^ 2 * (1 + polyFinsetCoeffDef_5 f) := by
  set H := polyFinsetCoeffDef_5 f
  have hH := le_of_poly_lem_81 f
  have h_step_9996 : ht ρ ≤ H + 1 := by
    linarith [log_le_of_number_field_poly_lem_2 hf hρ, Real.log_two_lt_d9]
  have hlt : (derivative f).natDegree < k := hk ▸ natDegree_derivative_lt (by omega)
  rw [aeval_eq_sum_range' hlt]
  refine (sum_le_of_finset_lem_83 _ _).trans ?_
  have h_step_12338 : ∀ i ∈ Finset.range k,
      ht ((derivative f).coeff i • ρ ^ i) + Real.log 2 ≤ H + k + k * (H + 1) + 1 := by
    intro i hi
    have hi' : (i : ℝ) ≤ k := by exact_mod_cast (Finset.mem_range.mp hi).le
    rw [Algebra.smul_def, coeff_derivative]
    have h1 := aux_sym_8418 (algebraMap F L (f.coeff (i + 1) * (i + 1))) (ρ ^ i)
    rw [alg_hom_eq_of_number_field_lem_2, aux_eq_lem_12976] at h1
    have h2 := aux_sym_8418 (f.coeff (i + 1)) ((i : F) + 1)
    have h3 : ht ((i : F) + 1) ≤ k := by
      have := aux_sym_2843 (L := F) (i + 1)
      push_cast at this
      have : ((i + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Finset.mem_range.mp hi
      push_cast at this
      linarith
    have h4 := coeff_le_lem_3 f (i + 1)
    have h5 : (i : ℝ) * ht ρ ≤ k * (H + 1) :=
      mul_le_mul hi' h_step_9996 (aux_sym_6339 ρ) (by positivity)
    linarith [Real.log_two_lt_d9]
  refine (Finset.sum_le_sum h_step_12338).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast aux_sym_6640
  have h_step_3248 : (k : ℝ) ≤ k ^ 2 := by nlinarith
  have h_step_6777 : (k : ℝ) * H ≤ k ^ 2 * H := mul_le_mul_of_nonneg_right h_step_3248 hH
  nlinarith

end AuxNs1028

section AuxNs5739

variable {F : Type} [Field F] [NumberField F]

private theorem log_le_lem_384 (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have := Int.one_le_abs (discr_ne_zero K)
  exact_mod_cast this

omit [NumberField F] in
private theorem of_number_field_poly_lem_11 {L : Type} [Field L] [NumberField L] [Algebra F L]
    {f : F[X]} (h_step_16576 : f.Monic) (aux_sym_8921 : f.natDegree ≠ 0) (hint : ∀ i, IsIntegral ℤ (f.coeff i))
    {ρ : L} (hρ : aeval ρ f = 0) : IsIntegral ℤ ρ :=
  IsIntegral.of_aeval_monic_of_isIntegral_coeff (p := f.map (algebraMap F L)) (h_step_16576.map _)
    (by rwa [natDegree_map]) (by rw [eval_map_algebraMap, hρ]; exact isIntegral_zero)
    (fun i => by rw [coeff_map]; exact (hint i).algebraMap)

private theorem aux_le_lem_6123 {lL h_step_55577 h H₁ : ℝ} {n aux_sym_7216 B : ℕ} (hn : n ≤ B) (hd : aux_sym_7216 ≤ B)
    (hB : 1 ≤ B) (h_step_10913 : 0 ≤ h_step_55577) (aux_sym_8602 : 0 ≤ h) (hh : h ≤ H₁) (hH₁ : 1 ≤ H₁)
    (aux_sym_5024 : lL ≤ n * h_step_55577 + 2 * aux_sym_7216 * (n : ℝ) ^ 2 * ((aux_sym_7216 * n + 1) * h + 1)) :
    lL ≤ B * h_step_55577 + 6 * (B : ℝ) ^ 5 * H₁ := by
  have hn' : (n : ℝ) ≤ B := by exact_mod_cast hn
  have hd' : (aux_sym_7216 : ℝ) ≤ B := by exact_mod_cast hd
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have h1 : (n : ℝ) * h_step_55577 ≤ B * h_step_55577 := mul_le_mul_of_nonneg_right hn' h_step_10913
  have h2 : 2 * aux_sym_7216 * (n : ℝ) ^ 2 * ((aux_sym_7216 * n + 1) * h + 1) ≤
      2 * B * (B : ℝ) ^ 2 * ((B * B + 1) * H₁ + 1) := by
    gcongr
  have h3 : (B * B + 1 : ℝ) * H₁ + 1 ≤ 3 * (B : ℝ) ^ 2 * H₁ := by
    have h_step_45557 : (1 : ℝ) ≤ (B : ℝ) ^ 2 := one_le_pow₀ hB'
    have := le_mul_of_one_le_left (by linarith : (0 : ℝ) ≤ H₁) h_step_45557
    nlinarith
  have h4 : 2 * B * (B : ℝ) ^ 2 * ((B * B + 1) * H₁ + 1) ≤ 2 * B * (B : ℝ) ^ 2 * (3 * B ^ 2 * H₁) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  nlinarith

private theorem finrank_log_le_of_poly_lem (h_step_47409 : intermediateFieldNumberFieldFinrankDef_58) {c : ℕ → ℝ}
    (hc : ∀ D, numberFieldFinrankLogDef_94 D (c D)) {k : ℕ} (hk : 2 ≤ k) {f : F[X]} (h_step_16576 : f.Monic)
    (aux_sym_8921 : f.natDegree = k) (hsq : Squarefree f) (hint : ∀ i, IsIntegral ℤ (f.coeff i))
    (S : Finset (HeightOneSpectrum (𝓞 F))) {m : ℕ} (hm : 3 ≤ m) {x y : F}
    (hx : AuxNs6231 S x) (hy : y ≠ 0) (hxy : y ^ m = f.eval x) :
    ∃ D ≤ finrank ℚ F * k ^ 2, ht x ≤ |c D| * (30 * ((finrank ℚ F * k ^ 2 : ℕ) : ℝ) ^ 6 *
      (1 + polyFinsetCoeffDef_5 f + Real.log |(discr F : ℝ)| + aux_decl_841 S)) := by
  classical
  set d := finrank ℚ F with hd
  set H := polyFinsetCoeffDef_5 f with h_step_41540
  set aux_sym_7133 := Real.log |(discr F : ℝ)| with h_step_54600
  set B := d * k ^ 2 with h_step_18648
  have hH : 0 ≤ H := le_of_poly_lem_81 f
  have h_step_41908 : 0 ≤ aux_sym_7133 := log_le_lem_384 F
  have aux_sym_1538 : 1 ≤ d := Module.finrank_pos
  have h_step_3248 : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
  have hB1 : 1 ≤ B := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hsep : f.Separable := PerfectField.separable_iff_squarefree.mpr hsq
  have aux_sym_6142 : f.natDegree ≠ 0 := by omega
  obtain ⟨L₁, _, _, _, e₁, he₁, h_step_7799, hn₁⟩ := intermediate_field_number_field_eq_zero_lem (f := f) (by omega)
  have h_step_41024 : IsRoot (f.map (algebraMap F L₁)) e₁ := by
    simpa [IsRoot] using he₁
  set g := f.map (algebraMap F L₁) /ₘ (X - C e₁) with hg
  have hfg : (X - C e₁) * g = f.map (algebraMap F L₁) := mul_divByMonic_eq_iff_isRoot.mpr h_step_41024
  have h_step_10762 : g.natDegree = k - 1 := by
    rw [hg, natDegree_divByMonic _ (monic_X_sub_C e₁), natDegree_map, aux_sym_8921, natDegree_X_sub_C]
  have aux_sym_1561 : g.eval e₁ ≠ 0 := by
    have h := hsep.aeval_derivative_ne_zero he₁
    rw [← eval_map_algebraMap, ← derivative_map, ← hfg] at h
    simpa [derivative_mul] using h
  obtain ⟨L, _, _, _, e₂, he₂, h_step_46437, hn₂⟩ := intermediate_field_number_field_eq_zero_lem (f := g) (by omega)
  let _ : Algebra F L := ((algebraMap L₁ L).comp (algebraMap F L₁)).toAlgebra
  have : IsScalarTower F L₁ L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  set E₁ := algebraMap L₁ L e₁ with h_step_23651
  have h_step_20940 : aeval E₁ f = 0 := by rw [aeval_algebraMap_apply, he₁, map_zero]
  have h_step_26162 : aeval e₂ f = 0 := by
    rw [← aeval_map_algebraMap L₁, ← hfg, map_mul, he₂, mul_zero]
  have aux_sym_8036 : E₁ ≠ e₂ := by
    intro h
    apply aux_sym_1561
    have h' : aeval E₁ g = 0 := h ▸ he₂
    rw [aeval_algebraMap_apply, coe_aeval_eq_eval] at h'
    exact (map_eq_zero _).mp h'
  have h_step_30935 : IsIntegral ℤ E₁ := of_number_field_poly_lem_11 h_step_16576 aux_sym_6142 hint h_step_20940
  have h_step_7863 : IsIntegral ℤ e₂ := of_number_field_poly_lem_11 h_step_16576 aux_sym_6142 hint h_step_26162
  have h_step_8377 : finrank ℚ L₁ = d * finrank F L₁ := (Module.finrank_mul_finrank ℚ F L₁).symm
  have h_step_40507 : finrank ℚ L = finrank ℚ L₁ * finrank L₁ L :=
    (Module.finrank_mul_finrank ℚ L₁ L).symm
  have h_step_52833 : finrank F L₁ ≤ k := aux_sym_8921 ▸ hn₁
  have h_step_22904 : finrank L₁ L ≤ k := by omega
  have h_step_54010 : finrank ℚ L₁ ≤ B := by
    rw [h_step_8377, h_step_18648]; exact Nat.mul_le_mul_left d (h_step_52833.trans h_step_3248)
  have h_step_35767 : finrank ℚ L ≤ B := by
    rw [h_step_40507, h_step_8377, h_step_18648, pow_two, ← mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left d h_step_52833) h_step_22904
  have hH₁ : 1 ≤ H + 1 := by linarith
  have h_step_47846 : ht e₁ ≤ H + 1 := by
    linarith [log_le_of_number_field_poly_lem_2 h_step_16576 he₁, Real.log_two_lt_d9]
  have h_step_55779 : ht E₁ ≤ H + 1 := by
    linarith [log_le_of_number_field_poly_lem_2 h_step_16576 h_step_20940, Real.log_two_lt_d9]
  have h_step_56062 : ht e₂ ≤ H + 1 := by
    linarith [log_le_of_number_field_poly_lem_2 h_step_16576 h_step_26162, Real.log_two_lt_d9]
  have h_step_20826 : Real.log |(discr L₁ : ℝ)| ≤ B * aux_sym_7133 + 6 * (B : ℝ) ^ 5 * (H + 1) :=
    aux_le_lem_6123 (h_step_52833.trans (h_step_3248.trans (Nat.le_mul_of_pos_left _ aux_sym_1538)))
      (Nat.le_mul_of_pos_right d (by positivity)) hB1 h_step_41908 (aux_sym_6339 _) h_step_47846 hH₁
      (h_step_47409 F L₁ e₁ h_step_7799)
  have hDL : Real.log |(discr L : ℝ)| ≤
      B * Real.log |(discr L₁ : ℝ)| + 6 * (B : ℝ) ^ 5 * (H + 1) :=
    aux_le_lem_6123 (h_step_22904.trans (h_step_3248.trans (Nat.le_mul_of_pos_left _ aux_sym_1538))) h_step_54010 hB1
      (log_le_lem_384 L₁) (aux_sym_6339 _) h_step_56062 hH₁ (h_step_47409 L₁ L e₂ h_step_46437)
  set d₁ := aeval E₁ (derivative f)
  set d₂ := aeval e₂ (derivative f)
  have hd₁ : d₁ ≠ 0 := hsep.aeval_derivative_ne_zero h_step_20940
  have hd₂ : d₂ ≠ 0 := hsep.aeval_derivative_ne_zero h_step_26162
  set T := numberFieldAlgHomFinsetDef_2 L S ∪ (finsetDef_122 d₁ ∪ finsetDef_122 d₂) with hT
  have h_step_33833 : aux_decl_841 T ≤ aux_decl_841 S + 2 * ht d₁ + 2 * ht d₂ := by
    have := (le_of_finset_lem_10 (numberFieldAlgHomFinsetDef_2 L S) (finsetDef_122 d₁ ∪ finsetDef_122 d₂)).trans
      (add_le_add (le_of_finset_lem_65 S) ((le_of_finset_lem_10 _ _).trans
        (add_le_add (aux_sym_8866 d₁) (aux_sym_8866 d₂))))
    linarith
  have h_step_53308 := aeval_le_of_poly_lem_9 h_step_16576 aux_sym_8921 (by omega) h_step_20940
  have h_step_21799 := aeval_le_of_poly_lem_9 h_step_16576 aux_sym_8921 (by omega) h_step_26162
  set p := f.map (algebraMap F L)
  have h_step_25863 : ∀ i, IsIntegral ℤ (p.coeff i) := fun i => by
    rw [coeff_map]; exact (hint i).algebraMap
  have hxL : AuxNs6231 T (algebraMap F L x) := fun v aux_sym_6589 =>
    AuxNs6231.alg_hom_of_finset_lem hx v fun h => aux_sym_6589 (Finset.mem_union_left _ h)
  have hyL : algebraMap F L y ≠ 0 := (_root_.map_ne_zero _).mpr hy
  have h_step_6747 : algebraMap F L y ^ m = p.eval (algebraMap F L x) := by
    rw [← map_pow, hxy, eval_map_algebraMap, aeval_algebraMap_apply, coe_aeval_eq_eval]
  have hunit : ∀ {z : L} (hz : z ≠ 0), ∀ v ∉ finsetDef_122 z, v.valuation L z = 1 :=
    fun hz v aux_sym_6589 => not_not.mp fun h => aux_sym_6589 ((aux_iff_lem_416 hz).mpr h)
  have h_step_43382 : AuxNs6262 T m (algebraMap F L x - E₁) :=
    of_poly_finset_lem_5 h_step_25863 h_step_30935 (by rw [eval_map_algebraMap, h_step_20940])
      (fun v aux_sym_6589 => by
        rw [derivative_map, eval_map_algebraMap]
        exact hunit hd₁ v fun h => aux_sym_6589 (Finset.mem_union_right _ (Finset.mem_union_left _ h)))
      hxL hyL h_step_6747
  have h_step_41988 : AuxNs6262 T m (algebraMap F L x - e₂) :=
    of_poly_finset_lem_5 h_step_25863 h_step_7863 (by rw [eval_map_algebraMap, h_step_26162])
      (fun v aux_sym_6589 => by
        rw [derivative_map, eval_map_algebraMap]
        exact hunit hd₂ v fun h => aux_sym_6589 (Finset.mem_union_right _ (Finset.mem_union_right _ h)))
      hxL hyL h_step_6747
  have h_step_16173 : ∀ {e : L}, aeval e f = 0 → algebraMap F L x ≠ e := by
    intro e he h
    rw [h, eval_map_algebraMap, he] at h_step_6747
    exact hyL (pow_eq_zero_iff'.mp h_step_6747).1
  have htwo := hc (finrank ℚ L) L rfl T m E₁ e₂ (algebraMap F L x) hm h_step_30935 h_step_7863 aux_sym_8036 hxL
    (h_step_16173 h_step_20940) (h_step_16173 h_step_26162) h_step_43382 h_step_41988
  rw [alg_hom_eq_of_number_field_lem_2] at htwo
  refine ⟨finrank ℚ L, h_step_35767, ?_⟩
  set Q := 1 + ht E₁ + ht e₂ + Real.log |(discr L : ℝ)| + aux_decl_841 T
  have h_step_17208 : 0 ≤ Q := by
    have := le_of_finset_lem_129 T
    have := log_le_lem_384 L
    have := aux_sym_6339 E₁
    have := aux_sym_6339 e₂
    positivity
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have aux_sym_969 : ((k : ℝ)) ^ 2 ≤ B := by
    have : k ^ 2 ≤ B := Nat.le_mul_of_pos_left _ aux_sym_1538
    exact_mod_cast this
  have aux_sym_4104 : (B : ℝ) ≤ B ^ 6 := le_self_pow₀ hB' (by norm_num)
  have h_step_33899 : (B : ℝ) ^ 2 ≤ B ^ 6 := pow_le_pow_right₀ hB' (by norm_num)
  have aux_sym_4132 : (B : ℝ) ^ 5 ≤ B ^ 6 := pow_le_pow_right₀ hB' (by norm_num)
  have hN := le_of_finset_lem_129 S
  have hQ : Q ≤ 30 * (B : ℝ) ^ 6 * (1 + H + aux_sym_7133 + aux_decl_841 S) := by
    have h1 : (B : ℝ) * Real.log |(discr L₁ : ℝ)| ≤ B * (B * aux_sym_7133 + 6 * (B : ℝ) ^ 5 * (H + 1)) :=
      mul_le_mul_of_nonneg_left h_step_20826 (by positivity)
    have h2 : (B : ℝ) ^ 2 * aux_sym_7133 ≤ B ^ 6 * aux_sym_7133 := mul_le_mul_of_nonneg_right h_step_33899 h_step_41908
    have h3 : (B : ℝ) ^ 5 * (H + 1) ≤ B ^ 6 * (H + 1) := mul_le_mul_of_nonneg_right aux_sym_4132 (by linarith)
    have h4 : (k : ℝ) ^ 2 * (1 + H) ≤ B ^ 6 * (1 + H) :=
      mul_le_mul_of_nonneg_right (aux_sym_969.trans aux_sym_4104) (by linarith)
    have h5 : aux_decl_841 S ≤ B ^ 6 * aux_decl_841 S := le_mul_of_one_le_left hN (hB'.trans aux_sym_4104)
    have aux_sym_10106 : (1 : ℝ) ≤ B ^ 6 := hB'.trans aux_sym_4104
    nlinarith
  calc ht x ≤ c (finrank ℚ L) * Q := htwo
    _ ≤ |c (finrank ℚ L)| * Q := mul_le_mul_of_nonneg_right (le_abs_self _) h_step_17208
    _ ≤ _ := by
      rw [show ((d * k ^ 2 : ℕ) : ℝ) = B from rfl]
      exact mul_le_mul_of_nonneg_left hQ (abs_nonneg _)

end AuxNs5739

theorem aux_lem_33181 {c : ℕ → ℕ} (hc : auxDef_9162 c) :
    auxDef_8882 (finsetSumDef_91 c) := by
  intro d k hk F _ _ hF f h_step_16576 aux_sym_8921 hsq hint S m x y hm hx _ hxy
  subst hF
  have hc' : ∀ D, numberFieldFinrankLogDef_94 D ((c D : ℕ) : ℝ) := hc
  set B := finrank ℚ F * k ^ 2 with h_step_18648
  set sc := ∑ j ∈ Finset.range (B + 1), ((c j : ℕ) : ℝ) with aux_sym_9897
  have hconst : ((finsetSumDef_91 c (finrank ℚ F) k : ℕ) : ℝ) =
      sc * (30 * ((B : ℕ) : ℝ) ^ 6) + 1 := by
    simp only [finsetSumDef_91, aux_sym_9897, h_step_18648]
    push_cast
    ring
  rw [hconst]
  set R := 1 + polyFinsetCoeffDef_5 f + Real.log |(discr F : ℝ)| + aux_decl_841 S
  have hR : 1 ≤ R := by
    have := le_of_poly_lem_81 f
    have := log_le_lem_384 F
    have := le_of_finset_lem_129 S
    linarith
  have hC : 0 ≤ sc * (30 * ((B : ℕ) : ℝ) ^ 6) :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
  rcases eq_or_ne y 0 with rfl | hy
  · have aux_sym_5102 : aeval x f = 0 := by
      have aux_sym_1236 : 3 ≤ m := hm
      rw [coe_aeval_eq_eval, ← hxy, zero_pow (by omega)]
    have h := log_le_of_number_field_poly_lem_2 (L := F) h_step_16576 aux_sym_5102
    have : ht x ≤ R := by linarith [Real.log_two_lt_d9, log_le_lem_384 F, le_of_finset_lem_129 S]
    nlinarith
  · obtain ⟨D, hD, hb⟩ := finrank_log_le_of_poly_lem aux_lem_29745 (c := fun j => ((c j : ℕ) : ℝ)) hc' hk h_step_16576
      aux_sym_8921 hsq hint S hm hx hy hxy
    rw [Nat.abs_cast] at hb
    have h_step_36264 : ((c D : ℕ) : ℝ) ≤ sc :=
      Finset.single_le_sum (f := fun j => ((c j : ℕ) : ℝ)) (fun _ _ => Nat.cast_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hD))
    have h_step_38790 : 0 ≤ 30 * ((B : ℕ) : ℝ) ^ 6 * R := by
      have : (0 : ℝ) ≤ R := by linarith
      positivity
    calc ht x ≤ ((c D : ℕ) : ℝ) * (30 * ((B : ℕ) : ℝ) ^ 6 * R) := hb
      _ ≤ sc * (30 * ((B : ℕ) : ℝ) ^ 6 * R) := mul_le_mul_of_nonneg_right h_step_36264 h_step_38790
      _ ≤ _ := by nlinarith

end AuxNs482
