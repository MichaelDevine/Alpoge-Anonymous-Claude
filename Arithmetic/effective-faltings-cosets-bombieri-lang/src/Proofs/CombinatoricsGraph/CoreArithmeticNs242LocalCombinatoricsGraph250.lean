module
public import Proofs.CoreArithmetic.CoreArithmeticNs242FinPlaceLog
public import Proofs.ArtinGalois.CorollariesLePrimeSpectrum
public import Proofs.ArtinGalois.CorollariesHelpersIdealNormIdeal

@[expose] public section

namespace CoreArithmeticNs242

open AbcStatement Corollaries Polynomial

def combinatoricsGraphDef_250 (c : ℕ → ℕ) (k H : ℕ) : ℕ :=
  let N := H ^ (k + 1)
  let R := (k + 1) * N + 1
  let P := 1 + 2 * R + 12 * k ^ 12 * R + 2 * H + 4 * ((k + 1) * (2 ^ k * N + k * R + 1))
  3 * k ^ 2 + 2 * ((k + 1) * H + k * ((∑ j ∈ Finset.range (k ^ 2 + 1), c j) * P))

theorem combinatorics_graph_le_lem_2288 {c c' : ℕ → ℕ} (h : ∀ d, c d ≤ c' d) (k H : ℕ) :
    combinatoricsGraphDef_250 c k H ≤ combinatoricsGraphDef_250 c' k H := by
  unfold combinatoricsGraphDef_250
  have : ∑ j ∈ Finset.range (k ^ 2 + 1), c j ≤ ∑ j ∈ Finset.range (k ^ 2 + 1), c' j :=
    Finset.sum_le_sum fun j _ => h j
  dsimp only
  gcongr

theorem computable_prop_lem_60 {c : ℕ → ℕ} (hc : Computable c) :
    Computable₂ (combinatoricsGraphDef_250 c) := by
  have add : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g → Computable fun a => f a + g a :=
    fun hf hg => Primrec.nat_add.to_comp.comp hf hg
  have mul : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g → Computable fun a => f a * g a :=
    fun hf hg => Primrec.nat_mul.to_comp.comp hf hg
  have pow : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g → Computable fun a => f a ^ g a :=
    fun hf hg => (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg
  have IsAbelianHeightsLePred24 : ∀ n : ℕ, Computable fun _ : ℕ × ℕ => n := fun n => Computable.const n
  have hs : Computable fun n : ℕ => ∑ j ∈ Finset.range n, c j := by
    refine (Computable.nat_rec (f := id) (g := fun _ => 0)
      (h := fun _ (p : ℕ × ℕ) => p.2 + c p.1) Computable.id (Computable.const 0)
      (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
        (hc.comp (Computable.fst.comp Computable.snd))).to₂).of_eq fun n => ?_
    induction n with
    | zero => simp
    | succ n ih => simp [Finset.sum_range_succ, ← ih]
  have hk : Computable fun a : ℕ × ℕ => a.1 := Computable.fst
  have hH : Computable fun a : ℕ × ℕ => a.2 := Computable.snd
  have hN := pow hH (add hk (IsAbelianHeightsLePred24 1))
  have hR := add (mul (add hk (IsAbelianHeightsLePred24 1)) hN) (IsAbelianHeightsLePred24 1)
  have hP := add (add (add (add (IsAbelianHeightsLePred24 1) (mul (IsAbelianHeightsLePred24 2) hR)) (mul (mul (IsAbelianHeightsLePred24 12) (pow hk (IsAbelianHeightsLePred24 12))) hR))
    (mul (IsAbelianHeightsLePred24 2) hH)) (mul (IsAbelianHeightsLePred24 4) (mul (add hk (IsAbelianHeightsLePred24 1)) (add (add (mul (pow (IsAbelianHeightsLePred24 2) hk) hN)
      (mul hk hR)) (IsAbelianHeightsLePred24 1))))
  have hS : Computable fun a : ℕ × ℕ => ∑ j ∈ Finset.range (a.1 ^ 2 + 1), c j :=
    hs.comp (add (pow hk (IsAbelianHeightsLePred24 2)) (IsAbelianHeightsLePred24 1))
  exact (add (mul (IsAbelianHeightsLePred24 3) (pow hk (IsAbelianHeightsLePred24 2))) (mul (IsAbelianHeightsLePred24 2) (add (mul (add hk (IsAbelianHeightsLePred24 1)) hH)
    (mul hk (mul hS hP))))).of_eq fun a => rfl


open NumberField IsDedekindDomain Module WithZero

section Local

variable {L : Type} [Field L] [NumberField L] (v : HeightOneSpectrum (𝓞 L))

private theorem val_le_of_prime_spectrum_lem_26 {z : L} (hz : IsIntegral ℤ z) :
    v.valuation L z ≤ 1 :=
  v.valuation_le_one (K := L) (⟨z, hz⟩ : 𝓞 L)

private theorem val_le_of_prime_spectrum_lem_56 (n : ℤ) : v.valuation L (n : L) ≤ 1 := by
  simpa using v.valuation_le_one (K := L) (n : 𝓞 L)

private theorem mvpoly_poly_val_le_lem_4 {p : L[X]} (hp : ∀ i, v.valuation L (p.coeff i) ≤ 1)
    {z : L} (hz : v.valuation L z ≤ 1) : v.valuation L (p.eval z) ≤ 1 := by
  rw [eval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul, map_pow]
  exact mul_le_one' (hp i) (pow_le_one' hz _)

private theorem val_eq_of_coeff_lem_4 {p : L[X]} (hp : ∀ i, v.valuation L (p.coeff i) ≤ 1)
    {e z : L} (he : v.valuation L e ≤ 1)
    (hd : v.valuation L ((taylor e p).coeff (p.rootMultiplicity e)) = 1)
    (h_step_hyp_40174 : v.valuation L (z - e) < 1) :
    v.valuation L (p.eval z) = v.valuation L (z - e) ^ p.rootMultiplicity e := by
  have matrix_linear_mem_lem_1702 : (taylor e p).natTrailingDegree = p.rootMultiplicity e := by
    rw [taylor_apply, rootMultiplicity_eq_natTrailingDegree]
  set r := p.rootMultiplicity e
  set q := taylor e p
  set t := z - e
  have hq : ∀ i, v.valuation L (q.coeff i) ≤ 1 := fun i => by
    rw [taylor_coeff]
    refine mvpoly_poly_val_le_lem_4 v (fun n => ?_) he
    rw [hasseDeriv_coeff, map_mul]
    exact mul_le_one' (by simpa using val_le_of_prime_spectrum_lem_56 v ((n + i).choose i : ℤ)) (hp _)
  obtain ⟨Q, hQ⟩ : X ^ r ∣ q := by
    rw [X_pow_dvd_iff]
    intro d hd
    exact coeff_eq_zero_of_lt_natTrailingDegree (matrix_linear_mem_lem_1702 ▸ hd)
  have matrix_linear_eq_lem_12664 : ∀ i, Q.coeff i = q.coeff (i + r) := fun i => by
    rw [hQ, coeff_X_pow_mul', ite_eq_left_iff.2 (fun h => absurd (Nat.le_add_left r i) h),
      Nat.add_sub_cancel]
  have h0 : Q.coeff 0 = q.coeff r := by rw [matrix_linear_eq_lem_12664, zero_add]
  have hx : p.eval z = t ^ r * Q.eval t := by
    rw [show p.eval z = q.eval t by rw [taylor_eval, sub_add_cancel], hQ, eval_mul, eval_pow,
      eval_X]
  have e2 : Q.eval t = t * (divX Q).eval t + Q.coeff 0 := by
    conv_lhs => rw [← X_mul_divX_add Q]
    rw [eval_add, eval_mul, eval_X, eval_C]
  have hr : v.valuation L ((divX Q).eval t) ≤ 1 :=
    mvpoly_poly_val_le_lem_4 v (fun i => by rw [coeff_divX, matrix_linear_eq_lem_12664]; exact hq _) h_step_hyp_40174.le
  have hlt : v.valuation L (t * (divX Q).eval t) < v.valuation L (Q.coeff 0) := by
    rw [h0, hd, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hr) h_step_hyp_40174
  rw [hx, map_mul, map_pow, e2, Valuation.map_add_eq_of_lt_right _ hlt, h0, hd, mul_one]

private theorem matrix_linear_exists_lem_1418 {p : L[X]} (hp : ∀ i, v.valuation L (p.coeff i) ≤ 1)
    {e z a y : L} {j m : ℕ} (he : v.valuation L e ≤ 1) (hz : v.valuation L z ≤ 1)
    (ha : v.valuation L a = 1)
    (hd : v.valuation L ((taylor e p).coeff (p.rootMultiplicity e)) = 1) (hy : y ≠ 0)
    (h_step_hyp_40174 : z ≠ e) (hpz : p.eval z = a ^ j * y ^ m) :
    ∃ α β : ℤ, v.valuation L (z - e) = exp α ∧ (p.rootMultiplicity e : ℤ) * α = m * β := by
  have hy0 : v.valuation L y ≠ 0 := by simpa using hy
  have h_step_hyp_21172 : v.valuation L (z - e) ≠ 0 := by simpa using sub_ne_zero.2 h_step_hyp_40174
  rcases (Valuation.map_sub_le _ hz he).lt_or_eq with hlt | heq
  · refine ⟨log (v.valuation L (z - e)), log (v.valuation L y), (exp_log h_step_hyp_21172).symm, ?_⟩
    have key := val_eq_of_coeff_lem_4 v hp he hd hlt
    rw [hpz, map_mul, map_pow, map_pow, ha, one_pow, one_mul] at key
    rw [← exp_log hy0, ← exp_log h_step_hyp_21172, ← exp_nsmul, ← exp_nsmul] at key
    have := exp_injective key
    simp only [nsmul_eq_mul] at this
    linarith
  · exact ⟨0, 0, by rw [heq, exp_zero], by simp⟩

private theorem combinatorics_graph_prop_of_prime_spectrum_val_lem {S : Finset (HeightOneSpectrum (𝓞 L))} {r : ℕ} {z : L}
    (h : ∀ v ∉ S, ∃ t : ℤ, v.valuation L z = exp ((r : ℤ) * t)) : AbelianHeightsNs528 S r z := by
  intro v core_arithmetic_eq_lem_15176
  obtain ⟨t, ht⟩ := h v core_arithmetic_eq_lem_15176
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer L
  have nat_deg_lt_fld_2 : π ≠ 0 := by
    rintro rfl
    exact absurd hπ.symm (by simp)
  refine ⟨π ^ (-t), zpow_ne_zero _ nat_deg_lt_fld_2, ?_⟩
  rw [map_div₀, map_pow, map_zpow₀, hπ, ht, ← exp_zsmul, ← exp_nsmul, div_eq_one_iff_eq
    (by simp)]
  congr 1
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

end Local

private theorem combinatorics_graph_dvd_lem_26 {k K m : ℕ} {α β : ℤ} (hk : k ∣ K) (hm : 0 < m)
    (h : (k : ℤ) * α = m * β) : ((m / Nat.gcd m K : ℕ) : ℤ) ∣ α := by
  have hg : 0 < Nat.gcd m K := Nat.gcd_pos_of_pos_left _ hm
  have hcop : IsCoprime ((m / Nat.gcd m K : ℕ) : ℤ) ((K / Nat.gcd m K : ℕ) : ℤ) :=
    Nat.isCoprime_iff_coprime.2 (Nat.coprime_div_gcd_div_gcd hg)
  obtain ⟨j, hj⟩ := hk
  have h_nat_deg_hyp_70 : (m : ℤ) ∣ (K : ℤ) * α := ⟨j * β, by rw [hj]; push_cast; linear_combination j * h⟩
  have hm' : (m : ℤ) = ((m / Nat.gcd m K : ℕ) : ℤ) * (Nat.gcd m K : ℤ) := by
    exact_mod_cast (Nat.div_mul_cancel (Nat.gcd_dvd_left m K)).symm
  have hK' : (K : ℤ) = ((K / Nat.gcd m K : ℕ) : ℤ) * (Nat.gcd m K : ℤ) := by
    exact_mod_cast (Nat.div_mul_cancel (Nat.gcd_dvd_right m K)).symm
  have hg0 : ((Nat.gcd m K : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  rw [hm', hK', mul_right_comm] at h_nat_deg_hyp_70
  exact hcop.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_right hg0).1 h_nat_deg_hyp_70)

section Heights

variable {L : Type} [Field L] [NumberField L]

private theorem log_sum_le_lem_126 {ι : Type} (s : Finset ι) (g : ι → L) :
    ht (∑ i ∈ s, g i) ≤ ∑ i ∈ s, (ht (g i) + Real.log 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [log_le_lem_156 (g a) (∑ i ∈ s, g i)]

private theorem log_height_finrank_le_of_abs_lem_2 {z : ℤ} {N : ℕ} (h : |z| ≤ N) : ht (z : L) ≤ N := by
  rw [log_abs_le_lem_132]
  have h1 : max |(z : ℝ)| 1 ≤ max (N : ℝ) 1 :=
    max_le_max (by rw [← Int.cast_abs]; exact_mod_cast h) le_rfl
  have hN := (N.cast_nonneg : (0 : ℝ) ≤ N)
  calc Real.log (max |(z : ℝ)| 1) ≤ Real.log (max (N : ℝ) 1) :=
        Real.log_le_log (by positivity) h1
    _ ≤ max (N : ℝ) 1 - 1 := Real.log_le_sub_one_of_pos (by positivity)
    _ ≤ N := by rw [sub_le_iff_le_add]; exact max_le (by linarith) (by linarith)

private theorem coeff_le_of_nat_deg_lem_4 {g : ℤ[X]} {k N : ℕ} {R : ℝ} (hgk : g.natDegree ≤ k)
    (h_le_hyp_7400 : ∀ i, |g.coeff i| ≤ N) {e : L} (he : ht e ≤ R) (j : ℕ) :
    ht ((taylor e (g.map (algebraMap ℤ L))).coeff j) ≤ (k + 1) * (2 ^ k * N + k * R + 1) := by
  set p := g.map (algebraMap ℤ L)
  have hR : 0 ≤ R := (log_height_le_lem_88 e).trans he
  have hlt : (hasseDeriv j p).natDegree < k + 1 :=
    Nat.lt_succ_of_le ((natDegree_hasseDeriv_le p j).trans (Nat.sub_le_of_le_add
      ((natDegree_map_le).trans (hgk.trans (Nat.le_add_right _ _)))))
  rw [taylor_coeff, eval_eq_sum_range' hlt]
  refine (log_sum_le_lem_126 _ _).trans ?_
  have h_abs_hyp_36 : ∀ i ∈ Finset.range (k + 1),
      ht ((hasseDeriv j p).coeff i * e ^ i) + Real.log 2 ≤ 2 ^ k * N + k * R + 1 := by
    intro i hi
    have hik : (i : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hc : (hasseDeriv j p).coeff i = (((i + j).choose j * g.coeff (i + j) : ℤ) : L) := by
      rw [hasseDeriv_coeff, coeff_map]
      push_cast
      rfl
    have hb : |((i + j).choose j * g.coeff (i + j) : ℤ)| ≤ ((2 ^ k * N : ℕ) : ℤ) := by
      rcases eq_or_ne (g.coeff (i + j)) 0 with h0 | h0
      · rw [h0, mul_zero, abs_zero]; positivity
      · have hij : i + j ≤ k := (le_natDegree_of_ne_zero h0).trans hgk
        have hch : (i + j).choose j ≤ 2 ^ k :=
          (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) hij)
        rw [abs_mul, Nat.abs_cast]
        push_cast
        exact mul_le_mul (by exact_mod_cast hch) (h_le_hyp_7400 _) (abs_nonneg _) (by positivity)
    have h1 := log_height_le_lem_132 ((hasseDeriv j p).coeff i) (e ^ i)
    rw [finrank_ne_zero_lem_20, hc] at h1
    have h2 := log_height_finrank_le_of_abs_lem_2 (L := L) hb
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h2
    rw [hc]
    have h3 : (i : ℝ) * ht e ≤ k * R := mul_le_mul hik he (log_height_le_lem_88 e) (by positivity)
    linarith [Real.log_two_lt_d9]
  refine (Finset.sum_le_sum h_abs_hyp_36).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  rfl

end Heights

section Field

private theorem discr_abs_le_lem_22 (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  exact_mod_cast Int.one_le_abs (discr_ne_zero K)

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
  have h4 : 2 * B * (B : ℝ) ^ 2 * ((B * B + 1) * H₁ + 1) ≤
      2 * B * (B : ℝ) ^ 2 * (3 * B ^ 2 * H₁) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  nlinarith

private theorem coeff_abs_le_of_nat_deg_lem_10 {f : ℤ[X]} {k H : ℕ} (hf : f ≠ 0)
    (hk : f.natDegree ≤ k) (hH : ∀ i, |f.coeff i| ≤ (H : ℤ)) (i : ℕ) :
    |(integralNormalization f).coeff i| ≤ ((H ^ (k + 1) : ℕ) : ℤ) := by
  have h_le_hyp_1782 : (1 : ℤ) ≤ H := (Int.one_le_abs (leadingCoeff_ne_zero.2 hf)).trans (hH _)
  push_cast
  by_cases hi : i = f.natDegree
  · rw [hi, integralNormalization_coeff_natDegree hf, abs_one]
    exact one_le_pow₀ h_le_hyp_1782
  · rw [integralNormalization_coeff_ne_natDegree hi, abs_mul, abs_pow]
    calc |f.coeff i| * |f.leadingCoeff| ^ (f.natDegree - 1 - i)
        ≤ (H : ℤ) * (H : ℤ) ^ (f.natDegree - 1 - i) :=
          mul_le_mul (hH i) (pow_le_pow_left₀ (abs_nonneg _) (hH _) _) (by positivity)
            (by positivity)
      _ = (H : ℤ) ^ (f.natDegree - 1 - i + 1) := by ring
      _ ≤ (H : ℤ) ^ (k + 1) := pow_le_pow_right₀ h_le_hyp_1782 (by omega)

private def IsNcardCoeffNatDegLePred2 (k H : ℕ) : ℕ :=
  1 + 2 * ((k + 1) * H ^ (k + 1) + 1) + 12 * k ^ 12 * ((k + 1) * H ^ (k + 1) + 1) + 2 * H +
    4 * ((k + 1) * (2 ^ k * H ^ (k + 1) + k * ((k + 1) * H ^ (k + 1) + 1) + 1))

private theorem log_abs_le_of_ncard_coeff_lem {c : ℕ → ℕ} (hc : IsCoreArithmeticEqPred1934 c) {k H : ℕ}
    {f : ℤ[X]} (hk : f.natDegree ≤ k) (hH : ∀ i, |f.coeff i| ≤ (H : ℤ))
    (hf : 2 ≤ (f.rootSet ℂ).ncard) {x y : ℤ} {m : ℕ} (hm : 3 * k ^ 2 ≤ m) (hy : 2 ≤ |y|)
    (hxy : f.eval x = y ^ m) :
    Real.log (max |(x : ℝ)| 1) ≤
      (((∑ j ∈ Finset.range (k ^ 2 + 1), c j) * IsNcardCoeffNatDegLePred2 k H : ℕ) : ℝ) := by
  classical
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by rintro rfl; simp at hf
  obtain ⟨z₁, z₂, hz₁, hz₂, coeff_ne_zero_of_val_lem⟩ := (Set.one_lt_ncard_iff (rootSet_finite f ℂ)).1 hf
  rw [mem_rootSet] at hz₁ hz₂
  have ha0 : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 core_arithmetic_eq_zero_lem_46
  have h_mem_hyp_4096 : |f.leadingCoeff| ≤ (H : ℤ) := hH _
  have hn1 : 1 ≤ f.natDegree :=
    natDegree_pos_of_aeval_root core_arithmetic_eq_zero_lem_46 hz₁.2 (fun t ht => by simpa using ht)
  have schemes_curves_mem_lem_272 : 1 ≤ k := hn1.trans hk
  obtain ⟨g, hg⟩ : ∃ g, g = integralNormalization f := ⟨_, rfl⟩
  have hgm : g.Monic := hg ▸ monic_integralNormalization core_arithmetic_eq_zero_lem_46
  have h_nat_deg_le_hyp_24 : g.natDegree = f.natDegree := hg ▸ natDegree_eq_of_degree_eq degree_integralNormalization
  obtain ⟨N, hN⟩ : ∃ N, N = H ^ (k + 1) := ⟨_, rfl⟩
  have h_le_hyp_7400 : ∀ i, |g.coeff i| ≤ (N : ℤ) := fun i => by
    rw [hg, hN]; exact coeff_abs_le_of_nat_deg_lem_10 core_arithmetic_eq_zero_lem_46 hk hH i
  have hw : ∀ z : ℂ, aeval z f = 0 → aeval ((f.leadingCoeff : ℂ) * z) g = 0 := fun z hz => by
    rw [hg]; simpa using integralNormalization_aeval_eq_zero hz (fun t ht => by simpa using ht)
  have h_eq_hyp_5058 : (g.map (algebraMap ℤ ℚ)).Monic := hgm.map _
  have h_nat_deg_eq_hyp_18 : (g.map (algebraMap ℤ ℚ)).natDegree = f.natDegree := by
    rw [hgm.natDegree_map, h_nat_deg_le_hyp_24]
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (k + 1) * N + 1 := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by rw [hR]; have := (N.cast_nonneg : (0 : ℝ) ≤ N); nlinarith
  have h_step_hyp_40484 : coeffNatDegSumDef_6 (g.map (algebraMap ℤ ℚ)) + Real.log 2 ≤ R := by
    have h1 : coeffNatDegSumDef_6 (g.map (algebraMap ℤ ℚ)) ≤ (k + 1) * N := by
      unfold coeffNatDegSumDef_6
      refine (Finset.sum_le_sum (g := fun _ => (N : ℝ)) fun i _ => ?_).trans ?_
      · rw [coeff_map, eq_intCast]
        exact log_height_finrank_le_of_abs_lem_2 (h_le_hyp_7400 i)
      · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, h_nat_deg_eq_hyp_18]
        have : ((f.natDegree + 1 : ℕ) : ℝ) ≤ k + 1 := by exact_mod_cast Nat.succ_le_succ hk
        exact mul_le_mul_of_nonneg_right this (N.cast_nonneg)
    rw [hR]
    linarith [Real.log_two_lt_d9]
  have h_step_hyp_60892 : ∀ {K : Type} [Field K] [NumberField K] {ρ : K}, aeval ρ g = 0 → ht ρ ≤ R :=
    fun hρ => (log_le_lem_1480 h_eq_hyp_5058 (by rwa [aeval_map_algebraMap])).trans h_step_hyp_40484

  obtain ⟨L₁, _, _, inst₁, ρ₁, h_le_hyp_12318, h_mem_hyp_636, hn₁⟩ :=
    FinrankNatDegNatDegStruct (F := ℚ) (f := g.map (algebraMap ℤ ℚ)) (by omega)
  obtain rfl : inst₁ = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  obtain ⟨P₁, hP₁⟩ : ∃ P₁, P₁ = (g.map (algebraMap ℤ ℚ)).map (algebraMap ℚ L₁) := ⟨_, rfl⟩
  have h_ne_zero_hyp_1794 : P₁ ≠ 0 := hP₁ ▸ (h_eq_hyp_5058.map _).ne_zero
  obtain ⟨g', hg'⟩ : ∃ g', g' = P₁ /ₘ (X - C ρ₁) ^ P₁.rootMultiplicity ρ₁ := ⟨_, rfl⟩
  have hfac : (X - C ρ₁) ^ P₁.rootMultiplicity ρ₁ * g' = P₁ :=
    hg' ▸ pow_mul_divByMonic_rootMultiplicity_eq P₁ ρ₁
  have h_ne_zero_hyp_560 : g'.eval ρ₁ ≠ 0 := hg' ▸ eval_divByMonic_pow_rootMultiplicity_ne_zero ρ₁ h_ne_zero_hyp_1794
  have h_nat_deg_le_hyp_48 : g'.natDegree ≤ f.natDegree := by
    rw [hg', natDegree_divByMonic _ ((monic_X_sub_C ρ₁).pow _), hP₁, (h_eq_hyp_5058).natDegree_map,
      h_nat_deg_eq_hyp_18]
    omega
  have h_nat_deg_lt_hyp_24 : 0 < g'.natDegree := by
    by_contra h0
    obtain ⟨σ⟩ := (inferInstance : Nonempty (L₁ →+* ℂ))
    have hC := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos h0)
    have h_eq_hyp_5572 : g' ≠ 0 := by
      rintro h
      rw [h, mul_zero] at hfac
      exact h_ne_zero_hyp_1794 hfac.symm
    have h_cont_hyp_160 : σ (g'.coeff 0) ≠ 0 := by
      rw [_root_.map_ne_zero]
      intro h
      apply h_eq_hyp_5572
      rw [hC, h, C_0]
    have key : ∀ w : ℂ, aeval w g = 0 → w = σ ρ₁ := by
      intro w hw
      have h := congrArg (eval₂ σ w) hfac
      rw [hP₁, eval₂_map, eval₂_map,
        show (σ.comp (algebraMap ℚ L₁)).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℂ from
          RingHom.ext_int _ _, ← aeval_def, hw, hC, eval₂_mul, eval₂_pow, eval₂_sub, eval₂_X,
        eval₂_C, eval₂_C] at h
      exact sub_eq_zero.1 (pow_eq_zero_iff'.1 ((mul_eq_zero.1 h).resolve_right h_cont_hyp_160)).1
    exact coeff_ne_zero_of_val_lem (mul_left_cancel₀ (Int.cast_ne_zero.2 ha0 : (f.leadingCoeff : ℂ) ≠ 0)
      ((key _ (hw _ hz₁.2)).trans (key _ (hw _ hz₂.2)).symm))
  obtain ⟨L, _, _, _, ρ₂, h_le_hyp_13762, h_step_hyp_52454, hn₂⟩ := FinrankNatDegNatDegStruct (F := L₁) h_nat_deg_lt_hyp_24
  have : IsScalarTower ℚ L₁ L := IsScalarTower.of_algebraMap_eq fun q => by
    rw [eq_ratCast (algebraMap ℚ L), eq_ratCast (algebraMap ℚ L₁), map_ratCast]
  obtain ⟨E₁, h_step_hyp_23638⟩ : ∃ E₁, E₁ = algebraMap L₁ L ρ₁ := ⟨_, rfl⟩
  have h_step_hyp_12034 : aeval E₁ g = 0 := by
    rw [h_step_hyp_23638, aeval_algebraMap_apply, ← aeval_map_algebraMap ℚ, h_le_hyp_12318, map_zero]
  have h_step_hyp_3642 : aeval ρ₂ g = 0 := by
    rw [← aeval_map_algebraMap ℚ, ← aeval_map_algebraMap L₁, ← hP₁, ← hfac, map_mul, h_le_hyp_13762,
      mul_zero]
  have h_eq_hyp_9002 : E₁ ≠ ρ₂ := by
    intro h
    apply h_ne_zero_hyp_560
    have h' : aeval E₁ g' = 0 := h ▸ h_le_hyp_13762
    rw [h_step_hyp_23638, aeval_algebraMap_apply, coe_aeval_eq_eval] at h'
    exact (map_eq_zero _).mp h'
  have h_finrank_le_hyp_120 : finrank ℚ L ≤ k ^ 2 := by
    rw [← Module.finrank_mul_finrank ℚ L₁ L, sq]
    exact Nat.mul_le_mul ((hn₁.trans h_nat_deg_eq_hyp_18.le).trans hk) (hn₂.trans (h_nat_deg_le_hyp_48.trans hk))
  have h_step_hyp_35086 : IsIntegral ℤ E₁ := ⟨g, hgm, h_step_hyp_12034⟩
  have h_step_hyp_44080 : IsIntegral ℤ ρ₂ := ⟨g, hgm, h_step_hyp_3642⟩
  have h_le_hyp_15362 : ht E₁ ≤ R := h_step_hyp_60892 h_step_hyp_12034
  have h_le_hyp_3048 : ht ρ₂ ≤ R := h_step_hyp_60892 h_step_hyp_3642
  have hB1 : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ schemes_curves_mem_lem_272
  have h_zmod_hyp_30 : k ≤ k ^ 2 := Nat.le_self_pow two_ne_zero k
  have h_log_abs_hyp_8 : Real.log |(discr L₁ : ℝ)| ≤ 6 * ((k ^ 2 : ℕ) : ℝ) ^ 5 * R := by
    have h := combinatorics_graph_le_lem_1816 (B := k ^ 2) (n := finrank ℚ L₁) (abelianHeightsDef_568 := finrank ℚ ℚ) (((hn₁.trans h_nat_deg_eq_hyp_18.le).trans hk).trans h_zmod_hyp_30)
      (by rw [Module.finrank_self]; exact hB1) hB1 (discr_abs_le_lem_22 ℚ) (log_height_le_lem_88 _)
      (h_step_hyp_60892 (by rw [← aeval_map_algebraMap ℚ]; exact h_le_hyp_12318)) hR1 (artin_galois_eq_lem_9402 ℚ L₁ ρ₁ h_mem_hyp_636)
    simpa [NumberField.discr_rat] using h
  have hDL : Real.log |(discr L : ℝ)| ≤ 12 * (k : ℝ) ^ 12 * R := by
    have h := combinatorics_graph_le_lem_1816 (B := k ^ 2) (n := finrank L₁ L) (abelianHeightsDef_568 := finrank ℚ L₁) ((hn₂.trans (h_nat_deg_le_hyp_48.trans hk)).trans h_zmod_hyp_30)
      ((hn₁.trans h_nat_deg_eq_hyp_18.le).trans (hk.trans h_zmod_hyp_30)) hB1 (discr_abs_le_lem_22 L₁) (log_height_le_lem_88 _)
      h_le_hyp_3048 hR1 (artin_galois_eq_lem_9402 L₁ L ρ₂ h_step_hyp_52454)
    have hB : (1 : ℝ) ≤ ((k ^ 2 : ℕ) : ℝ) := by exact_mod_cast hB1
    have h5 : ((k ^ 2 : ℕ) : ℝ) ^ 5 * R ≤ ((k ^ 2 : ℕ) : ℝ) ^ 6 * R :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB (by norm_num)) (by linarith)
    have core_arithmetic_eq_lem_23628 : ((k ^ 2 : ℕ) : ℝ) ^ 6 = (k : ℝ) ^ 12 := by push_cast; ring
    have h7 := mul_le_mul_of_nonneg_left h_log_abs_hyp_8 (by positivity : (0 : ℝ) ≤ ((k ^ 2 : ℕ) : ℝ))
    nlinarith

  obtain ⟨p, hp⟩ : ∃ p, p = g.map (algebraMap ℤ L) := ⟨_, rfl⟩
  have hp0 : p ≠ 0 := hp ▸ (hgm.map _).ne_zero
  have hpdeg : p.natDegree = f.natDegree := by rw [hp, hgm.natDegree_map, h_nat_deg_le_hyp_24]
  have h_step_hyp_45388 : ∀ (v : HeightOneSpectrum (𝓞 L)) i, v.valuation L (p.coeff i) ≤ 1 := fun v i => by
    rw [hp, coeff_map, eq_intCast]
    exact val_le_of_prime_spectrum_lem_56 v _
  have hr_le : ∀ e : L, p.rootMultiplicity e ≤ k := fun e => by
    rw [← count_roots]
    exact ((Multiset.count_le_card _ _).trans (card_roots' p)).trans (hpdeg.le.trans hk)
  have hr_pos : ∀ e : L, aeval e g = 0 → 0 < p.rootMultiplicity e := fun e he =>
    (rootMultiplicity_pos hp0).2 (by rw [IsRoot, hp, eval_map_algebraMap, he])
  have val_fld_2864 : ∀ e : L, (taylor e p).coeff (p.rootMultiplicity e) ≠ 0 := fun e => by
    have h : (taylor e p).coeff (p.rootMultiplicity e) = (taylor e p).trailingCoeff := by
      rw [trailingCoeff, taylor_apply, rootMultiplicity_eq_natTrailingDegree]
    rw [h, trailingCoeff_nonzero_iff_nonzero, Ne, taylor_eq_zero]
    exact hp0
  have h_eq_hyp_1070 : ∀ {e : L}, ht e ≤ R →
      ht ((taylor e p).coeff (p.rootMultiplicity e)) ≤ (k + 1) * (2 ^ k * N + k * R + 1) :=
    fun he => hp ▸ coeff_le_of_nat_deg_lem_4 (h_nat_deg_le_hyp_24.le.trans hk) h_le_hyp_7400 he _
  set a : L := ((f.leadingCoeff : ℤ) : L) with ha
  have h_ne_zero_hyp_982 : a ≠ 0 := Int.cast_ne_zero.2 ha0
  set T₁ := (taylor E₁ p).coeff (p.rootMultiplicity E₁)
  set T₂ := (taylor ρ₂ p).coeff (p.rootMultiplicity ρ₂)
  set S := primeSpectrumFinPlaceValDef a ∪ primeSpectrumFinPlaceValDef T₁ ∪ primeSpectrumFinPlaceValDef T₂ with hS
  have haS : ∀ v ∉ S, v.valuation L a = 1 := fun v core_arithmetic_eq_lem_15176 => not_not.1 fun h =>
    core_arithmetic_eq_lem_15176 (Finset.mem_union_left _ (Finset.mem_union_left _ ((val_iff_of_prime_spectrum_lem_14 h_ne_zero_hyp_982).2 h)))
  have h_val_hyp_126 : ∀ v ∉ S, v.valuation L T₁ = 1 := fun v core_arithmetic_eq_lem_15176 => not_not.1 fun h =>
    core_arithmetic_eq_lem_15176 (Finset.mem_union_left _ (Finset.mem_union_right _ ((val_iff_of_prime_spectrum_lem_14 (val_fld_2864 E₁)).2 h)))
  have h_val_hyp_328 : ∀ v ∉ S, v.valuation L T₂ = 1 := fun v core_arithmetic_eq_lem_15176 => not_not.1 fun h =>
    core_arithmetic_eq_lem_15176 (Finset.mem_union_right _ ((val_iff_of_prime_spectrum_lem_14 (val_fld_2864 ρ₂)).2 h))
  have h_eq_hyp_4264 : primeSpectrumIdealNormIdealDef_10 S ≤ 2 * H + 4 * ((k + 1) * (2 ^ k * N + k * R + 1)) := by
    have core_arithmetic_eq_lem_23628 : ht a ≤ H := log_height_finrank_le_of_abs_lem_2 h_mem_hyp_4096
    linarith [witt_subspace_le_of_prime_spectrum_lem (primeSpectrumFinPlaceValDef a ∪ primeSpectrumFinPlaceValDef T₁) (primeSpectrumFinPlaceValDef T₂),
      witt_subspace_le_of_prime_spectrum_lem (primeSpectrumFinPlaceValDef a) (primeSpectrumFinPlaceValDef T₁), abs_le_lem_1994 a,
      abs_le_lem_1994 T₁, abs_le_lem_1994 T₂, h_eq_hyp_1070 h_le_hyp_15362, h_eq_hyp_1070 h_le_hyp_3048]
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy
  have hm0 : 0 < m := by nlinarith
  set z : L := ((f.leadingCoeff * x : ℤ) : L) with hz
  have hpz : p.eval z = a ^ (f.natDegree - 1) * ((y : ℤ) : L) ^ m := by
    have h := integralNormalization_eval₂_leadingCoeff_mul hn1 (algebraMap ℤ L) (x : L)
    rw [← hg, ← eval_map, ← hp, ← eval_map, eval_intCast_map, Int.cast_id, hxy] at h
    rw [hz, Int.cast_mul, ← eq_intCast (algebraMap ℤ L) f.leadingCoeff, h, eq_intCast,
      eq_intCast, Int.cast_pow]
  have h_ne_zero_hyp_1312 : p.eval z ≠ 0 := by
    rw [hpz]
    exact mul_ne_zero (pow_ne_zero _ h_ne_zero_hyp_982) (pow_ne_zero _ (Int.cast_ne_zero.2 hy0))
  have h_step_hyp_16570 : ∀ e : L, aeval e g = 0 → z ≠ e := fun e he h =>
    h_ne_zero_hyp_1312 (by rw [h, hp, eval_map_algebraMap, he])

  set K := p.rootMultiplicity E₁ * p.rootMultiplicity ρ₂
  have hK : 0 < K := Nat.mul_pos (hr_pos _ h_step_hyp_12034) (hr_pos _ h_step_hyp_3642)
  have h_le_hyp_5428 : 3 ≤ m / Nat.gcd m K := by
    have h_le_hyp_4358 : K ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul (hr_le _) (hr_le _)
    have h1 : 3 ≤ m / K := (Nat.le_div_iff_mul_le hK).2 (by nlinarith)
    exact h1.trans (Nat.div_le_div_left (Nat.gcd_le_right _ hK) (Nat.gcd_pos_of_pos_left _ hm0))
  have deriv_coeff_nat_deg_le_lem_6 : ∀ e : L, aeval e g = 0 → IsIntegral ℤ e → p.rootMultiplicity e ∣ K →
      (∀ v ∉ S, v.valuation L ((taylor e p).coeff (p.rootMultiplicity e)) = 1) →
      AbelianHeightsNs528 S (m / Nat.gcd m K) (z - e) := by
    intro e he h_eq_hyp_2712 hdvd hT
    apply combinatorics_graph_prop_of_prime_spectrum_val_lem
    intro v core_arithmetic_eq_lem_15176
    obtain ⟨α, β, hα, hαβ⟩ := matrix_linear_exists_lem_1418 v (h_step_hyp_45388 v) (val_le_of_prime_spectrum_lem_26 v h_eq_hyp_2712)
      (by rw [hz]; exact val_le_of_prime_spectrum_lem_56 v _) (haS v core_arithmetic_eq_lem_15176) (hT v core_arithmetic_eq_lem_15176)
      (Int.cast_ne_zero.2 hy0) (h_step_hyp_16570 e he) hpz
    obtain ⟨t, rfl⟩ := combinatorics_graph_dvd_lem_26 hdvd hm0 hαβ
    exact ⟨t, hα⟩
  have htwo := hc (finrank ℚ L) L rfl S (m / Nat.gcd m K) E₁ ρ₂ z h_le_hyp_5428 h_step_hyp_35086 h_step_hyp_44080 h_eq_hyp_9002
    (fun v _ => by rw [hz]; exact val_le_of_prime_spectrum_lem_56 v _) (h_step_hyp_16570 _ h_step_hyp_12034) (h_step_hyp_16570 _ h_step_hyp_3642)
    (deriv_coeff_nat_deg_le_lem_6 E₁ h_step_hyp_12034 h_step_hyp_35086 (dvd_mul_right _ _) h_val_hyp_126) (deriv_coeff_nat_deg_le_lem_6 ρ₂ h_step_hyp_3642 h_step_hyp_44080 (dvd_mul_left _ _) h_val_hyp_328)
  have hxz : Real.log (max |(x : ℝ)| 1) ≤ ht z := by
    rw [hz, log_abs_le_lem_132]
    refine Real.log_le_log (by positivity) (max_le_max ?_ le_rfl)
    push_cast
    rw [abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast Int.one_le_abs ha0)
  have hcd : (c (finrank ℚ L) : ℝ) ≤ ((∑ j ∈ Finset.range (k ^ 2 + 1), c j : ℕ) : ℝ) := by
    exact_mod_cast Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le h_finrank_le_hyp_120))
  have h_ne_zero_hyp_604 : 0 ≤ 1 + ht E₁ + ht ρ₂ + Real.log |(discr L : ℝ)| + primeSpectrumIdealNormIdealDef_10 S := by
    linarith [prime_spectrum_log_le_lem_4 S, discr_abs_le_lem_22 L, log_height_le_lem_88 E₁, log_height_le_lem_88 ρ₂]
  have hQ : 1 + ht E₁ + ht ρ₂ + Real.log |(discr L : ℝ)| + primeSpectrumIdealNormIdealDef_10 S ≤
      (IsNcardCoeffNatDegLePred2 k H : ℝ) := by
    have hW : (IsNcardCoeffNatDegLePred2 k H : ℝ) = 1 + 2 * R + 12 * (k : ℝ) ^ 12 * R + 2 * H +
        4 * ((k + 1) * (2 ^ k * N + k * R + 1)) := by
      rw [hR, hN]
      unfold IsNcardCoeffNatDegLePred2
      push_cast
      ring
    rw [hW]
    linarith
  calc Real.log (max |(x : ℝ)| 1) ≤ ht z := hxz
    _ ≤ _ := htwo
    _ ≤ ((∑ j ∈ Finset.range (k ^ 2 + 1), c j : ℕ) : ℝ) * (IsNcardCoeffNatDegLePred2 k H : ℝ) :=
      mul_le_mul hcd hQ h_ne_zero_hyp_604 (Nat.cast_nonneg _)
    _ = _ := by push_cast; ring

end Field

theorem combinatorics_graph_prop_lem_854 {c : ℕ → ℕ} (hc : IsCoreArithmeticEqPred1934 c) :
    IsCoreArithmeticEqPred246 (combinatoricsGraphDef_250 c) := by
  intro k H f hk hH hf x y m hy hxy
  show m ≤ 3 * k ^ 2 + 2 * ((k + 1) * H +
    k * ((∑ j ∈ Finset.range (k ^ 2 + 1), c j) * IsNcardCoeffNatDegLePred2 k H))
  rcases lt_or_ge m (3 * k ^ 2) with hm | hm
  · omega
  have diff_on_diff_exists_lem_8 := log_abs_le_of_ncard_coeff_lem hc hk hH hf hm hy hxy
  set W := (∑ j ∈ Finset.range (k ^ 2 + 1), c j) * IsNcardCoeffNatDegLePred2 k H
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by rintro rfl; simp at hf
  have h_le_hyp_1782 : (1 : ℝ) ≤ H := by
    exact_mod_cast (Int.one_le_abs (leadingCoeff_ne_zero.2 core_arithmetic_eq_zero_lem_46)).trans (hH _)
  set X := max |(x : ℝ)| 1
  have hX1 : 1 ≤ X := le_max_right _ _
  have hfx : |((f.eval x : ℤ) : ℝ)| ≤ (k + 1) * H * X ^ k := by
    rw [eval_eq_sum_range, Int.cast_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h_abs_hyp_36 : ∀ i ∈ Finset.range (f.natDegree + 1),
        |((f.coeff i * x ^ i : ℤ) : ℝ)| ≤ H * X ^ k := by
      intro i hi
      have hi' : i ≤ k := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)).trans hk
      push_cast
      rw [abs_mul, abs_pow]
      calc |(f.coeff i : ℝ)| * |(x : ℝ)| ^ i ≤ H * X ^ i :=
            mul_le_mul (by rw [← Int.cast_abs]; exact_mod_cast hH i)
              (pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) _) (by positivity)
              (by positivity)
        _ ≤ H * X ^ k := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX1 hi') (by positivity)
    refine (Finset.sum_le_sum h_abs_hyp_36).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h1 : ((f.natDegree + 1 : ℕ) : ℝ) ≤ k + 1 := by exact_mod_cast Nat.succ_le_succ hk
    calc ((f.natDegree + 1 : ℕ) : ℝ) * (H * X ^ k) ≤ (k + 1) * (H * X ^ k) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  have h_le_hyp_4158 : (2 : ℝ) ^ m ≤ |((f.eval x : ℤ) : ℝ)| := by
    rw [hxy]
    push_cast
    rw [abs_pow]
    exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hy) m
  have hpos : (0 : ℝ) < (k + 1) * H := by positivity
  have h_log_le_hyp_546 : (m : ℝ) * Real.log 2 ≤ Real.log ((k + 1) * H) + k * Real.log X := by
    rw [← Real.log_pow, ← Real.log_pow, ← Real.log_mul hpos.ne' (by positivity)]
    exact Real.log_le_log (by positivity) ((h_le_hyp_4158.trans hfx).trans_eq (by ring))
  have val_fld_1682 : Real.log ((k + 1) * H) ≤ (k + 1) * H :=
    (Real.log_le_sub_one_of_pos hpos).trans (by linarith)
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : (k : ℝ) * Real.log X ≤ k * W := mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (Nat.cast_nonneg _)
  have h_le_hyp_1738 : (m : ℝ) * (1 / 2) ≤ m * Real.log 2 :=
    mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg _)
  have : (m : ℝ) ≤ ((3 * k ^ 2 + 2 * ((k + 1) * H + k * W) : ℕ) : ℝ) := by
    push_cast
    have := sq_nonneg (k : ℝ)
    linarith
  exact_mod_cast this

end CoreArithmeticNs242
