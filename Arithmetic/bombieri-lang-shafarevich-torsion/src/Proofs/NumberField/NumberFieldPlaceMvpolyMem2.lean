module
public import Proofs.WittVector.WittIntermediateFieldNumberField
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceNeZero

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial NumberField Height Module aux_sym_10522

open aux_sym_5167.aux_sym_6953.AuxNs3523

private lemma place_sum_mem_of_number_field_lem_2 {K : Type} [Field K] [NumberField K] {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime) (f : FinitePlace K → ℝ) :
    ∑ᶠ (w : FinitePlace K) (_ : w ∈ aux_decl_551 K S), f w =
      ∑ w ∈ (of_prime_finset_lem_4 (K := K) hS).toFinset, f w :=
  finsum_mem_eq_finite_toFinset_sum f (of_prime_finset_lem_4 hS)

private lemma eq_of_number_field_prime_lem_3 {K : Type} [Field K] [NumberField K] {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime) {ι : Type} [Finite ι] {l : K} {x : ι → K} (hl : l ≠ 0)
    (hprim : ∀ q ∈ S, auxDef_5842 q (fun i => l * x i)) :
    placeLogFinsetDef_2 S l = -placeLogFinsetDef S x := by
  have key : ∀ w ∈ (of_prime_finset_lem_4 (K := K) hS).toFinset,
      Real.log (w l) = -Real.log (⨆ i, w (x i)) := by
    intro w hw
    obtain ⟨q, hq, hqw⟩ := (Set.Finite.mem_toFinset _).mp hw
    have h1 := i_sup_eq_of_place_lem_2 (hprim q hq) w hqw
    simp only [map_mul] at h1
    rw [← Real.mul_iSup_of_nonneg (apply_nonneg w l)] at h1
    have hpos : 0 < w l := FinitePlace.pos_iff.mpr hl
    have h2 : (⨆ i, w (x i)) = (w l)⁻¹ := eq_inv_of_mul_eq_one_right h1
    rw [h2, Real.log_inv, neg_neg]
  unfold placeLogFinsetDef_2 placeLogFinsetDef
  rw [place_sum_mem_of_number_field_lem_2 hS, place_sum_mem_of_number_field_lem_2 hS, Finset.sum_congr rfl key,
    Finset.sum_neg_distrib]

private lemma eq_of_number_field_prime_lem_2 {K : Type} [Field K] [NumberField K] {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime) {ι : Type} [Finite ι] {l G : K} {W : ι → K} (hl : l ≠ 0)
    (hG : G ≠ 0) (k : ℕ) (hprim : ∀ q ∈ S, auxDef_5842 q (fun i => l ^ k * W i / G)) :
    placeLogFinsetDef_2 S G = k * placeLogFinsetDef_2 S l + placeLogFinsetDef S W := by
  have key : ∀ w ∈ (of_prime_finset_lem_4 (K := K) hS).toFinset,
      Real.log (w G) = k * Real.log (w l) + Real.log (⨆ i, w (W i)) := by
    intro w hw
    obtain ⟨q, hq, hqw⟩ := (Set.Finite.mem_toFinset _).mp hw
    have h1 := i_sup_eq_of_place_lem_2 (hprim q hq) w hqw
    have h_step_15045 : 0 < w G := FinitePlace.pos_iff.mpr hG
    have aux_sym_2101 : 0 < w l := FinitePlace.pos_iff.mpr hl
    have h3 : ∀ i, w (l ^ k * W i / G) = (w l ^ k * (w G)⁻¹) * w (W i) := by
      intro i
      rw [map_div₀, map_mul, map_pow]
      ring
    simp only [h3] at h1
    rw [← Real.mul_iSup_of_nonneg (by positivity)] at h1
    have h4 : (⨆ i, w (W i)) = w G / w l ^ k := by
      field_simp at h1 ⊢
      linarith
    rw [h4, Real.log_div h_step_15045.ne' (by positivity), Real.log_pow]
    ring
  unfold placeLogFinsetDef_2 placeLogFinsetDef
  rw [place_sum_mem_of_number_field_lem_2 hS, place_sum_mem_of_number_field_lem_2 hS, place_sum_mem_of_number_field_lem_2 hS,
    Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.mul_sum]

private lemma place_finrank_le_of_number_field_lem_12 {K : Type} [Field K] [NumberField K] {ι : Type} [Finite ι] {G : K}
    {W : ι → K} {B : ℝ} (hG : G ≠ 0) (hb : ∀ v : InfinitePlace K, ∀ i, v (W i / G) ≤ Real.exp B)
    (hpos : ∀ v : InfinitePlace K, ∃ i, 0 < v (W i)) :
    placeLogISupDef W ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (v G) + B * finrank ℚ K := by
  have key : ∀ v : InfinitePlace K,
      (v.mult : ℝ) * Real.log (⨆ i, v (W i)) ≤ (v.mult : ℝ) * Real.log (v G) + v.mult * B := by
    intro v
    obtain ⟨i₀, hi₀⟩ := hpos v
    have h_step_15045 : 0 < v G := v.pos_iff.mpr hG
    have hbdd : BddAbove (Set.range fun i => v (W i)) := (Set.finite_range _).bddAbove
    have hsup : 0 < ⨆ i, v (W i) := lt_of_lt_of_le hi₀ (le_ciSup hbdd i₀)
    have hle : (⨆ i, v (W i)) ≤ v G * Real.exp B := by
      have : Nonempty ι := ⟨i₀⟩
      refine ciSup_le fun i => ?_
      have := hb v i
      rw [map_div₀, div_le_iff₀ h_step_15045] at this
      linarith
    have := Real.log_le_log hsup hle
    rw [Real.log_mul h_step_15045.ne' (Real.exp_pos B).ne', Real.log_exp] at this
    have hm : (0 : ℝ) ≤ v.mult := Nat.cast_nonneg _
    nlinarith
  unfold placeLogISupDef
  calc ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (⨆ i, v (W i))
      ≤ ∑ v : InfinitePlace K, ((v.mult : ℝ) * Real.log (v G) + v.mult * B) :=
        Finset.sum_le_sum fun v _ => key v
    _ = _ := by
      have aux_sym_4595 : (∑ v : InfinitePlace K, (v.mult : ℝ)) = finrank ℚ K := by
        exact_mod_cast InfinitePlace.sum_mult_eq
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, aux_sym_4595]
      ring

private lemma finrank_le_of_number_field_place_lem_4 {K : Type} [Field K] [NumberField K] {ι : Type} [Finite ι]
    {x : ι → K} {B : ℝ} (aux_sym_8976 : ∀ v : InfinitePlace K, ∃ i, Real.exp (-B) ≤ v (x i)) :
    -B * finrank ℚ K ≤ placeLogISupDef x := by
  have key : ∀ v : InfinitePlace K, (v.mult : ℝ) * -B ≤ (v.mult : ℝ) * Real.log (⨆ i, v (x i)) := by
    intro v
    obtain ⟨i₀, hi₀⟩ := aux_sym_8976 v
    have hbdd : BddAbove (Set.range fun i => v (x i)) := (Set.finite_range _).bddAbove
    have h1 : Real.exp (-B) ≤ ⨆ i, v (x i) := hi₀.trans (le_ciSup hbdd i₀)
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp] at h2
    exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  unfold placeLogISupDef
  have aux_sym_4595 : (∑ v : InfinitePlace K, (v.mult : ℝ)) = finrank ℚ K := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  calc -B * finrank ℚ K = ∑ v : InfinitePlace K, (v.mult : ℝ) * -B := by
        rw [← Finset.sum_mul, aux_sym_4595]
        ring
    _ ≤ _ := Finset.sum_le_sum fun v _ => key v

private lemma of_prime_finset_lem_6 {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {A A' P Q P' Q' R : ℚ}
    (hA : A ≠ 0) (hA' : A' ≠ 0) (hP : P ≠ 0) (hQ : Q ≠ 0) (hP' : P' ≠ 0) (hQ' : Q' ≠ 0)
    (hR : R ≠ 0) (a' k m₁ m₂ : ℕ) :
    logFinsetSumDef_5 S (A ^ a' * (P * Q) ^ k * R ^ m₁ / (A' ^ a' * (P' * Q') ^ k * R ^ m₂)) =
      a' * logFinsetSumDef_5 S A + k * (logFinsetSumDef_5 S P + logFinsetSumDef_5 S Q) + m₁ * logFinsetSumDef_5 S R -
        (a' * logFinsetSumDef_5 S A' + k * (logFinsetSumDef_5 S P' + logFinsetSumDef_5 S Q') + m₂ * logFinsetSumDef_5 S R) := by
  have hPQ := mul_ne_zero hP hQ
  have hPQ' := mul_ne_zero hP' hQ'
  rw [eq_of_prime_finset_lem_9 hS (by positivity) (by positivity), eq_of_prime_finset_lem_4 hS (by positivity) (by positivity),
    eq_of_prime_finset_lem_4 hS (by positivity) (by positivity), eq_of_prime_finset_lem_4 hS (by positivity) (by positivity),
    eq_of_prime_finset_lem_4 hS (by positivity) (by positivity), eq_of_prime_finset_lem_8 hS hA, eq_of_prime_finset_lem_8 hS hA',
    eq_of_prime_finset_lem_8 hS hPQ, eq_of_prime_finset_lem_8 hS hPQ', eq_of_prime_finset_lem_8 hS hR, eq_of_prime_finset_lem_8 hS hR, eq_of_prime_finset_lem_4 hS hP hQ,
    eq_of_prime_finset_lem_4 hS hP' hQ']

private lemma aux_le_lem_10608
    {a a' g e k m B ℓ d d₀ d' r ln hW hT δ aux_sym_3096 aux_sym_7646 h_step_37637 AuxNs5377 AuxNs4558 aux_sym_4831 h_step_49170 h_step_55584 X : ℝ}
    (ha : 0 ≤ a) (ha' : 0 ≤ a') (hg : 0 ≤ g) (he : 0 ≤ e) (hB : 0 ≤ B) (hℓ : 0 ≤ ℓ)
    (hd₀ : 0 < d₀) (hr : 1 ≤ r) (hdr : d' = d₀ * r) (h_step_14908 : d' ≤ d) (h_step_12340 : d₀ ≤ d) (hrd : r ≤ d)
    (hX : X = a' * ln + g * a * (aux_sym_3096 + aux_sym_7646) + (m - (a * (e - g * k) + 1)) * -(-aux_sym_4831) -
      (a' * h_step_49170 + g * a * (h_step_55584 + -(k * -aux_sym_4831 + AuxNs5377)) + m * -(-aux_sym_4831)))
    (hSC : -d₀ * B * d' ≤ aux_sym_3096) (h_step_25723 : h_step_37637 ≤ aux_sym_7646 + B * d') (h_step_19787 : hW = h_step_37637 + AuxNs5377)
    (h_step_8019 : r * hT = AuxNs4558 + aux_sym_4831) (hAx : -B * d' ≤ AuxNs4558) (h_step_4753 : h_step_49170 ≤ ℓ)
    (h_step_26116 : h_step_55584 ≤ r * (δ + 2 * ℓ)) :
    a' * ln + a * d' * (g * (hW / d') - e * (hT / d₀) - g * (δ / d₀)) - d' * (hT / d₀) -
      ((g * d * (d + 1) + e * d + d) * B + (2 * g * d + 1) * ℓ) * (a + a' + 1) ≤ X := by
  have hd' : 0 < d' := by
    rw [hdr]
    exact mul_pos hd₀ (by linarith)
  have aux_sym_6653 : 0 ≤ d := by linarith
  have h_step_54915 : 0 ≤ d₀ := hd₀.le
  have hr0 : 0 ≤ r := by linarith
  have h_step_25613 : 0 ≤ d' := hd'.le
  have hga : 0 ≤ g * a := by positivity
  have hae : 0 ≤ a * e + 1 := by positivity
  have aux_sym_918 := mul_le_mul_of_nonneg_left hSC hga
  have aux_sym_3199 : g * a * (hW - B * d') ≤ g * a * (aux_sym_7646 + AuxNs5377) := mul_le_mul_of_nonneg_left (by linarith) hga
  have aux_sym_7320 : (a * e + 1) * aux_sym_4831 ≤ (a * e + 1) * (r * hT + B * d') :=
    mul_le_mul_of_nonneg_left (by linarith) hae
  have aux_sym_2948 := mul_le_mul_of_nonneg_left h_step_4753 ha'
  have aux_sym_2651 := mul_le_mul_of_nonneg_left h_step_26116 hga
  have hL : a * d' * (g * (hW / d') - e * (hT / d₀) - g * (δ / d₀)) - d' * (hT / d₀) =
      a * g * hW - a * e * r * hT - a * g * r * δ - r * hT := by
    rw [hdr]
    field_simp
  have aux_sym_4884 : g * a * (d₀ * B * d') ≤ g * a * (d * B * d) := by gcongr
  have h_step_26786 : g * a * (B * d') ≤ g * a * (B * d) := by gcongr
  have aux_sym_6486 : (a * e + 1) * (B * d') ≤ (a * e + 1) * (B * d) := by gcongr
  have aux_sym_10036 : g * a * (r * (2 * ℓ)) ≤ g * a * (d * (2 * ℓ)) := by gcongr
  have aux_sym_10678 : 0 ≤ g * d * (d + 1) * B * (a' + 1) := by positivity
  have N2 : 0 ≤ e * d * B * (a' + 1) := by positivity
  have aux_sym_5246 : 0 ≤ d * B * (a + a') := by positivity
  have aux_sym_7669 : 0 ≤ 2 * g * d * ℓ * (a' + 1) := by positivity
  have aux_sym_5841 : 0 ≤ ℓ * (a + 1) := by positivity
  rw [hX]
  linarith [aux_sym_918, aux_sym_3199, aux_sym_7320, aux_sym_2948, aux_sym_2651, aux_sym_4884, h_step_26786, aux_sym_6486, aux_sym_10036, aux_sym_10678, N2, aux_sym_5246, aux_sym_7669, aux_sym_5841, hL]

private theorem finrank_log_le_of_number_field_lem_31 (𝒞 : Cone) (g e d : ℕ) (K C₀ : ℝ) (c₀ : ℕ) (a₀ : 𝒞.θ)
    (α : 𝒞.A) (a a' : ℕ)
    (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    (t : 𝒞.θ → L) (y : 𝒞.η → L') (D aux_sym_6401 : aux_sym_10522 𝒞 L L') (n aux_sym_3125 : ℤ) (S : Finset ℕ)
    (h_step_52168 : 𝒞.intermediateFieldNumberFieldFinrankDef_53 d K a₀ α t y) (hD : D.intermediateFieldAevalSumDef g t y)
    (h_step_46571 : D.ringHomComplexNormDef_10 C₀ t y) (hS : ∀ q ∈ S, q.Prime) (hout : D.finsetDef_191 S n t y)
    (hn : 0 < n) (h_step_48966 : aux_sym_6401.intermediateFieldAevalSumDef g t y) (hprim : aux_sym_6401.finsetDef_449 S c₀ t y) (hnS : 0 < aux_sym_3125)
    (aux_sym_1515 : ∀ q ∈ S, padicValInt q aux_sym_3125 ≤ padicValNat q c₀) :
    (a' : ℝ) * Real.log n + a * finrank ℚ L' * (g * (logHeight
        (fun f => aeval (𝒞.aux_sym_1161 t y) (𝒞.W f)) / finrank ℚ L') - e * numberFieldFinrankDef_40 t -
        g * (Real.log |(discr L : ℝ)| / finrank ℚ L)) - finrank ℚ L' * numberFieldFinrankDef_40 t -
        (((g * d * (d + 1) + e * d + d : ℕ) : ℝ) * |C₀| +
          ((2 * g * d + 1 : ℕ) : ℝ) * Real.log (c₀ + 1)) * (a + a' + 1) ≤
      Real.log (finsetProdDef_21 S (algHomNormDef D aux_sym_6401 n aux_sym_3125 g e a a').num) := by
  have : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  obtain ⟨h_step_12493, -, -, -, aux_sym_9449, ⟨f₀, hf₀⟩, -⟩ := h_step_52168
  obtain ⟨-, h_step_26235, hDs, h_step_30293, -⟩ := hD
  obtain ⟨-, h_step_39421, h_step_54115, h_step_50900, -⟩ := h_step_48966
  obtain ⟨-, -, -, h_step_579, h_step_14152, h_step_52838, -⟩ := h_step_46571
  obtain ⟨h_step_420, -, h_step_231⟩ := hprim
  have hB : 0 ≤ |C₀| := abs_nonneg C₀
  have h_step_42233 : Real.exp (-|C₀|) ≤ Real.exp (-C₀) :=
    Real.exp_le_exp.mpr (neg_le_neg (le_abs_self C₀))
  have h_step_27064 : Real.exp C₀ ≤ Real.exp |C₀| := Real.exp_le_exp.mpr (le_abs_self C₀)
  have hℓ : 0 ≤ Real.log ((c₀ : ℝ) + 1) :=
    Real.log_nonneg (by have := c₀.cast_nonneg (α := ℝ); linarith)
  have hd₀ : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hr1 : (1 : ℝ) ≤ finrank L L' := by exact_mod_cast Module.finrank_pos
  have h_step_47138 : (1 : ℝ) ≤ finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hdr : (finrank ℚ L' : ℝ) = finrank ℚ L * finrank L L' := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ L L').symm
  have h_step_14908 : (finrank ℚ L' : ℝ) ≤ d := by exact_mod_cast h_step_12493
  have h_step_12340 : (finrank ℚ L : ℝ) ≤ d := by nlinarith
  have hrd : (finrank L L' : ℝ) ≤ d := by nlinarith
  have aux_sym_4595 : (∑ v : InfinitePlace L', (v.mult : ℝ)) = finrank ℚ L' := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have h_step_10858 :
      algebraMap L L' (Polynomial.aeval D.aux_sym_5344 (Polynomial.derivative (minpoly ℚ D.aux_sym_5344))) ≠ 0 :=
    (map_ne_zero _).mpr (aeval_ne_zero_lem_30 _)
  have h_step_39594 :
      algebraMap L L' (Polynomial.aeval aux_sym_6401.aux_sym_5344 (Polynomial.derivative (minpoly ℚ aux_sym_6401.aux_sym_5344))) ≠ 0 :=
    (map_ne_zero _).mpr (aeval_ne_zero_lem_30 _)
  have h_step_24673 : algebraMap L L' (aux_sym_6401.s / D.s) ≠ 0 := (map_ne_zero _).mpr (div_ne_zero h_step_54115 hDs)
  have aux_sym_2202 : ∀ (E : aux_sym_10522 𝒞 L L') (i : 𝒞.θ),
      E.aux_sym_296 t y (Sum.inl i) = algebraMap L L' (E.s * t i) := fun _ _ => rfl
  have hW : ∀ (E : aux_sym_10522 𝒞 L L') (f : 𝒞.Φ), aeval (E.aux_sym_296 t y) (𝒞.W f) =
      algebraMap L L' E.s ^ 𝒞.k₁ * aeval (𝒞.aux_sym_1161 t y) (𝒞.W f) :=
    fun E f => alg_hom_aeval_lem_7 𝒞 E.s t y f
  have hsS : algebraMap L L' aux_sym_6401.s = algebraMap L L' (aux_sym_6401.s / D.s) * algebraMap L L' D.s := by
    rw [← map_mul, div_mul_cancel₀ _ hDs]
  have hxS : (fun i => aux_sym_6401.aux_sym_296 t y (Sum.inl i)) =
      fun i => algebraMap L L' (aux_sym_6401.s / D.s) * D.aux_sym_296 t y (Sum.inl i) := by
    funext i
    rw [aux_sym_2202, aux_sym_2202, map_mul, map_mul, hsS, mul_assoc]
  have h_step_1926 : aux_sym_6401.omega t y = fun f =>
      algebraMap L L' (aux_sym_6401.s / D.s) ^ 𝒞.k₁ * aeval (D.aux_sym_296 t y) (𝒞.W f) / aux_sym_6401.G := by
    funext f
    simp only [aux_sym_10522.omega]
    rw [hW, hW, hsS, mul_pow, mul_assoc]
  have aux_sym_6910 : placeLogFinsetDef_2 S (algebraMap L L' (aux_sym_6401.s / D.s)) =
      -placeLogFinsetDef S (fun i => D.aux_sym_296 t y (Sum.inl i)) :=
    eq_of_number_field_prime_lem_3 hS h_step_24673 fun q hq => by
      have := (h_step_231 q hq).1
      rw [hxS] at this
      exact this
  have h_step_39906 : placeLogFinsetDef_2 S aux_sym_6401.G = 𝒞.k₁ * placeLogFinsetDef_2 S (algebraMap L L' (aux_sym_6401.s / D.s)) +
      placeLogFinsetDef S (fun f => aeval (D.aux_sym_296 t y) (𝒞.W f)) :=
    eq_of_number_field_prime_lem_2 hS h_step_24673 h_step_50900 𝒞.k₁ fun q hq => by
      have := (h_step_231 q hq).2.2.2
      rw [h_step_1926] at this
      exact this
  have h_step_56086 : ∀ w : FinitePlace L', w ∉ aux_decl_551 L' S →
      ∃ q, q.Prime ∧ q ∉ S ∧ (q : 𝓞 L') ∈ w.maximalIdeal.asIdeal := by
    intro w hw
    obtain ⟨q, hq, hqw⟩ := prime_mem_of_place_lem w
    exact ⟨q, hq, fun h_step_32101 => hw ⟨q, h_step_32101, hqw⟩, hqw⟩
  have h_step_12057 : ∀ w : FinitePlace L', w ∉ aux_decl_551 L' S →
      w (algebraMap L L' (Polynomial.aeval D.aux_sym_5344 (Polynomial.derivative (minpoly ℚ D.aux_sym_5344)))) = 1 := by
    intro w hw
    obtain ⟨q, hq, h_step_32101, hqw⟩ := h_step_56086 w hw
    exact (aux_iff_lem_1706 w _).mpr ((hout.2 q hq h_step_32101).1 w.maximalIdeal hqw).1
  have h_step_51226 : ∀ w : FinitePlace L', w ∉ aux_decl_551 L' S → w D.G = 1 := by
    intro w hw
    obtain ⟨q, hq, h_step_32101, hqw⟩ := h_step_56086 w hw
    exact (aux_iff_lem_1706 w _).mpr ((hout.2 q hq h_step_32101).1 w.maximalIdeal hqw).2
  have h_step_37263 : ∀ w : FinitePlace L', w ∉ aux_decl_551 L' S →
      ⨆ i, w (D.aux_sym_296 t y (Sum.inl i)) = 1 := by
    intro w hw
    obtain ⟨q, hq, h_step_32101, hqw⟩ := h_step_56086 w hw
    exact i_sup_eq_of_place_lem_2 (hout.2 q hq h_step_32101).2.1 w hqw
  have h_step_39991 : ∀ w : FinitePlace L', w ∉ aux_decl_551 L' S →
      ⨆ f, w (aeval (D.aux_sym_296 t y) (𝒞.W f)) = 1 := by
    intro w hw
    obtain ⟨q, hq, h_step_32101, hqw⟩ := h_step_56086 w hw
    exact i_sup_eq_of_place_lem_2 (hout.2 q hq h_step_32101).2.2.2 w hqw
  have h_step_47230 : (fun i => D.aux_sym_296 t y (Sum.inl i)) ≠ 0 := by
    intro h
    have := congrFun h a₀
    simp [aux_sym_2202, hDs, aux_sym_9449] at this
  have h_step_40732 : (fun f => aeval (D.aux_sym_296 t y) (𝒞.W f)) ≠ 0 := by
    intro h
    have := congrFun h f₀
    simp [hW, hDs, hf₀] at this
  have hhx : logHeight (fun i => D.aux_sym_296 t y (Sum.inl i)) = finrank L L' * logHeight t := by
    simp only [aux_sym_2202]
    exact finrank_alg_hom_eq_lem_12 hDs t
  have h_step_10539 : logHeight (fun f => aeval (D.aux_sym_296 t y) (𝒞.W f)) =
      logHeight (fun f => aeval (𝒞.aux_sym_1161 t y) (𝒞.W f)) := by
    have : (fun f => aeval (D.aux_sym_296 t y) (𝒞.W f)) =
        (algebraMap L L' D.s ^ 𝒞.k₁) • (fun f => aeval (𝒞.aux_sym_1161 t y) (𝒞.W f)) := by
      funext f
      rw [hW]
      rfl
    rw [this, logHeight_smul_eq_logHeight _ (pow_ne_zero _ ((map_ne_zero _).mpr hDs))]
  have h_step_8019 := eq_of_place_prime_lem_3 hS h_step_47230 h_step_37263
  have h_step_19787 := eq_of_place_prime_lem_3 hS h_step_40732 h_step_39991
  have h_step_13798 : ∀ (v : InfinitePlace L') (z : L'), v z = ‖v.embedding z‖ :=
    fun v z => (InfinitePlace.norm_embedding_eq v z).symm
  have h_step_20588 : -|C₀| * finrank ℚ L' ≤ placeLogISupDef (fun i => D.aux_sym_296 t y (Sum.inl i)) :=
    finrank_le_of_number_field_place_lem_4 fun v => by
      obtain ⟨i, hi⟩ := (h_step_14152 v.embedding).1
      exact ⟨i, by rw [h_step_13798]; exact h_step_42233.trans hi⟩
  have h_step_22219 : placeLogISupDef (fun f => aeval (D.aux_sym_296 t y) (𝒞.W f)) ≤
      ∑ v : InfinitePlace L', (v.mult : ℝ) * Real.log (v D.G) + |C₀| * finrank ℚ L' := by
    refine place_finrank_le_of_number_field_lem_12 h_step_30293 (fun v f => ?_) (fun v => ?_)
    · rw [h_step_13798]
      exact ((h_step_52838 v.embedding).2 f).trans h_step_27064
    · obtain ⟨f, hf⟩ := (h_step_52838 v.embedding).1
      refine ⟨f, ?_⟩
      have h1 : 0 < v (D.omega t y f) := by
        rw [h_step_13798]
        exact lt_of_lt_of_le (Real.exp_pos _) hf
      simp only [aux_sym_10522.omega, map_div₀] at h1
      by_contra hle
      have h0 : v (aeval (D.aux_sym_296 t y) (𝒞.W f)) = 0 :=
        le_antisymm (not_lt.mp hle) (apply_nonneg _ _)
      rw [h0, zero_div] at h1
      exact lt_irrefl _ h1
  have h_step_14596 : ∀ φ ψ : L →+* ℂ, φ ≠ ψ → Real.exp (-|C₀|) ≤ ‖φ D.aux_sym_5344 - ψ D.aux_sym_5344‖ :=
    fun φ ψ h => h_step_42233.trans (h_step_579 φ ψ h)
  have h_step_22150 : -(finrank ℚ L : ℝ) * |C₀| * finrank ℚ L' ≤ ∑ v : InfinitePlace L', (v.mult : ℝ) *
      Real.log (v (algebraMap L L'
        (Polynomial.aeval D.aux_sym_5344 (Polynomial.derivative (minpoly ℚ D.aux_sym_5344))))) := by
    calc -(finrank ℚ L : ℝ) * |C₀| * finrank ℚ L' =
          ∑ v : InfinitePlace L', (v.mult : ℝ) * (-(finrank ℚ L : ℝ) * |C₀|) := by
          rw [← Finset.sum_mul, aux_sym_4595]
          ring
      _ ≤ _ := Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
          (poly_finrank_le_of_intermediate_field_lem_3 hB h_step_26235 h_step_14596 v) (Nat.cast_nonneg _)
  have h_step_31914 := norm_eq_of_prime_finset_lem hS h_step_10858
  rw [place_log_eq_of_prime_lem hS h_step_10858 h_step_12057, neg_neg] at h_step_31914
  have h_step_50748 := norm_eq_of_prime_finset_lem hS h_step_30293
  rw [place_log_eq_of_prime_lem hS h_step_30293 h_step_51226, neg_neg] at h_step_50748
  have h_step_20339 := poly_finrank_le_of_intermediate_field_lem_5 (L' := L') hS h_step_39421 h_step_420
  have h_step_38441 := norm_eq_of_prime_finset_lem hS h_step_50900
  have h_step_12207 := norm_eq_of_prime_finset_lem hS h_step_24673
  have hon := log_eq_of_prime_finset_lem hS hn hout.1
  have h_step_32258 := log_le_of_prime_finset_lem_3 hS hnS aux_sym_1515
  have h_step_48205 := of_prime_finset_lem_6 hS (A := (n : ℚ)) (A' := (aux_sym_3125 : ℚ)) (by exact_mod_cast hn.ne')
    (by exact_mod_cast hnS.ne') (Algebra.norm_ne_zero_iff.mpr h_step_10858)
    (Algebra.norm_ne_zero_iff.mpr h_step_30293) (Algebra.norm_ne_zero_iff.mpr h_step_39594)
    (Algebra.norm_ne_zero_iff.mpr h_step_50900) (Algebra.norm_ne_zero_iff.mpr h_step_24673) a' (g * a)
    (-(auxDef_7992 (𝒞 := 𝒞) g e a)).toNat (auxDef_7992 (𝒞 := 𝒞) g e a).toNat
  have hX : algHomNormDef D aux_sym_6401 n aux_sym_3125 g e a a' = (n : ℚ) ^ a' * (Algebra.norm ℚ
      (algebraMap L L' (Polynomial.aeval D.aux_sym_5344 (Polynomial.derivative (minpoly ℚ D.aux_sym_5344)))) *
      Algebra.norm ℚ D.G) ^ (g * a) * Algebra.norm ℚ (algebraMap L L' (aux_sym_6401.s / D.s)) ^
      (-(auxDef_7992 (𝒞 := 𝒞) g e a)).toNat / ((aux_sym_3125 : ℚ) ^ a' * (Algebra.norm ℚ
      (algebraMap L L' (Polynomial.aeval aux_sym_6401.aux_sym_5344 (Polynomial.derivative (minpoly ℚ aux_sym_6401.aux_sym_5344)))) *
      Algebra.norm ℚ aux_sym_6401.G) ^ (g * a) * Algebra.norm ℚ (algebraMap L L' (aux_sym_6401.s / D.s)) ^
      (auxDef_7992 (𝒞 := 𝒞) g e a).toNat) := by
    simp only [algHomNormDef, aux_sym_10522.polyAlgHomNormDef_2, map_mul]
  rw [← hX] at h_step_48205
  have h_step_54353 : algHomNormDef D aux_sym_6401 n aux_sym_3125 g e a a' ≠ 0 := by
    rw [hX]
    have := (Algebra.norm_ne_zero_iff (R := ℚ)).mpr h_step_10858
    have := (Algebra.norm_ne_zero_iff (R := ℚ)).mpr h_step_30293
    have := (Algebra.norm_ne_zero_iff (R := ℚ)).mpr h_step_39594
    have := (Algebra.norm_ne_zero_iff (R := ℚ)).mpr h_step_50900
    have := (Algebra.norm_ne_zero_iff (R := ℚ)).mpr h_step_24673
    have : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    have : (aux_sym_3125 : ℚ) ≠ 0 := by exact_mod_cast hnS.ne'
    positivity
  have hu := log_le_of_prime_finset_lem_2 hS h_step_54353
  have hm : (((-(auxDef_7992 (𝒞 := 𝒞) g e a)).toNat : ℕ) : ℝ) =
      (((auxDef_7992 (𝒞 := 𝒞) g e a).toNat : ℕ) : ℝ) - (a * ((e : ℝ) - g * 𝒞.k₁) + 1) := by
    generalize hw : auxDef_7992 (𝒞 := 𝒞) g e a = w
    have h_step_25227 : (w : ℝ) = a * ((e : ℝ) - g * 𝒞.k₁) + 1 := by
      rw [← hw, auxDef_7992]
      push_cast
      ring
    have h := Int.toNat_sub_toNat_neg (-w)
    rw [neg_neg] at h
    have h' : (((-w).toNat : ℕ) : ℝ) - ((w.toNat : ℕ) : ℝ) = -(w : ℝ) := by exact_mod_cast h
    linarith
  rw [hm, Nat.cast_mul, hon, h_step_38441, h_step_39906, h_step_12207, aux_sym_6910, h_step_31914, h_step_50748] at h_step_48205
  refine le_trans ?_ hu
  push_cast
  exact aux_le_lem_10608 (Nat.cast_nonneg a) (Nat.cast_nonneg a') (Nat.cast_nonneg g)
    (Nat.cast_nonneg e) hB hℓ hd₀ hr1 hdr h_step_14908 h_step_12340 hrd h_step_48205 h_step_22150 h_step_22219 (h_step_10539.symm.trans h_step_19787)
    (hhx.symm.trans h_step_8019) h_step_20588 h_step_32258 h_step_20339


def auxDef_6656 (N c₀ : ℕ) : ℕ := (N * N * (N + 1) + N * N + N) * N + (2 * N * N + 1) * c₀

theorem computable_lem_399 : Primrec₂ auxDef_6656 := by
  have hN : Primrec fun x : ℕ × ℕ => x.1 := Primrec.fst
  have hc : Primrec fun x : ℕ × ℕ => x.2 := Primrec.snd
  have hNN : Primrec fun x : ℕ × ℕ => x.1 * x.1 := Primrec.nat_mul.comp hN hN
  have h1 : Primrec fun x : ℕ × ℕ => x.1 * x.1 * (x.1 + 1) :=
    Primrec.nat_mul.comp hNN (Primrec.nat_add.comp hN (Primrec.const 1))
  have h2 : Primrec fun x : ℕ × ℕ => (x.1 * x.1 * (x.1 + 1) + x.1 * x.1 + x.1) * x.1 :=
    Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.nat_add.comp h1 hNN) hN) hN
  have h3 : Primrec fun x : ℕ × ℕ => (2 * x.1 * x.1 + 1) * x.2 :=
    Primrec.nat_mul.comp (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) hN) hN) (Primrec.const 1)) hc
  exact Primrec.nat_add.comp h2 h3

private lemma log_le_lem_191 {N g e d C₀ c₀ : ℕ} (hg : g ≤ N) (he : e ≤ N)
    (hd : d ≤ N) (hC₀ : C₀ ≤ N) :
    ((g * d * (d + 1) + e * d + d : ℕ) : ℝ) * |(C₀ : ℝ)| +
        ((2 * g * d + 1 : ℕ) : ℝ) * Real.log (c₀ + 1) ≤ auxDef_6656 N c₀ := by
  have aux_sym_5417 : Real.log ((c₀ : ℝ) + 1) ≤ c₀ := by
    have := Real.log_le_sub_one_of_pos (x := (c₀ : ℝ) + 1) (by positivity)
    linarith
  have h_step_46413 : 0 ≤ Real.log ((c₀ : ℝ) + 1) :=
    Real.log_nonneg (by have := c₀.cast_nonneg (α := ℝ); linarith)
  have hA : g * d * (d + 1) + e * d + d ≤ N * N * (N + 1) + N * N + N := by gcongr
  have hB : 2 * g * d + 1 ≤ 2 * N * N + 1 := by gcongr
  have hA' : ((g * d * (d + 1) + e * d + d : ℕ) : ℝ) ≤ ((N * N * (N + 1) + N * N + N : ℕ) : ℝ) := by
    exact_mod_cast hA
  have hB' : ((2 * g * d + 1 : ℕ) : ℝ) ≤ ((2 * N * N + 1 : ℕ) : ℝ) := by exact_mod_cast hB
  have hC' : (C₀ : ℝ) ≤ N := by exact_mod_cast hC₀
  rw [abs_of_nonneg (Nat.cast_nonneg C₀)]
  unfold auxDef_6656
  push_cast at hA' hB' ⊢
  have h1 := mul_le_mul hA' hC' (Nat.cast_nonneg _) (by positivity)
  have h2 := mul_le_mul hB' aux_sym_5417 h_step_46413 (by positivity)
  linarith

theorem aux_lem_22973 : computableDef_108 := by
  refine ⟨auxDef_6656, computable_lem_399.to_comp, ?_⟩
  intro 𝒞 N g e d K C₀ c₀ a₀ α _ hg he hd _ hC₀ a a' _ L L' _ _ _ _ _ t y D aux_sym_6401 n aux_sym_3125 S h_step_52168 hD
    h_step_46571 hS hout hn h_step_48966 hprim hnS aux_sym_1515
  refine le_trans ?_ (finrank_log_le_of_number_field_lem_31 𝒞 g e d K C₀ c₀ a₀ α a a' L L' t y D aux_sym_6401 n aux_sym_3125 S h_step_52168
    hD h_step_46571 hS hout hn h_step_48966 hprim hnS aux_sym_1515)
  have hle := log_le_lem_191 (c₀ := c₀) hg he hd hC₀
  have hpos : (0 : ℝ) ≤ a + a' + 1 := by positivity
  have := mul_le_mul_of_nonneg_right hle hpos
  linarith

end aux_sym_5167.aux_sym_6953
