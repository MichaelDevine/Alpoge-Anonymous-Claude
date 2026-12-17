module
public import Proofs.Measure.MeasureIntegralIntermediateField

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs1508

open IsDedekindDomain NumberField

theorem of_number_field_lem_36 {L L' L'' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Field L''] [NumberField L''] [Algebra L L'] [Algebra L' L''] [Algebra L L'']
    [IsScalarTower L L' L''] {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')}
    {w'' : HeightOneSpectrum (𝓞 L'')} (h : IsAbovePlaceInternal w w') (h' : IsAbovePlaceInternal w' w'') :
    IsAbovePlaceInternal w w'' := by
  intro c
  rw [IsScalarTower.algebraMap_apply L L' L'' c]
  exact (h' _).trans (h c)

theorem alg_hom_iff_lem_13 {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')}
    (h : IsAbovePlaceInternal w w') (x : L) :
    w'.valuation L' (algebraMap L L' x) ≤ 1 ↔ w.valuation L x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  have hx' : algebraMap L L' x ≠ 0 := by simpa using hx
  rw [← not_lt, ← not_lt, Valuation.one_lt_val_iff _ hx, Valuation.one_lt_val_iff _ hx',
    ← map_inv₀]
  exact not_congr (h x⁻¹)

theorem alg_hom_eq_of_number_field_exp_lem {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')}
    (h : IsAbovePlaceInternal w w') {π : L} (hπ : w.valuation L π = WithZero.exp (-1 : ℤ)) (x : L) :
    aux_sym_3788 w' (algebraMap L L' x) = aux_sym_3788 w x * aux_sym_3788 w' (algebraMap L L' π) := by
  by_cases hx : x = 0
  · simp [hx, aux_sym_3788]
  have aux_sym_5293 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  set n := aux_sym_3788 w x with hn
  have hwx : w.valuation L x = WithZero.exp (-n) := by
    rw [hn, aux_sym_3788, neg_neg, WithZero.exp_log]
    exact (Valuation.ne_zero_iff _).2 hx
  have h_step_19500 : w.valuation L (π ^ n) = WithZero.exp (-n) := by
    rw [map_zpow₀, hπ, ← WithZero.exp_zsmul]
    congr 1
    simp
  set u := x / π ^ n with hu
  have hwu : w.valuation L u = 1 := by
    rw [hu, map_div₀, hwx, h_step_19500, div_self WithZero.exp_ne_zero]
  have hle : w'.valuation L' (algebraMap L L' u) ≤ 1 :=
    (alg_hom_iff_lem_13 h u).2 hwu.le
  have hnlt : ¬ w'.valuation L' (algebraMap L L' u) < 1 := by
    rw [h u, hwu]
    exact lt_irrefl 1
  have hu1 : w'.valuation L' (algebraMap L L' u) = 1 := le_antisymm hle (not_lt.1 hnlt)
  have h_step_54247 : x = u * π ^ n := by rw [hu, div_mul_cancel₀ _ (zpow_ne_zero _ aux_sym_5293)]
  have aux_sym_6589 : w'.valuation L' (algebraMap L L' x) = (w'.valuation L' (algebraMap L L' π)) ^ n := by
    rw [h_step_54247, map_mul, map_zpow₀, map_mul, hu1, one_mul, map_zpow₀]
  rw [aux_sym_3788, aux_sym_6589, WithZero.log_zpow, aux_sym_3788, smul_eq_mul]
  ring

theorem alg_hom_of_number_field_lem_4 {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')}
    (h : IsAbovePlaceInternal w w') (x z : L) :
    aux_sym_3788 w' (algebraMap L L' x) * aux_sym_3788 w z =
      aux_sym_3788 w x * aux_sym_3788 w' (algebraMap L L' z) := by
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer L
  rw [alg_hom_eq_of_number_field_exp_lem h hπ x, alg_hom_eq_of_number_field_exp_lem h hπ z]
  ring

theorem aux_sym_9262 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (x : L) :
    Real.log (FinitePlace.mk w x) = -(aux_sym_3788 w x : ℝ) * Real.log (Ideal.absNorm w.asIdeal) := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding']
  by_cases hx : x = 0
  · subst hx; simp [aux_sym_3788]
  · have aux_sym_6589 : w.valuation L x ≠ 0 := by simpa using hx
    obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.mp aux_sym_6589
    have ha' : ((a : Multiplicative ℤ) :      WithZero (Multiplicative ℤ)) ≠ 0 := WithZero.coe_ne_zero
    rw [aux_sym_3788, ← ha, WithZeroMulInt.toNNReal_neg_apply _ ha']
    simp [Real.log_zpow]
    exact Or.inl rfl

theorem ideal_ne_zero_of_number_field_lem {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) :
    ((Ideal.absNorm w.asIdeal : ℕ) : L) ≠ 0 ∧
      w.valuation L ((Ideal.absNorm w.asIdeal : ℕ) : L) < 1 := by
  refine ⟨Nat.cast_ne_zero.mpr (by have := NumberField.HeightOneSpectrum.one_lt_absNorm w; omega), ?_⟩
  have h := (w.valuation_lt_one_iff_mem (K := L) ((Ideal.absNorm w.asIdeal : ℕ) : 𝓞 L)).mpr
    (Ideal.absNorm_mem _)
  simpa using h

theorem prime_lt_of_number_field_lem_2 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) : ∃ l : ℕ, l.Prime ∧ w.valuation L (l : L) < 1 := by
  have hN := Ideal.absNorm_mem w.asIdeal
  have aux_sym_6804 : Ideal.absNorm w.asIdeal ≠ 0 := by have := NumberField.HeightOneSpectrum.one_lt_absNorm w; omega
  rw [← Nat.prod_primeFactorsList aux_sym_6804, Nat.cast_list_prod, ← Multiset.prod_coe] at hN
  obtain ⟨z, hz, hzw⟩ := (w.isPrime.multiset_prod_mem_iff_exists_mem _).1 hN
  rw [Multiset.mem_coe, List.mem_map] at hz
  obtain ⟨p, hp, rfl⟩ := hz
  refine ⟨p, Nat.prime_of_mem_primeFactorsList hp, ?_⟩
  have h := (w.valuation_lt_one_iff_mem (K := L) (p : 𝓞 L)).mpr hzw
  simpa using h

theorem lt_of_prime_lem_4 (g δ l : ℕ) (hl : l.Prime) :
    l ^ (if δ < l then 0 else g * (2 * padicValNat l δ.factorial + 2)) ∣
      δ.factorial ^ (4 * g) := by
  split_ifs with h
  · simp
  · have hl' : l ≤ δ := by omega
    have := Fact.mk hl
    have aux_sym_6589 : 1 ≤ padicValNat l δ.factorial :=
      one_le_padicValNat_of_dvd (Nat.factorial_pos δ).ne' (Nat.dvd_factorial hl.pos hl')
    calc l ^ (g * (2 * padicValNat l δ.factorial + 2))
          ∣ l ^ (padicValNat l δ.factorial * (4 * g)) := pow_dvd_pow l (by nlinarith)
      _ = (l ^ padicValNat l δ.factorial) ^ (4 * g) := by rw [pow_mul]
      _ ∣ δ.factorial ^ (4 * g) := pow_dvd_pow_of_dvd pow_padicValNat_dvd _

theorem place_i_sup_ne_zero_of_number_field_lem {L : Type} [Field L] [NumberField L] {ι : Type}
    [Fintype ι] (w : HeightOneSpectrum (𝓞 L)) (y : ι → L) (hy : y ≠ 0) :
    ∃ b, y b ≠ 0 ∧ (⨆ c, FinitePlace.mk w (y c)) = FinitePlace.mk w (y b) ∧
      ∀ c, w.valuation L (y c / y b) ≤ 1 := by
  obtain ⟨c₀, hc₀⟩ : ∃ c, y c ≠ 0 := by
    by_contra! h; exact hy (funext h)
  have : Nonempty ι := ⟨c₀⟩
  obtain ⟨b, hb⟩ := Finite.exists_max fun c => FinitePlace.mk w (y c)
  have key : ∀ z : L, FinitePlace.mk w z ≤ 1 ↔ w.valuation L z ≤ 1 := by
    intro z
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', ← NNReal.coe_one, NNReal.coe_le_coe]
    exact WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)
  have hpos : 0 < FinitePlace.mk w (y b) :=
    lt_of_lt_of_le (FinitePlace.pos_iff.mpr hc₀) (hb c₀)
  have hyb : y b ≠ 0 := FinitePlace.pos_iff.mp hpos
  refine ⟨b, hyb, le_antisymm (ciSup_le hb)
    (le_ciSup (f := fun c => FinitePlace.mk w (y c)) (Finite.bddAbove_range _) b), fun c => ?_⟩
  rw [← key, map_div₀]
  exact (div_le_one hpos).mpr (hb c)

theorem aux_eq_lem_4844 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_3788 w (x * y) = aux_sym_3788 w x + aux_sym_3788 w y := by
  unfold aux_sym_3788
  rw [map_mul, WithZero.log_mul ((map_ne_zero _).2 hx) ((map_ne_zero _).2 hy)]
  ring

theorem eq_of_number_field_lem_15 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_3788 w (x / y) = aux_sym_3788 w x - aux_sym_3788 w y := by
  unfold aux_sym_3788
  rw [map_div₀, WithZero.log_div ((map_ne_zero _).2 hx) ((map_ne_zero _).2 hy)]
  ring

theorem iff_of_number_field_lem_9 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) {x : L} (hx : x ≠ 0) :
    0 ≤ aux_sym_3788 w x ↔ w.valuation L x ≤ 1 := by
  unfold aux_sym_3788
  rw [neg_nonneg, WithZero.log_le_iff_le_exp ((map_ne_zero _).2 hx), WithZero.exp_zero]

theorem aux_iff_lem_2070 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) {x : L} (hx : x ≠ 0) :
    0 < aux_sym_3788 w x ↔ w.valuation L x < 1 := by
  unfold aux_sym_3788
  rw [neg_pos, WithZero.log_lt_iff_lt_exp ((map_ne_zero _).2 hx), WithZero.exp_zero]

theorem le_of_number_field_lem_88 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) {n : ℕ} (hn : (n : L) ≠ 0) : 0 ≤ aux_sym_3788 w (n : L) := by
  rw [iff_of_number_field_lem_9 w hn]
  have := w.valuation_le_one (K := L) (n : 𝓞 L)
  simpa using this

theorem place_log_le_of_number_field_lem_5 {L L'' : Type} [Field L] [NumberField L] [Field L'']
    [NumberField L''] [Algebra L L''] {w : HeightOneSpectrum (𝓞 L)}
    {w'' : HeightOneSpectrum (𝓞 L'')} (h : IsAbovePlaceInternal w w'') (a yb : L) (c : L'')
    (lE N₁ P : ℕ) (ha : a ≠ 0) (hyb : yb ≠ 0) (hc : c ≠ 0) (h_step_3645 : lE ≠ 0) (hN₁ : N₁ ≠ 0)
    (hP : P ≠ 0) (hdvd : lE * N₁ ∣ P)
    (hint : w''.valuation L'' (algebraMap L L'' ((lE : L) * N₁ * a) /
      (c * algebraMap L L'' (yb ^ 2))) ≤ 1) :
    Real.log (FinitePlace.mk w a) - 2 * Real.log (FinitePlace.mk w yb) +
      Real.log (FinitePlace.mk w (P : L)) ≤ normalizedLogAbs_2 w w'' c := by
  obtain ⟨q, hq⟩ := hdvd
  have aux_sym_2439 : q ≠ 0 := by rintro rfl; simp at hq; exact hP hq
  have h_step_48436 : (lE : L) ≠ 0 := Nat.cast_ne_zero.2 h_step_3645
  have h_step_29524 : (N₁ : L) ≠ 0 := Nat.cast_ne_zero.2 hN₁
  have h_step_960 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_2439
  obtain ⟨aux_sym_6804, h_step_42741⟩ := ideal_ne_zero_of_number_field_lem w
  set N := Ideal.absNorm w.asIdeal with h_step_50861
  have hNN : N ≠ 0 := fun h0 => aux_sym_6804 (by rw [h0]; simp)
  have h_step_3412 : N ≠ 1 := fun h1 => by rw [h1] at h_step_42741; simp at h_step_42741
  have hN1 : 1 < N := by omega
  have h_step_33088 : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN1)
  have h_step_25438 : 0 < aux_sym_3788 w (N : L) := (aux_iff_lem_2070 w aux_sym_6804).2 h_step_42741
  have h_step_50436 : algebraMap L L'' (N : L) ≠ 0 := (map_ne_zero _).2 aux_sym_6804
  have h_step_10478 : 0 < aux_sym_3788 w'' (algebraMap L L'' (N : L)) := by
    rw [aux_iff_lem_2070 w'' h_step_50436]
    exact (h _).2 h_step_42741
  have hnum : (lE : L) * N₁ * a ≠ 0 := mul_ne_zero (mul_ne_zero h_step_48436 h_step_29524) ha
  have hden : c * algebraMap L L'' (yb ^ 2) ≠ 0 :=
    mul_ne_zero hc ((map_ne_zero _).2 (pow_ne_zero _ hyb))
  have hι : algebraMap L L'' ((lE : L) * N₁ * a) ≠ 0 := (map_ne_zero _).2 hnum
  have h0 := (iff_of_number_field_lem_9 w'' (div_ne_zero hι hden)).2 hint
  rw [eq_of_number_field_lem_15 w'' hι hden, aux_eq_lem_4844 w'' hc ((map_ne_zero _).2 (pow_ne_zero _ hyb))]
    at h0
  have p1 := alg_hom_of_number_field_lem_4 h ((lE : L) * N₁ * a) (N : L)
  have p2 := alg_hom_of_number_field_lem_4 h (yb ^ 2) (N : L)
  rw [aux_eq_lem_4844 w (mul_ne_zero h_step_48436 h_step_29524) ha, aux_eq_lem_4844 w h_step_48436 h_step_29524] at p1
  have hy2 : aux_sym_3788 w (yb ^ 2) = 2 * aux_sym_3788 w yb := by
    rw [pow_two, aux_eq_lem_4844 w hyb hyb]; ring
  rw [hy2] at p2
  have hP' : aux_sym_3788 w (P : L) = aux_sym_3788 w (lE : L) + aux_sym_3788 w (N₁ : L) +
      aux_sym_3788 w (q : L) := by
    rw [hq]; push_cast
    rw [aux_eq_lem_4844 w (mul_ne_zero h_step_48436 h_step_29524) h_step_960, aux_eq_lem_4844 w h_step_48436 h_step_29524]
  have h_step_49821 := le_of_number_field_lem_88 w h_step_960
  have hPL : (P : L) ≠ 0 := Nat.cast_ne_zero.2 hP
  rw [aux_sym_9262, aux_sym_9262, aux_sym_9262, hP']
  unfold normalizedLogAbs_2
  rw [← h_step_50861]
  set A := aux_sym_3788 w'' (algebraMap L L'' ((lE : L) * N₁ * a))
  set B := aux_sym_3788 w'' (algebraMap L L'' (yb ^ 2))
  set aux_sym_2428 := aux_sym_3788 w'' c
  set e := aux_sym_3788 w'' (algebraMap L L'' (N : L))
  set o := aux_sym_3788 w (N : L)
  have key : (aux_sym_2428 : ℝ) * o / e ≤ aux_sym_3788 w (lE : L) + aux_sym_3788 w (N₁ : L) +
      aux_sym_3788 w (q : L) + aux_sym_3788 w a - 2 * aux_sym_3788 w yb := by
    have he : (0 : ℝ) < e := by exact_mod_cast h_step_10478
    rw [div_le_iff₀ he]
    have h_step_51736 : (aux_sym_2428 : ℝ) ≤ A - B := by exact_mod_cast (by linarith : aux_sym_2428 ≤ A - B)
    have ho : (0 : ℝ) ≤ o := by exact_mod_cast h_step_25438.le
    have p1' : (A : ℝ) * o = (aux_sym_3788 w (lE : L) + aux_sym_3788 w (N₁ : L) +
        aux_sym_3788 w a) * e := by exact_mod_cast p1
    have p2' : (B : ℝ) * o = (2 * aux_sym_3788 w yb) * e := by exact_mod_cast p2
    have hq' : (0 : ℝ) ≤ aux_sym_3788 w (q : L) := by exact_mod_cast h_step_49821
    nlinarith
  have := mul_le_mul_of_nonneg_right key h_step_33088.le
  push_cast
  nlinarith

end aux_sym_5167.aux_sym_6953.AuxNs1508
