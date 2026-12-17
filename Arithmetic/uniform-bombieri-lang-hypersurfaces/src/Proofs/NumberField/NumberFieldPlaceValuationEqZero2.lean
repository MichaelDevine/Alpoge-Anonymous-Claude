module
public import Proofs.NumberField.NumberFieldFinrankIdeal19

@[expose] public section

namespace AuxNs599

open NumberField IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]

variable (v : HeightOneSpectrum (𝓞 F))

theorem aux_eq_zero_lem_1383 : aux_sym_7900 v (0 : F) = 0 := by
  simp [aux_sym_7900]

theorem aux_iff_lem_1383 {x : F} (hx : x ≠ 0) : aux_sym_7900 v x ≠ 0 ↔ v.valuation F x ≠ 1 := by
  have aux_sym_6589 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  unfold aux_sym_7900
  rw [ne_eq, neg_eq_zero, not_iff_not]
  constructor
  · intro h
    rw [← WithZero.exp_log aux_sym_6589, h, WithZero.exp_zero]
  · intro h
    rw [h, WithZero.log_one]

theorem aux_eq_lem_4329 {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_7900 v (x * y) = aux_sym_7900 v x + aux_sym_7900 v y := by
  unfold aux_sym_7900
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy),
    neg_add]

theorem aux_eq_zero_lem_673 {n m k : ℕ} (hn : (n : 𝓞 F) ∉ v.asIdeal) (hm : m ∣ n ^ k) :
    aux_sym_7900 v (m : F) = 0 := by
  have hm' : (m : 𝓞 F) ∉ v.asIdeal := by
    intro h
    have hdvd : (m : 𝓞 F) ∣ (n : 𝓞 F) ^ k := by
      rw [← Nat.cast_pow]
      exact Nat.cast_dvd_cast hm
    exact hn (v.isPrime.mem_of_pow_mem k (Ideal.mem_of_dvd _ hdvd h))
  unfold aux_sym_7900
  rw [← map_natCast (algebraMap (𝓞 F) F) m, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_one_iff.2 hm', WithZero.log_one, neg_zero]

theorem aux_le_lem_2333 {n : ℕ} (aux_sym_1930 : n ≠ 0) (hn : (n : 𝓞 F) ∈ v.asIdeal) :
    1 ≤ aux_sym_7900 v (n : F) := by
  have h_step_8984 : (n : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_1930
  have hlt : v.intValuation (n : 𝓞 F) < 1 := (v.intValuation_lt_one_iff_mem _).2 hn
  have aux_sym_8036 : v.intValuation (n : 𝓞 F) ≠ 0 := v.intValuation_ne_zero _ h_step_8984
  have aux_sym_5417 : WithZero.log (v.intValuation (n : 𝓞 F)) < 0 :=
    (WithZero.log_lt_iff_lt_exp aux_sym_8036).2 (by rwa [WithZero.exp_zero])
  unfold aux_sym_7900
  rw [← map_natCast (algebraMap (𝓞 F) F) n, HeightOneSpectrum.valuation_of_algebraMap]
  omega

theorem aux_eq_lem_10368 {x : F} (hx : aux_sym_7900 v x < 0) : aux_sym_7900 v (x - 1) = aux_sym_7900 v x := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp [aux_sym_7900] at hx
  have aux_sym_6589 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx0
  have hgt : 1 < v.valuation F x := by
    have h0 : (0 : ℤ) < WithZero.log (v.valuation F x) := by
      unfold aux_sym_7900 at hx
      omega
    simpa using (WithZero.lt_log_iff_exp_lt aux_sym_6589).1 h0
  unfold aux_sym_7900
  rw [Valuation.map_sub_eq_of_lt_left _ (by rwa [map_one])]

theorem aux_eq_zero_lem_428 {x : F} (hx : 0 < aux_sym_7900 v x) : aux_sym_7900 v (x - 1) = 0 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp [aux_sym_7900] at hx
  have aux_sym_6589 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx0
  have hlt : v.valuation F x < 1 := by
    have h0 : WithZero.log (v.valuation F x) < (0 : ℤ) := by
      unfold aux_sym_7900 at hx
      omega
    simpa using (WithZero.log_lt_iff_lt_exp aux_sym_6589).1 h0
  unfold aux_sym_7900
  rw [Valuation.map_sub_eq_of_lt_right _ (by rwa [map_one]), map_one, WithZero.log_one,
    neg_zero]

theorem aux_le_lem_8710 {x : F} (hx : 0 ≤ aux_sym_7900 v x) : 0 ≤ aux_sym_7900 v (x - 1) := by
  have hle : v.valuation F x ≤ 1 := by
    have h0 : WithZero.log (v.valuation F x) ≤ (0 : ℤ) := by
      unfold aux_sym_7900 at hx
      omega
    simpa using WithZero.le_exp_of_log_le h0
  have hle' : v.valuation F (x - 1) ≤ 1 :=
    Valuation.map_sub_le _ hle (by rw [map_one])
  unfold aux_sym_7900
  rw [Left.nonneg_neg_iff]
  obtain h | h := eq_or_ne (v.valuation F (x - 1)) 0
  · rw [h, WithZero.log_zero]
  · exact (WithZero.log_le_iff_le_exp h).2 (by simpa using hle')

theorem place_ideal_eq_lem_6 {x : F} (hx : x ≠ 0) :
    FinitePlace.mk v x = (Ideal.absNorm v.asIdeal : ℝ) ^ (-aux_sym_7900 v x) := by
  have aux_sym_6589 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ aux_sym_6589,
    WithZero.toAdd_unzero_eq_log aux_sym_6589]
  simp [aux_sym_7900]

end AuxNs599
