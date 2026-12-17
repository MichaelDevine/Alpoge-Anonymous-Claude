module

public import Proofs.Weierstrass.WeierstrassPolyPowerSeries3
public import Proofs.Polynomial.PolyAlgHomFinsetNeZero

@[expose] public section

namespace AuxNs3019

open scoped PowerSeries Polynomial

variable {K : Type} [Field K]

private noncomputable def auxDef_8480 (K : Type) [Field K] (P : K⟦X⟧[X]) : K⟦X⟧[X] :=
  PolynomialModule.equivPolynomialSelf ((PowerSeries.derivative (R := K)).mapCoeffs P)

private theorem power_series_coeff_eq_lem_2 (P : K⟦X⟧[X]) (n : ℕ) :
    (auxDef_8480 K P).coeff n = PowerSeries.derivative (R := K) (P.coeff n) :=
  rfl

private theorem eq_of_power_series_lem_5 (P Q : K⟦X⟧[X]) :
    auxDef_8480 K (P + Q) = auxDef_8480 K P + auxDef_8480 K Q := by
  ext n
  simp only [Polynomial.coeff_add, power_series_coeff_eq_lem_2, map_add]

private theorem eq_of_power_series_lem_12 (P Q : K⟦X⟧[X]) :
    auxDef_8480 K (P - Q) = auxDef_8480 K P - auxDef_8480 K Q := by
  ext n
  simp only [Polynomial.coeff_sub, power_series_coeff_eq_lem_2, map_sub]

private theorem eq_of_power_series_lem_11 (P Q : K⟦X⟧[X]) :
    auxDef_8480 K (P * Q) = P * auxDef_8480 K Q + Q * auxDef_8480 K P := by
  simp only [auxDef_8480, Derivation.leibniz, map_add, LinearEquiv.map_smul, smul_eq_mul]

private theorem aux_eq_lem_6497 (a : K⟦X⟧) :
    auxDef_8480 K (Polynomial.C a) = Polynomial.C (PowerSeries.derivative (R := K) a) := by
  ext n
  rw [power_series_coeff_eq_lem_2, Polynomial.coeff_C, Polynomial.coeff_C]
  split_ifs <;> simp

private theorem aux_eq_zero_lem_1600 : auxDef_8480 K (Polynomial.X : K⟦X⟧[X]) = 0 := by
  ext n
  rw [power_series_coeff_eq_lem_2, Polynomial.coeff_X]
  split_ifs <;> simp

private theorem poly_of_power_series_lem_2 (P : K⟦X⟧[X]) :
    auxDef_8480 K (Polynomial.derivative P) =
      Polynomial.derivative (auxDef_8480 K P) := by
  ext n
  rw [power_series_coeff_eq_lem_2, Polynomial.coeff_derivative, Polynomial.coeff_derivative,
    power_series_coeff_eq_lem_2]
  have h : ((n : K⟦X⟧) + 1) = ((n + 1 : ℕ) : K⟦X⟧) := by push_cast; ring
  rw [h, Derivation.leibniz, Derivation.map_natCast, smul_zero, zero_add, smul_eq_mul, mul_comm]

private noncomputable def laurentRingHomDef_2 (K : Type) [Field K] :
    K⟦X⟧[X] →+* RatFunc (LaurentSeries K) :=
  (algebraMap (LaurentSeries K)[X] (RatFunc (LaurentSeries K))).comp
    (Polynomial.mapRingHom (HahnSeries.ofPowerSeries ℤ K))

private theorem aux_sym_4156 : Function.Injective (laurentRingHomDef_2 K) :=
  (IsFractionRing.injective (LaurentSeries K)[X] (RatFunc (LaurentSeries K))).comp
    (Polynomial.map_injective _ HahnSeries.ofPowerSeries_injective)

private theorem ne_zero_of_power_series_lem {P : K⟦X⟧[X]} (hP : P ≠ 0) : laurentRingHomDef_2 K P ≠ 0 := by
  rw [Ne, ← map_zero (laurentRingHomDef_2 K)]
  exact fun h => hP (aux_sym_4156 h)

private theorem poly_eq_lem_71 : laurentRingHomDef_2 K Polynomial.X = RatFunc.X := by
  simp [laurentRingHomDef_2, RatFunc.algebraMap_X]

private theorem poly_laurent_eq_of_power_series_lem (a : K⟦X⟧) :
    laurentRingHomDef_2 K (Polynomial.C a) = RatFunc.C (HahnSeries.ofPowerSeries ℤ K a) := by
  simp [laurentRingHomDef_2, RatFunc.algebraMap_C]

private theorem poly_of_power_series_lem (n q : K⟦X⟧[X]) (hq : q ≠ 0) :
    polyAlgHomDef_15 (laurentRingHomDef_2 K n / laurentRingHomDef_2 K q) =
      laurentRingHomDef_2 K (Polynomial.derivative n * q - n * Polynomial.derivative q) /
        laurentRingHomDef_2 K q ^ 2 := by
  have hq' : q.map (HahnSeries.ofPowerSeries ℤ K) ≠ 0 :=
    (Polynomial.map_ne_zero_iff HahnSeries.ofPowerSeries_injective).mpr hq
  have h := poly_alg_hom_lem_11 (n.map (HahnSeries.ofPowerSeries ℤ K))
    (q.map (HahnSeries.ofPowerSeries ℤ K)) hq'
  simp only [Polynomial.derivative_map] at h
  simp only [laurentRingHomDef_2, RingHom.comp_apply, Polynomial.coe_mapRingHom, map_sub, map_mul]
  exact h

private theorem sum_prod_eq_of_finset_lem_29 {F : Type} [Field F] (s : Finset ℕ) (u v : ℕ → F)
    (aux_sym_6589 : ∀ k ∈ s, v k ≠ 0) :
    ∑ k ∈ s, u k / v k = (∑ k ∈ s, u k * ∏ j ∈ s.erase k, v j) / ∏ k ∈ s, v k := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hP : ∏ j ∈ s.erase k, v j ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj => aux_sym_6589 j (Finset.mem_of_mem_erase hj)
  rw [← Finset.mul_prod_erase s v hk, mul_div_mul_right _ _ hP]

private noncomputable def polyPowerSeriesFinsetDef_2 (p : ℕ) (x : ℕ → K⟦X⟧) : K⟦X⟧[X] :=
  ∏ k ∈ Finset.Ico 1 p, (Polynomial.X - Polynomial.C (x k)) ^ 2

private noncomputable def polyPowerSeriesFinsetDef (A B : K⟦X⟧) (p : ℕ) (x : ℕ → K⟦X⟧) : K⟦X⟧[X] :=
  ∑ k ∈ Finset.Ico 1 p,
    (Polynomial.C (3 * x k ^ 2 + A) * (Polynomial.X - Polynomial.C (x k)) +
        Polynomial.C (2 * (x k ^ 3 + A * x k + B))) *
      ∏ j ∈ (Finset.Ico 1 p).erase k, (Polynomial.X - Polynomial.C (x j)) ^ 2

private theorem poly_laurent_of_power_series_lem_2 (A B : K⟦X⟧) (p : ℕ) (x : ℕ → K⟦X⟧) :
    laurentRingHomDef_2 K (Polynomial.X * polyPowerSeriesFinsetDef_2 p x + polyPowerSeriesFinsetDef A B p x) /
        laurentRingHomDef_2 K (polyPowerSeriesFinsetDef_2 p x) =
      finsetSumDef_109 (HahnSeries.ofPowerSeries ℤ K A) (HahnSeries.ofPowerSeries ℤ K B) p
        (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) := by
  have he : ∀ k, laurentRingHomDef_2 K (Polynomial.X - Polynomial.C (x k)) =
      RatFunc.X - RatFunc.C (HahnSeries.ofPowerSeries ℤ K (x k)) := by
    intro k
    rw [map_sub, poly_eq_lem_71, poly_laurent_eq_of_power_series_lem]
  have aux_sym_8036 : ∀ k, RatFunc.X - RatFunc.C (HahnSeries.ofPowerSeries ℤ K (x k)) ≠ 0 := by
    intro k
    rw [← he]
    exact ne_zero_of_power_series_lem (Polynomial.X_sub_C_ne_zero _)
  have hQ : laurentRingHomDef_2 K (polyPowerSeriesFinsetDef_2 p x) ≠ 0 := by
    rw [polyPowerSeriesFinsetDef_2, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => by rw [map_pow, he]; exact pow_ne_zero 2 (aux_sym_8036 k)
  unfold finsetSumDef_109
  rw [map_add, add_div, map_mul, mul_div_assoc, div_self hQ, mul_one, poly_eq_lem_71]
  congr 1
  have h_step_12338 : ∀ k ∈ Finset.Ico 1 p,
      RatFunc.C (3 * HahnSeries.ofPowerSeries ℤ K (x k) ^ 2 + HahnSeries.ofPowerSeries ℤ K A) /
          (RatFunc.X - RatFunc.C (HahnSeries.ofPowerSeries ℤ K (x k))) +
        2 * RatFunc.C (HahnSeries.ofPowerSeries ℤ K (x k) ^ 3 +
            HahnSeries.ofPowerSeries ℤ K A * HahnSeries.ofPowerSeries ℤ K (x k) +
              HahnSeries.ofPowerSeries ℤ K B) /
          (RatFunc.X - RatFunc.C (HahnSeries.ofPowerSeries ℤ K (x k))) ^ 2 =
      laurentRingHomDef_2 K (Polynomial.C (3 * x k ^ 2 + A) * (Polynomial.X - Polynomial.C (x k)) +
          Polynomial.C (2 * (x k ^ 3 + A * x k + B))) /
        laurentRingHomDef_2 K ((Polynomial.X - Polynomial.C (x k)) ^ 2) := by
    intro k _
    have h1 := aux_sym_8036 k
    simp only [map_add, map_mul, map_pow, map_sub, poly_laurent_eq_of_power_series_lem, poly_eq_lem_71, map_ofNat] at h1 ⊢
    field_simp
  rw [Finset.sum_congr rfl h_step_12338, sum_prod_eq_of_finset_lem_29 _ _ _ fun k _ => ne_zero_of_power_series_lem
    (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero _)), polyPowerSeriesFinsetDef, polyPowerSeriesFinsetDef_2, map_sum, map_prod]
  simp only [map_mul, map_prod]

private theorem poly_of_power_series_lem_4 (p : ℕ) (x : ℕ → K⟦X⟧) : (polyPowerSeriesFinsetDef_2 p x).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun k _ => (Polynomial.monic_X_sub_C (x k)).pow 2

private theorem poly_card_eq_of_power_series_lem (s : Finset ℕ) (x : ℕ → K⟦X⟧) :
    (∏ j ∈ s, (Polynomial.X - Polynomial.C (x j)) ^ 2).natDegree = 2 * s.card := by
  rw [Polynomial.natDegree_prod_of_monic _ _ fun k _ => (Polynomial.monic_X_sub_C (x k)).pow 2]
  simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, Finset.sum_const,
    smul_eq_mul]
  ring

private theorem poly_finset_le_of_power_series_lem (A B : K⟦X⟧) (p : ℕ) (x : ℕ → K⟦X⟧) :
    (polyPowerSeriesFinsetDef A B p x).natDegree ≤ 2 * (Finset.Ico 1 p).card - 1 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  have hc := Finset.card_erase_of_mem hk
  have hpos : 0 < (Finset.Ico 1 p).card := Finset.card_pos.mpr ⟨k, hk⟩
  have h1 : (Polynomial.C (3 * x k ^ 2 + A) * (Polynomial.X - Polynomial.C (x k)) +
      Polynomial.C (2 * (x k ^ 3 + A * x k + B))).natDegree ≤ 1 := by
    compute_degree
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [poly_card_eq_of_power_series_lem, hc]
  omega

private theorem poly_ne_zero_of_power_series_lem (A B : K⟦X⟧) (p : ℕ) (x : ℕ → K⟦X⟧) :
    Polynomial.derivative (Polynomial.X * polyPowerSeriesFinsetDef_2 p x + polyPowerSeriesFinsetDef A B p x) *
        polyPowerSeriesFinsetDef_2 p x -
      (Polynomial.X * polyPowerSeriesFinsetDef_2 p x + polyPowerSeriesFinsetDef A B p x) *
        Polynomial.derivative (polyPowerSeriesFinsetDef_2 p x) ≠ 0 := by
  have h_step_16576 : (polyPowerSeriesFinsetDef_2 p x).Monic := poly_of_power_series_lem_4 p x
  have aux_sym_8921 : (polyPowerSeriesFinsetDef_2 p x).natDegree = 2 * (Finset.Ico 1 p).card :=
    poly_card_eq_of_power_series_lem _ x
  have htail := poly_finset_le_of_power_series_lem A B p x
  set Q := polyPowerSeriesFinsetDef_2 p x with hQ
  set M := polyPowerSeriesFinsetDef A B p x with hM
  have hW : Polynomial.derivative (Polynomial.X * Q + M) * Q -
        (Polynomial.X * Q + M) * Polynomial.derivative Q =
      Q ^ 2 + (Polynomial.derivative M * Q - M * Polynomial.derivative Q) := by
    simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_X]
    ring
  rw [hW]
  intro h0
  have h1 : (Q ^ 2).coeff (2 * Q.natDegree) = 1 := by
    have h := (h_step_16576.pow 2).coeff_natDegree
    rwa [h_step_16576.natDegree_pow 2] at h
  have h2 : (Polynomial.derivative M * Q - M * Polynomial.derivative Q).coeff
      (2 * Q.natDegree) = 0 := by
    rcases Nat.eq_zero_or_pos (Finset.Ico 1 p).card with hs | hs
    · have aux_sym_7333 : M = 0 := by
        rw [hM, polyPowerSeriesFinsetDef, Finset.card_eq_zero.mp hs, Finset.sum_empty]
      simp [aux_sym_7333]
    · apply Polynomial.coeff_eq_zero_of_natDegree_lt
      refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · refine Polynomial.natDegree_mul_le.trans_lt ?_
        have := Polynomial.natDegree_derivative_le M
        omega
      · refine Polynomial.natDegree_mul_le.trans_lt ?_
        have := Polynomial.natDegree_derivative_le Q
        omega
  have hc := congrArg (fun P => Polynomial.coeff P (2 * Q.natDegree)) h0
  simp only [Polynomial.coeff_add, h1, h2, add_zero, Polynomial.coeff_zero] at hc
  exact one_ne_zero hc

private theorem poly_power_series_lem_4 (A B aux_sym_705 aux_sym_5345 : K⟦X⟧) (N Q f W M : K⟦X⟧[X])
    (hf : f = Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B)
    (h_step_2235 : W = Polynomial.derivative N * Q - N * Polynomial.derivative Q)
    (h_step_33150 : M = auxDef_8480 K N * Q - N * auxDef_8480 K Q) (hW : W ≠ 0)
    (hP : f * W ^ 2 = Q * (N ^ 3 + Polynomial.C aux_sym_705 * N * Q ^ 2 + Polynomial.C aux_sym_5345 * Q ^ 3)) :
    Q * (Polynomial.C (PowerSeries.derivative (R := K) aux_sym_705) * N * Q ^ 2 +
        Polynomial.C (PowerSeries.derivative (R := K) aux_sym_5345) * Q ^ 3) =
      (Polynomial.C (PowerSeries.derivative (R := K) A) * Polynomial.X +
          Polynomial.C (PowerSeries.derivative (R := K) B)) * W ^ 2 +
        2 * f * W * Polynomial.derivative M - Polynomial.derivative f * W * M -
          2 * f * Polynomial.derivative W * M := by
  have h1 := congrArg (auxDef_8480 K) hP
  have h2 := congrArg Polynomial.derivative hP
  subst hf h_step_2235 h_step_33150
  apply mul_left_cancel₀ hW
  simp only [pow_two, pow_three, eq_of_power_series_lem_5, eq_of_power_series_lem_12, eq_of_power_series_lem_11,
    aux_eq_lem_6497, aux_eq_zero_lem_1600, poly_of_power_series_lem_2, Polynomial.derivative_add,
    Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_X,
    Polynomial.derivative_C] at h1 h2 ⊢
  linear_combination
    (-(Polynomial.derivative N * Q - N * Polynomial.derivative Q)) * h1 +
      4 * (Polynomial.derivative N * auxDef_8480 K Q -
        auxDef_8480 K N * Polynomial.derivative Q) * hP +
      (auxDef_8480 K N * Q - N * auxDef_8480 K Q) * h2

theorem aux_lem_33381 : powerSeriesLaurentDef_2 := by
  intro K _ _ A B p x H
  have hI := poly_laurent_of_power_series_lem_2 A B p x
  have h_step_17208 : polyPowerSeriesFinsetDef_2 p x ≠ 0 := (poly_of_power_series_lem_4 p x).ne_zero
  have h_step_30850 := poly_ne_zero_of_power_series_lem A B p x
  have aux_sym_9466 : HahnSeries.ofPowerSeries ℤ K (finsetSumDef_87 A p x) =
      finsetSumDef_87 (HahnSeries.ofPowerSeries ℤ K A) p (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) := by
    simp only [finsetSumDef_87, map_sub, map_mul, map_sum, map_add, map_pow, map_ofNat]
  have h_step_55556 : HahnSeries.ofPowerSeries ℤ K (finsetSumDef_24 A B p x) =
      finsetSumDef_24 (HahnSeries.ofPowerSeries ℤ K A) (HahnSeries.ofPowerSeries ℤ K B) p
        (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) := by
    simp only [finsetSumDef_24, map_sub, map_mul, map_sum, map_add, map_pow, map_ofNat]
  set Q := polyPowerSeriesFinsetDef_2 p x
  set N := Polynomial.X * Q + polyPowerSeriesFinsetDef A B p x
  set W := Polynomial.derivative N * Q - N * Polynomial.derivative Q with h_step_2235
  set f : K⟦X⟧[X] := Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B with hf
  set M := auxDef_8480 K N * Q - N * auxDef_8480 K Q with h_step_33150
  set aux_sym_705 := finsetSumDef_87 A p x
  set aux_sym_5345 := finsetSumDef_24 A B p x
  have aux_sym_706 : f ≠ 0 := by
    intro h
    have h3 : f.coeff 3 = 1 := by
      rw [hf]
      simp
    rw [h, Polynomial.coeff_zero] at h3
    exact zero_ne_one h3
  have h_step_6521 : laurentRingHomDef_2 K f =
      auxDef_11034 (HahnSeries.ofPowerSeries ℤ K A) (HahnSeries.ofPowerSeries ℤ K B) := by
    simp [hf, auxDef_11034, poly_eq_lem_71, poly_laurent_eq_of_power_series_lem]
  have aux_sym_2511 : polyAlgHomDef_15 (laurentRingHomDef_2 K N / laurentRingHomDef_2 K Q) =
      laurentRingHomDef_2 K W / laurentRingHomDef_2 K Q ^ 2 := poly_of_power_series_lem N Q h_step_17208
  have hq := ne_zero_of_power_series_lem h_step_17208
  have hw := ne_zero_of_power_series_lem h_step_30850
  have hfq := ne_zero_of_power_series_lem aux_sym_706
  unfold auxDef_11118 at H
  rw [← hI, ← aux_sym_9466, ← h_step_55556, ← h_step_6521, aux_sym_2511, ← poly_laurent_eq_of_power_series_lem, ← poly_laurent_eq_of_power_series_lem] at H
  have hP : f * W ^ 2 = Q * (N ^ 3 + Polynomial.C aux_sym_705 * N * Q ^ 2 + Polynomial.C aux_sym_5345 * Q ^ 3) := by
    apply aux_sym_4156
    field_simp at H
    simp only [map_mul, map_add, map_pow]
    linear_combination H
  have hT := congrArg (laurentRingHomDef_2 K) (poly_power_series_lem_4 A B aux_sym_705 aux_sym_5345 N Q f W M hf h_step_2235 h_step_33150 h_step_30850 hP)
  refine ⟨laurentRingHomDef_2 K M / laurentRingHomDef_2 K (f * W), ?_⟩
  have hPi := congrArg (laurentRingHomDef_2 K) hP
  have hd : Polynomial.derivative f = 3 * Polynomial.X ^ 2 + Polynomial.C A := by
    rw [hf, Polynomial.derivative_add, Polynomial.derivative_add, Polynomial.derivative_X_pow,
      Polynomial.derivative_C_mul_X, Polynomial.derivative_C, add_zero]
    simp only [Nat.cast_ofNat, Nat.reduceSub, map_ofNat]
  have hf' : laurentRingHomDef_2 K (Polynomial.derivative f) =
      3 * RatFunc.X ^ 2 + RatFunc.C (HahnSeries.ofPowerSeries ℤ K A) := by
    rw [hd]
    simp only [map_add, map_mul, map_pow, map_ofNat, poly_eq_lem_71, poly_laurent_eq_of_power_series_lem]
  have h2 : (2 : RatFunc (LaurentSeries K)) ≠ 0 := by
    have h2' : (2 : K⟦X⟧[X]) ≠ 0 := by
      intro h
      have h0 : ((2 : ℕ) : K⟦X⟧[X]) = 0 := by exact_mod_cast h
      have h' := congrArg (fun P : K⟦X⟧[X] => PowerSeries.constantCoeff (R := K) (P.coeff 0)) h0
      simp only [Polynomial.natCast_coeff_zero, map_natCast, Polynomial.coeff_zero, map_zero] at h'
      exact two_ne_zero (by exact_mod_cast h' : (2 : K) = 0)
    rw [← map_ofNat (laurentRingHomDef_2 K) 2]
    exact ne_zero_of_power_series_lem h2'
  rw [← hI]
  unfold auxDef_1963
  rw [← h_step_6521, poly_of_power_series_lem M (f * W) (mul_ne_zero aux_sym_706 h_step_30850), ← hf']
  simp only [← poly_laurent_eq_of_power_series_lem, ← poly_eq_lem_71]
  simp only [map_mul, map_add, map_sub, map_pow, map_ofNat] at hT
  simp only [map_mul, map_add, map_pow] at hPi
  simp only [Polynomial.derivative_mul, map_mul, map_add, map_sub]
  have hg : (laurentRingHomDef_2 K N / laurentRingHomDef_2 K Q) ^ 3 +
      laurentRingHomDef_2 K (Polynomial.C aux_sym_705) * (laurentRingHomDef_2 K N / laurentRingHomDef_2 K Q) +
        laurentRingHomDef_2 K (Polynomial.C aux_sym_5345) =
      laurentRingHomDef_2 K f * laurentRingHomDef_2 K W ^ 2 / laurentRingHomDef_2 K Q ^ 4 := by
    rw [eq_div_iff (pow_ne_zero 4 hq)]
    field_simp
    linear_combination (-1 : RatFunc (LaurentSeries K)) * hPi
  rw [hg]
  field_simp
  linear_combination hT

end AuxNs3019
