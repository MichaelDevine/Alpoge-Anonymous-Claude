module

public import Proofs.Measure.MeasureIntegrableIntegral25
import Proofs.Measure.MeasureIntegrableIntegral45
import Proofs.Measure.MeasureIntegralFilterEq
import Proofs.Measure.MeasureFilterDistEqZero2
import Proofs.Measure.MeasureIntegrableIntegralLe20
import Proofs.Prime.PrimeLogFinsupp
import Proofs.General.AuxModule21

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249
namespace AuxNs2728
open aux_sym_10020 aux_sym_279

theorem finset_sum_eq_lem_166 (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j : Fin (2 * R), f (R - j) := by
  rw [Fin.sum_univ_eq_sum_range fun j => f (R - j)]
  refine (Finset.sum_nbij (fun j : ℕ => (R : ℤ) - j) (fun j hj => ?_) (fun i _ j _ h => ?_) (fun i hi => ?_)
    fun j _ => ?_).symm
  · rw [Finset.mem_range] at hj
    rw [Finset.mem_Ioc]
    omega
  · simpa using h
  · rw [Finset.coe_Ioc, Set.mem_Ioc] at hi
    exact ⟨(R - i).toNat, by rw [Finset.coe_range, Set.mem_Iio]; omega, by simp only; omega⟩
  · push_cast
    rfl

def aux_sym_5528 (u : ℕ) : Finset Nat.Primes := u.primeFactors.subtype Nat.Prime

theorem aux_iff_lem_533 {u : ℕ} (hu : u ≠ 0) {ℓ : Nat.Primes} : ℓ ∈ aux_sym_5528 u ↔ (ℓ : ℕ) ∣ u :=
  Finset.mem_subtype.trans (Nat.mem_primeFactors.trans ⟨fun h => h.2.1, fun h => ⟨ℓ.2, h, hu⟩⟩)

theorem aux_lem_5133 {u v : ℕ} (hu : u ≠ 0) (aux_sym_6589 : v ≠ 0) (h : u.Coprime v) : Disjoint (aux_sym_5528 u) (aux_sym_5528 v) :=
  Finset.disjoint_left.2 fun ℓ h₁ h₂ =>
    ℓ.2.one_lt.ne' (Nat.eq_one_of_dvd_coprimes h ((aux_iff_lem_533 hu).1 h₁) ((aux_iff_lem_533 aux_sym_6589).1 h₂))

theorem log_sum_eq_lem_43 {u : ℕ} (hu : u ≠ 0) :
    ∑ ℓ ∈ aux_sym_5528 u, Real.log ℓ * padicValInt ℓ u = Real.log u := by
  have h := log_lem u
  rw [Int.cast_natCast, Nat.abs_cast] at h
  refine (hasSum_sum_of_ne_finset_zero fun ℓ hℓ => ?_).unique h
  rw [padicValInt.eq_zero_of_not_dvd fun hd => hℓ ((aux_iff_lem_533 hu).2 (Int.natCast_dvd_natCast.1 hd)),
    Nat.cast_zero, mul_zero]

variable {A : aux_sym_279}

theorem aux_lem_23968 {u : ℕ} (hu : u ≠ 0) (y z : A.M.F) : A.aux_sym_5421 u y z = ∑ ℓ ∈ aux_sym_5528 u, A.logNnrealDef ℓ u y z :=
  sum_eq_of_finset_lem_24 (Int.natCast_ne_zero.2 hu) y z _ fun _ h => (aux_iff_lem_533 hu).2 (Int.natCast_dvd_natCast.1 h)

variable {z : A.M.F} {R : ℕ}

theorem aux_sym_9458 (hz : aux_sym_10033.AuxNs2652 z R) : aux_sym_2804 z ≤ R :=
  (aux_iff_lem_984.2 hz).aux_sym_7862.aux_sym_9458 R.cast_nonneg A.mass.le

theorem aux_le_lem_2853 (hz : aux_sym_10033.AuxNs2652 z R) : aux_sym_2804 z.aux_sym_2728 ≤ R :=
  (aux_sym_6440.aux_le_lem_2853 (L := A.M.Sub Unit) A.mass z).trans (aux_sym_9458 hz)

theorem aux_le_lem_5372 (hz : aux_sym_10033.AuxNs2652 z R) : |z.aux_sym_181| ≤ R :=
  (aux_sym_6440.aux_le_lem_4862 (L := A.M.Sub Unit) A.mass z).trans (aux_sym_9458 hz)

def auxDef_3518 (z : A.M.F) (R : ℕ) (j : Fin (2 * R)) : ℝ := 1 - aux_sym_3844.aux_sym_6360 (z.step (R - j))

theorem aux_mem_lem_1375 (j : Fin (2 * R)) : auxDef_3518 z R j ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 ((aux_sym_3844.aux_le_lem_1915 le_top).trans_eq A.mass), sub_le_self _ (aux_sym_3844.aux_le_lem_9167 _)⟩

theorem sum_eq_lem_649 (hz : aux_sym_10033.AuxNs2652 z R) : ∑ j, auxDef_3518 z R j = R - z.aux_sym_181 := by
  have h := hz.aux_sym_5814
  rw [← Fin.sum_univ_eq_sum_range fun i => aux_sym_3844.aux_sym_6360 (z.step (R - i)), A.mass] at h
  simp only [auxDef_3518, Finset.sum_sub_distrib, ← h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

def aux_sym_7527 (z : A.M.F) (R : ℕ) : ℝ := ∑ j : Fin (2 * R), auxDef_3518 z R j * j

theorem aux_le_lem_4317 : 0 ≤ aux_sym_7527 z R := Finset.sum_nonneg fun j _ => mul_nonneg (aux_mem_lem_1375 j).1 (Nat.cast_nonneg _)

theorem aux_le_lem_2969 : aux_sym_7527 z R ≤ 2 * R ^ 2 := by
  refine (Finset.sum_le_sum fun j _ => mul_le_of_le_one_left (by positivity) (aux_mem_lem_1375 j).2).trans ?_
  rw [Fin.sum_univ_eq_sum_range fun j => (j : ℝ), ← Nat.cast_sum]
  have h : (∑ i ∈ Finset.range (2 * R), i) * 2 ≤ 2 * R ^ 2 * 2 := (Finset.sum_range_id_mul_two (2 * R)).trans_le
    ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans_eq (by ring))
  exact_mod_cast Nat.le_of_mul_le_mul_right h two_pos

theorem sum_eq_lem_567 (hz : aux_sym_10033.AuxNs2652 z R) {f : Fin (2 * R) → ℝ} (α β : ℝ) (hf : ∀ j, f j = α - β * j) :
    ∑ j, auxDef_3518 z R j * f j = α * (R - z.aux_sym_181) - β * aux_sym_7527 z R := by
  rw [← sum_eq_lem_649 hz, aux_sym_7527, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [hf]; ring

theorem aux_le_lem_5963 {m n : ℕ} (hn : 1 ≤ n) (h : m ≤ 8 * n ^ 2) : aux_sym_9945 m ≤ 32 * n ^ 2 * Real.log (2 * n) := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine (aux_lem_27594 h).trans ?_
  have : Real.log (2 * (8 * n ^ 2)) ≤ 4 * Real.log (2 * n) :=
    calc Real.log (2 * (8 * n ^ 2)) ≤ Real.log ((2 * n) ^ 4) := by
          refine Real.log_le_log (by positivity) ?_
          nlinarith [pow_le_pow_right₀ hn (show 2 ≤ 4 by norm_num)]
      _ = 4 * Real.log (2 * n) := by rw [Real.log_pow]; norm_num
  rw [aux_sym_9945]
  push_cast
  nlinarith [sq_nonneg (n : ℝ)]

end AuxNs2728
end aux_sym_4249
