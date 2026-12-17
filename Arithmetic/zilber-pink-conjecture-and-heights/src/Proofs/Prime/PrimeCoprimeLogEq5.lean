module

public import Proofs.Measure.MeasureIntegrableIntegralLe53
import Proofs.Measure.MeasureIntegrableIntegral102
import Proofs.Measure.MeasureIntegralFilterMem
import Proofs.Measure.MeasureFilterDistEqZero4
import Proofs.Measure.MeasurableMeasureIntegrableLe61
import Proofs.Prime.PrimeLogFinsupp2
import Proofs.General.AuxModule21

@[expose] public section

noncomputable section
namespace aux_sym_4249
namespace AuxNs2728
open aux_sym_10020 aux_sym_279

theorem finset_sum_eq_lem_166 (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j : Fin (2 * R), f (R - j) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => f (R - j))]
  refine Finset.sum_nbij' (fun i => ((R : ℤ) - i).toNat) (fun j => R - j) ?_ ?_ ?_ ?_ ?_ <;>
    intro i hi <;> simp only [Finset.mem_Ioc, Finset.mem_range] at hi ⊢
  all_goals try omega
  rw [← Int.cast_natCast (R := ℝ) ((R : ℤ) - i).toNat, Int.toNat_of_nonneg (by omega)]
  push_cast; ring_nf

def aux_sym_5528 (u : ℕ) : Finset Nat.Primes := u.primeFactors.subtype Nat.Prime

theorem aux_iff_lem_533 {u : ℕ} (hu : u ≠ 0) {ℓ : Nat.Primes} : ℓ ∈ aux_sym_5528 u ↔ (ℓ : ℕ) ∣ u :=
  Finset.mem_subtype.trans (by simp [ℓ.2, hu])

theorem aux_lem_5133 {u v : ℕ} (hu : u ≠ 0) (aux_sym_6589 : v ≠ 0) (h : u.Coprime v) :
    Disjoint (aux_sym_5528 u) (aux_sym_5528 v) :=
  Finset.disjoint_left.2 fun ℓ hu' hv' => ℓ.2.ne_one
    (Nat.eq_one_of_dvd_coprimes h ((aux_iff_lem_533 hu).1 hu') ((aux_iff_lem_533 aux_sym_6589).1 hv'))

theorem log_sum_eq_lem_43 {u : ℕ} (hu : u ≠ 0) :
    ∑ ℓ ∈ aux_sym_5528 u, Real.log ℓ * padicValInt ℓ u = Real.log u := by
  refine ((hasSum_sum_of_ne_finset_zero fun ℓ hℓ => ?_).unique (log_lem u)).trans
    (by simp)
  rw [padicValInt.eq_zero_of_not_dvd fun d => hℓ ((aux_iff_lem_533 hu).2 (Int.natCast_dvd_natCast.1 d))]
  simp

variable {A : aux_sym_279}

theorem aux_lem_23968 {u : ℕ} (hu : u ≠ 0) (y z : A.M.F) :
    A.aux_sym_5421 u y z = ∑ ℓ ∈ aux_sym_5528 u, A.logNnrealDef ℓ u y z :=
  sum_eq_of_finset_lem_24 (by exact_mod_cast hu) y z _ fun _ h =>
    (aux_iff_lem_533 hu).2 (Int.natCast_dvd_natCast.1 h)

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
  have hm : aux_sym_4249.aux_sym_127 (A.M.Sub Unit) = 1 := A.mass
  have W := (aux_iff_lem_984.2 hz).aux_sym_7862
  have hc : (Finset.Ioc (-(R : ℤ)) R).filter (· ≤ 0) = Finset.Ioc (-(R : ℤ)) 0 := by
    ext; simp; omega
  rw [aux_sym_6440.integral_le_lem_2, integral_finset_eq_lem_2 one_pos (r := R) (fun a => ?_) (fun a ha => ?_)
    (fun a ha => ?_)]
  · simp [auxDef_3518, ← finset_sum_eq_lem_166 R fun a => aux_sym_3844.aux_sym_6360 (z.step a), hc, hm, aux_sym_3844.aux_eq_lem_4150,
      Finset.sum_sub_distrib]; ring
  · simp only [one_mul, div_one, ← hz.1 a, Int.cast_nonpos, Int.ceil_le, Int.cast_zero]
  · simp [W.low a (by simpa using ha), (ha.trans (by simp) : a ≤ 0), aux_sym_127]
  · simp [W.high a (by simpa using ha), aux_sym_7861.val_bot, (by simpa using ha : (R : ℝ) < a).trans_le']

def aux_sym_7527 (z : A.M.F) (R : ℕ) : ℝ := ∑ j : Fin (2 * R), auxDef_3518 z R j * j

theorem aux_le_lem_4317 : 0 ≤ aux_sym_7527 z R :=
  Finset.sum_nonneg fun j _ => mul_nonneg (aux_mem_lem_1375 j).1 (Nat.cast_nonneg _)

theorem aux_le_lem_2969 : aux_sym_7527 z R ≤ 2 * R ^ 2 := by
  refine (Finset.sum_le_sum fun j _ =>
    mul_le_of_le_one_left (Nat.cast_nonneg _) (aux_mem_lem_1375 j).2).trans ?_
  rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)), ← Nat.cast_sum]
  exact_mod_cast (by nlinarith [Finset.sum_range_id_mul_two (2 * R),
    Nat.mul_le_mul_left (2 * R) (Nat.sub_le (2 * R) 1)] : ∑ i ∈ Finset.range (2 * R), i ≤ 2 * R ^ 2)

theorem sum_eq_lem_567 (hz : aux_sym_10033.AuxNs2652 z R) {f : Fin (2 * R) → ℝ} (α β : ℝ)
    (hf : ∀ j, f j = α - β * j) :
    ∑ j, auxDef_3518 z R j * f j = α * (R - z.aux_sym_181) - β * aux_sym_7527 z R := by
  rw [← sum_eq_lem_649 hz, aux_sym_7527, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [hf]; ring

theorem aux_le_lem_5963 {m n : ℕ} (hn : 1 ≤ n) (h : m ≤ 8 * n ^ 2) :
    aux_sym_9945 m ≤ 32 * n ^ 2 * Real.log (2 * n) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : (m : ℝ) ≤ 8 * n ^ 2 := by exact_mod_cast h
  have hL := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * n)
  obtain rfl | h0 := m.eq_zero_or_pos
  · simp [aux_sym_9945]; nlinarith [sq_nonneg (n : ℝ)]
  have := Real.log_le_log (by positivity)
    (by nlinarith [pow_le_pow_right₀ hn' (by norm_num : 2 ≤ 4)] : 2 * (m : ℝ) ≤ (2 * n) ^ 4)
  push_cast [Real.log_pow] at this
  unfold aux_sym_9945; nlinarith [mul_le_mul_of_nonneg_left this (Nat.cast_nonneg m)]

end AuxNs2728
end aux_sym_4249
