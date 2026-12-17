import Proofs.Finset.NnrealFinsetCardLe15
import Proofs.Metric.DistExpNnreal
import Proofs.General.AuxLemmas1317

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4781.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : AuxNs3387 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem aux_le_lem_8190 {a b m c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 1 ≤ m)
    (hc : 2 * c ≤ 2 * m * a ^ 2 + m ^ 2 * b ^ 2) : √(2 * c) ≤ m * (2 * a + b) := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg m),
    mul_nonneg (sq_nonneg a) (sub_nonneg.2 hm)]

namespace AuxNs2605
variable {R : aux_sym_4113 K dep τ} {q : Nat.Primes} {m : ℕ}

theorem of_nnreal_lem_403 (h : K.AuxNs6394) (hs : NnrealCardStruct K dep τ) (hg : AuxNs2605 R q m)
    (ω : ι → ℝ≥0) (hω : ∀ l, ω l = τ l ∨ ω l = 0) (hc : R.nnrealDef_107 q ω) :
    distLogNnrealDef_2 K q (R.aux_decl_422 q m) R.aux_sym_288 ω (R.nnrealDef_83 q m ω) := by
  intro x hx
  have aux_sym_425 := (AuxNs3387.of_card_lem_104 h (Z' := R.aux_sym_288) 1 R.fld_1525 (fun α => (aux_le_lem_213 h _).2)
    (card_le_lem_233 h hs).2.2).2.1
  have h_step_39489 : ∀ β : aux_sym_788 dep, (0 : ℝ≥0) ≤ 1 ∧ ω (G.aux_sym_788.aux_sym_73 β) ≤ 1 := fun β =>
    ⟨zero_le_one, by rcases hω (G.aux_sym_788.aux_sym_73 β) with e | e <;> simp [e, hs.aux_sym_9139]⟩
  have h_step_8149 : 1 + (K.Q ^ 13 + 1) * K.Q ^ 10 ≤ K.Q ^ 59 := by
    have := h.aux_le_lem_8804 (show 23 < 59 by norm_num)
    have := h.aux_le_lem_542 10
    have : K.Q ^ 10 ≤ K.Q ^ 23 := Nat.pow_le_pow_right (by linarith [h.fld_374]) (by norm_num)
    have : (K.Q ^ 13 + 1) * K.Q ^ 10 = K.Q ^ 23 + K.Q ^ 10 := by ring
    linarith
  have aux_sym_6475 : K.Q ^ 10 + K.Q ^ 10 ≤ K.Q ^ 59 := by
    have := h.aux_le_lem_8804 (show 10 < 59 by norm_num)
    omega
  have h_step_23699 := ((R.fld_2 ω).dist_eq_zero_of_nnreal_lem_4 h aux_sym_425 (hx.aux_lem_143 h (K.Q ^ 13)) (by norm_num) le_rfl h_step_8149).1
  have hxx := (hx.dist_eq_zero_of_nnreal_lem_4 h aux_sym_425 hx le_rfl le_rfl aux_sym_6475).2.2.1
  have h_step_26491 := nnreal_le_lem_7 h hs ω hω
  have hwt := (nnreal_sum_le_lem_2 h hs 1 0 _ h_step_39489).1
  simp only [Nat.cast_one, one_smul, one_mul] at hwt
  have aux_sym_5952 := h.aux_lt_lem_956
  have aux_sym_6910 := h.aux_le_lem_4513
  have hL := h.aux_lt_lem_59
  have hQl {i : ℕ} (hi : 0 < i) : 100 * K.auxDef_482 ≤ (K.Q : ℝ) ^ i * K.auxDef_482 := by
    have := h.aux_le_lem_5181 hi
    rw [pow_zero, mul_one] at this
    exact mul_le_mul_of_nonneg_right this (by linarith)
  have aux_sym_5656 (i : ℕ) : K.auxDef_10380 i ≤ K.auxDef_482 :=
    (h.aux_le_lem_2386 (Nat.zero_le i)).trans_eq K.aux_eq_lem_5984
  have h_step_4936 : ((K.Q ^ 13 : ℕ) : ℝ) * K.auxDef_10380 50 = K.auxDef_10380 37 := by
    rw [Nat.cast_pow]; exact h.aux_eq_lem_4604 rfl
  have h_step_19138 : K.auxDef_12364 * ((K.Q : ℝ) ^ 2 * K.auxDef_482) = K.auxDef_10380 11 * K.J := by
    simp only [AuxNs3387.auxDef_12364, AuxNs3387.aux_eq_lem_1283]; field_simp
  have aux_sym_10327 : 100 * K.auxDef_10380 11 ≤ K.auxDef_10380 10 := h.aux_le_lem_731 (by norm_num)
  have h_step_346 := h.aux_lt_lem_1327 11
  have ha : aux_sym_2804 x.aux_sym_2728 ≤ K.Q * K.auxDef_482 := by
    linarith [(abs_le.1 hxx).2, aux_sym_5656 50, pow_one (K.Q : ℝ) ▸ hQl one_pos]
  have hδ : dist (R.Θ ω).aux_sym_2728 (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.aux_sym_2728) ≤ (K.Q : ℝ) ^ 2 * K.auxDef_482 := by
    rw [← aux_sym_6440.eq_of_nnreal_lem_268]
    refine (aux_sym_6440.dist_le_lem_184 (show aux_sym_4249.aux_sym_127 (A.M.Sub Unit) = 1 from A.mass) _ _).trans ?_
    linarith [(abs_le.1 h_step_23699).2, aux_sym_5656 60, aux_sym_5656 37, hQl two_pos]
  have ht : aux_sym_2804 (R.Θ ω).aux_sym_2728 ≤ (K.Q : ℝ) ^ 13 * aux_sym_2804 x.aux_sym_2728 + (K.Q : ℝ) ^ 2 * K.auxDef_482 := by
    have h₁ : aux_sym_2804 (R.Θ ω).aux_sym_2728 ≤ dist (R.Θ ω).aux_sym_2728 (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.aux_sym_2728) +
        aux_sym_2804 (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.aux_sym_2728) := dist_triangle _ _ _
    rw [aux_sym_10020.aux_eq_lem_14871, NNReal.coe_natCast] at h₁
    push_cast at h₁ hδ
    linarith
  have aux_sym_5417 : 0 < Real.log (q : ℕ) := Real.log_pos (by exact_mod_cast q.2.one_lt)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hg.pos
  have hu0 : 0 ≤ (m : ℝ) * Real.log (q : ℕ) := by positivity
  have h_step_35218 : (m : ℝ) * Real.log (q : ℕ) ≤ K.auxDef_12364 :=
    hg.hi.trans (sub_le_self _ h.aux_sym_2227.1)
  have h_step_3617 : (K.Q : ℝ) ^ 13 * K.auxDef_12364 = K.J := h.aux_eq_lem_8302
  have h_step_10113 : K.auxDef_10380 11 * K.J ≤ K.auxDef_10380 10 * K.J :=
    mul_le_mul_of_nonneg_right (by linarith) aux_sym_5952.le
  constructor
  ·
    have hd : dist (R.nnrealDef_83 q m ω) (R.aux_decl_422 q m) ≤ m * aux_sym_2804 (R.Θ ω).aux_sym_2728 := by
      unfold aux_sym_4113.nnrealDef_83 aux_sym_4113.aux_decl_422
      rw [aux_sym_10020.aux_sym_7451]
      refine ((A.pl q).dist_nnreal_eq_zero_lem _ _).1.trans_eq ?_
      rw [← AuxNs356.aux_eq_lem_5768, dist_comm, aux_sym_10020.dist_eq_lem_127, aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_10020.aux_eq_lem_14871,
        NNReal.coe_natCast]
    calc Real.log (q : ℕ) * dist (R.nnrealDef_83 q m ω) (R.aux_decl_422 q m)
        ≤ m * Real.log (q : ℕ) * aux_sym_2804 (R.Θ ω).aux_sym_2728 := by
          rw [mul_comm (m : ℝ), mul_assoc]; exact mul_le_mul_of_nonneg_left hd aux_sym_5417.le
      _ ≤ K.auxDef_12364 * ((K.Q : ℝ) ^ 13 * aux_sym_2804 x.aux_sym_2728 + (K.Q : ℝ) ^ 2 * K.auxDef_482) :=
          mul_le_mul h_step_35218 ht (aux_sym_6881 _) hL.le
      _ = K.J * aux_sym_2804 x.aux_sym_2728 + K.auxDef_10380 11 * K.J := by rw [mul_add, h_step_19138, ← h_step_3617]; ring
      _ ≤ K.J * (aux_sym_2804 x.aux_sym_2728 + K.auxDef_10380 10) := by linarith
  ·
    intro v
    have aux_sym_6589 := aux_sym_6881 v.aux_sym_2728
    unfold aux_sym_4113.nnrealDef_83 aux_sym_4113.aux_decl_422
    rw [aux_sym_10020.aux_sym_7451]
    have g1 := AuxNs4466.aux_lem_27171.aux_sym_7026 A q ((m : ℝ≥0) • R.y₀) ((m : ℝ≥0) • R.Θ ω) v
    rw [aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_10020.eq_of_nnreal_lem_359, NNReal.coe_natCast] at g1
    have g2 := AuxNs4466.aux_lem_27171.aux_sym_3621 A d q R.y₀ (R.Θ ω) (1 * K.ρ) (K.Q ^ 24) (m : ℝ≥0)
        R.aux_sym_4390.1.1
      (R.fld_2 ω).1.1 R.aux_sym_4390.1.2.1 (R.fld_2 ω).1.2.1 (h.aux_le_lem_542 24)
    push_cast at g2
    have hcol : A.aux_sym_139 q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ (1 / (K.Q : ℝ) ^ 30) ^ 2 := by
      refine hc.trans (h.trace.2.trans_eq ?_)
      rw [div_pow, one_pow, ← pow_mul]
    push_cast at hcol
    have hcd : 2 * AuxNs4466.aux_sym_3621 q ((m : ℝ≥0) • R.Θ ω) ((m : ℝ≥0) • R.y₀) ≤
        2 * m * (1 / (K.Q : ℝ) ^ 30) ^ 2 + m ^ 2 * (aux_sym_2804 (R.Θ ω).aux_sym_2728 / (K.Q : ℝ) ^ 12) ^ 2 := by
      have := mul_le_mul_of_nonneg_left (add_le_add_right hcol
        ((m : ℝ) * aux_sym_2804 (R.Θ ω).aux_sym_2728 ^ 2 / (2 * (K.Q : ℝ) ^ 24))) (Nat.cast_nonneg (α := ℝ) m)
      have e : 2 * ((m : ℝ) * ((1 / (K.Q : ℝ) ^ 30) ^ 2 +
          m * aux_sym_2804 (R.Θ ω).aux_sym_2728 ^ 2 / (2 * (K.Q : ℝ) ^ 24))) =
          2 * m * (1 / (K.Q : ℝ) ^ 30) ^ 2 + m ^ 2 * (aux_sym_2804 (R.Θ ω).aux_sym_2728 / (K.Q : ℝ) ^ 12) ^ 2 := by
        field_simp
      linarith
    have h_step_23845 := aux_sym_6881 (R.Θ ω).aux_sym_2728
    have hsq := aux_le_lem_8190 (by positivity) (by positivity) hm1 hcd
    have hb : 2 * (1 / (K.Q : ℝ) ^ 30) + aux_sym_2804 (R.Θ ω).aux_sym_2728 / (K.Q : ℝ) ^ 12 ≤
        3 * ((K.Q : ℝ) ^ 2 * K.auxDef_482) := by
      have h_step_38790 : 1 / (K.Q : ℝ) ^ 30 ≤ 1 := (div_le_one (h.aux_lt_lem_170 30)).2 (h.aux_le_lem_4665 30)
      have h12 : aux_sym_2804 (R.Θ ω).aux_sym_2728 / (K.Q : ℝ) ^ 12 ≤ 2 * ((K.Q : ℝ) ^ 2 * K.auxDef_482) := by
        rw [div_le_iff₀ (h.aux_lt_lem_170 12)]
        have := mul_le_mul_of_nonneg_left ha (h.aux_lt_lem_170 13).le
        have := mul_le_mul_of_nonneg_right (h.aux_le_lem_3917 (show 2 ≤ 14 by norm_num))
          (show 0 ≤ K.auxDef_482 by linarith)
        linarith
      linarith [hQl two_pos]
    have h_step_9400 :
        Real.log (q : ℕ) * (aux_sym_2804 v.aux_sym_2728 * √(2 * AuxNs4466.aux_sym_3621 q ((m : ℝ≥0) • R.Θ ω) ((m : ℝ≥0)
            • R.y₀))) ≤
          3 * (aux_sym_2804 v.aux_sym_2728 * (K.auxDef_10380 11 * K.J)) := by
      have h₁ := mul_le_mul_of_nonneg_left hsq (mul_nonneg aux_sym_5417.le aux_sym_6589)
      have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul h_step_35218 hb (by positivity) hL.le) aux_sym_6589
      rw [← h_step_19138]
      linarith
    have hip := aux_sym_10020.dist_le_lem_5 v.aux_sym_2728 (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.aux_sym_2728) (R.Θ ω).aux_sym_2728
    rw [aux_sym_10020.eq_of_nnreal_lem_359, NNReal.coe_natCast, dist_comm] at hip
    have h_step_13738 := mul_le_mul_of_nonneg_left hip hu0
    have hdist := (mul_le_mul h_step_35218 (mul_le_mul_of_nonneg_left hδ aux_sym_6589) (mul_nonneg aux_sym_6589 dist_nonneg)
      hL.le).trans_eq (show _ = aux_sym_2804 v.aux_sym_2728 * (K.auxDef_10380 11 * K.J) by rw [← h_step_19138]; ring)
    have hN : |(m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J| ≤ K.J / (K.Q : ℝ) ^ 47 := by
      have e : (K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60) = K.J / (K.Q : ℝ) ^ 47 :=
        h.aux_eq_lem_14878 _ rfl
      have h₁ := mul_le_mul_of_nonneg_left hg.lo (h.aux_lt_lem_170 13).le
      have h₂ := mul_le_mul_of_nonneg_left h_step_35218 (h.aux_lt_lem_170 13).le
      rw [mul_sub] at h₁
      rw [abs_le]; constructor <;> linarith
    have hε : K.J / (K.Q : ℝ) ^ 47 * (K.Q * K.auxDef_482) ≤ K.auxDef_10380 11 * K.J := by
      calc _ = K.auxDef_10380 46 * K.J := by rw [AuxNs3387.aux_eq_lem_1283]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (h.aux_le_lem_2386 (by norm_num)) aux_sym_5952.le
    have h_step_44339 : -(aux_sym_2804 v.aux_sym_2728 * (K.auxDef_10380 11 * K.J)) ≤
        ((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * aux_sym_6129 v.aux_sym_2728 x.aux_sym_2728 := by
      refine neg_le_of_abs_le ((abs_mul _ _).trans_le ?_)
      calc _ ≤ K.J / (K.Q : ℝ) ^ 47 * (aux_sym_2804 v.aux_sym_2728 * (K.Q * K.auxDef_482)) :=
            mul_le_mul hN ((aux_sym_10020.aux_le_lem_2748 _ _).trans (mul_le_mul_of_nonneg_left ha aux_sym_6589))
              (abs_nonneg _) (by positivity)
        _ = aux_sym_2804 v.aux_sym_2728 * (K.J / (K.Q : ℝ) ^ 47 * (K.Q * K.auxDef_482)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hε aux_sym_6589
    have h_step_28178 := mul_le_mul_of_nonneg_left aux_sym_10327 (mul_nonneg aux_sym_6589 aux_sym_5952.le)
    have aux_sym_5354 := mul_le_mul_of_nonneg_left g1 aux_sym_5417.le
    have h_step_32909 := mul_nonneg aux_sym_6589 (mul_pos h_step_346 aux_sym_5952).le
    push_cast at h_step_13738 hdist
    linarith

end AuxNs2605

end aux_sym_4781.AuxStruct286
