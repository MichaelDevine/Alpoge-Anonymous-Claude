import Proofs.General.AuxLemmas597
import Proofs.General.CardLe3
import Proofs.Measure.MeasureFilterDistEqZero4
import Proofs.Measure.MeasureFilterDistLe14
import Proofs.Measure.MeasureFilterContinuousEq3

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 AuxNs355

namespace AuxNs4707
variable {A : AuxStruct6} {q : Nat.Primes}
theorem le_of_dist_nnreal_lem_15 (midpoint : AuxNs286) {c : ℝ} (aux_sym_8248 : aux_decl_606 A c) {U T : A.M.F} {h : aux_sym_4202} {R N : ℕ} {μ : ℝ≥0}
    {B θ η ε : ℝ} (fin : A.AuxNs1526 U) (aux_sym_5829 : aux_sym_10033.AuxNs2652 U R) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hN : (N : ℝ) * θ ^ 4 = 1)
    (hB : μ * aux_sym_2804 U.aux_sym_2728 ≤ B) (hη : μ * η ≤ B ^ 2 * θ ^ 4 / 2) (c₁ : A.B.aux_sym_139 q ((N : ℝ≥0) • U) (h • U) ≤ η)
    (c₂ : A.B.aux_sym_139 q ((N : ℝ≥0) • h • U) U ≤ η) (hT : dist T (h • T) ≤ ε) :
    (A.aux_sym_68 q).b T ((A.aux_sym_68 q).aux_sym_344 (μ • U)) - ε * B - 2 * θ * B * aux_sym_2804 T.aux_sym_2728 ≤
      (A.aux_sym_68 q).b T ((A.aux_sym_68 q).aux_sym_344 ((2⁻¹ * μ) • (U ⊞₂ h • U))) := by
  have aux_sym_3759 : 0 < N := Nat.pos_of_ne_zero fun e => by simp [e] at hN
  have s0 : 0 ≤ μ * aux_sym_2804 U.aux_sym_2728 := mul_nonneg μ.2 (aux_sym_6881 _)
  have aux_sym_9577 : 0 ≤ B := s0.trans hB
  have aux_sym_864 : ∀ y z : A.M.F, (A.aux_sym_68 q).aux_sym_344 (h • y) = h • (A.aux_sym_68 q).aux_sym_344 y ∧
      (A.aux_sym_68 q).b (h • z) (h • (A.aux_sym_68 q).aux_sym_344 y) = (A.aux_sym_68 q).b z ((A.aux_sym_68 q).aux_sym_344 y) := fun y z => A.aux_eq_lem_8588 q h y z _
  have norm : aux_sym_2804 (h • U).aux_sym_2728 = aux_sym_2804 U.aux_sym_2728 := by
    rw [← (A.aux_sym_68 q).dist_eq_lem_21, ← (A.aux_sym_68 q).dist_eq_lem_21, (aux_sym_864 U U).1, ← _root_.dist_smul h ((A.aux_sym_68 q).aux_sym_344 U),
      (A.aux_eq_lem_12039 q h AuxNs423.o).2]
  have cross : ∀ w Θ : A.M.F, A.AuxNs1526 w → A.AuxNs1526 Θ → aux_sym_10033.AuxNs2652 w R → aux_sym_10033.AuxNs2652 Θ R → aux_sym_2804 Θ.aux_sym_2728 = aux_sym_2804 U.aux_sym_2728 →
      A.B.aux_sym_139 q ((N : ℝ≥0) • w) Θ ≤ η → A.B.aux_sym_3621 q (μ • Θ) (μ • w) ≤ B ^ 2 * θ ^ 4 := fun w Θ f f' l l' e hc => by
    refine (aux_sym_8248.cross q w Θ R N μ f f' l l' aux_sym_3759).trans ?_
    have inv : (2 * N : ℝ)⁻¹ = θ ^ 4 / 2 := inv_eq_of_mul_eq_one_right (by linarith)
    have h₁ := mul_le_mul_of_nonneg_left hc μ.coe_nonneg
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s0 hB 2) (pow_pos hθ 4).le
    rw [e, div_eq_mul_inv, inv]
    linarith
  have main := midpoint (A.aux_sym_68 q) (μ • U) (μ • h • U) T _
    (cross U (h • U) fin (fin.aux_sym_192 h) aux_sym_5829 (AuxNs2793.aux_lem_1490 aux_sym_5829 h) norm c₁)
    (cross (h • U) U (fin.aux_sym_192 h) fin (AuxNs2793.aux_lem_1490 aux_sym_5829 h) aux_sym_5829 rfl c₂)
  have err : √(2 * (B ^ 2 * θ ^ 4) + aux_sym_2804 (μ • U).aux_sym_2728 * √(B ^ 2 * θ ^ 4)) ≤ 2 * θ * B := by
    rw [show B ^ 2 * θ ^ 4 = (B * θ ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity), aux_sym_6440.eq_of_nnreal_lem_268, aux_eq_lem_14871]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h₁ := mul_le_mul_of_nonneg_right hB (show 0 ≤ B * θ ^ 2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_one₀ hθ.le hθ₁ (n := 2)) (show 0 ≤ (θ * B) ^ 2 by positivity)
    nlinarith [sq_nonneg (θ * B)]
  have swap : (μ • h • U : A.M.F) = h • μ • U := (A.toAuxStruct53.eq_of_nnreal_lem_290 h μ U).symm
  have aux_sym_10973 := (abs_le.1 (((A.aux_sym_68 q).dist_nnreal_eq_zero_lem T (h • T)).2.2.2.2 ((A.aux_sym_68 q).aux_sym_344 (μ • h • U)) AuxNs423.o
    ((A.aux_sym_68 q).dist_nnreal_eq_zero_lem _ T).2.1 (A.aux_sym_68 q).aux_eq_zero_lem_1065)).1
  rw [(A.aux_sym_68 q).aux_eq_zero_lem_492, (A.aux_sym_68 q).aux_eq_zero_lem_492, (A.aux_sym_68 q).dist_eq_lem_21, aux_sym_6440.eq_of_nnreal_lem_268, aux_eq_lem_14871, norm] at aux_sym_10973
  have aux_sym_1626 : (A.aux_sym_68 q).b (h • T) ((A.aux_sym_68 q).aux_sym_344 (μ • h • U)) = (A.aux_sym_68 q).b T ((A.aux_sym_68 q).aux_sym_344 (μ • U)) := by
    rw [swap, (aux_sym_864 (μ • U) T).1, (aux_sym_864 (μ • U) T).2]
  have prod := mul_le_mul ((aux_sym_6440.dist_le_lem_184 (L := A.M.Sub Unit) A.aux_sym_127 T (h • T)).trans hT) hB s0 (dist_nonneg.trans hT)
  have e0 := mul_nonneg (dist_nonneg.trans hT) aux_sym_9577
  have := mul_le_mul_of_nonneg_left err (aux_sym_6881 T.aux_sym_2728)
  rw [mul_smul, aux_sym_7451 μ]
  linarith
end AuxNs4707

theorem aux_lem_10618 : auxDef_8910 := by
  intro midpoint gram A n ι _ _ K dep τ hN hS R q m hG T ε ε0 hT
  obtain ⟨u₀, succ, aux_sym_1175⟩ := R.aux_sym_5050
  have all := (gram K dep τ hN hS).all
  have aux_sym_6713 : 0 ≤ aux_sym_1573 K.S (aux_decl_275 K dep τ) 0 := Real.sqrt_nonneg _
  generalize aux_sym_1573 K.S (aux_decl_275 K dep τ) 0 = g at aux_sym_1175 all aux_sym_6713
  have aux_sym_9284 := hN.aux_lt_lem_1298
  have aux_sym_1964 := hN.aux_sym_9855
  have h_step_11092 := hN.aux_lt_lem_457 60
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hG.pos
  have hg : g ≤ (K.Q : ℝ) ^ 21 * K.lam / 2 := by
    refine le_of_mul_le_mul_left (all.trans_eq ?_) hN.aux_sym_9473
    rw [← hN.aux_eq_lem_1769]
    ring
  have aux_sym_3326 : 100 * K.aux_sym_5656 60 ≤ K.lam := (hN.aux_le_lem_760 (by norm_num)).trans_eq aux_sym_190.AuxNs2514.aux_eq_lem_16061
  have h_step_32707 : K.lam ≤ (K.Q : ℝ) ^ 21 * K.lam := le_mul_of_one_le_left aux_sym_1964.le (hN.aux_le_lem_73 21)
  have root : ∀ l : ℕ, (1 : ℝ) ≤ √2 ^ l ∧ √2 ^ l * √2 ^ l = 2 ^ l := fun l =>
    ⟨one_le_pow₀ (Real.one_le_sqrt.2 one_le_two), by rw [← mul_pow, Real.mul_self_sqrt zero_le_two]⟩
  have size : ∀ l ≤ K.j₀, ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * aux_sym_2804 (R.U l).aux_sym_2728 ≤ m * (g / √2 ^ l + 2 * K.aux_sym_5656 60) := fun l hl => by
    have s0 := one_pos.trans_le (root l).1
    refine (mul_le_mul_of_nonneg_left (aux_sym_1175 l hl).2 (NNReal.coe_nonneg _)).trans_eq ?_
    push_cast
    rw [inv_pow, ← (root l).2]
    field_simp
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = m * ((K.Q : ℝ) ^ 21 * K.lam) := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 1 / (K.Q : ℝ) ^ 25 := ⟨_, rfl⟩
  have aux_sym_517 : 0 < θ := hθ ▸ by positivity
  have eta : ∀ l : ℕ, ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * K.S.η ≤ B ^ 2 * θ ^ 4 / 2 := fun l => by
    have h₁ : ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) ≤ m := by
      push_cast
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    have h₂ : B ^ 2 * θ ^ 4 = (m * K.aux_sym_5656 29) ^ 2 := by
      rw [hB, hθ, aux_sym_190.AuxNs2514.aux_eq_lem_12762]
      field_simp
    have h₃ : 100 ≤ K.aux_sym_5656 29 := le_trans (by linarith [hN.aux_le_lem_8983 (i := 30) (by norm_num)])
      (hN.aux_le_lem_760 (i := 29) (j := 30) (by norm_num))
    have h₄ := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h₃ (zero_le_one.trans m1)) 2
    have h₅ := mul_le_mul h₁ hN.aux_le_lem_2487 K.S.fld_2681.le (zero_le_one.trans m1)
    rw [h₂]
    nlinarith
  have steps : ∀ l ≤ K.j₀, (A.aux_sym_68 q).b T (R.aux_sym_283 q m) - l * (ε * B + 2 * θ * B * aux_sym_2804 T.aux_sym_2728) ≤
      (A.aux_sym_68 q).b T ((A.aux_sym_68 q).aux_sym_344 ((2⁻¹ ^ l * m : ℝ≥0) • R.U l)) := fun l hl => by
    induction l with
    | zero => simp [u₀, AuxNs62.aux_sym_283]
    | succ l ih =>
      have lt : l < K.j₀ := hl
      have bound : ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * aux_sym_2804 (R.U l).aux_sym_2728 ≤ B := by
        refine (size l lt.le).trans (hB ▸ mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans m1))
        linarith [div_le_self aux_sym_6713 (root l).1]
      have step := AuxNs4707.le_of_dist_nnreal_lem_15 midpoint K.S.aux_sym_8186.twist (aux_sym_1175 l lt.le).1.1 (aux_sym_1175 l lt.le).1.2.1 aux_sym_517
        (hθ ▸ (div_le_one (hN.aux_lt_lem_883 25)).2 (hN.aux_le_lem_73 25)) (N := K.Q ^ 100)
        (by rw [hθ]; push_cast; field_simp) bound (eta l) (hG.merge l lt).1 (hG.merge l lt).2 (hT l lt)
      rw [succ, pow_succ', mul_assoc (2⁻¹ : ℝ≥0), Nat.cast_succ]
      linarith [ih lt.le]
  have last := (abs_le.1 ((A.aux_sym_68 q).dist_le_lem_175 T ((A.aux_sym_68 q).aux_sym_344 ((2⁻¹ ^ K.j₀ * m : ℝ≥0) • R.U K.j₀)))).2
  rw [(A.aux_sym_68 q).dist_eq_lem_21, aux_sym_6440.eq_of_nnreal_lem_268, aux_eq_lem_14871] at last
  have deep : (K.Q : ℝ) ^ 21 ≤ √2 ^ K.j₀ := by
    refine (mul_self_le_mul_self_iff (by positivity) (by positivity)).2 ?_
    rw [(root _).2, ← pow_add]
    exact_mod_cast hN.depth.1
  have small : g / √2 ^ K.j₀ + 2 * K.aux_sym_5656 60 ≤ K.lam := by
    have : g / √2 ^ K.j₀ ≤ K.lam / 2 := by
      rw [div_le_iff₀ (one_pos.trans_le (root _).1)]
      nlinarith
    linarith
  have aux_sym_8380 := aux_sym_6881 T.aux_sym_2728
  have aux_sym_3336 : (K.j₀ : ℝ) ≤ (K.Q : ℝ) ^ 2 := by exact_mod_cast hN.depth.2.2
  have aux_sym_9577 : 0 ≤ B := hB ▸ by positivity
  have tot : (A.aux_sym_68 q).b T (R.aux_sym_283 q m) ≤ m * ((K.lam + 2 * K.aux_sym_5656 2) * aux_sym_2804 T.aux_sym_2728 + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
    have h₁ := mul_le_mul_of_nonneg_left ((size _ le_rfl).trans (mul_le_mul_of_nonneg_left small (zero_le_one.trans m1))) aux_sym_8380
    have h₂ := mul_le_mul_of_nonneg_right aux_sym_3336 (show 0 ≤ ε * B + 2 * θ * B * aux_sym_2804 T.aux_sym_2728 by positivity)
    have h₃ : (K.Q : ℝ) ^ 2 * (ε * B + 2 * θ * B * aux_sym_2804 T.aux_sym_2728) =
        m * (2 * K.aux_sym_5656 2 * aux_sym_2804 T.aux_sym_2728 + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
      rw [hB, hθ, aux_sym_190.AuxNs2514.aux_eq_lem_12762]
      field_simp
      ring
    linarith [steps _ le_rfl]
  have aux_sym_2765 : m * Real.log (q : ℕ) ≤ K.L := by linarith [hG.hi, hN.aux_sym_9445.1]
  have h_step_5330 := hN.aux_lt_lem_457 2
  have fst : K.L * (K.lam + 2 * K.aux_sym_5656 2) ≤ K.aux_sym_5656 11 * K.J := by
    have h₁ : K.L * K.lam = K.aux_sym_5656 13 * K.J := by rw [← aux_sym_190.AuxNs2514.aux_eq_lem_16061, aux_sym_190.AuxNs2514.aux_eq_lem_15160]
    have h₂ : K.L * K.aux_sym_5656 2 = K.aux_sym_5656 15 * K.J := aux_sym_190.AuxNs2514.aux_eq_lem_15160 2
    have h₃ := mul_le_mul_of_nonneg_right (hN.aux_le_lem_760 (i := 11) (j := 13) (by norm_num)) hN.aux_lt_lem_956.le
    have h₄ := mul_le_mul_of_nonneg_right (hN.aux_le_lem_760 (i := 11) (j := 15) (by norm_num)) hN.aux_lt_lem_956.le
    have h₅ := mul_pos (hN.aux_lt_lem_457 11) hN.aux_lt_lem_956
    linarith
  calc _ ≤ Real.log (q : ℕ) * (m * ((K.lam + 2 * K.aux_sym_5656 2) * aux_sym_2804 T.aux_sym_2728 + (K.Q : ℝ) ^ 23 * K.lam * ε)) :=
        mul_le_mul_of_nonneg_left tot (Real.log_natCast_nonneg _)
    _ ≤ K.L * ((K.lam + 2 * K.aux_sym_5656 2) * aux_sym_2804 T.aux_sym_2728 + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
        rw [← mul_assoc, mul_comm _ (m : ℝ)]
        exact mul_le_mul_of_nonneg_right aux_sym_2765 (by positivity)
    _ = K.L * (K.lam + 2 * K.aux_sym_5656 2) * aux_sym_2804 T.aux_sym_2728 + (K.Q : ℝ) ^ 10 * K.lam * K.J * ε := by
        rw [← hN.aux_eq_lem_1769]
        ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right fst aux_sym_8380) le_rfl

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
