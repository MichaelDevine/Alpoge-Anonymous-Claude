module
public import Proofs.MvPolynomial.MvpolyExpLog

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303.AuxNs47
open MvPolynomial aux_sym_5167.V.aux_sym_7037
open aux_sym_5167.aux_sym_10678.AuxNs6472 (aux_sym_270 mvpolyCoeffSumDef_18)
open Fintype (card)

namespace AuxNs2215

theorem aux_sym_7553 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem aux_lem_3480 {ι : Type} {N N' m m' : ℕ} {J : ℝ} {y : ι → ℚ} (hN : N ≤ N') (hm : m ≤ m')
    (h : mvpolyAevalDef_65 N' m J y) : mvpolyAevalDef_65 N m' J y := by
  intro H hH hs
  refine h H hH ⟨hs.1.trans hN, fun b => ?_⟩
  have h0 : 0 ≤ aux_sym_5167.aux_sym_17 (H.coeff b) := Real.log_nonneg (le_max_left _ _)
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) h0).trans (hs.2 b)

theorem log_le_of_exp_lem_2 {P X Y : ℕ} {J : ℝ} (hP : 0 < P) (hX : 2 ≤ X)
    (aux_sym_5952 : 4 * (P : ℝ) * Real.log X ≤ J) (hY : Y ≤ max X ⌈Real.exp (J / ((2 * P : ℕ) : ℝ))⌉₊) :
    (P : ℝ) * Real.log Y ≤ J := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hX2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have aux_sym_7560 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_step_43411 : 0 ≤ (P : ℝ) * Real.log X := mul_nonneg hP'.le (aux_sym_7560.le.trans hX2)
  have h_step_35628 : 0 ≤ J := by linarith
  rcases Nat.eq_zero_or_pos Y with rfl | h_step_33655
  · simpa using h_step_35628
  have h_step_52911 : (0 : ℝ) < Y := by exact_mod_cast h_step_33655
  rcases le_max_iff.1 hY with h | h
  · have h1 : Real.log Y ≤ Real.log X := Real.log_le_log h_step_52911 (by exact_mod_cast h)
    nlinarith [mul_le_mul_of_nonneg_left h1 hP'.le]
  · set t := J / ((2 * P : ℕ) : ℝ) with ht
    have aux_sym_9449 : 0 ≤ t := div_nonneg h_step_35628 (by positivity)
    have hE : (Y : ℝ) ≤ 2 * Real.exp t := by
      have h1 : (Y : ℝ) ≤ ⌈Real.exp t⌉₊ := by exact_mod_cast h
      have h2 := Nat.ceil_lt_add_one (Real.exp_pos t).le
      have h3 : 1 ≤ Real.exp t := Real.one_le_exp aux_sym_9449
      linarith
    have aux_sym_5417 : Real.log Y ≤ Real.log 2 + t := by
      calc Real.log Y ≤ Real.log (2 * Real.exp t) := Real.log_le_log h_step_52911 hE
        _ = Real.log 2 + t := by rw [Real.log_mul (by norm_num) (Real.exp_pos t).ne', Real.log_exp]
    have h_step_26073 : (P : ℝ) * t = J / 2 := by
      rw [ht]; push_cast; field_simp
    nlinarith [mul_le_mul_of_nonneg_left aux_sym_5417 hP'.le, mul_le_mul_of_nonneg_left hX2 hP'.le]

theorem finset_lem_39 {σ τ : Type} [Fintype τ] (X L : ℕ) (p : σ → ℚ) (ω : τ → ℚ) :
    System X L p ω Finset.univ :=
  ⟨0, fun _ => ⟨by simp, by simp [mvpolyCoeffSumDef_18]⟩,
    ⟨fun i hi => absurd (Finset.mem_univ i) hi, fun v aux_sym_6589 _ => funext fun l => aux_sym_6589 l (Finset.mem_univ l)⟩⟩

theorem aux_sym_302 (h_step_49494 : AuxNs57) (aux_sym_4697 : AuxNs4506) (h_step_50180 : auxDef_12939) {s : ℕ} {τ : Type} [Fintype τ]
    [DecidableEq τ] {a X L A m : ℕ} {J : ℝ} {p : Fin s → ℚ} {ω : τ → ℚ} (hs : s + card τ ≤ a)
    (hA : aux_sym_4185 a 3 ≤ A) (h_step_4123 : a ≤ L) (hL : 0 < L) (hX : 2 ≤ X)
    (aux_sym_5952 : ((m + 2) ^ size (A ^ (2 * card τ + 2) * L) : ℕ) * Real.log X ≤ J)
    (hp : mvpolyAevalDef_65 (size (A ^ (2 * card τ + 2) * L)) m J p) {i Y : ℕ} {U : Finset τ}
    (hU : U.card + i ≤ card τ) (hXY : X ≤ Y)
    (hY : Y ≤ max X ⌈Real.exp (J / ((2 * (aux_sym_177 a A L m (card τ) i + 2) ^
      size (A * (aux_sym_217 a A L i + aux_sym_4185 a 1)) : ℕ) : ℝ))⌉₊)
    (h_step_17762 : System Y (aux_sym_217 a A L i) p ω U) :
    (∃ (U : Finset τ) (X' L' m' : ℕ), X ≤ X' ∧ L ≤ L' ∧ L' + aux_sym_4185 a 1 ≤ A ^ (2 * card τ + 1) * L ∧
      System X' L' p ω U ∧ ((m' + 2) ^ size (A * (L' + aux_sym_4185 a 1)) : ℕ) * Real.log X' ≤ J ∧
      mvpolyAevalDef_65 (size (A * (L' + aux_sym_4185 a 1))) m' J (Sum.elim p (ω ∘ Subtype.val : U → ℚ))) ∨
    ∃ (U' : Finset τ) (Y' : ℕ), U'.card + (i + 1) ≤ card τ ∧ X ≤ Y' ∧
      Y' ≤ max X ⌈Real.exp (J / ((2 * (aux_sym_177 a A L m (card τ) (i + 1) + 2) ^
        size (A * (aux_sym_217 a A L (i + 1) + aux_sym_4185 a 1)) : ℕ) : ℝ))⌉₊ ∧
      System Y' (aux_sym_217 a A L (i + 1)) p ω U' := by
  have hi : i ≤ card τ := by omega
  have h_step_7159 : 0 < aux_sym_4185 a 3 := by unfold aux_sym_4185; positivity
  have hA1 : 0 < A := by omega
  obtain ⟨hr0, h_step_37784, h_step_45546, hrec⟩ := h_step_50180 a A L m (card τ) X J hA hL hX (by omega) aux_sym_5952 i hi
  obtain ⟨h_step_26368, -, hli⟩ := aux_sym_4697 a A L i hA hL
  have h_step_43164 : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have h_step_35628 : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _) h_step_43164) aux_sym_5952
  have aux_sym_5406 : A ^ (2 * i + 1) * L ≤ A ^ (2 * card τ + 1) * L :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hA1 (by omega))
  have hℓ : A * (aux_sym_217 a A L i + aux_sym_4185 a 1) ≤ A ^ (2 * card τ + 2) * L :=
    calc A * (aux_sym_217 a A L i + aux_sym_4185 a 1) ≤ A * (A ^ (2 * card τ + 1) * L) :=
          Nat.mul_le_mul_left _ (hli.trans aux_sym_5406)
      _ = A ^ (2 * card τ + 2) * L := by ring
  have h_step_44450 : aux_sym_217 a A L i + aux_sym_4185 a 1 ≤ A * (aux_sym_217 a A L i + aux_sym_4185 a 1) := Nat.le_mul_of_pos_left _ hA1
  by_cases hno : mvpolyAevalDef_65 (size (A * (aux_sym_217 a A L i + aux_sym_4185 a 1))) (aux_sym_177 a A L m (card τ) i) J
      (Sum.elim p (ω ∘ Subtype.val : U → ℚ))
  · refine Or.inl ⟨U, Y, aux_sym_217 a A L i, aux_sym_177 a A L m (card τ) i, hXY, h_step_26368, hli.trans aux_sym_5406, h_step_17762, ?_, hno⟩
    have hP : 0 < (aux_sym_177 a A L m (card τ) i + 2) ^ size (A * (aux_sym_217 a A L i + aux_sym_4185 a 1)) := by positivity
    exact AuxNs2215.log_le_of_exp_lem_2 hP hX h_step_45546 hY
  rcases h_step_49494 s τ a Y (aux_sym_217 a A L i) (A * (aux_sym_217 a A L i + aux_sym_4185 a 1)) (aux_sym_177 a A L m (card τ) i) J p ω U hs
      (by omega) (by omega) hr0 (hX.trans hXY) h_step_17762 hno with hd | ⟨j, hj, h_step_34879⟩
  · exact absurd (AuxNs2215.aux_lem_3480 (AuxNs2215.aux_sym_7553 hℓ) h_step_37784 hp) hd
  have hcard := Finset.card_erase_of_mem hj
  have hpos := Finset.card_pos.2 ⟨j, hj⟩
  have hr := hrec (by omega)
  set P := (aux_sym_177 a A L m (card τ) i + 2) ^ size (A * (aux_sym_217 a A L i + aux_sym_4185 a 1)) with h_step_45036
  set Q := (aux_sym_177 a A L m (card τ) (i + 1) + 2) ^ size (A * (aux_sym_217 a A L (i + 1) + aux_sym_4185 a 1)) with h_step_49587
  have hQP : 2 * Q ≤ 2 * P := by
    have : aux_sym_177 a A L m (card τ) i + 2 ≤ P :=
      Nat.le_self_pow (by unfold size; positivity) _
    omega
  have hQ : 0 < 2 * Q := by positivity
  have hmono : ⌈Real.exp (J / ((2 * P : ℕ) : ℝ))⌉₊ ≤ ⌈Real.exp (J / ((2 * Q : ℕ) : ℝ))⌉₊ :=
    Nat.ceil_mono (Real.exp_le_exp.2 (div_le_div_of_nonneg_left h_step_35628 (by exact_mod_cast hQ)
      (by exact_mod_cast hQP)))
  refine Or.inr ⟨U.erase j, max Y ⌈Real.exp (J / (aux_sym_177 a A L m (card τ) i : ℝ))⌉₊, by omega,
    le_max_of_le_left hXY, ?_, h_step_34879⟩
  rw [hr]
  exact max_le (hY.trans (max_le_max le_rfl hmono)) (le_max_right _ _)

end AuxNs2215

theorem aux_lem_3620 : AuxNs2215 := by
  intro h_step_49494 aux_sym_4697 h_step_50180 s τ _ _ a X L A m J p ω hs hA h_step_4123 hL hX aux_sym_5952 hp
  by_contra aux_sym_8036
  have key : ∀ i, ∃ (U : Finset τ) (Y : ℕ), U.card + i ≤ card τ ∧ X ≤ Y ∧
      Y ≤ max X ⌈Real.exp (J / ((2 * (aux_sym_177 a A L m (card τ) i + 2) ^
        size (A * (aux_sym_217 a A L i + aux_sym_4185 a 1)) : ℕ) : ℝ))⌉₊ ∧ System Y (aux_sym_217 a A L i) p ω U := by
    intro i
    induction i with
    | zero => exact ⟨Finset.univ, X, by simp, le_rfl, le_max_left _ _, AuxNs2215.finset_lem_39 X L p ω⟩
    | succ i ih =>
      obtain ⟨U, Y, hU, hXY, hY, h_step_17762⟩ := ih
      exact (AuxNs2215.aux_sym_302 h_step_49494 aux_sym_4697 h_step_50180 hs hA h_step_4123 hL hX aux_sym_5952 hp hU hXY hY h_step_17762).resolve_left aux_sym_8036
  obtain ⟨U, Y, hU, -⟩ := key (card τ + 1)
  omega

end aux_sym_5167.V.AuxNs1303.AuxNs47
