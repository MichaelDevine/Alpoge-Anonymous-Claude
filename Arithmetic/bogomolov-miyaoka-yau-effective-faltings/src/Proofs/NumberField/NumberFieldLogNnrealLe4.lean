import Proofs.General.AuxLemmas933
import Proofs.General.CardLe3

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349
open aux_sym_5167.E (auxDef_263 AuxNs6477)
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

section
variable {A : AuxStruct6} {n : ℕ} {K : aux_sym_190 A n}

private theorem aux_le_lem_1347 (h : K.AuxNs2514) {ℓ N X₀ h_step_54820 : ℝ} (hN : 1 ≤ N) (hℓ : 0 ≤ ℓ)
    (h_step_25557 : ℓ ≤ K.L) (h_step_36059 : 0 ≤ X₀) (h_step_15696 : K.L * X₀ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2)
    (h_step_33437 : 0 ≤ h_step_54820) (h_step_45848 : h_step_54820 ≤ N * (K.Q * K.lam)) :
    ℓ * (N * K.aux_sym_5656 50 * X₀ + K.aux_sym_5656 60 * (h_step_54820 + 2 * (N * K.aux_sym_5656 50)) + 1) ≤
      N * ((K.aux_sym_5656 9 - 2 * K.aux_sym_5656 10) * K.lam * K.J) := by
  have aux_sym_5952 := h.aux_lt_lem_956
  have aux_sym_6910 := h.aux_sym_9855
  have hQ := h.aux_lt_lem_1298
  have hL := h.aux_sym_9473
  have aux_sym_6804 : 0 ≤ N := zero_le_one.trans hN
  have hP : 0 ≤ N * (K.lam * K.J) := mul_nonneg aux_sym_6804 (mul_nonneg aux_sym_6910.le aux_sym_5952.le)
  have h_step_22920 : (K.Q : ℝ) ^ 8 * K.aux_sym_5656 50 = K.aux_sym_5656 42 :=
    h.aux_eq_lem_9808 (a := 8) (i := 42) (j := 50) (by norm_num)
  have h_step_43772 : (K.Q : ℝ) ^ 31 * K.aux_sym_5656 73 = K.aux_sym_5656 42 :=
    h.aux_eq_lem_9808 (a := 31) (i := 42) (j := 73) (by norm_num)
  have eL : K.L * K.aux_sym_5656 60 = K.aux_sym_5656 73 * K.J := aux_sym_190.AuxNs2514.aux_eq_lem_15160 60
  have b₁ : ℓ * (N * K.aux_sym_5656 50 * X₀) ≤ K.aux_sym_5656 42 * (N * (K.lam * K.J)) / 2 := by
    have hX : ℓ * X₀ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2 :=
      (mul_le_mul_of_nonneg_right h_step_25557 h_step_36059).trans h_step_15696
    calc ℓ * (N * K.aux_sym_5656 50 * X₀) = (N * K.aux_sym_5656 50) * (ℓ * X₀) := by ring
      _ ≤ (N * K.aux_sym_5656 50) * ((K.Q : ℝ) ^ 8 * K.lam * K.J / 2) :=
          mul_le_mul_of_nonneg_left hX (mul_nonneg aux_sym_6804 (h.aux_lt_lem_457 50).le)
      _ = K.aux_sym_5656 42 * (N * (K.lam * K.J)) / 2 := by rw [← h_step_22920]; ring
  have b₂ : ℓ * (K.aux_sym_5656 60 * (h_step_54820 + 2 * (N * K.aux_sym_5656 50))) ≤ K.aux_sym_5656 42 * (N * (K.lam * K.J)) := by
    have h_step_28278 : K.aux_sym_5656 50 ≤ K.lam := (h.aux_le_lem_9100 (Nat.zero_le 50)).trans_eq aux_sym_190.AuxNs2514.aux_eq_lem_16061
    have aux_sym_7472 : h_step_54820 + 2 * (N * K.aux_sym_5656 50) ≤ N * (K.Q * K.lam) + 2 * (N * K.lam) := by
      have := mul_le_mul_of_nonneg_left h_step_28278 aux_sym_6804
      linarith
    have h_step_21208 : (K.Q : ℝ) + 2 ≤ (K.Q : ℝ) ^ 31 := by
      have h1 := h.aux_le_lem_2126 (i := 1) (j := 31) (by norm_num)
      rw [pow_one] at h1
      linarith [h.aux_le_lem_5674]
    have h_step_14821 := (h.aux_lt_lem_457 60).le
    have h_step_8553 := (h.aux_lt_lem_457 73).le
    calc ℓ * (K.aux_sym_5656 60 * (h_step_54820 + 2 * (N * K.aux_sym_5656 50)))
        ≤ K.L * (K.aux_sym_5656 60 * (N * (K.Q * K.lam) + 2 * (N * K.lam))) :=
          mul_le_mul h_step_25557 (mul_le_mul_of_nonneg_left aux_sym_7472 h_step_14821)
            (mul_nonneg h_step_14821 (add_nonneg h_step_33437
              (mul_nonneg zero_le_two (mul_nonneg aux_sym_6804 (h.aux_lt_lem_457 50).le)))) hL.le
      _ = (K.aux_sym_5656 73 * ((K.Q : ℝ) + 2)) * (N * (K.lam * K.J)) := by
          rw [show K.L * (K.aux_sym_5656 60 * (N * (K.Q * K.lam) + 2 * (N * K.lam))) =
            (K.L * K.aux_sym_5656 60) * ((K.Q : ℝ) + 2) * (N * K.lam) by ring, eL]; ring
      _ ≤ (K.aux_sym_5656 73 * (K.Q : ℝ) ^ 31) * (N * (K.lam * K.J)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_step_21208 h_step_8553) hP
      _ = K.aux_sym_5656 42 * (N * (K.lam * K.J)) := by rw [← h_step_43772]; ring
  have b₃ : ℓ ≤ K.aux_sym_5656 42 * (N * (K.lam * K.J)) := by
    have h_step_3617 : K.L ≤ K.J := div_le_self aux_sym_5952.le (h.aux_le_lem_73 13)
    have h1 : 1 ≤ K.aux_sym_5656 42 * N * K.lam :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (h.aux_le_lem_8983 (by norm_num)) hN) h.aux_le_lem_6335
    calc ℓ ≤ K.J := h_step_25557.trans h_step_3617
      _ ≤ (K.aux_sym_5656 42 * N * K.lam) * K.J := le_mul_of_one_le_left aux_sym_5952.le h1
      _ = K.aux_sym_5656 42 * (N * (K.lam * K.J)) := by ring
  have hm : 2 * K.aux_sym_5656 10 + 3 * K.aux_sym_5656 42 ≤ K.aux_sym_5656 9 := by
    have c₁ := h.aux_le_lem_760 (i := 9) (j := 10) (by norm_num)
    have c₂ := h.aux_le_lem_760 (i := 41) (j := 42) (by norm_num)
    have c₃ := h.aux_le_lem_9100 (i := 9) (j := 41) (by norm_num)
    linarith [h.aux_lt_lem_457 9, h.aux_lt_lem_457 10, h.aux_lt_lem_457 42]
  have h_step_44034 := mul_le_mul_of_nonneg_right hm hP
  have h_step_18237 : 0 ≤ K.aux_sym_5656 42 * (N * (K.lam * K.J)) := mul_nonneg (h.aux_lt_lem_457 42).le hP
  have hsplit : ℓ * (N * K.aux_sym_5656 50 * X₀ + K.aux_sym_5656 60 * (h_step_54820 + 2 * (N * K.aux_sym_5656 50)) + 1) =
      ℓ * (N * K.aux_sym_5656 50 * X₀) + ℓ * (K.aux_sym_5656 60 * (h_step_54820 + 2 * (N * K.aux_sym_5656 50))) + ℓ := by ring
  have hgoal : N * ((K.aux_sym_5656 9 - 2 * K.aux_sym_5656 10) * K.lam * K.J) =
      K.aux_sym_5656 9 * (N * (K.lam * K.J)) - 2 * (K.aux_sym_5656 10 * (N * (K.lam * K.J))) := by ring
  have h_step_32948 : 2 * (K.aux_sym_5656 10 * (N * (K.lam * K.J))) + 3 * (K.aux_sym_5656 42 * (N * (K.lam * K.J))) ≤
      K.aux_sym_5656 9 * (N * (K.lam * K.J)) := by
    have : (2 * K.aux_sym_5656 10 + 3 * K.aux_sym_5656 42) * (N * (K.lam * K.J)) =
        2 * (K.aux_sym_5656 10 * (N * (K.lam * K.J))) + 3 * (K.aux_sym_5656 42 * (N * (K.lam * K.J))) := by ring
    linarith
  rw [hsplit, hgoal]
  linarith
end

theorem aux_lem_31659 : auxDef_7192 := by
  intro aux_sym_9492 aux_sym_5956 aux_sym_3845 aux_sym_8396 aux_sym_7655 aux_sym_4745 A n ι _ _ K dep τ h hs R q m hg N s t y
    hN hst hy
  have aux_sym_8801 := aux_sym_9492 K dep τ h hs
  have aux_sym_4045 := aux_sym_5956 K dep τ h hs
  have hq : (1 : ℝ) ≤ ((q : ℕ) : ℝ) := by exact_mod_cast q.2.one_lt.le
  have aux_sym_5417 : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg hq
  have h_step_6812 : 0 ≤ (m : ℝ) * Real.log ((q : ℕ) : ℝ) := mul_nonneg (Nat.cast_nonneg _) aux_sym_5417
  have h_step_25557 : (m : ℝ) * Real.log ((q : ℕ) : ℝ) ≤ K.L := hg.hi.trans (by linarith [h.aux_sym_9445.1])
  obtain ⟨a, h_step_48214, h_step_35578, h_step_2669, h_step_48953⟩ :=
    aux_sym_3845 K dep τ h hs N s t ((m : ℝ) * Real.log ((q : ℕ) : ℝ)) hst hg.lo
  have h_step_23164 : K.aux_sym_8586 R.Z (K.aux_sym_6674 (aux_sym_6119 K dep)) a y (N * K.aux_sym_5656 50) 10 (K.Q ^ 10) :=
    aux_sym_8396 K h (aux_sym_363 K dep τ) R.Z a ((N : ℝ≥0) • G.wt dep s t) y _ _ _ R.aux_sym_662.1 aux_sym_8801.aux_sym_11033 aux_sym_8801.kind.2
      h_step_48214 h_step_35578 hy
  have aux_sym_425 : K.S.AuxStruct302 R.Z ((10 : ℕ) * K.π) :=
    ((aux_sym_7655 K h).2 R.Z (aux_decl_53 K dep τ) R.aux_sym_662 aux_sym_8801.card.1).1 (fun α => (aux_sym_8801.size α).2) 10 (by norm_num)
  have hc : K.Q ^ 10 + 1 ≤ K.Q ^ 59 := by
    have h1 := h.aux_le_lem_7539 (i := 10) (j := 59) (by norm_num)
    have h2 := h.aux_le_lem_971 10
    omega
  have dst := (aux_sym_4745 K h R.Z (K.aux_sym_6674 (aux_sym_6119 K dep)) a (aux_decl_275 K dep τ) y R.y₀ (N * K.aux_sym_5656 50) (K.aux_sym_5656 60)
    10 100 (K.Q ^ 10) 1 aux_sym_425 h_step_23164 R.fld_1797 le_rfl (by norm_num) hc).2.1
  have aux_sym_5047 := ((A.aux_sym_68 q).dist_eq_zero_lem_4 y ((m : ℝ≥0) • R.y₀)).1
  rw [aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_10020.eq_of_nnreal_lem_359, NNReal.coe_natCast] at aux_sym_5047
  have hb : Real.log ((q : ℕ) : ℝ) * ((m : ℝ) * aux_sym_6129 y.aux_sym_2728 R.y₀.aux_sym_2728) ≤
      Real.log ((q : ℕ) : ℝ) * (A.aux_sym_68 q).b y (R.aux_sym_283 q m) :=
    mul_le_mul_of_nonneg_left aux_sym_5047 aux_sym_5417
  have h_step_36059 : 0 ≤ aux_sym_1573 K.S (aux_decl_275 K dep τ) 0 := by unfold aux_sym_1573; exact Real.sqrt_nonneg _
  have h_step_33437 : 0 ≤ aux_sym_1573 K.S a 0 := by unfold aux_sym_1573; exact Real.sqrt_nonneg _
  have hI : (m : ℝ) * Real.log ((q : ℕ) : ℝ) * (aux_decl_973 K.S (fun x => (a x : ℝ))
      (fun x => (aux_decl_275 K dep τ x : ℝ)) - (N * K.aux_sym_5656 50 * aux_sym_1573 K.S (aux_decl_275 K dep τ) 0 +
        K.aux_sym_5656 60 * (aux_sym_1573 K.S a 0 + 2 * (N * K.aux_sym_5656 50)) + 1)) ≤
      (m : ℝ) * Real.log ((q : ℕ) : ℝ) * aux_sym_6129 y.aux_sym_2728 R.y₀.aux_sym_2728 :=
    mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 dst).1]) h_step_6812
  have h_step_1806 := aux_le_lem_1347 h (N := N) (Nat.one_le_cast.2 hN) h_step_6812 h_step_25557 h_step_36059 aux_sym_4045.all h_step_33437 h_step_2669
  linarith [h_step_48953, hI, hb, h_step_1806]

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
