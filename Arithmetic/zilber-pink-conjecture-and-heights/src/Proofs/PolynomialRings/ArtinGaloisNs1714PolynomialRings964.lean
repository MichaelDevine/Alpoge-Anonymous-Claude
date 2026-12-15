import Mathlib
import Proofs.ArtinGalois.ArtinGaloisNs1714PolynomialRingsNs756

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs1714

open MvPolynomial MatrixLinearNs2726

namespace D

theorem polynomial_rings_prop_lem_964 {ι : Type} [Fintype ι] [DecidableEq ι] {c : ℕ} {K : ArtinGaloisNs950 c} {S : ℕ} {L : List (CoreArithmeticNs2252 ι)}
    {g : CoreArithmeticNs2252 ι} {Λ : Finset ι} {T : ℝ} {P P' : Finset (ι → ℝ)} (h : ArtinGaloisNs2300 K S L g Λ T P) (h' : P' ⊆ P) :
    ArtinGaloisNs2300 K S L g Λ T P' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun p hp => ⟨(h.2.2.2.2 p (h' hp)).1, (h.2.2.2.2 p (h' hp)).2.1,
    fun p' hp' => (h.2.2.2.2 p (h' hp)).2.2 p' (h' hp')⟩⟩

theorem polynomial_rings_eq_lem_2832 {ι : Type} {d : ℕ} {P : Finset (ι → ℝ)} (hP : P.Nonempty) : ¬ IsMvpolyPolyTotDegExistsPred24 d ∅ P := by
  rintro ⟨G, h0, -, h1, h2⟩
  obtain ⟨p, hp⟩ := hP
  have h3 : G = C (G.coeff 0) :=
    vars_eq_empty_iff_eq_C.1 (Finset.eq_empty_of_forall_notMem fun i hi => Finset.notMem_empty _ (h1 i hi))
  have h4 := h2 p hp
  rw [h3, eval_C] at h4
  exact h0 (by rw [h3, h4, C_0])

open Classical in
theorem core_arithmetic_eq_lem_18102 {ι : Type} [DecidableEq ι] (Λ : Finset ι) (d : ℕ) (κ B : ℝ) (hκ : 1 ≤ κ) (hB : 0 ≤ B)
    (Q : Finset (ι → ℝ) → Prop) (hQ : ∀ P P', Q P → P' ⊆ P → Q P')
    (step : ∀ P J, Q P → J ⊆ Λ → (∀ j ∈ Λ, j ∉ J → IsMvpolyPolyTotDegExistsPred24 d (insert j J) P) → P.Nonempty →
      ∃ P', CoreArithmeticNs230 κ P P' ∧ (IsMvpolyPolyTotDegExistsPred24 d J P' ∨ (P'.card : ℝ) ≤ B)) (m : ℕ) :
    ∀ P, Q P → (Λ.powerset.filter fun J => ¬ IsMvpolyPolyTotDegExistsPred24 d J P).card ≤ m → (P.card : ℝ) ≤ κ ^ m * B := by
  induction m with
  | zero =>
    intro P _ hm
    rcases P.eq_empty_or_nonempty with rfl | hP
    · simpa using hB
    · have h0 : 0 < (Λ.powerset.filter fun J => ¬ IsMvpolyPolyTotDegExistsPred24 d J P).card :=
        Finset.card_pos.2 ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset Λ, polynomial_rings_eq_lem_2832 (d := d) hP⟩⟩
      omega
  | succ m ih =>
    intro P hP hm
    have h_ne_zero_hyp_520 : 0 ≤ κ := by linarith
    rcases P.eq_empty_or_nonempty with rfl | coeff_ne_zero_of_val_lem
    · simpa using mul_nonneg (pow_nonneg h_ne_zero_hyp_520 _) hB
    obtain ⟨J, matrix_eq_zero_lem_168, hmax⟩ := Finset.exists_max_image (Λ.powerset.filter fun J => ¬ IsMvpolyPolyTotDegExistsPred24 d J P)
      Finset.card ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset Λ, polynomial_rings_eq_lem_2832 coeff_ne_zero_of_val_lem⟩⟩
    have h_eq_hyp_3926 := Finset.mem_powerset.1 (Finset.mem_filter.1 matrix_eq_zero_lem_168).1
    obtain ⟨P', ⟨h1, h2⟩, h3⟩ := step P J hP h_eq_hyp_3926 (fun j hj hj' => by
      by_contra hno
      have h4 := hmax _ (Finset.mem_filter.2
        ⟨Finset.mem_powerset.2 (Finset.insert_subset hj h_eq_hyp_3926), hno⟩)
      rw [Finset.card_insert_of_notMem hj'] at h4
      omega) coeff_ne_zero_of_val_lem
    refine h2.trans ?_
    rw [pow_succ', mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ h_ne_zero_hyp_520
    rcases h3 with h3 | h3
    · refine ih P' (hQ P P' hP h1) (Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card ⟨?_, ?_⟩) hm))
      · intro J' hJ'
        refine Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hJ').1, ?_⟩
        rintro ⟨G, a, b, c, e⟩
        exact (Finset.mem_filter.1 hJ').2 ⟨G, a, b, c, fun p hp => e p (h1 hp)⟩
      · exact fun h => (Finset.mem_filter.1 (h matrix_eq_zero_lem_168)).2 h3
    · exact h3.trans (le_mul_of_one_le_left hB (one_le_pow₀ hκ))

end D

theorem core_arithmetic_eq_lem_5578 (al : MatrixLinearNs2726.ArtinGaloisStruct436) (IsAbelianHeightsLePred24 : IsCardEqZeroPred2) (low : IsMatrixLinearLePred112) : IsCardLePred72 := by
  classical
  intro c K ι _ _ S L g Λ T P hD
  obtain ⟨h_step_hyp_48406, hι, -⟩ := K.out hD.1
  have hT := hD.2.2.1
  have witt_subspace_eq_lem_3180 := (al.2.2 0 0 S S).2.2 h_step_hyp_48406
  have p0 : 0 < 2 ^ S := by positivity
  have e1 : S ≤ 8 * S ^ 3 * 2 ^ S :=
    le_trans (le_trans (Nat.le_self_pow (by norm_num) S) (Nat.le_mul_of_pos_left _ (by norm_num)))
      (Nat.le_mul_of_pos_right _ p0)
  have e2 : 8 * S ^ 3 * 2 ^ S ≤ 2 ^ (2 * S) := by
    rw [two_mul S, pow_add]
    refine Nat.mul_le_mul_right _ (le_trans ?_ witt_subspace_eq_lem_3180)
    rw [pow_succ' S 3]
    exact Nat.mul_le_mul_right _ (by omega)
  have core_arithmetic_le_lem_1694 : 2 ^ S ≤ absDef_436 (Λ.card + c + 8) S := (al.2.2 1 _ S S).2.1 (by omega) le_rfl
  have y2 : absDef_436 (c + 1) S ≤ absDef_436 (Λ.card + c + 8) S := (al.2.2 _ _ S S).2.1 (by omega) le_rfl
  have h_val_hyp_172 : 2 ^ 2 ^ absDef_436 (Λ.card + c + 8) S ≤ absDef_436 (Λ.card + c + 11) S :=
    (al.2.2 (Λ.card + c + 8 + 1 + 1) _ S S).2.1 (by omega) le_rfl
  have IsWittSubspaceLtPred50 : 16 ≤ absDef_436 (Λ.card + c + 8) S := (al.2.2 0 _ 16 S).2.1 (by omega) h_step_hyp_48406
  have h_eventually_hyp_96 := (al.2.2 0 0 _ S).2.2 IsWittSubspaceLtPred50
  have h := D.core_arithmetic_eq_lem_18102 Λ ((2 * (8 * S ^ 3 * 2 ^ S)) ^ S)
    (absDef_436 (Λ.card + c + 8) S * T ^ (8 * (S : ℝ) ^ 2 / (8 * S ^ 3 * 2 ^ S : ℕ))) (absDef_436 (c + 1) S)
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast le_trans p0 core_arithmetic_le_lem_1694)
      (Real.one_le_rpow hT (by positivity))) (by positivity) (ArtinGaloisNs2300 K S L g Λ T)
    (fun _ _ a b => D.polynomial_rings_prop_lem_964 a b) (fun P J a b e f => by
      obtain ⟨P', h1, h2⟩ := low c K ι S _ L g Λ J T P a e1 e2 b e f
      refine ⟨P', h1, h2.imp_right ?_⟩
      rintro ⟨p', h3, h4⟩
      exact_mod_cast IsAbelianHeightsLePred24 c K ι S L g Λ T P' (D.polynomial_rings_prop_lem_964 a h1.1) p' h3 h4) (2 ^ S) P hD
    ((Finset.card_filter_le _ _).trans (by
      rw [Finset.card_powerset]
      exact Nat.pow_le_pow_right (by norm_num) ((Finset.card_le_univ Λ).trans hι)))
  refine h.trans ?_
  have S0 : (0 : ℝ) < S := by exact_mod_cast (by omega : 0 < S)
  have matrix_linear_eq_lem_9940 : (T ^ (8 * (S : ℝ) ^ 2 / (8 * S ^ 3 * 2 ^ S : ℕ))) ^ 2 ^ S = T ^ (1 / (S : ℝ)) := by
    rw [← Real.rpow_mul_natCast (by linarith)]
    congr 1
    push_cast
    field_simp
  rw [mul_pow, matrix_linear_eq_lem_9940, mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith) _)
  generalize absDef_436 (Λ.card + c + 8) S = Y at core_arithmetic_le_lem_1694 y2 h_val_hyp_172 IsWittSubspaceLtPred50 h_eventually_hyp_96
  have h5 : Y ^ 2 ^ S * absDef_436 (c + 1) S ≤ 2 ^ 2 ^ Y :=
    calc Y ^ 2 ^ S * absDef_436 (c + 1) S ≤ Y ^ Y * Y :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) core_arithmetic_le_lem_1694) y2
      _ = Y ^ (Y + 1) := (pow_succ _ _).symm
      _ ≤ (2 ^ Y) ^ (Y + 1) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ (Y * (Y + 1)) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ 2 ^ Y := Nat.pow_le_pow_right (by norm_num) (le_trans (by
          have core_arithmetic_eq_lem_23628 : Y + 1 ≤ Y ^ 3 := by
            have : 16 * 16 ≤ Y * Y := Nat.mul_le_mul IsWittSubspaceLtPred50 IsWittSubspaceLtPred50
            nlinarith
          rw [pow_succ' Y 3]
          exact Nat.mul_le_mul_left _ core_arithmetic_eq_lem_23628) h_eventually_hyp_96)
  exact_mod_cast h5.trans h_val_hyp_172

end ArtinGaloisNs1714
