import Proofs.MatrixLinear.ConstantTuplePolynomialRingsLe
import Proofs.PolynomialRings.ConstantTuplePolynomialRingsLe

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.ConstantTuple
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

namespace PolynomialRingsNs798

theorem log_eq_zero_lem_44 : artinGaloisDef 0 = 0 := by simp [artinGaloisDef]

theorem log_le_lem_918 (k : ℕ) {a B : ℕ} (h : a ≤ B) :
    artinGaloisDef (a : ℤ) ≤ (k + 1 : ℝ) * Real.log ((B + 2) * (k + 1)) := by
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hB : (0:ℝ) ≤ B := Nat.cast_nonneg B
  have h_step_hyp_15194 : (a:ℝ) ≤ B := by exact_mod_cast h
  have h1 : (1:ℝ) ≤ ((B:ℝ) + 2) * (k + 1) := by nlinarith
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log (((B:ℝ) + 2) * (k + 1)) := Real.log_nonneg h1
  have hmax : max 1 |((a : ℤ) : ℝ)| ≤ ((B:ℝ) + 2) * (k + 1) := by
    refine max_le h1 ?_
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg a)]
    nlinarith
  have h2 : artinGaloisDef (a : ℤ) ≤ Real.log (((B:ℝ) + 2) * (k + 1)) :=
    Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
  nlinarith

theorem IsValIffPred12 (h_step_hyp_13094 : IsLogLePred80) {k s d n : ℕ} (hk : 1 ≤ k) (hs : s ≤ k) (hd : d ≤ k) (hn : n ≤ k) :
    (24 : ℝ) ≤ constantSizeC k ∧ 2 / (constantSizeC k : ℝ) ≤ polynomialRingsDef_244 k / k ∧ polynomialRingsDef_244 k / k ≤ 1 / 12 ∧
    (k + 1 : ℝ) * Real.log ((matrix_linear_eq_of_cont_lem_18 d n k s + 2) * (k + 1)) + 2 ≤ polynomialRingsDef_244 k / k * constantSizeC k := by
  obtain ⟨-, -, -, -, hg, -, hlast⟩ := h_step_hyp_13094 k s hk hs
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hR1 : (1:ℝ) ≤ constantSizeC k := by exact_mod_cast polynomial_rings_le_lem_1550 k
  have prop_fld_1940 : (1:ℝ) ≤ (k:ℝ) ^ 3 := one_le_pow₀ hk'
  have he : polynomialRingsDef_244 k / k = 1 / (12 * (k:ℝ) ^ 3) := by unfold polynomialRingsDef_244; ring
  have h_log_hyp_282 : 0 ≤ Real.log (constantSizeC k : ℝ) := Real.log_nonneg hR1
  have h_log_eq_hyp_6 : 0 ≤ Real.log ((k:ℝ) + 1) := Real.log_nonneg (by linarith)
  have hpos : (0:ℝ) < 12 * (k:ℝ) ^ 3 := by positivity
  have h2 : 2 ≤ (constantSizeC k : ℝ) / (12 * (k:ℝ) ^ 3) := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ k) h_log_hyp_282, mul_nonneg (by linarith : (0:ℝ) ≤ k) h_log_eq_hyp_6]
  have h_le_hyp_12202 : 24 * (k:ℝ) ^ 3 ≤ constantSizeC k := by rw [le_div_iff₀ hpos] at h2; linarith
  refine ⟨by nlinarith, ?_, ?_, (hg d n hd hn).2.1⟩
  · rw [he, div_le_div_iff₀ (by linarith) hpos]; nlinarith
  · rw [he, div_le_div_iff₀ hpos (by norm_num)]; nlinarith

theorem absDef_20 {t R J : ℝ} (matrix_eq_zero_lem_168 : 0 ≤ J) (ht : 1 / R ≤ t) : artinGaloisDef 0 ≤ (t - 1 / R) * J := by
  rw [log_eq_zero_lem_44]; exact mul_nonneg (by linarith) matrix_eq_zero_lem_168

theorem polynomial_rings_le_lem_12 {a τ t e R J : ℝ} (matrix_eq_zero_lem_168 : 0 ≤ J) (ha : a ≤ τ * J) (ht : τ + e ≤ t) (he : 1 / R ≤ e) :
    a ≤ (t - 1 / R) * J := by
  have h := mul_le_mul_of_nonneg_right (show τ ≤ t - 1 / R by linarith) matrix_eq_zero_lem_168
  linarith

theorem polynomial_rings_le_lem_2 {a t R J : ℝ} (ht : t = 1) (matrix_eq_zero_lem_168 : 0 ≤ J) (ha : a ≤ J / 4) (hR : 24 ≤ R) :
    a ≤ (t - 1 / R) * J := by
  subst ht
  have h1 : 1 / R ≤ 3 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h := mul_le_mul_of_nonneg_right h1 matrix_eq_zero_lem_168
  nlinarith

theorem polynomial_rings_le_lem_128 {a t R J : ℝ} (ht : t = 1) (matrix_eq_zero_lem_168 : 0 ≤ J) (ha : a ≤ J / 4) (hR : 24 ≤ R) :
    2 * a ≤ (t - 1 / R) * J := by
  subst ht
  have h1 : 1 / R ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h := mul_le_mul_of_nonneg_right h1 matrix_eq_zero_lem_168
  nlinarith

theorem polynomial_rings_le_lem_16 {a L t τ e R J : ℝ} (ha : a ≤ L) (hL : L + 2 ≤ e * R) (ht : τ + e ≤ t) (hτ : 0 ≤ τ)
    (he : 2 / R ≤ e) (hR : 0 < R) (h_le_hyp_8764 : R ≤ J) : a ≤ (t - 1 / R) * J := by
  have hr : 0 < 1 / R := by positivity
  have h2 : 2 * (1 / R) ≤ e := by rw [show 2 * (1 / R) = 2 / R by ring]; exact he
  have h1 : 0 ≤ e - 1 / R := by linarith
  have h3 : (e - 1 / R) * R ≤ (t - 1 / R) * J := mul_le_mul (by linarith) h_le_hyp_8764 hR.le (by linarith)
  have h4 : (e - 1 / R) * R = e * R - 1 := by rw [sub_mul, one_div, inv_mul_cancel₀ hR.ne']
  linarith

theorem polynomial_rings_le_lem_1128 {a t L Q' R J e : ℝ} (ht : t = 1) (ha : a ≤ J / Q' + L) (hQ' : R ≤ Q') (hR : 24 ≤ R)
    (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12) (h_le_hyp_8764 : R ≤ J) : a ≤ (t - 1 / R) * J := by
  subst ht
  have h_lt_hyp_346 : 0 < R := by linarith
  have h_lt_hyp_1466 : 0 ≤ J := by linarith
  have h1 : J / Q' ≤ J / R := div_le_div_of_nonneg_left h_lt_hyp_1466 h_lt_hyp_346 hQ'
  have h2 : J / R ≤ J / 24 := div_le_div_of_nonneg_left h_lt_hyp_1466 (by norm_num) hR
  have h3 : e * R ≤ R / 12 := by nlinarith
  have h4 : (1 - 1 / R) * J = J - J / R := by ring
  rw [h4]; linarith

theorem coreArithmeticDef_32 {Q J : ℝ} (matrix_eq_zero_lem_168 : 0 ≤ J) : Q * artinGaloisDef 0 ≤ J := by rw [log_eq_zero_lem_44, mul_zero]; exact matrix_eq_zero_lem_168

theorem idealDef_4 {a L Q R J e : ℝ} (hQ : 0 ≤ Q) (ha : a ≤ L) (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12)
    (hR : 0 < R) (matrix_eq_zero_lem_168 : (Q + 1) * R ≤ J) : Q * a ≤ J := by
  have h1 : L ≤ R := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left (ha.trans h1) hQ
  nlinarith

theorem polynomial_rings_le_lem_6 {a L Q Q' R J e : ℝ} (hQ : 0 ≤ Q) (ha : a ≤ J / Q' + L) (hQ' : (Q + 1) * R ≤ Q') (hR : 24 ≤ R)
    (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12) (matrix_eq_zero_lem_168 : (Q + 1) * R ≤ J) : Q * a ≤ J := by
  have h_lt_hyp_346 : 0 < R := by linarith
  have h_lt_hyp_1466 : 0 ≤ J := by nlinarith
  have h_lt_hyp_912 : 0 < Q' := by nlinarith
  have h1 : Q / Q' ≤ 1 / R := by rw [div_le_div_iff₀ h_lt_hyp_912 h_lt_hyp_346]; nlinarith
  have h_eq_hyp_8490 : Q * (J / Q') ≤ J / R := by
    have := mul_le_mul_of_nonneg_right h1 h_lt_hyp_1466
    calc Q * (J / Q') = Q / Q' * J := by ring
      _ ≤ 1 / R * J := this
      _ = J / R := by ring
  have h2 : J / R ≤ J / 24 := div_le_div_of_nonneg_left h_lt_hyp_1466 (by norm_num) hR
  have h3 : L ≤ R / 12 := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 hQ
  have h5 := mul_le_mul_of_nonneg_left ha hQ
  have core_arithmetic_eq_lem_23628 : Q * R ≤ J := by nlinarith
  nlinarith

end PolynomialRingsNs798

open PolynomialRingsNs798 in
theorem polynomial_rings_le_lem_184 : IsMvpolyPolyCardLePred16 := by
  intro h_step_hyp_55094 h_step_hyp_13094 ι κ φ _ _ _ n s k c1 c2 matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 combinatoricsGraphDef_290 polynomial_rings_prop_lem_1164 Q J z ρ u g τ γ x matrix_eq_zero_lem_168 hH hA h_eq_hyp_534
  have hk : 1 ≤ k := by omega
  obtain ⟨h_step_hyp_9078, matrix_linear_eq_lem_6442, h_le_hyp_2690, hL⟩ := IsValIffPred12 h_step_hyp_13094 (d := Fintype.card ι) (n := n) hk polynomial_rings_prop_lem_1164 c1 combinatoricsGraphDef_290
  have h_lt_hyp_346 : (0:ℝ) < constantSizeC k := by linarith
  have hJ' : ((Q:ℝ) + 1) * (constantSizeC k : ℝ) ≤ J := by exact_mod_cast matrix_eq_zero_lem_168
  have h_ne_zero_hyp_604 : (0:ℝ) ≤ Q := Nat.cast_nonneg Q
  have h_le_hyp_8764 : (constantSizeC k : ℝ) ≤ J := by nlinarith
  have h_lt_hyp_600 : (0:ℝ) < J := by linarith
  have h_lt_hyp_1466 : (0:ℝ) ≤ J := h_lt_hyp_600.le
  have he1 : 1 / (constantSizeC k : ℝ) ≤ polynomialRingsDef_244 k / k := by
    have : 1 / (constantSizeC k : ℝ) ≤ 2 / (constantSizeC k : ℝ) := by gcongr; norm_num
    linarith
  have h_le_hyp_11200 : (constantSizeC k : ℝ) ≤ (((Q + 1) * constantSizeC k : ℕ) : ℝ) := by push_cast; nlinarith
  have h_le_hyp_4880 : ((Q:ℝ) + 1) * (constantSizeC k : ℝ) ≤ (((Q + 1) * constantSizeC k : ℕ) : ℝ) := by push_cast; exact le_rfl
  have h_lt_hyp_742 : 0 < (Q + 1) * constantSizeC k := Nat.mul_pos (Nat.succ_pos Q) (polynomial_rings_le_lem_1550 k)
  obtain ⟨hz, hρ, hu⟩ := hH
  have h_le_hyp_8702 : ∀ l, 0 ≤ τ l := fun l => by
    by_contra h
    push_neg at h
    have h0 : 0 ≤ artinGaloisDef (z l) := Real.log_nonneg (le_max_left _ _)
    have : τ l * J < 0 := mul_neg_of_neg_of_pos h h_lt_hyp_600
    linarith [(hz l).1]
  obtain ⟨-, hA2, -⟩ := hA
  have h_le_hyp_4090 : ∀ m, 1 / (constantSizeC k : ℝ) ≤ (absDef_454 x m : ℝ) := fun m => by linarith [(hA2 m).1, h_le_hyp_8702 m]
  have htT : ∀ l, 1 / (constantSizeC k : ℝ) ≤ (absDef_50 (κ := κ) x l : ℝ) := by
    have h1 : 1 / (constantSizeC k : ℝ) ≤ ((1 : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_one, div_le_one h_lt_hyp_346]; linarith
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact h_le_hyp_4090 m
    · exact h1
    · exact h1
    · exact h_le_hyp_4090 m
    · exact h1
  have hgp : ∀ (gp : ι → Fin (matrixLinearDef_164 ι n s k + 1)) m, ((gp m : ℕ)) ≤ matrix_linear_eq_of_cont_lem_18 (Fintype.card ι) n k s :=
    fun gp m => Nat.lt_succ_iff.mp (gp m).isLt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext l; rfl
  · intro v l
    change artinGaloisDef (artinGaloisDef_864 (s := s) (k := k) n z ρ u v l) ≤ ((absDef_50 (κ := κ) x l : ℝ) - 1 / (constantSizeC k : ℝ)) * J
    rcases v with _ | i | ⟨i, gp⟩ <;> rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact absDef_20 h_lt_hyp_1466 (htT _)
    · exact absDef_20 h_lt_hyp_1466 (htT _)
    · exact absDef_20 h_lt_hyp_1466 (htT _)
    · exact absDef_20 h_lt_hyp_1466 (htT _)
    · exact absDef_20 h_lt_hyp_1466 (htT _)
    · exact polynomial_rings_le_lem_12 h_lt_hyp_1466 (hz m).1 (hA2 m).1 he1
    · exact absDef_20 h_lt_hyp_1466 (htT _)
    · exact polynomial_rings_le_lem_2 NNReal.coe_one h_lt_hyp_1466 ((hu j j.2).1 f).2.2.2 h_step_hyp_9078
    · by_cases hji : j ≤ i
      · have core_arithmetic_eq_lem_15176 : artinGaloisDef_864 (s := s) (k := k) n z ρ u (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = z m :=
          if_pos hji
        rw [core_arithmetic_eq_lem_15176]; exact polynomial_rings_le_lem_12 h_lt_hyp_1466 (hz m).1 (hA2 m).1 he1
      · have core_arithmetic_eq_lem_15176 : artinGaloisDef_864 (s := s) (k := k) n z ρ u (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = 0 :=
          if_neg hji
        rw [core_arithmetic_eq_lem_15176]; exact absDef_20 h_lt_hyp_1466 (htT _)
    · exact absDef_20 h_lt_hyp_1466 (htT _)
    · exact polynomial_rings_le_lem_16 (log_le_lem_918 k (hgp gp m)) hL (hA2 m).1 (h_le_hyp_8702 m) matrix_linear_eq_lem_6442 h_lt_hyp_346 h_le_hyp_8764
    · exact polynomial_rings_le_lem_1128 NNReal.coe_one (h_step_hyp_55094 ι k _ (matrix_linear_eq_of_cont_lem_18 (Fintype.card ι) n k s) J (ρ c) (fun m => (gp m : ℕ)) c1 h_lt_hyp_742
        (hgp gp) (hρ c).1) h_le_hyp_11200 h_step_hyp_9078 hL h_le_hyp_2690 h_le_hyp_8764
    · exact polynomial_rings_le_lem_1128 NNReal.coe_one (h_step_hyp_55094 ι k _ (matrix_linear_eq_of_cont_lem_18 (Fintype.card ι) n k s) J (u j f) (fun m => (gp m : ℕ)) c1 h_lt_hyp_742
        (hgp gp) ((hu j j.2).1 f).1) h_le_hyp_11200 h_step_hyp_9078 hL h_le_hyp_2690 h_le_hyp_8764
    · by_cases hji : j ≤ i
      · have core_arithmetic_eq_lem_15176 : artinGaloisDef_864 (s := s) (k := k) n z ρ u (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) =
            ((gp m : ℕ) : ℤ) := if_pos hji
        rw [core_arithmetic_eq_lem_15176]; exact polynomial_rings_le_lem_16 (log_le_lem_918 k (hgp gp m)) hL (hA2 m).1 (h_le_hyp_8702 m) matrix_linear_eq_lem_6442 h_lt_hyp_346 h_le_hyp_8764
      · have core_arithmetic_eq_lem_15176 : artinGaloisDef_864 (s := s) (k := k) n z ρ u (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) = 0 :=
          if_neg hji
        rw [core_arithmetic_eq_lem_15176]; exact absDef_20 h_lt_hyp_1466 (htT _)
    · exact absDef_20 h_lt_hyp_1466 (htT _)
  · intro v core_arithmetic_eq_lem_15176 l
    change (Q : ℝ) * artinGaloisDef (artinGaloisDef_864 (s := s) (k := k) n z ρ u v l) ≤ J
    rcases v with _ | i | ⟨i, gp⟩
    · exact coreArithmeticDef_32 h_lt_hyp_1466
    · exact absurd rfl (core_arithmetic_eq_lem_15176 i)
    · rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact idealDef_4 h_ne_zero_hyp_604 (log_le_lem_918 k (hgp gp m)) hL h_le_hyp_2690 h_lt_hyp_346 hJ'
      · exact polynomial_rings_le_lem_6 h_ne_zero_hyp_604 (h_step_hyp_55094 ι k _ (matrix_linear_eq_of_cont_lem_18 (Fintype.card ι) n k s) J (ρ c) (fun m => (gp m : ℕ)) c1 h_lt_hyp_742
          (hgp gp) (hρ c).1) h_le_hyp_4880 h_step_hyp_9078 hL h_le_hyp_2690 hJ'
      · exact polynomial_rings_le_lem_6 h_ne_zero_hyp_604 (h_step_hyp_55094 ι k _ (matrix_linear_eq_of_cont_lem_18 (Fintype.card ι) n k s) J (u j f) (fun m => (gp m : ℕ)) c1 h_lt_hyp_742
          (hgp gp) ((hu j j.2).1 f).1) h_le_hyp_4880 h_step_hyp_9078 hL h_le_hyp_2690 hJ'
      · by_cases hji : j ≤ i
        · have core_arithmetic_eq_lem_15176 : artinGaloisDef_864 (s := s) (k := k) n z ρ u (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) =
              ((gp m : ℕ) : ℤ) := if_pos hji
          rw [core_arithmetic_eq_lem_15176]; exact idealDef_4 h_ne_zero_hyp_604 (log_le_lem_918 k (hgp gp m)) hL h_le_hyp_2690 h_lt_hyp_346 hJ'
        · have core_arithmetic_eq_lem_15176 : artinGaloisDef_864 (s := s) (k := k) n z ρ u (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) = 0 :=
            if_neg hji
          rw [core_arithmetic_eq_lem_15176]; exact coreArithmeticDef_32 h_lt_hyp_1466
      · exact coreArithmeticDef_32 h_lt_hyp_1466
  · intro r hr l
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    change polynomialRingsDef_1220 κ x i l = absDef_50 (κ := κ) x l ∨ (polynomialRingsDef_1220 κ x i l = 0 ∧ artinGaloisDef_864 (s := s) (k := k) n z ρ u (.inr (.inl i)) l = 0)
    unfold polynomialRingsDef_1220
    split_ifs with hl
    · exact Or.inl rfl
    · refine Or.inr ⟨rfl, ?_⟩
      rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact absurd (by simp [IsAbsLePred118]) hl
      · exact absurd (by simp [IsAbsLePred118]) hl
      · exact absurd (by simp [IsAbsLePred118]) hl
      · have hji : ¬ j ≤ i := fun h => hl (by simp [IsAbsLePred118, h])
        exact if_neg hji
      · exact absurd (by simp [IsAbsLePred118]) hl
  · intro r hr
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    refine ⟨?_, ?_⟩
    · intro pf hpf
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hpf
      have hfi : x.2.2.2 i f = true := (List.mem_filter.1 hf).2
      have hf' := (hu i i.2).1 f
      have core_arithmetic_prop_lem_2620 := h_eq_hyp_534 i f hfi
      rw [le_div_iff₀ h_lt_hyp_600] at core_arithmetic_prop_lem_2620
      change 0 < eval z (u i f) ∧ J / (constantSizeC k : ℝ) ≤ artinGaloisDef (eval z (u i f)) ∧
        2 * artinGaloisDef (eval z (u i f)) ≤ (((1 : ℝ≥0) : ℝ) - 1 / (constantSizeC k : ℝ)) * J
      refine ⟨hf'.2.2.1, ?_, polynomial_rings_le_lem_128 NNReal.coe_one h_lt_hyp_1466 hf'.2.2.2 h_step_hyp_9078⟩
      have : J / (constantSizeC k : ℝ) = 1 / (constantSizeC k : ℝ) * J := by ring
      rw [this]; exact core_arithmetic_prop_lem_2620
    · refine List.pairwise_map.2 ?_
      exact List.Pairwise.imp (fun hab => (hu i i.2).2.1 hab) (List.Nodup.filter _ (Finset.nodup_toList _))

end Arithmetic2.ConstantTuple
