import Proofs.CoreArithmetic.WittSubspaceNs1120CoreArithmeticEqPart3

noncomputable section

open NumberField Module Arithmetic2.V.EffectiveForm

namespace Arithmetic2.MilnorWood.Genus.WittSubspaceNs1120
open Cone PolynomialRingsNs50

private def IsWittSubspaceLePred92 (b : ℕ) : ℕ := (b + 2) ^ (b + 2)

private theorem witt_subspace_le_lem_394 (a : ℕ) : a ^ 2 ≤ ack 3 a := by
  have h := ack_add_one_sq_lt_ack_add_three 0 a
  rw [ack_zero] at h
  exact le_trans (Nat.pow_le_pow_left (by omega) 2) h

private theorem witt_subspace_le_lem_366 (b : ℕ) : (b + 2) ^ 2 ≤ ack 3 b := by
  have h := ack_add_one_sq_lt_ack_add_three 0 b
  rw [ack_zero] at h
  exact h

private theorem core_arithmetic_le_lem_3868 (a : ℕ) : 2 ^ a ≤ ack 3 a := by
  rw [ack_three]
  have h1 : 2 ^ (a + 3) = 2 ^ a * 8 := by rw [pow_add]; norm_num
  have h2 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  omega

private theorem witt_subspace_le_lem_32 (b : ℕ) : 2 * b + 99 ≤ ack 3 (b + 4) := by
  rw [ack_three]
  have h1 : 2 ^ (b + 4 + 3) = 2 ^ b * 128 := by rw [show b + 4 + 3 = b + 7 by ring, pow_add]; norm_num
  have h2 : b < 2 ^ b := Nat.lt_two_pow_self
  omega

private theorem core_arithmetic_le_lem_1056 (a : ℕ) : a.factorial ≤ 2 ^ (a ^ 2) :=
  calc a.factorial ≤ a ^ a := Nat.factorial_le_pow a
    _ ≤ (2 ^ a) ^ a := Nat.pow_le_pow_left Nat.lt_two_pow_self.le a
    _ = 2 ^ (a ^ 2) := by rw [← pow_mul, pow_two]

private theorem witt_subspace_le_of_abs_lem {f : ℕ → ℕ} {m : ℕ} (hf : ∀ x, f x ≤ ack m x) (b : ℕ) :
    ∀ k, f^[k] b ≤ ack (m + 1) (b + k)
  | 0 => (lt_ack_right _ _).le
  | k + 1 => by
    rw [Function.iterate_succ_apply', ← add_assoc, ack_succ_succ]
    exact (hf _).trans (ack_mono_right m (witt_subspace_le_of_abs_lem hf b k))

private theorem witt_subspace_le_lem_1108 (b : ℕ) : IsWittSubspaceLePred92 b ≤ ack 5 b :=
  calc (b + 2) ^ (b + 2) ≤ (2 ^ (b + 2)) ^ (b + 2) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ ((b + 2) ^ 2) := by rw [← pow_mul, pow_two]
    _ ≤ ack 3 ((b + 2) ^ 2) := core_arithmetic_le_lem_3868 _
    _ ≤ ack 3 (ack 3 b) := ack_mono_right 3 (witt_subspace_le_lem_366 b)
    _ ≤ ack 5 b := (ack_ack_lt_ack_max_add_two 3 3 b).le

private theorem witt_subspace_le_lem_60 (b : ℕ) : jump IsWittSubspaceLePred92 b ≤ ack 12 (b + 4) := by
  have h_step_hyp_53004 : IsWittSubspaceLePred92^[99] b ≤ ack 8 (b + 4) :=
    calc IsWittSubspaceLePred92^[99] b ≤ ack 6 (b + 99) := witt_subspace_le_of_abs_lem witt_subspace_le_lem_1108 b 99
      _ ≤ ack 6 (ack 3 (b + 4)) := ack_mono_right 6 ((by omega : b + 99 ≤ 2 * b + 99).trans
          (witt_subspace_le_lem_32 b))
      _ ≤ ack 8 (b + 4) := (ack_ack_lt_ack_max_add_two 6 3 _).le
  have hb : b + 4 < ack 8 (b + 4) := lt_ack_right _ _
  have hsum : b + IsWittSubspaceLePred92^[99] b ≤ ack 10 (b + 4) :=
    calc b + IsWittSubspaceLePred92^[99] b ≤ ack 2 (ack 8 (b + 4)) := by rw [ack_two]; omega
      _ ≤ ack 10 (b + 4) := (ack_ack_lt_ack_max_add_two 2 8 _).le
  calc jump IsWittSubspaceLePred92 b ≤ ack 6 (b + IsWittSubspaceLePred92^[99] b) := witt_subspace_le_of_abs_lem witt_subspace_le_lem_1108 b _
    _ ≤ ack 6 (ack 10 (b + 4)) := ack_mono_right 6 hsum
    _ ≤ ack 12 (b + 4) := (ack_ack_lt_ack_max_add_two 6 10 _).le

private theorem witt_subspace_eq_lem_2052 : CoreArithmeticNs3170 IsWittSubspaceLePred92 := by
  refine ⟨fun a b hab => ?_, fun _ => le_rfl⟩
  unfold IsWittSubspaceLePred92
  exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

private theorem mvpoly_poly_le_lem_76 : CoreArithmeticNs78 1 IsWittSubspaceLePred92 (jump IsWittSubspaceLePred92) :=
  ⟨witt_subspace_eq_lem_2052, fun b => by rw [Function.iterate_one]⟩

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {P : MvPolynomial σ ℤ} {s s' : ℕ} (h : Bounded2 s P) (hs : s ≤ s') :
    Bounded2 s' P :=
  ⟨h.1.trans hs, h.2.trans (Nat.pow_le_pow_right (by norm_num) hs)⟩

private theorem polynomial_rings_le_lem_1326 {Q : System} {s s' : ℕ} (h : Q.PolynomialRingsNs10 s) (hs : s ≤ s') : Q.PolynomialRingsNs10 s' :=
  ⟨h.1.trans hs, fun i => ⟨witt_subspace_prop_of_mvpoly_poly_lem_190 (h.2 i).1 hs,
    fun S => ⟨witt_subspace_prop_of_mvpoly_poly_lem_190 ((h.2 i).2 S).1 hs, witt_subspace_prop_of_mvpoly_poly_lem_190 ((h.2 i).2 S).2 hs⟩⟩⟩

private theorem discr_log_le_of_fin_place_lem_2 (sums : MatrixLinearNs110.FinPlaceInjStruct4) (F : Type) [Field F] [NumberField F]
    (S : Set (FinitePlace F)) : 0 ≤ primeSum S + Real.log |(discr F : ℝ)| := by
  have h1 : 0 ≤ primeSum S := (sums.1 F S S).1
  have h2 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  linarith [Real.log_nonneg h2]

private theorem witt_subspace_prop_lem_796 (sums : MatrixLinearNs110.FinPlaceInjStruct4) {Q : System} {r r' : ℕ} {ε ε' B B' : ℝ}
    (h : Q.IsSchemesCurvesPropPred96 r ε B) (hr : r' ≤ r) (hε : ε ≤ ε') (hB : B ≤ B') : Q.IsSchemesCurvesPropPred96 r' ε' B' := by
  intro F _ _ hF x S hx hS h_step_hyp_58940
  obtain ⟨E, _, _, _, a, b, ha, hb, hfin, hsum⟩ := h F (hF.trans hr) x S hx hS h_step_hyp_58940
  refine ⟨E, inferInstance, inferInstance, inferInstance, a, b, ha, hb, hfin, hsum.trans ?_⟩
  have hP := discr_log_le_of_fin_place_lem_2 sums F S
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right (by linarith) hP) hB)
    (Nat.cast_nonneg _)

private theorem witt_subspace_prop_lem_180 {g r : ℕ} {ε B B' : ℝ} (h : PointHeightAt g r ε B) (hB : B ≤ B') :
    PointHeightAt g r ε B' := by
  intro F _ _ hF A S hA hS
  obtain ⟨E, _, _, _, μ, ν, h1, h2, h3, h4⟩ := h F hF A S hA hS
  exact ⟨E, inferInstance, inferInstance, inferInstance, μ, ν, h1, h2, h3,
    h4.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))⟩

private theorem core_arithmetic_le_lem_3178 {g s : ℕ} (hg : g ≤ s) :
    s * (2 ^ (4 * g + 4) ^ 2 + 2 * small g) ≤ ack 11 s := by
  have hp : 4 * g + 4 ≤ ack 4 s :=
    calc 4 * g + 4 ≤ ack 2 (ack 2 s) := by rw [ack_two, ack_two]; omega
      _ ≤ ack 4 s := (ack_ack_lt_ack_max_add_two 2 2 s).le
  have hp2 : 2 ^ (4 * g + 4) ^ 2 ≤ ack 7 s :=
    calc 2 ^ (4 * g + 4) ^ 2 ≤ ack 3 ((4 * g + 4) ^ 2) := core_arithmetic_le_lem_3868 _
      _ ≤ ack 3 (ack 3 (4 * g + 4)) := ack_mono_right 3 (witt_subspace_le_lem_394 _)
      _ ≤ ack 5 (4 * g + 4) := (ack_ack_lt_ack_max_add_two 3 3 _).le
      _ ≤ ack 5 (ack 4 s) := ack_mono_right 5 hp
      _ ≤ ack 7 s := (ack_ack_lt_ack_max_add_two 5 4 s).le
  have hn : (4 * g + 2) ^ 4 ≤ ack 5 (4 * g + 4) :=
    calc (4 * g + 2) ^ 4 ≤ ((4 * g + 4) ^ 2) ^ 2 := by
          rw [← pow_mul]; exact Nat.pow_le_pow_left (by omega) 4
      _ ≤ ack 3 ((4 * g + 4) ^ 2) := witt_subspace_le_lem_394 _
      _ ≤ ack 3 (ack 3 (4 * g + 4)) := ack_mono_right 3 (witt_subspace_le_lem_394 _)
      _ ≤ ack 5 (4 * g + 4) := (ack_ack_lt_ack_max_add_two 3 3 _).le
  have h_step_hyp_47216 : small g ≤ ack 9 s :=
    calc small g = ((4 * g + 2) ^ 4).factorial := rfl
      _ ≤ 2 ^ (((4 * g + 2) ^ 4) ^ 2) := core_arithmetic_le_lem_1056 _
      _ ≤ ack 3 (((4 * g + 2) ^ 4) ^ 2) := core_arithmetic_le_lem_3868 _
      _ ≤ ack 3 (ack 3 ((4 * g + 2) ^ 4)) := ack_mono_right 3 (witt_subspace_le_lem_394 _)
      _ ≤ ack 5 ((4 * g + 2) ^ 4) := (ack_ack_lt_ack_max_add_two 3 3 _).le
      _ ≤ ack 5 (ack 5 (4 * g + 4)) := ack_mono_right 5 hn
      _ ≤ ack 7 (4 * g + 4) := (ack_ack_lt_ack_max_add_two 5 5 _).le
      _ ≤ ack 7 (ack 4 s) := ack_mono_right 7 hp
      _ ≤ ack 9 s := (ack_ack_lt_ack_max_add_two 7 4 s).le
  have h_step_hyp_47332 : ack 7 s ≤ ack 9 s := ack_le_ack (by norm_num) le_rfl
  have hs : s ≤ ack 9 s := (lt_ack_right 9 s).le
  calc s * (2 ^ (4 * g + 4) ^ 2 + 2 * small g) ≤ ack 9 s * (3 * ack 9 s) := Nat.mul_le_mul hs (by omega)
    _ ≤ ack 2 (ack 9 s) ^ 2 := by rw [ack_two]; nlinarith
    _ ≤ ack 3 (ack 2 (ack 9 s)) := witt_subspace_le_lem_394 _
    _ ≤ ack 5 (ack 9 s) := (ack_ack_lt_ack_max_add_two 3 2 _).le
    _ ≤ ack 11 s := (ack_ack_lt_ack_max_add_two 5 9 s).le

private theorem witt_subspace_le_lem_1310 {g s : ℕ} (hg : g ≤ s) : jump IsWittSubspaceLePred92 g + s + 6 ≤ ack 19 (s + 4) := by
  have h1 := (witt_subspace_le_lem_60 g).trans (ack_mono_right 12 (by omega : g + 4 ≤ s + 4))
  have h2 : s + 4 < ack 12 (s + 4) := lt_ack_right _ _
  calc jump IsWittSubspaceLePred92 g + s + 6 ≤ ack 2 (ack 12 (s + 4)) := by rw [ack_two]; omega
    _ ≤ ack 14 (s + 4) := (ack_ack_lt_ack_max_add_two 2 12 _).le
    _ ≤ ack 19 (s + 4) := ack_le_ack (by norm_num) le_rfl

private theorem witt_subspace_le_lem_856 {g s t : ℕ} (hg : g ≤ s) (hst : s ≤ t) (ht : t + 6 ≤ ack 19 (s + 4)) :
    ack 18 (t + 5) + s * (2 ^ (4 * g + 4) ^ 2 + 2 * small g) ≤ ack 19 (s + 5) := by
  have hX := (core_arithmetic_le_lem_3178 hg).trans (ack_le_ack (by norm_num : 11 ≤ 18) (by omega : s ≤ t + 5))
  calc ack 18 (t + 5) + s * (2 ^ (4 * g + 4) ^ 2 + 2 * small g) ≤ ack 2 (ack 18 (t + 5)) := by
        rw [ack_two]; omega
    _ ≤ ack 17 (ack 18 (t + 5)) := ack_le_ack (by norm_num) le_rfl
    _ = ack 18 (t + 6) := (ack_succ_succ 17 (t + 5)).symm
    _ ≤ ack 18 (ack 19 (s + 4)) := ack_mono_right 18 ht
    _ = ack 19 (s + 5) := (ack_succ_succ 18 (s + 4)).symm

private theorem witt_subspace_prop_lem_580 (sums : MatrixLinearNs110.FinPlaceInjStruct4) (mvpolyPolyDef_1390 : IsWittSubmoduleMatrixLePred)
    (witt_subspace_eq_of_mvpoly_poly_lem_350 : IsPolynomialRingsLtPred120 System.CoreArithmeticNs134) (forms : IsPolynomialRingsLtPred120 System.WittSubspaceWeightsNs4)
    (height : IsArtinGaloisEqPred2244 fun s => ack 18 (s + 5)) (h_step_hyp_25238 : IsPolynomialRingsExistsPred390) {g t r : ℕ} {ε : ℝ}
    (hg : 0 < g) (ht : jump IsWittSubspaceLePred92 g ≤ t) (hr : r ≤ t) (hε : 1 / ((t : ℝ) + 1) ≤ ε) :
    PointHeightAt g r ε (ack 18 (t + 5) + r * (2 ^ (4 * g + 4) ^ 2 + 2 * small g)) := by
  refine h_step_hyp_25238 g r ε _ hg fun S₀ hS => ?_
  obtain ⟨Q, co, cell, hD, hsize⟩ := mvpolyPolyDef_1390 _ _ mvpoly_poly_le_lem_76 g S₀ hg hS
  have hQ := height t Q (polynomial_rings_le_lem_1326 hsize ht) (witt_subspace_eq_of_mvpoly_poly_lem_350 g S₀ Q co cell hg hD) (forms g S₀ Q co cell hg hD)
  exact ⟨Q, co, cell, hD, witt_subspace_prop_lem_796 sums hQ hr hε le_rfl⟩

theorem witt_subspace_le_lem_434 : IsCoreArithmeticEqPred2678 := by
  intro sums mvpolyPolyDef_1390 witt_subspace_eq_of_mvpoly_poly_lem_350 forms height h_step_hyp_25238
  refine ⟨fun s g hg hgs => ?_, fun g r hg ε hε => ?_⟩
  · have hε : 1 / (((jump IsWittSubspaceLePred92 g + s : ℕ) : ℝ) + 1) ≤ 1 / ((s : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by push_cast; linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ jump IsWittSubspaceLePred92 g)])
    refine witt_subspace_prop_lem_180 (witt_subspace_prop_lem_580 sums mvpolyPolyDef_1390 witt_subspace_eq_of_mvpoly_poly_lem_350 forms height h_step_hyp_25238 hg
      (by omega) (by omega) hε) ?_
    exact_mod_cast witt_subspace_le_lem_856 hgs (by omega) (by have := witt_subspace_le_lem_1310 hgs; omega)
  · obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
    refine ⟨_, witt_subspace_prop_lem_580 sums mvpolyPolyDef_1390 witt_subspace_eq_of_mvpoly_poly_lem_350 forms height h_step_hyp_25238 (t := jump IsWittSubspaceLePred92 g + r + n) hg
      (by omega) (by omega) ?_⟩
    generalize jump IsWittSubspaceLePred92 g = J
    have hn' : (n : ℝ) ≤ ((J + r + n : ℕ) : ℝ) + 1 := by
      push_cast
      linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J), (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    have h1 : 1 < n * ε := (div_lt_iff₀ hε).mp hn
    rw [div_le_iff₀ (by positivity)]
    nlinarith

end Arithmetic2.MilnorWood.Genus.WittSubspaceNs1120
