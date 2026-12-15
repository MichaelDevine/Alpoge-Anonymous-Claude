import Proofs.PolynomialRings.AllDegreesFormMvpolyPolyStruct418Part2
import Proofs.WittSubspace.WittSubspaceNs82InfPlaceIdealPart3
import Proofs.CombinatoricsGraph.FNormLe1184Part2

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2
open NumberField Module MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs1650.PolynomialRingsNs1436 (ex)

def logDef_42 (F : Type) [Field F] [NumberField F] : ℝ := Real.log (3 * finrankExpDef_4 F)

def mvpolyPolyFinrankDef (F : Type) [Field F] [NumberField F] : ℝ := 1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F

def mvpolyPolyDef_1154 {F : Type} [Field F] [NumberField F] {r : ℕ} (j : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
    (z : MvpolyPolyStruct418 r → 𝓞 F) : 𝓞 F :=
  eval ![z (.inl 0), z (.inl 1)] (mvpolyPolyMvpolyDef_28 j G)

def FinrankLogStruct8 : Prop := ∀ (F : Type) [Field F] [NumberField F], 0 ≤ discrFinrankLogDef_4 F ∧ 2 ≤
    finrankExpDef_4 F ∧
  logDef_42 F ≤ 2 * mvpolyPolyFinrankDef F ∧ 1 ≤ mvpolyPolyFinrankDef F ∧
  ∀ q : ℕ, Real.log (2 * (finrank ℚ F + q + 1)) ≤
      (1 + Real.log (finrank ℚ F)) * (2 + Real.log (q + 1))

def CoreArithmeticNs1100 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), x ≠ 0 → y ≠ 0 →
  0 ≤ logNorm x ∧ logNorm x ≤ logHeightFinrankDef_2 x ∧ logNorm (x * y) = logNorm x + logNorm y ∧
  (∀ k : ℕ, logNorm (x ^ k) = k * logNorm x) ∧
  Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| = finrank ℚ F * logNorm x

def CoreArithmeticNs1412 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r : ℕ) (H : ℝ), 2 ≤ r → 0 ≤ H →
  Real.log (2 * (finrank ℚ F + q + 1)) ≤ finrankLogDef_2 q r F H

def WittSubspaceNs840 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F), b ≠ 0 →
  ∃ a₁ b₁ : 𝓞 F, b₁ ≠ 0 ∧ a₁ * b = b₁ * a ∧
    (∀ w : InfinitePlace F, finrankExpDef_4 F * Real.exp (AbcStatement.ht ((a : F) / b)) ≤
        max (w (a₁ : F)) (w (b₁ : F)) ∧
      max (w (a₁ : F)) (w (b₁ : F)) ≤ 3 * finrankExpDef_4 F * Real.exp (AbcStatement.ht ((a : F) / b))) ∧
    Real.log (Ideal.absNorm (Ideal.span {a₁, b₁}) : ℝ) ≤ finrank ℚ F * logDef_42 F

def WittSubspaceStruct282 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 1 ≤ r → ∀ y :
    𝓞 F, y ≠ 0 →
  ∃ β ζ s₀ : 𝓞 F, ζ * β = s₀ ∧ s₀ ≠ 0 ∧ logHeightFinrankDef_2 s₀ ≤ 2 * logDef_42 F ∧
    r * logHeightFinrankDef_2 β ≤ logHeightFinrankDef_2 y - logNorm y + r * logDef_42 F ∧ logHeightFinrankDef_2 (y * ζ ^ r) ≤ logNorm y + 2 * r * logDef_42 F

def WittSubspaceNs446 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ y :
    𝓞 F, y ≠ 0 →
  ∃ (u : Fin (r ^ 2 + 1) → 𝓞 F) (n₀ y' : 𝓞 F), n₀ ≠ 0 ∧ (∀ j, u j ≠ 0) ∧ n₀ * y =
      (∏ j, u j ^ ex r j) * y' ∧
    logHeightFinrankDef_2 n₀ ≤ (r ^ 4 + 1) * logDef_42 F ∧ logHeightFinrankDef_2 y' ≤ logHeightFinrankDef_2 y + (r ^ 4 + 1) * logDef_42 F ∧
    (∀ j, logHeightFinrankDef_2 (u j) ≤ logNorm y + logDef_42 F) ∧ logHeightFinrankDef_2 (∏ j, u j ^ (ex r j - 1)) ≤
        logNorm y + r ^ 4 * logDef_42 F ∧
    (1 - 2 / (r : ℝ)) * logNorm y - Arithmetic2.F.idealNormIdealLogDef_2 (Ideal.span {y}) / finrank ℚ F ≤
      logNorm (∏ j, u j ^ (ex r j - 1)) ∧
    ∀ (w : InfinitePlace F) j, 1 ≤ w (u j : F)

def WittSubspaceNs146 : Prop := ∀ (F : Type) [Field F] [NumberField F] (β ζ s₀ φ : 𝓞 F), ζ * β =
    s₀ → φ ≠ 0 →
  (∀ w : InfinitePlace F, 1 ≤ w (φ : F)) → ∃ ζ' ρ' : 𝓞 F, ζ' * β + ρ' * φ = s₀ ∧
    logHeightFinrankDef_2 ζ' ≤ logHeightFinrankDef_2 φ + logDef_42 F ∧ logHeightFinrankDef_2 ρ' ≤ logHeightFinrankDef_2 β + logHeightFinrankDef_2 s₀ + logDef_42 F

def WittSubspaceNs822 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), x ≠ 0 →
  (∀ w : InfinitePlace F, 1 ≤ w (x : F)) →
  Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) ≤ finrank ℚ F * logDef_42 F →
  ∃ s' t' M : 𝓞 F, s' * x + t' * y = M ∧ M ≠ 0 ∧ logHeightFinrankDef_2 M ≤ 2 * logDef_42 F ∧ logHeightFinrankDef_2 t' ≤ logHeightFinrankDef_2 x + logDef_42 F ∧
    logHeightFinrankDef_2 s' ≤ logHeightFinrankDef_2 y + 3 * logDef_42 F

def MvpolyPolyInfPlaceStruct2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F)) (H : ℝ)
  (a b : 𝓞 F), G.IsHomogeneous q → 0 ≤ H →
      (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) → b ≠ 0 →
  eval ![a, b] G ≠ 0 → Real.log (2 * (finrank ℚ F + q + 1)) ≤ AbcStatement.ht ((a : F) / b) →
  ∃ (j : ℕ) (x y : 𝓞 F), j ≤ finrank ℚ F + q ∧ (x - j * y) * b = y * a ∧ y ≠ 0 ∧
    eval ![0, 1] (mvpolyPolyMvpolyDef_28 j G) ≠ 0 ∧ eval ![x, y] (mvpolyPolyMvpolyDef_28 j G) ≠ 0 ∧
    (∀ w : InfinitePlace F, 1 ≤ w (x : F) ∧
      AbcStatement.ht ((a : F) / b) - Real.log (2 * (finrank ℚ F + q + 1)) ≤ Real.log (w (x : F))) ∧
    logHeightFinrankDef_2 x ≤ AbcStatement.ht ((a : F) / b) + logDef_42 F + Real.log (finrank ℚ F + q + 1) ∧
    logHeightFinrankDef_2 y ≤ AbcStatement.ht ((a : F) / b) + logDef_42 F ∧
    Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) ≤ finrank ℚ F * logDef_42 F ∧
    logHeightFinrankDef_2 (eval ![x, y] (mvpolyPolyMvpolyDef_28 j G)) ≤ H + Real.log (q + 1) + q *
             (AbcStatement.ht ((a : F) / b) + logDef_42 F) ∧
    Arithmetic2.F.idealNormIdealLogDef_2 (Ideal.span {eval ![x, y] (mvpolyPolyMvpolyDef_28 j G)}) / finrank ℚ F ≤
        IsMvpolyPolyPrimeSpectrumLtPred q G a b + logDef_42 F ∧
    ∀ i, logHeightFinrankDef_2 ((mvpolyPolyMvpolyDef_28 j G).coeff i) ≤ H + q * Real.log
        (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1)

structure PolynomialRingsNs1980 {F : Type} [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
    (H h N : ℝ)
    (j : ℕ) (z : MvpolyPolyStruct418 r → 𝓞 F) (s₀ n₀ M : 𝓞 F) : Prop where
  rel : ∀ i, eval z (mvpolyPolyMvpolyDef_270 r K (mvpolyPolyMvpolyDef_28 j G) s₀ n₀ M i) = 0
  shift : j ≤ finrank ℚ F + q
  lead : eval ![0, 1] (mvpolyPolyMvpolyDef_28 j G) ≠ 0
  schemes_curves_iff_lem_148 : mvpolyPolyDef_1154 j G z ≠ 0
  ne : s₀ ≠ 0 ∧ n₀ ≠ 0 ∧ M ≠ 0 ∧ z (.inl 0) ≠ 0 ∧ z (.inl 7) ≠ 0
  coeff : ∀ i, logHeightFinrankDef_2 ((mvpolyPolyMvpolyDef_28 j G).coeff i) ≤
      H + q * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1)
  const : logHeightFinrankDef_2 s₀ ≤ 2 * logDef_42 F ∧ logHeightFinrankDef_2 n₀ ≤ (r ^ 4 + 1) * logDef_42 F ∧ logHeightFinrankDef_2 M ≤ 2 * logDef_42 F
  value : logHeightFinrankDef_2 (mvpolyPolyDef_1154 j G z) ≤ H + Real.log (q + 1) + q * (h + logDef_42 F)
  point : logHeightFinrankDef_2 (z (.inl 0)) ≤ h + logDef_42 F + Real.log (finrank ℚ F + q + 1) ∧ logHeightFinrankDef_2 (z (.inl 1)) ≤
      h + logDef_42 F ∧
    h - Real.log (2 * (finrank ℚ F + q + 1)) ≤ logNorm (z (.inl 0))
  unit : r * logHeightFinrankDef_2 (z (.inl 2)) ≤ logHeightFinrankDef_2 (mvpolyPolyDef_1154 j G z) - logNorm (mvpolyPolyDef_1154 j G z) + r * logDef_42 F ∧
    logHeightFinrankDef_2 (z (.inl 3)) ≤ logNorm (mvpolyPolyDef_1154 j G z) + 2 * r * logDef_42 F
  wittSubspaceDef_534 : K * logNorm (z (.inl 0)) + ((1 - 2 / (r : ℝ)) * logNorm
      (mvpolyPolyDef_1154 j G z) - N - logDef_42 F) ≤
    logNorm (z (.inl 7))
  val_fld_6106 : logHeightFinrankDef_2 (z (.inl 7)) ≤ K * logHeightFinrankDef_2 (z (.inl 0)) + logNorm
      (mvpolyPolyDef_1154 j G z) + r ^ 4 * logDef_42 F
  sizes : logHeightFinrankDef_2 (z (.inl 4)) ≤ logHeightFinrankDef_2 (z (.inl 7)) + logDef_42 F ∧ logHeightFinrankDef_2 (z (.inl 5)) ≤
      logHeightFinrankDef_2 (z (.inl 2)) + 3 * logDef_42 F ∧
    logHeightFinrankDef_2 (z (.inl 6)) ≤ logHeightFinrankDef_2 (mvpolyPolyDef_1154 j G z) + (r ^ 4 + 1) * logDef_42 F ∧
    logHeightFinrankDef_2 (z (.inl 8)) ≤ logHeightFinrankDef_2 (z (.inl 1)) + 3 * logDef_42 F ∧ logHeightFinrankDef_2 (z (.inl 9)) ≤
             logHeightFinrankDef_2 (z (.inl 0)) + logDef_42 F ∧
    ∀ i, logHeightFinrankDef_2 (z (.inr i)) ≤ logNorm (mvpolyPolyDef_1154 j G z) + logDef_42 F

def MvpolyPolyFinrankStruct48 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F))
  (H : ℝ) (a b : 𝓞 F), 2 ≤ r → G.IsHomogeneous q → 0 ≤ H →
      (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) →
  b ≠ 0 → eval ![a, b] G ≠ 0 → Real.log (2 * (finrank ℚ F + q + 1)) ≤ AbcStatement.ht ((a : F) / b) →
  ∃ (j : ℕ) (z : MvpolyPolyStruct418 r → 𝓞 F) (s₀ n₀ M : 𝓞 F),
    PolynomialRingsNs1980 q r K G H (AbcStatement.ht ((a : F) / b)) (IsMvpolyPolyPrimeSpectrumLtPred q G a b) j z s₀ n₀ M

def MvpolyPolyStruct228 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F))
  (H h N : ℝ) (j : ℕ) (z : MvpolyPolyStruct418 r → 𝓞 F) (s₀ n₀ M : 𝓞 F), 2 ≤ r → 0 ≤ H →
      finrankLogDef_2 q r F H ≤ h →
  PolynomialRingsNs1980 q r K G H h N j z s₀ n₀ M →
  MvpolyPolyStruct354 q r K (mvpolyPolyMvpolyDef_28 j G) h N (logNorm (mvpolyPolyDef_1154 j G z)) (finrankLogDef_2 q r F H) z s₀ n₀ M

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2
open Arithmetic2.AllDegreesForm

theorem core_arithmetic_eq_lem_18988 (hE : CoreArithmeticNs1412) (hR : MvpolyPolyFinrankStruct48) (hF : MvpolyPolyStruct228) :
    MvpolyPolyExpStruct := by
  intro F _ _ q r K G H a b hr hG hH hc hb core_arithmetic_eq_lem_15176 hh
  obtain ⟨j, z, s₀, n₀, M, hz⟩ := hR F q r K G H a b hr hG hH hc hb core_arithmetic_eq_lem_15176 ((hE F q r H hr hH).trans hh)
  exact ⟨j, _, z, s₀, n₀, M, hF F q r K G H _ _ j z s₀ n₀ M hr hH hh hz⟩

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2
open NumberField Module Arithmetic2.AllDegreesForm

private lemma exp_lt_lem_4 : (6 : ℝ) < Real.exp 2 := by
  have h := Real.exp_one_gt_d9
  have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [e]; nlinarith

private lemma log_lt_lem_32 : Real.log 6 < 2 :=
  (Real.log_lt_iff_lt_exp (by norm_num)).mpr exp_lt_lem_4

private lemma finrank_log_le_lem_32 : Real.log 4 < 2 :=
  (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith [exp_lt_lem_4])

private lemma finrank_le_lem_112 (F : Type) [Field F] [NumberField F] : (1 : ℝ) ≤ finrank ℚ F := by
  exact_mod_cast Module.finrank_pos

private lemma log_le_lem_1510 (F : Type) [Field F] [NumberField F] : 0 ≤ discrFinrankLogDef_4 F := by
  unfold discrFinrankLogDef_4
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)

private lemma finrank_log_eq_lem_4 (F : Type) [Field F] [NumberField F] :
    logDef_42 F = Real.log 6 + 2 * Real.log (finrank ℚ F) + discrFinrankLogDef_4 F := by
  have hd : (0 : ℝ) < finrank ℚ F := by linarith [finrank_le_lem_112 F]
  unfold logDef_42 finrankExpDef_4
  have e : (3 : ℝ) * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (discrFinrankLogDef_4 F)) =
      6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (discrFinrankLogDef_4 F) := by ring
  rw [e, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  push_cast; ring

theorem core_arithmetic_eq_lem_15086 : FinrankLogStruct8 := by
  intro F _ _
  have hd := finrank_le_lem_112 F
  have hL := log_le_lem_1510 F
  have h_log_le_hyp_836 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have mvpoly_poly_tot_deg_le_lem_206 : 0 ≤ Real.log (finrank ℚ F) * discrFinrankLogDef_4 F := mul_nonneg h_log_le_hyp_836 hL
  refine ⟨hL, ?_, ?_, ?_, ?_⟩
  · unfold finrankExpDef_4
    have h1 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    have h2 : 1 ≤ Real.exp (discrFinrankLogDef_4 F) := Real.one_le_exp hL
    nlinarith
  · rw [finrank_log_eq_lem_4]
    unfold mvpolyPolyFinrankDef
    nlinarith [log_lt_lem_32]
  · unfold mvpolyPolyFinrankDef
    nlinarith
  · intro q
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have polynomial_rings_eq_lem_774 : (0 : ℝ) < (q : ℝ) + 1 := by linarith
    have hlq : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hle : 2 * ((finrank ℚ F : ℝ) + q + 1) ≤ 4 * (finrank ℚ F : ℝ) * ((q : ℝ) + 1) := by
      nlinarith
    have hpos : (0 : ℝ) < 2 * ((finrank ℚ F : ℝ) + q + 1) := by linarith
    calc Real.log (2 * ((finrank ℚ F : ℝ) + q + 1))
        ≤ Real.log (4 * (finrank ℚ F : ℝ) * ((q : ℝ) + 1)) := Real.log_le_log hpos hle
      _ = Real.log 4 + Real.log (finrank ℚ F) + Real.log ((q : ℝ) + 1) := by
        rw [Real.log_mul (by positivity) polynomial_rings_eq_lem_774.ne', Real.log_mul (by norm_num) (by linarith)]
      _ ≤ (1 + Real.log (finrank ℚ F)) * (2 + Real.log ((q : ℝ) + 1)) := by
        nlinarith [finrank_log_le_lem_32, mul_nonneg h_log_le_hyp_836 hlq]

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2
open NumberField Module Arithmetic2.WittSubspaceNs70 Arithmetic2.AllDegreesForm

namespace CoreArithmeticNs1100

variable {F : Type} [Field F] [NumberField F]

theorem log_abs_eq_lem_14 (x : 𝓞 F) (hx : x ≠ 0) :
    Arithmetic2.artinGaloisDef (Algebra.norm ℤ x) = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have h1 := Arithmetic2.F.CombinatoricsGraphNs386.abs_ne_zero_lem_222 x hx
  unfold Arithmetic2.artinGaloisDef
  rw [max_eq_right h1]

theorem finrank_log_abs_eq_lem (x : 𝓞 F) (hx : x ≠ 0) :
    Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| = finrank ℚ F * logNorm x := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold logNorm
  rw [log_abs_eq_lem_14 x hx, mul_div_cancel₀ _ hd.ne']

theorem ideal_norm_ideal_finrank_eq_lem_12 (x : 𝓞 F) (hx : x ≠ 0) :
    logNorm x = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| / finrank ℚ F := by
  unfold logNorm
  rw [log_abs_eq_lem_14 x hx]

end CoreArithmeticNs1100

open CoreArithmeticNs1100 in
theorem finrank_lt_lem_14 : CoreArithmeticNs1100 := by
  intro F _ _ x y hx hy
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  obtain ⟨hlo, hhi⟩ := (Arithmetic2.F.combinatorics_graph_eq_lem_1352 F x y).2.2.2.2.2.1 hx
  refine ⟨?_, ?_, ?_, ?_, finrank_log_abs_eq_lem x hx⟩
  · rw [ideal_norm_ideal_finrank_eq_lem_12 x hx]
    exact div_nonneg hlo hd.le
  · rw [ideal_norm_ideal_finrank_eq_lem_12 x hx, div_le_iff₀ hd, mul_comm]
    exact hhi
  · rw [ideal_norm_ideal_finrank_eq_lem_12 x hx, ideal_norm_ideal_finrank_eq_lem_12 y hy, ideal_norm_ideal_finrank_eq_lem_12 (x * y) (mul_ne_zero hx hy), ← add_div,
        map_mul,
      Int.cast_mul, abs_mul, Real.log_mul]
    · exact abs_ne_zero.mpr (Int.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hx))
    · exact abs_ne_zero.mpr (Int.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hy))
  · intro k
    rw [ideal_norm_ideal_finrank_eq_lem_12 x hx, ideal_norm_ideal_finrank_eq_lem_12 (x ^ k) (pow_ne_zero k hx), map_pow, Int.cast_pow, abs_pow,
        Real.log_pow,
      mul_div_assoc]

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2
open NumberField Module Arithmetic2.AllDegreesForm

namespace CoreArithmeticNs1412

private lemma log_le_lem_1058 (q r : ℕ) (hr : 2 ≤ r) :
    2 + Real.log ((q : ℝ) + 1) ≤ 100 * ((q : ℝ) + r) ^ 5 := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have diff_on_diff_exists_lem_8 : Real.log ((q : ℝ) + 1) ≤ q := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < q + 1 by linarith)
    linarith
  have h1 : (1 : ℝ) ≤ (q : ℝ) + r := by linarith
  have h5 : (q : ℝ) + r ≤ ((q : ℝ) + r) ^ 5 := by
    calc (q : ℝ) + r = ((q : ℝ) + r) ^ 1 := (pow_one _).symm
      _ ≤ ((q : ℝ) + r) ^ 5 := pow_le_pow_right₀ h1 (by norm_num)
  nlinarith

end CoreArithmeticNs1412

theorem core_arithmetic_eq_lem_8328 (hC : FinrankLogStruct8) : CoreArithmeticNs1412 := by
  intro F _ _ q r H hr hH
  obtain ⟨hD, -, -, hE, diff_on_diff_exists_lem_8⟩ := hC F
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have h_diff_hyp_84 : 0 ≤ 1 + Real.log (finrank ℚ F) := by linarith [Real.log_nonneg hd]
  have hq : 0 ≤ 2 + Real.log ((q : ℝ) + 1) := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤
        q + 1 by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)])]
  have hB := CoreArithmeticNs1412.log_le_lem_1058 q r hr
  have core_arithmetic_prop_lem_2390 : (1 + Real.log (finrank ℚ F)) * (2 + Real.log ((q : ℝ) + 1)) ≤
      mvpolyPolyFinrankDef F * (2 + Real.log ((q : ℝ) + 1)) := by
    unfold mvpolyPolyFinrankDef
    apply mul_le_mul_of_nonneg_right _ hq
    nlinarith
  have core_arithmetic_prop_lem_2588 : mvpolyPolyFinrankDef F * (2 + Real.log ((q : ℝ) + 1)) ≤
      mvpolyPolyFinrankDef F * (100 * ((q : ℝ) + r) ^ 5) :=
    mul_le_mul_of_nonneg_left hB (by linarith)
  have hP : 0 ≤ 100 * ((q : ℝ) + r) ^ 5 := by positivity
  have step3 : mvpolyPolyFinrankDef F * (100 * ((q : ℝ) + r) ^ 5) ≤ finrankLogDef_2 q r F H := by
    unfold finrankLogDef_2
    rw [show (1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F) = mvpolyPolyFinrankDef F from rfl]
    nlinarith
  exact (diff_on_diff_exists_lem_8 q).trans (core_arithmetic_prop_lem_2390.trans (core_arithmetic_prop_lem_2588.trans step3))

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2
open NumberField Module Arithmetic2.WittSubspaceNs70 Arithmetic2.AllDegreesForm

namespace WittSubspaceNs146
variable {F : Type} [Field F] [NumberField F]

theorem inf_place_le_lem_24 (x : F) (w : InfinitePlace F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x]
  have h := norm_le_pi_norm (canonicalEmbedding F x) w.embedding
  have h2 : ‖w.embedding x‖ ≤ ‖canonicalEmbedding F x‖ := by simpa using h
  exact h2

theorem inf_place_log_le_lem (x : F) {B : ℝ} (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  have e : (canonicalEmbedding F x) φ = φ x := by simp
  rw [e]
  have := h (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply] at this

theorem log_le_of_inf_place_lem_30 {x : 𝓞 F} {C K : ℝ} (hC : 1 ≤ C) (hK : 1 ≤ K)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ C * K) : logHeightFinrankDef_2 x ≤ Real.log C + Real.log K := by
  unfold logHeightFinrankDef_2
  rw [← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity)
    (max_le (by nlinarith) (inf_place_log_le_lem _ (by positivity) h))

theorem inf_place_log_le_lem_2 (hμ : 2 ≤ finrankExpDef_4 F) : Real.log (finrankExpDef_4 F) ≤ logDef_42 F :=
  Real.log_le_log (by linarith) (by linarith)

omit [NumberField F] in
theorem inf_place_le_lem_4 (w : InfinitePlace F) (x y : F) : w (x * y) = w x * w y := by
  rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq,
    ← InfinitePlace.norm_embedding_eq, map_mul, norm_mul]

theorem inf_place_sum_le_lem (w : InfinitePlace F) (x y : F) : w (x - y) ≤ w x + w y := by
  rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq,
    ← InfinitePlace.norm_embedding_eq, map_sub]
  exact norm_sub_le _ _

end WittSubspaceNs146

open WittSubspaceNs146 in
theorem witt_subspace_eq_lem_158 (hR : InfPlaceStruct2) (hC : FinrankLogStruct8) : WittSubspaceNs146 := by
  intro F _ _ β ζ s₀ φ hζ hφ hw
  obtain ⟨c, hc⟩ := hR F ζ φ hφ
  have hμ : 2 ≤ finrankExpDef_4 F := (hC F).2.1
  have diff_on_diff_exists_lem_8 := inf_place_log_le_lem_2 hμ
  refine ⟨ζ - c * φ, c * β, by rw [← hζ]; ring, ?_, ?_⟩
  · have h := log_le_of_inf_place_lem_30 (x := ζ - c * φ) (by linarith)
        (le_max_left 1 (house (φ : F))) fun w =>
      (hc w).trans (mul_le_mul_of_nonneg_left ((inf_place_le_lem_24 _ w).trans (le_max_right _ _))
          (by linarith))
    have e : logHeightFinrankDef_2 φ = Real.log (max 1 (house (φ : F))) := rfl
    linarith
  · have hM : ∀ w : InfinitePlace F, w ((c * β : 𝓞 F) : F) ≤
        (3 * finrankExpDef_4 F) * (max 1 (house (s₀ : F)) * max 1 (house (β : F))) := by
      intro w
      have h1 := hw w
      have hs := (inf_place_le_lem_24 (s₀ : F) w).trans (le_max_right 1 _)
      have hb := (inf_place_le_lem_24 (β : F) w).trans (le_max_right 1 _)
      have hs1 := le_max_left 1 (house (s₀ : F))
      have hb1 := le_max_left 1 (house (β : F))
      have hrel : ((c * β : 𝓞 F) : F) * φ = (s₀ : F) - ((ζ - c * φ : 𝓞 F) : F) * β := by
        rw [← hζ]; push_cast; ring
      have mvpoly_poly_tot_deg_le_lem_206 := inf_place_le_lem_4 w ((c * β : 𝓞 F) : F) (φ : F)
      rw [hrel] at mvpoly_poly_tot_deg_le_lem_206
      have hsub := inf_place_sum_le_lem w (s₀ : F) (((ζ - c * φ : 𝓞 F) : F) * β)
      rw [inf_place_le_lem_4] at hsub
      have hr := hc w
      have h_ne_zero_hyp_1696 : 0 ≤ w (β : F) := by positivity
      have hs0 : 0 ≤ w (s₀ : F) := by positivity
      have h_lt_hyp_894 : 0 ≤ w ((c * β : 𝓞 F) : F) := by positivity
      have h_ne_zero_hyp_34 : 0 ≤ w (φ : F) := by positivity
      have key : w ((c * β : 𝓞 F) : F) * w (φ : F) ≤
          w (φ : F) * (w (s₀ : F) + finrankExpDef_4 F * w (β : F)) := by
        nlinarith [mul_le_mul_of_nonneg_right hr h_ne_zero_hyp_1696]
      have core_arithmetic_eq_of_matrix_lem_356 : w ((c * β : 𝓞 F) : F) ≤ w (s₀ : F) + finrankExpDef_4 F * w (β : F) := by
        nlinarith
      have m1 : max 1 (house (s₀ : F)) ≤ max 1 (house (s₀ : F)) * max 1 (house (β : F)) :=
        le_mul_of_one_le_right (by positivity) hb1
      have log_sum_prod_exists_lem : max 1 (house (β : F)) ≤ max 1 (house (s₀ : F)) * max 1 (house (β : F)) :=
        le_mul_of_one_le_left (by positivity) hs1
      have abelian_heights_eq_lem_2914 : finrankExpDef_4 F * w (β : F) ≤
          finrankExpDef_4 F * (max 1 (house (s₀ : F)) * max 1 (house (β : F))) :=
        mul_le_mul_of_nonneg_left (hb.trans log_sum_prod_exists_lem) (by linarith)
      have val_fld_1812 : 1 ≤ max 1 (house (s₀ : F)) * max 1 (house (β : F)) := hs1.trans m1
      nlinarith
    have h := log_le_of_inf_place_lem_30 (by linarith)
        (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)) hM
    have e0 : Real.log (max 1 (house (s₀ : F)) * max 1 (house (β : F))) =
        Real.log (max 1 (house (s₀ : F))) + Real.log (max 1 (house (β : F))) :=
      Real.log_mul (by positivity) (by positivity)
    have e1 : logHeightFinrankDef_2 β = Real.log (max 1 (house (β : F))) := rfl
    have e2 : logHeightFinrankDef_2 s₀ = Real.log (max 1 (house (s₀ : F))) := rfl
    have matrix_linear_eq_lem_9940 : logDef_42 F = Real.log (3 * finrankExpDef_4 F) := rfl
    linarith

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2

end
