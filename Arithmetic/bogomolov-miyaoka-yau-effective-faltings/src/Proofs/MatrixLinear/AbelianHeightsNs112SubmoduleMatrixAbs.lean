import Proofs.MatrixLinear.AbelianHeightsNs112WittSubspaceNs64
import Proofs.MatrixLinear.CoreArithmeticNs3662LocalMatrixLinearEqPart2
import Proofs.MatrixLinear.MatrixLinearNs2608MatrixLinearEqPart2

noncomputable section

namespace Arithmetic2.Parshin.AbelianHeightsNs112

open Module CoreArithmeticNs3662

namespace WittSubspaceWeightsNs

theorem submodule_matrix_abs_le_lem {s u c : ℝ} (h : ∀ n : ℕ, s * n ^ 2 ≤ u * n ^ 2 + c * (n + 1)) : s ≤ u := by
  by_contra hs
  have hd : 0 < s - u := sub_pos.mpr (not_le.mp hs)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * |c| / (s - u))
  rw [div_lt_iff₀ hd] at hn
  have h1 := h (n + 1)
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have h2 : c * (n + 1 + 1) ≤ |c| * (2 * (n + 1)) :=
    (mul_le_mul_of_nonneg_right (le_abs_self c) (by linarith)).trans
      (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg c))
  have h3 := mul_lt_mul_of_pos_right (show 2 * |c| < (n + 1) * (s - u) by linarith) (show (0 : ℝ) < n + 1 by linarith)
  push_cast at h1
  linarith

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}

theorem sum_ne_zero_of_abs_lem {ν : ArtinGaloisDefsNs6 L t → F → NNReal} {V : Submodule Ω F} (h0 : submoduleDef_78 ν (⊥ : Submodule Ω F) = 0)
    (hV : 0 < finrank Ω V) {η a₀ : ℝ} (hη : 0 < η) (h : IsFinrankSubmoduleLePred8 ν V a₀) : ∃ a ≤ a₀, IsFinrankSubmoduleLePred8 ν V a ∧ ¬IsFinrankSubmoduleLePred8 ν V (a - η) := by
  by_contra hc
  push Not at hc
  have all : ∀ n : ℕ, IsFinrankSubmoduleLePred8 ν V (a₀ - n * η) := fun n => by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      have := hc _ (sub_le_self _ (by positivity)) ih
      convert this using 1
      push_cast
      ring
  have r : (0 : ℝ) < η * finrank Ω V := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt ((submoduleDef_78 ν V + a₀ * finrank Ω V) / (η * finrank Ω V))
  have := all n ⊥ bot_le
  rw [div_lt_iff₀ r] at hn
  rw [h0, finrank_bot] at this
  push_cast at this
  linarith

theorem matrix_linear_prop_of_submodule_lem_94 {ν : ArtinGaloisDefsNs6 L t → F → NNReal} {V : Submodule Ω F} [FiniteDimensional Ω V] {a a' : ℝ} (h : IsFinrankSubmoduleLePred8 ν V a)
    (ha : a ≤ a') : IsFinrankSubmoduleLePred8 ν V a' := fun W hW => by
  have r : (finrank Ω W : ℝ) ≤ finrank Ω V := by exact_mod_cast Submodule.finrank_mono hW
  have := h W hW
  nlinarith

theorem finrank_prop_of_submodule_lem_2 {ν : ArtinGaloisDefsNs6 L t → F → NNReal} {U V : Submodule Ω F} [FiniteDimensional Ω V] {a η : ℝ} (hη : 0 ≤ η)
    (h : IsFinrankSubmoduleLePred8 ν V a) (hU : U ≤ V) (hd : submoduleDef_78 ν V - submoduleDef_78 ν U ≤ -((a - η) * (finrank Ω V - finrank Ω U))) :
    IsFinrankSubmoduleLePred8 ν U (a + η * finrank Ω V) := fun W hW => by
  have := Submodule.finiteDimensional_of_le hU
  rcases hW.eq_or_lt with rfl | hW'
  · simp
  have r : (finrank Ω W : ℝ) + 1 ≤ finrank Ω U := by exact_mod_cast Submodule.finrank_lt_finrank_of_lt hW'
  have h1 := h W (hW.trans hU)
  have h2 : 0 ≤ η * finrank Ω U := by positivity
  have h3 := mul_le_mul_of_nonneg_left r (show 0 ≤ η * finrank Ω V by positivity)
  linarith

variable (C : AbelianHeightsStateNs L F t)

structure CoreArithmeticNs104 : Prop where
  cl : LinearRecurrenceNs64
  two : 2 ≤ genus Ω F
  dl : LogNormStruct2 L t F F F
  ad : ∀ n ≥ (1 : ℤ), MatrixLinearLocalNs (C.ν n) (matrixDef_200 Ω (n • C.X.K))
  bot : ∀ n ≥ (1 : ℤ), submoduleDef_78 (C.ν n) (⊥ : Submodule Ω F) = 0
  mul : ∀ b, ∀ n ≥ (0 : ℤ), ∀ q ∈ matrixDef_200 Ω C.X.K, ∀ q' ∈ matrixDef_200 Ω (n • C.X.K),
    C.ν (n + 1) b (q * q') ≤ C.ν 1 b q * C.ν n b q'
  deg : ∀ n ≥ (1 : ℤ), submoduleDef_78 (C.ν n) (matrixDef_200 Ω (n • C.X.K)) = C.la + n * (n - 1) / 2 * C.matrixLinearDef_800

structure CoreArithmeticNs3170 (m : ℤ) (B : SchemesCurvesNs8 Ω F) (c : ℝ) : Prop where
  one : 1 ≤ m
  le : B ≤ m • C.X.K
  deg : 6 * (genus Ω F : ℤ) - 6 ≤ B.deg_ne_lem
  core_arithmetic_eq_lem_8186 : IsFinrankSubmoduleLePred8 (C.ν m) (matrixDef_200 Ω B) c

def ConvexMeasureNs82 (D : SchemesCurvesNs8 Ω F) (a : ℝ) : Prop := ∀ m B c, CoreArithmeticNs3170 C m B c → CoreArithmeticNs3170 C (m + 1) (B + D) (c + a)

def ContainsSpecialLinear (D : SchemesCurvesNs8 Ω F) (s : ℝ) : Prop :=
  ∃ c : ℝ, ∀ n : ℕ, s * n ^ 2 ≤ 2 * submoduleDef_78 (C.ν (3 + n)) (matrixDef_200 Ω ((3 : ℤ) • C.X.K + (n : ℤ) • D)) + c * (n + 1)

variable {C}

theorem ContainsSpecialLinear.mono {D : SchemesCurvesNs8 Ω F} {s s' : ℝ} (h : ContainsSpecialLinear C D s) (hs : s' ≤ s) : ContainsSpecialLinear C D s' :=
  h.imp fun _ hc n => (mul_le_mul_of_nonneg_right hs (by positivity)).trans (hc n)

theorem ConvexMeasureNs82.abs_le_lem_10 {D B : SchemesCurvesNs8 Ω F} {a c : ℝ} {m : ℤ} (h : ConvexMeasureNs82 C D a) (hB : CoreArithmeticNs3170 C m B c) (n : ℕ) :
    CoreArithmeticNs3170 C (m + n) (B + (n : ℤ) • D) (c + n * a) := by
  induction n with
  | zero => simpa using hB
  | succ n ih =>
    convert h _ _ _ ih using 1
    · push_cast
      ring
    · push_cast
      module
    · push_cast
      ring

variable [MatrixLinearNs232 Ω F] (h : CoreArithmeticNs104 C)
include h

theorem CoreArithmeticNs104.matrix_linear_prop_of_submodule_lem {V : Submodule Ω F} {D : SchemesCurvesNs8 Ω F} {a : ℝ} (hV : V ≠ ⊥) (hF : WittSubspaceNs64 V D) (hD : D ≤ C.X.K)
    (hN : IsFinrankSubmoduleLePred8 (C.ν 1) V a) : ConvexMeasureNs82 C D a := fun m B c hB => by
  have d0 := witt_subspace_le_lem_98 h.cl (ne_bot_of_le_ne_bot hV hF.1)
  have d1 := sum_le_lem_1482 hD
  have d2 := hB.deg
  have d3 := h.two
  have m1 := hB.one
  rw [h.cl.val_fld_2456] at d1
  have le : B + D ≤ (m + 1) • C.X.K := by
    rw [add_smul, one_smul]
    exact add_le_add hB.le hD
  refine ⟨by omega, le, by rw [SchemesCurvesNs8.witt_subspace_le_lem_1044]; omega, ?_⟩
  have e : Submodule.map₂ (LinearMap.mul Ω F) V (matrixDef_200 Ω B) = matrixDef_200 Ω (B + D) := by
    rw [← Submodule.mul_eq_map₂, hF.mul h.cl C.X (by omega), add_comm]
  have hK := hF.1.trans (artin_galois_le_lem_3462 h.cl.val_fld_2362 hD)
  have hm := artin_galois_le_lem_3462 h.cl.val_fld_2362 hB.le
  rw [← e, add_comm c]
  exact h.dl.tensor _ _ _ _ _ _ _ _ (h.dl.sub _ _ _ (h.ad 1 le_rfl) (by rwa [one_smul])) (h.dl.sub _ _ _ (h.ad m m1) hm)
    (h.dl.sub _ _ _ (h.ad (m + 1) (by omega)) (e ▸ artin_galois_le_lem_3462 h.cl.val_fld_2362 le))
    (fun b v core_arithmetic_eq_lem_15176 v' hv' => h.mul b m (by omega) v (hK core_arithmetic_eq_lem_15176) v' (hm hv')) hN hB.core_arithmetic_eq_lem_8186

theorem CoreArithmeticNs104.primeCardDef : ∃ c, CoreArithmeticNs3170 C 3 ((3 : ℤ) • C.X.K) c :=
  (h.dl.bounded _ _ (h.ad 3 (by norm_num))).imp fun _ hc =>
    ⟨by norm_num, le_rfl, by rw [SchemesCurvesNs8.matrix_linear_le_lem_708, h.cl.val_fld_2456]; omega, hc⟩

theorem CoreArithmeticNs104.inj_exists_of_matrix_lem {B : SchemesCurvesNs8 Ω F} (hB : 6 * (genus Ω F : ℤ) - 6 ≤ B.deg_ne_lem) :
    (finrank Ω (matrixDef_200 Ω B) : ℝ) = B.deg_ne_lem + 1 - genus Ω F := by
  have := h.two
  exact_mod_cast h.cl.val_fld_3828 Ω F B (by omega)

theorem CoreArithmeticNs104.ArtinGaloisStruct12 {D : SchemesCurvesNs8 Ω F} {a : ℝ} (hD : ConvexMeasureNs82 C D a) : ContainsSpecialLinear C D (-(2 * D.deg_ne_lem * a)) := by
  obtain ⟨c, hc⟩ := h.primeCardDef
  refine ⟨2 * (|c * D.deg_ne_lem + a * (5 * genus Ω F - 5)| + |c * (5 * genus Ω F - 5)|), fun n => ?_⟩
  have g := hD.abs_le_lem_10 hc n
  have k := g.core_arithmetic_eq_lem_8186 ⊥ bot_le
  rw [h.bot _ g.one, finrank_bot, h.inj_exists_of_matrix_lem g.deg, SchemesCurvesNs8.witt_subspace_le_lem_1044, SchemesCurvesNs8.matrix_linear_le_lem_708, SchemesCurvesNs8.matrix_linear_le_lem_708, h.cl.val_fld_2456] at k
  push_cast at k
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  linarith [mul_le_mul_of_nonneg_right (le_abs_self (c * D.deg_ne_lem + a * (5 * genus Ω F - 5))) n0,
    le_abs_self (c * (5 * genus Ω F - 5)), abs_nonneg (c * D.deg_ne_lem + a * (5 * genus Ω F - 5)),
    mul_nonneg (abs_nonneg (c * (5 * genus Ω F - 5))) n0]

theorem CoreArithmeticNs104.matrix_linear_eq_lem_192 {D D' : SchemesCurvesNs8 Ω F} {a a' s : ℝ} (hD : ConvexMeasureNs82 C D a) (hD' : ConvexMeasureNs82 C D' a') (le : D ≤ D')
    (hs : ContainsSpecialLinear C D s) : ContainsSpecialLinear C D' (s - (D'.deg_ne_lem - D.deg_ne_lem) * (a + a')) := by
  obtain ⟨c, hc⟩ := h.primeCardDef
  obtain ⟨c', hs⟩ := hs
  have key : ∀ (j i n : ℕ), n = i + j → submoduleDef_78 (C.ν (3 + n)) (matrixDef_200 Ω ((3 : ℤ) • C.X.K + (n : ℤ) • D)) -
      (D'.deg_ne_lem - D.deg_ne_lem) * (c * j + a * (i * j + j * (j - 1) / 2) + a' * (j * (j + 1) / 2)) ≤
      submoduleDef_78 (C.ν (3 + n)) (matrixDef_200 Ω ((3 : ℤ) • C.X.K + (i : ℤ) • D + (j : ℤ) • D')) := fun j => by
    induction j with
    | zero =>
      rintro i n rfl
      simp
    | succ j ih =>
      intro i n hn
      have k := ih (i + 1) n (by omega)
      have g := hD'.abs_le_lem_10 (hD.abs_le_lem_10 hc i) (j + 1)
      have g' := hD'.abs_le_lem_10 (hD.abs_le_lem_10 hc (i + 1)) j
      have k' := g.core_arithmetic_eq_lem_8186 _ (artin_galois_le_lem_3462 h.cl.val_fld_2362 (D := (3 : ℤ) • C.X.K + ((i + 1 : ℕ) : ℤ) • D + (j : ℤ) • D') (by
        rw [← sub_nonneg]
        convert sub_nonneg.mpr le using 1
        push_cast
        module))
      rw [h.inj_exists_of_matrix_lem g.deg, h.inj_exists_of_matrix_lem g'.deg, show (3 : ℤ) + i + (j + 1 : ℕ) = 3 + n by omega] at k'
      simp only [SchemesCurvesNs8.witt_subspace_le_lem_1044, SchemesCurvesNs8.matrix_linear_le_lem_708] at k'
      generalize submoduleDef_78 (C.ν (3 + n)) (matrixDef_200 Ω ((3 : ℤ) • C.X.K + ((i + 1 : ℕ) : ℤ) • D + (j : ℤ) • D')) = x at k k'
      generalize submoduleDef_78 (C.ν (3 + n)) (matrixDef_200 Ω ((3 : ℤ) • C.X.K + (i : ℤ) • D + ((j + 1 : ℕ) : ℤ) • D')) = y at k' ⊢
      push_cast at k k' ⊢
      linarith
  refine ⟨c' + |(D'.deg_ne_lem - D.deg_ne_lem) * (2 * c - a + a')|, fun n => ?_⟩
  have k := key n 0 n (by omega)
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  simp only [Nat.cast_zero, zero_smul, add_zero] at k
  linarith [hs n, mul_le_mul_of_nonneg_right (le_abs_self ((D'.deg_ne_lem - D.deg_ne_lem) * (2 * c - a + a'))) n0,
    abs_nonneg ((D'.deg_ne_lem - D.deg_ne_lem) * (2 * c - a + a'))]

omit [MatrixLinearNs232 Ω F] in
theorem CoreArithmeticNs104.top {s : ℝ} (hs : ContainsSpecialLinear C C.X.K s) : s ≤ C.matrixLinearDef_800 := by
  obtain ⟨c, hs⟩ := hs
  refine submodule_matrix_abs_le_lem (c := c + |5 * C.matrixLinearDef_800| + |2 * C.la + 6 * C.matrixLinearDef_800|) fun n => ?_
  have k := hs n
  rw [← add_smul, h.deg _ (by omega)] at k
  push_cast at k
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  linarith [mul_le_mul_of_nonneg_right (le_abs_self (5 * C.matrixLinearDef_800)) n0, le_abs_self (2 * C.la + 6 * C.matrixLinearDef_800),
    abs_nonneg (5 * C.matrixLinearDef_800), mul_nonneg (abs_nonneg (2 * C.la + 6 * C.matrixLinearDef_800)) n0]

theorem CoreArithmeticNs104.log_card_sum_le_lem (r : ℕ) : ∀ (V : Submodule Ω F) (D : SchemesCurvesNs8 Ω F), finrank Ω V = r → V ≠ ⊥ → WittSubspaceNs64 V D → D ≤ C.X.K →
    ∀ η > (0 : ℝ), ∀ a₀, IsFinrankSubmoduleLePred8 (C.ν 1) V a₀ → ∃ a ≤ a₀ + η, IsFinrankSubmoduleLePred8 (C.ν 1) V a ∧ ∃ D₁ ≤ D, ∃ a₁ ≤ a, 0 ≤ D₁.deg_ne_lem ∧
      ConvexMeasureNs82 C D₁ a₁ ∧ ContainsSpecialLinear C D (-(2 * D.deg_ne_lem * a) + 4 * (submoduleDef_78 (C.ν 1) V + r * a) - 2 * (a - a₁) - η) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro V D hr hV hF hD η hη a₀ h₀
  have := h.cl.val_fld_3990 Ω F D
  have := Submodule.finiteDimensional_of_le hF.1
  have abelianHeightsDef_526 : (0 : ℝ) ≤ r := r.cast_nonneg
  obtain ⟨e, e0, he⟩ : ∃ e > (0 : ℝ), η = e * (4 * r * (r + 2) + r + 1) :=
    ⟨η / (4 * r * (r + 2) + r + 1), by positivity, by field_simp⟩
  have e1 : 0 ≤ e * r := by positivity
  have e2 : 0 ≤ e * r ^ 2 := by positivity
  obtain ⟨a, a0, a1, a2⟩ := sum_ne_zero_of_abs_lem (h.bot 1 le_rfl)
    (Nat.pos_of_ne_zero fun e => hV (Submodule.finrank_eq_zero.mp e)) e0 h₀
  unfold IsFinrankSubmoduleLePred8 at a2
  push Not at a2
  obtain ⟨U, u1, core_arithmetic_eq_lem_20322⟩ := a2
  by_cases hU : U = ⊥
  · have m := h.matrix_linear_prop_of_submodule_lem hV hF hD a1
    refine ⟨a, by linarith, a1, D, le_rfl, a, le_rfl, witt_subspace_le_lem_98 h.cl (ne_bot_of_le_ne_bot hV hF.1), m,
      (h.ArtinGaloisStruct12 m).mono ?_⟩
    rw [hU, h.bot 1 le_rfl, finrank_bot, hr] at core_arithmetic_eq_lem_20322
    push_cast at core_arithmetic_eq_lem_20322
    linarith
  have lt : finrank Ω U < r :=
    hr ▸ Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne u1 (by rintro rfl; simp at core_arithmetic_eq_lem_20322))
  obtain ⟨E, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662⟩ := matrix_linear_exists_of_submodule_lem_24 h.cl hU (u1.trans hF.1)
  obtain ⟨b, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, D₁, d1, a₁, d2, d3, core_arithmetic_le_lem_3474, combinatorics_graph_eq_lem_3330⟩ :=
    ih _ lt U E rfl hU matrix_linear_eq_lem_662 (matrix_linear_eq_lem_9940.trans hD) e e0 _ (finrank_prop_of_submodule_lem_2 e0.le a1 u1 core_arithmetic_eq_lem_20322.le)
  rw [hr] at matrix_linear_eq_lem_4104 core_arithmetic_eq_lem_20322
  have n := matrix_linear_prop_of_submodule_lem_94 a1 (show a ≤ a + e * r + e by linarith)
  refine ⟨a + e * r + e, by linarith, n, D₁, d1.trans matrix_linear_eq_lem_9940, a₁, d2.trans matrix_linear_eq_lem_4104, d3, core_arithmetic_le_lem_3474,
    (h.matrix_linear_eq_lem_192 (h.matrix_linear_prop_of_submodule_lem hU matrix_linear_eq_lem_662 (matrix_linear_eq_lem_9940.trans hD) mvpoly_poly_eq_lem_1986) (h.matrix_linear_prop_of_submodule_lem hV hF hD n) matrix_linear_eq_lem_9940 combinatorics_graph_eq_lem_3330).mono ?_⟩
  have c1 := finrank_le_of_submodule_lem_12 h.cl C.X hV hF.1 hD
  have c2 := finrank_le_of_submodule_lem_12 h.cl C.X hU matrix_linear_eq_lem_662.1 (matrix_linear_eq_lem_9940.trans hD)
  have matrix_linear_eq_lem_12938 : (4 * finrank Ω U - 2 : ℝ) ≤ D.deg_ne_lem + E.deg_ne_lem := by
    have : 4 * (finrank Ω U : ℤ) - 2 ≤ D.deg_ne_lem + E.deg_ne_lem := by omega
    exact_mod_cast this
  have combinatoricsGraphDef_634 := mul_le_mul_of_nonneg_right matrix_linear_eq_lem_12938 (sub_nonneg.mpr matrix_linear_eq_lem_4104)
  have combinatoricsGraphDef_290 : 0 ≤ e * (r + 2) * finrank Ω U := by positivity
  linarith

theorem CoreArithmeticNs104.MatrixLinearNs108 : 4 * (genus Ω F - 1) * C.la ≤ genus Ω F * C.matrixLinearDef_800 := by
  have g2 : (2 : ℝ) ≤ genus Ω F := by exact_mod_cast h.two
  have hr := finrank_eq_lem_344 h.cl C.X
  have hV : matrixDef_200 Ω C.X.K ≠ ⊥ := (finrank_iff_lem_2 h.cl).mpr (by have := h.two; omega)
  obtain ⟨D, hD, hF⟩ := matrix_linear_exists_of_submodule_lem_24 h.cl hV le_rfl
  obtain rfl : C.X.K = D := by
    by_contra hn
    obtain ⟨P, hP⟩ := not_forall.mp fun hp => hn (le_antisymm (Finsupp.le_def.mpr hp) hD)
    have c1 := finrank_le_of_submodule_lem_12 h.cl C.X hV hF.1 hD
    have c2 := sum_le_lem_1482 (A := D) (B := C.X.K - Finsupp.single P 1) (Finsupp.le_def.mpr fun Q => by
      classical
      have := Finsupp.le_def.mp hD Q
      rw [Finsupp.sub_apply, Finsupp.single_apply]
      split_ifs with e
      · subst e
        omega
      · omega)
    rw [matrix_linear_le_lem_1494, h.cl.val_fld_2456] at c2
    omega
  have ad := h.ad 1 le_rfl
  have dg := h.deg 1 le_rfl
  rw [one_smul] at ad dg
  obtain ⟨a₀, h₀⟩ := h.dl.bounded _ _ ad
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨e, e0, he⟩ : ∃ e > (0 : ℝ), η = e * (genus Ω F - 1) :=
    ⟨η / (genus Ω F - 1), div_pos hη (by linarith), by rw [div_mul_cancel₀ _ (by linarith)]⟩
  obtain ⟨a, -, a1, D₁, d1, a₁, d2, d3, core_arithmetic_le_lem_3474, combinatorics_graph_eq_lem_3330⟩ := h.log_card_sum_le_lem _ _ _ hr hV hF le_rfl e e0 a₀ h₀
  have linear_recurrence_eq_lem_486 := h.top combinatorics_graph_eq_lem_3330
  have linear_recurrence_eq_lem_500 := h.top (h.matrix_linear_eq_lem_192 core_arithmetic_le_lem_3474 (h.matrix_linear_prop_of_submodule_lem hV hF le_rfl a1) d1 (h.ArtinGaloisStruct12 core_arithmetic_le_lem_3474))
  rw [h.cl.val_fld_2456] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
  rw [dg] at linear_recurrence_eq_lem_486
  push_cast at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
  have linear_recurrence_eq_lem_320 := mul_le_mul_of_nonneg_left linear_recurrence_eq_lem_486 (show (0 : ℝ) ≤ genus Ω F - 1 by linarith)
  have linear_recurrence_eq_lem_844 := mul_nonneg (show (0 : ℝ) ≤ D₁.deg_ne_lem by exact_mod_cast d3) (sub_nonneg.mpr d2)
  linarith

end WittSubspaceWeightsNs

theorem matrix_linear_eq_lem_10048 (matrix_linear_eq_lem_7804 : ArtinGaloisNs206) (hN : IsCoreArithmeticEqPred2592) : IsMatrixLinearLePred128 := by
  intro L Ω F _ _ _ _ _ _ t hB hg C
  obtain ⟨n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := hN L Ω F t hB hg C
  have R : ∀ n : ℤ, C.X.R n 0 = matrixDef_200 Ω (n • C.X.K) := fun n => by rw [Frame.R, add_zero]
  have ad : ∀ n ≥ (1 : ℤ), MatrixLinearLocalNs (C.ν n) (matrixDef_200 Ω (n • C.X.K)) := fun n hn => by
    rw [← R]
    rcases hn.eq_or_lt with rfl | hn
    exacts [n1, (matrix_linear_eq_lem_7804.combinatoricsGraphDef_454 L Ω F t hB hg C n hn).1]
  refine WittSubspaceWeightsNs.CoreArithmeticNs104.MatrixLinearNs108 ⟨matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem, hg, matrix_linear_eq_lem_7804.val_fld_1726.degree L Ω t hB F F F, ad,
    fun n hn => (matrix_linear_eq_lem_7804.val_fld_1892 L Ω t hB F _ _ 0 (ad n hn)).1, fun b n hn q hq q' hq' => ?_, fun n hn => ?_⟩
  · rw [add_comm]
    exact ((MatrixLinearNs2608.matrix_linear_eq_lem_3690 ⟨matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem, matrix_linear_eq_lem_7804.val_fld_1726, matrix_linear_eq_lem_7804.matrix_linear_dvd_of_ideal_prime_lem⟩ matrix_linear_eq_lem_7804.loc matrix_linear_eq_lem_7804.nodal matrix_linear_eq_lem_7804.form.IsAbsExistsPred188 L Ω F t hB hg C b 1
      zero_le_one).2 n hn q (by rwa [R, one_smul]) q' (by rwa [R])).2
  · rw [← R, convexMeasureDef_106 n hn, polynomial_rings_not_lem_24, AbelianHeightsStateNs.matrixLinearDef_800]
    ring

end Arithmetic2.Parshin.AbelianHeightsNs112
