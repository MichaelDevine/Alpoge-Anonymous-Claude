import Proofs.CoreArithmetic.WittSubspaceNs38ComputableEq308
import Proofs.CoreArithmetic.AbcStatementCoreArithmeticEqPart2

namespace Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs3956
open AbcStatement Arithmetic2.E.CoreArithmeticNs3956 Arithmetic2.E.CoreArithmeticNs156 Arithmetic2.V.CombinatoricsGraphNs30

theorem abs_le_lem_1944 (S N : ℕ) : coreArithmeticDef_220 S N + 1 ≤ (N + 1) ^ 2 ^ S := by
  induction S generalizing N with
  | zero => simp [coreArithmeticDef_220]
  | succ S ih =>
    rw [pow_succ' 2, pow_mul]
    exact (ih (mvpolyPolyDef_420 N)).trans (Nat.pow_le_pow_left (by rw [mvpolyPolyDef_420]; nlinarith) _)

theorem abs_le_lem_2340 (G c n : ℕ) : polynomial_rings_eq_lem_3634 G c n ≤ 2 * c * (G + 2) ^ n := by
  induction n with
  | zero => simp only [polynomial_rings_eq_lem_3634, pow_zero]; omega
  | succ n ih =>
    rw [polynomial_rings_eq_lem_3634, pow_succ]
    nlinarith [Nat.mul_le_mul_left (G + 1) ih, Nat.le_mul_of_pos_right (2 * c) (show 0 < (G + 2) ^ n by positivity)]

theorem abs_le_lem_1408 (h y : ℕ) : tower (h + 1) y = tower h (2 ^ y) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [tower, ih, tower]

theorem abs_le_lem_1662 (h y c : ℕ) : tower h (y + c) ≤ tower (h + c) y := by
  induction c generalizing h with
  | zero => exact le_rfl
  | succ c ih =>
    rw [← add_assoc, ← add_assoc, add_right_comm h]
    exact ((core_arithmetic_le_lem_5722 h Nat.lt_two_pow_self).trans (abs_le_lem_1408 h _).ge).trans (ih _)

def CombinatoricsGraphNs20 {α : Type} (s : α → ℕ) (j c : ℕ) (f : α → ℕ) : Prop :=
  ∀ h y x, 20 ≤ y → Below h y 0 (s x) → Below (h + j) y c (f x)

namespace CombinatoricsGraphNs20
variable {α : Type} {s f g : α → ℕ} {j j' c c' J C : ℕ}

theorem mono (h : CombinatoricsGraphNs20 s j c f) (hj : j ≤ j') (hc : c ≤ c') : CombinatoricsGraphNs20 s j' c' f := fun k y x hy hx => by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction i with
  | zero => exact (h k y x hy hx).mono hc
  | succ i ih => exact (ih (Nat.le_add_right _ _)).up
theorem core_arithmetic_le_lem_78 (h : CombinatoricsGraphNs20 s j c f) (hg : ∀ x, g x ≤ f x) : CombinatoricsGraphNs20 s j c g := fun k y x hy hx =>
  (h k y x hy hx).core_arithmetic_le_lem_78 (hg x)
theorem self : CombinatoricsGraphNs20 s 0 0 s := fun _ _ _ _ hx => hx
theorem const (n : ℕ) : CombinatoricsGraphNs20 s 0 n fun _ => n := fun _ _ _ _ _ =>
  core_arithmetic_le_lem_2822 ((Nat.le_add_left _ _).trans Nat.lt_two_pow_self.le)
theorem add (hf : CombinatoricsGraphNs20 s j c f) (hg : CombinatoricsGraphNs20 s j' c' g) : CombinatoricsGraphNs20 s (max j j') (max c c' + 2) fun x => f x + g x :=
  fun k y x hy hx => (hf.mono (le_max_left _ _) le_rfl k y x hy hx).add (hg.mono (le_max_right _ _) le_rfl k y x hy hx)
theorem mul (hf : CombinatoricsGraphNs20 s j c f) (hg : CombinatoricsGraphNs20 s j' c' g) : CombinatoricsGraphNs20 s (max j j') (max c c' + 2) fun x => f x * g x :=
  fun k y x hy hx => (hf.mono (le_max_left _ _) le_rfl k y x hy hx).mul (hg.mono (le_max_right _ _) le_rfl k y x hy hx)
theorem combinatorics_graph_eq_lem_14 {e : ℕ} (hf : CombinatoricsGraphNs20 s j c f) : CombinatoricsGraphNs20 s j (c + e) fun x => f x ^ e :=
  fun k y x hy hx => (hf k y x hy hx).pow e
theorem pow (hf : CombinatoricsGraphNs20 s j c f) (hg : CombinatoricsGraphNs20 s j' c' g) :
    CombinatoricsGraphNs20 s (max (j - 1) j' + 1) (max c c' + 2) fun x => f x ^ g x := fun k y x hy hx =>
  Below.core_arithmetic_eq_lem_310 (hf.mono (j' := max (j - 1) j' + 1) (by omega) le_rfl k y x hy hx)
    (hg.mono (le_max_right _ _) le_rfl k y x hy hx)
theorem factorial_2 (hf : CombinatoricsGraphNs20 s j c f) : CombinatoricsGraphNs20 s (j + 1) (c + 2) fun x => (f x).factorial :=
  ((hf.pow hf).core_arithmetic_le_lem_78 fun _ => Nat.factorial_le_pow _).mono (by omega) (by omega)
theorem core_arithmetic_prop_lem_12 (hf : CombinatoricsGraphNs20 s j c f) : CombinatoricsGraphNs20 s j c fun x => f x - g x := hf.core_arithmetic_le_lem_78 fun _ => Nat.sub_le _ _
theorem comp {β : Type} {t F : β → ℕ} {u : α → β} (hF : CombinatoricsGraphNs20 t J C F) (hu : CombinatoricsGraphNs20 s j c fun x => t (u x)) :
    CombinatoricsGraphNs20 s (j + J) (c + C) fun x => F (u x) := fun k y x hy hx => by
  rw [← add_assoc]
  exact (hF _ _ _ (le_add_right hy) (hu k y x hy hx).core_arithmetic_prop_lem_1400).core_arithmetic_le_lem_3624
theorem core_arithmetic_prop_lem_8 {F : ℕ → ℕ} (hF : CombinatoricsGraphNs20 (fun b => b) j c F) :
    CombinatoricsGraphNs20 (fun b => b) j (max 3 c + 2) fun b => ∑ i ∈ Finset.range (b + 1), F i := fun k y b hy hb => by
  refine ((((self (s := fun b => b)).add (const 1)).mono j.zero_le le_rfl k y b hy hb).mul
    (b := 2 ^ 2 ^ tower (k + j) (y + c)) le_rfl).core_arithmetic_le_lem_78 ?_
  exact (Finset.sum_le_card_nsmul _ _ _ fun i hi =>
    hF k y i hy (hb.core_arithmetic_le_lem_78 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))).trans (by rw [Finset.card_range, smul_eq_mul])
theorem witt_subspace_le_lem_306 (hf : CombinatoricsGraphNs20 s j c f) (hc : c ≤ 10 ^ 6) : CombinatoricsGraphNs20 s (j + 1) 0 f := fun k y x hy hx => by
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le hy
  have : 20 + z + c ≤ 2 ^ (20 + z) := by
    have : z < 2 ^ z := Nat.lt_two_pow_self
    rw [pow_add]
    omega
  exact (hf k _ x hy hx).trans ((core_arithmetic_le_lem_5722 (k + j + 2) this).trans (abs_le_lem_1408 (k + j + 2) _).ge)
theorem matrix_linear_exists_lem_20 {F : ℕ → ℕ} (hF : CombinatoricsGraphNs20 (fun b => b) J C F) (hf : CombinatoricsGraphNs20 s j c f) :
    CombinatoricsGraphNs20 s (j + J) (c + C) fun x => F (f x) := hF.comp hf
theorem log_eq_lem_2 (hf : CombinatoricsGraphNs20 s j c f) : CombinatoricsGraphNs20 s (j - 1) c fun x => Nat.log 2 (f x) := fun k y x hy hx =>
  (Nat.log_mono_right (hf.mono (j' := j - 1 + 1) (by omega) le_rfl k y x hy hx)).trans_eq (Nat.log_pow one_lt_two _)
theorem elim (hf : CombinatoricsGraphNs20 s j c f) (hg : CombinatoricsGraphNs20 s j' c' g) :
    CombinatoricsGraphNs20 s (max j' (j + 2)) (max c c' + 10) fun x => coreArithmeticDef_220 (f x) (g x) :=
  (((hg.add (const 1)).pow ((const 2).pow hf)).core_arithmetic_le_lem_78 fun _ => (Nat.le_succ _).trans (abs_le_lem_1944 _ _)).mono (by omega) (by omega)
theorem matrix_linear_exists_of_poly_lem {u : α → ℕ} (hf : CombinatoricsGraphNs20 s j c f) (hg : CombinatoricsGraphNs20 s j' c' g) (hu : CombinatoricsGraphNs20 s J C u) :
    CombinatoricsGraphNs20 s (max (max j j') (J + 1)) (max (max c c') C + 10) fun x => polynomial_rings_eq_lem_3634 (f x) (g x) (u x) :=
  ((((const 2).mul hg).mul ((hf.add (const 2)).pow hu)).core_arithmetic_le_lem_78 fun _ => abs_le_lem_2340 _ _ _).mono (by omega) (by omega)
end CombinatoricsGraphNs20

section
open ArtinGaloisNs2960 ArtinGaloisNs2960.ArtinGaloisNs106 WittSubspaceNs38

theorem combinatorics_graph_eq_lem_2928 : CombinatoricsGraphNs20 (fun b => b) 0 60 IsFinrankLogLePred2 ∧ CombinatoricsGraphNs20 (fun b => b) 0 60 WittSubspaceNs512.IsWittSubspaceLePred68 ∧
    CombinatoricsGraphNs20 (fun b => b) 0 60 PolynomialRingsNs70.IsArtinGaloisLePred164 ∧ CombinatoricsGraphNs20 (fun b => b) 0 60 IsArtinGaloisLePred122 ∧
    CombinatoricsGraphNs20 (fun b => b) 1 60 CombinatoricsGraphDegreesNs2.combinatoricsGraphDef_140 ∧ CombinatoricsGraphNs20 (fun b => b) 1 60 ArtinGaloisPolyNs.IsArtinGaloisLePred32 ∧
    CombinatoricsGraphNs20 (fun b => b) 0 60 ArtinGaloisNs3100.matrixLinearDef_866 ∧ CombinatoricsGraphNs20 (fun b => b) 1 60 CombinatoricsGraphHouseNs4.combinatoricsGraphDef_50 ∧
    CombinatoricsGraphNs20 (fun b => b) 1 60 polynomialRingsDef_442 ∧ CombinatoricsGraphNs20 (fun b => b) 1 60 artinGaloisDef_618 ∧ CombinatoricsGraphNs20 (fun b => b) 1 60 coreArithmeticDef_1522 := by
  delta IsFinrankLogLePred2 WittSubspaceNs512.IsWittSubspaceLePred68 PolynomialRingsNs70.IsArtinGaloisLePred164 PolynomialRingsNs70.artinGaloisDef_186 PolynomialRingsNs70.artinGaloisDef_476
    PolynomialRingsNs70.artinGaloisDef_434 PolynomialRingsNs70.artinGaloisDef_1268 IsArtinGaloisLePred122 CombinatoricsGraphDegreesNs2.combinatoricsGraphDef_140 ArtinGaloisPolyNs.IsArtinGaloisLePred32
    ArtinGaloisPolyNs.artinGaloisDef_1176 ArtinGaloisPolyNs.artinGaloisDef_114 ArtinGaloisPolyNs.artinGaloisDef_980
    ArtinGaloisPolyNs.artinGaloisDef_532 ArtinGaloisNs3100.matrixLinearDef_866 ArtinGaloisNs3100.artinGaloisDef_1414
    ArtinGaloisNs3100.artinGaloisDef_1566 CombinatoricsGraphHouseNs4.combinatoricsGraphDef_50 CombinatoricsGraphHouseNs4.IsFinrankDetLePred CombinatoricsGraphHouseNs4.IsMvpolyPolyCardLePred32 CombinatoricsGraphHouseNs4.IsFinrankLePred38
    CombinatoricsGraphHouseNs4.IsFinrankLePred42 polynomialRingsDef_442 coreArithmeticDef_1522 artinGaloisDef_618 coreArithmeticDef_1888
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply CombinatoricsGraphNs20.mono
    case h =>
      repeat' with_reducible first
        | assumption | exact CombinatoricsGraphNs20.self | exact CombinatoricsGraphNs20.const _ | apply CombinatoricsGraphNs20.add | apply CombinatoricsGraphNs20.mul
        | apply CombinatoricsGraphNs20.combinatorics_graph_eq_lem_14 | apply CombinatoricsGraphNs20.pow | apply CombinatoricsGraphNs20.factorial_2 | apply CombinatoricsGraphNs20.core_arithmetic_prop_lem_12
    all_goals decide

open CombinatoricsGraphNs20 in
theorem combinatorics_graph_eq_lem_3366 : CombinatoricsGraphNs20 (fun b => b) 20 2000 submodulePrimeDef := by
  obtain ⟨-, -, -, hP, hI, hE, hC, hF, hS, hN, -⟩ := combinatorics_graph_eq_lem_2928
  have field : CombinatoricsGraphNs20 (fun b => b) 1 200 (CombinatoricsGraphDegreesNs2.monoDef_14 IsArtinGaloisLePred122) :=
    ((hP.core_arithmetic_prop_lem_8.comp hI).add hI).mono (by decide) (by decide)
  have values : CombinatoricsGraphNs20 (fun b => b) 2 130 coreArithmeticDef_268 :=
    (hF.comp ((((const 2).mul self).add (const 1)).add hS)).mono (by decide) (by decide)
  have u₁ := (values.add ((const 2).mul self)).add (const 2)
  have tensorLiouvilleDef_56 := (hF.comp u₁).add u₁
  have family : CombinatoricsGraphNs20 (fun b => b) 4 300 (ArtinGaloisNs936.abelianHeightsDef_382 CombinatoricsGraphHouseNs4.combinatoricsGraphDef_50 coreArithmeticDef_268) :=
    ((hF.comp tensorLiouvilleDef_56).add tensorLiouvilleDef_56).mono (by decide) (by decide)
  have v₀ := (const (s := fun b : ℕ => b) 2).mul ((self.mul self).add self)
  have v₁ := (self.add v₀).add (self.mul v₀)
  have v₂ := (hC.comp v₁).add v₁
  have v₃ := (self (s := fun b : ℕ => b)).add (const 1)
  have rep : CombinatoricsGraphNs20 (fun b => b) 0 200 (artinGaloisDef_700 ArtinGaloisNs3100.matrixLinearDef_866) :=
    (v₃.mul (v₃.mul (v₂.add (self.mul (hC.comp v₂))))).mono (by decide) (by decide)
  have parts : CombinatoricsGraphNs20 (fun b => b) 4 310 (coreArithmeticDef_1936 (CombinatoricsGraphDegreesNs2.monoDef_14 IsArtinGaloisLePred122)
      ArtinGaloisPolyNs.IsArtinGaloisLePred32 ArtinGaloisNs3100.matrixLinearDef_866) :=
    ((((field.add hE).add rep).add values).add family).mono (by decide) (by decide)
  delta submodulePrimeDef
  generalize coreArithmeticDef_1936 (CombinatoricsGraphDegreesNs2.monoDef_14 IsArtinGaloisLePred122) ArtinGaloisPolyNs.IsArtinGaloisLePred32
    ArtinGaloisNs3100.matrixLinearDef_866 = G at parts ⊢
  have step : CombinatoricsGraphNs20 (fun b => b) 4 312 (polynomialRingsDef_764 G) := self.add parts
  exact ((step.comp ((step.comp (step.comp (step.comp step))).add hN)).add (parts.add self).factorial_2).mono
    (by decide) (by decide)

open CombinatoricsGraphNs20 in
theorem combinatorics_graph_eq_lem_2888 {G : ℕ → ℕ} {T : ℕ → ℕ → ℕ} (hG : CombinatoricsGraphNs20 (fun b => b) 20 3000 G)
    (hT : CombinatoricsGraphNs20 (fun p : ℕ × ℕ => p.1 + p.2) 15 3000 fun p => T p.1 p.2) (s : ℕ) :
    CombinatoricsGraphNs20 (fun b => b) (96 * s + 21) 0 (absDef_480 G T s) := by
  induction s with
  | zero => exact hG.witt_subspace_le_lem_306 (by norm_num)
  | succ s ih =>
    have r : CombinatoricsGraphNs20 (fun b => b) _ _ fun b => absDef_480 G T s (G^[4] b) :=
      ih.comp (hG.comp (hG.comp (hG.comp hG)))
    have t := hT.comp (u := fun b => (G b, 2 * absDef_480 G T s (G^[4] b))) (hG.add ((const 2).mul r))
    exact (((t.add ((const 4).mul r)).add ((const 2).mul (hG.comp hG))).witt_subspace_le_lem_306 (by norm_num)).mono (by omega) le_rfl
end

open WittSubspaceNs38 Loc Loc.CoreArithmeticNs3732 Loc.Sized2 Loc.LinearRecurrencePointNs CoreArithmeticNs1322 WittSubspaceNs344 WittSubspaceNs344.MatrixLinearNs1812 WittSubspaceWeightsNs4 ConvexMeasureNs528 in
theorem combinatorics_graph_eq_lem_4476 : CombinatoricsGraphNs20 (fun b => b) 2 50 (polynomialRingsDef_586 coreArithmeticDef_220) ∧
    (CombinatoricsGraphNs20 (fun p : ℕ × ℕ => p.1 + p.2) 3 120 fun p => IsMvpolyPolyLePred88 coreArithmeticDef_220 p.1 p.2) ∧ CombinatoricsGraphNs20 (fun b => b) 0 55 polynomialRingsDef_226 ∧
    CombinatoricsGraphNs20 (fun b => b) 2 255 coreArithmeticDef_2594 ∧ CombinatoricsGraphNs20 (fun b => b) 2 2150 (IsPrimeEqPred32 coreArithmeticDef_1802) := by
  have step : ∀ (j c : ℕ) {F F' : ℕ → ℕ} {P : Prop}, (∀ g, F g = F' g) → CombinatoricsGraphNs20 (fun b => b) j c F' →
      (CombinatoricsGraphNs20 (fun b => b) j c F → P) → P := fun _ _ _ _ _ e h k => k (h.core_arithmetic_le_lem_78 fun g => (e g).le)
  have f : CombinatoricsGraphNs20 (fun p : ℕ × ℕ => p.1 + p.2) 0 0 fun p => p.1 := CombinatoricsGraphNs20.self.core_arithmetic_le_lem_78 fun _ => Nat.le_add_right _ _
  have g : CombinatoricsGraphNs20 (fun p : ℕ × ℕ => p.1 + p.2) 0 0 fun p => p.2 := CombinatoricsGraphNs20.self.core_arithmetic_le_lem_78 fun _ => Nat.le_add_left _ _
  refine step 0 10 (combinatoricsGraphDef_426.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 20 (combinatoricsGraphDef_536.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 40 (linearRecurrenceDef_242.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 70 (linearRecurrenceDef_240.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 75 (linearRecurrenceDef_202.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 70 (linearRecurrenceDef_80.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 90 (linearRecurrenceDef_90.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 100 (linearRecurrenceDef_192.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 135 (linearRecurrenceDef_150.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 1 160 (polynomialRingsDef_834.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 1 30 (IsMvpolyPolyCardLePred6.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 1 50 (combinatoricsGraphDef_416.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 1 60 (artinGaloisDef_1464.eq_1 combinatoricsGraphDef_416) ?_ fun _ => ?_
  rotate_left
  refine step 1 65 (artinGaloisDef_1018.eq_1 combinatoricsGraphDef_416) ?_ fun _ => ?_
  rotate_left
  refine step 1 50 (wittSubspaceDef_432.eq_1 IsWittSubspaceLePred34) ?_ fun _ => ?_
  rotate_left
  refine step 2 225 (wittSubspaceDef_462.eq_1 IsWittSubspaceLePred34 polynomialRingsDef_834) ?_ fun _ => ?_
  rotate_left
  refine step 2 235 (wittSubspaceDef_774.eq_1 IsWittSubspaceLePred34 (artinGaloisDef_1464 combinatoricsGraphDef_416) (artinGaloisDef_1018 combinatoricsGraphDef_416) polynomialRingsDef_834) ?_ fun _ => ?_
  rotate_left
  refine step 2 255 (coreArithmeticDef_2414.eq_1 IsWittSubspaceLePred34 (artinGaloisDef_1464 combinatoricsGraphDef_416) (artinGaloisDef_1018 combinatoricsGraphDef_416) polynomialRingsDef_834) ?_ fun _ => ?_
  rotate_left
  refine step 0 10 (polynomialRingsDef_1128.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 25 (polynomialRingsDef_728.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 2 50 (polynomialRingsDef_586.eq_1 coreArithmeticDef_220) ?_ fun _ => ?_
  rotate_left
  refine step 0 45 (abs_eq_lem_1468.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 40 (core_arithmetic_eq_lem_20278.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 55 (polynomialRingsDef_226.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 15 (artinGaloisDef_1252.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 2020 (abelianHeightsDef_170.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 20 (IsAbelianHeightsLePred34.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 2030 (abelianHeightsDef_174.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 2050 (abelianHeightsDef_756.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 1 2065 (wittSubspaceDef_150.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 2 2100 (abelianHeightsDef_266.eq_1 coreArithmeticDef_1802) ?_ fun _ => ?_
  rotate_left
  refine step 2 2115 (matrix_linear_le_lem_536.eq_1 coreArithmeticDef_1802) ?_ fun _ => ?_
  rotate_left
  refine step 2 2115 (abelianHeightsDef_242.eq_1 coreArithmeticDef_1802) ?_ fun _ => ?_
  rotate_left
  refine step 2 2150 (IsPrimeEqPred32.eq_1 coreArithmeticDef_1802) ?_ fun _ => ?_
  rotate_left
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    try delta IsMvpolyPolyLePred88 polynomialRingsDef_582 IsCoeffNatDegTotDegLePred wittSubspaceDef_90 matrixLinearDef_436 artinGaloisDef_10 wittSubspaceDef_614 wittSubspaceDef_828 wittSubspaceDef_518 wittSubspaceDef_762 wittSubspaceDef_560
    try delta coreArithmeticDef_2594 IsLogHeightExpCardLePred IsAbelianHeightsLePred38 IsArtinGaloisEqPred2068 linear_recurrence_eq_lem_500 wittSubspaceDef_552 ArtinGaloisNs264.bound IsWittSubspaceLtPred42 IsCardLePred78
    apply CombinatoricsGraphNs20.mono
    case h =>
      repeat' with_reducible first
        | assumption | exact CombinatoricsGraphNs20.self | exact CombinatoricsGraphNs20.const _ | apply CombinatoricsGraphNs20.add | apply CombinatoricsGraphNs20.mul
        | apply CombinatoricsGraphNs20.combinatorics_graph_eq_lem_14 | apply CombinatoricsGraphNs20.pow | apply CombinatoricsGraphNs20.factorial_2 | apply CombinatoricsGraphNs20.log_eq_lem_2 | apply CombinatoricsGraphNs20.elim
        | apply CombinatoricsGraphNs20.matrix_linear_exists_of_poly_lem | (apply CombinatoricsGraphNs20.matrix_linear_exists_lem_20; assumption) | delta coreArithmeticDef_1802 wittSubspaceDef_274 IsWittSubspaceLePred34
    all_goals decide

open CombinatoricsGraphNs20 in
theorem combinatorics_graph_eq_lem_5552 {z : ℕ → ℕ} {T : ℕ → ℕ → ℕ} {j c J C : ℕ} (hz : CombinatoricsGraphNs20 (fun b => b) j c z)
    (hT : CombinatoricsGraphNs20 (fun p : ℕ × ℕ => p.1 + p.2) J C fun p => T p.1 p.2) :
    CombinatoricsGraphNs20 (fun p : ℕ × ℕ => p.1 + p.2) (j + J) (c + C + 6) fun p => WittSubspaceNs38.wittSubspaceDef_570 z T p.1 p.2 := by
  have f := hz.comp (self.core_arithmetic_le_lem_78 fun p : ℕ × ℕ => Nat.le_add_right p.1 p.2)
  have t := hT.comp (u := fun p : ℕ × ℕ => (z p.1, p.2)) (f.add (self.core_arithmetic_le_lem_78 fun p => Nat.le_add_left p.2 p.1))
  exact ((t.add (const 1)).mul f).mono (by omega) (by omega)

open CombinatoricsGraphNs20 WittSubspaceNs38 in
theorem combinatorics_graph_le_lem_2930 (d n : ℕ) : wittSubspaceDef_300 d n ≤ tower (100 * (d + 1)) (d + n) := by
  obtain ⟨IsConvexMeasureExistsPred82, hH, hD, -, -, -, -, -, -, -, hF⟩ := combinatorics_graph_eq_lem_2928
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := combinatorics_graph_eq_lem_4476
  have hB : CombinatoricsGraphNs20 (fun b => b) 6 130 E.constantZero := fun _ _ _ hy hx => core_arithmetic_eq_lem_11924 hy hx
  have hK : CombinatoricsGraphNs20 (fun b => b) 6 2510 (coreArithmeticDef_2174 coreArithmeticDef_1802 coreArithmeticDef_2594) := by
    delta coreArithmeticDef_2174 Function.comp
    exact h₀.matrix_linear_exists_lem_20 (h₂.matrix_linear_exists_lem_20 (h₃.matrix_linear_exists_lem_20 h₄))
  have hG := (((((hD.add IsConvexMeasureExistsPred82).add hH).add combinatorics_graph_eq_lem_3366).add (hK.comp hF)).add
    ((const 100).mul (combinatorics_graph_eq_lem_14 (e := 5) (self.add (const 1))))).core_arithmetic_prop_lem_8
  have hT := (const 2).mul (combinatorics_graph_eq_lem_5552 hF (combinatorics_graph_eq_lem_5552 h₄ (combinatorics_graph_eq_lem_5552 h₃ (combinatorics_graph_eq_lem_5552 h₂
    (T := fun g m => (E.constantZero (IsMvpolyPolyLePred88 coreArithmeticDef_220 g m) + 1) * IsMvpolyPolyLePred88 coreArithmeticDef_220 g m) (((hB.matrix_linear_exists_lem_20 h₁).add (const 1)).mul h₁)))))
  have h := combinatorics_graph_eq_lem_2888 (T := fun b m => 2 * wittSubspaceDef_570 coreArithmeticDef_1522 (coreArithmeticDef_2862 E.constantZero coreArithmeticDef_1802 coreArithmeticDef_2594) b m)
    (hG.mono (by decide) (by decide)) (hT.mono (by decide) (by decide)) d 0 (d + n + 20) (d + 2 * n + 5) (by omega)
    (core_arithmetic_le_lem_2822 (a := d + 2 * n + 5) (by
      have : d + n < 2 ^ (d + n) := Nat.lt_two_pow_self
      rw [add_zero, pow_add]
      omega))
  have e : 100 * (d + 1) = 0 + (96 * d + 21) + 2 + (4 * d + 77) := by ring
  rw [e]
  exact (le_trans h (core_arithmetic_le_lem_5722 (0 + (96 * d + 21) + 2) (by omega))).trans (abs_le_lem_1662 _ _ _)

end Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs3956

theorem Arithmetic2.WittSubspaceWeightNs10.combinatorics_graph_eq_lem_3622 : AbcStatement.IsCoreArithmeticEqPred688 := fun d n F _ _ hF x h0 h1 =>
  (computable_eq_lem_760 d n F hF x h0 h1).trans (add_le_add le_rfl (Nat.cast_le.2 (CoreArithmeticNs3956.combinatorics_graph_le_lem_2930 d n)))
