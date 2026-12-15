import Proofs.CoreArithmetic.WittSubspaceNs38CoreArithmetic1802
import Proofs.CoreArithmetic.WittSubspaceNs38CoreArithmetic2174
import Proofs.CoreArithmetic.WittSubspaceNs38CalculusWittSubspaceEq

namespace Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs38
open Arithmetic2.E.CoreArithmeticNs156 Arithmetic2.V.CombinatoricsGraphNs30 Loc Loc.CoreArithmeticNs3732 Loc.Sized2 Loc.LinearRecurrencePointNs CoreArithmeticNs1322 WittSubspaceNs344 WittSubspaceNs344.MatrixLinearNs1812 WittSubspaceWeightsNs4 ConvexMeasureNs528

section
variable {α : Type} [Primcodable α] {f g h : α → ℕ}

theorem computable_eq_lem_308 (hf : Computable f) : Computable fun a => Nat.log 2 (f a) := by
  have pow : Primrec₂ fun (_ k : ℕ) => 2 ^ k :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp₂ (Primrec₂.const 2) Primrec₂.right
  refine ((Primrec.nat_findGreatest (p := fun n k => 2 ^ k ≤ n) Primrec.id
    (Primrec.nat_le.comp₂ pow Primrec₂.left)).to_comp.of_eq fun n => ?_).comp hf
  exact Nat.findGreatest_eq_iff.2 ⟨Nat.log_le_self 2 n, fun h => Nat.pow_log_le_self 2 fun e => h (by simp [e]),
    fun j hj _ => (Nat.lt_pow_of_log_lt one_lt_two hj).not_ge⟩

theorem computable_eq_lem_588 (hf : Computable f) (hg : Computable g) (hh : Computable h) :
    Computable fun a => polynomial_rings_eq_lem_3634 (f a) (g a) (h a) := by
  have key : ∀ G c k : ℕ, Nat.rec (motive := fun _ => ℕ) c (fun _ IH => 2 * c + (G + 1) * IH) k = polynomial_rings_eq_lem_3634 G c k := by
    intro G c k
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg (fun x => 2 * c + (G + 1) * x) ih
  have step : Computable fun q : α × ℕ × ℕ => 2 * g q.1 + (f q.1 + 1) * q.2.2 :=
    mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) (hg.comp Computable.fst))
      (matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 (hf.comp Computable.fst) (computable_eq_lem_58 1)) (Computable.snd.comp Computable.snd))
  exact (Computable.nat_rec (h := fun a p => 2 * g a + (f a + 1) * p.2) hh hg step.to₂).of_eq fun _ => key _ _ _

end

theorem computable_prop_lem_50 : Computable (polynomialRingsDef_586 coreArithmeticDef_220) ∧ Computable₂ (IsMvpolyPolyLePred88 coreArithmeticDef_220) ∧ Computable polynomialRingsDef_226 ∧
    Computable coreArithmeticDef_2594 ∧ Computable (IsPrimeEqPred32 coreArithmeticDef_1802) := by
  have step : ∀ {F F' : ℕ → ℕ} {P : Prop}, (∀ g, F g = F' g) → Computable F' → (Computable F → P) → P :=
    fun e h k => k (h.of_eq fun g => (e g).symm)
  refine step (combinatoricsGraphDef_426.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (combinatoricsGraphDef_536.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (linearRecurrenceDef_242.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (linearRecurrenceDef_240.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (linearRecurrenceDef_202.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (linearRecurrenceDef_80.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (linearRecurrenceDef_90.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (linearRecurrenceDef_192.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (linearRecurrenceDef_150.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (polynomialRingsDef_834.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (IsMvpolyPolyCardLePred6.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (combinatoricsGraphDef_416.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (artinGaloisDef_1464.eq_1 combinatoricsGraphDef_416) ?_ fun _ => ?_
  rotate_left
  refine step (artinGaloisDef_1018.eq_1 combinatoricsGraphDef_416) ?_ fun _ => ?_
  rotate_left
  refine step (wittSubspaceDef_432.eq_1 IsWittSubspaceLePred34) ?_ fun _ => ?_
  rotate_left
  refine step (wittSubspaceDef_462.eq_1 IsWittSubspaceLePred34 polynomialRingsDef_834) ?_ fun _ => ?_
  rotate_left
  refine step (wittSubspaceDef_774.eq_1 IsWittSubspaceLePred34 (artinGaloisDef_1464 combinatoricsGraphDef_416) (artinGaloisDef_1018 combinatoricsGraphDef_416) polynomialRingsDef_834) ?_ fun _ => ?_
  rotate_left
  refine step (coreArithmeticDef_2414.eq_1 IsWittSubspaceLePred34 (artinGaloisDef_1464 combinatoricsGraphDef_416) (artinGaloisDef_1018 combinatoricsGraphDef_416) polynomialRingsDef_834) ?_ fun _ => ?_
  rotate_left
  refine step (polynomialRingsDef_1128.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (polynomialRingsDef_728.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (polynomialRingsDef_586.eq_1 coreArithmeticDef_220) ?_ fun _ => ?_
  rotate_left
  refine step (abs_eq_lem_1468.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (core_arithmetic_eq_lem_20278.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (polynomialRingsDef_226.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (artinGaloisDef_1252.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (abelianHeightsDef_170.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (IsAbelianHeightsLePred34.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (abelianHeightsDef_174.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (abelianHeightsDef_756.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (wittSubspaceDef_150.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (abelianHeightsDef_266.eq_1 coreArithmeticDef_1802) ?_ fun _ => ?_
  rotate_left
  refine step (matrix_linear_le_lem_536.eq_1 coreArithmeticDef_1802) ?_ fun _ => ?_
  rotate_left
  refine step (abelianHeightsDef_242.eq_1 coreArithmeticDef_1802) ?_ fun _ => ?_
  rotate_left
  refine step (IsPrimeEqPred32.eq_1 coreArithmeticDef_1802) ?_ fun _ => ?_
  rotate_left
  refine ⟨?_, Computable₂.mk ?_, ?_, ?_, ?_⟩
  all_goals
    try delta IsMvpolyPolyLePred88 polynomialRingsDef_582 IsCoeffNatDegTotDegLePred wittSubspaceDef_90 matrixLinearDef_436 artinGaloisDef_10 wittSubspaceDef_614 wittSubspaceDef_828 wittSubspaceDef_518 wittSubspaceDef_762 wittSubspaceDef_560
    try delta coreArithmeticDef_2594 IsLogHeightExpCardLePred IsAbelianHeightsLePred38 IsArtinGaloisEqPred2068 linear_recurrence_eq_lem_500 wittSubspaceDef_552 ArtinGaloisNs264.bound IsWittSubspaceLtPred42 IsCardLePred78
    repeat' first
      | with_reducible assumption
      | with_reducible exact witt_subspace_eq_zero_lem_228
      | with_reducible exact Computable.fst
      | with_reducible exact Computable.snd
      | with_reducible exact computable_eq_lem_58 _
      | with_reducible apply mvpoly_poly_deriv_exists_lem_52
      | with_reducible apply matrix_det_eq_zero_lem_2
      | with_reducible apply computable_eq_lem
      | with_reducible apply computable_eq_lem_1294
      | with_reducible apply computable_eq_lem_308
      | with_reducible apply computable_eq_lem_588
      | with_reducible apply computable_eq_lem_92 computable_eq_lem_1198
      | with_reducible refine Computable.comp (by with_reducible assumption) ?_
      | delta coreArithmeticDef_1802 wittSubspaceDef_274 IsWittSubspaceLePred34 coreArithmeticDef_220

theorem tot_deg_ne_zero_lem {size : ℕ → ℕ} {monoAbsDef : ℕ → ℕ → ℕ} (hs : Computable size) (ht : Computable₂ monoAbsDef) :
    Computable₂ (wittSubspaceDef_570 size monoAbsDef) :=
  Computable₂.mk (matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 (ht.comp (hs.comp Computable.fst) Computable.snd) (computable_eq_lem_58 1)) (hs.comp Computable.fst))

theorem computable_eq_lem_960 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) : Computable (f ∘ g) := hf.comp hg

theorem artin_galois_iff_lem_4 {B : ℕ → ℕ} {size : ℕ → ℕ → ℕ} (hB : Computable B) (hs : Computable₂ size) :
    Computable₂ fun g m => (B (size g m) + 1) * size g m := Computable₂.mk (matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 (hB.comp hs) (computable_eq_lem_58 1)) hs)

end Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs38

namespace Arithmetic2.WittSubspaceWeightNs10
open WittSubspaceNs38

def wittSubspaceDef_300 : ℕ → ℕ → ℕ := coreArithmeticDef_1464 E.constantZero coreArithmeticDef_1802 coreArithmeticDef_2594

theorem computable_eq_lem_760 (d n : ℕ) : AbcStatement.SharpInequalityAt d (1 / (n + 1)) (wittSubspaceDef_300 d n) := core_arithmetic_prop_lem_1762 core_arithmetic_eq_lem_17728 d n

theorem computable_eq_lem_1258 : Computable₂ wittSubspaceDef_300 := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := computable_prop_lem_50
  delta wittSubspaceDef_300 coreArithmeticDef_1464 coreArithmeticDef_2174 coreArithmeticDef_2862
  exact computable_prop_lem_110 (computable_eq_lem_960 (computable_eq_lem_960 (computable_eq_lem_960 h₀ h₂) h₃) h₄)
    (tot_deg_ne_zero_lem h₄ (tot_deg_ne_zero_lem h₃ (tot_deg_ne_zero_lem h₂ (artin_galois_iff_lem_4
      (E.CoreArithmeticNs190.core_arithmetic_eq_lem_12588.2 E.ConstantFamily.comparisonConstantDiagonal E.auxiliaryConstant E.ConstantFamily.computable_eq_lem_1272 E.CoreArithmeticNs190.core_arithmetic_eq_lem_12588.1) h₁))))

theorem core_arithmetic_eq_lem_4816 : AbcStatement.IsComputableExistsPred54 := ⟨wittSubspaceDef_300, computable_eq_lem_1258, computable_eq_lem_760⟩

end Arithmetic2.WittSubspaceWeightNs10
