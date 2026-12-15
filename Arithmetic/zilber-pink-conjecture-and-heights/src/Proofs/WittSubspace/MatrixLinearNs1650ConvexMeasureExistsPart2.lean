module

public import Proofs.MatrixLinear.MatrixLinearNs1650StepIff8Part2
public import Proofs.WittSubspace.MatrixLinearNs1650ZmodZmod172Part2
import Proofs.MatrixLinear.MatrixLinearNs1650WittSubspaceLtPart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370
variable {p m : ℕ} [Fact p.Prime] {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} (X : MatrixLinearNs850 m Ω κ) {ι : Type}

private theorem convex_measure_exists_lem_126 (hp : p ≠ 2) (n : ℕ) : ∃ h : ℤ, 2 * h ≡ 1 [ZMOD (p : ℤ) ^ n] := by
  obtain ⟨k, hk⟩ := ((Fact.out : p.Prime).odd_of_ne_two hp).pow (n := n)
  refine ⟨k + 1, Int.modEq_iff_dvd.2 ⟨-1, ?_⟩⟩
  have e := congrArg (Nat.cast : ℕ → ℤ) hk
  push_cast at e
  rw [e]
  ring

omit [Fact p.Prime] in
private theorem zmod_eq_lem_60 {n : ℕ} {h : ℤ} (hh : 2 * h ≡ 1 [ZMOD (p : ℤ) ^ n]) :
    (2⁻¹ : ZMod (p ^ n)) = (h : ZMod (p ^ n)) := by
  have e := (ZMod.intCast_eq_intCast_iff _ _ (p ^ n)).2 (by simpa using hh)
  push_cast at e
  exact ZMod.inv_eq_of_mul_eq_one _ _ _ e

private theorem witt_subspace_eq_lem_228 (ι : Type) : PerfectRing (ι → AlgClosureLoc6 p) p := by
  first | infer_instance | exact ⟨(PerfectRing.bijective_frobenius (R := AlgClosureLoc6 p) (p := p)).comp_left⟩

private theorem witt_coeff_lt_of_zmod_lem {n : ℕ} {z r : ℤ} 
    (h : (z : ZMod (p ^ n)) = (r : ZMod (p ^ n))) :
    ∀ j < n, (z : WittVector p (AlgClosureLoc6 p)).coeff j = (r : WittVector p (AlgClosureLoc6 p)).coeff j := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h.symm
  refine WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero.2 fun j hj => ?_
  rw [← Int.cast_sub, hk, Int.cast_mul, mul_comm, Int.cast_natCast, Nat.cast_pow]
  exact WittVector.mul_pow_charP_coeff_zero _ hj

private abbrev wittWittMvpolyDef (ξ : WittVector p (ι → AlgClosureLoc6 p)) (i : ι) : WittVector p (AlgClosureLoc6 p) :=
  WittVector.map (Pi.evalRingHom (fun _ => AlgClosureLoc6 p) i) ξ

private def wittPrimeDef_10 (p m : ℕ) [Fact p.Prime] (c : ℤ) (τ : ι → AlgClosureLoc6 p)  : ConvexMeasureNs874 p m ι :=
  [(c • convexMeasureDef_40 1, τ), (-(c • convexMeasureDef_40 1), -τ)]

private def coeffWittDef_2 (m : ℕ) (h : ℤ) (ξ : WittVector p (ι → AlgClosureLoc6 p)) : ConvexMeasureNs874 p m ι :=
  (List.ofFn fun j : Fin (m + 1) =>
    wittPrimeDef_10 p m ((p : ℤ) ^ (j : ℕ) * h) (ξ.coeff j ^ p ^ (m + 1 - 1 - j))).flatten

private theorem witt_subspace_eq_lem_1876 (c : ℤ) (τ : ι → AlgClosureLoc6 p) :
    norm_ne_zero_of_deriv_inj_lem (wittPrimeDef_10 p m c τ) = matrix_linear_le_lem_2338 (c • (matrix_linear_le_of_matrix_lem_2 τ - matrix_linear_le_of_matrix_lem_2 (-τ))) (convexMeasureDef_40 1) := by
  rw [smul_sub, sub_eq_add_neg, convex_measure_eq_lem_1662, convex_measure_eq_zero_lem_688, convex_measure_eq_lem_4696, convex_measure_eq_lem_4696]
  simp [norm_ne_zero_of_deriv_inj_lem, wittPrimeDef_10]

private theorem abs_sum_mem_lem_8 (l : List (ConvexMeasureNs874 p m ι)) : norm_ne_zero_of_deriv_inj_lem l.flatten = (l.map norm_ne_zero_of_deriv_inj_lem).sum := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [convex_measure_eq_lem_3638, ih]

private theorem witt_subspace_eq_of_witt_lem_40 [CharP (ι → AlgClosureLoc6 p) p] [PerfectRing (ι → AlgClosureLoc6 p) p] (h : ℤ)
    (ξ : WittVector p (ι → AlgClosureLoc6 p)) :
    norm_ne_zero_of_deriv_inj_lem (coeffWittDef_2 m h ξ) = matrix_linear_le_lem_2338 (IsWittCoeffSumNePred (m + 1) h ξ) (convexMeasureDef_40 1) := by
  rw [coeffWittDef_2, abs_sum_mem_lem_8, List.map_ofFn, List.sum_ofFn, IsWittCoeffSumNePred]
  refine (Finset.sum_congr rfl fun j _ => witt_subspace_eq_lem_1876 _ _).trans ?_
  exact (map_sum (AddMonoidHom.mk' (matrix_linear_le_lem_2338 · (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m)) (convex_measure_eq_lem_1662 · · _)) (fun j : Fin (m + 1) =>
    ((p : ℤ) ^ (j : ℕ) * h) •
      (matrix_linear_le_of_matrix_lem_2 (ξ.coeff j ^ p ^ (m + 1 - 1 - j)) - matrix_linear_le_of_matrix_lem_2 (-ξ.coeff j ^ p ^ (m + 1 - 1 - j))))
    _).symm

namespace MatrixLinearNs850
private theorem witt_subspace_eq_lem_3582 : X.CombinatoricsGraphNs350 0 = X.matrixLinearDef_216 0 := by
  rw [MatrixLinearNs850.CombinatoricsGraphNs350, zero_smul, X.matrix_linear_eq_lem_8248]

private theorem witt_subspace_eq_lem_3430 (u : IsSubmoduleIffPred42 p m) (D : ℕ) (t : (AlgClosureLoc6 p)ˣ) :
    X.a (convexMeasureDef_476 0 u) * convexMeasureDef_274 ((X.matrixLinearDef_216 0).tor p D t) * X.a (convexMeasureDef_476 0 (-u)) =
      convexMeasureDef_274 ((X.convex_measure_le_lem_54 u).tor p D t) := by
  rw [X.matrix_linear_eq_lem_6324, X.matrix_linear_eq_lem_14046, mul_assoc, ← map_mul, ← matrix_linear_eq_lem_618, add_neg_cancel, matrix_linear_eq_lem_3310, map_one,
    mul_one]

theorem witt_subspace_eq_of_zmod_lem_8 (D : ℕ) (w : ZMod (p ^ (m + 1))) (τ : AlgClosureLoc6 p) : convexMeasureDef_274 (wittZmodDef X.CombinatoricsGraphNs350 D w τ) =
    X.artinGaloisDef_1432 0 ((w * 2⁻¹) • convexMeasureDef_40 1) D τ * X.artinGaloisDef_1432 0 (-((w * 2⁻¹) • convexMeasureDef_40 1)) D (-τ) := by
  rcases GroupWithZero.eq_zero_or_unit τ with rfl | ⟨t, rfl⟩
  · simp [zmod_eq_lem_292, convex_measure_eq_lem_7370]
  have hn : -(t : AlgClosureLoc6 p) = ((-1 * t : (AlgClosureLoc6 p)ˣ) : AlgClosureLoc6 p) := by simp
  have key : X.a (convexMeasureDef_476 0 ((w * 2⁻¹) • convexMeasureDef_40 1)) * (convexMeasureDef_274 ((X.matrixLinearDef_216 0).tor p D (-1)))⁻¹ *
      X.a (convexMeasureDef_476 0 (-((w * 2⁻¹) • convexMeasureDef_40 1))) = convexMeasureDef_274 ((X.CombinatoricsGraphNs350 (w * 2⁻¹)).tor p D (-1)) := by
    rw [← map_inv, ← map_inv, inv_neg_one]
    exact X.witt_subspace_eq_lem_3430 _ D (-1)
  rw [hn, artinGaloisDef_1432, artinGaloisDef_1432, dite_eq_right t.ne_zero, dite_eq_right (Units.ne_zero _),
    Units.mk0_val, Units.mk0_val,
    wittZmodDef, dite_eq_right t.ne_zero, Units.mk0_val, zmodZmodDef_172, X.witt_subspace_eq_lem_3582]
  simp only [map_mul, map_inv, ← key]
  group

private theorem witt_subspace_eq_of_zmod_lem {c : ℤ} {w : ZMod (p ^ (m + 1))} (hc : w * 2⁻¹ = c)
    (τ : ι → AlgClosureLoc6 p) (D : ℕ) (i : ι) :
    X.convexMeasureDef_320 (wittPrimeDef_10 p m c τ) D i = convexMeasureDef_274 (wittZmodDef X.CombinatoricsGraphNs350 D w (τ i)) := by
  rw [witt_subspace_eq_of_zmod_lem_8, hc, Int.cast_smul_eq_zsmul]
  simp [convexMeasureDef_320, convexMeasureDef_860, ConvexMeasureNs874.at, wittPrimeDef_10]

private theorem witt_subspace_eq_lem_1988 (l : List (ConvexMeasureNs874 p m ι)) (D : ℕ) (i : ι) :
    X.convexMeasureDef_320 l.flatten D i = (l.map fun 𝔴 => X.convexMeasureDef_320 𝔴 D i).prod := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [convex_measure_eq_lem_5886, ih]

variable {h : ℤ} (hh : 2 * h ≡ 1 [ZMOD (p : ℤ) ^ (m + 1)])

include hh in
private theorem witt_subspace_eq_of_witt_lem (ξ : WittVector p (ι → AlgClosureLoc6 p)) (D : ℕ) (i : ι) :
    X.convexMeasureDef_320 (coeffWittDef_2 m h ξ) D i = convexMeasureDef_274 (coeffZmodWittDef X.CombinatoricsGraphNs350 D (wittWittMvpolyDef ξ i)) := by
  rw [coeffWittDef_2, witt_subspace_eq_lem_1988, coeffZmodWittDef, map_list_prod, List.map_ofFn, List.map_ofFn]
  refine congrArg (fun f => (List.ofFn f).prod) (funext fun j => ?_)
  simp only [Function.comp_apply]
  rw [X.witt_subspace_eq_of_zmod_lem (w := (p : ZMod (p ^ (m + 1))) ^ (j : ℕ)) (by rw [zmod_eq_lem_60 hh]; push_cast; rfl)]
  simp [wittWittMvpolyDef]

section IsMatrixLinearExistsPred78
variable [CharP (ι → AlgClosureLoc6 p) p] [PerfectRing (ι → AlgClosureLoc6 p) p]
include hh

private theorem witt_subspace_eq_of_witt_lem_26 (ξ : WittVector p (ι → AlgClosureLoc6 p)) (χ : wittSubspaceDef_422 (ι → AlgClosureLoc6 p)) :
    CoreArithmeticNs1194 p (fun D i => convexMeasureDef_274 (coeffZmodWittDef X.CombinatoricsGraphNs350 D (wittWittMvpolyDef ξ i)) • X.polynomialRingsDef_452 (matrix_linear_le_lem_2338 χ (convexMeasureDef_40 1)) D i)
      (X.polynomialRingsDef_452 (matrix_linear_le_lem_2338 (IsWittCoeffSumNePred (m + 1) h ξ + χ) (convexMeasureDef_40 1))) := by
  simpa only [X.witt_subspace_eq_of_witt_lem hh, witt_subspace_eq_of_witt_lem_40, convex_measure_eq_lem_1662] using X.convex_measure_eq_lem_2802 (coeffWittDef_2 m h ξ) (matrix_linear_le_lem_2338 χ (convexMeasureDef_40 1))

private theorem witt_subspace_eq_of_witt_lem_28 (ξ : WittVector p (ι → AlgClosureLoc6 p)) :
    CoreArithmeticNs1194 p (fun D i => convexMeasureDef_274 (coeffZmodWittDef X.CombinatoricsGraphNs350 D (wittWittMvpolyDef ξ i)) • (X.CombinatoricsGraphNs350 0).up)
      (X.polynomialRingsDef_452 (matrix_linear_le_lem_2338 (IsWittCoeffSumNePred (m + 1) h ξ) (convexMeasureDef_40 1))) := by
  simpa [convex_measure_eq_zero_lem_678, convex_measure_eq_lem_2916, X.witt_subspace_eq_lem_3582, matrix_linear_eq_lem_11110] using X.witt_subspace_eq_of_witt_lem_26 hh ξ 0

private theorem witt_subspace_eq_of_witt_lem_52 (hp : p ≠ 2) (ξ ε : WittVector p (ι → AlgClosureLoc6 p)) :
    CoreArithmeticNs1194 p (fun D i => convexMeasureDef_274 (coeffZmodWittDef X.CombinatoricsGraphNs350 D (wittWittMvpolyDef (ξ + ε) i)) • (X.CombinatoricsGraphNs350 0).up)
      fun D i => convexMeasureDef_274 (coeffZmodWittDef X.CombinatoricsGraphNs350 D (wittWittMvpolyDef ξ i)) • convexMeasureDef_274 (coeffZmodWittDef X.CombinatoricsGraphNs350 D (wittWittMvpolyDef ε i)) •
        (X.CombinatoricsGraphNs350 0).up := by
  exact (X.witt_subspace_eq_of_witt_lem_28 hh (ξ + ε)).trans <| (X.matrix_linear_prop_lem_920 (witt_subspace_mem_of_witt_lem_32 hp hh ξ ε)).trans <|
    (X.witt_subspace_eq_of_witt_lem_26 hh ξ _).symm.trans
      ((X.witt_subspace_eq_of_witt_lem_28 hh ε).smul fun D i => convexMeasureDef_274 (coeffZmodWittDef X.CombinatoricsGraphNs350 D (wittWittMvpolyDef ξ i))).symm
end IsMatrixLinearExistsPred78

variable (hp : p ≠ 2)
include hp
theorem witt_eq_lem_44 : CoreArithmeticNs1194 p (ι := WittVector p (AlgClosureLoc6 p) × WittVector p (AlgClosureLoc6 p))
    (fun D q => convexMeasureDef_274 ((coeffZmodWittDef X.CombinatoricsGraphNs350 D q.2)⁻¹ * (coeffZmodWittDef X.CombinatoricsGraphNs350 D q.1)⁻¹ * coeffZmodWittDef X.CombinatoricsGraphNs350 D (q.1 + q.2)) •
      (X.CombinatoricsGraphNs350 0).up)
    fun _ _ => (X.CombinatoricsGraphNs350 0).up := by
  obtain ⟨h, hh⟩ := convex_measure_exists_lem_126 hp (m + 1)
  haveI := witt_subspace_eq_lem_228 (p := p) (WittVector p (AlgClosureLoc6 p) × WittVector p (AlgClosureLoc6 p))
  let ξ : WittVector p (WittVector p (AlgClosureLoc6 p) × WittVector p (AlgClosureLoc6 p) → AlgClosureLoc6 p) :=
    WittVector.mk p fun n q => q.1.coeff n
  let ε : WittVector p (WittVector p (AlgClosureLoc6 p) × WittVector p (AlgClosureLoc6 p) → AlgClosureLoc6 p) :=
    WittVector.mk p fun n q => q.2.coeff n
  have e1 : ∀ q, wittWittMvpolyDef ξ q = q.1 := fun q => WittVector.ext fun n => rfl
  have e2 : ∀ q, wittWittMvpolyDef ε q = q.2 := fun q => WittVector.ext fun n => rfl
  have matrix_linear_eq_lem_9940 : ∀ q, wittWittMvpolyDef (ξ + ε) q = q.1 + q.2 := fun q =>
    (map_add (WittVector.map _) ξ ε).trans (by rw [← wittWittMvpolyDef, ← wittWittMvpolyDef, e1, e2])
  refine (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D q => ?_).trans ((((X.witt_subspace_eq_of_witt_lem_52 hh hp ξ ε).smul fun D q =>
    convexMeasureDef_274 ((coeffZmodWittDef X.CombinatoricsGraphNs350 D q.2)⁻¹ * (coeffZmodWittDef X.CombinatoricsGraphNs350 D q.1)⁻¹))).trans (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D q => ?_))
  · simp only [matrix_linear_eq_lem_9940, map_mul, mul_smul]
  · simp only [e1, e2, map_mul, map_inv, mul_smul, inv_smul_smul]

private theorem witt_subspace_prop_lem_668 (r : ℤ) :
    CoreArithmeticNs1194 p (ι := Unit) (fun D _ => convexMeasureDef_274 (coeffZmodWittDef X.CombinatoricsGraphNs350 D r) • (X.CombinatoricsGraphNs350 0).up)
      fun _ _ => (X.CombinatoricsGraphNs350 r).up := by
  obtain ⟨h, hh⟩ := convex_measure_exists_lem_126 hp (m + 1)
  haveI := witt_subspace_eq_lem_228 (p := p) Unit
  have e : ∀ i : Unit, wittWittMvpolyDef (r : WittVector p (Unit → AlgClosureLoc6 p)) i = r := fun _ => map_intCast _ _
  have matrix_linear_eq_lem_9940 : CoreArithmeticNs1194 p (X.polynomialRingsDef_452 (matrix_linear_le_lem_2338 (r • matrix_linear_le_of_matrix_lem_2 1) (convexMeasureDef_40 1))) fun _ (_ : Unit) => (X.CombinatoricsGraphNs350 r).up := by
    rw [convex_measure_eq_lem_4696]
    exact (X.convex_measure_eq_lem_6464 _).trans (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun _ _ => by rw [MatrixLinearNs850.CombinatoricsGraphNs350, Int.cast_smul_eq_zsmul])
  simpa only [e] using (X.witt_subspace_eq_of_witt_lem_28 hh _).trans ((X.matrix_linear_prop_lem_920 (witt_mem_lem_8 hp hh r)).trans matrix_linear_eq_lem_9940)

theorem witt_subspace_eq_lem_524 : CoreArithmeticNs1194 p (ι := ℤ) (fun D z => convexMeasureDef_274 (coeffZmodWittDef X.CombinatoricsGraphNs350 D z) • (X.CombinatoricsGraphNs350 0).up)
    fun _ z => (X.CombinatoricsGraphNs350 z).up := by
  haveI : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  refine CoreArithmeticNs1194.convex_measure_prop_lem_1706 (fun z : ℤ => (z : ZMod (p ^ (m + 1)))) fun j => ?_
  have hj : ((j.val : ℤ) : ZMod (p ^ (m + 1))) = j := by simp
  refine (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D z => ?_).trans (((X.witt_subspace_prop_lem_668 hp j.val).comp fun _ _ => ()).trans
    (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D z => ?_)) <;> have hz : ((z : ℤ) : ZMod (p ^ (m + 1))) = j := z.2
  · rw [witt_eq_of_coeff_lem_22 _ _ (witt_coeff_lt_of_zmod_lem (hz.trans hj.symm))]
  · exact congrArg (fun w => (X.CombinatoricsGraphNs350 w).up) (hj.trans hz.symm)
end MatrixLinearNs850

end PlacedTensorLiouville.MatrixLinearNs1650
