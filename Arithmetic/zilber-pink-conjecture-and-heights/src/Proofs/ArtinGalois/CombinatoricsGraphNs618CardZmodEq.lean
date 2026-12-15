module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureNs1206
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois706
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ArtinGaloisExists
public import Proofs.ArtinGalois.CombinatoricsGraphNs618GaloisArtinGaloisEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1880
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

theorem card_zmod_eq_of_prime_lem_4 {P : Nat.Primes} (hP : P ∈ w.IsMultiplicativeSpectrumPoint) (n : ℕ) {q : ℕ} [NeZero q]
    (h_eq_hyp_1520 : (P : ℕ) ^ n ≤ q) {X : towerBound → convexMeasureDef_696 w.D q} (hX : MatrixLinearNs1134 X) {Δ : Type} [Fintype Δ] {Z : towerBound → Δ}
    (IsConvexMeasureExistsPred82 : Loc Z) (hXZ : Indep X Z) :
    ∃ E : Unit × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n),
      w.IsPrimeZmodPropPred2 P n ((Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / q) E (fun _ => w.artinGaloisDef_1058 1 X) ∧
        Indep (fun t i => E i t) Z := by
  classical
  haveI hm0 : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero n P.prop.ne_zero⟩
  set m := (P : ℕ) ^ n with hm
  let e1 : convexMeasureDef_696 w.D q ≃ (Unit → convexMeasureDef_696 w.D q) :=
    { toFun := fun x _ => x
      invFun := fun f => f ()
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun u => by cases u; rfl }
  have hX1 : MatrixLinearNs1134 fun o (_ : Unit) => X o := PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hX e1
  have h_step_hyp_39708 : Indep (fun o (_ : Unit) => X o) Z :=
    Indep.mono hXZ (fun _ _ h => funext fun _ => h) (PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 Z)
  obtain ⟨F, polyPrimeDef_2, h_eq_hyp_1298, h_step_hyp_26658, hpr⟩ := core_arithmetic_exists_lem_980 (σ := Unit) (m := m) (fun _ => w.matrix_linear_eq_of_mvpoly_poly_lem 1)
    (q := fun _ => q) (X := fun _ => X) hX1 IsConvexMeasureExistsPred82 h_step_hyp_39708 (fun _ => h_eq_hyp_1520)
  let e2 : (Unit → convexMeasureDef_696 w.D m × (w.D → Fin (q / m))) ≃
      (Unit → convexMeasureDef_696 w.D m) × (Unit → (w.D → Fin (q / m))) :=
    { toFun := fun g => (fun u => (g u).1, fun u => (g u).2)
      invFun := fun p u => (p.1 u, p.2 u)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have val_fld_2760 := PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_eq_hyp_1298 e2
  have hF : MatrixLinearNs1134 fun o (u : Unit) => F u o :=
    PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E' := fun o (u : Unit) => polyPrimeDef_2 u o) val_fld_2760
  let mvpoly_poly_fld_6 : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod m := fun τ' =>
    (w.prime_zmod_mem_fld P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hb : Function.Bijective (euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) mvpoly_poly_fld_6) := w.bij_eq_of_prime_lem hP n
  refine ⟨fun i o => euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) mvpoly_poly_fld_6 (F i.1 o) i.2, ⟨?_, fun α τ' => ?_⟩, ?_⟩
  · convert artin_galois_eq_of_bij_zmod_lem (w.matrix_linear_eq_of_mvpoly_poly_lem 1) mvpoly_poly_fld_6 hb hF
  · have hrd : ∀ a, w.matrix_linear_exists_lem_470 P n a = w.prime_zmod_mem_fld P hP n a := fun a => by rw [CombinatoricsGraphNs232.matrix_linear_exists_lem_470, dif_pos hP]; rfl
    have hg : ∀ a : 𝓞 L, w.matrix_linear_exists_lem_470 P n (τ' • a) = mvpoly_poly_fld_6 τ' a := fun a => by rw [hrd]; rfl
    have key : ∀ o, core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X o) =
        core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (F α o) + (m : ℤ) • ∑ j, ((polyPrimeDef_2 α o j : ℕ) : ℤ) • w.matrix_linear_eq_of_mvpoly_poly_lem 1 j →
        euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) mvpoly_poly_fld_6 (F α o) τ' = w.matrix_linear_exists_lem_470 P n (τ' • w.artinGaloisDef_1058 1 X o) := by
      intro o ho
      rw [hg, CombinatoricsGraphNs232.artinGaloisDef_1058, ho, map_add, map_zsmul, sum_zmod_eq_lem_6]
      simp only [euclidMatrixSumDef, ZMod.natCast_zmod_val, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
        add_zero]
    calc card_abs_prod_le_lem (fun o => euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) mvpoly_poly_fld_6 (F α o) τ' ≠ w.matrix_linear_exists_lem_470 P n (τ' • w.artinGaloisDef_1058 1 X o))
        ≤ card_abs_prod_le_lem (fun o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X o) ≠
            core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (F α o) + (m : ℤ) • ∑ j, ((polyPrimeDef_2 α o j : ℕ) : ℤ) • w.matrix_linear_eq_of_mvpoly_poly_lem 1 j) :=
          measureReal_mono (fun o ho h => ho (key o h))
      _ ≤ (Fintype.card w.D : ℝ) * (m : ℝ) / q := hpr α
  · refine Indep.mono h_step_hyp_26658 (fun ω ω' h => ?_) (PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 Z)
    have hF' : (fun α => F α ω) = fun α => F α ω' := congrArg (fun p => p.2.1) h
    funext i
    simp only [congrFun hF' i.1]

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1880
