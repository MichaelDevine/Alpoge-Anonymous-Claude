module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureNs1206
public import Proofs.CoreArithmetic.FieldEuclidMatrixSum
public import Proofs.ArtinGalois.CombinatoricsGraphNs618GaloisArtinGaloisEq
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart25

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def artinGaloisDef_706 {ν : Type} (β : L ≃ₐ[ℚ] L) (a : ν → ℕ → ℝ → ℝ≥0) : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
  fun i => if i.2 = β then a i.1 else 0

open Classical in
def artinGaloisDef_316 {g : CoreArithmeticNs2422} (σ : L ≃ₐ[ℚ] L) (A B : WittSubspaceNs8 g) : (L ≃ₐ[ℚ] L) → WittSubspaceNs8 g := fun τ' =>
  { φ := fun _ => 1
    f := fun i => (if τ' = 1 then A.f i else 0) + (if τ' = σ then B.f i else 0)
    prop_fld_1072 := fun _ => le_rfl
    φ_one := fun _ _ => rfl }

namespace ArtinGaloisNs1030

theorem sum_exists_lem_184 {ι : Type} [Fintype ι] (A : ι → towerBound → Prop) :
    card_abs_prod_le_lem (fun o => ∃ i, A i o) ≤ ∑ i, card_abs_prod_le_lem (A i) := by
  have e : {o | ∃ i, A i o} = ⋃ i ∈ (Finset.univ : Finset ι), {o | A i o} := by ext; simp
  unfold card_abs_prod_le_lem
  rw [e]
  exact measureReal_biUnion_finset_le _ _

end ArtinGaloisNs1030

namespace CombinatoricsGraphNs232
variable (w : CombinatoricsGraphNs232 L)

abbrev PolynomialRingsNs1196 (sc : CoreArithmeticNs3364) (q : ℕ) [NeZero q] (a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) : Type :=
  ∀ τ' : L ≃ₐ[ℚ] L, w.ConvexMeasureNs1206 sc τ' q (a τ')

def mvpoly_poly_matrix_eq_lem_62 {sc : CoreArithmeticNs3364} {q : ℕ} [NeZero q] {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : w.PolynomialRingsNs1196 sc q a)
    (X : towerBound → convexMeasureDef_696 w.D q) : w.W.M.F :=
  core_arithmetic_prop_lem_1546 Finset.univ fun τ' => (J τ').Y X

def artinGaloisDef_958 {σ : Type} [Fintype σ] {sc : CoreArithmeticNs3364} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {a : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.PolynomialRingsNs1196 sc (q α) (a α)) (X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α)) :
    w.W.M.F :=
  core_arithmetic_prop_lem_1546 Finset.univ fun α => w.mvpoly_poly_matrix_eq_lem_62 (J α) (X α)

theorem artin_galois_eq_lem_4820 (τ : L ≃ₐ[ℚ] L) {q : ℕ} (X : towerBound → convexMeasureDef_696 w.D q) (o : towerBound) :
    w.artinGaloisDef_1058 τ X o = τ • w.artinGaloisDef_1058 1 X o := by
  simp only [artinGaloisDef_1058]
  rw [artin_galois_eq_lem_8104 w.toExt τ, artin_galois_eq_lem_8104 w.toExt 1, one_smul]

theorem bij_eq_of_prime_lem {P : Nat.Primes} (hP : P ∈ w.IsMultiplicativeSpectrumPoint) (n : ℕ) :
    Function.Bijective (euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1)
      (fun τ' : L ≃ₐ[ℚ] L => (w.prime_zmod_mem_fld P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ'))) :=
  bij_prop_of_prime_zmod_lem (w.prop_fld_1344 P hP) (w.prime_zmod_mem_fld P hP n) (w.matrix_linear_eq_of_mvpoly_poly_lem 1)

theorem card_zmod_eq_of_prime_lem_6 {ν : Type} [Fintype ν] [DecidableEq ν] {P : Nat.Primes} (hP : P ∈ w.IsMultiplicativeSpectrumPoint) (n : ℕ)
    {q : ν → ℕ} [∀ α, NeZero (q α)] (Q : ℕ) (hPQ : (P : ℕ) ^ n ≤ Q) (hQ : ∀ α, Q ≤ q α)
    (X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α)) (hX : MatrixLinearNs1134 fun o α => X α o) :
    ∃ E : ν × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n),
      w.IsPrimeZmodPropPred2 P n ((Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / Q) E (fun α => w.artinGaloisDef_1058 1 (X α)) := by
  classical
  haveI hm0 : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero n P.prop.ne_zero⟩
  set m := (P : ℕ) ^ n
  let core_arithmetic_eq_lem_20068 : ν × w.D → ℕ := fun k => q k.1
  haveI : ∀ k, NeZero (core_arithmetic_eq_lem_20068 k) := fun k => inferInstanceAs (NeZero (q k.1))
  let h_cont_hyp_182 : (k : ν × w.D) → towerBound → ZMod (core_arithmetic_eq_lem_20068 k) := fun k o => X k.1 o k.2
  let e : ((α : ν) → convexMeasureDef_696 w.D (q α)) ≃ ((k : ν × w.D) → ZMod (core_arithmetic_eq_lem_20068 k)) :=
    { toFun := fun x k => x k.1 k.2
      invFun := fun y α j => y (α, j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h_card_eq_hyp_30 : MatrixLinearNs1134 fun o k => h_cont_hyp_182 k o := PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hX e
  obtain ⟨sumDef_212, h_step_hyp_57612, h_eq_hyp_6414⟩ := AnalyticZeroFree.zmod_ne_of_prime_lem_2 (σ := ν × w.D) (q := core_arithmetic_eq_lem_20068) (X := h_cont_hyp_182) h_card_eq_hyp_30 (m := m)
    (fun k => hPQ.trans (hQ k.1))
  let e' : ((k : ν × w.D) → ZMod m) ≃ (ν → convexMeasureDef_696 w.D m) :=
    { toFun := fun y α j => y (α, j)
      invFun := fun x k => x k.1 k.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let Y : towerBound → ν → convexMeasureDef_696 w.D m := fun o => e' fun k => sumDef_212 k o
  have hY : MatrixLinearNs1134 Y := PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_step_hyp_57612 e'
  let mvpoly_poly_fld_6 : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod m := fun τ' =>
    (w.prime_zmod_mem_fld P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hb : Function.Bijective (euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) mvpoly_poly_fld_6) := w.bij_eq_of_prime_lem hP n
  refine ⟨fun i o => euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) mvpoly_poly_fld_6 (Y o i.1) i.2, ?_, fun α τ' => ?_⟩
  · convert artin_galois_eq_of_bij_zmod_lem (w.matrix_linear_eq_of_mvpoly_poly_lem 1) mvpoly_poly_fld_6 hb hY
  · have hrd : ∀ a, w.matrix_linear_exists_lem_470 P n a = w.prime_zmod_mem_fld P hP n a := fun a => by rw [CombinatoricsGraphNs232.matrix_linear_exists_lem_470, dif_pos hP]; rfl
    have hsub : ∀ o, euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) mvpoly_poly_fld_6 (Y o α) τ' ≠ w.matrix_linear_exists_lem_470 P n (τ' • w.artinGaloisDef_1058 1 (X α) o) →
        ∃ j : w.D, sumDef_212 (α, j) o ≠ matrixLinearDef_666 m (PlacedTensorLiouville.MatrixLinearNs370.core_arithmetic_iff_lem_206 (h_cont_hyp_182 (α, j))) o := by
      intro o ho
      by_contra hc
      push_neg at hc
      apply ho
      have h_step_hyp_23804 : Y o α = fun j => ((((X α o j).val : ℕ) : ℤ) : ZMod m) := by
        funext j
        exact hc j
      rw [h_step_hyp_23804, hrd]
      simp only [euclidMatrixSumDef, mvpoly_poly_fld_6, artinGaloisDef_1058, AnalyticZeroFree.Field.core_arithmetic_iff_lem_206, RingHom.comp_apply, MulSemiringAction.toRingHom_apply,
        Finset.smul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_comm τ' (((X α o j).val : ℤ)), map_zsmul, zsmul_eq_mul]
    calc card_abs_prod_le_lem (fun o => euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) mvpoly_poly_fld_6 (Y o α) τ' ≠ w.matrix_linear_exists_lem_470 P n (τ' • w.artinGaloisDef_1058 1 (X α) o))
        ≤ card_abs_prod_le_lem (fun o => ∃ j : w.D, sumDef_212 (α, j) o ≠ matrixLinearDef_666 m (PlacedTensorLiouville.MatrixLinearNs370.core_arithmetic_iff_lem_206 (h_cont_hyp_182 (α, j))) o) :=
          measureReal_mono (fun o ho => hsub o ho)
      _ ≤ ∑ j : w.D, card_abs_prod_le_lem (fun o => sumDef_212 (α, j) o ≠ matrixLinearDef_666 m (PlacedTensorLiouville.MatrixLinearNs370.core_arithmetic_iff_lem_206 (h_cont_hyp_182 (α, j))) o) :=
          ArtinGaloisNs1030.sum_exists_lem_184 _
      _ ≤ ∑ _j : w.D, ((m : ℕ) : ℝ) / Q := by
          refine Finset.sum_le_sum fun j _ => (h_eq_hyp_6414 (α, j)).trans ?_
          have h_ne_zero_hyp_604 : (0 : ℝ) < Q := by
            have : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
            exact_mod_cast this.trans_le hPQ
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) h_ne_zero_hyp_604 (by exact_mod_cast hQ α)
      _ = (Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / Q := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

end CombinatoricsGraphNs232

end AnalyticZeroFree.Field.Quantitative
