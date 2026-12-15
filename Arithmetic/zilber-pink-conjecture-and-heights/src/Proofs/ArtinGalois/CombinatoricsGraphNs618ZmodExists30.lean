module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618SplitZmodZmodLt
public import Proofs.ArtinGalois.CombinatoricsGraphNs618FamilyConvexMeasureNs2052
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureShapes

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem zmod_exists_lem_30 (w : CombinatoricsGraphNs232 L) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {X : (α : σ) → towerBound → convexMeasureDef_696 w.D (q α)} (hX : MatrixLinearNs1134 fun o α => X α o) {Δ : Type} {Z : towerBound → Δ} (IsConvexMeasureExistsPred82 : Loc Z)
    (hXZ : Indep (fun o α => X α o) Z) {P : Nat.Primes} (hP : P ∈ w.IsMultiplicativeSpectrumPoint) {n : ℕ} [NeZero ((P : ℕ) ^ n)]
    (hm : ∀ α, (P : ℕ) ^ n ≤ q α) :
    ∃ (Θ : σ → Type) (_ : ∀ α, Fintype (Θ α)) (_ : ∀ α, DecidableEq (Θ α)) (_ : ∀ α, Nonempty (Θ α))
      (E : σ → towerBound → ZMod ((P : ℕ) ^ n)) (Q : (α : σ) → towerBound → Θ α)
      (dec : (α : σ) → ZMod ((P : ℕ) ^ n) × Θ α → convexMeasureDef_696 w.D (q α)),
      (∀ α, Function.Injective (dec α)) ∧
        (∀ α e θ, w.matrix_linear_exists_lem_470 P n (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (dec α (e, θ))) = e) ∧
        MatrixLinearNs1134 (fun o α => (E α o, Q α o)) ∧
        Indep (fun o => ((fun α => X α o), (fun α => E α o), (fun α => Q α o))) Z ∧
        ∀ α, card_abs_prod_le_lem (fun o => X α o ≠ dec α (E α o, Q α o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q α := by
  classical
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨j, hj⟩ := ArtinGaloisSplitNs.artin_galois_exists_of_prime_zmod_lem (w.matrix_linear_eq_of_mvpoly_poly_lem β) (P : ℕ) n (w.prime_zmod_mem_fld P hP n)
  obtain ⟨E, Q, hU, hI, hpr⟩ := ArtinGaloisSplitNs.supp_abs_exists_lem (σ := σ)
    (fun c => w.prime_zmod_mem_fld P hP n (w.matrix_linear_eq_of_mvpoly_poly_lem β c)) j hj.unit hX IsConvexMeasureExistsPred82 hXZ hm
  refine ⟨fun α => Fin (q α / (P : ℕ) ^ n) × ({c // c ≠ j} → ZMod (q α)),
    fun α => (inferInstance : Fintype (Fin (q α / (P : ℕ) ^ n) × ({c // c ≠ j} → ZMod (q α)))),
    fun α => (inferInstance : DecidableEq (Fin (q α / (P : ℕ) ^ n) × ({c // c ≠ j} → ZMod (q α)))),
    fun α => ⟨(⟨0, Nat.div_pos (hm α) (NeZero.pos _)⟩, 0)⟩, E, Q,
    fun α => ArtinGaloisSplitNs.zmodZmodDef_84 (q := q α) (fun c => w.prime_zmod_mem_fld P hP n (w.matrix_linear_eq_of_mvpoly_poly_lem β c)) j hj.unit,
    fun α => ArtinGaloisSplitNs.inj_eq_lem_230 _ j hj.unit hj.unit_spec.symm, fun α e θ => ?_, hU, hI, ?_⟩
  · rw [ArtinGaloisSplitNs.sum_zmod_eq_of_galois_prime_lem w hP n]
    exact ArtinGaloisSplitNs.sum_zmod_eq_lem_8 _ j hj.unit hj.unit_spec.symm (e, θ)
  · intro α
    exact_mod_cast hpr α

theorem artin_galois_prop_lem_3100 (w : CombinatoricsGraphNs232 L) {β : L ≃ₐ[ℚ] L} {ω : ConvexMeasureNs10} {S : ℝ} (hS : 1 ≤ S) (hω : w.ArtinGaloisNs846 ω) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (hst : ConvexMeasureShapesNs ω S n a) {q : σ → ℕ} [∀ α, NeZero (q α)]
    (hq : w.ArtinGaloisNs1154 ω S n q) {X : (α : σ) → towerBound → convexMeasureDef_696 w.D (q α)} (hX : MatrixLinearNs1134 fun o α => X α o) :
    w.ArtinGaloisNs2378 ω S n a fun α => w.artinGaloisDef_1058 β (X α) := by
  obtain ⟨hA, hcard, diff_on_diff_exists_lem_8⟩ := hst
  obtain ⟨IsMonoMemPred, hIX⟩ := hX.1
  refine ⟨fun α => hX.1.convex_measure_eq_lem_7476 (fun o o' h => by
    have h' : X α o = X α o' := congrFun h α
    simp only [CombinatoricsGraphNs232.artinGaloisDef_1058, h']), hcard,
    fun P hP => ⟨(hA P hP).1, (hA P hP).2, diff_on_diff_exists_lem_8 P hP, ?_⟩⟩
  have : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := Nat.cast_pos.2 P.2.pos
  have h_le_hyp_4048 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS
  have matrix_linear_iff_lem_194 : ∀ α, (P : ℕ) ^ n ≤ q α := by
    intro α
    have h := (hq α).2 P hP
    have h_mem_hyp_3346 := pow_pos hP0 n
    have : ((P : ℕ) : ℝ) ^ n ≤ q α := by nlinarith
    exact_mod_cast this
  obtain ⟨Θ, h_step_hyp_48996, tensorLiouvilleDef_188, iN, E, Q, dec, -, h_step_hyp_26672, h_le_hyp_1350, -, hpr⟩ := zmod_exists_lem_30 w (β := β) hX
    (Z := fun _ : towerBound => ()) ⟨∅, fun _ _ _ => rfl⟩
    (convex_measure_prop_of_disjoint_lem_2 hIX (I' := ∅) (fun _ _ _ => rfl) (Finset.disjoint_empty_right _))
    (hω (Finset.mem_coe.2 hP)) matrix_linear_iff_lem_194
  let e : ((α : σ) → ZMod ((P : ℕ) ^ n) × Θ α) ≃ ((α : σ) → ZMod ((P : ℕ) ^ n)) × ((α : σ) → Θ α) :=
    { toFun := fun r => (fun α => (r α).1, fun α => (r α).2)
      invFun := fun r α => (r.1 α, r.2 α)
      left_inv := fun r => rfl
      right_inv := fun r => rfl }
  have hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o α => E α o) (fun o α => Q α o)) := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_le_hyp_1350 e
  refine ⟨E, CombinatoricsGraphNs104.convex_measure_eq_lem_6298 hE, fun α => ?_⟩
  have hsub : {o | E α o ≠ w.matrix_linear_exists_lem_470 P n (w.artinGaloisDef_1058 β (X α) o)} ⊆ {o | X α o ≠ dec α (E α o, Q α o)} := by
    intro o ho heq
    apply ho
    show E α o = w.matrix_linear_exists_lem_470 P n (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X α o))
    rw [heq, h_step_hyp_26672]
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q α := Nat.cast_pos.2 (NeZero.pos (q α))
  have h_eq_hyp_5914 := (hq α).2 P hP
  calc card_abs_prod_le_lem (fun o => E α o ≠ w.matrix_linear_exists_lem_470 P n (w.artinGaloisDef_1058 β (X α) o))
      ≤ card_abs_prod_le_lem (fun o => X α o ≠ dec α (E α o, Q α o)) := measureReal_mono hsub
    _ ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q α := hpr α
    _ ≤ tau_2 S := by
      rw [div_le_iff₀ polynomial_rings_eq_lem_1442, tau_2, inv_pow]
      push_cast
      have hS0 : (0 : ℝ) < S ^ 20 := by linarith
      have h_mem_hyp_3346 := pow_pos hP0 n
      calc ((P : ℕ) : ℝ) ^ n = (S ^ 20)⁻¹ * (((P : ℕ) : ℝ) ^ n * S ^ 20) := by field_simp
        _ ≤ (S ^ 20)⁻¹ * q α := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 hS0.le)
          nlinarith

end AnalyticZeroFree.Field.Quantitative
