import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticStruct360
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E Arithmetic2.E.CoreArithmeticNs42 Arithmetic2.E.PolynomialRingsNs34
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

theorem zmod_prop_of_prime_lem_4 {q P : Nat.Primes} (h : P ≠ q) (k : ℕ) :
    IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ k))) := by
  have coeff_ne_zero_of_val_lem : (q : ℕ) ≠ (P : ℕ) := fun e => h (Subtype.ext e.symm)
  have hc : Nat.Coprime (q : ℕ) ((P : ℕ) ^ k) :=
    Nat.Coprime.pow_right k ((Nat.coprime_primes q.2 P.2).2 coeff_ne_zero_of_val_lem)
  rw [← ZMod.coe_unitOfCoprime _ hc]
  exact Units.isUnit _

theorem convex_measure_eq_lem_4116 : IsCoreArithmeticEqPred1062 := by
  intro core_arithmetic_prop_lem_3032 h_eq_hyp_7860 h_step_hyp_16870 matrix_linear_le_lem_2438 A d n ι _ _ K dep τ hN hS R q m g hoff
  obtain ⟨h_step_hyp_6384, -, -, -, h_step_hyp_31330, -, -, -, -, -, -, -, -, -, -, -, -, h_step_hyp_22340, h_step_hyp_41474, -, -, -, -,
    h_step_hyp_34088, -, h_step_hyp_52280, -⟩ := core_arithmetic_prop_lem_3032.var
  obtain ⟨-, -, -, -, -, -, h_step_hyp_54122, -⟩ := core_arithmetic_prop_lem_3032.MatrixLinearNs2798
  have matrix_linear_iff_lem_120 := h_eq_hyp_7860 K dep τ hN hS
  have sl := h_step_hyp_16870 K dep τ hN hS
  have hπ : 0 < K.π := hN.normDef_24.1
  have h_step_hyp_41566 : ConvexMeasureNs2086 (R.Z ∘ Sum.inr) (matrix_linear_le_lem_4 K dep ∘ Sum.inr) 0 :=
    h_step_hyp_6384 R.Z (matrix_linear_le_lem_4 K dep) 0 R.val_fld_160 Function.Embedding.inr
  obtain ⟨B, hB, core_arithmetic_eq_lem_7230⟩ := (matrix_linear_le_lem_2438 K hN (R.Z ∘ Sum.inr) (R.Z ∘ Sum.inr) (matrix_linear_le_lem_4 K dep ∘ Sum.inr) 1 h_step_hyp_41566
    (fun α => (matrix_linear_iff_lem_120.size (.inr α)).2) matrix_linear_iff_lem_120.card.2.2).1
  have h_step_hyp_7754 : MatrixLinearNs2764 (fun β ω => matrix_linear_exists_lem_20 (absSumDef_8 K dep τ (((q : ℕ) : ℤ) ^ m)) R.Z (ArtinGaloisStruct12 K dep τ β) ω) (convexMeasureDef_90 g R.F)
      (K.π / 4) :=
    h_step_hyp_34088 _ _ _ (h_step_hyp_31330 _ _ _ hoff fun β v => v (ArtinGaloisStruct12 K dep τ β))
  refine ⟨insert q B, ?_, fun P hP h_le_hyp_15198 => ?_⟩
  · have h1 : ((insert q B).card : ℝ) ≤ B.card + 1 := by exact_mod_cast Finset.card_insert_le q B
    linarith
  have h_eq_hyp_1520 : P ≠ q := fun e => h_le_hyp_15198 (e ▸ Finset.mem_insert_self q B)
  have h_step_hyp_32850 : P ∉ B := fun h => h_le_hyp_15198 (Finset.mem_insert_of_mem h)
  obtain ⟨E₀, h_step_hyp_40588⟩ := core_arithmetic_eq_lem_7230 P hP h_step_hyp_32850
  obtain ⟨E, hE, hind⟩ := h_step_hyp_54122 _ (R.Z ∘ Sum.inr) R.I R.I' E₀ K.π (fun α => R.prop_fld_2392 α) R.lin_indep_submodule_disjoint_exists_lem h_step_hyp_40588
  have hq : IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ n))) := zmod_prop_of_prime_lem_4 h_eq_hyp_1520 n
  let U : (ZMod ((P : ℕ) ^ n))ˣ := hq.unit ^ m
  let fs : WittSubspaceNs122 dep → (CoreArithmeticStruct12 K dep → ℤ) → ℤ := fun β => (sl.prop_fld_1210 (((q : ℕ) : ℤ) ^ m) β).choose
  let Y : MatrixLinearNs370.CombinatoricsGraphNs104.ConvexMeasureStruct130 R.I → CoreArithmeticStruct12 K dep → ℤ := fun c x => R.Z (.inl x) (extend_2 R.I c)
  let w : MatrixLinearNs1586 dep → (ZMod ((P : ℕ) ^ n))ˣ := fun α => if α.2 then 1 else U ^ core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 α.1)
  let s : MatrixLinearNs370.CombinatoricsGraphNs104.ConvexMeasureStruct130 R.I → MatrixLinearNs1586 dep → ZMod ((P : ℕ) ^ n) := fun c α =>
    if α.2 then 0 else ((fs α.1 (Y c) : ℤ) : ZMod ((P : ℕ) ^ n))
  let e : MatrixLinearNs370.CombinatoricsGraphNs104.ConvexMeasureStruct130 R.I → (MatrixLinearNs1586 dep → ZMod ((P : ℕ) ^ n)) ≃ (MatrixLinearNs1586 dep → ZMod ((P : ℕ) ^ n)) :=
    fun c => Equiv.piCongrRight fun α => (Units.mulLeft (w α)).trans (Equiv.addLeft (s c α))
  have he : ∀ c x α, e c x α = s c α + (w α : ZMod ((P : ℕ) ^ n)) * x α := fun _ _ _ => rfl
  obtain ⟨hU, hI⟩ := MatrixLinearNs370.Indep.wittSubspaceDef_454 hE.1 hind e
  let E₁ : MatrixLinearNs1586 dep → towerBound → ZMod ((P : ℕ) ^ n) := fun α ω => e (MatrixLinearNs370.IsPrimeLePred116 R.I ω) (fun α => E α ω) α
  have key : ∀ ω, (∀ α, E α ω = ((R.Z (Sum.inr α) ω : ℤ) : ZMod ((P : ℕ) ^ n))) → ∀ β,
      E₁ β ω = ((matrix_linear_exists_lem_20 (absSumDef_8 K dep τ (((q : ℕ) : ℤ) ^ m)) R.Z (ArtinGaloisStruct12 K dep τ β) ω : ℤ) : ZMod ((P : ℕ) ^ n)) := by
    intro ω h β
    obtain ⟨β, b⟩ := β
    cases b
    · have hl := (sl.prop_fld_1210 (((q : ℕ) : ℤ) ^ m) β).choose_spec (fun α => R.Z α ω)
      have hY : Y (MatrixLinearNs370.IsPrimeLePred116 R.I ω) = (fun α => R.Z α ω) ∘ Sum.inl :=
        funext fun x => MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_7540 (R.prop_fld_648 x) ω
      have hw : ((w (β, false) : (ZMod ((P : ℕ) ^ n))ˣ) : ZMod ((P : ℕ) ^ n)) =
          (((((q : ℕ) : ℤ) ^ m) ^ core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) : ℤ) : ZMod ((P : ℕ) ^ n)) := by
        simp only [w, U, Bool.false_eq_true, if_false, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
        push_cast
        ring
      have hs : s (MatrixLinearNs370.IsPrimeLePred116 R.I ω) (β, false) =
          ((fs β ((fun α => R.Z α ω) ∘ Sum.inl) : ℤ) : ZMod ((P : ℕ) ^ n)) := by
        simp only [s, Bool.false_eq_true, if_false, hY]
      calc E₁ (β, false) ω = s (MatrixLinearNs370.IsPrimeLePred116 R.I ω) (β, false) +
            (w (β, false) : ZMod ((P : ℕ) ^ n)) * E (β, false) ω := he _ _ _
        _ = ((fs β ((fun α => R.Z α ω) ∘ Sum.inl) : ℤ) : ZMod ((P : ℕ) ^ n)) +
            (((((q : ℕ) : ℤ) ^ m) ^ core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) : ℤ) : ZMod ((P : ℕ) ^ n)) *
              ((R.Z (Sum.inr (β, false)) ω : ℤ) : ZMod ((P : ℕ) ^ n)) := by
          rw [hs, hw, h (β, false)]
        _ = ((matrix_linear_exists_lem_20 (absSumDef_8 K dep τ (((q : ℕ) : ℤ) ^ m)) R.Z (ArtinGaloisStruct12 K dep τ (β, false)) ω : ℤ) :
              ZMod ((P : ℕ) ^ n)) := by
          show _ = ((absSumDef_8 K dep τ (((q : ℕ) : ℤ) ^ m) (fun α => R.Z α ω) (ArtinGaloisStruct12 K dep τ (β, false)) : ℤ) :
            ZMod ((P : ℕ) ^ n))
          rw [hl]
          push_cast
          rfl
    · calc E₁ (β, true) ω = s (MatrixLinearNs370.IsPrimeLePred116 R.I ω) (β, true) +
            (w (β, true) : ZMod ((P : ℕ) ^ n)) * E (β, true) ω := he _ _ _
        _ = ((R.Z (Sum.inr (β, true)) ω : ℤ) : ZMod ((P : ℕ) ^ n)) := by
          simp only [s, w, if_true, Units.val_one, one_mul, zero_add, h (β, true)]
        _ = _ := rfl
  have h_step_hyp_23638 : IsZmodZmodExistsPred4 ((P : ℕ) ^ n) (fun β ω => matrix_linear_exists_lem_20 (absSumDef_8 K dep τ (((q : ℕ) : ℤ) ^ m)) R.Z (ArtinGaloisStruct12 K dep τ β) ω)
      E₁ K.π := by
    refine ⟨hU, le_trans ?_ hE.2⟩
    refine MeasureTheory.measureReal_mono (fun ω hω => ?_)
    simp only [Set.mem_setOf_eq] at hω ⊢
    by_contra hc
    push_neg at hc
    obtain ⟨α, hα⟩ := hω
    exact hα (key ω hc α)
  have h_step_hyp_29610 : IsZmodZmodExistsPred4 ((P : ℕ) ^ n) (convexMeasureDef_90 g R.F) E₁ (K.π + K.π / 4) := h_step_hyp_22340 _ _ _ E₁ K.π (K.π / 4) h_step_hyp_23638 h_step_hyp_7754
  have hloc : ∀ β, Loc (convexMeasureDef_90 g R.F β) := fun β => (R.val_fld_160.1 (ArtinGaloisStruct12 K dep τ β)).convex_measure_eq_lem_1760 g
  have h_eq_hyp_5152 := h_step_hyp_41474 _ (convexMeasureDef_90 g R.F) E₁ _ h_step_hyp_29610 hloc g⁻¹
  have h_step_hyp_16948 : convexMeasureDef_90 g⁻¹ (convexMeasureDef_90 g R.F) = R.F := by
    funext β
    show convex_measure_eq_lem_1760 (g⁻¹ * g) (R.F β) = R.F β
    rw [inv_mul_cancel]
    rfl
  rw [h_step_hyp_16948] at h_eq_hyp_5152
  refine ⟨fun α => convex_measure_eq_lem_1760 g⁻¹ (E₁ α), h_step_hyp_52280 _ _ _ _ _ h_eq_hyp_5152 (by linarith), ?_⟩
  have hfix : (fun ω α => convex_measure_eq_lem_1760 g⁻¹⁻¹ (convex_measure_eq_lem_1760 g⁻¹ (E₁ α)) ω) = fun ω α => E₁ α ω := by
    funext ω α
    show convex_measure_eq_lem_1760 (g⁻¹⁻¹ * g⁻¹) (E₁ α) ω = E₁ α ω
    rw [inv_mul_cancel]
    rfl
  rw [hfix]
  exact hI

end Arithmetic2.E.CoreArithmeticNs3364
