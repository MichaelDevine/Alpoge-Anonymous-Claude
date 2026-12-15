import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart22
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLe
import Proofs.CoreArithmetic.ECoreArithmeticEqPart13
import Proofs.CoreArithmetic.ConvexMeasureNs1482CoreArithmeticEq

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20)
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

namespace ConvexMeasureNs1380

theorem zmod_prop_of_prime_lem_4 {q P : Nat.Primes} (h : P ≠ q) (k : ℕ) :
    IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ k))) := by
  have coeff_ne_zero_of_val_lem : (q : ℕ) ≠ (P : ℕ) := fun e => h (Subtype.ext e.symm)
  have hc : Nat.Coprime (q : ℕ) ((P : ℕ) ^ k) :=
    Nat.Coprime.pow_right k ((Nat.coprime_primes q.2 P.2).2 coeff_ne_zero_of_val_lem)
  rw [← ZMod.coe_unitOfCoprime _ hc]
  exact Units.isUnit _

end ConvexMeasureNs1380

theorem convex_measure_eq_lem_4116 : IsCoreArithmeticEqPred1062 := by
  intro h_step_hyp_55342 h_eq_hyp_7860 h_step_hyp_16870 h_step_hyp_29370 A n ι _ _ K dep τ hN hS R q m g hoff
  obtain ⟨h_step_hyp_6384, -, -, -, h_step_hyp_31330, -, -, -, -, -, -, -, -, -, -, -, -, h_step_hyp_22340, h_step_hyp_41474,
    -, -, -, -, h_step_hyp_34088, -, h_step_hyp_52280, -⟩ := core_arithmetic_eq_lem_19060
  have h_step_hyp_54122 : CoreArithmeticNs48.DisjointZmodStruct4 := CoreArithmeticNs48.CombinatoricsGraphNs812.ConvexMeasureNs1482.core_arithmetic_eq_lem_3708 core_arithmetic_eq_lem_19060
  have matrix_linear_iff_lem_120 := h_eq_hyp_7860 K dep τ hN hS
  have sl := h_step_hyp_16870 K dep τ hN hS
  have hπ : 0 < K.π := hN.normDef_24.1
  let e₀ : MatrixLinearNs1586 dep × K.C ↪ MatrixLinearNs1568 K dep × K.C :=
    Function.Embedding.inr.prodMap (Function.Embedding.refl _)
  have h_step_hyp_41566 : ConvexMeasureNs2086 (R.Z ∘ e₀) (K.IsMatrixLinearLePred (matrix_linear_le_lem_4 K dep ∘ Sum.inr)) 0 :=
    h_step_hyp_6384 R.Z (K.IsMatrixLinearLePred (matrix_linear_le_lem_4 K dep)) 0 R.val_fld_160 e₀
  have sumDef_588 := ((h_step_hyp_29370 K hN).2 (R.Z ∘ e₀) (matrix_linear_le_lem_4 K dep ∘ Sum.inr) h_step_hyp_41566 matrix_linear_iff_lem_120.card.2.2).1
    (fun α => (matrix_linear_iff_lem_120.size (.inr α)).2) 1 le_rfl
  let u : ℤ := ((q : ℕ) : ℤ) ^ m
  let L : MatrixLinearNs1586 dep × K.C → convexMeasureDef_52 := fun β ω => matrix_linear_exists_lem_20 (artin_galois_eq_lem_548 (absSumDef_8 K dep τ u)) R.Z (ArtinGaloisStruct12 K dep τ β.1, β.2) ω
  have h_step_hyp_7754 : MatrixLinearNs2764 L (convexMeasureDef_90 g R.F) (K.π / 4) :=
    h_step_hyp_34088 _ _ _ (h_step_hyp_31330 _ _ _ hoff fun (β : MatrixLinearNs1586 dep × K.C) v => v (ArtinGaloisStruct12 K dep τ β.1, β.2))
  change K.S.ConvexMeasureNs2124 1 _
  refine (h_step_hyp_55342 K.S).mono ((h_step_hyp_55342 K.S).ne q) le_rfl fun P hP h_eq_hyp_1520 => ?_
  obtain ⟨E₀, h_step_hyp_40588⟩ := sumDef_588 P hP
  obtain ⟨E, hE, hind⟩ :=
    h_step_hyp_54122 _ (R.Z ∘ e₀) R.I R.I' E₀ _ (fun α => R.prop_fld_2392 α.1 α.2) R.lin_indep_submodule_disjoint_exists_lem h_step_hyp_40588
  have hq : IsUnit (((q : ℕ) : ZMod ((P.1 : ℕ) ^ n))) :=
    ConvexMeasureNs1380.zmod_prop_of_prime_lem_4 h_eq_hyp_1520 n
  let U : (ZMod ((P.1 : ℕ) ^ n))ˣ := hq.unit ^ m
  let fs : WittSubspaceNs122 dep → (CoreArithmeticStruct12 K dep → ℤ) → ℤ := fun β => (sl.prop_fld_1210 u β).choose
  let Y : MatrixLinearNs370.CombinatoricsGraphNs104.ConvexMeasureStruct130 R.I → K.C → CoreArithmeticStruct12 K dep → ℤ :=
    fun c I x => R.Z (.inl x, I) (extend_2 R.I c)
  let w : MatrixLinearNs1586 dep × K.C → (ZMod ((P.1 : ℕ) ^ n))ˣ := fun α =>
    if α.1.2 then 1 else U ^ core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 α.1.1)
  let s : MatrixLinearNs370.CombinatoricsGraphNs104.ConvexMeasureStruct130 R.I → MatrixLinearNs1586 dep × K.C → ZMod ((P.1 : ℕ) ^ n) := fun c α =>
    if α.1.2 then 0 else ((fs α.1.1 (Y c α.2) : ℤ) : ZMod ((P.1 : ℕ) ^ n))
  let e : MatrixLinearNs370.CombinatoricsGraphNs104.ConvexMeasureStruct130 R.I →
      (MatrixLinearNs1586 dep × K.C → ZMod ((P.1 : ℕ) ^ n)) ≃ (MatrixLinearNs1586 dep × K.C → ZMod ((P.1 : ℕ) ^ n)) :=
    fun c => Equiv.piCongrRight fun α => (Units.mulLeft (w α)).trans (Equiv.addLeft (s c α))
  have he : ∀ c x α, e c x α = s c α + (w α : ZMod ((P.1 : ℕ) ^ n)) * x α := fun _ _ _ => rfl
  obtain ⟨hU, hI⟩ := MatrixLinearNs370.Indep.wittSubspaceDef_454 hE.1 hind e
  let E₁ : MatrixLinearNs1586 dep × K.C → towerBound → ZMod ((P.1 : ℕ) ^ n) := fun α ω =>
    e (MatrixLinearNs370.IsPrimeLePred116 R.I ω) (fun α => E α ω) α
  have key : ∀ ω, (∀ α, E α ω = ((R.Z (e₀ α) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n))) → ∀ β,
      E₁ β ω = ((L β ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
    intro ω h β
    obtain ⟨⟨β, b⟩, I⟩ := β
    cases b
    · have hl := (sl.prop_fld_1210 u β).choose_spec (fun α => R.Z (α, I) ω)
      have hY : Y (MatrixLinearNs370.IsPrimeLePred116 R.I ω) I = (fun α => R.Z (α, I) ω) ∘ Sum.inl :=
        funext fun x => MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_7540 (R.prop_fld_648 x I) ω
      have hw : ((w ((β, false), I) : (ZMod ((P.1 : ℕ) ^ n))ˣ) : ZMod ((P.1 : ℕ) ^ n)) =
          ((u ^ core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
        simp only [w, U, u, Bool.false_eq_true, ite_false, Units.val_pow_eq_pow_val,
          IsUnit.unit_spec]
        push_cast
        ring
      have hs : s (MatrixLinearNs370.IsPrimeLePred116 R.I ω) ((β, false), I) =
          ((fs β ((fun α => R.Z (α, I) ω) ∘ Sum.inl) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
        simp only [s, Bool.false_eq_true, ite_false, hY]
      calc E₁ ((β, false), I) ω = s (MatrixLinearNs370.IsPrimeLePred116 R.I ω) ((β, false), I) +
            (w ((β, false), I) : ZMod ((P.1 : ℕ) ^ n)) * E ((β, false), I) ω := he _ _ _
        _ = ((fs β ((fun α => R.Z (α, I) ω) ∘ Sum.inl) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) +
            ((u ^ core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) *
              ((R.Z (Sum.inr (β, false), I) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
          rw [hs, hw, h ((β, false), I)]
          rfl
        _ = ((L ((β, false), I) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
          change _ = ((absSumDef_8 K dep τ u (fun α => R.Z (α, I) ω) (ArtinGaloisStruct12 K dep τ (β, false)) : ℤ) :
            ZMod ((P.1 : ℕ) ^ n))
          rw [hl]
          push_cast
          rfl
    · calc E₁ ((β, true), I) ω = s (MatrixLinearNs370.IsPrimeLePred116 R.I ω) ((β, true), I) +
            (w ((β, true), I) : ZMod ((P.1 : ℕ) ^ n)) * E ((β, true), I) ω := he _ _ _
        _ = ((R.Z (Sum.inr (β, true), I) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
          simp only [s, w, ite_true, Units.val_one, one_mul, zero_add, h ((β, true), I)]
          rfl
        _ = _ := rfl
  have h_step_hyp_23638 : IsZmodZmodExistsPred4 ((P.1 : ℕ) ^ n) L E₁ ((1 : ℕ) * K.π) := by
    refine ⟨hU, le_trans ?_ hE.2⟩
    refine MeasureTheory.measureReal_mono (fun ω hω => ?_)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hc
    push Not at hc
    obtain ⟨α, hα⟩ := hω
    exact hα (key ω hc α)
  have h_step_hyp_29610 : IsZmodZmodExistsPred4 ((P.1 : ℕ) ^ n) (convexMeasureDef_90 g R.F) E₁ ((1 : ℕ) * K.π + K.π / 4) :=
    h_step_hyp_22340 _ _ _ E₁ _ (K.π / 4) h_step_hyp_23638 h_step_hyp_7754
  have hloc : ∀ β, Loc (convexMeasureDef_90 g R.F β) := fun β => (R.val_fld_160.1 (ArtinGaloisStruct12 K dep τ β.1, β.2)).convex_measure_eq_lem_1760 g
  have h_eq_hyp_5152 := h_step_hyp_41474 _ (convexMeasureDef_90 g R.F) E₁ _ h_step_hyp_29610 hloc g⁻¹
  have h_step_hyp_16948 : convexMeasureDef_90 g⁻¹ (convexMeasureDef_90 g R.F) = R.F := by
    funext β
    change convex_measure_eq_lem_1760 (g⁻¹ * g) (R.F β) = R.F β
    rw [inv_mul_cancel]
    rfl
  rw [h_step_hyp_16948] at h_eq_hyp_5152
  refine ⟨fun α => convex_measure_eq_lem_1760 g⁻¹ (E₁ α), h_step_hyp_52280 _ _ _ _ _ h_eq_hyp_5152 (by push_cast; linarith), ?_⟩
  have hfix : (fun ω α => convex_measure_eq_lem_1760 g ((fun α => convex_measure_eq_lem_1760 g⁻¹ (E₁ α)) α) ω) = fun ω α => E₁ α ω := by
    funext ω α
    change convex_measure_eq_lem_1760 (g * g⁻¹) (E₁ α) ω = E₁ α ω
    rw [mul_inv_cancel]
    rfl
  rw [hfix]
  exact hI

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
