import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart30
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLe
import Proofs.CoreArithmetic.CoreArithmeticNs2854CombinatoricsGraphEqPart2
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

def convexMeasureDef_144 (σ M : Type) (r : ℕ) :
    (σ → M) × ({l : σ × Finset (Fin r) // l.2 ≠ ∅} → M) ≃ (σ × Finset (Fin r) → M) where
  toFun p l := if h : l.2 = ∅ then p.1 l.1 else p.2 ⟨l, h⟩
  invFun f := (fun α => f (α, ∅), fun s => f s.1)
  left_inv _ := Prod.ext (funext fun _ => by simp) (funext fun s => dif_neg s.2)
  right_inv f := funext fun l => by
    dsimp only
    split_ifs with h
    exacts [congrArg f (Prod.ext rfl h.symm), rfl]

end ConvexMeasureNs1380

theorem convex_measure_eq_lem_4116 : IsCoreArithmeticEqPred1062 := by
  intro h_step_hyp_55342 hNames h_eq_hyp_7860 h_step_hyp_16870 h_step_hyp_29370 A n ι _ _ K dep τ hN hS R q m g hoff
  obtain ⟨h_step_hyp_6384, -, -, -, h_step_hyp_31330, -, -, -, -, -, -, -, -, -, -, -, -, h_step_hyp_22340, h_step_hyp_41474,
    -, -, -, -, h_step_hyp_34088, -, h_step_hyp_52280, -⟩ := core_arithmetic_eq_lem_19060
  have h_step_hyp_54122 : CoreArithmeticNs48.DisjointZmodStruct4 := CoreArithmeticNs48.CombinatoricsGraphNs812.ConvexMeasureNs1482.core_arithmetic_eq_lem_3708 core_arithmetic_eq_lem_19060
  have matrix_linear_iff_lem_120 := h_eq_hyp_7860 K dep τ hN hS
  have sl := h_step_hyp_16870 K dep τ hN hS
  have hπ : 0 < K.π := hN.normDef_24.1
  have h_eq_hyp_748 := MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_6710
  have card : Fintype.card (MatrixLinearNs1586 dep) ≤ K.Q ^ 60 :=
    matrix_linear_iff_lem_120.card.2.2.trans (Nat.pow_le_pow_right (by linarith [hN.prop_fld_278]) (by norm_num))
  have h_eq_hyp_7948 := ((h_step_hyp_29370 K hN).1 _ _ 1 (h_step_hyp_6384 R.Z _ 0 R.val_fld_160 ⟨fun α : MatrixLinearNs1586 dep => (.inr α, ∅), fun _ _ h => by simpa using h⟩)
    (fun _ => le_max_left _ _) (card.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))) le_rfl).1
  have h_eq_hyp_6160 := ((h_step_hyp_29370 K hN).1 _ _ 1 (h_step_hyp_6384 _ _ 0 R.val_fld_3420 (Function.Embedding.subtype fun l => l.2 ≠ ∅))
    (fun _ => le_max_left _ _) ((Fintype.card_subtype_le _).trans (by
      rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
      exact Nat.mul_le_mul_right _ card)) le_rfl).1
  let u : ℤ := ((q : ℕ) : ℤ) ^ m
  let L : MatrixLinearNs1586 dep × K.C → convexMeasureDef_52 := fun β ω => matrix_linear_exists_lem_20 (coreArithmeticDef_2408 (absSumDef_8 K dep τ u)) R.Z (ArtinGaloisStruct12 K dep τ β.1, β.2) ω
  have h_step_hyp_7754 : MatrixLinearNs2764 L (convexMeasureDef_90 g R.F) (K.π / 4) :=
    h_step_hyp_34088 _ _ _ (h_step_hyp_31330 _ _ _ hoff fun (β : MatrixLinearNs1586 dep × K.C) v => v (ArtinGaloisStruct12 K dep τ β.1, β.2))
  have L₀ : ∀ α ω, L (α, ∅) ω = absSumDef_8 K dep τ u (fun x => R.Z (x, ∅) ω) (ArtinGaloisStruct12 K dep τ α) := fun _ _ => by
    simp [L, matrix_linear_exists_lem_20, coreArithmeticDef_2408]
  have L₁ : ∀ l ω, l.2 ≠ ∅ → L l ω = R.F l ω := fun _ _ h => if_neg h
  change K.S.ConvexMeasureNs2124 1 _
  refine (h_step_hyp_55342 K.S).mono ((h_step_hyp_55342 K.S).ne q) le_rfl fun P hP h_eq_hyp_1520 => ?_
  obtain ⟨S₀, h_eq_hyp_2056⟩ := h_eq_hyp_6160 P hP
  obtain ⟨S, J, hS₁, artinGaloisDef_1498, IsZmodEqPred32⟩ := hNames _ _ (R.I \ R.I₀ ∪ R.I') R.I₀ S₀ _ (fun l => R.side.2.1 _ _ l.2)
    (Finset.disjoint_union_left.2 ⟨Finset.sdiff_disjoint, (R.lin_indep_submodule_disjoint_exists_lem.mono_left R.side.1).symm⟩) h_eq_hyp_2056
  rw [Finset.disjoint_union_left] at artinGaloisDef_1498
  obtain ⟨E₀, h_step_hyp_40588⟩ := h_eq_hyp_7948 P hP
  obtain ⟨E, hE, hind⟩ := h_step_hyp_54122 _ _ (R.I ∪ J) R.I' E₀ _ R.prop_fld_2392 (Finset.disjoint_union_left.2 ⟨R.lin_indep_submodule_disjoint_exists_lem, artinGaloisDef_1498.2.symm⟩) h_step_hyp_40588
  have hq : IsUnit ((q : ℕ) : ZMod ((P.1 : ℕ) ^ n)) := ConvexMeasureNs1380.zmod_prop_of_prime_lem_4 h_eq_hyp_1520 n
  choose fs matrix_eq_lem_1888 using sl.prop_fld_1210 u
  let e : MatrixLinearNs370.CombinatoricsGraphNs104.ConvexMeasureStruct130 (R.I ∪ J) → (MatrixLinearNs1586 dep → ZMod ((P.1 : ℕ) ^ n)) ≃ (MatrixLinearNs1586 dep → ZMod ((P.1 : ℕ) ^ n)) :=
    fun c => Equiv.piCongrRight fun α => if α.2 then Equiv.refl _ else
      (Units.mulLeft ((hq.unit ^ m) ^ top K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 α.1))).trans
        (Equiv.addLeft (fs α.1 fun x => R.Z (.inl x, ∅) (extend_2 (R.I ∪ J) c) : ℤ))
  obtain ⟨hU, hI⟩ := MatrixLinearNs370.Indep.wittSubspaceDef_454 hE.1 hind e
  generalize h_step_hyp_23638 : (fun ω => e (MatrixLinearNs370.IsPrimeLePred116 (R.I ∪ J) ω) fun α => E α ω) = E₁ at hU hI
  have key : ∀ ω, (∀ α, E α ω = (R.Z (.inr α, ∅) ω : ℤ)) → ∀ α, E₁ ω α = (L (α, ∅) ω : ℤ) := by
    rintro ω h ⟨β, _ | _⟩
    · have hY : (fun x => R.Z (.inl x, ∅) (extend_2 (R.I ∪ J) (MatrixLinearNs370.IsPrimeLePred116 (R.I ∪ J) ω))) =
          (fun α => R.Z (α, ∅) ω) ∘ Sum.inl := funext fun x => MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_7540
            ((R.prop_fld_648 x ∅).mono (Finset.coe_subset.2 Finset.subset_union_left)) ω
      rw [L₀, matrix_eq_lem_1888, ← h_step_hyp_23638, ← hY]
      simp [e, u, h]
    · rw [L₀, ← h_step_hyp_23638]
      exact h _
  have h_step_hyp_39760 : MatrixLinearNs370.IsConvexMeasureEqPred184 (fun ω l => S l ω) (MatrixLinearNs370.IsPrimeLePred116 (R.I ∪ J)) := fun _ _ e => funext fun l =>
    combinatorics_graph_eq_lem_6060 ((IsZmodEqPred32 l).mono (Finset.coe_subset.2 Finset.subset_union_right)) _ _ e
  let H : MatrixLinearNs1586 dep × K.C → towerBound → ZMod ((P.1 : ℕ) ^ n) := fun l ω => ConvexMeasureNs1380.convexMeasureDef_144 _ _ _ (E₁ ω, fun l => S l ω) l
  have hH : IsZmodZmodExistsPred4 ((P.1 : ℕ) ^ n) L H ((1 : ℕ) * K.π + (1 : ℕ) * K.π) := by
    refine ⟨MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_4042 (MatrixLinearNs370.convex_measure_iff_lem_102.2 ⟨hU, hS₁.1, hI.mono (fun _ _ e => e) h_step_hyp_39760⟩)
      (ConvexMeasureNs1380.convexMeasureDef_144 _ _ _), le_trans (le_trans (MeasureTheory.measureReal_mono fun ω hω => ?_)
        (MeasureTheory.measureReal_union_le _ _)) (add_le_add hE.2 hS₁.2)⟩
    by_contra hc
    obtain ⟨h₁, h₂⟩ := not_or.1 hc
    obtain ⟨⟨α, c⟩, hl⟩ := hω
    by_cases h : c = ∅
    · subst h
      exact hl (by simpa [H, ConvexMeasureNs1380.convexMeasureDef_144] using key ω (fun α => not_not.1 fun hα => h₁ ⟨α, hα⟩) α)
    · exact h₂ ⟨⟨(α, c), h⟩, fun hs => hl ((dif_neg h).trans (hs.trans (congrArg _ (L₁ (α, c) ω h).symm)))⟩
  have h_step_hyp_29610 := h_step_hyp_22340 _ _ _ H _ (K.π / 4) hH h_step_hyp_7754
  have hloc : ∀ β, Loc (convexMeasureDef_90 g R.F β) := fun β => (R.val_fld_160.1 (ArtinGaloisStruct12 K dep τ β.1, β.2)).convex_measure_eq_lem_1760 g
  have h_eq_hyp_5152 := h_step_hyp_41474 _ (convexMeasureDef_90 g R.F) H _ h_step_hyp_29610 hloc g⁻¹
  have h_step_hyp_16948 : convexMeasureDef_90 g⁻¹ (convexMeasureDef_90 g R.F) = R.F := by
    funext β
    change convex_measure_eq_lem_1760 (g⁻¹ * g) (R.F β) = R.F β
    rw [inv_mul_cancel]
    rfl
  rw [h_step_hyp_16948] at h_eq_hyp_5152
  refine ⟨fun l => convex_measure_eq_lem_1760 g⁻¹ (H l), h_step_hyp_52280 _ _ _ _ _ h_eq_hyp_5152 (by push_cast; linarith), _,
    MatrixLinearNs370.mvpoly_poly_eq_lem_28 E₁ (MatrixLinearNs370.IsPrimeLePred116 (J \ R.I)), ((hI.mono (fun _ _ e => e) fun _ _ e => Prod.ext
      (combinatorics_graph_eq_lem_6060 ((h_eq_hyp_748 _).mono (Finset.coe_subset.2 (Finset.sdiff_subset.trans Finset.subset_union_right))) _ _ e)
      (combinatorics_graph_eq_lem_6060 ((h_eq_hyp_748 _).mono (Finset.coe_subset.2 Finset.subset_union_left)) _ _ e)).convex_measure_eq_lem_18
      (MatrixLinearNs370.convex_measure_prop_of_disjoint_lem_2 (h_eq_hyp_748 _) (h_eq_hyp_748 _) Finset.sdiff_disjoint)).1, fun h k hV l => ?_⟩
  have h_step_hyp_11276 : WittSubspacePointsNs4 J h := funext fun ω => funext fun x => by
    by_cases hx : x.1 ∈ R.I
    · exact congrFun (congrFun k ω) ⟨x, not_not.1 fun h₀ =>
        Finset.disjoint_left.1 artinGaloisDef_1498.1 (Finset.mem_sdiff.2 ⟨hx, h₀⟩) x.2⟩
    · exact congrFun (congrArg Prod.snd (congrFun hV ω)) ⟨x, Finset.mem_sdiff.2 ⟨x.2, hx⟩⟩
  rw [show convex_measure_eq_lem_1760 g (convex_measure_eq_lem_1760 g⁻¹ (H l)) = H l from congrArg (convex_measure_eq_lem_1760 · (H l)) (mul_inv_cancel g)]
  exact funext fun ω => congrArg (ConvexMeasureNs1380.convexMeasureDef_144 _ _ _ · l)
    (Prod.ext (congrArg Prod.fst (congrFun hV ω) :) (funext fun s => congrFun (h_step_hyp_11276.combinatorics_graph_eq_of_disjoint_lem_20 (IsZmodEqPred32 s)) ω))

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
