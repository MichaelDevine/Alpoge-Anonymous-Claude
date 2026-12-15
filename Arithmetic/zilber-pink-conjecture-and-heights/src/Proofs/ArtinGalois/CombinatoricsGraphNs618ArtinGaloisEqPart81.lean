module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisStruct598
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618BoxConvexMeasureLe
public import Proofs.CoreArithmetic.CoreArithmeticNs2052SumZmodEq
public import Proofs.ConvexMeasure.MatrixLinearNs370FieldCorePart3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760.ArtinGaloisNs1840
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332 AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760

section h_step_hyp_16978

variable {K : Type} [Field K] (W : ConvexMeasureNs210 K) {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, towerBound → Γ j}

theorem artin_galois_eq_of_sum_lem_12 [DecidableEq ι] (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (IsConvexMeasureExistsPred82 : CombinatoricsGraphNs454 Z) (hL : ∀ j, Loc (Z j)) {ι' : Type}
    [Fintype ι'] (f : ι' → ι) (u : ι' → ℝ≥0) (t : ι → ℝ≥0)
    (h : ∀ j, ∑ i ∈ Finset.univ.filter (fun i => f i = j), u i = t j) :
    coreArithmeticDef_1216 W (fun i => Z (f i)) u = coreArithmeticDef_1216 W Z t := by
  classical
  obtain ⟨c⟩ := convex_measure_eq_lem_3720 hK W
  obtain ⟨𝒦, h_step_hyp_13302, hmem⟩ := convex_measure_mem_lem_110 W c IsConvexMeasureExistsPred82 hL
  rw [← convex_measure_exists_lem_82 W c (fun i => hL (f i)), ← convex_measure_exists_lem_82 W c hL]
  congr 1
  refine h_step_hyp_13302.ext (AnalyticZeroFree.core_arithmetic_mem_lem_430 h_step_hyp_13302 _ fun i => h_step_hyp_13302.smul _ _ (hmem (f i)))
    (AnalyticZeroFree.core_arithmetic_mem_lem_430 h_step_hyp_13302 _ fun j => h_step_hyp_13302.smul _ _ (hmem j)) fun z hz => ?_
  rw [sum_eq_lem_1678 c.W' h_step_hyp_13302 (fun i => hmem (f i)) hz, sum_eq_lem_1678 c.W' h_step_hyp_13302 hmem hz,
    ← Finset.sum_fiberwise Finset.univ f (fun i => (u i : ℝ) * tensorLiouvilleDef_126 z (IsMvpolyPolyIdealEqZeroPred12 c.W' (Z (f i))))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← h j, NNReal.coe_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.1 hi).2]

end h_step_hyp_16978

def AbsStruct112 (κ A B : Type) : κ ⊕ κ → Type := Sum.elim (fun _ => A) (fun _ => B)

instance AbsStruct112.val_fld_10 (κ A B : Type) [Fintype A] [Fintype B] : ∀ j, Fintype (AbsStruct112 κ A B j)
  | .inl _ => ‹Fintype A›
  | .inr _ => ‹Fintype B›

def IsAbsPropPred8 {κ A B C : Type} (e : C ≃ A × B) : ∀ j : κ ⊕ κ, (κ → C) → AbsStruct112 κ A B j
  | .inl α, x => (e (x α)).1
  | .inr α, x => (e (x α)).2

def wittSubspaceDef_102 {κ A B C : Type} (e : C ≃ A × B) : (κ → C) ≃ ∀ j, AbsStruct112 κ A B j where
  toFun x j := IsAbsPropPred8 e j x
  invFun y α := e.symm (y (.inl α), y (.inr α))
  left_inv x := funext fun α => by simp [IsAbsPropPred8]
  right_inv y := funext fun j => by cases j <;> simp [IsAbsPropPred8]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_prop_lem_136 {w : CombinatoricsGraphNs232 L} {c cF : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {val_fld_3224 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : CoreArithmeticNs226 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {AlgebraicNumbers : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {matrix_linear_eq_lem_3834 : ℝ}
    {Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a matrix_linear_eq_lem_3834} {X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → towerBound → convexMeasureDef_696 w.D ω} (hG : ArtinGaloisStruct598 K AlgebraicNumbers a Λ X pos ω W) {k : convexMeasureDef_312} {IsFinrankSubmoduleExistsPred4 IsExpNormExistsPred16 : WittSubspaceNs122}
    (hk : ∀ γ, convex_measure_eq_lem_1760 k (X γ) = IsArtinGaloisPropPred70 w X pos W γ) (h_eq_hyp_678 : ∀ α, convex_measure_eq_lem_1760 k (W α) = W α)
    (hBX : IsFinrankSubmoduleExistsPred4.Is (fun o α => X (pos α) o)) (h_mem_hyp_3230 : IsExpNormExistsPred16.Is (fun o α => W α o))
    (h_step_hyp_3994 : IsExpNormExistsPred16.IsConvexMeasureLePred66 (fun o γ => X γ o))
    (h_step_hyp_39344 : IsFinrankSubmoduleExistsPred4.IsConvexMeasureLePred66 (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o))) (t : κ → ℝ≥0) (ht : ∀ α, t α ≤ 1) :
    ∃ C : (w.A.res p.1.P).M.F, IsArtinGaloisPropPred124 w p W C ∧ coreArithmeticDef_1216 (w.A.res p.1.P) (fun α => artinGaloisDef_854 p (W α)) t ⊞₂ C = IsExpNormExistsPred16.top (w.A.res p.1.P) ∧
      norm_integral_eq_of_measurable_lem (IsExpNormExistsPred16.top (w.A.res p.1.P)) ^ 2 - ∑ α, (t α : ℝ) * Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) ≤
        tensorLiouvilleDef_126 (IsExpNormExistsPred16.top (w.A.res p.1.P)) C := by
  classical
  have hK : ∃ x : PrimeZmodPrimeStruct p.1.P, x ≠ 0 ∧ x ≠ 1 := by
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (PrimeZmodPrimeStruct p.1.P))
    exact ⟨x, fun h => hx (by simp [h]), fun h => hx (by simp [h])⟩
  obtain ⟨R, _, e, he⟩ := CoreArithmeticNs2052.IdealPrimeStruct38 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) p.1.ι (N := ω) hG.dvd
  haveI : Finite (𝓞 L ⧸ RingHom.ker p.1.ι) :=
    Finite.of_injective (fun y => e.symm (y, (e 0).2)) fun y y' h => by simpa using h
  letI : Fintype (𝓞 L ⧸ RingHom.ker p.1.ι) := Fintype.ofFinite _
  set Z : ∀ j : κ ⊕ κ, towerBound → AbsStruct112 κ (𝓞 L ⧸ RingHom.ker p.1.ι) R j :=
    fun j o => IsAbsPropPred8 e j (fun α => W α o) with h_step_hyp_32496
  have h_le_hyp_8298 : MatrixLinearNs1134 (fun o α => W α o) := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 hG.val_fld_4476
  have h_step_hyp_21332 : MatrixLinearNs1134 (fun o j => Z j o) := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_le_hyp_8298 (wittSubspaceDef_102 e)
  obtain ⟨h_step_hyp_56416, h_step_hyp_14122⟩ := convex_measure_iff_lem_316.1 h_step_hyp_21332
  have hL : ∀ j, Loc (Z j) := fun j => (h_step_hyp_56416 j).1
  set M := w.A.res p.1.P
  have htop : IsExpNormExistsPred16.top M = coreArithmeticDef_1216 M Z 1 := by
    have h1 : IsExpNormExistsPred16.top M = IsMvpolyPolyIdealEqZeroPred12 M (fun o α => W α o) := by
      unfold WittSubspaceNs122.top IsMvpolyPolyIdealEqZeroPred12
      rw [h_mem_hyp_3230]
    rw [h1, zmod_exists_lem_20 M h_step_hyp_14122 hL]
    refine convex_measure_eq_lem_5488 (fun o o' h => ?_) (fun o o' h => ?_)
    · exact (wittSubspaceDef_102 e).injective h
    · exact congrArg (wittSubspaceDef_102 e) h
  have polynomial_rings_eq_lem_148 : ∀ α o, artinGaloisDef_854 p (W α) o = RingHom.kerLift p.1.ι (Z (.inl α) o) := by
    intro α o
    simp [artinGaloisDef_854, Z, IsAbsPropPred8, he, RingHom.kerLift_mk]
  have hA : coreArithmeticDef_1216 M (fun α => artinGaloisDef_854 p (W α)) t = coreArithmeticDef_1216 M Z (Sum.elim t 0) := by
    have h1 : coreArithmeticDef_1216 M (fun α => artinGaloisDef_854 p (W α)) t = coreArithmeticDef_1216 M (fun α => Z (.inl α)) t := by
      unfold coreArithmeticDef_1216
      congr 1
      funext α
      congr 1
      refine convex_measure_eq_lem_5488 (fun o o' h => ?_) (fun o o' h => ?_)
      · beta_reduce at h ⊢
        rw [polynomial_rings_eq_lem_148, polynomial_rings_eq_lem_148, h]
      · beta_reduce at h ⊢
        exact RingHom.kerLift_injective _ (by rw [← polynomial_rings_eq_lem_148, ← polynomial_rings_eq_lem_148, h])
    rw [h1]
    refine artin_galois_eq_of_sum_lem_12 M hK h_step_hyp_14122 hL Sum.inl t _ fun j => ?_
    cases j with
    | inl β => simp [Finset.filter_eq']
    | inr β => simp
  set s : κ ⊕ κ → ℝ≥0 := Sum.elim (fun α => 1 - t α) 1 with hs
  have hsum : Sum.elim t 0 + s = 1 := by
    funext j
    cases j with
    | inl β => simp [hs, add_tsub_cancel_of_le (ht β)]
    | inr β => simp [hs]
  set h_step_hyp_62068 := Fintype.equivFin (κ ⊕ κ)
  refine ⟨coreArithmeticDef_1216 M Z s, ?_, ?_, ?_⟩
  · refine ⟨Fintype.card (κ ⊕ κ), fun i => AbsStruct112 κ (𝓞 L ⧸ RingHom.ker p.1.ι) R (h_step_hyp_62068.symm i),
      fun i x => IsAbsPropPred8 e (h_step_hyp_62068.symm i) x, fun i => s (h_step_hyp_62068.symm i), ?_⟩
    show coreArithmeticDef_1216 M Z s = coreArithmeticDef_1216 M (fun i => Z (h_step_hyp_62068.symm i)) (fun i => s (h_step_hyp_62068.symm i))
    refine (artin_galois_eq_of_sum_lem_12 M hK h_step_hyp_14122 hL h_step_hyp_62068.symm _ s fun j => ?_).symm
    have hf : Finset.univ.filter (fun i => h_step_hyp_62068.symm i = j) = {h_step_hyp_62068 j} := by
      ext i
      simp [Equiv.symm_apply_eq]
    rw [hf, Finset.sum_singleton, Equiv.symm_apply_apply]
  · rw [hA, htop, ← core_arithmetic_eq_lem_20712 M hK h_step_hyp_14122 hL, hsum]
  · rw [htop, ← CoreArithmeticNs3666.convex_measure_eq_zero_lem_266, convex_measure_eq_lem_2882 M hK h_step_hyp_14122 hL, convex_measure_eq_lem_2882 M hK h_step_hyp_14122 hL]
    have hH : ∀ α, H (Z (.inl α)) = Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) := by
      intro α
      rw [(h_step_hyp_56416 (.inl α)).H, Nat.card_eq_fintype_card]
      rfl
    have hc : ∀ α, ((1 - t α : ℝ≥0) : ℝ) = 1 - t α := fun α => by
      rw [NNReal.coe_sub (ht α), NNReal.coe_one]
    simp only [Fintype.sum_sum_type, Pi.one_apply, NNReal.coe_one, one_mul, hs, Sum.elim_inl, Sum.elim_inr, hc,
      hH, sub_mul, Finset.sum_sub_distrib]
    linarith

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760.ArtinGaloisNs1840
