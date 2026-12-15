module
public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.ConvexMeasure.PolynomialRingsNs50ConvexMeasureExp
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureStruct130Part2
public import Proofs.MatrixLinear.MatrixLinearNs370ConjPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.ConvexMeasure.ConvexMeasureNs506ResConvexMeasureLePart2
public import Proofs.ConvexMeasure.Chain2ConeIdealNormIdealPart3
public import Proofs.CoreArithmetic.MatrixLinearNs370ArtinGaloisEq
public import Proofs.ConvexMeasure.ConvexMeasureDefsNsDefsConvexMeasureEq
public import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsConeAbsMem326Part2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CombinatoricsGraphNs150

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureDefsNs

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

section Split

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} {Γ : Type} [Fintype Γ]

def IsZmodNePred2 (α : σ) : ((∀ β, ZMod (q β)) × Γ) ≃ ((∀ β : {β // β ≠ α}, ZMod (q β)) × (ZMod (q α) × Γ)) where
  toFun p := (fun β => p.1 β.1, (p.1 α, p.2))
  invFun r := (fun β => if h : β = α then h ▸ r.2.1 else r.1 ⟨β, h⟩, r.2.2)
  left_inv p := by
    ext β
    · by_cases h : β = α
      · subst h; simp
      · simp [h]
    · rfl
  right_inv r := by
    ext β
    · simp [β.2]
    · simp
    · rfl

end Split

section Step

variable {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
  {Γ Θ : Type} [Fintype Γ] [Fintype Θ]

private theorem convex_measure_eq_lem_5246 {𝒦 : Set w.A.M.F} (h_step_hyp_13302 : CoreArithmeticNs488 𝒦) (α : σ) (u : σ → w.A.M.F)
    (hu : ∀ β, u β ∈ 𝒦) : core_arithmetic_prop_lem_1546 Finset.univ u = u α ⊞₂ core_arithmetic_prop_lem_1546 (Finset.univ.erase α) u := by
  rw [← Finset.insert_erase (Finset.mem_univ α)]
  rw [convex_measure_eq_lem_5106 h_step_hyp_13302 (Finset.notMem_erase α _) (fun i _ => hu i)]
  rw [Finset.insert_erase (Finset.mem_univ α)]

omit [Fintype σ] in
private theorem convex_measure_prop_lem_1222 {𝒦 : Set w.A.M.F} (h_step_hyp_13302 : CoreArithmeticNs488 𝒦) {Δ : Type} {Z : towerBound → Δ} (s : Finset σ)
    (u : σ → w.A.M.F) (hu : ∀ β, u β ∈ 𝒦) (hf : ∀ β ∈ s, ConvexMeasureConeNs2 Z (u β)) : ConvexMeasureConeNs2 Z (core_arithmetic_prop_lem_1546 s u) := by
  induction s using Finset.induction_on with
  | empty => rw [convex_measure_eq_zero_lem_830]; exact Chain2.zmod_eventually_lem_12 Z
  | insert a s ha ih =>
    rw [convex_measure_eq_lem_5106 h_step_hyp_13302 ha (fun i _ => hu i)]
    exact ConvexMeasureNs506.convex_measure_eq_lem_178 (hf a (Finset.mem_insert_self a s)) (ih fun β hβ => hf β (Finset.mem_insert_of_mem hβ))

omit [Fintype σ] [DecidableEq σ] in
private theorem convex_measure_prop_lem_844 {𝒦 : Set w.A.M.F} (h_step_hyp_13302 : CoreArithmeticNs488 𝒦) (hN : ∀ y ∈ 𝒦, ConvexMeasureConeNs14 y) (s : Finset σ)
    (u : σ → w.A.M.F) (hu : ∀ β, u β ∈ 𝒦) : ConvexMeasureConeNs14 (core_arithmetic_prop_lem_1546 s u) :=
  hN _ (CoreArithmeticNs488.core_arithmetic_mem_lem_430 h_step_hyp_13302 fun i _ => hu i)

theorem convex_measure_prop_of_exp_card_lem_4 (K : ∀ α, ConvexMeasureNs1988 w (ZMod (q α))) (α : σ) {a : ℕ → ℝ → ℝ≥0} (J : w.ConvexMeasureNs1206 sc (q α) a)
    (hK : (K α).Y = J.Y) (c : Γ → Θ) (hcard : (Fintype.card Θ : ℝ) ≤ Real.exp sc.T) (κ : Θ → ℤ)
    {U U' : towerBound → ∀ β, ZMod (q β)} {X : towerBound → Γ} (hUX : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 U X)) (h_step_hyp_62462 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 U' X))
    (h_step_hyp_50286 : ∀ o β, β ≠ α → U' o β = U o β) {p : ℝ} (hp : p ≤ 1 / 4)
    (h_eq_hyp_1168 : card_abs_prod_le_lem (fun o => core_arithmetic_iff_lem_206 (fun o => U' o α) o ≠
      core_arithmetic_iff_lem_206 (fun o => U o α + ((κ (c (X o)) : ℤ) : ZMod (q α))) o) ≤ p)
    (h_eq_hyp_636 : card_abs_prod_le_lem (fun o => core_arithmetic_iff_lem_206 (fun o => U o α + ((κ (c (X o)) : ℤ) : ZMod (q α))) o ≠
      κ (c (X o)) + core_arithmetic_iff_lem_206 (fun o => U o α) o) ≤ sc.τ / 4) :
    dist ((ConvexMeasureNs1988.coreArithmeticDef_34 K).Y U ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => c (X o)))
      ((ConvexMeasureNs1988.coreArithmeticDef_34 K).Y U' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => c (X o))) ≤
      50 * sc.e + (20 * sc.e + 20 * coreArithmeticDef_620 (2 * p + 2 * sc.τ) sc.T) := by
  classical
  set V : towerBound → ZMod (q α) := fun o => U o α + ((κ (c (X o)) : ℤ) : ZMod (q α)) with h_step_hyp_56340
  set F : w.A.M.F := IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => c (X o)) with h_step_hyp_33128
  obtain ⟨hU, hX, h_step_hyp_31678⟩ := convex_measure_iff_lem_102.1 hUX
  obtain ⟨hU', -, -⟩ := convex_measure_iff_lem_102.1 h_step_hyp_62462
  obtain ⟨hUc, h_step_hyp_61630⟩ := (convex_measure_iff_lem_316 (E := fun β o => U o β)).1 hU
  obtain ⟨h_step_hyp_22020, h_step_hyp_37568⟩ := (convex_measure_iff_lem_316 (E := fun β o => U' o β)).1 hU'
  have h_step_hyp_29576 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => U o α) X) :=
    convex_measure_iff_lem_102.2 ⟨hUc α, hX, h_step_hyp_31678.mono (fun _ _ h => by rw [h]) (fun _ _ h => h)⟩
  have hV : MatrixLinearNs1134 V := MatrixLinearNs1134.computable_eq_lem_10 (MatrixLinearNs1134.matrix_linear_eq_lem_2346 h_step_hyp_29576 (fun x => ((κ (c x) : ℤ) : ZMod (q α))))
  set Z : towerBound → ∀ β : {β // β ≠ α}, ZMod (q β) := fun o β => U o β.1 with h_step_hyp_32496
  set Z' : towerBound → ZMod (q α) × Γ := mvpoly_poly_eq_lem_28 (fun o => U o α) X with h_step_hyp_35088
  have h_eq_hyp_5036 : Indep Z Z' := by
    have h := MatrixLinearNs1134.comp hUX (convex_measure_eq_lem_4216 (IsZmodNePred2 (q := q) (Γ := Γ) α))
    exact (convex_measure_iff_lem_102.1 h).2.2
  have h_mem_hyp_2856 : Loc fun o => c (X o) := Loc.comp hX.1 c
  have h_step_hyp_12098 : ConvexMeasureConeNs2 Z' F := ConvexMeasureConeNs2.mono (convex_measure_eq_lem_6708 h_mem_hyp_2856) (fun o o' h => by
    simp only [h_step_hyp_35088, mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h; simp only [h.2])
  have h_ideal_le_hyp_2 : ConvexMeasureConeNs2 Z' (J.Y fun o => U o α) := ConvexMeasureConeNs2.mono (J.fix _ (hUc α)) (fun o o' h => by
    simp only [h_step_hyp_35088, mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h; exact h.1)
  have h_le_hyp_210 : ConvexMeasureConeNs2 Z' (J.Y V) := ConvexMeasureConeNs2.mono (J.fix _ hV) (fun o o' h => by
    simp only [h_step_hyp_35088, mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h; simp only [h_step_hyp_56340, h.1, h.2])
  obtain ⟨𝒦, h_step_hyp_13302, hmem, hN⟩ := convex_measure_mem_lem_294 (W := w.A.toConvexMeasureNs210) h_step_hyp_61630
    (x := fun β => (K β).Y fun o => U o β) fun β =>
      ⟨convex_measure_eq_lem_3976 ((K β).mean _ (hUc β)), (K β).fix _ (hUc β)⟩
  obtain ⟨h_step_hyp_57072, h_step_hyp_16438, h_mem_hyp_2002, -⟩ := convex_measure_mem_lem_294 (W := w.A.toConvexMeasureNs210) h_step_hyp_37568
    (x := fun β => (K β).Y fun o => U' o β) fun β =>
      ⟨convex_measure_eq_lem_3976 ((K β).mean _ (h_step_hyp_22020 β)), (K β).fix _ (h_step_hyp_22020 β)⟩
  set IsCombinatoricsGraphLtPred14 : w.A.M.F := core_arithmetic_prop_lem_1546 (Finset.univ.erase α) (fun β => (K β).Y fun o => U o β) with h_prod_mem_hyp_4
  have h_step_hyp_63286 : core_arithmetic_prop_lem_1546 (Finset.univ.erase α) (fun β => (K β).Y fun o => U' o β) = IsCombinatoricsGraphLtPred14 := by
    refine convex_measure_eq_lem_5068 fun β hβ => ?_
    have coeff_ne_zero_of_val_lem : β ≠ α := Finset.ne_of_mem_erase hβ
    simp only [h_step_hyp_50286 _ β coeff_ne_zero_of_val_lem]
  have h_step_hyp_5606 : ConvexMeasureConeNs14 IsCombinatoricsGraphLtPred14 := convex_measure_prop_lem_844 h_step_hyp_13302 hN _ _ hmem
  have h_step_hyp_59468 : ConvexMeasureConeNs2 Z IsCombinatoricsGraphLtPred14 := convex_measure_prop_lem_1222 h_step_hyp_13302 _ _ hmem fun β hβ =>
    ConvexMeasureConeNs2.mono ((K β).fix _ (hUc β)) (fun o o' h => by
      have := congrFun h ⟨β, Finset.ne_of_mem_erase hβ⟩
      simpa [h_step_hyp_32496] using this)
  have h_eq_hyp_6392 : (ConvexMeasureNs1988.coreArithmeticDef_34 K).Y U = (J.Y fun o => U o α) ⊞₂ IsCombinatoricsGraphLtPred14 := by
    show core_arithmetic_prop_lem_1546 Finset.univ (fun β => (K β).Y fun o => U o β) = _
    rw [convex_measure_eq_lem_5246 h_step_hyp_13302 α _ hmem, hK]
  have h_step_hyp_38140 : (ConvexMeasureNs1988.coreArithmeticDef_34 K).Y U' = (J.Y fun o => U' o α) ⊞₂ IsCombinatoricsGraphLtPred14 := by
    show core_arithmetic_prop_lem_1546 Finset.univ (fun β => (K β).Y fun o => U' o β) = _
    rw [convex_measure_eq_lem_5246 h_step_hyp_16438 α _ h_mem_hyp_2002, hK, h_step_hyp_63286]
  have hunit : dist (J.Y V ⊞₂ F) (J.Y (fun o => U o α) ⊞₂ F) ≤ 50 * sc.e := by
    refine ArtinDedekindLSeries.PolynomialRingsNs50.convex_measure_prop_of_exp_coprime_lem w J J (CoreArithmeticNs3504 := 1) le_rfl (fun P _ => Nat.coprime_one_left _)
      h_mem_hyp_2856 hcard (hUc α) ?_ κ hV ?_
    · exact (h_step_hyp_31678.mono (fun _ _ h => by rw [h]) (fun o o' h => by simp only [h])).symm.symm
    · simpa using h_eq_hyp_636
  have h_norm_le_hyp_172 : dist (J.Y fun o => U' o α) (J.Y V) ≤ 20 * sc.e + 20 * coreArithmeticDef_620 (2 * p + 2 * sc.τ) sc.T :=
    CombinatoricsGraphNs232.ConvexMeasureNs1206.convex_measure_le_of_zmod_lem_176 w J J (h_step_hyp_22020 α) hV hp h_eq_hyp_1168
  have hA := (convex_measure_eq_lem_3186 (W := w.A.toConvexMeasureNs210) h_eq_hyp_5036 h_step_hyp_5606 h_step_hyp_59468 h_ideal_le_hyp_2 h_step_hyp_12098).2
  have hB := (convex_measure_eq_lem_3186 (W := w.A.toConvexMeasureNs210) h_eq_hyp_5036 h_step_hyp_5606 h_step_hyp_59468 h_le_hyp_210 h_step_hyp_12098).2
  have hC := (convex_measure_eq_lem_3186 (W := w.A.toConvexMeasureNs210) h_eq_hyp_5036 h_step_hyp_5606 h_step_hyp_59468 (ConvexMeasureNs506.convex_measure_eq_lem_178 h_le_hyp_210 h_step_hyp_12098)
    (ConvexMeasureNs506.convex_measure_eq_lem_178 h_ideal_le_hyp_2 h_step_hyp_12098)).1
  rw [h_eq_hyp_6392, h_step_hyp_38140]
  calc dist ((J.Y fun o => U o α) ⊞₂ IsCombinatoricsGraphLtPred14 ⊞₂ F) ((J.Y fun o => U' o α) ⊞₂ IsCombinatoricsGraphLtPred14 ⊞₂ F)
      ≤ dist ((J.Y fun o => U o α) ⊞₂ IsCombinatoricsGraphLtPred14 ⊞₂ F) (J.Y V ⊞₂ IsCombinatoricsGraphLtPred14 ⊞₂ F) +
        dist (J.Y V ⊞₂ IsCombinatoricsGraphLtPred14 ⊞₂ F) ((J.Y fun o => U' o α) ⊞₂ IsCombinatoricsGraphLtPred14 ⊞₂ F) := dist_triangle _ _ _
    _ ≤ 50 * sc.e + (20 * sc.e + 20 * coreArithmeticDef_620 (2 * p + 2 * sc.τ) sc.T) := by
      gcongr
      · rw [convex_measure_eq_lem_5090 (J.Y fun o => U o α), convex_measure_eq_lem_5090 (J.Y V), ← hA, ← hB, dist_comm, hC]
        exact hunit
      · refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
        rw [dist_self, add_zero]
        refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
        rw [dist_self, add_zero, dist_comm]
        exact h_norm_le_hyp_172

end Step

section h_step_hyp_47040

variable {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ] {q' : σ → ℕ} [∀ α, NeZero (q' α)]
  {Γ₀ Γ Θ witt_fld : Type} [Fintype Γ₀] [Fintype Γ] [Fintype Θ]

def IsZmodZmodPropPred8 (f : Γ₀ → ∀ α, ZMod (q' α)) (act : Γ₀ → Γ → Γ₀) (S : Finset σ) (a : Γ₀) (x : Γ) :
    ∀ α, ZMod (q' α) :=
  fun α => if α ∈ S then f (act a x) α else f a α

theorem convex_measure_prop_of_exp_bij_lem (f : Γ₀ → ∀ α, ZMod (q' α)) (h_step_hyp_48842 : CoreArithmeticNs118 f) (h_card_hyp_60 : Fintype.card Γ₀ = Fintype.card (∀ α, ZMod (q' α)))
    (act : Γ₀ → Γ → Γ₀) (hact : ∀ x, Function.Bijective fun a => act a x)
    (L : Finset σ) (K : ∀ α, ConvexMeasureNs1988 w (ZMod (q' α))) (hK0 : ∀ α ∉ L, K α = PolynomialRingsNs52.mvpoly_poly_eq_lem_20)
    (a : σ → ℕ → ℝ → ℝ≥0) (J : ∀ α, w.ConvexMeasureNs1206 sc (q' α) (a α)) (h_step_hyp_28052 : ∀ α ∈ L, (K α).Y = (J α).Y)
    (g : Γ → witt_fld) (c : Γ → Θ) (matrix_linear_mem_lem_2216 : ∀ x x', g x = g x' ↔ c x = c x')
    (hcard : (Fintype.card Θ : ℝ) ≤ Real.exp sc.T) (κ : σ → Θ → ℤ) {p : ℝ} (hp : p ≤ 1 / 4)
    (hinj : ∀ (S : Finset σ) x, Function.Injective fun a => IsZmodZmodPropPred8 f act S a x)
    (h_eq_hyp_1168 : ∀ (A : towerBound → Γ₀) (X : towerBound → Γ), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A X) → ∀ α ∈ L,
      card_abs_prod_le_lem (fun o => core_arithmetic_iff_lem_206 (fun o => f (act (A o) (X o)) α) o ≠
        core_arithmetic_iff_lem_206 (fun o => f (A o) α + ((κ α (c (X o)) : ℤ) : ZMod (q' α))) o) ≤ p)
    (h_eq_hyp_636 : ∀ (A : towerBound → Γ₀) (X : towerBound → Γ), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A X) → ∀ α ∈ L,
      card_abs_prod_le_lem (fun o => core_arithmetic_iff_lem_206 (fun o => f (A o) α + ((κ α (c (X o)) : ℤ) : ZMod (q' α))) o ≠
        κ α (c (X o)) + core_arithmetic_iff_lem_206 (fun o => f (A o) α) o) ≤ sc.τ / 4) :
    Le act (PolynomialRingsNs52.tensorLiouvilleDef_10 f h_step_hyp_48842 (ConvexMeasureNs1988.coreArithmeticDef_34 K)) (IsAbsIffPred10 1 g)
      (L.card * (50 * sc.e + (20 * sc.e + 20 * coreArithmeticDef_620 (2 * p + 2 * sc.τ) sc.T))) := by
  classical
  refine ⟨hact, fun A X h_log_hyp_334 => ?_⟩
  set δ₁ : ℝ := 50 * sc.e + (20 * sc.e + 20 * coreArithmeticDef_620 (2 * p + 2 * sc.τ) sc.T) with hδ₁
  have h_norm_lt_hyp_86 : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => g (X o)) = IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => c (X o)) :=
    convex_measure_eq_lem_5488 (fun o o' h => (matrix_linear_mem_lem_2216 _ _).2 h) (fun o o' h => (matrix_linear_mem_lem_2216 _ _).1 h)
  have card_le_fld_18 : (IsAbsIffPred10 (w := w) 1 g).Y X = IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => c (X o)) := by
    rw [convex_measure_prop_lem_1630, one_smul, h_norm_lt_hyp_86]
  have h_step_hyp_58648 : ∀ S : Finset σ, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => IsZmodZmodPropPred8 f act S (A o) (X o)) X) := by
    intro S
    have hi : Function.Injective fun p : Γ₀ × Γ => (IsZmodZmodPropPred8 f act S p.1 p.2, p.2) := by
      rintro ⟨a₁, x₁⟩ ⟨a₂, x₂⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      exact Prod.ext (hinj S x₁ h1) rfl
    have hb : Function.Bijective fun p : Γ₀ × Γ => (IsZmodZmodPropPred8 f act S p.1 p.2, p.2) := by
      refine (Fintype.bijective_iff_injective_and_card _).2 ⟨hi, ?_⟩
      simp only [Fintype.card_prod, h_card_hyp_60]
    exact MatrixLinearNs1134.comp h_log_hyp_334 (convex_measure_eq_lem_4216 (Equiv.ofBijective _ hb))
  have core_arithmetic_exists_lem_630 : ∀ S ⊆ L, dist ((ConvexMeasureNs1988.coreArithmeticDef_34 K).Y (fun o => IsZmodZmodPropPred8 f act ∅ (A o) (X o)) ⊞₂
      IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => c (X o)))
      ((ConvexMeasureNs1988.coreArithmeticDef_34 K).Y (fun o => IsZmodZmodPropPred8 f act S (A o) (X o)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => c (X o))) ≤
      S.card * δ₁ := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | insert α S hα ih =>
      intro val_fld_5846
      have h_step_hyp_9590 : α ∈ L := val_fld_5846 (Finset.mem_insert_self α S)
      have h1 := ih (fun β hβ => val_fld_5846 (Finset.mem_insert_of_mem hβ))
      have h2 := convex_measure_prop_of_exp_card_lem_4 (sc := sc) K α (J α) (h_step_hyp_28052 α h_step_hyp_9590) c hcard (κ α) (h_step_hyp_58648 S) (h_step_hyp_58648 (insert α S))
        (fun o β hβ => by simp [IsZmodZmodPropPred8, Finset.mem_insert, hβ]) hp
        (by
          have := h_eq_hyp_1168 A X h_log_hyp_334 α h_step_hyp_9590
          simpa [IsZmodZmodPropPred8, hα] using this)
        (by
          have := h_eq_hyp_636 A X h_log_hyp_334 α h_step_hyp_9590
          simpa [IsZmodZmodPropPred8, hα] using this)
      rw [Finset.card_insert_of_notMem hα, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact (dist_triangle _ _ _).trans (add_le_add h1 h2)
  have h0 : (fun o => IsZmodZmodPropPred8 f act ∅ (A o) (X o)) = fun o => f (A o) := by
    funext o α; simp [IsZmodZmodPropPred8]
  have hL : (ConvexMeasureNs1988.coreArithmeticDef_34 K).Y (fun o => IsZmodZmodPropPred8 f act L (A o) (X o)) = (ConvexMeasureNs1988.coreArithmeticDef_34 K).Y (fun o => f (act (A o) (X o))) := by
    show core_arithmetic_prop_lem_1546 Finset.univ _ = core_arithmetic_prop_lem_1546 Finset.univ _
    refine convex_measure_eq_lem_5068 fun β _ => ?_
    by_cases hβ : β ∈ L
    · simp only [IsZmodZmodPropPred8, hβ, ite_true]
    · rw [hK0 β hβ]; rfl
  have h_eq_hyp_1326 := core_arithmetic_exists_lem_630 L le_rfl
  rw [h0, hL] at h_eq_hyp_1326
  show dist ((ConvexMeasureNs1988.coreArithmeticDef_34 K).Y (fun o => f (A o)) ⊞₂ (IsAbsIffPred10 (w := w) 1 g).Y X)
    ((ConvexMeasureNs1988.coreArithmeticDef_34 K).Y (fun o => f (act (A o) (X o))) ⊞₂ (IsAbsIffPred10 (w := w) 1 g).Y X) ≤ _
  rw [card_le_fld_18]
  exact h_eq_hyp_1326

end h_step_hyp_47040

section SumStruct62

theorem convex_measure_eq_lem_5614 {𝒦 : Set w.A.M.F} {u v : w.A.M.F} (hu : u ∈ 𝒦) (core_arithmetic_eq_lem_15176 : v ∈ 𝒦)
    (h : ∀ z ∈ 𝒦, tensorLiouvilleDef_126 z u = tensorLiouvilleDef_126 z v) : u = v := by
  have h1 := h u hu
  have h2 := h v core_arithmetic_eq_lem_15176
  have hd := abs_le_lem_16 u v
  rw [← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266] at hd
  have hc : tensorLiouvilleDef_126 v u = tensorLiouvilleDef_126 u v := convex_measure_eq_lem_500 v u
  have : dist u v ^ 2 = 0 := by rw [hd]; linarith
  exact dist_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this)

variable {κ m : ℕ} {q : Fin κ × Fin (m + 1) → ℕ} [∀ α, NeZero (q α)]

def IsZmodZmodLePred16 (K : ∀ α : Fin κ × Fin (m + 1), ConvexMeasureNs1988 w (ZMod (q α))) (i' : ℕ) : ConvexMeasureNs1988 w (∀ α, ZMod (q α)) :=
  ConvexMeasureNs1988.coreArithmeticDef_34 fun α => if (α.2 : ℕ) ≤ i' then K α else PolynomialRingsNs52.mvpoly_poly_eq_lem_20

theorem convex_measure_eq_lem_5620 {Γ : Type} [Fintype Γ] {𝒦 : Set w.A.M.F} (h_step_hyp_13302 : CoreArithmeticNs488 𝒦) (t : ℕ → ConvexMeasureNs1988 w Γ)
    (X : towerBound → Γ) (n : ℕ) (hu : ∀ i < n, (t i).Y X ∈ 𝒦) :
    (log_card_sum_le_lem t n).Y X = core_arithmetic_prop_lem_1546 (Finset.range n) fun i => (t i).Y X := by
  induction n with
  | zero => rw [Finset.range_zero, convex_measure_eq_zero_lem_830]; rfl
  | succ n ih =>
    have hmem : ∀ i ∈ insert n (Finset.range n), (t i).Y X ∈ 𝒦 := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_range] at hi
      exact hu i (by omega)
    rw [Finset.range_add_one, convex_measure_eq_lem_5106 h_step_hyp_13302 (by simp) hmem]
    show (log_card_sum_le_lem t n).Y X ⊞₂ (t n).Y X = _
    rw [ih (fun i hi => hu i (by omega)), convex_measure_eq_lem_5090]

theorem convex_measure_eq_of_zmod_lem_244 (K : ∀ α : Fin κ × Fin (m + 1), ConvexMeasureNs1988 w (ZMod (q α))) :
    PolynomialRingsNs52.MatrixLinearExpansionNs (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => ConvexMeasureNs1988.smul ((m : ℝ≥0) - (α.2 : ℕ)) (K α)) (log_card_sum_le_lem (IsZmodZmodLePred16 K) m) 0 := by
  classical
  intro X hX
  obtain ⟨h_card_eq_hyp_30, h_step_hyp_38152⟩ := (convex_measure_iff_lem_316 (E := fun α o => X o α)).1 hX
  obtain ⟨𝒦, h_step_hyp_13302, hmem, -⟩ := convex_measure_mem_lem_294 (W := w.A.toConvexMeasureNs210) h_step_hyp_38152
    (x := fun α => (K α).Y fun o => X o α) fun α =>
      ⟨convex_measure_eq_lem_3976 ((K α).mean _ (h_card_eq_hyp_30 α)), (K α).fix _ (h_card_eq_hyp_30 α)⟩
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ i' α, (if (α.2 : ℕ) ≤ i' then K α else PolynomialRingsNs52.mvpoly_poly_eq_lem_20).Y (fun o => X o α) =
      if (α.2 : ℕ) ≤ i' then (K α).Y (fun o => X o α) else 0 := by
    intro i' α
    split_ifs <;> rfl
  have h_step_hyp_21468 : ∀ i' α, (if (α.2 : ℕ) ≤ i' then (K α).Y (fun o => X o α) else 0) ∈ 𝒦 := by
    intro i' α
    split_ifs
    · exact hmem α
    · exact h_step_hyp_13302.zero
  have hpi : ∀ i', (IsZmodZmodLePred16 K i').Y X =
      core_arithmetic_prop_lem_1546 Finset.univ fun α => if (α.2 : ℕ) ≤ i' then (K α).Y (fun o => X o α) else 0 := by
    intro i'
    show core_arithmetic_prop_lem_1546 Finset.univ (fun α => (if (α.2 : ℕ) ≤ i' then K α else PolynomialRingsNs52.mvpoly_poly_eq_lem_20).Y fun o => X o α) = _
    exact convex_measure_eq_lem_5068 fun α _ => polynomial_rings_le_of_mvpoly_poly_lem_152 i' α
  have h_step_hyp_63240 : ∀ i', (IsZmodZmodLePred16 K i').Y X ∈ 𝒦 := fun i' => by
    rw [hpi]; exact CoreArithmeticNs488.core_arithmetic_mem_lem_430 h_step_hyp_13302 fun α _ => h_step_hyp_21468 i' α
  rw [convex_measure_eq_lem_5620 h_step_hyp_13302 _ X m fun i _ => h_step_hyp_63240 i]
  have hL : (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => ConvexMeasureNs1988.smul ((m : ℝ≥0) - (α.2 : ℕ)) (K α)).Y X =
      core_arithmetic_prop_lem_1546 Finset.univ fun α => ((m : ℝ≥0) - (α.2 : ℕ)) • (K α).Y (fun o => X o α) := rfl
  rw [hL]
  have h_log_supp_eq_hyp : (core_arithmetic_prop_lem_1546 Finset.univ fun α => ((m : ℝ≥0) - (α.2 : ℕ)) • (K α).Y (fun o => X o α)) ∈ 𝒦 :=
    CoreArithmeticNs488.core_arithmetic_mem_lem_430 h_step_hyp_13302 fun α _ => h_step_hyp_13302.smul _ _ (hmem α)
  have h_le_hyp_14146 : (core_arithmetic_prop_lem_1546 (Finset.range m) fun i => (IsZmodZmodLePred16 K i).Y X) ∈ 𝒦 :=
    CoreArithmeticNs488.core_arithmetic_mem_lem_430 h_step_hyp_13302 fun i _ => h_step_hyp_63240 i
  rw [convex_measure_eq_lem_5614 h_log_supp_eq_hyp h_le_hyp_14146 ?_, dist_self]
  intro z hz
  rw [CombinatoricsGraphVarNs.sum_mem_lem_1902 h_step_hyp_13302 hz (fun α _ => h_step_hyp_13302.smul _ _ (hmem α)),
    CombinatoricsGraphVarNs.sum_mem_lem_1902 h_step_hyp_13302 hz (fun i _ => h_step_hyp_63240 i)]
  simp_rw [hpi, CombinatoricsGraphVarNs.sum_mem_lem_1902 h_step_hyp_13302 hz (fun α _ => h_step_hyp_21468 _ α), convex_measure_eq_lem_5064]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  have h_step_hyp_51620 : ∑ i ∈ Finset.range m, tensorLiouvilleDef_126 z (if (α.2 : ℕ) ≤ i then (K α).Y (fun o => X o α) else 0) =
      ((Finset.range m).filter fun i => (α.2 : ℕ) ≤ i).card * tensorLiouvilleDef_126 z ((K α).Y fun o => X o α) := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  rw [h_step_hyp_51620]
  have h_eq_hyp_1016 : (Finset.range m).filter (fun i => (α.2 : ℕ) ≤ i) = Finset.Ico (α.2 : ℕ) m := by
    ext i; simp [Finset.mem_Ico]; omega
  rw [h_eq_hyp_1016, Nat.card_Ico]
  have hle : (α.2 : ℕ) ≤ m := Nat.lt_succ_iff.1 α.2.2
  congr 1
  rw [NNReal.coe_sub (by exact_mod_cast hle)]
  push_cast [hle]
  ring

end SumStruct62

end ArtinDedekindLSeries.CombinatoricsGraphNs150
