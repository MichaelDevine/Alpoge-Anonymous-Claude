import Proofs.WittSubspace.AllDegreesFormAbstractWittSubspace1002Part2
import Proofs.WittSubspace.AllDegreesFormPeriodicWittSubspaceLe

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40)

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} {X : MatrixLinearNs850 m Ω κ}

def IsAbsEqPred40 (O : WittSubspaceStruct198 X) (v : WittSubspaceAbstractNs p) (j : ℕ) (y : Ω.F) : Prop :=
  X.Over {N | MatrixLinearNs2552 1 0 N} y ∧
    (y ⊞₂ X.ζ (mvpolyPolyDef_42 (convexMeasureDef_40 0) (m + 1 - j))) ⊞₂ X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0)) =
        O.pt ((p : WittSubspaceNs46 p) ^ (m + 1 - j) • v) ⊞₂ X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0))

def IsCoreArithmeticEqPred504 (g : MatrixLinearNs806 p m) (i : ℕ) : Prop := ∀ l, g.1 (convexMeasureDef_40 l) = convexMeasureDef_40 (Equiv.swap 0 i l)

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40)

def WittSubspaceStruct130 : Prop := ∀ (L : Type) [CoreArithmeticExtendNs4 L] (x y : FilteredRingGrading L), MatrixLinearExpansionNs x y 0 → x = y

def MatrixLinearNs2446 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (κ : ℝ)
    (X : MatrixLinearNs850 m Ω κ) (x y : Ω.F) (k : ℕ) (c : ℝ),
  k ≤ m + 1 → X.Over {N | MatrixLinearNs2552 1 0 N} x → X.Over {N | MatrixLinearNs2552 1 0 N} y →
  MatrixLinearExpansionNs ((x ⊞₂ X.ζ (mvpolyPolyDef_42 (convexMeasureDef_40 0) k)) ⊞₂ X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0)))
      ((y ⊞₂ X.ζ (mvpolyPolyDef_42 (convexMeasureDef_40 0) k)) ⊞₂ X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0))) c → MatrixLinearExpansionNs x y c

def IsPrimeEqPred78 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (κ : ℝ)
    (X : MatrixLinearNs850 m Ω κ) (𝒩 : Set (CoreArithmeticNs3798 p m)) (x : ℕ → Ω.F) (y : Ω.F),
  (∀ D, X.Over 𝒩 (x D)) → IsPrimeEventuallyPred8 p x y → X.Over 𝒩 y

def IsPrimeExistsPred42 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (w : WittSubspaceAbstractNs p), w 0 = 0 →
  ∃ u : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p), (∀ l ∈ u, l.1 0 = 0) ∧ (wittTeichmullerDef_2 u).IsAbsEqPred2 (m + 1) w

def CoreArithmeticNs1758 : Prop := CoreArithmeticNs2248 → IsPrimeExistsPred42 → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ)
    (Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (κ : ℝ) (X : MatrixLinearNs850 m Ω κ) (O : WittSubspaceStruct198 X) (w w' : WittSubspaceAbstractNs p),
  w 0 = 0 → w' 0 = 0 → w.IsAbsEqPred2 (m + 1) w' → O.pt w = O.pt w'

def ArtinGaloisNs2108 : Prop := CoreArithmeticNs2248 → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (κ : ℝ)
    (X : MatrixLinearNs850 m Ω κ) (O : WittSubspaceStruct198 X) (a : IsSubmoduleIffPred42 p m) (j : ℕ),
  a 0 = 0 → IsPrimeIffPred22 a → j ≤ m + 1 → IsAbsEqPred40 O (mvpolyPolyMvpolyDef_18 a) j (X.ζ (mvpolyPolyDef_42 a j))

def MatrixLinearNs542 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (κ : ℝ)
    (X : MatrixLinearNs850 m Ω κ) (O : WittSubspaceStruct198 X) (g : MatrixLinearNs806 p m) (v : WittSubspaceAbstractNs p) (j : ℕ) (y : Ω.F),
  v 0 = 0 → g.1 (convexMeasureDef_40 0) = convexMeasureDef_40 0 → matrix_linear_eq_lem_120 g (hyp 1 0) = hyp 1 0 → IsAbsEqPred40 O v j y →
      IsAbsEqPred40 O (wittSubspaceDef_1040 g v) j (X.a g • y)

def IsWittTeichmullerPrimeExistsPred4 : Prop := CoreArithmeticNs2248 → MatrixLinearNs2446 → IsPrimeEqPred78 → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ)
    (Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (κ : ℝ) (X : MatrixLinearNs850 m Ω κ) (O : WittSubspaceStruct198 X) (a : ℕ) (t : (AlgClosureLoc6 p)ˣ)
  (v : WittSubspaceAbstractNs p) (j : ℕ) (y : Ω.F), a ≠ 0 → v 0 = 0 → j ≤ m + 1 → IsAbsEqPred40 O v j y →
  ∃ y', IsAbsEqPred40 O (v.update a (WittVector.teichmuller p (t : AlgClosureLoc6 p) * v a)) j y' ∧
    IsPrimeEventuallyPred8 p (fun D => convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D (wittSubspaceDef_788 D t)) • y) y'

def MatrixLinearNs2422 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (κ : ℝ)
    (X : MatrixLinearNs850 m Ω κ) (g : MatrixLinearNs806 p m) (i : ℕ) (a : IsSubmoduleIffPred42 p m) (j : ℕ),
  a 0 = 0 → a i = 0 → IsCoreArithmeticEqPred504 g i → X.a g • X.ζ (mvpolyPolyDef_42 a j) = X.ζ (mvpolyPolyDef_42 a j)

def IsPrimeEqPred4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (g s : MatrixLinearNs806 p m) (i : ℕ), IsCoreArithmeticEqPred504 s i →
    g.1 (convexMeasureDef_40 0) = convexMeasureDef_40 0 →
  g.1 (convexMeasureDef_40 i) = convexMeasureDef_40 i → matrix_linear_eq_lem_120 g (hyp 1 0) = hyp 1 0 → matrix_linear_eq_lem_120 g (hyp 1 i) = hyp 1 i → s * g = g * s

def MatrixLinearNs276 : Prop := CoreArithmeticNs2248 → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (κ : ℝ)
    (X : MatrixLinearNs850 m Ω κ) (s : MatrixLinearNs806 p m) (i a : ℕ) (t : (AlgClosureLoc6 p)ˣ) (y y' : Ω.F),
  IsCoreArithmeticEqPred504 s i → a ≠ 0 → a ≠ i → X.a s • y = y →
  IsPrimeEventuallyPred8 p (fun D => convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D (wittSubspaceDef_788 D t)) • y) y' → X.a s • y' = y'

def WittSubspaceNs1132 : Prop := WittSubspaceWittNs8 → WittSubspaceNs544 →
    ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (F : Finset ℕ)
  (C : Set (WittSubspaceAbstractNs p)),
  (∀ a : IsSubmoduleIffPred42 p m, IsPrimeIffPred22 a → (∀ f ∈ F, a f = 0) → mvpolyPolyMvpolyDef_18 a ∈ C) →
  (∀ v v' : WittSubspaceAbstractNs p, v ∈ C → (∀ f ∈ F, v f = 0) → (∀ f ∈ F, v' f = 0) → v.IsAbsEqPred2 (m + 1) v' →
      v' ∈ C) →
  (∀ (g : MatrixLinearNs806 p m) (v : WittSubspaceAbstractNs p), v ∈ C → (∀ f ∈ F, v f = 0) →
    (∀ f ∈ F, g.1 (convexMeasureDef_40 f) = convexMeasureDef_40 f ∧ matrix_linear_eq_lem_120 g (hyp 1 f) = hyp 1 f) → wittSubspaceDef_1040 g v ∈ C) →
  (∀ (a : ℕ) (t : (AlgClosureLoc6 p)ˣ) (v : WittSubspaceAbstractNs p), v ∈ C → (∀ f ∈ F, v f = 0) → a ∉ F →
    v.update a (WittVector.teichmuller p (t : AlgClosureLoc6 p) * v a) ∈ C) →
  ∀ v : WittSubspaceAbstractNs p, v.IsWittSubspaceExistsPred4 → (∀ f ∈ F, v f = 0) → v ∈ C

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12

end

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12

def WittSubspaceNs710 : Prop := IsWittTeichmullerPrimeExistsPred2 → IsPrimeExistsPred42

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40)

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private theorem core_arithmetic_eq_zero_lem_256 {v : WittSubspaceAbstractNs p} {l : ℕ} (c : WittSubspaceNs46 p) (h : v l = 0) :
    (c • v) l = 0 := by
  rw [Finsupp.smul_apply, h, _root_.smul_zero]

private theorem witt_subspace_eq_lem_1050 {v v' : WittSubspaceAbstractNs p} {n : ℕ} (c : WittSubspaceNs46 p) (h : v.IsAbsEqPred2 n v') :
    (c • v).IsAbsEqPred2 n (c • v') :=
  fun l => by
    rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub]
    exact Dvd.dvd.mul_left (h l) c

private theorem supp_eq_zero_lem (v : WittSubspaceAbstractNs p) : v (v.support.sup id + 1) = 0 := by
  by_contra h
  exact Nat.not_succ_le_self _ (Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 h))

theorem core_arithmetic_prop_lem_1632 (digits : IsWittTeichmullerPrimeExistsPred2) (zero : WittSubspaceStruct130) (cancel : MatrixLinearNs2446)
    (h_step_hyp_27088 : IsPrimeEqPred78)
    (IsCombinatoricsGraphIffPred16 : WittSubspaceNs710) (polynomial_rings_eq_lem_5784 : CoreArithmeticNs1758) (base : ArtinGaloisNs2108) (move : MatrixLinearNs542) (convexMeasureDef_208 : IsWittTeichmullerPrimeExistsPred4)
    (prod_exists_lem_32 : MatrixLinearNs2422) (h_step_hyp_26170 : IsPrimeEqPred4) (expSumIntegralDef : MatrixLinearNs276) (coreArithmeticDef_120 : WittSubspaceNs1132) :
        IsMatrixEqPred2 := by
  intro lim primeSpectrumIdealPrimeSpectrumDef_10 linear_recurrence_eq_zero_of_submodule_matrix_lem_4 p _ m Ω κ X _ ⟨O⟩
  have uniq : ∀ v j y y', IsAbsEqPred40 O v j y → IsAbsEqPred40 O v j y' → y = y' := fun v j y y' hy hy' =>
    zero _ y y' (cancel p m Ω κ X y y' (m + 1 - j) 0 (Nat.sub_le _ _) hy.1 hy'.1
      (by rw [hy.2, hy'.2]; exact MatrixLinearExpansionNs.core_arithmetic_eq_lem_114 _ le_rfl))
  let line : WittSubspaceAbstractNs p → ℕ → Ω.F := fun v j => @Classical.epsilon Ω.F ⟨0⟩ (IsAbsEqPred40 O v j)
  have zmod_ne_lem_42 : ∀ {v j y}, IsAbsEqPred40 O v j y → line v j = y := fun {v j y} hy =>
    uniq v j _ y (@Classical.epsilon_spec Ω.F (IsAbsEqPred40 O v j) ⟨y, hy⟩) hy
  have h_step_hyp_3254 : ∀ v v' j, v 0 = 0 → v' 0 = 0 → v.IsAbsEqPred2 (m + 1) v' →
      O.pt ((p : WittSubspaceNs46 p) ^ (m + 1 - j) • v) = O.pt ((p : WittSubspaceNs46 p) ^ (m + 1 - j) • v') :=
          fun v v' j h0 h_deriv_hyp_28 hc =>
    polynomial_rings_eq_lem_5784 lim (IsCombinatoricsGraphIffPred16 digits) p m Ω κ X O _ _ (core_arithmetic_eq_zero_lem_256 _ h0) (core_arithmetic_eq_zero_lem_256 _ h_deriv_hyp_28)
            (witt_subspace_eq_lem_1050 _ hc)
  let C : ℕ → Set (WittSubspaceAbstractNs p) := fun i =>
      {v | v 0 = 0 → v i = 0 → ∀ j ≤ m + 1, ∃ y, IsAbsEqPred40 O v j y ∧
    ∀ s : MatrixLinearNs806 p m, IsCoreArithmeticEqPred504 s i → X.a s • y = y}
  have h_step_hyp_26798 : ∀ i (v : WittSubspaceAbstractNs p), v.IsWittSubspaceExistsPred4 → v 0 = 0 → v i = 0 → v ∈ C i := by
    intro i v hu h0 hi
    have artinGaloisDef_144 : (0 : ℕ) ∈ ({0, i} : Finset ℕ) := by simp
    have IsNcardAbsEqZeroPred : i ∈ ({0, i} : Finset ℕ) := by simp
    refine coreArithmeticDef_120 primeSpectrumIdealPrimeSpectrumDef_10 linear_recurrence_eq_zero_of_submodule_matrix_lem_4 p m {0, i} (C i) ?_ ?_ ?_ ?_ v hu ?_
    · intro a ha hF _ _ j hj
      exact ⟨X.ζ (mvpolyPolyDef_42 a j), base lim p m Ω κ X O a j (hF 0 artinGaloisDef_144) ha hj,
        fun s hs => prod_exists_lem_32 p m Ω κ X s i a j (hF 0 artinGaloisDef_144) (hF i IsNcardAbsEqZeroPred) hs⟩
    · intro v v' core_arithmetic_eq_lem_15176 h_step_hyp_31844 h_step_hyp_5088 hc _ _ j hj
      obtain ⟨y, hy, hs⟩ := core_arithmetic_eq_lem_15176 (h_step_hyp_31844 0 artinGaloisDef_144) (h_step_hyp_31844 i IsNcardAbsEqZeroPred) j hj
      exact ⟨y, ⟨hy.1, by rw [hy.2, h_step_hyp_3254 v v' j (h_step_hyp_31844 0 artinGaloisDef_144) (h_step_hyp_5088 0 artinGaloisDef_144) hc]⟩, hs⟩
    · intro g v core_arithmetic_eq_lem_15176 h_step_hyp_31844 hg _ _ j hj
      obtain ⟨y, hy, hs⟩ := core_arithmetic_eq_lem_15176 (h_step_hyp_31844 0 artinGaloisDef_144) (h_step_hyp_31844 i IsNcardAbsEqZeroPred) j hj
      refine ⟨X.a g • y, move p m Ω κ X O g v j y (h_step_hyp_31844 0 artinGaloisDef_144) (hg 0 artinGaloisDef_144).1 (hg 0 artinGaloisDef_144).2 hy,
          fun s hs' => ?_⟩
      rw [← mul_smul, ← map_mul, h_step_hyp_26170 p m g s i hs' (hg 0 artinGaloisDef_144).1 (hg i IsNcardAbsEqZeroPred).1 (hg 0 artinGaloisDef_144).2 (hg i IsNcardAbsEqZeroPred).2,
          map_mul,
        mul_smul, hs s hs']
    · intro a t v core_arithmetic_eq_lem_15176 h_step_hyp_31844 ha _ _ j hj
      obtain ⟨y, hy, hs⟩ := core_arithmetic_eq_lem_15176 (h_step_hyp_31844 0 artinGaloisDef_144) (h_step_hyp_31844 i IsNcardAbsEqZeroPred) j hj
      have ha0 : a ≠ 0 := fun e => ha (e ▸ artinGaloisDef_144)
      have hai : a ≠ i := fun e => ha (e ▸ IsNcardAbsEqZeroPred)
      obtain ⟨y', hy', ht⟩ := convexMeasureDef_208 lim cancel h_step_hyp_27088 p m Ω κ X O a t v j y ha0 (h_step_hyp_31844 0 artinGaloisDef_144) hj hy
      exact ⟨y', hy', fun s hs' => expSumIntegralDef lim p m Ω κ X s i a t y y' hs' ha0 hai (hs s hs') ht⟩
    · intro f hf
      rcases Finset.mem_insert.1 hf with rfl | hf
      · exact h0
      · rw [Finset.mem_singleton.1 hf]; exact hi
  have good : ∀ v j, v 0 = 0 → v.IsWittSubspaceExistsPred4 → j ≤ m + 1 → IsAbsEqPred40 O v j (line v j) := by
    intro v j h0 hu hj
    obtain ⟨y, hy, -⟩ := h_step_hyp_26798 _ v hu h0 (supp_eq_zero_lem v) h0 (supp_eq_zero_lem v) j hj
    rw [zmod_ne_lem_42 hy]
    exact hy
  refine ⟨{
    toWittSubspaceStruct198 := O
    line := line
    congr := ?_
    int := ?_
    prop_fld_1620 := ?_
    prop_fld_534 := ?_
    swap := ?_
    abs_eq_zero_fld := ?_
    matrix_linear_exists_of_matrix_lem_30 := ?_ }⟩
  · intro v v' j h0 h_deriv_hyp_28 hu hj hc
    have hg := good v j h0 hu hj
    exact (zmod_ne_lem_42 (y := line v j) ⟨hg.1, by rw [hg.2, h_step_hyp_3254 v v' j h0 h_deriv_hyp_28 hc]⟩).symm
  · intro a j h0 ha hj
    exact zmod_ne_lem_42 (base lim p m Ω κ X O a j h0 ha hj)
  · intro g v j h0 hu hj hg0 hgh
    exact (zmod_ne_lem_42 (move p m Ω κ X O g v j _ h0 hg0 hgh (good v j h0 hu hj))).symm
  · intro a t v j ha h0 hu hj
    obtain ⟨y', hy', ht⟩ := convexMeasureDef_208 lim cancel h_step_hyp_27088 p m Ω κ X O a t v j _ ha h0 hj
        (good v j h0 hu hj)
    rw [zmod_ne_lem_42 hy']
    exact ht
  · intro g i v j h0 hi hu hj hg
    obtain ⟨y, hy, hs⟩ := h_step_hyp_26798 i v hu h0 hi h0 hi j hj
    rw [zmod_ne_lem_42 hy]
    exact hs g hg
  · intro v j h0 hu hj
    exact (good v j h0 hu hj).1
  · intro v j h0 hu hj
    exact (good v j h0 hu hj).2

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650

theorem core_arithmetic_eq_lem_9050 : WittSubspaceStruct130 := by
  intro L _ x y h
  obtain ⟨hxy, hyx⟩ := h
  ext a
  have h₁ := hxy a
  have h₂ := hyx a
  rw [sub_zero] at h₁ h₂
  exact le_antisymm h₁ h₂

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40)

namespace MatrixLinearNs2446

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} {X : MatrixLinearNs850 m Ω κ}

theorem abs_eq_lem_1440 {N : CoreArithmeticNs3798 p m} (h : MatrixLinearNs2552 1 0 N) : WittSubspaceNs908 (Finsupp.single 0 1) N := by
  rcases h with ⟨-, le⟩ | ⟨-, mem⟩
  · simpa using MatrixLinearLatticeNs.supp_eq_lem_22 (N' := ⊥) le bot_le 1
  · have line : coreArithmeticDef_62 (convexMeasureDef_40 0) ≤ N := (Submodule.span_singleton_le_iff_mem _ _).2 mem
    have split : N = hyp 1 0 ⊓ N ⊔ coreArithmeticDef_62 (convexMeasureDef_40 0) := by
      rw [sup_comm, ← sup_inf_assoc_of_le _ line,
          (MatrixLinearLatticeNs.matrix_linear_eq_lem_11624 (p := p) (m := m) 0).sup_eq_top,
        top_inf_eq]
    rw [split]
    exact MatrixLinearLatticeNs.supp_eq_lem_22 inf_le_left le_rfl 1

theorem matrix_linear_eq_of_abs_lem_10 {x : Ω.F} (hx : X.Over {N | MatrixLinearNs2552 1 0 N} x) : (X.matrixLinearDef_216 0).WittSubspacePointsNs4 x := by
  have polynomial_rings_prop_lem_2038 := hx Ω (CoreArithmeticNs170.Hom.polynomial_rings_eq_lem_6 Ω.toCoreArithmeticNs170) (ConvexMeasureNs826.ConvexMeasureNs748.polynomial_rings_eq_lem_6 Ω) (X.matrixLinearDef_216 0) fun N hN =>
    X.sum_mem_lem_1840 hN.abs_eq_lem_368 (abs_eq_lem_1440 hN)
  have statement_type_bridge : artin_galois_eq_lem_1890 (ConvexMeasureNs826.ConvexMeasureNs748.polynomial_rings_eq_lem_6 Ω) x = x := FilteredRingGrading.ext rfl
  rwa [statement_type_bridge] at polynomial_rings_prop_lem_2038

theorem matrix_linear_eq_lem_9316 (k : ℕ) : (X.matrixLinearDef_216 0).WittSubspacePointsNs4 (X.ζ (mvpolyPolyDef_42 (convexMeasureDef_40 0) k)) := by
  have IsMvpolyPolySuppLePred16 := MatrixLinearLatticeNs.supp_eq_lem_22 (p := p) (m := m) (N := ⊥) bot_le
      (MatrixLinearLatticeNs.submodule_disjoint_le_lem_2 (convexMeasureDef_40 0) k) 1
  rw [bot_sup_eq] at IsMvpolyPolySuppLePred16
  exact X.sum_mem_lem_1840 (.inl (submodule_eq_lem_286 _ _)) IsMvpolyPolySuppLePred16

end MatrixLinearNs2446

open MatrixLinearNs2446 in
theorem matrix_linear_eq_lem_4322 : MatrixLinearNs2446 := by
  intro p _ m Ω κ X x y k c hk hx hy h
  have hz : FilteredRingGrading.ConvexMeasureShiftNs (X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0))) (X.matrixLinearDef_216 0).deriv_norm_integral_le_lem_2 := X.matrix_linear_eq_lem_11110 0 ▸ (X.matrixLinearDef_216 0).matrix_linear_eq_lem_3368
  have prop_fld_936 := (X.matrixLinearDef_216 0).matrix_linear_eq_lem_3368.convex_measure_eq_lem_6714 (matrix_linear_eq_of_abs_lem_10 hx) (matrix_linear_eq_lem_9316 k)
  have prop_fld_1750 := (X.matrixLinearDef_216 0).matrix_linear_eq_lem_3368.convex_measure_eq_lem_6714 (matrix_linear_eq_of_abs_lem_10 hy) (matrix_linear_eq_lem_9316 k)
  rw [X.matrix_linear_eq_lem_11110 0] at prop_fld_936 prop_fld_1750
  have sum_ne_zero_of_abs_lem := h.witt_subspace_prop_lem_2 hz prop_fld_936 prop_fld_1750
  have sup : (⊥ : CoreArithmeticNs3798 p m) ⊔ mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem 1 0) k = mvpolyPolyDef_42 (convexMeasureDef_40 0) k := bot_sup_eq _
  rw [← sup] at sum_ne_zero_of_abs_lem
  have h_submodule_eq_zero_hyp := MatrixLinearNs850.matrix_linear_prop_lem_444 (g := 1) (l := 0) hk Submodule.fg_bot bot_le hx hy sum_ne_zero_of_abs_lem
  simpa [X.witt_subspace_eq_of_mvpoly_poly_lem_350.bot, convex_measure_eq_lem_2852] using h_submodule_eq_zero_hyp

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12

end

section

open Filter Topology
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

private theorem core_arithmetic_prop_lem_1700 (n : ConvexMeasureCellNs8 M) {ι : Type} (S : ι → M.Sub Unit)
    (h : ∀ i, n.ConvexMeasureShiftNs2 (S i)) :
    n.ConvexMeasureShiftNs2 (⨅ i, S i) := by
  obtain ⟨C, -, -, polynomial_rings_prop_lem_2038⟩ := n.convex_measure_eq_lem_7418
  refine (polynomial_rings_prop_lem_2038 _).1 (measurable_eq_lem_234 fun E _ => ?_)
  refine le_iInf fun i => (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_2282 _ (iInf_le S i)).trans ?_
  exact convex_measure_eq_lem_5656 ((polynomial_rings_prop_lem_2038 (S i)).2 (h i)) _

private theorem core_arithmetic_eq_of_tendsto_lem_12 {L : Type} [CoreArithmeticExtendNs4 L] (z : ℕ → FilteredRingGrading L) (w : FilteredRingGrading L) (e : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0)) (sum_ne_zero_of_abs_lem : ∀ D, MatrixLinearExpansionNs (z D) w (e D)) (a : ℝ) :
    w.step a = ⨅ D, (z D).step (a - e D) := by
  refine le_antisymm (le_iInf fun D => (sum_ne_zero_of_abs_lem D).2 a) ?_
  rw [w.left a]
  refine le_iInf₂ fun b hb => ?_
  obtain ⟨D, hD⟩ := (he.eventually (gt_mem_nhds (half_pos (sub_pos.2 (Set.mem_Iio.1 hb))))).exists
  refine (iInf_le _ D).trans (((sum_ne_zero_of_abs_lem D).1 (a - e D)).trans (w.anti ?_))
  linarith

private theorem core_arithmetic_prop_lem_3790 {p : ℕ} (hp : 1 < p) (n : ConvexMeasureCellNs8 M) {z : ℕ → M.F} {w : M.F}
    (hz : ∀ D, n.WittSubspacePointsNs4 (z D)) (lim : IsPrimeEventuallyPred8 p z w) : n.WittSubspacePointsNs4 w := by
  obtain ⟨c, hc⟩ := lim
  obtain ⟨D₀, h_eq_hyp_3386⟩ := eventually_atTop.1 hc
  have pos : (1 : ℝ) < p := by exact_mod_cast hp
  have he : Tendsto (fun D : ℕ => |c| / (p : ℝ) ^ (D + D₀)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt pos).comp
        (tendsto_add_atTop_nat D₀))
  have sum_ne_zero_of_abs_lem : ∀ D, MatrixLinearExpansionNs (z (D + D₀)) w (|c| / (p : ℝ) ^ (D + D₀)) := fun D =>
    (h_eq_hyp_3386 _ (Nat.le_add_left D₀ D)).mono (div_le_div_of_nonneg_right (le_abs_self c) (by positivity))
  intro a
  rw [core_arithmetic_eq_of_tendsto_lem_12 (fun D => z (D + D₀)) w _ he sum_ne_zero_of_abs_lem a]
  exact core_arithmetic_prop_lem_1700 n _ fun D => hz (D + D₀) _

theorem core_arithmetic_eq_lem_19052 : IsPrimeEqPred78 := by
  intro p _ m Ω κ X 𝒩 x y hx lim M Φ h n hn
  obtain ⟨c, hc⟩ := lim
  exact core_arithmetic_prop_lem_3790 (Fact.out : p.Prime).one_lt n (fun D => hx D M Φ h n hn)
    ⟨c, hc.mono fun D hD => (convex_measure_iff_lem_46 h).2 hD⟩

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12

end

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs702
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 convexMeasureDef_40)

namespace WittSubspaceNs710

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem witt_subspace_eq_lem_3328 (u v : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) : wittTeichmullerDef_2 (u ++ v) = wittTeichmullerDef_2 u + wittTeichmullerDef_2 v := by
  simp [wittTeichmullerDef_2, List.map_append, List.sum_append]

theorem witt_subspace_eq_lem_2204 {ι : Type} (L : List ι) (f : ι → List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) :
    wittTeichmullerDef_2 (L.flatMap f) = (L.map fun i => wittTeichmullerDef_2 (f i)).sum := by
  induction L with
  | nil => simp [wittTeichmullerDef_2]
  | cons a L ih => simp [List.flatMap_cons, witt_subspace_eq_lem_3328, ih]

theorem zmod_eq_lem_126 (l c : ℕ) (hc : c < m + 1) :
    mvpolyPolyMvpolyDef_18 (Finsupp.single l ((p : ZMod (p ^ (m + 1))) ^ c) : IsSubmoduleIffPred42 p m) =
        Finsupp.single l ((p : WittSubspaceNs46 p) ^ c) := by
  have hlt : p ^ c < p ^ (m + 1) := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hc
  unfold mvpolyPolyMvpolyDef_18
  rw [Finsupp.mapRange_single, ← Nat.cast_pow, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.cast_pow]

def IsZmodLePred4 (l : ℕ) (t : ℕ → AlgClosureLoc6 p) (n : ℕ) : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p) :=
  (List.range n).map fun c => (Finsupp.single l ((p : ZMod (p ^ (m + 1))) ^ c), t c)

theorem witt_subspace_prop_lem_716 (l : ℕ) (t : ℕ → AlgClosureLoc6 p) (n : ℕ) (hn : n ≤ m + 1) :
    wittTeichmullerDef_2 (IsZmodLePred4 (m := m) l t n) =
      Finsupp.single l (∑ c ∈ Finset.range n,
          (p : WittSubspaceNs46 p) ^ c * WittVector.teichmuller p (t c)) := by
  induction n with
  | zero => simp [IsZmodLePred4, wittTeichmullerDef_2]
  | succ n ih =>
    have hlast := zmod_eq_lem_126 (p := p) (m := m) l n (by omega)
    rw [IsZmodLePred4, List.range_succ, List.map_append, witt_subspace_eq_lem_3328, ← IsZmodLePred4, ih (by omega),
      Finset.sum_range_succ, Finsupp.single_add]
    simp only [wittTeichmullerDef_2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hlast, Finsupp.smul_single, smul_eq_mul, mul_comm]

end WittSubspaceNs710

open WittSubspaceNs710 in
theorem supp_eq_lem_56 : WittSubspaceNs710 := by
  intro hD p _ m w hw0
  choose t ht using fun l => hD p (m + 1) (w l)
  refine ⟨w.support.toList.flatMap fun l => IsZmodLePred4 l (t l) (m + 1), ?_, ?_⟩
  · intro x hx
    simp only [List.mem_flatMap, Finset.mem_toList, Finsupp.mem_support_iff, IsZmodLePred4,
        List.mem_map,
      List.mem_range] at hx
    obtain ⟨l, hl, c, -, rfl⟩ := hx
    have h_ne_zero_hyp_608 : l ≠ 0 := fun h => hl (h ▸ hw0)
    simp [h_ne_zero_hyp_608]
  · intro l
    rw [witt_subspace_eq_lem_2204, Finset.sum_map_toList w.support fun i =>
        wittTeichmullerDef_2 (IsZmodLePred4 (m := m) i (t i) (m + 1))]
    simp only [witt_subspace_prop_lem_716 _ _ _ le_rfl, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq']
    split_ifs with h
    · rw [← neg_sub]; exact (dvd_neg).2 (ht l)
    · simp [Finsupp.notMem_support_iff.1 h]

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12

end
