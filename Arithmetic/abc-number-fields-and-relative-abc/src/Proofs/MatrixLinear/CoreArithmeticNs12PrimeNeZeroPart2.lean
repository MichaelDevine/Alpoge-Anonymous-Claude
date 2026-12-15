import Proofs.WittSubspace.CoreArithmeticNs12AbsEqPred40
import Proofs.WittSubspace.AllDegreesFormPeriodicWittSubspaceLe
import Proofs.WittSubspace.WittSubspaceNs702MatrixLinearNs892

section

open Filter
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40)

namespace MatrixLinearNs276

variable {p m : ℕ}

theorem prime_ne_zero_lem_2 {s : MatrixLinearNs806 p m} {i a : ℕ} (hs : IsCoreArithmeticEqPred504 s i) (ha0 : a ≠ 0) (hai : a ≠ i) : s.1 (convexMeasureDef_40 a) =
    convexMeasureDef_40 a := by
  rw [hs, Equiv.swap_apply_of_ne_of_ne ha0 hai]

variable [Fact p.Prime]

theorem matrix_linear_eq_lem_6308 {s : MatrixLinearNs806 p m} {i a : ℕ} (hs : IsCoreArithmeticEqPred504 s i) (ha0 : a ≠ 0) (hai : a ≠ i) :
    matrix_linear_eq_lem_120 s (hyp 1 a) = hyp 1 a := by
  have hsa : Equiv.swap 0 i a = a := Equiv.swap_apply_of_ne_of_ne ha0 hai
  have ne : ∀ l, l ≠ a → Equiv.swap 0 i l ≠ a := fun l hl h =>
    hl ((Equiv.swap 0 i).injective (h.trans hsa.symm))
  rw [matrix_linear_iff_lem_60, mul_one, hyp, hyp]
  congr 1
  ext v
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨Equiv.swap 0 i l, ne l hl, (hs l).symm⟩
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, ne l hl, ?_⟩
    change s.1 (convexMeasureDef_40 _) = convexMeasureDef_40 l
    rw [hs, Equiv.swap_apply_self]

variable {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ}

theorem matrix_linear_eq_lem_8176 (X : MatrixLinearNs850 m Ω κ) {s : MatrixLinearNs806 p m} {i a : ℕ} (hs : IsCoreArithmeticEqPred504 s i) (ha0 : a ≠ 0)
    (hai : a ≠ i) :
    X.coreArithmeticDef_2050 s (X.matrixLinearDef_216 a) = X.matrixLinearDef_216 a := by
  refine ConvexMeasureCellNs8.ext ?_ ?_
  · change X.act.convexMeasureDef_370 s (X.matrixLinearDef_216 a).up = (X.matrixLinearDef_216 a).up
    rw [X.matrix_linear_eq_lem_11110, X.zmod_eq_lem_226 s _ (.inl (Submodule.fg_span_singleton _)), coreArithmeticDef_62, submodule_eq_lem_10,
        Set.image_singleton,
      prime_ne_zero_lem_2 hs ha0 hai]
  · change X.act.convexMeasureDef_370 s (X.matrixLinearDef_216 a).deriv_norm_integral_le_lem_2 = (X.matrixLinearDef_216 a).deriv_norm_integral_le_lem_2
    rw [X.matrix_linear_mem_lem_578, X.zmod_eq_lem_226 s _ (.inr (MatrixLinearNs2354.matrix_linear_eq_lem_1352 a)), matrix_linear_eq_lem_6308 hs ha0 hai]

end MatrixLinearNs276

open MatrixLinearNs276 in
theorem matrix_linear_eq_lem_7086 : MatrixLinearNs276 := by
  intro h_ne_zero_hyp_354 p _ m Ω κ X s i a t y y' hs ha0 hai hy hT
  have comm : ∀ D, X.a s • convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D (wittSubspaceDef_788 D t)) • y =
      convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D (wittSubspaceDef_788 D t)) • y := fun D => by
    rw [smul_smul, X.matrix_linear_eq_lem_6324, matrix_linear_eq_lem_8176 X hs ha0 hai, mul_smul, hy]
  have hT' : IsPrimeEventuallyPred8 p (fun D => convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D (wittSubspaceDef_788 D t)) • y) (X.a s • y') := by
    obtain ⟨c, hc⟩ := hT
    refine ⟨c, hc.mono fun D hD => ?_⟩
    have h := hD.smul (X.a s)
    rwa [comm D] at h
  exact ((h_ne_zero_hyp_354 p Ω _).2.1 _ _ hT hT').symm

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

def MatrixLinearNs2168 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (κ : ℝ)
    (X : MatrixLinearNs850 m Ω κ) (Λ : WittSubspaceStruct68 X) (s : MatrixLinearNs806 p m) (i : ℕ)
  (v : WittSubspaceAbstractNs p) (j : ℕ), IsCoreArithmeticEqPred504 s i → v 0 = 0 → v i = 0 → v.IsWittSubspaceExistsPred4 → j ≤ m + 1 →
  X.Over {N | MatrixLinearNs2552 1 i N} (Λ.line v j) ∧
    (Λ.line v j ⊞₂ X.ζ (mvpolyPolyDef_42 (convexMeasureDef_40 i) (m + 1 - j))) ⊞₂ X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 i)) =
      X.a s • Λ.pt ((p : WittSubspaceNs46 p) ^ (m + 1 - j) • v) ⊞₂ X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 i))

def CoreArithmeticNs2334 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m i : ℕ), ∃ s : MatrixLinearNs806 p m, IsCoreArithmeticEqPred504 s i

def WittSubspaceNs1106 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (g : MatrixLinearNs806 p m) (v : WittSubspaceAbstractNs p) (i : ℕ),
    v 0 = 0 →
  g.1 (convexMeasureDef_40 0) = convexMeasureDef_40 0 → matrix_linear_eq_lem_120 g (hyp 1 0) = hyp 1 0 → v.IsWittSubspaceExistsPred4 →
  (wittSubspaceDef_1040 g v) 0 = 0 ∧ (wittSubspaceDef_1040 g v).IsWittSubspaceExistsPred4 ∧
      ((∀ l, v l ≠ 0 → g.1 (convexMeasureDef_40 l) i = 0) → (wittSubspaceDef_1040 g v) i = 0) ∧
    ∀ c : WittSubspaceNs46 p, wittSubspaceDef_1040 g (c • v) = c • wittSubspaceDef_1040 g v

def CoreArithmeticNs2404 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : primeZmodDef_40 p) (m : ℕ) (ι : ℕ ↪ ℕ)
    (h : SchemesCurvesNs400) (L : Finset ℕ),
  ∃ i ∉ L, convex_measure_eq_lem_1760 h (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 i : IsSubmoduleIffPred42 p m)) = polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 i) ∧ ∀ x : W.M.F,
      MatrixLinearNs370.ConvexMeasureConeNs26 {IsCoreArithmeticIffPred60 p m ι i} x → h • x = x

def CoreArithmeticNs536 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : primeZmodDef_40 p) [W.IsDense]
    (D : ConvexMeasureNs90 W) (S : WittSubspaceNs1120 D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ matrix_linear_eq_lem_80 p → ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam →
  ∀ (ι : ℕ ↪ ℕ) (i k : ℕ), k ≤ m + 1 →
    MatrixLinearNs370.ConvexMeasureConeNs26 {IsCoreArithmeticIffPred60 p m ι i} (S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (mvpolyPolyDef_42 (convexMeasureDef_40 i : IsSubmoduleIffPred42 p m) k)) ∧
      MatrixLinearNs370.ConvexMeasureConeNs26 {IsCoreArithmeticIffPred60 p m ι i} (S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (coreArithmeticDef_62 (convexMeasureDef_40 i : IsSubmoduleIffPred42 p m)))

def IsPrimeLePred110 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : primeZmodDef_40 p) [W.IsDense]
    (D : ConvexMeasureNs90 W) (S : WittSubspaceNs1120 D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ matrix_linear_eq_lem_80 p → ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam →
  ∀ (ι : ℕ ↪ ℕ) (h : SchemesCurvesNs400) (a a' : IsSubmoduleIffPred42 p m) (j : ℕ), IsPrimeIffPred22 a → IsPrimeIffPred22 a' → j ≤ m + 1 → convex_measure_eq_lem_1760 h (polynomial_rings_iff_lem_218 ι a) =
      polynomial_rings_iff_lem_218 ι a' →
    h • S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (mvpolyPolyDef_42 a j) = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (mvpolyPolyDef_42 a' j)

def IsPrimeZmodExistsPred20 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (w : WittSubspaceAbstractNs p),
  ∃ u : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p), (∀ l ∈ u, ∃ k, w k ≠ 0 ∧ ∃ c : ℕ, l.1 =
      (p : ZMod (p ^ (m + 1))) ^ c • convexMeasureDef_40 k) ∧
    (wittTeichmullerDef_2 u).IsAbsEqPred2 (m + 1) w

def CoreArithmeticNs2452 : Prop := IsWittTeichmullerPrimeExistsPred2 → IsPrimeZmodExistsPred20

def MatrixLinearNs2758 : Prop := MatrixLinearNs892 → IsPrimeLePred110 → ∀ (p : ℕ) [Fact p.Prime] [NeZero p]
    (W : primeZmodDef_40 p) [W.IsDense] (D : ConvexMeasureNs90 W) (S : WittSubspaceNs1120 D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ matrix_linear_eq_lem_80 p → ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam →
  ∀ (ι : ℕ ↪ ℕ) (Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (κ : ℝ) (X : MatrixLinearNs850 m Ω κ)
  (φ : Ω.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170) (hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ),
      (∀ N, MatrixLinearNs1468 N → artin_galois_eq_lem_1890 hφ (X.ζ N) = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι N) →
  ∀ (h : SchemesCurvesNs400) (g s : MatrixLinearNs806 p m) (i E : ℕ) (u : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)), IsCoreArithmeticEqPred504 s i → i ≠ 0 →
    (∀ l ∈ u, l.1 0 = 0 ∧ l.1 i = 0 ∧ g.1 l.1 0 = 0 ∧ g.1 l.1 i = 0 ∧ convex_measure_eq_lem_1760 h (polynomial_rings_iff_lem_218 ι l.1) =
        polynomial_rings_iff_lem_218 ι (g.1 l.1)) →
    convex_measure_eq_lem_1760 h (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 i : IsSubmoduleIffPred42 p m)) = polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 i) →
            (∀ x : W.M.F, MatrixLinearNs370.ConvexMeasureConeNs26 {IsCoreArithmeticIffPred60 p m ι i} x → h • x = x) →
    h • artin_galois_eq_lem_1890 hφ (X.a s • X.tensorPower E u) = artin_galois_eq_lem_1890 hφ (X.a s • X.tensorPower E (u.map fun l => (g.1 l.1, l.2)))

def CoreArithmeticNs1596 : Prop :=
  CoreArithmeticNs2248 → IsPrimeZmodExistsPred20 → MatrixLinearNs2758 → MatrixLinearNs892 → IsPrimeLePred110 → ∀ (p : ℕ) [Fact p.Prime]
      [NeZero p] (W : primeZmodDef_40 p) [W.IsDense] (D : ConvexMeasureNs90 W) (S : WittSubspaceNs1120 D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ matrix_linear_eq_lem_80 p → ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam →
  ∀ (ι : ℕ ↪ ℕ) (Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (κ : ℝ) (X : MatrixLinearNs850 m Ω κ)
  (φ : Ω.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170) (hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ),
      (∀ N, MatrixLinearNs1468 N → artin_galois_eq_lem_1890 hφ (X.ζ N) = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι N) →
  ∀ (O : WittSubspaceStruct198 X) (h : SchemesCurvesNs400) (g s : MatrixLinearNs806 p m) (i : ℕ) (w : WittSubspaceAbstractNs p), IsCoreArithmeticEqPred504 s i → i ≠ 0 → w 0 =
      0 → w i = 0 →
    g.1 (convexMeasureDef_40 0) = convexMeasureDef_40 0 → matrix_linear_eq_lem_120 g (hyp 1 0) = hyp 1 0 →
    (∀ l, w l ≠ 0 → g.1 (convexMeasureDef_40 l) i = 0 ∧ convex_measure_eq_lem_1760 h (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m)) = polynomial_rings_iff_lem_218 ι (g.1 (convexMeasureDef_40 l))) →
    convex_measure_eq_lem_1760 h (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 i : IsSubmoduleIffPred42 p m)) = polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 i) →
            (∀ x : W.M.F, MatrixLinearNs370.ConvexMeasureConeNs26 {IsCoreArithmeticIffPred60 p m ι i} x → h • x = x) →
    h • artin_galois_eq_lem_1890 hφ (X.a s • O.pt w) = artin_galois_eq_lem_1890 hφ (X.a s • O.pt (wittSubspaceDef_1040 g w))

def CoreArithmeticNs668 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : primeZmodDef_40 p) [W.IsDense]
    (D : ConvexMeasureNs90 W) (S : WittSubspaceNs1120 D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ matrix_linear_eq_lem_80 p → ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam →
  ∀ (ι : ℕ ↪ ℕ) (Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (κ : ℝ) (X : MatrixLinearNs850 m Ω κ)
  (φ : Ω.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170) (hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ),
      (∀ N, MatrixLinearNs1468 N → artin_galois_eq_lem_1890 hφ (X.ζ N) = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι N) →
  ∀ (i : ℕ) (y : Ω.F) (n : ConvexMeasureCellNs8 W.M), X.Over {N | MatrixLinearNs2552 1 i N} y →
      MatrixLinearNs370.ConvexMeasureConeNs26 {IsCoreArithmeticIffPred60 p m ι i} n.up →
    MatrixLinearNs370.ConvexMeasureConeNs26 {IsCoreArithmeticIffPred60 p m ι i} n.deriv_norm_integral_le_lem_2 → n.WittSubspacePointsNs4 (artin_galois_eq_lem_1890 hφ y)

def IsPrimeEqPred120 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : primeZmodDef_40 p) (h : SchemesCurvesNs400),
  (∀ x y : W.M.F, h • (x ⊞₂ y) = h • x ⊞₂ h • y) ∧
    ∀ (n : ConvexMeasureCellNs8 W.M) (x : W.M.F), h • n.up = n.up → h • n.deriv_norm_integral_le_lem_2 = n.deriv_norm_integral_le_lem_2 → n.WittSubspacePointsNs4 x → n.WittSubspacePointsNs4 (h • x)

def CoreArithmeticNs3378 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : primeZmodDef_40 p) [W.IsDense]
    (D : ConvexMeasureNs90 W) (S : WittSubspaceNs1120 D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ matrix_linear_eq_lem_80 p → ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam →
  ∀ (ι : ℕ ↪ ℕ) (i k : ℕ) (x y : W.M.F), k ≤ m + 1 →
    (∀ n : ConvexMeasureCellNs8 W.M, MatrixLinearNs370.ConvexMeasureConeNs26 {IsCoreArithmeticIffPred60 p m ι i} n.up → MatrixLinearNs370.ConvexMeasureConeNs26 {IsCoreArithmeticIffPred60 p m ι i} n.deriv_norm_integral_le_lem_2 →
      n.WittSubspacePointsNs4 x ∧ n.WittSubspacePointsNs4 y) →
    (x ⊞₂ S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (mvpolyPolyDef_42 (convexMeasureDef_40 i : IsSubmoduleIffPred42 p m) k)) ⊞₂ S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (coreArithmeticDef_62 (convexMeasureDef_40 i : IsSubmoduleIffPred42 p m)) =
      (y ⊞₂ S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (mvpolyPolyDef_42 (convexMeasureDef_40 i : IsSubmoduleIffPred42 p m) k)) ⊞₂ S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι
          (coreArithmeticDef_62 (convexMeasureDef_40 i : IsSubmoduleIffPred42 p m)) → x = y

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12

end

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

private theorem matrix_linear_eq_zero_of_prime_lem_10 {p : ℕ} [Fact p.Prime] {v : WittSubspaceAbstractNs p} {l : ℕ} (c : WittSubspaceNs46 p)
    (h : v l = 0) :
    (c • v) l = 0 := by
  rw [Finsupp.smul_apply, h, _root_.smul_zero]

private theorem matrix_linear_ne_zero_of_prime_lem_2 {p : ℕ} [Fact p.Prime] {v : WittSubspaceAbstractNs p} {l : ℕ} {c : WittSubspaceNs46 p}
    (h : (c • v) l ≠ 0) :
    v l ≠ 0 := fun e => h (matrix_linear_eq_zero_of_prime_lem_10 c e)

theorem matrix_linear_prop_lem_1488 (log_eventually_lem_8 : MatrixLinearNs2168) (h_step_hyp_25310 : CoreArithmeticNs2334) (h_step_hyp_7784 : WittSubspaceNs1106) (fname : CoreArithmeticNs2404)
    (h_step_hyp_23784 : CoreArithmeticNs536) (h_step_hyp_46434 : IsPrimeLePred110) (IsCombinatoricsGraphIffPred16 : IsPrimeZmodExistsPred20) (h_step_hyp_34282 : MatrixLinearNs2758)
    (h_step_hyp_46126 : CoreArithmeticNs1596)
    (hz : MatrixLinearNs892) (h_step_hyp_4296 : CoreArithmeticNs668) (h_step_hyp_60614 : IsPrimeEqPred120) (h_step_hyp_50058 : CoreArithmeticNs3378) :
        IsWittSubspaceNeZeroPred24 := by
  intro lim p _ _ W _ D S U lam m hU hI ok ι Ω κ X φ hφ Λ h g v j link h0 hu hj hg0 hgh h_cont_hyp_126
  obtain ⟨i, h_le_hyp_14560, h_step_hyp_20834, hfix⟩ := fname p W m ι h
    (insert 0 (v.support ∪ v.support.biUnion fun l => (g.1 (convexMeasureDef_40 l)).support))
  have matrix_linear_eq_zero_lem_1390 : i ≠ 0 := fun e => h_le_hyp_14560 (e ▸ Finset.mem_insert_self _ _)
  have h_eq_hyp_7176 : v i = 0 := by
    by_contra coeff_ne_zero_of_val_lem
    exact h_le_hyp_14560 (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finsupp.mem_support_iff.2 coeff_ne_zero_of_val_lem)))
  have hgi : ∀ l, v l ≠ 0 → g.1 (convexMeasureDef_40 l) i = 0 := fun l hl => by
    by_contra coeff_ne_zero_of_val_lem
    exact h_le_hyp_14560 (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨l, Finsupp.mem_support_iff.2 hl, Finsupp.mem_support_iff.2 coeff_ne_zero_of_val_lem⟩)))
  obtain ⟨s, hs⟩ := h_step_hyp_25310 p m i
  obtain ⟨h_deriv_hyp_28, hu', hi', supp_deg_mem_lem⟩ := h_step_hyp_7784 p m g v i h0 hg0 hgh hu
  obtain ⟨matrix_linear_eventually_lem_124, e1⟩ := log_eventually_lem_8 p m Ω κ X Λ s i v j hs h0 h_eq_hyp_7176 hu hj
  obtain ⟨h_step_hyp_23588, e2⟩ := log_eventually_lem_8 p m Ω κ X Λ s i (wittSubspaceDef_1040 g v) j hs h_deriv_hyp_28 (hi' hgi) hu' hj
  have abelian_heights_le_lem_94 := h_step_hyp_46126 lim IsCombinatoricsGraphIffPred16 h_step_hyp_34282 hz h_step_hyp_46434 p W D S U lam m hU hI ok ι Ω κ X φ hφ link
      Λ.toWittSubspaceStruct198 h g s i
    ((p : WittSubspaceNs46 p) ^ (m + 1 - j) • v) hs matrix_linear_eq_zero_lem_1390 (matrix_linear_eq_zero_of_prime_lem_10 _ h0) (matrix_linear_eq_zero_of_prime_lem_10 _ h_eq_hyp_7176) hg0 hgh
    (fun l hl => ⟨hgi l (matrix_linear_ne_zero_of_prime_lem_2 hl), h_cont_hyp_126 l (matrix_linear_ne_zero_of_prime_lem_2 hl)⟩) h_step_hyp_20834 hfix
  rw [supp_deg_mem_lem] at abelian_heights_le_lem_94
  have h_step_hyp_23526 : MatrixLinearNs1468 (mvpolyPolyDef_42 (convexMeasureDef_40 i : IsSubmoduleIffPred42 p m) (m + 1 - j)) := .inl (submodule_eq_lem_286 _ _)
  have h_step_hyp_56748 : MatrixLinearNs1468 (coreArithmeticDef_62 (convexMeasureDef_40 i : IsSubmoduleIffPred42 p m)) := .inl (Submodule.fg_span_singleton _)
  have on := h_step_hyp_23784 p W D S U lam m hU hI ok ι i (m + 1 - j) (Nat.sub_le _ _)
  replace e1 := congrArg (artin_galois_eq_lem_1890 hφ) e1
  replace e2 := congrArg (artin_galois_eq_lem_1890 hφ) e2
  simp only [artin_galois_eq_lem_1890, ConvexMeasureNs826.convex_measure_eq_lem_1150] at e1 e2
  rw [← artin_galois_eq_lem_1890, ← artin_galois_eq_lem_1890, ← artin_galois_eq_lem_1890, ← artin_galois_eq_lem_1890, link _ h_step_hyp_23526, link _ h_step_hyp_56748] at e1 e2
  replace e1 := congrArg (h • ·) e1
  simp only [(h_step_hyp_60614 p W h).1, hfix _ on.1, hfix _ on.2] at e1
  rw [abelian_heights_le_lem_94] at e1
  refine h_step_hyp_50058 p W D S U lam m hU hI ok ι i (m + 1 - j) _ _ (Nat.sub_le _ _)
      (fun n mvpoly_poly_ideal_exists_lem_42 hdn => ⟨?_, ?_⟩)
    (e1.trans e2.symm)
  · exact (h_step_hyp_60614 p W h).2 n _ (hfix _ mvpoly_poly_ideal_exists_lem_42) (hfix _ hdn)
      (h_step_hyp_4296 p W D S U lam m hU hI ok ι Ω κ X φ hφ link i _ n matrix_linear_eventually_lem_124 mvpoly_poly_ideal_exists_lem_42 hdn)
  · exact h_step_hyp_4296 p W D S U lam m hU hI ok ι Ω κ X φ hφ link i _ n h_step_hyp_23588 mvpoly_poly_ideal_exists_lem_42 hdn

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40)

namespace MatrixLinearNs2168

variable {p : ℕ} {m : ℕ} {s : MatrixLinearNs806 p m} {i : ℕ}

theorem matrix_linear_eq_lem_12050 (hs : IsCoreArithmeticEqPred504 s i) (l : ℕ) : MatrixLinearNs370.matrix_linear_exists_lem s l =
    MatrixLinearNs370.matrix_linear_exists_lem 1 (Equiv.swap 0 i l) := by
  simp only [MatrixLinearNs370.matrix_linear_exists_lem, hs l]
  rfl

theorem matrix_linear_eq_lem_1972 (hs : IsCoreArithmeticEqPred504 s i) : s.1 (convexMeasureDef_40 0) = convexMeasureDef_40 i := by
  rw [hs 0, Equiv.swap_apply_left]

theorem matrix_linear_eq_lem_13916 (hs : IsCoreArithmeticEqPred504 s i) : hyp s 0 = hyp 1 i := by
  unfold hyp
  congr 1
  ext x
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun h => hl ?_, (matrix_linear_eq_lem_12050 hs l).symm⟩
    rw [Set.mem_singleton_iff] at h ⊢
    exact (Equiv.swap 0 i).injective (h.trans (Equiv.swap_apply_left 0 i).symm)
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun h => hl ?_, ?_⟩
    · rw [Set.mem_singleton_iff] at h ⊢
      exact (Equiv.swap 0 i).injective (h.trans (Equiv.swap_apply_right 0 i).symm)
    · rw [matrix_linear_eq_lem_12050 hs, Equiv.swap_apply_self]

theorem matrix_linear_eq_of_prime_lem_58 [Fact p.Prime] (hs : IsCoreArithmeticEqPred504 s i) {N : CoreArithmeticNs3798 p m} (h : MatrixLinearNs2552 1 0 N) :
    MatrixLinearNs2552 1 i (matrix_linear_eq_lem_120 s N) := by
  have IsSumEqZeroPred6 := h.matrix_linear_eq_lem_120 s
  rw [mul_one] at IsSumEqZeroPred6
  unfold MatrixLinearNs2552 at IsSumEqZeroPred6 ⊢
  rw [matrix_linear_eq_lem_13916 hs, matrix_linear_eq_lem_12050 hs, Equiv.swap_apply_left] at IsSumEqZeroPred6
  exact IsSumEqZeroPred6

variable [Fact p.Prime] {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} {X : MatrixLinearNs850 m Ω κ}

theorem matrix_linear_eq_lem_2908 (g : MatrixLinearNs806 p m) {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {Φ : Ω.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170} (h : ConvexMeasureNs826.ConvexMeasureNs748 Φ)
    (x : Ω.F) :
    artin_galois_eq_lem_1890 h (X.a g • x) = artin_galois_eq_lem_1890 ((X.act.convex_measure_eq_lem_6806 g).comp h) x :=
  FilteredRingGrading.ext (funext fun _ => rfl)

theorem abs_prop_lem_18 (hs : IsCoreArithmeticEqPred504 s i) {y : Ω.F} (hy : X.Over {N | MatrixLinearNs2552 1 0 N} y) :
    X.Over {N | MatrixLinearNs2552 1 i N} (X.a s • y) := fun M Φ h n hn => by
  rw [matrix_linear_eq_lem_2908]
  refine hy M _ _ n fun N hN => ?_
  rw [← matrix_linear_eq_lem_2908, X.matrix_linear_eq_lem_3236 s (MatrixLinearNs2552.abs_eq_lem_368 hN)]
  exact hn _ (matrix_linear_eq_of_prime_lem_58 hs hN)

end MatrixLinearNs2168

open MatrixLinearNs2168 in
theorem matrix_linear_eq_lem_5068 : MatrixLinearNs2168 := by
  intro p _ m Ω κ X Λ s i v j hs abs_sum_le_lem_246 h_eq_hyp_7176 core_arithmetic_eq_lem_15176 hj
  have fix : X.a s • Λ.line v j = Λ.line v j := Λ.swap s i v j abs_sum_le_lem_246 h_eq_hyp_7176 core_arithmetic_eq_lem_15176 hj hs
  refine ⟨fix ▸ abs_prop_lem_18 hs (Λ.abs_eq_zero_fld v j abs_sum_le_lem_246 core_arithmetic_eq_lem_15176 hj), ?_⟩
  have law := congrArg (X.a s • ·) (Λ.matrix_linear_exists_of_matrix_lem_30 v j abs_sum_le_lem_246 core_arithmetic_eq_lem_15176 hj)
  simp only [ConvexMeasureLatticeNs.convex_measure_eq_lem_5054] at law
  rwa [fix, X.matrix_linear_eq_lem_3236 s (.inl (submodule_eq_lem_286 (convexMeasureDef_40 0) (m + 1 - j))),
    X.matrix_linear_eq_lem_3236 s (.inl (Submodule.fg_span_singleton (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p m))), matrix_linear_eq_lem_4340, submodule_eq_lem_10,
        Set.image_singleton,
    matrix_linear_eq_lem_1972 hs] at law

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12

end

end

section

open Filter
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

namespace CoreArithmeticNs2334

def zmodDef_374 (p m i : ℕ) : IsSubmoduleIffPred42 p m ≃ₗ[ZMod (p ^ (m + 1))] IsSubmoduleIffPred42 p m :=
  Finsupp.domLCongr (Equiv.swap 0 i)

theorem core_arithmetic_mem_lem_734 (p m i l : ℕ) : zmodDef_374 p m i (convexMeasureDef_40 l) = convexMeasureDef_40 (Equiv.swap 0 i l) := by
  simp [zmodDef_374, convexMeasureDef_40]

theorem core_arithmetic_eventually_lem_42 (p m i : ℕ) : zmodDef_374 p m i ∈ MatrixLinearNs806 p m := by
  show ∀ᶠ n in atTop, zmodDef_374 p m i (Finsupp.single n 1) = Finsupp.single n 1
  filter_upwards [eventually_gt_atTop (max 0 i)] with n hn
  have h0 : n ≠ 0 := by omega
  have hi : n ≠ i := by omega
  have := core_arithmetic_mem_lem_734 p m i n
  simpa [convexMeasureDef_40, Equiv.swap_apply_of_ne_of_ne h0 hi] using this

end CoreArithmeticNs2334

open CoreArithmeticNs2334 in
theorem core_arithmetic_eq_lem_6296 : CoreArithmeticNs2334 := fun p _ m i =>
  ⟨⟨zmodDef_374 p m i, core_arithmetic_eventually_lem_42 p m i⟩, fun l => core_arithmetic_mem_lem_734 p m i l⟩

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12

end

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650 PlacedTensorLiouville.MatrixLinearNs370

namespace CoreArithmeticNs2404

theorem matrix_linear_eventually_of_zmod_lem (p m : ℕ) (ι : ℕ ↪ ℕ) (L : Finset ℕ) (I : Finset CombinatoricsGraphNs16) :
    ∃ i ∉ L, IsCoreArithmeticIffPred60 p m ι i ∉ I := by
  have fin : ((L : Set ℕ) ∪ (fun l => IsCoreArithmeticIffPred60 p m ι l) ⁻¹' (I : Set CombinatoricsGraphNs16)).Finite :=
    L.finite_toSet.union (I.finite_toSet.preimage fun a _ b _ e =>
        ι.injective (CoreArithmeticNs962.core_arithmetic_iff_lem_1022.1 e))
  obtain ⟨i, hi⟩ := fin.infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Finset.mem_coe, Set.mem_preimage, not_or] at hi
  exact ⟨i, hi.1, hi.2⟩

theorem core_arithmetic_eq_of_disjoint_lem_10 {Γ : Type} {h : convexMeasureDef_312} {I J : Finset CombinatoricsGraphNs16} (hI : Renaming h.1 I)
    (hd : Disjoint J I)
    {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : DependsOn Z (J : Set CombinatoricsGraphNs16)) : convex_measure_eq_lem_1760 h Z = Z := by
  have symm := (ConvexMeasureNs182.combinatorics_graph_iff_lem_340.1 (CombinatoricsGraphSwapNs.combinatorics_graph_prop_lem_1578 hI)).1
  refine funext fun ω => IsConvexMeasureExistsPred82 fun n hn => symm ω n ?_
  exact Finset.disjoint_left.1 hd hn

end CoreArithmeticNs2404

open CoreArithmeticNs2404 in
theorem core_arithmetic_eq_lem_6300 : CoreArithmeticNs2404 := by
  intro p _ _ W m ι h L
  obtain ⟨I, hI⟩ := h.2
  obtain ⟨i, h_le_hyp_14560, h_mem_hyp_3908⟩ := matrix_linear_eventually_of_zmod_lem p m ι L I
  have hd : Disjoint {IsCoreArithmeticIffPred60 p m ι i} I := Finset.disjoint_singleton_left.2 h_mem_hyp_3908
  refine ⟨i, h_le_hyp_14560, core_arithmetic_eq_of_disjoint_lem_10 hI hd (prime_eq_zero_lem_4 (Finset.mem_singleton_self _)),
      fun x hx => ?_⟩
  exact hx h I hI hd

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

private theorem core_arithmetic_eq_of_prime_lem_64 {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W}
    (S : WittSubspaceNs1120 D)
    {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) (ι : ℕ ↪ ℕ) (h : SchemesCurvesNs400) {a : IsSubmoduleIffPred42 p m}
    (ha : IsPrimeIffPred22 a)
    {j : ℕ} (hj : j ≤ m + 1) :
    h • S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (mvpolyPolyDef_42 a j) = S.G (artinGaloisDef_1432 U) (m + 1) j (convex_measure_eq_lem_1760 h (polynomial_rings_iff_lem_218 ι a)) := by
  rw [S.matrix_linear_eq_lem_7706 (submodule_eq_lem_286 a j), S.matrix_linear_eq_lem_13140 ok.pf ha hj, (S.convex_measure_le_lem_3974 ok.pf hj).eqv h _ (matrix_linear_eq_lem_4522 ha)]

theorem core_arithmetic_eq_lem_20852 : IsPrimeLePred110 := by
  intro p _ _ W _ D S U lam m _ _ ok ι h a a' j ha ha' hj core_arithmetic_eq_lem_15176
  rw [core_arithmetic_eq_of_prime_lem_64 S ok ι h ha hj, core_arithmetic_eq_lem_15176]
  exact ((one_smul _ _).symm.trans (core_arithmetic_eq_of_prime_lem_64 S ok ι 1 ha' hj)).symm

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs12

end

end
