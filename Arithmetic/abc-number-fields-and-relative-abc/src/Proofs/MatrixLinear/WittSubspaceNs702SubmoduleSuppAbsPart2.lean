import Proofs.WittSubspace.WittSubspaceNs702MatrixLinearNs892
import Proofs.WittSubspace.AllDegreesFormAbstractWittSubspace1002Part2
import Proofs.WittSubspace.AllDegreesFormPeriodicWittSubspaceLe

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open Arithmetic2.AllDegreesForm PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

namespace MatrixLinearNs892
open MatrixLinearNs370 MatrixLinearNs2396 MatrixLinearNs2036

variable {p m : ℕ}

theorem submodule_supp_abs_le_lem (l : ℕ) : (hyp (1 : MatrixLinearNs806 p m) l ⊓ low p m (l + 1) : CoreArithmeticNs3798 p m) = low p m l := by
  ext v
  simp only [Submodule.mem_inf, MatrixLinearNs2354.supp_iff_lem_42, low, Finsupp.mem_supported',
      Set.mem_Iio, not_lt]
  constructor
  · rintro ⟨h₁, h₂⟩ x hx
    rcases hx.eq_or_lt with rfl | hx
    · exact h₁
    · exact h₂ x hx
  · intro h
    exact ⟨h l le_rfl, fun x hx => h x (Nat.le_of_succ_le hx)⟩

theorem submodule_zmod_mem_lem {l k : ℕ} (hk : l + 1 ≤ k) : (convexMeasureDef_40 k : IsSubmoduleIffPred42 p m) ∈ hyp (1 : MatrixLinearNs806 p m) l := by
  rw [MatrixLinearNs2354.supp_iff_lem_42]
  simp [Finsupp.single_apply]
  omega

end MatrixLinearNs892

open MatrixLinearNs370 MatrixLinearNs2396 MatrixLinearNs2036 MatrixLinearNs892 in
theorem matrix_linear_eq_lem_934 : MatrixLinearNs892 := by
  intro p _ _ W _ D S U lam m ι l _ _ ok
  set E := polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m)
  set I₀ := IsZmodLePred12 (p ^ (m + 1)) ι l
  set B := core_arithmetic_prop_lem_1546 (Finset.range l) fun k => S.co (artinGaloisDef_1432 U) lam (m + 1) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 k : IsSubmoduleIffPred42 p m))
  have h_eq_hyp_6318 := matrix_linear_mem_of_submodule_matrix_lem_6 S ok.pf (matrix_linear_eq_lem_8334 (ι := ι) (m := m) l) lam
  have h_step_hyp_49036 : DependsOn E ({IsCoreArithmeticIffPred60 p m ι l} : Finset CombinatoricsGraphNs16) :=
      prime_eq_zero_lem_4 (Finset.mem_singleton_self _)
  have core_arithmetic_le_lem_3520 := matrix_linear_prop_lem_334 (fun k => matrix_linear_mem_of_submodule_matrix_lem_6 S ok.pf (matrix_linear_eq_lem_8334 (ι := ι) (m := m) k) lam) l
  have h_step_hyp_7534 := matrix_linear_le_lem_2022 (ι := ι) S ok.pf (le_refl (low p m l))
  have union : IsZmodLePred12 (p ^ (m + 1)) ι (l + 1) = {IsCoreArithmeticIffPred60 p m ι l} ∪ I₀ := by
    rw [disjoint_eq_lem_4, Finset.union_comm]
    simp [injDef_114]
    rfl
  have lin_indep_submodule_disjoint_exists_lem : Disjoint ({IsCoreArithmeticIffPred60 p m ι l} : Finset CombinatoricsGraphNs16) I₀ := by
    simpa [injDef_114] using (disjoint_eq_lem_64 (ι := ι) (p ^ (m + 1)) l).symm
  have h_subset_hyp_208 : I₀ ⊆ IsZmodLePred12 (p ^ (m + 1)) ι (l + 1) := union ▸ Finset.subset_union_right
  have h_step_hyp_46630 := (h_step_hyp_7534.convex_measure_prop_lem_1182 (convex_measure_eq_lem_6710 _)).mono h_subset_hyp_208
  have h_eq_hyp_6416 := (core_arithmetic_le_lem_3520.2.convex_measure_prop_lem_1182 (convex_measure_eq_lem_6710 _)).mono h_subset_hyp_208
  have h_eq_hyp_6782 := (matrix_linear_prop_lem_1140 (Nat.lt_succ_self l) h_eq_hyp_6318.2).convex_measure_prop_lem_1182 (convex_measure_eq_lem_6710 _)
  have h_abs_eq_hyp_8 := (convex_measure_eq_lem_6708 (W := W) ⟨_, convex_measure_eq_lem_6710 I₀⟩).convex_measure_prop_lem_1182 (convex_measure_eq_lem_6710 I₀) |>.mono h_subset_hyp_208
  have swap := (convex_measure_eq_lem_7626 (matrix_linear_eq_lem_2822 (ι := ι) (m := m) l) combinatorics_graph_eq_lem_170 h_eq_hyp_6318.1
      (by rw [convex_measure_eq_lem_2438]; exact h_eq_hyp_6318.1)
    ((closed_abs_eq_lem_2 _).1.zero) h_eq_hyp_6318.2 h_step_hyp_7534 core_arithmetic_le_lem_3520.2).2.2
  rw [convex_measure_eq_lem_2438, convex_measure_eq_lem_2438] at swap
  have range : (Finset.range (l + 1)).erase l = Finset.range l := by
    rw [Finset.range_add_one, Finset.erase_insert Finset.notMem_range_self]
  have eq : S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (hyp (1 : MatrixLinearNs806 p m) l) =
      S.co (artinGaloisDef_1432 U) lam (m + 1) E ⊞₂ lam • convexMeasureDef_424 W {IsCoreArithmeticIffPred60 p m ι l} := by
    rw [S.matrix_linear_eq_lem_10188 ok (d := l + 1) fun k hk => submodule_zmod_mem_lem hk, submodule_supp_abs_le_lem, WittSubspaceNs1120.matrixLinearDef_632,
      S.matrix_linear_eq_lem_12442 ok (Nat.lt_succ_self l), range,
      matrix_linear_eq_lem_648 h_step_hyp_46630 ((closed_disjoint_abs_exists_lem _).1.box _ h_eq_hyp_6782 _ h_eq_hyp_6416), swap, matrix_linear_eq_lem_13828 S ok.pf ok.le l,
      ← matrix_linear_eq_lem_648 h_eq_hyp_6782 ((closed_disjoint_abs_exists_lem _).1.smul lam _ h_abs_eq_hyp_8), ← convex_measure_eq_lem_5054, convex_measure_eq_of_disjoint_lem_68 lin_indep_submodule_disjoint_exists_lem, ← union]
  refine ⟨eq, ?_⟩
  rw [eq]
  exact (closed_disjoint_abs_exists_lem _).1.box _ (h_eq_hyp_6318.2.convex_measure_prop_lem_1182 h_step_hyp_49036) _
      ((closed_disjoint_abs_exists_lem _).1.smul lam _ (CoreArithmeticConeNs.matrix_linear_eq_lem_10510 _))

end Arithmetic2.AllDegreesForm.WittSubspaceNs702

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open Arithmetic2.AllDegreesForm PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W}

structure CoreArithmeticStruct96 (S : WittSubspaceNs1120 D) (U : Set ℝ) (lam : ℝ≥0) (m : ℕ) where
  Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)
  X : MatrixLinearNs850 m Ω (primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U))
  φ : Ω.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170
  hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ
  val : ∀ N, MatrixLinearNs1468 N → artin_galois_eq_lem_1890 hφ (X.ζ N) = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam (Function.Embedding.refl ℕ) N
  Λ : WittSubspaceStruct68 X

def IsCoreArithmeticExistsPred320 (A : Type) [Fintype A] : A ↪ ℕ :=
  (Fintype.equivFin A).toEmbedding.trans
      ⟨fun k => k.val + 1, fun _ _ h => Fin.ext (Nat.succ_injective h)⟩

def sumZmodDef_2 {A : Type} [Fintype A] (r : A → WittSubspaceNs46 p) : WittSubspaceAbstractNs p :=
  ∑ k, Finsupp.single (IsCoreArithmeticExistsPred320 A k) (r k)

open Classical in
def matrix_linear_prop_lem_30 {A : Type} [Fintype A] (m : ℕ) (Z : A → towerBound → ZMod (p ^ (m + 1))) : SchemesCurvesNs400 :=
  if h : ∃ g : SchemesCurvesNs400, ∀ k, convex_measure_eq_lem_1760 g (polynomial_rings_iff_lem_218 (Function.Embedding.refl ℕ) (convexMeasureDef_40 (IsCoreArithmeticExistsPred320 A k) : IsSubmoduleIffPred42 p m)) =
      Z k then h.choose else 1

def coreArithmeticDef_1760 {S : WittSubspaceNs1120 D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : CoreArithmeticStruct96 S U lam m) :
    MatrixZmodStruct10 W (m + 1) :=
  fun {_ _} _ _ Z w a => matrix_linear_prop_lem_30 m Z • MatrixLinearNs370.core_arithmetic_prop_lem_1546 Finset.univ fun α =>
      MatrixLinearNs370.core_arithmetic_prop_lem_1546 Finset.univ fun j : Fin (m + 1) =>
    a (α, j) • artin_galois_eq_lem_1890 R.hφ (R.Λ.line (sumZmodDef_2 (w α)) ((j : ℕ) + 1))

end Arithmetic2.AllDegreesForm.WittSubspaceNs702

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open Arithmetic2.AllDegreesForm PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

def IsCoreArithmeticEqPred1486 : Prop := (IsPrimePrimeNePred2 fun X => Nonempty (WittSubspaceStruct68 X)) →
  IsPrimePropPred6 fun S U lam m => Nonempty (CoreArithmeticStruct96 S U lam m)

def IsPrimeZmodEqPred8 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (m : ℕ) {A : Type} [Fintype A]
    [DecidableEq A]
  (Z : A → towerBound → ZMod (p ^ (m + 1))), MatrixLinearNs1134 (fun ω α => Z α ω) →
    ∀ k, convex_measure_eq_lem_1760 (matrix_linear_prop_lem_30 m Z) (polynomial_rings_iff_lem_218 (Function.Embedding.refl ℕ) (convexMeasureDef_40 (IsCoreArithmeticExistsPred320 A k) : IsSubmoduleIffPred42 p m)) = Z k

def IsCoreArithmeticNeZeroPred24 : Prop := IsPrimePropPred6 fun {p} _ _ {_} _ S U lam m =>
  ∀ (R : CoreArithmeticStruct96 S U lam m) (h h' : SchemesCurvesNs400) (g : MatrixLinearNs806 p m) (v : WittSubspaceAbstractNs p) (j : ℕ), v 0 = 0 →
      v.IsWittSubspaceExistsPred4 → j ≤ m + 1 →
    g.1 (convexMeasureDef_40 0) = convexMeasureDef_40 0 → matrix_linear_eq_lem_120 g (hyp 1 0) = hyp 1 0 →
    (∀ l, v l ≠ 0 → convex_measure_eq_lem_1760 h' (polynomial_rings_iff_lem_218 (Function.Embedding.refl ℕ) (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m)) =
      convex_measure_eq_lem_1760 h (polynomial_rings_iff_lem_218 (Function.Embedding.refl ℕ) (g.1 (convexMeasureDef_40 l)))) →
    h' • artin_galois_eq_lem_1890 R.hφ (R.Λ.line v j) = h • artin_galois_eq_lem_1890 R.hφ (R.Λ.line (wittSubspaceDef_1040 g v) j)

def CoreArithmeticNs2214 : Prop := IsWittSubspaceNeZeroPred24 → IsCoreArithmeticNeZeroPred24

def MatrixLinearNs296 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) {A A' : Type} [Fintype A] [DecidableEq A]
    [Fintype A']
  [DecidableEq A'] (Z : A' → towerBound → ZMod (p ^ (m + 1))) (L : Matrix A A' ℤ), MatrixLinearNs1134 (fun ω α => Z α ω) →
    MatrixLinearNs1134 (fun ω α => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) →
    ∃ g : MatrixLinearNs806 p m, g.1 (convexMeasureDef_40 0) = convexMeasureDef_40 0 ∧ matrix_linear_eq_lem_120 g (hyp 1 0) = hyp 1 0 ∧
      ∀ k, g.1 (convexMeasureDef_40 (IsCoreArithmeticExistsPred320 A k)) = ∑ β, (L k β : ZMod (p ^ (m + 1))) • (convexMeasureDef_40 (IsCoreArithmeticExistsPred320 A' β) : IsSubmoduleIffPred42 p m)

def CoreArithmeticNs1738 : Prop := IsPrimePropPred6 fun {p} _ _ {_} _ S U _ m =>
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → towerBound → ZMod (p ^ (m + 1))) a (α γ : σ) (i : ℕ)
    (χ : ZMod (p ^ (m + 1))), α ≠ γ → MatrixLinearNs1134 (fun ω α => E α ω) →
    (∀ k, core_arithmetic_eq_of_matrix_lem_476 (fun j => a (α, j)) (k + i) ≤ core_arithmetic_eq_of_matrix_lem_476 (fun j => a (γ, j)) k) →
    S.polynomial_rings_mem_lem_2 (artinGaloisDef_1432 U) (m + 1) (Function.update E α fun ω =>
        E α ω + (p : ZMod (p ^ (m + 1))) ^ i * χ * E γ ω) a =
      S.polynomial_rings_mem_lem_2 (artinGaloisDef_1432 U) (m + 1) E a

end Arithmetic2.AllDegreesForm.WittSubspaceNs702

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open Arithmetic2.AllDegreesForm PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

def IsZmodEqPred34 : Prop := IsPrimeZmodEqPred8 → IsPrimePropPred6 fun {p} _ _ {_} _ S U lam m => ∀ R :
    CoreArithmeticStruct96 S U lam m,
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → towerBound → ZMod (p ^ (m + 1))) a,
      MatrixLinearNs1134 (fun ω α => E α ω) →
    coreArithmeticDef_1760 R E 1 a = S.polynomial_rings_mem_lem_2 (artinGaloisDef_1432 U) (m + 1) E a

def WittSubspaceNs658 : Prop := IsPrimePropPred6 fun {p} _ _ {_} _ S U lam m => ∀ R : CoreArithmeticStruct96 S U lam m,
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → towerBound → ZMod (p ^ (m + 1)))
    (w w' : Matrix σ A (WittSubspaceNs46 p)) a, MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w →
    (∀ α l, (p : WittSubspaceNs46 p) ^ (m + 1) ∣ w α l - w' α l) → coreArithmeticDef_1760 R Z w a = coreArithmeticDef_1760 R Z w' a

def WittSubspaceNs166 : Prop := IsPrimeZmodEqPred8 → IsCoreArithmeticNeZeroPred24 → IsPrimePropPred6 fun {p} _ _ {_} _ S U lam m => ∀ R :
    CoreArithmeticStruct96 S U lam m,
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → towerBound → ZMod (p ^ (m + 1)))
      (w : Matrix σ A (WittSubspaceNs46 p)) a
    (g : SchemesCurvesNs400), MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w → g • coreArithmeticDef_1760 R Z w a =
        coreArithmeticDef_1760 R (fun α => convex_measure_eq_lem_1760 g (Z α)) w a

def IsMatrixSumZmodEqPred : Prop := IsPrimeZmodEqPred8 → IsCoreArithmeticNeZeroPred24 → MatrixLinearNs296 →
    IsPrimePropPred6 fun {p} _ _ {_} _ S U lam m =>
  ∀ R : CoreArithmeticStruct96 S U lam m, ∀ {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A']
      [DecidableEq A'] [Fintype σ]
    (Z : A' → towerBound → ZMod (p ^ (m + 1))) (L : Matrix A A' ℤ) (w : Matrix σ A (WittSubspaceNs46 p)) a,
        MatrixLinearNs1134 (fun ω α => Z α ω) →
    MatrixLinearNs1134 (fun ω α => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) → IsFrame w →
    coreArithmeticDef_1760 R (fun α ω => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) w a =
      coreArithmeticDef_1760 R Z (w * L.map (Int.cast : ℤ → WittSubspaceNs46 p)) a

end Arithmetic2.AllDegreesForm.WittSubspaceNs702

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open Arithmetic2.AllDegreesForm PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W}

def coreArithmeticDef_270 {S : WittSubspaceNs1120 D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : CoreArithmeticStruct96 S U lam m) (h : SchemesCurvesNs400)
    (g : MatrixLinearNs806 p m) (a : ℕ) :
    ConvexMeasureCellNs8 W.M :=
  ConvexMeasureCellNs8.map (R.hφ.comp (W.prop_fld_1460 h)) (ConvexMeasureCellNs8.map (R.X.act.convex_measure_eq_lem_6806 g) (R.X.matrixLinearDef_216 a))

def MatrixLinearNs1532 : Prop := IsPrimePropPred6 fun {p} _ _ {_} _ S U lam m => ∀ R : CoreArithmeticStruct96 S U lam m,
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → towerBound → ZMod (p ^ (m + 1))) (h : SchemesCurvesNs400) (g : MatrixLinearNs806 p m)
      (l : A),
    MatrixLinearNs1134 (fun ω α => Z α ω) → g.1 (convexMeasureDef_40 0) = convexMeasureDef_40 0 → matrix_linear_eq_lem_120 g (hyp 1 0) = hyp 1 0 →
    (∀ k, convex_measure_eq_lem_1760 h (polynomial_rings_iff_lem_218 (Function.Embedding.refl ℕ) (g.1 (convexMeasureDef_40 (IsCoreArithmeticExistsPred320 A k)))) = Z k) →
    ∀ a, (coreArithmeticDef_270 R h g (IsCoreArithmeticExistsPred320 A l)).WittSubspacePointsNs4 (S.polynomial_rings_mem_lem_2 (artinGaloisDef_1432 U) (m + 1) Z a)

def WittSubspaceLatticeNs : Prop := IsPrimeZmodEqPred8 → IsCoreArithmeticNeZeroPred24 → IsPrimePropPred6 fun {p} _ _ {_} _ S U lam m => ∀ R :
    CoreArithmeticStruct96 S U lam m,
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → towerBound → ZMod (p ^ (m + 1))) (h : SchemesCurvesNs400) (g : MatrixLinearNs806 p m)
      (l : A),
    MatrixLinearNs1134 (fun ω α => Z α ω) → g.1 (convexMeasureDef_40 0) = convexMeasureDef_40 0 → matrix_linear_eq_lem_120 g (hyp 1 0) = hyp 1 0 →
    (∀ k, convex_measure_eq_lem_1760 h (polynomial_rings_iff_lem_218 (Function.Embedding.refl ℕ) (g.1 (convexMeasureDef_40 (IsCoreArithmeticExistsPred320 A k)))) = Z k) →
    ∀ {σ : Type} [Fintype σ] (w : Matrix σ A (WittSubspaceNs46 p)) a (t : (AlgClosureLoc6 p)ˣ), IsFrame w →
      IsPrimeEventuallyPred8 p (fun D => convexMeasureDef_274 ((coreArithmeticDef_270 R h g (IsCoreArithmeticExistsPred320 A l)).tor p D (wittSubspaceDef_788 D t)) • coreArithmeticDef_1760
          R Z w a)
        (coreArithmeticDef_1760 R Z (wittTeichmullerMatrixDef_2 l t w) a)

def MatrixLinearNs894 : Prop := IsPrimeZmodEqPred8 → IsCoreArithmeticNeZeroPred24 → MatrixLinearNs1532 → WittSubspaceLatticeNs → MatrixLinearNs892 → IsMatrixPrimeZmodEqPred →
  IsPrimePropPred6 fun {p} _ _ {_} _ S U lam m => ∀ R : CoreArithmeticStruct96 S U lam m,
  ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      (Z Z' : A → towerBound → ZMod (p ^ (m + 1))),
    MatrixLinearNs1134 (fun ω α => Z α ω) → MatrixLinearNs1134 (fun ω α => Z' α ω) → ∃ V : B → towerBound → ZMod (p ^ (m + 1)),
      MatrixLinearNs1134 (fun ω α => Sum.elim Z V α ω) ∧ MatrixLinearNs1134 (fun ω α => Sum.elim Z' V α ω) ∧
      ∀ b, ∃ N, IsZmodPropPred24 (S.polynomial_rings_mem_lem_2 (artinGaloisDef_1432 U) (m + 1)) (coreArithmeticDef_1760 R) (Sum.elim Z V) (.inr b) N ∧
        IsZmodPropPred24 (S.polynomial_rings_mem_lem_2 (artinGaloisDef_1432 U) (m + 1)) (coreArithmeticDef_1760 R) (Sum.elim Z' V) (.inr b) N

def MatrixLinearNs302 : Prop := IsPrimeZmodEqPred8 → IsCoreArithmeticNeZeroPred24 → MatrixLinearNs1532 → WittSubspaceLatticeNs → MatrixLinearNs892 →
    IsMatrixPrimeZmodEqPred →
  IsPrimePropPred6 fun {p} _ _ {_} _ S U lam m => ∀ R : CoreArithmeticStruct96 S U lam m,
  ∀ (ι : ℕ ↪ ℕ) {A : Type} [Fintype A] [DecidableEq A] (i : A ↪ ℕ) (l : A)
      (c : A → ZMod (p ^ (m + 1))), c l = 1 →
    ∃ N, IsZmodPropPred24 (S.polynomial_rings_mem_lem_2 (artinGaloisDef_1432 U) (m + 1)) (coreArithmeticDef_1760 R)
        (Function.update (fun k => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 (i k) : IsSubmoduleIffPred42 p m)) l
            (polynomial_rings_iff_lem_218 ι (∑ k, c k • convexMeasureDef_40 (i k) : IsSubmoduleIffPred42 p m))) l N ∧
      N.up = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (coreArithmeticDef_62 (∑ k, c k • convexMeasureDef_40 (i k) : IsSubmoduleIffPred42 p m)) ∧
      N.deriv_norm_integral_le_lem_2 = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (hyp (1 : MatrixLinearNs806 p m) (i l))

end Arithmetic2.AllDegreesForm.WittSubspaceNs702

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open Arithmetic2.AllDegreesForm PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

theorem matrix_linear_prop_lem_504 (data : IsCoreArithmeticEqPred1486) (h_step_hyp_22206 : IsPrimeZmodEqPred8) (move : CoreArithmeticNs2214)
    (base : IsZmodEqPred34)
    (congr : WittSubspaceNs658) (zmod_eq_lem_226 : WittSubspaceNs166) (names : MatrixLinearNs296) (pull : IsMatrixSumZmodEqPred) (polynomial_rings_prop_lem_2038 : MatrixLinearNs1532)
    (h_step_hyp_31516 : WittSubspaceLatticeNs) (core_arithmetic_eq_lem_5888 : MatrixLinearNs894) (wittSubspaceDef_454 : CoreArithmeticNs1738) (second : MatrixLinearNs302)
    (h_step_hyp_40546 : MatrixLinearNs892)
    (polynomial_rings_prop_lem_952 : IsMatrixPrimeZmodEqPred) : IsPrimeExistsPred62 := by
  intro _ core_arithmetic_eq_lem_22754 lines p _ _ W _ D S U lam m hU hI ok
  have h_step_hyp_63414 : IsCoreArithmeticNeZeroPred24 := move core_arithmetic_eq_lem_22754
  obtain ⟨R⟩ := data lines p W D S U lam m hU hI ok
  refine ⟨coreArithmeticDef_1760 R, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro σ _ _ E a hE
    exact base h_step_hyp_22206 p W D S U lam m hU hI ok R E a hE
  · intro A A' σ _ _ _ _ _ Z L w a IsConvexMeasureExistsPred82 h_mem_hyp_862 hw
    exact pull h_step_hyp_22206 h_step_hyp_63414 names p W D S U lam m hU hI ok R Z L w a IsConvexMeasureExistsPred82 h_mem_hyp_862 hw
  · intro A σ _ _ _ Z w a g IsConvexMeasureExistsPred82 hw
    exact zmod_eq_lem_226 h_step_hyp_22206 h_step_hyp_63414 p W D S U lam m hU hI ok R Z w a g IsConvexMeasureExistsPred82 hw
  · intro A σ _ _ _ Z w w' a IsConvexMeasureExistsPred82 hw hc
    exact congr p W D S U lam m hU hI ok R Z w w' a IsConvexMeasureExistsPred82 hw hc
  · intro A _ _ Z l IsConvexMeasureExistsPred82
    have e0 : (1 : MatrixLinearNs806 p m).1 (convexMeasureDef_40 0) = convexMeasureDef_40 0 := rfl
    have e1 : matrix_linear_eq_lem_120 (1 : MatrixLinearNs806 p m) (hyp 1 0) = hyp 1 0 := Submodule.map_id _
    have spec : ∀ k, convex_measure_eq_lem_1760 (matrix_linear_prop_lem_30 m Z) (polynomial_rings_iff_lem_218 (Function.Embedding.refl ℕ)
        ((1 : MatrixLinearNs806 p m).1 (convexMeasureDef_40 (IsCoreArithmeticExistsPred320 A k)))) = Z k :=
      h_step_hyp_22206 p m Z IsConvexMeasureExistsPred82
    exact ⟨_, polynomial_rings_prop_lem_2038 p W D S U lam m hU hI ok R Z _ 1 l IsConvexMeasureExistsPred82 e0 e1 spec,
      h_step_hyp_31516 h_step_hyp_22206 h_step_hyp_63414 p W D S U lam m hU hI ok R Z _ 1 l IsConvexMeasureExistsPred82 e0 e1 spec⟩
  · intro A B _ _ _ _ Z Z' IsConvexMeasureExistsPred82 hZ'
    exact core_arithmetic_eq_lem_5888 h_step_hyp_22206 h_step_hyp_63414 polynomial_rings_prop_lem_2038 h_step_hyp_31516 h_step_hyp_40546 polynomial_rings_prop_lem_952 p W D S U lam m hU hI ok R Z Z' IsConvexMeasureExistsPred82 hZ'
  · intro σ _ _ E a α γ i χ ne hE hl
    exact wittSubspaceDef_454 p W D S U lam m hU hI ok E a α γ i χ ne hE hl
  · intro ι A _ _ i l c hc
    exact second h_step_hyp_22206 h_step_hyp_63414 polynomial_rings_prop_lem_2038 h_step_hyp_31516 h_step_hyp_40546 polynomial_rings_prop_lem_952 p W D S U lam m hU hI ok R ι i l c hc

end Arithmetic2.AllDegreesForm.WittSubspaceNs702

end

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open Arithmetic2.AllDegreesForm PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650

theorem core_arithmetic_eq_lem_12724 : IsCoreArithmeticEqPred1486 := by
  intro hL p _ _ W _ D S U lam m hU hI ok
  obtain ⟨Ω, X, φ, hφ, hX⟩ := S.matrix_linear_prop_lem_788 hU hI ok m (Function.Embedding.refl ℕ)
  have hp : p ≠ 2 := by have := S.val_fld_5902; omega
  obtain ⟨Λ⟩ := hL p m Ω _ X hp
  exact ⟨{ Ω := Ω, X := X, φ := φ, hφ := hφ, val := hX, Λ := Λ }⟩

end Arithmetic2.AllDegreesForm.WittSubspaceNs702

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open Arithmetic2.AllDegreesForm PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

namespace CoreArithmeticNs2214

theorem witt_subspace_eq_lem_1874 {Γ : Type} (a b : SchemesCurvesNs400) (Z : towerBound → Γ) : convex_measure_eq_lem_1760 (a * b) Z = convex_measure_eq_lem_1760 a (convex_measure_eq_lem_1760 b Z) := by
  rfl

theorem core_arithmetic_eq_lem_12090 {Γ : Type} (a : SchemesCurvesNs400) (Z : towerBound → Γ) : convex_measure_eq_lem_1760 a⁻¹ (convex_measure_eq_lem_1760 a Z) = Z := by
  rw [← witt_subspace_eq_lem_1874, inv_mul_cancel]
  rfl

end CoreArithmeticNs2214

open CoreArithmeticNs2214 in
theorem core_arithmetic_eq_lem_14790 : CoreArithmeticNs2214 := by
  intro h_le_hyp_10214 p _ _ W _ D S U lam m hU hUI h_step_hyp_7150 R h h' g v j abs_sum_le_lem_246 hvu hj hg0 hgh h_eq_hyp_9790
  have key := h_le_hyp_10214 core_arithmetic_lt_lem_322 p W D S U lam m hU hUI h_step_hyp_7150
      (Function.Embedding.refl ℕ) R.Ω _ R.X R.φ R.hφ R.Λ (h⁻¹ * h') g v j
    R.val abs_sum_le_lem_246 hvu hj hg0 hgh (fun l hl => by rw [witt_subspace_eq_lem_1874, h_eq_hyp_9790 l hl, core_arithmetic_eq_lem_12090])
  rw [← key, smul_smul, mul_inv_cancel_left]

end Arithmetic2.AllDegreesForm.WittSubspaceNs702

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open Arithmetic2.AllDegreesForm PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

private theorem matrix_eq_of_prime_lem_14 {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ]
    (α : σ) :
    sumZmodDef_2 ((1 : Matrix σ σ (WittSubspaceNs46 p)) α) = mvpolyPolyMvpolyDef_18 (convexMeasureDef_40 (IsCoreArithmeticExistsPred320 σ α) : IsSubmoduleIffPred42 p m) := by
  have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero m) (Fact.out : p.Prime).one_lt⟩
  unfold sumZmodDef_2 mvpolyPolyMvpolyDef_18
  rw [Finset.sum_eq_single α (fun k _ hk => by simp [Matrix.one_apply_ne' hk]) (by simp)]
  simp only [Matrix.one_apply_eq, convexMeasureDef_40, Finsupp.mapRange_single, ZMod.val_one, Nat.cast_one]

private theorem core_arithmetic_eq_zero_of_prime_lem_2 {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] (α : σ) :
    (convexMeasureDef_40 (IsCoreArithmeticExistsPred320 σ α) : IsSubmoduleIffPred42 p m) 0 = 0 := by
  simp [IsCoreArithmeticExistsPred320]

private theorem core_arithmetic_prop_of_prime_lem_4 {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] (α : σ) :
    IsPrimeIffPred22 (convexMeasureDef_40 (IsCoreArithmeticExistsPred320 σ α) : IsSubmoduleIffPred42 p m) :=
  zmod_eq_lem_702 (l := IsCoreArithmeticExistsPred320 σ α) (by simp)

private theorem combinatorics_graph_eq_lem_3244 {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W} [W.IsDense]
    (S : WittSubspaceNs1120 D)
    {U : Set ℝ} {lam : ℝ≥0} (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) {m : ℕ} (g : SchemesCurvesNs400) {a : IsSubmoduleIffPred42 p m}
    (ha : IsPrimeIffPred22 a) {i : ℕ}
    (hi : i ≤ m + 1) :
    g • S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam (Function.Embedding.refl ℕ) (mvpolyPolyDef_42 a i) =
      S.G (artinGaloisDef_1432 U) (m + 1) i (convex_measure_eq_lem_1760 g (polynomial_rings_iff_lem_218 (Function.Embedding.refl ℕ) a)) := by
  rw [S.matrix_linear_eq_lem_7706 (submodule_eq_lem_286 a i), S.matrix_linear_eq_lem_13140 ok.pf ha hi, (S.convex_measure_le_lem_3974 ok.pf hi).eqv g _ (matrix_linear_eq_lem_4522 ha)]

theorem core_arithmetic_le_lem_202 : IsZmodEqPred34 := by
  intro hC p _ _ W _ D S U lam m _ _ ok R σ _ _ E a hE
  unfold coreArithmeticDef_1760 WittSubspaceNs1120.polynomial_rings_mem_lem_2
  rw [MatrixLinearNs370.abs_eq_lem_178]
  refine MatrixLinearNs370.convex_measure_eq_lem_5068 fun α _ => ?_
  rw [MatrixLinearNs370.abs_eq_lem_178]
  refine MatrixLinearNs370.convex_measure_eq_lem_5068 fun j _ => ?_
  have hj : (j : ℕ) + 1 ≤ m + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.1 j.2)
  rw [smul_comm, matrix_eq_of_prime_lem_14 m, R.Λ.int _ _ (core_arithmetic_eq_zero_of_prime_lem_2 m α) (core_arithmetic_prop_of_prime_lem_4 m α) hj,
    R.val _ (.inl (submodule_eq_lem_286 _ _)), combinatorics_graph_eq_lem_3244 S ok _ (core_arithmetic_prop_of_prime_lem_4 m α) hj, hC p m E hE α]

end Arithmetic2.AllDegreesForm.WittSubspaceNs702

end

end
