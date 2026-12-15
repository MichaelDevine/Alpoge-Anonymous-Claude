module
public import Proofs.MatrixLinear.CurveReductionMvpolyPolyInf
public import Proofs.WittSubspace.CurveReductionArtinGaloisNs1010
public import Proofs.CoreArithmetic.CurveReductionAbsLt340
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticEqPart3
public import Proofs.ArtinGalois.CurveReductionArtinGaloisMemPart3

@[expose] public section

noncomputable section

open PlacedTensorLiouville ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial IntermediateField Module Arithmetic2.CurveReduction.WittSubspaceCarryNs
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {s : ArtinGaloisNs502} {A : Type} [CommRing A] {p : ℕ} [Fact p.Prime]

def ArtinGaloisNs1010.matrixMvpolyPolyDef (x : ArtinGaloisNs1010 p A) : A →+* WittSubspaceCarryNs p (MatrixLinearNs370.AlgClosureLoc6 p) := trunc.comp x

theorem ArtinGaloisNs1010.witt_prime_exists_lem (x : ArtinGaloisNs1010 p A) : wittSubspaceDef_76.comp x.matrixMvpolyPolyDef = x.combinatoricsGraphDef_30 := by
  ext a
  simp [ArtinGaloisNs1010.matrixMvpolyPolyDef, ArtinGaloisNs1010.combinatoricsGraphDef_30, WittVector.constantCoeff_apply]

theorem artin_galois_eq_of_prime_lem_132 (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] :
    ∃ g : A →+* WittSubspaceCarryNs p (PrimePrimeStruct2 p A), (∀ a, wittSubspaceDef_76 (g a) = IsWittSubspaceLtPred p a) ∧
      (∀ a, coeffDef_92 (g a) = IsMvpolyPolyWeightedHomogEqPred2 p a) ∧
      ∀ x : ArtinGaloisNs1010 p A, (IsTensorLiouvilleEqPred8 (Pi.evalRingHom (fun _ => MatrixLinearNs370.AlgClosureLoc6 p) x)).comp g = x.matrixMvpolyPolyDef := by
  let ev : ArtinGaloisNs1010 p A → WittSubspaceCarryNs p (PrimePrimeStruct2 p A) →+* WittSubspaceCarryNs p (MatrixLinearNs370.AlgClosureLoc6 p) :=
    fun x => IsTensorLiouvilleEqPred8 (Pi.evalRingHom (fun _ => MatrixLinearNs370.AlgClosureLoc6 p) x)
  have key : ∀ u v : WittSubspaceCarryNs p (PrimePrimeStruct2 p A), (∀ x, ev x u = ev x v) → u = v := by
    intro u v h
    refine witt_subspace_eq_zero_lem_146 (funext fun x => ?_) (funext fun x => ?_)
    · simpa [ev] using congrArg wittSubspaceDef_76 (h x)
    · simpa [ev] using congrArg coeffDef_92 (h x)
  let f : A → WittSubspaceCarryNs p (PrimePrimeStruct2 p A) := fun a => wittDef_16 (IsWittSubspaceLtPred p a) (IsMvpolyPolyWeightedHomogEqPred2 p a)
  have hf : ∀ x a, ev x (f a) = trunc (x a) := fun x a =>
    witt_subspace_eq_zero_lem_146 (by simp [ev, f]) (by simp [ev, f, IsMvpolyPolyWeightedHomogEqPred2])
  refine ⟨{ toFun := f
            map_one' := key _ _ fun x => by rw [hf, map_one, map_one, map_one]
            map_mul' := fun a b => key _ _ fun x => by rw [hf, map_mul, map_mul, map_mul, hf, hf]
            map_zero' := key _ _ fun x => by rw [hf, map_zero, map_zero, map_zero]
            map_add' := fun a b => key _ _ fun x => by rw [hf, map_add, map_add, map_add, hf, hf] },
    fun a => by simp [f], fun a => by simp [f], fun x => RingHom.ext fun a => hf x a⟩

structure ArtinGaloisNs1914 (b : CoreArithmeticNs1012 s A) (x : ArtinGaloisNs1010 p A) : Type 1 where
  polynomial_rings_mem_of_has_deriv_deriv_lem : IsMvpolyPolyInfPlaceExistsPred4 (b.schemesCurvesDef_528 x.combinatoricsGraphDef_30).core
  B : Type
  [commRing : CommRing B]
  [algebra : Algebra (WittSubspaceCarryNs p (MatrixLinearNs370.AlgClosureLoc6 p)) B]
  M : CoreArithmeticNs3300 p (MatrixLinearNs370.AlgClosureLoc6 p) polynomial_rings_mem_of_has_deriv_deriv_lem.K B
  z : B
  convex_measure_mem_lem_62 : M.ArtinGaloisStruct12 = polynomial_rings_mem_of_has_deriv_deriv_lem.ξ
  artin_galois_eq_of_prime_lem_52 : M.red z = polynomial_rings_mem_of_has_deriv_deriv_lem.υ
  val_fld_4152 : WittSubspaceNs8.CoreArithmeticNs3212 (b.schemesCurvesDef_528 x.matrixMvpolyPolyDef).core M z
  family : MatrixLinearNs2676 M (WittSubspaceNs8.matrixLinearDef_334 (b.schemesCurvesDef_528 x.matrixMvpolyPolyDef).core M.coord z)

attribute [instance] ArtinGaloisNs1914.commRing ArtinGaloisNs1914.algebra

variable {b : CoreArithmeticNs1012 s A} {x : ArtinGaloisNs1010 p A}

private theorem artin_galois_eq_lem_9958 (x : ArtinGaloisNs1010 p A) :
    WittSubspaceNs8.coeffDef_52 (b.schemesCurvesDef_528 x.matrixMvpolyPolyDef).core = (b.schemesCurvesDef_528 x.combinatoricsGraphDef_30).core :=
  funext fun l => RingHom.congr_fun x.witt_prime_exists_lem (b.core l)

theorem CoreArithmeticNs1012.ArtinGaloisNs2492.artin_galois_nonempty_lem_10 (hb : b.ArtinGaloisNs2492) (hp : s.σ.coreArithmeticDef_362 < p) (x : ArtinGaloisNs1010 p A) :
    Nonempty (ArtinGaloisNs1914 b x) := by
  obtain ⟨C⟩ := (hb.map x.combinatoricsGraphDef_30).core.matrix_linear_nonempty_lem_16 (matrix_linear_eq_lem_13626 (MatrixLinearNs370.AlgClosureLoc6 p) hp)
  have hA : WittSubspaceNs8.MatrixLinearNs2520 (WittSubspaceNs8.coeffDef_52 (b.schemesCurvesDef_528 x.matrixMvpolyPolyDef).core) C.ξ C.υ := by
    rw [artin_galois_eq_lem_9958]
    exact C.witt_subspace_eq_lem_2302
  obtain ⟨B, _, _, M, z, hbase, h_step_hyp_26672, hw⟩ := (hb.map x.matrixMvpolyPolyDef).core.MatrixLinearStruct344 hA
  obtain ⟨F⟩ := hw.matrix_linear_nonempty_lem_6
  exact ⟨{ polynomial_rings_mem_of_has_deriv_deriv_lem := C, B := B, M := M, z := z, convex_measure_mem_lem_62 := hbase, artin_galois_eq_of_prime_lem_52 := h_step_hyp_26672, val_fld_4152 := hw, family := F }⟩

namespace ArtinGaloisNs1914

variable (C : ArtinGaloisNs1914 b x)

abbrev SchemesCurvesStruct118 (i : CoreArithmeticStruct508 s.σ.g) : C.polynomial_rings_mem_of_has_deriv_deriv_lem.K := (b.schemesCurvesDef_528 x.combinatoricsGraphDef_30).matrixLinearDef_150 C.polynomial_rings_mem_of_has_deriv_deriv_lem i

def artinGaloisDef_550 (i j : CoreArithmeticStruct508 s.σ.g) (m : ℕ) : MatrixLinearNs370.AlgClosureLoc6 p := C.family.matrixLinearDef_586 (C.SchemesCurvesStruct118 i ^ m * C.SchemesCurvesStruct118 j)

theorem artin_galois_mem_lem {i j : CoreArithmeticStruct508 s.σ.g} {m : ℕ} (h : i.1.1 * m + j.1.1 = p + 1) :
    C.SchemesCurvesStruct118 i ^ m * C.SchemesCurvesStruct118 j ∈ submoduleDef_316 (MatrixLinearNs370.AlgClosureLoc6 p) C.polynomial_rings_mem_of_has_deriv_deriv_lem.ξ (p + 1) := by
  have hm := prod_mem_lem_370 (k := MatrixLinearNs370.AlgClosureLoc6 p) (f := fun _ : Fin m => C.SchemesCurvesStruct118 i)
    (fun _ => (b.schemesCurvesDef_528 x.combinatoricsGraphDef_30).matrix_linear_mem_lem_2204 C.polynomial_rings_mem_of_has_deriv_deriv_lem i) ((b.schemesCurvesDef_528 x.combinatoricsGraphDef_30).matrix_linear_mem_lem_2204 C.polynomial_rings_mem_of_has_deriv_deriv_lem j)
  rwa [Fin.prod_const, h] at hm

omit C in
theorem artin_galois_eq_lem_1718 : WittSubspaceNs8.coeffDef_52 (b.schemesCurvesDef_528 x.matrixMvpolyPolyDef).core = (b.schemesCurvesDef_528 x.combinatoricsGraphDef_30).core :=
  artin_galois_eq_lem_9958 x

omit C in
theorem artin_galois_exists_lem_214 : WittSubspaceNs8.coeffDef_52 (b.schemesCurvesDef_528 x.matrixMvpolyPolyDef).branch = (b.schemesCurvesDef_528 x.combinatoricsGraphDef_30).branch :=
  funext fun l => RingHom.congr_fun x.witt_prime_exists_lem (b.branch l)

theorem artin_galois_exists_lem_466 (hb : b.ArtinGaloisNs2492) (i : CoreArithmeticStruct508 s.σ.g) (w : CoreArithmeticNs88 s.σ.g) {m : ℕ}
    (hp : i.1.1 * (m + 1) + 2 ≤ p) (h : i.1.1 * m + w.1 = p + 1) : ∃ a, C.artinGaloisDef_550 i ⟨w, a⟩ m ≠ 0 := by
  have hb' := hb.map x.combinatoricsGraphDef_30
  have hx := C.val_fld_4152.IsMvpolyPolyExistsPred114
  have he := (b.schemesCurvesDef_528 x.combinatoricsGraphDef_30).matrix_linear_mem_lem_2204 C.polynomial_rings_mem_of_has_deriv_deriv_lem i
  have hη := hb'.submodule_le_lem_184 C.polynomial_rings_mem_of_has_deriv_deriv_lem w
  rw [← C.convex_measure_mem_lem_62] at he hη
  exact (C.family.matrix_linear_mem_lem_2382 hx C.val_fld_4152.matrix_linear_eq_lem_10104).artin_galois_exists_of_submodule_lem_2 hx
    ((b.schemesCurvesDef_528 x.combinatoricsGraphDef_30).matrix_linear_le_lem_1288 C.polynomial_rings_mem_of_has_deriv_deriv_lem) hp h he (hb'.matrix_linear_ne_zero_lem_770 C.polynomial_rings_mem_of_has_deriv_deriv_lem i) hη

end ArtinGaloisNs1914

end Arithmetic2.CurveReduction
