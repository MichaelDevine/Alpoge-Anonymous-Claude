module
public import Proofs.ArtinGalois.CurveReductionNeZero52
public import Proofs.ArtinGalois.CurveReductionHelpersArtinGaloisEq
public import Proofs.MatrixLinear.CurveReductionMatrixLinearLePart2

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

structure IsMvpolyPolyInfPlaceExistsPred4 {σ : WittSubspaceNs8} {k : Type} [Field k] [IsAlgClosed k] (x : σ.AbsVariant6 → k) : Type 1 where
  K : Type
  [field : Field K]
  [algebra : Algebra k K]
  [fn : CoreArithmeticNs2252 k K]
  ξ : K
  υ : K
  witt_subspace_eq_lem_2302 : WittSubspaceNs8.MatrixLinearNs2520 x ξ υ

attribute [instance] IsMvpolyPolyInfPlaceExistsPred4.field IsMvpolyPolyInfPlaceExistsPred4.algebra IsMvpolyPolyInfPlaceExistsPred4.fn

variable {k : Type} [Field k] [IsAlgClosed k]

instance {σ : WittSubspaceNs8} {x : σ.AbsVariant6 → k} (C : IsMvpolyPolyInfPlaceExistsPred4 x) (p : ℕ) [CharP k p] : CharP C.K p :=
  charP_of_injective_algebraMap (algebraMap k C.K).injective p

theorem WittSubspaceNs8.Core.matrix_linear_nonempty_lem_16 {σ : WittSubspaceNs8} {x : σ.AbsVariant6 → k} (h : WittSubspaceNs8.Core x)
    (hk : ArtinGaloisNs1268 k σ.coreArithmeticDef_362) : Nonempty (IsMvpolyPolyInfPlaceExistsPred4 x) := by
  obtain ⟨K, _, _, _, ξ, υ, hc⟩ := h.log_eventually_lem_42 hk
  exact ⟨{ K := K, ξ := ξ, υ := υ, witt_subspace_eq_lem_2302 := h.witt_subspace_eq_lem_2302 hk hc }⟩

theorem matrix_linear_eq_lem_13626 (k : Type) [Field k] {p c : ℕ} [CharP k p] (h : c < p) : ArtinGaloisNs1268 k c := by
  intro i hi hic h0
  rw [CharP.cast_eq_zero_iff k p] at h0
  have := Nat.le_of_dvd hi h0
  omega

namespace CoreArithmeticNs1012

variable {s : ArtinGaloisNs502} (b : CoreArithmeticNs1012 s k) (C : IsMvpolyPolyInfPlaceExistsPred4 b.core)

def matrixLinearDef_150 (i : CoreArithmeticStruct508 s.σ.g) : C.K :=
  s.σ.artinGaloisDef_68 C.ξ C.υ (WittSubspaceNs8.mvpolyPolyDef_636 b.core) (WittSubspaceNs8.coreArithmeticDef_2572 b.core) (s.basis i)

abbrev matrixLinearDef_1008 (c : s.σ.Γ) : C.K := s.σ.artinGaloisDef_1550 C.ξ C.υ (WittSubspaceNs8.mvpolyPolyDef_636 b.core) (WittSubspaceNs8.coreArithmeticDef_2572 b.core) c

abbrev matrixLinearDef_378 (c : s.σ.Γ) : C.K := s.σ.artinGaloisDef_428 C.ξ C.υ (WittSubspaceNs8.mvpolyPolyDef_636 b.core) (WittSubspaceNs8.coreArithmeticDef_2572 b.core) c

def schemesCurvesDef_380 (η : s.CoreArithmeticStruct60) : C.K := aeval (b.matrixLinearDef_1008 C (s.coreArithmeticDef_2152 η)) (b.mvpolyPolyDef_630 η)

def IsAbsLtPred36 (η : s.CoreArithmeticStruct60) : C.K :=
  aevalAeval (b.matrixLinearDef_1008 C (s.coreArithmeticDef_2152 η)) (b.matrixLinearDef_378 C (s.coreArithmeticDef_2152 η)) (b.derivAbsDef_16 η)

def artin_galois_prop_lem_426 (sc : CoreArithmeticStruct444 s.σ.g → k) (η : s.CoreArithmeticStruct60) : CoreArithmeticStruct444 s.σ.g → C.K :=
  (b.matrixDef_10 sc η).value_2 (b.matrixLinearDef_1008 C (s.coreArithmeticDef_2152 η)) (b.matrixLinearDef_378 C (s.coreArithmeticDef_2152 η))

abbrev matrixLinearDef_1356 : C.K := aeval C.ξ (CoreArithmeticNs2576.coeffSumDef_10 b.branch)

theorem artin_galois_eq_lem_6484 : IsDerivCoeffExistsPred2 k C.ξ :=
  C.witt_subspace_eq_lem_2302.toMatrixLinearNs52.nat_deg_eq_lem_198.deriv_ne_zero_lem_48.2.1

theorem matrix_linear_le_lem_1288 : 2 ≤ genus k C.K :=
  C.witt_subspace_eq_lem_2302.finrank_mem_lem_8 ▸ s.σ.two_le

theorem deriv_ne_zero_lem_44 (c : s.σ.Γ) : ArtinGaloisNs1122 (b.matrixLinearDef_1008 C c) (b.matrixLinearDef_378 C c) (b.mvpolyPolyDef_636 c) :=
  (C.witt_subspace_eq_lem_2302.artin_galois_eq_lem_7100 c).CombinatoricsGraphNs350

theorem deriv_ne_zero_lem_16 (c : s.σ.Γ) : aevalAeval (b.matrixLinearDef_1008 C c) (b.matrixLinearDef_378 C c) (derivative (b.mvpolyPolyDef_636 c)) ≠ 0 :=
  (b.deriv_ne_zero_lem_44 C c).deriv_iff_lem_8.2 (C.witt_subspace_eq_lem_2302.artin_galois_eq_lem_7100 c).IsMvpolyPolyExistsPred114

theorem matrix_linear_mem_lem_2204 (i : CoreArithmeticStruct508 s.σ.g) : b.matrixLinearDef_150 C i ∈ submoduleDef_316 k C.ξ i.1.1 := by
  have hm := C.witt_subspace_eq_lem_2302.mem (s.basis i)
  rw [s.prop_fld_62 i] at hm
  exact hm

theorem deriv_eq_lem_94 (c : s.σ.Γ) (i : CoreArithmeticStruct508 s.σ.g) :
    aevalAeval (b.matrixLinearDef_1008 C c) (b.matrixLinearDef_378 C c) (b.coreArithmeticDef_472 c (s.basis i)) * matrixLinearDef_196 k C.ξ (b.matrixLinearDef_1008 C c) ^ i.1.1 =
      b.matrixLinearDef_150 C i *
        aevalAeval (b.matrixLinearDef_1008 C c) (b.matrixLinearDef_378 C c) (derivative (b.mvpolyPolyDef_636 c)) ^ (i.1.1 * s.σ.coreArithmeticDef_362) := by
  have core_arithmetic_eq_lem_15176 := C.witt_subspace_eq_lem_2302.value c (s.basis i)
  rw [s.prop_fld_62 i] at core_arithmetic_eq_lem_15176
  have h0 := b.deriv_ne_zero_lem_16 C c
  simp only [matrixLinearDef_150, core_arithmetic_eq_lem_15176, WittSubspaceNs8.artinGaloisDef_1016, derivDef_126]
  field_simp

theorem matrix_linear_eq_lem_12142 (sc : CoreArithmeticStruct444 s.σ.g → k) (η : s.CoreArithmeticStruct60) :
    b.artin_galois_prop_lem_426 C sc η (.inr true) = algebraMap k C.K (sc (.inr true)) * b.IsAbsLtPred36 C η :=
  artin_galois_eq_lem_2244

variable {b} (hb : b.ArtinGaloisNs2492)
include hb

private theorem lin_indep_submodule_eq_lem_12 (w : CoreArithmeticNs88 s.σ.g) :
    (LinearIndependent k fun a => b.matrixLinearDef_150 C ⟨w, a⟩) ∧
      Submodule.span k (Set.range fun a => b.matrixLinearDef_150 C ⟨w, a⟩) = submoduleDef_316 k C.ξ w.1 :=
  C.witt_subspace_eq_lem_2302.MatrixLinearStruct10 (hb.independent w) (by have := (Finset.mem_Icc.1 w.2).1; omega)
    (fun a => s.prop_fld_62 ⟨w, a⟩) (Fintype.card_fin _)

theorem ArtinGaloisNs2492.submodule_le_lem_184 (w : CoreArithmeticNs88 s.σ.g) :
    submoduleDef_316 k C.ξ w.1 ≤ Submodule.span k (Set.range fun a => b.matrixLinearDef_150 C ⟨w, a⟩) :=
  (lin_indep_submodule_eq_lem_12 C hb w).2.ge

theorem ArtinGaloisNs2492.matrix_linear_ne_zero_lem_770 (i : CoreArithmeticStruct508 s.σ.g) : b.matrixLinearDef_150 C i ≠ 0 := by
  obtain ⟨w, a⟩ := i
  exact (lin_indep_submodule_eq_lem_12 C hb w).1.ne_zero a

theorem ArtinGaloisNs2492.matrix_linear_eq_lem_9330 (η : s.CoreArithmeticStruct60) : IsDerivCoeffExistsPred2 k (b.schemesCurvesDef_380 C η) := by
  have hX := (C.witt_subspace_eq_lem_2302.artin_galois_eq_lem_7100 (s.coreArithmeticDef_2152 η)).IsMvpolyPolyExistsPred114
  refine (artin_galois_iff_lem_552 hX).2 ?_
  exact hb.artin_galois_ne_zero_lem_42 (b.deriv_ne_zero_lem_44 C _) (b.deriv_ne_zero_lem_16 C _)
    (by rw [artin_galois_eq_lem_9070 hX]; exact one_ne_zero)

theorem ArtinGaloisNs2492.abs_ne_zero_lem_324 (η : s.CoreArithmeticStruct60) : b.IsAbsLtPred36 C η ≠ 0 :=
  hb.deriv_abs_ne_zero_lem (b.deriv_ne_zero_lem_44 C _) (b.deriv_ne_zero_lem_16 C _)

theorem ArtinGaloisNs2492.matrix_linear_eq_lem_11538 (sc : CoreArithmeticStruct444 s.σ.g → k) (η : s.CoreArithmeticStruct60) (i : CoreArithmeticStruct508 s.σ.g) :
    b.artin_galois_prop_lem_426 C sc η (.inl i) * matrixLinearDef_196 k C.ξ (b.schemesCurvesDef_380 C η) ^ i.1.1 =
      algebraMap k C.K (sc (.inl i)) * b.matrixLinearDef_150 C i * b.IsAbsLtPred36 C η ^ i.1.1 :=
  hb.artin_galois_eq_of_deriv_lem_4 (b.deriv_ne_zero_lem_44 C _) (b.deriv_ne_zero_lem_16 C _) (matrixLinearDef_196 k C.ξ) i
    (b.deriv_eq_lem_94 C _ i)

theorem ArtinGaloisNs2492.matrix_linear_prop_lem_1154 {sc : CoreArithmeticStruct444 s.σ.g → k} {η : s.CoreArithmeticStruct60}
    {t : CoreArithmeticNs704 (CoreArithmeticStruct444 s.σ.g) s.coreArithmeticDef_822 k} (ht : t.CoreArithmeticNs294 (b.matrixDef_10 sc η) s.σ.coreArithmeticDef_362 (s.coreArithmeticDef_238 η)) :
    t.MatrixLinearNs622 (b.schemesCurvesDef_380 C η) (b.artin_galois_prop_lem_426 C sc η) :=
  hb.conjecture_proved_entry (b.deriv_ne_zero_lem_44 C _) ht

theorem ArtinGaloisNs2492.core_arithmetic_prop_lem_1658 : s.β.ArtinGaloisNs1884 C.ξ
    (s.σ.artinGaloisDef_68 C.ξ C.υ (WittSubspaceNs8.mvpolyPolyDef_636 b.core) (WittSubspaceNs8.coreArithmeticDef_2572 b.core)) (CoreArithmeticNs2576.coeffSumDef_10 b.branch)
    b.value_2 :=
  hb.branch.core_arithmetic_prop_lem_1658 C.witt_subspace_eq_lem_2302

theorem ArtinGaloisNs2492.matrix_linear_eq_lem_1554 (v : CoreArithmeticStruct4 (Fin s.β.r)) : b.schemesCurvesDef_380 C (.inr v) =
    (b.matrixLinearDef_1356 C - algebraMap k C.K (b.value_2 v.1.2.1)) / algebraMap k C.K (b.value_2 v.1.2.2 - b.value_2 v.1.2.1) := by
  have hx : b.matrixLinearDef_1008 C (s.coreArithmeticDef_2152 (.inr v)) = C.ξ := C.witt_subspace_eq_lem_2302.prop_fld_1428
  rw [schemesCurvesDef_380, hx, artin_galois_eq_lem_7404 hb.branch]

theorem ArtinGaloisNs2492.matrix_linear_eq_lem_5846 (v : CoreArithmeticStruct4 (Fin s.β.r)) :
    b.IsAbsLtPred36 C (.inr v) = aeval (b.schemesCurvesDef_380 C (.inr v)) (coreArithmeticDef_1456 (WittSubspaceNs32.wittSubspaceDef_328 b.value_2) v) := by
  rw [IsAbsLtPred36, artin_galois_eq_lem_4824, artin_galois_eq_lem_8998 hb.branch, schemesCurvesDef_380]

end CoreArithmeticNs1012

end Arithmetic2.CurveReduction
