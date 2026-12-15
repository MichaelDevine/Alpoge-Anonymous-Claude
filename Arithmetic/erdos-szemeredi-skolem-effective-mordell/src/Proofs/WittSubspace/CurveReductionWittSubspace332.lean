module
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticNs88
public import Proofs.MatrixLinear.CurveReductionAbelianHeightsExists
public import Proofs.ArtinGalois.CurveReductionMatrixLinearNs2866
public import Proofs.ArtinGalois.CurveReductionCoeffSum14

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

abbrev wittSubspaceDef_332 (g : ℕ) : ℕ := 8 * (8 * g - 8) ^ 4

abbrev CoreArithmeticNs2422 (g d : ℕ) : Type := Fin 3 → Fin (abelianHeightsDef_646 g d) → Fin (wittSubspaceDef_332 g + 1)

def SchemesCurvesNs262.IsPrimeSpectrumPropPred34 {g d : ℕ} (X : SchemesCurvesNs262 g d) (e : Fin (abelianHeightsDef_646 g d) → X.K) {l : HeightOneSpectrum (𝓞 X.F)}
    (r : WittSubspaceNs820 X.K X.convex_measure_eq_lem_122 X.L l) (la la' : CoreArithmeticNs2422 g d) : Prop :=
  ∃ (e' : Fin (abelianHeightsDef_646 g d) → r.val_fld_3638) (G G' : r.matrixLinearDef_232[X][Y]),
    (∀ a, e' a = r.reduction.combinatoricsGraphDef_30 (algebraMap X.K X.L (e a / matrixLinearDef_196 X.F X.x r.coord ^ 4))) ∧
    ArtinGaloisNs2528 (((4 : ℕ) : ℤ) • submoduleSuppDef r.matrixLinearDef_232 (r.reduction.combinatoricsGraphDef_30 (algebraMap X.K X.L r.coord)))
      (artinGaloisDef_1340 e' la) G ∧
    ArtinGaloisNs2528 (((4 : ℕ) : ℤ) • submoduleSuppDef r.matrixLinearDef_232 (r.reduction.combinatoricsGraphDef_30 (algebraMap X.K X.L r.coord)))
      (artinGaloisDef_1340 e' la') G' ∧
    ∀ P : CoreArithmeticNs226 r.matrixLinearDef_232 r.val_fld_3638,
      (P.1 (artinGaloisDef_278 (artinGaloisDef_1340 e' la)) ≤ 1 ∧ P.1 (aeval (artinGaloisDef_278 (artinGaloisDef_1340 e' la)) (derivDef_84 (8 * g - 8) G)) = 1) ∨
        ArtinGaloisNs3078 (artinGaloisDef_278 (artinGaloisDef_1340 e' la')) (artinGaloisDef_1564 (artinGaloisDef_1340 e' la')) G' P

variable {s : ArtinGaloisNs502} {d : ℕ}

structure ArtinGaloisNs1470 (la : s.σ.Γ → CoreArithmeticNs2422 s.σ.g d) (X : SchemesCurvesNs262 s.σ.g d) (e : Fin (abelianHeightsDef_646 s.σ.g d) → X.K) where
  G : s.σ.Γ → X.F[X][Y]
  π : X.F[X]
  a : Fin s.β.r → X.F
  pair : HeightOneSpectrum (𝓞 X.F) → s.σ.Γ × s.σ.Γ
  schemes_curves_mem_lem_198 : ∀ c, X.PolynomialRingsNs2092 e (la c) (G c)
  covers : X.CoreArithmeticNs150 e (la (s.σ.base 0)) (la (s.σ.base 1)) (G (s.σ.base 0)) (G (s.σ.base 1))
  simple : ∀ P : CoreArithmeticNs226 X.convex_measure_eq_lem_122 X.L,
    P.nat_deg_exists_lem (algebraMap X.K X.L (artinGaloisDef_1340 e (la s.σ.polynomial_rings_eq_lem_6236) 0)) + X.abelian_heights_exists_lem_138 P ≤ 1
  monic : CoreArithmeticNs3424 s.β.d π
  two_le : 2 ≤ s.β.r
  injective : Function.Injective a
  branch : ∀ t : X.L, t = algebraMap X.K X.L (aeval (artinGaloisDef_278 (artinGaloisDef_1340 e (la s.σ.polynomial_rings_eq_lem_6236))) π) →
    ∀ P : CoreArithmeticNs226 X.convex_measure_eq_lem_122 X.L, P.1 (algebraMap X.K X.L (artinGaloisDef_278 (artinGaloisDef_1340 e (la s.σ.polynomial_rings_eq_lem_6236)))) ≤ 1 →
      (∀ i, P.ev t ≠ algebraMap X.F X.convex_measure_eq_lem_122 (a i)) → P.nat_deg_exists_lem (t - algebraMap X.convex_measure_eq_lem_122 X.L (P.ev t)) = 1
  coreArithmeticDef_826 : ∀ l (hl : l ∉ X.S), X.IsPrimeSpectrumPropPred34 e (X.place l hl) (la (pair l).1) (la (pair l).2)

private theorem SchemesCurvesNs262.witt_subspace_eq_lem_2202 {g d : ℕ} (X : SchemesCurvesNs262 g d) {T : X.K} (hT : Transcendental X.F T) :
    matrixLinearDef_196 X.F T X.x * matrixLinearDef_196 X.F X.x T = 1 := by
  apply (algebraMap X.K X.L).injective
  have hTs := artin_galois_eq_lem_8542 X.convex_measure_eq_lem_122 X.L hT
  have h := artin_galois_eq_lem_5720 hTs (artin_galois_eq_lem_8542 X.convex_measure_eq_lem_122 X.L X.transcendental) (algebraMap X.K X.L T)
  rw [artin_galois_eq_lem_9070 hTs] at h
  rw [map_mul, map_one, artin_galois_eq_lem_6052 X.convex_measure_eq_lem_122 X.L hT, artin_galois_eq_lem_6052 X.convex_measure_eq_lem_122 X.L X.transcendental]
  exact h.symm

private theorem witt_subspace_ne_zero_lem_180 {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (r : CoreArithmeticNs2110 ι → F)
    (v : CoreArithmeticStruct4 ι) : coreArithmeticDef_1456 r v ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun l _ => ?_
  unfold WittSubspaceNs32.wittSubspaceDef_452
  split_ifs
  · exact X_sub_C_ne_zero _
  · intro h
    have h0 := congrArg (fun p => coeff p 0) h
    simp at h0

def ArtinGaloisNs502.wittSubspaceDef_754 (s : ArtinGaloisNs502) : ℕ := s.σ.coreArithmeticDef_362 ^ 2 + s.β.r

def ArtinGaloisNs502.logSumDef_4 (s : ArtinGaloisNs502) : ℕ :=
  Fintype.card (CoreArithmeticStruct444 s.σ.g) * s.coreArithmeticDef_822 * ((8 * s.σ.coreArithmeticDef_362 + 2) * s.wittSubspaceDef_754)

namespace ArtinGaloisNs1470

variable {la : s.σ.Γ → CoreArithmeticNs2422 s.σ.g d} {X : SchemesCurvesNs262 s.σ.g d} {e : Fin (abelianHeightsDef_646 s.σ.g d) → X.K} (C : ArtinGaloisNs1470 la X e)

abbrev artinGaloisDef_1550 (_C : ArtinGaloisNs1470 la X e) (c : s.σ.Γ) : X.K := artinGaloisDef_278 (artinGaloisDef_1340 e (la c))

abbrev artinGaloisDef_428 (_C : ArtinGaloisNs1470 la X e) (c : s.σ.Γ) : X.K := artinGaloisDef_1564 (artinGaloisDef_1340 e (la c))

abbrev matrixDef_20 (c : s.σ.Γ) : X.K := aevalAeval (C.artinGaloisDef_1550 c) (C.artinGaloisDef_428 c) (derivative (C.G c))

def schemesCurvesDef_380 : s.CoreArithmeticStruct60 → X.K
  | .inl c => C.artinGaloisDef_1550 c
  | .inr v => (aeval (C.artinGaloisDef_1550 s.σ.polynomial_rings_eq_lem_6236) C.π - algebraMap X.F X.K (C.a v.1.2.1)) /
      algebraMap X.F X.K (C.a v.1.2.2 - C.a v.1.2.1)

def IsAbsLtPred36 : s.CoreArithmeticStruct60 → X.K
  | .inl c => C.matrixDef_20 c ^ s.σ.coreArithmeticDef_362
  | .inr v => aeval (C.schemesCurvesDef_380 (.inr v)) (coreArithmeticDef_1456 (WittSubspaceNs32.wittSubspaceDef_328 C.a) v)

private theorem artin_galois_lt_lem_484 : 0 < s.σ.coreArithmeticDef_362 := by
  have := s.σ.two_le
  unfold WittSubspaceNs8.coreArithmeticDef_362
  omega

private theorem nat_deg_eq_lem_110 (c : s.σ.Γ) : CoreArithmeticNs3424 s.σ.coreArithmeticDef_362 (C.G c) := by
  have e : (C.G c).natDegree = s.σ.coreArithmeticDef_362 := (C.schemes_curves_mem_lem_198 c).coeff_nat_deg_eq_lem s.σ.two_le
  refine ⟨?_, e.le⟩
  rw [← e]
  exact (C.schemes_curves_mem_lem_198 c).artin_galois_eq_lem_3658.monic.coeff_natDegree

private theorem witt_subspace_ne_zero_lem_136 (v : CoreArithmeticStruct4 (Fin s.β.r)) :
    algebraMap X.F X.K (C.a v.1.2.2 - C.a v.1.2.1) ≠ 0 :=
  (_root_.map_ne_zero _).2 (sub_ne_zero.2 (C.injective.ne v.2.1.symm))

private theorem poly_eq_lem_354 (v : CoreArithmeticStruct4 (Fin s.β.r)) : aeval (C.artinGaloisDef_1550 s.σ.polynomial_rings_eq_lem_6236) C.π =
    aeval (C.schemesCurvesDef_380 (.inr v)) (Polynomial.C (C.a v.1.2.2 - C.a v.1.2.1) * Polynomial.X + Polynomial.C (C.a v.1.2.1)) := by
  rw [map_add, map_mul, aeval_C, aeval_C, aeval_X]
  simp only [schemesCurvesDef_380]
  rw [mul_div_cancel₀ _ (C.witt_subspace_ne_zero_lem_136 v), sub_add_cancel]

private theorem witt_subspace_eq_lem_258 (v : CoreArithmeticStruct4 (Fin s.β.r)) :
    X.F⟮C.schemesCurvesDef_380 (.inr v)⟯ = X.F⟮aeval (C.artinGaloisDef_1550 s.σ.polynomial_rings_eq_lem_6236) C.π⟯ := by
  refine le_antisymm (adjoin_simple_le_iff.2 ?_) (adjoin_simple_le_iff.2 ?_)
  · simp only [schemesCurvesDef_380]
    exact div_mem (sub_mem (mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ _)) (IntermediateField.algebraMap_mem _ _)
  · rw [C.poly_eq_lem_354 v, map_add, map_mul, aeval_C, aeval_C, aeval_X]
    exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ _) (mem_adjoin_simple_self _ _)) (IntermediateField.algebraMap_mem _ _)

theorem abs_eq_lem_746 (η : s.CoreArithmeticStruct60) : Transcendental X.F (C.schemesCurvesDef_380 η) := by
  cases η with
  | inl c => exact (C.schemes_curves_mem_lem_198 c).artin_galois_eq_lem_3658.transcendental
  | inr v =>
    have H := (C.schemes_curves_mem_lem_198 s.σ.polynomial_rings_eq_lem_6236).artin_galois_eq_lem_3658.artin_galois_prop_lem_2520 s.β.d_pos C.monic
    rw [C.poly_eq_lem_354 v] at H
    exact (transcendental_aeval_iff.1 H).1

theorem finrank_nat_deg_abs_eq_lem (η : s.CoreArithmeticStruct60) : finrank X.F⟮C.schemesCurvesDef_380 η⟯ X.K = s.σ.coreArithmeticDef_362 * s.coreArithmeticDef_238 η := by
  cases η with
  | inl c =>
    change finrank X.F⟮C.artinGaloisDef_1550 c⟯ X.K = s.σ.coreArithmeticDef_362 * 1
    rw [mul_one, ← (C.schemes_curves_mem_lem_198 c).artin_galois_eq_lem_3658.natDegree_eq]
    exact (C.schemes_curves_mem_lem_198 c).coeff_nat_deg_eq_lem s.σ.two_le
  | inr v =>
    change finrank X.F⟮C.schemesCurvesDef_380 (.inr v)⟯ X.K = s.σ.coreArithmeticDef_362 * s.β.d
    rw [C.witt_subspace_eq_lem_258 v]
    exact (C.schemes_curves_mem_lem_198 s.σ.polynomial_rings_eq_lem_6236).artin_galois_eq_lem_3658.finrank_eq_lem_136 (C.nat_deg_eq_lem_110 _) artin_galois_lt_lem_484 s.β.d_pos C.monic

theorem witt_subspace_lt_lem_138 (η : s.CoreArithmeticStruct60) : FiniteDimensional X.F⟮C.schemesCurvesDef_380 η⟯ X.K := by
  have hd : 0 < s.coreArithmeticDef_238 η := by cases η <;> simp [ArtinGaloisNs502.coreArithmeticDef_238, s.β.d_pos]
  exact Module.finite_of_finrank_pos (by rw [C.finrank_nat_deg_abs_eq_lem]; exact Nat.mul_pos artin_galois_lt_lem_484 hd)

theorem abs_ne_zero_lem_324 (η : s.CoreArithmeticStruct60) : C.IsAbsLtPred36 η ≠ 0 := by
  cases η with
  | inl c => exact pow_ne_zero _ (C.schemes_curves_mem_lem_198 c).matrix_linear_ne_zero_lem_18.2.1
  | inr v => exact fun h => C.abs_eq_lem_746 (.inr v) ⟨_, witt_subspace_ne_zero_lem_180 _ v, h⟩

theorem witt_subspace_ne_zero_lem_286 (η : s.CoreArithmeticStruct60) :
    matrixLinearDef_196 X.F (C.schemesCurvesDef_380 η) X.x ≠ 0 ∧ matrixLinearDef_196 X.F (C.schemesCurvesDef_380 η) X.x * matrixLinearDef_196 X.F X.x (C.schemesCurvesDef_380 η) = 1 := by
  have h := X.witt_subspace_eq_lem_2202 (C.abs_eq_lem_746 η)
  exact ⟨left_ne_zero_of_mul_eq_one h, h⟩

def matrixDef_10 (η : s.CoreArithmeticStruct60) : Frame X.F X.K where
  T := C.schemesCurvesDef_380 η
  μ := C.IsAbsLtPred36 η * matrixLinearDef_196 X.F (C.schemesCurvesDef_380 η) X.x
  transcendental := C.abs_eq_lem_746 η
  finite := C.witt_subspace_lt_lem_138 η
  val_fld_3840 := mul_ne_zero (C.abs_ne_zero_lem_324 η) (C.witt_subspace_ne_zero_lem_286 η).1

def infPlaceFinPlacePrimeSpectrumDef (l : HeightOneSpectrum (𝓞 X.F)) : Set (CoreArithmeticNs2110 (Fin s.β.r)) :=
  WittSubspaceNs32.IsAbsNePred12 (FinitePlace.mk l).1 C.a 1

def cardInfPlaceDef (v : InfinitePlace X.F) : Set (CoreArithmeticNs2110 (Fin s.β.r)) :=
  WittSubspaceNs32.IsAbsNePred12 v.1 C.a (Fintype.card (Fin s.β.r) + 1)

def primeSpectrumAbsDef (Q : Set (CoreArithmeticNs2110 (Fin s.β.r))) : Set s.CoreArithmeticStruct60 := Sum.inr '' {v | IsCoreArithmeticEqPred1034 Q v}

theorem witt_subspace_prop_of_prime_spectrum_lem_4 (hT : CoreArithmeticStruct80) (l : HeightOneSpectrum (𝓞 X.F)) (i : Fin s.β.r) :
    WittSubspaceNs32.ArtinGaloisNs2378 (C.infPlaceFinPlacePrimeSpectrumDef l) Finset.univ i := by
  have hna : IsNonarchimedean (FinitePlace.mk l).1 := fun x y => by
    simpa [FinitePlace.coe_apply] using (FinitePlace.mk l).add_le x y
  exact hT.val_fld_2788 (Fin s.β.r) X.F _ C.a C.injective hna i

theorem witt_subspace_prop_of_inf_place_lem (hT : CoreArithmeticStruct80) (v : InfinitePlace X.F) (i : Fin s.β.r) :
    WittSubspaceNs32.ArtinGaloisNs2378 (C.cardInfPlaceDef v) Finset.univ i :=
  hT.val_fld_5848 (Fin s.β.r) X.F v.1 C.a C.injective i

open Classical in
def mvpolyPolyDef_368 (hT : CoreArithmeticStruct80) : MatrixLinearNs2866 X.F X.K s.CoreArithmeticStruct60 where
  frame := C.matrixDef_10
  prime_spectrum_fld_2 l := if l ∈ X.S then primeSpectrumAbsDef (C.infPlaceFinPlacePrimeSpectrumDef l) else {.inl (C.pair l).1}
  inf_place_fld_4 v := primeSpectrumAbsDef (C.cardInfPlaceDef v)
  prop_fld_1794 l := by
    split_ifs
    · obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := core_arithmetic_exists_of_card_lem (C.witt_subspace_prop_of_prime_spectrum_lem_4 hT l ⟨0, by have := C.two_le; omega⟩)
        (by rw [Finset.card_univ, Fintype.card_fin]; exact C.two_le)
      exact ⟨_, v, core_arithmetic_eq_lem_15176, rfl⟩
    · exact Set.singleton_nonempty _
  prop_fld_2010 v := by
    obtain ⟨w, hw⟩ := core_arithmetic_exists_of_card_lem (C.witt_subspace_prop_of_inf_place_lem hT v ⟨0, by have := C.two_le; omega⟩)
      (by rw [Finset.card_univ, Fintype.card_fin]; exact C.two_le)
    exact ⟨_, w, hw, rfl⟩

def artin_galois_prop_lem_426 (f : CoreArithmeticStruct508 s.σ.g → X.K) (η : s.CoreArithmeticStruct60) : CoreArithmeticStruct444 s.σ.g → X.K
  | .inl i => (C.matrixDef_10 η).triv i.1.1 (f i)
  | .inr true => C.IsAbsLtPred36 η
  | .inr false => C.artinGaloisDef_428 (s.coreArithmeticDef_2152 η)

structure ArtinGaloisNs766 (f : CoreArithmeticStruct508 s.σ.g → X.K) (b : CoreArithmeticNs1012 s X.F) : Prop where
  artin_galois_prop_lem_1308 : b.ArtinGaloisNs2492
  mvpolyPolyDef_636 : ∀ c, b.mvpolyPolyDef_636 c = C.G c
  poly : CoreArithmeticNs2576.coeffSumDef_10 b.branch = C.π
  value : b.value_2 = C.a
  coreArithmeticDef_472 : ∀ c i, aevalAeval (C.artinGaloisDef_1550 c) (C.artinGaloisDef_428 c) (b.coreArithmeticDef_472 c (s.basis i)) * matrixLinearDef_196 X.F X.x (C.artinGaloisDef_1550 c) ^ i.1.1 =
    f i * C.matrixDef_20 c ^ (i.1.1 * s.σ.coreArithmeticDef_362)
  artin_galois_eq_lem_7100 : ∃ t : X.F, t ≠ 0 ∧ ∀ c c' j,
    aevalAeval (C.artinGaloisDef_1550 c) (C.artinGaloisDef_428 c) (b.coreArithmeticDef_472 c (s.σ.s c' j)) * matrixLinearDef_196 X.F X.x (C.artinGaloisDef_1550 c) ^ 4 =
      t • artinGaloisDef_1340 e (la c') j * C.matrixDef_20 c ^ (4 * s.σ.coreArithmeticDef_362)

end ArtinGaloisNs1470

end Arithmetic2.CurveReduction
