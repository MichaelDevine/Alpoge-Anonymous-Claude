module
public import Proofs.WittSubspace.AbelianHeightsWittSubspaceEqPart3
public import Proofs.MatrixLinear.AbelianHeightsLiftMatrixLinear380
public import Proofs.MatrixLinear.AbelianHeightsBoundMatrixLinear1530
public import Proofs.MatrixLinear.MatrixLinearNs88LocalDetMemMatrix
public import Proofs.MatrixLinear.MatrixLinearNs88SumProdMem
public import Proofs.SchemesCurves.MatrixLinearNs88SchemesCurvesLe

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial Arithmetic2.PolynomialRingsNs260 Arithmetic2.MatrixLinearNs88 TensorProduct

variable {g M : ℕ}

theorem matrix_linear_eq_lem_3722 {A : Type} [CommRing A] [IsDomain A] [Algebra ℚ A] {a : A} (ha : a ≠ 0) :
    Algebra.trdeg ℚ (Localization.Away a) = Algebra.trdeg ℚ A := by
  have hle := powers_le_nonZeroDivisors_of_noZeroDivisors ha
  have := (faithfulSMul_iff_algebraMap_injective A (Localization.Away a)).2 (IsLocalization.injective _ hle)
  have : FaithfulSMul ℚ A := (faithfulSMul_iff_algebraMap_injective ℚ A).2 (algebraMap ℚ A).injective
  have := IsLocalization.isAlgebraic (Localization.Away a) (Submonoid.powers a)
  have : IsDomain (Localization.Away a) := IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.Away a) hle
  have h0 : Algebra.trdeg A (Localization.Away a) = 0 := trdeg_eq_zero
  rw [← trdeg_add_eq ℚ A (A := Localization.Away a), h0, add_zero]

theorem matrix_linear_eq_zero_lem_482 {M : ℕ} (f : Frame g M) {i j : matrixDef_596 g} (hij : i ≠ j) :
    cardDef_72 (Function.update (fun s => matrixSumMatrixDef_10 M (f s)) i (matrixSumMatrixDef_10 M (f j))) = 0 := by
  rw [cardDef_72, MatrixLinearNs2920.matrixDetDerivDef, Matrix.det_zero_of_row_eq hij]
  · simp
  · funext t
    simp only [Matrix.of_apply, Function.update_self, Function.update_of_ne hij.symm]

theorem matrix_linear_prop_lem_834 {B : Type} [CommRing B] [Algebra B (CoreArithmeticStruct348 g)]
    {h : combinatoricsGraphDef_64 g} (hh : h ∈ IsAbsMemPred30 g M)
    (hB : ∀ x : CoreArithmeticStruct348 g, x ∈ (algebraMap B (CoreArithmeticStruct348 g)).range ↔
      ∃ (m : ℕ) (F : combinatoricsGraphDef_64 g), F ∈ IsAbsMemPred30 g M ∧ x * injDef_124 g h ^ m = injDef_124 g F)
    (f : Frame g M) (i : matrixDef_596 g) (E : Derivation ℂ (CoreArithmeticStruct348 g) (CoreArithmeticStruct348 g))
    (hE : ∀ F : combinatoricsGraphDef_64 g, E (injDef_124 g F) =
      injDef_124 g (cardDef_72 (Function.update (fun s => matrixSumMatrixDef_10 M (f s)) i F)))
    {x : CoreArithmeticStruct348 g} (hx : x ∈ (algebraMap B (CoreArithmeticStruct348 g)).range) :
    E x ∈ (algebraMap B (CoreArithmeticStruct348 g)).range := by
  obtain ⟨m, F, hF, hxF⟩ := (hB x).1 hx
  set J : combinatoricsGraphDef_64 g → combinatoricsGraphDef_64 g := fun G => cardDef_72 (Function.update (fun s => matrixSumMatrixDef_10 M (f s)) i G)
  have h1 := congrArg E hxF
  rw [Derivation.leibniz, Derivation.leibniz_pow, hE, hE, smul_eq_mul, smul_eq_mul, nsmul_eq_mul,
    smul_eq_mul] at h1
  refine (hB _).2 ⟨m + m, J F * h ^ m - (m : combinatoricsGraphDef_64 g) * F * h ^ (m - 1) * J h, ?_, ?_⟩
  · exact sub_mem (mul_mem (matrix_linear_mem_lem_682 hF f i) (pow_mem hh m))
      (mul_mem (mul_mem (mul_mem (Subalgebra.natCast_mem _ m) hF) (pow_mem hh _))
        (matrix_linear_mem_lem_682 hh f i))
  · rw [map_sub, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_natCast, ← hxF]
    linear_combination injDef_124 g h ^ m * h1

theorem matrix_linear_le_of_inj_lem {B : Type} [CommRing B] [Algebra B (CoreArithmeticStruct348 g)] [Algebra ℚ B]
    (hinj : Function.Injective (algebraMap B (CoreArithmeticStruct348 g))) {h : combinatoricsGraphDef_64 g} (hh : h ∈ IsAbsMemPred30 g M)
    (hh₀ : h ≠ 0) (hB : ∀ b : B, ∃ (m : ℕ) (F : combinatoricsGraphDef_64 g), F ∈ IsAbsMemPred30 g M ∧
      algebraMap B (CoreArithmeticStruct348 g) b * injDef_124 g h ^ m = injDef_124 g F) :
    Algebra.trdeg ℚ B ≤ Algebra.trdeg ℚ (IsAbsMemPred30 g M) := by
  let h' : IsAbsMemPred30 g M := ⟨h, hh⟩
  have hh' : h' ≠ 0 := fun e => hh₀ (congrArg Subtype.val e)
  let φ : IsAbsMemPred30 g M →+* CoreArithmeticStruct348 g := (injDef_124 g).toRingHom.comp (IsAbsMemPred30 g M).val.toRingHom
  have hφ : Function.Injective φ := inj_eq_lem_94.comp Subtype.val_injective
  have h_ne_zero_hyp_700 : φ h' ≠ 0 := (map_ne_zero_iff φ hφ).2 hh'
  have hunit : ∀ s : Submonoid.powers h', IsUnit (φ s) := by
    rintro ⟨_, n, rfl⟩
    exact (map_pow φ h' n).symm ▸ (h_ne_zero_hyp_700.isUnit.pow n)
  let L := Localization.Away h'
  let ψ : L →+* CoreArithmeticStruct348 g := IsLocalization.lift (M := Submonoid.powers h') hunit
  have hle : Submonoid.powers h' ≤ nonZeroDivisors (IsAbsMemPred30 g M) :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hh'
  have hL : Function.Injective (algebraMap (IsAbsMemPred30 g M) L) := IsLocalization.injective L hle
  have hψ : Function.Injective ψ := (IsLocalization.lift_injective_iff hunit).2 fun x y =>
    ⟨fun e => congrArg φ (hL e), fun e => congrArg _ (hφ e)⟩
  let matrix_linear_eq_lem_546 : L →ₐ[ℚ] CoreArithmeticStruct348 g := ψ.toRatAlgHom
  have hmem : ∀ b : B, (algebraMap B (CoreArithmeticStruct348 g)).toRatAlgHom b ∈ matrix_linear_eq_lem_546.range := by
    intro b
    obtain ⟨m, F, hF, hbF⟩ := hB b
    let s : Submonoid.powers h' := ⟨h' ^ m, m, rfl⟩
    refine ⟨IsLocalization.mk' L (⟨F, hF⟩ : IsAbsMemPred30 g M) s, ?_⟩
    have hs := congrArg ψ (IsLocalization.mk'_spec L (⟨F, hF⟩ : IsAbsMemPred30 g M) s)
    rw [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at hs
    have deriv_coeff_nat_deg_le_lem_6 : φ (s : IsAbsMemPred30 g M) = φ h' ^ m := map_pow φ h' m
    rw [deriv_coeff_nat_deg_le_lem_6] at hs
    refine mul_right_cancel₀ (pow_ne_zero m h_ne_zero_hyp_700) ?_
    exact hs.trans hbF.symm
  calc Algebra.trdeg ℚ B ≤ Algebra.trdeg ℚ matrix_linear_eq_lem_546.range :=
        trdeg_le_of_injective (((algebraMap B (CoreArithmeticStruct348 g)).toRatAlgHom).codRestrict _ hmem)
          fun a b e => hinj (congrArg Subtype.val e)
    _ = Algebra.trdeg ℚ L := (AlgEquiv.ofInjective matrix_linear_eq_lem_546 hψ).trdeg_eq.symm
    _ = Algebra.trdeg ℚ (IsAbsMemPred30 g M) := matrix_linear_eq_lem_3722 hh'

theorem matrix_linear_le_lem_1376 {R K : Type} [CommRing R] [Field K] [Algebra R K] (h : R) {N : ℕ}
    (hN : (N : K) ≠ 0) : matrixLinearDef_4 K h ≤ matrixLinearDef_4 K ((N : R) * h) := by
  refine Algebra.adjoin_le (Set.singleton_subset_iff.2 ?_)
  have e : (algebraMap R K h)⁻¹ = algebraMap R K (N : R) * (algebraMap R K ((N : R) * h))⁻¹ := by
    rw [map_mul, map_natCast, mul_inv, ← mul_assoc, mul_inv_cancel₀ hN, one_mul]
  rw [SetLike.mem_coe, e]
  exact mul_mem (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin rfl)

theorem matrix_linear_mem_lem_952 {R K : Type} [CommRing R] [Field K] [Algebra R K] (h : R) {N : ℕ}
    (hN : (N : K) ≠ 0) {t : K} (ht : t ∈ matrixLinearDef_4 K ((N : R) * h)) : ∃ k : ℕ, t * (N : K) ^ k ∈ matrixLinearDef_4 K h := by
  induction ht using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    refine ⟨1, ?_⟩
    have e : x * (N : K) ^ 1 = (algebraMap R K h)⁻¹ := by
      rw [hx, pow_one, map_mul, map_natCast, mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ hN, one_mul]
    rw [e]
    exact Algebra.subset_adjoin rfl
  | algebraMap r => exact ⟨0, by rw [pow_zero, mul_one]; exact Subalgebra.algebraMap_mem _ r⟩
  | add x z _ _ hx hz =>
    obtain ⟨k, hk⟩ := hx
    obtain ⟨l, hl⟩ := hz
    refine ⟨k + l, ?_⟩
    have e : (x + z) * (N : K) ^ (k + l) = x * (N : K) ^ k * (N : K) ^ l + z * (N : K) ^ l * (N : K) ^ k := by
      ring
    have h_eq_hyp_1912 : (N : K) ∈ matrixLinearDef_4 K h := by
      rw [← map_natCast (algebraMap R K)]
      exact Subalgebra.algebraMap_mem _ _
    rw [e]
    exact add_mem (mul_mem hk (pow_mem h_eq_hyp_1912 l)) (mul_mem hl (pow_mem h_eq_hyp_1912 k))
  | mul x z _ _ hx hz =>
    obtain ⟨k, hk⟩ := hx
    obtain ⟨l, hl⟩ := hz
    refine ⟨k + l, ?_⟩
    have e : x * z * (N : K) ^ (k + l) = x * (N : K) ^ k * (z * (N : K) ^ l) := by ring
    rw [e]
    exact mul_mem hk hl

theorem polynomial_rings_eq_lem_6670 (F : combinatoricsGraphDef_64 g) :
    coreArithmeticDef_1292 g (algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) F) = injDef_124 g F :=
  IsFractionRing.lift_algebraMap _ _

theorem sum_eq_lem_1370 {κ : Type} [Fintype κ] (n : κ → ℤ) (F : κ → combinatoricsGraphDef_64 g) :
    coreArithmeticDef_1292 g (∑ i, (n i : WittSubspaceStruct322 g) * algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (F i)) =
      injDef_124 g (∑ i, (n i : combinatoricsGraphDef_64 g) * F i) := by
  have e : (∑ i, (n i : WittSubspaceStruct322 g) * algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (F i)) =
      algebraMap (combinatoricsGraphDef_64 g) (FractionRing (combinatoricsGraphDef_64 g)) (∑ i, (n i : combinatoricsGraphDef_64 g) * F i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_intCast]
    rfl
  exact (congrArg (coreArithmeticDef_1292 g) e).trans (IsFractionRing.lift_algebraMap _ _)

theorem matrix_linear_eq_lem_6366 (c : ℕ) (F : combinatoricsGraphDef_64 g) :
    coreArithmeticDef_1292 g ((c : WittSubspaceStruct322 g) * algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) F) = c * injDef_124 g F := by
  have e : (c : WittSubspaceStruct322 g) * algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) F =
      algebraMap (combinatoricsGraphDef_64 g) (FractionRing (combinatoricsGraphDef_64 g)) ((c : combinatoricsGraphDef_64 g) * F) := by
    rw [map_mul, map_natCast]
    rfl
  exact (congrArg (coreArithmeticDef_1292 g) e).trans ((IsFractionRing.lift_algebraMap _ _).trans (by simp))

theorem PolynomialRingsNs1592.MatrixLinearStruct28 (T : PolynomialRingsNs1592 g M) (N : ℕ) (k : Fin T.r) :
    Algebra.FiniteType ℤ (T.WittSubspaceStruct212 N k) := by
  have : Algebra.FiniteType ℤ T.cone.MvpolyPolyStruct298 := inferInstance
  have : Algebra.FiniteType T.cone.MvpolyPolyStruct298 (T.WittSubspaceStruct212 N k) := by
    unfold PolynomialRingsNs1592.WittSubspaceStruct212 matrixLinearDef_4
    exact Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton _)
  exact Algebra.FiniteType.trans (S := T.cone.MvpolyPolyStruct298) inferInstance inferInstance

theorem MatrixLinearNs1776.matrix_linear_prop_of_ideal_lem_18 {c : ℕ} {B : Type} [CommRing B] [Algebra B (CoreArithmeticStruct348 g)] [Algebra ℚ B]
    [Algebra.FiniteType ℚ B] (hM : 0 < M) (h2 : 2 ∣ M) (ht : IsCardLePred74 g M) (T : MatrixLinearNs1776 g M c B)
    {h : combinatoricsGraphDef_64 g} (hh : h ∈ IsAbsMemPred30 g M) (hh₀ : h ≠ 0)
    (hB : ∀ x : CoreArithmeticStruct348 g, x ∈ (algebraMap B (CoreArithmeticStruct348 g)).range ↔
      ∃ (m : ℕ) (F : combinatoricsGraphDef_64 g), F ∈ IsAbsMemPred30 g M ∧ x * injDef_124 g h ^ m = injDef_124 g F)
    (W : Frame g M → B) (hW : ∀ f, algebraMap B (CoreArithmeticStruct348 g) (W f) = injDef_124 g (combinatoricsGraphDef_520 M f))
    (h_mem_hyp_2074 : Ideal.span (Set.range W) = ⊤) (P : SchemesCurvesNs168 B (CoreArithmeticNs3768 g M) g (coreArithmeticDef_2682 M))
    (hP : ∀ j f, P.deriv j f = coreArithmeticDef_2636 j f) :
    IsWittSubspaceEqPred300 B (coreArithmeticDef_2682 (g := g) M) ∧ ∀ a, P.IsDerivSumEqZeroPred a := by
  have hBK : Function.Injective (algebraMap B (CoreArithmeticStruct348 g)) := T.injective
  have : FaithfulSMul B (CoreArithmeticStruct348 g) := (faithfulSMul_iff_algebraMap_injective _ _).2 hBK
  have hW' : ∀ f : Frame g M, injDef_124 g (combinatoricsGraphDef_520 M f) ∈ (algebraMap B (CoreArithmeticStruct348 g)).range :=
    fun f => ⟨W f, hW f⟩
  have h_step_hyp_23630 : Algebra.trdeg ℚ B ≤ Fintype.card (matrixDef_596 g) :=
    (matrix_linear_le_of_inj_lem hBK hh hh₀ fun b => (hB _).1 ⟨b, rfl⟩).trans ht
  have htc : ∀ a, Algebra.trdeg B (artin_galois_eq_lem_7100 B (coreArithmeticDef_2682 (g := g) M) a) ≤ g := fun a =>
    matrix_linear_le_lem_1682 (C := (M ^ 2) ^ g) (core_arithmetic_ne_zero_lem_476 M) (fun m hm => by
      have := T.matrix_linear_prop_lem_342 hM h2 hm
      rwa [mul_pow, mul_comm] at this) a
  have H : ∀ a, Algebra.Smooth B (artin_galois_eq_lem_7100 B (coreArithmeticDef_2682 (g := g) M) a) ∧ P.IsDerivSumEqZeroPred a := by
    intro a
    choose E hEF h_closed_hyp_24 using fun (l : Frame g M) (i : matrixDef_596 g) => T.matrix_linear_mem_lem_1186 hM h2 hW' l i a
    refine P.schemes_curves_prop_of_ideal_lem_278 (core_arithmetic_ne_zero_lem_476 M) a (fun l s => T.null (l s)) W h_mem_hyp_2074
      (fun l i => (E l i).restrictScalars ℚ) ?_ ?_ (fun l i b => h_closed_hyp_24 l i b) h_step_hyp_23630 (htc a)
    · intro l i j
      simp only [Derivation.coe_restrictScalars, T.prop_fld_788, hEF]
      split_ifs with hij
      · subst hij
        rw [Function.update_eq_self, hW]
        rfl
      · rw [matrix_linear_eq_zero_lem_482 l hij, map_zero]
    · intro l i b
      exact matrix_linear_prop_lem_834 hh hB l i (E l i) (hEF l i) ⟨b, rfl⟩
  exact ⟨fun a => (H a).1, fun a => (H a).2⟩

theorem matrix_linear_lt_of_inj_lem {R K ι : Type} [CommRing R] [IsNoetherianRing R] [Field K] [CharZero K]
    [Algebra R K] [Finite ι] (hinj : Function.Injective (algebraMap R K)) {h : R} (hh : h ≠ 0) {y : ι → K}
    (hs : IsWittSubspaceEqPred300 (coreArithmeticDef_690 (matrixLinearDef_4 K h) K) y) :
    ∃ N₁ : ℕ, 0 < N₁ ∧ ∀ N : ℕ, 0 < N → N₁ ∣ N → IsWittSubspaceEqPred300 (matrixLinearDef_4 K ((N : R) * h)) y := by
  classical
  have := Fintype.ofFinite ι
  have := (faithfulSMul_iff_algebraMap_injective (matrixLinearDef_4 K h) K).2 fun a b e => Subtype.ext e
  have : Algebra.FiniteType R (matrixLinearDef_4 K h) := by
    unfold matrixLinearDef_4
    exact Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton _)
  have : IsNoetherianRing (matrixLinearDef_4 K h) := Algebra.FiniteType.isNoetherianRing R _
  have : IsScalarTower (matrixLinearDef_4 K h) (coreArithmeticDef_690 (matrixLinearDef_4 K h) K) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  choose a ha H using fun c => schemes_curves_exists_lem_196 (B := matrixLinearDef_4 K h) (B' := coreArithmeticDef_690 (matrixLinearDef_4 K h) K)
    (Algebra.algebraMapSubmonoid (matrixLinearDef_4 K h) (nonZeroDivisors ℤ)) y c (hs c)
  choose n hn hna using ha
  refine ⟨∏ c, (n c).natAbs, Finset.prod_pos fun c _ => Int.natAbs_pos.2 (nonZeroDivisors.ne_zero (hn c)), ?_⟩
  intro N hN hdvd c
  have hh' : algebraMap R K h ≠ 0 := (map_ne_zero_iff _ hinj).2 hh
  have val_fld_532 : (N : K) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hle := matrix_linear_le_lem_1376 (K := K) h val_fld_532
  let _ : Algebra (matrixLinearDef_4 K h) (matrixLinearDef_4 K ((N : R) * h)) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower (matrixLinearDef_4 K h) (matrixLinearDef_4 K ((N : R) * h)) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hcoe : ∀ b : matrixLinearDef_4 K h, ((algebraMap (matrixLinearDef_4 K h) (matrixLinearDef_4 K ((N : R) * h)) b : matrixLinearDef_4 K ((N : R) * h)) : K) = b :=
    fun _ => rfl
  have h_le_hyp_1094 : IsUnit (N : matrixLinearDef_4 K ((N : R) * h)) := by
    have hmem : algebraMap R K h * (algebraMap R K ((N : R) * h))⁻¹ ∈ matrixLinearDef_4 K ((N : R) * h) :=
      mul_mem (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin rfl)
    refine isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
    change (N : K) * (algebraMap R K h * (algebraMap R K ((N : R) * h))⁻¹) = 1
    rw [map_mul, map_natCast]
    field_simp
  have : IsLocalization (Submonoid.powers (N : matrixLinearDef_4 K h)) (matrixLinearDef_4 K ((N : R) * h)) := by
    refine (isLocalization_iff _ _).2 ⟨?_, ?_, ?_⟩
    · rintro ⟨_, k, rfl⟩
      rw [map_pow, map_natCast]
      exact h_le_hyp_1094.pow k
    · intro z
      obtain ⟨k, hk⟩ := matrix_linear_mem_lem_952 h val_fld_532 z.2
      refine ⟨(⟨_, hk⟩, ⟨(N : matrixLinearDef_4 K h) ^ k, k, rfl⟩), Subtype.ext ?_⟩
      change (z : K) * ((algebraMap (matrixLinearDef_4 K h) (matrixLinearDef_4 K ((N : R) * h)) ((N : matrixLinearDef_4 K h) ^ k) : matrixLinearDef_4 K ((N : R) * h)) : K) = _
      rw [hcoe]
      rfl
    · intro x z e
      exact ⟨1, by rw [(Subalgebra.inclusion_injective hle) e]⟩
  refine H c (Submonoid.powers (N : matrixLinearDef_4 K h)) (matrixLinearDef_4 K ((N : R) * h)) ?_
  rw [← hna c, eq_intCast, map_intCast]
  obtain ⟨k, hk⟩ := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2
    ((Finset.dvd_prod_of_mem (fun c => (n c).natAbs) (Finset.mem_univ c)).trans hdvd))
  have e : (N : matrixLinearDef_4 K ((N : R) * h)) = (n c : matrixLinearDef_4 K ((N : R) * h)) * (k : matrixLinearDef_4 K ((N : R) * h)) := by
    have := congrArg (fun z : ℤ => (z : matrixLinearDef_4 K ((N : R) * h))) hk
    push_cast at this
    exact this
  exact isUnit_of_mul_isUnit_left (e ▸ h_le_hyp_1094)

namespace PolynomialRingsNs1592

variable (T : PolynomialRingsNs1592 g M)

theorem matrix_linear_prop_of_deriv_lem_6 (hM : 0 < M) (h2 : 2 ∣ M) (ht : IsCardLePred74 g M) {N : ℕ} (hN : 0 < N)
    (h : 2 * T.N₀ ∣ N) (k : Fin T.r)
    (P : SchemesCurvesNs168 (T.WittSubspaceStruct10 N k) (CoreArithmeticNs3768 g M) g (coreArithmeticDef_2682 M))
    (hP : ∀ j f, P.deriv j f = coreArithmeticDef_2636 j f) :
    IsWittSubspaceEqPred300 (T.WittSubspaceStruct10 N k) (coreArithmeticDef_2682 (g := g) M) ∧ ∀ a, P.IsDerivSumEqZeroPred a := by
  obtain ⟨IsValExistsPred50⟩ := T.witt_subspace_nonempty_lem_6 hN h k
  obtain ⟨n, -, hn⟩ := T.prop_fld_122 k
  set h₀ : combinatoricsGraphDef_64 g := ∑ σ, (n σ : combinatoricsGraphDef_64 g) * (IsProdIffPred4 M σ).1 with h_step_hyp_51602
  have hρ : coreArithmeticDef_1292 g (T.ρ (T.ch k)) = injDef_124 g h₀ := by
    rw [hn, h_step_hyp_51602]
    exact sum_eq_lem_1370 n fun σ => (IsProdIffPred4 M σ).1
  have hh : h₀ ∈ IsAbsMemPred30 g M :=
    sum_mem fun σ _ => mul_mem (intCast_mem _ _) (IsProdIffPred4 M σ).2
  have hh₀ : h₀ ≠ 0 := by
    intro h0
    have h1 : T.ρ (T.ch k) = 0 := (coreArithmeticDef_1292 g).injective (by rw [hρ, h0, map_zero]; exact (map_zero (coreArithmeticDef_1292 g)).symm)
    apply T.witt_subspace_ne_zero_lem_2 hN k
    rw [PolynomialRingsNs1592.mvpolyPolyDerivDef_4, Ideal.Quotient.eq_zero_iff_mem, ← T.prop_fld_1078, RingHom.mem_ker, map_mul, h1, mul_zero]
  have hB : ∀ x : CoreArithmeticStruct348 g, x ∈ (algebraMap (T.WittSubspaceStruct10 N k) (CoreArithmeticStruct348 g)).range ↔
      ∃ (m : ℕ) (F : combinatoricsGraphDef_64 g), F ∈ IsAbsMemPred30 g M ∧ x * injDef_124 g h₀ ^ m = injDef_124 g F := by
    intro x
    rw [← hρ, ← T.witt_subspace_iff_lem_62 hN k]
    exact ⟨fun ⟨z, hz⟩ => hz ▸ z.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  have hc : (T.c : ℚ) ≠ 0 := Nat.cast_ne_zero.2 T.artin_galois_lt_lem_414.ne'
  let W : Frame g M → T.WittSubspaceStruct10 N k := fun f => algebraMap ℚ (T.WittSubspaceStruct10 N k) (T.c : ℚ)⁻¹ *
    algebraMap (T.WittSubspaceStruct212 N k) (T.WittSubspaceStruct10 N k)
      (algebraMap T.cone.MvpolyPolyStruct298 (T.WittSubspaceStruct212 N k) (T.cone.zmodDef_152 (T.cone.W (T.val_fld_2292.symm f))))
  have hW : ∀ f, algebraMap (T.WittSubspaceStruct10 N k) (CoreArithmeticStruct348 g) (W f) = injDef_124 g (combinatoricsGraphDef_520 M f) := by
    intro f
    have e : algebraMap (T.WittSubspaceStruct10 N k) (CoreArithmeticStruct348 g) (W f) = algebraMap ℚ (CoreArithmeticStruct348 g) (T.c : ℚ)⁻¹ *
        algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (T.cone.zmodDef_152 (T.cone.W (T.val_fld_2292.symm f))) := by
      rw [map_mul, ← IsScalarTower.algebraMap_apply]
      rfl
    have h_le_hyp_15204 : (T.c : CoreArithmeticStruct348 g) ≠ 0 := Nat.cast_ne_zero.2 T.artin_galois_lt_lem_414.ne'
    rw [e, T.witt_subspace_eq_of_mvpoly_poly_lem_474, T.prop_fld_1040, Equiv.apply_symm_apply, matrix_linear_eq_lem_6366, map_inv₀, map_natCast,
      ← mul_assoc, inv_mul_cancel₀ h_le_hyp_15204, one_mul]
  have h_mem_hyp_2074 : Ideal.span (Set.range W) = ⊤ := by
    have h1 := congrArg (Ideal.map (algebraMap (T.WittSubspaceStruct212 N k) (T.WittSubspaceStruct10 N k)))
      (T.ideal_eq_lem_472 hN ((dvd_mul_left T.N₀ 2).trans h) k)
    rw [Ideal.map_span, Ideal.map_top] at h1
    rw [eq_top_iff, ← h1, Ideal.span_le]
    rintro _ ⟨_, ⟨φ, rfl⟩, rfl⟩
    have e : algebraMap (T.WittSubspaceStruct212 N k) (T.WittSubspaceStruct10 N k)
        (algebraMap T.cone.MvpolyPolyStruct298 (T.WittSubspaceStruct212 N k) (T.cone.zmodDef_152 (T.cone.W φ))) =
        algebraMap ℚ (T.WittSubspaceStruct10 N k) (T.c : ℚ) * W (T.val_fld_2292 φ) := by
      simp only [W, Equiv.symm_apply_apply, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
    rw [e]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, rfl⟩)
  have := T.MatrixLinearStruct28 N k
  exact IsValExistsPred50.matrix_linear_prop_of_ideal_lem_18 hM h2 ht hh hh₀ hB W hW h_mem_hyp_2074 P hP

theorem matrix_linear_prop_lem_820 (hM : 0 < M) (h2 : 2 ∣ M) (ht : IsCardLePred74 g M) :
    ∃ N : ℕ, 0 < N ∧ 2 * T.N₀ ∣ N ∧ ∀ k : Fin T.r, IsWittSubspaceEqPred300 (T.WittSubspaceStruct212 N k) (coreArithmeticDef_2682 (g := g) M) := by
  have hN₀ : 0 < 2 * T.N₀ := Nat.mul_pos two_pos T.val_fld_3970
  have hR : ∀ k, IsWittSubspaceEqPred300 (T.WittSubspaceStruct10 (2 * T.N₀) k) (coreArithmeticDef_2682 (g := g) M) := fun k => by
    obtain ⟨IsValExistsPred50⟩ := T.witt_subspace_nonempty_lem_6 hN₀ dvd_rfl k
    obtain ⟨P, hP, -⟩ := IsValExistsPred50.deriv_eq_lem_824 hM h2
    exact (T.matrix_linear_prop_of_deriv_lem_6 hM h2 ht hN₀ dvd_rfl k P hP).1
  choose N₁ hN₁ H using fun k => matrix_linear_lt_of_inj_lem (R := T.cone.MvpolyPolyStruct298) T.mvpoly_poly_inj_eq_lem
    (T.witt_subspace_ne_zero_lem_2 hN₀ k) (hR k)
  have mvpoly_poly_tot_deg_le_lem_206 : 0 < ∏ l, N₁ l := Finset.prod_pos fun l _ => hN₁ l
  refine ⟨(∏ l, N₁ l) * (2 * T.N₀), Nat.mul_pos mvpoly_poly_tot_deg_le_lem_206 hN₀, dvd_mul_left _ _, fun k => ?_⟩
  have e : T.mvpolyPolyDerivDef_4 ((∏ l, N₁ l) * (2 * T.N₀)) k =
      ((∏ l, N₁ l : ℕ) : T.cone.MvpolyPolyStruct298) * T.mvpolyPolyDerivDef_4 (2 * T.N₀) k := by
    simp only [PolynomialRingsNs1592.mvpolyPolyDerivDef_4, Nat.cast_mul, mul_assoc, map_mul]
    congr 1
  show IsWittSubspaceEqPred300 (matrixLinearDef_4 (CoreArithmeticStruct348 g) (T.mvpolyPolyDerivDef_4 _ k)) _
  rw [e]
  exact H k _ mvpoly_poly_tot_deg_le_lem_206 (Finset.dvd_prod_of_mem _ (Finset.mem_univ k))

end PolynomialRingsNs1592

end Arithmetic2.AbelianHeights
