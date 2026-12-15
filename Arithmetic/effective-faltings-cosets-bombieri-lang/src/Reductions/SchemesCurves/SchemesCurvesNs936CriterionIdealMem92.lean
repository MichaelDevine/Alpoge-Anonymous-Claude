import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936CoordArtinGalois50Part2
import Reductions.SchemesCurves.SchemesCurvesNs936CriterionSubmoduleNeCard
import Reductions.MatrixLinear.SchemesCurvesNs936SubmoduleMemIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936ProdMemIdeal

open scoped TensorProduct

namespace SchemesCurvesNs936
namespace SchemesCurvesNs228

section h_step_hyp_3784

private theorem ideal_mem_lem_92 {A : Type*} [CommRing A] [IsLocalRing A]
    {M : Type*} [AddCommGroup M] [Module A M] {n : Type*} [Fintype n]
    (matrix_det_ne_zero_of_lin_indep_lem_4 : Module.Basis n A M) (x : M)
    (h : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] x = 0) (i : n) :
    matrix_det_ne_zero_of_lin_indep_lem_4.repr x i ∈ IsLocalRing.maximalIdeal A := by
  classical
  obtain ⟨matrixLinearDef_962, h_le_hyp_774⟩ : ∃ matrixLinearDef_962 : Module.Basis n (IsLocalRing.ResidueField A)
      (IsLocalRing.ResidueField A ⊗[A] M),
      ∀ j, matrixLinearDef_962 j = (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] matrix_det_ne_zero_of_lin_indep_lem_4 j :=
    ⟨Algebra.TensorProduct.basis (IsLocalRing.ResidueField A) matrix_det_ne_zero_of_lin_indep_lem_4, fun j => by simp⟩
  have h_eq_hyp_322 : ∀ (c : A) (m : M), (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (c • m)
      = IsLocalRing.residue A c • ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] m) := by
    intro c m
    have hA1 : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (c • m)
        = (c • (1 : IsLocalRing.ResidueField A)) ⊗ₜ[A] m := (TensorProduct.smul_tmul c 1 m).symm
    have hA2 : c • (1 : IsLocalRing.ResidueField A) = IsLocalRing.residue A c := by
      rw [Algebra.smul_def, mul_one, IsLocalRing.ResidueField.algebraMap_eq]
    have val_fld_2980 : IsLocalRing.residue A c • ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] m)
        = (IsLocalRing.residue A c * 1) ⊗ₜ[A] m := rfl
    rw [hA1, hA2, val_fld_2980, mul_one]
  have h_step_hyp_44132 : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] x
      = ∑ j : n, IsLocalRing.residue A (matrix_det_ne_zero_of_lin_indep_lem_4.repr x j) • matrixLinearDef_962 j := by
    conv_lhs => rw [← matrix_det_ne_zero_of_lin_indep_lem_4.sum_repr x]
    rw [TensorProduct.tmul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [h_eq_hyp_322, h_le_hyp_774 j]
  have h2 : matrixLinearDef_962.repr ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] x) i = 0 := by
    rw [h]
    simp
  rw [h_step_hyp_44132, Module.Basis.repr_sum_self] at h2
  rw [← IsLocalRing.residue_eq_zero_iff]
  exact h2

private theorem det_ne_zero_lem_40 {A : Type*} [CommRing A] [IsLocalRing A]
    {M : Type*} [AddCommGroup M] [Module A M] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (mvpoly_poly_card_le_lem_30 : Module.Basis ι A M) (G : ι → M)
    (B' : Module.Basis ι (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A ⊗[A] M))
    (hB' : ∀ i, B' i = (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] G i) :
    IsLocalRing.residue A (mvpoly_poly_card_le_lem_30.det G) ≠ 0 := by
  classical
  obtain ⟨matrixLinearDef_962, h_le_hyp_774⟩ : ∃ matrixLinearDef_962 : Module.Basis ι (IsLocalRing.ResidueField A)
      (IsLocalRing.ResidueField A ⊗[A] M),
      ∀ i, matrixLinearDef_962 i = (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] mvpoly_poly_card_le_lem_30 i :=
    ⟨Algebra.TensorProduct.basis (IsLocalRing.ResidueField A) mvpoly_poly_card_le_lem_30, fun i => by simp⟩
  have h_eq_hyp_322 : ∀ (c : A) (m : M), (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (c • m)
      = IsLocalRing.residue A c • ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] m) := by
    intro c m
    have hA1 : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (c • m)
        = (c • (1 : IsLocalRing.ResidueField A)) ⊗ₜ[A] m := (TensorProduct.smul_tmul c 1 m).symm
    have hA2 : c • (1 : IsLocalRing.ResidueField A) = IsLocalRing.residue A c := by
      rw [Algebra.smul_def, mul_one, IsLocalRing.ResidueField.algebraMap_eq]
    have val_fld_2980 : IsLocalRing.residue A c • ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] m)
        = (IsLocalRing.residue A c * 1) ⊗ₜ[A] m := rfl
    rw [hA1, hA2, val_fld_2980, mul_one]
  have h_eq_hyp_8270 : ∀ i j : ι, matrixLinearDef_962.repr (B' j) i = IsLocalRing.residue A (mvpoly_poly_card_le_lem_30.toMatrix G i j) := by
    intro i j
    have h_sum_le_hyp_66 : B' j = ∑ l : ι, IsLocalRing.residue A (mvpoly_poly_card_le_lem_30.repr (G j) l) • matrixLinearDef_962 l := by
      rw [hB' j]
      conv_lhs => rw [← mvpoly_poly_card_le_lem_30.sum_repr (G j)]
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [h_eq_hyp_322, h_le_hyp_774 l]
    rw [h_sum_le_hyp_66, Module.Basis.repr_sum_self, Module.Basis.toMatrix_apply]
  have diff_det_eq_of_matrix_lem_6 : matrixLinearDef_962.det (⇑B') = IsLocalRing.residue A (mvpoly_poly_card_le_lem_30.det G) := by
    rw [Module.Basis.det_apply, Module.Basis.det_apply, RingHom.map_det]
    congr 1
    ext i j
    simp only [Module.Basis.toMatrix_apply]
    exact h_eq_hyp_8270 i j
  rw [← diff_det_eq_of_matrix_lem_6]
  exact (matrixLinearDef_962.isUnit_det B').ne_zero

private theorem ideal_mem_lem_248 (k : Type*) [CommRing k] (A : Type*)
    [CommRing A] [Algebra k A] [IsLocalRing A] {n : Type*} [Fintype n]
    (matrix_det_ne_zero_of_lin_indep_lem_4 : Module.Basis n A (KaehlerDifferential k A))
    (J : Ideal A) (h_ideal_le_hyp_4 : J ≤ IsLocalRing.maximalIdeal A)
    [Algebra.FormallySmooth k (A ⧸ J)] (z : A) (hz : z ∈ J)
    (h0 : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A z = 0) :
    z ∈ IsLocalRing.maximalIdeal A * J := by
  classical
  obtain ⟨MatrixLinearNs1444, h_step_hyp_46452⟩ : ∃ MatrixLinearNs1444 : Ideal A, MatrixLinearNs1444 = IsLocalRing.maximalIdeal A * J := ⟨_, rfl⟩
  have h_ideal_mem_hyp_44 : ∀ c ∈ IsLocalRing.maximalIdeal A, ∀ u ∈ J, c * u ∈ MatrixLinearNs1444 := by
    intro c hc u hu
    rw [h_step_hyp_46452]
    exact Ideal.mul_mem_mul hc hu
  have h_le_hyp_3516 : MatrixLinearNs1444 ≤ J := by
    rw [h_step_hyp_46452]
    exact Ideal.mul_le_right
  have h_step_hyp_35672 : ∀ (c : A) (x : A ⧸ MatrixLinearNs1444), c • x = Ideal.Quotient.mk MatrixLinearNs1444 c * x := by
    intro c x
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
  have h_step_hyp_26474 : ∀ c u : A,
      c • (Ideal.Quotient.mk MatrixLinearNs1444 u) = Ideal.Quotient.mk MatrixLinearNs1444 (c * u) := by
    intro c u
    rw [h_step_hyp_35672, ← map_mul]
  have h_lt_hyp_894 : ∀ a ∈ MatrixLinearNs1444, (Ideal.Quotient.mkₐ A J) a = 0 := by
    intro a ha
    show Ideal.Quotient.mk J a = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h_le_hyp_3516 ha)
  let h_step_hyp_45304 : (A ⧸ MatrixLinearNs1444) →ₐ[A] (A ⧸ J) :=
    Ideal.Quotient.liftₐ MatrixLinearNs1444 (Ideal.Quotient.mkₐ A J) h_lt_hyp_894
  let ρ : (A ⧸ MatrixLinearNs1444) →ₐ[k] (A ⧸ J) := h_step_hyp_45304.restrictScalars k
  have h_step_hyp_47134 : ∀ a : A, h_step_hyp_45304 (Ideal.Quotient.mk MatrixLinearNs1444 a) = Ideal.Quotient.mk J a := fun _ => rfl
  have h_step_hyp_28696 : ∀ a : A, ρ (Ideal.Quotient.mk MatrixLinearNs1444 a) = Ideal.Quotient.mk J a := fun _ => rfl
  have h_surj_hyp_46 : Function.Surjective ρ := by
    intro c
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact ⟨Ideal.Quotient.mk MatrixLinearNs1444 a, h_step_hyp_28696 a⟩
  have h_step_hyp_51736 : RingHom.ker (ρ : (A ⧸ MatrixLinearNs1444) →+* (A ⧸ J)) ^ 2 = ⊥ := by
    rw [pow_two]
    refine le_antisymm (Ideal.mul_le.mpr ?_) bot_le
    intro u hu v core_arithmetic_eq_lem_15176
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective v
    have ha : a ∈ J := by
      have h1 : Ideal.Quotient.mk J a = 0 := by
        rw [← h_step_hyp_28696 a]
        exact RingHom.mem_ker.mp hu
      exact Ideal.Quotient.eq_zero_iff_mem.mp h1
    have hb : b ∈ J := by
      have h1 : Ideal.Quotient.mk J b = 0 := by
        rw [← h_step_hyp_28696 b]
        exact RingHom.mem_ker.mp core_arithmetic_eq_lem_15176
      exact Ideal.Quotient.eq_zero_iff_mem.mp h1
    refine (Submodule.mem_bot _).mpr ?_
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact h_ideal_mem_hyp_44 a (h_ideal_le_hyp_4 ha) b hb
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ u v : A ⧸ MatrixLinearNs1444, h_step_hyp_45304 u = 0 → h_step_hyp_45304 v = 0 → u * v = 0 := by
    intro u v hu core_arithmetic_eq_lem_15176
    have hmem : u * v ∈ RingHom.ker (ρ : (A ⧸ MatrixLinearNs1444) →+* (A ⧸ J)) ^ 2 := by
      rw [pow_two]
      exact Ideal.mul_mem_mul (RingHom.mem_ker.mpr hu) (RingHom.mem_ker.mpr core_arithmetic_eq_lem_15176)
    rw [h_step_hyp_51736] at hmem
    simpa using hmem
  obtain ⟨σ, hσ⟩ : ∃ σ : (A ⧸ J) →ₐ[k] (A ⧸ MatrixLinearNs1444), ∀ c, ρ (σ c) = c := by
    refine ⟨Algebra.FormallySmooth.liftOfSurjective
      (AlgHom.id k (A ⧸ J)) ρ h_surj_hyp_46 ⟨2, h_step_hyp_51736⟩, fun c => ?_⟩
    have h := Algebra.FormallySmooth.comp_liftOfSurjective
      (AlgHom.id k (A ⧸ J)) ρ h_surj_hyp_46 ⟨2, h_step_hyp_51736⟩
    have h2 := DFunLike.congr_fun h c
    simpa using h2
  have h_step_hyp_21528 : ∀ c : A ⧸ J, h_step_hyp_45304 (σ c) = c := fun c => hσ c
  have h_step_hyp_6828 : ∀ a : A,
      h_step_hyp_45304 (Ideal.Quotient.mk MatrixLinearNs1444 a - σ (Ideal.Quotient.mk J a)) = 0 := by
    intro a
    rw [map_sub, h_step_hyp_47134 a, h_step_hyp_21528 (Ideal.Quotient.mk J a), sub_self]
  have h_step_hyp_23004 : ∀ (c : k) (a : A),
      Ideal.Quotient.mk MatrixLinearNs1444 (c • a) = c • Ideal.Quotient.mk MatrixLinearNs1444 a := by
    intro c a
    rw [Algebra.smul_def, map_mul, Algebra.smul_def, ← Ideal.Quotient.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply k A (A ⧸ MatrixLinearNs1444)]
  have h_step_hyp_3632 : ∀ (c : k) (a : A),
      Ideal.Quotient.mk J (c • a) = c • Ideal.Quotient.mk J a := by
    intro c a
    rw [Algebra.smul_def, map_mul, Algebra.smul_def, ← Ideal.Quotient.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply k A (A ⧸ J)]
  have matrix_linear_le_lem_250 : ∀ a b : A,
      Ideal.Quotient.mk MatrixLinearNs1444 (a + b) - σ (Ideal.Quotient.mk J (a + b))
        = (Ideal.Quotient.mk MatrixLinearNs1444 a - σ (Ideal.Quotient.mk J a))
          + (Ideal.Quotient.mk MatrixLinearNs1444 b - σ (Ideal.Quotient.mk J b)) := by
    intro a b
    simp only [map_add]
    ring
  have h_step_hyp_28940 : ∀ (c : k) (a : A),
      Ideal.Quotient.mk MatrixLinearNs1444 (c • a) - σ (Ideal.Quotient.mk J (c • a))
        = (RingHom.id k) c • (Ideal.Quotient.mk MatrixLinearNs1444 a - σ (Ideal.Quotient.mk J a)) := by
    intro c a
    show Ideal.Quotient.mk MatrixLinearNs1444 (c • a) - σ (Ideal.Quotient.mk J (c • a))
      = c • (Ideal.Quotient.mk MatrixLinearNs1444 a - σ (Ideal.Quotient.mk J a))
    rw [h_step_hyp_23004 c a, h_step_hyp_3632 c a, map_smul, smul_sub]
  have h_step_hyp_4260 : ∀ a b : A,
      Ideal.Quotient.mk MatrixLinearNs1444 (a * b) - σ (Ideal.Quotient.mk J (a * b))
        = a • (Ideal.Quotient.mk MatrixLinearNs1444 b - σ (Ideal.Quotient.mk J b))
          + b • (Ideal.Quotient.mk MatrixLinearNs1444 a - σ (Ideal.Quotient.mk J a)) := by
    intro a b
    have hz2 := mvpoly_poly_tot_deg_le_lem_206 (Ideal.Quotient.mk MatrixLinearNs1444 a - σ (Ideal.Quotient.mk J a))
      (Ideal.Quotient.mk MatrixLinearNs1444 b - σ (Ideal.Quotient.mk J b)) (h_step_hyp_6828 a) (h_step_hyp_6828 b)
    rw [h_step_hyp_35672 a, h_step_hyp_35672 b]
    simp only [map_mul]
    linear_combination -hz2
  obtain ⟨h_step_hyp_26766, h_step_hyp_36860⟩ : ∃ D : Derivation k A (A ⧸ MatrixLinearNs1444),
      ∀ a : A, D a = Ideal.Quotient.mk MatrixLinearNs1444 a - σ (Ideal.Quotient.mk J a) :=
    ⟨Derivation.mk'
      { toFun := fun a => Ideal.Quotient.mk MatrixLinearNs1444 a - σ (Ideal.Quotient.mk J a)
        map_add' := matrix_linear_le_lem_250
        map_smul' := h_step_hyp_28940 } h_step_hyp_4260, fun _ => rfl⟩
  have h_le_hyp_1704 : ∀ a : A,
      h_step_hyp_26766.liftKaehlerDifferential (KaehlerDifferential.D k A a) = h_step_hyp_26766 a := by
    intro a
    simp [Derivation.liftKaehlerDifferential_comp_D]
  have hcomp : ∀ ω : KaehlerDifferential k A,
      h_step_hyp_45304 (h_step_hyp_26766.liftKaehlerDifferential ω) = 0 := by
    have det_exists_lem_30 : (⊤ : Submodule A (KaehlerDifferential k A)) ≤
        LinearMap.ker (h_step_hyp_45304.toLinearMap.comp h_step_hyp_26766.liftKaehlerDifferential) := by
      rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
      rintro y ⟨a, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply]
      show h_step_hyp_45304 (h_step_hyp_26766.liftKaehlerDifferential (KaehlerDifferential.D k A a)) = 0
      rw [h_le_hyp_1704 a, h_step_hyp_36860 a]
      exact h_step_hyp_6828 a
    intro ω
    have h2 := det_exists_lem_30 (Submodule.mem_top : ω ∈ ⊤)
    rw [LinearMap.mem_ker, LinearMap.comp_apply] at h2
    exact h2
  have h_step_hyp_40776 : ∀ i : n,
      matrix_det_ne_zero_of_lin_indep_lem_4.repr (KaehlerDifferential.D k A z) i ∈ IsLocalRing.maximalIdeal A :=
    fun i => ideal_mem_lem_92 matrix_det_ne_zero_of_lin_indep_lem_4 (KaehlerDifferential.D k A z) h0 i
  have h_ne_zero_hyp_1758 : ∀ i : n, ∃ u : A, u ∈ J ∧
      h_step_hyp_26766.liftKaehlerDifferential (matrix_det_ne_zero_of_lin_indep_lem_4 i) = Ideal.Quotient.mk MatrixLinearNs1444 u := by
    intro i
    obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (h_step_hyp_26766.liftKaehlerDifferential (matrix_det_ne_zero_of_lin_indep_lem_4 i))
    refine ⟨u, ?_, hu.symm⟩
    have h1 : h_step_hyp_45304 (Ideal.Quotient.mk MatrixLinearNs1444 u) = 0 := by
      rw [hu]
      exact hcomp (matrix_det_ne_zero_of_lin_indep_lem_4 i)
    rw [h_step_hyp_47134 u] at h1
    exact Ideal.Quotient.eq_zero_iff_mem.mp h1
  have hsum : h_step_hyp_26766.liftKaehlerDifferential (KaehlerDifferential.D k A z) = 0 := by
    conv_lhs => rw [← matrix_det_ne_zero_of_lin_indep_lem_4.sum_repr (KaehlerDifferential.D k A z)]
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨u, h_mem_hyp_2420, hu⟩ := h_ne_zero_hyp_1758 i
    rw [map_smul, hu, h_step_hyp_26474, Ideal.Quotient.eq_zero_iff_mem]
    exact h_ideal_mem_hyp_44 _ (h_step_hyp_40776 i) u h_mem_hyp_2420
  have h_ideal_hyp_2 : Ideal.Quotient.mk MatrixLinearNs1444 z
      = h_step_hyp_26766.liftKaehlerDifferential (KaehlerDifferential.D k A z) := by
    rw [h_le_hyp_1704 z, h_step_hyp_36860 z, Ideal.Quotient.eq_zero_iff_mem.mpr hz, map_zero, sub_zero]
  have h_card_le_hyp_212 : Ideal.Quotient.mk MatrixLinearNs1444 z = 0 := by
    rw [h_ideal_hyp_2, hsum]
  rw [← h_step_hyp_46452]
  exact Ideal.Quotient.eq_zero_iff_mem.mp h_card_le_hyp_212

private theorem schemes_curves_prop_of_ideal_submodule_lem_4 (k : Type*) [CommRing k] (A : Type*) [CommRing A]
    [Algebra k A] [IsLocalRing A] {n : Type*} [Fintype n]
    (matrix_det_ne_zero_of_lin_indep_lem_4 : Module.Basis n A (KaehlerDifferential k A))
    (J : Ideal A) (h_step_hyp_44 : J.FG)
    (h_ideal_le_hyp_4 : J ≤ IsLocalRing.maximalIdeal A) [Algebra.FormallySmooth k (A ⧸ J)] (r : ℕ)
    (x : Fin r → A) (hxJ : ∀ i : Fin r, x i ∈ J)
    (h_mem_hyp_2074 : ∀ y ∈ J,
      (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A y ∈
        Submodule.span (IsLocalRing.ResidueField A)
          (Set.range fun i : Fin r =>
            (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A (x i))) :
    J = Ideal.span (Set.range x) := by
  classical
  have h_ideal_hyp_98 : (IsLocalRing.maximalIdeal A • J : Ideal A)
      = IsLocalRing.maximalIdeal A * J := by
    rw [Ideal.smul_eq_mul]
  refine le_antisymm ?_ ?_
  · have core_arithmetic_exists_lem_630 : J ≤ Ideal.span (Set.range x) ⊔ IsLocalRing.maximalIdeal A • J := by
      rw [h_ideal_hyp_98]
      intro y hy
      have hy' := h_mem_hyp_2074 y hy
      rw [Submodule.mem_span_range_iff_exists_fun] at hy'
      obtain ⟨c, hc⟩ := hy'
      obtain ⟨c', hc'⟩ : ∃ c' : Fin r → A, ∀ i, IsLocalRing.residue A (c' i) = c i := by
        have hsurj : Function.Surjective (IsLocalRing.residue A) :=
          Ideal.Quotient.mk_surjective
        choose c' hc' using fun i => hsurj (c i)
        exact ⟨c', hc'⟩
      have hsum : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
          KaehlerDifferential.D k A (∑ i, c' i * x i)
          = ∑ i, c i • ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
            KaehlerDifferential.D k A (x i)) := by
        rw [map_sum, TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_comm (c' i) (x i),
          KaehlerDifferential.schemes_curves_eq_of_ideal_lem_48, hc' i]
        exact h_ideal_le_hyp_4 (hxJ i)
      have h0 : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
          KaehlerDifferential.D k A (y - ∑ i, c' i * x i) = 0 := by
        rw [map_sub, TensorProduct.tmul_sub, hsum, hc, sub_self]
      have h_step_hyp_58852 : y - ∑ i, c' i * x i ∈ J :=
        Submodule.sub_mem _ hy
          (Submodule.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hxJ i))
      have hsq := ideal_mem_lem_248 k A matrix_det_ne_zero_of_lin_indep_lem_4 J h_ideal_le_hyp_4 _ h_step_hyp_58852 h0
      have hrw : y = (y - ∑ i, c' i * x i) + ∑ i, c' i * x i := by ring
      rw [hrw]
      refine Submodule.add_mem _ (Submodule.mem_sup_right hsq) (Submodule.mem_sup_left ?_)
      exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    have h_ideal_ne_hyp_2 : (⊥ : Ideal A) ≠ ⊤ := by
      intro hcon
      have h_mem_hyp_2744 : (1 : A) ∈ (⊥ : Ideal A) := by
        rw [hcon]; exact Submodule.mem_top
      have hz : (1 : A) = 0 := by simp at h_mem_hyp_2744
      exact one_ne_zero hz
    exact Submodule.le_of_le_smul_of_le_jacobson_bot h_step_hyp_44
      (IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal A) h_ideal_ne_hyp_2).ge core_arithmetic_exists_lem_630
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hxJ i

private theorem ideal_eq_lem_320 {S : Type*} [CommRing S] {T₁ T₂ : Type*}
    [CommRing T₁] [CommRing T₂] [Algebra S T₁] [Algebra S T₂] (g₁ d : S)
    [IsLocalization (Submonoid.powers g₁) T₁]
    [IsLocalization (Submonoid.powers (g₁ * d)) T₂] (I J : Ideal S)
    (h : Ideal.map (algebraMap S T₁) I = Ideal.map (algebraMap S T₁) J) :
    Ideal.map (algebraMap S T₂) I = Ideal.map (algebraMap S T₂) J := by
  have hgu : IsUnit (algebraMap S T₂ (g₁ * d)) :=
    IsLocalization.map_units (M := Submonoid.powers (g₁ * d)) T₂
      ⟨g₁ * d, Submonoid.mem_powers _⟩
  rw [map_mul] at hgu
  have h_step_hyp_7596 : IsUnit (algebraMap S T₂ g₁) := isUnit_of_mul_isUnit_left hgu
  have h_mem_hyp_2596 : ∀ y : Submonoid.powers g₁, IsUnit (algebraMap S T₂ (y : S)) := by
    rintro ⟨y, m, rfl⟩
    show IsUnit (algebraMap S T₂ (g₁ ^ m))
    rw [map_pow]
    exact h_step_hyp_7596.pow m
  obtain ⟨F, hF⟩ : ∃ F : T₁ →+* T₂, F.comp (algebraMap S T₁) = algebraMap S T₂ :=
    ⟨IsLocalization.lift (M := Submonoid.powers g₁) (S := T₁) h_mem_hyp_2596,
      RingHom.ext fun x => IsLocalization.lift_eq h_mem_hyp_2596 x⟩
  calc Ideal.map (algebraMap S T₂) I
      = Ideal.map F (Ideal.map (algebraMap S T₁) I) := by rw [Ideal.map_map, hF]
    _ = Ideal.map F (Ideal.map (algebraMap S T₁) J) := by rw [h]
    _ = Ideal.map (algebraMap S T₂) J := by rw [Ideal.map_map, hF]

private theorem schemes_curves_prop_of_mvpoly_poly_lem_102 (k : Type*) [CommRing k] (ι : Type*) [Fintype ι]
    [DecidableEq ι] (S : Type*) [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
    [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
    (g : S) (T : Type*) [CommRing T] [Algebra S T] [IsLocalization (Submonoid.powers g) T]
    (w : ι → S)
    (diff_det_eq_of_matrix_lem_6 : IsUnit (algebraMap S T
      ((schemesCurvesDef_34 k ι S).det fun i : ι => KaehlerDifferential.D k S (w i)))) :
    @Algebra.FormallyEtale (MvPolynomial ι k) T _ _
      (RingHom.toAlgebra
        (MvPolynomial.eval₂Hom ((algebraMap S T).comp (algebraMap k S))
          (fun j : ι => algebraMap S T (w j)))) := by
  classical
  let h_step_hyp_62256 : Algebra k T := ((algebraMap S T).comp (algebraMap k S)).toAlgebra
  let h_step_hyp_44624 : Algebra (MvPolynomial ι k) T :=
    ((algebraMap S T).comp (algebraMap (MvPolynomial ι k) S)).toAlgebra
  have h_step_hyp_18874 : IsScalarTower k S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h_step_hyp_17232 : IsScalarTower (MvPolynomial ι k) S T :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h_step_hyp_32788 : IsScalarTower k (MvPolynomial ι k) T :=
    IsScalarTower.of_algebraMap_eq fun x => by
      rw [IsScalarTower.algebraMap_apply k S T x,
        IsScalarTower.algebraMap_apply k (MvPolynomial ι k) S x]
      rfl
  have h_step_hyp_42718 : Algebra.FormallyEtale S T :=
    Algebra.FormallyEtale.of_isLocalization (M := Submonoid.powers g)
  have h_step_hyp_37682 : Algebra.FormallyEtale (MvPolynomial ι k) T :=
    Algebra.FormallyEtale.comp (MvPolynomial ι k) S T
  have h_step_hyp_13992 : Algebra.FormallySmooth k T :=
    Algebra.FormallySmooth.comp k (MvPolynomial ι k) T
  have hdet' : IsUnit ((schemesCurvesDef_34 k ι T).det
      fun i : ι => KaehlerDifferential.D k T (algebraMap S T (w i))) := by
    rw [← schemes_curves_eq_of_det_lem k ι S T w]
    exact diff_det_eq_of_matrix_lem_6
  have h := mvpoly_poly_prop_of_det_lem_2 (schemesCurvesDef_34 k ι T)
    (fun i : ι => algebraMap S T (w i)) hdet'
  exact h

end h_step_hyp_3784

section Criterion

theorem schemes_curves_prop_of_ideal_submodule_lem (k : Type*) [CommRing k] (A : Type*) [CommRing A] [Algebra k A]
    [IsLocalRing A] [Algebra.FormallySmooth k A] (n : Type*) [Fintype n]
    (b : Module.Basis n A (KaehlerDifferential k A)) (J : Ideal A) (h_step_hyp_44 : J.FG)
    (h_ideal_le_hyp_4 : J ≤ IsLocalRing.maximalIdeal A) [Algebra.FormallySmooth k (A ⧸ J)] (r : ℕ)
    (x : Fin r → A) (hxJ : ∀ i : Fin r, x i ∈ J)
    (h_mem_hyp_2074 : ∀ y ∈ J,
      (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A y ∈
        Submodule.span (IsLocalRing.ResidueField A)
          (Set.range fun i : Fin r =>
            (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A (x i))) :
    J = Ideal.span (Set.range x) :=
  schemes_curves_prop_of_ideal_submodule_lem_4 k A b J h_step_hyp_44 h_ideal_le_hyp_4 r x hxJ h_mem_hyp_2074

end Criterion

section NormalForm

variable (k : Type*) [CommRing k] (ι : Type*) [Fintype ι] [DecidableEq ι]
  (S : Type*) [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
  [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
  [IsNoetherianRing S] (I q : Ideal S) [q.IsPrime]

theorem ideal_exists_lem_92
    (A : Type*) [CommRing A] [Algebra S A] [Algebra k A] [IsScalarTower k S A]
    [IsLocalization q.primeCompl A] [IsLocalRing A] [IsNoetherianRing A]
    [Algebra.FormallySmooth k (A ⧸ Ideal.map (algebraMap S A) I)]
    (hIq : I ≤ q) :
    ∃ (g : S) (w : ι → S) (T : Finset ι),
      g ∉ q ∧
      (∀ j ∈ T, w j ∈ I) ∧
      Ideal.map (algebraMap S (Localization.Away g)) (Ideal.span (w '' (↑T : Set ι))) =
        Ideal.map (algebraMap S (Localization.Away g)) I ∧
      (∀ j ∉ T, ∃ i : ι, w j = artinGaloisDef_50 k ι S i) ∧
      IsUnit (algebraMap S (Localization.Away g)
        ((schemesCurvesDef_34 k ι S).det fun i : ι => KaehlerDifferential.D k S (w i))) := by
  classical
  have h_step_hyp_60160 : Algebra.FormallyEtale S A :=
    Algebra.FormallyEtale.of_isLocalization (M := q.primeCompl)
  let h_step_hyp_43924 : Algebra (MvPolynomial ι k) A :=
    ((algebraMap S A).comp (algebraMap (MvPolynomial ι k) S)).toAlgebra
  have h_step_hyp_38148 : IsScalarTower (MvPolynomial ι k) S A :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h_step_hyp_5114 : IsScalarTower k (MvPolynomial ι k) A :=
    IsScalarTower.of_algebraMap_eq fun x => by
      rw [IsScalarTower.algebraMap_apply k S A x,
        IsScalarTower.algebraMap_apply k (MvPolynomial ι k) S x]
      rfl
  have h_step_hyp_18158 : Algebra.FormallyEtale (MvPolynomial ι k) A :=
    Algebra.FormallyEtale.comp (MvPolynomial ι k) S A
  have h_ideal_hyp : Ideal.map (algebraMap S A) q = IsLocalRing.maximalIdeal A :=
    IsLocalization.AtPrime.map_eq_maximalIdeal q A
  have h_ideal_hyp_118 : Ideal.map (algebraMap S A) I ≤ IsLocalRing.maximalIdeal A := by
    rw [← h_ideal_hyp]
    exact Ideal.map_mono hIq
  obtain ⟨artinGaloisDef_74, htF⟩ : I.FG := IsNoetherian.noetherian I
  have h_ideal_hyp_56 : Ideal.span (↑(artinGaloisDef_74.image (algebraMap S A)) : Set A)
      = Ideal.map (algebraMap S A) I := by
    rw [Finset.coe_image, ← htF, Ideal.map_span]
  obtain ⟨h_step_hyp_49420, h_step_hyp_51856, h_eq_hyp_8328, h_step_hyp_21046⟩ :=
    exists_linearIndependent (K := IsLocalRing.ResidueField A)
      (t := ((fun a : A => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
        KaehlerDifferential.D k A a) '' (↑(artinGaloisDef_74.image (algebraMap S A)) : Set A)))
  have h_supp_eq_hyp_14 : h_step_hyp_49420.Finite :=
    Set.Finite.subset (Set.Finite.image _ (Finset.finite_toSet _)) h_step_hyp_51856
  let _ : Fintype h_step_hyp_49420 := h_supp_eq_hyp_14.fintype
  choose pre h_eq_hyp_2452 h_eq_hyp_7118 using fun v : h_step_hyp_49420 => h_step_hyp_51856 v.2
  have h_step_hyp_40194 : ∀ v : h_step_hyp_49420, ∃ t : S, t ∈ artinGaloisDef_74 ∧ algebraMap S A t = pre v := by
    intro v
    have core_arithmetic_eq_lem_15176 := h_eq_hyp_2452 v
    rw [Finset.mem_coe, Finset.mem_image] at core_arithmetic_eq_lem_15176
    obtain ⟨t, ht, primeSpectrumIdealPrimeDef⟩ := core_arithmetic_eq_lem_15176
    exact ⟨t, ht, primeSpectrumIdealPrimeDef⟩
  choose val_exists_of_deriv_coeff_lem h_step_hyp_48142 h_step_hyp_48768 using h_step_hyp_40194
  obtain ⟨s, hs⟩ : ∃ s : Fin (Fintype.card h_step_hyp_49420) → S,
      ∀ i, s i = val_exists_of_deriv_coeff_lem ((Fintype.equivFin h_step_hyp_49420).symm i) := ⟨_, fun _ => rfl⟩
  have h_step_hyp_59778 : ∀ i, s i ∈ I := by
    intro i
    rw [hs i, ← htF]
    exact Submodule.subset_span (Finset.mem_coe.mpr (h_step_hyp_48142 _))
  have h_eq_hyp_9734 : (fun i : Fin (Fintype.card h_step_hyp_49420) => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
      KaehlerDifferential.D k A (algebraMap S A (s i)))
      = fun i : Fin (Fintype.card h_step_hyp_49420) =>
        (((Fintype.equivFin h_step_hyp_49420).symm i : h_step_hyp_49420) :
          IsLocalRing.ResidueField A ⊗[A] KaehlerDifferential k A) := by
    funext i
    rw [hs i, h_step_hyp_48768]
    exact h_eq_hyp_7118 _
  have hind : LinearIndependent (IsLocalRing.ResidueField A)
      (fun i : Fin (Fintype.card h_step_hyp_49420) => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
        KaehlerDifferential.D k A (algebraMap S A (s i))) := by
    rw [h_eq_hyp_9734]
    exact h_step_hyp_21046.comp _ (Fintype.equivFin h_step_hyp_49420).symm.injective
  have hrange : Set.range (fun i : Fin (Fintype.card h_step_hyp_49420) =>
      (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
        KaehlerDifferential.D k A (algebraMap S A (s i))) = h_step_hyp_49420 := by
    rw [h_eq_hyp_9734]
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      exact ((Fintype.equivFin h_step_hyp_49420).symm i).2
    · intro core_arithmetic_eq_lem_15176
      exact ⟨(Fintype.equivFin h_step_hyp_49420) ⟨v, core_arithmetic_eq_lem_15176⟩, by simp⟩
  have hxJ : ∀ i, algebraMap S A (s i) ∈ Ideal.map (algebraMap S A) I := fun i =>
    Ideal.mem_map_of_mem _ (h_step_hyp_59778 i)
  have hgen : ∀ y ∈ Ideal.map (algebraMap S A) I,
      (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A y ∈
        Submodule.span (IsLocalRing.ResidueField A)
          ((fun a : A => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
            KaehlerDifferential.D k A a) '' (↑(artinGaloisDef_74.image (algebraMap S A)) : Set A)) := by
    intro y hy
    rw [← h_ideal_hyp_56] at hy
    obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.mp hy
    rw [← hf, map_sum, TensorProduct.tmul_sum]
    refine Submodule.sum_mem _ fun a ha => ?_
    have ham : a ∈ IsLocalRing.maximalIdeal A := by
      refine h_ideal_hyp_118 ?_
      rw [← h_ideal_hyp_56]
      exact Submodule.subset_span (Finset.mem_coe.mpr ha)
    have heq : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A (f a • a)
        = IsLocalRing.residue A (f a) •
          ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A a) := by
      rw [smul_eq_mul, mul_comm,
        KaehlerDifferential.schemes_curves_eq_of_ideal_lem_48]
      exact ham
    rw [heq]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨a, Finset.mem_coe.mpr ha, rfl⟩)
  have h_ideal_mem_hyp_6 : ∀ y ∈ Ideal.map (algebraMap S A) I,
      (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A y ∈
        Submodule.span (IsLocalRing.ResidueField A)
          (Set.range fun i : Fin (Fintype.card h_step_hyp_49420) =>
            (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
              KaehlerDifferential.D k A (algebraMap S A (s i))) := by
    intro y hy
    rw [hrange, h_eq_hyp_8328]
    exact hgen y hy
  have h_ideal_hyp_92 : Ideal.map (algebraMap S A) I
      = Ideal.span (Set.range fun i : Fin (Fintype.card h_step_hyp_49420) => algebraMap S A (s i)) :=
    schemes_curves_prop_of_ideal_submodule_lem_4 k A (schemesCurvesDef_34 k ι A) (Ideal.map (algebraMap S A) I)
      (IsNoetherian.noetherian _) h_ideal_hyp_118
      (Fintype.card h_step_hyp_49420) (fun i => algebraMap S A (s i)) hxJ h_ideal_mem_hyp_6
  obtain ⟨h_step_hyp_52926, h_le_hyp_774⟩ : ∃ h_step_hyp_52926 : Module.Basis ι (IsLocalRing.ResidueField A)
      (IsLocalRing.ResidueField A ⊗[A] KaehlerDifferential k A),
      ∀ i, h_step_hyp_52926 i = (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (schemesCurvesDef_34 k ι A i) :=
    ⟨Algebra.TensorProduct.basis (IsLocalRing.ResidueField A) (schemesCurvesDef_34 k ι A),
      fun i => by simp⟩
  obtain ⟨h_step_hyp_27050, B, h_coeff_nat_deg_eq_hyp_2, h_subset_hyp_210⟩ := schemes_curves_mem_of_lin_indep_lem h_step_hyp_52926 (Fintype.card h_step_hyp_49420)
    (fun i : Fin (Fintype.card h_step_hyp_49420) => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
      KaehlerDifferential.D k A (algebraMap S A (s i))) hind
  have h_card_hyp_100 : Module.finrank (IsLocalRing.ResidueField A)
      (IsLocalRing.ResidueField A ⊗[A] KaehlerDifferential k A)
      = Fintype.card (Fin (Fintype.card h_step_hyp_49420) ⊕ {j : ι // j ∈ h_step_hyp_27050}) :=
    Module.finrank_eq_card_basis B
  have h_step_hyp_8424 : Module.finrank (IsLocalRing.ResidueField A)
      (IsLocalRing.ResidueField A ⊗[A] KaehlerDifferential k A) = Fintype.card ι :=
    Module.finrank_eq_card_basis h_step_hyp_52926
  have h_step_hyp_42050 : Fintype.card {j : ι // j ∈ h_step_hyp_27050} + Fintype.card {j : ι // ¬ (j ∈ h_step_hyp_27050)}
      = Fintype.card ι := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl (fun j : ι => j ∈ h_step_hyp_27050))
  rw [Fintype.card_sum, Fintype.card_fin] at h_card_hyp_100
  have h_card_le_hyp_80 : Fintype.card {j : ι // ¬ (j ∈ h_step_hyp_27050)} = Fintype.card h_step_hyp_49420 := by omega
  have e : {j : ι // ¬ (j ∈ h_step_hyp_27050)} ≃ Fin (Fintype.card h_step_hyp_49420) := Fintype.equivFinOfCardEq h_card_le_hyp_80
  obtain ⟨τ, h_step_hyp_40974, h_step_hyp_45300⟩ : ∃ τ : Fin (Fintype.card h_step_hyp_49420) ⊕ {j : ι // j ∈ h_step_hyp_27050} ≃ ι,
      (∀ l : Fin (Fintype.card h_step_hyp_49420), τ (Sum.inl l) = ((e.symm l : ι))) ∧
      (∀ j : {j : ι // j ∈ h_step_hyp_27050}, τ (Sum.inr j) = (j : ι)) :=
    ⟨(Equiv.sumCongr e.symm (Equiv.refl {j : ι // j ∈ h_step_hyp_27050})).trans
      ((Equiv.sumComm _ _).trans (Equiv.sumCompl (fun j : ι => j ∈ h_step_hyp_27050))),
      fun l => rfl, fun j => rfl⟩
  obtain ⟨w, h_ideal_hyp_148, hwn⟩ : ∃ w : ι → S, (∀ j, j ∈ h_step_hyp_27050 → w j = artinGaloisDef_50 k ι S j) ∧
      (∀ x : {j : ι // ¬ (j ∈ h_step_hyp_27050)}, w (x : ι) = s (e x)) := by
    refine ⟨fun j => if hj : j ∈ h_step_hyp_27050 then artinGaloisDef_50 k ι S j else s (e ⟨j, hj⟩),
      fun j hj => ?_, fun x => ?_⟩
    · exact dif_pos hj
    · exact dif_neg x.2
  have h_le_hyp_7698 : ∀ x : Fin (Fintype.card h_step_hyp_49420) ⊕ {j : ι // j ∈ h_step_hyp_27050},
      B x = (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
        KaehlerDifferential.D k A (algebraMap S A (w (τ x))) := by
    rintro (l | j)
    · rw [h_coeff_nat_deg_eq_hyp_2 l, h_step_hyp_40974 l, hwn (e.symm l), Equiv.apply_symm_apply]
    · rw [h_subset_hyp_210 j, h_step_hyp_45300 j, h_ideal_hyp_148 (j : ι) j.2, h_le_hyp_774 (j : ι), schemes_curves_eq_lem_2342,
        schemes_curves_eq_lem_2076]
  have h_step_hyp_15660 : ∀ i : ι, (B.reindex τ) i = (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
      KaehlerDifferential.D k A (algebraMap S A (w i)) := by
    intro i
    rw [Module.Basis.reindex_apply, h_le_hyp_7698 (τ.symm i), Equiv.apply_symm_apply]
  have h_eq_hyp_2374 := det_ne_zero_lem_40 (schemesCurvesDef_34 k ι A)
    (fun i : ι => KaehlerDifferential.D k A (algebraMap S A (w i))) (B.reindex τ) h_step_hyp_15660
  have h_det_hyp_18 : algebraMap S A ((schemesCurvesDef_34 k ι S).det
      (fun i : ι => KaehlerDifferential.D k S (w i)))
      = (schemesCurvesDef_34 k ι A).det
        (fun i : ι => KaehlerDifferential.D k A (algebraMap S A (w i))) :=
    schemes_curves_eq_of_det_lem k ι S A w
  have h_det_eq_hyp : ((schemesCurvesDef_34 k ι S).det fun i : ι => KaehlerDifferential.D k S (w i)) ∉ q := by
    intro hgq
    apply h_eq_hyp_2374
    rw [← h_det_hyp_18, IsLocalRing.residue_eq_zero_iff, ← h_ideal_hyp]
    exact Ideal.mem_map_of_mem _ hgq
  have h_ideal_hyp_60 : Ideal.map (algebraMap S A) (Ideal.span (w '' (↑(h_step_hyp_27050ᶜ) : Set ι)))
      = Ideal.map (algebraMap S A) I := by
    rw [Ideal.map_span, h_ideal_hyp_92]
    congr 1
    ext v
    constructor
    · rintro ⟨u, ⟨j, hj, rfl⟩, rfl⟩
      have hj' : ¬ (j ∈ h_step_hyp_27050) := Finset.mem_compl.mp (Finset.mem_coe.mp hj)
      have h_eq_hyp_1886 : w j = s (e ⟨j, hj'⟩) := hwn ⟨j, hj'⟩
      exact ⟨e ⟨j, hj'⟩, by rw [h_eq_hyp_1886]⟩
    · rintro ⟨i, rfl⟩
      refine ⟨w ((e.symm i : ι)), ⟨(e.symm i : ι), ?_, rfl⟩, ?_⟩
      · exact Finset.mem_coe.mpr (Finset.mem_compl.mpr (e.symm i).2)
      · have h_eq_hyp_1886 : w ((e.symm i : ι)) = s (e (e.symm i)) := hwn (e.symm i)
        rw [h_eq_hyp_1886, Equiv.apply_symm_apply]
  obtain ⟨g₁, h_step_hyp_14430, h_step_hyp_39172⟩ := ideal_eq_of_prime_lem_14 q A
    (Ideal.span (w '' (↑(h_step_hyp_27050ᶜ) : Set ι))) I
    (Submodule.fg_span (Set.Finite.image w (Finset.finite_toSet _)))
    (IsNoetherian.noetherian I) h_ideal_hyp_60
  refine ⟨g₁ * ((schemesCurvesDef_34 k ι S).det fun i : ι => KaehlerDifferential.D k S (w i)), w,
    h_step_hyp_27050ᶜ, ?_, ?_, ?_, ?_, ?_⟩
  · intro hmem
    rcases Ideal.IsPrime.mem_or_mem ‹q.IsPrime› hmem with h1 | h2
    · exact h_step_hyp_14430 h1
    · exact h_det_eq_hyp h2
  · intro j hj
    have hj' : ¬ (j ∈ h_step_hyp_27050) := Finset.mem_compl.mp hj
    have h_eq_hyp_1886 : w j = s (e ⟨j, hj'⟩) := hwn ⟨j, hj'⟩
    rw [h_eq_hyp_1886]
    exact h_step_hyp_59778 _
  · exact ideal_eq_lem_320 g₁
      ((schemesCurvesDef_34 k ι S).det fun i : ι => KaehlerDifferential.D k S (w i)) _ _ h_step_hyp_39172
  · intro j hj
    have hj' : j ∈ h_step_hyp_27050 := by
      by_contra hc
      exact hj (Finset.mem_compl.mpr hc)
    exact ⟨j, h_ideal_hyp_148 j hj'⟩
  · have hu : IsUnit (algebraMap S
        (Localization.Away (g₁ *
          ((schemesCurvesDef_34 k ι S).det fun i : ι => KaehlerDifferential.D k S (w i))))
        (g₁ * ((schemesCurvesDef_34 k ι S).det fun i : ι => KaehlerDifferential.D k S (w i)))) :=
      IsLocalization.map_units _ ⟨_, Submonoid.mem_powers _⟩
    rw [map_mul] at hu
    exact isUnit_of_mul_isUnit_right hu

theorem ideal_exists_lem_58
    (A : Type*) [CommRing A] [Algebra S A] [Algebra k A] [IsScalarTower k S A]
    [IsLocalization q.primeCompl A] [IsLocalRing A] [IsNoetherianRing A]
    [Algebra.FormallySmooth k (A ⧸ Ideal.map (algebraMap S A) I)]
    (hIq : I ≤ q) :
    ∃ (g : S) (w : ι → S) (T : Finset ι),
      g ∉ q ∧
      (∀ j ∈ T, w j ∈ I) ∧
      Ideal.map (algebraMap S (Localization.Away g)) (Ideal.span (w '' (↑T : Set ι))) =
        Ideal.map (algebraMap S (Localization.Away g)) I ∧
      (∀ j ∉ T, ∃ i : ι, w j = artinGaloisDef_50 k ι S i) ∧
      @Algebra.FormallyEtale (MvPolynomial ι k) (Localization.Away g) _ _
        (RingHom.toAlgebra
          (MvPolynomial.eval₂Hom
            ((algebraMap S (Localization.Away g)).comp (algebraMap k S))
            (fun j : ι => algebraMap S (Localization.Away g) (w j)))) := by
  classical
  obtain ⟨g, w, T, hgq, hwI, mvpoly_poly_coeff_eq_lem_106, h_step_hyp_46074, diff_det_eq_of_matrix_lem_6⟩ :=
    ideal_exists_lem_92 k ι S I q A hIq
  exact ⟨g, w, T, hgq, hwI, mvpoly_poly_coeff_eq_lem_106, h_step_hyp_46074,
    schemes_curves_prop_of_mvpoly_poly_lem_102 k ι S g (Localization.Away g) w diff_det_eq_of_matrix_lem_6⟩

end NormalForm

end SchemesCurvesNs228
end SchemesCurvesNs936
