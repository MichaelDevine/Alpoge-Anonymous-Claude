import Mathlib
import Reductions.Derivation.DerivationKaehlerMvpoly2
import Reductions.Kaehler.KaehlerMvpolyMatrixLe
import Reductions.Derivation.DerivationKaehlerSubmoduleMem4
import Reductions.Derivation.DerivationKaehlerSubmoduleMem

open scoped TensorProduct

namespace AuxNs6572
namespace AuxNs1605

section h_step_3327

private theorem local_ring_mem_lem_3 {A : Type*} [CommRing A] [IsLocalRing A]
    {M : Type*} [AddCommGroup M] [Module A M] {n : Type*} [Fintype n]
    (aux_sym_1749 : Module.Basis n A M) (x : M)
    (h : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] x = 0) (i : n) :
    aux_sym_1749.repr x i ∈ IsLocalRing.maximalIdeal A := by
  classical
  obtain ⟨aux_sym_6869, h_step_2843⟩ : ∃ aux_sym_6869 : Module.Basis n (IsLocalRing.ResidueField A)
      (IsLocalRing.ResidueField A ⊗[A] M),
      ∀ j, aux_sym_6869 j = (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] aux_sym_1749 j :=
    ⟨Algebra.TensorProduct.basis (IsLocalRing.ResidueField A) aux_sym_1749, fun j => by simp⟩
  have h_step_2030 : ∀ (c : A) (m : M), (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (c • m)
      = IsLocalRing.residue A c • ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] m) := by
    intro c m
    have hA1 : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (c • m)
        = (c • (1 : IsLocalRing.ResidueField A)) ⊗ₜ[A] m := (TensorProduct.smul_tmul c 1 m).symm
    have hA2 : c • (1 : IsLocalRing.ResidueField A) = IsLocalRing.residue A c := by
      rw [Algebra.smul_def, mul_one, IsLocalRing.ResidueField.algebraMap_eq]
    have aux_sym_5044 : IsLocalRing.residue A c • ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] m)
        = (IsLocalRing.residue A c * 1) ⊗ₜ[A] m := rfl
    rw [hA1, hA2, aux_sym_5044, mul_one]
  have h_step_38987 : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] x
      = ∑ j : n, IsLocalRing.residue A (aux_sym_1749.repr x j) • aux_sym_6869 j := by
    conv_lhs => rw [← aux_sym_1749.sum_repr x]
    rw [TensorProduct.tmul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [h_step_2030, h_step_2843 j]
  have h2 : aux_sym_6869.repr ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] x) i = 0 := by
    rw [h]
    simp
  rw [h_step_38987, Module.Basis.repr_sum_self] at h2
  rw [← IsLocalRing.residue_eq_zero_iff]
  exact h2

private theorem det_local_ring_ne_zero_lem_2 {A : Type*} [CommRing A] [IsLocalRing A]
    {M : Type*} [AddCommGroup M] [Module A M] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (aux_sym_5053 : Module.Basis ι A M) (G : ι → M)
    (B' : Module.Basis ι (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A ⊗[A] M))
    (hB' : ∀ i, B' i = (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] G i) :
    IsLocalRing.residue A (aux_sym_5053.det G) ≠ 0 := by
  classical
  obtain ⟨aux_sym_6869, h_step_2843⟩ : ∃ aux_sym_6869 : Module.Basis ι (IsLocalRing.ResidueField A)
      (IsLocalRing.ResidueField A ⊗[A] M),
      ∀ i, aux_sym_6869 i = (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] aux_sym_5053 i :=
    ⟨Algebra.TensorProduct.basis (IsLocalRing.ResidueField A) aux_sym_5053, fun i => by simp⟩
  have h_step_2030 : ∀ (c : A) (m : M), (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (c • m)
      = IsLocalRing.residue A c • ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] m) := by
    intro c m
    have hA1 : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (c • m)
        = (c • (1 : IsLocalRing.ResidueField A)) ⊗ₜ[A] m := (TensorProduct.smul_tmul c 1 m).symm
    have hA2 : c • (1 : IsLocalRing.ResidueField A) = IsLocalRing.residue A c := by
      rw [Algebra.smul_def, mul_one, IsLocalRing.ResidueField.algebraMap_eq]
    have aux_sym_5044 : IsLocalRing.residue A c • ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] m)
        = (IsLocalRing.residue A c * 1) ⊗ₜ[A] m := rfl
    rw [hA1, hA2, aux_sym_5044, mul_one]
  have h_step_47478 : ∀ i j : ι, aux_sym_6869.repr (B' j) i = IsLocalRing.residue A (aux_sym_5053.toMatrix G i j) := by
    intro i j
    have h_step_26091 : B' j = ∑ l : ι, IsLocalRing.residue A (aux_sym_5053.repr (G j) l) • aux_sym_6869 l := by
      rw [hB' j]
      conv_lhs => rw [← aux_sym_5053.sum_repr (G j)]
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [h_step_2030, h_step_2843 l]
    rw [h_step_26091, Module.Basis.repr_sum_self, Module.Basis.toMatrix_apply]
  have aux_sym_6395 : aux_sym_6869.det (⇑B') = IsLocalRing.residue A (aux_sym_5053.det G) := by
    rw [Module.Basis.det_apply, Module.Basis.det_apply, RingHom.map_det]
    congr 1
    ext i j
    simp only [Module.Basis.toMatrix_apply]
    exact h_step_47478 i j
  rw [← aux_sym_6395]
  exact (aux_sym_6869.isUnit_det B').ne_zero

private theorem local_ring_mem_of_kaehler_ideal_lem (k : Type*) [CommRing k] (A : Type*)
    [CommRing A] [Algebra k A] [IsLocalRing A] {n : Type*} [Fintype n]
    (aux_sym_1749 : Module.Basis n A (KaehlerDifferential k A))
    (J : Ideal A) (h_step_19513 : J ≤ IsLocalRing.maximalIdeal A)
    [Algebra.FormallySmooth k (A ⧸ J)] (z : A) (hz : z ∈ J)
    (h0 : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A z = 0) :
    z ∈ IsLocalRing.maximalIdeal A * J := by
  classical
  obtain ⟨aux_sym_5531, h_step_41026⟩ : ∃ aux_sym_5531 : Ideal A, aux_sym_5531 = IsLocalRing.maximalIdeal A * J := ⟨_, rfl⟩
  have h_step_39260 : ∀ c ∈ IsLocalRing.maximalIdeal A, ∀ u ∈ J, c * u ∈ aux_sym_5531 := by
    intro c hc u hu
    rw [h_step_41026]
    exact Ideal.mul_mem_mul hc hu
  have h_step_12770 : aux_sym_5531 ≤ J := by
    rw [h_step_41026]
    exact Ideal.mul_le_right
  have h_step_31472 : ∀ (c : A) (x : A ⧸ aux_sym_5531), c • x = Ideal.Quotient.mk aux_sym_5531 c * x := by
    intro c x
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
  have h_step_23412 : ∀ c u : A,
      c • (Ideal.Quotient.mk aux_sym_5531 u) = Ideal.Quotient.mk aux_sym_5531 (c * u) := by
    intro c u
    rw [h_step_31472, ← map_mul]
  have h_step_22640 : ∀ a ∈ aux_sym_5531, (Ideal.Quotient.mkₐ A J) a = 0 := by
    intro a ha
    show Ideal.Quotient.mk J a = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h_step_12770 ha)
  let h_step_39995 : (A ⧸ aux_sym_5531) →ₐ[A] (A ⧸ J) :=
    Ideal.Quotient.liftₐ aux_sym_5531 (Ideal.Quotient.mkₐ A J) h_step_22640
  let ρ : (A ⧸ aux_sym_5531) →ₐ[k] (A ⧸ J) := h_step_39995.restrictScalars k
  have h_step_41656 : ∀ a : A, h_step_39995 (Ideal.Quotient.mk aux_sym_5531 a) = Ideal.Quotient.mk J a := fun _ => rfl
  have h_step_25354 : ∀ a : A, ρ (Ideal.Quotient.mk aux_sym_5531 a) = Ideal.Quotient.mk J a := fun _ => rfl
  have h_step_32757 : Function.Surjective ρ := by
    intro c
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact ⟨Ideal.Quotient.mk aux_sym_5531 a, h_step_25354 a⟩
  have h_step_45807 : RingHom.ker (ρ : (A ⧸ aux_sym_5531) →+* (A ⧸ J)) ^ 2 = ⊥ := by
    rw [pow_two]
    refine le_antisymm (Ideal.mul_le.mpr ?_) bot_le
    intro u hu v aux_sym_6589
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective v
    have ha : a ∈ J := by
      have h1 : Ideal.Quotient.mk J a = 0 := by
        rw [← h_step_25354 a]
        exact RingHom.mem_ker.mp hu
      exact Ideal.Quotient.eq_zero_iff_mem.mp h1
    have hb : b ∈ J := by
      have h1 : Ideal.Quotient.mk J b = 0 := by
        rw [← h_step_25354 b]
        exact RingHom.mem_ker.mp aux_sym_6589
      exact Ideal.Quotient.eq_zero_iff_mem.mp h1
    refine (Submodule.mem_bot _).mpr ?_
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact h_step_39260 a (h_step_19513 ha) b hb
  have aux_sym_8200 : ∀ u v : A ⧸ aux_sym_5531, h_step_39995 u = 0 → h_step_39995 v = 0 → u * v = 0 := by
    intro u v hu aux_sym_6589
    have hmem : u * v ∈ RingHom.ker (ρ : (A ⧸ aux_sym_5531) →+* (A ⧸ J)) ^ 2 := by
      rw [pow_two]
      exact Ideal.mul_mem_mul (RingHom.mem_ker.mpr hu) (RingHom.mem_ker.mpr aux_sym_6589)
    rw [h_step_45807] at hmem
    simpa using hmem
  obtain ⟨σ, hσ⟩ : ∃ σ : (A ⧸ J) →ₐ[k] (A ⧸ aux_sym_5531), ∀ c, ρ (σ c) = c := by
    refine ⟨Algebra.FormallySmooth.liftOfSurjective
      (AlgHom.id k (A ⧸ J)) ρ h_step_32757 ⟨2, h_step_45807⟩, fun c => ?_⟩
    have h := Algebra.FormallySmooth.comp_liftOfSurjective
      (AlgHom.id k (A ⧸ J)) ρ h_step_32757 ⟨2, h_step_45807⟩
    have h2 := DFunLike.congr_fun h c
    simpa using h2
  have h_step_19038 : ∀ c : A ⧸ J, h_step_39995 (σ c) = c := fun c => hσ c
  have h_step_5970 : ∀ a : A,
      h_step_39995 (Ideal.Quotient.mk aux_sym_5531 a - σ (Ideal.Quotient.mk J a)) = 0 := by
    intro a
    rw [map_sub, h_step_41656 a, h_step_19038 (Ideal.Quotient.mk J a), sub_self]
  have h_step_20379 : ∀ (c : k) (a : A),
      Ideal.Quotient.mk aux_sym_5531 (c • a) = c • Ideal.Quotient.mk aux_sym_5531 a := by
    intro c a
    rw [Algebra.smul_def, map_mul, Algebra.smul_def, ← Ideal.Quotient.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply k A (A ⧸ aux_sym_5531)]
  have h_step_3189 : ∀ (c : k) (a : A),
      Ideal.Quotient.mk J (c • a) = c • Ideal.Quotient.mk J a := by
    intro c a
    rw [Algebra.smul_def, map_mul, Algebra.smul_def, ← Ideal.Quotient.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply k A (A ⧸ J)]
  have aux_sym_1264 : ∀ a b : A,
      Ideal.Quotient.mk aux_sym_5531 (a + b) - σ (Ideal.Quotient.mk J (a + b))
        = (Ideal.Quotient.mk aux_sym_5531 a - σ (Ideal.Quotient.mk J a))
          + (Ideal.Quotient.mk aux_sym_5531 b - σ (Ideal.Quotient.mk J b)) := by
    intro a b
    simp only [map_add]
    ring
  have h_step_25571 : ∀ (c : k) (a : A),
      Ideal.Quotient.mk aux_sym_5531 (c • a) - σ (Ideal.Quotient.mk J (c • a))
        = (RingHom.id k) c • (Ideal.Quotient.mk aux_sym_5531 a - σ (Ideal.Quotient.mk J a)) := by
    intro c a
    show Ideal.Quotient.mk aux_sym_5531 (c • a) - σ (Ideal.Quotient.mk J (c • a))
      = c • (Ideal.Quotient.mk aux_sym_5531 a - σ (Ideal.Quotient.mk J a))
    rw [h_step_20379 c a, h_step_3189 c a, map_smul, smul_sub]
  have h_step_3754 : ∀ a b : A,
      Ideal.Quotient.mk aux_sym_5531 (a * b) - σ (Ideal.Quotient.mk J (a * b))
        = a • (Ideal.Quotient.mk aux_sym_5531 b - σ (Ideal.Quotient.mk J b))
          + b • (Ideal.Quotient.mk aux_sym_5531 a - σ (Ideal.Quotient.mk J a)) := by
    intro a b
    have hz2 := aux_sym_8200 (Ideal.Quotient.mk aux_sym_5531 a - σ (Ideal.Quotient.mk J a))
      (Ideal.Quotient.mk aux_sym_5531 b - σ (Ideal.Quotient.mk J b)) (h_step_5970 a) (h_step_5970 b)
    rw [h_step_31472 a, h_step_31472 b]
    simp only [map_mul]
    linear_combination -hz2
  obtain ⟨h_step_23671, h_step_32533⟩ : ∃ D : Derivation k A (A ⧸ aux_sym_5531),
      ∀ a : A, D a = Ideal.Quotient.mk aux_sym_5531 a - σ (Ideal.Quotient.mk J a) :=
    ⟨Derivation.mk'
      { toFun := fun a => Ideal.Quotient.mk aux_sym_5531 a - σ (Ideal.Quotient.mk J a)
        map_add' := aux_sym_1264
        map_smul' := h_step_25571 } h_step_3754, fun _ => rfl⟩
  have h_step_6363 : ∀ a : A,
      h_step_23671.liftKaehlerDifferential (KaehlerDifferential.D k A a) = h_step_23671 a := by
    intro a
    simp [Derivation.liftKaehlerDifferential_comp_D]
  have hcomp : ∀ ω : KaehlerDifferential k A,
      h_step_39995 (h_step_23671.liftKaehlerDifferential ω) = 0 := by
    have aux_sym_5181 : (⊤ : Submodule A (KaehlerDifferential k A)) ≤
        LinearMap.ker (h_step_39995.toLinearMap.comp h_step_23671.liftKaehlerDifferential) := by
      rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
      rintro y ⟨a, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply]
      show h_step_39995 (h_step_23671.liftKaehlerDifferential (KaehlerDifferential.D k A a)) = 0
      rw [h_step_6363 a, h_step_32533 a]
      exact h_step_5970 a
    intro ω
    have h2 := aux_sym_5181 (Submodule.mem_top : ω ∈ ⊤)
    rw [LinearMap.mem_ker, LinearMap.comp_apply] at h2
    exact h2
  have h_step_36023 : ∀ i : n,
      aux_sym_1749.repr (KaehlerDifferential.D k A z) i ∈ IsLocalRing.maximalIdeal A :=
    fun i => local_ring_mem_lem_3 aux_sym_1749 (KaehlerDifferential.D k A z) h0 i
  have h_step_47151 : ∀ i : n, ∃ u : A, u ∈ J ∧
      h_step_23671.liftKaehlerDifferential (aux_sym_1749 i) = Ideal.Quotient.mk aux_sym_5531 u := by
    intro i
    obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (h_step_23671.liftKaehlerDifferential (aux_sym_1749 i))
    refine ⟨u, ?_, hu.symm⟩
    have h1 : h_step_39995 (Ideal.Quotient.mk aux_sym_5531 u) = 0 := by
      rw [hu]
      exact hcomp (aux_sym_1749 i)
    rw [h_step_41656 u] at h1
    exact Ideal.Quotient.eq_zero_iff_mem.mp h1
  have hsum : h_step_23671.liftKaehlerDifferential (KaehlerDifferential.D k A z) = 0 := by
    conv_lhs => rw [← aux_sym_1749.sum_repr (KaehlerDifferential.D k A z)]
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨u, h_step_31377, hu⟩ := h_step_47151 i
    rw [map_smul, hu, h_step_23412, Ideal.Quotient.eq_zero_iff_mem]
    exact h_step_39260 _ (h_step_36023 i) u h_step_31377
  have h_step_1400 : Ideal.Quotient.mk aux_sym_5531 z
      = h_step_23671.liftKaehlerDifferential (KaehlerDifferential.D k A z) := by
    rw [h_step_6363 z, h_step_32533 z, Ideal.Quotient.eq_zero_iff_mem.mpr hz, map_zero, sub_zero]
  have h_step_26588 : Ideal.Quotient.mk aux_sym_5531 z = 0 := by
    rw [h_step_1400, hsum]
  rw [← h_step_41026]
  exact Ideal.Quotient.eq_zero_iff_mem.mp h_step_26588

private theorem ideal_eq_of_kaehler_submodule_lem_2 (k : Type*) [CommRing k] (A : Type*) [CommRing A]
    [Algebra k A] [IsLocalRing A] {n : Type*} [Fintype n]
    (aux_sym_1749 : Module.Basis n A (KaehlerDifferential k A))
    (J : Ideal A) (h_step_32 : J.FG)
    (h_step_19513 : J ≤ IsLocalRing.maximalIdeal A) [Algebra.FormallySmooth k (A ⧸ J)] (r : ℕ)
    (x : Fin r → A) (hxJ : ∀ i : Fin r, x i ∈ J)
    (h_step_26873 : ∀ y ∈ J,
      (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A y ∈
        Submodule.span (IsLocalRing.ResidueField A)
          (Set.range fun i : Fin r =>
            (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A (x i))) :
    J = Ideal.span (Set.range x) := by
  classical
  have h_step_36930 : (IsLocalRing.maximalIdeal A • J : Ideal A)
      = IsLocalRing.maximalIdeal A * J := by
    rw [Ideal.smul_eq_mul]
  refine le_antisymm ?_ ?_
  · have aux_sym_5024 : J ≤ Ideal.span (Set.range x) ⊔ IsLocalRing.maximalIdeal A • J := by
      rw [h_step_36930]
      intro y hy
      have hy' := h_step_26873 y hy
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
          KaehlerDifferential.kaehler_local_ring_lem, hc' i]
        exact h_step_19513 (hxJ i)
      have h0 : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
          KaehlerDifferential.D k A (y - ∑ i, c' i * x i) = 0 := by
        rw [map_sub, TensorProduct.tmul_sub, hsum, hc, sub_self]
      have h_step_52093 : y - ∑ i, c' i * x i ∈ J :=
        Submodule.sub_mem _ hy
          (Submodule.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hxJ i))
      have hsq := local_ring_mem_of_kaehler_ideal_lem k A aux_sym_1749 J h_step_19513 _ h_step_52093 h0
      have hrw : y = (y - ∑ i, c' i * x i) + ∑ i, c' i * x i := by ring
      rw [hrw]
      refine Submodule.add_mem _ (Submodule.mem_sup_right hsq) (Submodule.mem_sup_left ?_)
      exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    have h_step_42751 : (⊥ : Ideal A) ≠ ⊤ := by
      intro hcon
      have h_step_35617 : (1 : A) ∈ (⊥ : Ideal A) := by
        rw [hcon]; exact Submodule.mem_top
      have hz : (1 : A) = 0 := by simp at h_step_35617
      exact one_ne_zero hz
    exact Submodule.le_of_le_smul_of_le_jacobson_bot h_step_32
      (IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal A) h_step_42751).ge aux_sym_5024
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hxJ i

private theorem ideal_alg_hom_eq_of_localization_lem_3 {S : Type*} [CommRing S] {T₁ T₂ : Type*}
    [CommRing T₁] [CommRing T₂] [Algebra S T₁] [Algebra S T₂] (g₁ d : S)
    [IsLocalization (Submonoid.powers g₁) T₁]
    [IsLocalization (Submonoid.powers (g₁ * d)) T₂] (I J : Ideal S)
    (h : Ideal.map (algebraMap S T₁) I = Ideal.map (algebraMap S T₁) J) :
    Ideal.map (algebraMap S T₂) I = Ideal.map (algebraMap S T₂) J := by
  have hgu : IsUnit (algebraMap S T₂ (g₁ * d)) :=
    IsLocalization.map_units (M := Submonoid.powers (g₁ * d)) T₂
      ⟨g₁ * d, Submonoid.mem_powers _⟩
  rw [map_mul] at hgu
  have h_step_6663 : IsUnit (algebraMap S T₂ g₁) := isUnit_of_mul_isUnit_left hgu
  have h_step_33499 : ∀ y : Submonoid.powers g₁, IsUnit (algebraMap S T₂ (y : S)) := by
    rintro ⟨y, m, rfl⟩
    show IsUnit (algebraMap S T₂ (g₁ ^ m))
    rw [map_pow]
    exact h_step_6663.pow m
  obtain ⟨F, hF⟩ : ∃ F : T₁ →+* T₂, F.comp (algebraMap S T₁) = algebraMap S T₂ :=
    ⟨IsLocalization.lift (M := Submonoid.powers g₁) (S := T₁) h_step_33499,
      RingHom.ext fun x => IsLocalization.lift_eq h_step_33499 x⟩
  calc Ideal.map (algebraMap S T₂) I
      = Ideal.map F (Ideal.map (algebraMap S T₁) I) := by rw [Ideal.map_map, hF]
    _ = Ideal.map F (Ideal.map (algebraMap S T₁) J) := by rw [h]
    _ = Ideal.map (algebraMap S T₂) J := by rw [Ideal.map_map, hF]

private theorem mvpoly_ring_hom_of_kaehler_lem (k : Type*) [CommRing k] (ι : Type*) [Fintype ι]
    [DecidableEq ι] (S : Type*) [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
    [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
    (g : S) (T : Type*) [CommRing T] [Algebra S T] [IsLocalization (Submonoid.powers g) T]
    (w : ι → S)
    (aux_sym_6395 : IsUnit (algebraMap S T
      ((kaehlerDef k ι S).det fun i : ι => KaehlerDifferential.D k S (w i)))) :
    @Algebra.FormallyEtale (MvPolynomial ι k) T _ _
      (RingHom.toAlgebra
        (MvPolynomial.eval₂Hom ((algebraMap S T).comp (algebraMap k S))
          (fun j : ι => algebraMap S T (w j)))) := by
  classical
  let h_step_55120 : Algebra k T := ((algebraMap S T).comp (algebraMap k S)).toAlgebra
  let h_step_39411 : Algebra (MvPolynomial ι k) T :=
    ((algebraMap S T).comp (algebraMap (MvPolynomial ι k) S)).toAlgebra
  have h_step_16676 : IsScalarTower k S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h_step_15211 : IsScalarTower (MvPolynomial ι k) S T :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h_step_28895 : IsScalarTower k (MvPolynomial ι k) T :=
    IsScalarTower.of_algebraMap_eq fun x => by
      rw [IsScalarTower.algebraMap_apply k S T x,
        IsScalarTower.algebraMap_apply k (MvPolynomial ι k) S x]
      rfl
  have h_step_37726 : Algebra.FormallyEtale S T :=
    Algebra.FormallyEtale.of_isLocalization (M := Submonoid.powers g)
  have h_step_33279 : Algebra.FormallyEtale (MvPolynomial ι k) T :=
    Algebra.FormallyEtale.comp (MvPolynomial ι k) S T
  have h_step_12343 : Algebra.FormallySmooth k T :=
    Algebra.FormallySmooth.comp k (MvPolynomial ι k) T
  have hdet' : IsUnit ((kaehlerDef k ι T).det
      fun i : ι => KaehlerDifferential.D k T (algebraMap S T (w i))) := by
    rw [← kaehler_det_lem k ι S T w]
    exact aux_sym_6395
  have h := mvpoly_of_kaehler_det_lem_2 (kaehlerDef k ι T)
    (fun i : ι => algebraMap S T (w i)) hdet'
  exact h

end h_step_3327

section Criterion

theorem ideal_eq_of_kaehler_submodule_lem (k : Type*) [CommRing k] (A : Type*) [CommRing A] [Algebra k A]
    [IsLocalRing A] [Algebra.FormallySmooth k A] (n : Type*) [Fintype n]
    (b : Module.Basis n A (KaehlerDifferential k A)) (J : Ideal A) (h_step_32 : J.FG)
    (h_step_19513 : J ≤ IsLocalRing.maximalIdeal A) [Algebra.FormallySmooth k (A ⧸ J)] (r : ℕ)
    (x : Fin r → A) (hxJ : ∀ i : Fin r, x i ∈ J)
    (h_step_26873 : ∀ y ∈ J,
      (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A y ∈
        Submodule.span (IsLocalRing.ResidueField A)
          (Set.range fun i : Fin r =>
            (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A (x i))) :
    J = Ideal.span (Set.range x) :=
  ideal_eq_of_kaehler_submodule_lem_2 k A b J h_step_32 h_step_19513 r x hxJ h_step_26873

end Criterion

section NormalForm

variable (k : Type*) [CommRing k] (ι : Type*) [Fintype ι] [DecidableEq ι]
  (S : Type*) [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
  [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
  [IsNoetherianRing S] (I q : Ideal S) [q.IsPrime]

theorem kaehler_det_eq_of_local_ring_lem
    (A : Type*) [CommRing A] [Algebra S A] [Algebra k A] [IsScalarTower k S A]
    [IsLocalization q.primeCompl A] [IsLocalRing A] [IsNoetherianRing A]
    [Algebra.FormallySmooth k (A ⧸ Ideal.map (algebraMap S A) I)]
    (hIq : I ≤ q) :
    ∃ (g : S) (w : ι → S) (T : Finset ι),
      g ∉ q ∧
      (∀ j ∈ T, w j ∈ I) ∧
      Ideal.map (algebraMap S (Localization.Away g)) (Ideal.span (w '' (↑T : Set ι))) =
        Ideal.map (algebraMap S (Localization.Away g)) I ∧
      (∀ j ∉ T, ∃ i : ι, w j = aux_sym_271 k ι S i) ∧
      IsUnit (algebraMap S (Localization.Away g)
        ((kaehlerDef k ι S).det fun i : ι => KaehlerDifferential.D k S (w i))) := by
  classical
  have h_step_53257 : Algebra.FormallyEtale S A :=
    Algebra.FormallyEtale.of_isLocalization (M := q.primeCompl)
  let h_step_38804 : Algebra (MvPolynomial ι k) A :=
    ((algebraMap S A).comp (algebraMap (MvPolynomial ι k) S)).toAlgebra
  have h_step_33691 : IsScalarTower (MvPolynomial ι k) S A :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h_step_4505 : IsScalarTower k (MvPolynomial ι k) A :=
    IsScalarTower.of_algebraMap_eq fun x => by
      rw [IsScalarTower.algebraMap_apply k S A x,
        IsScalarTower.algebraMap_apply k (MvPolynomial ι k) S x]
      rfl
  have h_step_16050 : Algebra.FormallyEtale (MvPolynomial ι k) A :=
    Algebra.FormallyEtale.comp (MvPolynomial ι k) S A
  have h_step_583 : Ideal.map (algebraMap S A) q = IsLocalRing.maximalIdeal A :=
    IsLocalization.AtPrime.map_eq_maximalIdeal q A
  have h_step_42543 : Ideal.map (algebraMap S A) I ≤ IsLocalRing.maximalIdeal A := by
    rw [← h_step_583]
    exact Ideal.map_mono hIq
  obtain ⟨aux_sym_410, htF⟩ : I.FG := IsNoetherian.noetherian I
  have h_step_16738 : Ideal.span (↑(aux_sym_410.image (algebraMap S A)) : Set A)
      = Ideal.map (algebraMap S A) I := by
    rw [Finset.coe_image, ← htF, Ideal.map_span]
  obtain ⟨h_step_43753, h_step_45919, h_step_47815, h_step_18622⟩ :=
    exists_linearIndependent (K := IsLocalRing.ResidueField A)
      (t := ((fun a : A => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
        KaehlerDifferential.D k A a) '' (↑(aux_sym_410.image (algebraMap S A)) : Set A)))
  have h_step_11911 : h_step_43753.Finite :=
    Set.Finite.subset (Set.Finite.image _ (Finset.finite_toSet _)) h_step_45919
  let _ : Fintype h_step_43753 := h_step_11911.fintype
  choose pre h_step_13963 h_step_40945 using fun v : h_step_43753 => h_step_45919 v.2
  have h_step_35482 : ∀ v : h_step_43753, ∃ t : S, t ∈ aux_sym_410 ∧ algebraMap S A t = pre v := by
    intro v
    have aux_sym_6589 := h_step_13963 v
    rw [Finset.mem_coe, Finset.mem_image] at aux_sym_6589
    obtain ⟨t, ht, aux_sym_1270⟩ := aux_sym_6589
    exact ⟨t, ht, aux_sym_1270⟩
  choose aux_sym_1070 h_step_42595 h_step_43165 using h_step_35482
  obtain ⟨s, hs⟩ : ∃ s : Fin (Fintype.card h_step_43753) → S,
      ∀ i, s i = aux_sym_1070 ((Fintype.equivFin h_step_43753).symm i) := ⟨_, fun _ => rfl⟩
  have h_step_52889 : ∀ i, s i ∈ I := by
    intro i
    rw [hs i, ← htF]
    exact Submodule.subset_span (Finset.mem_coe.mpr (h_step_42595 _))
  have h_step_55675 : (fun i : Fin (Fintype.card h_step_43753) => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
      KaehlerDifferential.D k A (algebraMap S A (s i)))
      = fun i : Fin (Fintype.card h_step_43753) =>
        (((Fintype.equivFin h_step_43753).symm i : h_step_43753) :
          IsLocalRing.ResidueField A ⊗[A] KaehlerDifferential k A) := by
    funext i
    rw [hs i, h_step_43165]
    exact h_step_40945 _
  have hind : LinearIndependent (IsLocalRing.ResidueField A)
      (fun i : Fin (Fintype.card h_step_43753) => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
        KaehlerDifferential.D k A (algebraMap S A (s i))) := by
    rw [h_step_55675]
    exact h_step_18622.comp _ (Fintype.equivFin h_step_43753).symm.injective
  have hrange : Set.range (fun i : Fin (Fintype.card h_step_43753) =>
      (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
        KaehlerDifferential.D k A (algebraMap S A (s i))) = h_step_43753 := by
    rw [h_step_55675]
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      exact ((Fintype.equivFin h_step_43753).symm i).2
    · intro aux_sym_6589
      exact ⟨(Fintype.equivFin h_step_43753) ⟨v, aux_sym_6589⟩, by simp⟩
  have hxJ : ∀ i, algebraMap S A (s i) ∈ Ideal.map (algebraMap S A) I := fun i =>
    Ideal.mem_map_of_mem _ (h_step_52889 i)
  have hgen : ∀ y ∈ Ideal.map (algebraMap S A) I,
      (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A y ∈
        Submodule.span (IsLocalRing.ResidueField A)
          ((fun a : A => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
            KaehlerDifferential.D k A a) '' (↑(aux_sym_410.image (algebraMap S A)) : Set A)) := by
    intro y hy
    rw [← h_step_16738] at hy
    obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.mp hy
    rw [← hf, map_sum, TensorProduct.tmul_sum]
    refine Submodule.sum_mem _ fun a ha => ?_
    have ham : a ∈ IsLocalRing.maximalIdeal A := by
      refine h_step_42543 ?_
      rw [← h_step_16738]
      exact Submodule.subset_span (Finset.mem_coe.mpr ha)
    have heq : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A (f a • a)
        = IsLocalRing.residue A (f a) •
          ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A a) := by
      rw [smul_eq_mul, mul_comm,
        KaehlerDifferential.kaehler_local_ring_lem]
      exact ham
    rw [heq]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨a, Finset.mem_coe.mpr ha, rfl⟩)
  have h_step_5590 : ∀ y ∈ Ideal.map (algebraMap S A) I,
      (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A y ∈
        Submodule.span (IsLocalRing.ResidueField A)
          (Set.range fun i : Fin (Fintype.card h_step_43753) =>
            (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
              KaehlerDifferential.D k A (algebraMap S A (s i))) := by
    intro y hy
    rw [hrange, h_step_47815]
    exact hgen y hy
  have h_step_35495 : Ideal.map (algebraMap S A) I
      = Ideal.span (Set.range fun i : Fin (Fintype.card h_step_43753) => algebraMap S A (s i)) :=
    ideal_eq_of_kaehler_submodule_lem_2 k A (kaehlerDef k ι A) (Ideal.map (algebraMap S A) I)
      (IsNoetherian.noetherian _) h_step_42543
      (Fintype.card h_step_43753) (fun i => algebraMap S A (s i)) hxJ h_step_5590
  obtain ⟨h_step_46866, h_step_2843⟩ : ∃ h_step_46866 : Module.Basis ι (IsLocalRing.ResidueField A)
      (IsLocalRing.ResidueField A ⊗[A] KaehlerDifferential k A),
      ∀ i, h_step_46866 i = (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (kaehlerDef k ι A i) :=
    ⟨Algebra.TensorProduct.basis (IsLocalRing.ResidueField A) (kaehlerDef k ι A),
      fun i => by simp⟩
  obtain ⟨h_step_23924, B, h_step_12468, h_step_46061⟩ := finset_eq_of_lin_indep_lem h_step_46866 (Fintype.card h_step_43753)
    (fun i : Fin (Fintype.card h_step_43753) => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
      KaehlerDifferential.D k A (algebraMap S A (s i))) hind
  have h_step_32069 : Module.finrank (IsLocalRing.ResidueField A)
      (IsLocalRing.ResidueField A ⊗[A] KaehlerDifferential k A)
      = Fintype.card (Fin (Fintype.card h_step_43753) ⊕ {j : ι // j ∈ h_step_23924}) :=
    Module.finrank_eq_card_basis B
  have h_step_7409 : Module.finrank (IsLocalRing.ResidueField A)
      (IsLocalRing.ResidueField A ⊗[A] KaehlerDifferential k A) = Fintype.card ι :=
    Module.finrank_eq_card_basis h_step_46866
  have h_step_37089 : Fintype.card {j : ι // j ∈ h_step_23924} + Fintype.card {j : ι // ¬ (j ∈ h_step_23924)}
      = Fintype.card ι := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl (fun j : ι => j ∈ h_step_23924))
  rw [Fintype.card_sum, Fintype.card_fin] at h_step_32069
  have h_step_11852 : Fintype.card {j : ι // ¬ (j ∈ h_step_23924)} = Fintype.card h_step_43753 := by omega
  have e : {j : ι // ¬ (j ∈ h_step_23924)} ≃ Fin (Fintype.card h_step_43753) := Fintype.equivFinOfCardEq h_step_11852
  obtain ⟨τ, h_step_36194, h_step_39992⟩ : ∃ τ : Fin (Fintype.card h_step_43753) ⊕ {j : ι // j ∈ h_step_23924} ≃ ι,
      (∀ l : Fin (Fintype.card h_step_43753), τ (Sum.inl l) = ((e.symm l : ι))) ∧
      (∀ j : {j : ι // j ∈ h_step_23924}, τ (Sum.inr j) = (j : ι)) :=
    ⟨(Equiv.sumCongr e.symm (Equiv.refl {j : ι // j ∈ h_step_23924})).trans
      ((Equiv.sumComm _ _).trans (Equiv.sumCompl (fun j : ι => j ∈ h_step_23924))),
      fun l => rfl, fun j => rfl⟩
  obtain ⟨w, h_step_54908, hwn⟩ : ∃ w : ι → S, (∀ j, j ∈ h_step_23924 → w j = aux_sym_271 k ι S j) ∧
      (∀ x : {j : ι // ¬ (j ∈ h_step_23924)}, w (x : ι) = s (e x)) := by
    refine ⟨fun j => if hj : j ∈ h_step_23924 then aux_sym_271 k ι S j else s (e ⟨j, hj⟩),
      fun j hj => ?_, fun x => ?_⟩
    · exact dif_pos hj
    · exact dif_neg x.2
  have h_step_27561 : ∀ x : Fin (Fintype.card h_step_43753) ⊕ {j : ι // j ∈ h_step_23924},
      B x = (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
        KaehlerDifferential.D k A (algebraMap S A (w (τ x))) := by
    rintro (l | j)
    · rw [h_step_12468 l, h_step_36194 l, hwn (e.symm l), Equiv.apply_symm_apply]
    · rw [h_step_46061 j, h_step_39992 j, h_step_54908 (j : ι) j.2, h_step_2843 (j : ι), kaehler_eq_lem_10,
        alg_hom_eq_lem_205]
  have h_step_13824 : ∀ i : ι, (B.reindex τ) i = (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
      KaehlerDifferential.D k A (algebraMap S A (w i)) := by
    intro i
    rw [Module.Basis.reindex_apply, h_step_27561 (τ.symm i), Equiv.apply_symm_apply]
  have h_step_13528 := det_local_ring_ne_zero_lem_2 (kaehlerDef k ι A)
    (fun i : ι => KaehlerDifferential.D k A (algebraMap S A (w i))) (B.reindex τ) h_step_13824
  have h_step_8530 : algebraMap S A ((kaehlerDef k ι S).det
      (fun i : ι => KaehlerDifferential.D k S (w i)))
      = (kaehlerDef k ι A).det
        (fun i : ι => KaehlerDifferential.D k A (algebraMap S A (w i))) :=
    kaehler_det_lem k ι S A w
  have h_step_239 : ((kaehlerDef k ι S).det fun i : ι => KaehlerDifferential.D k S (w i)) ∉ q := by
    intro hgq
    apply h_step_13528
    rw [← h_step_8530, IsLocalRing.residue_eq_zero_iff, ← h_step_583]
    exact Ideal.mem_map_of_mem _ hgq
  have h_step_18948 : Ideal.map (algebraMap S A) (Ideal.span (w '' (↑(h_step_23924ᶜ) : Set ι)))
      = Ideal.map (algebraMap S A) I := by
    rw [Ideal.map_span, h_step_35495]
    congr 1
    ext v
    constructor
    · rintro ⟨u, ⟨j, hj, rfl⟩, rfl⟩
      have hj' : ¬ (j ∈ h_step_23924) := Finset.mem_compl.mp (Finset.mem_coe.mp hj)
      have h_step_10780 : w j = s (e ⟨j, hj'⟩) := hwn ⟨j, hj'⟩
      exact ⟨e ⟨j, hj'⟩, by rw [h_step_10780]⟩
    · rintro ⟨i, rfl⟩
      refine ⟨w ((e.symm i : ι)), ⟨(e.symm i : ι), ?_, rfl⟩, ?_⟩
      · exact Finset.mem_coe.mpr (Finset.mem_compl.mpr (e.symm i).2)
      · have h_step_10780 : w ((e.symm i : ι)) = s (e (e.symm i)) := hwn (e.symm i)
        rw [h_step_10780, Equiv.apply_symm_apply]
  obtain ⟨g₁, h_step_12715, h_step_34617⟩ := ideal_localization_exists_lem q A
    (Ideal.span (w '' (↑(h_step_23924ᶜ) : Set ι))) I
    (Submodule.fg_span (Set.Finite.image w (Finset.finite_toSet _)))
    (IsNoetherian.noetherian I) h_step_18948
  refine ⟨g₁ * ((kaehlerDef k ι S).det fun i : ι => KaehlerDifferential.D k S (w i)), w,
    h_step_23924ᶜ, ?_, ?_, ?_, ?_, ?_⟩
  · intro hmem
    rcases Ideal.IsPrime.mem_or_mem ‹q.IsPrime› hmem with h1 | h2
    · exact h_step_12715 h1
    · exact h_step_239 h2
  · intro j hj
    have hj' : ¬ (j ∈ h_step_23924) := Finset.mem_compl.mp hj
    have h_step_10780 : w j = s (e ⟨j, hj'⟩) := hwn ⟨j, hj'⟩
    rw [h_step_10780]
    exact h_step_52889 _
  · exact ideal_alg_hom_eq_of_localization_lem_3 g₁
      ((kaehlerDef k ι S).det fun i : ι => KaehlerDifferential.D k S (w i)) _ _ h_step_34617
  · intro j hj
    have hj' : j ∈ h_step_23924 := by
      by_contra hc
      exact hj (Finset.mem_compl.mpr hc)
    exact ⟨j, h_step_54908 j hj'⟩
  · have hu : IsUnit (algebraMap S
        (Localization.Away (g₁ *
          ((kaehlerDef k ι S).det fun i : ι => KaehlerDifferential.D k S (w i))))
        (g₁ * ((kaehlerDef k ι S).det fun i : ι => KaehlerDifferential.D k S (w i)))) :=
      IsLocalization.map_units _ ⟨_, Submonoid.mem_powers _⟩
    rw [map_mul] at hu
    exact isUnit_of_mul_isUnit_right hu

theorem mvpoly_ideal_eq_of_local_ring_lem
    (A : Type*) [CommRing A] [Algebra S A] [Algebra k A] [IsScalarTower k S A]
    [IsLocalization q.primeCompl A] [IsLocalRing A] [IsNoetherianRing A]
    [Algebra.FormallySmooth k (A ⧸ Ideal.map (algebraMap S A) I)]
    (hIq : I ≤ q) :
    ∃ (g : S) (w : ι → S) (T : Finset ι),
      g ∉ q ∧
      (∀ j ∈ T, w j ∈ I) ∧
      Ideal.map (algebraMap S (Localization.Away g)) (Ideal.span (w '' (↑T : Set ι))) =
        Ideal.map (algebraMap S (Localization.Away g)) I ∧
      (∀ j ∉ T, ∃ i : ι, w j = aux_sym_271 k ι S i) ∧
      @Algebra.FormallyEtale (MvPolynomial ι k) (Localization.Away g) _ _
        (RingHom.toAlgebra
          (MvPolynomial.eval₂Hom
            ((algebraMap S (Localization.Away g)).comp (algebraMap k S))
            (fun j : ι => algebraMap S (Localization.Away g) (w j)))) := by
  classical
  obtain ⟨g, w, T, hgq, hwI, aux_sym_5060, h_step_40667, aux_sym_6395⟩ :=
    kaehler_det_eq_of_local_ring_lem k ι S I q A hIq
  exact ⟨g, w, T, hgq, hwI, aux_sym_5060, h_step_40667,
    mvpoly_ring_hom_of_kaehler_lem k ι S g (Localization.Away g) w aux_sym_6395⟩

end NormalForm

end AuxNs1605
end AuxNs6572
