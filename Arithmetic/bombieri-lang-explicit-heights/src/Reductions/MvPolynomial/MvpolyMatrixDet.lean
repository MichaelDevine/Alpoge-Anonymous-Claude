import Mathlib

open scoped TensorProduct

namespace AuxNs6572
namespace AuxNs2412

universe u

section Data

variable {S R B : Type u} [CommRing S] [CommRing R] [CommRing B]
  [Algebra S R] [Algebra R B] {ι σ : Type} [Finite σ]
  (hsurj : Function.Surjective (algebraMap S R))
  (P : Algebra.SubmersivePresentation R B ι σ)

noncomputable def mvpolyAlgHomDef_17 (j : σ) : MvPolynomial ι S :=
  Function.surjInv (MvPolynomial.map_surjective (algebraMap S R) hsurj) (P.relation j)

theorem mvpoly_alg_hom_eq_lem_58 (j : σ) :
    MvPolynomial.map (algebraMap S R) (mvpolyAlgHomDef_17 hsurj P j) = P.relation j :=
  Function.surjInv_eq (MvPolynomial.map_surjective (algebraMap S R) hsurj) (P.relation j)

abbrev mvpolyIdealDef_40 : Type u :=
  MvPolynomial ι S ⧸ Ideal.span (Set.range (mvpolyAlgHomDef_17 hsurj P))

private theorem mvpoly_ideal_surjective_lem :
    Function.Surjective
      ⇑(MvPolynomial.aeval (fun i : ι =>
          Ideal.Quotient.mk (Ideal.span (Set.range (mvpolyAlgHomDef_17 hsurj P))) (MvPolynomial.X i)) :
        MvPolynomial ι S →ₐ[S] mvpolyIdealDef_40 hsurj P) := by
  have h_step_12015 : (MvPolynomial.aeval (fun i : ι =>
      Ideal.Quotient.mk (Ideal.span (Set.range (mvpolyAlgHomDef_17 hsurj P))) (MvPolynomial.X i)) :
        MvPolynomial ι S →ₐ[S] mvpolyIdealDef_40 hsurj P) =
      Ideal.Quotient.mkₐ S (Ideal.span (Set.range (mvpolyAlgHomDef_17 hsurj P))) :=
    MvPolynomial.algHom_ext (fun i => by simp)
  have h : ∀ q : MvPolynomial ι S,
      (MvPolynomial.aeval (fun i : ι =>
        Ideal.Quotient.mk (Ideal.span (Set.range (mvpolyAlgHomDef_17 hsurj P))) (MvPolynomial.X i)) :
        MvPolynomial ι S →ₐ[S] mvpolyIdealDef_40 hsurj P) q =
      Ideal.Quotient.mk (Ideal.span (Set.range (mvpolyAlgHomDef_17 hsurj P))) q := by
    intro q
    rw [h_step_12015]
    rfl
  intro x
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨q, h q⟩

noncomputable def mvpolyIdealDef_33 : Algebra.Generators S (mvpolyIdealDef_40 hsurj P) ι where
  val i := Ideal.Quotient.mk (Ideal.span (Set.range (mvpolyAlgHomDef_17 hsurj P))) (MvPolynomial.X i)
  σ' := Function.surjInv (mvpoly_ideal_surjective_lem hsurj P)
  aeval_val_σ' := Function.surjInv_eq (mvpoly_ideal_surjective_lem hsurj P)

private theorem ideal_eq_lem_68 :
    Ideal.span (Set.range (mvpolyAlgHomDef_17 hsurj P)) = (mvpolyIdealDef_33 hsurj P).ker := by
  have aux_sym_1515 : (mvpolyIdealDef_33 hsurj P).val =
      fun i : ι => Ideal.Quotient.mk (Ideal.span (Set.range (mvpolyAlgHomDef_17 hsurj P)))
        (MvPolynomial.X i) := rfl
  have h : (MvPolynomial.aeval (mvpolyIdealDef_33 hsurj P).val :
        MvPolynomial ι S →ₐ[S] mvpolyIdealDef_40 hsurj P) =
      Ideal.Quotient.mkₐ S (Ideal.span (Set.range (mvpolyAlgHomDef_17 hsurj P))) :=
    MvPolynomial.algHom_ext fun i => by
      simp [aux_sym_1515]
  have hq : ∀ q : MvPolynomial ι S,
      (MvPolynomial.aeval (mvpolyIdealDef_33 hsurj P).val) q =
        Ideal.Quotient.mk (Ideal.span (Set.range (mvpolyAlgHomDef_17 hsurj P))) q :=
    fun q => DFunLike.congr_fun h q
  refine Ideal.ext fun q => ?_
  have hmem : q ∈ (mvpolyIdealDef_33 hsurj P).ker ↔
      (MvPolynomial.aeval (mvpolyIdealDef_33 hsurj P).val) q = 0 := Iff.rfl
  rw [hmem, hq q, Ideal.Quotient.eq_zero_iff_mem]

noncomputable def auxDef_2261 : Algebra.Presentation S (mvpolyIdealDef_40 hsurj P) ι σ where
  toGenerators := mvpolyIdealDef_33 hsurj P
  relation := mvpolyAlgHomDef_17 hsurj P
  span_range_relation_eq_ker := ideal_eq_lem_68 hsurj P

noncomputable def auxDef_9639 :
    Algebra.PreSubmersivePresentation S (mvpolyIdealDef_40 hsurj P) ι σ where
  toPresentation := auxDef_2261 hsurj P
  map := P.map
  map_inj := P.map_inj

@[simp] theorem aux_eq_lem_7613 (j : σ) :
    (auxDef_9639 hsurj P).relation j = mvpolyAlgHomDef_17 hsurj P j := rfl

@[simp] theorem aux_eq_lem_1698 :
    (auxDef_9639 hsurj P).map = P.map := rfl

abbrev localizationDef_9 : Type u := Localization.Away (auxDef_9639 hsurj P).jacobian

private theorem aux_lem_17268 :
    IsUnit (Algebra.PreSubmersivePresentation.comp
      (Algebra.PreSubmersivePresentation.localizationAway (S := localizationDef_9 hsurj P)
        (auxDef_9639 hsurj P).jacobian) (auxDef_9639 hsurj P)).jacobian := by
  rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
    Algebra.smul_def]
  exact (IsLocalization.Away.algebraMap_isUnit (S := localizationDef_9 hsurj P)
      (auxDef_9639 hsurj P).jacobian).mul
    (Algebra.SubmersivePresentation.localizationAway (S := localizationDef_9 hsurj P)
      (auxDef_9639 hsurj P).jacobian).jacobian_isUnit

noncomputable def auxDef_1327 :
    Algebra.SubmersivePresentation S (localizationDef_9 hsurj P) (Unit ⊕ ι) (Unit ⊕ σ) where
  toPreSubmersivePresentation :=
    Algebra.PreSubmersivePresentation.comp
      (Algebra.PreSubmersivePresentation.localizationAway (S := localizationDef_9 hsurj P)
        (auxDef_9639 hsurj P).jacobian) (auxDef_9639 hsurj P)
  jacobian_isUnit := aux_lem_17268 hsurj P

theorem aux_lem_8641 [Finite ι] :
    Algebra.IsStandardSmooth S (localizationDef_9 hsurj P) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Fintype σ := Fintype.ofFinite σ
  exact ⟨Unit ⊕ ι, Unit ⊕ σ, inferInstance, inferInstance, ⟨auxDef_1327 hsurj P⟩⟩

noncomputable def mvpolyIdealAlgHomDef_2 :
    MvPolynomial ι R →ₐ[R] R ⊗[S] localizationDef_9 hsurj P :=
  MvPolynomial.aeval fun i : ι =>
    (1 : R) ⊗ₜ[S] (algebraMap (mvpolyIdealDef_40 hsurj P) (localizationDef_9 hsurj P)
      (Ideal.Quotient.mk (Ideal.span (Set.range (mvpolyAlgHomDef_17 hsurj P))) (MvPolynomial.X i)))

private theorem mvpoly_ideal_lem_8 (f : MvPolynomial ι S) :
    mvpolyIdealAlgHomDef_2 hsurj P (MvPolynomial.map (algebraMap S R) f) =
      (1 : R) ⊗ₜ[S] (algebraMap (mvpolyIdealDef_40 hsurj P) (localizationDef_9 hsurj P)
        (Ideal.Quotient.mk (Ideal.span (Set.range (mvpolyAlgHomDef_17 hsurj P))) f)) := by
  induction f using MvPolynomial.induction_on
  next a =>
    have hI : Ideal.Quotient.mk (Ideal.span (Set.range (mvpolyAlgHomDef_17 hsurj P)))
        (MvPolynomial.C a) = algebraMap S (mvpolyIdealDef_40 hsurj P) a := by
      rw [← MvPolynomial.algebraMap_eq]
      exact (Ideal.Quotient.mkₐ S (Ideal.span (Set.range (mvpolyAlgHomDef_17 hsurj P)))).commutes a
    have hL : mvpolyIdealAlgHomDef_2 hsurj P (MvPolynomial.map (algebraMap S R) (MvPolynomial.C a))
        = algebraMap S (R ⊗[S] localizationDef_9 hsurj P) a := by
      rw [MvPolynomial.map_C]
      simp only [mvpolyIdealAlgHomDef_2, MvPolynomial.aeval_C]
      rw [← IsScalarTower.algebraMap_apply S R (R ⊗[S] localizationDef_9 hsurj P) a]
    rw [hL, hI, ← IsScalarTower.algebraMap_apply S (mvpolyIdealDef_40 hsurj P) (localizationDef_9 hsurj P) a,
      Algebra.algebraMap_eq_smul_one a, Algebra.algebraMap_eq_smul_one a,
      Algebra.TensorProduct.one_def, TensorProduct.tmul_smul]
  next p q hp hq =>
    simp [hp, hq, TensorProduct.tmul_add]
  next p i hp =>
    have hX : mvpolyIdealAlgHomDef_2 hsurj P (MvPolynomial.X i)
        = (1 : R) ⊗ₜ[S] (algebraMap (mvpolyIdealDef_40 hsurj P) (localizationDef_9 hsurj P)
            (Ideal.Quotient.mk (Ideal.span (Set.range (mvpolyAlgHomDef_17 hsurj P)))
              (MvPolynomial.X i))) := by
      simp [mvpolyIdealAlgHomDef_2]
    simp [hp, hX, Algebra.TensorProduct.tmul_mul_tmul]

private theorem aux_eq_zero_lem_730 (j : σ) :
    mvpolyIdealAlgHomDef_2 hsurj P (P.relation j) = 0 := by
  have hz : Ideal.Quotient.mk (Ideal.span (Set.range (mvpolyAlgHomDef_17 hsurj P)))
      (mvpolyAlgHomDef_17 hsurj P j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self j))
  have h := mvpoly_ideal_lem_8 hsurj P (mvpolyAlgHomDef_17 hsurj P j)
  rw [mvpoly_alg_hom_eq_lem_58 hsurj P j, hz] at h
  simpa using h

private theorem eq_zero_of_mvpoly_alg_hom_lem (q : MvPolynomial ι R)
    (hq : (MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B) q = 0) :
    mvpolyIdealAlgHomDef_2 hsurj P q = 0 := by
  have hmem : q ∈ Ideal.span (Set.range P.relation) := by
    rw [P.span_range_relation_eq_ker, Algebra.Generators.ker_eq_ker_aeval_val]
    simpa only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using hq
  have hsub : Ideal.span (Set.range P.relation) ≤
      RingHom.ker (mvpolyIdealAlgHomDef_2 hsurj P : MvPolynomial ι R →+* R ⊗[S] localizationDef_9 hsurj P) := by
    rw [Ideal.span_le]
    rintro x ⟨j, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.coe_toRingHom]
    exact aux_eq_zero_lem_730 hsurj P j
  simpa only [RingHom.mem_ker, AlgHom.coe_toRingHom] using hsub hmem

private theorem aux_eq_lem_1103 :
    mvpolyIdealAlgHomDef_2 hsurj P (P.σ' 1) = 1 := by
  have h1 : (MvPolynomial.aeval P.val) (P.σ' (1 : B) - 1) = 0 := by
    rw [map_sub, map_one, P.aeval_val_σ' 1, sub_self]
  have hA : P.σ' (1 : B) - 1 ∈ Ideal.span (Set.range P.relation) := by
    rw [P.span_range_relation_eq_ker, Algebra.Generators.ker_eq_ker_aeval_val]
    exact RingHom.mem_ker.mpr h1
  have hsub : Ideal.span (Set.range P.relation) ≤
      RingHom.ker (mvpolyIdealAlgHomDef_2 hsurj P).toRingHom := by
    rw [Ideal.span_le]
    intro x hx
    obtain ⟨j, rfl⟩ := hx
    exact aux_eq_zero_lem_730 hsurj P j
  have h0 : mvpolyIdealAlgHomDef_2 hsurj P (P.σ' (1 : B) - 1) = 0 :=
    RingHom.mem_ker.mp (hsub hA)
  rw [map_sub, map_one] at h0
  linear_combination h0

private theorem aux_lem_30704 (x y : B) :
    mvpolyIdealAlgHomDef_2 hsurj P (P.σ' (x * y)) =
      mvpolyIdealAlgHomDef_2 hsurj P (P.σ' x) * mvpolyIdealAlgHomDef_2 hsurj P (P.σ' y) := by
  have aux_sym_5181 : (MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B)
      (P.σ' (x * y) - P.σ' x * P.σ' y) = 0 := by
    simp [P.aeval_val_σ']
  have h := eq_zero_of_mvpoly_alg_hom_lem hsurj P _ aux_sym_5181
  rw [map_sub, map_mul] at h
  linear_combination h

private theorem aux_eq_zero_lem_801 :
    mvpolyIdealAlgHomDef_2 hsurj P (P.σ' 0) = 0 := by
  have hrel : ∀ j : σ, mvpolyIdealAlgHomDef_2 hsurj P (P.relation j) = 0 := by
    intro j
    have hq : Ideal.Quotient.mk (Ideal.span (Set.range (mvpolyAlgHomDef_17 hsurj P)))
        (mvpolyAlgHomDef_17 hsurj P j) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩)
    rw [← mvpoly_alg_hom_eq_lem_58 hsurj P j, mvpoly_ideal_lem_8]
    simp [hq]
  have h0 : (MvPolynomial.aeval P.val) (P.σ' (0 : B)) = 0 := P.aeval_val_σ' 0
  have hmem : P.σ' (0 : B) ∈ Ideal.span (Set.range P.relation) := by
    rw [P.span_range_relation_eq_ker, Algebra.Generators.ker_eq_ker_aeval_val]
    exact RingHom.mem_ker.mpr h0
  have hsub : Ideal.span (Set.range P.relation) ≤
      RingHom.ker (mvpolyIdealAlgHomDef_2 hsurj P).toRingHom := by
    rw [Ideal.span_le]
    rintro x ⟨j, rfl⟩
    exact SetLike.mem_coe.mpr (RingHom.mem_ker.mpr (hrel j))
  exact RingHom.mem_ker.mp (hsub hmem)

private theorem aux_lem_6586 (x y : B) :
    mvpolyIdealAlgHomDef_2 hsurj P (P.σ' (x + y)) =
      mvpolyIdealAlgHomDef_2 hsurj P (P.σ' x) + mvpolyIdealAlgHomDef_2 hsurj P (P.σ' y) := by
  have h1 : (MvPolynomial.aeval P.val) (P.σ' (x + y) - (P.σ' x + P.σ' y)) = 0 := by
    rw [map_sub, map_add, P.aeval_val_σ' (x + y), P.aeval_val_σ' x, P.aeval_val_σ' y, sub_self]
  have hA : P.σ' (x + y) - (P.σ' x + P.σ' y) ∈ Ideal.span (Set.range P.relation) := by
    rw [P.span_range_relation_eq_ker, Algebra.Generators.ker_eq_ker_aeval_val]
    exact RingHom.mem_ker.mpr h1
  have hsub : Ideal.span (Set.range P.relation) ≤
      RingHom.ker (mvpolyIdealAlgHomDef_2 hsurj P).toRingHom := by
    rw [Ideal.span_le]
    intro z hz
    obtain ⟨j, rfl⟩ := hz
    exact aux_eq_zero_lem_730 hsurj P j
  have h0 : mvpolyIdealAlgHomDef_2 hsurj P (P.σ' (x + y) - (P.σ' x + P.σ' y)) = 0 :=
    RingHom.mem_ker.mp (hsub hA)
  rw [map_sub, map_add] at h0
  linear_combination h0

private theorem alg_hom_lem_155 (r : R) :
    mvpolyIdealAlgHomDef_2 hsurj P (P.σ' (algebraMap R B r)) =
      algebraMap R (R ⊗[S] localizationDef_9 hsurj P) r := by
  have h1 : (MvPolynomial.aeval P.val) (P.σ' (algebraMap R B r) - MvPolynomial.C r) = 0 := by
    rw [map_sub, P.aeval_val_σ' (algebraMap R B r), MvPolynomial.aeval_C, sub_self]
  have hA : P.σ' (algebraMap R B r) - MvPolynomial.C r ∈
      Ideal.span (Set.range P.relation) := by
    rw [P.span_range_relation_eq_ker, Algebra.Generators.ker_eq_ker_aeval_val]
    exact RingHom.mem_ker.mpr h1
  have hsub : Ideal.span (Set.range P.relation) ≤
      RingHom.ker (mvpolyIdealAlgHomDef_2 hsurj P).toRingHom := by
    rw [Ideal.span_le]
    intro z hz
    obtain ⟨j, rfl⟩ := hz
    exact aux_eq_zero_lem_730 hsurj P j
  have h0 : mvpolyIdealAlgHomDef_2 hsurj P (P.σ' (algebraMap R B r) - MvPolynomial.C r) = 0 :=
    RingHom.mem_ker.mp (hsub hA)
  have hC : mvpolyIdealAlgHomDef_2 hsurj P (MvPolynomial.C r) =
      algebraMap R (R ⊗[S] localizationDef_9 hsurj P) r := by
    have h_step_50760 := (mvpolyIdealAlgHomDef_2 hsurj P).commutes r
    rwa [MvPolynomial.algebraMap_eq] at h_step_50760
  rw [map_sub, hC] at h0
  linear_combination h0

noncomputable def algHomDef_241 : B →ₐ[R] R ⊗[S] localizationDef_9 hsurj P where
  toFun b := mvpolyIdealAlgHomDef_2 hsurj P (P.σ' b)
  map_one' := aux_eq_lem_1103 hsurj P
  map_mul' := aux_lem_30704 hsurj P
  map_zero' := aux_eq_zero_lem_801 hsurj P
  map_add' := aux_lem_6586 hsurj P
  commutes' := alg_hom_lem_155 hsurj P

theorem mvpoly_aeval_eq_lem_84 (q : MvPolynomial ι R) :
    algHomDef_241 hsurj P (MvPolynomial.aeval P.val q) = mvpolyIdealAlgHomDef_2 hsurj P q := by
  have aux_sym_5181 : (MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B)
      (P.σ' ((MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B) q) - q) = 0 := by
    rw [map_sub, P.aeval_val_σ', sub_self]
  have h := eq_zero_of_mvpoly_alg_hom_lem hsurj P _ aux_sym_5181
  rw [map_sub] at h
  have hf : algHomDef_241 hsurj P ((MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B) q)
      = mvpolyIdealAlgHomDef_2 hsurj P
          (P.σ' ((MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B) q)) := rfl
  rw [hf]
  linear_combination h

section Tower

variable [Algebra S B] [IsScalarTower S R B]

theorem mvpoly_alg_hom_eq_zero_of_ideal_lem (q : MvPolynomial ι S)
    (hq : q ∈ Ideal.span (Set.range (mvpolyAlgHomDef_17 hsurj P))) :
    (MvPolynomial.aeval P.val : MvPolynomial ι S →ₐ[S] B) q = 0 := by
  have hsub : Ideal.span (Set.range (mvpolyAlgHomDef_17 hsurj P)) ≤
      RingHom.ker (MvPolynomial.aeval P.val : MvPolynomial ι S →ₐ[S] B).toRingHom := by
    rw [Ideal.span_le]
    rintro x ⟨j, rfl⟩
    have hmem : P.relation j ∈ Ideal.span (Set.range P.relation) :=
      Ideal.subset_span ⟨j, rfl⟩
    rw [P.span_range_relation_eq_ker, Algebra.Generators.ker_eq_ker_aeval_val] at hmem
    have h0 : (MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B) (P.relation j) = 0 := by
      simpa only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using hmem
    have h1 : (MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B)
        (MvPolynomial.map (algebraMap S R) (mvpolyAlgHomDef_17 hsurj P j)) =
          (MvPolynomial.aeval P.val : MvPolynomial ι S →ₐ[S] B) (mvpolyAlgHomDef_17 hsurj P j) := by
      rw [MvPolynomial.aeval_map_algebraMap]
    rw [mvpoly_alg_hom_eq_lem_58 hsurj P j] at h1
    have h2 : (MvPolynomial.aeval P.val : MvPolynomial ι S →ₐ[S] B)
        (mvpolyAlgHomDef_17 hsurj P j) = 0 := by
      rw [← h1]
      exact h0
    simpa only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] using h2
  simpa only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using hsub hq

noncomputable def mvpolyIdealAlgHomDef_8 : mvpolyIdealDef_40 hsurj P →ₐ[S] B :=
  Ideal.Quotient.liftₐ (Ideal.span (Set.range (mvpolyAlgHomDef_17 hsurj P)))
    (MvPolynomial.aeval P.val : MvPolynomial ι S →ₐ[S] B)
    (mvpoly_alg_hom_eq_zero_of_ideal_lem hsurj P)

@[simp] theorem mvpoly_ideal_lem_17 (q : MvPolynomial ι S) :
    mvpolyIdealAlgHomDef_8 hsurj P
        (Ideal.Quotient.mk (Ideal.span (Set.range (mvpolyAlgHomDef_17 hsurj P))) q) =
      (MvPolynomial.aeval P.val : MvPolynomial ι S →ₐ[S] B) q := rfl

private theorem aux_lem_18756 :
    IsUnit ((mvpolyIdealAlgHomDef_8 hsurj P).toRingHom (auxDef_9639 hsurj P).jacobian) := by
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  have aux_sym_1515 : (auxDef_9639 hsurj P).val =
      fun i : ι => Ideal.Quotient.mk (Ideal.span (Set.range (mvpolyAlgHomDef_17 hsurj P)))
        (MvPolynomial.X i) := rfl
  have aux_sym_1068 : ∀ q : MvPolynomial ι S,
      (MvPolynomial.aeval (auxDef_9639 hsurj P).val) q =
        Ideal.Quotient.mk (Ideal.span (Set.range (mvpolyAlgHomDef_17 hsurj P))) q := by
    have h : (MvPolynomial.aeval (auxDef_9639 hsurj P).val :
          MvPolynomial ι S →ₐ[S] mvpolyIdealDef_40 hsurj P) =
        Ideal.Quotient.mkₐ S (Ideal.span (Set.range (mvpolyAlgHomDef_17 hsurj P))) :=
      MvPolynomial.algHom_ext fun i => by simp [aux_sym_1515]
    exact fun q => DFunLike.congr_fun h q
  have h_step_47478 : ∀ a b : σ,
      MvPolynomial.map (algebraMap S R) ((auxDef_9639 hsurj P).jacobiMatrix a b)
        = P.jacobiMatrix a b := by
    intro a b
    rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply,
      Algebra.PreSubmersivePresentation.jacobiMatrix_apply, aux_eq_lem_1698,
      aux_eq_lem_7613, ← MvPolynomial.pderiv_map, mvpoly_alg_hom_eq_lem_58]
  have h1 : (auxDef_9639 hsurj P).jacobiMatrix.map
      (MvPolynomial.map (algebraMap S R)) = P.jacobiMatrix := by
    refine Matrix.ext fun a b => ?_
    rw [Matrix.map_apply]
    exact h_step_47478 a b
  have aux_sym_6395 : MvPolynomial.map (algebraMap S R)
      ((auxDef_9639 hsurj P).jacobiMatrix.det) = P.jacobiMatrix.det := by
    calc MvPolynomial.map (algebraMap S R) ((auxDef_9639 hsurj P).jacobiMatrix.det)
        = ((auxDef_9639 hsurj P).jacobiMatrix.map
            (MvPolynomial.map (algebraMap S R))).det := RingHom.map_det ..
      _ = P.jacobiMatrix.det := by rw [h1]
  have h_step_47315 : (auxDef_9639 hsurj P).jacobian =
      Ideal.Quotient.mk (Ideal.span (Set.range (mvpolyAlgHomDef_17 hsurj P)))
        ((auxDef_9639 hsurj P).jacobiMatrix.det) := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
    exact aux_sym_1068 _
  have h_step_35353 : P.jacobian =
      (MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B) P.jacobiMatrix.det := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det,
      Algebra.Generators.algebraMap_apply]
  have h2 : IsUnit (mvpolyIdealAlgHomDef_8 hsurj P ((auxDef_9639 hsurj P).jacobian)) := by
    have h_step_2030 : mvpolyIdealAlgHomDef_8 hsurj P ((auxDef_9639 hsurj P).jacobian) = P.jacobian := by
      rw [h_step_47315, mvpoly_ideal_lem_17, h_step_35353, ← aux_sym_6395]
      simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
      rw [← IsScalarTower.algebraMap_eq S R B]
    rw [h_step_2030]
    exact P.jacobian_isUnit
  simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using h2

private theorem localization_ring_hom_eq_lem_2 (s : S) :
    ((IsLocalization.Away.lift (auxDef_9639 hsurj P).jacobian
        (aux_lem_18756 hsurj P) : localizationDef_9 hsurj P →+* B))
      (algebraMap S (localizationDef_9 hsurj P) s) = algebraMap S B s := by
  have h : ∀ x : mvpolyIdealDef_40 hsurj P,
      ((IsLocalization.Away.lift (auxDef_9639 hsurj P).jacobian
          (aux_lem_18756 hsurj P) : localizationDef_9 hsurj P →+* B))
        (algebraMap (mvpolyIdealDef_40 hsurj P) (localizationDef_9 hsurj P) x) =
        (mvpolyIdealAlgHomDef_8 hsurj P).toRingHom x := by
    intro x
    exact IsLocalization.lift_eq ..
  rw [IsScalarTower.algebraMap_apply S (mvpolyIdealDef_40 hsurj P) (localizationDef_9 hsurj P) s, h]
  exact (mvpolyIdealAlgHomDef_8 hsurj P).commutes s

noncomputable def aux_sym_4269 : localizationDef_9 hsurj P →ₐ[S] B :=
  { (IsLocalization.Away.lift (auxDef_9639 hsurj P).jacobian
      (aux_lem_18756 hsurj P) : localizationDef_9 hsurj P →+* B) with
    commutes' := localization_ring_hom_eq_lem_2 hsurj P }

theorem alg_hom_lem_171 (x : mvpolyIdealDef_40 hsurj P) :
    aux_sym_4269 hsurj P (algebraMap (mvpolyIdealDef_40 hsurj P) (localizationDef_9 hsurj P) x) =
      mvpolyIdealAlgHomDef_8 hsurj P x := by
  have h : aux_sym_4269 hsurj P (algebraMap (mvpolyIdealDef_40 hsurj P) (localizationDef_9 hsurj P) x) =
      (IsLocalization.Away.lift (auxDef_9639 hsurj P).jacobian
        (aux_lem_18756 hsurj P) : localizationDef_9 hsurj P →+* B)
        (algebraMap (mvpolyIdealDef_40 hsurj P) (localizationDef_9 hsurj P) x) := rfl
  rw [h]
  simp only [IsLocalization.Away.lift_eq, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]

theorem aux_surjective_lem_64 : Function.Surjective (aux_sym_4269 hsurj P) := by
  intro b
  obtain ⟨p, hp⟩ := MvPolynomial.map_surjective (algebraMap S R) hsurj (P.σ' b)
  have h1 : (MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B)
      (MvPolynomial.map (algebraMap S R) p) =
        (MvPolynomial.aeval P.val : MvPolynomial ι S →ₐ[S] B) p := by
    rw [MvPolynomial.aeval_map_algebraMap]
  refine ⟨algebraMap (mvpolyIdealDef_40 hsurj P) (localizationDef_9 hsurj P)
    (Ideal.Quotient.mk (Ideal.span (Set.range (mvpolyAlgHomDef_17 hsurj P))) p), ?_⟩
  rw [alg_hom_lem_171, mvpoly_ideal_lem_17, ← h1, hp]
  exact P.aeval_val_σ' b

noncomputable def auxDef_121 : (R ⊗[S] localizationDef_9 hsurj P) →ₐ[R] B :=
  Algebra.TensorProduct.lift (Algebra.ofId R B) (aux_sym_4269 hsurj P)
    (fun _ _ => Commute.all _ _)

private theorem alg_hom_lem_84 (q : mvpolyIdealDef_40 hsurj P) :
    algHomDef_241 hsurj P (mvpolyIdealAlgHomDef_8 hsurj P q) =
      (1 : R) ⊗ₜ[S] (algebraMap (mvpolyIdealDef_40 hsurj P) (localizationDef_9 hsurj P) q) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  have h1 : (MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B)
      (MvPolynomial.map (algebraMap S R) p) =
        (MvPolynomial.aeval P.val : MvPolynomial ι S →ₐ[S] B) p := by
    rw [MvPolynomial.aeval_map_algebraMap]
  rw [mvpoly_ideal_lem_17, ← h1, mvpoly_aeval_eq_lem_84]
  exact mvpoly_ideal_lem_8 hsurj P p

private theorem aux_eq_lem_6337 (x : localizationDef_9 hsurj P) :
    algHomDef_241 hsurj P (aux_sym_4269 hsurj P x) = (1 : R) ⊗ₜ[S] x := by
  have key : (algHomDef_241 hsurj P).toRingHom.comp (aux_sym_4269 hsurj P).toRingHom =
      (Algebra.TensorProduct.includeRight :
        localizationDef_9 hsurj P →ₐ[S] R ⊗[S] localizationDef_9 hsurj P).toRingHom := by
    refine IsLocalization.ringHom_ext
      (Submonoid.powers (auxDef_9639 hsurj P).jacobian) ?_
    refine RingHom.ext fun q => ?_
    have h := alg_hom_lem_84 hsurj P q
    rw [← alg_hom_lem_171 hsurj P q] at h
    exact h
  exact DFunLike.congr_fun key x

theorem aux_bijective_lem_16 : Function.Bijective (auxDef_121 hsurj P) := by
  constructor
  · have hleft : Function.LeftInverse (algHomDef_241 hsurj P) (auxDef_121 hsurj P) := by
      intro t
      refine TensorProduct.induction_on
        (motive := fun t => algHomDef_241 hsurj P (auxDef_121 hsurj P t) = t) t ?_ ?_ ?_
      · simp
      · intro r x
        have h1 : auxDef_121 hsurj P (r ⊗ₜ[S] x)
            = algebraMap R B r * aux_sym_4269 hsurj P x := by
          simp only [auxDef_121, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply]
        have h2 : algHomDef_241 hsurj P (algebraMap R B r)
            = r ⊗ₜ[S] (1 : localizationDef_9 hsurj P) := (algHomDef_241 hsurj P).commutes r
        rw [h1, map_mul, h2, aux_eq_lem_6337,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      · intro a b ha hb
        rw [map_add, map_add, ha, hb]
    exact hleft.injective
  · intro b
    obtain ⟨x, hx⟩ := aux_surjective_lem_64 hsurj P b
    refine ⟨(1 : R) ⊗ₜ[S] x, ?_⟩
    rw [← hx]
    simp only [auxDef_121, Algebra.TensorProduct.lift_tmul, map_one, one_mul]

noncomputable def algHomDef_254 : (R ⊗[S] localizationDef_9 hsurj P) ≃ₐ[R] B :=
  AlgEquiv.ofBijective (auxDef_121 hsurj P) (aux_bijective_lem_16 hsurj P)

theorem aux_eq_lem_813 (b' : localizationDef_9 hsurj P) :
    algHomDef_254 hsurj P (1 ⊗ₜ[S] b') = aux_sym_4269 hsurj P b' := by
  have h : algHomDef_254 hsurj P (1 ⊗ₜ[S] b')
      = (Algebra.ofId R B) (1 : R) * aux_sym_4269 hsurj P b' := rfl
  rw [h, map_one, one_mul]

end Tower

end Data

section Statement

variable (S R B : Type u) [CommRing S] [CommRing R] [CommRing B]
  [Algebra S R] [Algebra R B] [Algebra S B] [IsScalarTower S R B]

theorem alg_hom_eq_lem_38 [Algebra.IsStandardSmooth R B]
    (hsurj : Function.Surjective (algebraMap S R)) :
    ∃ (B' : Type u) (_ : CommRing B') (_ : Algebra S B') (f : B' →ₐ[S] B),
      Algebra.IsStandardSmooth S B' ∧ Function.Surjective f ∧
        ∃ e : (R ⊗[S] B') ≃ₐ[R] B, ∀ b' : B', e (1 ⊗ₜ[S] b') = f b' := by
  obtain ⟨ι, σ, hι, hσ, ⟨P⟩⟩ := ‹Algebra.IsStandardSmooth R B›
  have : Finite ι := hσ
  have : Finite σ := hι
  exact ⟨localizationDef_9 hsurj P, inferInstance, inferInstance, aux_sym_4269 hsurj P,
    aux_lem_8641 hsurj P, aux_surjective_lem_64 hsurj P,
    algHomDef_254 hsurj P, aux_eq_lem_813 hsurj P⟩

end Statement

end AuxNs2412
end AuxNs6572
