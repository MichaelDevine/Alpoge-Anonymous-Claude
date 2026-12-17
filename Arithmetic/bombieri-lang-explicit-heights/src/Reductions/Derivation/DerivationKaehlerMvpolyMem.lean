import Mathlib
import Reductions.Derivation.DerivationKaehlerMvpoly2
import Reductions.Kaehler.KaehlerMvpolyMatrixLe
import Reductions.Derivation.DerivationKaehlerMvpoly
import Reductions.Derivation.DerivationKaehlerSubmoduleMem

open scoped TensorProduct

namespace AuxNs6572
namespace AuxNs1605

section Adapted

private theorem local_ring_mem_lem_2 (k : Type*) [CommRing k] (A : Type*)
    [CommRing A] [Algebra k A] [IsLocalRing A] [Algebra k (IsLocalRing.ResidueField A)]
    [IsScalarTower k A (IsLocalRing.ResidueField A)]
    [Algebra.FormallySmooth k (IsLocalRing.ResidueField A)] :
    ∃ w : A → A,
      (∀ a : A, a - w a ∈ IsLocalRing.maximalIdeal A) ∧
      (∀ a b : A, w a + w b - w (a + b) ∈ IsLocalRing.maximalIdeal A ^ 2) ∧
      (∀ (c : k) (a : A), c • w a - w (c • a) ∈ IsLocalRing.maximalIdeal A ^ 2) ∧
      (∀ a b : A, w a * w b - w (a * b) ∈ IsLocalRing.maximalIdeal A ^ 2) ∧
      (∀ a : A, a ∈ IsLocalRing.maximalIdeal A → w a ∈ IsLocalRing.maximalIdeal A ^ 2) := by
  classical
  have hsq : ∀ a ∈ IsLocalRing.maximalIdeal A ^ 2,
      (IsScalarTower.toAlgHom k A (IsLocalRing.ResidueField A)) a = 0 := by
    intro a ha
    show algebraMap A (IsLocalRing.ResidueField A) a = 0
    rw [IsLocalRing.ResidueField.algebraMap_eq, IsLocalRing.residue_eq_zero_iff]
    exact Ideal.pow_le_self (by norm_num) ha
  obtain ⟨ρ, h_step_25354⟩ : ∃ ρ : (A ⧸ IsLocalRing.maximalIdeal A ^ 2) →ₐ[k]
      IsLocalRing.ResidueField A,
      ∀ a : A, ρ (Ideal.Quotient.mk (IsLocalRing.maximalIdeal A ^ 2) a)
        = IsLocalRing.residue A a := by
    refine ⟨Ideal.Quotient.liftₐ (IsLocalRing.maximalIdeal A ^ 2)
      (IsScalarTower.toAlgHom k A (IsLocalRing.ResidueField A)) hsq, fun a => ?_⟩
    show algebraMap A (IsLocalRing.ResidueField A) a = IsLocalRing.residue A a
    rw [IsLocalRing.ResidueField.algebraMap_eq]
  have h_step_32757 : Function.Surjective ρ := by
    intro c
    obtain ⟨a, ha⟩ := IsLocalRing.residue_surjective (R := A) c
    exact ⟨Ideal.Quotient.mk _ a, by rw [h_step_25354 a]; exact ha⟩
  have h_step_45807 : RingHom.ker (ρ : (A ⧸ IsLocalRing.maximalIdeal A ^ 2) →+*
      IsLocalRing.ResidueField A) ^ 2 = ⊥ := by
    have aux_sym_4200 : RingHom.ker (ρ : (A ⧸ IsLocalRing.maximalIdeal A ^ 2) →+*
        IsLocalRing.ResidueField A) ^ 2
        = RingHom.ker (ρ : (A ⧸ IsLocalRing.maximalIdeal A ^ 2) →+*
            IsLocalRing.ResidueField A)
          * RingHom.ker (ρ : (A ⧸ IsLocalRing.maximalIdeal A ^ 2) →+*
            IsLocalRing.ResidueField A) := pow_two _
    rw [aux_sym_4200]
    refine le_antisymm ?_ bot_le
    rw [Ideal.mul_le]
    intro u hu v aux_sym_6589
    have hu' : ρ u = 0 := RingHom.mem_ker.mp hu
    have hv' : ρ v = 0 := RingHom.mem_ker.mp aux_sym_6589
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective v
    have ha : a ∈ IsLocalRing.maximalIdeal A := by
      rw [← IsLocalRing.residue_eq_zero_iff, ← h_step_25354 a]
      exact hu'
    have hb : b ∈ IsLocalRing.maximalIdeal A := by
      rw [← IsLocalRing.residue_eq_zero_iff, ← h_step_25354 b]
      exact hv'
    refine (Submodule.mem_bot _).mpr ?_
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, pow_two]
    exact Ideal.mul_mem_mul ha hb
  obtain ⟨σ, hσ⟩ : ∃ σ : IsLocalRing.ResidueField A →ₐ[k]
      (A ⧸ IsLocalRing.maximalIdeal A ^ 2), ∀ c, ρ (σ c) = c := by
    refine ⟨Algebra.FormallySmooth.liftOfSurjective
      (AlgHom.id k (IsLocalRing.ResidueField A)) ρ h_step_32757 ⟨2, h_step_45807⟩, fun c => ?_⟩
    have h := Algebra.FormallySmooth.comp_liftOfSurjective
      (AlgHom.id k (IsLocalRing.ResidueField A)) ρ h_step_32757 ⟨2, h_step_45807⟩
    have h2 := DFunLike.congr_fun h c
    simpa using h2
  obtain ⟨w, hw⟩ : ∃ w : A → A, ∀ a : A,
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal A ^ 2) (w a)
        = σ (IsLocalRing.residue A a) := by
    refine ⟨fun a => Function.surjInv Ideal.Quotient.mk_surjective
      (σ (IsLocalRing.residue A a)), fun a => ?_⟩
    exact Function.surjInv_eq Ideal.Quotient.mk_surjective _
  refine ⟨w, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero, ← h_step_25354 (w a), hw a,
      hσ (IsLocalRing.residue A a)]
  · intro a b
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_add, hw a, hw b, hw (a + b), map_add,
      map_add, sub_self]
  · intro c a
    have hres : IsLocalRing.residue A (c • a) = c • IsLocalRing.residue A a := by
      rw [Algebra.smul_def, map_mul, Algebra.smul_def,
        ← IsLocalRing.ResidueField.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply k A (IsLocalRing.ResidueField A)]
    have aux_sym_1068 : Ideal.Quotient.mk (IsLocalRing.maximalIdeal A ^ 2) (c • w a)
        = c • Ideal.Quotient.mk (IsLocalRing.maximalIdeal A ^ 2) (w a) := by
      rw [Algebra.smul_def, map_mul, Algebra.smul_def, ← Ideal.Quotient.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply k A (A ⧸ IsLocalRing.maximalIdeal A ^ 2)]
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hw (c • a), aux_sym_1068, hres, map_smul, hw a,
      sub_self]
  · intro a b
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hw a, hw b, hw (a * b), map_mul,
      map_mul, sub_self]
  · intro a ha
    have hres : IsLocalRing.residue A a = 0 := by
      rw [IsLocalRing.residue_eq_zero_iff]
      exact ha
    rw [← Ideal.Quotient.eq_zero_iff_mem, hw a, hres, map_zero]

private theorem local_ring_mem_of_kaehler_lem (k : Type*) [CommRing k] (A : Type*)
    [CommRing A] [Algebra k A] [IsLocalRing A] [Algebra k (IsLocalRing.ResidueField A)]
    [IsScalarTower k A (IsLocalRing.ResidueField A)]
    [Algebra.FormallySmooth k (IsLocalRing.ResidueField A)]
    (x : A) (hx : x ∈ IsLocalRing.maximalIdeal A)
    (h0 : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A x = 0) :
    x ∈ IsLocalRing.maximalIdeal A ^ 2 := by
  classical
  obtain ⟨w, h1, h2, h3, h4, h5⟩ := local_ring_mem_lem_2 k A
  have aux_sym_8282 : ∀ (a b : A) (ha : a ∈ IsLocalRing.maximalIdeal A)
      (hb : b ∈ IsLocalRing.maximalIdeal A),
      a - b ∈ IsLocalRing.maximalIdeal A ^ 2 →
      Ideal.toCotangent (IsLocalRing.maximalIdeal A) ⟨a, ha⟩
        = Ideal.toCotangent (IsLocalRing.maximalIdeal A) ⟨b, hb⟩ := by
    intro a b ha hb hab
    exact (Ideal.toCotangent_eq _).mpr hab
  have aux_sym_1264 : ∀ a b : A,
      Ideal.toCotangent (IsLocalRing.maximalIdeal A) ⟨a + b - w (a + b), h1 (a + b)⟩
        = Ideal.toCotangent (IsLocalRing.maximalIdeal A) ⟨a - w a, h1 a⟩
          + Ideal.toCotangent (IsLocalRing.maximalIdeal A) ⟨b - w b, h1 b⟩ := by
    intro a b
    rw [← map_add]
    refine aux_sym_8282 _ _ _ _ ?_
    show a + b - w (a + b) - ((a - w a) + (b - w b)) ∈ IsLocalRing.maximalIdeal A ^ 2
    have heq : a + b - w (a + b) - ((a - w a) + (b - w b)) = w a + w b - w (a + b) := by ring
    rw [heq]
    exact h2 a b
  have aux_sym_2955 : ∀ (c : k) (a : A),
      Ideal.toCotangent (IsLocalRing.maximalIdeal A) ⟨c • a - w (c • a), h1 (c • a)⟩
        = (RingHom.id k) c •
          Ideal.toCotangent (IsLocalRing.maximalIdeal A) ⟨a - w a, h1 a⟩ := by
    intro c a
    show Ideal.toCotangent (IsLocalRing.maximalIdeal A) ⟨c • a - w (c • a), h1 (c • a)⟩
      = c • Ideal.toCotangent (IsLocalRing.maximalIdeal A) ⟨a - w a, h1 a⟩
    rw [← algebraMap_smul A c
      (Ideal.toCotangent (IsLocalRing.maximalIdeal A) ⟨a - w a, h1 a⟩), ← map_smul]
    refine aux_sym_8282 _ _ _ _ ?_
    show c • a - w (c • a) - (algebraMap k A c) • (a - w a)
      ∈ IsLocalRing.maximalIdeal A ^ 2
    have heq : c • a - w (c • a) - (algebraMap k A c) • (a - w a)
        = c • w a - w (c • a) := by
      rw [Algebra.smul_def c a, Algebra.smul_def c (w a), smul_eq_mul]
      ring
    rw [heq]
    exact h3 c a
  have h_step_3754 : ∀ a b : A,
      Ideal.toCotangent (IsLocalRing.maximalIdeal A) ⟨a * b - w (a * b), h1 (a * b)⟩
        = a • Ideal.toCotangent (IsLocalRing.maximalIdeal A) ⟨b - w b, h1 b⟩
          + b • Ideal.toCotangent (IsLocalRing.maximalIdeal A) ⟨a - w a, h1 a⟩ := by
    intro a b
    rw [← map_smul, ← map_smul, ← map_add]
    refine aux_sym_8282 _ _ _ _ ?_
    show a * b - w (a * b) - (a • (b - w b) + b • (a - w a))
      ∈ IsLocalRing.maximalIdeal A ^ 2
    have heq : a * b - w (a * b) - (a • (b - w b) + b • (a - w a))
        = -((a - w a) * (b - w b)) + (w a * w b - w (a * b)) := by
      simp only [smul_eq_mul]
      ring
    rw [heq]
    refine Submodule.add_mem _ (neg_mem ?_) (h4 a b)
    rw [pow_two]
    exact Ideal.mul_mem_mul (h1 a) (h1 b)
  obtain ⟨h_step_23671, h_step_51080⟩ : ∃ D : Derivation k A (IsLocalRing.maximalIdeal A).Cotangent,
      ∀ a : A, D a = Ideal.toCotangent (IsLocalRing.maximalIdeal A) ⟨a - w a, h1 a⟩ :=
    ⟨Derivation.mk'
      { toFun := fun a => Ideal.toCotangent (IsLocalRing.maximalIdeal A) ⟨a - w a, h1 a⟩
        map_add' := aux_sym_1264
        map_smul' := aux_sym_2955 } h_step_3754, fun a => rfl⟩
  have h_step_14152 : h_step_23671 x = Ideal.toCotangent (IsLocalRing.maximalIdeal A) ⟨x, hx⟩ := by
    rw [h_step_51080 x]
    refine aux_sym_8282 _ _ _ _ ?_
    show x - w x - x ∈ IsLocalRing.maximalIdeal A ^ 2
    have heq : x - w x - x = -(w x) := by ring
    rw [heq]
    exact neg_mem (h5 x hx)
  let h_step_43291 : Module (IsLocalRing.ResidueField A)
      (IsLocalRing.maximalIdeal A).Cotangent :=
    inferInstanceAs (Module (A ⧸ IsLocalRing.maximalIdeal A) _)
  let h_step_50270 : IsScalarTower A (IsLocalRing.ResidueField A)
      (IsLocalRing.maximalIdeal A).Cotangent :=
    inferInstanceAs (IsScalarTower A (A ⧸ IsLocalRing.maximalIdeal A) _)
  have aux_sym_8385 := congrArg (fun z => (h_step_23671.liftKaehlerDifferential.liftBaseChange
    (IsLocalRing.ResidueField A)) z) h0
  have h_step_46856 : h_step_23671 x = 0 := by
    simpa [LinearMap.liftBaseChange_tmul, Derivation.liftKaehlerDifferential_comp_D] using aux_sym_8385
  have hz : Ideal.toCotangent (IsLocalRing.maximalIdeal A) ⟨x, hx⟩ = 0 := by
    rw [← h_step_14152]
    exact h_step_46856
  exact (Ideal.toCotangent_eq_zero _ ⟨x, hx⟩).mp hz

private theorem sum_eq_of_submodule_lem {K M : Type*} [CommRing K] [AddCommGroup M]
    [Module K M] {n : ℕ} (v : Fin n → M) {x : M}
    (hx : x ∈ Submodule.span K (Set.range v)) :
    ∃ c : Fin n → K, ∑ i, c i • v i = x := by
  classical
  let P : Submodule K M :=
    { carrier := {y : M | ∃ c : Fin n → K, ∑ i, c i • v i = y}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        intro a b ha hb
        obtain ⟨aux_sym_741, hca⟩ := ha
        obtain ⟨aux_sym_3044, hcb⟩ := hb
        refine ⟨aux_sym_741 + aux_sym_3044, ?_⟩
        rw [← hca, ← hcb, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Pi.add_apply, add_smul]
      smul_mem' := by
        intro r a ha
        obtain ⟨aux_sym_741, hca⟩ := ha
        refine ⟨r • aux_sym_741, ?_⟩
        rw [← hca, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Pi.smul_apply, smul_assoc] }
  have hsub : Set.range v ⊆ (P : Set M) := by
    rintro _ ⟨i, rfl⟩
    show ∃ c : Fin n → K, ∑ j, c j • v j = v i
    refine ⟨Pi.single i 1, ?_⟩
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp
    · intro j _ hj
      simp [hj]
  exact (Submodule.span_le.mpr hsub) hx

private theorem kaehler_lin_indep_eq_lem_2 (k : Type*) [CommRing k] (A : Type*) [CommRing A]
    [Algebra k A] [IsLocalRing A] [IsNoetherianRing A]
    [Algebra k (IsLocalRing.ResidueField A)]
    [IsScalarTower k A (IsLocalRing.ResidueField A)]
    [Algebra.FormallySmooth k (IsLocalRing.ResidueField A)] :
    ∃ (h : ℕ) (y : Fin h → A),
      Ideal.span (Set.range y) = IsLocalRing.maximalIdeal A ∧
      LinearIndependent (IsLocalRing.ResidueField A)
        (fun i : Fin h => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
          KaehlerDifferential.D k A (y i)) := by
  classical
  obtain ⟨sF, h_step_27719⟩ : (IsLocalRing.maximalIdeal A).FG := IsNoetherian.noetherian _
  have hsF : Ideal.span (↑sF : Set A) = IsLocalRing.maximalIdeal A := h_step_27719
  obtain ⟨b, h_step_45919, h_step_47815, h_step_18622⟩ :=
    exists_linearIndependent (K := IsLocalRing.ResidueField A)
      (t := ((fun a : A => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
        KaehlerDifferential.D k A a) '' (↑sF : Set A)))
  have h_step_11911 : b.Finite := Set.Finite.subset (Set.Finite.image _ sF.finite_toSet) h_step_45919
  let h_step_53516 : Fintype b := h_step_11911.fintype
  choose pre h_step_13963 h_step_40945 using fun x : b => h_step_45919 x.2
  obtain ⟨y, hy⟩ : ∃ y : Fin (Fintype.card b) → A,
      ∀ i, y i = pre ((Fintype.equivFin b).symm i) := ⟨_, fun _ => rfl⟩
  have h_step_55675 : (fun i : Fin (Fintype.card b) => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
      KaehlerDifferential.D k A (y i))
      = fun i : Fin (Fintype.card b) =>
        ((((Fintype.equivFin b).symm i : b) : IsLocalRing.ResidueField A ⊗[A]
          KaehlerDifferential k A)) := by
    funext i
    rw [hy i]
    exact h_step_40945 _
  have hind : LinearIndependent (IsLocalRing.ResidueField A)
      (fun i : Fin (Fintype.card b) => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
        KaehlerDifferential.D k A (y i)) := by
    rw [h_step_55675]
    exact h_step_18622.comp _ (Fintype.equivFin b).symm.injective
  have hrange : Set.range (fun i : Fin (Fintype.card b) =>
      (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A (y i)) = b := by
    rw [h_step_55675]
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      exact ((Fintype.equivFin b).symm i).2
    · intro aux_sym_6589
      exact ⟨(Fintype.equivFin b) ⟨v, aux_sym_6589⟩, by simp⟩
  have h_step_24888 : ∀ i, y i ∈ IsLocalRing.maximalIdeal A := by
    intro i
    rw [← hsF, hy i]
    exact Submodule.subset_span (h_step_13963 _)
  refine ⟨Fintype.card b, y, ?_, hind⟩
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact h_step_24888 i
  · have h_step_2030 : ∀ a ∈ (↑sF : Set A),
        a ∈ Ideal.span (Set.range y) ⊔ IsLocalRing.maximalIdeal A ^ 2 := by
      intro a ha
      have hav : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A a
          ∈ Submodule.span (IsLocalRing.ResidueField A)
            (Set.range (fun i : Fin (Fintype.card b) =>
              (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
                KaehlerDifferential.D k A (y i))) := by
        rw [hrange, h_step_47815]
        exact Submodule.subset_span ⟨a, ha, rfl⟩
      obtain ⟨c, hc0⟩ := sum_eq_of_submodule_lem
        (fun i : Fin (Fintype.card b) => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
          KaehlerDifferential.D k A (y i)) hav
      have hc : (∑ i, c i • ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
          KaehlerDifferential.D k A (y i)))
          = (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A a := hc0
      obtain ⟨c', hc'⟩ : ∃ c' : Fin (Fintype.card b) → A,
          ∀ i, IsLocalRing.residue A (c' i) = c i := by
        have hsurj : Function.Surjective (IsLocalRing.residue A) :=
          Ideal.Quotient.mk_surjective
        choose c' hc' using fun i => hsurj (c i)
        exact ⟨c', hc'⟩
      have hsum : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
          KaehlerDifferential.D k A (∑ i, c' i * y i)
          = ∑ i, c i • ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
            KaehlerDifferential.D k A (y i)) := by
        rw [map_sum, TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_comm (c' i) (y i),
          KaehlerDifferential.kaehler_local_ring_lem k A (y i) (c' i) (h_step_24888 i),
          hc' i]
      have hx0 : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
          KaehlerDifferential.D k A (a - ∑ i, c' i * y i) = 0 := by
        rw [map_sub, TensorProduct.tmul_sub, hsum, hc, sub_self]
      have hxm : a - ∑ i, c' i * y i ∈ IsLocalRing.maximalIdeal A := by
        refine Submodule.sub_mem _ ?_
          (Submodule.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (h_step_24888 i))
        rw [← hsF]
        exact Submodule.subset_span ha
      have h_step_33044 := local_ring_mem_of_kaehler_lem k A _ hxm hx0
      have h_step_22407 : a = (a - ∑ i, c' i * y i) + ∑ i, c' i * y i := by ring
      rw [h_step_22407]
      refine Submodule.add_mem _ (Submodule.mem_sup_right h_step_33044) (Submodule.mem_sup_left ?_)
      exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    have aux_sym_2955 : (IsLocalRing.maximalIdeal A • IsLocalRing.maximalIdeal A : Ideal A)
        = IsLocalRing.maximalIdeal A ^ 2 := by
      rw [Ideal.smul_eq_mul, pow_two]
    have aux_sym_5024 : Ideal.span (↑sF : Set A) ≤ Ideal.span (Set.range y)
        ⊔ IsLocalRing.maximalIdeal A • IsLocalRing.maximalIdeal A := by
      rw [Ideal.span_le]
      intro a ha
      rw [SetLike.mem_coe, aux_sym_2955]
      exact h_step_2030 a ha
    rw [hsF] at aux_sym_5024
    have h_step_42751 : (⊥ : Ideal A) ≠ ⊤ := by
      intro hcon
      have h_step_35617 : (1 : A) ∈ (⊥ : Ideal A) := by
        rw [hcon]; exact Submodule.mem_top
      simp at h_step_35617
    exact Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
      (IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal A) h_step_42751).ge aux_sym_5024

private theorem det_local_ring_ne_zero_lem {A : Type*} [CommRing A] [IsLocalRing A]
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
    rw [h_step_26091, Module.Basis.toMatrix_apply]
    simp only [Module.Basis.repr_sum_self]
  have aux_sym_6395 : aux_sym_6869.det (⇑B') = IsLocalRing.residue A (aux_sym_5053.det G) := by
    rw [Module.Basis.det_apply, Module.Basis.det_apply, RingHom.map_det]
    congr 1
    ext i j
    simp only [Module.Basis.toMatrix_apply]
    exact h_step_47478 i j
  rw [← aux_sym_6395]
  exact (aux_sym_6869.isUnit_det B').ne_zero

theorem kaehler_det_eq_of_mvpoly_lem (k : Type*) [CommRing k] (ι : Type*) [Fintype ι] [DecidableEq ι]
    (S : Type*) [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
    [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
    (q : Ideal S) [q.IsPrime] (A : Type*) [CommRing A] [Algebra S A] [Algebra k A]
    [IsScalarTower k S A] [IsLocalization q.primeCompl A] [IsLocalRing A] [IsNoetherianRing A]
    [Algebra k (IsLocalRing.ResidueField A)] [IsScalarTower k A (IsLocalRing.ResidueField A)]
    [Algebra.FormallySmooth k (IsLocalRing.ResidueField A)] :
    ∃ (g : S) (w : ι → S) (J : Finset ι),
      g ∉ q ∧
      (∀ j ∈ J, w j ∈ q) ∧
      Ideal.map (algebraMap S A) (Ideal.span (w '' (↑J : Set ι))) =
        IsLocalRing.maximalIdeal A ∧
      (∀ j ∉ J, ∃ i : ι, w j = aux_sym_271 k ι S i) ∧
      g = (kaehlerDef k ι S).det (fun i : ι => KaehlerDifferential.D k S (w i)) ∧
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
  obtain ⟨h, y, h_step_749, h_step_21468⟩ := kaehler_lin_indep_eq_lem_2 k A
  obtain ⟨s, hsq, hsspan, h_step_30776⟩ := kaehler_lin_indep_mem_of_localization_lem k S q A h y h_step_749 h_step_21468
  obtain ⟨aux_sym_6869, h_step_2843⟩ : ∃ aux_sym_6869 : Module.Basis ι (IsLocalRing.ResidueField A)
      (IsLocalRing.ResidueField A ⊗[A] KaehlerDifferential k A),
      ∀ i, aux_sym_6869 i = (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (kaehlerDef k ι A i) :=
    ⟨Algebra.TensorProduct.basis (IsLocalRing.ResidueField A) (kaehlerDef k ι A),
      fun i => by simp⟩
  obtain ⟨h_step_23924, B, h_step_12468, h_step_46061⟩ := finset_eq_of_lin_indep_lem aux_sym_6869 h
    (fun i : Fin h => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
      KaehlerDifferential.D k A (algebraMap S A (s i))) h_step_30776
  have h_step_32069 : Module.finrank (IsLocalRing.ResidueField A)
      (IsLocalRing.ResidueField A ⊗[A] KaehlerDifferential k A)
      = Fintype.card (Fin h ⊕ {j : ι // j ∈ h_step_23924}) := Module.finrank_eq_card_basis B
  have h_step_7409 : Module.finrank (IsLocalRing.ResidueField A)
      (IsLocalRing.ResidueField A ⊗[A] KaehlerDifferential k A) = Fintype.card ι :=
    Module.finrank_eq_card_basis aux_sym_6869
  have h_step_37089 : Fintype.card {j : ι // j ∈ h_step_23924} + Fintype.card {j : ι // ¬ (j ∈ h_step_23924)}
      = Fintype.card ι := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl (fun j : ι => j ∈ h_step_23924))
  rw [Fintype.card_sum, Fintype.card_fin] at h_step_32069
  have h_step_11852 : Fintype.card {j : ι // ¬ (j ∈ h_step_23924)} = h := by omega
  have e : {j : ι // ¬ (j ∈ h_step_23924)} ≃ Fin h := Fintype.equivFinOfCardEq h_step_11852
  obtain ⟨τ, h_step_36194, h_step_39992⟩ : ∃ τ : Fin h ⊕ {j : ι // j ∈ h_step_23924} ≃ ι,
      (∀ l : Fin h, τ (Sum.inl l) = ((e.symm l : ι))) ∧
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
  have h_step_27561 : ∀ x : Fin h ⊕ {j : ι // j ∈ h_step_23924},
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
  have h_step_13528 := det_local_ring_ne_zero_lem (kaehlerDef k ι A)
    (fun i : ι => KaehlerDifferential.D k A (algebraMap S A (w i))) (B.reindex τ) h_step_13824
  have h_step_8530 : algebraMap S A ((kaehlerDef k ι S).det
      (fun i : ι => KaehlerDifferential.D k S (w i)))
      = (kaehlerDef k ι A).det
        (fun i : ι => KaehlerDifferential.D k A (algebraMap S A (w i))) :=
    kaehler_det_lem k ι S A w
  have h_step_583 : Ideal.map (algebraMap S A) q = IsLocalRing.maximalIdeal A :=
    IsLocalization.AtPrime.map_eq_maximalIdeal q A
  refine ⟨(kaehlerDef k ι S).det (fun i : ι => KaehlerDifferential.D k S (w i)), w, h_step_23924ᶜ,
    ?_, ?_, ?_, ?_, rfl, ?_⟩
  · intro hgq
    apply h_step_13528
    rw [← h_step_8530, IsLocalRing.residue_eq_zero_iff, ← h_step_583]
    exact Ideal.mem_map_of_mem _ hgq
  · intro j hj
    have hj' : ¬ (j ∈ h_step_23924) := Finset.mem_compl.mp hj
    have h_step_10780 : w j = s (e ⟨j, hj'⟩) := hwn ⟨j, hj'⟩
    rw [h_step_10780]
    exact hsq _
  · rw [Ideal.map_span, ← hsspan]
    congr 1
    ext x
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
  · intro j hj
    have hj' : j ∈ h_step_23924 := by
      by_contra hc
      exact hj (Finset.mem_compl.mpr hc)
    exact ⟨j, h_step_54908 j hj'⟩
  · exact IsLocalization.map_units
      (Localization.Away ((kaehlerDef k ι S).det fun i : ι => KaehlerDifferential.D k S (w i)))
      ⟨_, Submonoid.mem_powers _⟩

end Adapted

end AuxNs1605
end AuxNs6572
