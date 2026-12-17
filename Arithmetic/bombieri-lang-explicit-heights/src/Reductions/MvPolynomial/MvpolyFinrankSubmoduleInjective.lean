import Mathlib
import Reductions.Derivation.DerivationMvpolyFinrank
import Reductions.MvPolynomial.MvpolyIdealLocalRing
import Reductions.Submodule.FinrankSubmoduleLinIndepLe
import Reductions.Scheme.SchemeSheafIdeal8

universe u

namespace AuxNs6572

private theorem alg_hom_injective_lem_4 (k : Type u) [Field k] (m : ℕ) (S : Type u)
    [CommRing S] [Algebra (mvpolyDef_194 k m) S] [Algebra.Etale (mvpolyDef_194 k m) S]
    [Nontrivial S] : Function.Injective (algebraMap (mvpolyDef_194 k m) S) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro a ha
  by_contra h
  have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := S)
    (mem_nonZeroDivisors_of_ne_zero h)
  have h1 : (1 : S) = 0 := by
    apply hreg
    show a • (1 : S) = a • (0 : S)
    rw [smul_zero, Algebra.smul_def, ha, zero_mul]
  exact one_ne_zero h1

private theorem ideal_of_localization_alg_hom_lem {S : Type u} [CommRing S] (a : S)
    (h : ∀ (Q : Ideal S) [Q.IsPrime],
      (Ideal.map (algebraMap S (Localization.AtPrime Q)) (Ideal.span ({a} : Set S))).IsRadical) :
    (Ideal.span ({a} : Set S)).IsRadical := by
  intro x hx
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hx
  by_contra hxI
  obtain ⟨K, h_step_16734⟩ : ∃ K : Ideal S, ∀ b : S, b ∈ K ↔ b * x ∈ Ideal.span ({a} : Set S) :=
    ⟨{ carrier := {s : S | s * x ∈ Ideal.span ({a} : Set S)}
       zero_mem' := by
         show (0 : S) * x ∈ Ideal.span ({a} : Set S)
         rw [zero_mul]
         exact Ideal.zero_mem _
       add_mem' := by
         intro b c hb hc
         show (b + c) * x ∈ Ideal.span ({a} : Set S)
         rw [add_mul]
         exact Ideal.add_mem _ hb hc
       smul_mem' := by
         intro c b hb
         show (c • b) * x ∈ Ideal.span ({a} : Set S)
         rw [smul_eq_mul, mul_assoc]
         exact Ideal.mul_mem_left _ c hb },
     fun b => Iff.rfl⟩
  have h_step_3813 : K ≠ ⊤ := by
    intro htop
    have h1 : (1 : S) ∈ K := by rw [htop]; exact Submodule.mem_top
    have h2 := (h_step_16734 1).mp h1
    rw [one_mul] at h2
    exact hxI h2
  obtain ⟨Q, h_step_39640, h_step_31141⟩ := Ideal.exists_le_maximal K h_step_3813
  have hQp : Q.IsPrime := h_step_39640.isPrime
  have h_step_3470 := h Q
  have aux_sym_5406 : (algebraMap S (Localization.AtPrime Q) x) ^ n ∈
      Ideal.map (algebraMap S (Localization.AtPrime Q)) (Ideal.span ({a} : Set S)) := by
    rw [← map_pow]
    exact Ideal.mem_map_of_mem _ hn
  have h_step_52958 : algebraMap S (Localization.AtPrime Q) x ∈
      Ideal.map (algebraMap S (Localization.AtPrime Q)) (Ideal.span ({a} : Set S)) :=
    h_step_3470 (Ideal.mem_radical_iff.mpr ⟨n, aux_sym_5406⟩)
  rw [Ideal.map_span, Set.image_singleton] at h_step_52958
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h_step_52958
  obtain ⟨⟨y, s⟩, aux_sym_3988⟩ := IsLocalization.surj (M := Q.primeCompl) c
  have key : algebraMap S (Localization.AtPrime Q) (x * (s : S)) =
      algebraMap S (Localization.AtPrime Q) (a * y) := by
    have h1 : algebraMap S (Localization.AtPrime Q) (x * (s : S))
        = (c * algebraMap S (Localization.AtPrime Q) (s : S)) *
            algebraMap S (Localization.AtPrime Q) a := by
      rw [map_mul, ← hc]; ring
    rw [h1, aux_sym_3988, map_mul]; ring
  obtain ⟨aux_sym_4684, hd⟩ := (IsLocalization.eq_iff_exists Q.primeCompl (Localization.AtPrime Q)).mp key
  have h_step_55783 : ((aux_sym_4684 : S) * (s : S)) * x ∈ Ideal.span ({a} : Set S) := by
    have heq : ((aux_sym_4684 : S) * (s : S)) * x = (aux_sym_4684 : S) * (x * (s : S)) := by ring
    rw [heq, hd]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right y _ (Ideal.mem_span_singleton_self a))
  have hmem : ((aux_sym_4684 : S) * (s : S)) ∈ K := (h_step_16734 _).mpr h_step_55783
  have h_step_56023 : ((aux_sym_4684 : S) * (s : S)) ∈ Q := h_step_31141 hmem
  rcases hQp.mem_or_mem h_step_56023 with h_step_49023 | h_step_49023
  · exact aux_sym_4684.2 h_step_49023
  · exact s.2 h_step_49023

theorem aux_injective_lem_265 (k : Type u) [Field k] (m : ℕ) (S : Type u) [CommRing S]
    [Algebra (mvpolyDef_194 k m) S] [Algebra.Etale (mvpolyDef_194 k m) S]
    [Nontrivial S] : Function.Injective (mvpolyAlgHomDef_22 k m S) := by
  have hinj := alg_hom_injective_lem_4 k m S
  intro i j hij
  have h : (MvPolynomial.X (ULift.up i) : mvpolyDef_194 k m)
      = MvPolynomial.X (ULift.up j) := by
    apply hinj
    rw [← mvpoly_alg_hom_lem_15, ← mvpoly_alg_hom_lem_15]
    exact hij
  exact congrArg ULift.down (MvPolynomial.X_injective h)

theorem lin_indep_local_ring_mem_of_ideal_lem (k : Type u) [Field k] (m : ℕ) (S : Type u)
    [CommRing S] [Algebra (mvpolyDef_194 k m) S] [Algebra.Etale (mvpolyDef_194 k m) S]
    (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A] [Algebra S A]
    [IsLocalization q.primeCompl A] [IsLocalRing A] (J : Finset (Fin m))
    (aux_sym_5952 : ∀ j ∈ J, mvpolyAlgHomDef_22 k m S j ∈ q)
    (h_step_46070 : ∀ j ∈ J, algebraMap S A (mvpolyAlgHomDef_22 k m S j) ∈ IsLocalRing.maximalIdeal A) :
    LinearIndependent (IsLocalRing.ResidueField A)
      (fun j : { x : Fin m // x ∈ J } =>
          (IsLocalRing.maximalIdeal A).toCotangent
            ⟨algebraMap S A (mvpolyAlgHomDef_22 k m S (j : Fin m)), h_step_46070 (j : Fin m) j.2⟩ :
        { x : Fin m // x ∈ J } → IsLocalRing.CotangentSpace A) := by
  classical
  have hreg : IsRegularLocalRing A := of_ideal_localization_lem_4 k m S q A
  have hnt : Nontrivial S := by
    rcases subsingleton_or_nontrivial S with hs | hs
    · exfalso
      have := hs
      have h_step_42554 : (1 : S) = (0 : S) := Subsingleton.elim _ _
      have hA : (1 : A) = 0 := by
        calc (1 : A) = algebraMap S A 1 := (map_one _).symm
          _ = algebraMap S A 0 := by rw [h_step_42554]
          _ = 0 := map_zero _
      exact one_ne_zero hA
    · exact hs
  obtain ⟨d, w, hwq, h_step_54908, h_step_26873, hdim⟩ :=
    ideal_local_ring_eq_of_localization_lem_2 k m S q A J aux_sym_5952
  have h_step_31256 : ∀ i, algebraMap S A (w i) ∈ IsLocalRing.maximalIdeal A := by
    intro i
    rw [← h_step_26873]
    exact Ideal.subset_span ⟨i, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin d → IsLocalRing.CotangentSpace A,
      ∀ i, y i = (IsLocalRing.maximalIdeal A).toCotangent ⟨algebraMap S A (w i), h_step_31256 i⟩ :=
    ⟨_, fun i => rfl⟩
  have key : ∀ (b : A), b ∈ Ideal.span (Set.range fun i => algebraMap S A (w i)) →
      ∀ (hb : b ∈ IsLocalRing.maximalIdeal A),
        (IsLocalRing.maximalIdeal A).toCotangent ⟨b, hb⟩ ∈
          Submodule.span (IsLocalRing.ResidueField A) (Set.range y) := by
    intro b aux_sym_989
    have hb' : b ∈ Submodule.span A (Set.range fun i => algebraMap S A (w i)) := aux_sym_989
    clear aux_sym_989
    induction hb' using Submodule.span_induction with
    | mem z hz =>
        obtain ⟨i, rfl⟩ := hz
        intro hz'
        exact Submodule.subset_span ⟨i, by rw [hy i]⟩
    | zero =>
        intro hz'
        have h0 : (⟨(0 : A), hz'⟩ : IsLocalRing.maximalIdeal A) = 0 := rfl
        rw [h0, map_zero]
        exact Submodule.zero_mem _
    | add z z' hz hz' ihz h_step_43704 =>
        intro h_step_51704
        have h_step_9658 : z ∈ IsLocalRing.maximalIdeal A := by rw [← h_step_26873]; exact hz
        have h_step_3178 : z' ∈ IsLocalRing.maximalIdeal A := by rw [← h_step_26873]; exact hz'
        have hsum : (⟨z + z', h_step_51704⟩ : IsLocalRing.maximalIdeal A) = ⟨z, h_step_9658⟩ + ⟨z', h_step_3178⟩ := rfl
        rw [hsum, map_add]
        exact Submodule.add_mem _ (ihz h_step_9658) (h_step_43704 h_step_3178)
    | smul c z hz ih =>
        intro h_step_51704
        have h_step_9658 : z ∈ IsLocalRing.maximalIdeal A := by rw [← h_step_26873]; exact hz
        have aux_sym_4595 : (⟨c • z, h_step_51704⟩ : IsLocalRing.maximalIdeal A) = c • ⟨z, h_step_9658⟩ := rfl
        rw [aux_sym_4595, map_smul, ← IsScalarTower.algebraMap_smul (IsLocalRing.ResidueField A) c]
        exact Submodule.smul_mem _ _ (ih h_step_9658)
  have h_step_11847 : ⊤ ≤ Submodule.span (IsLocalRing.ResidueField A) (Set.range y) := by
    intro v _
    obtain ⟨⟨b, hb⟩, rfl⟩ := Ideal.toCotangent_surjective (IsLocalRing.maximalIdeal A) v
    exact key b (by rw [h_step_26873]; exact hb) hb
  have hcard0 : ((d : ℕ) : WithBot ℕ∞) =
      ((Module.finrank (IsLocalRing.ResidueField A) (IsLocalRing.CotangentSpace A) : ℕ) :
        WithBot ℕ∞) :=
    hdim.trans ((IsRegularLocalRing.iff_finrank_cotangentSpace A).mp ‹_›).symm
  have hcard : Fintype.card (Fin d) =
      Module.finrank (IsLocalRing.ResidueField A) (IsLocalRing.CotangentSpace A) := by
    rw [Fintype.card_fin]
    exact_mod_cast hcard0
  have h_step_33800 : LinearIndependent (IsLocalRing.ResidueField A) y :=
    linearIndependent_of_top_le_span_of_card_eq_finrank h_step_11847 hcard
  have h_step_43947 : ∀ j : { x : Fin m // x ∈ J },
      ∃ i : Fin d, w i = mvpolyAlgHomDef_22 k m S (j : Fin m) := fun j => h_step_54908 (j : Fin m) j.2
  choose f hf using h_step_43947
  have hfinj : Function.Injective f := by
    intro j₁ j₂ h_step_34372
    have h1 : mvpolyAlgHomDef_22 k m S (j₁ : Fin m) = mvpolyAlgHomDef_22 k m S (j₂ : Fin m) := by
      rw [← hf j₁, ← hf j₂, h_step_34372]
    exact Subtype.ext (aux_injective_lem_265 k m S h1)
  have hcomp := h_step_33800.comp f hfinj
  have heq : y ∘ f = fun j : { x : Fin m // x ∈ J } =>
      (IsLocalRing.maximalIdeal A).toCotangent
        ⟨algebraMap S A (mvpolyAlgHomDef_22 k m S (j : Fin m)), h_step_46070 (j : Fin m) j.2⟩ := by
    funext j
    have h1 : (⟨algebraMap S A (w (f j)), h_step_31256 (f j)⟩ : IsLocalRing.maximalIdeal A)
        = ⟨algebraMap S A (mvpolyAlgHomDef_22 k m S (j : Fin m)), h_step_46070 (j : Fin m) j.2⟩ :=
      Subtype.ext (congrArg (algebraMap S A) (hf j))
    show y (f j) = _
    rw [hy (f j)]
    exact congrArg _ h1
  rw [← heq]
  exact hcomp

theorem ideal_alg_hom_mem_of_local_ring_lem_2 (k : Type u) [Field k] (m : ℕ)
    (S : Type u) [CommRing S] [Algebra (mvpolyDef_194 k m) S]
    [Algebra.Etale (mvpolyDef_194 k m) S] (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A]
    [Algebra S A] [IsLocalization q.primeCompl A] [IsLocalRing A] (J : Finset (Fin m))
    (aux_sym_5952 : ∀ j ∈ J, mvpolyAlgHomDef_22 k m S j ∈ q) :
    (Ideal.span ({∏ j ∈ J, algebraMap S A (mvpolyAlgHomDef_22 k m S j)} : Set A)).IsRadical := by
  classical
  have hreg : IsRegularLocalRing A := of_ideal_localization_lem_4 k m S q A
  have h_step_46070 : ∀ j ∈ J, algebraMap S A (mvpolyAlgHomDef_22 k m S j) ∈ IsLocalRing.maximalIdeal A := by
    intro j hj
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff A q
      (mvpolyAlgHomDef_22 k m S j)).mpr (aux_sym_5952 j hj)
  have hli := lin_indep_local_ring_mem_of_ideal_lem k m S q A J aux_sym_5952 h_step_46070
  have h_step_7688 := _root_.IsRegularLocalRing.ideal_prod_of_lin_indep_lem_2
    (fun j : { x : Fin m // x ∈ J } => algebraMap S A (mvpolyAlgHomDef_22 k m S (j : Fin m)))
    (fun j => h_step_46070 (j : Fin m) j.2) hli
  rw [← Finset.prod_coe_sort J (fun j => algebraMap S A (mvpolyAlgHomDef_22 k m S j))]
  exact h_step_7688

theorem ideal_alg_hom_mem_of_local_ring_lem_3 (k : Type u) [Field k] (m : ℕ)
    (S : Type u) [CommRing S] [Algebra (mvpolyDef_194 k m) S]
    [Algebra.Etale (mvpolyDef_194 k m) S] (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A]
    [Algebra S A] [IsLocalization q.primeCompl A] [IsLocalRing A] (T : Finset (Fin m)) :
    (Ideal.map (algebraMap S A)
      (Ideal.span ({∏ j ∈ T, mvpolyAlgHomDef_22 k m S j} : Set S))).IsRadical := by
  classical
  obtain ⟨J, h_step_5234⟩ : ∃ J : Finset (Fin m),
      J = T.filter (fun j => mvpolyAlgHomDef_22 k m S j ∈ q) := ⟨_, rfl⟩
  have h_step_1327 : J ⊆ T := by rw [h_step_5234]; exact Finset.filter_subset _ _
  have aux_sym_5952 : ∀ j ∈ J, mvpolyAlgHomDef_22 k m S j ∈ q := by
    intro j hj
    rw [h_step_5234] at hj
    exact (Finset.mem_filter.mp hj).2
  have hunit : IsUnit (∏ j ∈ T \ J, algebraMap S A (mvpolyAlgHomDef_22 k m S j)) := by
    refine Finset.prod_induction _ _ (fun u v hu aux_sym_6589 => hu.mul aux_sym_6589) isUnit_one ?_
    intro j hj
    have h1 := Finset.mem_sdiff.mp hj
    have hj' : mvpolyAlgHomDef_22 k m S j ∉ q := by
      intro hmem
      exact h1.2 (by rw [h_step_5234]; exact Finset.mem_filter.mpr ⟨h1.1, hmem⟩)
    exact IsLocalization.map_units A (⟨mvpolyAlgHomDef_22 k m S j, hj'⟩ : q.primeCompl)
  have hsplit : ∏ j ∈ T, algebraMap S A (mvpolyAlgHomDef_22 k m S j)
      = (∏ j ∈ T \ J, algebraMap S A (mvpolyAlgHomDef_22 k m S j)) *
        ∏ j ∈ J, algebraMap S A (mvpolyAlgHomDef_22 k m S j) := by
    rw [← Finset.prod_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset h_step_1327]
  rw [Ideal.map_span, Set.image_singleton, map_prod, hsplit,
    Ideal.span_singleton_mul_left_unit hunit _]
  exact ideal_alg_hom_mem_of_local_ring_lem_2 k m S q A J aux_sym_5952

theorem ideal_prod_mem_of_finset_lem_3 (k : Type u) [Field k] (m : ℕ) (S : Type u)
    [CommRing S] [Algebra (mvpolyDef_194 k m) S] [Algebra.Etale (mvpolyDef_194 k m) S]
    (T : Finset (Fin m)) :
    (Ideal.span ({∏ j ∈ T, mvpolyAlgHomDef_22 k m S j} : Set S)).IsRadical := by
  refine ideal_of_localization_alg_hom_lem (∏ j ∈ T, mvpolyAlgHomDef_22 k m S j) ?_
  intro Q hQ
  have : Q.IsPrime := hQ
  exact ideal_alg_hom_mem_of_local_ring_lem_3 k m S Q (Localization.AtPrime Q) T

theorem ideal_prod_mem_of_finset_lem (k : Type u) [Field k] (m : ℕ)
    (S : Type u) [CommRing S] [Algebra (mvpolyDef_194 k m) S]
    [Algebra.Etale (mvpolyDef_194 k m) S] (T : Finset (Fin m)) :
    IsReduced (S ⧸ Ideal.span ({∏ j ∈ T, mvpolyAlgHomDef_22 k m S j} : Set S)) :=
  (Ideal.isRadical_iff_quotient_reduced _).mp
    (ideal_prod_mem_of_finset_lem_3 k m S T)

end AuxNs6572
