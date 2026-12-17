import Proofs.General.AuxDefs43
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Ideal.GoingUp

open IsLocalRing Polynomial

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204

section Criterion

variable {A : Type} [CommRing A] [IsLocalRing A] {t : A}

private lemma eq_of_ideal_lem_41
    (ht : maximalIdeal A = Ideal.span {t}) [IsHausdorff (maximalIdeal A) A]
    {x : A} (hx : x ≠ 0) : ∃ (n : ℕ) (u : A), IsUnit u ∧ u * t ^ n = x := by
  have aux_sym_5406 : ∀ k, maximalIdeal A ^ k = Ideal.span {t ^ k} := fun k => by
    rw [ht, Ideal.span_singleton_pow]
  have hex : ∃ k, x ∉ maximalIdeal A ^ k := by
    by_contra h
    apply hx
    refine IsHausdorff.haus ‹_› x fun k => ?_
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
    exact not_not.mp fun hk => h ⟨k, hk⟩
  classical
  have aux_sym_6142 : Nat.find hex ≠ 0 := by
    intro h0
    have := Nat.find_spec hex
    rw [h0, pow_zero, Ideal.one_eq_top] at this
    exact this Submodule.mem_top
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero aux_sym_6142
  have hxn : x ∈ maximalIdeal A ^ n := not_not.mp (Nat.find_min hex (show n < Nat.find hex by omega))
  rw [aux_sym_5406, Ideal.mem_span_singleton'] at hxn
  obtain ⟨u, hu⟩ := hxn
  refine ⟨n, u, ?_, hu⟩
  rw [← notMem_maximalIdeal]
  intro hum
  rw [ht, Ideal.mem_span_singleton'] at hum
  obtain ⟨c, rfl⟩ := hum
  apply Nat.find_spec hex
  rw [hn, aux_sym_5406, Ideal.mem_span_singleton']
  exact ⟨c, by rw [← hu, pow_succ]; ring⟩

private lemma of_ideal_lem_90
    (ht : maximalIdeal A = Ideal.span {t}) (aux_sym_3163 : ∀ k : ℕ, t ^ k ≠ 0)
    [IsHausdorff (maximalIdeal A) A] : IsDomain A := by
  have : NoZeroDivisors A := ⟨fun {a b} hab => by
    by_contra h
    rw [not_or] at h
    obtain ⟨m, u, hu, rfl⟩ := eq_of_ideal_lem_41 ht h.1
    obtain ⟨n, w, hw, rfl⟩ := eq_of_ideal_lem_41 ht h.2
    have : (u * w) * t ^ (m + n) = 0 := by rw [← hab, pow_add]; ring
    exact aux_sym_3163 _ (((hu.mul hw).mul_right_eq_zero).mp this)⟩
  exact NoZeroDivisors.to_isDomain A

private lemma of_ideal_lem_93 [IsDomain A]
    (ht : maximalIdeal A = Ideal.span {t}) (aux_sym_3163 : ∀ k : ℕ, t ^ k ≠ 0)
    [IsHausdorff (maximalIdeal A) A] : IsDiscreteValuationRing A := by
  have htm : t ∈ maximalIdeal A := by rw [ht]; exact Ideal.mem_span_singleton_self t
  have hirr : Irreducible t := by
    rw [irreducible_iff]
    refine ⟨(mem_maximalIdeal t).mp htm, fun a b hab => ?_⟩
    by_contra h
    rw [not_or] at h
    have ha : a ∈ maximalIdeal A := (mem_maximalIdeal a).mpr h.1
    have hb : b ∈ maximalIdeal A := (mem_maximalIdeal b).mpr h.2
    rw [ht, Ideal.mem_span_singleton'] at ha hb
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨b', rfl⟩ := hb
    have hu : IsUnit (1 - t * (a' * b')) := isUnit_one_sub_self_of_mem_nonunits _
      ((mem_maximalIdeal _).mp (Ideal.mul_mem_right _ _ htm))
    have h0 : t * (1 - t * (a' * b')) = 0 := by
      calc t * (1 - t * (a' * b')) = t - a' * t * (b' * t) := by ring
        _ = 0 := by rw [← hab, sub_self]
    exact aux_sym_3163 1 (by rw [pow_one]; exact (hu.mul_left_eq_zero).mp h0)
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization ⟨t, hirr, fun {x} hx => ?_⟩
  obtain ⟨n, u, hu, rfl⟩ := eq_of_ideal_lem_41 ht hx
  exact ⟨n, hu.unit, by rw [IsUnit.unit_spec, mul_comm]⟩

end Criterion

variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

private lemma ring_hom_eq_lem_26 :
    ∃ (O' : Type) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O')
      (_ : IsAdicComplete (maximalIdeal O') O') (ρ : O →+* O'), Function.Injective ρ ∧
        (maximalIdeal O).map ρ = maximalIdeal O' ∧ Function.Surjective ((residue O').comp ρ) := by
  let C := AdicCompletion (maximalIdeal O) O
  let ρ : O →+* C := algebraMap O C
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have h_step_9465 : maximalIdeal O = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  have hinj : Function.Injective ρ := AdicCompletion.of_injective (maximalIdeal O) O
  have aux_sym_5060 : (maximalIdeal O).map ρ = maximalIdeal C := AdicCompletion.maximalIdeal_eq_map.symm
  have ht : maximalIdeal C = Ideal.span {ρ ϖ} :=
    aux_sym_5060.symm.trans ((congrArg (Ideal.map ρ) h_step_9465).trans (by rw [Ideal.map_span, Set.image_singleton]))
  have aux_sym_3163 : ∀ k : ℕ, ρ ϖ ^ k ≠ 0 := fun k h => by
    rw [← map_pow, map_eq_zero_iff ρ hinj] at h
    exact pow_ne_zero k hϖ.ne_zero h
  have : IsHausdorff (maximalIdeal C) C := inferInstance
  have hdom : IsDomain C := of_ideal_lem_90 ht aux_sym_3163
  refine ⟨C, inferInstance, hdom, of_ideal_lem_93 ht aux_sym_3163,
    inferInstance, ρ, hinj, aux_sym_5060, ?_⟩
  rw [← ResidueField.map_comp_residue]
  exact (AdicCompletion.residueField_map_bijective O).2.comp residue_surjective

private lemma ring_hom_le_lem_7 (M : ℕ) :
    ∃ (O' : Type) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O')
      (ρ : O →+* O'), Function.Injective ρ ∧ (maximalIdeal O).map ρ ≤ maximalIdeal O' ^ (M + 1) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have h_step_9465 : maximalIdeal O = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  set f : O[X] := X ^ (M + 1) - C ϖ with hf
  have hmonic : f.Monic := monic_X_pow_sub_C ϖ (Nat.succ_ne_zero M)
  have aux_sym_8921 : 0 < f.degree := by
    rw [hf, degree_X_pow_sub_C (Nat.succ_pos M)]
    exact_mod_cast Nat.succ_pos M
  let A := AdjoinRoot f
  let ρ : O →+* A := AdjoinRoot.of f
  let r : A := AdjoinRoot.root f
  have hinj : Function.Injective ρ := AdjoinRoot.of.injective_of_monic_of_degree_pos hmonic aux_sym_8921
  have hr : r ^ (M + 1) = ρ ϖ := by
    have h := AdjoinRoot.mk_self (f := f)
    rw [hf, map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h
    exact h
  have : Nontrivial A := hinj.nontrivial
  have : Algebra.IsIntegral O A := AdjoinRoot.isIntegral_of_monic hmonic
  have hsplit : ∀ a : A, ∃ (c : O) (b : A), a = ρ c + r * b := fun a => by
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
    obtain ⟨q, hq⟩ := X_dvd_sub_C (p := p)
    refine ⟨p.coeff 0, AdjoinRoot.mk f q, ?_⟩
    show AdjoinRoot.mk f p = AdjoinRoot.of f (p.coeff 0) + AdjoinRoot.root f * AdjoinRoot.mk f q
    rw [← AdjoinRoot.mk_C, ← AdjoinRoot.mk_X, ← map_mul, ← map_add, ← hq, add_sub_cancel]
  have hmax : ∀ I : Ideal A, I.IsMaximal → I = Ideal.span {r} := fun I hI => by
    have hc : (I.comap ρ).IsMaximal :=
      Ideal.isMaximal_comap_of_isIntegral_of_isMaximal ρ (fun x => Algebra.IsIntegral.isIntegral x) I
    have aux_sym_7610 : I.comap ρ = maximalIdeal O := eq_maximalIdeal hc
    have h_step_55320 : ρ ϖ ∈ I := by
      rw [← Ideal.mem_comap, aux_sym_7610, h_step_9465]
      exact Ideal.mem_span_singleton_self ϖ
    have h_step_3302 : r ∈ I := hI.isPrime.mem_of_pow_mem (M + 1) (hr ▸ h_step_55320)
    ext a
    constructor
    · intro ha
      obtain ⟨c, b, rfl⟩ := hsplit a
      have h_step_51065 : ρ c ∈ I := by
        have := I.sub_mem ha (I.mul_mem_left b h_step_3302)
        rwa [mul_comm, add_sub_cancel_right] at this
      rw [← Ideal.mem_comap, aux_sym_7610, h_step_9465, Ideal.mem_span_singleton'] at h_step_51065
      obtain ⟨d, rfl⟩ := h_step_51065
      rw [Ideal.mem_span_singleton']
      exact ⟨ρ d * r ^ M + b, by rw [map_mul, ← hr, pow_succ]; ring⟩
    · intro ha
      rw [Ideal.mem_span_singleton'] at ha
      obtain ⟨b, rfl⟩ := ha
      exact I.mul_mem_left b h_step_3302
  obtain ⟨I₀, hI₀⟩ := Ideal.exists_maximal A
  have : IsLocalRing A :=
    IsLocalRing.of_unique_max_ideal ⟨I₀, hI₀, fun I hI => (hmax I hI).trans (hmax I₀ hI₀).symm⟩
  have ht : maximalIdeal A = Ideal.span {r} := hmax _ (maximalIdeal.isMaximal A)
  have aux_sym_3163 : ∀ k : ℕ, r ^ k ≠ 0 := fun k h => by
    have h' : ρ (ϖ ^ k) = 0 := by
      rw [map_pow, ← hr, ← pow_mul, mul_comm, pow_mul, h, zero_pow (Nat.succ_ne_zero M)]
    rw [map_eq_zero_iff ρ hinj] at h'
    exact pow_ne_zero k hϖ.ne_zero h'
  have : IsNoetherianRing A := inferInstanceAs (IsNoetherianRing (O[X] ⧸ Ideal.span {f}))
  have : IsHausdorff (maximalIdeal A) A := inferInstance
  have hdom : IsDomain A := of_ideal_lem_90 ht aux_sym_3163
  refine ⟨A, inferInstance, hdom, of_ideal_lem_93 ht aux_sym_3163, ρ, hinj, ?_⟩
  rw [h_step_9465, Ideal.map_span, Set.image_singleton, Ideal.span_le, Set.singleton_subset_iff, ← hr]
  exact Ideal.pow_mem_pow (by rw [ht]; exact Ideal.mem_span_singleton_self r) (M + 1)

theorem aux_lem_12458 : ringHomDef_2 := by
  intro O _ _ _
  exact ⟨ring_hom_eq_lem_26 O, ring_hom_le_lem_7 O⟩

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204
