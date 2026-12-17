import Proofs.Galois.GaloisIntermediateFieldNumberField39
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.FieldTheory.Galois.IsGaloisGroup

section

noncomputable section

namespace aux_sym_4781.AuxNs2405.AuxNs247.AuxNs2566
open AuxNs5023 NumberField IsDedekindDomain Ideal

theorem eq_of_multiset_sum_lem {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) (h : (Multiset.map (· - 1) π.cycleType).sum = 0) : π = 1 := by
  rw [← Equiv.Perm.cycleType_eq_zero, Multiset.eq_zero_iff_forall_notMem]
  intro c hc
  have h2 := Equiv.Perm.two_le_of_mem_cycleType hc
  have h0 : c - 1 = 0 := Multiset.sum_eq_zero_iff.mp h _ (Multiset.mem_map_of_mem _ hc)
  omega

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

theorem eq_of_alg_hom_lem_262 (σ : L ≃ₐ[ℚ] L) (h : numberFieldAlgHomMultisetDef K σ = 0) (τ : K →ₐ[ℚ] L)
    (x : K) : σ (τ x) = τ x := by
  classical
  unfold numberFieldAlgHomMultisetDef at h
  have h1 := eq_of_multiset_sum_lem _ h
  have h2 := DFunLike.congr_fun (congrArg (fun π : Equiv.Perm (K →ₐ[ℚ] L) => π τ) h1) x
  exact h2

theorem of_alg_hom_lem_160 (w : HeightOneSpectrum (𝓞 L)) (σ : L ≃ₐ[ℚ] L)
    (hσ : σ ∈ w.asIdeal.inertia (L ≃ₐ[ℚ] L)) : auxDef_13038 w σ := by
  intro x
  have h : algebraMap (𝓞 L) L (σ • x - x) = σ (x : L) - (x : L) := by
    rw [map_sub]
    rfl
  rw [← h]
  exact (HeightOneSpectrum.valuation_lt_one_iff_mem (K := L) w _).mpr (hσ x)

omit [NumberField L] in
theorem ideal_eq_lem_39 (w : HeightOneSpectrum (𝓞 L)) (p : ℕ) (hp : p.Prime)
    (h_step_38512 : (p : 𝓞 L) ∈ w.asIdeal) : w.asIdeal.under ℤ = Ideal.span {(p : ℤ)} := by
  have := Fact.mk hp
  refine ((Int.ideal_span_isMaximal_of_prime p).eq_of_le (Ideal.IsPrime.ne_top inferInstance)
    ?_).symm
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, map_natCast]
  exact h_step_38512

variable [IsGalois ℚ L]

theorem eq_of_alg_hom_lem_33 [Algebra K L] (w : HeightOneSpectrum (𝓞 L))
    (hfix : ∀ σ ∈ w.asIdeal.inertia (L ≃ₐ[ℚ] L), ∀ x : K,
      σ (algebraMap K L x) = algebraMap K L x) :
    (w.asIdeal.under (𝓞 K)).ramificationIdx ℤ = 1 := by
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun x => by
    rw [eq_ratCast (algebraMap ℚ K), eq_ratCast (algebraMap ℚ L), map_ratCast]
  have : IsGalois K L := IsGalois.tower_top_of_isGalois ℚ K L
  have := IsGaloisGroup.of_isFractionRing (L ≃ₐ[ℚ] L) ℤ (𝓞 L) ℚ L
  have := IsGaloisGroup.of_isFractionRing (L ≃ₐ[K] L) (𝓞 K) (𝓞 L) K L
  have hQ := card_inertia_eq_ramificationIdxIn (G := L ≃ₐ[ℚ] L) (w.asIdeal.under ℤ) w.asIdeal
  have hK := card_inertia_eq_ramificationIdxIn (G := L ≃ₐ[K] L) (w.asIdeal.under (𝓞 K))
    w.asIdeal
  rw [ramificationIdxIn_eq_ramificationIdx _ w.asIdeal (L ≃ₐ[ℚ] L)] at hQ
  rw [ramificationIdxIn_eq_ramificationIdx _ w.asIdeal (L ≃ₐ[K] L)] at hK
  let f : w.asIdeal.inertia (L ≃ₐ[K] L) → w.asIdeal.inertia (L ≃ₐ[ℚ] L) := fun σ =>
    ⟨σ.1.restrictScalars ℚ, fun x => σ.2 x⟩
  have hf : Function.Bijective f := by
    refine ⟨fun σ τ h => Subtype.ext (AlgEquiv.ext fun x =>
      DFunLike.congr_fun (congrArg Subtype.val h) x), fun σ => ?_⟩
    let σ' : L ≃ₐ[K] L := { σ.1 with commutes' := fun x => hfix σ.1 σ.2 x }
    exact ⟨⟨σ', fun x => σ.2 x⟩, Subtype.ext (AlgEquiv.ext fun _ => rfl)⟩
  have hcard := Nat.card_eq_of_bijective f hf
  have h_step_7012 := ramificationIdx_tower (R := ℤ) (w.asIdeal.under (𝓞 K)) w.asIdeal
  have hpos := ramificationIdx_pos w.asIdeal ℤ
  rw [← hK, hcard, hQ] at h_step_7012
  exact Nat.eq_of_mul_eq_mul_right hpos (by rw [one_mul]; exact h_step_7012.symm)

theorem number_field_alg_hom_eq_of_ideal_lem (w : HeightOneSpectrum (𝓞 L)) (τ₀ : K →ₐ[ℚ] L)
    (P : Ideal (𝓞 K)) [P.IsMaximal] (hP : P.under ℤ = w.asIdeal.under ℤ) :
    ∃ τ : K →ₐ[ℚ] L, w.asIdeal.comap (RingOfIntegers.mapRingHom τ.toRingHom) = P := by
  let _ : Algebra K L := τ₀.toRingHom.toAlgebra
  have := IsGaloisGroup.of_isFractionRing (L ≃ₐ[ℚ] L) ℤ (𝓞 L) ℚ L
  obtain ⟨Q, h_step_30683, hQP⟩ := exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  have : Q.LiesOver (w.asIdeal.under ℤ) := ⟨by
    rw [← hP, hQP.over, Ideal.under_under]⟩
  obtain ⟨g, hg⟩ := exists_smul_eq_of_isGaloisGroup (w.asIdeal.under ℤ) Q w.asIdeal (L ≃ₐ[ℚ] L)
  refine ⟨(g : L ≃ₐ[ℚ] L).toAlgHom.comp τ₀, ?_⟩
  ext x
  rw [Ideal.mem_comap, ← hg, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have hx : g⁻¹ • RingOfIntegers.mapRingHom ((g : L ≃ₐ[ℚ] L).toAlgHom.comp τ₀).toRingHom x =
      algebraMap (𝓞 K) (𝓞 L) x := by
    apply RingOfIntegers.ext
    change g⁻¹ (g (τ₀ (x : K))) = τ₀ (x : K)
    exact g.symm_apply_apply _
  rw [hx, ← Ideal.mem_comap, ← Ideal.under_def, ← hQP.over]

end aux_sym_4781.AuxNs2405.AuxNs247.AuxNs2566

namespace aux_sym_4781.AuxNs2405.AuxNs247
open AuxNs5023 NumberField IsDedekindDomain Ideal AuxNs2566

theorem aux_lem_10933 : AuxNs2566 := by
  intro K L _ _ _ _ _ w p hK hp h_step_38512 hdvd
  obtain ⟨τ₀⟩ := hK
  by_contra H
  push Not at H
  have hfix : ∀ σ ∈ w.asIdeal.inertia (L ≃ₐ[ℚ] L), ∀ (τ : K →ₐ[ℚ] L) (x : K), σ (τ x) = τ x :=
    fun σ hσ => eq_of_alg_hom_lem_262 σ (H σ (of_alg_hom_lem_160 w σ hσ))
  have h_step_50881 : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  refine (not_dvd_discr_iff_isUnramifiedIn K (𝓞 K) h_step_50881).mpr ?_ hdvd
  rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  intro P _ h_step_24241
  have h_step_26873 : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp.ne_zero
  have : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance
    (Ideal.ne_bot_of_liesOver_of_ne_bot h_step_26873 P)
  have h_step_31812 : P.under ℤ = w.asIdeal.under ℤ := by
    rw [ideal_eq_lem_39 w p hp h_step_38512, ← h_step_24241.over]
  obtain ⟨τ, hτ⟩ := number_field_alg_hom_eq_of_ideal_lem w τ₀ P h_step_31812
  let _ : Algebra K L := τ.toRingHom.toAlgebra
  have h1 := eq_of_alg_hom_lem_33 w (fun σ hσ x => hfix σ hσ τ x)
  have h2 : w.asIdeal.under (𝓞 K) = P := hτ
  rwa [h2] at h1

end aux_sym_4781.AuxNs2405.AuxNs247
