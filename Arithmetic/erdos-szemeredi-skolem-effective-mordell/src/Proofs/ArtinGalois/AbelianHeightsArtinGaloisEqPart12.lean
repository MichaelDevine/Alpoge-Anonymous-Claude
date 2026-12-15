module
public import Proofs.ArtinGalois.AbelianHeightsGaloisIdealDiscr

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open NumberField Module

variable {F L : Type} [Field F] [Field L] [Algebra F L]

private lemma artin_galois_eq_lem_1928 (σ : L ≃ₐ[F] L) (a : 𝓞 F) :
    σ • algebraMap (𝓞 F) (𝓞 L) a = algebraMap (𝓞 F) (𝓞 L) a := by
  apply RingOfIntegers.ext
  change σ (algebraMap F L (a : F)) = algebraMap F L (a : F)
  exact σ.commutes _

private def idealPrimeIdealDef (P : Ideal (𝓞 L)) (σ : L ≃ₐ[F] L) : Ideal (𝓞 L) :=
  P.comap (MulSemiringAction.toRingHom (L ≃ₐ[F] L) (𝓞 L) σ)

private lemma prime_prop_of_ideal_lem_2 (P : Ideal (𝓞 L)) [P.IsPrime] (σ : L ≃ₐ[F] L) :
    (idealPrimeIdealDef P σ).IsPrime := by
  unfold idealPrimeIdealDef
  infer_instance

private lemma artin_galois_eq_of_ideal_lem_84 (P : Ideal (𝓞 L)) (σ : L ≃ₐ[F] L) :
    (idealPrimeIdealDef P σ).under (𝓞 F) = P.under (𝓞 F) := by
  ext a
  change σ • algebraMap (𝓞 F) (𝓞 L) a ∈ P ↔ algebraMap (𝓞 F) (𝓞 L) a ∈ P
  rw [artin_galois_eq_lem_1928]

private lemma artin_galois_mem_of_ideal_lem_44 (P : Ideal (𝓞 L)) (σ : L ≃ₐ[F] L)
    (N : ℕ) {x : 𝓞 L} (hx : x ∈ idealPrimeIdealDef P σ ^ N) : σ • x ∈ P ^ N :=
  Ideal.le_comap_pow _ N hx

private def idealDef_98 (P : Ideal (𝓞 L)) : Subgroup (L ≃ₐ[F] L) where
  carrier := {σ | ∀ x : 𝓞 L, σ • x ∈ P ↔ x ∈ P}
  mul_mem' {σ τ} hσ hτ x := by
    simp only [Set.mem_ofPred_eq] at hσ hτ ⊢
    rw [mul_smul, hσ, hτ]
  one_mem' x := by rw [one_smul]
  inv_mem' {σ} hσ x := by
    simp only [Set.mem_ofPred_eq] at hσ ⊢
    rw [← hσ (σ⁻¹ • x), smul_inv_smul]

private lemma artin_galois_iff_of_ideal_lem_2 (P : Ideal (𝓞 L)) (σ : L ≃ₐ[F] L) :
    σ ∈ idealDef_98 P ↔ idealPrimeIdealDef P σ = P := by
  rw [Ideal.ext_iff]
  rfl

theorem artin_galois_eq_lem_4306 : GaloisIdealFinrankStruct := by
  intro F L _ _ _ _ _ _ P _ N s h1 h0
  classical
  let H : Subgroup (L ≃ₐ[F] L) := idealDef_98 P
  let t : 𝓞 F := ⟨Algebra.trace F L (s : L),
    Algebra.isIntegral_trace (RingOfIntegers.isIntegral_coe s)⟩
  have hT : algebraMap (𝓞 F) (𝓞 L) t = ∑ σ : L ≃ₐ[F] L, σ • s := by
    apply RingOfIntegers.ext
    change algebraMap F L (Algebra.trace F L (s : L)) = _
    rw [trace_eq_sum_automorphisms, RingOfIntegers.coe_eq_algebraMap (∑ σ : L ≃ₐ[F] L, σ • s),
      map_sum]
    rfl
  refine ⟨(Finset.univ.filter (· ∈ H)).card, t, ?_, rfl, ?_⟩
  · have hc : (Finset.univ.filter (· ∈ H)).card = Nat.card H := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hc, ← IsGalois.card_aut_eq_finrank]
    exact Subgroup.card_subgroup_dvd_card H
  · rw [hT, Finset.cast_card, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ H)]
    have hsplit : ∑ σ ∈ Finset.univ.filter (· ∈ H), σ • s +
        ∑ σ ∈ Finset.univ.filter (· ∉ H), σ • s - ∑ σ ∈ Finset.univ.filter (· ∈ H), (1 : 𝓞 L) =
        ∑ σ ∈ Finset.univ.filter (· ∈ H), σ • (s - 1) +
          ∑ σ ∈ Finset.univ.filter (· ∉ H), σ • s := by
      simp only [smul_sub, smul_one, Finset.sum_sub_distrib]
      ring
    rw [hsplit]
    refine Ideal.add_mem _ (Ideal.sum_mem _ fun σ hσ ↦ ?_) (Ideal.sum_mem _ fun σ hσ ↦ ?_)
    · have h_step_hyp_23300 := (artin_galois_iff_of_ideal_lem_2 P σ).1 (Finset.mem_filter.1 hσ).2
      apply artin_galois_mem_of_ideal_lem_44
      rwa [h_step_hyp_23300]
    · have h_step_hyp_23300 : idealPrimeIdealDef P σ ≠ P :=
        fun h ↦ (Finset.mem_filter.1 hσ).2 ((artin_galois_iff_of_ideal_lem_2 P σ).2 h)
      exact artin_galois_mem_of_ideal_lem_44 P σ N
        (h0 _ (prime_prop_of_ideal_lem_2 P σ) (artin_galois_eq_of_ideal_lem_84 P σ) h_step_hyp_23300)

end Arithmetic2.AbelianHeights
