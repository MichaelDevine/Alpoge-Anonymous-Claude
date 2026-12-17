module
public import Proofs.Galois.GaloisNumberFieldTrace

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open NumberField Module

variable {F L : Type} [Field F] [Field L] [Algebra F L]

private lemma alg_hom_eq_lem_79 (σ : L ≃ₐ[F] L) (a : 𝓞 F) :
    σ • algebraMap (𝓞 F) (𝓞 L) a = algebraMap (𝓞 F) (𝓞 L) a := by
  apply RingOfIntegers.ext
  change σ (algebraMap F L (a : F)) = algebraMap F L (a : F)
  exact σ.commutes _

private def idealAlgHomComapDef_2 (P : Ideal (𝓞 L)) (σ : L ≃ₐ[F] L) : Ideal (𝓞 L) :=
  P.comap (MulSemiringAction.toRingHom (L ≃ₐ[F] L) (𝓞 L) σ)

private lemma of_ideal_alg_hom_lem (P : Ideal (𝓞 L)) [P.IsPrime] (σ : L ≃ₐ[F] L) :
    (idealAlgHomComapDef_2 P σ).IsPrime := by
  unfold idealAlgHomComapDef_2
  infer_instance

private lemma eq_of_ideal_alg_hom_lem_4 (P : Ideal (𝓞 L)) (σ : L ≃ₐ[F] L) :
    (idealAlgHomComapDef_2 P σ).under (𝓞 F) = P.under (𝓞 F) := by
  ext a
  change σ • algebraMap (𝓞 F) (𝓞 L) a ∈ P ↔ algebraMap (𝓞 F) (𝓞 L) a ∈ P
  rw [alg_hom_eq_lem_79]

private lemma mem_of_ideal_alg_hom_lem_10 (P : Ideal (𝓞 L)) (σ : L ≃ₐ[F] L)
    (N : ℕ) {x : 𝓞 L} (hx : x ∈ idealAlgHomComapDef_2 P σ ^ N) : σ • x ∈ P ^ N :=
  Ideal.le_comap_pow _ N hx

private def idealAlgHomSubgroupDef (P : Ideal (𝓞 L)) : Subgroup (L ≃ₐ[F] L) where
  carrier := {σ | ∀ x : 𝓞 L, σ • x ∈ P ↔ x ∈ P}
  mul_mem' {σ τ} hσ hτ x := by
    simp only [Set.mem_ofPred_eq] at hσ hτ ⊢
    rw [mul_smul, hσ, hτ]
  one_mem' x := by rw [one_smul]
  inv_mem' {σ} hσ x := by
    simp only [Set.mem_ofPred_eq] at hσ ⊢
    rw [← hσ (σ⁻¹ • x), smul_inv_smul]

private lemma aux_sym_1347 (P : Ideal (𝓞 L)) (σ : L ≃ₐ[F] L) :
    σ ∈ idealAlgHomSubgroupDef P ↔ idealAlgHomComapDef_2 P σ = P := by
  rw [Ideal.ext_iff]
  rfl

theorem aux_lem_13995 : galoisNumberFieldTraceDef := by
  intro F L _ _ _ _ _ _ P _ N s h1 h0
  classical
  let H : Subgroup (L ≃ₐ[F] L) := idealAlgHomSubgroupDef P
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
    · have h_step_20619 := (aux_sym_1347 P σ).1 (Finset.mem_filter.1 hσ).2
      apply mem_of_ideal_alg_hom_lem_10
      rwa [h_step_20619]
    · have h_step_20619 : idealAlgHomComapDef_2 P σ ≠ P :=
        fun h ↦ (Finset.mem_filter.1 hσ).2 ((aux_sym_1347 P σ).2 h)
      exact mem_of_ideal_alg_hom_lem_10 P σ N
        (h0 _ (of_ideal_alg_hom_lem P σ) (eq_of_ideal_alg_hom_lem_4 P σ) h_step_20619)

end aux_sym_5167.aux_sym_6953
