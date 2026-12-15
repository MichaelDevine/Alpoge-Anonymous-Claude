import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionAbsIdealExists
import Proofs.CoreArithmetic.DeductionSum608
import Proofs.ArtinGalois.DeductionIdealIdeal60
import Proofs.ArtinGalois.DeductionArtinGaloisMemPart2
import Proofs.ArtinGalois.DeductionCardProdLt

namespace Deduction

namespace ArtinGaloisNs1706

namespace WittSubspaceNs1036

namespace WittSubspaceNs36

open NumberField NumberField.InfinitePlace CoreArithmeticNs1882

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private theorem artin_galois_eq_of_ideal_prime_lem_22 (F : Type) [Field F] [NumberField F] (p : Ideal (𝓞 F))
    [p.IsPrime] (a : Fˣ) :
    a ∈ IsAbsIdealExistsPred F p 0 ↔ ∃ x y : 𝓞 F, x ∉ p ∧ y ∉ p ∧ (a : F) * (y : F) = (x : F) := by
  rw [artin_galois_mem_of_ideal_prime_lem_12]
  simp

private theorem artin_galois_eq_lem_6840 (σ : Gal(M/K)) (y : 𝓞 M) :
    ((galRestrict (𝓞 K) K M (𝓞 M) σ y : 𝓞 M) : M) = σ (y : M) :=
  algebraMap_galRestrict_apply (𝓞 K) σ y

private theorem artin_galois_eq_of_ideal_lem_30 (σ : Gal(M/K)) (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) :
    (Q.comap (galRestrict (𝓞 K) K M (𝓞 M) σ)).IsMaximal ∧
      (Q.comap (galRestrict (𝓞 K) K M (𝓞 M) σ)).under (𝓞 K) = Q.under (𝓞 K) := by
  refine ⟨Ideal.comap_isMaximal_of_surjective _ (galRestrict (𝓞 K) K M (𝓞 M) σ).surjective, ?_⟩
  ext c
  simp [Ideal.under, Ideal.mem_comap]

theorem ideal_mem_lem_186 (σ : Gal(M/K)) : ∀ x ∈ infPlaceDef_28 M, IsArtinGaloisMemPred34 K M σ x ∈ infPlaceDef_28 M := by
  rintro x ⟨u, rfl⟩
  refine ⟨Units.map ((galRestrict (𝓞 K) K M (𝓞 M) σ : 𝓞 M ≃ₐ[𝓞 K] 𝓞 M) : 𝓞 M →* 𝓞 M) u, ?_⟩
  ext
  simp [IsArtinGaloisMemPred34, artin_galois_eq_lem_6840]

theorem artin_galois_mem_of_ideal_lem_42 (S : Finset (Ideal (𝓞 K))) (σ : Gal(M/K)) :
    ∀ x ∈ idealIdealDef_60 K M S, IsArtinGaloisMemPred34 K M σ x ∈ idealIdealDef_60 K M S := by
  intro x hx
  simp only [idealIdealDef_60, Subgroup.mem_iInf] at hx ⊢
  rintro Q ⟨h_eq_hyp_5318, h_lt_hyp_898⟩
  obtain ⟨h1, h2⟩ := artin_galois_eq_of_ideal_lem_30 σ Q h_eq_hyp_5318
  have hx' := hx _ ⟨h1, h2 ▸ h_lt_hyp_898⟩
  have := h_eq_hyp_5318.isPrime
  have := h1.isPrime
  rw [artin_galois_eq_of_ideal_prime_lem_22] at hx' ⊢
  obtain ⟨a, b, ha, hb, hab⟩ := hx'
  refine ⟨galRestrict (𝓞 K) K M (𝓞 M) σ a, galRestrict (𝓞 K) K M (𝓞 M) σ b, ha, hb, ?_⟩
  rw [artin_galois_eq_lem_6840, artin_galois_eq_lem_6840, ← hab]
  simp [IsArtinGaloisMemPred34]

theorem artin_galois_le_of_ideal_lem (S : Finset (Ideal (𝓞 K))) : infPlaceDef_28 M ≤ idealIdealDef_60 K M S := by
  rintro x ⟨u, rfl⟩
  simp only [idealIdealDef_60, Subgroup.mem_iInf]
  rintro Q ⟨h_eq_hyp_5318, -⟩
  have := h_eq_hyp_5318.isPrime
  rw [artin_galois_eq_of_ideal_prime_lem_22]
  refine ⟨u, 1, fun h => h_eq_hyp_5318.ne_top (Ideal.eq_top_of_isUnit_mem _ h u.isUnit),
    fun h => h_eq_hyp_5318.ne_top ((Ideal.eq_top_iff_one _).2 h), ?_⟩
  simp

private theorem artin_galois_prop_of_ideal_lem_8 (q : Ideal (𝓞 K)) (Q₀ : Ideal (𝓞 M)) (h_step_hyp_43780 : Q₀.IsMaximal)
    (h_step_hyp_40582 : Q₀.under (𝓞 K) = q) (c : 𝓞 M)
    (hc : ∀ σ : Gal(M/K), c ∉ Q₀.comap (galRestrict (𝓞 K) K M (𝓞 M) σ)) :
    RingOfIntegers.norm K c ∉ q := by
  intro hn
  have := h_step_hyp_43780.isPrime
  have hmem : algebraMap (𝓞 K) (𝓞 M) (RingOfIntegers.norm K c) ∈ Q₀ := by
    rw [← h_step_hyp_40582] at hn
    exact hn
  have heq : algebraMap (𝓞 K) (𝓞 M) (RingOfIntegers.norm K c) =
      ∏ σ : Gal(M/K), galRestrict (𝓞 K) K M (𝓞 M) σ c := by
    apply RingOfIntegers.coe_injective
    refine (RingOfIntegers.coe_algebraMap_norm K c).trans ?_
    rw [Algebra.norm_eq_prod_automorphisms]
    change _ = algebraMap (𝓞 M) M (∏ σ : Gal(M/K), galRestrict (𝓞 K) K M (𝓞 M) σ c)
    rw [map_prod]
    exact Finset.prod_congr rfl fun σ _ => (artin_galois_eq_lem_6840 σ c).symm
  rw [heq] at hmem
  obtain ⟨σ, -, hσ⟩ := Ideal.IsPrime.prod_mem_iff.mp hmem
  exact hc σ hσ

theorem artin_galois_mem_of_ideal_lem_34 (S : Finset (Ideal (𝓞 K))) (x : Mˣ) (hx : x ∈ idealIdealDef_60 K M S) :
    Units.map (Algebra.norm K : M →* K) x ∈ idealIdealDef_4 K S := by
  simp only [idealIdealDef_60, Subgroup.mem_iInf] at hx
  simp only [idealIdealDef_4, Subgroup.mem_iInf]
  rintro q ⟨hqm, h_mem_hyp_2486⟩
  have := hqm.isPrime
  rw [artin_galois_eq_of_ideal_prime_lem_22]
  have det_exists_lem_30 : RingHom.ker (algebraMap (𝓞 K) (𝓞 M)) ≤ q := by
    rw [(RingHom.injective_iff_ker_eq_bot (algebraMap (𝓞 K) (𝓞 M))).mp
      (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 M))]
    exact bot_le
  obtain ⟨Q₀, h_step_hyp_14978, h_step_hyp_40582⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral q det_exists_lem_30
  set f : Gal(M/K) → Ideal (𝓞 M) := fun σ => Q₀.comap (galRestrict (𝓞 K) K M (𝓞 M) σ) with hf
  have hfm : ∀ σ, (f σ).IsMaximal := fun σ => (artin_galois_eq_of_ideal_lem_30 σ Q₀ h_step_hyp_14978).1
  have hxf : ∀ σ, ∃ u v : 𝓞 M, u ∉ f σ ∧ v ∉ f σ ∧ (x : M) * (v : M) = (u : M) := by
    intro σ
    have := (hfm σ).isPrime
    have h := hx (f σ) ⟨hfm σ, by rw [(artin_galois_eq_of_ideal_lem_30 σ Q₀ h_step_hyp_14978).2, h_step_hyp_40582]; exact h_mem_hyp_2486⟩
    rwa [artin_galois_eq_of_ideal_prime_lem_22] at h
  let I : Ideal (𝓞 M) :=
    { carrier := {b | ∃ c : 𝓞 M, (b : M) * (x : M) = (c : M)}
      add_mem' := by
        rintro b₁ b₂ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
        exact ⟨c₁ + c₂, by push_cast; rw [add_mul, h₁, h₂]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c b ⟨c₁, h₁⟩
        exact ⟨c * c₁, by simp only [smul_eq_mul]; push_cast; rw [mul_assoc, h₁]⟩ }
  have hnot : ¬ ((I : Set (𝓞 M)) ⊆ ⋃ σ ∈ (↑(Finset.univ : Finset Gal(M/K)) : Set Gal(M/K)), f σ) := by
    rw [Ideal.subset_union_prime 1 1 (fun σ _ _ _ => (hfm σ).isPrime)]
    rintro ⟨σ, -, hσ⟩
    obtain ⟨u, v, -, core_arithmetic_eq_lem_15176, huv⟩ := hxf σ
    exact core_arithmetic_eq_lem_15176 (hσ ⟨u, by rw [mul_comm]; exact huv⟩)
  rw [Set.not_subset] at hnot
  obtain ⟨b, ⟨a, hab⟩, hb⟩ := hnot
  simp only [Finset.coe_univ, Set.mem_univ, Set.iUnion_true, Set.mem_iUnion, SetLike.mem_coe,
    not_exists] at hb
  have ha : ∀ σ, a ∉ f σ := by
    intro σ h_le_hyp_3354
    have := (hfm σ).isPrime
    obtain ⟨u, v, hu, core_arithmetic_eq_lem_15176, huv⟩ := hxf σ
    have hbu : b * u = a * v := by
      have e : ((b * u : 𝓞 M) : M) = ((a * v : 𝓞 M) : M) := by
        change algebraMap (𝓞 M) M (b * u) = algebraMap (𝓞 M) M (a * v)
        rw [map_mul, map_mul]
        linear_combination (-(b : M)) * huv + (v : M) * hab
      exact RingOfIntegers.coe_injective e
    have : b * u ∈ f σ := hbu ▸ Ideal.mul_mem_right _ _ h_le_hyp_3354
    rcases (hfm σ).isPrime.mem_or_mem this with h | h
    · exact hb σ h
    · exact hu h
  refine ⟨RingOfIntegers.norm K a, RingOfIntegers.norm K b, artin_galois_prop_of_ideal_lem_8 q Q₀ h_step_hyp_14978 h_step_hyp_40582 a ha,
    artin_galois_prop_of_ideal_lem_8 q Q₀ h_step_hyp_14978 h_step_hyp_40582 b hb, ?_⟩
  simp only [Units.coe_map, MonoidHom.coe_coe, RingOfIntegers.coe_norm]
  rw [← map_mul, mul_comm, hab]

theorem artin_galois_mem_of_ideal_lem_12 (S : Finset (Ideal (𝓞 K))) (k : Ideal (𝓞 K) → ℕ) (x : Mˣ) :
    Units.map (Algebra.norm K : M →* K) x ∈ idealIdealDef_20 K M S k := by
  refine Subgroup.mem_inf.2 ⟨Subgroup.subset_closure fun v core_arithmetic_eq_lem_15176 => ?_, ?_⟩
  · simpa using artin_galois_lt_of_inf_place_lem (x : M) x.ne_zero v core_arithmetic_eq_lem_15176
  · simp only [Subgroup.mem_iInf]
    intro p _
    exact Subgroup.mem_sup_right ⟨x, rfl⟩

end WittSubspaceNs36

end WittSubspaceNs1036

end ArtinGaloisNs1706

end Deduction
