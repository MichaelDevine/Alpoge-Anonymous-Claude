import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlace25
import Proofs.Finset.FinsetCardSum87
import Proofs.Galois.GaloisNumberFieldPlace42
import Proofs.Galois.GaloisNumberFieldPlaceIff4
import Proofs.Galois.GaloisNumberFieldPlaceLt3

namespace AuxNs288

namespace AuxNs3766

namespace AuxNs5869

namespace AuxNs220

open NumberField NumberField.InfinitePlace AuxNs3193

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private theorem iff_of_number_field_ideal_lem (F : Type) [Field F] [NumberField F] (p : Ideal (𝓞 F))
    [p.IsPrime] (a : Fˣ) :
    a ∈ idealSubgroupDef F p 0 ↔ ∃ x y : 𝓞 F, x ∉ p ∧ y ∉ p ∧ (a : F) * (y : F) = (x : F) := by
  rw [iff_of_ideal_lem_15]
  simp

private theorem aux_eq_lem_10880 (σ : Gal(M/K)) (y : 𝓞 M) :
    ((galRestrict (𝓞 K) K M (𝓞 M) σ y : 𝓞 M) : M) = σ (y : M) :=
  algebraMap_galRestrict_apply (𝓞 K) σ y

private theorem comap_eq_of_ideal_lem_4 (σ : Gal(M/K)) (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) :
    (Q.comap (galRestrict (𝓞 K) K M (𝓞 M) σ)).IsMaximal ∧
      (Q.comap (galRestrict (𝓞 K) K M (𝓞 M) σ)).under (𝓞 K) = Q.under (𝓞 K) := by
  refine ⟨Ideal.comap_isMaximal_of_surjective _ (galRestrict (𝓞 K) K M (𝓞 M) σ).surjective, ?_⟩
  ext c
  simp [Ideal.under, Ideal.mem_comap]

theorem aux_mem_lem_2122 (σ : Gal(M/K)) : ∀ x ∈ algHomSubgroupDef_4 M, auxDef_8069 K M σ x ∈ algHomSubgroupDef_4 M := by
  rintro x ⟨u, rfl⟩
  refine ⟨Units.map ((galRestrict (𝓞 K) K M (𝓞 M) σ : 𝓞 M ≃ₐ[𝓞 K] 𝓞 M) : 𝓞 M →* 𝓞 M) u, ?_⟩
  ext
  simp [auxDef_8069, aux_eq_lem_10880]

theorem mem_of_ideal_finset_lem_8 (S : Finset (Ideal (𝓞 K))) (σ : Gal(M/K)) :
    ∀ x ∈ idealSubgroupFinsetDef_5 K M S, auxDef_8069 K M σ x ∈ idealSubgroupFinsetDef_5 K M S := by
  intro x hx
  simp only [idealSubgroupFinsetDef_5, Subgroup.mem_iInf] at hx ⊢
  rintro Q ⟨h_step_30683, h_step_22712⟩
  obtain ⟨h1, h2⟩ := comap_eq_of_ideal_lem_4 σ Q h_step_30683
  have hx' := hx _ ⟨h1, h2 ▸ h_step_22712⟩
  have := h_step_30683.isPrime
  have := h1.isPrime
  rw [iff_of_number_field_ideal_lem] at hx' ⊢
  obtain ⟨a, b, ha, hb, hab⟩ := hx'
  refine ⟨galRestrict (𝓞 K) K M (𝓞 M) σ a, galRestrict (𝓞 K) K M (𝓞 M) σ b, ha, hb, ?_⟩
  rw [aux_eq_lem_10880, aux_eq_lem_10880, ← hab]
  simp [auxDef_8069]

theorem le_of_ideal_finset_lem (S : Finset (Ideal (𝓞 K))) : algHomSubgroupDef_4 M ≤ idealSubgroupFinsetDef_5 K M S := by
  rintro x ⟨u, rfl⟩
  simp only [idealSubgroupFinsetDef_5, Subgroup.mem_iInf]
  rintro Q ⟨h_step_30683, -⟩
  have := h_step_30683.isPrime
  rw [iff_of_number_field_ideal_lem]
  refine ⟨u, 1, fun h => h_step_30683.ne_top (Ideal.eq_top_of_isUnit_mem _ h u.isUnit),
    fun h => h_step_30683.ne_top ((Ideal.eq_top_iff_one _).2 h), ?_⟩
  simp

private theorem number_field_norm_of_ideal_lem (q : Ideal (𝓞 K)) (Q₀ : Ideal (𝓞 M)) (h_step_38679 : Q₀.IsMaximal)
    (h_step_35862 : Q₀.under (𝓞 K) = q) (c : 𝓞 M)
    (hc : ∀ σ : Gal(M/K), c ∉ Q₀.comap (galRestrict (𝓞 K) K M (𝓞 M) σ)) :
    RingOfIntegers.norm K c ∉ q := by
  intro hn
  have := h_step_38679.isPrime
  have hmem : algebraMap (𝓞 K) (𝓞 M) (RingOfIntegers.norm K c) ∈ Q₀ := by
    rw [← h_step_35862] at hn
    exact hn
  have heq : algebraMap (𝓞 K) (𝓞 M) (RingOfIntegers.norm K c) =
      ∏ σ : Gal(M/K), galRestrict (𝓞 K) K M (𝓞 M) σ c := by
    apply RingOfIntegers.coe_injective
    refine (RingOfIntegers.coe_algebraMap_norm K c).trans ?_
    rw [Algebra.norm_eq_prod_automorphisms]
    change _ = algebraMap (𝓞 M) M (∏ σ : Gal(M/K), galRestrict (𝓞 K) K M (𝓞 M) σ c)
    rw [map_prod]
    exact Finset.prod_congr rfl fun σ _ => (aux_eq_lem_10880 σ c).symm
  rw [heq] at hmem
  obtain ⟨σ, -, hσ⟩ := Ideal.IsPrime.prod_mem_iff.mp hmem
  exact hc σ hσ

theorem norm_mem_of_ideal_finset_lem_2 (S : Finset (Ideal (𝓞 K))) (x : Mˣ) (hx : x ∈ idealSubgroupFinsetDef_5 K M S) :
    Units.map (Algebra.norm K : M →* K) x ∈ idealSubgroupFinsetDef K S := by
  simp only [idealSubgroupFinsetDef_5, Subgroup.mem_iInf] at hx
  simp only [idealSubgroupFinsetDef, Subgroup.mem_iInf]
  rintro q ⟨hqm, h_step_32101⟩
  have := hqm.isPrime
  rw [iff_of_number_field_ideal_lem]
  have aux_sym_5181 : RingHom.ker (algebraMap (𝓞 K) (𝓞 M)) ≤ q := by
    rw [(RingHom.injective_iff_ker_eq_bot (algebraMap (𝓞 K) (𝓞 M))).mp
      (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 M))]
    exact bot_le
  obtain ⟨Q₀, h_step_13217, h_step_35862⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral q aux_sym_5181
  set f : Gal(M/K) → Ideal (𝓞 M) := fun σ => Q₀.comap (galRestrict (𝓞 K) K M (𝓞 M) σ) with hf
  have hfm : ∀ σ, (f σ).IsMaximal := fun σ => (comap_eq_of_ideal_lem_4 σ Q₀ h_step_13217).1
  have hxf : ∀ σ, ∃ u v : 𝓞 M, u ∉ f σ ∧ v ∉ f σ ∧ (x : M) * (v : M) = (u : M) := by
    intro σ
    have := (hfm σ).isPrime
    have h := hx (f σ) ⟨hfm σ, by rw [(comap_eq_of_ideal_lem_4 σ Q₀ h_step_13217).2, h_step_35862]; exact h_step_32101⟩
    rwa [iff_of_number_field_ideal_lem] at h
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
    obtain ⟨u, v, -, aux_sym_6589, huv⟩ := hxf σ
    exact aux_sym_6589 (hσ ⟨u, by rw [mul_comm]; exact huv⟩)
  rw [Set.not_subset] at hnot
  obtain ⟨b, ⟨a, hab⟩, hb⟩ := hnot
  simp only [Finset.coe_univ, Set.mem_univ, Set.iUnion_true, Set.mem_iUnion, SetLike.mem_coe,
    not_exists] at hb
  have ha : ∀ σ, a ∉ f σ := by
    intro σ h_step_12232
    have := (hfm σ).isPrime
    obtain ⟨u, v, hu, aux_sym_6589, huv⟩ := hxf σ
    have hbu : b * u = a * v := by
      have e : ((b * u : 𝓞 M) : M) = ((a * v : 𝓞 M) : M) := by
        change algebraMap (𝓞 M) M (b * u) = algebraMap (𝓞 M) M (a * v)
        rw [map_mul, map_mul]
        linear_combination (-(b : M)) * huv + (v : M) * hab
      exact RingOfIntegers.coe_injective e
    have : b * u ∈ f σ := hbu ▸ Ideal.mul_mem_right _ _ h_step_12232
    rcases (hfm σ).isPrime.mem_or_mem this with h | h
    · exact hb σ h
    · exact hu h
  refine ⟨RingOfIntegers.norm K a, RingOfIntegers.norm K b, number_field_norm_of_ideal_lem q Q₀ h_step_13217 h_step_35862 a ha,
    number_field_norm_of_ideal_lem q Q₀ h_step_13217 h_step_35862 b hb, ?_⟩
  simp only [Units.coe_map, MonoidHom.coe_coe, RingOfIntegers.coe_norm]
  rw [← map_mul, mul_comm, hab]

theorem norm_mem_of_ideal_finset_lem (S : Finset (Ideal (𝓞 K))) (k : Ideal (𝓞 K) → ℕ) (x : Mˣ) :
    Units.map (Algebra.norm K : M →* K) x ∈ idealSubgroupFinsetDef_3 K M S k := by
  refine Subgroup.mem_inf.2 ⟨Subgroup.subset_closure fun v aux_sym_6589 => ?_, ?_⟩
  · simpa using norm_lt_of_place_lem (x : M) x.ne_zero v aux_sym_6589
  · simp only [Subgroup.mem_iInf]
    intro p _
    exact Subgroup.mem_sup_right ⟨x, rfl⟩

end AuxNs220

end AuxNs5869

end AuxNs3766

end AuxNs288
