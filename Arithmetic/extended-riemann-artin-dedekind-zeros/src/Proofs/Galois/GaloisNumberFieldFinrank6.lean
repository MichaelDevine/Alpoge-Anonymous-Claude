module

public import Proofs.Galois.GaloisNumberFieldPlace33

@[expose] public section

namespace aux_sym_10207.AuxNs135.AuxNs5868

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem aux_lem_20533 [IsGalois K L] (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) :
    (idealAlgHomCardDef_3 (L := L) v j).Finite := by
  refine ((Algebra.QuasiFinite.finite_primesOver (S := 𝓞 L) v.asIdeal).prod
    (Set.finite_univ (α := Gal(L/K)))).subset ?_
  rintro ⟨Q, g⟩ ⟨hQ, hc, -⟩
  exact ⟨⟨hQ, ⟨hc.symm⟩⟩, Set.mem_univ _⟩

variable (L) in
theorem aux_lem_22786 (p : HeightOneSpectrum (𝓞 K)) :
    {v : HeightOneSpectrum (𝓞 L) | v.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = p.asIdeal}.Finite := by
  refine ((Algebra.QuasiFinite.finite_primesOver (S := 𝓞 L) p.asIdeal).preimage
    (f := HeightOneSpectrum.asIdeal) ?_).subset ?_
  · intro a _ b _ hab
    exact HeightOneSpectrum.ext hab
  · intro v aux_sym_6589
    exact ⟨v.isPrime, ⟨aux_sym_6589.symm⟩⟩

theorem aux_mem_lem_12 [IsGalois K L] {v : HeightOneSpectrum (𝓞 K)} {j : ℕ}
    {x : Ideal (𝓞 L) × Gal(L/K)} (hx : x ∈ idealAlgHomCardDef_3 (L := L) v j) (τ : Gal(L/K)) :
    (x.1.comap (MulSemiringAction.toRingHom Gal(L/K) (𝓞 L) τ⁻¹), τ * x.2 * τ⁻¹) ∈
      idealAlgHomCardDef_3 (L := L) v j := by
  obtain ⟨hP, hc, hf⟩ := hx
  refine ⟨Ideal.IsPrime.comap _, ?_, ?_⟩
  · rw [Ideal.comap_comap, ← hc]
    congr 1
    ext a
    simp [smul_algebraMap]
  · intro y
    rw [Ideal.mem_comap]
    have := hf (τ⁻¹ • y)
    simpa [smul_sub, smul_pow', mul_smul] using this

section Lift

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]

noncomputable def algHomDef_164 (h : Gal(M/K)) : Gal(M/ℚ) :=
  AlgEquiv.ofRingEquiv (f := h.toRingEquiv) (fun q => by simp)

theorem aux_mem_lem_576 (h : Gal(M/K)) : algHomDef_164 h ∈ algHomSubgroupDef_2 K M := fun x => h.commutes x

theorem aux_eq_lem_9737 (h : Gal(M/K)) : algHomDef_183 ⟨algHomDef_164 h, aux_mem_lem_576 h⟩ = h := by
  ext; rfl

theorem aux_eq_lem_2987 (g : algHomSubgroupDef_2 K M) : algHomDef_164 (algHomDef_183 g) = g := by
  ext; rfl

theorem aux_eq_lem_557 (h : Gal(M/K)) (y : 𝓞 M) : algHomDef_164 h • y = h • y :=
  RingOfIntegers.ext rfl

theorem aux_eq_lem_1816 (g : algHomSubgroupDef_2 K M) (y : 𝓞 M) : algHomDef_183 g • y = (g : Gal(M/ℚ)) • y :=
  RingOfIntegers.ext rfl

theorem finrank_card_eq_of_galois_lem [IsGalois K M] : Nat.card (algHomSubgroupDef_2 K M) = Module.finrank K M := by
  rw [← IsGalois.card_aut_eq_finrank]
  refine Nat.card_congr (Equiv.ofBijective algHomDef_183 ⟨fun a b hab => ?_, fun h =>
    ⟨⟨algHomDef_164 h, aux_mem_lem_576 h⟩, aux_eq_lem_9737 h⟩⟩)
  apply Subtype.ext
  rw [← aux_eq_lem_2987 a, ← aux_eq_lem_2987 b, hab]

theorem alg_hom_eq_lem :
    (algebraMap (𝓞 K) (𝓞 M)).comp (algebraMap (𝓞 ℚ) (𝓞 K)) = algebraMap (𝓞 ℚ) (𝓞 M) := by
  ext a
  change algebraMap K M (algebraMap ℚ K (a : ℚ)) = algebraMap ℚ M (a : ℚ)
  exact DFunLike.congr_fun
    (Subsingleton.elim ((algebraMap K M).comp (algebraMap ℚ K)) (algebraMap ℚ M)) _

end Lift

section Norm

variable {K : Type} [Field K] [NumberField K]

theorem ideal_card_eq_lem_5 (I : Ideal (𝓞 K)) : Nat.card (𝓞 K ⧸ I) = Ideal.absNorm I := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]

theorem aux_sym_4864 (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  omega

end Norm

end aux_sym_10207.AuxNs135.AuxNs5868
