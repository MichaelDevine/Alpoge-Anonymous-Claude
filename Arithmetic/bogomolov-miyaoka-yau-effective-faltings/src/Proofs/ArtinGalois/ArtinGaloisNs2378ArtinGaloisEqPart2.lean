import Proofs.WittSubspace.ArtinGaloisNs2378SchemesCurves8

noncomputable section
namespace Arithmetic2.SmoothCurve.ArtinGaloisNs2378
open Module IntermediateField
open LaurentSeries (derivative)
open scoped LaurentSeries

namespace ArtinGaloisNs2888

theorem artin_galois_eq_lem_7558 {K L : Type} [Field K] [Field L] [Algebra K L] (S : IntermediateField K L) (T : Set S)
    (h : adjoin K (Subtype.val '' T) = S) : adjoin K T = ⊤ :=
  S.lift_injective (by rw [lift_adjoin, lift_top, h])

theorem artin_galois_eq_lem_132 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (h : IsArtinGaloisExistsPred16 F K) :
    Countable K := by
  obtain ⟨t, -, hfin⟩ := h
  have : Countable F := (finBasis ℚ F).equivFun.injective.countable
  have : Countable F⟮t⟯ := Cardinal.mk_le_aleph0_iff.1 ((cardinalMk_adjoin_le F _).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  exact (finBasis F⟮t⟯ K).equivFun.injective.countable

theorem artin_galois_prop_lem_342 {K L L' : Type} [Field K] [Field L] [Field L'] [Algebra K L] [Algebra K L'] (j : L →ₐ[K] L')
    {D k : ℕ} {y z u : L} (h : IsWittSubspaceExistsPred138 K D k y z u) : IsWittSubspaceExistsPred138 K D k (j y) (j z) (j u) := by
  obtain ⟨p, q, h0, h⟩ := h
  refine ⟨p, q, h0, ?_⟩
  simpa only [schemes_curves_prop_lem_8, map_mul, map_sum, map_pow, AlgHom.commutes] using congrArg j h

end ArtinGaloisNs2888

open ArtinGaloisNs2888 in
theorem ArtinGaloisNs2888 : IsWittSubspaceEqPred1252 := by
  classical
  intro g three pair move chain val_fld_3122 k m M N hk
  obtain ⟨D, hD⟩ := three k (max (k + 1) M)
  obtain ⟨c, c1, hc⟩ := val_fld_3122 k D M m N hk
  refine ⟨c, c1, ?_⟩
  rintro F K _ _ _ _ hK B ev σ Θ y z s τ hB hΘ hy hz hA htop hτ hη ⟨Z, IsConvexMeasureExistsPred82, slope, core_arithmetic_prop_of_prime_lem_8⟩
  have := artin_galois_eq_lem_132 hK.1
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨hfin, -, hbij⟩ := g.val_fld_3932 F K hK.1
  have _ := hfin τ hτ
  have hinj := (hbij τ ⟨hτ, inferInstance⟩).1
  have hmem : ∀ f, Θ f ∈ ℂ⟮y, z⟯ := fun f => htop ▸ subset_adjoin ℂ _ ⟨f, rfl⟩
  let ψ : K →+* ℂ⟮y, z⟯ := Θ.codRestrict _ hmem
  let y' : ℂ⟮y, z⟯ := ⟨y, subset_adjoin ℂ _ (by simp)⟩
  let z' : ℂ⟮y, z⟯ := ⟨z, subset_adjoin ℂ _ (by simp)⟩
  obtain ⟨ry, separable_eq_lem_16⟩ := pair ℂ ℂ⟮y, z⟯ (ℂ⟮y, z⟯).val k y' z' hk hy.1 hz.1 (fun f hf => hA _ (by
    have h := Subalgebra.mem_map.2 ⟨f, hf, (rfl : (ℂ⟮y, z⟯).val f = _)⟩
    rwa [AlgHom.map_adjoin, Set.image_pair] at h)) (artin_galois_eq_lem_7558 _ _ (by rw [Set.image_pair]))
  have hψ : adjoin ℂ (Set.range ψ) = ⊤ := artin_galois_eq_lem_7558 _ _ (by rw [← Set.range_comp]; exact htop)
  refine hc B ev y z _ K Θ (Z.image fun x => (Θ x.1, s * (x.1 / x.2) ^ m)) hB hy hz hmem hη
    (Finset.card_image_le.trans IsConvexMeasureExistsPred82) ?_ ?_
  · intro x hx
    obtain ⟨⟨u, d⟩, hx', rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨h1, h2, h3⟩ := slope _ hx'
    have hu : Transcendental F u := fun h => by
      obtain ⟨a, rfl⟩ := hK.2 u h
      refine h2 (hinj ?_)
      simp only [zero_smul]
      rw [← h1]
      exact Derivation.map_algebraMap _ a
    have u0 : Θ u ≠ 0 := (map_ne_zero Θ).2 fun h => hu (h ▸ isAlgebraic_zero)
    have d0 : Θ d ≠ 0 := (map_ne_zero Θ).2 h2
    have finrank_exists_lem_34 := move F K ℂ ℂ⟮y, z⟯ σ ψ u (max (k + 1) M)
      (RingHom.ext fun a => Subtype.ext (RingHom.congr_fun hΘ a)) hψ ⟨y', ry.1⟩
      ⟨hu, hfin u hu, h3.trans (le_max_right _ _)⟩
    have hq := artin_galois_prop_lem_342 (ℂ⟮y, z⟯).val (hD ℂ ℂ⟮y, z⟯ y' z' (ψ u) ry
      ⟨separable_eq_lem_16.1, separable_eq_lem_16.2.1, separable_eq_lem_16.2.2.trans (le_max_left _ _)⟩ finrank_exists_lem_34)
    rw [show (ℂ⟮y, z⟯).val y' = y from rfl, show (ℂ⟮y, z⟯).val z' = z from rfl,
      show (ℂ⟮y, z⟯).val (ψ u) = Θ u from rfl] at hq
    simp only
    refine ⟨u0, hq, ?_⟩
    rw [chain F K ℂ σ Θ τ u d hΘ h1, map_mul, map_pow, map_div₀, mul_assoc, ← mul_pow]
    congr 2
    field_simp
  · intro χ hχ
    obtain ⟨x, hx, h⟩ := core_arithmetic_prop_of_prime_lem_8 ⟨χ, RingHom.ext fun a => hχ _ _ (RingHom.congr_fun hΘ a)⟩
    exact ⟨_, Finset.mem_image_of_mem _ hx, h⟩

end Arithmetic2.SmoothCurve.ArtinGaloisNs2378
