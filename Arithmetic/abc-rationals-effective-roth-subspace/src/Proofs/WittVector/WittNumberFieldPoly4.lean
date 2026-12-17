import Proofs.WittVector.WittNumberFieldMvpoly55
import Proofs.WittVector.WittPolyPrimeEqZero
import Proofs.WittVector.WittPrime2

section

noncomputable section

namespace aux_sym_4781.AuxNs4956

open NumberField Polynomial

variable {F : Type} [Field F] [NumberField F] {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ}
  {co : 𝓞 F →+ (Fin d → ℤ)}

private def polySumDef_7 (co : 𝓞 F →+ (Fin d → ℤ)) (x : 𝓞 F) : ℤ[X] :=
  ∑ a : Fin d, C (co x a) * X ^ (a : ℕ)

private theorem aeval_eq_lem_82 (hT : NumberFieldPolyFinrankStruct F d θ f Δ co) (x : 𝓞 F) :
    aeval θ (polySumDef_7 co x) = Δ * x := by
  simp [polySumDef_7, hT.aux_sym_684, zsmul_eq_mul]

private theorem aeval_eq_zero_of_poly_lem_6 (hT : NumberFieldPolyFinrankStruct F d θ f Δ co)
    {R : Type*} [CommRing R] {β : R} (hβ : aeval β f = 0) {g : ℤ[X]} (hg : aeval θ g = 0) :
    aeval β g = 0 := by
  have hf : f ≠ 1 := fun h ↦ by
    have := hT.natDegree_eq
    have : 0 < d := hT.finrank_eq ▸ Module.finrank_pos
    simp_all
  have hlt : (g %ₘ f).natDegree < d := hT.natDegree_eq ▸ natDegree_modByMonic_lt g hT.monic hf
  have hsum := aeval_eq_sum_range' hlt θ
  rw [aeval_modByMonic_eq_self_of_root hT.aeval_eq_zero, hg, Finset.sum_range] at hsum
  have hc := Fintype.linearIndependent_iff.1 hT.linearIndependent _ hsum.symm
  have hr : g %ₘ f = 0 := by
    ext n
    by_cases hn : n < d
    · simpa using hc ⟨n, hn⟩
    · simp [coeff_eq_zero_of_natDegree_lt (hlt.trans_le (not_lt.1 hn))]
  rw [← aeval_modByMonic_eq_self_of_root hβ, hr, map_zero]

private def aux_sym_10242 (hT : NumberFieldPolyFinrankStruct F d θ f Δ co) {R : Type*} [CommRing R]
    {β u : R} (hβ : aeval β f = 0) (hu : u * Δ = 1) : 𝓞 F →+* R where
  toFun x := u * aeval β (polySumDef_7 co x)
  map_one' := by
    have h := aeval_eq_zero_of_poly_lem_6 hT hβ (g := polySumDef_7 co 1 - C Δ)
      (by simp [aeval_eq_lem_82 hT])
    rw [map_sub, sub_eq_zero] at h
    simpa [h] using hu
  map_mul' x y := by
    have h := aeval_eq_zero_of_poly_lem_6 hT hβ
      (g := C Δ * polySumDef_7 co (x * y) -
        polySumDef_7 co x * polySumDef_7 co y)
      (by simp [aeval_eq_lem_82 hT]; ring)
    simp only [map_sub, map_mul, eq_intCast, map_intCast, sub_eq_zero] at h
    linear_combination (u * u) * h - u * aeval β (polySumDef_7 co (x * y)) * hu
  map_zero' := by simp [polySumDef_7]
  map_add' x y := by simp [polySumDef_7, Finset.sum_add_distrib, add_mul, mul_add]

private theorem aux_sym_9865 (hT : NumberFieldPolyFinrankStruct F d θ f Δ co)
    {R : Type*} [CommRing R] {β u : R} (hβ : aeval β f = 0) (hu : u * Δ = 1) (x : 𝓞 F) :
    Δ * aux_sym_10242 hT hβ hu x = aeval β (polySumDef_7 co x) := by
  rw [aux_sym_10242, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, ← mul_assoc,
    mul_comm (Δ : R), hu, one_mul]

private theorem eq_of_alg_hom_lem_84 (hT : NumberFieldPolyFinrankStruct F d θ f Δ co) {L : Type}
    [Field L] [Algebra ℚ L] {τ τ' : F →ₐ[ℚ] L} (h : τ θ = τ' θ) : τ = τ' := by
  have aux_sym_5944 : LinearIndependent ℤ fun a : Fin d ↦ (θ : F) ^ (a : ℕ) := by
    simpa [Function.comp_def] using hT.linearIndependent.map'
      ((Algebra.linearMap (𝓞 F) F).restrictScalars ℤ)
      (LinearMap.ker_eq_bot.2 (IsFractionRing.injective (𝓞 F) F))
  have hQ := (LinearIndependent.iff_fractionRing ℤ ℚ).1 aux_sym_5944
  have : Nonempty (Fin d) := ⟨⟨0, hT.finrank_eq ▸ Module.finrank_pos⟩⟩
  let B := basisOfLinearIndependentOfCardEqFinrank hQ (by simp [hT.finrank_eq])
  exact AlgHom.toLinearMap_injective (B.ext fun a ↦ by simp [B, h])

private theorem norm_prod_eq_of_ring_hom_lem (hT : NumberFieldPolyFinrankStruct F d θ f Δ co) {R L : Type} [CommRing R]
    [Field L] [CharZero L] [IsAlgClosed L] (ι : R →+* L) (hι : Function.Injective ι)
    {α : Fin d → R} (hα : f.map (algebraMap ℤ R) = ∏ i, (X - C (α i)))
    {σ : Fin d → (𝓞 F →+* R)} (hσ : ∀ i x, Δ * σ i x = aeval (α i) (polySumDef_7 co x))
    (x : 𝓞 F) : ∏ i, σ i x = Algebra.norm ℤ x := by
  have hf : f.map (algebraMap ℤ L) = ∏ i, (X - C (ι (α i))) := by
    rw [← RingHom.ext_int (ι.comp (algebraMap ℤ R)) (algebraMap ℤ L), ← Polynomial.map_map, hα]
    simp [Polynomial.map_prod]
  have aux_sym_5102 (τ : F →ₐ[ℚ] L) : ∃ i, τ θ = ι (α i) := by
    have h := aeval_algHom_apply (τ.toRingHom.comp (algebraMap (𝓞 F) F)).toIntAlgHom θ f
    rw [hT.aeval_eq_zero, map_zero, aeval_def, ← eval_map, hf, eval_prod,
      Finset.prod_eq_zero_iff] at h
    obtain ⟨i, -, hi⟩ := h
    exact ⟨i, by simpa [sub_eq_zero] using hi⟩
  choose Φ hΦ using aux_sym_5102
  have h_step_18790 : Function.Bijective Φ := by
    refine (Fintype.bijective_iff_injective_and_card Φ).2 ⟨fun τ τ' h ↦ ?_, ?_⟩
    · exact eq_of_alg_hom_lem_84 hT (by rw [hΦ, hΦ, h])
    · rw [AlgHom.card, hT.finrank_eq, Fintype.card_fin]
  have hΔ : (Δ : L) ≠ 0 := Int.cast_ne_zero.2 hT.ne_zero
  have hτ (τ : F →ₐ[ℚ] L) : τ x = ι (σ (Φ τ) x) := by
    apply mul_left_cancel₀ hΔ
    calc (Δ : L) * τ x = (τ.toRingHom.comp (algebraMap (𝓞 F) F)) (Δ * x) := by simp
      _ = aeval (τ θ) (polySumDef_7 co x) := by
        rw [← aeval_eq_lem_82 hT]
        exact (aeval_algHom_apply (RingHom.toIntAlgHom _) θ _).symm
      _ = ι (Δ * σ (Φ τ) x) := by
        rw [hΦ, hσ]
        exact aeval_algHom_apply ι.toIntAlgHom _ _
      _ = Δ * ι (σ (Φ τ) x) := by simp
  apply hι
  rw [map_prod, map_intCast, ← Fintype.prod_bijective Φ h_step_18790 _ _ hτ]
  exact_mod_cast (Algebra.norm_eq_prod_embeddings ℚ L (x : F)).symm.trans
    (by rw [← Algebra.coe_norm_int x]; simp)

theorem witt_ring_hom_eq_of_number_field_lem {F : Type} [Field F] [NumberField F] {d : ℕ} {θ : 𝓞 F}
    {f : Polynomial ℤ} {Δ : ℤ} {co : 𝓞 F →+ (Fin d → ℤ)} (hT : NumberFieldPolyFinrankStruct F d θ f Δ co)
    (p : ℕ) [Fact p.Prime] (hp : ¬ (p : ℤ) ∣ Δ) :
    ∃ σ : Fin d → (𝓞 F →+* WittVector p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p)),
      ∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p)) := by
  obtain ⟨A, B, hAB⟩ := hT.aux_sym_7186
  have hΔ : (Δ : aux_sym_4249.aux_sym_1256.aux_sym_7932 p) ≠ 0 := fun h ↦
    hp ((CharP.intCast_eq_zero_iff (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) p Δ).1 h)
  have hsep : ((f.map (algebraMap ℤ (WittVector p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p)))).map
      WittVector.constantCoeff).Separable := by
    have h := congrArg (map (algebraMap ℤ (aux_sym_4249.aux_sym_1256.aux_sym_7932 p))) hAB
    simp only [Polynomial.map_add, Polynomial.map_mul, ← derivative_map, eq_intCast,
      Polynomial.map_intCast] at h
    rw [Polynomial.map_map, RingHom.ext_int (WittVector.constantCoeff.comp _)
      (algebraMap ℤ (aux_sym_4249.aux_sym_1256.aux_sym_7932 p))]
    refine ⟨C (Δ : aux_sym_4249.aux_sym_1256.aux_sym_7932 p)⁻¹ * A.map (algebraMap ℤ _),
      C (Δ : aux_sym_4249.aux_sym_1256.aux_sym_7932 p)⁻¹ * B.map (algebraMap ℤ _), ?_⟩
    linear_combination C (Δ : aux_sym_4249.aux_sym_1256.aux_sym_7932 p)⁻¹ * h +
      (by rw [← C_eq_intCast, ← C_mul, inv_mul_cancel₀ hΔ, C_1] :
        C (Δ : aux_sym_4249.aux_sym_1256.aux_sym_7932 p)⁻¹ * (Δ : (aux_sym_4249.aux_sym_1256.aux_sym_7932 p)[X]) = 1)
  have aux_sym_8921 : (f.map (algebraMap ℤ (WittVector p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p)))).natDegree = d := by
    rw [hT.monic.natDegree_map, hT.natDegree_eq]
  obtain ⟨Θ, hΘ, -⟩ := aux_sym_4781.AuxNs265.witt_poly_eq_lem_4 _ (hT.monic.map _) hsep
  obtain ⟨α, hα⟩ : ∃ α : Fin d → WittVector p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p),
      f.map (algebraMap ℤ _) = ∏ i, (X - C (α i)) :=
    ⟨fun i ↦ Θ (i.cast aux_sym_8921.symm), hΘ.trans (Fintype.prod_equiv (finCongr aux_sym_8921) _ _ fun _ ↦ rfl)⟩
  have aux_sym_5102 (i : Fin d) : aeval (α i) f = 0 := by
    rw [aeval_def, ← eval_map, hα, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hu := aux_sym_4781.AuxNs265.aux_lem_16232 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) Δ hp
  have := aux_sym_4781.AuxNs265.witt_lem_2 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p)
  let K := FractionRing (WittVector p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p))
  let ι : WittVector p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) →+* AlgebraicClosure K :=
    (algebraMap K (AlgebraicClosure K)).comp (algebraMap _ K)
  have hι : Function.Injective ι :=
    (algebraMap K (AlgebraicClosure K)).injective.comp (IsFractionRing.injective _ K)
  have : CharZero (AlgebraicClosure K) := (RingHom.charZero_iff hι).1 inferInstance
  exact ⟨fun i ↦ aux_sym_10242 hT (aux_sym_5102 i) hu.val_inv_mul,
    norm_prod_eq_of_ring_hom_lem hT ι hι hα fun i ↦ aux_sym_9865 hT (aux_sym_5102 i) _⟩

end aux_sym_4781.AuxNs4956
