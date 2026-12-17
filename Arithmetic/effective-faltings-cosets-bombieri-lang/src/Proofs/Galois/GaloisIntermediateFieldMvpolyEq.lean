module
public import Proofs.Galois.GaloisIntermediateFieldNumberField31
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationIff2
public import Mathlib.FieldTheory.Galois.Infinite

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs5671
open MvPolynomial

private theorem aeval_eq_of_mvpoly_alg_hom_lem_11 {σ R A B : Type} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : σ → A) (p : MvPolynomial σ R) :
    aeval (fun l => f (x l)) p = f (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

private theorem aeval_eq_of_mvpoly_lem_114 {R T σ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : T) (x : σ → T) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have aux_sym_8921 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, aux_sym_8921]
  ring

private theorem aeval_eq_zero_of_mvpoly_lem_13 {k E L : Type} [Field k] [Field E] [Field L] [Algebra k L] [Algebra E L]
    {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : AuxNs3590 ρ} {P : ω.AuxStruct13 L}
    {x : Fin (r + 1) → L} (h : P.AuxNs346 x) {q : MvPolynomial (Fin (r + 1)) E} {e : ℕ} (hq : q.IsHomogeneous e)
    (h0 : aeval x q = 0) : aeval P.1.rep q = 0 := by
  obtain ⟨u, -, hx⟩ := AuxNs3590.AuxStruct13.AuxNs346.aux_lem_11091 h (AuxNs3590.AuxStruct13.aux_lem_21389 P)
  rw [hx, aeval_eq_of_mvpoly_lem_114 hq, h0, mul_zero]

variable (S : AuxNs1802) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]

theorem aux_lem_1235 {P : S.G.AuxStruct13 K}
    (hstab : ∀ τ : S.E ≃ₐ[S.k] S.E, ∀ p ∈ S.aux_sym_2671 P, S.aux_sym_47 τ p ∈ S.aux_sym_2671 P)
    {K₀ : Type} [Field K₀] [Algebra S.k K₀] (ι : K₀ →ₐ[S.k] K) {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K₀}
    (hξ : S.ω.auxDef_5983 o ξ) (hadj : IntermediateField.adjoin S.k (Set.range ξ) = ⊤)
    (hP : P.AuxNs346 fun l => ι (ξ l)) {c : K₀} (hc : IsAlgebraic S.k c) : c ∈ Set.range (algebraMap S.k K₀) := by
  classical
  have hc' : c ∈ IntermediateField.adjoin S.k (Set.range ξ) := hadj ▸ IntermediateField.mem_top
  obtain ⟨r₁, hr₁, s₁, hs₁, hcs⟩ := IntermediateField.mem_adjoin_iff_div.1 hc'
  rw [Algebra.adjoin_range_eq_range_aeval] at hr₁ hs₁
  obtain ⟨a, ha⟩ := hr₁
  obtain ⟨b, hb⟩ := hs₁
  replace ha : aeval ξ a = r₁ := ha
  replace hb : aeval ξ b = s₁ := hb
  by_cases hs0 : s₁ = 0
  · exact ⟨0, by rw [map_zero, hcs, hs0, div_zero]⟩
  obtain ⟨a', h_step_1312, h_step_40422⟩ := mvpoly_aeval_eq_lem_117 a o (max a.totalDegree b.totalDegree) (le_max_left _ _)
  obtain ⟨b', h_step_7572, h_step_22083⟩ := mvpoly_aeval_eq_lem_117 b o (max a.totalDegree b.totalDegree) (le_max_right _ _)
  set N := max a.totalDegree b.totalDegree
  have h_step_25038 : aeval ξ a' = r₁ := by rw [h_step_40422 K₀ ξ hξ.2.1, ha]
  have h_step_29888 : aeval ξ b' = s₁ := by rw [h_step_22083 K₀ ξ hξ.2.1, hb]
  have hint : IsIntegral S.E (ι c) := (hc.isIntegral.map ι).tower_top
  obtain ⟨β, hβ⟩ : ∃ β : S.E, algebraMap S.E K β = ι c := by
    have h := IsAlgClosed.degree_eq_one_of_irreducible S.E (minpoly.irreducible hint)
    have hq : (minpoly S.E (ι c)).leadingCoeff = 1 := minpoly.monic hint
    have hx : Polynomial.aeval (ι c) (minpoly S.E (ι c)) = 0 := minpoly.aeval _ _
    rw [Polynomial.eq_X_add_C_of_degree_eq_one h, hq, Polynomial.C_1, one_mul, Polynomial.aeval_add,
      Polynomial.aeval_X, Polynomial.aeval_C, add_eq_zero_iff_eq_neg] at hx
    exact ⟨-(minpoly S.E (ι c)).coeff 0, by rw [map_neg]; exact hx.symm⟩
  let q : MvPolynomial (Fin (S.r + 1)) S.E :=
    MvPolynomial.map (algebraMap S.k S.E) a' - C β * MvPolynomial.map (algebraMap S.k S.E) b'
  have h_step_19629 : q.IsHomogeneous N := by
    have := (isHomogeneous_C (Fin (S.r + 1)) β).mul (h_step_7572.map (algebraMap S.k S.E))
    rw [zero_add] at this
    exact (h_step_1312.map _).sub this
  have h_step_14307 : ∀ {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
      (x : Fin (S.r + 1) → L), aeval x q = aeval x a' - algebraMap S.E L β * aeval x b' := by
    intro L _ _ _ _ x
    simp only [q, map_sub, map_mul, aeval_C, MvPolynomial.aeval_map_algebraMap]
  have h_step_38416 : aeval P.1.rep q = 0 := by
    refine aeval_eq_zero_of_mvpoly_lem_13 hP h_step_19629 ?_
    rw [h_step_14307, aeval_eq_of_mvpoly_alg_hom_lem_11, aeval_eq_of_mvpoly_alg_hom_lem_11, h_step_25038, h_step_29888, hβ, hcs, ← map_mul,
      div_mul_cancel₀ _ hs0, sub_self]
  have hloc : ∀ p ∈ S.aux_sym_2671 P, ∀ x, p.AuxNs346 x → aeval x (MvPolynomial.map (algebraMap S.k S.E) a') =
      β * aeval x (MvPolynomial.map (algebraMap S.k S.E) b') := by
    intro p hp x hx
    have h1 : aeval p.1.rep q = 0 := hp q N h_step_19629 h_step_38416
    obtain ⟨u, hu, hxu⟩ := AuxNs3590.AuxStruct13.AuxNs346.aux_lem_11091 hx (AuxNs3590.AuxStruct13.aux_lem_21389 p)
    rw [hxu, aeval_eq_of_mvpoly_lem_114 h_step_19629, mul_eq_zero, or_iff_right (pow_ne_zero _ hu), h_step_14307] at h1
    rw [MvPolynomial.aeval_map_algebraMap, MvPolynomial.aeval_map_algebraMap]
    simpa [sub_eq_zero] using h1
  obtain ⟨p, aux_sym_7039, hpb⟩ : ∃ p ∈ S.aux_sym_2671 P, aeval p.1.rep b' ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have h1 := (S.aux_iff_lem_537 P P).2 (fun _ _ _ h => h) (MvPolynomial.map (algebraMap S.k S.E) b') N
      (h_step_7572.map _) fun p hp => by rw [MvPolynomial.aeval_map_algebraMap]; exact hcon p hp
    rw [MvPolynomial.aeval_map_algebraMap] at h1
    obtain ⟨u, hu, hxu⟩ := AuxNs3590.AuxStruct13.AuxNs346.aux_lem_11091 hP (AuxNs3590.AuxStruct13.aux_lem_21389 P)
    rw [hxu, aeval_eq_of_mvpoly_lem_114 h_step_7572, mul_eq_zero, or_iff_right (pow_ne_zero _ hu), aeval_eq_of_mvpoly_alg_hom_lem_11,
      h_step_29888, map_eq_zero_iff ι ι.toRingHom.injective] at h1
    exact hs0 h1
  have hfix : ∀ τ : S.E ≃ₐ[S.k] S.E, τ β = β := by
    intro τ
    have h1 := hloc p aux_sym_7039 _ (AuxNs3590.AuxStruct13.aux_lem_21389 p)
    have h2 := hloc _ (hstab τ.symm p aux_sym_7039) _
      (AuxNs3590.AuxNs4382.aux_lem_17408 S.G S.homogeneous (τ.symm : S.E →ₐ[S.k] S.E) (AuxNs3590.AuxStruct13.aux_lem_21389 p))
    rw [MvPolynomial.aeval_map_algebraMap, MvPolynomial.aeval_map_algebraMap] at h1 h2
    rw [aeval_eq_of_mvpoly_alg_hom_lem_11, aeval_eq_of_mvpoly_alg_hom_lem_11] at h2
    have h3 : aeval p.1.rep a' = τ β * aeval p.1.rep b' := by
      have h5 := congrArg τ h2
      rwa [map_mul, show ∀ z, τ ((τ.symm : S.E →ₐ[S.k] S.E) z) = z from fun z => τ.apply_symm_apply z,
        show ∀ z, τ ((τ.symm : S.E →ₐ[S.k] S.E) z) = z from fun z => τ.apply_symm_apply z] at h5
    have h4 : (τ β - β) * aeval p.1.rep b' = 0 := by rw [sub_mul, ← h3, ← h1, sub_self]
    exact sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_right hpb)
  haveI : IsGalois S.k S.E := { }
  have h_step_51655 : β ∈ (⊥ : IntermediateField S.k S.E) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup ⊥, IntermediateField.mem_fixedField_iff]
    exact fun τ _ => hfix τ
  obtain ⟨β₀, hβ₀⟩ := IntermediateField.mem_bot.1 h_step_51655
  refine ⟨β₀, ι.toRingHom.injective ?_⟩
  change ι (algebraMap S.k K₀ β₀) = ι c
  rw [AlgHom.commutes, ← hβ, ← hβ₀, ← IsScalarTower.algebraMap_apply]

end AuxNs3019.AuxNs3294.AuxNs5671
