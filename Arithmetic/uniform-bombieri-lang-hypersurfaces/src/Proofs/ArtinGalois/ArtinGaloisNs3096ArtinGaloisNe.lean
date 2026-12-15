module
public import Proofs.ArtinGalois.ArtinGaloisNs3096PrimePrime

@[expose] public section

noncomputable section
namespace Arithmetic2.V.ArtinGaloisNs3096
open MvPolynomial
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80)

theorem artin_galois_ne_zero_lem_654 {K : Type} [Field K] [DecidableEq K] (E : Finset K) (hE : ∀ y ∈ E, y ≠ 0) :
    ∃ F : Finset K, E ⊆ F ∧ (∀ y ∈ F, y ≠ 0) ∧ ∀ y ∈ F, y⁻¹ ∈ F := by
  refine ⟨E ∪ E.image (·⁻¹), Finset.subset_union_left, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_union.1 hy with h | h
    · exact hE y h
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
      exact inv_ne_zero (hE z hz)
  · intro y hy
    rcases Finset.mem_union.1 hy with h | h
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
      rw [inv_inv]
      exact Finset.mem_union_left _ hz

theorem artin_galois_eq_lem_280 {K : Type} [Field K] {L L' a b n m : K} (hL : L ≠ 0) (hL' : L' ≠ 0) (hn : n ≠ 0)
    (hm : m ≠ 0) (h : L' * a * n = -(L * b * m)) : L⁻¹ * a * m⁻¹ = -(L'⁻¹ * b * n⁻¹) := by
  have val_fld_5668 : L * L⁻¹ = 1 := mul_inv_cancel₀ hL
  have h_step_hyp_32438 : L' * L'⁻¹ = 1 := mul_inv_cancel₀ hL'
  have hn1 : n * n⁻¹ = 1 := mul_inv_cancel₀ hn
  have hm1 : m * m⁻¹ = 1 := mul_inv_cancel₀ hm
  linear_combination (L⁻¹ * L'⁻¹ * n⁻¹ * m⁻¹) * h - (L⁻¹ * a * m⁻¹) * h_step_hyp_32438 - (L⁻¹ * a * m⁻¹ * L' * L'⁻¹) * hn1 -
    (L'⁻¹ * b * n⁻¹) * val_fld_5668 - (L'⁻¹ * b * n⁻¹ * L * L⁻¹) * hm1

theorem polynomial_rings_eq_of_mvpoly_poly_lem_400 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (p : MvPolynomial (γ ⊕ ι) ℤ) :
    abelianHeightsDef_36 c x p = aeval (Sum.elim c x) p := by
  rw [aeval_def, algebraMap_int_eq]
  rfl

theorem artin_galois_eq_lem_2308 : ArtinGaloisNs198 := by
  intro finite generator free cover identities exchange tree X hs γ c hκ B _ ξ hξ
  classical
  obtain ⟨B', _, η, root, par, rk, pos, witt_subspace_prop_of_mvpoly_poly_lem_138, hT, hη, hrk, core_arithmetic_exists_lem_630, h_step_hyp_34904⟩ := tree X hs B ξ hξ
  obtain ⟨ϑ, W, h_step_hyp_59764, hW, hW', artin_galois_exists_of_submodule_matrix_lem, hgen⟩ := generator X.K γ (Fin X.s) c X.T (finite X γ c hκ)
  have hex : ∀ β, ∃ (P : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ) (n m : X.K), n ≠ 0 ∧ m ≠ 0 ∧ (β ≠ root →
      abelianHeightsDef_36 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) P = 0 ∧
      abelianHeightsDef_36 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) (pderiv (.inr none) P) = n ∧
      abelianHeightsDef_36 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) (pderiv (.inr (some (pos β))) P) = m ∧
      abelianHeightsDef_608 X.D (η (par β)) * η (par β) (pos β) * n = -(abelianHeightsDef_608 X.D (η β) * η β (pos β) * m)) := by
    intro β
    by_cases h : β = root
    · exact ⟨0, 1, 1, one_ne_zero, one_ne_zero, fun h' => absurd h h'⟩
    · obtain ⟨P, h0, h1, h2, h3⟩ :=
        exchange X γ c hκ (η β) (η (par β)) (pos β) (hη β).1 (hη (par β)).1 (core_arithmetic_exists_lem_630 β h).2
      exact ⟨P, _, _, h1, h2, fun _ => ⟨h0, rfl, rfl, h3⟩⟩
  choose P du h_step_hyp_4438 h_step_hyp_31706 h_step_hyp_35884 hP using hex
  obtain ⟨a₀, h_ne_zero_hyp_1068, ha₀, ha₀', hsub⟩ : ∃ a₀ h_ne_zero_hyp_1068 : X.K, a₀ ≠ 0 ∧ h_ne_zero_hyp_1068 ≠ 0 ∧ a₀ - h_ne_zero_hyp_1068 = ϑ := by
    by_cases h : ϑ = 0
    · exact ⟨1, 1, one_ne_zero, one_ne_zero, by rw [h, sub_self]⟩
    · exact ⟨2 * ϑ, ϑ, mul_ne_zero two_ne_zero h, h, by ring⟩
  obtain ⟨F₀, hEF, h_step_hyp_62684, h_step_hyp_7222⟩ := artin_galois_ne_zero_lem_654
    ((Finset.univ.image fun p : B' × Fin X.s => η p.1 p.2) ∪ Finset.univ.image (fun β => abelianHeightsDef_608 X.D (η β)) ∪
      Finset.univ.image du ∪ Finset.univ.image h_step_hyp_4438 ∪ {mvpolyPolyDef_1352 c X.T ϑ (Polynomial.derivative W), a₀, h_ne_zero_hyp_1068}) (by
      intro y hy
      rcases Finset.mem_union.1 hy with hy | hy
      · rcases Finset.mem_union.1 hy with hy | hy
        · rcases Finset.mem_union.1 hy with hy | hy
          · rcases Finset.mem_union.1 hy with hy | hy
            · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hy
              exact (hη p.1).2.1 p.2
            · obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 hy
              exact (hη β).1
          · obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 hy
            exact h_step_hyp_31706 β
        · obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 hy
          exact h_step_hyp_35884 β
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact hW'
        · exact ha₀
        · exact ha₀')
  have h_mem_hyp_2312 : ∀ β i, η β i ∈ F₀ := fun β i => hEF (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (β, i)))))))
  have h_step_hyp_51392 : ∀ β, (abelianHeightsDef_608 X.D (η β))⁻¹ ∈ F₀ := fun β => h_step_hyp_7222 _ (hEF (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ β)))))))
  have h_step_hyp_14126 : ∀ β, (du β)⁻¹ ∈ F₀ := fun β => h_step_hyp_7222 _ (hEF (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ β))))))
  have h_step_hyp_24282 : ∀ β, (h_step_hyp_4438 β)⁻¹ ∈ F₀ := fun β => h_step_hyp_7222 _ (hEF (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ β)))))
  have h_poly_deriv_mem_hyp : (mvpolyPolyDef_1352 c X.T ϑ (Polynomial.derivative W))⁻¹ ∈ F₀ :=
    h_step_hyp_7222 _ (hEF (Finset.mem_union_right _ (Finset.mem_insert_self _ _)))
  have h_mem_hyp_3114 : a₀ ∈ F₀ :=
    hEF (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have h_mem_hyp_1122 : h_ne_zero_hyp_1068 ∈ F₀ :=
    hEF (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
  choose q num hq hnum using hgen
  have h_step_hyp_46576 : ∀ p r, mvpolyPolyDef_1352 c X.T ϑ (p * Polynomial.C r) = mvpolyPolyDef_1352 c X.T ϑ p * abelianHeightsDef_36 c X.T r := fun p r => by
    simp only [mvpolyPolyDef_1352, Polynomial.eval₂_mul, Polynomial.eval₂_C]
  obtain ⟨dl, h_step_hyp_31108, h_step_hyp_4116⟩ : ∃ dl : MvPolynomial (γ ⊕ Fin X.s) ℤ, abelianHeightsDef_36 c X.T dl ≠ 0 ∧
      ∀ f : {y // y ∈ F₀}, ∃ p, abelianHeightsDef_36 c X.T dl * f.1 = mvpolyPolyDef_1352 c X.T ϑ p := by
    refine ⟨∏ g : {y // y ∈ F₀}, q g.1, ?_, fun f => ⟨num f.1 * Polynomial.C (∏ g ∈ Finset.univ.erase f, q g.1), ?_⟩⟩
    · rw [map_prod]
      exact Finset.prod_ne_zero_iff.2 fun g _ => hq g.1
    · rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ f), h_step_hyp_46576, ← hnum, map_prod]
      ring
  have hcases : ∀ y ∈ F₀ ∪ {abelianHeightsDef_36 c X.T dl, (abelianHeightsDef_36 c X.T dl)⁻¹},
      y ∈ F₀ ∨ y = abelianHeightsDef_36 c X.T dl ∨ y = (abelianHeightsDef_36 c X.T dl)⁻¹ := fun y hy =>
    (Finset.mem_union.1 hy).imp_right fun h => (Finset.mem_insert.1 h).imp_right Finset.mem_singleton.1
  obtain ⟨F, h_mem_hyp_2550, h_step_hyp_15900, h_mem_hyp_482, hF0, h_cont_hyp_136⟩ : ∃ F : Finset X.K, (∀ y ∈ F₀, y ∈ F) ∧
      (abelianHeightsDef_36 c X.T dl)⁻¹ ∈ F ∧ (∀ y ∈ F, y ∈ F₀ ∨ y = abelianHeightsDef_36 c X.T dl ∨ y = (abelianHeightsDef_36 c X.T dl)⁻¹) ∧
      (∀ y ∈ F, y ≠ 0) ∧ ∀ y ∈ F, y⁻¹ ∈ F := by
    refine ⟨F₀ ∪ {abelianHeightsDef_36 c X.T dl, (abelianHeightsDef_36 c X.T dl)⁻¹}, fun y hy => Finset.mem_union_left _ hy,
      Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hcases, ?_, ?_⟩
    · intro y hy
      rcases hcases y hy with h | rfl | rfl
      · exact h_step_hyp_62684 y h
      · exact h_step_hyp_31108
      · exact inv_ne_zero h_step_hyp_31108
    · intro y hy
      rcases hcases y hy with h | rfl | rfl
      · exact Finset.mem_union_left _ (h_step_hyp_7222 y h)
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · rw [inv_inv]
        exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  have h_le_hyp_4608 : ∀ f : {y // y ∈ F}, ∃ p, abelianHeightsDef_36 c X.T dl * f.1 = mvpolyPolyDef_1352 c X.T ϑ p := by
    intro f
    rcases h_mem_hyp_482 f.1 f.2 with h | h | h
    · obtain ⟨p, hp⟩ := h_step_hyp_4116 ⟨f.1, h⟩
      exact ⟨p, hp⟩
    · refine ⟨Polynomial.C (dl * dl), ?_⟩
      rw [h]
      show _ = Polynomial.eval₂ (abelianHeightsDef_36 c X.T) ϑ (Polynomial.C (dl * dl))
      rw [Polynomial.eval₂_C, map_mul]
    · refine ⟨1, ?_⟩
      rw [h, mul_inv_cancel₀ h_step_hyp_31108]
      simp only [mvpolyPolyDef_1352, Polynomial.eval₂_one]
  choose el h_le_hyp_4608 using h_le_hyp_4608
  let 𝓜 : ArtinGaloisNs80 γ X.s {y // y ∈ F} B' :=
    { dl := dl
      W := W
      el := el
      mp := fun _ => Polynomial.X
      inv := fun f => ⟨f.1⁻¹, h_cont_hyp_136 f.1 f.2⟩
      fr := fun β i => ⟨η β i, h_mem_hyp_2550 _ (h_mem_hyp_2312 β i)⟩
      root := root
      par := par
      rk := rk
      pos := pos
      P := P
      u := fun β => ⟨(du β)⁻¹, h_mem_hyp_2550 _ (h_step_hyp_14126 β)⟩
      u' := fun β => ⟨(h_step_hyp_4438 β)⁻¹, h_mem_hyp_2550 _ (h_step_hyp_24282 β)⟩
      absDef_232 := fun β => ⟨(abelianHeightsDef_608 X.D (η β))⁻¹, h_mem_hyp_2550 _ (h_step_hyp_51392 β)⟩
      monic := ⟨h_step_hyp_59764, fun _ => Polynomial.monic_X⟩
      finrank_le_lem_280 := fun β => (hη β).2.2
      nat_deg_prop_of_poly_coeff_lem_2 := hrk
      step := fun β h => ⟨(core_arithmetic_exists_lem_630 β h).1, fun i hi => Subtype.ext ((core_arithmetic_exists_lem_630 β h).2 i hi)⟩ }
  let e : {y // y ∈ F} := ⟨_, h_mem_hyp_2550 _ h_poly_deriv_mem_hyp⟩
  have coreArithmeticDef_2274 : ArtinGaloisHelpersNs 𝓜 e c X.T ϑ Subtype.val := by
    refine ⟨inv_mul_cancel₀ hW', fun f => mul_inv_cancel₀ (hF0 f.1 f.2), fun i => congrFun witt_subspace_prop_of_mvpoly_poly_lem_138 i, ?_, ?_⟩
    · show (abelianHeightsDef_608 X.D (η root))⁻¹ = ∏ i, X.T i
      rw [witt_subspace_prop_of_mvpoly_poly_lem_138]
      exact inv_eq_of_mul_eq_one_right hT
    · intro β hβ
      obtain ⟨h0, h1, h2, h3⟩ := hP β hβ
      refine ⟨h0, ?_, ?_, artin_galois_eq_lem_280 (hη β).1 (hη (par β)).1 (h_step_hyp_31706 β) (h_step_hyp_35884 β) h3⟩
      · show (du β)⁻¹ * abelianHeightsDef_36 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr none) (P β)) = 1
        rw [h1]
        exact inv_mul_cancel₀ (h_step_hyp_31706 β)
      · show (h_step_hyp_4438 β)⁻¹ * abelianHeightsDef_36 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr (some (pos β))) (P β)) = 1
        rw [h2]
        exact inv_mul_cancel₀ (h_step_hyp_35884 β)
  have h_mem_hyp_1262 : ∀ g, c g ∈ X.κ := fun g => by
    rw [hκ]
    exact IntermediateField.subset_adjoin ℚ _ ⟨g, rfl⟩
  have hspec : ∀ (S : Type) [CommRing S] (c' : γ → S) (T' : Fin X.s → S) (Θ : S) (v' : {y // y ∈ F} → S),
      MatrixLinearNs402 (primePrimeDef c) c' → IsUnit (abelianHeightsDef_36 c' T' 𝓜.dl) → mvpolyPolyDef_1352 c' T' Θ 𝓜.W = 0 →
      (∀ f, abelianHeightsDef_36 c' T' 𝓜.dl * v' f = mvpolyPolyDef_1352 c' T' Θ (𝓜.el f)) →
      MatrixLinearNs402 (primePrimeDef (mvpolyPolyDef_278 c X.T ϑ Subtype.val)) (mvpolyPolyDef_278 c' T' Θ v') :=
    fun S _ c' T' Θ v' hc' hunit hΘ hv' => cover X.K S γ (Fin X.s) {y // y ∈ F} 𝓜.dl W 𝓜.el c X.T ϑ Subtype.val c'
      T' Θ v' h_step_hyp_59764 artin_galois_exists_of_submodule_matrix_lem hW h_le_hyp_4608 (free X.K X.κ γ (Fin X.s) c X.T h_mem_hyp_1262 X.basis.1 S c' T' hc') hunit hΘ hv'
  let polynomialRingsDef_692 : {y // y ∈ F} := ⟨a₀, h_mem_hyp_2550 _ h_mem_hyp_3114⟩
  let sa' : {y // y ∈ F} := ⟨h_ne_zero_hyp_1068, h_mem_hyp_2550 _ h_mem_hyp_1122⟩
  let artin_galois_le_lem_2234 : {y // y ∈ F} := ⟨(abelianHeightsDef_36 c X.T dl)⁻¹, h_step_hyp_15900⟩
  refine ⟨{y // y ∈ F}, B', inferInstance, inferInstance, 𝓜, ϑ, Subtype.val, ?_, ?_, h_step_hyp_31108, hW, h_le_hyp_4608, ?_, ?_⟩
  · intro S _ c' T' Θ v' hc' hunit hΘ hv'
    have hS := identities X.K S γ {y // y ∈ F} B' X.s 𝓜 e c X.T ϑ Subtype.val c' T' Θ v'
      (hspec S c' T' Θ v' hc' hunit hΘ hv') coreArithmeticDef_2274
    exact ⟨⟨⟨_, _, (mul_comm _ _).trans hS.1, hS.1⟩, rfl⟩, hS.2⟩
  · refine ⟨polynomialRingsDef_692, sa', artin_galois_le_lem_2234, e, ?_⟩
    intro S _ c' T' Θ v' hc' hunit hΘ hv'
    have h_exists_hyp_278 := hspec S c' T' Θ v' hc' hunit hΘ hv'
    have h1 := h_exists_hyp_278 (MvPolynomial.X (Sum.inr (some polynomialRingsDef_692)) - MvPolynomial.X (Sum.inr (some sa')) - MvPolynomial.X (Sum.inr none)) (by
      simp only [primePrimeDef, RingHom.mem_ker, map_sub, aeval_X, mvpolyPolyDef_278, Sum.elim_inr, Option.elim_some,
        Option.elim_none]
      exact sub_eq_zero.2 hsub)
    have h2 := h_exists_hyp_278 (MvPolynomial.X (Sum.inr (some artin_galois_le_lem_2234)) *
        rename (Sum.inl : γ ⊕ Fin X.s → (γ ⊕ Fin X.s) ⊕ Option {y // y ∈ F}) 𝓜.dl - 1) (by
      simp only [primePrimeDef, RingHom.mem_ker, map_sub, map_mul, map_one, aeval_X, aeval_rename, mvpolyPolyDef_278,
        Sum.elim_inr, Sum.elim_comp_inl, Option.elim_some, ← polynomial_rings_eq_of_mvpoly_poly_lem_400]
      exact sub_eq_zero.2 (inv_mul_cancel₀ h_step_hyp_31108))
    simp only [map_sub, map_mul, map_one, aeval_X, aeval_rename, mvpolyPolyDef_278, Sum.elim_inr, Sum.elim_comp_inl,
      Option.elim_some, Option.elim_none, ← polynomial_rings_eq_of_mvpoly_poly_lem_400] at h1 h2
    exact ⟨sub_eq_zero.1 h1, sub_eq_zero.1 h2,
      (identities X.K S γ {y // y ∈ F} B' X.s 𝓜 e c X.T ϑ Subtype.val c' T' Θ v' h_exists_hyp_278 coreArithmeticDef_2274).1⟩
  · intro β'
    exact inv_mul_cancel₀ (hη β').1
  · intro β
    obtain ⟨β', π, h⟩ := h_step_hyp_34904 β
    exact ⟨β', π, h⟩

end Arithmetic2.V.ArtinGaloisNs3096

