module
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly63

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs6735
open MvPolynomial
open aux_sym_5167.aux_sym_10678.Core (AuxNs400)

theorem finset_ne_zero_lem_19 {K : Type} [Field K] [DecidableEq K] (E : Finset K) (hE : ∀ y ∈ E, y ≠ 0) :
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

theorem aux_eq_lem_555 {K : Type} [Field K] {L L' a b n m : K} (hL : L ≠ 0) (hL' : L' ≠ 0) (hn : n ≠ 0)
    (hm : m ≠ 0) (h : L' * a * n = -(L * b * m)) : L⁻¹ * a * m⁻¹ = -(L'⁻¹ * b * n⁻¹) := by
  have aux_sym_9303 : L * L⁻¹ = 1 := mul_inv_cancel₀ hL
  have h_step_28592 : L' * L'⁻¹ = 1 := mul_inv_cancel₀ hL'
  have hn1 : n * n⁻¹ = 1 := mul_inv_cancel₀ hn
  have hm1 : m * m⁻¹ = 1 := mul_inv_cancel₀ hm
  linear_combination (L⁻¹ * L'⁻¹ * n⁻¹ * m⁻¹) * h - (L⁻¹ * a * m⁻¹) * h_step_28592 - (L⁻¹ * a * m⁻¹ * L' * L'⁻¹) * hn1 -
    (L'⁻¹ * b * n⁻¹) * aux_sym_9303 - (L'⁻¹ * b * n⁻¹ * L * L⁻¹) * hm1

theorem aeval_eq_of_mvpoly_lem_60 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (p : MvPolynomial (γ ⊕ ι) ℤ) :
    aux_sym_636 c x p = aeval (Sum.elim c x) p := by
  rw [aeval_def, algebraMap_int_eq]
  rfl

theorem aux_sym_2647 : AuxNs691 := by
  intro finite generator free cover identities exchange tree X hs γ c hκ B _ ξ hξ
  classical
  obtain ⟨B', _, η, root, par, rk, pos, aux_sym_5102, hT, hη, hrk, aux_sym_5024, h_step_30771⟩ := tree X hs B ξ hξ
  obtain ⟨ϑ, W, h_step_52881, hW, hW', aux_sym_2099, hgen⟩ := generator X.K γ (Fin X.s) c X.T (finite X γ c hκ)
  have hex : ∀ β, ∃ (P : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ) (n m : X.K), n ≠ 0 ∧ m ≠ 0 ∧ (β ≠ root →
      aux_sym_636 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) P = 0 ∧
      aux_sym_636 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) (pderiv (.inr none) P) = n ∧
      aux_sym_636 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) (pderiv (.inr (some (pos β))) P) = m ∧
      aux_sym_7846 X.D (η (par β)) * η (par β) (pos β) * n = -(aux_sym_7846 X.D (η β) * η β (pos β) * m)) := by
    intro β
    by_cases h : β = root
    · exact ⟨0, 1, 1, one_ne_zero, one_ne_zero, fun h' => absurd h h'⟩
    · obtain ⟨P, h0, h1, h2, h3⟩ :=
        exchange X γ c hκ (η β) (η (par β)) (pos β) (hη β).1 (hη (par β)).1 (aux_sym_5024 β h).2
      exact ⟨P, _, _, h1, h2, fun _ => ⟨h0, rfl, rfl, h3⟩⟩
  choose P du h_step_3897 h_step_27959 h_step_31662 hP using hex
  obtain ⟨a₀, h_step_29319, ha₀, ha₀', hsub⟩ : ∃ a₀ h_step_29319 : X.K, a₀ ≠ 0 ∧ h_step_29319 ≠ 0 ∧ a₀ - h_step_29319 = ϑ := by
    by_cases h : ϑ = 0
    · exact ⟨1, 1, one_ne_zero, one_ne_zero, by rw [h, sub_self]⟩
    · exact ⟨2 * ϑ, ϑ, mul_ne_zero two_ne_zero h, h, by ring⟩
  obtain ⟨F₀, hEF, h_step_55494, h_step_6330⟩ := finset_ne_zero_lem_19
    ((Finset.univ.image fun p : B' × Fin X.s => η p.1 p.2) ∪ Finset.univ.image (fun β => aux_sym_7846 X.D (η β)) ∪
      Finset.univ.image du ∪ Finset.univ.image h_step_3897 ∪ {mvpolyPolyEvalDef_14 c X.T ϑ (Polynomial.derivative W), a₀, h_step_29319}) (by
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
            exact h_step_27959 β
        · obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 hy
          exact h_step_31662 β
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact hW'
        · exact ha₀
        · exact ha₀')
  have h_step_30058 : ∀ β i, η β i ∈ F₀ := fun β i => hEF (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (β, i)))))))
  have h_step_45520 : ∀ β, (aux_sym_7846 X.D (η β))⁻¹ ∈ F₀ := fun β => h_step_6330 _ (hEF (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ β)))))))
  have h_step_12453 : ∀ β, (du β)⁻¹ ∈ F₀ := fun β => h_step_6330 _ (hEF (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ β))))))
  have h_step_21513 : ∀ β, (h_step_3897 β)⁻¹ ∈ F₀ := fun β => h_step_6330 _ (hEF (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ β)))))
  have h_step_2507 : (mvpolyPolyEvalDef_14 c X.T ϑ (Polynomial.derivative W))⁻¹ ∈ F₀ :=
    h_step_6330 _ (hEF (Finset.mem_union_right _ (Finset.mem_insert_self _ _)))
  have h_step_40296 : a₀ ∈ F₀ :=
    hEF (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have h_step_14041 : h_step_29319 ∈ F₀ :=
    hEF (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
  choose q num hq hnum using hgen
  have h_step_41146 : ∀ p r, mvpolyPolyEvalDef_14 c X.T ϑ (p * Polynomial.C r) = mvpolyPolyEvalDef_14 c X.T ϑ p * aux_sym_636 c X.T r := fun p r => by
    simp only [mvpolyPolyEvalDef_14, Polynomial.eval₂_mul, Polynomial.eval₂_C]
  obtain ⟨dl, h_step_27451, h_step_3626⟩ : ∃ dl : MvPolynomial (γ ⊕ Fin X.s) ℤ, aux_sym_636 c X.T dl ≠ 0 ∧
      ∀ f : {y // y ∈ F₀}, ∃ p, aux_sym_636 c X.T dl * f.1 = mvpolyPolyEvalDef_14 c X.T ϑ p := by
    refine ⟨∏ g : {y // y ∈ F₀}, q g.1, ?_, fun f => ⟨num f.1 * Polynomial.C (∏ g ∈ Finset.univ.erase f, q g.1), ?_⟩⟩
    · rw [map_prod]
      exact Finset.prod_ne_zero_iff.2 fun g _ => hq g.1
    · rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ f), h_step_41146, ← hnum, map_prod]
      ring
  have hcases : ∀ y ∈ F₀ ∪ {aux_sym_636 c X.T dl, (aux_sym_636 c X.T dl)⁻¹},
      y ∈ F₀ ∨ y = aux_sym_636 c X.T dl ∨ y = (aux_sym_636 c X.T dl)⁻¹ := fun y hy =>
    (Finset.mem_union.1 hy).imp_right fun h => (Finset.mem_insert.1 h).imp_right Finset.mem_singleton.1
  obtain ⟨F, h_step_32963, h_step_14022, h_step_5725, hF0, h_step_29100⟩ : ∃ F : Finset X.K, (∀ y ∈ F₀, y ∈ F) ∧
      (aux_sym_636 c X.T dl)⁻¹ ∈ F ∧ (∀ y ∈ F, y ∈ F₀ ∨ y = aux_sym_636 c X.T dl ∨ y = (aux_sym_636 c X.T dl)⁻¹) ∧
      (∀ y ∈ F, y ≠ 0) ∧ ∀ y ∈ F, y⁻¹ ∈ F := by
    refine ⟨F₀ ∪ {aux_sym_636 c X.T dl, (aux_sym_636 c X.T dl)⁻¹}, fun y hy => Finset.mem_union_left _ hy,
      Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hcases, ?_, ?_⟩
    · intro y hy
      rcases hcases y hy with h | rfl | rfl
      · exact h_step_55494 y h
      · exact h_step_27451
      · exact inv_ne_zero h_step_27451
    · intro y hy
      rcases hcases y hy with h | rfl | rfl
      · exact Finset.mem_union_left _ (h_step_6330 y h)
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · rw [inv_inv]
        exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  have h_step_16731 : ∀ f : {y // y ∈ F}, ∃ p, aux_sym_636 c X.T dl * f.1 = mvpolyPolyEvalDef_14 c X.T ϑ p := by
    intro f
    rcases h_step_5725 f.1 f.2 with h | h | h
    · obtain ⟨p, hp⟩ := h_step_3626 ⟨f.1, h⟩
      exact ⟨p, hp⟩
    · refine ⟨Polynomial.C (dl * dl), ?_⟩
      rw [h]
      show _ = Polynomial.eval₂ (aux_sym_636 c X.T) ϑ (Polynomial.C (dl * dl))
      rw [Polynomial.eval₂_C, map_mul]
    · refine ⟨1, ?_⟩
      rw [h, mul_inv_cancel₀ h_step_27451]
      simp only [mvpolyPolyEvalDef_14, Polynomial.eval₂_one]
  choose el h_step_16731 using h_step_16731
  let 𝓜 : AuxNs400 γ X.s {y // y ∈ F} B' :=
    { dl := dl
      W := W
      el := el
      mp := fun _ => Polynomial.X
      inv := fun f => ⟨f.1⁻¹, h_step_29100 f.1 f.2⟩
      fr := fun β i => ⟨η β i, h_step_32963 _ (h_step_30058 β i)⟩
      root := root
      par := par
      rk := rk
      pos := pos
      P := P
      u := fun β => ⟨(du β)⁻¹, h_step_32963 _ (h_step_12453 β)⟩
      u' := fun β => ⟨(h_step_3897 β)⁻¹, h_step_32963 _ (h_step_21513 β)⟩
      aux_sym_4184 := fun β => ⟨(aux_sym_7846 X.D (η β))⁻¹, h_step_32963 _ (h_step_45520 β)⟩
      monic := ⟨h_step_52881, fun _ => Polynomial.monic_X⟩
      aux_sym_8621 := fun β => (hη β).2.2
      aux_sym_10494 := hrk
      step := fun β h => ⟨(aux_sym_5024 β h).1, fun i hi => Subtype.ext ((aux_sym_5024 β h).2 i hi)⟩ }
  let e : {y // y ∈ F} := ⟨_, h_step_32963 _ h_step_2507⟩
  have aux_sym_8526 : AuxNs145 𝓜 e c X.T ϑ Subtype.val := by
    refine ⟨inv_mul_cancel₀ hW', fun f => mul_inv_cancel₀ (hF0 f.1 f.2), fun i => congrFun aux_sym_5102 i, ?_, ?_⟩
    · show (aux_sym_7846 X.D (η root))⁻¹ = ∏ i, X.T i
      rw [aux_sym_5102]
      exact inv_eq_of_mul_eq_one_right hT
    · intro β hβ
      obtain ⟨h0, h1, h2, h3⟩ := hP β hβ
      refine ⟨h0, ?_, ?_, aux_eq_lem_555 (hη β).1 (hη (par β)).1 (h_step_27959 β) (h_step_31662 β) h3⟩
      · show (du β)⁻¹ * aux_sym_636 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr none) (P β)) = 1
        rw [h1]
        exact inv_mul_cancel₀ (h_step_27959 β)
      · show (h_step_3897 β)⁻¹ * aux_sym_636 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr (some (pos β))) (P β)) = 1
        rw [h2]
        exact inv_mul_cancel₀ (h_step_31662 β)
  have h_step_15435 : ∀ g, c g ∈ X.κ := fun g => by
    rw [hκ]
    exact IntermediateField.subset_adjoin ℚ _ ⟨g, rfl⟩
  have hspec : ∀ (S : Type) [CommRing S] (c' : γ → S) (T' : Fin X.s → S) (Θ : S) (v' : {y // y ∈ F} → S),
      AuxNs1139 (aux_decl_31 c) c' → IsUnit (aux_sym_636 c' T' 𝓜.dl) → mvpolyPolyEvalDef_14 c' T' Θ 𝓜.W = 0 →
      (∀ f, aux_sym_636 c' T' 𝓜.dl * v' f = mvpolyPolyEvalDef_14 c' T' Θ (𝓜.el f)) →
      AuxNs1139 (aux_decl_31 (optionDef_25 c X.T ϑ Subtype.val)) (optionDef_25 c' T' Θ v') :=
    fun S _ c' T' Θ v' hc' hunit hΘ hv' => cover X.K S γ (Fin X.s) {y // y ∈ F} 𝓜.dl W 𝓜.el c X.T ϑ Subtype.val c'
      T' Θ v' h_step_52881 aux_sym_2099 hW h_step_16731 (free X.K X.κ γ (Fin X.s) c X.T h_step_15435 X.basis.1 S c' T' hc') hunit hΘ hv'
  let aux_sym_6198 : {y // y ∈ F} := ⟨a₀, h_step_32963 _ h_step_40296⟩
  let sa' : {y // y ∈ F} := ⟨h_step_29319, h_step_32963 _ h_step_14041⟩
  let aux_sym_6682 : {y // y ∈ F} := ⟨(aux_sym_636 c X.T dl)⁻¹, h_step_14022⟩
  refine ⟨{y // y ∈ F}, B', inferInstance, inferInstance, 𝓜, ϑ, Subtype.val, ?_, ?_, h_step_27451, hW, h_step_16731, ?_, ?_⟩
  · intro S _ c' T' Θ v' hc' hunit hΘ hv'
    have hS := identities X.K S γ {y // y ∈ F} B' X.s 𝓜 e c X.T ϑ Subtype.val c' T' Θ v'
      (hspec S c' T' Θ v' hc' hunit hΘ hv') aux_sym_8526
    exact ⟨⟨⟨_, _, (mul_comm _ _).trans hS.1, hS.1⟩, rfl⟩, hS.2⟩
  · refine ⟨aux_sym_6198, sa', aux_sym_6682, e, ?_⟩
    intro S _ c' T' Θ v' hc' hunit hΘ hv'
    have h_step_32556 := hspec S c' T' Θ v' hc' hunit hΘ hv'
    have h1 := h_step_32556 (MvPolynomial.X (Sum.inr (some aux_sym_6198)) - MvPolynomial.X (Sum.inr (some sa')) - MvPolynomial.X (Sum.inr none)) (by
      simp only [aux_decl_31, RingHom.mem_ker, map_sub, aeval_X, optionDef_25, Sum.elim_inr, Option.elim_some,
        Option.elim_none]
      exact sub_eq_zero.2 hsub)
    have h2 := h_step_32556 (MvPolynomial.X (Sum.inr (some aux_sym_6682)) *
        rename (Sum.inl : γ ⊕ Fin X.s → (γ ⊕ Fin X.s) ⊕ Option {y // y ∈ F}) 𝓜.dl - 1) (by
      simp only [aux_decl_31, RingHom.mem_ker, map_sub, map_mul, map_one, aeval_X, aeval_rename, optionDef_25,
        Sum.elim_inr, Sum.elim_comp_inl, Option.elim_some, ← aeval_eq_of_mvpoly_lem_60]
      exact sub_eq_zero.2 (inv_mul_cancel₀ h_step_27451))
    simp only [map_sub, map_mul, map_one, aeval_X, aeval_rename, optionDef_25, Sum.elim_inr, Sum.elim_comp_inl,
      Option.elim_some, Option.elim_none, ← aeval_eq_of_mvpoly_lem_60] at h1 h2
    exact ⟨sub_eq_zero.1 h1, sub_eq_zero.1 h2,
      (identities X.K S γ {y // y ∈ F} B' X.s 𝓜 e c X.T ϑ Subtype.val c' T' Θ v' h_step_32556 aux_sym_8526).1⟩
  · intro β'
    exact inv_mul_cancel₀ (hη β').1
  · intro β
    obtain ⟨β', π, h⟩ := h_step_30771 β
    exact ⟨β', π, h⟩

end aux_sym_5167.V.AuxNs6735

