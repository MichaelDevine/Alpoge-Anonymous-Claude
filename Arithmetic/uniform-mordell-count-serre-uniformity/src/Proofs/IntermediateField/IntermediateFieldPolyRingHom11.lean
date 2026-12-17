module
public import Proofs.Scheme.SchemeIntermediateFieldPolyEq2

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open Polynomial IntermediateField aux_sym_5167.V

open SchemeIntermediateFieldNs7 in
theorem aux_lem_18941 : auxDef_1598 := by
  intro aux_sym_5024 k _ _ G G' ⟨E, _, _, t, y, s, w, hG, hG'⟩
  classical
  obtain ⟨P₁, Q₁, hQ₁, ht⟩ := aux_lem_33464 (show t ∈ k⟮s, w⟯ by rw [hG'.adjoin_eq]; exact mem_top)
  obtain ⟨P₂, Q₂, hQ₂, hy⟩ := aux_lem_33464 (show y ∈ k⟮s, w⟯ by rw [hG'.adjoin_eq]; exact mem_top)
  obtain ⟨P₃, Q₃, h_step_43372, hs⟩ := aux_lem_33464 (show s ∈ k⟮t, y⟯ by rw [hG.adjoin_eq]; exact mem_top)
  obtain ⟨P₄, Q₄, h_step_37664, hw⟩ := aux_lem_33464 (show w ∈ k⟮t, y⟯ by rw [hG.adjoin_eq]; exact mem_top)
  have hl : aeval t G.leadingCoeff ≠ 0 := aeval_ne_zero_lem_27 hG.transcendental
    (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hG.natDegree_pos))
  have hl' : aeval s G'.leadingCoeff ≠ 0 := aeval_ne_zero_lem_27 hG'.transcendental
    (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hG'.natDegree_pos))
  have hd := aux_ne_zero_lem_14 hG'
  obtain ⟨Γ₂, B₂, hB₂, -, h_step_25627⟩ := aux_sym_5024 k E G' s w 0 hG'
    {t, y, s, w, (Q₃.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹,
      (Q₄.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹, (aeval t G.leadingCoeff)⁻¹,
      ((derivative G').eval₂ (aeval s : k[X] →ₐ[k] E).toRingHom w)⁻¹}
  obtain ⟨Γ₁, B₁, hB₁, -, h_step_38354⟩ := aux_sym_5024 k E G t y 0 hG
    {t, y, s, w, (Q₁.eval₂ (aeval s : k[X] →ₐ[k] E).toRingHom w)⁻¹,
      (Q₂.eval₂ (aeval s : k[X] →ₐ[k] E).toRingHom w)⁻¹, (Q₃.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹,
      (Q₄.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹, (aeval s G'.leadingCoeff)⁻¹}
  refine ⟨Γ₁ ∪ Γ₂ ∪ (polyFinsetCoeffDef_26 G ∪ polyFinsetCoeffDef_26 G' ∪ polyFinsetCoeffDef_26 (derivative G') ∪ polyFinsetCoeffDef_26 (C G.leadingCoeff) ∪
    polyFinsetCoeffDef_26 (C G'.leadingCoeff) ∪ polyFinsetCoeffDef_26 P₁ ∪ polyFinsetCoeffDef_26 Q₁ ∪ polyFinsetCoeffDef_26 P₂ ∪ polyFinsetCoeffDef_26 Q₂ ∪ polyFinsetCoeffDef_26 P₃ ∪ polyFinsetCoeffDef_26 Q₃ ∪
    polyFinsetCoeffDef_26 P₄ ∪ polyFinsetCoeffDef_26 Q₄), ?_⟩
  intro F _ aux_sym_10777 h_step_45035 K _ _ t₁ y₁ aux_sym_3024
  have hc : ∀ P : k[X][X], (∀ c ∈ polyFinsetCoeffDef_26 P, c ∈ Γ₁ ∪ Γ₂ ∪ (polyFinsetCoeffDef_26 G ∪ polyFinsetCoeffDef_26 G' ∪ polyFinsetCoeffDef_26 (derivative G') ∪
      polyFinsetCoeffDef_26 (C G.leadingCoeff) ∪ polyFinsetCoeffDef_26 (C G'.leadingCoeff) ∪ polyFinsetCoeffDef_26 P₁ ∪ polyFinsetCoeffDef_26 Q₁ ∪ polyFinsetCoeffDef_26 P₂ ∪ polyFinsetCoeffDef_26 Q₂ ∪
      polyFinsetCoeffDef_26 P₃ ∪ polyFinsetCoeffDef_26 Q₃ ∪ polyFinsetCoeffDef_26 P₄ ∪ polyFinsetCoeffDef_26 Q₄)) → ∀ i j, (P.coeff i).coeff j ∈ aux_sym_10777.A :=
    fun P hP => coeff_mem_of_poly_subring_lem_6 P fun c hc => h_step_45035.1 c (hP c hc)
  have cG := hc G (by intro c hc; simp [hc])
  have h_step_37611 := hc G' (by intro c hc; simp [hc])
  have aux_sym_10316 := hc (derivative G') (by intro c hc; simp [hc])
  have cl : ∀ j, G.leadingCoeff.coeff j ∈ aux_sym_10777.A := fun j => by
    simpa using hc (C G.leadingCoeff) (by intro c hc; simp [hc]) 0 j
  have h_step_55972 : ∀ j, G'.leadingCoeff.coeff j ∈ aux_sym_10777.A := fun j => by
    simpa using hc (C G'.leadingCoeff) (by intro c hc; simp [hc]) 0 j
  have c₁ := hc P₁ (by intro c hc; simp [hc])
  have d₁ := hc Q₁ (by intro c hc; simp [hc])
  have c₂ := hc P₂ (by intro c hc; simp [hc])
  have d₂ := hc Q₂ (by intro c hc; simp [hc])
  have c₃ := hc P₃ (by intro c hc; simp [hc])
  have d₃ := hc Q₃ (by intro c hc; simp [hc])
  have c₄ := hc P₄ (by intro c hc; simp [hc])
  have h_step_25487 := hc Q₄ (by intro c hc; simp [hc])
  obtain ⟨z, h_step_13574, h_step_27609, hzt, hzy, -⟩ := h_step_38354 K (push K aux_sym_10777) ⟨fun g hg => h_step_45035.1 g (by simp [hg]), h_step_45035.2⟩ t₁ y₁
    (by rw [alg_hom_eq_of_poly_lem_12, of_poly_lem_291]; exact aux_sym_3024.root)
    (by rw [alg_hom_eq_of_poly_lem_14, eval_map, ← aeval_def]; exact aeval_ne_zero_lem_27 aux_sym_3024.transcendental (ne_zero_of_poly_lem_34 aux_sym_10777 hB₁))
  have aux_sym_5491 : ∀ x ∈ ({t, y, s, w, (Q₁.eval₂ (aeval s : k[X] →ₐ[k] E).toRingHom w)⁻¹,
      (Q₂.eval₂ (aeval s : k[X] →ₐ[k] E).toRingHom w)⁻¹, (Q₃.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹,
      (Q₄.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹, (aeval s G'.leadingCoeff)⁻¹} : Finset E), x ∈ z.A :=
    h_step_13574.1
  set s₁ := z.val s with hs₁
  set w₁ := z.val w with hw₁
  have ev : ∀ P : k[X][X], (∀ i j, (P.coeff i).coeff j ∈ aux_sym_10777.A) → ∀ a b : E, a ∈ z.A → b ∈ z.A →
      _ := fun P hP a b ha hb => poly_alg_hom_mem_of_coeff_lem_2 h_step_27609 P hP ha hb
  have ht₁ : t₁ = (spec aux_sym_10777 P₁).eval₂ (aeval s₁ : F[X] →ₐ[F] K).toRingHom w₁ /
      (spec aux_sym_10777 Q₁).eval₂ (aeval s₁ : F[X] →ₐ[F] K).toRingHom w₁ := by
    have hQ := ev Q₁ d₁ s w (aux_sym_5491 s (by simp)) (aux_sym_5491 w (by simp))
    rw [← hzt, aux_lem_517 z (aux_sym_5491 t (by simp)) hQ.1 (aux_sym_5491 _ (by simp)) hQ₁ ht,
      (ev P₁ c₁ s w (aux_sym_5491 s (by simp)) (aux_sym_5491 w (by simp))).2, hQ.2]
  have hy₁ : y₁ = (spec aux_sym_10777 P₂).eval₂ (aeval s₁ : F[X] →ₐ[F] K).toRingHom w₁ /
      (spec aux_sym_10777 Q₂).eval₂ (aeval s₁ : F[X] →ₐ[F] K).toRingHom w₁ := by
    have hQ := ev Q₂ d₂ s w (aux_sym_5491 s (by simp)) (aux_sym_5491 w (by simp))
    rw [← hzy, aux_lem_517 z (aux_sym_5491 y (by simp)) hQ.1 (aux_sym_5491 _ (by simp)) hQ₂ hy,
      (ev P₂ c₂ s w (aux_sym_5491 s (by simp)) (aux_sym_5491 w (by simp))).2, hQ.2]
  have h_step_32839 : s₁ = (spec aux_sym_10777 P₃).eval₂ (aeval t₁ : F[X] →ₐ[F] K).toRingHom y₁ /
      (spec aux_sym_10777 Q₃).eval₂ (aeval t₁ : F[X] →ₐ[F] K).toRingHom y₁ := by
    have hQ := ev Q₃ d₃ t y (aux_sym_5491 t (by simp)) (aux_sym_5491 y (by simp))
    rw [hs₁, aux_lem_517 z (aux_sym_5491 s (by simp)) hQ.1 (aux_sym_5491 _ (by simp)) h_step_43372 hs,
      (ev P₃ c₃ t y (aux_sym_5491 t (by simp)) (aux_sym_5491 y (by simp))).2, hQ.2, hzt, hzy]
  have h_step_18120 : w₁ = (spec aux_sym_10777 P₄).eval₂ (aeval t₁ : F[X] →ₐ[F] K).toRingHom y₁ /
      (spec aux_sym_10777 Q₄).eval₂ (aeval t₁ : F[X] →ₐ[F] K).toRingHom y₁ := by
    have hQ := ev Q₄ h_step_25487 t y (aux_sym_5491 t (by simp)) (aux_sym_5491 y (by simp))
    rw [hw₁, aux_lem_517 z (aux_sym_5491 w (by simp)) hQ.1 (aux_sym_5491 _ (by simp)) h_step_37664 hw,
      (ev P₄ c₄ t y (aux_sym_5491 t (by simp)) (aux_sym_5491 y (by simp))).2, hQ.2, hzt, hzy]
  have aux_sym_5102 : (spec aux_sym_10777 G').eval₂ (aeval s₁ : F[X] →ₐ[F] K).toRingHom w₁ = 0 := by
    rw [← (ev G' h_step_37611 s w (aux_sym_5491 s (by simp)) (aux_sym_5491 w (by simp))).2, hG'.root, aux_sym_290]
  have hlc : aeval s₁ (polyCoeffSumDef_6 aux_sym_10777 G'.leadingCoeff) ≠ 0 := by
    have h := aeval_eq_of_poly_coeff_lem_5 h_step_27609 _ h_step_55972 (aux_sym_5491 s (by simp))
    rw [← h.2]
    exact aux_lem_253 z h.1 (aux_sym_5491 _ (by simp)) hl'
  have aux_sym_1276 : (spec aux_sym_10777 G').natDegree = G'.natDegree :=
    poly_eq_lem_31 aux_sym_10777 fun h => hlc (by rw [h, map_zero])
  have h_step_19062 : (spec aux_sym_10777 G').map (aeval s₁ : F[X] →ₐ[F] K).toRingHom ≠ 0 := ne_zero_of_poly_ring_hom_lem_2 aux_sym_10777 _ hlc
  have h_step_21989 : (spec aux_sym_10777 G').map (polyRingHomAevalDef_5 s₁) ≠ 0 :=
    ne_zero_of_poly_ring_hom_lem_2 aux_sym_10777 _ fun h => hlc (by rw [← aeval_eq_of_poly_lem_29, h]; rfl)
  have aux_sym_6778 : Transcendental F s₁ :=
    of_poly_alg_hom_lem_12 (spec aux_sym_10777 G') (spec aux_sym_10777 P₁) (spec aux_sym_10777 Q₁) h_step_19062 aux_sym_5102 (ht₁ ▸ aux_sym_3024.transcendental)
  have hmem : ∀ x ∈ ({s₁, w₁} : Set K), x ∈ F⟮s₁, w₁⟯ := fun x hx => subset_adjoin F _ hx
  have hadj : F⟮s₁, w₁⟯ = ⊤ := by
    refine eq_top_iff.mpr ?_
    rw [← aux_sym_3024.adjoin_eq, adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
    have h1 := hmem s₁ (by simp)
    have h2 := hmem w₁ (by simp)
    exact ⟨ht₁ ▸ div_mem (eval₂_mem h1 h2 _) (eval₂_mem h1 h2 _),
      hy₁ ▸ div_mem (eval₂_mem h1 h2 _) (eval₂_mem h1 h2 _)⟩
  have hint := aux_lem_27087 h_step_21989 aux_sym_5102
  refine ⟨s₁, w₁, aux_sym_6778, hadj, aux_sym_5102, aux_sym_1276 ▸ hG'.natDegree_pos, ?_⟩
  rw [finrank_eq_lem hadj hint]
  refine le_antisymm ?_ (poly_le_lem_72 h_step_21989 aux_sym_5102)
  let ι := algebraMap K (AlgebraicClosure K)
  have h_step_34988 : ∀ c : F, ι (algebraMap F K c) = algebraMap F (AlgebraicClosure K) c :=
    fun c => (IsScalarTower.algebraMap_apply F K (AlgebraicClosure K) c).symm
  have h_step_48926 : Transcendental F (ι s₁) := fun ⟨p, hp, h0⟩ =>
    aux_sym_6778 ⟨p, hp, ι.injective (by rw [aeval_lem ι h_step_34988, h0, map_zero])⟩
  have h_step_29874 : (aeval (ι s₁) : F[X] →ₐ[F] AlgebraicClosure K).toRingHom (polyCoeffSumDef_6 aux_sym_10777 G'.leadingCoeff) ≠ 0 := by
    change aeval (ι s₁) _ ≠ 0
    rw [← aeval_lem ι h_step_34988]
    exact (_root_.map_ne_zero ι).mpr hlc
  have h_step_10762 := natDegree_map_of_leadingCoeff_ne_zero (aeval (ι s₁) : F[X] →ₐ[F] AlgebraicClosure K).toRingHom
    (show _ ≠ 0 by rw [leadingCoeff, aux_sym_1276, coeff_eq_of_poly_lem_70]; exact h_step_29874)
  rw [← h_step_10762]
  refine (poly_le_of_eval_lem_3 (ne_zero_of_poly_ring_hom_lem_2 aux_sym_10777 _ h_step_29874)
    (Polynomial.map_ne_zero (f := ι.comp (algebraMap F⟮s₁⟯ K)) (minpoly.ne_zero hint)) fun w' hw' => ?_).trans (natDegree_map_le)
  have hw'' : (spec aux_sym_10777 G').eval₂ (aeval (ι s₁) : F[X] →ₐ[F] AlgebraicClosure K).toRingHom w' = 0 := by
    rwa [IsRoot, eval_map] at hw'
  obtain ⟨z', h_step_26286, h_step_21214, h_step_50337, h_step_5267, -⟩ := h_step_25627 (AlgebraicClosure K) (push _ aux_sym_10777)
    ⟨fun g hg => h_step_45035.1 g (by simp [hg]), h_step_45035.2⟩ (ι s₁) w' (by rw [alg_hom_eq_of_poly_lem_12, of_poly_lem_291]; exact hw'')
    (by rw [alg_hom_eq_of_poly_lem_14, eval_map, ← aeval_def]; exact aeval_ne_zero_lem_27 h_step_48926 (ne_zero_of_poly_lem_34 aux_sym_10777 hB₂))
  have h_step_15391 : ∀ x ∈ ({t, y, s, w, (Q₃.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹,
      (Q₄.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹, (aeval t G.leadingCoeff)⁻¹,
      ((derivative G').eval₂ (aeval s : k[X] →ₐ[k] E).toRingHom w)⁻¹} : Finset E), x ∈ z'.A := h_step_26286.1
  have aux_sym_6025 : ∀ P : k[X][X], (∀ i j, (P.coeff i).coeff j ∈ aux_sym_10777.A) → ∀ a b : E, a ∈ z'.A → b ∈ z'.A →
      _ := fun P hP a b ha hb => poly_alg_hom_mem_of_coeff_lem_2 h_step_21214 P hP ha hb
  set t' := z'.val t
  set y'' := z'.val y
  have h_step_44704 : (spec aux_sym_10777 G).eval₂ (aeval t' : F[X] →ₐ[F] AlgebraicClosure K).toRingHom y'' = 0 := by
    rw [← (aux_sym_6025 G cG t y (h_step_15391 t (by simp)) (h_step_15391 y (by simp))).2, hG.root, aux_sym_290]
  have hlt : aeval t' (polyCoeffSumDef_6 aux_sym_10777 G.leadingCoeff) ≠ 0 := by
    have h := aeval_eq_of_poly_coeff_lem_5 h_step_21214 _ cl (h_step_15391 t (by simp))
    rw [← h.2]
    exact aux_lem_253 z' h.1 (h_step_15391 _ (by simp)) hl
  have aux_sym_4750 : ι s₁ = (spec aux_sym_10777 P₃).eval₂ (aeval t' : F[X] →ₐ[F] AlgebraicClosure K).toRingHom y'' /
      (spec aux_sym_10777 Q₃).eval₂ (aeval t' : F[X] →ₐ[F] AlgebraicClosure K).toRingHom y'' := by
    have hQ := aux_sym_6025 Q₃ d₃ t y (h_step_15391 t (by simp)) (h_step_15391 y (by simp))
    rw [← h_step_50337, aux_lem_517 z' (h_step_15391 s (by simp)) hQ.1 (h_step_15391 _ (by simp)) h_step_43372 hs,
      (aux_sym_6025 P₃ c₃ t y (h_step_15391 t (by simp)) (h_step_15391 y (by simp))).2, hQ.2]
  have hwv : w' = (spec aux_sym_10777 P₄).eval₂ (aeval t' : F[X] →ₐ[F] AlgebraicClosure K).toRingHom y'' /
      (spec aux_sym_10777 Q₄).eval₂ (aeval t' : F[X] →ₐ[F] AlgebraicClosure K).toRingHom y'' := by
    have hQ := aux_sym_6025 Q₄ h_step_25487 t y (h_step_15391 t (by simp)) (h_step_15391 y (by simp))
    rw [← h_step_5267, aux_lem_517 z' (h_step_15391 w (by simp)) hQ.1 (h_step_15391 _ (by simp)) h_step_37664 hw,
      (aux_sym_6025 P₄ c₄ t y (h_step_15391 t (by simp)) (h_step_15391 y (by simp))).2, hQ.2]
  have ht' : Transcendental F t' :=
    of_poly_alg_hom_lem_12 (spec aux_sym_10777 G) (spec aux_sym_10777 P₃) (spec aux_sym_10777 Q₃) (ne_zero_of_poly_ring_hom_lem_2 aux_sym_10777 _ hlt) h_step_44704 (aux_sym_4750 ▸ h_step_48926)
  let φ₀ : F⟮t₁⟯ →+* AlgebraicClosure K :=
    (algebraMap F⟮t'⟯ (AlgebraicClosure K)).comp (algHomDef_66 aux_sym_3024.transcendental ht' : F⟮t₁⟯ →+* F⟮t'⟯)
  have hφ₀ : φ₀.comp (polyRingHomAevalDef_5 t₁) = (aeval t' : F[X] →ₐ[F] AlgebraicClosure K).toRingHom :=
    RingHom.ext fun p => by
      simp only [RingHom.comp_apply, φ₀, RingHom.coe_coe, eq_of_poly_lem_274]
      exact aeval_eq_of_poly_lem_29 t' p
  have hz₀ : (minpoly F⟮t₁⟯ y₁).eval₂ φ₀ y'' = 0 := eval_eq_zero_of_ring_hom_lem aux_sym_3024 φ₀ y'' (by rw [eval₂_map, hφ₀]; exact h_step_44704)
  set σ := aux_sym_383 aux_sym_3024 φ₀ y'' hz₀
  have h_step_119 : ∀ c : F, σ (algebraMap F K c) = algebraMap F (AlgebraicClosure K) c := fun c => by
    rw [IsScalarTower.algebraMap_apply F F⟮t₁⟯ K, alg_hom_eq_lem_176]
    simp [φ₀]
  have h_step_44830 : σ t₁ = t' := by
    have h1 : t₁ = algebraMap F⟮t₁⟯ K (polyRingHomAevalDef_5 t₁ X) := by simp [polyRingHomAevalDef_5]
    rw [h1, alg_hom_eq_lem_176, ← RingHom.comp_apply, hφ₀]
    simp
  have h_step_10138 : σ y₁ = y'' := eq_of_ring_hom_eval_lem aux_sym_3024 φ₀ y'' hz₀
  have h_step_34880 : σ s₁ = ι s₁ := by
    rw [aux_sym_4750, h_step_32839, map_div₀, map_eval₂ σ h_step_119, map_eval₂ σ h_step_119, h_step_44830, h_step_10138]
  have h_step_38827 : σ w₁ = w' := by
    rw [hwv, h_step_18120, map_div₀, map_eval₂ σ h_step_119, map_eval₂ σ h_step_119, h_step_44830, h_step_10138]
  refine ⟨?_, ?_⟩
  · rw [Polynomial.derivative_map, eval_map, ← eq_of_poly_coeff_lem aux_sym_10777 G' h_step_37611, ← h_step_50337, ← h_step_5267,
      ← (aux_sym_6025 (derivative G') aux_sym_10316 s w (h_step_15391 s (by simp)) (h_step_15391 w (by simp))).2]
    have h := aux_sym_6025 (derivative G') aux_sym_10316 s w (h_step_15391 s (by simp)) (h_step_15391 w (by simp))
    exact aux_lem_253 z' h.1 (h_step_15391 _ (by simp)) hd
  · have hcomp : ι.comp (algebraMap F⟮s₁⟯ K) = σ.comp (algebraMap F⟮s₁⟯ K) :=
      RingHom.ext fun c => (eq_of_ring_hom_lem_417 σ ι h_step_119 h_step_34988 h_step_34880 c.2).symm
    rw [IsRoot, eval_map, hcomp, ← h_step_38827, ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]

end AuxNs3019.AuxNs6255
