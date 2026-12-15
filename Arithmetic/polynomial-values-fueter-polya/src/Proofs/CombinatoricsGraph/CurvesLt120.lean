module
public import Proofs.ArtinGalois.CurvesSchemesCurvesNs258
import Proofs.ArtinGalois.CoreArithmeticNs3454PolynomialRingsDvd
import Proofs.CombinatoricsGraph.CoreArithmeticNs3454DetNatDeg
import Proofs.ArtinGalois.CoreArithmeticNs3310Lt30
import Proofs.ArtinGalois.ArtinGaloisFamilyNsFamilyArtinGaloisFinite

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement

private theorem val_lt_lem_120 {F K : Type} [Field F] [Field K] [Algebra F K]
    (O : points_2 F K) {f : K} (hf : f ∈ O.1) :
    O.1.valuation (f - algebraMap F K (value_2 O f)) < 1 := by
  have e : value_2 O f = (O.2.2 f hf).choose := by simp [value_2, hf]
  rw [e]
  exact (O.2.2 f hf).choose_spec

private theorem combinatorics_graph_eq_of_val_lem {F K : Type} [Field F] [Field K] [Algebra F K]
    (O : points_2 F K) {f : K} {c : F} (hf : f ∈ O.1) (h : O.1.valuation (f - algebraMap F K c) < 1) :
    value_2 O f = c := by
  by_contra coeff_ne_zero_of_val_lem
  have e : algebraMap F K (value_2 O f - c) =
      (f - algebraMap F K c) - (f - algebraMap F K (value_2 O f)) := by rw [map_sub]; ring
  have hlt : O.1.valuation (algebraMap F K (value_2 O f - c)) < 1 := by
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h (val_lt_lem_120 O hf))
  rw [Arithmetic2.CoreArithmeticNs3454.ArtinGaloisFamilyNs.val_eq_of_prime_spectrum_lem_48 O.2.1 (sub_ne_zero.2 coeff_ne_zero_of_val_lem)]
    at hlt
  exact lt_irrefl _ hlt

private theorem combinatorics_graph_eq_zero_lem_128 {F K : Type} [Field F] [Field K] [Algebra F K]
    (O : points_2 F K) {f : K} (hf : f ∉ O.1) : value_2 O f = 0 := by
  simp [value_2, hf]

private theorem combinatorics_graph_eq_lem_4074 {k F : Type} [Field k] [Field F] (z : CoreArithmeticNs62 k F) (ι : k →+* F)
    (hz : ∀ c, z.val c = ι c) (G : k[X][X]) : spec z G = G.map (mapRingHom ι) := by
  have h1 : ∀ B : k[X], suppCoeffSumDef_12 z B = B.map ι := fun B => by
    ext n
    rw [suppCoeffSumDef_12, finsetSum_coeff, coeff_map]
    simp only [coeff_monomial, hz]
    rw [Finset.sum_ite_eq']
    split_ifs with hn
    · rfl
    · rw [notMem_support_iff.mp hn, map_zero]
  ext1 n
  rw [spec, finsetSum_coeff, coeff_map]
  simp only [coeff_monomial, h1]
  rw [Finset.sum_ite_eq']
  split_ifs with hn
  · rfl
  · rw [notMem_support_iff.mp hn, coe_mapRingHom, Polynomial.map_zero]

private theorem card_ncard_le_lem_18 {α β : Type} (f : α → β) (T : Finset β) {m : ℕ∞}
    (hm : ∀ b, (f ⁻¹' {b}).encard ≤ m) : (f ⁻¹' (T : Set β)).encard ≤ (T.card : ℕ∞) * m := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert b T hb ih =>
    rw [Finset.coe_insert, Set.insert_eq, Set.preimage_union, Finset.card_insert_of_notMem hb]
    calc (f ⁻¹' {b} ∪ f ⁻¹' (T : Set β)).encard ≤ (f ⁻¹' {b}).encard + (f ⁻¹' (T : Set β)).encard :=
          Set.encard_union_le _ _
      _ ≤ m + (T.card : ℕ∞) * m := add_le_add (hm b) ih
      _ = ((T.card + 1 : ℕ) : ℕ∞) * m := by push_cast; ring

private theorem core_arithmetic_le_lem_262 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (k x : ℕ) : x ≤ G^[k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have hx : x ≤ G x :=
      le_trans (le_trans (by omega : x ≤ x + 2) (Nat.le_self_pow (by omega) _)) (hG.2 x)
    exact le_trans hx (ih _)

private theorem matrix_linear_prop_of_poly_inj_lem (g : ℕ) : 2 * g * (1 + g + g ^ 2 * (2 * g - 1)) ≤ (g + 2) ^ (g + 2) := by
  rcases lt_or_ge g 3 with h | h
  · interval_cases g <;> norm_num
  · calc 2 * g * (1 + g + g ^ 2 * (2 * g - 1)) ≤ 2 * g * (1 + g + g ^ 2 * (2 * g)) := by
          gcongr; omega
      _ ≤ (g + 2) ^ 5 := by ring_nf; nlinarith [Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 5)]
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem combinatorics_graph_prop_lem_1492 {k K : Type} [Field k] [DecidableEq k] [Field K] [Algebra k K]
    {P : k[X][X]} {t y : K}
    (hM : IsModel P t y) : IsModel P.primPart t y := by
  have hP0 : P ≠ 0 := fun h => by simpa [h] using hM.natDegree_pos
  have hc : P.content ≠ 0 := fun h => hP0 (content_eq_zero_iff.1 h)
  have IsPolyCoeffNatDegLePred6 : P.primPart.natDegree = P.natDegree := natDegree_primPart P
  refine ⟨hM.transcendental, hM.adjoin_eq, ?_, IsPolyCoeffNatDegLePred6 ▸ hM.natDegree_pos, IsPolyCoeffNatDegLePred6 ▸ hM.natDegree_eq⟩
  have witt_subspace_prop_of_mvpoly_poly_lem_138 := hM.root
  rw [eq_C_content_mul_primPart P, eval₂_mul, eval₂_C] at witt_subspace_prop_of_mvpoly_poly_lem_138
  refine (mul_eq_zero.1 witt_subspace_prop_of_mvpoly_poly_lem_138).resolve_left fun h => hM.transcendental ⟨P.content, hc, ?_⟩
  simpa using h

private theorem combinatorics_graph_prop_lem_1362 {k : Type} [Field k] [DecidableEq k] {P : k[X][X]} {g : ℕ}
    (hP0 : P ≠ 0) (IsPolyCoeffNatDegLePred6 : DegreeLe P g) : DegreeLe P.primPart g := by
  have hc : P.content ≠ 0 := fun h => hP0 (content_eq_zero_iff.1 h)
  refine ⟨(natDegree_primPart P).symm ▸ IsPolyCoeffNatDegLePred6.1, fun i => ?_⟩
  by_cases hq : P.primPart.coeff i = 0
  · rw [hq, natDegree_zero]; exact Nat.zero_le _
  · have e : P.coeff i = P.content * P.primPart.coeff i := by
      conv_lhs => rw [eq_C_content_mul_primPart P]
      rw [coeff_C_mul]
    refine le_trans (natDegree_le_of_dvd (dvd_mul_left _ _) ?_) (e ▸ IsPolyCoeffNatDegLePred6.2 i)
    exact mul_ne_zero hc hq

theorem combinatorics_graph_eq_lem_5108 : IsArtinGaloisEqPred1556 := by
  classical
  intro zmodDef_48 matrix_linear_mem_lem_2216 hgen h_step_hyp_14074 G G' hlift F₀ F K _ _ _ _ _ _ _ P t y g hC IsPolyCoeffNatDegLePred6 hM
  set ι := algebraMap F₀ F with hι
  let z : CoreArithmeticNs62 F₀ F := ⟨⊤, ι.comp (⊤ : Subring F₀).subtype⟩
  have hz : ∀ c, z.val c = ι c := fun c => by
    simp only [CoreArithmeticNs62.val]
    split_ifs with h
    · rfl
    · exact absurd (Subring.mem_top c) h
  have h_step_hyp_50860 : ∀ Γ, IsTendstoExistsPred6 z Γ := fun Γ =>
    ⟨fun _ _ => Subring.mem_top _, fun _ => Subring.mem_top _⟩
  have hspec : spec z P = P.map (mapRingHom ι) := combinatorics_graph_eq_lem_4074 z ι hz P
  have h_ne_zero_hyp_434 : IsModel (spec z P) t y := hspec ▸ hM
  obtain ⟨K₀, _, _, t₀, y₀, hC₀, h_step_hyp_8892⟩ :
      ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra F₀ K₀) (t₀ y₀ : K₀),
        MatrixLinearNs232 F₀ K₀ ∧ IsModel P t₀ y₀ := by
    rcases matrix_linear_mem_lem_2216 F₀ P with h | ⟨Γ, hΓ⟩
    · exact h
    · exact absurd h_ne_zero_hyp_434 (hΓ F z (h_step_hyp_50860 Γ) K t y hC)
  have h_step_hyp_43076 : genus F K = genus F₀ K₀ := by
    obtain ⟨Γ, hΓ⟩ := hgen F₀ K₀ P t₀ y₀ hC₀ h_step_hyp_8892
    exact hΓ F z (h_step_hyp_50860 Γ) K t y h_ne_zero_hyp_434
  have hP0 : P ≠ 0 := fun h => by simpa [h] using h_step_hyp_8892.natDegree_pos
  set Q := P.primPart with hQ
  have h_step_hyp_5328 : IsModel Q t₀ y₀ := combinatorics_graph_prop_lem_1492 h_step_hyp_8892
  have h_step_hyp_3190 : DegreeLe Q g := combinatorics_graph_prop_lem_1362 hP0 IsPolyCoeffNatDegLePred6
  set IsMvpolyPolyDerivEqZeroPred2 := {p : F₀ × F₀ | Q.evalEval p.1 p.2 = 0 ∧ (derivative Q).evalEval p.1 p.2 = 0}
    with h_step_hyp_46270
  have h_ncard_le_hyp_4 : IsMvpolyPolyDerivEqZeroPred2.encard ≤ (g ^ 2 * (2 * g - 1) : ℕ) := by
    have := Arithmetic2.CoreArithmeticNs3454.combinatorics_graph_eq_lem_1112 F₀ K₀ Q t₀ y₀ g h_step_hyp_5328 h_step_hyp_3190 (isPrimitive_primPart P)
    exact_mod_cast this
  have h_ne_zero_hyp_500 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hP0
  set S : Set F₀ := {0} ∪ {a | P.leadingCoeff.eval a = 0} ∪ Prod.fst '' IsMvpolyPolyDerivEqZeroPred2 with hS
  have hroots : {a | P.leadingCoeff.eval a = 0}.encard ≤ g := by
    have e : {a | P.leadingCoeff.eval a = 0} = (P.leadingCoeff.roots.toFinset : Set F₀) := by
      ext a; simp [mem_roots h_ne_zero_hyp_500]
    rw [e, Set.encard_coe_eq_coe_finsetCard]
    have h1 := (Multiset.toFinset_card_le P.leadingCoeff.roots).trans (card_roots' _)
    have h2 : P.leadingCoeff.natDegree ≤ g := IsPolyCoeffNatDegLePred6.2 _
    exact_mod_cast h1.trans h2
  have h_step_hyp_61270 : S.encard ≤ (1 + g + g ^ 2 * (2 * g - 1) : ℕ) := by
    calc S.encard ≤ ({0} ∪ {a | P.leadingCoeff.eval a = 0} : Set F₀).encard +
          (Prod.fst '' IsMvpolyPolyDerivEqZeroPred2).encard :=
          Set.encard_union_le _ _
      _ ≤ (1 + g : ℕ∞) + (g ^ 2 * (2 * g - 1) : ℕ) := by
          gcongr
          · exact (Set.encard_union_le _ _).trans (by rw [Set.encard_singleton]; gcongr)
          · exact Set.encard_image_le _ _ |>.trans h_ncard_le_hyp_4
      _ = (1 + g + g ^ 2 * (2 * g - 1) : ℕ) := by push_cast; ring
  have h_finite_hyp_166 : S.Finite := Set.finite_of_encard_le_coe h_step_hyp_61270
  have log_height_abs_le_lem : (P.map (mapRingHom ι)).natDegree = P.natDegree :=
    natDegree_map_eq_of_injective (Polynomial.map_injective ι ι.injective) P
  have hfr : finrank F⟮t⟯ K = P.natDegree := by rw [← hM.natDegree_eq, log_height_abs_le_lem]
  have hfin : FiniteDimensional F⟮t⟯ K :=
    Module.finite_of_finrank_pos (by rw [hfr, ← log_height_abs_le_lem]; exact hM.natDegree_pos)
  have h_step_hyp_17176 : ∀ c : F,
      ((fun O : points_2 F K => value_2 O t) ⁻¹' {c}).encard ≤ ((2 * g : ℕ) : ℕ∞) := by
    intro c
    refine ((zmodDef_48 F K).2 t hM.transcendental hfin c).trans ?_
    have : finrank F⟮t⟯ K ≤ g := hfr ▸ IsPolyCoeffNatDegLePred6.1
    exact_mod_cast Nat.mul_le_mul_left 2 this
  set B : Set (points_2 F K) := (fun O : points_2 F K => value_2 O t) ⁻¹' (ι '' S) with hB
  have h_eq_hyp_8844 : B.encard ≤ G' g := by
    have h_prod_hyp_16 : (ι '' S).Finite := h_finite_hyp_166.image ι
    have e : ι '' S = (h_prod_hyp_16.toFinset : Set F) := (Set.Finite.coe_toFinset h_prod_hyp_16).symm
    have h1 := card_ncard_le_lem_18 (fun O : points_2 F K => value_2 O t) h_prod_hyp_16.toFinset h_step_hyp_17176
    rw [← e] at h1
    have h2 : (h_prod_hyp_16.toFinset.card : ℕ∞) ≤ (1 + g + g ^ 2 * (2 * g - 1) : ℕ) := by
      rw [← Set.encard_coe_eq_coe_finsetCard, ← e]
      exact (Set.encard_image_le _ _).trans h_step_hyp_61270
    have h3 : 2 * g * (1 + g + g ^ 2 * (2 * g - 1)) ≤ G' g :=
      (matrix_linear_prop_of_poly_inj_lem g).trans ((hlift.1.2 g).trans ((core_arithmetic_le_lem_262 hlift.1 98 (G g)).trans
        (by rw [← Function.iterate_succ_apply]; exact hlift.2 g)))
    calc B.encard ≤ (h_prod_hyp_16.toFinset.card : ℕ∞) * ((2 * g : ℕ) : ℕ∞) := h1
      _ ≤ ((1 + g + g ^ 2 * (2 * g - 1) : ℕ) : ℕ∞) * ((2 * g : ℕ) : ℕ∞) := by gcongr
      _ = ((2 * g * (1 + g + g ^ 2 * (2 * g - 1)) : ℕ) : ℕ∞) := by push_cast; ring
      _ ≤ G' g := by exact_mod_cast h3
  refine ⟨K₀, inferInstance, inferInstance, t₀, y₀, B, hC₀, h_step_hyp_8892, h_step_hyp_43076.symm, h_eq_hyp_8844, ?_, ?_⟩
  · intro P' t' y' hM'
    obtain ⟨Γ, hΓ⟩ := h_step_hyp_14074 F₀ P P' ⟨K₀, inferInstance, inferInstance, t₀, y₀, t', y', h_step_hyp_8892, hM'⟩
    obtain ⟨t'', y'', h⟩ := hΓ F z (h_step_hyp_50860 Γ) K t y h_ne_zero_hyp_434
    exact ⟨t'', y'', combinatorics_graph_eq_lem_4074 z ι hz P' ▸ h⟩
  · intro O hO a b ha hb
    have h_step_hyp_38104 : ∀ c ∈ S, value_2 O t = ι c → False := fun c hc he => hO ⟨c, hc, he.symm⟩
    have ht : t ∈ O.1 := by
      by_contra h
      exact h_step_hyp_38104 0 (by simp [hS]) (by rw [combinatorics_graph_eq_zero_lem_128 O h, map_zero])
    have hlc : P.leadingCoeff.eval a ≠ 0 := fun h => h_step_hyp_38104 a (by simp [hS, h]) ha.symm
    have core_arithmetic_prop_lem_2528 : O.1.valuation (t - algebraMap F K (ι a)) < 1 := by
      rw [ha]; exact val_lt_lem_120 O ht
    have h_step_hyp_47482 : ∀ c : F₀,
        (P.map (mapRingHom ι)).leadingCoeff.eval (ι c) = ι (P.leadingCoeff.eval c) := by
      intro c
      rw [leadingCoeff_map_of_injective (Polynomial.map_injective ι ι.injective), coe_mapRingHom,
        eval_map, eval₂_at_apply]
    have hy : y ∈ O.1 := by
      by_contra h
      have := Arithmetic2.CoreArithmeticNs3454.CoreArithmeticNs3310.ArtinGaloisNs2510.artin_galois_eq_zero_of_val_lem_2 O.2 hM.root ht h core_arithmetic_prop_lem_2528
      rw [h_step_hyp_47482, map_eq_zero] at this
      exact hlc this
    have hyb : O.1.valuation (y - algebraMap F K (ι b)) < 1 := by
      rw [hb]; exact val_lt_lem_120 O hy
    have h_eq_hyp_8766 : P.evalEval a b = 0 := by
      have := Arithmetic2.CoreArithmeticNs3454.CoreArithmeticNs3310.ArtinGaloisNs2510.artin_galois_eq_zero_lem_566 O.2 hM.root ht hy core_arithmetic_prop_lem_2528 hyb
      rwa [map_mapRingHom_evalEval, map_eq_zero] at this
    have hcont : P.content.eval a ≠ 0 := by
      intro h
      apply hlc
      rw [eq_C_content_mul_primPart P, leadingCoeff_mul, leadingCoeff_C, eval_mul, h, zero_mul]
    have h_step_hyp_35454 : Q.evalEval a b = 0 := by
      rw [eq_C_content_mul_primPart P, evalEval_mul, evalEval_C] at h_eq_hyp_8766
      exact (mul_eq_zero.1 h_eq_hyp_8766).resolve_left hcont
    have h_deriv_ne_zero_hyp : (derivative Q).evalEval a b ≠ 0 := fun h =>
      h_step_hyp_38104 a (Or.inr ⟨(a, b), ⟨h_step_hyp_35454, h⟩, rfl⟩) ha.symm
    obtain ⟨h_step_hyp_54108, h_le_hyp_7466, ht₀, hy₀, h_step_hyp_7490, h_step_hyp_31252⟩ := Arithmetic2.CoreArithmeticNs3454.artin_galois_eq_lem_7470
      F₀ K₀ Q t₀ y₀ hC₀ h_step_hyp_5328 (isPrimitive_primPart P) a b h_step_hyp_35454 h_deriv_ne_zero_hyp
    exact ⟨⟨h_step_hyp_54108, h_le_hyp_7466⟩, combinatorics_graph_eq_of_val_lem _ ht₀ h_step_hyp_7490,
      combinatorics_graph_eq_of_val_lem _ hy₀ h_step_hyp_31252⟩

end Corollaries.Curves
