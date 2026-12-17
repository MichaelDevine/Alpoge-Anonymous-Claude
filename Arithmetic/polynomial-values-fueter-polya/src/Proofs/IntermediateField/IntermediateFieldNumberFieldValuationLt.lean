module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly97
import Proofs.IntermediateField.IntermediateFieldPolyFinrank17
import Proofs.IntermediateField.IntermediateFieldPolyMatrixLe5
import Proofs.IntermediateField.IntermediateFieldValuationPoly37
import Proofs.IntermediateField.IntermediateFieldValuationPoly40

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157

private theorem alg_hom_lt_lem_5 {F K : Type} [Field F] [Field K] [Algebra F K]
    (O : aux_decl_252 F K) {f : K} (hf : f ∈ O.1) :
    O.1.valuation (f - algebraMap F K (aux_sym_42 O f)) < 1 := by
  have e : aux_sym_42 O f = (O.2.2 f hf).choose := by simp [aux_sym_42, hf]
  rw [e]
  exact (O.2.2 f hf).choose_spec

private theorem eq_of_alg_hom_lem_220 {F K : Type} [Field F] [Field K] [Algebra F K]
    (O : aux_decl_252 F K) {f : K} {c : F} (hf : f ∈ O.1) (h : O.1.valuation (f - algebraMap F K c) < 1) :
    aux_sym_42 O f = c := by
  by_contra aux_sym_8036
  have e : algebraMap F K (aux_sym_42 O f - c) =
      (f - algebraMap F K c) - (f - algebraMap F K (aux_sym_42 O f)) := by rw [map_sub]; ring
  have hlt : O.1.valuation (algebraMap F K (aux_sym_42 O f - c)) < 1 := by
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h (alg_hom_lt_lem_5 O hf))
  rw [aux_sym_5167.aux_sym_9420.AuxNs4348.alg_hom_eq_lem_271 O.2.1 (sub_ne_zero.2 aux_sym_8036)]
    at hlt
  exact lt_irrefl _ hlt

private theorem aux_eq_zero_lem_448 {F K : Type} [Field F] [Field K] [Algebra F K]
    (O : aux_decl_252 F K) {f : K} (hf : f ∉ O.1) : aux_sym_42 O f = 0 := by
  simp [aux_sym_42, hf]

private theorem eq_of_poly_ring_hom_lem_35 {k F : Type} [Field k] [Field F] (z : AuxStruct13 k F) (ι : k →+* F)
    (hz : ∀ c, z.val c = ι c) (G : k[X][X]) : spec z G = G.map (mapRingHom ι) := by
  have h1 : ∀ B : k[X], polyCoeffSumDef_6 z B = B.map ι := fun B => by
    ext n
    rw [polyCoeffSumDef_6, finsetSum_coeff, coeff_map]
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

private theorem card_le_of_finset_lem_70 {α β : Type} (f : α → β) (T : Finset β) {m : ℕ∞}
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

private theorem aux_sym_582 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (k x : ℕ) : x ≤ G^[k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have hx : x ≤ G x :=
      le_trans (le_trans (by omega : x ≤ x + 2) (Nat.le_self_pow (by omega) _)) (hG.2 x)
    exact le_trans hx (ih _)

private theorem aux_le_lem_100 (g : ℕ) : 2 * g * (1 + g + g ^ 2 * (2 * g - 1)) ≤ (g + 2) ^ (g + 2) := by
  rcases lt_or_ge g 3 with h | h
  · interval_cases g <;> norm_num
  · calc 2 * g * (1 + g + g ^ 2 * (2 * g - 1)) ≤ 2 * g * (1 + g + g ^ 2 * (2 * g)) := by
          gcongr; omega
      _ ≤ (g + 2) ^ 5 := by ring_nf; nlinarith [Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 5)]
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem of_poly_lem_265 {k K : Type} [Field k] [DecidableEq k] [Field K] [Algebra k K]
    {P : k[X][X]} {t y : K}
    (hM : AuxNs6188 P t y) : AuxNs6188 P.primPart t y := by
  have hP0 : P ≠ 0 := fun h => by simpa [h] using hM.natDegree_pos
  have hc : P.content ≠ 0 := fun h => hP0 (content_eq_zero_iff.1 h)
  have aux_sym_8921 : P.primPart.natDegree = P.natDegree := natDegree_primPart P
  refine ⟨hM.transcendental, hM.adjoin_eq, ?_, aux_sym_8921 ▸ hM.natDegree_pos, aux_sym_8921 ▸ hM.natDegree_eq⟩
  have aux_sym_5102 := hM.root
  rw [eq_C_content_mul_primPart P, eval₂_mul, eval₂_C] at aux_sym_5102
  refine (mul_eq_zero.1 aux_sym_5102).resolve_left fun h => hM.transcendental ⟨P.content, hc, ?_⟩
  simpa using h

private theorem of_poly_lem_239 {k : Type} [Field k] [DecidableEq k] {P : k[X][X]} {g : ℕ}
    (hP0 : P ≠ 0) (aux_sym_8921 : auxDef_682 P g) : auxDef_682 P.primPart g := by
  have hc : P.content ≠ 0 := fun h => hP0 (content_eq_zero_iff.1 h)
  refine ⟨(natDegree_primPart P).symm ▸ aux_sym_8921.1, fun i => ?_⟩
  by_cases hq : P.primPart.coeff i = 0
  · rw [hq, natDegree_zero]; exact Nat.zero_le _
  · have e : P.coeff i = P.content * P.primPart.coeff i := by
      conv_lhs => rw [eq_C_content_mul_primPart P]
      rw [coeff_C_mul]
    refine le_trans (natDegree_le_of_dvd (dvd_mul_left _ _) ?_) (e ▸ aux_sym_8921.2 i)
    exact mul_ne_zero hc hq

theorem aux_lem_27027 : auxDef_9983 := by
  classical
  intro aux_sym_1515 aux_sym_8786 hgen h_step_12413 G G' hlift F₀ F K _ _ _ _ _ _ _ P t y g hC aux_sym_8921 hM
  set ι := algebraMap F₀ F with hι
  let z : AuxStruct13 F₀ F := ⟨⊤, ι.comp (⊤ : Subring F₀).subtype⟩
  have hz : ∀ c, z.val c = ι c := fun c => by
    simp only [AuxStruct13.val]
    split_ifs with h
    · rfl
    · exact absurd (Subring.mem_top c) h
  have h_step_45035 : ∀ Γ, auxDef_6647 z Γ := fun Γ =>
    ⟨fun _ _ => Subring.mem_top _, fun _ => Subring.mem_top _⟩
  have hspec : spec z P = P.map (mapRingHom ι) := eq_of_poly_ring_hom_lem_35 z ι hz P
  have h_step_12873 : AuxNs6188 (spec z P) t y := hspec ▸ hM
  obtain ⟨K₀, _, _, t₀, y₀, hC₀, h_step_7816⟩ :
      ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra F₀ K₀) (t₀ y₀ : K₀),
        AuxNs699 F₀ K₀ ∧ AuxNs6188 P t₀ y₀ := by
    rcases aux_sym_8786 F₀ P with h | ⟨Γ, hΓ⟩
    · exact h
    · exact absurd h_step_12873 (hΓ F z (h_step_45035 Γ) K t y hC)
  have h_step_38034 : aux_sym_2928 F K = aux_sym_2928 F₀ K₀ := by
    obtain ⟨Γ, hΓ⟩ := hgen F₀ K₀ P t₀ y₀ hC₀ h_step_7816
    exact hΓ F z (h_step_45035 Γ) K t y h_step_12873
  have hP0 : P ≠ 0 := fun h => by simpa [h] using h_step_7816.natDegree_pos
  set Q := P.primPart with hQ
  have h_step_4686 : AuxNs6188 Q t₀ y₀ := of_poly_lem_265 h_step_7816
  have h_step_2756 : auxDef_682 Q g := of_poly_lem_239 hP0 aux_sym_8921
  set auxDef_6742 := {p : F₀ × F₀ | Q.evalEval p.1 p.2 = 0 ∧ (derivative Q).evalEval p.1 p.2 = 0}
    with h_step_40855
  have h_step_12720 : auxDef_6742.encard ≤ (g ^ 2 * (2 * g - 1) : ℕ) := by
    have := aux_sym_5167.aux_sym_9420.aux_lem_6622 F₀ K₀ Q t₀ y₀ g h_step_4686 h_step_2756 (isPrimitive_primPart P)
    exact_mod_cast this
  have h_step_14708 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hP0
  set S : Set F₀ := {0} ∪ {a | P.leadingCoeff.eval a = 0} ∪ Prod.fst '' auxDef_6742 with hS
  have hroots : {a | P.leadingCoeff.eval a = 0}.encard ≤ g := by
    have e : {a | P.leadingCoeff.eval a = 0} = (P.leadingCoeff.roots.toFinset : Set F₀) := by
      ext a; simp [mem_roots h_step_14708]
    rw [e, Set.encard_coe_eq_coe_finsetCard]
    have h1 := (Multiset.toFinset_card_le P.leadingCoeff.roots).trans (card_roots' _)
    have h2 : P.leadingCoeff.natDegree ≤ g := aux_sym_8921.2 _
    exact_mod_cast h1.trans h2
  have h_step_54214 : S.encard ≤ (1 + g + g ^ 2 * (2 * g - 1) : ℕ) := by
    calc S.encard ≤ ({0} ∪ {a | P.leadingCoeff.eval a = 0} : Set F₀).encard +
          (Prod.fst '' auxDef_6742).encard :=
          Set.encard_union_le _ _
      _ ≤ (1 + g : ℕ∞) + (g ^ 2 * (2 * g - 1) : ℕ) := by
          gcongr
          · exact (Set.encard_union_le _ _).trans (by rw [Set.encard_singleton]; gcongr)
          · exact Set.encard_image_le _ _ |>.trans h_step_12720
      _ = (1 + g + g ^ 2 * (2 * g - 1) : ℕ) := by push_cast; ring
  have h_step_39743 : S.Finite := Set.finite_of_encard_le_coe h_step_54214
  have aux_sym_1276 : (P.map (mapRingHom ι)).natDegree = P.natDegree :=
    natDegree_map_eq_of_injective (Polynomial.map_injective ι ι.injective) P
  have hfr : finrank F⟮t⟯ K = P.natDegree := by rw [← hM.natDegree_eq, aux_sym_1276]
  have hfin : FiniteDimensional F⟮t⟯ K :=
    Module.finite_of_finrank_pos (by rw [hfr, ← aux_sym_1276]; exact hM.natDegree_pos)
  have h_step_15160 : ∀ c : F,
      ((fun O : aux_decl_252 F K => aux_sym_42 O t) ⁻¹' {c}).encard ≤ ((2 * g : ℕ) : ℕ∞) := by
    intro c
    refine ((aux_sym_1515 F K).2 t hM.transcendental hfin c).trans ?_
    have : finrank F⟮t⟯ K ≤ g := hfr ▸ aux_sym_8921.1
    exact_mod_cast Nat.mul_le_mul_left 2 this
  set B : Set (aux_decl_252 F K) := (fun O : aux_decl_252 F K => aux_sym_42 O t) ⁻¹' (ι '' S) with hB
  have h_step_50523 : B.encard ≤ G' g := by
    have h_step_30417 : (ι '' S).Finite := h_step_39743.image ι
    have e : ι '' S = (h_step_30417.toFinset : Set F) := (Set.Finite.coe_toFinset h_step_30417).symm
    have h1 := card_le_of_finset_lem_70 (fun O : aux_decl_252 F K => aux_sym_42 O t) h_step_30417.toFinset h_step_15160
    rw [← e] at h1
    have h2 : (h_step_30417.toFinset.card : ℕ∞) ≤ (1 + g + g ^ 2 * (2 * g - 1) : ℕ) := by
      rw [← Set.encard_coe_eq_coe_finsetCard, ← e]
      exact (Set.encard_image_le _ _).trans h_step_54214
    have h3 : 2 * g * (1 + g + g ^ 2 * (2 * g - 1)) ≤ G' g :=
      (aux_le_lem_100 g).trans ((hlift.1.2 g).trans ((aux_sym_582 hlift.1 98 (G g)).trans
        (by rw [← Function.iterate_succ_apply]; exact hlift.2 g)))
    calc B.encard ≤ (h_step_30417.toFinset.card : ℕ∞) * ((2 * g : ℕ) : ℕ∞) := h1
      _ ≤ ((1 + g + g ^ 2 * (2 * g - 1) : ℕ) : ℕ∞) * ((2 * g : ℕ) : ℕ∞) := by gcongr
      _ = ((2 * g * (1 + g + g ^ 2 * (2 * g - 1)) : ℕ) : ℕ∞) := by push_cast; ring
      _ ≤ G' g := by exact_mod_cast h3
  refine ⟨K₀, inferInstance, inferInstance, t₀, y₀, B, hC₀, h_step_7816, h_step_38034.symm, h_step_50523, ?_, ?_⟩
  · intro P' t' y' hM'
    obtain ⟨Γ, hΓ⟩ := h_step_12413 F₀ P P' ⟨K₀, inferInstance, inferInstance, t₀, y₀, t', y', h_step_7816, hM'⟩
    obtain ⟨t'', y'', h⟩ := hΓ F z (h_step_45035 Γ) K t y h_step_12873
    exact ⟨t'', y'', eq_of_poly_ring_hom_lem_35 z ι hz P' ▸ h⟩
  · intro O hO a b ha hb
    have h_step_33645 : ∀ c ∈ S, aux_sym_42 O t = ι c → False := fun c hc he => hO ⟨c, hc, he.symm⟩
    have ht : t ∈ O.1 := by
      by_contra h
      exact h_step_33645 0 (by simp [hS]) (by rw [aux_eq_zero_lem_448 O h, map_zero])
    have hlc : P.leadingCoeff.eval a ≠ 0 := fun h => h_step_33645 a (by simp [hS, h]) ha.symm
    have aux_sym_7163 : O.1.valuation (t - algebraMap F K (ι a)) < 1 := by
      rw [ha]; exact alg_hom_lt_lem_5 O ht
    have h_step_41979 : ∀ c : F₀,
        (P.map (mapRingHom ι)).leadingCoeff.eval (ι c) = ι (P.leadingCoeff.eval c) := by
      intro c
      rw [leadingCoeff_map_of_injective (Polynomial.map_injective ι ι.injective), coe_mapRingHom,
        eval_map, eval₂_at_apply]
    have hy : y ∈ O.1 := by
      by_contra h
      have := aux_sym_5167.aux_sym_9420.aux_sym_8946.AuxNs5532.eval_eq_zero_of_poly_alg_hom_lem O.2 hM.root ht h aux_sym_7163
      rw [h_step_41979, map_eq_zero] at this
      exact hlc this
    have hyb : O.1.valuation (y - algebraMap F K (ι b)) < 1 := by
      rw [hb]; exact alg_hom_lt_lem_5 O hy
    have h_step_50056 : P.evalEval a b = 0 := by
      have := aux_sym_5167.aux_sym_9420.aux_sym_8946.AuxNs5532.aux_eq_zero_lem_1300 O.2 hM.root ht hy aux_sym_7163 hyb
      rwa [map_mapRingHom_evalEval, map_eq_zero] at this
    have hcont : P.content.eval a ≠ 0 := by
      intro h
      apply hlc
      rw [eq_C_content_mul_primPart P, leadingCoeff_mul, leadingCoeff_C, eval_mul, h, zero_mul]
    have h_step_31257 : Q.evalEval a b = 0 := by
      rw [eq_C_content_mul_primPart P, evalEval_mul, evalEval_C] at h_step_50056
      exact (mul_eq_zero.1 h_step_50056).resolve_left hcont
    have h_step_301 : (derivative Q).evalEval a b ≠ 0 := fun h =>
      h_step_33645 a (Or.inr ⟨(a, b), ⟨h_step_31257, h⟩, rfl⟩) ha.symm
    obtain ⟨h_step_47882, h_step_26703, ht₀, hy₀, h_step_6571, h_step_27577⟩ := aux_sym_5167.aux_sym_9420.aux_lem_23841
      F₀ K₀ Q t₀ y₀ hC₀ h_step_4686 (isPrimitive_primPart P) a b h_step_31257 h_step_301
    exact ⟨⟨h_step_47882, h_step_26703⟩, eq_of_alg_hom_lem_220 _ ht₀ h_step_6571,
      eq_of_alg_hom_lem_220 _ hy₀ h_step_27577⟩

end AuxNs3019.AuxNs6255
