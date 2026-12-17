import Proofs.NumberField.NumberFieldPlacePoly3

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace AuxNs604.AuxStruct23
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

private theorem eq_of_poly_ring_hom_lem_8 {L M : Type} [Field L] [Field M] (j : L →+* M) (H : L[X][X]) :
    swap (H.map (mapRingHom j)) = (swap H).map (mapRingHom j) := by
  induction H using Polynomial.induction_on' with
  | add a b ha hb => simp only [Polynomial.map_add, map_add, ha, hb]
  | monomial n f =>
    induction f using Polynomial.induction_on' with
    | add a b ha hb => simp only [Polynomial.map_add, map_add, ha, hb]
    | monomial m r => simp only [map_monomial, coe_mapRingHom, Bivariate.swap_monomial_monomial]

private theorem eq_of_poly_ring_hom_lem_54 {L M : Type} [Field L] [Field M] (j : L →+* M) (H : L[X][X]) (v : L) :
    aux_sym_347 (H.map (mapRingHom j)) (j v) = (aux_sym_347 H v).map j := by
  ext n
  simp [aux_sym_347, eval_map]

private theorem aux_sym_389 {L : Type} [Field L] (j : L →+* aux_sym_4014) (H : L[X][X]) (v : L)
    (h : ∀ y ∈ aux_sym_8060 (H.map (mapRingHom j)) (j v), y ∈ j.range) :
    (aux_sym_347 H v).Splits ∧ ∀ r ∈ aux_sym_8060 H v, j r ∈ aux_sym_8060 (H.map (mapRingHom j)) (j v) := by
  unfold aux_sym_8060 at h ⊢
  rw [eq_of_poly_ring_hom_lem_54] at h ⊢
  have hs : (aux_sym_347 H v).Splits := (IsAlgClosed.splits _).of_splits_map j fun a ha => h a (Multiset.mem_toFinset.2 ha)
  refine ⟨hs, fun r hr => ?_⟩
  rw [Multiset.mem_toFinset, hs.roots_map_of_injective j.injective]
  exact Multiset.mem_map_of_mem _ (Multiset.mem_toFinset.1 hr)

theorem aux_sym_10981 : polyRingHomFinsetDef_2 := by
  intro G V n
  have main : ∀ V : Finset aux_sym_4014, ∃ Y : Finset aux_sym_4014, ∀ (L : Type) [Field L] (j : L →+* aux_sym_4014), (∀ y ∈ Y, y ∈ j.range) →
      ∀ H : L[X][X], H.map (mapRingHom j) = G → ∀ v, j v ∈ V → aux_decl_607 H n v := by
    induction n with
    | zero => exact fun V => ⟨∅, fun _ _ _ _ H _ v _ => of_poly_lem_230 H v⟩
    | succ n ih =>
      intro V
      obtain ⟨Y, hY⟩ := ih (V.biUnion (aux_sym_8060 G) ∪ V.biUnion (aux_sym_8060 (swap G)))
      refine ⟨Y ∪ (V.biUnion (aux_sym_8060 G) ∪ V.biUnion (aux_sym_8060 (swap G))), fun L _ j hj H hH v aux_sym_6589 => ?_⟩
      have h_step_47210 : (swap H).map (mapRingHom j) = swap G := by rw [← eq_of_poly_ring_hom_lem_8, hH]
      have m₁ : ∀ y ∈ aux_sym_8060 G (j v), y ∈ V.biUnion (aux_sym_8060 G) ∪ V.biUnion (aux_sym_8060 (swap G)) := fun y hy =>
        mem_union_left _ (mem_biUnion.2 ⟨_, aux_sym_6589, hy⟩)
      have m₂ : ∀ y ∈ aux_sym_8060 (swap G) (j v), y ∈ V.biUnion (aux_sym_8060 G) ∪ V.biUnion (aux_sym_8060 (swap G)) := fun y hy =>
        mem_union_right _ (mem_biUnion.2 ⟨_, aux_sym_6589, hy⟩)
      obtain ⟨a₁, a₂⟩ := aux_sym_389 j H v (by rw [hH]; exact fun y hy => hj y (mem_union_right _ (m₁ y hy)))
      obtain ⟨b₁, b₂⟩ := aux_sym_389 j (swap H) v (by rw [h_step_47210]; exact fun y hy => hj y (mem_union_right _ (m₂ y hy)))
      rw [hH] at a₂
      rw [h_step_47210] at b₂
      have := hY L j (fun y hy => hj y (mem_union_left _ hy)) H hH
      exact (iff_of_poly_lem_7 H n v).2 ⟨a₁, b₁, fun r hr => this r (m₁ _ (a₂ r hr)), fun r hr => this r (m₂ _ (b₂ r hr))⟩
  obtain ⟨Y, hY⟩ := main V
  refine ⟨Y ∪ G.support.biUnion fun a => (G.coeff a).support.image (G.coeff a).coeff, fun L _ j hj => ?_⟩
  obtain ⟨H, hH⟩ : G ∈ lifts (mapRingHom j) := by
    rw [lifts_iff_coeff_lifts]
    intro a
    have : G.coeff a ∈ lifts j := by
      rw [lifts_iff_coeff_lifts]
      intro b
      by_cases h : (G.coeff a).coeff b = 0
      · exact ⟨0, by rw [h, map_zero]⟩
      · exact hj _ (mem_union_right _ (mem_biUnion.2 ⟨a, mem_support_iff.2 fun h' => h (by rw [h', coeff_zero]),
          mem_image.2 ⟨b, mem_support_iff.2 h, rfl⟩⟩))
    exact this
  exact ⟨H, hH, hY L j (fun y hy => hj y (mem_union_left _ hy)) H hH⟩

theorem aux_sym_110 : polyFinrankSubmoduleDef → AuxNs238 → aux_sym_7370 → aux_sym_7586 → polyRingHomFinsetDef_2 → AuxNs411 := by
  intro aux_sym_6912 s1 s2 aux_sym_1340 aux_sym_10981 K _ _ σ σ' P U X t hD hU hT hS
  have hm := P.aux_sym_1236
  by_cases hX : P.m + 1 ≤ X.card
  swap
  · refine ⟨1, 0, 0, 0, fun h => one_ne_zero h.1, ∅, empty_subset _, ?_, fun x hx => absurd hx (notMem_empty x)⟩
    have hM' : 0 < P.M' := lt_of_lt_of_le (by have := P.hQ; have := P.hD; positivity) P.hM'
    have hN : 0 < P.N := lt_of_lt_of_le (by positivity) P.hN
    have : 2 * P.m ≤ 2 * P.m * P.N := Nat.le_mul_of_pos_right _ hN
    omega
  have mk : ∀ Y : Finset aux_sym_4014, ∃ (L : Type) (_ : Field L) (_ : NumberField L) (j : L →+* aux_sym_4014) (S : AuxStruct10 K L),
      (∀ y ∈ Y, y ∈ j.range) ∧ S.P = P ∧ S.X = X ∧ S.t = t ∧ (∀ x, j (S.s x) = σ x) ∧ ∀ x, j (S.s' x) = σ' x := by
    intro Y
    obtain ⟨L, _, _, j, s, s', hs, hs', hY, Λ, hΛ⟩ := hT Y
    obtain ⟨A, hA⟩ := hS L s
    obtain ⟨A', hA'⟩ := hS L s'
    have aux_sym_9284 : (0 : ℝ) < P.Q := by exact_mod_cast P.hQ
    refine ⟨L, inferInstance, inferInstance, j, ⟨P, U * finrank ℚ L, s, s', Λ, A, A', X, t, hD,
      le_mul_of_one_le_left (Nat.cast_nonneg _) hU, ?_, hX, hA, hA'⟩, hY, rfl, rfl, rfl,
      fun x => DFunLike.congr_fun hs x, fun x => DFunLike.congr_fun hs' x⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ aux_sym_9284] at hΛ
    linarith
  have aux_sym_970 : ∀ (L : Type) [Field L] (j : L →+* aux_sym_4014) (H : L[X][X]) (x y : L),
      ev (H.map (mapRingHom j)) (j x, j y) = 0 ↔ ev H (x, y) = 0 := fun L _ j H x y => by
    simp only [ev, map_mapRingHom_evalEval, map_eq_zero]
  have inj : ∀ (L : Type) [Field L] (j : L →+* aux_sym_4014), Function.Injective (mapRingHom j) := fun L _ j =>
    Polynomial.map_injective j j.injective
  have h_step_29226 : ∀ (L : Type) [Field L] (j : L →+* aux_sym_4014) (H : L[X][X]),
      H.map (mapRingHom j) ∈ box P.m P.m ↔ H ∈ box P.m P.m := fun L _ j H => by
    rw [(aux_sym_6912 aux_sym_4014 P.m P.m 0 0 _ 0).2.2.2.2.2.1, (aux_sym_6912 L P.m P.m 0 0 _ 0).2.2.2.2.2.1,
      natDegree_map_eq_of_injective (inj L j)]
    simp only [coeff_map, coe_mapRingHom, natDegree_map]
  obtain ⟨L₁, _, _, j₁, S₁, -, rfl, rfl, rfl, k₁, k₁'⟩ := mk ∅
  obtain ⟨τ, A, hA⟩ := s1 K L₁ S₁
  obtain ⟨aux_sym_4578, h0, hb, aux_sym_6589⟩ := s2 K L₁ S₁ τ A hA
  obtain ⟨Y, hY⟩ := aux_sym_10981 (aux_sym_4578.map (mapRingHom j₁)) (S₁.X.image σ ∪ S₁.X.image σ') (2 * S₁.P.m + 2)
  obtain ⟨L, _, _, j, S, hj, aux_sym_2418, aux_sym_4936, aux_sym_4369, k, k'⟩ := mk Y
  obtain ⟨H, hH, h_step_47722⟩ := hY L j hj
  have tr : ∀ x, ev aux_sym_4578 (S₁.aux_sym_92 x) = 0 → ev H (S.aux_sym_92 x) = 0 := fun x h => by
    refine (aux_sym_970 L j H _ _).1 ?_
    rw [hH, k, k', ← k₁, ← k₁']
    exact (aux_sym_970 L₁ j₁ aux_sym_4578 _ _).2 h
  have hp : S.AuxNs392 H := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rintro rfl
      exact (Polynomial.map_ne_zero_iff (inj L₁ j₁)).2 h0 (by rw [← hH, Polynomial.map_zero])
    · rw [aux_sym_2418, ← h_step_29226 L j, hH, h_step_29226]; exact hb
    · rw [aux_sym_4936, aux_sym_4369]; exact fun x hx => ⟨tr _ (aux_sym_6589 x hx).1, tr _ (aux_sym_6589 x hx).2⟩
    · rw [aux_sym_4936, aux_sym_2418]
      exact fun x hx => ⟨h_step_47722 _ (by rw [k]; exact mem_union_left _ (mem_image_of_mem _ hx)),
        h_step_47722 _ (by rw [k']; exact mem_union_right _ (mem_image_of_mem _ hx))⟩
  obtain ⟨a, b, c, e, aux_sym_8036, X', hX', hc, hr⟩ := aux_sym_1340 K L S H hp
  · rw [aux_sym_2418, aux_sym_4936] at hc
    rw [aux_sym_4936] at hX'
    refine ⟨j a, j b, j c, j e, by simpa only [map_eq_zero] using aux_sym_8036, X', hX', hc, fun x hx => ?_⟩
    have := congrArg j (hr x hx)
    simpa only [map_add, map_mul, map_zero, k, k'] using this

end AuxNs604.AuxStruct23
