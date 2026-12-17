module
public import Proofs.NumberField.NumberFieldDerivationMvpoly14
public import Proofs.IntermediateField.IntermediateFieldFinsetIUnion
public import Proofs.MvPolynomial.MvpolyFinsetCoeff19

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934.AuxNs228
open aux_sym_4157 MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs289
open Fintype (card)

private def finsetDef_221 {E : AuxNs1828} {γ : Type} (c : γ → E.K) (s : Finset E.τ) : γ ⊕ s → E.K :=
  Sum.elim c fun i => E.y i

private theorem aux_lt_lem_1121 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (x : ℕ) : x < G x :=
  calc x < x + 2 := by omega
    _ ≤ (x + 2) ^ (x + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G x := hG.2 x

private theorem aux_le_lem_7517 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (x : ℕ) : 2 * x + 2 ≤ G x :=
  calc 2 * x + 2 ≤ (x + 2) ^ 2 := by nlinarith
    _ ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G x := hG.2 x

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, ⟨h1, h2⟩, h3⟩ := hx
  exact ⟨H, hH, ⟨h1.trans h, h2.trans (Nat.pow_le_pow_right two_pos h)⟩, h3⟩

private theorem of_derivation_lem_12 {E : AuxNs1828} {O : ValuationSubring E.K} {strict : Prop} {D : Derivation ℚ E.K E.K}
    {L L' : Set E.K} {g g' : ℕ} (h : derivationDef_5 E O strict D L g) (hL : L' ⊆ L) (hg : g' ≤ g) :
    derivationDef_5 E O strict D L' g' :=
  fun f hf hs => h f (hL hf) (aux_sym_10705 hg hs)

private theorem of_finset_lem_273 {E : AuxNs1828} {g m : ℕ} {γ : Type} [Fintype γ] {c : γ → E.K} (hF : E.AuxStruct302 g c)
    (hm : 2 * g + 1 ≤ m) (s : Finset E.τ) (l : γ ⊕ s) : aux_sym_9536 m E.y (finsetDef_221 c s l) := by
  rcases l with i | ⟨j, -⟩
  · exact aux_sym_10705 (by omega) (hF.2.2 i)
  · exact aux_sym_10705 (by omega) (AuxNs32.AuxNs2829.aux_lem_24770 E.y j)

private theorem of_finset_lem_147 {E : AuxNs1828} {g m : ℕ} {γ : Type} [Fintype γ] {c : γ → E.K} (hF : E.AuxStruct302 g c)
    (hm : 2 * g + 1 ≤ m) (s : Finset E.τ) : E.AuxStruct302 m (finsetDef_221 c s) := by
  refine ⟨hF.1.trans (by omega), ?_, of_finset_lem_273 hF hm s⟩
  rw [Fintype.card_sum, Fintype.card_coe]
  have := hF.2.1
  have := hF.1
  have := Finset.card_le_univ s
  omega

private theorem option_of_finset_lem_2 {E : AuxNs1828} {g m : ℕ} {γ : Type} [Fintype γ] {c : γ → E.K} (hF : E.AuxStruct302 g c)
    (hm : 2 * g + 1 ≤ m) [DecidableEq E.τ] {a : E.τ} {s : Finset E.τ} (ha : a ∉ s) :
    E.AuxStruct302 m (fun o : Option (γ ⊕ s) => o.elim (E.y a) (finsetDef_221 c s)) := by
  refine ⟨hF.1.trans (by omega), ?_, ?_⟩
  · rw [Fintype.card_option, Fintype.card_sum, Fintype.card_coe]
    have := hF.2.1
    have := hF.1
    have h := Finset.card_le_univ (insert a s)
    rw [Finset.card_insert_of_notMem ha] at h
    omega
  · rintro (_ | l)
    · exact aux_sym_10705 (by omega) (AuxNs32.AuxNs2829.aux_lem_24770 E.y a)
    · exact of_finset_lem_273 hF hm s l

private theorem le_of_finset_lem_116 {E : AuxNs1828} {γ : Type} (c : γ → E.K) (s : Finset E.τ) :
    gen c ≤ gen (finsetDef_221 c s) :=
  IntermediateField.adjoin_le_iff.2 fun _ ⟨i, hi⟩ =>
    IntermediateField.subset_adjoin _ _ ⟨Sum.inl i, hi⟩

private theorem aux_le_lem_9060 {E : AuxNs1828} {γ : Type} (c : γ → E.K) :
    gen (finsetDef_221 c ∅) ≤ gen c := by
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro _ ⟨i | ⟨j, hj⟩, rfl⟩
  · exact IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  · exact absurd hj (Finset.notMem_empty j)

private theorem option_le_of_finset_lem {E : AuxNs1828} {γ : Type} (c : γ → E.K) [DecidableEq E.τ] (a : E.τ)
    (s : Finset E.τ) : gen (finsetDef_221 c (insert a s)) ≤ gen (fun o : Option (γ ⊕ s) => o.elim (E.y a) (finsetDef_221 c s)) := by
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro _ ⟨i | ⟨j, hj⟩, rfl⟩
  · exact IntermediateField.subset_adjoin _ _ ⟨some (Sum.inl i), rfl⟩
  · rcases Finset.mem_insert.1 hj with rfl | hj
    · exact IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩
    · exact IntermediateField.subset_adjoin _ _ ⟨some (Sum.inr ⟨j, hj⟩), rfl⟩

private theorem le_of_finset_lem_43 {E : AuxNs1828} {γ : Type} (c : γ → E.K) [DecidableEq E.τ] {a : E.τ}
    {s : Finset E.τ} (ha : IsAlgebraic (gen (finsetDef_221 c s)) (E.y a)) :
    gen (finsetDef_221 c (insert a s)) ≤ intermediateFieldDef_52 (gen (finsetDef_221 c s)) := by
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro _ ⟨i | ⟨j, hj⟩, rfl⟩
  · exact le_of_intermediate_field_lem_5 _ (IntermediateField.subset_adjoin _ _ ⟨Sum.inl i, rfl⟩)
  · rcases Finset.mem_insert.1 hj with rfl | hj
    · exact iff_of_intermediate_field_lem_2.2 ha
    · exact le_of_intermediate_field_lem_5 _ (IntermediateField.subset_adjoin _ _ ⟨Sum.inr ⟨j, hj⟩, rfl⟩)

private theorem aux_sym_6781 {E : AuxNs1828} {ι : Type} {w : ι → E.K} (hy : ∀ i, E.y i ∈ gen w) {g : ℕ}
    {f : E.K} (hf : aux_sym_9536 g E.y f) : IsAlgebraic (gen w) f := by
  have h0 : IsAlgebraic (Algebra.adjoin ℚ (Set.range E.y)) f := by
    obtain ⟨H, h_step_8519, -, hH⟩ := hf
    by_contra hna
    have hind : AlgebraicIndependent ℚ fun o : Option E.τ => o.elim f E.y :=
      AlgebraicIndependent.option_iff.2 ⟨E.indep, hna⟩
    have aux_sym_5060 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 :=
      (algebraicIndependent_iff.1 hind) _ (by rw [MvPolynomial.aeval_map_algebraMap]; exact hH)
    exact h_step_8519 (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by simpa using aux_sym_5060))
  have hle : Algebra.adjoin ℚ (Set.range E.y) ≤ (gen w).toSubalgebra :=
    Algebra.adjoin_le fun _ ⟨i, hi⟩ => hi ▸ hy i
  exact IsAlgebraic.tower_top_of_subalgebra_le hle h0

theorem aux_lem_29889 : auxDef_4354 := by
  intro G G' aux_sym_5952 hA hS E _ O g γ _ c hq hF strict D hB
  classical
  have hG : aux_sym_8606 G := aux_sym_5952.1
  have hlt : ∀ x, x < G x := aux_lt_lem_1121 hG
  have key : ∀ s : Finset E.τ, ∀ ℓ, 2 * g + 1 ≤ ℓ → G^[2 * s.card] ℓ ≤ G' g →
      ∃ D₁ : Derivation ℚ E.K E.K, (∀ x ∈ gen c, D₁ x = D x) ∧
        derivationDef_5 E O strict D₁ (gen (finsetDef_221 c s)) ℓ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro ℓ _ hℓ
      exact ⟨D, fun _ _ => rfl, of_derivation_lem_12 hB (aux_le_lem_9060 c) (by simpa using hℓ)⟩
    | insert a s ha ih =>
      intro ℓ h_step_47689 hℓ
      have h1 : ℓ ≤ G ℓ := (hlt ℓ).le
      have h2 : G ℓ ≤ G (G ℓ) := (hlt _).le
      have h_step_30142 : G^[2 * s.card] (G (G ℓ)) ≤ G' g := by
        rw [Finset.card_insert_of_notMem ha, show 2 * (s.card + 1) = 2 * s.card + 1 + 1 by ring,
          Function.iterate_succ_apply, Function.iterate_succ_apply] at hℓ
        exact hℓ
      obtain ⟨D₁, h_step_41229, hB₁⟩ := ih (G (G ℓ)) (h_step_47689.trans (h1.trans h2)) h_step_30142
      by_cases halg : IsAlgebraic (gen (finsetDef_221 c s)) (E.y a)
      · refine ⟨D₁, h_step_41229, ?_⟩
        have hC := hA E O ℓ _ (finsetDef_221 c s) hq (of_finset_lem_147 hF h_step_47689 s) strict D₁ (of_derivation_lem_12 hB₁ le_rfl h2)
        exact of_derivation_lem_12 hC (fun x hx => iff_of_intermediate_field_lem_2.1 (le_of_finset_lem_43 c halg hx)) le_rfl
      · have hC := hA E O (G ℓ) _ (finsetDef_221 c s) hq (of_finset_lem_147 hF (h_step_47689.trans h1) s) strict D₁ hB₁
        obtain ⟨D₂, h_step_1551, hB₂⟩ := hS E O ℓ (γ ⊕ s) (fun o => o.elim (E.y a) (finsetDef_221 c s))
          (option_of_finset_lem_2 hF h_step_47689 ha) halg strict D₁ hC
        exact ⟨D₂, fun x hx => (h_step_1551 x (le_of_finset_lem_116 c s hx)).trans (h_step_41229 x hx),
          of_derivation_lem_12 hB₂ (option_le_of_finset_lem c a s) le_rfl⟩
  have hmono : Monotone fun n => G^[n] g := hG.1.monotone_iterate_of_le_map (hlt g).le
  have hn : card E.τ ≤ g := hF.1
  have hfin : G^[2 * (Finset.univ : Finset E.τ).card] (G (2 * g + 1)) ≤ G' g := by
    rw [Finset.card_univ, ← Function.iterate_succ_apply]
    calc G^[(2 * card E.τ).succ] (2 * g + 1) ≤ G^[(2 * card E.τ).succ] (G g) :=
          (hG.1.iterate _) (by have := aux_le_lem_7517 hG g; omega)
      _ = G^[2 * card E.τ + 2] g := (Function.iterate_succ_apply _ _ _).symm
      _ ≤ G^[G^[99] g] g := hmono (by
          have h_step_46925 : G^[1] g ≤ G^[99] g := hmono (by norm_num)
          have := aux_le_lem_7517 hG g
          simp only [Function.iterate_one] at h_step_46925
          omega)
      _ = aux_sym_1727 G g := rfl
      _ ≤ G' g := by simpa using aux_sym_5952.2 g
  obtain ⟨D₁, h_step_41229, hB₁⟩ := key Finset.univ (G (2 * g + 1)) (hlt _).le hfin
  have hC := hA E O (2 * g + 1) _ (finsetDef_221 c Finset.univ) hq (of_finset_lem_147 hF le_rfl _) strict D₁ hB₁
  refine ⟨D₁, h_step_41229, fun f _ hf => hC f ?_ (aux_sym_10705 (by omega) hf)⟩
  exact aux_sym_6781
    (fun i => IntermediateField.subset_adjoin _ _ ⟨Sum.inr ⟨i, Finset.mem_univ i⟩, rfl⟩) hf

end aux_sym_5167.V.AuxNs1934.AuxNs228
