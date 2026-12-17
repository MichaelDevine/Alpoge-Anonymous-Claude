module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace69
public import Proofs.Derivation.DerivationMvpolyAlgHomEq5

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial AuxNs3590

namespace AuxNs5615
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : AuxNs3590 ρ}

def aux_decl_31 (G : ω.AuxNs4382) (o o' : Fin (r + 1)) : Set (MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :=
  Set.range (fun i => rename Sum.inl (ρ i)) ∪ Set.range (fun i => rename Sum.inr (ρ i)) ∪
    {X (Sum.inl o) - 1, X (Sum.inr o') - 1} ∪ {q | ∃ j h_step_39265, ω.Λ h_step_39265 = ∅ ∧ q = G.law j h_step_39265}

theorem aux_sym_8542 (G : ω.AuxNs4382) {o o' : Fin (r + 1)} {L : Type} [Field L] [Algebra k L]
    {x y : Fin (r + 1) → L} (hx : ω.auxDef_5983 o x) (hy : ω.auxDef_5983 o' y) {q} (hq : q ∈ aux_decl_31 G o o') :
    aeval (Sum.elim x y) q = 0 ∨ ∃ j h_step_39265, ω.Λ h_step_39265 = ∅ ∧ q = G.law j h_step_39265 := by
  rcases hq with ((⟨i, rfl⟩ | ⟨i, rfl⟩) | hq) | hq
  · left
    rw [aeval_rename, Sum.elim_comp_inl]
    exact hx.2.2 i
  · left
    rw [aeval_rename, Sum.elim_comp_inr]
    exact hy.2.2 i
  · left
    rcases hq with rfl | rfl
    · simp [hx.2.1]
    · simp [hy.2.1]
  · exact Or.inr hq

theorem ideal_eq_lem_21 (hρ : AuxNs70 ρ) (G : ω.AuxNs4382) {o o' : Fin (r + 1)} (ho : ω.Λ o = ∅)
    (ho' : ω.Λ o' = ∅) : Ideal.span (aux_decl_31 G o o') = ⊤ := by
  by_contra aux_sym_8036
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ aux_sym_8036
  letI := Ideal.Quotient.field M
  set e := (Ideal.Quotient.mkₐ k M) ∘ X
  have aux_sym_6647 : ∀ q ∈ aux_decl_31 G o o', aeval e q = 0 := fun q hq => by
    rw [← DFunLike.congr_fun (aeval_unique (Ideal.Quotient.mkₐ k M)) q, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem]
    exact hle (Ideal.subset_span hq)
  have h_step_206 : ∀ (b : Fin (r + 1)) (s : Fin (r + 1) → Fin (r + 1) ⊕ Fin (r + 1)), ω.Λ b = ∅ →
      (∀ i, rename s (ρ i) ∈ aux_decl_31 G o o') → X (s b) - 1 ∈ aux_decl_31 G o o' → ω.auxDef_5983 b (e ∘ s) := by
    intro b s hb h_step_38953 hs
    refine ⟨hb, ?_, fun i => ?_⟩
    · have h := aux_sym_6647 _ hs
      rwa [map_sub, aeval_X, map_one, sub_eq_zero] at h
    · rw [← aeval_rename]
      exact aux_sym_6647 _ (h_step_38953 i)
  have hx := h_step_206 o Sum.inl ho (fun i => Or.inl (Or.inl (Or.inl ⟨i, rfl⟩))) (Or.inl (Or.inr (Or.inl rfl)))
  have hy := h_step_206 o' Sum.inr ho' (fun i => Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
    (Or.inl (Or.inr (Or.inr rfl)))
  obtain ⟨P, hP⟩ := AuxStruct13.aux_sym_4080 hρ hx.2.2 ⟨o, ho, by rw [hx.2.1]; exact one_ne_zero⟩
  obtain ⟨Q, hQ⟩ := AuxStruct13.aux_sym_4080 hρ hy.2.2 ⟨o', ho', by rw [hy.2.1]; exact one_ne_zero⟩
  obtain ⟨j, l, hjl⟩ := G.complete _ P Q _ _ hP hQ
  obtain ⟨h_step_39265, h_step_19312, hz⟩ := (G.sound _ P Q _ _ hP hQ j l hjl).aux_lem_175
  apply hz
  rw [Sum.elim_comp_inl_inr]
  exact aux_sym_6647 _ (Or.inr ⟨j, h_step_39265, h_step_19312, rfl⟩)

theorem aux_sym_8037 {σ L : Type} [Field L] [Algebra k L] (O : ValuationSubring L) (p : MvPolynomial σ k)
    (hp : ∀ t ∈ p.coeffs, algebraMap k L t ∈ O) {x : σ → L} (hx : ∀ i, x i ∈ O) : aeval x p ∈ O := by
  rw [aeval_def, eval₂_eq]
  exact sum_mem fun m hm => mul_mem (hp _ (coeff_mem_coeffs m (mem_support_iff.mp hm)))
    (prod_mem fun i _ => pow_mem (hx i) _)

theorem aux_lem_22555 {L : Type} [Field L] [Algebra k L] {O : ValuationSubring L} {P : ω.AuxStruct13 L} {x y}
    (hx : P.AuxNs346 x) (hy : P.AuxNs346 y) (h : AuxNs5239 ω.Λ O x) : AuxNs5239 ω.Λ O y := by
  obtain ⟨u, hu, rfl⟩ := hx.aux_lem_11091 hy
  obtain ⟨o, ho, hxo, hO⟩ := h
  refine ⟨o, ho, by simp [hu, hxo], fun l => ?_⟩
  simpa [mul_div_mul_left _ _ hu] using hO l

theorem aux_mem_lem_1491 (hρ : AuxNs70 ρ) {L : Type} [Field L] [Algebra k L]
    {O : ValuationSubring L} {P : ω.AuxStruct13 L} {x} (hP : P.AuxNs346 x) (hx : AuxNs5239 ω.Λ O x) :
    ∃ o x', ω.auxDef_5983 o x' ∧ P.AuxNs346 x' ∧ ∀ l, x' l ∈ O := by
  obtain ⟨o, ho, hxo, hO⟩ := hx
  have h := hP.smul (inv_ne_zero hxo)
  refine ⟨o, _, ⟨ho, ?_, AuxStruct13.AuxNs346.aeval_lem_2 hρ h⟩, h, fun l => ?_⟩
  · simp [hxo]
  · simpa [div_eq_inv_mul] using hO l

theorem exists_of_mvpoly_alg_hom_lem (G : ω.AuxNs4382) {o o' : Fin (r + 1)} {n : ℕ}
    {f g : Fin n → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} (hg : ∀ i, g i ∈ aux_decl_31 G o o')
    (hfg : ∑ i, f i * g i = 1) {L : Type} [Field L] [Algebra k L] (O : ValuationSubring L)
    (hf : ∀ i, ∀ t ∈ (f i).coeffs, algebraMap k L t ∈ O)
    (h_step_25479 : ∀ j l, ∀ t ∈ (G.law j l).coeffs, algebraMap k L t ∈ O) {P Q : G.AuxStruct13 L} {x y}
    (hx : ω.auxDef_5983 o x) (hy : ω.auxDef_5983 o' y) (hPx : P.AuxNs346 x) (h_step_34435 : Q.AuxNs346 y) (h_step_30374 : ∀ l, x l ∈ O)
    (h_step_33697 : ∀ l, y l ∈ O) : ∃ z, (P - Q).AuxNs346 z ∧ AuxNs5239 ω.Λ O z := by
  have h_step_32639 : ∀ s, Sum.elim x y s ∈ O := fun s => by cases s <;> simp [h_step_30374, h_step_33697]
  obtain ⟨j, h_step_39265, h_step_19312, hv1⟩ : ∃ j h_step_39265, ω.Λ h_step_39265 = ∅ ∧ 1 ≤ O.valuation (aeval (Sum.elim x y) (G.law j h_step_39265)) := by
    by_contra hno
    push_neg at hno
    have hsum : O.valuation (∑ i, aeval (Sum.elim x y) (f i) * aeval (Sum.elim x y) (g i)) < 1 := by
      refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
      rcases aux_sym_8542 G hx hy (hg i) with h0 | ⟨j, h_step_39265, h_step_19312, hgi⟩
      · rw [h0, mul_zero, map_zero]
        exact zero_lt_one
      · rw [map_mul, hgi]
        exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (aux_sym_8037 O _ (hf i) h_step_32639))).trans_lt
          (hno j h_step_39265 h_step_19312)
    have h1 := congrArg (aeval (Sum.elim x y)) hfg
    simp only [map_sum, map_mul, map_one] at h1
    rw [h1, map_one] at hsum
    exact lt_irrefl _ hsum
  have hle : O.valuation (aeval (Sum.elim x y) (G.law j h_step_39265)) ≤ 1 :=
    (O.valuation_le_one_iff _).2 (aux_sym_8037 O _ (h_step_25479 j h_step_39265) h_step_32639)
  have h1 := le_antisymm hle hv1
  have hz : aeval (Sum.elim x y) (G.law j h_step_39265) ≠ 0 := fun h0 => by
    rw [h0, map_zero] at h1
    exact zero_ne_one h1
  have hinv : (aeval (Sum.elim x y) (G.law j h_step_39265))⁻¹ ∈ O := by
    rw [← O.valuation_le_one_iff, map_inv₀, h1, inv_one]
  refine ⟨_, G.sound L P Q x y hPx h_step_34435 j h_step_39265 hz, h_step_39265, h_step_19312, hz, fun l => ?_⟩
  rw [div_eq_mul_inv]
  exact mul_mem (aux_sym_8037 O _ (h_step_25479 j l) h_step_32639) hinv

end AuxNs5615

open AuxNs5615 in
theorem aux_lem_1725 : AuxNs5615 := by
  intro k _ r ι ρ hρ ω G
  classical
  have hc : ∀ o o' : Fin (r + 1), ∃ (n : ℕ) (f g : Fin n → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k),
      ω.Λ o = ∅ → ω.Λ o' = ∅ → (∀ i, g i ∈ aux_decl_31 G o o') ∧ ∑ i, f i * g i = 1 := by
    intro o o'
    by_cases h : ω.Λ o = ∅ ∧ ω.Λ o' = ∅
    · have h1 : (1 : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) ∈ Ideal.span (aux_decl_31 G o o') := by
        rw [ideal_eq_lem_21 hρ G h.1 h.2]
        exact Submodule.mem_top
      obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.mp h1
      exact ⟨n, f, fun i => g i, fun _ _ => ⟨fun i => (g i).2, hfg⟩⟩
    · exact ⟨0, Fin.elim0, Fin.elim0, fun ho ho' => (h ⟨ho, ho'⟩).elim⟩
  choose n f g hfg using hc
  obtain ⟨h_step_41578, h_step_48948, hz₀⟩ := (0 : G.AuxStruct13 k).2.2
  set z₀ := (0 : G.AuxStruct13 k).1.rep
  refine ⟨(Finset.univ.biUnion fun p : Fin (r + 1) × Fin (r + 1) =>
      Finset.univ.biUnion fun i => (f p.1 p.2 i).coeffs) ∪
    (Finset.univ.biUnion fun p : Fin G.n × Fin (r + 1) => (G.law p.1 p.2).coeffs) ∪
    Finset.univ.image (fun l => z₀ l / z₀ h_step_41578), fun L _ _ O hT => ?_⟩
  have hf : ∀ o o' i, ∀ t ∈ (f o o' i).coeffs, algebraMap k L t ∈ O := fun o o' i t ht =>
    hT t (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.2 ⟨(o, o'), Finset.mem_univ _, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ht⟩⟩)))
  have h_step_25479 : ∀ j l, ∀ t ∈ (G.law j l).coeffs, algebraMap k L t ∈ O := fun j l t ht =>
    hT t (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨(j, l), Finset.mem_univ _, ht⟩)))
  have hsub : ∀ P Q : G.AuxStruct13 L, (∃ x, P.AuxNs346 x ∧ AuxNs5239 ω.Λ O x) → (∃ x, Q.AuxNs346 x ∧ AuxNs5239 ω.Λ O x) →
      ∃ z, (P - Q).AuxNs346 z ∧ AuxNs5239 ω.Λ O z := by
    rintro P Q ⟨x, hPx, hx⟩ ⟨y, h_step_34435, hy⟩
    obtain ⟨o, x', hx', h_step_14991, h_step_30374⟩ := aux_mem_lem_1491 hρ hPx hx
    obtain ⟨o', y', hy', h_step_36707, h_step_33697⟩ := aux_mem_lem_1491 hρ h_step_34435 hy
    obtain ⟨hg, hfg'⟩ := hfg o o' hx'.1 hy'.1
    exact exists_of_mvpoly_alg_hom_lem G hg hfg' O (hf o o') h_step_25479 hx' hy' h_step_14991 h_step_36707 h_step_30374 h_step_33697
  have aux_sym_6647 : ∃ x, (0 : G.AuxStruct13 L).AuxNs346 x ∧ AuxNs5239 ω.Λ O x := by
    have h := G.aux_lem_17408 hρ (Algebra.ofId k L) (AuxStruct13.aux_lem_21389 (0 : G.AuxStruct13 k))
    rw [map_zero] at h
    refine ⟨_, h, h_step_41578, h_step_48948, (map_ne_zero _).2 hz₀, fun l => ?_⟩
    rw [← map_div₀]
    exact hT _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩))
  refine ⟨AddSubgroup.ofSub {P | ∃ x, P.AuxNs346 x ∧ AuxNs5239 ω.Λ O x} ⟨0, aux_sym_6647⟩ fun P hP Q hQ => ?_,
    fun P x hP => ⟨fun ⟨y, hy, hI⟩ => aux_lem_22555 hy hP hI, fun hI => ⟨x, hP, hI⟩⟩⟩
  obtain ⟨z, hz, hI⟩ := hsub P Q hP hQ
  exact ⟨z, by rwa [← sub_eq_add_neg], hI⟩

end AuxNs3019.AuxNs3294
