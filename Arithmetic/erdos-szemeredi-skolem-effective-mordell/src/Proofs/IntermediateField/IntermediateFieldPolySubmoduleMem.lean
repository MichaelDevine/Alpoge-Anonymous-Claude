module
public import Proofs.IntermediateField.IntermediateFieldPolyFinrankNeZero2
public import Proofs.IntermediateField.IntermediateFieldMvpolyPolyInjective2
public import Proofs.IntermediateField.IntermediateFieldPolyAlgHomEq4
public import Proofs.IntermediateField.IntermediateFieldValuationPolyEq21
public import Proofs.IntermediateField.IntermediateFieldFinsuppEq

@[expose] public section

noncomputable section

open aux_sym_6463.V AuxNs4718 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [aux_sym_6047 k L]

theorem poly_mem_of_submodule_finset_lem_2 {io : Type} [Fintype io] {A : aux_sym_4569 k L} {n n₀ c : ℕ} (hA : A.degree = n)
    (hg : 2 * aux_sym_2928 k L + 1 ≤ n) (hc : AuxNs2901 k c) (aux_sym_7077 : n₀ * n + n ≤ c) {e : io → L}
    (he : Submodule.span k (Set.range e) = aux_sym_2217 A) (T : Finset (aux_sym_360 k L)) (hT : T.Nonempty)
    (hcard : T.card ≤ n₀) {s₀ : L} (hs₀ : s₀ ∈ aux_sym_2217 A) (hex : ∀ P ∈ T, AuxNs2323 A s₀ P) :
    ∃ (la₁ la₂ : io → Fin (c + 1)) (G : k[X][Y]),
      AuxNs5568 A ![s₀, sumDef_201 e la₁, sumDef_201 e la₂] G ∧
        ∀ P ∈ T, AuxNs6688 (sumDef_201 e la₁ / s₀) (sumDef_201 e la₂ / s₀) G P := by
  classical
  have h_step_46096 : 2 * (aux_sym_2928 k L : ℤ) + 1 ≤ A.degree := by rw [hA]; exact_mod_cast hg
  obtain ⟨P₀, hP₀⟩ := hT
  have hs0 : s₀ ≠ 0 := (hex P₀ hP₀).aux_sym_356
  have hmem : ∀ la : io → Fin (c + 1), sumDef_201 e la ∈ aux_sym_2217 A := fun la => he ▸ submodule_mem_lem_5 e la
  have hlt : ∀ {P : aux_sym_360 k L} {f : L}, AuxNs2323 A s₀ P → P.1 f < 1 →
      P.1 (f * s₀) < WithZero.exp (A P) := fun h hf => by
    rw [map_mul, h]
    exact mul_lt_of_lt_one_left (zero_lt_iff.2 WithZero.exp_ne_zero) hf
  have hle : ∀ {P : aux_sym_360 k L} {t : L}, AuxNs2323 A s₀ P → t ∈ aux_sym_2217 A → P.1 (t / s₀) ≤ 1 := by
    intro P t h ht
    have := exp_iff_lem_10.1 ht P
    rw [← h, ← div_mul_cancel₀ t hs0, map_mul] at this
    exact (mul_le_iff_le_one_left (zero_lt_iff.2 (by rw [h]; exact WithZero.exp_ne_zero))).1 this
  have hsub : ∀ {D : aux_sym_4569 k L} {P : aux_sym_360 k L} {f : L}, f ∈ aux_sym_2217 D → P.1 f < WithZero.exp (D P) →
      f ∈ aux_sym_2217 (D - aux_sym_283 P) := fun hf h => by
    by_contra h'
    exact h.ne ((aux_iff_lem_812 hf).2 h')
  have aux_sym_2075 : ∀ (t : L) (b : k), t - b • s₀ = (t / s₀ - algebraMap k L b) * s₀ := fun t b => by
    rw [Algebra.smul_def, sub_mul, div_mul_cancel₀ t hs0]
  have aux_sym_2955 : ∀ b : k, b • s₀ ∈ (k ∙ s₀) := fun b =>
    Submodule.smul_mem _ b (Submodule.mem_span_singleton_self s₀)
  have hsup : ∀ P Q : aux_sym_360 k L, ¬aux_sym_2217 A ≤ (k ∙ s₀) ⊔ aux_sym_2217 (A - aux_sym_283 P - aux_sym_283 Q) := fun P Q h => by
    have h1 := Submodule.finrank_mono h
    have h2 := Submodule.finrank_add_le_finrank_add_finrank (k ∙ s₀) (aux_sym_2217 (A - aux_sym_283 P - aux_sym_283 Q))
    have h3 := aux_eq_lem_5940 h_step_46096 P Q
    rw [finrank_span_singleton hs0] at h2
    unfold aux_sym_284 at h3
    omega
  have aux_sym_2202 : ∀ Q : aux_sym_360 k L, ¬aux_sym_2217 A ≤ aux_sym_2217 (A - aux_sym_283 Q) := fun Q h => by
    have h1 := Submodule.finrank_mono h
    have hQ : (aux_sym_283 Q : aux_sym_4569 k L).degree = 1 := Finsupp.degree_single Q 1
    have h2 := aux_eq_lem_11697 (D := A) (by omega)
    have h3 := aux_eq_lem_11697 (D := A - aux_sym_283 Q) (by rw [map_sub]; omega)
    rw [map_sub] at h3
    unfold aux_sym_284 at h2 h3
    omega
  obtain ⟨Z₀, h_step_35637, h_step_50784⟩ := finset_card_iff_lem_9 hs₀ hs0
  have hn₀ : n₀ ≤ n₀ * n := Nat.le_mul_of_pos_right n₀ (by omega)
  obtain ⟨la₁, h_step_27861⟩ := mem_of_submodule_finset_lem_3 hc e (Z₀.disjSum T)
    (by rw [Finset.card_disjSum]; omega)
    (Sum.elim (fun Q => aux_sym_2217 (A - aux_sym_283 Q)) fun P => (k ∙ s₀) ⊔ aux_sym_2217 (A - aux_sym_283 P - aux_sym_283 P))
    (by rintro (Q | P) - <;> rw [he]; exacts [aux_sym_2202 Q, hsup P P])
  set s₁ := sumDef_201 e la₁
  have h_step_53592 : ∀ P ∈ T, s₁ ∉ (k ∙ s₀) ⊔ aux_sym_2217 (A - aux_sym_283 P - aux_sym_283 P) := fun P hP =>
    h_step_27861 (.inr P) (Finset.inr_mem_disjSum.2 hP)
  have h_step_31574 : ∀ P, AuxNs2323 A s₀ P ∨ AuxNs2323 A s₁ P := fun P => by
    by_cases h : AuxNs2323 A s₀ P
    · exact .inl h
    · exact .inr ((aux_iff_lem_812 (hmem la₁)).2
        (h_step_27861 (.inl P) (Finset.inl_mem_disjSum.2 ((h_step_50784 P).2 h))))
  set a : aux_sym_360 k L → k := fun P => P.ev (s₁ / s₀)
  have hd : ∀ P, s₁ - a P • s₀ ∈ aux_sym_2217 A := fun P => sub_mem (hmem la₁) (Submodule.smul_mem _ _ hs₀)
  have aux_sym_6653 : ∀ P ∈ T, s₁ - a P • s₀ ≠ 0 := fun P hP h => h_step_53592 P hP <| by
    rw [sub_eq_zero.1 h]
    exact Submodule.mem_sup_left (aux_sym_2955 _)
  have hx1 : ∀ P ∈ T, P.aux_sym_61 (s₁ / s₀ - algebraMap k L (a P)) = 1 := fun P hP => by
    have h_step_26711 : P.1 (s₁ - a P • s₀) < WithZero.exp (A P) := by
      rw [aux_sym_2075]
      exact hlt (hex P hP) (P.aux_lem_12156 (hle (hex P hP) (hmem la₁)))
    have hnot : s₁ - a P • s₀ ∉ aux_sym_2217 (A - aux_sym_283 P - aux_sym_283 P) := fun h => h_step_53592 P hP <|
      Submodule.mem_sup.2 ⟨_, aux_sym_2955 (a P), _, h, add_sub_cancel _ _⟩
    have h := (aux_iff_lem_1670 (aux_sym_6653 P hP)).1 (exp_eq_lem_103 (hsub (hd P) h_step_26711) hnot)
    have aux_sym_8036 : s₁ / s₀ - algebraMap k L (a P) ≠ 0 := fun h' => aux_sym_6653 P hP (by rw [aux_sym_2075, h', zero_mul])
    rw [aux_sym_2075, P.aux_lem_136 aux_sym_8036 hs0, (aux_iff_lem_1670 hs0).1 (hex P hP)] at h
    simp at h
    omega
  have : ∀ P, ∃ Z : Finset (aux_sym_360 k L), P ∈ T →
      (Z.card : ℤ) ≤ A.degree ∧ ∀ Q, Q ∈ Z ↔ ¬AuxNs2323 A (s₁ - a P • s₀) Q := fun P =>
    if hP : P ∈ T then (finset_card_iff_lem_9 (hd P) (aux_sym_6653 P hP)).imp fun _ aux_sym_5944 _ => aux_sym_5944
    else ⟨∅, fun h => (hP h).elim⟩
  choose Z aux_sym_5944 using this
  obtain ⟨la₂, h_step_13136⟩ := mem_of_submodule_finset_lem_3 hc e (T.sigma Z)
    (by
      have h := Finset.sum_le_card_nsmul T (fun P => (Z P).card) n fun P hP => by
        have := (aux_sym_5944 P hP).1; omega
      rw [Finset.card_sigma]
      have := Nat.mul_le_mul_right n hcard
      rw [smul_eq_mul] at h
      omega)
    (fun j => (k ∙ s₀) ⊔ aux_sym_2217 (A - aux_sym_283 j.1 - aux_sym_283 j.2)) fun j _ => by rw [he]; exact hsup _ _
  set s₂ := sumDef_201 e la₂
  set b : aux_sym_360 k L → k := fun P => P.ev (s₂ / s₀)
  have hy1 : ∀ P ∈ T, P.1 (s₂ / s₀ - algebraMap k L (b P)) < 1 := fun P hP =>
    P.aux_lem_12156 (hle (hex P hP) (hmem la₂))
  have hsep : ∀ P ∈ T, ∀ Q : aux_sym_360 k L, Q.1 (s₁ / s₀ - algebraMap k L (a P)) < 1 →
      Q.1 (s₂ / s₀ - algebraMap k L (b P)) < 1 → Q = P := by
    intro P hP Q hx hy
    by_contra hQP
    have h_step_17208 : AuxNs2323 A s₀ Q := by
      rcases h_step_31574 Q with h | h
      · exact h
      have hle₁ : Q.1 (s₁ / s₀) ≤ 1 := by
        rw [← sub_add_cancel (s₁ / s₀) (algebraMap k L (a P))]
        exact Q.1.map_add_le hx.le ((Q.aux_lem_29087 _).1 (Q.alg_hom_eq_zero_lem_20 _).ge)
      have : Q.1 s₁ ≤ Q.1 s₀ := by
        rw [← div_mul_cancel₀ s₁ hs0, map_mul]
        exact mul_le_of_le_one_left' hle₁
      exact le_antisymm (exp_iff_lem_10.1 hs₀ Q) (h.symm.trans_le this)
    have h_step_39029 : Q ∈ Z P := ((aux_sym_5944 P hP).2 Q).2 fun h => (hlt h_step_17208 hx).ne (by rw [← aux_sym_2075]; exact h)
    refine h_step_13136 ⟨P, Q⟩ (Finset.mem_sigma.2 ⟨hP, h_step_39029⟩) <|
      Submodule.mem_sup.2 ⟨_, aux_sym_2955 (b P), _, ?_, add_sub_cancel _ _⟩
    have hP' := hsub (sub_mem (hmem la₂) (Submodule.smul_mem _ (b P) hs₀))
      (by rw [aux_sym_2075]; exact hlt (hex P hP) (hy1 P hP))
    refine hsub hP' ?_
    rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hQP, sub_zero, aux_sym_2075]
    exact hlt h_step_17208 hy
  have hX : auxDef_2065 ![s₀, s₁, s₂] = s₁ / s₀ := rfl
  have h_step_206 : AuxStruct170 A ![s₀, s₁, s₂] :=
    { mem := fun i => by fin_cases i <;> simp [hs₀] <;> exact hmem _
      free := h_step_31574
      transcendental := alg_hom_iff_lem_7.2 fun ⟨c', hc'⟩ => by
        have h := hx1 P₀ hP₀
        rw [← hX, ← hc', ← map_sub, aux_sym_360.alg_hom_eq_zero_lem_20] at h
        exact zero_ne_one h
      aux_sym_5582 := eq_of_alg_hom_lem_287  P₀ (hx1 P₀ hP₀) (hy1 P₀ hP₀) (hsep P₀ hP₀) }
  obtain ⟨G, hG⟩ := h_step_206.aux_exists_lem_545 (by
    rw [hA, Int.cast_natCast]
    exact hc n (by omega) (by omega))
  exact ⟨la₁, la₂, G, hG, fun P hP =>
    hG.aux_sym_3472.of_poly_alg_hom_lem_9 P (hx1 P hP) (hy1 P hP) (hsep P hP)⟩

end aux_sym_5167.aux_sym_3096
