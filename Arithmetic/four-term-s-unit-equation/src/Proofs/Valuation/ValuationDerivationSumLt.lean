import Proofs.Valuation.ValuationDerivationFinsetIff

namespace aux_sym_5167.aux_sym_6426
open aux_sym_5167.AuxNs3564 Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem aux_sym_348.aux_lt_lem_159 {p : ℕ} (S : aux_sym_348 p K F D) (d : S.Dir) {g h : F} (H : S.aux_sym_6643 g < S.aux_sym_6643 h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by rintro rfl; simp at H
  rcases eq_or_ne g 0 with rfl | hg
  · simpa [zero_lt_iff] using hh
  rw [aux_sym_6745 (by simpa using hg) (by simpa using hh)] at H ⊢
  rw [S.size, S.size]
  exact H.imp_right fun c => absurd c.2 (by rw [S.aux_sym_4058, S.aux_sym_4058]; exact lt_irrefl _)

theorem eq_zero_of_sum_lem_4 {ι : Type} {f : ι → ℤ} (hf : f.support.Finite) (h0 : ∀ i, 0 ≤ f i) (hs : ∑ᶠ i, f i ≤ 0)
    (i : ι) : f i = 0 :=
  le_antisymm ((single_le_finsum i hf h0).trans hs) (h0 i)

variable {B : Set F} {T : (F → F) → (F → F) → Set F} (C : AuxNs2334 D B T)

theorem AuxNs2334.aux_sym_10485 (P : C.V → Prop) (h : ∀ e e', C.Edge e e' → P e.1 → P e'.1) {x : C.V} (hx : P x) (y : C.V) :
    P y := by
  have key : ∀ z, P C.root ↔ P z := fun z => by
    induction C.conn z with
    | refl => rfl
    | tail _ e ih => obtain ⟨d, d', e⟩ := e; exact ih.trans ⟨h _ _ e, h _ _ (C.symm _ _ e)⟩
  exact (key y).1 ((key x).2 hx)

theorem AuxNs2334.max (val : (Σ x, (C.S x).Dir) → Γ) (b : ℝ → Prop) (hb : ∀ r s, b r → r ≤ s → b s)
    (h1 : ∀ x d, val ⟨x, d⟩ ≠ 0 → b (aux_sym_6360 (val ⟨x, d⟩)) → (∀ d', val ⟨x, d'⟩ ≠ 0 ∧ aux_sym_6360 (val ⟨x, d'⟩) = aux_sym_6360 (val ⟨x, d⟩)) ∧
      ((∀ d', 0 ≤ aux_sym_9748 (val ⟨x, d'⟩)) → ∀ d', aux_sym_9748 (val ⟨x, d'⟩) = 0))
    (h2 : ∀ e e', C.Edge e e' → val e ≠ 0 → val e' ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧ aux_sym_6360 (val e') = aux_sym_6360 (val e) - l * aux_sym_9748 (val e))
    (h3 : ∀ e, (∃ e', C.Edge e e') ∨ 0 ≤ aux_sym_9748 (val e)) {e0} (n0 : val e0 ≠ 0) (aux_sym_3389 : b (aux_sym_6360 (val e0))) :
    ∃ Y, Y ≠ 0 ∧ aux_sym_9748 Y = 0 ∧ ∀ e, val e = Y := by
  have := C.finite
  let A : Set C.V := {x | ∃ d, val ⟨x, d⟩ ≠ 0 ∧ b (aux_sym_6360 (val ⟨x, d⟩))}
  let m : C.V → ℝ := fun x => if h : x ∈ A then aux_sym_6360 (val ⟨x, h.choose⟩) else 0
  have hm : ∀ x d, val ⟨x, d⟩ ≠ 0 → b (aux_sym_6360 (val ⟨x, d⟩)) → m x = aux_sym_6360 (val ⟨x, d⟩) := fun x d n c => by
    have h : x ∈ A := ⟨d, n, c⟩
    simp only [m, dif_pos h]
    exact ((h1 x d n c).1 _).2
  obtain ⟨x0, ⟨d0, n1, aux_sym_8407⟩, hx⟩ := Set.exists_max_image A m (Set.toFinite _) ⟨e0.1, e0.2, n0, aux_sym_3389⟩
  rw [hm x0 d0 n1 aux_sym_8407] at hx
  set M := aux_sym_6360 (val ⟨x0, d0⟩)
  have top : ∀ x, (∃ d, val ⟨x, d⟩ ≠ 0 ∧ aux_sym_6360 (val ⟨x, d⟩) = M) →
      ∀ d, val ⟨x, d⟩ ≠ 0 ∧ aux_sym_6360 (val ⟨x, d⟩) = M ∧ aux_sym_9748 (val ⟨x, d⟩) = 0 := by
    rintro x ⟨d, n, c⟩
    obtain ⟨p, q⟩ := h1 x d n (c ▸ aux_sym_8407)
    refine fun d' => ⟨(p d').1, (p d').2.trans c, q (fun d' => ?_) d'⟩
    rcases h3 ⟨x, d'⟩ with ⟨e', he⟩ | h
    · obtain ⟨n', l, hl, el⟩ := h2 _ _ he (p d').1
      by_contra hn
      have : (aux_sym_9748 (val ⟨x, d'⟩) : ℝ) < 0 := by exact_mod_cast not_le.1 hn
      have lt : M < aux_sym_6360 (val e') := by rw [el, (p d').2, c]; nlinarith
      have aux_sym_1749 := hb _ _ aux_sym_8407 lt.le
      exact absurd (hm e'.1 e'.2 n' aux_sym_1749 ▸ hx e'.1 ⟨e'.2, n', aux_sym_1749⟩) (not_le.2 lt)
    · exact h
  have all := C.aux_sym_10485 (fun x => ∃ d, val ⟨x, d⟩ ≠ 0 ∧ aux_sym_6360 (val ⟨x, d⟩) = M) (fun e e' he h => by
    obtain ⟨n, c, o⟩ := top _ h e.2
    obtain ⟨n', l, -, el⟩ := h2 _ _ he n
    exact ⟨e'.2, n', by rw [el, show aux_sym_9748 (val e) = 0 from o, show aux_sym_6360 (val e) = M from c]; simp⟩) ⟨d0, n1, rfl⟩
  have aux_sym_543 := (top _ (all x0) d0).2.2
  exact ⟨_, n1, aux_sym_543, fun e => have ⟨n, c, o⟩ := top _ (all e.1) e.2; aux_eq_lem_1849 n n1 c (o.trans aux_sym_543.symm)⟩

theorem AuxNs2334.aux_lem_9355 {e e'} (he : C.Edge e e') {g : F} (hg : g ∈ T ((C.S e.1).δ e.2) (C.q e.1 e.2))
    (n : (C.S e.1).w e.2 g ≠ 0) : (C.S e'.1).w e'.2 g ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧
      aux_sym_6360 ((C.S e'.1).w e'.2 g) = aux_sym_6360 ((C.S e.1).w e.2 g) - l * aux_sym_9748 ((C.S e.1).w e.2 g) :=
  have ⟨_, _, l, hl, h⟩ := C.edge e e' he
  ⟨by simpa using n, l, hl, (h g hg).2.1⟩

theorem aux_sym_9970.aux_decl_290 {u : Fin 4 → F} (s : aux_sym_9970 D u) (σ : Equiv.Perm (Fin 4)) : aux_sym_9970 D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans s.eq
  ne _ := s.ne _
  off _ _ h := s.off _ _ (σ.injective.ne h)
  aux_sym_8187 := have ⟨i, j, h⟩ := s.aux_sym_8187; ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem AuxNs2334.aux_decl_308 {u : Fin 4 → F} (s : aux_sym_9970 D u) (hB : aux_sym_363 u ⊆ B) (x : C.V) : Nonempty (C.S x).Dir :=
  have ⟨i, j, h⟩ := s.aux_sym_8187
  have ⟨_, d, _⟩ := C.full _ (hB (.inl ⟨i, rfl⟩)) _ (hB (.inl ⟨j, rfl⟩)) h
  C.aux_sym_10485 (fun x => Nonempty (C.S x).Dir) (fun _ e' _ _ => ⟨e'.2⟩) ⟨d⟩ x

theorem prod_eq_of_valuation_lem_10 (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (E : F) :
    aux_sym_344 w (u ∘ σ) E = (w ((∏ i, u i) ^ 2 / u (σ 0)) * w E ^ 7) ^ 7 := by
  unfold aux_sym_344
  rw [show ∏ i, (u ∘ σ) i = ∏ i, u i from Equiv.prod_comp σ u, ← map_pow w E, ← map_mul]
  congr 2
  simp only [Function.comp]; ring

end aux_sym_5167.aux_sym_6426
