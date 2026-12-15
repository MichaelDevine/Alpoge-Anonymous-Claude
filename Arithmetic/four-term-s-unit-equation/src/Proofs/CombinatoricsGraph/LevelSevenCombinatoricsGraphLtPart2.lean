import Proofs.CoreArithmetic.LevelSevenArtinGaloisLe

namespace Arithmetic2.LevelSeven
open Arithmetic2.CoreArithmeticNs2070 Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem CoreArithmeticNs212.combinatorics_graph_lt_lem_84 {p : ℕ} (S : CoreArithmeticNs212 p K F D) (d : S.Dir) {g h : F} (H : S.polynomial_rings_lt_lem_158 g < S.polynomial_rings_lt_lem_158 h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by rintro rfl; simp at H
  rcases eq_or_ne g 0 with rfl | hg
  · simpa [zero_lt_iff] using hh
  rw [combinatorics_graph_iff_lem_280 (by simpa using hg) (by simpa using hh)] at H ⊢
  rw [S.size, S.size]
  exact H.imp_right fun c => absurd c.2 (by rw [S.prop_fld_810, S.prop_fld_810]; exact lt_irrefl _)

theorem combinatorics_graph_eq_zero_of_supp_sum_lem {ι : Type} {f : ι → ℤ} (hf : f.support.Finite) (h0 : ∀ i, 0 ≤ f i) (hs : ∑ᶠ i, f i ≤ 0)
    (i : ι) : f i = 0 :=
  le_antisymm ((single_le_finsum i hf h0).trans hs) (h0 i)

variable {B : Set F} {T : (F → F) → (F → F) → Set F} (C : CombinatoricsGraphNs340 D B T)

theorem CombinatoricsGraphNs340.MatrixLinearNs2798 (P : C.V → Prop) (h : ∀ e e', C.Edge e e' → P e.1 → P e'.1) {x : C.V} (hx : P x) (y : C.V) :
    P y := by
  have key : ∀ z, P C.root ↔ P z := fun z => by
    induction C.conn z with
    | refl => rfl
    | tail _ e ih => obtain ⟨d, d', e⟩ := e; exact ih.trans ⟨h _ _ e, h _ _ (C.symm _ _ e)⟩
  exact (key y).1 ((key x).2 hx)

theorem CombinatoricsGraphNs340.max (val : (Σ x, (C.S x).Dir) → Γ) (b : ℝ → Prop) (hb : ∀ r s, b r → r ≤ s → b s)
    (h1 : ∀ x d, val ⟨x, d⟩ ≠ 0 → b (matrixLinearDef_900 (val ⟨x, d⟩)) → (∀ d', val ⟨x, d'⟩ ≠ 0 ∧ matrixLinearDef_900 (val ⟨x, d'⟩) = matrixLinearDef_900 (val ⟨x, d⟩)) ∧
      ((∀ d', 0 ≤ IsPolynomialRingsIffPred48 (val ⟨x, d'⟩)) → ∀ d', IsPolynomialRingsIffPred48 (val ⟨x, d'⟩) = 0))
    (h2 : ∀ e e', C.Edge e e' → val e ≠ 0 → val e' ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧ matrixLinearDef_900 (val e') = matrixLinearDef_900 (val e) - l * IsPolynomialRingsIffPred48 (val e))
    (h3 : ∀ e, (∃ e', C.Edge e e') ∨ 0 ≤ IsPolynomialRingsIffPred48 (val e)) {e0} (n0 : val e0 ≠ 0) (matrix_linear_eq_lem_4104 : b (matrixLinearDef_900 (val e0))) :
    ∃ Y, Y ≠ 0 ∧ IsPolynomialRingsIffPred48 Y = 0 ∧ ∀ e, val e = Y := by
  have := C.finite
  let A : Set C.V := {x | ∃ d, val ⟨x, d⟩ ≠ 0 ∧ b (matrixLinearDef_900 (val ⟨x, d⟩))}
  let m : C.V → ℝ := fun x => if h : x ∈ A then matrixLinearDef_900 (val ⟨x, h.choose⟩) else 0
  have hm : ∀ x d, val ⟨x, d⟩ ≠ 0 → b (matrixLinearDef_900 (val ⟨x, d⟩)) → m x = matrixLinearDef_900 (val ⟨x, d⟩) := fun x d n c => by
    have h : x ∈ A := ⟨d, n, c⟩
    simp only [m, dif_pos h]
    exact ((h1 x d n c).1 _).2
  obtain ⟨x0, ⟨d0, n1, mvpoly_poly_eq_lem_1986⟩, hx⟩ := Set.exists_max_image A m (Set.toFinite _) ⟨e0.1, e0.2, n0, matrix_linear_eq_lem_4104⟩
  rw [hm x0 d0 n1 mvpoly_poly_eq_lem_1986] at hx
  set M := matrixLinearDef_900 (val ⟨x0, d0⟩)
  have top : ∀ x, (∃ d, val ⟨x, d⟩ ≠ 0 ∧ matrixLinearDef_900 (val ⟨x, d⟩) = M) →
      ∀ d, val ⟨x, d⟩ ≠ 0 ∧ matrixLinearDef_900 (val ⟨x, d⟩) = M ∧ IsPolynomialRingsIffPred48 (val ⟨x, d⟩) = 0 := by
    rintro x ⟨d, n, c⟩
    obtain ⟨p, q⟩ := h1 x d n (c ▸ mvpoly_poly_eq_lem_1986)
    refine fun d' => ⟨(p d').1, (p d').2.trans c, q (fun d' => ?_) d'⟩
    rcases h3 ⟨x, d'⟩ with ⟨e', he⟩ | h
    · obtain ⟨n', l, hl, el⟩ := h2 _ _ he (p d').1
      by_contra hn
      have : (IsPolynomialRingsIffPred48 (val ⟨x, d'⟩) : ℝ) < 0 := by exact_mod_cast not_le.1 hn
      have lt : M < matrixLinearDef_900 (val e') := by rw [el, (p d').2, c]; nlinarith
      have matrix_det_ne_zero_of_lin_indep_lem_4 := hb _ _ mvpoly_poly_eq_lem_1986 lt.le
      exact absurd (hm e'.1 e'.2 n' matrix_det_ne_zero_of_lin_indep_lem_4 ▸ hx e'.1 ⟨e'.2, n', matrix_det_ne_zero_of_lin_indep_lem_4⟩) (not_le.2 lt)
    · exact h
  have all := C.MatrixLinearNs2798 (fun x => ∃ d, val ⟨x, d⟩ ≠ 0 ∧ matrixLinearDef_900 (val ⟨x, d⟩) = M) (fun e e' he h => by
    obtain ⟨n, c, o⟩ := top _ h e.2
    obtain ⟨n', l, -, el⟩ := h2 _ _ he n
    exact ⟨e'.2, n', by rw [el, show IsPolynomialRingsIffPred48 (val e) = 0 from o, show matrixLinearDef_900 (val e) = M from c]; simp⟩) ⟨d0, n1, rfl⟩
  have artin_galois_eq_lem_252 := (top _ (all x0) d0).2.2
  exact ⟨_, n1, artin_galois_eq_lem_252, fun e => have ⟨n, c, o⟩ := top _ (all e.1) e.2; combinatorics_graph_iff_lem_46 n n1 c (o.trans artin_galois_eq_lem_252.symm)⟩

theorem CombinatoricsGraphNs340.core_arithmetic_lt_lem_230 {e e'} (he : C.Edge e e') {g : F} (hg : g ∈ T ((C.S e.1).δ e.2) (C.q e.1 e.2))
    (n : (C.S e.1).w e.2 g ≠ 0) : (C.S e'.1).w e'.2 g ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧
      matrixLinearDef_900 ((C.S e'.1).w e'.2 g) = matrixLinearDef_900 ((C.S e.1).w e.2 g) - l * IsPolynomialRingsIffPred48 ((C.S e.1).w e.2 g) :=
  have ⟨_, _, l, hl, h⟩ := C.edge e e' he
  ⟨by simpa using n, l, hl, (h g hg).2.1⟩

theorem CoreArithmeticOneNs.combinatoricsGraphDef_24 {u : Fin 4 → F} (s : CoreArithmeticOneNs D u) (σ : Equiv.Perm (Fin 4)) : CoreArithmeticOneNs D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans s.eq
  ne _ := s.ne _
  off _ _ h := s.off _ _ (σ.injective.ne h)
  core_arithmetic_exists_lem_1016 := have ⟨i, j, h⟩ := s.core_arithmetic_exists_lem_1016; ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem CombinatoricsGraphNs340.derivDef_6 {u : Fin 4 → F} (s : CoreArithmeticOneNs D u) (hB : ArtinGaloisStruct12 u ⊆ B) (x : C.V) : Nonempty (C.S x).Dir :=
  have ⟨i, j, h⟩ := s.core_arithmetic_exists_lem_1016
  have ⟨_, d, _⟩ := C.full _ (hB (.inl ⟨i, rfl⟩)) _ (hB (.inl ⟨j, rfl⟩)) h
  C.MatrixLinearNs2798 (fun x => Nonempty (C.S x).Dir) (fun _ e' _ _ => ⟨e'.2⟩) ⟨d⟩ x

theorem prod_eq_lem_546 (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (E : F) :
    nu_2 w (u ∘ σ) E = (w ((∏ i, u i) ^ 2 / u (σ 0)) * w E ^ 7) ^ 7 := by
  unfold nu_2
  rw [show ∏ i, (u ∘ σ) i = ∏ i, u i from Equiv.prod_comp σ u, ← map_pow w E, ← map_mul]
  congr 2
  simp only [Function.comp]; ring

end Arithmetic2.LevelSeven
