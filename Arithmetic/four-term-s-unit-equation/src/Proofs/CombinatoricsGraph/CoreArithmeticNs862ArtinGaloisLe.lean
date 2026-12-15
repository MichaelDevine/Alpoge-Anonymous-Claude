import Proofs.CoreArithmetic.CoreArithmeticNs862SumStruct104

noncomputable section

namespace Arithmetic2.CoreArithmeticNs862

open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Arithmetic2.LevelSeven
open Equiv

namespace CombinatoricsGraphNs956

section
theorem artin_galois_le_of_val_lem {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : a ≤ b ↔ matrixLinearDef_900 a < matrixLinearDef_900 b ∨ (matrixLinearDef_900 a = matrixLinearDef_900 b ∧ IsPolynomialRingsIffPred48 b ≤ IsPolynomialRingsIffPred48
    a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe,
      WithZero.coe_le_coe,
    neg_le_neg_iff]
  exact Prod.Lex.le_iff

theorem combinatorics_graph_iff_lem_46 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : matrixLinearDef_900 a = matrixLinearDef_900 b) (h' : IsPolynomialRingsIffPred48 a = IsPolynomialRingsIffPred48 b) : a = b :=
  le_antisymm ((artin_galois_le_of_val_lem ha hb).2 (.inr ⟨h, h'.ge⟩)) ((artin_galois_le_of_val_lem hb ha).2 (.inr ⟨h.symm, h'.le⟩))

theorem combinatorics_graph_iff_lem_280 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : a < b ↔ matrixLinearDef_900 a < matrixLinearDef_900 b ∨ (matrixLinearDef_900 a = matrixLinearDef_900 b ∧ IsPolynomialRingsIffPred48 b < IsPolynomialRingsIffPred48
    a) := by
  rw [← not_le, artin_galois_le_of_val_lem hb ha]
  constructor
  · intro h
    rcases lt_trichotomy (matrixLinearDef_900 a) (matrixLinearDef_900 b) with c | c | c
    · exact .inl c
    · exact .inr ⟨c, not_le.1 fun e => h (.inr ⟨c.symm, e⟩)⟩
    · exact (h (.inl c)).elim
  · rintro (c | ⟨c, e⟩) (f | ⟨f, g⟩) <;> first | linarith | omega

theorem artin_galois_le_lem_1172 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : matrixLinearDef_900 (a * b) = matrixLinearDef_900 a + matrixLinearDef_900 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [← WithZero.coe_mul, matrixLinearDef_900, WithZero.coe_ne_zero, dif_neg, not_false_eq_true,
      WithZero.unzero_coe]
  rfl

theorem artin_galois_ne_zero_lem_252 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : IsPolynomialRingsIffPred48 (a * b) = IsPolynomialRingsIffPred48 a + IsPolynomialRingsIffPred48 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [← WithZero.coe_mul, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dif_neg, not_false_eq_true,
      WithZero.unzero_coe]
  exact neg_add _ _

theorem matrix_linear_eq_zero_lem_146 : matrixLinearDef_900 1 = 0 := by have := artin_galois_le_lem_1172 one_ne_zero one_ne_zero; simp at this; exact this
theorem norm_eventually_lem_12 : IsPolynomialRingsIffPred48 1 = 0 := by have := artin_galois_ne_zero_lem_252 one_ne_zero one_ne_zero; simp at this; exact this
theorem card_eq_lem_550 {a : Γ} (ha : a ≠ 0) (n : ℕ) : matrixLinearDef_900 (a ^ n) = n * matrixLinearDef_900 a := by
  induction n with
  | zero => simp [matrix_linear_eq_zero_lem_146]
  | succ n h => rw [pow_succ, artin_galois_le_lem_1172 (pow_ne_zero _ ha) ha, h]; push_cast; ring
theorem abs_ne_zero_lem_230 {a : Γ} (ha : a ≠ 0) (n : ℕ) : IsPolynomialRingsIffPred48 (a ^ n) = n * IsPolynomialRingsIffPred48 a := by
  induction n with
  | zero => simp [norm_eventually_lem_12]
  | succ n h => rw [pow_succ, artin_galois_ne_zero_lem_252 (pow_ne_zero _ ha) ha, h]; push_cast; ring
theorem combinatorics_graph_ne_zero_lem_146 (r : ℝ) : ∃ Y : Γ, Y ≠ 0 ∧ matrixLinearDef_900 Y = r ∧ IsPolynomialRingsIffPred48 Y = 0 :=
  ⟨((Multiplicative.ofAdd (toLex (r, 0)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ), WithZero.coe_ne_zero, by
      simp [matrixLinearDef_900], by simp [IsPolynomialRingsIffPred48]⟩

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem polynomial_rings_eq_lem_5668 (N : ℕ) (L : List F) : (IsPolynomialRingsLePred30 N L).Finite := by
  have h : {e : Fin L.length → ℤ | ∀ i, e i ∈ Set.Icc (-(N : ℤ)) N}.Finite :=
    Set.Finite.pi' fun _ => Set.finite_Icc _ _
  refine (h.image fun e => ∏ i, L.get i ^ e i).subset ?_
  rintro g ⟨e, he, rfl⟩
  exact ⟨e, fun i => abs_le.1 (he i), rfl⟩

theorem card_le_lem_556 {N : ℕ} (hN : 0 < N) {L : List F} {a : F} (ha : a ∈ L) : a ∈ IsPolynomialRingsLePred30 N L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  refine ⟨fun t => if t = i then 1 else 0, fun t => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp; omega
  · rw [Finset.prod_eq_single i] <;> simp +contextual

theorem combinatorics_graph_mem_lem_190 {N : ℕ} (hN : 0 < N) {L : List F} {a b : F} (ha : a ∈ L) (hb : b ∈ L) (h0 : b
    ≠ 0) :
    a / b ∈ IsPolynomialRingsLePred30 N L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  obtain ⟨j, rfl⟩ := List.get_of_mem hb
  by_cases h : i = j
  · subst h; exact ⟨0, fun t => by simp, by rw [div_self h0]; simp⟩
  refine ⟨fun t => if t = i then 1 else if t = j then -1 else 0, fun t => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp <;> omega
  · rw [Finset.prod_eq_mul i j h] <;> simp +contextual [Ne.symm h, div_eq_mul_inv]

theorem abs_lt_lem_226 (u : Fin 4 → F) : (LevelSeven.ArtinGaloisStruct12 u).Finite :=
  ((Set.finite_range u).union (Set.finite_range fun c : Fin 4 × Fin 4 => u c.1 + u c.2)).subset <|
      by
    rintro g (⟨i, rfl⟩ | ⟨i, j, rfl⟩)
    exacts [.inl ⟨i, rfl⟩, .inr ⟨(i, j), rfl⟩]

theorem combinatorics_graph_mem_lem_4 (D : Derivation K F F) (δ : F → F) (u : Fin 4 → F) (i : Fin 4) : u i ∈ LevelSeven.complex_analytic_eq_lem_98
    D δ u := by
  unfold LevelSeven.complex_analytic_eq_lem_98
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨i,
      rfl⟩)))

theorem card_eq_lem_2 {D : Derivation K F F} {δ : F → F} {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) {w v :
    Valuation F Γ}
    (h : ∀ g ∈ LevelSeven.sum_eq_lem_2612 D δ u, IsPolynomialRingsIffPred48 (w g) = IsPolynomialRingsIffPred48 (v g) ∧ (w g ≤ 1 → v g ≤ 1)) (i : Fin 4) : nat_deg_exists_lem w u i
        = nat_deg_exists_lem v u i := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (u i)
  have core_arithmetic_eq_lem_15176 : norm_le_lem v u = v (u j) := by
    refine le_antisymm (Finset.sup_le fun k _ => ?_) (Finset.le_sup (f := fun i => v (u i))
        (Finset.mem_univ j))
    have h1 := (h _ (combinatorics_graph_mem_lem_190 (by norm_num) (combinatorics_graph_mem_lem_4 D δ u k) (combinatorics_graph_mem_lem_4 D δ u j) (hu
        j))).2
    rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [hu j])), div_le_one₀ (zero_lt_iff.2
        (by simp [hu j]))] at h1
    exact h1 (hj ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k))
  have e := fun k => (h _ (card_le_lem_556 (by norm_num) (combinatorics_graph_mem_lem_4 D δ u k))).1
  unfold nat_deg_exists_lem
  rw [core_arithmetic_eq_lem_15176, show norm_le_lem w u = w (u j) from hj, e, e]

variable {D : Derivation K F F}

theorem combinatorics_graph_lt_lem_242 {p : ℕ} (S : CoreArithmeticNs212 p K F D) (d : S.Dir) {g h : F} (H : S.polynomial_rings_lt_lem_158 g < S.polynomial_rings_lt_lem_158 h) : S.w d g
    < S.w d h := by
  have hh : h ≠ 0 := by rintro rfl; simp at H
  rcases eq_or_ne g 0 with rfl | hg
  · simpa [zero_lt_iff] using hh
  rw [combinatorics_graph_iff_lem_280 (by simpa using hg) (by simpa using hh)] at H ⊢
  rw [S.size, S.size]
  exact H.imp_right fun c => absurd c.2 (by rw [S.prop_fld_810, S.prop_fld_810]; exact lt_irrefl _)

theorem combinatorics_graph_eq_zero_of_supp_sum_lem {ι : Type} {f : ι → ℤ} (hf : f.support.Finite) (h0 : ∀ i, 0 ≤ f i) (hs : ∑ᶠ
    i, f i ≤ 0)
    (i : ι) : f i = 0 :=
  le_antisymm ((single_le_finsum i hf h0).trans hs) (h0 i)

variable {B : Set F} {T : (F → F) → (F → F) → Set F} (C : CombinatoricsGraphNs340 D B T)

theorem combinatorics_graph_prop_lem_1270 (P : C.V → Prop) (h : ∀ e e', C.Edge e e' → P e.1 → P e'.1) {x : C.V} (hx : P x)
    (y : C.V) :
    P y := by
  have key : ∀ z, P C.root ↔ P z := fun z => by
    induction C.conn z with
    | refl => rfl
    | tail _ e ih => obtain ⟨d, d', e⟩ := e; exact ih.trans ⟨h _ _ e, h _ _ (C.symm _ _ e)⟩
  exact (key y).1 ((key x).2 hx)

theorem combinatorics_graph_prop_lem_1082 (val : (Σ x, (C.S x).Dir) → Γ) (b : ℝ → Prop) (hb : ∀ r s, b r → r ≤ s → b s)
    (h1 : ∀ x d, val ⟨x, d⟩ ≠ 0 → b (matrixLinearDef_900 (val ⟨x, d⟩)) → (∀ d', val ⟨x, d'⟩ ≠ 0 ∧ matrixLinearDef_900 (val ⟨x, d'⟩) =
        matrixLinearDef_900 (val ⟨x, d⟩)) ∧
      ((∀ d', 0 ≤ IsPolynomialRingsIffPred48 (val ⟨x, d'⟩)) → ∀ d', IsPolynomialRingsIffPred48 (val ⟨x, d'⟩) = 0))
    (h2 : ∀ e e', C.Edge e e' → val e ≠ 0 → val e' ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧ matrixLinearDef_900 (val e') = matrixLinearDef_900 (val e) -
        l * IsPolynomialRingsIffPred48 (val e))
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
  have all := combinatorics_graph_prop_lem_1270 C (fun x => ∃ d, val ⟨x, d⟩ ≠ 0 ∧ matrixLinearDef_900 (val ⟨x, d⟩) = M) (fun e e' he h =>
      by
    obtain ⟨n, c, o⟩ := top _ h e.2
    obtain ⟨n', l, -, el⟩ := h2 _ _ he n
    exact ⟨e'.2, n', by rw [el, show IsPolynomialRingsIffPred48 (val e) = 0 from o, show matrixLinearDef_900 (val e) = M from c]; simp⟩) ⟨d0,
        n1, rfl⟩
  have artin_galois_eq_lem_252 := (top _ (all x0) d0).2.2
  exact ⟨_, n1, artin_galois_eq_lem_252, fun e => have ⟨n, c, o⟩ := top _ (all e.1) e.2; combinatorics_graph_iff_lem_46 n n1 c (o.trans
      artin_galois_eq_lem_252.symm)⟩

theorem combinatorics_graph_lt_lem_514 {e e'} (he : C.Edge e e') {g : F} (hg : g ∈ T ((C.S e.1).δ e.2) (C.q e.1 e.2))
    (n : (C.S e.1).w e.2 g ≠ 0) : (C.S e'.1).w e'.2 g ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧
      matrixLinearDef_900 ((C.S e'.1).w e'.2 g) = matrixLinearDef_900 ((C.S e.1).w e.2 g) - l * IsPolynomialRingsIffPred48 ((C.S e.1).w e.2 g) :=
  have ⟨_, _, l, hl, h⟩ := C.edge e e' he
  ⟨by simpa using n, l, hl, (h g hg).2.1⟩

theorem core_arithmetic_prop_lem_2034 {u : Fin 4 → F} (s : LevelSeven.CoreArithmeticOneNs D u) (σ : Equiv.Perm (Fin 4)) : LevelSeven.CoreArithmeticOneNs D (u ∘ σ)
    where
  eq := (Equiv.sum_comp σ u).trans s.eq
  ne _ := s.ne _
  off _ _ h := s.off _ _ (σ.injective.ne h)
  core_arithmetic_exists_lem_1016 := have ⟨i, j, h⟩ := s.core_arithmetic_exists_lem_1016; ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem combinatorics_graph_nonempty_lem_8 {u : Fin 4 → F} (s : LevelSeven.CoreArithmeticOneNs D u) (hB : LevelSeven.ArtinGaloisStruct12 u ⊆ B) (x : C.V) : Nonempty
    (C.S x).Dir :=
  have ⟨i, j, h⟩ := s.core_arithmetic_exists_lem_1016
  have ⟨_, d, _⟩ := C.full _ (hB (.inl ⟨i, rfl⟩)) _ (hB (.inl ⟨j, rfl⟩)) h
  combinatorics_graph_prop_lem_1270 C (fun x => Nonempty (C.S x).Dir) (fun _ e' _ _ => ⟨e'.2⟩) ⟨d⟩ x

theorem prod_eq_lem_546 (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (E : F) :
    nu_2 w (u ∘ σ) E = (w ((∏ i, u i) ^ 2 / u (σ 0)) * w E ^ 7) ^ 7 := by
  unfold nu_2
  rw [show ∏ i, (u ∘ σ) i = ∏ i, u i from Equiv.prod_comp σ u, ← map_pow w E, ← map_mul]
  congr 2
  simp only [Function.comp]; ring
end

theorem combinatorics_graph_iff_lem_392 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (S : CoreArithmeticNs212 2 K F D) (hS : ¬ ConvexMeasureNs1152 u S) (d : S.Dir)
    (k : Fin 4) : S.polynomial_rings_lt_lem_158 (u k) = norm_le_lem S.polynomial_rings_lt_lem_158 u ↔ ∀ m, S.w d (u m) ≤ S.w d (u k) := by
  have h1 : ∀ c : K, S.polynomial_rings_lt_lem_158 (algebraMap K F c) ≤ 1 → S.w d (algebraMap K F c) ≤ 1 := by
    intro c h
    rcases eq_or_ne (algebraMap K F c) 0 with h0 | h0
    · simp [h0]
    have n0 : S.polynomial_rings_lt_lem_158 (algebraMap K F c) ≠ 0 := by simpa using h0
    have nd : S.w d (algebraMap K F c) ≠ 0 := by simpa using h0
    rw [artin_galois_le_of_val_lem n0 one_ne_zero] at h
    rw [artin_galois_le_of_val_lem nd one_ne_zero, S.size, S.const, norm_eventually_lem_12]
    rcases h with h | h
    · exact .inl h
    · exact .inr ⟨h.1, le_rfl⟩
  have h2 : ∀ g, S.polynomial_rings_lt_lem_158 g < 1 → S.w d g < 1 := fun g h => by
    simpa using combinatorics_graph_lt_lem_242 S d (g := g) (h := 1) (by simpa using h)
  have hle : ∀ m, S.polynomial_rings_lt_lem_158 (u m) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 u := fun m =>
    Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (u i)) (Finset.mem_univ m)
  have pos : ∀ m, 0 < S.w d (u m) := fun m => zero_lt_iff.2 (by simpa using hu m)
  unfold ConvexMeasureNs1152 at hS
  push Not at hS
  constructor
  · intro hk m
    by_cases hm : S.polynomial_rings_lt_lem_158 (u m) = norm_le_lem S.polynomial_rings_lt_lem_158 u
    · obtain ⟨c, hc⟩ := hS k m hk
      have g1 : S.polynomial_rings_lt_lem_158 (u m / u k) = 1 := by
        rw [map_div₀, hm, hk, div_self]
        rw [← hk]; simpa using hu k
      have c1 : S.polynomial_rings_lt_lem_158 (algebraMap K F c) ≤ 1 := by
        have := S.polynomial_rings_lt_lem_158.map_sub (u m / u k) (u m / u k - algebraMap K F c)
        rw [sub_sub_cancel, g1] at this
        exact this.trans (max_le le_rfl hc.le)
      have := S.w d |>.map_add (u m / u k - algebraMap K F c) (algebraMap K F c)
      rw [sub_add_cancel] at this
      have h3 := this.trans (max_le (h2 _ hc).le (h1 c c1))
      rwa [map_div₀, div_le_one₀ (pos k)] at h3
    · have lt : S.polynomial_rings_lt_lem_158 (u m) < S.polynomial_rings_lt_lem_158 (u k) := hk ▸ lt_of_le_of_ne (hle m) hm
      exact (combinatorics_graph_lt_lem_242 S d lt).le
  · intro h
    by_contra hk
    obtain ⟨i, -, hi⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => S.polynomial_rings_lt_lem_158 (u i)
    have lt : S.polynomial_rings_lt_lem_158 (u k) < S.polynomial_rings_lt_lem_158 (u i) := by
      have : S.polynomial_rings_lt_lem_158 (u i) = norm_le_lem S.polynomial_rings_lt_lem_158 u := hi.symm
      exact this ▸ lt_of_le_of_ne (hle k) hk
    exact absurd (h i) (not_le.2 (combinatorics_graph_lt_lem_242 S d lt))

theorem combinatorics_graph_exists_lem_122 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven.CoreArithmeticOneNs D u) {B : Set F} (hB : IsAbsProdExistsPred2 D u ⊆ B)
    (C : CombinatoricsGraphNs340 D B fun δ _ => wittSubspaceDef_4 D δ u) : ∃ x, ConvexMeasureNs1152 u (C.S x) := by
  by_contra hno
  push Not at hno
  have hu := hs.ne
  have hmem : ∀ (δ : F → F) (m k : Fin 4), u m / u k ∈ wittSubspaceDef_4 D δ u := fun δ m k =>
    combinatorics_graph_mem_lem_190 (by norm_num) (List.mem_append_left _ (combinatorics_graph_mem_lem_4 D δ u m))
      (List.mem_append_left _ (combinatorics_graph_mem_lem_4 D δ u k)) (hu k)
  have conv : ∀ (w : Valuation F Γ) (m k : Fin 4), w (u m / u k) ≤ 1 ↔ w (u m) ≤ w (u k) :=
    fun w m k => by rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa using hu k))]
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => (C.S C.root).polynomial_rings_lt_lem_158 (u i)
  have top : ∀ x, (C.S x).polynomial_rings_lt_lem_158 (u i) = norm_le_lem (C.S x).polynomial_rings_lt_lem_158 u := by
    intro x
    refine combinatorics_graph_prop_lem_1270 C (fun x => (C.S x).polynomial_rings_lt_lem_158 (u i) = norm_le_lem (C.S x).polynomial_rings_lt_lem_158 u) (fun e e' he h => ?_)
      (x := C.root) hi.symm x
    obtain ⟨-, -, len, -, H⟩ := C.edge e e' he
    have a := (combinatorics_graph_iff_lem_392 hu _ (hno e.1) e.2 i).1 h
    refine (combinatorics_graph_iff_lem_392 hu _ (hno e'.1) e'.2 i).2 fun m => ?_
    exact (conv _ m i).1 (((H _ (hmem _ m i)).2.2).1 ((conv _ m i).2 (a m)))
  have hD : ∀ m, D (u i / u m) = 0 := by
    intro m
    by_contra hD
    obtain ⟨x, d, lt⟩ := C.full _ (hB (.inl (.inl ⟨i, rfl⟩))) _ (hB (.inl (.inl ⟨m, rfl⟩))) hD
    exact absurd ((combinatorics_graph_iff_lem_392 hu _ (hno x) d i).1 (top x) m) (not_le.2 lt)
  obtain ⟨a, b, hab⟩ := hs.core_arithmetic_exists_lem_1016
  apply hab
  have e : u a / u b = (u i / u b) / (u i / u a) := by
    have := hu a; have := hu b; have := hu i; field_simp
  rw [e, Derivation.leibniz_div, hD, hD]
  simp

theorem combinatorics_graph_iff_lem_326 {len : ℝ} {a a' b b' : Γ}
    (ha : (a = 0 ↔ a' = 0) ∧ IsPolynomialRingsIffPred48 a' = -IsPolynomialRingsIffPred48 a ∧ matrixLinearDef_900 a' = matrixLinearDef_900 a - len * IsPolynomialRingsIffPred48 a)
    (hb : (b = 0 ↔ b' = 0) ∧ IsPolynomialRingsIffPred48 b' = -IsPolynomialRingsIffPred48 b ∧ matrixLinearDef_900 b' = matrixLinearDef_900 b - len * IsPolynomialRingsIffPred48 b) :
    (a * b = 0 ↔ a' * b' = 0) ∧ IsPolynomialRingsIffPred48 (a' * b') = -IsPolynomialRingsIffPred48 (a * b) ∧
      matrixLinearDef_900 (a' * b') = matrixLinearDef_900 (a * b) - len * IsPolynomialRingsIffPred48 (a * b) := by
  by_cases h0 : a = 0 ∨ b = 0
  · have h_deriv_hyp_28 : a' = 0 ∨ b' = 0 := h0.imp ha.1.1 hb.1.1
    have e1 : a * b = 0 := mul_eq_zero.2 h0
    have e2 : a' * b' = 0 := mul_eq_zero.2 h_deriv_hyp_28
    rw [e1, e2]
    simp [IsPolynomialRingsIffPred48, matrixLinearDef_900]
  · rw [not_or] at h0
    have na' : a' ≠ 0 := fun h => h0.1 (ha.1.2 h)
    have tac_step : b' ≠ 0 := fun h => h0.2 (hb.1.2 h)
    refine ⟨⟨fun h => absurd h (mul_ne_zero h0.1 h0.2),
      fun h => absurd h (mul_ne_zero na' tac_step)⟩, ?_, ?_⟩
    · rw [artin_galois_ne_zero_lem_252 na' tac_step, artin_galois_ne_zero_lem_252 h0.1 h0.2, ha.2.1, hb.2.1]; ring
    · rw [artin_galois_le_lem_1172 na' tac_step, artin_galois_le_lem_1172 h0.1 h0.2, artin_galois_ne_zero_lem_252 h0.1 h0.2, ha.2.2, hb.2.2]; push_cast; ring

theorem combinatorics_graph_iff_lem_180 {len : ℝ} {a a' : Γ}
    (ha : (a = 0 ↔ a' = 0) ∧ IsPolynomialRingsIffPred48 a' = -IsPolynomialRingsIffPred48 a ∧ matrixLinearDef_900 a' = matrixLinearDef_900 a - len * IsPolynomialRingsIffPred48 a) (n : ℕ) :
    (a ^ n = 0 ↔ a' ^ n = 0) ∧ IsPolynomialRingsIffPred48 (a' ^ n) = -IsPolynomialRingsIffPred48 (a ^ n) ∧
      matrixLinearDef_900 (a' ^ n) = matrixLinearDef_900 (a ^ n) - len * IsPolynomialRingsIffPred48 (a ^ n) := by
  induction n with
  | zero => simp [norm_eventually_lem_12, matrix_linear_eq_zero_lem_146]
  | succ n ih => rw [pow_succ, pow_succ]; exact combinatorics_graph_iff_lem_326 ih ha

theorem combinatorics_graph_iff_lem_152 {len : ℝ} {a a' b b' : Γ}
    (ha : (a = 0 ↔ a' = 0) ∧ IsPolynomialRingsIffPred48 a' = -IsPolynomialRingsIffPred48 a ∧ matrixLinearDef_900 a' = matrixLinearDef_900 a - len * IsPolynomialRingsIffPred48 a)
    (hb : (b = 0 ↔ b' = 0) ∧ IsPolynomialRingsIffPred48 b' = -IsPolynomialRingsIffPred48 b ∧ matrixLinearDef_900 b' = matrixLinearDef_900 b - len * IsPolynomialRingsIffPred48 b) (nb : b ≠ 0) :
    (a / b = 0 ↔ a' / b' = 0) ∧ IsPolynomialRingsIffPred48 (a' / b') = -IsPolynomialRingsIffPred48 (a / b) ∧
      matrixLinearDef_900 (a' / b') = matrixLinearDef_900 (a / b) - len * IsPolynomialRingsIffPred48 (a / b) := by
  have tac_step : b' ≠ 0 := fun h => nb (hb.1.2 h)
  have inv : ∀ c : Γ, c ≠ 0 → IsPolynomialRingsIffPred48 c⁻¹ = -IsPolynomialRingsIffPred48 c ∧ matrixLinearDef_900 c⁻¹ = -matrixLinearDef_900 c := fun c hc => by
    have h1 := artin_galois_ne_zero_lem_252 (inv_ne_zero hc) hc
    have h2 := artin_galois_le_lem_1172 (inv_ne_zero hc) hc
    rw [inv_mul_cancel₀ hc, norm_eventually_lem_12] at h1
    rw [inv_mul_cancel₀ hc, matrix_linear_eq_zero_lem_146] at h2
    exact ⟨by linarith, by linarith⟩
  have hi : (b⁻¹ = 0 ↔ b'⁻¹ = 0) ∧ IsPolynomialRingsIffPred48 b'⁻¹ = -IsPolynomialRingsIffPred48 b⁻¹ ∧
      matrixLinearDef_900 b'⁻¹ = matrixLinearDef_900 b⁻¹ - len * IsPolynomialRingsIffPred48 b⁻¹ := by
    refine ⟨by simp [nb, tac_step], ?_, ?_⟩
    · rw [(inv b nb).1, (inv b' tac_step).1, hb.2.1]
    · rw [(inv b nb).2, (inv b' tac_step).2, (inv b nb).1, hb.2.2]; push_cast; ring
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact combinatorics_graph_iff_lem_326 ha hi

theorem combinatorics_graph_eq_lem_1418 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven.CoreArithmeticOneNs D u) (w w' : Valuation F Γ) (δ : F → F)
    (len : ℝ) (H : ∀ g ∈ wittSubspaceDef_4 D δ u, IsPolynomialRingsIffPred48 (w' g) = -IsPolynomialRingsIffPred48 (w g) ∧
      matrixLinearDef_900 (w' g) = matrixLinearDef_900 (w g) - len * IsPolynomialRingsIffPred48 (w g) ∧ (w g ≤ 1 ↔ w' g ≤ 1))
    (b : Fin 4 → F) (hb : b ∈ [u, core_arithmetic_prop_lem_170 u]) :
    IsPolynomialRingsIffPred48 (wittSubspaceDef_750 D w' δ b) = -IsPolynomialRingsIffPred48 (wittSubspaceDef_750 D w δ b) ∧
      matrixLinearDef_900 (wittSubspaceDef_750 D w' δ b) = matrixLinearDef_900 (wittSubspaceDef_750 D w δ b) - len * IsPolynomialRingsIffPred48 (wittSubspaceDef_750 D w δ b) := by
  have G : ∀ g ∈ wittSubspaceDef_4 D δ u, (w g = 0 ↔ w' g = 0) ∧ IsPolynomialRingsIffPred48 (w' g) = -IsPolynomialRingsIffPred48 (w g) ∧
      matrixLinearDef_900 (w' g) = matrixLinearDef_900 (w g) - len * IsPolynomialRingsIffPred48 (w g) := fun g hg =>
    ⟨by simp, (H g hg).1, (H g hg).2.1⟩
  have mu : ∀ i, u i ∈ wittSubspaceDef_4 D δ u := fun i =>
    card_le_lem_556 (by norm_num) (List.mem_append_left _ (combinatorics_graph_mem_lem_4 D δ u i))
  have hA : ∀ i j, w (u i) < w (u j) ↔ w' (u i) < w' (u j) := fun i j => by
    have h := (H _ (combinatorics_graph_mem_lem_190 (by norm_num) (List.mem_append_left _ (combinatorics_graph_mem_lem_4 D δ u j))
      (List.mem_append_left _ (combinatorics_graph_mem_lem_4 D δ u i)) (hs.ne i))).2.2
    rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [hs.ne i])),
      div_le_one₀ (zero_lt_iff.2 (by simp [hs.ne i]))] at h
    rw [← not_le, ← not_le, h]
  have hB : ∀ i j, w (u i) ≤ w (u j) ↔ w' (u i) ≤ w' (u j) := fun i j => by
    rw [← not_lt, ← not_lt, hA]
  obtain ⟨ρ, rfl⟩ : ∃ ρ : Perm (Fin 4), b = u ∘ ρ := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact ⟨1, rfl⟩
    · refine ⟨swap 0 2 * swap 1 3, funext fun i => ?_⟩
      fin_cases i <;> simp [core_arithmetic_prop_lem_170, Equiv.swap_apply_def]
  have h_eq_hyp_608 : core_arithmetic_eq_lem_22340 w (u ∘ ρ) = core_arithmetic_eq_lem_22340 w' (u ∘ ρ) := by
    simp only [core_arithmetic_eq_lem_22340, Function.comp_apply, hA]
  obtain ⟨τ, hτ⟩ : ∃ τ : Perm (Fin 4), core_arithmetic_eq_lem_22340 w (u ∘ ρ) = u ∘ τ := by
    unfold core_arithmetic_eq_lem_22340
    split_ifs
    · exact ⟨ρ * swap 0 1 * swap 2 3, rfl⟩
    · exact ⟨ρ * swap 0 1 * 1, rfl⟩
    · exact ⟨ρ * 1 * swap 2 3, rfl⟩
    · exact ⟨ρ * 1 * 1, rfl⟩
  unfold wittSubspaceDef_750
  rw [← h_eq_hyp_608, hτ]
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun i => w ((u ∘ τ) i)
  have hn : norm_le_lem w (u ∘ τ) = w (u (τ k)) := hk
  have hn' : norm_le_lem w' (u ∘ τ) = w' (u (τ k)) :=
    le_antisymm (Finset.sup_le fun i _ => (hB _ _).1
      (hk ▸ Finset.le_sup (f := fun i => w ((u ∘ τ) i)) (Finset.mem_univ i)))
      (Finset.le_sup (f := fun i => w' ((u ∘ τ) i)) (Finset.mem_univ k))
  have my : ∀ c ∈ ({1 / 7, 0} : Set F), absDef_186 D δ (u ∘ τ) c ∈ wittSubspaceDef_4 D δ u := fun c hc => by
    refine card_le_lem_556 (by norm_num) (List.mem_append_right _ (List.mem_flatMap.2
      ⟨⇑τ, by simp, ?_⟩))
    rcases hc with rfl | rfl <;> simp
  unfold IsWittSubspaceLtPred50
  rw [hn, hn']
  simp only [Function.comp_apply, map_mul, map_pow, hA]
  have gy := G _ (my (if w' (u (τ 0)) < w' (u (τ 1)) then 1 / 7 else 0) (by split_ifs <;> simp))
  have r := combinatorics_graph_iff_lem_152 (combinatorics_graph_iff_lem_326 (combinatorics_graph_iff_lem_326 (G _ (mu (τ 0)))
    (G _ (mu (τ 1)))) (combinatorics_graph_iff_lem_180 gy 4)) (combinatorics_graph_iff_lem_180 (G _ (mu (τ k))) 2)
    (pow_ne_zero _ (by simp [hs.ne]))
  exact ⟨r.2.1, r.2.2⟩

theorem combinatorics_graph_lt_lem_214 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven.CoreArithmeticOneNs D u) {B : Set F}
    (C : CombinatoricsGraphNs340 D B fun δ _ => wittSubspaceDef_4 D δ u) (e e' : Σ x, (C.S x).Dir) (he : C.Edge e e') :
    ∃ len : ℝ, 0 < len ∧ ∀ b ∈ [u, core_arithmetic_prop_lem_170 u],
      IsPolynomialRingsIffPred48 (wittSubspaceDef_750 D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) b) = -IsPolynomialRingsIffPred48 (wittSubspaceDef_750 D ((C.S e.1).w e.2) ((C.S e.1).δ
               e.2) b) ∧
      matrixLinearDef_900 (wittSubspaceDef_750 D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) b) = matrixLinearDef_900 (wittSubspaceDef_750 D ((C.S e.1).w e.2) ((C.S e.1).δ
               e.2) b) - len * IsPolynomialRingsIffPred48 (wittSubspaceDef_750 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) b) := by
  obtain ⟨hδ, -, len, hlen, H⟩ := C.edge e e' he
  refine ⟨len, hlen, fun b hb => ?_⟩
  rw [← hδ]
  exact combinatorics_graph_eq_lem_1418 hs _ _ _ len (fun g hg => H g hg) b hb

theorem combinatorics_graph_eq_lem_2826 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    core_arithmetic_eq_lem_22340 w (core_arithmetic_prop_lem_170 u) = core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 w u) := by
  funext i
  by_cases h1 : w (u 1) < w (u 0) <;> by_cases h2 : w (u 3) < w (u 2) <;>
    fin_cases i <;> simp [core_arithmetic_eq_lem_22340, core_arithmetic_prop_lem_170, h1, h2, Equiv.swap_apply_def]

theorem combinatorics_graph_le_lem_474 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (R : Subalgebra K F) (w : Valuation F Γ) (δ : F → F)
    (hR : ∀ g ∈ R, D g ∈ R ∧ δ g ∈ R ∧ 0 ≤ IsPolynomialRingsIffPred48 (w g)) (s : Fin 4 → F)
    (hs : ∀ i, s i ∈ R ∧ (s i)⁻¹ ∈ R) (hl : (lam D s)⁻¹ ∈ R) : 0 ≤ IsPolynomialRingsIffPred48 (IsWittSubspaceLtPred50 D w δ s) := by
  have hc : ∀ c : K, algebraMap K F c ∈ R := R.algebraMap_mem
  have h2 : (2 : F) ∈ R := by have := hc 2; rwa [map_ofNat] at this
  have h2' : (2 : F)⁻¹ ∈ R := by have := hc 2⁻¹; rwa [map_inv₀, map_ofNat] at this
  have hd : ∀ a b : F, a ∈ R → b⁻¹ ∈ R → a / b ∈ R := fun a b ha hb => by
    rw [div_eq_mul_inv]; exact R.mul_mem ha hb
  have log_height_le_lem_26 : ∀ i j, s i / s j ∈ R ∧ (s i / s j)⁻¹ ∈ R := fun i j => by
    rw [inv_div]
    exact ⟨hd _ _ (hs i).1 (hs j).2, hd _ _ (hs j).1 (hs i).2⟩
  have hom : ∀ i j, artinGaloisDef_26 D (s i / s j) ∈ R := fun i j => hd _ _ (hR _ (log_height_le_lem_26 i j).1).1 (log_height_le_lem_26 i j).2
  have htA : artinGaloisDef_970 D s ∈ R := hd _ _ (hom 0 1) hl
  have h_inj_hyp_84 : mvpolyPolyDef_1070 D δ s ∈ R := by
    have a := log_height_le_lem_26 0 1
    have b := log_height_le_lem_26 1 3
    refine hd _ _ (hd _ _ (hd _ _ (R.sub_mem (R.mul_mem (hR _ a.1).2.1 (hR _ b.1).1)
      (R.mul_mem (hR _ b.1).2.1 (hR _ a.1).1)) ?_) h2') hl
    rw [mul_inv]; exact R.mul_mem a.2 b.2
  have hyc : ∀ c : F, c ∈ R → absDef_186 D δ s c ∈ R := fun c hc' => by
    have b := log_height_le_lem_26 1 3
    exact R.add_mem (R.sub_mem (hR _ htA).2.1 (hd _ _ (R.mul_mem (hd _ _ (hR _ b.1).2.1 b.2)
      (hR _ htA).1) hl)) (R.mul_mem (R.mul_mem (R.mul_mem hc' htA) h2) h_inj_hyp_84)
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (s i)
  unfold IsWittSubspaceLtPred50
  rw [show norm_le_lem w s = w (s j) from hj, ← map_pow, ← map_div₀]
  refine (hR _ (hd _ _ (R.mul_mem (R.mul_mem (hs 0).1 (hs 1).1) (R.pow_mem (hyc _ ?_) 4)) ?_)).2.2
  · split_ifs
    · have := hc (1 / 7); rwa [map_div₀, map_one, map_ofNat] at this
    · exact R.zero_mem
  · rw [← inv_pow]; exact R.pow_mem (hs j).2 2

theorem combinatorics_graph_le_lem_2014 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven.CoreArithmeticOneNs D u) (hu : IsWittSubspaceExistsPred316 K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {B : Set F} (hB : IsAbsProdExistsPred2 D u ⊆ B) (C : CombinatoricsGraphNs340 D B fun δ _ => wittSubspaceDef_4 D δ u) {L Θ : Γ}
    (hN : ∀ x, IsCoreArithmeticNeZeroPred28 u (C.S x) L Θ) (IsConvexMeasureExistsPred82 : ∀ x, IsCoreArithmeticLePred266 u (C.S x) Θ) (h_step_hyp_30520 : IsCoreArithmeticNeZeroPred38) (x : C.V) (d : (C.S
        x).Dir)
    (hd : ¬ ∃ e', C.Edge ⟨x, d⟩ e') : ∀ b ∈ [u, core_arithmetic_prop_lem_170 u], 0 ≤ IsPolynomialRingsIffPred48 (wittSubspaceDef_750 D ((C.S x).w d) ((C.S x).δ d)
        b) := by
  intro b hb
  have hb' : b = u ∨ b = core_arithmetic_prop_lem_170 u := by simpa using hb
  rcases C.kinds x d with h | h | h
  · exact absurd h hd
  · obtain ⟨R, hB', hR⟩ := h
    have hlist : ∀ i, ∃ k, b i = u k := fun i => by
      rcases hb' with rfl | rfl
      · exact ⟨i, rfl⟩
      · fin_cases i
        exacts [⟨2, by simp [core_arithmetic_prop_lem_170]⟩, ⟨3, by simp [core_arithmetic_prop_lem_170]⟩, ⟨0, by simp [core_arithmetic_prop_lem_170]⟩,
          ⟨1, by simp [core_arithmetic_prop_lem_170]⟩]
    have h_eq_hyp_608 : ∀ i, ∃ k, core_arithmetic_eq_lem_22340 ((C.S x).w d) b i = u k := fun i => by
      simp only [core_arithmetic_eq_lem_22340, Function.comp_apply]; exact hlist _
    have hu' : ∀ k, u k ∈ R ∧ (u k)⁻¹ ∈ R := fun k =>
      hB' _ (hB (Set.mem_union_left _ (Or.inl ⟨k, rfl⟩)))
    obtain ⟨a, ha⟩ := h_eq_hyp_608 1
    obtain ⟨c, hc⟩ := h_eq_hyp_608 3
    have hl : lam D (core_arithmetic_eq_lem_22340 ((C.S x).w d) b) = artinGaloisDef_26 D (u a / u c) := by unfold lam; rw [ha, hc]
    refine combinatorics_graph_le_lem_474 R _ _ (fun g hg => ⟨(hR g hg).1, (hR g hg).2.1, (hR g hg).2.2.2⟩) _
      (fun i => ?_) ?_
    · obtain ⟨k, hk⟩ := h_eq_hyp_608 i; rw [hk]; exact hu' k
    · rw [hl]; exact (hB' _ (hB (Set.mem_union_right _ (Or.inl ⟨a, c, rfl⟩)))).2
  · have h2 := h_step_hyp_30520 K F D u hs (C.S x) L Θ (hN x) hu d (C.q x d) h
    unfold wittSubspaceDef_750
    rcases hb' with rfl | rfl
    · exact (h2 _ (by simp)).2.1
    · rw [combinatorics_graph_eq_lem_2826]; exact (h2 _ (by simp)).2.1

theorem combinatorics_graph_ne_zero_lem_324 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  intro h
  apply two_ne_zero (α := K)
  apply (algebraMap K F).injective
  rw [map_ofNat, h, map_zero]

theorem combinatorics_graph_eq_zero_lem_478 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (g : F) (a : Fin 4 → F) : IsPolynomialRingsIffPred48 (S.polynomial_rings_lt_lem_158 g / norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 2) = 0 := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4)) Finset.univ_nonempty
    fun i => S.polynomial_rings_lt_lem_158 (a i)
  unfold norm_le_lem
  rw [hi, ← map_pow, ← map_div₀]
  exact S.prop_fld_810 _

theorem combinatorics_graph_eq_zero_lem_394 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (u : Fin 4 → F) : IsPolynomialRingsIffPred48 (polynomialRingsDef_766 D S.polynomial_rings_lt_lem_158 S.δ0 u) = 0 := by
  unfold polynomialRingsDef_766
  rcases max_choice (wittSubspaceDef_750 D S.polynomial_rings_lt_lem_158 S.δ0 u) (wittSubspaceDef_750 D S.polynomial_rings_lt_lem_158 S.δ0 (core_arithmetic_prop_lem_170 u)) with h | h <;> rw [h] <;>
    · unfold wittSubspaceDef_750 IsWittSubspaceLtPred50; exact combinatorics_graph_eq_zero_lem_478 S _ _

theorem combinatorics_graph_ne_zero_lem_132 {a Y : Γ} (ha : a ≠ 0) : matrixLinearDef_900 a ≤ matrixLinearDef_900 (max a Y) := by
  have hm : max a Y ≠ 0 := ((zero_lt_iff.2 ha).trans_le (le_max_left _ _)).ne'
  rcases (artin_galois_le_of_val_lem ha hm).1 (le_max_left _ _) with h | h
  · exact h.le
  · exact h.1.le

theorem combinatorics_graph_eq_lem_5876 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {B : Set F} (C : CombinatoricsGraphNs340 D B fun δ _ => wittSubspaceDef_4 D δ u)
    (y z : C.V) : (C.S y).polynomial_rings_lt_lem_158 2 = (C.S z).polynomial_rings_lt_lem_158 2 := by
  have h2 := combinatorics_graph_ne_zero_lem_324 (K := K) (F := F)
  have hc : ∀ x d, IsPolynomialRingsIffPred48 ((C.S x).w d 2) = 0 := fun x d => by
    have := (C.S x).const d 2
    rwa [map_ofNat] at this
  refine combinatorics_graph_prop_lem_1270 C (fun x => (C.S x).polynomial_rings_lt_lem_158 2 = (C.S z).polynomial_rings_lt_lem_158 2) (fun e e' he h => ?_) rfl y
  have hm : (2 : F) ∈ wittSubspaceDef_4 D ((C.S e.1).δ e.2) u := by
    unfold wittSubspaceDef_4
    exact card_le_lem_556 (by norm_num) (List.mem_append_left _ (by unfold LevelSeven.complex_analytic_eq_lem_98; simp))
  have n : (C.S e.1).w e.2 2 ≠ 0 := by simpa using h2
  obtain ⟨-, l, -, hl⟩ := combinatorics_graph_lt_lem_514 C he hm n
  rw [← h]
  refine combinatorics_graph_iff_lem_46 (by simpa using h2) (by simpa using h2) ?_ (by rw [(C.S _).prop_fld_810, (C.S _).prop_fld_810])
  rw [← (C.S e'.1).size e'.2, hl, hc, (C.S e.1).size]
  simp


theorem combinatorics_graph_prop_lem_1140 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven.CoreArithmeticOneNs D u) (hu : IsWittSubspaceExistsPred316 K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {B : Set F} (hB : IsAbsProdExistsPred2 D u ⊆ B) (C : CombinatoricsGraphNs340 D B fun δ _ => wittSubspaceDef_4 D δ u) {L Θ : Γ}
    (hN : ∀ x, IsCoreArithmeticNeZeroPred28 u (C.S x) L Θ) (IsConvexMeasureExistsPred82 : ∀ x, IsCoreArithmeticLePred266 u (C.S x) Θ) (h_le_hyp_4622 : IsCoreArithmeticExistsPred402) (h_step_hyp_30520 : IsCoreArithmeticNeZeroPred38) (x : C.V)
    (hx : ∀ y, polynomialRingsDef_766 D (C.S y).polynomial_rings_lt_lem_158 (C.S y).δ0 u ≤ polynomialRingsDef_766 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 u) : IsWittSubspaceLePred160 u (C.S x) Θ := by
  have h2 := combinatorics_graph_ne_zero_lem_324 (K := K) (F := F)
  have hw := combinatorics_graph_eq_lem_5876 C
  have hΘ : Θ ≠ 0 := (hN x).2.2.1
  have val_fld_2864 : (C.S x).polynomial_rings_lt_lem_158 2 ^ 4 * Θ ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by simpa using h2)) (pow_ne_zero _ hΘ)
  have h_step_hyp_5276 : ∀ y, (C.S y).polynomial_rings_lt_lem_158 2 ^ 4 * Θ ^ 2 = (C.S x).polynomial_rings_lt_lem_158 2 ^ 4 * Θ ^ 2 := fun y => by rw [hw y x]
  obtain ⟨z, hz⟩ := combinatorics_graph_exists_lem_122 hs hB C
  have h_step_hyp_10942 : (C.S x).polynomial_rings_lt_lem_158 2 ^ 4 * Θ ^ 2 ≤ polynomialRingsDef_766 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 u :=
    (h_step_hyp_5276 z).symm.le.trans (((h_le_hyp_4622 K F D u hs (C.S z) L Θ (hN z) (IsConvexMeasureExistsPred82 z)).1 hz).trans (hx z))
  have prop_fld_1538 : polynomialRingsDef_766 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 u ≠ 0 := ((zero_lt_iff.2 val_fld_2864).trans_le h_step_hyp_10942).ne'
  have h_step_hyp_568 := combinatorics_graph_eq_zero_lem_394 (C.S x) u
  have key : ∀ y, ∃ Y : Γ, Y ≠ 0 ∧ ∀ d, ∀ b ∈ [u, core_arithmetic_prop_lem_170 u],
      matrixLinearDef_900 (max (wittSubspaceDef_750 D ((C.S y).w d) ((C.S y).δ d) b) Y) ≤ matrixLinearDef_900 (polynomialRingsDef_766 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 u) := by
    intro y
    obtain ⟨Y, h_mem_hyp_2608, -, h_det_lt_hyp_4, hY⟩ := (h_le_hyp_4622 K F D u hs (C.S y) L Θ (hN y) (IsConvexMeasureExistsPred82 y)).2
    refine ⟨Y, h_mem_hyp_2608, fun d b hb => ?_⟩
    rw [hY d b hb]
    have hyb : wittSubspaceDef_750 D (C.S y).polynomial_rings_lt_lem_158 (C.S y).δ0 b ≤ polynomialRingsDef_766 D (C.S y).polynomial_rings_lt_lem_158 (C.S y).δ0 u := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hle : max (wittSubspaceDef_750 D (C.S y).polynomial_rings_lt_lem_158 (C.S y).δ0 b) Y ≤ polynomialRingsDef_766 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 u :=
      max_le (hyb.trans (hx y)) (h_det_lt_hyp_4.le.trans (max_le (hx y) ((h_step_hyp_5276 y).le.trans h_step_hyp_10942)))
    have hm0 : max (wittSubspaceDef_750 D (C.S y).polynomial_rings_lt_lem_158 (C.S y).δ0 b) Y ≠ 0 :=
      ((zero_lt_iff.2 h_mem_hyp_2608).trans_le (le_max_right _ _)).ne'
    rcases (artin_galois_le_of_val_lem hm0 prop_fld_1538).1 hle with h | h
    · exact h.le
    · exact h.1.le
  refine ⟨h_step_hyp_10942, fun d => ?_⟩
  have hb : ∀ b ∈ [u, core_arithmetic_prop_lem_170 u],
      wittSubspaceDef_750 D ((C.S x).w d) ((C.S x).δ d) b ≤ polynomialRingsDef_766 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 u := by
    intro b hb
    by_contra hlt
    rw [not_le] at hlt
    have ha : wittSubspaceDef_750 D ((C.S x).w d) ((C.S x).δ d) b ≠ 0 := (zero_le.trans_lt hlt).ne'
    obtain ⟨Y, -, hY⟩ := key x
    have l1 := (combinatorics_graph_ne_zero_lem_132 (Y := Y) ha).trans (hY d b hb)
    rcases (combinatorics_graph_iff_lem_280 prop_fld_1538 ha).1 hlt with h | ⟨heq, ho⟩
    · linarith
    rw [h_step_hyp_568] at ho
    by_cases he : ∃ e', C.Edge ⟨x, d⟩ e'
    · obtain ⟨e', matrix_linear_eq_zero_lem_1192⟩ := he
      obtain ⟨len, hlen, hB'⟩ := combinatorics_graph_lt_lem_214 hs C ⟨x, d⟩ e' matrix_linear_eq_zero_lem_1192
      obtain ⟨ho', hl'⟩ := hB' b hb
      dsimp only at ho' hl'
      have ha' : wittSubspaceDef_750 D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) b ≠ 0 := by
        intro h0
        rw [h0, show IsPolynomialRingsIffPred48 (0 : Γ) = 0 by simp [IsPolynomialRingsIffPred48]] at ho'
        omega
      obtain ⟨Y', -, hY'⟩ := key e'.1
      have sqrtNormIntegralDef := (combinatorics_graph_ne_zero_lem_132 (Y := Y') ha').trans (hY' e'.2 b hb)
      have hr : ((IsPolynomialRingsIffPred48 (wittSubspaceDef_750 D ((C.S x).w d) ((C.S x).δ d) b) : ℤ) : ℝ) < 0 := by exact_mod_cast ho
      have := mul_neg_of_pos_of_neg hlen hr
      linarith
    · exact absurd (combinatorics_graph_le_lem_2014 hs hu hB C hN IsConvexMeasureExistsPred82 h_step_hyp_30520 x d he b hb) (not_le.2 ho)
  exact max_le (hb u (by simp)) (hb (core_arithmetic_prop_lem_170 u) (by simp))

theorem combinatorics_graph_exists_lem_272 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) : ∃ g, wittSubspaceDef_750 D w δ b = w g := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun i => w (core_arithmetic_eq_lem_22340 w b i)
  unfold wittSubspaceDef_750 IsWittSubspaceLtPred50
  refine ⟨core_arithmetic_eq_lem_22340 w b 0 * core_arithmetic_eq_lem_22340 w b 1 * absDef_186 D δ (core_arithmetic_eq_lem_22340 w b)
    (if w (core_arithmetic_eq_lem_22340 w b 0) < w (core_arithmetic_eq_lem_22340 w b 1) then 1 / 7 else 0) ^ 4 / core_arithmetic_eq_lem_22340 w b j ^ 2, ?_⟩
  rw [map_div₀, map_pow]
  unfold norm_le_lem
  rw [hj]

theorem combinatorics_graph_ne_zero_lem_166 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w w' : Valuation F Γ} (δ : F → F) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0)
    (hc : ∀ i j, w (b i) < w (b j) ↔ w' (b i) < w' (b j)) (h : wittSubspaceDef_750 D w δ b ≠ 0) :
    wittSubspaceDef_750 D w' δ b ≠ 0 := by
  have hs : core_arithmetic_eq_lem_22340 w b = core_arithmetic_eq_lem_22340 w' b := by unfold core_arithmetic_eq_lem_22340; simp only [hc 1 0, hc 3 2]
  obtain ⟨linear_recurrence_eq_lem_476, e0⟩ : ∃ k, core_arithmetic_eq_lem_22340 w' b 0 = b k := ⟨_, rfl⟩
  obtain ⟨linear_recurrence_eq_lem_486, e1⟩ : ∃ k, core_arithmetic_eq_lem_22340 w' b 1 = b k := ⟨_, rfl⟩
  unfold wittSubspaceDef_750 IsWittSubspaceLtPred50 at h ⊢
  rw [hs, e0, e1] at h
  simp only [hc linear_recurrence_eq_lem_476 linear_recurrence_eq_lem_486] at h
  rw [e0, e1]
  refine div_ne_zero (fun h0 => h ?_) (pow_ne_zero _ ?_)
  · rw [map_eq_zero] at h0
    rw [h0, map_zero, zero_div]
  · unfold norm_le_lem
    refine (lt_of_lt_of_le ?_
      (Finset.le_sup (f := fun i => w' (core_arithmetic_eq_lem_22340 w' b i)) (Finset.mem_univ 0))).ne'
    simpa [e0, zero_lt_iff] using hb linear_recurrence_eq_lem_476

theorem combinatorics_graph_prop_lem_1376 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven.CoreArithmeticOneNs D u)
    (hu : IsWittSubspaceExistsPred316 K u fun _ e => e = 0 ∨ 7 ≤ e) {B : Set F} (hB : IsAbsProdExistsPred2 D u ⊆ B)
    (C : CombinatoricsGraphNs340 D B fun δ _ => wittSubspaceDef_4 D δ u) {L Θ : Γ} (hN : ∀ x, IsCoreArithmeticNeZeroPred28 u (C.S x) L Θ)
    (IsConvexMeasureExistsPred82 : ∀ x, IsCoreArithmeticLePred266 u (C.S x) Θ) (h_le_hyp_4622 : IsCoreArithmeticExistsPred402) (h_step_hyp_59144 : IsCoreArithmeticMemPred58) (h_step_hyp_30520 : IsCoreArithmeticNeZeroPred38)
    (e e' : Σ x, (C.S x).Dir) (he : C.Edge e e')
    (hx : ∀ y, polynomialRingsDef_766 D (C.S y).polynomial_rings_lt_lem_158 (C.S y).δ0 u ≤ polynomialRingsDef_766 D (C.S e.1).polynomial_rings_lt_lem_158 (C.S e.1).δ0 u)
    (hnm : ¬ ConvexMeasureNs1152 u (C.S e.1)) :
    polynomialRingsDef_766 D (C.S e'.1).polynomial_rings_lt_lem_158 (C.S e'.1).δ0 u = polynomialRingsDef_766 D (C.S e.1).polynomial_rings_lt_lem_158 (C.S e.1).δ0 u := by
  obtain ⟨x, d⟩ := e
  obtain ⟨y, d'⟩ := e'
  dsimp only at hx hnm ⊢
  set M := polynomialRingsDef_766 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 u with hM
  have hT := combinatorics_graph_prop_lem_1140 hs hu hB C hN IsConvexMeasureExistsPred82 h_le_hyp_4622 h_step_hyp_30520 x hx
  have h2 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).2 two_ne_zero
  have core_arithmetic_exists_lem_718 : ∀ w : Valuation F Γ, w 2 ≠ 0 := fun w => (map_ne_zero w).2 h2
  have hΘ : Θ ≠ 0 := (hN x).2.2.1
  have h_finrank_le_hyp_52 : (C.S x).polynomial_rings_lt_lem_158 2 ^ 4 * Θ ^ 2 ≤ M := hT.1
  have prop_fld_1538 : M ≠ 0 := fun h0 => mul_ne_zero (pow_ne_zero 4 (core_arithmetic_exists_lem_718 _)) (pow_ne_zero 2 hΘ)
    (le_antisymm (h0 ▸ h_finrank_le_hyp_52) zero_le')
  have complex_analytic_mem_lem_58 : ∀ z : C.V, ∀ b, IsPolynomialRingsIffPred48 (wittSubspaceDef_750 D (C.S z).polynomial_rings_lt_lem_158 (C.S z).δ0 b) = 0 := fun z b => by
    obtain ⟨g, hg⟩ := combinatorics_graph_exists_lem_272 D (C.S z).polynomial_rings_lt_lem_158 (C.S z).δ0 b
    rw [hg]
    exact (C.S z).prop_fld_810 g
  obtain ⟨b, artin_galois_exists_lem_376, hb⟩ : ∃ b ∈ [u, core_arithmetic_prop_lem_170 u], wittSubspaceDef_750 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 b = M := by
    rcases max_choice (wittSubspaceDef_750 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 u) (wittSubspaceDef_750 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 (core_arithmetic_prop_lem_170 u))
      with h | h
    · exact ⟨u, by simp, by simp only [hM, polynomialRingsDef_766]; exact h.symm⟩
    · exact ⟨core_arithmetic_prop_lem_170 u, by simp, by simp only [hM, polynomialRingsDef_766]; exact h.symm⟩
  have hMod : IsPolynomialRingsIffPred48 M = 0 := hb ▸ complex_analytic_mem_lem_58 x b
  have matrix_linear_exists_of_mvpoly_poly_lem_80 := h_step_hyp_59144 K F D u hs (C.S x) L Θ (hN x) (IsConvexMeasureExistsPred82 x) hT hnm b artin_galois_exists_lem_376 hb d
  obtain ⟨len, -, hBe⟩ := combinatorics_graph_lt_lem_214 hs C ⟨x, d⟩ ⟨y, d'⟩ he
  obtain ⟨h_step_hyp_17744, h_le_hyp_5274⟩ := hBe b artin_galois_exists_lem_376
  dsimp only at h_step_hyp_17744 h_le_hyp_5274
  rw [matrix_linear_exists_of_mvpoly_poly_lem_80, hMod] at h_step_hyp_17744 h_le_hyp_5274
  simp only [neg_zero, Int.cast_zero, mul_zero, sub_zero] at h_step_hyp_17744 h_le_hyp_5274
  obtain ⟨hδ, -, l, -, hg⟩ := C.edge ⟨x, d⟩ ⟨y, d'⟩ he
  have prop_fld_1140 : (C.S x).δ d = (C.S y).δ d' := hδ
  have hbu : ∀ i, ∃ k, b i = u k := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at artin_galois_exists_lem_376
    rcases artin_galois_exists_lem_376 with rfl | rfl
    · exact fun i => ⟨i, rfl⟩
    · intro i; fin_cases i
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
  have h_step_hyp_9938 : ∀ i, b i ≠ 0 := fun i => by
    obtain ⟨k, hk⟩ := hbu i
    rw [hk]
    exact hs.ne k
  have hmem : ∀ i j, b j / b i ∈ wittSubspaceDef_4 D ((C.S x).δ d) u := fun i j => by
    obtain ⟨k, hk⟩ := hbu i
    obtain ⟨k', hk'⟩ := hbu j
    rw [hk, hk']
    exact combinatorics_graph_mem_lem_190 (by norm_num) (List.mem_append_left _ (combinatorics_graph_mem_lem_4 D _ u k'))
      (List.mem_append_left _ (combinatorics_graph_mem_lem_4 D _ u k)) (hs.ne k)
  have hcmp : ∀ i j, (C.S x).w d (b i) < (C.S x).w d (b j) ↔
      (C.S y).w d' (b i) < (C.S y).w d' (b j) := fun i j => by
    have := (hg _ (hmem i j)).2.2
    dsimp only at this
    rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa using h_step_hyp_9938 i)),
      div_le_one₀ (zero_lt_iff.2 (by simpa using h_step_hyp_9938 i))] at this
    rw [← not_le, ← not_le, this]
  have hne' : wittSubspaceDef_750 D ((C.S y).w d') ((C.S y).δ d') b ≠ 0 := by
    rw [← prop_fld_1140]
    exact combinatorics_graph_ne_zero_lem_166 D _ h_step_hyp_9938 hcmp (matrix_linear_exists_of_mvpoly_poly_lem_80 ▸ prop_fld_1538)
  have h_step_hyp_2120 : (C.S y).polynomial_rings_lt_lem_158 2 = (C.S x).polynomial_rings_lt_lem_158 2 := by
    have h_le_hyp_4158 : (2 : F) ∈ wittSubspaceDef_4 D ((C.S x).δ d) u :=
      card_le_lem_556 (by norm_num) (List.mem_append_left _ (by unfold LevelSeven.complex_analytic_eq_lem_98; simp))
    obtain ⟨-, polynomial_rings_mem_of_mvpoly_poly_lem_170, -⟩ := hg 2 h_le_hyp_4158
    dsimp only at polynomial_rings_mem_of_mvpoly_poly_lem_170
    have hc : ∀ z (mvpoly_poly_det_exists_lem_2 : (C.S z).Dir), IsPolynomialRingsIffPred48 ((C.S z).w mvpoly_poly_det_exists_lem_2 2) = 0 := fun z mvpoly_poly_det_exists_lem_2 => by
      have := (C.S z).const mvpoly_poly_det_exists_lem_2 2
      rwa [map_ofNat] at this
    rw [hc] at polynomial_rings_mem_of_mvpoly_poly_lem_170
    simp only [Int.cast_zero, mul_zero, sub_zero] at polynomial_rings_mem_of_mvpoly_poly_lem_170
    apply combinatorics_graph_iff_lem_46 (core_arithmetic_exists_lem_718 _) (core_arithmetic_exists_lem_718 _)
    · rw [← (C.S y).size d' 2, polynomial_rings_mem_of_mvpoly_poly_lem_170, (C.S x).size d 2]
    · rw [(C.S y).prop_fld_810, (C.S x).prop_fld_810]
  obtain ⟨-, Y, h_mem_hyp_2608, h_step_hyp_44126, h_det_lt_hyp_4, h_step_hyp_27234⟩ := h_le_hyp_4622 K F D u hs (C.S y) L Θ (hN y) (IsConvexMeasureExistsPred82 y)
  have h_step_hyp_10654 : Y < M := lt_of_lt_of_le h_det_lt_hyp_4 (max_le (hx y) (by rw [h_step_hyp_2120]; exact h_finrank_le_hyp_52))
  have h_lt_hyp_236 : matrixLinearDef_900 Y < matrixLinearDef_900 M := by
    rcases (combinatorics_graph_iff_lem_280 h_mem_hyp_2608 prop_fld_1538).1 h_step_hyp_10654 with h | ⟨-, h⟩
    · exact h
    · rw [hMod, h_step_hyp_44126] at h
      exact absurd h (lt_irrefl _)
  have h_le_hyp_6090 : max (wittSubspaceDef_750 D ((C.S y).w d') ((C.S y).δ d') b) Y =
      wittSubspaceDef_750 D ((C.S y).w d') ((C.S y).δ d') b :=
    max_eq_left ((combinatorics_graph_iff_lem_280 h_mem_hyp_2608 hne').2 (.inl (h_le_hyp_5274 ▸ h_lt_hyp_236))).le
  have hy := h_step_hyp_27234 d' b artin_galois_exists_lem_376
  rw [h_le_hyp_6090, h_le_hyp_5274] at hy
  have hy0 : Y < wittSubspaceDef_750 D (C.S y).polynomial_rings_lt_lem_158 (C.S y).δ0 b := by
    rcases lt_or_ge Y (wittSubspaceDef_750 D (C.S y).polynomial_rings_lt_lem_158 (C.S y).δ0 b) with h | hle
    · exact h
    rw [max_eq_right hle] at hy
    linarith
  rw [max_eq_left hy0.le] at hy
  have heq : wittSubspaceDef_750 D (C.S y).polynomial_rings_lt_lem_158 (C.S y).δ0 b = M :=
    combinatorics_graph_iff_lem_46 (zero_le'.trans_lt hy0).ne' prop_fld_1538 hy.symm (by rw [complex_analytic_mem_lem_58, hMod])
  refine le_antisymm (hx y) ?_
  rw [← heq]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at artin_galois_exists_lem_376
  rcases artin_galois_exists_lem_376 with h | h <;> rw [h] <;> unfold polynomialRingsDef_766
  exacts [le_max_left _ _, le_max_right _ _]

theorem combinatorics_graph_exists_lem_398 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven.CoreArithmeticOneNs D u) (hu : IsWittSubspaceExistsPred316 K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {B : Set F} (hB : IsAbsProdExistsPred2 D u ⊆ B) (C : CombinatoricsGraphNs340 D B fun δ _ => wittSubspaceDef_4 D δ u) {L Θ : Γ}
    (hN : ∀ x, IsCoreArithmeticNeZeroPred28 u (C.S x) L Θ) (IsConvexMeasureExistsPred82 : ∀ x, IsCoreArithmeticLePred266 u (C.S x) Θ) (h_le_hyp_4622 : IsCoreArithmeticExistsPred402) (h_step_hyp_59144 : IsCoreArithmeticMemPred58) (h_step_hyp_30520 :
        IsCoreArithmeticNeZeroPred38) :
    ∃ x, ConvexMeasureNs1152 u (C.S x) ∧ ∀ y, polynomialRingsDef_766 D (C.S y).polynomial_rings_lt_lem_158 (C.S y).δ0 u ≤ polynomialRingsDef_766 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 u := by
  have := C.finite
  obtain ⟨x0, -, hx0⟩ := Set.exists_max_image (Set.univ : Set C.V)
    (fun y => polynomialRingsDef_766 D (C.S y).polynomial_rings_lt_lem_158 (C.S y).δ0 u) Set.finite_univ ⟨C.root, trivial⟩
  by_contra coeff_ne_zero_of_val_lem
  simp only [not_exists, not_and, not_forall, not_le] at coeff_ne_zero_of_val_lem
  have step : ∀ e e', C.Edge e e' →
      polynomialRingsDef_766 D (C.S e.1).polynomial_rings_lt_lem_158 (C.S e.1).δ0 u = polynomialRingsDef_766 D (C.S x0).polynomial_rings_lt_lem_158 (C.S x0).δ0 u →
      polynomialRingsDef_766 D (C.S e'.1).polynomial_rings_lt_lem_158 (C.S e'.1).δ0 u = polynomialRingsDef_766 D (C.S x0).polynomial_rings_lt_lem_158 (C.S x0).δ0 u := by
    intro e e' he h
    have hx : ∀ y, polynomialRingsDef_766 D (C.S y).polynomial_rings_lt_lem_158 (C.S y).δ0 u ≤ polynomialRingsDef_766 D (C.S e.1).polynomial_rings_lt_lem_158 (C.S e.1).δ0 u :=
      fun y => h ▸ hx0 y trivial
    have hnm : ¬ ConvexMeasureNs1152 u (C.S e.1) := fun hm => by
      obtain ⟨y, hy⟩ := coeff_ne_zero_of_val_lem _ hm
      exact absurd (hx y) (not_le.2 hy)
    rw [combinatorics_graph_prop_lem_1376 hs hu hB C hN IsConvexMeasureExistsPred82 h_le_hyp_4622 h_step_hyp_59144 h_step_hyp_30520 e e' he hx hnm, h]
  obtain ⟨wittSubspaceDef_836, hm⟩ := combinatorics_graph_exists_lem_122 hs hB C
  have core_arithmetic_eq_lem_7230 := combinatorics_graph_prop_lem_1270 C (fun y => polynomialRingsDef_766 D (C.S y).polynomial_rings_lt_lem_158 (C.S y).δ0 u =
    polynomialRingsDef_766 D (C.S x0).polynomial_rings_lt_lem_158 (C.S x0).δ0 u) step rfl wittSubspaceDef_836
  obtain ⟨y, hy⟩ := coeff_ne_zero_of_val_lem wittSubspaceDef_836 hm
  exact absurd (core_arithmetic_eq_lem_7230 ▸ hx0 y trivial) (not_le.2 hy)

theorem combinatorics_graph_exists_lem_252 {F : Type} {u b : Fin 4 → F} (hb : b ∈ [u, core_arithmetic_prop_lem_170 u]) (i : Fin 4) :
    (∃ k, b i = u k) ∧ ∃ k, u i = b k := by
  rcases List.mem_cons.1 hb with rfl | h
  · exact ⟨⟨i, rfl⟩, ⟨i, rfl⟩⟩
  · rw [List.mem_singleton.1 h]
    fin_cases i
    exacts [⟨⟨2, rfl⟩, ⟨2, rfl⟩⟩, ⟨⟨3, rfl⟩, ⟨3, rfl⟩⟩, ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩, ⟨⟨1, rfl⟩, ⟨1, rfl⟩⟩]

theorem combinatorics_graph_eq_of_sum_lem_28 {F : Type} [Field F] {u b : Fin 4 → F} (hsum : ∑ i, u i = 0)
    (hb : b ∈ [u, core_arithmetic_prop_lem_170 u]) (w : Valuation F Γ) :
    w (b 0 + b 1) = w (u 0 + u 1) ∧ w (b 2 + b 3) = w (u 0 + u 1) := by
  rw [Fin.sum_univ_four] at hsum
  have e : w (u 2 + u 3) = w (u 0 + u 1) := by
    rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum, Valuation.map_neg]
  rcases List.mem_cons.1 hb with rfl | h
  · exact ⟨rfl, e⟩
  · rw [List.mem_singleton.1 h]; exact ⟨e, rfl⟩

theorem combinatorics_graph_lt_lem_412 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (N : Γ)
    (hle : ∀ i, w (a i) ≤ N) (hex : ∃ i, w (a i) = N) (matrix_linear_le_lem_662 : w (a 0 + a 1) < N)
    (h23 : w (a 2 + a 3) < N) (h : w (a 0) < N ∨ w (a 1) < N) :
    w (a 0) < N ∧ w (a 1) < N ∧ w (a 2) = N ∧ w (a 3) = N := by
  have h0 : w (a 0) < N ∧ w (a 1) < N := by
    rcases h with h | h
    · refine ⟨h, lt_of_le_of_ne (hle 1) fun e => ?_⟩
      have := Valuation.map_add_eq_of_lt_right w (show w (a 0) < w (a 1) by rw [e]; exact h)
      exact absurd matrix_linear_le_lem_662 (by rw [this, e]; exact lt_irrefl _)
    · refine ⟨lt_of_le_of_ne (hle 0) fun e => ?_, h⟩
      have := Valuation.map_add_eq_of_lt_left w (show w (a 1) < w (a 0) by rw [e]; exact h)
      exact absurd matrix_linear_le_lem_662 (by rw [this, e]; exact lt_irrefl _)
  obtain ⟨i, hi⟩ := hex
  have hi' : w (a 2) = N ∨ w (a 3) = N := by
    fin_cases i
    exacts [absurd hi (ne_of_lt h0.1), absurd hi (ne_of_lt h0.2), .inl hi, .inr hi]
  rcases hi' with hi | hi
  · refine ⟨h0.1, h0.2, hi, le_antisymm (hle 3) (not_lt.1 fun c => ?_)⟩
    have := Valuation.map_add_eq_of_lt_left w (show w (a 3) < w (a 2) by rw [hi]; exact c)
    exact absurd h23 (by rw [this, hi]; exact lt_irrefl _)
  · refine ⟨h0.1, h0.2, le_antisymm (hle 2) (not_lt.1 fun c => ?_), hi⟩
    have := Valuation.map_add_eq_of_lt_right w (show w (a 2) < w (a 3) by rw [hi]; exact c)
    exact absurd h23 (by rw [this, hi]; exact lt_irrefl _)

theorem combinatorics_graph_lt_of_sum_lem_10 {F : Type} [Field F] (w : Valuation F Γ) {u b : Fin 4 → F}
    (hsum : ∑ i, u i = 0) (hb : b ∈ [u, core_arithmetic_prop_lem_170 u]) (matrix_linear_le_lem_662 : w (u 0 + u 1) < norm_le_lem w u)
    (h : w (b 0) < norm_le_lem w u ∨ w (b 1) < norm_le_lem w u) :
    w (b 0) < norm_le_lem w u ∧ w (b 1) < norm_le_lem w u ∧ w (b 2) = norm_le_lem w u ∧ w (b 3) = norm_le_lem w u := by
  have hle : ∀ i, w (u i) ≤ norm_le_lem w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (u i)
  obtain ⟨witt_subspace_lt_lem_56, h_le_hyp_14884⟩ := combinatorics_graph_eq_of_sum_lem_28 hsum hb w
  obtain ⟨k, hk⟩ := (combinatorics_graph_exists_lem_252 hb j).2
  exact combinatorics_graph_lt_lem_412 w b _
    (fun i => by obtain ⟨l, hl⟩ := (combinatorics_graph_exists_lem_252 hb i).1; rw [hl]; exact hle l)
    ⟨k, by rw [← hk]; exact hj.symm⟩ (by rw [witt_subspace_lt_lem_56]; exact matrix_linear_le_lem_662) (by rw [h_le_hyp_14884]; exact matrix_linear_le_lem_662) h

theorem combinatorics_graph_not_lem_84 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hs : LevelSeven.CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D) (matrix_linear_le_lem_662 : S.polynomial_rings_lt_lem_158 (u 0 + u 1) < norm_le_lem S.polynomial_rings_lt_lem_158 u)
    (h : (S.polynomial_rings_lt_lem_158 (u 0) < norm_le_lem S.polynomial_rings_lt_lem_158 u ∧ S.polynomial_rings_lt_lem_158 (u 1) < norm_le_lem S.polynomial_rings_lt_lem_158 u) ∨
      (S.polynomial_rings_lt_lem_158 (u 2) < norm_le_lem S.polynomial_rings_lt_lem_158 u ∧ S.polynomial_rings_lt_lem_158 (u 3) < norm_le_lem S.polynomial_rings_lt_lem_158 u)) : ¬ ConvexMeasureNs1152 u S := by
  rintro ⟨i, j, hi, hj⟩
  have hsum := hs.eq
  rw [Fin.sum_univ_four] at hsum
  have h23 : S.polynomial_rings_lt_lem_158 (u 2 + u 3) < norm_le_lem S.polynomial_rings_lt_lem_158 u := by
    rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum, Valuation.map_neg]; exact matrix_linear_le_lem_662
  have h_step_hyp_48100 : S.polynomial_rings_lt_lem_158 (u 1 + u 0) < norm_le_lem S.polynomial_rings_lt_lem_158 u := by rw [add_comm]; exact matrix_linear_le_lem_662
  have h32 : S.polynomial_rings_lt_lem_158 (u 3 + u 2) < norm_le_lem S.polynomial_rings_lt_lem_158 u := by rw [add_comm]; exact h23
  have coeff_ne_zero_of_val_lem : ∀ k, u k ≠ 0 := hs.ne
  have pos : 0 < S.polynomial_rings_lt_lem_158 (u i) := zero_lt_iff.2 ((map_ne_zero S.polynomial_rings_lt_lem_158).2 (coeff_ne_zero_of_val_lem i))
  have no : S.polynomial_rings_lt_lem_158 (u i) < norm_le_lem S.polynomial_rings_lt_lem_158 u → False := fun c => (ne_of_lt c) hi
  have c0 : S.polynomial_rings_lt_lem_158 (u j) < norm_le_lem S.polynomial_rings_lt_lem_158 u → False := fun c => hj 0 (by
    rw [map_zero, sub_zero, map_div₀, div_lt_one₀ pos, hi]; exact c)
  have c1 : j = i → False := fun c => hj 1 (by
    rw [c, div_self (coeff_ne_zero_of_val_lem i), map_one, sub_self, map_zero]; exact zero_lt_one)
  have c2 : S.polynomial_rings_lt_lem_158 (u j + u i) < norm_le_lem S.polynomial_rings_lt_lem_158 u → False := fun c => hj (-1) (by
    rw [map_neg, map_one, sub_neg_eq_add, div_add_one (coeff_ne_zero_of_val_lem i), map_div₀, div_lt_one₀ pos, hi]
    exact c)
  rcases h with ⟨convexMeasureDef_642, l1⟩ | ⟨sqrtNormIntegralDef, core_arithmetic_le_lem_1308⟩
  · fin_cases i <;> fin_cases j <;>
      first
        | exact c1 rfl
        | exact no convexMeasureDef_642
        | exact no l1
        | exact c0 convexMeasureDef_642
        | exact c0 l1
        | exact c2 h23
        | exact c2 h32
  · fin_cases i <;> fin_cases j <;>
      first
        | exact c1 rfl
        | exact no sqrtNormIntegralDef
        | exact no core_arithmetic_le_lem_1308
        | exact c0 sqrtNormIntegralDef
        | exact c0 core_arithmetic_le_lem_1308
        | exact c2 matrix_linear_le_lem_662
        | exact c2 h_step_hyp_48100

theorem combinatorics_graph_eq_lem_5564 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hs : LevelSeven.CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D) (matrix_linear_le_lem_662 : S.polynomial_rings_lt_lem_158 (u 0 + u 1) < norm_le_lem S.polynomial_rings_lt_lem_158 u)
    (hM : ConvexMeasureNs1152 u S) (k : Fin 4) : S.polynomial_rings_lt_lem_158 (u k) = norm_le_lem S.polynomial_rings_lt_lem_158 u := by
  have hle : ∀ i, S.polynomial_rings_lt_lem_158 (u i) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 u := fun i =>
    Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (u i)) (Finset.mem_univ i)
  have hu : u ∈ [u, core_arithmetic_prop_lem_170 u] := List.mem_cons_self ..
  have ha : core_arithmetic_prop_lem_170 u ∈ [u, core_arithmetic_prop_lem_170 u] := List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)
  by_contra hk
  have lt := lt_of_le_of_ne (hle k) hk
  apply combinatorics_graph_not_lem_84 hs S matrix_linear_le_lem_662 _ hM
  fin_cases k
  · have r := combinatorics_graph_lt_of_sum_lem_10 S.polynomial_rings_lt_lem_158 hs.eq hu matrix_linear_le_lem_662 (.inl lt); exact .inl ⟨r.1, r.2.1⟩
  · have r := combinatorics_graph_lt_of_sum_lem_10 S.polynomial_rings_lt_lem_158 hs.eq hu matrix_linear_le_lem_662 (.inr lt); exact .inl ⟨r.1, r.2.1⟩
  · have r := combinatorics_graph_lt_of_sum_lem_10 S.polynomial_rings_lt_lem_158 hs.eq ha matrix_linear_le_lem_662 (.inl lt); exact .inr ⟨r.1, r.2.1⟩
  · have r := combinatorics_graph_lt_of_sum_lem_10 S.polynomial_rings_lt_lem_158 hs.eq ha matrix_linear_le_lem_662 (.inr lt); exact .inr ⟨r.1, r.2.1⟩

theorem combinatorics_graph_eq_lem_2254 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hs : LevelSeven.CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D) (matrix_linear_le_lem_662 : S.polynomial_rings_lt_lem_158 (u 0 + u 1) < norm_le_lem S.polynomial_rings_lt_lem_158 u)
    {b : Fin 4 → F} (hb : b ∈ [u, core_arithmetic_prop_lem_170 u]) (hlt : S.polynomial_rings_lt_lem_158 (b 1) < S.polynomial_rings_lt_lem_158 (b 3)) :
    ¬ ConvexMeasureNs1152 u S ∧ S.polynomial_rings_lt_lem_158 (b 2) = S.polynomial_rings_lt_lem_158 (b 3) := by
  have h_eq_hyp_6772 : S.polynomial_rings_lt_lem_158 (b 3) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 u := by
    obtain ⟨l, hl⟩ := (combinatorics_graph_exists_lem_252 hb 3).1
    rw [hl]; exact Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (u i)) (Finset.mem_univ l)
  obtain ⟨abelianHeightsDef_526, r1, r2, matrix_linear_le_lem_238⟩ :=
    combinatorics_graph_lt_of_sum_lem_10 S.polynomial_rings_lt_lem_158 hs.eq hb matrix_linear_le_lem_662 (.inr (lt_of_lt_of_le hlt h_eq_hyp_6772))
  refine ⟨combinatorics_graph_not_lem_84 hs S matrix_linear_le_lem_662 ?_, r2.trans matrix_linear_le_lem_238.symm⟩
  rcases List.mem_cons.1 hb with rfl | h
  · exact .inl ⟨abelianHeightsDef_526, r1⟩
  · rw [List.mem_singleton.1 h] at abelianHeightsDef_526 r1; exact .inr ⟨abelianHeightsDef_526, r1⟩

theorem combinatorics_graph_eq_zero_lem_84 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (δ : F → F) (a : Fin 4 → F) : IsPolynomialRingsIffPred48 (IsWittSubspaceLtPred50 D S.polynomial_rings_lt_lem_158 δ a) = 0 := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => S.polynomial_rings_lt_lem_158 (a i)
  unfold IsWittSubspaceLtPred50
  rw [show norm_le_lem S.polynomial_rings_lt_lem_158 a = S.polynomial_rings_lt_lem_158 (a k) from hk, ← map_pow, ← map_div₀]
  exact S.prop_fld_810 _

theorem combinatorics_graph_eq_zero_lem_92 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (δ : F → F) (u : Fin 4 → F) : IsPolynomialRingsIffPred48 (polynomialRingsDef_766 D S.polynomial_rings_lt_lem_158 δ u) = 0 := by
  unfold polynomialRingsDef_766 wittSubspaceDef_750
  rcases max_choice (IsWittSubspaceLtPred50 D S.polynomial_rings_lt_lem_158 δ (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u)) (IsWittSubspaceLtPred50 D S.polynomial_rings_lt_lem_158 δ (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 u))) with h | h <;>
    rw [h] <;> exact combinatorics_graph_eq_zero_lem_84 S δ _

theorem combinatorics_graph_le_lem_544 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) {u b : Fin 4 → F} (hb : b ∈ [u, core_arithmetic_prop_lem_170 u]) :
    wittSubspaceDef_750 D w δ b ≤ polynomialRingsDef_766 D w δ u := by
  rcases List.mem_cons.1 hb with rfl | h
  · exact le_max_left _ _
  · rw [List.mem_singleton.1 h]; exact le_max_right _ _

theorem combinatorics_graph_eq_lem_5210 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) : S.w d 2 = S.polynomial_rings_lt_lem_158 2 := by
  have h2 : (2 : F) = algebraMap K F 2 := (map_ofNat _ 2).symm
  have coeff_ne_zero_of_val_lem : (2 : F) ≠ 0 := by
    rw [h2]; exact (map_ne_zero_iff _ (algebraMap K F).injective).2 two_ne_zero
  refine combinatorics_graph_iff_lem_46 ((map_ne_zero _).2 coeff_ne_zero_of_val_lem) ((map_ne_zero _).2 coeff_ne_zero_of_val_lem) (S.size d 2) ?_
  rw [S.prop_fld_810, h2]; exact S.const d 2

theorem combinatorics_graph_eq_lem_5558 {F : Type} [Field F] (w : Valuation F Γ) {a c : F} (ha : a ≠ 0)
    (hc : c ≠ 0) : IsPolynomialRingsIffPred48 (w (a / c)) = IsPolynomialRingsIffPred48 (w a) - IsPolynomialRingsIffPred48 (w c) := by
  have h := artin_galois_ne_zero_lem_252 (a := w (a / c)) (b := w c) ((map_ne_zero _).2 (div_ne_zero ha hc))
    ((map_ne_zero _).2 hc)
  rw [← map_mul, div_mul_cancel₀ a hc] at h
  omega

theorem combinatorics_graph_mem_lem_332 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (k l : Fin 4) : u k / u l ∈ wittSubspaceDef_4 D δ u :=
  combinatorics_graph_mem_lem_190 (by norm_num) (List.mem_append_left _ (combinatorics_graph_mem_lem_4 D δ u k))
    (List.mem_append_left _ (combinatorics_graph_mem_lem_4 D δ u l)) (hu l)

theorem combinatorics_graph_iff_lem_456 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} {B : Set F} (C : CombinatoricsGraphNs340 D B fun δ _ => wittSubspaceDef_4 D δ u) (hu : ∀ i, u i ≠ 0)
    {e e' : Σ x, (C.S x).Dir} (he : C.Edge e e') (k l : Fin 4) :
    ((C.S e.1).w e.2 (u k) < (C.S e.1).w e.2 (u l) ↔
      (C.S e'.1).w e'.2 (u k) < (C.S e'.1).w e'.2 (u l)) := by
  obtain ⟨-, -, len, -, h⟩ := C.edge e e' he
  have := (h _ (combinatorics_graph_mem_lem_332 D _ hu l k)).2.2
  have p : ∀ v : Valuation F Γ, 0 < v (u k) := fun v => zero_lt_iff.2 ((map_ne_zero v).2 (hu k))
  rw [map_div₀, map_div₀, div_le_one₀ (p _), div_le_one₀ (p _)] at this
  rw [← not_le, ← not_le, this]

theorem combinatorics_graph_eq_lem_4504 {F : Type} [Field F] (w w' : Valuation F Γ) (b : Fin 4 → F)
    (h : ∀ i j, (w (b i) < w (b j) ↔ w' (b i) < w' (b j))) : core_arithmetic_eq_lem_22340 w b = core_arithmetic_eq_lem_22340 w' b := by
  unfold core_arithmetic_eq_lem_22340; simp only [h 1 0, h 3 2]

theorem combinatorics_graph_lt_lem_102 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    core_arithmetic_eq_lem_22340 w b 0 = (if w (b 1) < w (b 0) then b 1 else b 0) ∧
    core_arithmetic_eq_lem_22340 w b 1 = (if w (b 1) < w (b 0) then b 0 else b 1) ∧
    core_arithmetic_eq_lem_22340 w b 3 = (if w (b 3) < w (b 2) then b 2 else b 3) := by
  unfold core_arithmetic_eq_lem_22340
  split_ifs <;> simp [Equiv.swap_apply_def]

theorem combinatorics_graph_eq_lem_1792 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    core_arithmetic_eq_lem_22340 w (core_arithmetic_prop_lem_170 u) = core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 w u) := by
  funext i
  by_cases h1 : w (u 1) < w (u 0) <;> by_cases h2 : w (u 3) < w (u 2) <;>
    fin_cases i <;> simp [core_arithmetic_eq_lem_22340, core_arithmetic_prop_lem_170, h1, h2, Equiv.swap_apply_def]

theorem combinatorics_graph_ne_zero_lem_432 (K : Type) {F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  rw [show (2 : F) = algebraMap K F 2 from (map_ofNat _ 2).symm]
  exact (map_ne_zero_iff _ (algebraMap K F).injective).2 two_ne_zero

theorem combinatorics_graph_eq_lem_5686 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {B : Set F} (C : CombinatoricsGraphNs340 D B fun δ _ => wittSubspaceDef_4 D δ u)
    {e e' : Σ x, (C.S x).Dir} (he : C.Edge e e') : (C.S e'.1).polynomial_rings_lt_lem_158 2 = (C.S e.1).polynomial_rings_lt_lem_158 2 := by
  obtain ⟨-, -, len, -, h⟩ := C.edge e e' he
  have h2 := (h 2 (card_le_lem_556 (by norm_num) (List.mem_append_left _
      (by unfold LevelSeven.complex_analytic_eq_lem_98; simp)))).2.1
  have o : ∀ (S : CoreArithmeticNs212 2 K F D) d, IsPolynomialRingsIffPred48 (S.w d 2) = 0 := fun S d => by
    rw [combinatorics_graph_eq_lem_5210]; exact S.prop_fld_810 2
  have n : ∀ (S : CoreArithmeticNs212 2 K F D) d, S.w d 2 ≠ 0 := fun S d =>
    (map_ne_zero _).2 (combinatorics_graph_ne_zero_lem_432 K)
  rw [← combinatorics_graph_eq_lem_5210 (C.S e'.1) e'.2, ← combinatorics_graph_eq_lem_5210 (C.S e.1) e.2]
  exact combinatorics_graph_iff_lem_46 (n _ _) (n _ _) (by rw [h2, o]; simp) (by rw [o, o])

theorem combinatorics_graph_ne_zero_lem_306 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w w' : Valuation F Γ) (δ : F → F) {u b : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (h_eq_hyp_6258 : ∀ i, ∃ k, b i = u k) (hcmp : ∀ k l, (w (u k) < w (u l) ↔ w' (u k) < w' (u l)))
    (h : wittSubspaceDef_750 D w δ b ≠ 0) : wittSubspaceDef_750 D w' δ b ≠ 0 := by
  have hb' : ∀ i j, (w (b i) < w (b j) ↔ w' (b i) < w' (b j)) := fun i j => by
    obtain ⟨k, hk⟩ := h_eq_hyp_6258 i; obtain ⟨l, hl⟩ := h_eq_hyp_6258 j; rw [hk, hl]; exact hcmp k l
  have h_mem_hyp_4078 : ∀ i, ∃ k, core_arithmetic_eq_lem_22340 w' b i = u k := fun i => by unfold core_arithmetic_eq_lem_22340; exact h_eq_hyp_6258 _
  have ha' : ∀ i j, (w (core_arithmetic_eq_lem_22340 w' b i) < w (core_arithmetic_eq_lem_22340 w' b j) ↔ w' (core_arithmetic_eq_lem_22340 w' b i) < w' (core_arithmetic_eq_lem_22340 w' b j)) :=
    fun i j => by
      obtain ⟨k, hk⟩ := h_mem_hyp_4078 i; obtain ⟨l, hl⟩ := h_mem_hyp_4078 j; rw [hk, hl]; exact hcmp k l
  have ha0 : ∀ i, core_arithmetic_eq_lem_22340 w' b i ≠ 0 := fun i => by obtain ⟨k, hk⟩ := h_mem_hyp_4078 i; rw [hk]; exact hu k
  unfold wittSubspaceDef_750 IsWittSubspaceLtPred50 at h ⊢
  rw [combinatorics_graph_eq_lem_4504 w w' b hb'] at h
  simp only [ha' 0 1] at h
  refine div_ne_zero ((map_ne_zero w').2 fun c => h ?_) (pow_ne_zero _ ?_)
  · rw [c, map_zero, zero_div]
  · exact (lt_of_lt_of_le (zero_lt_iff.2 ((map_ne_zero w').2 (ha0 0)))
      (Finset.le_sup (f := fun i => w' (core_arithmetic_eq_lem_22340 w' b i)) (Finset.mem_univ 0))).ne'

theorem combinatorics_graph_prop_lem_466 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven.CoreArithmeticOneNs D u) (h_le_hyp_4622 : IsCoreArithmeticExistsPred402) {L Θ :
        Γ}
    (S : CoreArithmeticNs212 2 K F D) (hN : IsCoreArithmeticNeZeroPred28 u S L Θ) (IsConvexMeasureExistsPred82 : IsCoreArithmeticLePred266 u S Θ) {M : Γ} (prop_fld_1538 : M ≠ 0)
    (hMod : IsPolynomialRingsIffPred48 M = 0) (h_finrank_le_hyp_52 : S.polynomial_rings_lt_lem_158 2 ^ 4 * Θ ^ 2 ≤ M) (h_step_hyp_19990 : polynomialRingsDef_766 D S.polynomial_rings_lt_lem_158 S.δ0 u ≤ M)
    {b : Fin 4 → F} (hb : b ∈ [u, core_arithmetic_prop_lem_170 u]) (d : S.Dir) (hd : wittSubspaceDef_750 D (S.w d) (S.δ d) b = M) :
    wittSubspaceDef_750 D S.polynomial_rings_lt_lem_158 S.δ0 b = M := by
  obtain ⟨-, Y, h_mem_hyp_2608, h_step_hyp_44126, h_det_lt_hyp_4, h_step_hyp_27234⟩ := h_le_hyp_4622 K F D u hs S L Θ hN IsConvexMeasureExistsPred82
  have h_step_hyp_10654 : Y < M := lt_of_lt_of_le h_det_lt_hyp_4 (max_le h_step_hyp_19990 h_finrank_le_hyp_52)
  have h_lt_hyp_236 : matrixLinearDef_900 Y < matrixLinearDef_900 M := by
    rcases (combinatorics_graph_iff_lem_280 h_mem_hyp_2608 prop_fld_1538).1 h_step_hyp_10654 with h | h
    · exact h
    · rw [hMod, h_step_hyp_44126] at h; exact absurd h.2 (lt_irrefl _)
  have e := h_step_hyp_27234 d b hb
  rw [hd, max_eq_left h_step_hyp_10654.le] at e
  have hz : IsPolynomialRingsIffPred48 (wittSubspaceDef_750 D S.polynomial_rings_lt_lem_158 S.δ0 b) = 0 := combinatorics_graph_eq_zero_lem_84 S S.δ0 _
  rcases le_or_gt (wittSubspaceDef_750 D S.polynomial_rings_lt_lem_158 S.δ0 b) Y with c | c
  · rw [max_eq_right c] at e; linarith
  · rw [max_eq_left c.le] at e
    exact combinatorics_graph_iff_lem_46 (lt_of_le_of_lt zero_le c).ne' prop_fld_1538 e.symm (by rw [hz, hMod])

theorem combinatorics_graph_prop_lem_1312 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven.CoreArithmeticOneNs D u)
    (hu : IsWittSubspaceExistsPred316 K u fun _ e => e = 0 ∨ 7 ≤ e) {L Θ : Γ} (h_step_hyp_30520 : IsCoreArithmeticNeZeroPred38) (S : CoreArithmeticNs212 2 K F D)
    (hN : IsCoreArithmeticNeZeroPred28 u S L Θ) (d : S.Dir) (q : F → F) (IsTensorLiouvillePropPred10 : IsCoreArithmeticExistsPred486 S q (wittSubspaceDef_4 D (S.δ d) u) d)
    {b : Fin 4 → F} (hb : b ∈ [u, core_arithmetic_prop_lem_170 u]) (hpos : 0 < IsPolynomialRingsIffPred48 (S.w d (b 1 / b 3)))
    (hlg : matrixLinearDef_900 (S.w d (b 2)) = matrixLinearDef_900 (S.w d (b 3))) :
    IsPolynomialRingsIffPred48 (S.w d (core_arithmetic_eq_lem_22340 (S.w d) b 0 / core_arithmetic_eq_lem_22340 (S.w d) b 1)) ≠ 0 := by
  have polynomial_rings_eq_lem_496 : ∀ i, b i ≠ 0 := fun i => by
    obtain ⟨k, hk⟩ := (combinatorics_graph_exists_lem_252 hb i).1; rw [hk]; exact hs.ne k
  have hmem : core_arithmetic_eq_lem_22340 (S.w d) b ∈ [core_arithmetic_eq_lem_22340 (S.w d) u, core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 (S.w d) u)] := by
    rcases List.mem_cons.1 hb with rfl | h
    · exact List.mem_cons_self ..
    · rw [List.mem_singleton.1 h, combinatorics_graph_eq_lem_1792]
      exact List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)
  have h13 := ((h_step_hyp_30520 K F D u hs S L Θ hN hu d q IsTensorLiouvillePropPred10) _ hmem).1
  obtain ⟨v0, v1, v3⟩ := combinatorics_graph_lt_lem_102 (S.w d) b
  rw [v1, v3] at h13
  rw [v0, v1]
  have core_arithmetic_le_lem_1400 : IsPolynomialRingsIffPred48 (S.w d (if S.w d (b 3) < S.w d (b 2) then b 2 else b 3)) ≤ IsPolynomialRingsIffPred48 (S.w d (b 3)) := by
    split_ifs with h
    · rcases (combinatorics_graph_iff_lem_280 ((map_ne_zero _).2 (polynomial_rings_eq_lem_496 3)) ((map_ne_zero _).2 (polynomial_rings_eq_lem_496 2))).1 h with h' | h'
      · exact absurd hlg (ne_of_gt h')
      · exact h'.2.le
    · exact le_refl _
  have convexMeasureDef_106 : (if S.w d (b 3) < S.w d (b 2) then b 2 else b 3) ≠ 0 := by
    split_ifs <;> exact polynomial_rings_eq_lem_496 _
  generalize hc3 : (if S.w d (b 3) < S.w d (b 2) then b 2 else b 3) = matrix_linear_eq_lem_12938 at h13 core_arithmetic_le_lem_1400 convexMeasureDef_106
  rw [combinatorics_graph_eq_lem_5558 _ (polynomial_rings_eq_lem_496 1) (polynomial_rings_eq_lem_496 3)] at hpos
  by_cases matrix_linear_le_lem_662 : S.w d (b 1) < S.w d (b 0)
  · rw [if_pos matrix_linear_le_lem_662, if_pos matrix_linear_le_lem_662, combinatorics_graph_eq_lem_5558 _ (polynomial_rings_eq_lem_496 1) (polynomial_rings_eq_lem_496 0)]
    rw [if_pos matrix_linear_le_lem_662, combinatorics_graph_eq_lem_5558 _ (polynomial_rings_eq_lem_496 0) convexMeasureDef_106] at h13
    omega
  · rw [if_neg matrix_linear_le_lem_662, combinatorics_graph_eq_lem_5558 _ (polynomial_rings_eq_lem_496 1) convexMeasureDef_106] at h13
    omega

theorem combinatorics_graph_prop_lem_706 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven.CoreArithmeticOneNs D u) (hu : IsWittSubspaceExistsPred316 K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {B : Set F} (hB : IsAbsProdExistsPred2 D u ⊆ B) (C : CombinatoricsGraphNs340 D B fun δ _ => wittSubspaceDef_4 D δ u) {L Θ : Γ}
    (hN : ∀ x, IsCoreArithmeticNeZeroPred28 u (C.S x) L Θ) (IsConvexMeasureExistsPred82 : ∀ x, IsCoreArithmeticLePred266 u (C.S x) Θ) (h_le_hyp_4622 : IsCoreArithmeticExistsPred402) (h_step_hyp_59144 : IsCoreArithmeticMemPred58) (h_step_hyp_30520 :
        IsCoreArithmeticNeZeroPred38) (x : C.V) (hM : ConvexMeasureNs1152 u (C.S x))
    (hx : ∀ y, polynomialRingsDef_766 D (C.S y).polynomial_rings_lt_lem_158 (C.S y).δ0 u ≤ polynomialRingsDef_766 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 u) (b : Fin 4 → F) (hb : b
        ∈ [u, core_arithmetic_prop_lem_170 u]) (d : (C.S x).Dir)
    (hlt : (C.S x).w d (b 1) < (C.S x).w d (b 3)) (hya : wittSubspaceDef_750 D ((C.S x).w d) ((C.S x).δ d) b = polynomialRingsDef_766 D
        (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 u) :
    ∃ (y : C.V) (d' : (C.S y).Dir), IsCoreArithmeticExistsPred486 (C.S y) (C.q y d') (wittSubspaceDef_4 D ((C.S y).δ d') u) d' ∧
      (¬ ∃ e', C.Edge ⟨y, d'⟩ e') ∧
      wittSubspaceDef_750 D ((C.S y).w d') ((C.S y).δ d') b = polynomialRingsDef_766 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 u ∧
      (C.S y).w d' 2 ^ 4 * Θ ^ 2 ≤ wittSubspaceDef_750 D ((C.S y).w d') ((C.S y).δ d') b ∧ IsPolynomialRingsIffPred48 (wittSubspaceDef_750 D ((C.S y).w d')
          ((C.S y).δ d') b) = 0 ∧
      IsPolynomialRingsIffPred48 ((C.S y).w d' (core_arithmetic_eq_lem_22340 ((C.S y).w d') b 0 / core_arithmetic_eq_lem_22340 ((C.S y).w d') b 1)) ≠ 0 := by
  have hfin := C.finite
  have hu0 : ∀ i, u i ≠ 0 := hs.ne
  have h_eq_hyp_6258 := combinatorics_graph_exists_lem_252 hb
  have polynomial_rings_eq_lem_496 : ∀ i, b i ≠ 0 := fun i => by obtain ⟨k, hk⟩ := (h_eq_hyp_6258 i).1; rw [hk]; exact hu0 k
  have hg : ∀ δ, b 1 / b 3 ∈ wittSubspaceDef_4 D δ u := fun δ => by
    obtain ⟨k, hk⟩ := (h_eq_hyp_6258 1).1; obtain ⟨l, hl⟩ := (h_eq_hyp_6258 3).1
    rw [hk, hl]; exact combinatorics_graph_mem_lem_332 D δ hu0 k l
  have hgne : b 1 / b 3 ≠ 0 := div_ne_zero (polynomial_rings_eq_lem_496 1) (polynomial_rings_eq_lem_496 3)
  have h_step_hyp_19804 : ∀ y, (C.S y).polynomial_rings_lt_lem_158 (u 0 + u 1) < norm_le_lem (C.S y).polynomial_rings_lt_lem_158 u := fun y => (hN y).2.2.2.2.2.1.2.1
  have h_step_hyp_20156 := combinatorics_graph_prop_lem_1140 hs hu hB C hN IsConvexMeasureExistsPred82 h_le_hyp_4622 h_step_hyp_30520 x hx
  set M := polynomialRingsDef_766 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 u with h_step_hyp_22732
  have h_ne_zero_hyp_102 : (C.S x).polynomial_rings_lt_lem_158 2 ^ 4 * Θ ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ ((map_ne_zero _).2 (combinatorics_graph_ne_zero_lem_432 K)))
      (pow_ne_zero _ (hN x).2.2.1)
  have prop_fld_1538 : M ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.2 h_ne_zero_hyp_102) h_step_hyp_20156.1).ne'
  have hMod : IsPolynomialRingsIffPred48 M = 0 := combinatorics_graph_eq_zero_lem_92 _ _ _
  have hTop : ∀ y, polynomialRingsDef_766 D (C.S y).polynomial_rings_lt_lem_158 (C.S y).δ0 u = M → IsWittSubspaceLePred160 u (C.S y) Θ := fun y hy =>
    combinatorics_graph_prop_lem_1140 hs hu hB C hN IsConvexMeasureExistsPred82 h_le_hyp_4622 h_step_hyp_30520 y (fun z => (hx z).trans hy.ge)
  have key : ∀ n : ℕ, ∀ (y : C.V) (e : (C.S y).Dir),
      {z | matrixLinearDef_900 ((C.S z).polynomial_rings_lt_lem_158 (b 1 / b 3)) < matrixLinearDef_900 ((C.S y).polynomial_rings_lt_lem_158 (b 1 / b 3))}.ncard < n →
      polynomialRingsDef_766 D (C.S y).polynomial_rings_lt_lem_158 (C.S y).δ0 u = M → matrixLinearDef_900 ((C.S y).polynomial_rings_lt_lem_158 (b 2)) = matrixLinearDef_900 ((C.S y).polynomial_rings_lt_lem_158 (b 3)) →
      wittSubspaceDef_750 D ((C.S y).w e) ((C.S y).δ e) b = M → 0 < IsPolynomialRingsIffPred48 ((C.S y).w e (b 1 / b 3)) →
      matrixLinearDef_900 ((C.S y).polynomial_rings_lt_lem_158 (b 1 / b 3)) ≤ 0 →
      ∃ (y : C.V) (d' : (C.S y).Dir), IsCoreArithmeticExistsPred486 (C.S y) (C.q y d') (wittSubspaceDef_4 D ((C.S y).δ d') u) d' ∧
      (¬ ∃ e', C.Edge ⟨y, d'⟩ e') ∧
        wittSubspaceDef_750 D ((C.S y).w d') ((C.S y).δ d') b = M ∧
        (C.S y).w d' 2 ^ 4 * Θ ^ 2 ≤ wittSubspaceDef_750 D ((C.S y).w d') ((C.S y).δ d') b ∧
        IsPolynomialRingsIffPred48 (wittSubspaceDef_750 D ((C.S y).w d') ((C.S y).δ d') b) = 0 ∧
        IsPolynomialRingsIffPred48 ((C.S y).w d' (core_arithmetic_eq_lem_22340 ((C.S y).w d') b 0 / core_arithmetic_eq_lem_22340 ((C.S y).w d') b 1)) ≠ 0 := by
    intro n
    induction n with
    | zero => intro y e hn; exact absurd hn (Nat.not_lt_zero _)
    | succ n ih =>
      intro y e hn h_step_hyp_19990 hlg hya hpos hP
      rcases Classical.em (∃ e', C.Edge ⟨y, e⟩ e') with ⟨⟨y', d'⟩, he⟩ | h_le_hyp_6690
      ·
        obtain ⟨hδ, -, len, hlen, hT⟩ := C.edge _ _ he
        obtain ⟨h_step_hyp_17744, h_le_hyp_5274, -⟩ := hT _ (hg _)
        dsimp only at hδ h_step_hyp_17744 h_le_hyp_5274
        have h_lt_hyp_2104 : (0 : ℝ) < IsPolynomialRingsIffPred48 ((C.S y).w e (b 1 / b 3)) := by exact_mod_cast hpos
        have hlt : matrixLinearDef_900 ((C.S y').polynomial_rings_lt_lem_158 (b 1 / b 3)) < matrixLinearDef_900 ((C.S y).polynomial_rings_lt_lem_158 (b 1 / b 3)) := by
          rw [← (C.S y').size d', ← (C.S y).size e, h_le_hyp_5274]
          have := mul_pos hlen h_lt_hyp_2104
          linarith
        have h_lt_hyp_516 : (C.S y').polynomial_rings_lt_lem_158 (b 1 / b 3) < 1 :=
          (combinatorics_graph_iff_lem_280 ((map_ne_zero _).2 hgne) one_ne_zero).2 (.inl (by rw [matrix_linear_eq_zero_lem_146]; linarith))
        rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (polynomial_rings_eq_lem_496 3)))] at h_lt_hyp_516
        obtain ⟨h_not_hyp_184, h23⟩ := combinatorics_graph_eq_lem_2254 hs (C.S y') (h_step_hyp_19804 y') hb h_lt_hyp_516
        have h_step_hyp_16952 : wittSubspaceDef_750 D ((C.S y').w d') ((C.S y').δ d') b = M := by
          obtain ⟨len', -, hB'⟩ := combinatorics_graph_lt_lem_214 hs C ⟨y, e⟩ ⟨y', d'⟩ he
          obtain ⟨matrix_linear_le_lem_2040, l1⟩ := hB' b hb
          dsimp only at matrix_linear_le_lem_2040 l1
          rw [hya] at matrix_linear_le_lem_2040 l1
          have ne : wittSubspaceDef_750 D ((C.S y').w d') ((C.S y').δ d') b ≠ 0 := by
            rw [← hδ]
            exact combinatorics_graph_ne_zero_lem_306 D _ _ _ hu0 (fun i => (h_eq_hyp_6258 i).1)
              (fun k l => combinatorics_graph_iff_lem_456 C hu0 he k l) (by rw [hya]; exact prop_fld_1538)
          exact combinatorics_graph_iff_lem_46 ne prop_fld_1538 (by rw [l1, hMod]; simp) (by rw [matrix_linear_le_lem_2040, hMod]; simp)
        have h_log_hyp_560 : (C.S y').polynomial_rings_lt_lem_158 2 ^ 4 * Θ ^ 2 ≤ M := by
          rw [combinatorics_graph_eq_lem_5686 C he]; exact (hTop y h_step_hyp_19990).1.trans h_step_hyp_19990.le
        have h_ne_zero_hyp_1962 := combinatorics_graph_prop_lem_466 hs h_le_hyp_4622 (C.S y') (hN y') (IsConvexMeasureExistsPred82 y') prop_fld_1538 hMod h_log_hyp_560
          (hx y') hb d' h_step_hyp_16952
        have hyy' : polynomialRingsDef_766 D (C.S y').polynomial_rings_lt_lem_158 (C.S y').δ0 u = M :=
          le_antisymm (hx y') ((le_of_eq h_ne_zero_hyp_1962.symm).trans (combinatorics_graph_le_lem_544 _ _ hb))
        have matrix_linear_exists_of_mvpoly_poly_lem_80 := h_step_hyp_59144 K F D u hs (C.S y') L Θ (hN y') (IsConvexMeasureExistsPred82 y') (hTop y' hyy') h_not_hyp_184 b hb
          (h_ne_zero_hyp_1962.trans hyy'.symm)
        obtain ⟨d'', h_eq_hyp_8226⟩ : ∃ d'', 0 < IsPolynomialRingsIffPred48 ((C.S y').w d'' (b 1 / b 3)) := by
          by_contra h_step_hyp_27318
          have hcon : ∀ d, IsPolynomialRingsIffPred48 ((C.S y').w d (b 1 / b 3)) ≤ 0 := fun d =>
            not_lt.1 fun h => h_step_hyp_27318 ⟨d, h⟩
          have z := combinatorics_graph_eq_zero_of_supp_sum_lem (f := fun d => -IsPolynomialRingsIffPred48 ((C.S y').w d (b 1 / b 3)))
            (by simpa [Function.support] using (C.S y').fin (b 1 / b 3))
            (fun d => by linarith [hcon d]) (by rw [finsum_neg_distrib, (C.S y').sum]; simp) d'
          omega
        have hsub : {z | matrixLinearDef_900 ((C.S z).polynomial_rings_lt_lem_158 (b 1 / b 3)) < matrixLinearDef_900 ((C.S y').polynomial_rings_lt_lem_158 (b 1 / b 3))} ⊂
            {z | matrixLinearDef_900 ((C.S z).polynomial_rings_lt_lem_158 (b 1 / b 3)) < matrixLinearDef_900 ((C.S y).polynomial_rings_lt_lem_158 (b 1 / b 3))} :=
          (Set.ssubset_iff_of_subset fun z hz => lt_trans hz hlt).2
            ⟨y', hlt, fun h => lt_irrefl (matrixLinearDef_900 ((C.S y').polynomial_rings_lt_lem_158 (b 1 / b 3))) h⟩
        exact ih y' d'' (lt_of_lt_of_le (Set.ncard_lt_ncard hsub) (Nat.lt_succ_iff.1 hn)) hyy'
          (congrArg matrixLinearDef_900 h23) ((matrix_linear_exists_of_mvpoly_poly_lem_80 d'').trans hyy') h_eq_hyp_8226 (by linarith)
      rcases C.kinds y e with h_exp_le_hyp_114 | h_supp_mem_hyp_54 | IsTensorLiouvillePropPred10
      · exact absurd h_exp_le_hyp_114 h_le_hyp_6690
      ·
        exfalso
        obtain ⟨R, hR, h_le_hyp_668⟩ := h_supp_mem_hyp_54
        have hB1 : ∀ i, b i ∈ B := fun i => by
          obtain ⟨k, hk⟩ := (h_eq_hyp_6258 i).1; exact hB (Or.inl (Or.inl ⟨k, hk⟩))
        have m1 : b 1 / b 3 ∈ R := by
          rw [div_eq_mul_inv]; exact mul_mem (hR _ (hB1 1)).1 (hR _ (hB1 3)).2
        have log_sum_prod_exists_lem : b 3 / b 1 ∈ R := by
          rw [div_eq_mul_inv]; exact mul_mem (hR _ (hB1 3)).1 (hR _ (hB1 1)).2
        have matrix_linear_le_lem_2040 := (h_le_hyp_668 _ m1).2.2.2
        have polynomial_rings_le_lem_1078 := (h_le_hyp_668 _ log_sum_prod_exists_lem).2.2.2
        rw [combinatorics_graph_eq_lem_5558 _ (polynomial_rings_eq_lem_496 1) (polynomial_rings_eq_lem_496 3)] at matrix_linear_le_lem_2040 hpos
        rw [combinatorics_graph_eq_lem_5558 _ (polynomial_rings_eq_lem_496 3) (polynomial_rings_eq_lem_496 1)] at polynomial_rings_le_lem_1078
        omega
      ·
        refine ⟨y, e, IsTensorLiouvillePropPred10, h_le_hyp_6690, hya, ?_, by rw [hya]; exact hMod, ?_⟩
        · rw [hya, combinatorics_graph_eq_lem_5210]; exact (hTop y h_step_hyp_19990).1.trans h_step_hyp_19990.le
        · exact combinatorics_graph_prop_lem_1312 hs hu h_step_hyp_30520 (C.S y) (hN y) e (C.q y e) IsTensorLiouvillePropPred10 hb hpos
            (by rw [(C.S y).size, (C.S y).size]; exact hlg)
  have h_step_hyp_31388 := combinatorics_graph_eq_lem_5564 hs (C.S x) (h_step_hyp_19804 x) hM
  have h_step_hyp_22798 : ∀ i, (C.S x).polynomial_rings_lt_lem_158 (b i) = norm_le_lem (C.S x).polynomial_rings_lt_lem_158 u := fun i => by
    obtain ⟨k, hk⟩ := (h_eq_hyp_6258 i).1; rw [hk]; exact h_step_hyp_31388 k
  have h_step_hyp_4210 : ∀ i, matrixLinearDef_900 ((C.S x).w d (b i)) = matrixLinearDef_900 ((C.S x).polynomial_rings_lt_lem_158 (b 3)) := fun i => by
    rw [(C.S x).size, h_step_hyp_22798, h_step_hyp_22798]
  have h_lt_hyp_1446 : 0 < IsPolynomialRingsIffPred48 ((C.S x).w d (b 1 / b 3)) := by
    rw [combinatorics_graph_eq_lem_5558 _ (polynomial_rings_eq_lem_496 1) (polynomial_rings_eq_lem_496 3)]
    rcases (combinatorics_graph_iff_lem_280 ((map_ne_zero _).2 (polynomial_rings_eq_lem_496 1)) ((map_ne_zero _).2 (polynomial_rings_eq_lem_496 3))).1 hlt with h | h
    · rw [h_step_hyp_4210 1, h_step_hyp_4210 3] at h; exact absurd h (lt_irrefl _)
    · exact sub_pos.2 h.2
  have hPx : matrixLinearDef_900 ((C.S x).polynomial_rings_lt_lem_158 (b 1 / b 3)) ≤ 0 := le_of_eq (by
    rw [map_div₀, h_step_hyp_22798, h_step_hyp_22798,
      div_self (by rw [← h_step_hyp_22798 3]; exact (map_ne_zero _).2 (polynomial_rings_eq_lem_496 3)), matrix_linear_eq_zero_lem_146])
  exact key _ x d (Nat.lt_succ_self _) rfl (by rw [h_step_hyp_22798, h_step_hyp_22798]) hya h_lt_hyp_1446 hPx

namespace CombinatoricsGraphNs526

theorem combinatorics_graph_eq_lem_4844 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    core_arithmetic_eq_lem_22340 w (core_arithmetic_prop_lem_170 u) = core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 w u) := by
  funext i
  by_cases h1 : w (u 1) < w (u 0) <;> by_cases h2 : w (u 3) < w (u 2) <;>
    fin_cases i <;> simp [core_arithmetic_eq_lem_22340, core_arithmetic_prop_lem_170, h1, h2, Equiv.swap_apply_def]

theorem combinatorics_graph_exists_lem_400 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (i : Fin 4) :
    (∃ j, core_arithmetic_eq_lem_22340 w b i = b j) ∧ ∃ j, core_arithmetic_eq_lem_22340 w b j = b i := by
  simp only [core_arithmetic_eq_lem_22340, Function.comp_apply]
  set σ1 : Perm (Fin 4) := if w (b 1) < w (b 0) then swap 0 1 else 1
  set σ2 : Perm (Fin 4) := if w (b 3) < w (b 2) then swap 2 3 else 1
  exact ⟨⟨_, rfl⟩, σ2.symm (σ1.symm i), by simp⟩

theorem abs_ne_zero_lem_306 {a : Γ} (h : matrixLinearDef_900 a < 0) : a < 1 := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact zero_lt_one
  · exact (combinatorics_graph_iff_lem_280 ha one_ne_zero).2 (.inl (by rw [matrix_linear_eq_zero_lem_146]; exact h))

theorem abs_eq_zero_lem_270 {a : Γ} (ha : a ≠ 0) (hl : 0 ≤ matrixLinearDef_900 a) (ho : IsPolynomialRingsIffPred48 a = 0) : 1 ≤ a := by
  refine (artin_galois_le_of_val_lem one_ne_zero ha).2 ?_
  rcases hl.lt_or_eq with h | h
  · exact .inl (by rw [matrix_linear_eq_zero_lem_146]; exact h)
  · exact .inr ⟨by rw [matrix_linear_eq_zero_lem_146]; exact h, by rw [ho, norm_eventually_lem_12]⟩

theorem combinatorics_graph_eq_zero_lem_324 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (g : F) (h : ∀ d, 0 ≤ IsPolynomialRingsIffPred48 (S.w d g)) (d : S.Dir) : IsPolynomialRingsIffPred48 (S.w d g) = 0 :=
  combinatorics_graph_eq_zero_of_supp_sum_lem (S.fin g) h (S.sum g).le d

theorem combinatorics_graph_eq_lem_1836 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    matrixLinearDef_900 (a / b) = matrixLinearDef_900 a - matrixLinearDef_900 b := by
  have h := artin_galois_le_lem_1172 (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at h
  linarith

theorem abs_le_lem_770 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (h0 : b 0 ≠ 0)
    (h1 : b 1 ≠ 0) : w (core_arithmetic_eq_lem_22340 w b 0 / core_arithmetic_eq_lem_22340 w b 1) ≤ 1 ∧
      matrixLinearDef_900 (w (core_arithmetic_eq_lem_22340 w b 0 / core_arithmetic_eq_lem_22340 w b 1)) = -|matrixLinearDef_900 (w (b 0)) - matrixLinearDef_900 (w (b 1))| := by
  have hw0 : w (b 0) ≠ 0 := (map_ne_zero w).2 h0
  have hw1 : w (b 1) ≠ 0 := (map_ne_zero w).2 h1
  simp only [core_arithmetic_eq_lem_22340, Function.comp_apply]
  by_cases h : w (b 1) < w (b 0)
  · have e0 : ((if w (b 3) < w (b 2) then swap 2 3 else 1 : Perm (Fin 4)) 0) = 0 := by
      split_ifs <;> simp [Equiv.swap_apply_def]
    have e1 : ((if w (b 3) < w (b 2) then swap 2 3 else 1 : Perm (Fin 4)) 1) = 1 := by
      split_ifs <;> simp [Equiv.swap_apply_def]
    rw [e0, e1]
    simp only [h, ite_true, Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [map_div₀]
    refine ⟨(div_le_one₀ (lt_of_le_of_ne zero_le hw0.symm)).2 h.le, ?_⟩
    rw [combinatorics_graph_eq_lem_1836 hw1 hw0]
    have hl : matrixLinearDef_900 (w (b 1)) ≤ matrixLinearDef_900 (w (b 0)) := by
      rcases (artin_galois_le_of_val_lem hw1 hw0).1 h.le with c | ⟨c, _⟩
      · exact c.le
      · exact c.le
    rw [abs_of_nonneg (by linarith)]
    ring
  · have e0 : ((if w (b 3) < w (b 2) then swap 2 3 else 1 : Perm (Fin 4)) 0) = 0 := by
      split_ifs <;> simp [Equiv.swap_apply_def]
    have e1 : ((if w (b 3) < w (b 2) then swap 2 3 else 1 : Perm (Fin 4)) 1) = 1 := by
      split_ifs <;> simp [Equiv.swap_apply_def]
    rw [e0, e1]
    simp only [h, ite_false, Equiv.Perm.one_apply]
    have h' : w (b 0) ≤ w (b 1) := not_lt.1 h
    rw [map_div₀]
    refine ⟨(div_le_one₀ (lt_of_le_of_ne zero_le hw1.symm)).2 h', ?_⟩
    rw [combinatorics_graph_eq_lem_1836 hw0 hw1]
    have hl : matrixLinearDef_900 (w (b 0)) ≤ matrixLinearDef_900 (w (b 1)) := by
      rcases (artin_galois_le_of_val_lem hw0 hw1).1 h' with c | ⟨c, _⟩
      · exact c.le
      · exact c.le
    rw [abs_of_nonpos (by linarith)]
    ring

theorem combinatorics_graph_exists_lem_40 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hs : LevelSeven.CoreArithmeticOneNs D u) {b : Fin 4 → F} (hb : b ∈ [u, core_arithmetic_prop_lem_170 u]) :
    (∀ k, ∃ j, b k = u j) ∧ (∀ j, ∃ k, u j = b k) ∧ b 0 + b 1 + b 2 + b 3 = 0 ∧
      (b 0 + b 1 = u 0 + u 1 ∨ b 0 + b 1 = -(u 0 + u 1)) := by
  have he := hs.eq
  simp only [Fin.sum_univ_four] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact ⟨fun k => ⟨k, rfl⟩, fun j => ⟨j, rfl⟩, he, .inl rfl⟩
  · refine ⟨fun k => ?_, fun j => ?_, ?_, .inr ?_⟩
    · fin_cases k
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
    · fin_cases j
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
    · simp only [core_arithmetic_prop_lem_170, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      linear_combination he
    · simp only [core_arithmetic_prop_lem_170, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination he

theorem combinatorics_graph_eq_lem_1726 {F : Type} [Field F] (v : Valuation F Γ) {x y z : F}
    (h : x + y + z = 0) (hx : v x < v y) : v z = v y := by
  have hz : z = -(x + y) := by linear_combination h
  rw [hz, Valuation.map_neg, Valuation.map_add_eq_of_lt_right _ hx]

theorem combinatorics_graph_eq_lem_5896 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K
    F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven.CoreArithmeticOneNs D u) {L Θ : Γ} (S : CoreArithmeticNs212 2 K F D)
    (hN : IsCoreArithmeticNeZeroPred28 u S L Θ) (b : Fin 4 → F) (hb : b ∈ [u, core_arithmetic_prop_lem_170 u])
    (hQ : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 0)) ≠ matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (b 1))) :
    ¬ ConvexMeasureNs1152 u S ∧ ∀ d, core_arithmetic_eq_lem_22340 (S.w d) b = core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b := by
  obtain ⟨hbu, combinatoricsGraphDef_132, hsum, matrix_linear_eq_lem_7668⟩ := combinatorics_graph_exists_lem_40 hs hb
  have h_step_hyp_9938 : ∀ k, b k ≠ 0 := fun k => by obtain ⟨j, hj⟩ := hbu k; rw [hj]; exact hs.ne j
  have hO : S.polynomial_rings_lt_lem_158 (u 0 + u 1) < norm_le_lem S.polynomial_rings_lt_lem_158 u := hN.2.2.2.2.2.1.2.1
  have hle : ∀ k, S.polynomial_rings_lt_lem_158 (b k) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 u := fun k => by
    obtain ⟨j, hj⟩ := hbu k
    rw [hj]
    exact Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (u i)) (Finset.mem_univ j)
  obtain ⟨ideal_zmod_eventually_lem, -, hj0⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun i => S.polynomial_rings_lt_lem_158 (u i)
  have hM : ∃ k, S.polynomial_rings_lt_lem_158 (b k) = norm_le_lem S.polynomial_rings_lt_lem_158 u := by
    obtain ⟨k, hk⟩ := combinatoricsGraphDef_132 ideal_zmod_eventually_lem
    exact ⟨k, by rw [← hk]; exact hj0.symm⟩
  have matrix_linear_le_lem_662 : S.polynomial_rings_lt_lem_158 (b 0 + b 1) < norm_le_lem S.polynomial_rings_lt_lem_158 u := by
    rcases matrix_linear_eq_lem_7668 with h | h <;> rw [h]
    · exact hO
    · rwa [Valuation.map_neg]
  have coeff_ne_zero_of_val_lem : S.polynomial_rings_lt_lem_158 (b 0) ≠ S.polynomial_rings_lt_lem_158 (b 1) := fun h => hQ (by rw [h])
  have hmax : S.polynomial_rings_lt_lem_158 (b 0 + b 1) = max (S.polynomial_rings_lt_lem_158 (b 0)) (S.polynomial_rings_lt_lem_158 (b 1)) :=
    Valuation.map_add_of_distinct_val _ coeff_ne_zero_of_val_lem
  have polynomial_rings_eq_lem_496 : S.polynomial_rings_lt_lem_158 (b 0) < norm_le_lem S.polynomial_rings_lt_lem_158 u := lt_of_le_of_lt (hmax ▸ le_max_left _ _) matrix_linear_le_lem_662
  have hb1 : S.polynomial_rings_lt_lem_158 (b 1) < norm_le_lem S.polynomial_rings_lt_lem_158 u := lt_of_le_of_lt (hmax ▸ le_max_right _ _) matrix_linear_le_lem_662
  have det_eq_lem_132 : (b 0 + b 1) + b 3 + b 2 = 0 := by linear_combination hsum
  have h_le_hyp_13608 : (b 0 + b 1) + b 2 + b 3 = 0 := by linear_combination hsum
  have h23 : S.polynomial_rings_lt_lem_158 (b 2) = norm_le_lem S.polynomial_rings_lt_lem_158 u ∧ S.polynomial_rings_lt_lem_158 (b 3) = norm_le_lem S.polynomial_rings_lt_lem_158 u := by
    obtain ⟨k, hk⟩ := hM
    revert hk
    fin_cases k <;> intro hk
    · exact absurd hk polynomial_rings_eq_lem_496.ne
    · exact absurd hk hb1.ne
    · exact ⟨hk, (combinatorics_graph_eq_lem_1726 _ h_le_hyp_13608 (hk ▸ matrix_linear_le_lem_662)).trans hk⟩
    · exact ⟨(combinatorics_graph_eq_lem_1726 _ det_eq_lem_132 (hk ▸ matrix_linear_le_lem_662)).trans hk, hk⟩
  have h_eq_hyp_3280 : S.polynomial_rings_lt_lem_158 (b 0 + b 1) < S.polynomial_rings_lt_lem_158 (b 3) := h23.2 ▸ matrix_linear_le_lem_662
  have htop : ∀ k, S.polynomial_rings_lt_lem_158 (b k) = norm_le_lem S.polynomial_rings_lt_lem_158 u → b k = b 2 ∨ b k = b 3 := fun k hk => by
    revert hk
    fin_cases k <;> intro hk
    · exact absurd hk polynomial_rings_eq_lem_496.ne
    · exact absurd hk hb1.ne
    · exact .inl rfl
    · exact .inr rfl
  have hpos : 0 < norm_le_lem S.polynomial_rings_lt_lem_158 u := lt_of_le_of_lt zero_le' polynomial_rings_eq_lem_496
  refine ⟨?_, fun d => ?_⟩
  · rintro ⟨i, j, hi, hj⟩
    obtain ⟨matrix_linear_eq_lem_7212, hki⟩ := combinatoricsGraphDef_132 i
    rw [hki] at hi
    obtain ⟨polynomial_rings_le_lem_1506, hkj⟩ := combinatoricsGraphDef_132 j
    by_cases hjl : S.polynomial_rings_lt_lem_158 (u j) < norm_le_lem S.polynomial_rings_lt_lem_158 u
    · refine hj 0 ?_
      rw [map_zero, sub_zero, map_div₀, hki, hi, div_lt_one₀ hpos]
      exact hjl
    · have h_le_hyp_13486 : S.polynomial_rings_lt_lem_158 (b polynomial_rings_le_lem_1506) = norm_le_lem S.polynomial_rings_lt_lem_158 u := le_antisymm (hle polynomial_rings_le_lem_1506) (hkj ▸ not_lt.1 hjl)
      have h_ne_zero_hyp_740 := h_step_hyp_9938 2
      have h_eq_hyp_6138 := h_step_hyp_9938 3
      have polynomial_rings_eq_of_mvpoly_poly_lem_560 : S.polynomial_rings_lt_lem_158 (b 2 + b 3) < norm_le_lem S.polynomial_rings_lt_lem_158 u := by
        rw [show b 2 + b 3 = -(b 0 + b 1) by linear_combination hsum, Valuation.map_neg]
        exact matrix_linear_le_lem_662
      rw [hki, hkj] at hj
      rcases htop matrix_linear_eq_lem_7212 hi with e1 | e1 <;> rcases htop polynomial_rings_le_lem_1506 h_le_hyp_13486 with e2 | e2 <;> rw [e1, e2] at hj
      · exact hj 1 (by rw [div_self h_ne_zero_hyp_740, map_one, sub_self, map_zero]; exact zero_lt_one)
      · refine hj (-1) ?_
        rw [show b 3 / b 2 - algebraMap K F (-1) = (b 2 + b 3) / b 2 by
          rw [map_neg, map_one]; field_simp; ring]
        rw [map_div₀, h23.1, div_lt_one₀ hpos]
        exact polynomial_rings_eq_of_mvpoly_poly_lem_560
      · refine hj (-1) ?_
        rw [show b 2 / b 3 - algebraMap K F (-1) = (b 2 + b 3) / b 3 by
          rw [map_neg, map_one]; field_simp; ring]
        rw [map_div₀, h23.2, div_lt_one₀ hpos]
        exact polynomial_rings_eq_of_mvpoly_poly_lem_560
      · exact hj 1 (by rw [div_self h_eq_hyp_6138, map_one, sub_self, map_zero]; exact zero_lt_one)
  · have artin_galois_ne_zero_lem_586 : ¬ S.polynomial_rings_lt_lem_158 (b 3) < S.polynomial_rings_lt_lem_158 (b 2) := by rw [h23.1, h23.2]; exact lt_irrefl _
    have h_not_hyp_158 : ¬ S.w d (b 3) < S.w d (b 2) := by
      rw [combinatorics_graph_eq_lem_1726 _ det_eq_lem_132 (combinatorics_graph_lt_lem_242                          S d h_eq_hyp_3280)]
      exact lt_irrefl _
    by_cases h : S.polynomial_rings_lt_lem_158 (b 1) < S.polynomial_rings_lt_lem_158 (b 0)
    · have h' : S.w d (b 1) < S.w d (b 0) := combinatorics_graph_lt_lem_242          S d h
      simp only [core_arithmetic_eq_lem_22340, if_pos h, if_pos h', if_neg         h_not_hyp_158, if_neg artin_galois_ne_zero_lem_586]
    · have h'' : S.polynomial_rings_lt_lem_158 (b 0) < S.polynomial_rings_lt_lem_158 (b 1) := lt_of_le_of_ne (not_lt.1 h) coeff_ne_zero_of_val_lem
      have h' : ¬ S.w d (b 1) < S.w d (b 0) := not_lt.2       (combinatorics_graph_lt_lem_242 S d h'').le
      simp only [core_arithmetic_eq_lem_22340, if_neg h, if_neg h', if_neg         h_not_hyp_158, if_neg artin_galois_ne_zero_lem_586]

theorem combinatorics_graph_iff_lem_28 {len : ℝ} {a a' b b' : Γ}
    (ha : (a = 0 ↔ a' = 0) ∧ IsPolynomialRingsIffPred48 a' = -IsPolynomialRingsIffPred48 a ∧ matrixLinearDef_900 a' = matrixLinearDef_900 a - len * IsPolynomialRingsIffPred48 a)
    (hb : (b = 0 ↔ b' = 0) ∧ IsPolynomialRingsIffPred48 b' = -IsPolynomialRingsIffPred48 b ∧ matrixLinearDef_900 b' = matrixLinearDef_900 b - len * IsPolynomialRingsIffPred48 b) :
    (a * b = 0 ↔ a' * b' = 0) ∧ IsPolynomialRingsIffPred48 (a' * b') = -IsPolynomialRingsIffPred48 (a * b) ∧
      matrixLinearDef_900 (a' * b') = matrixLinearDef_900 (a * b) - len * IsPolynomialRingsIffPred48 (a * b) := by
  by_cases h0 : a = 0 ∨ b = 0
  · have h_deriv_hyp_28 : a' = 0 ∨ b' = 0 := h0.imp ha.1.1 hb.1.1
    have e1 : a * b = 0 := mul_eq_zero.2 h0
    have e2 : a' * b' = 0 := mul_eq_zero.2 h_deriv_hyp_28
    rw [e1, e2]
    simp [IsPolynomialRingsIffPred48, matrixLinearDef_900]
  · rw [not_or] at h0
    have na' : a' ≠ 0 := fun h => h0.1 (ha.1.2 h)
    have tac_step : b' ≠ 0 := fun h => h0.2 (hb.1.2 h)
    refine ⟨⟨fun h => absurd h (mul_ne_zero h0.1 h0.2),
      fun h => absurd h (mul_ne_zero na' tac_step)⟩, ?_, ?_⟩
    · rw [artin_galois_ne_zero_lem_252 na' tac_step, artin_galois_ne_zero_lem_252 h0.1 h0.2, ha.2.1, hb.2.1]; ring
    · rw [artin_galois_le_lem_1172 na' tac_step, artin_galois_le_lem_1172 h0.1 h0.2, artin_galois_ne_zero_lem_252 h0.1 h0.2, ha.2.2, hb.2.2]; push_cast; ring

theorem combinatorics_graph_iff_lem_228 {len : ℝ} {a a' : Γ}
    (ha : (a = 0 ↔ a' = 0) ∧ IsPolynomialRingsIffPred48 a' = -IsPolynomialRingsIffPred48 a ∧ matrixLinearDef_900 a' = matrixLinearDef_900 a - len * IsPolynomialRingsIffPred48 a) (n : ℕ) :
    (a ^ n = 0 ↔ a' ^ n = 0) ∧ IsPolynomialRingsIffPred48 (a' ^ n) = -IsPolynomialRingsIffPred48 (a ^ n) ∧
      matrixLinearDef_900 (a' ^ n) = matrixLinearDef_900 (a ^ n) - len * IsPolynomialRingsIffPred48 (a ^ n) := by
  induction n with
  | zero => simp [norm_eventually_lem_12, matrix_linear_eq_zero_lem_146]
  | succ n ih => rw [pow_succ, pow_succ]; exact combinatorics_graph_iff_lem_28 ih ha

theorem combinatorics_graph_iff_lem_476 {len : ℝ} {a a' b b' : Γ}
    (ha : (a = 0 ↔ a' = 0) ∧ IsPolynomialRingsIffPred48 a' = -IsPolynomialRingsIffPred48 a ∧ matrixLinearDef_900 a' = matrixLinearDef_900 a - len * IsPolynomialRingsIffPred48 a)
    (hb : (b = 0 ↔ b' = 0) ∧ IsPolynomialRingsIffPred48 b' = -IsPolynomialRingsIffPred48 b ∧ matrixLinearDef_900 b' = matrixLinearDef_900 b - len * IsPolynomialRingsIffPred48 b) :
    (a / b = 0 ↔ a' / b' = 0) ∧ IsPolynomialRingsIffPred48 (a' / b') = -IsPolynomialRingsIffPred48 (a / b) ∧
      matrixLinearDef_900 (a' / b') = matrixLinearDef_900 (a / b) - len * IsPolynomialRingsIffPred48 (a / b) := by
  by_cases nb : b = 0
  · rw [nb, hb.1.1 nb, div_zero, div_zero]
    simp [IsPolynomialRingsIffPred48, matrixLinearDef_900]
  have tac_step : b' ≠ 0 := fun h => nb (hb.1.2 h)
  have inv : ∀ c : Γ, c ≠ 0 → IsPolynomialRingsIffPred48 c⁻¹ = -IsPolynomialRingsIffPred48 c ∧ matrixLinearDef_900 c⁻¹ = -matrixLinearDef_900 c := fun c hc => by
    have h1 := artin_galois_ne_zero_lem_252 (inv_ne_zero hc) hc
    have h2 := artin_galois_le_lem_1172 (inv_ne_zero hc) hc
    rw [inv_mul_cancel₀ hc, norm_eventually_lem_12] at h1
    rw [inv_mul_cancel₀ hc, matrix_linear_eq_zero_lem_146] at h2
    exact ⟨by linarith, by linarith⟩
  have hi : (b⁻¹ = 0 ↔ b'⁻¹ = 0) ∧ IsPolynomialRingsIffPred48 b'⁻¹ = -IsPolynomialRingsIffPred48 b⁻¹ ∧
      matrixLinearDef_900 b'⁻¹ = matrixLinearDef_900 b⁻¹ - len * IsPolynomialRingsIffPred48 b⁻¹ := by
    refine ⟨by simp [nb, tac_step], ?_, ?_⟩
    · rw [(inv b nb).1, (inv b' tac_step).1, hb.2.1]
    · rw [(inv b nb).2, (inv b' tac_step).2, (inv b nb).1, hb.2.2]; push_cast; ring
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact combinatorics_graph_iff_lem_28 ha hi

theorem combinatorics_graph_mem_lem_224 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (u : Fin 4 → F) (i j : Fin 4) :
    artinGaloisDef_26 D (u i / u j) ∈ LevelSeven.complex_analytic_eq_lem_98 D δ u := by
  unfold LevelSeven.complex_analytic_eq_lem_98
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨i,
    List.mem_finRange i, ?_⟩))
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨j, rfl⟩))

theorem combinatorics_graph_mem_lem_306 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven.CoreArithmeticOneNs D u) (w w' : Valuation F Γ) (δ : F → F)
    (len : ℝ) (H : ∀ g ∈ wittSubspaceDef_4 D δ u, IsPolynomialRingsIffPred48 (w' g) = -IsPolynomialRingsIffPred48 (w g) ∧
      matrixLinearDef_900 (w' g) = matrixLinearDef_900 (w g) - len * IsPolynomialRingsIffPred48 (w g) ∧ (w g ≤ 1 ↔ w' g ≤ 1))
    (b : Fin 4 → F) (hb : b ∈ [u, core_arithmetic_prop_lem_170 u]) :
    core_arithmetic_eq_lem_22340 w' b = core_arithmetic_eq_lem_22340 w b ∧ ∀ g ∈ [core_arithmetic_eq_lem_22340 w b 0 / core_arithmetic_eq_lem_22340 w b 1,
            core_arithmetic_eq_lem_22340 w b 0 / core_arithmetic_eq_lem_22340 w b 1 * artinGaloisDef_970 D (core_arithmetic_eq_lem_22340 w b) ^ 8,
            core_arithmetic_eq_lem_22340 w b 0 / core_arithmetic_eq_lem_22340 w b 1 * mvpolyPolyDef_1070 D δ (core_arithmetic_eq_lem_22340 w b) ^ 8],
      IsPolynomialRingsIffPred48 (w' g) = -IsPolynomialRingsIffPred48 (w g) ∧ matrixLinearDef_900 (w' g) = matrixLinearDef_900 (w g) - len * IsPolynomialRingsIffPred48 (w g) := by
  have G : ∀ g ∈ wittSubspaceDef_4 D δ u, (w g = 0 ↔ w' g = 0) ∧ IsPolynomialRingsIffPred48 (w' g) = -IsPolynomialRingsIffPred48 (w g) ∧
      matrixLinearDef_900 (w' g) = matrixLinearDef_900 (w g) - len * IsPolynomialRingsIffPred48 (w g) := fun g hg =>
    ⟨by simp, (H g hg).1, (H g hg).2.1⟩
  have mu : ∀ i, u i ∈ wittSubspaceDef_4 D δ u := fun i =>
    card_le_lem_556 (by norm_num) (List.mem_append_left _ (combinatorics_graph_mem_lem_4 D δ u i))
  have hA : ∀ i j, w (u i) < w (u j) ↔ w' (u i) < w' (u j) := fun i j => by
    have h := (H _ (combinatorics_graph_mem_lem_190 (by norm_num) (List.mem_append_left _ (combinatorics_graph_mem_lem_4 D δ u j))
      (List.mem_append_left _ (combinatorics_graph_mem_lem_4 D δ u i)) (hs.ne i))).2.2
    rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [hs.ne i])),
      div_le_one₀ (zero_lt_iff.2 (by simp [hs.ne i]))] at h
    rw [← not_le, ← not_le, h]
  obtain ⟨ρ, rfl⟩ : ∃ ρ : Perm (Fin 4), b = u ∘ ρ := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact ⟨1, rfl⟩
    · refine ⟨swap 0 2 * swap 1 3, funext fun i => ?_⟩
      fin_cases i <;> simp [core_arithmetic_prop_lem_170, Equiv.swap_apply_def]
  have h_eq_hyp_608 : core_arithmetic_eq_lem_22340 w (u ∘ ρ) = core_arithmetic_eq_lem_22340 w' (u ∘ ρ) := by
    simp only [core_arithmetic_eq_lem_22340, Function.comp_apply, hA]
  obtain ⟨τ, hτ⟩ : ∃ τ : Perm (Fin 4), core_arithmetic_eq_lem_22340 w (u ∘ ρ) = u ∘ τ := by
    unfold core_arithmetic_eq_lem_22340
    split_ifs
    · exact ⟨ρ * swap 0 1 * swap 2 3, rfl⟩
    · exact ⟨ρ * swap 0 1 * 1, rfl⟩
    · exact ⟨ρ * 1 * swap 2 3, rfl⟩
    · exact ⟨ρ * 1 * 1, rfl⟩
  refine ⟨h_eq_hyp_608.symm, ?_⟩
  rw [hτ]
  have h_step_hyp_44640 : ∀ i j, artinGaloisDef_26 D (u i / u j) ∈ wittSubspaceDef_4 D δ u := fun i j =>
    card_le_lem_556 (by norm_num) (List.mem_append_left _ (combinatorics_graph_mem_lem_224 D δ u i j))
  have gj : mvpolyPolyDef_1070 D δ (u ∘ τ) ∈ wittSubspaceDef_4 D δ u :=
    card_le_lem_556 (by norm_num) (List.mem_append_right _ (List.mem_flatMap.2 ⟨⇑τ, by simp, by simp⟩))
  have h_step_hyp_46682 := combinatorics_graph_iff_lem_476 (G _ (mu (τ 0))) (G _ (mu (τ 1)))
  have htA := combinatorics_graph_iff_lem_476 (G _ (h_step_hyp_44640 (τ 0) (τ 1))) (G _ (h_step_hyp_44640 (τ 1) (τ 3)))
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · simp only [Function.comp_apply, map_div₀]
    exact h_step_hyp_46682.2
  · simp only [artinGaloisDef_970, lam, Function.comp_apply, map_mul, map_pow, map_div₀]
    exact (combinatorics_graph_iff_lem_28 h_step_hyp_46682 (combinatorics_graph_iff_lem_228 htA 8)).2
  · simp only [Function.comp_apply, map_mul, map_pow, map_div₀]
    exact (combinatorics_graph_iff_lem_28 h_step_hyp_46682 (combinatorics_graph_iff_lem_228 (G _ gj) 8)).2

theorem combinatorics_graph_lt_lem_372 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K
    F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven.CoreArithmeticOneNs D u) {B : Set F}
    (C : CombinatoricsGraphNs340 D B fun δ _ => wittSubspaceDef_4 D δ u) (e e' : Σ x, (C.S x).Dir) (he : C.Edge e e')
    (b : Fin 4 → F) (hb : b ∈ [u, core_arithmetic_prop_lem_170 u]) :
    core_arithmetic_eq_lem_22340 ((C.S e'.1).w e'.2) b = core_arithmetic_eq_lem_22340 ((C.S e.1).w e.2) b ∧ (C.S e'.1).δ e'.2 = (C.S e.1).δ e.2 ∧
    ∃ len : ℝ, 0 < len ∧ ∀ g ∈ [core_arithmetic_eq_lem_22340 ((C.S e.1).w e.2) b 0 / core_arithmetic_eq_lem_22340 ((C.S e.1).w e.2) b 1,
        core_arithmetic_eq_lem_22340 ((C.S e.1).w e.2) b 0 / core_arithmetic_eq_lem_22340 ((C.S e.1).w e.2) b 1 * artinGaloisDef_970 D (core_arithmetic_eq_lem_22340 ((C.S e.1).w e.2) b) ^ 8,
        core_arithmetic_eq_lem_22340 ((C.S e.1).w e.2) b 0 / core_arithmetic_eq_lem_22340 ((C.S e.1).w e.2) b 1 *
          mvpolyPolyDef_1070 D ((C.S e.1).δ e.2) (core_arithmetic_eq_lem_22340 ((C.S e.1).w e.2) b) ^ 8],
      IsPolynomialRingsIffPred48 ((C.S e'.1).w e'.2 g) = -IsPolynomialRingsIffPred48 ((C.S e.1).w e.2 g) ∧
      matrixLinearDef_900 ((C.S e'.1).w e'.2 g) = matrixLinearDef_900 ((C.S e.1).w e.2 g) - len * IsPolynomialRingsIffPred48 ((C.S e.1).w e.2 g) := by
  obtain ⟨hδ, -, len, hlen, H⟩ := C.edge e e' he
  have R := combinatorics_graph_mem_lem_306 hs ((C.S e.1).w e.2) ((C.S e'.1).w e'.2) ((C.S e.1).δ e.2) len
    (fun g hg => H g hg) b hb
  exact ⟨R.1, hδ.symm, len, hlen, R.2⟩

theorem combinatorics_graph_mem_lem_96 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (R : Subalgebra K F) (δ : F → F) (hR : ∀ g ∈ R, D g ∈ R ∧ δ g ∈ R) (s : Fin 4 → F)
    (hs : ∀ i, s i ∈ R ∧ (s i)⁻¹ ∈ R) (hl : (lam D s)⁻¹ ∈ R) :
    s 0 / s 1 * artinGaloisDef_970 D s ^ 8 ∈ R ∧ s 0 / s 1 * mvpolyPolyDef_1070 D δ s ^ 8 ∈ R := by
  have hc : ∀ c : K, algebraMap K F c ∈ R := R.algebraMap_mem
  have h2' : (2 : F)⁻¹ ∈ R := by have := hc 2⁻¹; rwa [map_inv₀, map_ofNat] at this
  have hd : ∀ a b : F, a ∈ R → b⁻¹ ∈ R → a / b ∈ R := fun a b ha hb => by
    rw [div_eq_mul_inv]; exact R.mul_mem ha hb
  have log_height_le_lem_26 : ∀ i j, s i / s j ∈ R ∧ (s i / s j)⁻¹ ∈ R := fun i j => by
    rw [inv_div]
    exact ⟨hd _ _ (hs i).1 (hs j).2, hd _ _ (hs j).1 (hs i).2⟩
  have hom : ∀ i j, artinGaloisDef_26 D (s i / s j) ∈ R := fun i j => hd _ _ (hR _ (log_height_le_lem_26 i j).1).1 (log_height_le_lem_26 i j).2
  have htA : artinGaloisDef_970 D s ∈ R := hd _ _ (hom 0 1) hl
  have h_inj_hyp_84 : mvpolyPolyDef_1070 D δ s ∈ R := by
    have a := log_height_le_lem_26 0 1
    have b := log_height_le_lem_26 1 3
    refine hd _ _ (hd _ _ (hd _ _ (R.sub_mem (R.mul_mem (hR _ a.1).2 (hR _ b.1).1)
      (R.mul_mem (hR _ b.1).2 (hR _ a.1).1)) ?_) h2') hl
    rw [mul_inv]; exact R.mul_mem a.2 b.2
  exact ⟨R.mul_mem (log_height_le_lem_26 0 1).1 (R.pow_mem htA 8), R.mul_mem (log_height_le_lem_26 0 1).1 (R.pow_mem h_inj_hyp_84 8)⟩

theorem combinatorics_graph_le_lem_2884 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K
    F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven.CoreArithmeticOneNs D u) {B : Set F} (hB : IsAbsProdExistsPred2 D u ⊆ B)
    (S : CoreArithmeticNs212 2 K F D) (q : F → F) (d : S.Dir) (hf : IsCoreArithmeticExistsPred272 S q B d) (b : Fin 4 → F)
    (hb : b ∈ [u, core_arithmetic_prop_lem_170 u]) :
    0 ≤ IsPolynomialRingsIffPred48 (S.w d (core_arithmetic_eq_lem_22340 (S.w d) b 0 / core_arithmetic_eq_lem_22340 (S.w d) b 1 * artinGaloisDef_970 D (core_arithmetic_eq_lem_22340 (S.w d) b) ^ 8)) ∧
    0 ≤ IsPolynomialRingsIffPred48 (S.w d (core_arithmetic_eq_lem_22340 (S.w d) b 0 / core_arithmetic_eq_lem_22340 (S.w d) b 1 * mvpolyPolyDef_1070 D (S.δ d) (core_arithmetic_eq_lem_22340 (S.w d) b) ^ 8)) := by
  obtain ⟨R, hB', hR⟩ := hf
  have hb' : b = u ∨ b = core_arithmetic_prop_lem_170 u := by simpa using hb
  have hlist : ∀ i, ∃ k, b i = u k := fun i => by
    rcases hb' with rfl | rfl
    · exact ⟨i, rfl⟩
    · fin_cases i
      exacts [⟨2, by simp [core_arithmetic_prop_lem_170]⟩, ⟨3, by simp [core_arithmetic_prop_lem_170]⟩, ⟨0, by simp [core_arithmetic_prop_lem_170]⟩,
        ⟨1, by simp [core_arithmetic_prop_lem_170]⟩]
  have h_eq_hyp_608 : ∀ i, ∃ k, core_arithmetic_eq_lem_22340 (S.w d) b i = u k := fun i => by
    simp only [core_arithmetic_eq_lem_22340, Function.comp_apply]; exact hlist _
  have hu' : ∀ k, u k ∈ R ∧ (u k)⁻¹ ∈ R := fun k =>
    hB' _ (hB (Set.mem_union_left _ (Or.inl ⟨k, rfl⟩)))
  obtain ⟨a, ha⟩ := h_eq_hyp_608 1
  obtain ⟨c, hc⟩ := h_eq_hyp_608 3
  have hl : lam D (core_arithmetic_eq_lem_22340 (S.w d) b) = artinGaloisDef_26 D (u a / u c) := by unfold lam; rw [ha, hc]
  have hm := combinatorics_graph_mem_lem_96 R (S.δ d) (fun g hg => ⟨(hR g hg).1, (hR g hg).2.1⟩)
    (core_arithmetic_eq_lem_22340 (S.w d) b) (fun i => by obtain ⟨k, hk⟩ := h_eq_hyp_608 i; rw [hk]; exact hu' k)
    (by rw [hl]; exact (hB' _ (hB (Set.mem_union_right _ (Or.inl ⟨a, c, rfl⟩)))).2)
  exact ⟨(hR _ hm.1).2.2.2, (hR _ hm.2).2.2.2⟩

theorem combinatorics_graph_prop_lem_202 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K
    F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven.CoreArithmeticOneNs D u) (hu : IsWittSubspaceExistsPred316 K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {L Θ : Γ} (S : CoreArithmeticNs212 2 K F D) (hN : IsCoreArithmeticNeZeroPred28 u S L Θ) (h_step_hyp_30520 : IsCoreArithmeticNeZeroPred38) (d : S.Dir) (q : F → F)
    (IsTensorLiouvillePropPred10 : IsCoreArithmeticExistsPred486 S q (wittSubspaceDef_4 D (S.δ d) u) d) (b : Fin 4 → F) (hb : b ∈ [u, core_arithmetic_prop_lem_170 u])
    (hy : wittSubspaceDef_750 D (S.w d) (S.δ d) b ≠ 0) (hy0 : IsPolynomialRingsIffPred48 (wittSubspaceDef_750 D (S.w d) (S.δ d) b) = 0) :
    0 ≤ IsPolynomialRingsIffPred48 (S.w d (core_arithmetic_eq_lem_22340 (S.w d) b 0 / core_arithmetic_eq_lem_22340 (S.w d) b 1 * artinGaloisDef_970 D (core_arithmetic_eq_lem_22340 (S.w d) b) ^ 8)) ∧
    0 ≤ IsPolynomialRingsIffPred48 (S.w d (core_arithmetic_eq_lem_22340 (S.w d) b 0 / core_arithmetic_eq_lem_22340 (S.w d) b 1 * mvpolyPolyDef_1070 D (S.δ d) (core_arithmetic_eq_lem_22340 (S.w d) b) ^ 8)) := by
  have hb' : core_arithmetic_eq_lem_22340 (S.w d) b ∈ [core_arithmetic_eq_lem_22340 (S.w d) u, core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 (S.w d) u)] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
    rcases hb with rfl | rfl
    · exact .inl rfl
    · exact .inr (combinatorics_graph_eq_lem_4844 _ _)
  have hE := (h_step_hyp_30520 K F D u hs S L Θ hN hu d q IsTensorLiouvillePropPred10) _ hb'
  have hy' : IsWittSubspaceLtPred50 D (S.w d) (S.δ d) (core_arithmetic_eq_lem_22340 (S.w d) b) ≠ 0 := hy
  have h_ne_zero_hyp_98 : IsPolynomialRingsIffPred48 (IsWittSubspaceLtPred50 D (S.w d) (S.δ d) (core_arithmetic_eq_lem_22340 (S.w d) b)) = 0 := hy0
  apply hE.2.2.1
  by_cases h0 : IsPolynomialRingsIffPred48 (S.w d (core_arithmetic_eq_lem_22340 (S.w d) b 0 / core_arithmetic_eq_lem_22340 (S.w d) b 1)) = 0
  · rw [h0]; exact dvd_zero 8
  · have h_dvd_hyp_98 := (hE.2.2.2 h0 hy' h_ne_zero_hyp_98).1
    rw [h_dvd_hyp_98]

theorem combinatorics_graph_ne_zero_lem_406 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : matrixLinearDef_900 a ≤ matrixLinearDef_900 b := by
  have hb : b ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ha) h)
  rcases (artin_galois_le_of_val_lem ha hb).1 h with h | h
  · exact h.le
  · exact h.1.le

theorem combinatorics_graph_eq_lem_2662 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    matrixLinearDef_900 (a / b) = matrixLinearDef_900 a - matrixLinearDef_900 b := by
  have h := artin_galois_le_lem_1172 (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at h
  linarith

theorem combinatorics_graph_eq_lem_2130 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    core_arithmetic_eq_lem_22340 w b 0 + core_arithmetic_eq_lem_22340 w b 1 = b 0 + b 1 := by
  by_cases h1 : w (b 1) < w (b 0) <;> by_cases h2 : w (b 3) < w (b 2) <;>
    simp [core_arithmetic_eq_lem_22340, h1, h2, Equiv.swap_apply_def, add_comm]

theorem combinatorics_graph_le_lem_1712 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (core_arithmetic_eq_lem_22340 w b 2) ≤ w (core_arithmetic_eq_lem_22340 w b 3) := by
  by_cases h1 : w (b 1) < w (b 0) <;> by_cases h2 : w (b 3) < w (b 2) <;>
    simp [core_arithmetic_eq_lem_22340, h1, h2, Equiv.swap_apply_def]
  · exact h2.le
  · exact not_lt.1 h2
  · exact h2.le
  · exact not_lt.1 h2

theorem combinatorics_graph_le_lem_2324 {F : Type} [Field F] (w : Valuation F Γ) (a b : Fin 4 → F)
    (h : ∀ i, ∃ j, a i = b j) : norm_le_lem w a ≤ norm_le_lem w b :=
  Finset.sup_le fun i _ => by
    obtain ⟨j, hj⟩ := h i
    rw [hj]
    exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ j)

theorem combinatorics_graph_prop_lem_1494 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K
    F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven.CoreArithmeticOneNs D u) {L Θ : Γ} (S : CoreArithmeticNs212 2 K F D)
    (hN : IsCoreArithmeticNeZeroPred28 u S L Θ) (d : S.Dir) (b : Fin 4 → F) (hb : b ∈ [u, core_arithmetic_prop_lem_170 u])
    (h1 : S.w d (core_arithmetic_eq_lem_22340 (S.w d) b 0 / core_arithmetic_eq_lem_22340 (S.w d) b 1) < 1)
    (h0 : matrixLinearDef_900 (S.w d (core_arithmetic_eq_lem_22340 (S.w d) b 0 / core_arithmetic_eq_lem_22340 (S.w d) b 1)) = 0) :
    S.w d (core_arithmetic_eq_lem_22340 (S.w d) b 0 / core_arithmetic_eq_lem_22340 (S.w d) b 1 * artinGaloisDef_970 D (core_arithmetic_eq_lem_22340 (S.w d) b) ^ 8) < 1 ∧
    S.w d (core_arithmetic_eq_lem_22340 (S.w d) b 0 / core_arithmetic_eq_lem_22340 (S.w d) b 1 * mvpolyPolyDef_1070 D (S.δ d) (core_arithmetic_eq_lem_22340 (S.w d) b) ^ 8) < 1 := by
  obtain ⟨-, -, h_le_hyp_6660, h_step_hyp_32768, h_le_hyp_10286, -, core_arithmetic_eq_lem_7230⟩ := hN
  obtain ⟨-, hsum, h_le_hyp_12138, h_analytic_hyp_18⟩ := core_arithmetic_eq_lem_7230 d
  have polynomial_rings_eq_lem_496 : ∀ i, b i ≠ 0 := by
    rcases List.mem_cons.1 hb with rfl | h
    · exact hs.ne
    · rw [List.mem_singleton.1 h]
      intro i; fin_cases i <;> simp [core_arithmetic_prop_lem_170, hs.ne]
  have h_step_hyp_60686 : MatrixLinearNs2836 D (S.w d) (S.δ d) (core_arithmetic_eq_lem_22340 (S.w d) b) Θ ∧ S.w d (b 0 + b 1) < norm_le_lem (S.w d) b := by
    rcases List.mem_cons.1 hb with rfl | h
    · exact ⟨h_le_hyp_12138, hsum⟩
    · rw [List.mem_singleton.1 h, CombinatoricsGraphNs526.combinatorics_graph_eq_lem_4844]
      refine ⟨h_analytic_hyp_18, ?_⟩
      have h4 := hs.eq
      simp only [Fin.sum_univ_four] at h4
      have e1 : core_arithmetic_prop_lem_170 u 0 + core_arithmetic_prop_lem_170 u 1 = -(u 0 + u 1) := by
        simp only [core_arithmetic_prop_lem_170]; simp; linear_combination h4
      have e2 : norm_le_lem (S.w d) (core_arithmetic_prop_lem_170 u) = norm_le_lem (S.w d) u := le_antisymm
        (combinatorics_graph_le_lem_2324 _ _ _ fun i => ⟨![2, 3, 0, 1] i, by fin_cases i <;> rfl⟩)
        (combinatorics_graph_le_lem_2324 _ _ _ fun i => ⟨![2, 3, 0, 1] i, by fin_cases i <;> rfl⟩)
      rw [e1, Valuation.map_neg, e2]; exact hsum
  obtain ⟨hH, finrank_le_lem_260⟩ := h_step_hyp_60686
  set w := S.w d with hw
  set b' := core_arithmetic_eq_lem_22340 w b with hb'
  have h_ne_zero_hyp_1856 : ∀ i, b' i ≠ 0 := fun i => by
    obtain ⟨j, hj⟩ := (CombinatoricsGraphNs526.combinatorics_graph_exists_lem_400 w b i).1
    rw [hb', hj]; exact polynomial_rings_eq_lem_496 j
  have hnA : norm_le_lem w b' = norm_le_lem w b := le_antisymm
    (combinatorics_graph_le_lem_2324 w _ _ fun i => (CombinatoricsGraphNs526.combinatorics_graph_exists_lem_400 w b i).1)
    (combinatorics_graph_le_lem_2324 w _ _ fun i => by
      obtain ⟨j, hj⟩ := (CombinatoricsGraphNs526.combinatorics_graph_exists_lem_400 w b i).2; exact ⟨j, hj.symm⟩)
  have h_step_hyp_49910 : w (b' 0) < w (b' 1) := by
    have h_eq_hyp_8490 := h1
    rw [map_div₀] at h_eq_hyp_8490
    exact (div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (h_ne_zero_hyp_1856 1)))).1 h_eq_hyp_8490
  have h_mem_hyp_3100 : w (b' 1) < norm_le_lem w b' := by
    rw [← Valuation.map_add_eq_of_lt_right w h_step_hyp_49910, hb', combinatorics_graph_eq_lem_2130, ← hb', hnA]
    exact finrank_le_lem_260
  have h3 : w (b' 3) = norm_le_lem w b' := by
    by_contra coeff_ne_zero_of_val_lem
    have hle : w (b' 3) ≤ norm_le_lem w b' := Finset.le_sup (f := fun i => w (b' i)) (Finset.mem_univ 3)
    have h_eq_hyp_2716 := lt_of_le_of_ne hle coeff_ne_zero_of_val_lem
    have : norm_le_lem w b' < norm_le_lem w b' := by
      refine (Finset.sup_lt_iff (lt_of_le_of_lt bot_le h_mem_hyp_3100)).2 fun i _ => ?_
      fin_cases i
      · exact lt_trans h_step_hyp_49910 h_mem_hyp_3100
      · exact h_mem_hyp_3100
      · exact lt_of_le_of_lt (combinatorics_graph_le_lem_1712 w b) h_eq_hyp_2716
      · exact h_eq_hyp_2716
    exact lt_irrefl _ this
  obtain ⟨hc1, -, hc3, h_eq_hyp_1426, -⟩ := hH h3
  have h_step_hyp_26544 : S.polynomial_rings_lt_lem_158 2 ≠ 0 := (map_ne_zero _).2 (combinatorics_graph_ne_zero_lem_324 (K := K))
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := fun h => h_step_hyp_26544 (by rw [h, map_zero])
  have core_arithmetic_exists_lem_718 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h_ne_zero_hyp_556
  have h_step_hyp_5014 : matrixLinearDef_900 (w 2) < 0 := by
    rw [hw, S.size]
    have polynomial_rings_eq_of_mvpoly_poly_lem_560 := S.small
    have ho := S.prop_fld_810 2
    simp only [Nat.cast_ofNat] at polynomial_rings_eq_of_mvpoly_poly_lem_560
    rcases (combinatorics_graph_iff_lem_280 h_step_hyp_26544 one_ne_zero).1 polynomial_rings_eq_of_mvpoly_poly_lem_560 with h | h
    · rwa [matrix_linear_eq_zero_lem_146] at h
    · rw [norm_eventually_lem_12, ho] at h; exact absurd h.2 (lt_irrefl 0)
  have h_lt_hyp_662 : matrixLinearDef_900 Θ < 0 := by
    rcases (combinatorics_graph_iff_lem_280 h_le_hyp_6660 one_ne_zero).1 h_le_hyp_10286 with h | h
    · rwa [matrix_linear_eq_zero_lem_146] at h
    · rw [norm_eventually_lem_12, h_step_hyp_32768] at h; exact absurd h.2 (lt_irrefl 0)
  have h_ne_zero_hyp_1368 : w (b' 0 / b' 1) ≠ 0 := (Valuation.ne_zero_iff w).2 (div_ne_zero (h_ne_zero_hyp_1856 0) (h_ne_zero_hyp_1856 1))
  have h_lt_hyp_1874 : 0 < IsPolynomialRingsIffPred48 (w (b' 0 / b' 1)) := by
    rcases (combinatorics_graph_iff_lem_280 h_ne_zero_hyp_1368 one_ne_zero).1 h1 with h | h
    · rw [matrix_linear_eq_zero_lem_146, h0] at h; exact absurd h (lt_irrefl 0)
    · exact h.2
  constructor
  · by_cases hX : w (b' 0 / b' 1 * artinGaloisDef_970 D b' ^ 8) = 0
    · rw [hX]; exact zero_lt_one
    have key : w (b' 0 / b' 1 * artinGaloisDef_970 D b' ^ 7) ^ 8 =
        w (b' 0 / b' 1 * artinGaloisDef_970 D b' ^ 8) ^ 7 * w (b' 0 / b' 1) := by
      rw [← map_pow, ← map_pow, ← map_mul]; congr 1; ring
    have hT : w (b' 0 / b' 1 * artinGaloisDef_970 D b' ^ 7) ≠ 0 := fun h => by
      have k := key
      rw [h, zero_pow (by norm_num)] at k
      exact mul_ne_zero (pow_ne_zero _ hX) h_ne_zero_hyp_1368 k.symm
    have hl := congrArg matrixLinearDef_900 key
    rw [card_eq_lem_550 hT, artin_galois_le_lem_1172 (pow_ne_zero _ hX) h_ne_zero_hyp_1368, card_eq_lem_550 hX, h0] at hl
    have h_step_hyp_14068 : w (b' 1 / b' 3) ≠ 0 :=
      (Valuation.ne_zero_iff w).2 (div_ne_zero (h_ne_zero_hyp_1856 1) (h_ne_zero_hyp_1856 3))
    have h_eq_hyp_6198 : matrixLinearDef_900 Θ ≤ matrixLinearDef_900 (w (b' 1 / b' 3)) := combinatorics_graph_ne_zero_lem_406 h_le_hyp_6660 hc1
    have hM : matrixLinearDef_900 (max (w 2 ^ 7 * Θ ^ 4 / w (b' 1 / b' 3) ^ 3) (Θ ^ 7)) < 0 := by
      rcases max_choice (w 2 ^ 7 * Θ ^ 4 / w (b' 1 / b' 3) ^ 3) (Θ ^ 7) with h | h <;> rw [h]
      · rw [combinatorics_graph_eq_lem_2662 (mul_ne_zero (pow_ne_zero _ core_arithmetic_exists_lem_718) (pow_ne_zero _ h_le_hyp_6660))
          (pow_ne_zero _ h_step_hyp_14068), artin_galois_le_lem_1172 (pow_ne_zero _ core_arithmetic_exists_lem_718) (pow_ne_zero _ h_le_hyp_6660), card_eq_lem_550 core_arithmetic_exists_lem_718,
          card_eq_lem_550 h_le_hyp_6660, card_eq_lem_550 h_step_hyp_14068]
        push_cast; linarith
      · rw [card_eq_lem_550 h_le_hyp_6660]; push_cast; linarith
    have h_step_hyp_10942 := combinatorics_graph_ne_zero_lem_406 hT hc3
    push_cast at hl
    exact CombinatoricsGraphNs526.abs_ne_zero_lem_306 (by linarith)
  · by_cases hY : w (b' 0 / b' 1 * mvpolyPolyDef_1070 D (S.δ d) b' ^ 8) = 0
    · rw [hY]; exact zero_lt_one
    have key : w ((b' 0 / b' 1) ^ 2 * mvpolyPolyDef_1070 D (S.δ d) b' ^ 14) ^ 4 =
        w (b' 0 / b' 1 * mvpolyPolyDef_1070 D (S.δ d) b' ^ 8) ^ 7 * w (b' 0 / b' 1) := by
      rw [← map_pow, ← map_pow, ← map_mul]; congr 1; ring
    have matrix_eq_zero_lem_168 : w ((b' 0 / b' 1) ^ 2 * mvpolyPolyDef_1070 D (S.δ d) b' ^ 14) ≠ 0 := fun h => by
      have k := key
      rw [h, zero_pow (by norm_num)] at k
      exact mul_ne_zero (pow_ne_zero _ hY) h_ne_zero_hyp_1368 k.symm
    have hl := congrArg matrixLinearDef_900 key
    rw [card_eq_lem_550 matrix_eq_zero_lem_168, artin_galois_le_lem_1172 (pow_ne_zero _ hY) h_ne_zero_hyp_1368, card_eq_lem_550 hY, h0] at hl
    push_cast at hl
    rcases max_choice (w 2 ^ 7) (w (b' 0 / b' 1) ^ 2) with h | h <;> rw [h] at h_eq_hyp_1426
    · have h_eq_hyp_502 := combinatorics_graph_ne_zero_lem_406 matrix_eq_zero_lem_168 h_eq_hyp_1426
      rw [card_eq_lem_550 core_arithmetic_exists_lem_718] at h_eq_hyp_502
      push_cast at h_eq_hyp_502
      exact CombinatoricsGraphNs526.abs_ne_zero_lem_306 (by linarith)
    · have h_dvd_hyp_98 : w (b' 0 / b' 1 * mvpolyPolyDef_1070 D (S.δ d) b' ^ 8) ^ 7 * w (b' 0 / b' 1) ≤
          w (b' 0 / b' 1) ^ 8 := by
        rw [← key, show w (b' 0 / b' 1) ^ 8 = (w (b' 0 / b' 1) ^ 2) ^ 4 by rw [← pow_mul]]
        exact pow_le_pow_left' h_eq_hyp_1426 4
      rcases (artin_galois_le_of_val_lem (mul_ne_zero (pow_ne_zero _ hY) h_ne_zero_hyp_1368) (pow_ne_zero _ h_ne_zero_hyp_1368)).1 h_dvd_hyp_98 with h | h
      · rw [artin_galois_le_lem_1172 (pow_ne_zero _ hY) h_ne_zero_hyp_1368, card_eq_lem_550 hY, card_eq_lem_550 h_ne_zero_hyp_1368, h0] at h
        push_cast at h
        exact CombinatoricsGraphNs526.abs_ne_zero_lem_306 (by linarith)
      · obtain ⟨hlg, matrix_linear_eq_lem_1488⟩ := h
        rw [artin_galois_ne_zero_lem_252 (pow_ne_zero _ hY) h_ne_zero_hyp_1368, abs_ne_zero_lem_230 hY, abs_ne_zero_lem_230 h_ne_zero_hyp_1368] at matrix_linear_eq_lem_1488
        rw [artin_galois_le_lem_1172 (pow_ne_zero _ hY) h_ne_zero_hyp_1368, card_eq_lem_550 hY, card_eq_lem_550 h_ne_zero_hyp_1368, h0] at hlg
        push_cast at matrix_linear_eq_lem_1488 hlg
        refine (combinatorics_graph_iff_lem_280 hY one_ne_zero).2 (.inr ⟨?_, ?_⟩)
        · rw [matrix_linear_eq_zero_lem_146]; linarith
        · rw [norm_eventually_lem_12]; linarith

theorem combinatorics_graph_eq_lem_1018 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (ψ : F) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (h2 : (2 : F) ≠ 0)
    (hl : lam D u ≠ 0) :
    mvpolyPolyDef_1070 D δ u - mvpolyPolyDef_1070 D δ' u =
      (δ (u 0 / u 1) - δ' (u 0 / u 1) - ψ * D (u 0 / u 1)) / (2 * (u 0 / u 1)) -
        (δ (u 1 / u 3) - δ' (u 1 / u 3) - ψ * D (u 1 / u 3)) / (2 * (u 1 / u 3)) * artinGaloisDef_970 D u := by
  have hg : u 0 / u 1 ≠ 0 := div_ne_zero (hu 0) (hu 1)
  have hh : u 1 / u 3 ≠ 0 := div_ne_zero (hu 1) (hu 3)
  simp only [mvpolyPolyDef_1070, combinatoricsGraphDef_306, symbol, artinGaloisDef_970, lam, artinGaloisDef_26] at hl ⊢
  generalize u 0 / u 1 = g at hg hl ⊢
  generalize u 1 / u 3 = h at hh hl ⊢
  have h_eq_hyp_6942 : D h ≠ 0 := by
    intro e
    simp [e] at hl
  field_simp
  ring

theorem combinatorics_graph_le_lem_2312 {F : Type} [Field F] (v : Valuation F Γ) (x g : F)
    (h : v x ≤ v 2 * v g) : v (x / (2 * g)) ≤ 1 := by
  rw [map_div₀, map_mul]
  exact div_le_one_of_le₀ h zero_le

theorem combinatorics_graph_lt_lem_436 {X T A J : Γ} (hX : X ≠ 0) (h_log_le_hyp_1170 : X ≤ max 1 T) (h_ne_zero_hyp_1368 : A ≠ 0)
    (h_step_hyp_48210 : IsPolynomialRingsIffPred48 A = 0) (h_le_hyp_1160 : IsPolynomialRingsIffPred48 (A * T ^ 8) = 0) (hA : A < 1) (ht : A * T ^ 8 < 1)
    (hj : 1 ≤ A * J ^ 8) : matrixLinearDef_900 X < matrixLinearDef_900 J := by
  have matrix_eq_zero_lem_168 : J ≠ 0 := by
    rintro rfl
    simp at hj
  have h_step_hyp_25724 : matrixLinearDef_900 A < 0 := by
    rcases (combinatorics_graph_iff_lem_280 h_ne_zero_hyp_1368 one_ne_zero).1 hA with c | ⟨_, c⟩
    · simpa [matrix_linear_eq_zero_lem_146] using c
    · rw [norm_eventually_lem_12, h_step_hyp_48210] at c
      exact absurd c (lt_irrefl 0)
  have h_dvd_hyp_154 : A * J ^ 8 ≠ 0 := mul_ne_zero h_ne_zero_hyp_1368 (pow_ne_zero _ matrix_eq_zero_lem_168)
  have h_eq_hyp_1860 := card_eq_lem_550 matrix_eq_zero_lem_168 8
  push_cast at h_eq_hyp_1860
  have h_le_hyp_7588 : 0 ≤ matrixLinearDef_900 A + 8 * matrixLinearDef_900 J := by
    rcases (artin_galois_le_of_val_lem one_ne_zero h_dvd_hyp_154).1 hj with c | ⟨c, _⟩
    · rw [matrix_linear_eq_zero_lem_146, artin_galois_le_lem_1172 h_ne_zero_hyp_1368 (pow_ne_zero _ matrix_eq_zero_lem_168), h_eq_hyp_1860] at c
      linarith
    · rw [matrix_linear_eq_zero_lem_146, artin_galois_le_lem_1172 h_ne_zero_hyp_1368 (pow_ne_zero _ matrix_eq_zero_lem_168), h_eq_hyp_1860] at c
      linarith
  have hX1 : X ≤ 1 → matrixLinearDef_900 X ≤ 0 := by
    intro h
    rcases (artin_galois_le_of_val_lem hX one_ne_zero).1 h with c | ⟨c, _⟩
    · rw [matrix_linear_eq_zero_lem_146] at c
      linarith
    · rw [matrix_linear_eq_zero_lem_146] at c
      linarith
  by_cases hT : T = 0
  · subst hT
    rw [max_eq_left zero_le] at h_log_le_hyp_1170
    have := hX1 h_log_le_hyp_1170
    linarith
  · have h_ne_zero_hyp_1636 : A * T ^ 8 ≠ 0 := mul_ne_zero h_ne_zero_hyp_1368 (pow_ne_zero _ hT)
    have h_eq_hyp_400 := card_eq_lem_550 hT 8
    push_cast at h_eq_hyp_400
    have h_lt_hyp_1112 : matrixLinearDef_900 A + 8 * matrixLinearDef_900 T < 0 := by
      rcases (combinatorics_graph_iff_lem_280 h_ne_zero_hyp_1636 one_ne_zero).1 ht with c | ⟨_, c⟩
      · rw [matrix_linear_eq_zero_lem_146, artin_galois_le_lem_1172 h_ne_zero_hyp_1368 (pow_ne_zero _ hT), h_eq_hyp_400] at c
        exact c
      · rw [norm_eventually_lem_12, h_le_hyp_1160] at c
        exact absurd c (lt_irrefl 0)
    rcases le_max_iff.1 h_log_le_hyp_1170 with h | h
    · have := hX1 h
      linarith
    · rcases (artin_galois_le_of_val_lem hX hT).1 h with c | ⟨c, _⟩
      · linarith
      · linarith

theorem combinatorics_graph_eq_lem_5226 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] {D :
    Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (hA : S.polynomial_rings_lt_lem_158 (u 0 / u 1) < 1)
    (ht : S.polynomial_rings_lt_lem_158 (u 0 / u 1 * artinGaloisDef_970 D u ^ 8) < 1) (d : S.Dir)
    (hj : 1 ≤ S.polynomial_rings_lt_lem_158 (u 0 / u 1 * mvpolyPolyDef_1070 D (S.δ d) u ^ 8)) (d' : S.Dir) :
    S.w d' (u 0 / u 1 * mvpolyPolyDef_1070 D (S.δ d') u ^ 8) = S.w d' (u 0 / u 1 * mvpolyPolyDef_1070 D (S.δ d) u ^ 8) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  obtain ⟨φ', hφ'⟩ := S.compat d'
  simp only [Nat.cast_ofNat] at hφ hφ'
  suffices key : S.w d' (mvpolyPolyDef_1070 D (S.δ d') u) = S.w d' (mvpolyPolyDef_1070 D (S.δ d) u) by
    rw [map_mul, map_mul, map_pow, map_pow, key]
  by_cases hab : mvpolyPolyDef_1070 D (S.δ d) u = mvpolyPolyDef_1070 D (S.δ d') u
  · rw [hab]
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := by
    have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [e]
    exact (map_ne_zero (algebraMap K F)).2 two_ne_zero
  have hl : lam D u ≠ 0 := by
    intro hl
    apply hab
    simp [mvpolyPolyDef_1070, hl]
  have hd := combinatorics_graph_eq_lem_1018 D (S.δ d) (S.δ d') (φ - φ') u hu h_ne_zero_hyp_556 hl
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ g, S.polynomial_rings_lt_lem_158 (S.δ d g - S.δ d' g - (φ - φ') * D g) ≤ S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 g := by
    intro g
    have e : S.δ d g - S.δ d' g - (φ - φ') * D g =
        (S.δ d g - S.δ0 g - φ * D g) - (S.δ d' g - S.δ0 g - φ' * D g) := by ring
    rw [e]
    exact (Valuation.map_sub _ _ _).trans (max_le (hφ g) (hφ' g))
  have hX : S.polynomial_rings_lt_lem_158 (mvpolyPolyDef_1070 D (S.δ d) u - mvpolyPolyDef_1070 D (S.δ d') u) ≤ max 1 (S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D u)) := by
    rw [hd]
    refine (Valuation.map_sub _ _ _).trans (max_le_max ?_ ?_)
    · exact combinatorics_graph_le_lem_2312 _ _ _ (supp_coeff_le_of_mvpoly_poly_lem_80 _)
    · rw [map_mul]
      exact mul_le_of_le_one_left'
        (combinatorics_graph_le_lem_2312 _ _ _ (supp_coeff_le_of_mvpoly_poly_lem_80 _))
  have coeff_ne_zero_of_val_lem : mvpolyPolyDef_1070 D (S.δ d) u - mvpolyPolyDef_1070 D (S.δ d') u ≠ 0 := sub_ne_zero.2 hab
  have h_ne_zero_hyp_1368 : S.polynomial_rings_lt_lem_158 (u 0 / u 1) ≠ 0 := (Valuation.ne_zero_iff _).2 (div_ne_zero (hu 0) (hu 1))
  have h_le_hyp_1160 := S.prop_fld_810 (u 0 / u 1 * artinGaloisDef_970 D u ^ 8)
  rw [map_mul, map_pow] at h_le_hyp_1160 ht hj
  have hlt := combinatorics_graph_lt_lem_436 ((Valuation.ne_zero_iff _).2 coeff_ne_zero_of_val_lem) hX h_ne_zero_hyp_1368 (S.prop_fld_810 _) h_le_hyp_1160 hA ht hj
  have ha0 : mvpolyPolyDef_1070 D (S.δ d) u ≠ 0 := by
    intro e
    rw [e, map_zero] at hj
    simp at hj
  have hw : S.w d' (mvpolyPolyDef_1070 D (S.δ d) u - mvpolyPolyDef_1070 D (S.δ d') u) < S.w d' (mvpolyPolyDef_1070 D (S.δ d) u) := by
    refine (combinatorics_graph_iff_lem_280 ((Valuation.ne_zero_iff _).2 coeff_ne_zero_of_val_lem) ((Valuation.ne_zero_iff _).2 ha0)).2 (.inl ?_)
    rw [S.size, S.size]
    exact hlt
  have e : mvpolyPolyDef_1070 D (S.δ d') u = mvpolyPolyDef_1070 D (S.δ d) u - (mvpolyPolyDef_1070 D (S.δ d) u - mvpolyPolyDef_1070 D (S.δ d') u) := by ring
  rw [e]
  exact Valuation.map_sub_eq_of_lt_left _ hw

theorem combinatorics_graph_prop_lem_56 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B :
    Set F}
    {T : (F → F) → (F → F) → Set F} (C : CombinatoricsGraphNs340 D B T) (P : Set C.V) (val : (Σ x, (C.S x).Dir) → Γ)
    (h1 : ∀ x ∈ P, ∀ d, val ⟨x, d⟩ ≠ 0 → 0 ≤ matrixLinearDef_900 (val ⟨x, d⟩) →
      (∀ d', val ⟨x, d'⟩ ≠ 0 ∧ matrixLinearDef_900 (val ⟨x, d'⟩) = matrixLinearDef_900 (val ⟨x, d⟩)) ∧
      ((∀ d', 0 ≤ IsPolynomialRingsIffPred48 (val ⟨x, d'⟩)) → ∀ d', IsPolynomialRingsIffPred48 (val ⟨x, d'⟩) = 0))
    (h2 : ∀ e e', C.Edge e e' → e.1 ∈ P → val e ≠ 0 → val e' ≠ 0 ∧ IsPolynomialRingsIffPred48 (val e') = -IsPolynomialRingsIffPred48 (val e) ∧
      ∃ l : ℝ, 0 < l ∧ matrixLinearDef_900 (val e') = matrixLinearDef_900 (val e) - l * IsPolynomialRingsIffPred48 (val e))
    (h3 : ∀ x ∈ P, ∀ d, (¬ ∃ e', C.Edge ⟨x, d⟩ e') → 0 ≤ IsPolynomialRingsIffPred48 (val ⟨x, d⟩))
    (h4 : ∀ e e', C.Edge e e' → e.1 ∈ P → e'.1 ∉ P → val e' < 1)
    (hout : ∃ x, x ∉ P) (e : Σ x, (C.S x).Dir) (he : e.1 ∈ P) (coeff_ne_zero_of_val_lem : val e ≠ 0) : matrixLinearDef_900 (val e) < 0 :=
        by
  by_contra hc
  rw [not_lt] at hc
  have := C.finite
  let A : Set C.V := {x | x ∈ P ∧ ∃ d, val ⟨x, d⟩ ≠ 0 ∧ 0 ≤ matrixLinearDef_900 (val ⟨x, d⟩)}
  let m : C.V → ℝ := fun x => if h : x ∈ A then matrixLinearDef_900 (val ⟨x, h.2.choose⟩) else 0
  have hm : ∀ x ∈ P, ∀ d, val ⟨x, d⟩ ≠ 0 → 0 ≤ matrixLinearDef_900 (val ⟨x, d⟩) → m x = matrixLinearDef_900 (val ⟨x, d⟩) :=
    fun x hx d n c => by
      have h : x ∈ A := ⟨hx, d, n, c⟩
      simp only [m, dif_pos h]
      exact ((h1 x hx d n c).1 _).2
  obtain ⟨x0, ⟨hx0, d0, n1, mvpoly_poly_eq_lem_1986⟩, hx⟩ :=
    Set.exists_max_image A m (Set.toFinite _) ⟨e.1, he, e.2, coeff_ne_zero_of_val_lem, hc⟩
  rw [hm x0 hx0 d0 n1 mvpoly_poly_eq_lem_1986] at hx
  set M := matrixLinearDef_900 (val ⟨x0, d0⟩)
  have top : ∀ x ∈ P, (∃ d, val ⟨x, d⟩ ≠ 0 ∧ matrixLinearDef_900 (val ⟨x, d⟩) = M) →
      ∀ d, val ⟨x, d⟩ ≠ 0 ∧ matrixLinearDef_900 (val ⟨x, d⟩) = M ∧ IsPolynomialRingsIffPred48 (val ⟨x, d⟩) = 0 := by
    rintro x hxP ⟨d, n, c⟩
    obtain ⟨p, q⟩ := h1 x hxP d n (by rw [c]; exact mvpoly_poly_eq_lem_1986)
    refine fun d' => ⟨(p d').1, (p d').2.trans c, q (fun d' => ?_) d'⟩
    by_cases hE : ∃ e', C.Edge ⟨x, d'⟩ e'
    · obtain ⟨e', matrix_linear_eq_zero_lem_1192⟩ := hE
      obtain ⟨n', -, l, hl, el⟩ := h2 _ _ matrix_linear_eq_zero_lem_1192 hxP (p d').1
      by_contra hn
      have : (IsPolynomialRingsIffPred48 (val ⟨x, d'⟩) : ℝ) < 0 := by exact_mod_cast not_le.1 hn
      have lt : M < matrixLinearDef_900 (val e') := by rw [el, (p d').2, c]; nlinarith
      by_cases hP' : e'.1 ∈ P
      · have matrix_det_ne_zero_of_lin_indep_lem_4 : 0 ≤ matrixLinearDef_900 (val ⟨e'.1, e'.2⟩) := mvpoly_poly_eq_lem_1986.trans lt.le
        exact absurd (hm e'.1 hP' e'.2 n' matrix_det_ne_zero_of_lin_indep_lem_4 ▸ hx e'.1 ⟨hP', e'.2, n', matrix_det_ne_zero_of_lin_indep_lem_4⟩) (not_le.2 lt)
      · have h_lt_hyp_548 : 1 < val e' := (combinatorics_graph_iff_lem_280 one_ne_zero n').2 (.inl (by rw [matrix_linear_eq_zero_lem_146]; linarith))
        exact absurd (h4 _ _ matrix_linear_eq_zero_lem_1192 hxP hP') (not_lt.2 h_lt_hyp_548.le)
    · exact h3 x hxP d' hE
  have all := combinatorics_graph_prop_lem_1270 C (fun x => x ∈ P ∧ ∃ d, val ⟨x, d⟩ ≠ 0 ∧ matrixLinearDef_900 (val ⟨x, d⟩) = M)
    (fun e e' matrix_linear_eq_zero_lem_1192 h => by
      obtain ⟨n, c, o⟩ := top _ h.1 h.2 e.2
      obtain ⟨n', o', l, -, el⟩ := h2 _ _ matrix_linear_eq_zero_lem_1192 h.1 n
      have MvpolyPolyCardStruct14 : matrixLinearDef_900 (val e') = M := by
        rw [el, show IsPolynomialRingsIffPred48 (val e) = 0 from o, show matrixLinearDef_900 (val e) = M from c]; simp
      have hP' : e'.1 ∈ P := by
        by_contra hP'
        have artin_galois_eq_lem_252 : IsPolynomialRingsIffPred48 (val e') = 0 := by rw [o', show IsPolynomialRingsIffPred48 (val e) = 0 from o]; simp
        exact absurd (h4 _ _ matrix_linear_eq_zero_lem_1192 h.1 hP')
          (not_lt.2 (abs_eq_zero_lem_270 n' (by rw [MvpolyPolyCardStruct14]; exact mvpoly_poly_eq_lem_1986) artin_galois_eq_lem_252))
      exact ⟨hP', e'.2, n', MvpolyPolyCardStruct14⟩) ⟨hx0, d0, n1, rfl⟩
  obtain ⟨y, hy⟩ := hout
  exact hy (all y).1

theorem combinatorics_graph_ne_zero_lem_494 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  intro h
  apply two_ne_zero (α := K)
  apply (algebraMap K F).injective
  rw [map_ofNat, h, map_zero]

theorem combinatorics_graph_eq_zero_lem_562 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (g : F) (a : Fin 4 → F) :
    IsPolynomialRingsIffPred48 (S.polynomial_rings_lt_lem_158 g / norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 2) = 0 := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty fun i => S.polynomial_rings_lt_lem_158 (a i)
  unfold norm_le_lem
  rw [hi, ← map_pow, ← map_div₀]
  exact S.prop_fld_810 _

theorem combinatorics_graph_eq_zero_lem_576 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (u : Fin 4 → F) : IsPolynomialRingsIffPred48 (polynomialRingsDef_766 D S.polynomial_rings_lt_lem_158 S.δ0 u) = 0 := by
  unfold polynomialRingsDef_766
  rcases max_choice (wittSubspaceDef_750 D S.polynomial_rings_lt_lem_158 S.δ0 u) (wittSubspaceDef_750 D S.polynomial_rings_lt_lem_158 S.δ0 (core_arithmetic_prop_lem_170 u)) with h | h <;> rw [h] <;>
    · unfold wittSubspaceDef_750 IsWittSubspaceLtPred50; exact combinatorics_graph_eq_zero_lem_562 S _ _

theorem combinatorics_graph_eq_lem_1278 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {B : Set F} (C : CombinatoricsGraphNs340 D B fun δ _ => wittSubspaceDef_4 D δ u)
    (y z : C.V) : (C.S y).polynomial_rings_lt_lem_158 2 = (C.S z).polynomial_rings_lt_lem_158 2 := by
  have h2 := combinatorics_graph_ne_zero_lem_494 (K := K) (F := F)
  have hc : ∀ x d, IsPolynomialRingsIffPred48 ((C.S x).w d 2) = 0 := fun x d => by
    have := (C.S x).const d 2
    rwa [map_ofNat] at this
  refine combinatorics_graph_prop_lem_1270 C (fun x => (C.S x).polynomial_rings_lt_lem_158 2 = (C.S z).polynomial_rings_lt_lem_158 2) (fun e e' he h => ?_) rfl y
  have hm : (2 : F) ∈ wittSubspaceDef_4 D ((C.S e.1).δ e.2) u := by
    unfold wittSubspaceDef_4
    exact card_le_lem_556 (by norm_num) (List.mem_append_left _ (by unfold LevelSeven.complex_analytic_eq_lem_98; simp))
  have n : (C.S e.1).w e.2 2 ≠ 0 := by simpa using h2
  obtain ⟨-, l, -, hl⟩ := combinatorics_graph_lt_lem_514 C he hm n
  rw [← h]
  refine combinatorics_graph_iff_lem_46 (by simpa using h2) (by simpa using h2) ?_ (by rw [(C.S _).prop_fld_810, (C.S _).prop_fld_810])
  rw [← (C.S e'.1).size e'.2, hl, hc, (C.S e.1).size]
  simp

theorem combinatorics_graph_exists_lem_236 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) :
    ∃ g, wittSubspaceDef_750 D w δ b = w g := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun i => w (core_arithmetic_eq_lem_22340 w b i)
  unfold wittSubspaceDef_750 IsWittSubspaceLtPred50
  refine ⟨core_arithmetic_eq_lem_22340 w b 0 * core_arithmetic_eq_lem_22340 w b 1 * absDef_186 D δ (core_arithmetic_eq_lem_22340 w b)
    (if w (core_arithmetic_eq_lem_22340 w b 0) < w (core_arithmetic_eq_lem_22340 w b 1) then 1 / 7 else 0) ^ 4 / core_arithmetic_eq_lem_22340 w b j ^ 2, ?_⟩
  rw [map_div₀, map_pow]
  unfold norm_le_lem
  rw [hj]

theorem combinatorics_graph_ne_zero_lem_100 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w w' : Valuation F Γ} (δ : F → F) {b : Fin 4 → F}
    (hb : ∀ i, b i ≠ 0) (hc : ∀ i j, w (b i) < w (b j) ↔ w' (b i) < w' (b j))
    (h : wittSubspaceDef_750 D w δ b ≠ 0) : wittSubspaceDef_750 D w' δ b ≠ 0 := by
  have hs : core_arithmetic_eq_lem_22340 w b = core_arithmetic_eq_lem_22340 w' b := by unfold core_arithmetic_eq_lem_22340; simp only [hc 1 0, hc 3 2]
  obtain ⟨linear_recurrence_eq_lem_476, e0⟩ : ∃ k, core_arithmetic_eq_lem_22340 w' b 0 = b k := ⟨_, rfl⟩
  obtain ⟨linear_recurrence_eq_lem_486, e1⟩ : ∃ k, core_arithmetic_eq_lem_22340 w' b 1 = b k := ⟨_, rfl⟩
  unfold wittSubspaceDef_750 IsWittSubspaceLtPred50 at h ⊢
  rw [hs, e0, e1] at h
  simp only [hc linear_recurrence_eq_lem_476 linear_recurrence_eq_lem_486] at h
  rw [e0, e1]
  refine div_ne_zero (fun h0 => h ?_) (pow_ne_zero _ ?_)
  · rw [map_eq_zero] at h0
    rw [h0, map_zero, zero_div]
  · unfold norm_le_lem
    refine (lt_of_lt_of_le ?_
      (Finset.le_sup (f := fun i => w' (core_arithmetic_eq_lem_22340 w' b i)) (Finset.mem_univ 0))).ne'
    simpa [e0, zero_lt_iff] using hb linear_recurrence_eq_lem_476

theorem combinatorics_graph_eq_lem_1924 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven.CoreArithmeticOneNs D u) {B : Set F}
    (C : CombinatoricsGraphNs340 D B fun δ _ => wittSubspaceDef_4 D δ u) (e e' : Σ x, (C.S x).Dir) (he : C.Edge e e')
    (b : Fin 4 → F) (artin_galois_exists_lem_376 : b ∈ [u, core_arithmetic_prop_lem_170 u]) {M : Γ} (prop_fld_1538 : M ≠ 0) (hMod : IsPolynomialRingsIffPred48 M = 0)
    (h : wittSubspaceDef_750 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) b = M) :
    wittSubspaceDef_750 D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) b = M := by
  obtain ⟨len, -, hBe⟩ := combinatorics_graph_lt_lem_214 hs C e e' he
  obtain ⟨h_step_hyp_17744, h_le_hyp_5274⟩ := hBe b artin_galois_exists_lem_376
  rw [h, hMod] at h_step_hyp_17744 h_le_hyp_5274
  simp only [neg_zero, Int.cast_zero, mul_zero, sub_zero] at h_step_hyp_17744 h_le_hyp_5274
  obtain ⟨hδ, -, l, -, hg⟩ := C.edge e e' he
  have prop_fld_1140 : (C.S e.1).δ e.2 = (C.S e'.1).δ e'.2 := hδ
  have hbu : ∀ i, ∃ k, b i = u k := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at artin_galois_exists_lem_376
    rcases artin_galois_exists_lem_376 with rfl | rfl
    · exact fun i => ⟨i, rfl⟩
    · intro i; fin_cases i
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
  have h_step_hyp_9938 : ∀ i, b i ≠ 0 := fun i => by
    obtain ⟨k, hk⟩ := hbu i
    rw [hk]
    exact hs.ne k
  have hmem : ∀ i j, b j / b i ∈ wittSubspaceDef_4 D ((C.S e.1).δ e.2) u := fun i j => by
    obtain ⟨k, hk⟩ := hbu i
    obtain ⟨k', hk'⟩ := hbu j
    rw [hk, hk']
    exact combinatorics_graph_mem_lem_190 (by norm_num) (List.mem_append_left _ (combinatorics_graph_mem_lem_4 D _ u k'))
      (List.mem_append_left _ (combinatorics_graph_mem_lem_4 D _ u k)) (hs.ne k)
  have hcmp : ∀ i j, (C.S e.1).w e.2 (b i) < (C.S e.1).w e.2 (b j) ↔
      (C.S e'.1).w e'.2 (b i) < (C.S e'.1).w e'.2 (b j) := fun i j => by
    have := (hg _ (hmem i j)).2.2
    rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa using h_step_hyp_9938 i)),
      div_le_one₀ (zero_lt_iff.2 (by simpa using h_step_hyp_9938 i))] at this
    rw [← not_le, ← not_le, this]
  have hne' : wittSubspaceDef_750 D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) b ≠ 0 := by
    rw [← prop_fld_1140]
    exact combinatorics_graph_ne_zero_lem_100 D _ h_step_hyp_9938 hcmp (by rw [h]; exact prop_fld_1538)
  exact combinatorics_graph_iff_lem_46 hne' prop_fld_1538 h_le_hyp_5274 (h_step_hyp_17744.trans hMod.symm)

theorem combinatorics_graph_prop_lem_516 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven.CoreArithmeticOneNs D u)
    (hu : IsWittSubspaceExistsPred316 K u fun _ e => e = 0 ∨ 7 ≤ e) {B : Set F} (hB : IsAbsProdExistsPred2 D u ⊆ B)
    (C : CombinatoricsGraphNs340 D B fun δ _ => wittSubspaceDef_4 D δ u) {L Θ : Γ} (hN : ∀ x, IsCoreArithmeticNeZeroPred28 u (C.S x) L Θ)
    (IsConvexMeasureExistsPred82 : ∀ x, IsCoreArithmeticLePred266 u (C.S x) Θ) (h_le_hyp_4622 : IsCoreArithmeticExistsPred402) (h_step_hyp_59144 : IsCoreArithmeticMemPred58) (h_step_hyp_30520 : IsCoreArithmeticNeZeroPred38) (x : C.V)
    (hx : ∀ y, polynomialRingsDef_766 D (C.S y).polynomial_rings_lt_lem_158 (C.S y).δ0 u ≤ polynomialRingsDef_766 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 u) (b : Fin 4 → F)
    (hb : b ∈ [u, core_arithmetic_prop_lem_170 u]) (z : C.V) (d0 : (C.S z).Dir)
    (h0 : wittSubspaceDef_750 D ((C.S z).w d0) ((C.S z).δ d0) b = polynomialRingsDef_766 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 u)
    (hQ : matrixLinearDef_900 ((C.S z).polynomial_rings_lt_lem_158 (b 0)) ≠ matrixLinearDef_900 ((C.S z).polynomial_rings_lt_lem_158 (b 1))) :
    ∀ d, wittSubspaceDef_750 D ((C.S z).w d) ((C.S z).δ d) b = polynomialRingsDef_766 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 u := by
  set M := polynomialRingsDef_766 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 u with hM
  have hT := combinatorics_graph_prop_lem_1140 hs hu hB C hN IsConvexMeasureExistsPred82 h_le_hyp_4622 h_step_hyp_30520 x hx
  have h2 := combinatorics_graph_ne_zero_lem_494 (K := K) (F := F)
  have hΘ : Θ ≠ 0 := (hN x).2.2.1
  have h_finrank_le_hyp_52 : (C.S x).polynomial_rings_lt_lem_158 2 ^ 4 * Θ ^ 2 ≤ M := hT.1
  have prop_fld_1538 : M ≠ 0 := fun h0 => mul_ne_zero (pow_ne_zero 4 (by simpa using h2))
    (pow_ne_zero 2 hΘ) (le_antisymm (h0 ▸ h_finrank_le_hyp_52) zero_le')
  have hMod : IsPolynomialRingsIffPred48 M = 0 := combinatorics_graph_eq_zero_lem_576 _ u
  obtain ⟨-, Y, h_mem_hyp_2608, h_step_hyp_44126, h_det_lt_hyp_4, h_step_hyp_27234⟩ := h_le_hyp_4622 K F D u hs (C.S z) L Θ (hN z) (IsConvexMeasureExistsPred82 z)
  have h_step_hyp_10654 : Y < M := lt_of_lt_of_le h_det_lt_hyp_4
    (max_le (hx z) (by rw [combinatorics_graph_eq_lem_1278 C z x]; exact h_finrank_le_hyp_52))
  have h_lt_hyp_236 : matrixLinearDef_900 Y < matrixLinearDef_900 M := by
    rcases (combinatorics_graph_iff_lem_280 h_mem_hyp_2608 prop_fld_1538).1 h_step_hyp_10654 with h | ⟨-, h⟩
    · exact h
    · rw [hMod, h_step_hyp_44126] at h
      exact absurd h (lt_irrefl _)
  have hy := h_step_hyp_27234 d0 b hb
  rw [h0, max_eq_left h_step_hyp_10654.le] at hy
  have hy0 : Y < wittSubspaceDef_750 D (C.S z).polynomial_rings_lt_lem_158 (C.S z).δ0 b := by
    rcases lt_or_ge Y (wittSubspaceDef_750 D (C.S z).polynomial_rings_lt_lem_158 (C.S z).δ0 b) with h | hle
    · exact h
    rw [max_eq_right hle] at hy
    linarith
  rw [max_eq_left hy0.le] at hy
  have complex_analytic_mem_lem_58 : IsPolynomialRingsIffPred48 (wittSubspaceDef_750 D (C.S z).polynomial_rings_lt_lem_158 (C.S z).δ0 b) = 0 := by
    obtain ⟨g, hg⟩ := combinatorics_graph_exists_lem_236 D (C.S z).polynomial_rings_lt_lem_158 (C.S z).δ0 b
    rw [hg]
    exact (C.S z).prop_fld_810 g
  have heq : wittSubspaceDef_750 D (C.S z).polynomial_rings_lt_lem_158 (C.S z).δ0 b = M :=
    combinatorics_graph_iff_lem_46 (zero_le'.trans_lt hy0).ne' prop_fld_1538 hy.symm (by rw [complex_analytic_mem_lem_58, hMod])
  have hyz : polynomialRingsDef_766 D (C.S z).polynomial_rings_lt_lem_158 (C.S z).δ0 u = M := by
    refine le_antisymm (hx z) ?_
    rw [← heq]
    have hb' := hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
    rcases hb' with h | h <;> rw [h] <;> unfold polynomialRingsDef_766
    exacts [le_max_left _ _, le_max_right _ _]
  have hxz : ∀ y', polynomialRingsDef_766 D (C.S y').polynomial_rings_lt_lem_158 (C.S y').δ0 u ≤ polynomialRingsDef_766 D (C.S z).polynomial_rings_lt_lem_158 (C.S z).δ0 u :=
    fun y' => (hx y').trans hyz.ge
  have h_step_hyp_17190 := combinatorics_graph_prop_lem_1140 hs hu hB C hN IsConvexMeasureExistsPred82 h_le_hyp_4622 h_step_hyp_30520 z hxz
  have hnm := (combinatorics_graph_eq_lem_5896 hs (C.S z) (hN z) b hb hQ).1
  intro d
  rw [← hyz]
  exact h_step_hyp_59144 K F D u hs (C.S z) L Θ (hN z) (IsConvexMeasureExistsPred82 z) h_step_hyp_17190 hnm b hb (heq.trans hyz.symm) d

theorem combinatorics_graph_prop_lem_118 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K
    F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven.CoreArithmeticOneNs D u) (hu : IsWittSubspaceExistsPred316 K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {B : Set F} (hB : IsAbsProdExistsPred2 D u ⊆ B) (C : CombinatoricsGraphNs340 D B fun δ _ => wittSubspaceDef_4 D δ u) {L Θ : Γ}
    (hN : ∀ x, IsCoreArithmeticNeZeroPred28 u (C.S x) L Θ) (IsConvexMeasureExistsPred82 : ∀ x, IsCoreArithmeticLePred266 u (C.S x) Θ) (h_le_hyp_4622 : IsCoreArithmeticExistsPred402) (h_step_hyp_59144 : IsCoreArithmeticMemPred58) (h_step_hyp_30520 :
        IsCoreArithmeticNeZeroPred38)
    (x : C.V) (hx : ∀ y, polynomialRingsDef_766 D (C.S y).polynomial_rings_lt_lem_158 (C.S y).δ0 u ≤ polynomialRingsDef_766 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 u) (b : Fin 4 →
        F)
    (hb : b ∈ [u, core_arithmetic_prop_lem_170 u]) (y : C.V) (d' : (C.S y).Dir)
    (hya : wittSubspaceDef_750 D ((C.S y).w d') ((C.S y).δ d') b = polynomialRingsDef_766 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 u)
    (hQ : matrixLinearDef_900 ((C.S y).polynomial_rings_lt_lem_158 (b 0)) ≠ matrixLinearDef_900 ((C.S y).polynomial_rings_lt_lem_158 (b 1))) :
    polynomialRingsDef_766 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 u ≠ 0 ∧ IsPolynomialRingsIffPred48 (polynomialRingsDef_766 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 u) = 0 ∧
    ∀ z, Relation.ReflTransGen (fun z z' : C.V => matrixLinearDef_900 ((C.S z).polynomial_rings_lt_lem_158 (b 0)) ≠ matrixLinearDef_900 ((C.S z).polynomial_rings_lt_lem_158 (b 1)) ∧
      matrixLinearDef_900 ((C.S z').polynomial_rings_lt_lem_158 (b 0)) ≠ matrixLinearDef_900 ((C.S z').polynomial_rings_lt_lem_158 (b 1)) ∧ ∃ d d'', C.Edge ⟨z, d⟩ ⟨z', d''⟩) y z →
    ∀ d, wittSubspaceDef_750 D ((C.S z).w d) ((C.S z).δ d) b = polynomialRingsDef_766 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 u := by
  have hT := combinatorics_graph_prop_lem_1140 hs hu hB C hN IsConvexMeasureExistsPred82 h_le_hyp_4622 h_step_hyp_30520 x hx
  have h2 := combinatorics_graph_ne_zero_lem_494 (K := K) (F := F)
  have hΘ : Θ ≠ 0 := (hN x).2.2.1
  have prop_fld_1538 : polynomialRingsDef_766 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 u ≠ 0 := fun h0 =>
    mul_ne_zero (pow_ne_zero 4 (by simpa using h2)) (pow_ne_zero 2 hΘ)
      (le_antisymm (h0 ▸ hT.1) zero_le')
  have hMod := combinatorics_graph_eq_zero_lem_576 (C.S x) u
  refine ⟨prop_fld_1538, hMod, fun z hz => ?_⟩
  induction hz with
  | refl => exact combinatorics_graph_prop_lem_516 hs hu hB C hN IsConvexMeasureExistsPred82 h_le_hyp_4622 h_step_hyp_59144 h_step_hyp_30520 x hx b hb y d' hya hQ
  | tail _ hr ih =>
    obtain ⟨-, hQ', d, d'', he⟩ := hr
    exact combinatorics_graph_prop_lem_516 hs hu hB C hN IsConvexMeasureExistsPred82 h_le_hyp_4622 h_step_hyp_59144 h_step_hyp_30520 x hx b hb _ d''
      (combinatorics_graph_eq_lem_1924 hs C _ _ he b hb prop_fld_1538 hMod (ih d)) hQ'

end CombinatoricsGraphNs526


theorem combinatorics_graph_prop_lem_952 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven.CoreArithmeticOneNs D u) (hu : IsWittSubspaceExistsPred316 K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {B : Set F} (hB : IsAbsProdExistsPred2 D u ⊆ B) (C : CombinatoricsGraphNs340 D B fun δ _ => wittSubspaceDef_4 D δ u) {L Θ : Γ}
    (hN : ∀ x, IsCoreArithmeticNeZeroPred28 u (C.S x) L Θ) (IsConvexMeasureExistsPred82 : ∀ x, IsCoreArithmeticLePred266 u (C.S x) Θ) (h_le_hyp_4622 : IsCoreArithmeticExistsPred402) (h_step_hyp_59144 : IsCoreArithmeticMemPred58) (h_step_hyp_30520 :
        IsCoreArithmeticNeZeroPred38) (x : C.V) (hM : ConvexMeasureNs1152 u (C.S x))
    (hx : ∀ y, polynomialRingsDef_766 D (C.S y).polynomial_rings_lt_lem_158 (C.S y).δ0 u ≤ polynomialRingsDef_766 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 u) (b : Fin 4 → F) (hb : b
        ∈ [u, core_arithmetic_prop_lem_170 u]) (y : C.V) (d' : (C.S y).Dir)
    (IsTensorLiouvillePropPred10 : IsCoreArithmeticExistsPred486 (C.S y) (C.q y d') (wittSubspaceDef_4 D ((C.S y).δ d') u) d')
    (hya : wittSubspaceDef_750 D ((C.S y).w d') ((C.S y).δ d') b = polynomialRingsDef_766 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 u)
    (matrix_linear_eq_lem_1488 : IsPolynomialRingsIffPred48 ((C.S y).w d' (core_arithmetic_eq_lem_22340 ((C.S y).w d') b 0 / core_arithmetic_eq_lem_22340 ((C.S y).w d') b 1)) ≠ 0) :
    (C.S y).w d' (core_arithmetic_eq_lem_22340 ((C.S y).w d') b 0 / core_arithmetic_eq_lem_22340 ((C.S y).w d') b 1 * mvpolyPolyDef_1070 D ((C.S y).δ d') (core_arithmetic_eq_lem_22340 ((C.S
        y).w d') b) ^ 8) < 1 := by
  have polynomial_rings_eq_lem_496 : ∀ i, b i ≠ 0 := by
    rcases List.mem_cons.1 hb with rfl | h
    · exact hs.ne
    · rw [List.mem_singleton.1 h]
      intro i; fin_cases i <;> simp [core_arithmetic_prop_lem_170, hs.ne]
  have finrank_le_lem_260 : ∀ (w : Valuation F Γ) i, core_arithmetic_eq_lem_22340 w b i ≠ 0 := fun w i => by
    obtain ⟨j, hj⟩ := (CombinatoricsGraphNs526.combinatorics_graph_exists_lem_400 w b i).1
    rw [hj]; exact polynomial_rings_eq_lem_496 j
  have PolynomialRingsNs1186 : ∀ z (d : (C.S z).Dir), matrixLinearDef_900 ((C.S z).w d (core_arithmetic_eq_lem_22340 ((C.S z).w d) b 0 / core_arithmetic_eq_lem_22340 ((C.S z).w d) b 1))
      =
      -|matrixLinearDef_900 ((C.S z).polynomial_rings_lt_lem_158 (b 0)) - matrixLinearDef_900 ((C.S z).polynomial_rings_lt_lem_158 (b 1))| := fun z d => by
    rw [(CombinatoricsGraphNs526.abs_le_lem_770 _ b (polynomial_rings_eq_lem_496 0) (polynomial_rings_eq_lem_496 1)).2, (C.S z).size, (C.S z).size]
  have h_lt_hyp_516 : ∀ z (d : (C.S z).Dir), IsPolynomialRingsIffPred48 ((C.S z).w d (core_arithmetic_eq_lem_22340 ((C.S z).w d) b 0 / core_arithmetic_eq_lem_22340 ((C.S z).w d) b
      1)) ≠ 0 →
      (C.S z).w d (core_arithmetic_eq_lem_22340 ((C.S z).w d) b 0 / core_arithmetic_eq_lem_22340 ((C.S z).w d) b 1) < 1 := fun z d h =>
    lt_of_le_of_ne (CombinatoricsGraphNs526.abs_le_lem_770 _ b (polynomial_rings_eq_lem_496 0) (polynomial_rings_eq_lem_496 1)).1 fun e => h (by rw [e,
        norm_eventually_lem_12])
  by_cases h_step_hyp_38968 : matrixLinearDef_900 ((C.S y).polynomial_rings_lt_lem_158 (b 0)) = matrixLinearDef_900 ((C.S y).polynomial_rings_lt_lem_158 (b 1))
  · refine (CombinatoricsGraphNs526.combinatorics_graph_prop_lem_1494 hs (C.S y) (hN y) d' b hb (h_lt_hyp_516 y d' matrix_linear_eq_lem_1488) ?_).2
    rw [PolynomialRingsNs1186, h_step_hyp_38968, sub_self, abs_zero, neg_zero]
  obtain ⟨h_mem_hyp_2608, h_step_hyp_44126, h_eq_hyp_6454⟩ := CombinatoricsGraphNs526.combinatorics_graph_prop_lem_118 hs hu hB C hN IsConvexMeasureExistsPred82 h_le_hyp_4622 h_step_hyp_59144 h_step_hyp_30520 x
      hx b hb y d' hya h_step_hyp_38968
  set R : C.V → C.V → Prop := fun z z' => matrixLinearDef_900 ((C.S z).polynomial_rings_lt_lem_158 (b 0)) ≠ matrixLinearDef_900 ((C.S z).polynomial_rings_lt_lem_158 (b 1)) ∧
    matrixLinearDef_900 ((C.S z').polynomial_rings_lt_lem_158 (b 0)) ≠ matrixLinearDef_900 ((C.S z').polynomial_rings_lt_lem_158 (b 1)) ∧ ∃ d d'', C.Edge ⟨z, d⟩ ⟨z', d''⟩ with hR
  set P : Set C.V := {z | Relation.ReflTransGen R y z} with hP
  have hPQ : ∀ z ∈ P, matrixLinearDef_900 ((C.S z).polynomial_rings_lt_lem_158 (b 0)) ≠ matrixLinearDef_900 ((C.S z).polynomial_rings_lt_lem_158 (b 1)) := fun z hz => by
    induction hz with
    | refl => exact h_step_hyp_38968
    | tail _ h _ => exact h.2.1
  have hxP : x ∉ P := fun h => (CombinatoricsGraphNs526.combinatorics_graph_eq_lem_5896 hs (C.S x) (hN x) b hb (hPQ x
      h)).1 hM
  let polynomial_rings_eq_lem_126 : (Σ z, (C.S z).Dir) → Γ := fun e => (C.S e.1).w e.2
    (core_arithmetic_eq_lem_22340 ((C.S e.1).w e.2) b 0 / core_arithmetic_eq_lem_22340 ((C.S e.1).w e.2) b 1 * artinGaloisDef_970 D (core_arithmetic_eq_lem_22340 ((C.S e.1).w e.2) b) ^ 8)
  let h_eq_hyp_8718 : (Σ z, (C.S z).Dir) → Γ := fun e => (C.S e.1).w e.2
    (core_arithmetic_eq_lem_22340 ((C.S e.1).w e.2) b 0 / core_arithmetic_eq_lem_22340 ((C.S e.1).w e.2) b 1 *
      mvpolyPolyDef_1070 D ((C.S e.1).δ e.2) (core_arithmetic_eq_lem_22340 ((C.S e.1).w e.2) b) ^ 8)
  have h_step_hyp_50432 : ∀ e e', C.Edge e e' → e.1 ∈ P → polynomial_rings_eq_lem_126 e ≠ 0 → polynomial_rings_eq_lem_126 e' ≠ 0 ∧ IsPolynomialRingsIffPred48 (polynomial_rings_eq_lem_126 e') = -IsPolynomialRingsIffPred48 (polynomial_rings_eq_lem_126 e)
      ∧
      ∃ l : ℝ, 0 < l ∧ matrixLinearDef_900 (polynomial_rings_eq_lem_126 e') = matrixLinearDef_900 (polynomial_rings_eq_lem_126 e) - l * IsPolynomialRingsIffPred48 (polynomial_rings_eq_lem_126 e) := fun e e' he _ coeff_ne_zero_of_val_lem => by
    obtain ⟨h_eq_hyp_608, -, l, hl, hg⟩ := CombinatoricsGraphNs526.combinatorics_graph_lt_lem_372 hs C e e' he b hb
    have := hg _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only [polynomial_rings_eq_lem_126] at coeff_ne_zero_of_val_lem ⊢
    rw [h_eq_hyp_608]
    exact ⟨by simpa using coeff_ne_zero_of_val_lem, this.1, l, hl, this.2⟩
  have h_le_hyp_10318 : ∀ e e', C.Edge e e' → e.1 ∈ P → h_eq_hyp_8718 e ≠ 0 → h_eq_hyp_8718 e' ≠ 0 ∧ IsPolynomialRingsIffPred48 (h_eq_hyp_8718 e') = -IsPolynomialRingsIffPred48 (h_eq_hyp_8718 e)
      ∧
      ∃ l : ℝ, 0 < l ∧ matrixLinearDef_900 (h_eq_hyp_8718 e') = matrixLinearDef_900 (h_eq_hyp_8718 e) - l * IsPolynomialRingsIffPred48 (h_eq_hyp_8718 e) := fun e e' he _ coeff_ne_zero_of_val_lem => by
    obtain ⟨h_eq_hyp_608, hδ, l, hl, hg⟩ := CombinatoricsGraphNs526.combinatorics_graph_lt_lem_372 hs C e e' he b hb
    have := hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    simp only [h_eq_hyp_8718] at coeff_ne_zero_of_val_lem ⊢
    rw [h_eq_hyp_608, hδ]
    exact ⟨by simpa using coeff_ne_zero_of_val_lem, this.1, l, hl, this.2⟩
  have h3 : ∀ z ∈ P, ∀ d, (¬ ∃ e', C.Edge ⟨z, d⟩ e') → 0 ≤ IsPolynomialRingsIffPred48 (polynomial_rings_eq_lem_126 ⟨z, d⟩) ∧ 0 ≤ IsPolynomialRingsIffPred48 (h_eq_hyp_8718 ⟨z, d⟩)
      :=
      fun z hz d hno => by
    rcases C.kinds z d with h | h | h
    · exact absurd h hno
    · exact CombinatoricsGraphNs526.combinatorics_graph_le_lem_2884 hs hB (C.S z) (C.q z d) d h b hb
    · exact CombinatoricsGraphNs526.combinatorics_graph_prop_lem_202 hs hu (C.S z) (hN z) h_step_hyp_30520 d (C.q z d) h b hb
        (by rw [h_eq_hyp_6454 z hz d]; exact h_mem_hyp_2608) (by rw [h_eq_hyp_6454 z hz d]; exact h_step_hyp_44126)
  have h4 : ∀ e e', C.Edge e e' → e.1 ∈ P → e'.1 ∉ P → polynomial_rings_eq_lem_126 e' < 1 ∧ h_eq_hyp_8718 e' < 1 := fun e e' he hP1
      hP2 => by
    have hQ' : matrixLinearDef_900 ((C.S e'.1).polynomial_rings_lt_lem_158 (b 0)) = matrixLinearDef_900 ((C.S e'.1).polynomial_rings_lt_lem_158 (b 1)) := by
      by_contra coeff_ne_zero_of_val_lem
      exact hP2 (Relation.ReflTransGen.tail hP1 ⟨hPQ _ hP1, coeff_ne_zero_of_val_lem, e.2, e'.2, he⟩)
    obtain ⟨h_eq_hyp_608, -, l, hl, hg⟩ := CombinatoricsGraphNs526.combinatorics_graph_lt_lem_372 hs C e e' he b hb
    obtain ⟨ho, hlg⟩ := hg _ (List.mem_cons_self ..)
    have h0 : matrixLinearDef_900 ((C.S e'.1).w e'.2 (core_arithmetic_eq_lem_22340 ((C.S e'.1).w e'.2) b 0 / core_arithmetic_eq_lem_22340 ((C.S e'.1).w e'.2) b 1)) = 0
        := by
      rw [PolynomialRingsNs1186, hQ', sub_self, abs_zero, neg_zero]
    have hneg : matrixLinearDef_900 ((C.S e.1).w e.2 (core_arithmetic_eq_lem_22340 ((C.S e.1).w e.2) b 0 / core_arithmetic_eq_lem_22340 ((C.S e.1).w e.2) b 1)) < 0 :=
        by
      rw [PolynomialRingsNs1186]; exact neg_neg_iff_pos.2 (abs_pos.2 (sub_ne_zero.2 (hPQ _ hP1)))
    have h_step_hyp_17744 : IsPolynomialRingsIffPred48 ((C.S e'.1).w e'.2 (core_arithmetic_eq_lem_22340 ((C.S e'.1).w e'.2) b 0 / core_arithmetic_eq_lem_22340 ((C.S e'.1).w e'.2) b 1)) ≠
        0 := by
      rw [h_eq_hyp_608, ho]
      intro h
      rw [neg_eq_zero] at h
      have h_deriv_hyp_28 := h0
      rw [h_eq_hyp_608, hlg, h] at h_deriv_hyp_28
      simp only [Int.cast_zero, mul_zero, sub_zero] at h_deriv_hyp_28
      linarith
    exact CombinatoricsGraphNs526.combinatorics_graph_prop_lem_1494 hs (C.S e'.1) (hN e'.1) e'.2 b hb (h_lt_hyp_516 _ _ h_step_hyp_17744) h0
  have hT : ∀ e : Σ z, (C.S z).Dir, e.1 ∈ P → polynomial_rings_eq_lem_126 e ≠ 0 → matrixLinearDef_900 (polynomial_rings_eq_lem_126 e) < 0 := by
    refine CombinatoricsGraphNs526.combinatorics_graph_prop_lem_56 C P polynomial_rings_eq_lem_126 (fun z hz d coeff_ne_zero_of_val_lem _ => ?_) h_step_hyp_50432 (fun z hz d hno
        => (h3 z hz d hno).1)
      (fun e e' he h1 h2 => (h4 e e' he h1 h2).1) ⟨x, hxP⟩
    have hc := (CombinatoricsGraphNs526.combinatorics_graph_eq_lem_5896 hs (C.S z) (hN z) b hb (hPQ z hz)).2
    have core_arithmetic_eq_lem_15176 : ∀ d', polynomial_rings_eq_lem_126 ⟨z, d'⟩ = (C.S z).w d' (core_arithmetic_eq_lem_22340 (C.S z).polynomial_rings_lt_lem_158 b 0 / core_arithmetic_eq_lem_22340 (C.S z).polynomial_rings_lt_lem_158 b 1 *
        artinGaloisDef_970 D (core_arithmetic_eq_lem_22340 (C.S z).polynomial_rings_lt_lem_158 b) ^ 8) := fun d' => by simp only [polynomial_rings_eq_lem_126]; rw [hc d']
    simp only [core_arithmetic_eq_lem_15176] at coeff_ne_zero_of_val_lem ⊢
    exact ⟨fun d' => ⟨by simpa using coeff_ne_zero_of_val_lem, by rw [(C.S z).size, (C.S z).size]⟩,
      fun h => CombinatoricsGraphNs526.combinatorics_graph_eq_zero_lem_324 (C.S z) _ h⟩
  have matrix_eq_zero_lem_168 : ∀ e : Σ z, (C.S z).Dir, e.1 ∈ P → h_eq_hyp_8718 e ≠ 0 → matrixLinearDef_900 (h_eq_hyp_8718 e) < 0 := by
    refine CombinatoricsGraphNs526.combinatorics_graph_prop_lem_56 C P h_eq_hyp_8718 (fun z hz d coeff_ne_zero_of_val_lem hlg => ?_) h_le_hyp_10318 (fun z hz d
        hno => (h3 z hz d hno).2)
      (fun e e' he h1 h2 => (h4 e e' he h1 h2).2) ⟨x, hxP⟩
    have hc := (CombinatoricsGraphNs526.combinatorics_graph_eq_lem_5896 hs (C.S z) (hN z) b hb (hPQ z hz)).2
    set b' := core_arithmetic_eq_lem_22340 (C.S z).polynomial_rings_lt_lem_158 b with hb'
    have core_arithmetic_eq_lem_15176 : ∀ d', h_eq_hyp_8718 ⟨z, d'⟩ = (C.S z).w d' (b' 0 / b' 1 * mvpolyPolyDef_1070 D ((C.S z).δ d') b' ^ 8) := fun d'
        => by
      simp only [h_eq_hyp_8718]; rw [hc d']
    have hA : (C.S z).polynomial_rings_lt_lem_158 (b' 0 / b' 1) < 1 := by
      refine CombinatoricsGraphNs526.abs_ne_zero_lem_306 ?_
      rw [(CombinatoricsGraphNs526.abs_le_lem_770 _ b (polynomial_rings_eq_lem_496 0) (polynomial_rings_eq_lem_496 1)).2]
      exact neg_neg_iff_pos.2 (abs_pos.2 (sub_ne_zero.2 (hPQ _ hz)))
    have ht : (C.S z).polynomial_rings_lt_lem_158 (b' 0 / b' 1 * artinGaloisDef_970 D b' ^ 8) < 1 := by
      by_cases h0 : b' 0 / b' 1 * artinGaloisDef_970 D b' ^ 8 = 0
      · rw [h0, map_zero]; exact zero_lt_one
      have h_step_hyp_43026 : polynomial_rings_eq_lem_126 ⟨z, d⟩ = (C.S z).w d (b' 0 / b' 1 * artinGaloisDef_970 D b' ^ 8) := by simp only [polynomial_rings_eq_lem_126]; rw
          [hc d]
      have := hT ⟨z, d⟩ hz (by rw [h_step_hyp_43026]; simpa using h0)
      rw [h_step_hyp_43026, (C.S z).size] at this
      exact CombinatoricsGraphNs526.abs_ne_zero_lem_306 this
    rw [core_arithmetic_eq_lem_15176] at coeff_ne_zero_of_val_lem hlg
    have hj : 1 ≤ (C.S z).polynomial_rings_lt_lem_158 (b' 0 / b' 1 * mvpolyPolyDef_1070 D ((C.S z).δ d) b' ^ 8) :=
      CombinatoricsGraphNs526.abs_eq_zero_lem_270 (by simpa using coeff_ne_zero_of_val_lem) (by rw [← (C.S z).size d]; exact
          hlg) ((C.S z).prop_fld_810 _)
    have hu' : ∀ i, b' i ≠ 0 := finrank_le_lem_260 _
    have key := CombinatoricsGraphNs526.combinatorics_graph_eq_lem_5226 (C.S z) b' hu' hA ht d hj
    simp only [core_arithmetic_eq_lem_15176, key]
    exact ⟨fun d' => ⟨by simpa using coeff_ne_zero_of_val_lem, by rw [(C.S z).size, (C.S z).size]⟩,
      fun h => CombinatoricsGraphNs526.combinatorics_graph_eq_zero_lem_324 (C.S z) _ h⟩
  have h_step_hyp_56252 : y ∈ P := Relation.ReflTransGen.refl
  show h_eq_hyp_8718 ⟨y, d'⟩ < 1
  by_cases h0 : h_eq_hyp_8718 ⟨y, d'⟩ = 0
  · rw [h0]; exact zero_lt_one
  · exact CombinatoricsGraphNs526.abs_ne_zero_lem_306 (matrix_eq_zero_lem_168 ⟨y, d'⟩ h_step_hyp_56252 h0)

theorem combinatorics_graph_eq_lem_2700 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : matrixLinearDef_900 (a / b) = matrixLinearDef_900 a - matrixLinearDef_900 b := by
  have := artin_galois_le_lem_1172 (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at this
  linarith

theorem combinatorics_graph_eq_lem_3426 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : IsPolynomialRingsIffPred48 (a / b) = IsPolynomialRingsIffPred48 a - IsPolynomialRingsIffPred48 b := by
  have := artin_galois_ne_zero_lem_252 (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at this
  omega

theorem combinatorics_graph_not_lem_66 {a0 a1 a3 T J t Θ Y Z : Γ} (h0 : a0 ≠ 0) (h1 : a1 ≠ 0) (h3 : a3 ≠ 0)
    (hT : T ≠ 0) (matrix_eq_zero_lem_168 : J ≠ 0) (ht : t ≠ 0) (hΘ : Θ ≠ 0) (h_step_hyp_40806 : IsPolynomialRingsIffPred48 t = 0) (h_step_hyp_37824 : IsPolynomialRingsIffPred48 Θ = 0)
    (hY : Y = a0 * a1 * (T * J / t ^ 2) ^ 4 / a3 ^ 2)
    (IsConvexMeasureExistsPred82 : Z = a0 * a1 * (T ^ 2 / t ^ 3) ^ 4 / a3 ^ 2)
    (hq : a1 / a3 = Θ) (hj : a0 / a1 * J ^ 8 < 1) (h_prod_le_hyp_14 : Z ≤ (t ^ 3) ^ 4 * Θ ^ 2)
    (h_step_hyp_7972 : t ^ 4 * Θ ^ 2 ≤ Y) (h_step_hyp_7636 : IsPolynomialRingsIffPred48 Y = 0) : False := by
  have nz : ∀ {x : Γ}, x ≠ 0 → ∀ n : ℕ, x ^ n ≠ 0 := fun h n => pow_ne_zero n h
  have h_eq_hyp_1020 : matrixLinearDef_900 Y = matrixLinearDef_900 a0 + matrixLinearDef_900 a1 + 4 * (matrixLinearDef_900 T + matrixLinearDef_900 J - 2 * matrixLinearDef_900 t) - 2 * matrixLinearDef_900 a3 := by
    rw [hY]
    simp (disch := simp [h0, h1, h3, hT, matrix_eq_zero_lem_168, ht]) only [combinatorics_graph_eq_lem_2700, artin_galois_le_lem_1172, card_eq_lem_550]
    push_cast; ring
  have h_step_hyp_59658 : IsPolynomialRingsIffPred48 Y = IsPolynomialRingsIffPred48 a0 + IsPolynomialRingsIffPred48 a1 + 4 * (IsPolynomialRingsIffPred48 T + IsPolynomialRingsIffPred48 J - 2 * IsPolynomialRingsIffPred48 t) - 2 * IsPolynomialRingsIffPred48 a3 := by
    rw [hY]
    simp (disch := simp [h0, h1, h3, hT, matrix_eq_zero_lem_168, ht]) only [combinatorics_graph_eq_lem_3426, artin_galois_ne_zero_lem_252, abs_ne_zero_lem_230]
    push_cast; ring
  have h_zmod_ne_zero_hyp_6 : matrixLinearDef_900 Z = matrixLinearDef_900 a0 + matrixLinearDef_900 a1 + 4 * (2 * matrixLinearDef_900 T - 3 * matrixLinearDef_900 t) - 2 * matrixLinearDef_900 a3 := by
    rw [IsConvexMeasureExistsPred82]
    simp (disch := simp [h0, h1, h3, hT, matrix_eq_zero_lem_168, ht]) only [combinatorics_graph_eq_lem_2700, artin_galois_le_lem_1172, card_eq_lem_550]
    push_cast; ring
  have h_step_hyp_36296 : IsPolynomialRingsIffPred48 Z = IsPolynomialRingsIffPred48 a0 + IsPolynomialRingsIffPred48 a1 + 4 * (2 * IsPolynomialRingsIffPred48 T - 3 * IsPolynomialRingsIffPred48 t) - 2 * IsPolynomialRingsIffPred48 a3 := by
    rw [IsConvexMeasureExistsPred82]
    simp (disch := simp [h0, h1, h3, hT, matrix_eq_zero_lem_168, ht]) only [combinatorics_graph_eq_lem_3426, artin_galois_ne_zero_lem_252, abs_ne_zero_lem_230]
    push_cast; ring
  have hlq : matrixLinearDef_900 Θ = matrixLinearDef_900 a1 - matrixLinearDef_900 a3 := by rw [← hq, combinatorics_graph_eq_lem_2700 h1 h3]
  have h_log_le_hyp_20 : IsPolynomialRingsIffPred48 Θ = IsPolynomialRingsIffPred48 a1 - IsPolynomialRingsIffPred48 a3 := by rw [← hq, combinatorics_graph_eq_lem_3426 h1 h3]
  have h_ne_zero_hyp_1368 : a0 / a1 * J ^ 8 ≠ 0 := mul_ne_zero (div_ne_zero h0 h1) (nz matrix_eq_zero_lem_168 _)
  have h_step_hyp_25724 : matrixLinearDef_900 (a0 / a1 * J ^ 8) = matrixLinearDef_900 a0 - matrixLinearDef_900 a1 + 8 * matrixLinearDef_900 J := by
    simp (disch := simp [h0, h1, h3, hT, matrix_eq_zero_lem_168, ht]) only [combinatorics_graph_eq_lem_2700, artin_galois_le_lem_1172, card_eq_lem_550]
    push_cast; ring
  have h_step_hyp_7762 : IsPolynomialRingsIffPred48 (a0 / a1 * J ^ 8) = IsPolynomialRingsIffPred48 a0 - IsPolynomialRingsIffPred48 a1 + 8 * IsPolynomialRingsIffPred48 J := by
    simp (disch := simp [h0, h1, h3, hT, matrix_eq_zero_lem_168, ht]) only [combinatorics_graph_eq_lem_3426, artin_galois_ne_zero_lem_252, abs_ne_zero_lem_230]
    push_cast; ring
  have val_fld_5594 : (t ^ 3) ^ 4 * Θ ^ 2 ≠ 0 := mul_ne_zero (nz (nz ht _) _) (nz hΘ _)
  have hB0 : t ^ 4 * Θ ^ 2 ≠ 0 := mul_ne_zero (nz ht _) (nz hΘ _)
  have h_mem_hyp_2608 : Y ≠ 0 := by
    rw [hY]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero h0 h1)
      (nz (div_ne_zero (mul_ne_zero hT matrix_eq_zero_lem_168) (nz ht _)) _)) (nz h3 _)
  have h_diff_hyp : Z ≠ 0 := by
    rw [IsConvexMeasureExistsPred82]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero h0 h1)
      (nz (div_ne_zero (nz hT _) (nz ht _)) _)) (nz h3 _)
  have h_ne_zero_hyp_908 : matrixLinearDef_900 ((t ^ 3) ^ 4 * Θ ^ 2) = 12 * matrixLinearDef_900 t + 2 * matrixLinearDef_900 Θ := by
    simp (disch := simp [ht, hΘ]) only [artin_galois_le_lem_1172, card_eq_lem_550]
    push_cast; ring
  have h_step_hyp_12022 : IsPolynomialRingsIffPred48 ((t ^ 3) ^ 4 * Θ ^ 2) = 12 * IsPolynomialRingsIffPred48 t + 2 * IsPolynomialRingsIffPred48 Θ := by
    simp (disch := simp [ht, hΘ]) only [artin_galois_ne_zero_lem_252, abs_ne_zero_lem_230]
    push_cast; ring
  have h_log_le_hyp_1098 : matrixLinearDef_900 (t ^ 4 * Θ ^ 2) = 4 * matrixLinearDef_900 t + 2 * matrixLinearDef_900 Θ := by
    simp (disch := simp [ht, hΘ]) only [artin_galois_le_lem_1172, card_eq_lem_550]
    push_cast; ring
  have e1 := (artin_galois_le_of_val_lem h_diff_hyp val_fld_5594).1 h_prod_le_hyp_14
  have e2 := (artin_galois_le_of_val_lem hB0 h_mem_hyp_2608).1 h_step_hyp_7972
  have matrix_linear_eq_lem_9940 := (combinatorics_graph_iff_lem_280 h_ne_zero_hyp_1368 one_ne_zero).1 hj
  rw [matrix_linear_eq_zero_lem_146, norm_eventually_lem_12] at matrix_linear_eq_lem_9940
  rcases e1 with e1 | ⟨e1, f1⟩ <;> rcases e2 with e2 | ⟨e2, -⟩ <;> rcases matrix_linear_eq_lem_9940 with matrix_linear_eq_lem_9940 | ⟨matrix_linear_eq_lem_9940, linear_recurrence_eq_lem_228⟩ <;>
    linarith

theorem combinatorics_graph_eq_lem_3314 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    core_arithmetic_eq_lem_22340 w (core_arithmetic_prop_lem_170 u) = core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 w u) := by
  funext i
  by_cases h1 : w (u 1) < w (u 0) <;> by_cases h2 : w (u 3) < w (u 2) <;>
    fin_cases i <;> simp [core_arithmetic_eq_lem_22340, core_arithmetic_prop_lem_170, h1, h2, Equiv.swap_apply_def]

theorem combinatorics_graph_exists_lem_404 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (i : Fin 4) :
    (∃ j, core_arithmetic_eq_lem_22340 w b i = b j) ∧ ∃ j, core_arithmetic_eq_lem_22340 w b j = b i := by
  simp only [core_arithmetic_eq_lem_22340, Function.comp_apply]
  set σ1 : Perm (Fin 4) := if w (b 1) < w (b 0) then swap 0 1 else 1
  set σ2 : Perm (Fin 4) := if w (b 3) < w (b 2) then swap 2 3 else 1
  exact ⟨⟨_, rfl⟩, σ2.symm (σ1.symm i), by simp⟩

theorem combinatorics_graph_le_lem_2332 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (core_arithmetic_eq_lem_22340 w b 0) ≤ w (core_arithmetic_eq_lem_22340 w b 1) ∧ w (core_arithmetic_eq_lem_22340 w b 2) ≤ w (core_arithmetic_eq_lem_22340 w b 3) ∧
      core_arithmetic_eq_lem_22340 w b 0 + core_arithmetic_eq_lem_22340 w b 1 = b 0 + b 1 := by
  simp only [core_arithmetic_eq_lem_22340, Function.comp_apply]
  by_cases h1 : w (b 1) < w (b 0) <;> by_cases h2 : w (b 3) < w (b 2) <;>
    simp [h1, h2, Equiv.swap_apply_def, le_of_lt, not_lt.1, add_comm]

theorem combinatorics_graph_prop_lem_840 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : LevelSeven.CoreArithmeticOneNs D u) (hu : IsWittSubspaceExistsPred316 K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {L Θ : Γ} (S : CoreArithmeticNs212 2 K F D) (hN : IsCoreArithmeticNeZeroPred28 u S L Θ) (h_step_hyp_30520 : IsCoreArithmeticNeZeroPred38)
    (b : Fin 4 → F) (hb : b ∈ [u, core_arithmetic_prop_lem_170 u]) (d : S.Dir) (q : F → F) (IsTensorLiouvillePropPred10 : IsCoreArithmeticExistsPred486 S q (wittSubspaceDef_4 D (S.δ
        d) u) d)
    (h_step_hyp_29334 : IsCoreArithmeticLePred18 u S Θ d)
    (h_step_hyp_7972 : S.w d 2 ^ 4 * Θ ^ 2 ≤ wittSubspaceDef_750 D (S.w d) (S.δ d) b) (complex_analytic_mem_lem_58 : IsPolynomialRingsIffPred48 (wittSubspaceDef_750 D (S.w d) (S.δ d) b) = 0)
    (matrix_linear_eq_lem_1488 : IsPolynomialRingsIffPred48 (S.w d (core_arithmetic_eq_lem_22340 (S.w d) b 0 / core_arithmetic_eq_lem_22340 (S.w d) b 1)) ≠ 0)
    (hj : S.w d (core_arithmetic_eq_lem_22340 (S.w d) b 0 / core_arithmetic_eq_lem_22340 (S.w d) b 1 * mvpolyPolyDef_1070 D (S.δ d) (core_arithmetic_eq_lem_22340 (S.w d) b) ^ 8) < 1) : False
        := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hN' := hN
  obtain ⟨-, -, h_le_hyp_6660, h_step_hyp_32768, -, -, h_step_hyp_19804⟩ := hN'
  obtain ⟨-, h_step_hyp_49910, hH, h_lt_hyp_1960⟩ := h_step_hyp_19804 d
  have hE := (h_step_hyp_30520 K F D u hs S L Θ hN hu d q IsTensorLiouvillePropPred10)
  have h_eq_hyp_8048 : S.polynomial_rings_lt_lem_158 8 = S.w d 8 := by
    have h_ne_zero_hyp_1104 : (8 : F) ≠ 0 := by norm_num
    refine combinatorics_graph_iff_lem_46 (by simp [h_ne_zero_hyp_1104]) (by simp [h_ne_zero_hyp_1104]) (S.size d 8).symm ?_
    have := S.const d 8
    rw [map_ofNat] at this
    rw [S.prop_fld_810, this]
  have h_step_hyp_49110 : IsPolynomialRingsIffPred48 (S.w d 2) = 0 := by
    have := S.const d 2
    rwa [map_ofNat] at this
  set w := S.w d with hw
  set δ := S.δ d with hδ
  set c := core_arithmetic_eq_lem_22340 w b with hc
  have hmem : c ∈ [core_arithmetic_eq_lem_22340 w u, core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 w u)] := by
    rcases List.mem_pair.1 hb with h | h
    · rw [hc, h]; exact List.mem_cons_self
    · rw [hc, h, combinatorics_graph_eq_lem_3314]; simp
  have h_step_hyp_11352 : MatrixLinearNs2836 D w δ c Θ := by
    rcases List.mem_pair.1 hmem with h | h <;> rw [h] <;> assumption
  have h_exists_hyp_398 : ∀ i, ∃ k, c i = u k := fun i => by
    obtain ⟨j, hj⟩ := (combinatorics_graph_exists_lem_404 w b i).1
    rw [show c i = b j from hj]
    rcases List.mem_pair.1 hb with h | h <;> rw [h]
    · exact ⟨j, rfl⟩
    · fin_cases j
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
  have h_exists_hyp_406 : ∀ k, ∃ i, c i = u k := fun k => by
    rcases List.mem_pair.1 hb with h | h
    · obtain ⟨i, hi⟩ := (combinatorics_graph_exists_lem_404 w b k).2
      exact ⟨i, (show c i = _ from hi).trans (by rw [h])⟩
    · obtain ⟨i, hi⟩ := (combinatorics_graph_exists_lem_404 w b (![2, 3, 0, 1] k)).2
      exact ⟨i, (show c i = _ from hi).trans (by rw [h]; fin_cases k <;> rfl)⟩
  have coeff_ne_zero_of_val_lem : ∀ i, w (c i) ≠ 0 := fun i => by
    obtain ⟨k, hk⟩ := h_exists_hyp_398 i
    rw [hk, Valuation.ne_zero_iff]
    exact hs.ne k
  obtain ⟨matrix_linear_le_lem_662, h23, hsum⟩ := combinatorics_graph_le_lem_2332 w b
  have hlt : w (c 0) < w (c 1) := by
    refine lt_of_le_of_ne matrix_linear_le_lem_662 fun h => matrix_linear_eq_lem_1488 ?_
    rw [map_div₀, h, div_self (coeff_ne_zero_of_val_lem 1), norm_eventually_lem_12]
  have matrix_linear_le_lem_250 : w (c 0 + c 1) = w (c 1) := Valuation.map_add_eq_of_lt_right _ hlt
  have hsum' : w (c 0 + c 1) = w (u 0 + u 1) := by
    rw [hc, hsum]
    rcases List.mem_pair.1 hb with h | h <;> rw [h]
    · have e := hs.eq
      rw [Fin.sum_univ_four] at e
      have e' : core_arithmetic_prop_lem_170 u 0 + core_arithmetic_prop_lem_170 u 1 = -(u 0 + u 1) := by
        simp only [core_arithmetic_prop_lem_170, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination e
      rw [e', Valuation.map_neg]
  have h13 : w (c 1) ≤ w (c 3) := by
    by_contra h
    rw [not_le] at h
    have hmax : norm_le_lem w u ≤ w (c 1) := Finset.sup_le fun k _ => by
      obtain ⟨i, hi⟩ := h_exists_hyp_406 k
      rw [← hi]
      fin_cases i
      exacts [matrix_linear_le_lem_662, le_rfl, h23.trans h.le, h.le]
    rw [← hsum', matrix_linear_le_lem_250] at h_step_hyp_49910
    exact absurd (h_step_hyp_49910.trans_le hmax) (lt_irrefl _)
  have h3 : w (c 3) = norm_le_lem w c :=
    le_antisymm (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 3))
      (Finset.sup_le fun i _ => by fin_cases i; exacts [matrix_linear_le_lem_662.trans h13, h13, h23, le_rfl])
  have hq : w (c 1 / c 3) = Θ := by
    have := (h_step_hyp_11352 h3).2.2.2.2
    rwa [if_neg (by rw [matrix_linear_le_lem_250]; exact lt_irrefl _)] at this
  have h2 : w 2 ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact two_ne_zero
  have h_mem_hyp_2608 : IsWittSubspaceLtPred50 D w δ c ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.2 (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h_le_hyp_6660))) h_step_hyp_7972).ne'
  obtain ⟨-, -, -, h_dvd_hyp_98⟩ := hE c hmem
  obtain ⟨h_step_hyp_12214, h_step_hyp_6808⟩ := h_dvd_hyp_98 matrix_linear_eq_lem_1488 h_mem_hyp_2608 complex_analytic_mem_lem_58
  have h_diff_on_diff_hyp_30 := h_step_hyp_29334 c hmem h_step_hyp_12214
  have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow]; norm_num
  have h_step_hyp_18632 : w 8 = w 2 ^ 3 := by rw [← map_pow]; norm_num
  have hT : w (artinGaloisDef_970 D c) ≠ 0 := fun h => h_mem_hyp_2608 (by rw [h_step_hyp_6808]; simp [h])
  have matrix_eq_zero_lem_168 : w (mvpolyPolyDef_1070 D δ c) ≠ 0 := fun h => h_mem_hyp_2608 (by rw [h_step_hyp_6808]; simp [h])
  refine combinatorics_graph_not_lem_66 (Y := IsWittSubspaceLtPred50 D w δ c) (Z := w (c 0 * c 1 * (artinGaloisDef_970 D c ^ 2 / 8) ^ 4 / c 3 ^ 2))
      (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3) hT matrix_eq_zero_lem_168 h2 h_le_hyp_6660
    h_step_hyp_49110 h_step_hyp_32768 ?_ ?_
    (by rw [← map_div₀]; exact hq) ?_ ?_ h_step_hyp_7972 complex_analytic_mem_lem_58
  · rw [h_step_hyp_6808]; simp only [map_mul, map_div₀, map_pow, h4]
  · simp only [map_mul, map_div₀, map_pow, h_step_hyp_18632]
  · simpa only [map_mul, map_div₀, map_pow] using hj
  · rwa [h_eq_hyp_8048, h_step_hyp_18632] at h_diff_on_diff_hyp_30


end CombinatoricsGraphNs956

theorem combinatorics_graph_eq_lem_5550 : IsCoreArithmeticEqPred2766 := by
  intro h_le_hyp_4622 h_step_hyp_59144 h_step_hyp_15554 h_step_hyp_30520 K F _ _ _ _ _ D u hs hu B hB C L Θ core_arithmetic_eq_lem_7230
  have hN : ∀ x, IsCoreArithmeticNeZeroPred28 u (C.S x) L Θ := fun x => (core_arithmetic_eq_lem_7230 x).1
  have IsConvexMeasureExistsPred82 : ∀ x, IsCoreArithmeticLePred266 u (C.S x) Θ := fun x => (core_arithmetic_eq_lem_7230 x).2.1
  obtain ⟨x, hM, hx⟩ := CombinatoricsGraphNs956.combinatorics_graph_exists_lem_398 hs hu hB C hN IsConvexMeasureExistsPred82 h_le_hyp_4622 h_step_hyp_59144 h_step_hyp_30520
  have hT := CombinatoricsGraphNs956.combinatorics_graph_prop_lem_1140 hs hu hB C hN IsConvexMeasureExistsPred82 h_le_hyp_4622 h_step_hyp_30520 x hx
  obtain ⟨b, hb, d, hlt, hya⟩ := h_step_hyp_15554 K F D u hs (C.S x) L Θ (hN x) (IsConvexMeasureExistsPred82 x) hT hM
  obtain ⟨y, d', IsTensorLiouvillePropPred10, h_le_hyp_6690, h_step_hyp_16952, h_step_hyp_7972, complex_analytic_mem_lem_58, matrix_linear_eq_lem_1488⟩ :=
    CombinatoricsGraphNs956.combinatorics_graph_prop_lem_706 hs hu hB C hN IsConvexMeasureExistsPred82 h_le_hyp_4622 h_step_hyp_59144 h_step_hyp_30520 x hM hx b hb d hlt hya
  exact CombinatoricsGraphNs956.combinatorics_graph_prop_lem_840 hs hu (C.S y) (hN y) h_step_hyp_30520 b hb d' (C.q y d') IsTensorLiouvillePropPred10
    (((core_arithmetic_eq_lem_7230 y).2.2 d').resolve_left h_le_hyp_6690) h_step_hyp_7972 complex_analytic_mem_lem_58 matrix_linear_eq_lem_1488
    (CombinatoricsGraphNs956.combinatorics_graph_prop_lem_952 hs hu hB C hN IsConvexMeasureExistsPred82 h_le_hyp_4622 h_step_hyp_59144 h_step_hyp_30520 x hM hx b hb y d' IsTensorLiouvillePropPred10 h_step_hyp_16952 matrix_linear_eq_lem_1488)

end Arithmetic2.CoreArithmeticNs862
