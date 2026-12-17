import Proofs.Valuation.ValuationDerivationAlgHom4

noncomputable section

namespace aux_sym_5167.AuxNs1603

open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 aux_sym_5167.aux_sym_6426
open Equiv

namespace ValuationDerivationNs16

section
theorem aux_sym_2097 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : a ≤ b ↔ aux_sym_6360 a < aux_sym_6360 b ∨ (aux_sym_6360 a = aux_sym_6360 b ∧ aux_sym_9748 b ≤ aux_sym_9748
    a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe,
      WithZero.coe_le_coe,
    neg_le_neg_iff]
  exact Prod.Lex.le_iff

theorem aux_eq_lem_1849 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : aux_sym_6360 a = aux_sym_6360 b) (h' : aux_sym_9748 a = aux_sym_9748 b) : a = b :=
  le_antisymm ((aux_sym_2097 ha hb).2 (.inr ⟨h, h'.ge⟩)) ((aux_sym_2097 hb ha).2 (.inr ⟨h.symm, h'.le⟩))

theorem aux_sym_6745 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : a < b ↔ aux_sym_6360 a < aux_sym_6360 b ∨ (aux_sym_6360 a = aux_sym_6360 b ∧ aux_sym_9748 b < aux_sym_9748
    a) := by
  rw [← not_le, aux_sym_2097 hb ha]
  constructor
  · intro h
    rcases lt_trichotomy (aux_sym_6360 a) (aux_sym_6360 b) with c | c | c
    · exact .inl c
    · exact .inr ⟨c, not_le.1 fun e => h (.inr ⟨c.symm, e⟩)⟩
    · exact (h (.inl c)).elim
  · rintro (c | ⟨c, e⟩) (f | ⟨f, g⟩) <;> first | linarith | omega

theorem aux_lem_10854 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_6360 (a * b) = aux_sym_6360 a + aux_sym_6360 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [← WithZero.coe_mul, aux_sym_6360, WithZero.coe_ne_zero, dif_neg, not_false_eq_true,
      WithZero.unzero_coe]
  rfl

theorem aux_lem_10337 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_9748 (a * b) = aux_sym_9748 a + aux_sym_9748 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [← WithZero.coe_mul, aux_sym_9748, WithZero.coe_ne_zero, dif_neg, not_false_eq_true,
      WithZero.unzero_coe]
  exact neg_add _ _

theorem aux_sym_1385 : aux_sym_6360 1 = 0 := by have := aux_lem_10854 one_ne_zero one_ne_zero; simp at this; exact this
theorem aux_lem_10182 : aux_sym_9748 1 = 0 := by have := aux_lem_10337 one_ne_zero one_ne_zero; simp at this; exact this
theorem aux_lem_27474 {a : Γ} (ha : a ≠ 0) (n : ℕ) : aux_sym_6360 (a ^ n) = n * aux_sym_6360 a := by
  induction n with
  | zero => simp [aux_sym_1385]
  | succ n h => rw [pow_succ, aux_lem_10854 (pow_ne_zero _ ha) ha, h]; push_cast; ring
theorem aux_eq_lem_11043 {a : Γ} (ha : a ≠ 0) (n : ℕ) : aux_sym_9748 (a ^ n) = n * aux_sym_9748 a := by
  induction n with
  | zero => simp [aux_lem_10182]
  | succ n h => rw [pow_succ, aux_lem_10337 (pow_ne_zero _ ha) ha, h]; push_cast; ring
theorem aux_ne_zero_lem_312 (r : ℝ) : ∃ Y : Γ, Y ≠ 0 ∧ aux_sym_6360 Y = r ∧ aux_sym_9748 Y = 0 :=
  ⟨((Multiplicative.ofAdd (toLex (r, 0)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ), WithZero.coe_ne_zero, by
      simp [aux_sym_6360], by simp [aux_sym_9748]⟩

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem of_list_lem_46 (N : ℕ) (L : List F) : (auxDef_1897 N L).Finite := by
  have h : {e : Fin L.length → ℤ | ∀ i, e i ∈ Set.Icc (-(N : ℤ)) N}.Finite :=
    Set.Finite.pi' fun _ => Set.finite_Icc _ _
  refine (h.image fun e => ∏ i, L.get i ^ e i).subset ?_
  rintro g ⟨e, he, rfl⟩
  exact ⟨e, fun i => abs_le.1 (he i), rfl⟩

theorem aux_mem_lem_1255 {N : ℕ} (hN : 0 < N) {L : List F} {a : F} (ha : a ∈ L) : a ∈ auxDef_1897 N L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  refine ⟨fun t => if t = i then 1 else 0, fun t => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp; omega
  · rw [Finset.prod_eq_single i] <;> simp +contextual

theorem mem_of_list_lem_32 {N : ℕ} (hN : 0 < N) {L : List F} {a b : F} (ha : a ∈ L) (hb : b ∈ L) (h0 : b
    ≠ 0) :
    a / b ∈ auxDef_1897 N L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  obtain ⟨j, rfl⟩ := List.get_of_mem hb
  by_cases h : i = j
  · subst h; exact ⟨0, fun t => by simp, by rw [div_self h0]; simp⟩
  refine ⟨fun t => if t = i then 1 else if t = j then -1 else 0, fun t => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp <;> omega
  · rw [Finset.prod_eq_mul i j h] <;> simp +contextual [Ne.symm h, div_eq_mul_inv]

theorem aux_lem_14174 (u : Fin 4 → F) : (aux_sym_6426.aux_sym_363 u).Finite :=
  ((Set.finite_range u).union (Set.finite_range fun c : Fin 4 × Fin 4 => u c.1 + u c.2)).subset <|
      by
    rintro g (⟨i, rfl⟩ | ⟨i, j, rfl⟩)
    exacts [.inl ⟨i, rfl⟩, .inr ⟨(i, j), rfl⟩]

theorem mem_of_derivation_lem (D : Derivation K F F) (δ : F → F) (u : Fin 4 → F) (i : Fin 4) : u i ∈ aux_sym_6426.aux_sym_1281
    D δ u := by
  unfold aux_sym_6426.aux_sym_1281
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨i,
      rfl⟩)))

theorem aux_lem_198 {D : Derivation K F F} {δ : F → F} {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) {w v :
    Valuation F Γ}
    (h : ∀ g ∈ aux_sym_6426.aux_sym_10853 D δ u, aux_sym_9748 (w g) = aux_sym_9748 (v g) ∧ (w g ≤ 1 → v g ≤ 1)) (i : Fin 4) : aux_sym_61 w u i
        = aux_sym_61 v u i := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (u i)
  have aux_sym_6589 : aux_sym_4 v u = v (u j) := by
    refine le_antisymm (Finset.sup_le fun k _ => ?_) (Finset.le_sup (f := fun i => v (u i))
        (Finset.mem_univ j))
    have h1 := (h _ (mem_of_list_lem_32 (by norm_num) (mem_of_derivation_lem D δ u k) (mem_of_derivation_lem D δ u j) (hu
        j))).2
    rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [hu j])), div_le_one₀ (zero_lt_iff.2
        (by simp [hu j]))] at h1
    exact h1 (hj ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k))
  have e := fun k => (h _ (aux_mem_lem_1255 (by norm_num) (mem_of_derivation_lem D δ u k))).1
  unfold aux_sym_61
  rw [aux_sym_6589, show aux_sym_4 w u = w (u j) from hj, e, e]

variable {D : Derivation K F F}

theorem aux_lt_lem_399 {p : ℕ} (S : aux_sym_348 p K F D) (d : S.Dir) {g h : F} (H : S.aux_sym_6643 g < S.aux_sym_6643 h) : S.w d g
    < S.w d h := by
  have hh : h ≠ 0 := by rintro rfl; simp at H
  rcases eq_or_ne g 0 with rfl | hg
  · simpa [zero_lt_iff] using hh
  rw [aux_sym_6745 (by simpa using hg) (by simpa using hh)] at H ⊢
  rw [S.size, S.size]
  exact H.imp_right fun c => absurd c.2 (by rw [S.aux_sym_4058, S.aux_sym_4058]; exact lt_irrefl _)

theorem eq_zero_of_sum_lem_4 {ι : Type} {f : ι → ℤ} (hf : f.support.Finite) (h0 : ∀ i, 0 ≤ f i) (hs : ∑ᶠ
    i, f i ≤ 0)
    (i : ι) : f i = 0 :=
  le_antisymm ((single_le_finsum i hf h0).trans hs) (h0 i)

variable {B : Set F} {T : (F → F) → (F → F) → Set F} (C : AuxNs2334 D B T)

theorem aux_lem_26346 (P : C.V → Prop) (h : ∀ e e', C.Edge e e' → P e.1 → P e'.1) {x : C.V} (hx : P x)
    (y : C.V) :
    P y := by
  have key : ∀ z, P C.root ↔ P z := fun z => by
    induction C.conn z with
    | refl => rfl
    | tail _ e ih => obtain ⟨d, d', e⟩ := e; exact ih.trans ⟨h _ _ e, h _ _ (C.symm _ _ e)⟩
  exact (key y).1 ((key x).2 hx)

theorem aux_ne_zero_lem_815 (val : (Σ x, (C.S x).Dir) → Γ) (b : ℝ → Prop) (hb : ∀ r s, b r → r ≤ s → b s)
    (h1 : ∀ x d, val ⟨x, d⟩ ≠ 0 → b (aux_sym_6360 (val ⟨x, d⟩)) → (∀ d', val ⟨x, d'⟩ ≠ 0 ∧ aux_sym_6360 (val ⟨x, d'⟩) =
        aux_sym_6360 (val ⟨x, d⟩)) ∧
      ((∀ d', 0 ≤ aux_sym_9748 (val ⟨x, d'⟩)) → ∀ d', aux_sym_9748 (val ⟨x, d'⟩) = 0))
    (h2 : ∀ e e', C.Edge e e' → val e ≠ 0 → val e' ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧ aux_sym_6360 (val e') = aux_sym_6360 (val e) -
        l * aux_sym_9748 (val e))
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
  have all := aux_lem_26346 C (fun x => ∃ d, val ⟨x, d⟩ ≠ 0 ∧ aux_sym_6360 (val ⟨x, d⟩) = M) (fun e e' he h =>
      by
    obtain ⟨n, c, o⟩ := top _ h e.2
    obtain ⟨n', l, -, el⟩ := h2 _ _ he n
    exact ⟨e'.2, n', by rw [el, show aux_sym_9748 (val e) = 0 from o, show aux_sym_6360 (val e) = M from c]; simp⟩) ⟨d0,
        n1, rfl⟩
  have aux_sym_543 := (top _ (all x0) d0).2.2
  exact ⟨_, n1, aux_sym_543, fun e => have ⟨n, c, o⟩ := top _ (all e.1) e.2; aux_eq_lem_1849 n n1 c (o.trans
      aux_sym_543.symm)⟩

theorem aux_ne_zero_lem_763 {e e'} (he : C.Edge e e') {g : F} (hg : g ∈ T ((C.S e.1).δ e.2) (C.q e.1 e.2))
    (n : (C.S e.1).w e.2 g ≠ 0) : (C.S e'.1).w e'.2 g ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧
      aux_sym_6360 ((C.S e'.1).w e'.2 g) = aux_sym_6360 ((C.S e.1).w e.2 g) - l * aux_sym_9748 ((C.S e.1).w e.2 g) :=
  have ⟨_, _, l, hl, h⟩ := C.edge e e' he
  ⟨by simpa using n, l, hl, (h g hg).2.1⟩

theorem aux_lem_17142 {u : Fin 4 → F} (s : aux_sym_6426.aux_sym_9970 D u) (σ : Equiv.Perm (Fin 4)) : aux_sym_6426.aux_sym_9970 D (u ∘ σ)
    where
  eq := (Equiv.sum_comp σ u).trans s.eq
  ne _ := s.ne _
  off _ _ h := s.off _ _ (σ.injective.ne h)
  aux_sym_8187 := have ⟨i, j, h⟩ := s.aux_sym_8187; ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem aux_nonempty_lem_37 {u : Fin 4 → F} (s : aux_sym_6426.aux_sym_9970 D u) (hB : aux_sym_6426.aux_sym_363 u ⊆ B) (x : C.V) : Nonempty
    (C.S x).Dir :=
  have ⟨i, j, h⟩ := s.aux_sym_8187
  have ⟨_, d, _⟩ := C.full _ (hB (.inl ⟨i, rfl⟩)) _ (hB (.inl ⟨j, rfl⟩)) h
  aux_lem_26346 C (fun x => Nonempty (C.S x).Dir) (fun _ e' _ _ => ⟨e'.2⟩) ⟨d⟩ x

theorem prod_eq_of_valuation_lem_10 (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (E : F) :
    aux_sym_344 w (u ∘ σ) E = (w ((∏ i, u i) ^ 2 / u (σ 0)) * w E ^ 7) ^ 7 := by
  unfold aux_sym_344
  rw [show ∏ i, (u ∘ σ) i = ∏ i, u i from Equiv.prod_comp σ u, ← map_pow w E, ← map_mul]
  congr 2
  simp only [Function.comp]; ring
end

theorem iff_of_derivation_lem_12 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (S : aux_sym_348 2 K F D) (hS : ¬ AuxNs3684 u S) (d : S.Dir)
    (k : Fin 4) : S.aux_sym_6643 (u k) = aux_sym_4 S.aux_sym_6643 u ↔ ∀ m, S.w d (u m) ≤ S.w d (u k) := by
  have h1 : ∀ c : K, S.aux_sym_6643 (algebraMap K F c) ≤ 1 → S.w d (algebraMap K F c) ≤ 1 := by
    intro c h
    rcases eq_or_ne (algebraMap K F c) 0 with h0 | h0
    · simp [h0]
    have n0 : S.aux_sym_6643 (algebraMap K F c) ≠ 0 := by simpa using h0
    have nd : S.w d (algebraMap K F c) ≠ 0 := by simpa using h0
    rw [aux_sym_2097 n0 one_ne_zero] at h
    rw [aux_sym_2097 nd one_ne_zero, S.size, S.const, aux_lem_10182]
    rcases h with h | h
    · exact .inl h
    · exact .inr ⟨h.1, le_rfl⟩
  have h2 : ∀ g, S.aux_sym_6643 g < 1 → S.w d g < 1 := fun g h => by
    simpa using aux_lt_lem_399 S d (g := g) (h := 1) (by simpa using h)
  have hle : ∀ m, S.aux_sym_6643 (u m) ≤ aux_sym_4 S.aux_sym_6643 u := fun m =>
    Finset.le_sup (f := fun i => S.aux_sym_6643 (u i)) (Finset.mem_univ m)
  have pos : ∀ m, 0 < S.w d (u m) := fun m => zero_lt_iff.2 (by simpa using hu m)
  unfold AuxNs3684 at hS
  push Not at hS
  constructor
  · intro hk m
    by_cases hm : S.aux_sym_6643 (u m) = aux_sym_4 S.aux_sym_6643 u
    · obtain ⟨c, hc⟩ := hS k m hk
      have g1 : S.aux_sym_6643 (u m / u k) = 1 := by
        rw [map_div₀, hm, hk, div_self]
        rw [← hk]; simpa using hu k
      have c1 : S.aux_sym_6643 (algebraMap K F c) ≤ 1 := by
        have := S.aux_sym_6643.map_sub (u m / u k) (u m / u k - algebraMap K F c)
        rw [sub_sub_cancel, g1] at this
        exact this.trans (max_le le_rfl hc.le)
      have := S.w d |>.map_add (u m / u k - algebraMap K F c) (algebraMap K F c)
      rw [sub_add_cancel] at this
      have h3 := this.trans (max_le (h2 _ hc).le (h1 c c1))
      rwa [map_div₀, div_le_one₀ (pos k)] at h3
    · have lt : S.aux_sym_6643 (u m) < S.aux_sym_6643 (u k) := hk ▸ lt_of_le_of_ne (hle m) hm
      exact (aux_lt_lem_399 S d lt).le
  · intro h
    by_contra hk
    obtain ⟨i, -, hi⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => S.aux_sym_6643 (u i)
    have lt : S.aux_sym_6643 (u k) < S.aux_sym_6643 (u i) := by
      have : S.aux_sym_6643 (u i) = aux_sym_4 S.aux_sym_6643 u := hi.symm
      exact this ▸ lt_of_le_of_ne (hle k) hk
    exact absurd (h i) (not_le.2 (aux_lt_lem_399 S d lt))

theorem exists_of_derivation_lem_4 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : aux_sym_6426.aux_sym_9970 D u) {B : Set F} (hB : aux_sym_3174 D u ⊆ B)
    (C : AuxNs2334 D B fun δ _ => finsetDef_2 D δ u) : ∃ x, AuxNs3684 u (C.S x) := by
  by_contra hno
  push Not at hno
  have hu := hs.ne
  have hmem : ∀ (δ : F → F) (m k : Fin 4), u m / u k ∈ finsetDef_2 D δ u := fun δ m k =>
    mem_of_list_lem_32 (by norm_num) (List.mem_append_left _ (mem_of_derivation_lem D δ u m))
      (List.mem_append_left _ (mem_of_derivation_lem D δ u k)) (hu k)
  have conv : ∀ (w : Valuation F Γ) (m k : Fin 4), w (u m / u k) ≤ 1 ↔ w (u m) ≤ w (u k) :=
    fun w m k => by rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa using hu k))]
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => (C.S C.root).aux_sym_6643 (u i)
  have top : ∀ x, (C.S x).aux_sym_6643 (u i) = aux_sym_4 (C.S x).aux_sym_6643 u := by
    intro x
    refine aux_lem_26346 C (fun x => (C.S x).aux_sym_6643 (u i) = aux_sym_4 (C.S x).aux_sym_6643 u) (fun e e' he h => ?_)
      (x := C.root) hi.symm x
    obtain ⟨-, -, len, -, H⟩ := C.edge e e' he
    have a := (iff_of_derivation_lem_12 hu _ (hno e.1) e.2 i).1 h
    refine (iff_of_derivation_lem_12 hu _ (hno e'.1) e'.2 i).2 fun m => ?_
    exact (conv _ m i).1 (((H _ (hmem _ m i)).2.2).1 ((conv _ m i).2 (a m)))
  have hD : ∀ m, D (u i / u m) = 0 := by
    intro m
    by_contra hD
    obtain ⟨x, d, lt⟩ := C.full _ (hB (.inl (.inl ⟨i, rfl⟩))) _ (hB (.inl (.inl ⟨m, rfl⟩))) hD
    exact absurd ((iff_of_derivation_lem_12 hu _ (hno x) d i).1 (top x) m) (not_le.2 lt)
  obtain ⟨a, b, hab⟩ := hs.aux_sym_8187
  apply hab
  have e : u a / u b = (u i / u b) / (u i / u a) := by
    have := hu a; have := hu b; have := hu i; field_simp
  rw [e, Derivation.leibniz_div, hD, hD]
  simp

theorem aux_iff_lem_1445 {len : ℝ} {a a' b b' : Γ}
    (ha : (a = 0 ↔ a' = 0) ∧ aux_sym_9748 a' = -aux_sym_9748 a ∧ aux_sym_6360 a' = aux_sym_6360 a - len * aux_sym_9748 a)
    (hb : (b = 0 ↔ b' = 0) ∧ aux_sym_9748 b' = -aux_sym_9748 b ∧ aux_sym_6360 b' = aux_sym_6360 b - len * aux_sym_9748 b) :
    (a * b = 0 ↔ a' * b' = 0) ∧ aux_sym_9748 (a' * b') = -aux_sym_9748 (a * b) ∧
      aux_sym_6360 (a' * b') = aux_sym_6360 (a * b) - len * aux_sym_9748 (a * b) := by
  by_cases h0 : a = 0 ∨ b = 0
  · have h_step_51736 : a' = 0 ∨ b' = 0 := h0.imp ha.1.1 hb.1.1
    have e1 : a * b = 0 := mul_eq_zero.2 h0
    have e2 : a' * b' = 0 := mul_eq_zero.2 h_step_51736
    rw [e1, e2]
    simp [aux_sym_9748, aux_sym_6360]
  · rw [not_or] at h0
    have na' : a' ≠ 0 := fun h => h0.1 (ha.1.2 h)
    have h_step_654 : b' ≠ 0 := fun h => h0.2 (hb.1.2 h)
    refine ⟨⟨fun h => absurd h (mul_ne_zero h0.1 h0.2),
      fun h => absurd h (mul_ne_zero na' h_step_654)⟩, ?_, ?_⟩
    · rw [aux_lem_10337 na' h_step_654, aux_lem_10337 h0.1 h0.2, ha.2.1, hb.2.1]; ring
    · rw [aux_lem_10854 na' h_step_654, aux_lem_10854 h0.1 h0.2, aux_lem_10337 h0.1 h0.2, ha.2.2, hb.2.2]; push_cast; ring

theorem aux_iff_lem_852 {len : ℝ} {a a' : Γ}
    (ha : (a = 0 ↔ a' = 0) ∧ aux_sym_9748 a' = -aux_sym_9748 a ∧ aux_sym_6360 a' = aux_sym_6360 a - len * aux_sym_9748 a) (n : ℕ) :
    (a ^ n = 0 ↔ a' ^ n = 0) ∧ aux_sym_9748 (a' ^ n) = -aux_sym_9748 (a ^ n) ∧
      aux_sym_6360 (a' ^ n) = aux_sym_6360 (a ^ n) - len * aux_sym_9748 (a ^ n) := by
  induction n with
  | zero => simp [aux_lem_10182, aux_sym_1385]
  | succ n ih => rw [pow_succ, pow_succ]; exact aux_iff_lem_1445 ih ha

theorem aux_iff_lem_684 {len : ℝ} {a a' b b' : Γ}
    (ha : (a = 0 ↔ a' = 0) ∧ aux_sym_9748 a' = -aux_sym_9748 a ∧ aux_sym_6360 a' = aux_sym_6360 a - len * aux_sym_9748 a)
    (hb : (b = 0 ↔ b' = 0) ∧ aux_sym_9748 b' = -aux_sym_9748 b ∧ aux_sym_6360 b' = aux_sym_6360 b - len * aux_sym_9748 b) (nb : b ≠ 0) :
    (a / b = 0 ↔ a' / b' = 0) ∧ aux_sym_9748 (a' / b') = -aux_sym_9748 (a / b) ∧
      aux_sym_6360 (a' / b') = aux_sym_6360 (a / b) - len * aux_sym_9748 (a / b) := by
  have h_step_654 : b' ≠ 0 := fun h => nb (hb.1.2 h)
  have inv : ∀ c : Γ, c ≠ 0 → aux_sym_9748 c⁻¹ = -aux_sym_9748 c ∧ aux_sym_6360 c⁻¹ = -aux_sym_6360 c := fun c hc => by
    have h1 := aux_lem_10337 (inv_ne_zero hc) hc
    have h2 := aux_lem_10854 (inv_ne_zero hc) hc
    rw [inv_mul_cancel₀ hc, aux_lem_10182] at h1
    rw [inv_mul_cancel₀ hc, aux_sym_1385] at h2
    exact ⟨by linarith, by linarith⟩
  have hi : (b⁻¹ = 0 ↔ b'⁻¹ = 0) ∧ aux_sym_9748 b'⁻¹ = -aux_sym_9748 b⁻¹ ∧
      aux_sym_6360 b'⁻¹ = aux_sym_6360 b⁻¹ - len * aux_sym_9748 b⁻¹ := by
    refine ⟨by simp [nb, h_step_654], ?_, ?_⟩
    · rw [(inv b nb).1, (inv b' h_step_654).1, hb.2.1]
    · rw [(inv b nb).2, (inv b' h_step_654).2, (inv b nb).1, hb.2.2]; push_cast; ring
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact aux_iff_lem_1445 ha hi

theorem eq_of_valuation_derivation_lem_86 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : aux_sym_6426.aux_sym_9970 D u) (w w' : Valuation F Γ) (δ : F → F)
    (len : ℝ) (H : ∀ g ∈ finsetDef_2 D δ u, aux_sym_9748 (w' g) = -aux_sym_9748 (w g) ∧
      aux_sym_6360 (w' g) = aux_sym_6360 (w g) - len * aux_sym_9748 (w g) ∧ (w g ≤ 1 ↔ w' g ≤ 1))
    (b : Fin 4 → F) (hb : b ∈ [u, aux_sym_648 u]) :
    aux_sym_9748 (aux_sym_7712 D w' δ b) = -aux_sym_9748 (aux_sym_7712 D w δ b) ∧
      aux_sym_6360 (aux_sym_7712 D w' δ b) = aux_sym_6360 (aux_sym_7712 D w δ b) - len * aux_sym_9748 (aux_sym_7712 D w δ b) := by
  have G : ∀ g ∈ finsetDef_2 D δ u, (w g = 0 ↔ w' g = 0) ∧ aux_sym_9748 (w' g) = -aux_sym_9748 (w g) ∧
      aux_sym_6360 (w' g) = aux_sym_6360 (w g) - len * aux_sym_9748 (w g) := fun g hg =>
    ⟨by simp, (H g hg).1, (H g hg).2.1⟩
  have mu : ∀ i, u i ∈ finsetDef_2 D δ u := fun i =>
    aux_mem_lem_1255 (by norm_num) (List.mem_append_left _ (mem_of_derivation_lem D δ u i))
  have hA : ∀ i j, w (u i) < w (u j) ↔ w' (u i) < w' (u j) := fun i j => by
    have h := (H _ (mem_of_list_lem_32 (by norm_num) (List.mem_append_left _ (mem_of_derivation_lem D δ u j))
      (List.mem_append_left _ (mem_of_derivation_lem D δ u i)) (hs.ne i))).2.2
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
      fin_cases i <;> simp [aux_sym_648, Equiv.swap_apply_def]
  have h_step_3689 : aux_sym_9590 w (u ∘ ρ) = aux_sym_9590 w' (u ∘ ρ) := by
    simp only [aux_sym_9590, Function.comp_apply, hA]
  obtain ⟨τ, hτ⟩ : ∃ τ : Perm (Fin 4), aux_sym_9590 w (u ∘ ρ) = u ∘ τ := by
    unfold aux_sym_9590
    split_ifs
    · exact ⟨ρ * swap 0 1 * swap 2 3, rfl⟩
    · exact ⟨ρ * swap 0 1 * 1, rfl⟩
    · exact ⟨ρ * 1 * swap 2 3, rfl⟩
    · exact ⟨ρ * 1 * 1, rfl⟩
  unfold aux_sym_7712
  rw [← h_step_3689, hτ]
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun i => w ((u ∘ τ) i)
  have hn : aux_sym_4 w (u ∘ τ) = w (u (τ k)) := hk
  have hn' : aux_sym_4 w' (u ∘ τ) = w' (u (τ k)) :=
    le_antisymm (Finset.sup_le fun i _ => (hB _ _).1
      (hk ▸ Finset.le_sup (f := fun i => w ((u ∘ τ) i)) (Finset.mem_univ i)))
      (Finset.le_sup (f := fun i => w' ((u ∘ τ) i)) (Finset.mem_univ k))
  have my : ∀ c ∈ ({1 / 7, 0} : Set F), aux_sym_3429 D δ (u ∘ τ) c ∈ finsetDef_2 D δ u := fun c hc => by
    refine aux_mem_lem_1255 (by norm_num) (List.mem_append_right _ (List.mem_flatMap.2
      ⟨⇑τ, by simp, ?_⟩))
    rcases hc with rfl | rfl <;> simp
  unfold aux_sym_9215
  rw [hn, hn']
  simp only [Function.comp_apply, map_mul, map_pow, hA]
  have gy := G _ (my (if w' (u (τ 0)) < w' (u (τ 1)) then 1 / 7 else 0) (by split_ifs <;> simp))
  have r := aux_iff_lem_684 (aux_iff_lem_1445 (aux_iff_lem_1445 (G _ (mu (τ 0)))
    (G _ (mu (τ 1)))) (aux_iff_lem_852 gy 4)) (aux_iff_lem_852 (G _ (mu (τ k))) 2)
    (pow_ne_zero _ (by simp [hs.ne]))
  exact ⟨r.2.1, r.2.2⟩

theorem lt_of_derivation_lem_43 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : aux_sym_6426.aux_sym_9970 D u) {B : Set F}
    (C : AuxNs2334 D B fun δ _ => finsetDef_2 D δ u) (e e' : Σ x, (C.S x).Dir) (he : C.Edge e e') :
    ∃ len : ℝ, 0 < len ∧ ∀ b ∈ [u, aux_sym_648 u],
      aux_sym_9748 (aux_sym_7712 D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) b) = -aux_sym_9748 (aux_sym_7712 D ((C.S e.1).w e.2) ((C.S e.1).δ
               e.2) b) ∧
      aux_sym_6360 (aux_sym_7712 D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) b) = aux_sym_6360 (aux_sym_7712 D ((C.S e.1).w e.2) ((C.S e.1).δ
               e.2) b) - len * aux_sym_9748 (aux_sym_7712 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) b) := by
  obtain ⟨hδ, -, len, hlen, H⟩ := C.edge e e' he
  refine ⟨len, hlen, fun b hb => ?_⟩
  rw [← hδ]
  exact eq_of_valuation_derivation_lem_86 hs _ _ _ len (fun g hg => H g hg) b hb

theorem eq_of_valuation_lem_212 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    aux_sym_9590 w (aux_sym_648 u) = aux_sym_648 (aux_sym_9590 w u) := by
  funext i
  by_cases h1 : w (u 1) < w (u 0) <;> by_cases h2 : w (u 3) < w (u 2) <;>
    fin_cases i <;> simp [aux_sym_9590, aux_sym_648, h1, h2, Equiv.swap_apply_def]

theorem le_of_valuation_derivation_lem_51 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (R : Subalgebra K F) (w : Valuation F Γ) (δ : F → F)
    (hR : ∀ g ∈ R, D g ∈ R ∧ δ g ∈ R ∧ 0 ≤ aux_sym_9748 (w g)) (s : Fin 4 → F)
    (hs : ∀ i, s i ∈ R ∧ (s i)⁻¹ ∈ R) (hl : (lam D s)⁻¹ ∈ R) : 0 ≤ aux_sym_9748 (aux_sym_9215 D w δ s) := by
  have hc : ∀ c : K, algebraMap K F c ∈ R := R.algebraMap_mem
  have h2 : (2 : F) ∈ R := by have := hc 2; rwa [map_ofNat] at this
  have h2' : (2 : F)⁻¹ ∈ R := by have := hc 2⁻¹; rwa [map_inv₀, map_ofNat] at this
  have hd : ∀ a b : F, a ∈ R → b⁻¹ ∈ R → a / b ∈ R := fun a b ha hb => by
    rw [div_eq_mul_inv]; exact R.mul_mem ha hb
  have aux_sym_2075 : ∀ i j, s i / s j ∈ R ∧ (s i / s j)⁻¹ ∈ R := fun i j => by
    rw [inv_div]
    exact ⟨hd _ _ (hs i).1 (hs j).2, hd _ _ (hs j).1 (hs i).2⟩
  have hom : ∀ i j, aux_sym_165 D (s i / s j) ∈ R := fun i j => hd _ _ (hR _ (aux_sym_2075 i j).1).1 (aux_sym_2075 i j).2
  have htA : aux_sym_6470 D s ∈ R := hd _ _ (hom 0 1) hl
  have h_step_14430 : aux_sym_8124 D δ s ∈ R := by
    have a := aux_sym_2075 0 1
    have b := aux_sym_2075 1 3
    refine hd _ _ (hd _ _ (hd _ _ (R.sub_mem (R.mul_mem (hR _ a.1).2.1 (hR _ b.1).1)
      (R.mul_mem (hR _ b.1).2.1 (hR _ a.1).1)) ?_) h2') hl
    rw [mul_inv]; exact R.mul_mem a.2 b.2
  have hyc : ∀ c : F, c ∈ R → aux_sym_3429 D δ s c ∈ R := fun c hc' => by
    have b := aux_sym_2075 1 3
    exact R.add_mem (R.sub_mem (hR _ htA).2.1 (hd _ _ (R.mul_mem (hd _ _ (hR _ b.1).2.1 b.2)
      (hR _ htA).1) hl)) (R.mul_mem (R.mul_mem (R.mul_mem hc' htA) h2) h_step_14430)
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (s i)
  unfold aux_sym_9215
  rw [show aux_sym_4 w s = w (s j) from hj, ← map_pow, ← map_div₀]
  refine (hR _ (hd _ _ (R.mul_mem (R.mul_mem (hs 0).1 (hs 1).1) (R.pow_mem (hyc _ ?_) 4)) ?_)).2.2
  · split_ifs
    · have := hc (1 / 7); rwa [map_div₀, map_one, map_ofNat] at this
    · exact R.zero_mem
  · rw [← inv_pow]; exact R.pow_mem (hs j).2 2

theorem le_of_derivation_lem_85 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : aux_sym_6426.aux_sym_9970 D u) (hu : auxDef_14074 K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {B : Set F} (hB : aux_sym_3174 D u ⊆ B) (C : AuxNs2334 D B fun δ _ => finsetDef_2 D δ u) {L Θ : Γ}
    (hN : ∀ x, auxDef_8484 u (C.S x) L Θ) (aux_sym_5944 : ∀ x, auxDef_7717 u (C.S x) Θ) (h_step_26938 : auxDef_13461) (x : C.V) (d : (C.S
        x).Dir)
    (hd : ¬ ∃ e', C.Edge ⟨x, d⟩ e') : ∀ b ∈ [u, aux_sym_648 u], 0 ≤ aux_sym_9748 (aux_sym_7712 D ((C.S x).w d) ((C.S x).δ d)
        b) := by
  intro b hb
  have hb' : b = u ∨ b = aux_sym_648 u := by simpa using hb
  rcases C.kinds x d with h | h | h
  · exact absurd h hd
  · obtain ⟨R, hB', hR⟩ := h
    have hlist : ∀ i, ∃ k, b i = u k := fun i => by
      rcases hb' with rfl | rfl
      · exact ⟨i, rfl⟩
      · fin_cases i
        exacts [⟨2, by simp [aux_sym_648]⟩, ⟨3, by simp [aux_sym_648]⟩, ⟨0, by simp [aux_sym_648]⟩,
          ⟨1, by simp [aux_sym_648]⟩]
    have h_step_3689 : ∀ i, ∃ k, aux_sym_9590 ((C.S x).w d) b i = u k := fun i => by
      simp only [aux_sym_9590, Function.comp_apply]; exact hlist _
    have hu' : ∀ k, u k ∈ R ∧ (u k)⁻¹ ∈ R := fun k =>
      hB' _ (hB (Set.mem_union_left _ (Or.inl ⟨k, rfl⟩)))
    obtain ⟨a, ha⟩ := h_step_3689 1
    obtain ⟨c, hc⟩ := h_step_3689 3
    have hl : lam D (aux_sym_9590 ((C.S x).w d) b) = aux_sym_165 D (u a / u c) := by unfold lam; rw [ha, hc]
    refine le_of_valuation_derivation_lem_51 R _ _ (fun g hg => ⟨(hR g hg).1, (hR g hg).2.1, (hR g hg).2.2.2⟩) _
      (fun i => ?_) ?_
    · obtain ⟨k, hk⟩ := h_step_3689 i; rw [hk]; exact hu' k
    · rw [hl]; exact (hB' _ (hB (Set.mem_union_right _ (Or.inl ⟨a, c, rfl⟩)))).2
  · have h2 := h_step_26938 K F D u hs (C.S x) L Θ (hN x) hu d (C.q x d) h
    unfold aux_sym_7712
    rcases hb' with rfl | rfl
    · exact (h2 _ (by simp)).2.1
    · rw [eq_of_valuation_lem_212]; exact (h2 _ (by simp)).2.1

theorem aux_ne_zero_lem_762 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  intro h
  apply two_ne_zero (α := K)
  apply (algebraMap K F).injective
  rw [map_ofNat, h, map_zero]

theorem eq_zero_of_derivation_lem_92 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (g : F) (a : Fin 4 → F) : aux_sym_9748 (S.aux_sym_6643 g / aux_sym_4 S.aux_sym_6643 a ^ 2) = 0 := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4)) Finset.univ_nonempty
    fun i => S.aux_sym_6643 (a i)
  unfold aux_sym_4
  rw [hi, ← map_pow, ← map_div₀]
  exact S.aux_sym_4058 _

theorem eq_zero_of_derivation_lem_71 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (u : Fin 4 → F) : aux_sym_9748 (aux_sym_6666 D S.aux_sym_6643 S.δ0 u) = 0 := by
  unfold aux_sym_6666
  rcases max_choice (aux_sym_7712 D S.aux_sym_6643 S.δ0 u) (aux_sym_7712 D S.aux_sym_6643 S.δ0 (aux_sym_648 u)) with h | h <;> rw [h] <;>
    · unfold aux_sym_7712 aux_sym_9215; exact eq_zero_of_derivation_lem_92 S _ _

theorem aux_le_lem_2691 {a Y : Γ} (ha : a ≠ 0) : aux_sym_6360 a ≤ aux_sym_6360 (max a Y) := by
  have hm : max a Y ≠ 0 := ((zero_lt_iff.2 ha).trans_le (le_max_left _ _)).ne'
  rcases (aux_sym_2097 ha hm).1 (le_max_left _ _) with h | h
  · exact h.le
  · exact h.1.le

theorem eq_of_derivation_lem_743 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {B : Set F} (C : AuxNs2334 D B fun δ _ => finsetDef_2 D δ u)
    (y z : C.V) : (C.S y).aux_sym_6643 2 = (C.S z).aux_sym_6643 2 := by
  have h2 := aux_ne_zero_lem_762 (K := K) (F := F)
  have hc : ∀ x d, aux_sym_9748 ((C.S x).w d 2) = 0 := fun x d => by
    have := (C.S x).const d 2
    rwa [map_ofNat] at this
  refine aux_lem_26346 C (fun x => (C.S x).aux_sym_6643 2 = (C.S z).aux_sym_6643 2) (fun e e' he h => ?_) rfl y
  have hm : (2 : F) ∈ finsetDef_2 D ((C.S e.1).δ e.2) u := by
    unfold finsetDef_2
    exact aux_mem_lem_1255 (by norm_num) (List.mem_append_left _ (by unfold aux_sym_6426.aux_sym_1281; simp))
  have n : (C.S e.1).w e.2 2 ≠ 0 := by simpa using h2
  obtain ⟨-, l, -, hl⟩ := aux_ne_zero_lem_763 C he hm n
  rw [← h]
  refine aux_eq_lem_1849 (by simpa using h2) (by simpa using h2) ?_ (by rw [(C.S _).aux_sym_4058, (C.S _).aux_sym_4058])
  rw [← (C.S e'.1).size e'.2, hl, hc, (C.S e.1).size]
  simp


theorem of_derivation_lem_216 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : aux_sym_6426.aux_sym_9970 D u) (hu : auxDef_14074 K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {B : Set F} (hB : aux_sym_3174 D u ⊆ B) (C : AuxNs2334 D B fun δ _ => finsetDef_2 D δ u) {L Θ : Γ}
    (hN : ∀ x, auxDef_8484 u (C.S x) L Θ) (aux_sym_5944 : ∀ x, auxDef_7717 u (C.S x) Θ) (h_step_16762 : auxDef_10568) (h_step_26938 : auxDef_13461) (x : C.V)
    (hx : ∀ y, aux_sym_6666 D (C.S y).aux_sym_6643 (C.S y).δ0 u ≤ aux_sym_6666 D (C.S x).aux_sym_6643 (C.S x).δ0 u) : auxDef_10785 u (C.S x) Θ := by
  have h2 := aux_ne_zero_lem_762 (K := K) (F := F)
  have hw := eq_of_derivation_lem_743 C
  have hΘ : Θ ≠ 0 := (hN x).2.2.1
  have aux_sym_4786 : (C.S x).aux_sym_6643 2 ^ 4 * Θ ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by simpa using h2)) (pow_ne_zero _ hΘ)
  have h_step_4636 : ∀ y, (C.S y).aux_sym_6643 2 ^ 4 * Θ ^ 2 = (C.S x).aux_sym_6643 2 ^ 4 * Θ ^ 2 := fun y => by rw [hw y x]
  obtain ⟨z, hz⟩ := exists_of_derivation_lem_4 hs hB C
  have h_step_9608 : (C.S x).aux_sym_6643 2 ^ 4 * Θ ^ 2 ≤ aux_sym_6666 D (C.S x).aux_sym_6643 (C.S x).δ0 u :=
    (h_step_4636 z).symm.le.trans (((h_step_16762 K F D u hs (C.S z) L Θ (hN z) (aux_sym_5944 z)).1 hz).trans (hx z))
  have aux_sym_7333 : aux_sym_6666 D (C.S x).aux_sym_6643 (C.S x).δ0 u ≠ 0 := ((zero_lt_iff.2 aux_sym_4786).trans_le h_step_9608).ne'
  have h_step_455 := eq_zero_of_derivation_lem_71 (C.S x) u
  have key : ∀ y, ∃ Y : Γ, Y ≠ 0 ∧ ∀ d, ∀ b ∈ [u, aux_sym_648 u],
      aux_sym_6360 (max (aux_sym_7712 D ((C.S y).w d) ((C.S y).δ d) b) Y) ≤ aux_sym_6360 (aux_sym_6666 D (C.S x).aux_sym_6643 (C.S x).δ0 u) := by
    intro y
    obtain ⟨Y, h_step_33655, -, h_step_10406, hY⟩ := (h_step_16762 K F D u hs (C.S y) L Θ (hN y) (aux_sym_5944 y)).2
    refine ⟨Y, h_step_33655, fun d b hb => ?_⟩
    rw [hY d b hb]
    have hyb : aux_sym_7712 D (C.S y).aux_sym_6643 (C.S y).δ0 b ≤ aux_sym_6666 D (C.S y).aux_sym_6643 (C.S y).δ0 u := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hle : max (aux_sym_7712 D (C.S y).aux_sym_6643 (C.S y).δ0 b) Y ≤ aux_sym_6666 D (C.S x).aux_sym_6643 (C.S x).δ0 u :=
      max_le (hyb.trans (hx y)) (h_step_10406.le.trans (max_le (hx y) ((h_step_4636 y).le.trans h_step_9608)))
    have hm0 : max (aux_sym_7712 D (C.S y).aux_sym_6643 (C.S y).δ0 b) Y ≠ 0 :=
      ((zero_lt_iff.2 h_step_33655).trans_le (le_max_right _ _)).ne'
    rcases (aux_sym_2097 hm0 aux_sym_7333).1 hle with h | h
    · exact h.le
    · exact h.1.le
  refine ⟨h_step_9608, fun d => ?_⟩
  have hb : ∀ b ∈ [u, aux_sym_648 u],
      aux_sym_7712 D ((C.S x).w d) ((C.S x).δ d) b ≤ aux_sym_6666 D (C.S x).aux_sym_6643 (C.S x).δ0 u := by
    intro b hb
    by_contra hlt
    rw [not_le] at hlt
    have ha : aux_sym_7712 D ((C.S x).w d) ((C.S x).δ d) b ≠ 0 := (zero_le.trans_lt hlt).ne'
    obtain ⟨Y, -, hY⟩ := key x
    have l1 := (aux_le_lem_2691 (Y := Y) ha).trans (hY d b hb)
    rcases (aux_sym_6745 aux_sym_7333 ha).1 hlt with h | ⟨heq, ho⟩
    · linarith
    rw [h_step_455] at ho
    by_cases he : ∃ e', C.Edge ⟨x, d⟩ e'
    · obtain ⟨e', aux_sym_7719⟩ := he
      obtain ⟨len, hlen, hB'⟩ := lt_of_derivation_lem_43 hs C ⟨x, d⟩ e' aux_sym_7719
      obtain ⟨ho', hl'⟩ := hB' b hb
      dsimp only at ho' hl'
      have ha' : aux_sym_7712 D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) b ≠ 0 := by
        intro h0
        rw [h0, show aux_sym_9748 (0 : Γ) = 0 by simp [aux_sym_9748]] at ho'
        omega
      obtain ⟨Y', -, hY'⟩ := key e'.1
      have aux_sym_1247 := (aux_le_lem_2691 (Y := Y') ha').trans (hY' e'.2 b hb)
      have hr : ((aux_sym_9748 (aux_sym_7712 D ((C.S x).w d) ((C.S x).δ d) b) : ℤ) : ℝ) < 0 := by exact_mod_cast ho
      have := mul_neg_of_pos_of_neg hlen hr
      linarith
    · exact absurd (le_of_derivation_lem_85 hs hu hB C hN aux_sym_5944 h_step_26938 x d he b hb) (not_le.2 ho)
  exact max_le (hb u (by simp)) (hb (aux_sym_648 u) (by simp))

theorem eq_of_valuation_derivation_lem_202 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) : ∃ g, aux_sym_7712 D w δ b = w g := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun i => w (aux_sym_9590 w b i)
  unfold aux_sym_7712 aux_sym_9215
  refine ⟨aux_sym_9590 w b 0 * aux_sym_9590 w b 1 * aux_sym_3429 D δ (aux_sym_9590 w b)
    (if w (aux_sym_9590 w b 0) < w (aux_sym_9590 w b 1) then 1 / 7 else 0) ^ 4 / aux_sym_9590 w b j ^ 2, ?_⟩
  rw [map_div₀, map_pow]
  unfold aux_sym_4
  rw [hj]

theorem ne_zero_of_valuation_derivation_lem_14 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w w' : Valuation F Γ} (δ : F → F) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0)
    (hc : ∀ i j, w (b i) < w (b j) ↔ w' (b i) < w' (b j)) (h : aux_sym_7712 D w δ b ≠ 0) :
    aux_sym_7712 D w' δ b ≠ 0 := by
  have hs : aux_sym_9590 w b = aux_sym_9590 w' b := by unfold aux_sym_9590; simp only [hc 1 0, hc 3 2]
  obtain ⟨aux_sym_5270, e0⟩ : ∃ k, aux_sym_9590 w' b 0 = b k := ⟨_, rfl⟩
  obtain ⟨aux_sym_5336, e1⟩ : ∃ k, aux_sym_9590 w' b 1 = b k := ⟨_, rfl⟩
  unfold aux_sym_7712 aux_sym_9215 at h ⊢
  rw [hs, e0, e1] at h
  simp only [hc aux_sym_5270 aux_sym_5336] at h
  rw [e0, e1]
  refine div_ne_zero (fun h0 => h ?_) (pow_ne_zero _ ?_)
  · rw [map_eq_zero] at h0
    rw [h0, map_zero, zero_div]
  · unfold aux_sym_4
    refine (lt_of_lt_of_le ?_
      (Finset.le_sup (f := fun i => w' (aux_sym_9590 w' b i)) (Finset.mem_univ 0))).ne'
    simpa [e0, zero_lt_iff] using hb aux_sym_5270

theorem eq_of_derivation_lem_663 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hs : aux_sym_6426.aux_sym_9970 D u)
    (hu : auxDef_14074 K u fun _ e => e = 0 ∨ 7 ≤ e) {B : Set F} (hB : aux_sym_3174 D u ⊆ B)
    (C : AuxNs2334 D B fun δ _ => finsetDef_2 D δ u) {L Θ : Γ} (hN : ∀ x, auxDef_8484 u (C.S x) L Θ)
    (aux_sym_5944 : ∀ x, auxDef_7717 u (C.S x) Θ) (h_step_16762 : auxDef_10568) (h_step_52333 : auxDef_13485) (h_step_26938 : auxDef_13461)
    (e e' : Σ x, (C.S x).Dir) (he : C.Edge e e')
    (hx : ∀ y, aux_sym_6666 D (C.S y).aux_sym_6643 (C.S y).δ0 u ≤ aux_sym_6666 D (C.S e.1).aux_sym_6643 (C.S e.1).δ0 u)
    (hnm : ¬ AuxNs3684 u (C.S e.1)) :
    aux_sym_6666 D (C.S e'.1).aux_sym_6643 (C.S e'.1).δ0 u = aux_sym_6666 D (C.S e.1).aux_sym_6643 (C.S e.1).δ0 u := by
  obtain ⟨x, d⟩ := e
  obtain ⟨y, d'⟩ := e'
  dsimp only at hx hnm ⊢
  set M := aux_sym_6666 D (C.S x).aux_sym_6643 (C.S x).δ0 u with hM
  have hT := of_derivation_lem_216 hs hu hB C hN aux_sym_5944 h_step_16762 h_step_26938 x hx
  have h2 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).2 two_ne_zero
  have aux_sym_5848 : ∀ w : Valuation F Γ, w 2 ≠ 0 := fun w => (map_ne_zero w).2 h2
  have hΘ : Θ ≠ 0 := (hN x).2.2.1
  have h_step_16030 : (C.S x).aux_sym_6643 2 ^ 4 * Θ ^ 2 ≤ M := hT.1
  have aux_sym_7333 : M ≠ 0 := fun h0 => mul_ne_zero (pow_ne_zero 4 (aux_sym_5848 _)) (pow_ne_zero 2 hΘ)
    (le_antisymm (h0 ▸ h_step_16030) zero_le')
  have aux_sym_4616 : ∀ z : C.V, ∀ b, aux_sym_9748 (aux_sym_7712 D (C.S z).aux_sym_6643 (C.S z).δ0 b) = 0 := fun z b => by
    obtain ⟨g, hg⟩ := eq_of_valuation_derivation_lem_202 D (C.S z).aux_sym_6643 (C.S z).δ0 b
    rw [hg]
    exact (C.S z).aux_sym_4058 g
  obtain ⟨b, aux_sym_4348, hb⟩ : ∃ b ∈ [u, aux_sym_648 u], aux_sym_7712 D (C.S x).aux_sym_6643 (C.S x).δ0 b = M := by
    rcases max_choice (aux_sym_7712 D (C.S x).aux_sym_6643 (C.S x).δ0 u) (aux_sym_7712 D (C.S x).aux_sym_6643 (C.S x).δ0 (aux_sym_648 u))
      with h | h
    · exact ⟨u, by simp, by simp only [hM, aux_sym_6666]; exact h.symm⟩
    · exact ⟨aux_sym_648 u, by simp, by simp only [hM, aux_sym_6666]; exact h.symm⟩
  have hMod : aux_sym_9748 M = 0 := hb ▸ aux_sym_4616 x b
  have aux_sym_10493 := h_step_52333 K F D u hs (C.S x) L Θ (hN x) (aux_sym_5944 x) hT hnm b aux_sym_4348 hb d
  obtain ⟨len, -, hBe⟩ := lt_of_derivation_lem_43 hs C ⟨x, d⟩ ⟨y, d'⟩ he
  obtain ⟨h_step_15650, h_step_18928⟩ := hBe b aux_sym_4348
  dsimp only at h_step_15650 h_step_18928
  rw [aux_sym_10493, hMod] at h_step_15650 h_step_18928
  simp only [neg_zero, Int.cast_zero, mul_zero, sub_zero] at h_step_15650 h_step_18928
  obtain ⟨hδ, -, l, -, hg⟩ := C.edge ⟨x, d⟩ ⟨y, d'⟩ he
  have aux_sym_5513 : (C.S x).δ d = (C.S y).δ d' := hδ
  have hbu : ∀ i, ∃ k, b i = u k := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at aux_sym_4348
    rcases aux_sym_4348 with rfl | rfl
    · exact fun i => ⟨i, rfl⟩
    · intro i; fin_cases i
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
  have h_step_8747 : ∀ i, b i ≠ 0 := fun i => by
    obtain ⟨k, hk⟩ := hbu i
    rw [hk]
    exact hs.ne k
  have hmem : ∀ i j, b j / b i ∈ finsetDef_2 D ((C.S x).δ d) u := fun i j => by
    obtain ⟨k, hk⟩ := hbu i
    obtain ⟨k', hk'⟩ := hbu j
    rw [hk, hk']
    exact mem_of_list_lem_32 (by norm_num) (List.mem_append_left _ (mem_of_derivation_lem D _ u k'))
      (List.mem_append_left _ (mem_of_derivation_lem D _ u k)) (hs.ne k)
  have hcmp : ∀ i j, (C.S x).w d (b i) < (C.S x).w d (b j) ↔
      (C.S y).w d' (b i) < (C.S y).w d' (b j) := fun i j => by
    have := (hg _ (hmem i j)).2.2
    dsimp only at this
    rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa using h_step_8747 i)),
      div_le_one₀ (zero_lt_iff.2 (by simpa using h_step_8747 i))] at this
    rw [← not_le, ← not_le, this]
  have hne' : aux_sym_7712 D ((C.S y).w d') ((C.S y).δ d') b ≠ 0 := by
    rw [← aux_sym_5513]
    exact ne_zero_of_valuation_derivation_lem_14 D _ h_step_8747 hcmp (aux_sym_10493 ▸ aux_sym_7333)
  have h_step_1831 : (C.S y).aux_sym_6643 2 = (C.S x).aux_sym_6643 2 := by
    have h_step_15217 : (2 : F) ∈ finsetDef_2 D ((C.S x).δ d) u :=
      aux_mem_lem_1255 (by norm_num) (List.mem_append_left _ (by unfold aux_sym_6426.aux_sym_1281; simp))
    obtain ⟨-, aux_sym_7560, -⟩ := hg 2 h_step_15217
    dsimp only at aux_sym_7560
    have hc : ∀ z (aux_sym_4684 : (C.S z).Dir), aux_sym_9748 ((C.S z).w aux_sym_4684 2) = 0 := fun z aux_sym_4684 => by
      have := (C.S z).const aux_sym_4684 2
      rwa [map_ofNat] at this
    rw [hc] at aux_sym_7560
    simp only [Int.cast_zero, mul_zero, sub_zero] at aux_sym_7560
    apply aux_eq_lem_1849 (aux_sym_5848 _) (aux_sym_5848 _)
    · rw [← (C.S y).size d' 2, aux_sym_7560, (C.S x).size d 2]
    · rw [(C.S y).aux_sym_4058, (C.S x).aux_sym_4058]
  obtain ⟨-, Y, h_step_33655, h_step_38981, h_step_10406, h_step_24084⟩ := h_step_16762 K F D u hs (C.S y) L Θ (hN y) (aux_sym_5944 y)
  have h_step_9368 : Y < M := lt_of_lt_of_le h_step_10406 (max_le (hx y) (by rw [h_step_1831]; exact h_step_16030))
  have h_step_5897 : aux_sym_6360 Y < aux_sym_6360 M := by
    rcases (aux_sym_6745 h_step_33655 aux_sym_7333).1 h_step_9368 with h | ⟨-, h⟩
    · exact h
    · rw [hMod, h_step_38981] at h
      exact absurd h (lt_irrefl _)
  have h_step_21920 : max (aux_sym_7712 D ((C.S y).w d') ((C.S y).δ d') b) Y =
      aux_sym_7712 D ((C.S y).w d') ((C.S y).δ d') b :=
    max_eq_left ((aux_sym_6745 h_step_33655 hne').2 (.inl (h_step_18928 ▸ h_step_5897))).le
  have hy := h_step_24084 d' b aux_sym_4348
  rw [h_step_21920, h_step_18928] at hy
  have hy0 : Y < aux_sym_7712 D (C.S y).aux_sym_6643 (C.S y).δ0 b := by
    rcases lt_or_ge Y (aux_sym_7712 D (C.S y).aux_sym_6643 (C.S y).δ0 b) with h | hle
    · exact h
    rw [max_eq_right hle] at hy
    linarith
  rw [max_eq_left hy0.le] at hy
  have heq : aux_sym_7712 D (C.S y).aux_sym_6643 (C.S y).δ0 b = M :=
    aux_eq_lem_1849 (zero_le'.trans_lt hy0).ne' aux_sym_7333 hy.symm (by rw [aux_sym_4616, hMod])
  refine le_antisymm (hx y) ?_
  rw [← heq]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at aux_sym_4348
  rcases aux_sym_4348 with h | h <;> rw [h] <;> unfold aux_sym_6666
  exacts [le_max_left _ _, le_max_right _ _]

theorem le_of_derivation_lem_117 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : aux_sym_6426.aux_sym_9970 D u) (hu : auxDef_14074 K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {B : Set F} (hB : aux_sym_3174 D u ⊆ B) (C : AuxNs2334 D B fun δ _ => finsetDef_2 D δ u) {L Θ : Γ}
    (hN : ∀ x, auxDef_8484 u (C.S x) L Θ) (aux_sym_5944 : ∀ x, auxDef_7717 u (C.S x) Θ) (h_step_16762 : auxDef_10568) (h_step_52333 : auxDef_13485) (h_step_26938 :
        auxDef_13461) :
    ∃ x, AuxNs3684 u (C.S x) ∧ ∀ y, aux_sym_6666 D (C.S y).aux_sym_6643 (C.S y).δ0 u ≤ aux_sym_6666 D (C.S x).aux_sym_6643 (C.S x).δ0 u := by
  have := C.finite
  obtain ⟨x0, -, hx0⟩ := Set.exists_max_image (Set.univ : Set C.V)
    (fun y => aux_sym_6666 D (C.S y).aux_sym_6643 (C.S y).δ0 u) Set.finite_univ ⟨C.root, trivial⟩
  by_contra aux_sym_8036
  simp only [not_exists, not_and, not_forall, not_le] at aux_sym_8036
  have step : ∀ e e', C.Edge e e' →
      aux_sym_6666 D (C.S e.1).aux_sym_6643 (C.S e.1).δ0 u = aux_sym_6666 D (C.S x0).aux_sym_6643 (C.S x0).δ0 u →
      aux_sym_6666 D (C.S e'.1).aux_sym_6643 (C.S e'.1).δ0 u = aux_sym_6666 D (C.S x0).aux_sym_6643 (C.S x0).δ0 u := by
    intro e e' he h
    have hx : ∀ y, aux_sym_6666 D (C.S y).aux_sym_6643 (C.S y).δ0 u ≤ aux_sym_6666 D (C.S e.1).aux_sym_6643 (C.S e.1).δ0 u :=
      fun y => h ▸ hx0 y trivial
    have hnm : ¬ AuxNs3684 u (C.S e.1) := fun hm => by
      obtain ⟨y, hy⟩ := aux_sym_8036 _ hm
      exact absurd (hx y) (not_le.2 hy)
    rw [eq_of_derivation_lem_663 hs hu hB C hN aux_sym_5944 h_step_16762 h_step_52333 h_step_26938 e e' he hx hnm, h]
  obtain ⟨aux_sym_8863, hm⟩ := exists_of_derivation_lem_4 hs hB C
  have aux_sym_3246 := aux_lem_26346 C (fun y => aux_sym_6666 D (C.S y).aux_sym_6643 (C.S y).δ0 u =
    aux_sym_6666 D (C.S x0).aux_sym_6643 (C.S x0).δ0 u) step rfl aux_sym_8863
  obtain ⟨y, hy⟩ := aux_sym_8036 aux_sym_8863 hm
  exact absurd (aux_sym_3246 ▸ hx0 y trivial) (not_le.2 hy)

theorem aux_eq_lem_8903 {F : Type} {u b : Fin 4 → F} (hb : b ∈ [u, aux_sym_648 u]) (i : Fin 4) :
    (∃ k, b i = u k) ∧ ∃ k, u i = b k := by
  rcases List.mem_cons.1 hb with rfl | h
  · exact ⟨⟨i, rfl⟩, ⟨i, rfl⟩⟩
  · rw [List.mem_singleton.1 h]
    fin_cases i
    exacts [⟨⟨2, rfl⟩, ⟨2, rfl⟩⟩, ⟨⟨3, rfl⟩, ⟨3, rfl⟩⟩, ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩, ⟨⟨1, rfl⟩, ⟨1, rfl⟩⟩]

theorem eq_of_valuation_sum_lem_3 {F : Type} [Field F] {u b : Fin 4 → F} (hsum : ∑ i, u i = 0)
    (hb : b ∈ [u, aux_sym_648 u]) (w : Valuation F Γ) :
    w (b 0 + b 1) = w (u 0 + u 1) ∧ w (b 2 + b 3) = w (u 0 + u 1) := by
  rw [Fin.sum_univ_four] at hsum
  have e : w (u 2 + u 3) = w (u 0 + u 1) := by
    rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum, Valuation.map_neg]
  rcases List.mem_cons.1 hb with rfl | h
  · exact ⟨rfl, e⟩
  · rw [List.mem_singleton.1 h]; exact ⟨e, rfl⟩

theorem lt_of_valuation_lem_96 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (N : Γ)
    (hle : ∀ i, w (a i) ≤ N) (hex : ∃ i, w (a i) = N) (aux_sym_3145 : w (a 0 + a 1) < N)
    (h23 : w (a 2 + a 3) < N) (h : w (a 0) < N ∨ w (a 1) < N) :
    w (a 0) < N ∧ w (a 1) < N ∧ w (a 2) = N ∧ w (a 3) = N := by
  have h0 : w (a 0) < N ∧ w (a 1) < N := by
    rcases h with h | h
    · refine ⟨h, lt_of_le_of_ne (hle 1) fun e => ?_⟩
      have := Valuation.map_add_eq_of_lt_right w (show w (a 0) < w (a 1) by rw [e]; exact h)
      exact absurd aux_sym_3145 (by rw [this, e]; exact lt_irrefl _)
    · refine ⟨lt_of_le_of_ne (hle 0) fun e => ?_, h⟩
      have := Valuation.map_add_eq_of_lt_left w (show w (a 1) < w (a 0) by rw [e]; exact h)
      exact absurd aux_sym_3145 (by rw [this, e]; exact lt_irrefl _)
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

theorem lt_of_valuation_sum_lem_3 {F : Type} [Field F] (w : Valuation F Γ) {u b : Fin 4 → F}
    (hsum : ∑ i, u i = 0) (hb : b ∈ [u, aux_sym_648 u]) (aux_sym_3145 : w (u 0 + u 1) < aux_sym_4 w u)
    (h : w (b 0) < aux_sym_4 w u ∨ w (b 1) < aux_sym_4 w u) :
    w (b 0) < aux_sym_4 w u ∧ w (b 1) < aux_sym_4 w u ∧ w (b 2) = aux_sym_4 w u ∧ w (b 3) = aux_sym_4 w u := by
  have hle : ∀ i, w (u i) ≤ aux_sym_4 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (u i)
  obtain ⟨aux_sym_3078, h_step_53994⟩ := eq_of_valuation_sum_lem_3 hsum hb w
  obtain ⟨k, hk⟩ := (aux_eq_lem_8903 hb j).2
  exact lt_of_valuation_lem_96 w b _
    (fun i => by obtain ⟨l, hl⟩ := (aux_eq_lem_8903 hb i).1; rw [hl]; exact hle l)
    ⟨k, by rw [← hk]; exact hj.symm⟩ (by rw [aux_sym_3078]; exact aux_sym_3145) (by rw [h_step_53994]; exact aux_sym_3145) h

theorem of_derivation_lem_274 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hs : aux_sym_6426.aux_sym_9970 D u) (S : aux_sym_348 2 K F D) (aux_sym_3145 : S.aux_sym_6643 (u 0 + u 1) < aux_sym_4 S.aux_sym_6643 u)
    (h : (S.aux_sym_6643 (u 0) < aux_sym_4 S.aux_sym_6643 u ∧ S.aux_sym_6643 (u 1) < aux_sym_4 S.aux_sym_6643 u) ∨
      (S.aux_sym_6643 (u 2) < aux_sym_4 S.aux_sym_6643 u ∧ S.aux_sym_6643 (u 3) < aux_sym_4 S.aux_sym_6643 u)) : ¬ AuxNs3684 u S := by
  rintro ⟨i, j, hi, hj⟩
  have hsum := hs.eq
  rw [Fin.sum_univ_four] at hsum
  have h23 : S.aux_sym_6643 (u 2 + u 3) < aux_sym_4 S.aux_sym_6643 u := by
    rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum, Valuation.map_neg]; exact aux_sym_3145
  have h_step_42554 : S.aux_sym_6643 (u 1 + u 0) < aux_sym_4 S.aux_sym_6643 u := by rw [add_comm]; exact aux_sym_3145
  have h32 : S.aux_sym_6643 (u 3 + u 2) < aux_sym_4 S.aux_sym_6643 u := by rw [add_comm]; exact h23
  have aux_sym_8036 : ∀ k, u k ≠ 0 := hs.ne
  have pos : 0 < S.aux_sym_6643 (u i) := zero_lt_iff.2 ((map_ne_zero S.aux_sym_6643).2 (aux_sym_8036 i))
  have no : S.aux_sym_6643 (u i) < aux_sym_4 S.aux_sym_6643 u → False := fun c => (ne_of_lt c) hi
  have c0 : S.aux_sym_6643 (u j) < aux_sym_4 S.aux_sym_6643 u → False := fun c => hj 0 (by
    rw [map_zero, sub_zero, map_div₀, div_lt_one₀ pos, hi]; exact c)
  have c1 : j = i → False := fun c => hj 1 (by
    rw [c, div_self (aux_sym_8036 i), map_one, sub_self, map_zero]; exact zero_lt_one)
  have c2 : S.aux_sym_6643 (u j + u i) < aux_sym_4 S.aux_sym_6643 u → False := fun c => hj (-1) (by
    rw [map_neg, map_one, sub_neg_eq_add, div_add_one (aux_sym_8036 i), map_div₀, div_lt_one₀ pos, hi]
    exact c)
  rcases h with ⟨aux_sym_7933, l1⟩ | ⟨aux_sym_1247, aux_sym_2187⟩
  · fin_cases i <;> fin_cases j <;>
      first
        | exact c1 rfl
        | exact no aux_sym_7933
        | exact no l1
        | exact c0 aux_sym_7933
        | exact c0 l1
        | exact c2 h23
        | exact c2 h32
  · fin_cases i <;> fin_cases j <;>
      first
        | exact c1 rfl
        | exact no aux_sym_1247
        | exact no aux_sym_2187
        | exact c0 aux_sym_1247
        | exact c0 aux_sym_2187
        | exact c2 aux_sym_3145
        | exact c2 h_step_42554

theorem eq_of_derivation_lem_701 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hs : aux_sym_6426.aux_sym_9970 D u) (S : aux_sym_348 2 K F D) (aux_sym_3145 : S.aux_sym_6643 (u 0 + u 1) < aux_sym_4 S.aux_sym_6643 u)
    (hM : AuxNs3684 u S) (k : Fin 4) : S.aux_sym_6643 (u k) = aux_sym_4 S.aux_sym_6643 u := by
  have hle : ∀ i, S.aux_sym_6643 (u i) ≤ aux_sym_4 S.aux_sym_6643 u := fun i =>
    Finset.le_sup (f := fun i => S.aux_sym_6643 (u i)) (Finset.mem_univ i)
  have hu : u ∈ [u, aux_sym_648 u] := List.mem_cons_self ..
  have ha : aux_sym_648 u ∈ [u, aux_sym_648 u] := List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)
  by_contra hk
  have lt := lt_of_le_of_ne (hle k) hk
  apply of_derivation_lem_274 hs S aux_sym_3145 _ hM
  fin_cases k
  · have r := lt_of_valuation_sum_lem_3 S.aux_sym_6643 hs.eq hu aux_sym_3145 (.inl lt); exact .inl ⟨r.1, r.2.1⟩
  · have r := lt_of_valuation_sum_lem_3 S.aux_sym_6643 hs.eq hu aux_sym_3145 (.inr lt); exact .inl ⟨r.1, r.2.1⟩
  · have r := lt_of_valuation_sum_lem_3 S.aux_sym_6643 hs.eq ha aux_sym_3145 (.inl lt); exact .inr ⟨r.1, r.2.1⟩
  · have r := lt_of_valuation_sum_lem_3 S.aux_sym_6643 hs.eq ha aux_sym_3145 (.inr lt); exact .inr ⟨r.1, r.2.1⟩

theorem eq_of_derivation_lem_270 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hs : aux_sym_6426.aux_sym_9970 D u) (S : aux_sym_348 2 K F D) (aux_sym_3145 : S.aux_sym_6643 (u 0 + u 1) < aux_sym_4 S.aux_sym_6643 u)
    {b : Fin 4 → F} (hb : b ∈ [u, aux_sym_648 u]) (hlt : S.aux_sym_6643 (b 1) < S.aux_sym_6643 (b 3)) :
    ¬ AuxNs3684 u S ∧ S.aux_sym_6643 (b 2) = S.aux_sym_6643 (b 3) := by
  have h_step_38850 : S.aux_sym_6643 (b 3) ≤ aux_sym_4 S.aux_sym_6643 u := by
    obtain ⟨l, hl⟩ := (aux_eq_lem_8903 hb 3).1
    rw [hl]; exact Finset.le_sup (f := fun i => S.aux_sym_6643 (u i)) (Finset.mem_univ l)
  obtain ⟨aux_sym_6612, r1, r2, aux_sym_1252⟩ :=
    lt_of_valuation_sum_lem_3 S.aux_sym_6643 hs.eq hb aux_sym_3145 (.inr (lt_of_lt_of_le hlt h_step_38850))
  refine ⟨of_derivation_lem_274 hs S aux_sym_3145 ?_, r2.trans aux_sym_1252.symm⟩
  rcases List.mem_cons.1 hb with rfl | h
  · exact .inl ⟨aux_sym_6612, r1⟩
  · rw [List.mem_singleton.1 h] at aux_sym_6612 r1; exact .inr ⟨aux_sym_6612, r1⟩

theorem eq_zero_of_derivation_lem_19 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (δ : F → F) (a : Fin 4 → F) : aux_sym_9748 (aux_sym_9215 D S.aux_sym_6643 δ a) = 0 := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => S.aux_sym_6643 (a i)
  unfold aux_sym_9215
  rw [show aux_sym_4 S.aux_sym_6643 a = S.aux_sym_6643 (a k) from hk, ← map_pow, ← map_div₀]
  exact S.aux_sym_4058 _

theorem eq_zero_of_derivation_lem_20 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (δ : F → F) (u : Fin 4 → F) : aux_sym_9748 (aux_sym_6666 D S.aux_sym_6643 δ u) = 0 := by
  unfold aux_sym_6666 aux_sym_7712
  rcases max_choice (aux_sym_9215 D S.aux_sym_6643 δ (aux_sym_9590 S.aux_sym_6643 u)) (aux_sym_9215 D S.aux_sym_6643 δ (aux_sym_9590 S.aux_sym_6643 (aux_sym_648 u))) with h | h <;>
    rw [h] <;> exact eq_zero_of_derivation_lem_19 S δ _

theorem le_of_valuation_derivation_lem_58 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) {u b : Fin 4 → F} (hb : b ∈ [u, aux_sym_648 u]) :
    aux_sym_7712 D w δ b ≤ aux_sym_6666 D w δ u := by
  rcases List.mem_cons.1 hb with rfl | h
  · exact le_max_left _ _
  · rw [List.mem_singleton.1 h]; exact le_max_right _ _

theorem eq_of_derivation_lem_657 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) : S.w d 2 = S.aux_sym_6643 2 := by
  have h2 : (2 : F) = algebraMap K F 2 := (map_ofNat _ 2).symm
  have aux_sym_8036 : (2 : F) ≠ 0 := by
    rw [h2]; exact (map_ne_zero_iff _ (algebraMap K F).injective).2 two_ne_zero
  refine aux_eq_lem_1849 ((map_ne_zero _).2 aux_sym_8036) ((map_ne_zero _).2 aux_sym_8036) (S.size d 2) ?_
  rw [S.aux_sym_4058, h2]; exact S.const d 2

theorem eq_of_valuation_lem_427 {F : Type} [Field F] (w : Valuation F Γ) {a c : F} (ha : a ≠ 0)
    (hc : c ≠ 0) : aux_sym_9748 (w (a / c)) = aux_sym_9748 (w a) - aux_sym_9748 (w c) := by
  have h := aux_lem_10337 (a := w (a / c)) (b := w c) ((map_ne_zero _).2 (div_ne_zero ha hc))
    ((map_ne_zero _).2 hc)
  rw [← map_mul, div_mul_cancel₀ a hc] at h
  omega

theorem mem_of_derivation_lem_48 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (k l : Fin 4) : u k / u l ∈ finsetDef_2 D δ u :=
  mem_of_list_lem_32 (by norm_num) (List.mem_append_left _ (mem_of_derivation_lem D δ u k))
    (List.mem_append_left _ (mem_of_derivation_lem D δ u l)) (hu l)

theorem iff_of_derivation_lem_16 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} {B : Set F} (C : AuxNs2334 D B fun δ _ => finsetDef_2 D δ u) (hu : ∀ i, u i ≠ 0)
    {e e' : Σ x, (C.S x).Dir} (he : C.Edge e e') (k l : Fin 4) :
    ((C.S e.1).w e.2 (u k) < (C.S e.1).w e.2 (u l) ↔
      (C.S e'.1).w e'.2 (u k) < (C.S e'.1).w e'.2 (u l)) := by
  obtain ⟨-, -, len, -, h⟩ := C.edge e e' he
  have := (h _ (mem_of_derivation_lem_48 D _ hu l k)).2.2
  have p : ∀ v : Valuation F Γ, 0 < v (u k) := fun v => zero_lt_iff.2 ((map_ne_zero v).2 (hu k))
  rw [map_div₀, map_div₀, div_le_one₀ (p _), div_le_one₀ (p _)] at this
  rw [← not_le, ← not_le, this]

theorem eq_of_valuation_lem_348 {F : Type} [Field F] (w w' : Valuation F Γ) (b : Fin 4 → F)
    (h : ∀ i j, (w (b i) < w (b j) ↔ w' (b i) < w' (b j))) : aux_sym_9590 w b = aux_sym_9590 w' b := by
  unfold aux_sym_9590; simp only [h 1 0, h 3 2]

theorem lt_of_valuation_lem_21 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    aux_sym_9590 w b 0 = (if w (b 1) < w (b 0) then b 1 else b 0) ∧
    aux_sym_9590 w b 1 = (if w (b 1) < w (b 0) then b 0 else b 1) ∧
    aux_sym_9590 w b 3 = (if w (b 3) < w (b 2) then b 2 else b 3) := by
  unfold aux_sym_9590
  split_ifs <;> simp [Equiv.swap_apply_def]

theorem eq_of_valuation_lem_134 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    aux_sym_9590 w (aux_sym_648 u) = aux_sym_648 (aux_sym_9590 w u) := by
  funext i
  by_cases h1 : w (u 1) < w (u 0) <;> by_cases h2 : w (u 3) < w (u 2) <;>
    fin_cases i <;> simp [aux_sym_9590, aux_sym_648, h1, h2, Equiv.swap_apply_def]

theorem aux_ne_zero_lem_960 (K : Type) {F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  rw [show (2 : F) = algebraMap K F 2 from (map_ofNat _ 2).symm]
  exact (map_ne_zero_iff _ (algebraMap K F).injective).2 two_ne_zero

theorem eq_of_derivation_lem_728 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {B : Set F} (C : AuxNs2334 D B fun δ _ => finsetDef_2 D δ u)
    {e e' : Σ x, (C.S x).Dir} (he : C.Edge e e') : (C.S e'.1).aux_sym_6643 2 = (C.S e.1).aux_sym_6643 2 := by
  obtain ⟨-, -, len, -, h⟩ := C.edge e e' he
  have h2 := (h 2 (aux_mem_lem_1255 (by norm_num) (List.mem_append_left _
      (by unfold aux_sym_6426.aux_sym_1281; simp)))).2.1
  have o : ∀ (S : aux_sym_348 2 K F D) d, aux_sym_9748 (S.w d 2) = 0 := fun S d => by
    rw [eq_of_derivation_lem_657]; exact S.aux_sym_4058 2
  have n : ∀ (S : aux_sym_348 2 K F D) d, S.w d 2 ≠ 0 := fun S d =>
    (map_ne_zero _).2 (aux_ne_zero_lem_960 K)
  rw [← eq_of_derivation_lem_657 (C.S e'.1) e'.2, ← eq_of_derivation_lem_657 (C.S e.1) e.2]
  exact aux_eq_lem_1849 (n _ _) (n _ _) (by rw [h2, o]; simp) (by rw [o, o])

theorem ne_zero_of_valuation_derivation_lem_26 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w w' : Valuation F Γ) (δ : F → F) {u b : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (h_step_36039 : ∀ i, ∃ k, b i = u k) (hcmp : ∀ k l, (w (u k) < w (u l) ↔ w' (u k) < w' (u l)))
    (h : aux_sym_7712 D w δ b ≠ 0) : aux_sym_7712 D w' δ b ≠ 0 := by
  have hb' : ∀ i j, (w (b i) < w (b j) ↔ w' (b i) < w' (b j)) := fun i j => by
    obtain ⟨k, hk⟩ := h_step_36039 i; obtain ⟨l, hl⟩ := h_step_36039 j; rw [hk, hl]; exact hcmp k l
  have h_step_52434 : ∀ i, ∃ k, aux_sym_9590 w' b i = u k := fun i => by unfold aux_sym_9590; exact h_step_36039 _
  have ha' : ∀ i j, (w (aux_sym_9590 w' b i) < w (aux_sym_9590 w' b j) ↔ w' (aux_sym_9590 w' b i) < w' (aux_sym_9590 w' b j)) :=
    fun i j => by
      obtain ⟨k, hk⟩ := h_step_52434 i; obtain ⟨l, hl⟩ := h_step_52434 j; rw [hk, hl]; exact hcmp k l
  have ha0 : ∀ i, aux_sym_9590 w' b i ≠ 0 := fun i => by obtain ⟨k, hk⟩ := h_step_52434 i; rw [hk]; exact hu k
  unfold aux_sym_7712 aux_sym_9215 at h ⊢
  rw [eq_of_valuation_lem_348 w w' b hb'] at h
  simp only [ha' 0 1] at h
  refine div_ne_zero ((map_ne_zero w').2 fun c => h ?_) (pow_ne_zero _ ?_)
  · rw [c, map_zero, zero_div]
  · exact (lt_of_lt_of_le (zero_lt_iff.2 ((map_ne_zero w').2 (ha0 0)))
      (Finset.le_sup (f := fun i => w' (aux_sym_9590 w' b i)) (Finset.mem_univ 0))).ne'

theorem eq_of_derivation_lem_218 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hs : aux_sym_6426.aux_sym_9970 D u) (h_step_16762 : auxDef_10568) {L Θ :
        Γ}
    (S : aux_sym_348 2 K F D) (hN : auxDef_8484 u S L Θ) (aux_sym_5944 : auxDef_7717 u S Θ) {M : Γ} (aux_sym_7333 : M ≠ 0)
    (hMod : aux_sym_9748 M = 0) (h_step_16030 : S.aux_sym_6643 2 ^ 4 * Θ ^ 2 ≤ M) (h_step_17688 : aux_sym_6666 D S.aux_sym_6643 S.δ0 u ≤ M)
    {b : Fin 4 → F} (hb : b ∈ [u, aux_sym_648 u]) (d : S.Dir) (hd : aux_sym_7712 D (S.w d) (S.δ d) b = M) :
    aux_sym_7712 D S.aux_sym_6643 S.δ0 b = M := by
  obtain ⟨-, Y, h_step_33655, h_step_38981, h_step_10406, h_step_24084⟩ := h_step_16762 K F D u hs S L Θ hN aux_sym_5944
  have h_step_9368 : Y < M := lt_of_lt_of_le h_step_10406 (max_le h_step_17688 h_step_16030)
  have h_step_5897 : aux_sym_6360 Y < aux_sym_6360 M := by
    rcases (aux_sym_6745 h_step_33655 aux_sym_7333).1 h_step_9368 with h | h
    · exact h
    · rw [hMod, h_step_38981] at h; exact absurd h.2 (lt_irrefl _)
  have e := h_step_24084 d b hb
  rw [hd, max_eq_left h_step_9368.le] at e
  have hz : aux_sym_9748 (aux_sym_7712 D S.aux_sym_6643 S.δ0 b) = 0 := eq_zero_of_derivation_lem_19 S S.δ0 _
  rcases le_or_gt (aux_sym_7712 D S.aux_sym_6643 S.δ0 b) Y with c | c
  · rw [max_eq_right c] at e; linarith
  · rw [max_eq_left c.le] at e
    exact aux_eq_lem_1849 (lt_of_le_of_lt zero_le c).ne' aux_sym_7333 e.symm (by rw [hz, hMod])

theorem ne_zero_of_derivation_lem_33 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hs : aux_sym_6426.aux_sym_9970 D u)
    (hu : auxDef_14074 K u fun _ e => e = 0 ∨ 7 ≤ e) {L Θ : Γ} (h_step_26938 : auxDef_13461) (S : aux_sym_348 2 K F D)
    (hN : auxDef_8484 u S L Θ) (d : S.Dir) (q : F → F) (aux_sym_9899 : valuationDef_23 S q (finsetDef_2 D (S.δ d) u) d)
    {b : Fin 4 → F} (hb : b ∈ [u, aux_sym_648 u]) (hpos : 0 < aux_sym_9748 (S.w d (b 1 / b 3)))
    (hlg : aux_sym_6360 (S.w d (b 2)) = aux_sym_6360 (S.w d (b 3))) :
    aux_sym_9748 (S.w d (aux_sym_9590 (S.w d) b 0 / aux_sym_9590 (S.w d) b 1)) ≠ 0 := by
  have aux_sym_989 : ∀ i, b i ≠ 0 := fun i => by
    obtain ⟨k, hk⟩ := (aux_eq_lem_8903 hb i).1; rw [hk]; exact hs.ne k
  have hmem : aux_sym_9590 (S.w d) b ∈ [aux_sym_9590 (S.w d) u, aux_sym_648 (aux_sym_9590 (S.w d) u)] := by
    rcases List.mem_cons.1 hb with rfl | h
    · exact List.mem_cons_self ..
    · rw [List.mem_singleton.1 h, eq_of_valuation_lem_134]
      exact List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)
  have h13 := ((h_step_26938 K F D u hs S L Θ hN hu d q aux_sym_9899) _ hmem).1
  obtain ⟨v0, v1, v3⟩ := lt_of_valuation_lem_21 (S.w d) b
  rw [v1, v3] at h13
  rw [v0, v1]
  have aux_sym_2337 : aux_sym_9748 (S.w d (if S.w d (b 3) < S.w d (b 2) then b 2 else b 3)) ≤ aux_sym_9748 (S.w d (b 3)) := by
    split_ifs with h
    · rcases (aux_sym_6745 ((map_ne_zero _).2 (aux_sym_989 3)) ((map_ne_zero _).2 (aux_sym_989 2))).1 h with h' | h'
      · exact absurd hlg (ne_of_gt h')
      · exact h'.2.le
    · exact le_refl _
  have aux_sym_1186 : (if S.w d (b 3) < S.w d (b 2) then b 2 else b 3) ≠ 0 := by
    split_ifs <;> exact aux_sym_989 _
  generalize hc3 : (if S.w d (b 3) < S.w d (b 2) then b 2 else b 3) = aux_sym_10146 at h13 aux_sym_2337 aux_sym_1186
  rw [eq_of_valuation_lem_427 _ (aux_sym_989 1) (aux_sym_989 3)] at hpos
  by_cases aux_sym_3145 : S.w d (b 1) < S.w d (b 0)
  · rw [if_pos aux_sym_3145, if_pos aux_sym_3145, eq_of_valuation_lem_427 _ (aux_sym_989 1) (aux_sym_989 0)]
    rw [if_pos aux_sym_3145, eq_of_valuation_lem_427 _ (aux_sym_989 0) aux_sym_1186] at h13
    omega
  · rw [if_neg aux_sym_3145, eq_of_valuation_lem_427 _ (aux_sym_989 1) aux_sym_1186] at h13
    omega

theorem ne_zero_of_derivation_lem_20 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : aux_sym_6426.aux_sym_9970 D u) (hu : auxDef_14074 K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {B : Set F} (hB : aux_sym_3174 D u ⊆ B) (C : AuxNs2334 D B fun δ _ => finsetDef_2 D δ u) {L Θ : Γ}
    (hN : ∀ x, auxDef_8484 u (C.S x) L Θ) (aux_sym_5944 : ∀ x, auxDef_7717 u (C.S x) Θ) (h_step_16762 : auxDef_10568) (h_step_52333 : auxDef_13485) (h_step_26938 :
        auxDef_13461) (x : C.V) (hM : AuxNs3684 u (C.S x))
    (hx : ∀ y, aux_sym_6666 D (C.S y).aux_sym_6643 (C.S y).δ0 u ≤ aux_sym_6666 D (C.S x).aux_sym_6643 (C.S x).δ0 u) (b : Fin 4 → F) (hb : b
        ∈ [u, aux_sym_648 u]) (d : (C.S x).Dir)
    (hlt : (C.S x).w d (b 1) < (C.S x).w d (b 3)) (hya : aux_sym_7712 D ((C.S x).w d) ((C.S x).δ d) b = aux_sym_6666 D
        (C.S x).aux_sym_6643 (C.S x).δ0 u) :
    ∃ (y : C.V) (d' : (C.S y).Dir), valuationDef_23 (C.S y) (C.q y d') (finsetDef_2 D ((C.S y).δ d') u) d' ∧
      (¬ ∃ e', C.Edge ⟨y, d'⟩ e') ∧
      aux_sym_7712 D ((C.S y).w d') ((C.S y).δ d') b = aux_sym_6666 D (C.S x).aux_sym_6643 (C.S x).δ0 u ∧
      (C.S y).w d' 2 ^ 4 * Θ ^ 2 ≤ aux_sym_7712 D ((C.S y).w d') ((C.S y).δ d') b ∧ aux_sym_9748 (aux_sym_7712 D ((C.S y).w d')
          ((C.S y).δ d') b) = 0 ∧
      aux_sym_9748 ((C.S y).w d' (aux_sym_9590 ((C.S y).w d') b 0 / aux_sym_9590 ((C.S y).w d') b 1)) ≠ 0 := by
  have hfin := C.finite
  have hu0 : ∀ i, u i ≠ 0 := hs.ne
  have h_step_36039 := aux_eq_lem_8903 hb
  have aux_sym_989 : ∀ i, b i ≠ 0 := fun i => by obtain ⟨k, hk⟩ := (h_step_36039 i).1; rw [hk]; exact hu0 k
  have hg : ∀ δ, b 1 / b 3 ∈ finsetDef_2 D δ u := fun δ => by
    obtain ⟨k, hk⟩ := (h_step_36039 1).1; obtain ⟨l, hl⟩ := (h_step_36039 3).1
    rw [hk, hl]; exact mem_of_derivation_lem_48 D δ hu0 k l
  have hgne : b 1 / b 3 ≠ 0 := div_ne_zero (aux_sym_989 1) (aux_sym_989 3)
  have h_step_17529 : ∀ y, (C.S y).aux_sym_6643 (u 0 + u 1) < aux_sym_4 (C.S y).aux_sym_6643 u := fun y => (hN y).2.2.2.2.2.1.2.1
  have h_step_17829 := of_derivation_lem_216 hs hu hB C hN aux_sym_5944 h_step_16762 h_step_26938 x hx
  set M := aux_sym_6666 D (C.S x).aux_sym_6643 (C.S x).δ0 u with h_step_20107
  have h_step_2832 : (C.S x).aux_sym_6643 2 ^ 4 * Θ ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ ((map_ne_zero _).2 (aux_ne_zero_lem_960 K)))
      (pow_ne_zero _ (hN x).2.2.1)
  have aux_sym_7333 : M ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.2 h_step_2832) h_step_17829.1).ne'
  have hMod : aux_sym_9748 M = 0 := eq_zero_of_derivation_lem_20 _ _ _
  have hTop : ∀ y, aux_sym_6666 D (C.S y).aux_sym_6643 (C.S y).δ0 u = M → auxDef_10785 u (C.S y) Θ := fun y hy =>
    of_derivation_lem_216 hs hu hB C hN aux_sym_5944 h_step_16762 h_step_26938 y (fun z => (hx z).trans hy.ge)
  have key : ∀ n : ℕ, ∀ (y : C.V) (e : (C.S y).Dir),
      {z | aux_sym_6360 ((C.S z).aux_sym_6643 (b 1 / b 3)) < aux_sym_6360 ((C.S y).aux_sym_6643 (b 1 / b 3))}.ncard < n →
      aux_sym_6666 D (C.S y).aux_sym_6643 (C.S y).δ0 u = M → aux_sym_6360 ((C.S y).aux_sym_6643 (b 2)) = aux_sym_6360 ((C.S y).aux_sym_6643 (b 3)) →
      aux_sym_7712 D ((C.S y).w e) ((C.S y).δ e) b = M → 0 < aux_sym_9748 ((C.S y).w e (b 1 / b 3)) →
      aux_sym_6360 ((C.S y).aux_sym_6643 (b 1 / b 3)) ≤ 0 →
      ∃ (y : C.V) (d' : (C.S y).Dir), valuationDef_23 (C.S y) (C.q y d') (finsetDef_2 D ((C.S y).δ d') u) d' ∧
      (¬ ∃ e', C.Edge ⟨y, d'⟩ e') ∧
        aux_sym_7712 D ((C.S y).w d') ((C.S y).δ d') b = M ∧
        (C.S y).w d' 2 ^ 4 * Θ ^ 2 ≤ aux_sym_7712 D ((C.S y).w d') ((C.S y).δ d') b ∧
        aux_sym_9748 (aux_sym_7712 D ((C.S y).w d') ((C.S y).δ d') b) = 0 ∧
        aux_sym_9748 ((C.S y).w d' (aux_sym_9590 ((C.S y).w d') b 0 / aux_sym_9590 ((C.S y).w d') b 1)) ≠ 0 := by
    intro n
    induction n with
    | zero => intro y e hn; exact absurd hn (Nat.not_lt_zero _)
    | succ n ih =>
      intro y e hn h_step_17688 hlg hya hpos hP
      rcases Classical.em (∃ e', C.Edge ⟨y, e⟩ e') with ⟨⟨y', d'⟩, he⟩ | h_step_23960
      ·
        obtain ⟨hδ, -, len, hlen, hT⟩ := C.edge _ _ he
        obtain ⟨h_step_15650, h_step_18928, -⟩ := hT _ (hg _)
        dsimp only at hδ h_step_15650 h_step_18928
        have h_step_51103 : (0 : ℝ) < aux_sym_9748 ((C.S y).w e (b 1 / b 3)) := by exact_mod_cast hpos
        have hlt : aux_sym_6360 ((C.S y').aux_sym_6643 (b 1 / b 3)) < aux_sym_6360 ((C.S y).aux_sym_6643 (b 1 / b 3)) := by
          rw [← (C.S y').size d', ← (C.S y).size e, h_step_18928]
          have := mul_pos hlen h_step_51103
          linarith
        have h_step_13577 : (C.S y').aux_sym_6643 (b 1 / b 3) < 1 :=
          (aux_sym_6745 ((map_ne_zero _).2 hgne) one_ne_zero).2 (.inl (by rw [aux_sym_1385]; linarith))
        rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (aux_sym_989 3)))] at h_step_13577
        obtain ⟨h_step_50800, h23⟩ := eq_of_derivation_lem_270 hs (C.S y') (h_step_17529 y') hb h_step_13577
        have h_step_14943 : aux_sym_7712 D ((C.S y').w d') ((C.S y').δ d') b = M := by
          obtain ⟨len', -, hB'⟩ := lt_of_derivation_lem_43 hs C ⟨y, e⟩ ⟨y', d'⟩ he
          obtain ⟨aux_sym_9003, l1⟩ := hB' b hb
          dsimp only at aux_sym_9003 l1
          rw [hya] at aux_sym_9003 l1
          have ne : aux_sym_7712 D ((C.S y').w d') ((C.S y').δ d') b ≠ 0 := by
            rw [← hδ]
            exact ne_zero_of_valuation_derivation_lem_26 D _ _ _ hu0 (fun i => (h_step_36039 i).1)
              (fun k l => iff_of_derivation_lem_16 C hu0 he k l) (by rw [hya]; exact aux_sym_7333)
          exact aux_eq_lem_1849 ne aux_sym_7333 (by rw [l1, hMod]; simp) (by rw [aux_sym_9003, hMod]; simp)
        have h_step_53500 : (C.S y').aux_sym_6643 2 ^ 4 * Θ ^ 2 ≤ M := by
          rw [eq_of_derivation_lem_728 C he]; exact (hTop y h_step_17688).1.trans h_step_17688.le
        have h_step_52867 := eq_of_derivation_lem_218 hs h_step_16762 (C.S y') (hN y') (aux_sym_5944 y') aux_sym_7333 hMod h_step_53500
          (hx y') hb d' h_step_14943
        have hyy' : aux_sym_6666 D (C.S y').aux_sym_6643 (C.S y').δ0 u = M :=
          le_antisymm (hx y') ((le_of_eq h_step_52867.symm).trans (le_of_valuation_derivation_lem_58 _ _ hb))
        have aux_sym_10493 := h_step_52333 K F D u hs (C.S y') L Θ (hN y') (aux_sym_5944 y') (hTop y' hyy') h_step_50800 b hb
          (h_step_52867.trans hyy'.symm)
        obtain ⟨d'', h_step_47154⟩ : ∃ d'', 0 < aux_sym_9748 ((C.S y').w d'' (b 1 / b 3)) := by
          by_contra h_step_24159
          have hcon : ∀ d, aux_sym_9748 ((C.S y').w d (b 1 / b 3)) ≤ 0 := fun d =>
            not_lt.1 fun h => h_step_24159 ⟨d, h⟩
          have z := eq_zero_of_sum_lem_4 (f := fun d => -aux_sym_9748 ((C.S y').w d (b 1 / b 3)))
            (by simpa [Function.support] using (C.S y').fin (b 1 / b 3))
            (fun d => by linarith [hcon d]) (by rw [finsum_neg_distrib, (C.S y').sum]; simp) d'
          omega
        have hsub : {z | aux_sym_6360 ((C.S z).aux_sym_6643 (b 1 / b 3)) < aux_sym_6360 ((C.S y').aux_sym_6643 (b 1 / b 3))} ⊂
            {z | aux_sym_6360 ((C.S z).aux_sym_6643 (b 1 / b 3)) < aux_sym_6360 ((C.S y).aux_sym_6643 (b 1 / b 3))} :=
          (Set.ssubset_iff_of_subset fun z hz => lt_trans hz hlt).2
            ⟨y', hlt, fun h => lt_irrefl (aux_sym_6360 ((C.S y').aux_sym_6643 (b 1 / b 3))) h⟩
        exact ih y' d'' (lt_of_lt_of_le (Set.ncard_lt_ncard hsub) (Nat.lt_succ_iff.1 hn)) hyy'
          (congrArg aux_sym_6360 h23) ((aux_sym_10493 d'').trans hyy') h_step_47154 (by linarith)
      rcases C.kinds y e with h_step_42058 | h_step_31574 | aux_sym_9899
      · exact absurd h_step_42058 h_step_23960
      ·
        exfalso
        obtain ⟨R, hR, h_step_2433⟩ := h_step_31574
        have hB1 : ∀ i, b i ∈ B := fun i => by
          obtain ⟨k, hk⟩ := (h_step_36039 i).1; exact hB (Or.inl (Or.inl ⟨k, hk⟩))
        have m1 : b 1 / b 3 ∈ R := by
          rw [div_eq_mul_inv]; exact mul_mem (hR _ (hB1 1)).1 (hR _ (hB1 3)).2
        have aux_sym_1112 : b 3 / b 1 ∈ R := by
          rw [div_eq_mul_inv]; exact mul_mem (hR _ (hB1 3)).1 (hR _ (hB1 1)).2
        have aux_sym_9003 := (h_step_2433 _ m1).2.2.2
        have aux_sym_6212 := (h_step_2433 _ aux_sym_1112).2.2.2
        rw [eq_of_valuation_lem_427 _ (aux_sym_989 1) (aux_sym_989 3)] at aux_sym_9003 hpos
        rw [eq_of_valuation_lem_427 _ (aux_sym_989 3) (aux_sym_989 1)] at aux_sym_6212
        omega
      ·
        refine ⟨y, e, aux_sym_9899, h_step_23960, hya, ?_, by rw [hya]; exact hMod, ?_⟩
        · rw [hya, eq_of_derivation_lem_657]; exact (hTop y h_step_17688).1.trans h_step_17688.le
        · exact ne_zero_of_derivation_lem_33 hs hu h_step_26938 (C.S y) (hN y) e (C.q y e) aux_sym_9899 hb hpos
            (by rw [(C.S y).size, (C.S y).size]; exact hlg)
  have h_step_27684 := eq_of_derivation_lem_701 hs (C.S x) (h_step_17529 x) hM
  have h_step_20167 : ∀ i, (C.S x).aux_sym_6643 (b i) = aux_sym_4 (C.S x).aux_sym_6643 u := fun i => by
    obtain ⟨k, hk⟩ := (h_step_36039 i).1; rw [hk]; exact h_step_27684 k
  have h_step_3712 : ∀ i, aux_sym_6360 ((C.S x).w d (b i)) = aux_sym_6360 ((C.S x).aux_sym_6643 (b 3)) := fun i => by
    rw [(C.S x).size, h_step_20167, h_step_20167]
  have h_step_35222 : 0 < aux_sym_9748 ((C.S x).w d (b 1 / b 3)) := by
    rw [eq_of_valuation_lem_427 _ (aux_sym_989 1) (aux_sym_989 3)]
    rcases (aux_sym_6745 ((map_ne_zero _).2 (aux_sym_989 1)) ((map_ne_zero _).2 (aux_sym_989 3))).1 hlt with h | h
    · rw [h_step_3712 1, h_step_3712 3] at h; exact absurd h (lt_irrefl _)
    · exact sub_pos.2 h.2
  have hPx : aux_sym_6360 ((C.S x).aux_sym_6643 (b 1 / b 3)) ≤ 0 := le_of_eq (by
    rw [map_div₀, h_step_20167, h_step_20167,
      div_self (by rw [← h_step_20167 3]; exact (map_ne_zero _).2 (aux_sym_989 3)), aux_sym_1385])
  exact key _ x d (Nat.lt_succ_self _) rfl (by rw [h_step_20167, h_step_20167]) hya h_step_35222 hPx

namespace ValuationDerivationNs7

theorem eq_of_valuation_lem_376 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    aux_sym_9590 w (aux_sym_648 u) = aux_sym_648 (aux_sym_9590 w u) := by
  funext i
  by_cases h1 : w (u 1) < w (u 0) <;> by_cases h2 : w (u 3) < w (u 2) <;>
    fin_cases i <;> simp [aux_sym_9590, aux_sym_648, h1, h2, Equiv.swap_apply_def]

theorem eq_of_valuation_lem_398 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (i : Fin 4) :
    (∃ j, aux_sym_9590 w b i = b j) ∧ ∃ j, aux_sym_9590 w b j = b i := by
  simp only [aux_sym_9590, Function.comp_apply]
  set σ1 : Perm (Fin 4) := if w (b 1) < w (b 0) then swap 0 1 else 1
  set σ2 : Perm (Fin 4) := if w (b 3) < w (b 2) then swap 2 3 else 1
  exact ⟨⟨_, rfl⟩, σ2.symm (σ1.symm i), by simp⟩

theorem aux_lt_lem_1288 {a : Γ} (h : aux_sym_6360 a < 0) : a < 1 := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact zero_lt_one
  · exact (aux_sym_6745 ha one_ne_zero).2 (.inl (by rw [aux_sym_1385]; exact h))

theorem aux_le_lem_6031 {a : Γ} (ha : a ≠ 0) (hl : 0 ≤ aux_sym_6360 a) (ho : aux_sym_9748 a = 0) : 1 ≤ a := by
  refine (aux_sym_2097 one_ne_zero ha).2 ?_
  rcases hl.lt_or_eq with h | h
  · exact .inl (by rw [aux_sym_1385]; exact h)
  · exact .inr ⟨by rw [aux_sym_1385]; exact h, by rw [ho, aux_lem_10182]⟩

theorem eq_zero_of_derivation_lem_56 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (g : F) (h : ∀ d, 0 ≤ aux_sym_9748 (S.w d g)) (d : S.Dir) : aux_sym_9748 (S.w d g) = 0 :=
  eq_zero_of_sum_lem_4 (S.fin g) h (S.sum g).le d

theorem aux_eq_lem_5178 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    aux_sym_6360 (a / b) = aux_sym_6360 a - aux_sym_6360 b := by
  have h := aux_lem_10854 (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at h
  linarith

theorem le_of_valuation_lem_155 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (h0 : b 0 ≠ 0)
    (h1 : b 1 ≠ 0) : w (aux_sym_9590 w b 0 / aux_sym_9590 w b 1) ≤ 1 ∧
      aux_sym_6360 (w (aux_sym_9590 w b 0 / aux_sym_9590 w b 1)) = -|aux_sym_6360 (w (b 0)) - aux_sym_6360 (w (b 1))| := by
  have hw0 : w (b 0) ≠ 0 := (map_ne_zero w).2 h0
  have hw1 : w (b 1) ≠ 0 := (map_ne_zero w).2 h1
  simp only [aux_sym_9590, Function.comp_apply]
  by_cases h : w (b 1) < w (b 0)
  · have e0 : ((if w (b 3) < w (b 2) then swap 2 3 else 1 : Perm (Fin 4)) 0) = 0 := by
      split_ifs <;> simp [Equiv.swap_apply_def]
    have e1 : ((if w (b 3) < w (b 2) then swap 2 3 else 1 : Perm (Fin 4)) 1) = 1 := by
      split_ifs <;> simp [Equiv.swap_apply_def]
    rw [e0, e1]
    simp only [h, ite_true, Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [map_div₀]
    refine ⟨(div_le_one₀ (lt_of_le_of_ne zero_le hw0.symm)).2 h.le, ?_⟩
    rw [aux_eq_lem_5178 hw1 hw0]
    have hl : aux_sym_6360 (w (b 1)) ≤ aux_sym_6360 (w (b 0)) := by
      rcases (aux_sym_2097 hw1 hw0).1 h.le with c | ⟨c, _⟩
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
    rw [aux_eq_lem_5178 hw0 hw1]
    have hl : aux_sym_6360 (w (b 0)) ≤ aux_sym_6360 (w (b 1)) := by
      rcases (aux_sym_2097 hw0 hw1).1 h' with c | ⟨c, _⟩
      · exact c.le
      · exact c.le
    rw [abs_of_nonpos (by linarith)]
    ring

theorem eq_zero_of_derivation_lem_11 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hs : aux_sym_6426.aux_sym_9970 D u) {b : Fin 4 → F} (hb : b ∈ [u, aux_sym_648 u]) :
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
    · simp only [aux_sym_648, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      linear_combination he
    · simp only [aux_sym_648, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination he

theorem eq_of_valuation_lem_124 {F : Type} [Field F] (v : Valuation F Γ) {x y z : F}
    (h : x + y + z = 0) (hx : v x < v y) : v z = v y := by
  have hz : z = -(x + y) := by linear_combination h
  rw [hz, Valuation.map_neg, Valuation.map_add_eq_of_lt_right _ hx]

theorem eq_of_derivation_lem_746 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K
    F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : aux_sym_6426.aux_sym_9970 D u) {L Θ : Γ} (S : aux_sym_348 2 K F D)
    (hN : auxDef_8484 u S L Θ) (b : Fin 4 → F) (hb : b ∈ [u, aux_sym_648 u])
    (hQ : aux_sym_6360 (S.aux_sym_6643 (b 0)) ≠ aux_sym_6360 (S.aux_sym_6643 (b 1))) :
    ¬ AuxNs3684 u S ∧ ∀ d, aux_sym_9590 (S.w d) b = aux_sym_9590 S.aux_sym_6643 b := by
  obtain ⟨hbu, aux_sym_1520, hsum, aux_sym_6094⟩ := eq_zero_of_derivation_lem_11 hs hb
  have h_step_8747 : ∀ k, b k ≠ 0 := fun k => by obtain ⟨j, hj⟩ := hbu k; rw [hj]; exact hs.ne j
  have hO : S.aux_sym_6643 (u 0 + u 1) < aux_sym_4 S.aux_sym_6643 u := hN.2.2.2.2.2.1.2.1
  have hle : ∀ k, S.aux_sym_6643 (b k) ≤ aux_sym_4 S.aux_sym_6643 u := fun k => by
    obtain ⟨j, hj⟩ := hbu k
    rw [hj]
    exact Finset.le_sup (f := fun i => S.aux_sym_6643 (u i)) (Finset.mem_univ j)
  obtain ⟨aux_sym_3336, -, hj0⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun i => S.aux_sym_6643 (u i)
  have hM : ∃ k, S.aux_sym_6643 (b k) = aux_sym_4 S.aux_sym_6643 u := by
    obtain ⟨k, hk⟩ := aux_sym_1520 aux_sym_3336
    exact ⟨k, by rw [← hk]; exact hj0.symm⟩
  have aux_sym_3145 : S.aux_sym_6643 (b 0 + b 1) < aux_sym_4 S.aux_sym_6643 u := by
    rcases aux_sym_6094 with h | h <;> rw [h]
    · exact hO
    · rwa [Valuation.map_neg]
  have aux_sym_8036 : S.aux_sym_6643 (b 0) ≠ S.aux_sym_6643 (b 1) := fun h => hQ (by rw [h])
  have hmax : S.aux_sym_6643 (b 0 + b 1) = max (S.aux_sym_6643 (b 0)) (S.aux_sym_6643 (b 1)) :=
    Valuation.map_add_of_distinct_val _ aux_sym_8036
  have aux_sym_989 : S.aux_sym_6643 (b 0) < aux_sym_4 S.aux_sym_6643 u := lt_of_le_of_lt (hmax ▸ le_max_left _ _) aux_sym_3145
  have hb1 : S.aux_sym_6643 (b 1) < aux_sym_4 S.aux_sym_6643 u := lt_of_le_of_lt (hmax ▸ le_max_right _ _) aux_sym_3145
  have aux_sym_4074 : (b 0 + b 1) + b 3 + b 2 = 0 := by linear_combination hsum
  have h_step_49251 : (b 0 + b 1) + b 2 + b 3 = 0 := by linear_combination hsum
  have h23 : S.aux_sym_6643 (b 2) = aux_sym_4 S.aux_sym_6643 u ∧ S.aux_sym_6643 (b 3) = aux_sym_4 S.aux_sym_6643 u := by
    obtain ⟨k, hk⟩ := hM
    revert hk
    fin_cases k <;> intro hk
    · exact absurd hk aux_sym_989.ne
    · exact absurd hk hb1.ne
    · exact ⟨hk, (eq_of_valuation_lem_124 _ h_step_49251 (hk ▸ aux_sym_3145)).trans hk⟩
    · exact ⟨(eq_of_valuation_lem_124 _ aux_sym_4074 (hk ▸ aux_sym_3145)).trans hk, hk⟩
  have h_step_18747 : S.aux_sym_6643 (b 0 + b 1) < S.aux_sym_6643 (b 3) := h23.2 ▸ aux_sym_3145
  have htop : ∀ k, S.aux_sym_6643 (b k) = aux_sym_4 S.aux_sym_6643 u → b k = b 2 ∨ b k = b 3 := fun k hk => by
    revert hk
    fin_cases k <;> intro hk
    · exact absurd hk aux_sym_989.ne
    · exact absurd hk hb1.ne
    · exact .inl rfl
    · exact .inr rfl
  have hpos : 0 < aux_sym_4 S.aux_sym_6643 u := lt_of_le_of_lt zero_le' aux_sym_989
  refine ⟨?_, fun d => ?_⟩
  · rintro ⟨i, j, hi, hj⟩
    obtain ⟨aux_sym_5736, hki⟩ := aux_sym_1520 i
    rw [hki] at hi
    obtain ⟨aux_sym_8598, hkj⟩ := aux_sym_1520 j
    by_cases hjl : S.aux_sym_6643 (u j) < aux_sym_4 S.aux_sym_6643 u
    · refine hj 0 ?_
      rw [map_zero, sub_zero, map_div₀, hki, hi, div_lt_one₀ hpos]
      exact hjl
    · have h_step_48618 : S.aux_sym_6643 (b aux_sym_8598) = aux_sym_4 S.aux_sym_6643 u := le_antisymm (hle aux_sym_8598) (hkj ▸ not_lt.1 hjl)
      have h_step_21213 := h_step_8747 2
      have h_step_35379 := h_step_8747 3
      have aux_sym_4595 : S.aux_sym_6643 (b 2 + b 3) < aux_sym_4 S.aux_sym_6643 u := by
        rw [show b 2 + b 3 = -(b 0 + b 1) by linear_combination hsum, Valuation.map_neg]
        exact aux_sym_3145
      rw [hki, hkj] at hj
      rcases htop aux_sym_5736 hi with e1 | e1 <;> rcases htop aux_sym_8598 h_step_48618 with e2 | e2 <;> rw [e1, e2] at hj
      · exact hj 1 (by rw [div_self h_step_21213, map_one, sub_self, map_zero]; exact zero_lt_one)
      · refine hj (-1) ?_
        rw [show b 3 / b 2 - algebraMap K F (-1) = (b 2 + b 3) / b 2 by
          rw [map_neg, map_one]; field_simp; ring]
        rw [map_div₀, h23.1, div_lt_one₀ hpos]
        exact aux_sym_4595
      · refine hj (-1) ?_
        rw [show b 2 / b 3 - algebraMap K F (-1) = (b 2 + b 3) / b 3 by
          rw [map_neg, map_one]; field_simp; ring]
        rw [map_div₀, h23.2, div_lt_one₀ hpos]
        exact aux_sym_4595
      · exact hj 1 (by rw [div_self h_step_35379, map_one, sub_self, map_zero]; exact zero_lt_one)
  · have aux_sym_7247 : ¬ S.aux_sym_6643 (b 3) < S.aux_sym_6643 (b 2) := by rw [h23.1, h23.2]; exact lt_irrefl _
    have h_step_40491 : ¬ S.w d (b 3) < S.w d (b 2) := by
      rw [eq_of_valuation_lem_124 _ aux_sym_4074 (aux_lt_lem_399                          S d h_step_18747)]
      exact lt_irrefl _
    by_cases h : S.aux_sym_6643 (b 1) < S.aux_sym_6643 (b 0)
    · have h' : S.w d (b 1) < S.w d (b 0) := aux_lt_lem_399          S d h
      simp only [aux_sym_9590, if_pos h, if_pos h', if_neg         h_step_40491, if_neg aux_sym_7247]
    · have h'' : S.aux_sym_6643 (b 0) < S.aux_sym_6643 (b 1) := lt_of_le_of_ne (not_lt.1 h) aux_sym_8036
      have h' : ¬ S.w d (b 1) < S.w d (b 0) := not_lt.2       (aux_lt_lem_399 S d h'').le
      simp only [aux_sym_9590, if_neg h, if_neg h', if_neg         h_step_40491, if_neg aux_sym_7247]

theorem aux_iff_lem_172 {len : ℝ} {a a' b b' : Γ}
    (ha : (a = 0 ↔ a' = 0) ∧ aux_sym_9748 a' = -aux_sym_9748 a ∧ aux_sym_6360 a' = aux_sym_6360 a - len * aux_sym_9748 a)
    (hb : (b = 0 ↔ b' = 0) ∧ aux_sym_9748 b' = -aux_sym_9748 b ∧ aux_sym_6360 b' = aux_sym_6360 b - len * aux_sym_9748 b) :
    (a * b = 0 ↔ a' * b' = 0) ∧ aux_sym_9748 (a' * b') = -aux_sym_9748 (a * b) ∧
      aux_sym_6360 (a' * b') = aux_sym_6360 (a * b) - len * aux_sym_9748 (a * b) := by
  by_cases h0 : a = 0 ∨ b = 0
  · have h_step_51736 : a' = 0 ∨ b' = 0 := h0.imp ha.1.1 hb.1.1
    have e1 : a * b = 0 := mul_eq_zero.2 h0
    have e2 : a' * b' = 0 := mul_eq_zero.2 h_step_51736
    rw [e1, e2]
    simp [aux_sym_9748, aux_sym_6360]
  · rw [not_or] at h0
    have na' : a' ≠ 0 := fun h => h0.1 (ha.1.2 h)
    have h_step_654 : b' ≠ 0 := fun h => h0.2 (hb.1.2 h)
    refine ⟨⟨fun h => absurd h (mul_ne_zero h0.1 h0.2),
      fun h => absurd h (mul_ne_zero na' h_step_654)⟩, ?_, ?_⟩
    · rw [aux_lem_10337 na' h_step_654, aux_lem_10337 h0.1 h0.2, ha.2.1, hb.2.1]; ring
    · rw [aux_lem_10854 na' h_step_654, aux_lem_10854 h0.1 h0.2, aux_lem_10337 h0.1 h0.2, ha.2.2, hb.2.2]; push_cast; ring

theorem aux_iff_lem_1091 {len : ℝ} {a a' : Γ}
    (ha : (a = 0 ↔ a' = 0) ∧ aux_sym_9748 a' = -aux_sym_9748 a ∧ aux_sym_6360 a' = aux_sym_6360 a - len * aux_sym_9748 a) (n : ℕ) :
    (a ^ n = 0 ↔ a' ^ n = 0) ∧ aux_sym_9748 (a' ^ n) = -aux_sym_9748 (a ^ n) ∧
      aux_sym_6360 (a' ^ n) = aux_sym_6360 (a ^ n) - len * aux_sym_9748 (a ^ n) := by
  induction n with
  | zero => simp [aux_lem_10182, aux_sym_1385]
  | succ n ih => rw [pow_succ, pow_succ]; exact aux_iff_lem_172 ih ha

theorem aux_iff_lem_1964 {len : ℝ} {a a' b b' : Γ}
    (ha : (a = 0 ↔ a' = 0) ∧ aux_sym_9748 a' = -aux_sym_9748 a ∧ aux_sym_6360 a' = aux_sym_6360 a - len * aux_sym_9748 a)
    (hb : (b = 0 ↔ b' = 0) ∧ aux_sym_9748 b' = -aux_sym_9748 b ∧ aux_sym_6360 b' = aux_sym_6360 b - len * aux_sym_9748 b) :
    (a / b = 0 ↔ a' / b' = 0) ∧ aux_sym_9748 (a' / b') = -aux_sym_9748 (a / b) ∧
      aux_sym_6360 (a' / b') = aux_sym_6360 (a / b) - len * aux_sym_9748 (a / b) := by
  by_cases nb : b = 0
  · rw [nb, hb.1.1 nb, div_zero, div_zero]
    simp [aux_sym_9748, aux_sym_6360]
  have h_step_654 : b' ≠ 0 := fun h => nb (hb.1.2 h)
  have inv : ∀ c : Γ, c ≠ 0 → aux_sym_9748 c⁻¹ = -aux_sym_9748 c ∧ aux_sym_6360 c⁻¹ = -aux_sym_6360 c := fun c hc => by
    have h1 := aux_lem_10337 (inv_ne_zero hc) hc
    have h2 := aux_lem_10854 (inv_ne_zero hc) hc
    rw [inv_mul_cancel₀ hc, aux_lem_10182] at h1
    rw [inv_mul_cancel₀ hc, aux_sym_1385] at h2
    exact ⟨by linarith, by linarith⟩
  have hi : (b⁻¹ = 0 ↔ b'⁻¹ = 0) ∧ aux_sym_9748 b'⁻¹ = -aux_sym_9748 b⁻¹ ∧
      aux_sym_6360 b'⁻¹ = aux_sym_6360 b⁻¹ - len * aux_sym_9748 b⁻¹ := by
    refine ⟨by simp [nb, h_step_654], ?_, ?_⟩
    · rw [(inv b nb).1, (inv b' h_step_654).1, hb.2.1]
    · rw [(inv b nb).2, (inv b' h_step_654).2, (inv b nb).1, hb.2.2]; push_cast; ring
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact aux_iff_lem_172 ha hi

theorem mem_of_derivation_lem_29 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (u : Fin 4 → F) (i j : Fin 4) :
    aux_sym_165 D (u i / u j) ∈ aux_sym_6426.aux_sym_1281 D δ u := by
  unfold aux_sym_6426.aux_sym_1281
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨i,
    List.mem_finRange i, ?_⟩))
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨j, rfl⟩))

theorem eq_of_valuation_derivation_lem_265 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : aux_sym_6426.aux_sym_9970 D u) (w w' : Valuation F Γ) (δ : F → F)
    (len : ℝ) (H : ∀ g ∈ finsetDef_2 D δ u, aux_sym_9748 (w' g) = -aux_sym_9748 (w g) ∧
      aux_sym_6360 (w' g) = aux_sym_6360 (w g) - len * aux_sym_9748 (w g) ∧ (w g ≤ 1 ↔ w' g ≤ 1))
    (b : Fin 4 → F) (hb : b ∈ [u, aux_sym_648 u]) :
    aux_sym_9590 w' b = aux_sym_9590 w b ∧ ∀ g ∈ [aux_sym_9590 w b 0 / aux_sym_9590 w b 1,
            aux_sym_9590 w b 0 / aux_sym_9590 w b 1 * aux_sym_6470 D (aux_sym_9590 w b) ^ 8,
            aux_sym_9590 w b 0 / aux_sym_9590 w b 1 * aux_sym_8124 D δ (aux_sym_9590 w b) ^ 8],
      aux_sym_9748 (w' g) = -aux_sym_9748 (w g) ∧ aux_sym_6360 (w' g) = aux_sym_6360 (w g) - len * aux_sym_9748 (w g) := by
  have G : ∀ g ∈ finsetDef_2 D δ u, (w g = 0 ↔ w' g = 0) ∧ aux_sym_9748 (w' g) = -aux_sym_9748 (w g) ∧
      aux_sym_6360 (w' g) = aux_sym_6360 (w g) - len * aux_sym_9748 (w g) := fun g hg =>
    ⟨by simp, (H g hg).1, (H g hg).2.1⟩
  have mu : ∀ i, u i ∈ finsetDef_2 D δ u := fun i =>
    aux_mem_lem_1255 (by norm_num) (List.mem_append_left _ (mem_of_derivation_lem D δ u i))
  have hA : ∀ i j, w (u i) < w (u j) ↔ w' (u i) < w' (u j) := fun i j => by
    have h := (H _ (mem_of_list_lem_32 (by norm_num) (List.mem_append_left _ (mem_of_derivation_lem D δ u j))
      (List.mem_append_left _ (mem_of_derivation_lem D δ u i)) (hs.ne i))).2.2
    rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [hs.ne i])),
      div_le_one₀ (zero_lt_iff.2 (by simp [hs.ne i]))] at h
    rw [← not_le, ← not_le, h]
  obtain ⟨ρ, rfl⟩ : ∃ ρ : Perm (Fin 4), b = u ∘ ρ := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact ⟨1, rfl⟩
    · refine ⟨swap 0 2 * swap 1 3, funext fun i => ?_⟩
      fin_cases i <;> simp [aux_sym_648, Equiv.swap_apply_def]
  have h_step_3689 : aux_sym_9590 w (u ∘ ρ) = aux_sym_9590 w' (u ∘ ρ) := by
    simp only [aux_sym_9590, Function.comp_apply, hA]
  obtain ⟨τ, hτ⟩ : ∃ τ : Perm (Fin 4), aux_sym_9590 w (u ∘ ρ) = u ∘ τ := by
    unfold aux_sym_9590
    split_ifs
    · exact ⟨ρ * swap 0 1 * swap 2 3, rfl⟩
    · exact ⟨ρ * swap 0 1 * 1, rfl⟩
    · exact ⟨ρ * 1 * swap 2 3, rfl⟩
    · exact ⟨ρ * 1 * 1, rfl⟩
  refine ⟨h_step_3689.symm, ?_⟩
  rw [hτ]
  have h_step_39424 : ∀ i j, aux_sym_165 D (u i / u j) ∈ finsetDef_2 D δ u := fun i j =>
    aux_mem_lem_1255 (by norm_num) (List.mem_append_left _ (mem_of_derivation_lem_29 D δ u i j))
  have gj : aux_sym_8124 D δ (u ∘ τ) ∈ finsetDef_2 D δ u :=
    aux_mem_lem_1255 (by norm_num) (List.mem_append_right _ (List.mem_flatMap.2 ⟨⇑τ, by simp, by simp⟩))
  have h_step_41257 := aux_iff_lem_1964 (G _ (mu (τ 0))) (G _ (mu (τ 1)))
  have htA := aux_iff_lem_1964 (G _ (h_step_39424 (τ 0) (τ 1))) (G _ (h_step_39424 (τ 1) (τ 3)))
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · simp only [Function.comp_apply, map_div₀]
    exact h_step_41257.2
  · simp only [aux_sym_6470, lam, Function.comp_apply, map_mul, map_pow, map_div₀]
    exact (aux_iff_lem_172 h_step_41257 (aux_iff_lem_1091 htA 8)).2
  · simp only [Function.comp_apply, map_mul, map_pow, map_div₀]
    exact (aux_iff_lem_172 h_step_41257 (aux_iff_lem_1091 (G _ gj) 8)).2

theorem lt_of_derivation_lem_67 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K
    F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : aux_sym_6426.aux_sym_9970 D u) {B : Set F}
    (C : AuxNs2334 D B fun δ _ => finsetDef_2 D δ u) (e e' : Σ x, (C.S x).Dir) (he : C.Edge e e')
    (b : Fin 4 → F) (hb : b ∈ [u, aux_sym_648 u]) :
    aux_sym_9590 ((C.S e'.1).w e'.2) b = aux_sym_9590 ((C.S e.1).w e.2) b ∧ (C.S e'.1).δ e'.2 = (C.S e.1).δ e.2 ∧
    ∃ len : ℝ, 0 < len ∧ ∀ g ∈ [aux_sym_9590 ((C.S e.1).w e.2) b 0 / aux_sym_9590 ((C.S e.1).w e.2) b 1,
        aux_sym_9590 ((C.S e.1).w e.2) b 0 / aux_sym_9590 ((C.S e.1).w e.2) b 1 * aux_sym_6470 D (aux_sym_9590 ((C.S e.1).w e.2) b) ^ 8,
        aux_sym_9590 ((C.S e.1).w e.2) b 0 / aux_sym_9590 ((C.S e.1).w e.2) b 1 *
          aux_sym_8124 D ((C.S e.1).δ e.2) (aux_sym_9590 ((C.S e.1).w e.2) b) ^ 8],
      aux_sym_9748 ((C.S e'.1).w e'.2 g) = -aux_sym_9748 ((C.S e.1).w e.2 g) ∧
      aux_sym_6360 ((C.S e'.1).w e'.2 g) = aux_sym_6360 ((C.S e.1).w e.2 g) - len * aux_sym_9748 ((C.S e.1).w e.2 g) := by
  obtain ⟨hδ, -, len, hlen, H⟩ := C.edge e e' he
  have R := eq_of_valuation_derivation_lem_265 hs ((C.S e.1).w e.2) ((C.S e'.1).w e'.2) ((C.S e.1).δ e.2) len
    (fun g hg => H g hg) b hb
  exact ⟨R.1, hδ.symm, len, hlen, R.2⟩

theorem mem_of_derivation_subalgebra_lem_3 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (R : Subalgebra K F) (δ : F → F) (hR : ∀ g ∈ R, D g ∈ R ∧ δ g ∈ R) (s : Fin 4 → F)
    (hs : ∀ i, s i ∈ R ∧ (s i)⁻¹ ∈ R) (hl : (lam D s)⁻¹ ∈ R) :
    s 0 / s 1 * aux_sym_6470 D s ^ 8 ∈ R ∧ s 0 / s 1 * aux_sym_8124 D δ s ^ 8 ∈ R := by
  have hc : ∀ c : K, algebraMap K F c ∈ R := R.algebraMap_mem
  have h2' : (2 : F)⁻¹ ∈ R := by have := hc 2⁻¹; rwa [map_inv₀, map_ofNat] at this
  have hd : ∀ a b : F, a ∈ R → b⁻¹ ∈ R → a / b ∈ R := fun a b ha hb => by
    rw [div_eq_mul_inv]; exact R.mul_mem ha hb
  have aux_sym_2075 : ∀ i j, s i / s j ∈ R ∧ (s i / s j)⁻¹ ∈ R := fun i j => by
    rw [inv_div]
    exact ⟨hd _ _ (hs i).1 (hs j).2, hd _ _ (hs j).1 (hs i).2⟩
  have hom : ∀ i j, aux_sym_165 D (s i / s j) ∈ R := fun i j => hd _ _ (hR _ (aux_sym_2075 i j).1).1 (aux_sym_2075 i j).2
  have htA : aux_sym_6470 D s ∈ R := hd _ _ (hom 0 1) hl
  have h_step_14430 : aux_sym_8124 D δ s ∈ R := by
    have a := aux_sym_2075 0 1
    have b := aux_sym_2075 1 3
    refine hd _ _ (hd _ _ (hd _ _ (R.sub_mem (R.mul_mem (hR _ a.1).2 (hR _ b.1).1)
      (R.mul_mem (hR _ b.1).2 (hR _ a.1).1)) ?_) h2') hl
    rw [mul_inv]; exact R.mul_mem a.2 b.2
  exact ⟨R.mul_mem (aux_sym_2075 0 1).1 (R.pow_mem htA 8), R.mul_mem (aux_sym_2075 0 1).1 (R.pow_mem h_step_14430 8)⟩

theorem le_of_derivation_lem_135 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K
    F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : aux_sym_6426.aux_sym_9970 D u) {B : Set F} (hB : aux_sym_3174 D u ⊆ B)
    (S : aux_sym_348 2 K F D) (q : F → F) (d : S.Dir) (hf : subalgebraDef_14 S q B d) (b : Fin 4 → F)
    (hb : b ∈ [u, aux_sym_648 u]) :
    0 ≤ aux_sym_9748 (S.w d (aux_sym_9590 (S.w d) b 0 / aux_sym_9590 (S.w d) b 1 * aux_sym_6470 D (aux_sym_9590 (S.w d) b) ^ 8)) ∧
    0 ≤ aux_sym_9748 (S.w d (aux_sym_9590 (S.w d) b 0 / aux_sym_9590 (S.w d) b 1 * aux_sym_8124 D (S.δ d) (aux_sym_9590 (S.w d) b) ^ 8)) := by
  obtain ⟨R, hB', hR⟩ := hf
  have hb' : b = u ∨ b = aux_sym_648 u := by simpa using hb
  have hlist : ∀ i, ∃ k, b i = u k := fun i => by
    rcases hb' with rfl | rfl
    · exact ⟨i, rfl⟩
    · fin_cases i
      exacts [⟨2, by simp [aux_sym_648]⟩, ⟨3, by simp [aux_sym_648]⟩, ⟨0, by simp [aux_sym_648]⟩,
        ⟨1, by simp [aux_sym_648]⟩]
  have h_step_3689 : ∀ i, ∃ k, aux_sym_9590 (S.w d) b i = u k := fun i => by
    simp only [aux_sym_9590, Function.comp_apply]; exact hlist _
  have hu' : ∀ k, u k ∈ R ∧ (u k)⁻¹ ∈ R := fun k =>
    hB' _ (hB (Set.mem_union_left _ (Or.inl ⟨k, rfl⟩)))
  obtain ⟨a, ha⟩ := h_step_3689 1
  obtain ⟨c, hc⟩ := h_step_3689 3
  have hl : lam D (aux_sym_9590 (S.w d) b) = aux_sym_165 D (u a / u c) := by unfold lam; rw [ha, hc]
  have hm := mem_of_derivation_subalgebra_lem_3 R (S.δ d) (fun g hg => ⟨(hR g hg).1, (hR g hg).2.1⟩)
    (aux_sym_9590 (S.w d) b) (fun i => by obtain ⟨k, hk⟩ := h_step_3689 i; rw [hk]; exact hu' k)
    (by rw [hl]; exact (hB' _ (hB (Set.mem_union_right _ (Or.inl ⟨a, c, rfl⟩)))).2)
  exact ⟨(hR _ hm.1).2.2.2, (hR _ hm.2).2.2.2⟩

theorem le_of_derivation_lem_16 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K
    F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : aux_sym_6426.aux_sym_9970 D u) (hu : auxDef_14074 K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {L Θ : Γ} (S : aux_sym_348 2 K F D) (hN : auxDef_8484 u S L Θ) (h_step_26938 : auxDef_13461) (d : S.Dir) (q : F → F)
    (aux_sym_9899 : valuationDef_23 S q (finsetDef_2 D (S.δ d) u) d) (b : Fin 4 → F) (hb : b ∈ [u, aux_sym_648 u])
    (hy : aux_sym_7712 D (S.w d) (S.δ d) b ≠ 0) (hy0 : aux_sym_9748 (aux_sym_7712 D (S.w d) (S.δ d) b) = 0) :
    0 ≤ aux_sym_9748 (S.w d (aux_sym_9590 (S.w d) b 0 / aux_sym_9590 (S.w d) b 1 * aux_sym_6470 D (aux_sym_9590 (S.w d) b) ^ 8)) ∧
    0 ≤ aux_sym_9748 (S.w d (aux_sym_9590 (S.w d) b 0 / aux_sym_9590 (S.w d) b 1 * aux_sym_8124 D (S.δ d) (aux_sym_9590 (S.w d) b) ^ 8)) := by
  have hb' : aux_sym_9590 (S.w d) b ∈ [aux_sym_9590 (S.w d) u, aux_sym_648 (aux_sym_9590 (S.w d) u)] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
    rcases hb with rfl | rfl
    · exact .inl rfl
    · exact .inr (eq_of_valuation_lem_376 _ _)
  have hE := (h_step_26938 K F D u hs S L Θ hN hu d q aux_sym_9899) _ hb'
  have hy' : aux_sym_9215 D (S.w d) (S.δ d) (aux_sym_9590 (S.w d) b) ≠ 0 := hy
  have h_step_2737 : aux_sym_9748 (aux_sym_9215 D (S.w d) (S.δ d) (aux_sym_9590 (S.w d) b)) = 0 := hy0
  apply hE.2.2.1
  by_cases h0 : aux_sym_9748 (S.w d (aux_sym_9590 (S.w d) b 0 / aux_sym_9590 (S.w d) b 1)) = 0
  · rw [h0]; exact dvd_zero 8
  · have h_step_21241 := (hE.2.2.2 h0 hy' h_step_2737).1
    rw [h_step_21241]

theorem aux_le_lem_8142 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : aux_sym_6360 a ≤ aux_sym_6360 b := by
  have hb : b ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ha) h)
  rcases (aux_sym_2097 ha hb).1 h with h | h
  · exact h.le
  · exact h.1.le

theorem aux_eq_lem_7237 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    aux_sym_6360 (a / b) = aux_sym_6360 a - aux_sym_6360 b := by
  have h := aux_lem_10854 (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at h
  linarith

theorem eq_of_valuation_lem_158 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    aux_sym_9590 w b 0 + aux_sym_9590 w b 1 = b 0 + b 1 := by
  by_cases h1 : w (b 1) < w (b 0) <;> by_cases h2 : w (b 3) < w (b 2) <;>
    simp [aux_sym_9590, h1, h2, Equiv.swap_apply_def, add_comm]

theorem le_of_valuation_lem_240 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (aux_sym_9590 w b 2) ≤ w (aux_sym_9590 w b 3) := by
  by_cases h1 : w (b 1) < w (b 0) <;> by_cases h2 : w (b 3) < w (b 2) <;>
    simp [aux_sym_9590, h1, h2, Equiv.swap_apply_def]
  · exact h2.le
  · exact not_lt.1 h2
  · exact h2.le
  · exact not_lt.1 h2

theorem le_of_valuation_lem_369 {F : Type} [Field F] (w : Valuation F Γ) (a b : Fin 4 → F)
    (h : ∀ i, ∃ j, a i = b j) : aux_sym_4 w a ≤ aux_sym_4 w b :=
  Finset.sup_le fun i _ => by
    obtain ⟨j, hj⟩ := h i
    rw [hj]
    exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ j)

theorem lt_of_derivation_lem_134 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K
    F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : aux_sym_6426.aux_sym_9970 D u) {L Θ : Γ} (S : aux_sym_348 2 K F D)
    (hN : auxDef_8484 u S L Θ) (d : S.Dir) (b : Fin 4 → F) (hb : b ∈ [u, aux_sym_648 u])
    (h1 : S.w d (aux_sym_9590 (S.w d) b 0 / aux_sym_9590 (S.w d) b 1) < 1)
    (h0 : aux_sym_6360 (S.w d (aux_sym_9590 (S.w d) b 0 / aux_sym_9590 (S.w d) b 1)) = 0) :
    S.w d (aux_sym_9590 (S.w d) b 0 / aux_sym_9590 (S.w d) b 1 * aux_sym_6470 D (aux_sym_9590 (S.w d) b) ^ 8) < 1 ∧
    S.w d (aux_sym_9590 (S.w d) b 0 / aux_sym_9590 (S.w d) b 1 * aux_sym_8124 D (S.δ d) (aux_sym_9590 (S.w d) b) ^ 8) < 1 := by
  obtain ⟨-, -, h_step_23845, h_step_28879, h_step_36657, -, aux_sym_3246⟩ := hN
  obtain ⟨-, hsum, h_step_43642, h_step_35348⟩ := aux_sym_3246 d
  have aux_sym_989 : ∀ i, b i ≠ 0 := by
    rcases List.mem_cons.1 hb with rfl | h
    · exact hs.ne
    · rw [List.mem_singleton.1 h]
      intro i; fin_cases i <;> simp [aux_sym_648, hs.ne]
  have h_step_53716 : AuxNs6656 D (S.w d) (S.δ d) (aux_sym_9590 (S.w d) b) Θ ∧ S.w d (b 0 + b 1) < aux_sym_4 (S.w d) b := by
    rcases List.mem_cons.1 hb with rfl | h
    · exact ⟨h_step_43642, hsum⟩
    · rw [List.mem_singleton.1 h, ValuationDerivationNs7.eq_of_valuation_lem_376]
      refine ⟨h_step_35348, ?_⟩
      have h4 := hs.eq
      simp only [Fin.sum_univ_four] at h4
      have e1 : aux_sym_648 u 0 + aux_sym_648 u 1 = -(u 0 + u 1) := by
        simp only [aux_sym_648]; simp; linear_combination h4
      have e2 : aux_sym_4 (S.w d) (aux_sym_648 u) = aux_sym_4 (S.w d) u := le_antisymm
        (le_of_valuation_lem_369 _ _ _ fun i => ⟨![2, 3, 0, 1] i, by fin_cases i <;> rfl⟩)
        (le_of_valuation_lem_369 _ _ _ fun i => ⟨![2, 3, 0, 1] i, by fin_cases i <;> rfl⟩)
      rw [e1, Valuation.map_neg, e2]; exact hsum
  obtain ⟨hH, aux_sym_8090⟩ := h_step_53716
  set w := S.w d with hw
  set b' := aux_sym_9590 w b with hb'
  have h_step_49532 : ∀ i, b' i ≠ 0 := fun i => by
    obtain ⟨j, hj⟩ := (ValuationDerivationNs7.eq_of_valuation_lem_398 w b i).1
    rw [hb', hj]; exact aux_sym_989 j
  have hnA : aux_sym_4 w b' = aux_sym_4 w b := le_antisymm
    (le_of_valuation_lem_369 w _ _ fun i => (ValuationDerivationNs7.eq_of_valuation_lem_398 w b i).1)
    (le_of_valuation_lem_369 w _ _ fun i => by
      obtain ⟨j, hj⟩ := (ValuationDerivationNs7.eq_of_valuation_lem_398 w b i).2; exact ⟨j, hj.symm⟩)
  have h_step_44168 : w (b' 0) < w (b' 1) := by
    have h_step_48525 := h1
    rw [map_div₀] at h_step_48525
    exact (div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (h_step_49532 1)))).1 h_step_48525
  have h_step_40022 : w (b' 1) < aux_sym_4 w b' := by
    rw [← Valuation.map_add_eq_of_lt_right w h_step_44168, hb', eq_of_valuation_lem_158, ← hb', hnA]
    exact aux_sym_8090
  have h3 : w (b' 3) = aux_sym_4 w b' := by
    by_contra aux_sym_8036
    have hle : w (b' 3) ≤ aux_sym_4 w b' := Finset.le_sup (f := fun i => w (b' i)) (Finset.mem_univ 3)
    have h_step_15635 := lt_of_le_of_ne hle aux_sym_8036
    have : aux_sym_4 w b' < aux_sym_4 w b' := by
      refine (Finset.sup_lt_iff (lt_of_le_of_lt bot_le h_step_40022)).2 fun i _ => ?_
      fin_cases i
      · exact lt_trans h_step_44168 h_step_40022
      · exact h_step_40022
      · exact lt_of_le_of_lt (le_of_valuation_lem_240 w b) h_step_15635
      · exact h_step_15635
    exact lt_irrefl _ this
  obtain ⟨hc1, -, hc3, h_step_8279, -⟩ := hH h3
  have h_step_23470 : S.aux_sym_6643 2 ≠ 0 := (map_ne_zero _).2 (aux_ne_zero_lem_762 (K := K))
  have h_step_15702 : (2 : F) ≠ 0 := fun h => h_step_23470 (by rw [h, map_zero])
  have aux_sym_5848 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h_step_15702
  have h_step_4419 : aux_sym_6360 (w 2) < 0 := by
    rw [hw, S.size]
    have aux_sym_4595 := S.small
    have ho := S.aux_sym_4058 2
    simp only [Nat.cast_ofNat] at aux_sym_4595
    rcases (aux_sym_6745 h_step_23470 one_ne_zero).1 aux_sym_4595 with h | h
    · rwa [aux_sym_1385] at h
    · rw [aux_lem_10182, ho] at h; exact absurd h.2 (lt_irrefl 0)
  have h_step_17235 : aux_sym_6360 Θ < 0 := by
    rcases (aux_sym_6745 h_step_23845 one_ne_zero).1 h_step_36657 with h | h
    · rwa [aux_sym_1385] at h
    · rw [aux_lem_10182, h_step_28879] at h; exact absurd h.2 (lt_irrefl 0)
  have h_step_37854 : w (b' 0 / b' 1) ≠ 0 := (Valuation.ne_zero_iff w).2 (div_ne_zero (h_step_49532 0) (h_step_49532 1))
  have h_step_45227 : 0 < aux_sym_9748 (w (b' 0 / b' 1)) := by
    rcases (aux_sym_6745 h_step_37854 one_ne_zero).1 h1 with h | h
    · rw [aux_sym_1385, h0] at h; exact absurd h (lt_irrefl 0)
    · exact h.2
  constructor
  · by_cases hX : w (b' 0 / b' 1 * aux_sym_6470 D b' ^ 8) = 0
    · rw [hX]; exact zero_lt_one
    have key : w (b' 0 / b' 1 * aux_sym_6470 D b' ^ 7) ^ 8 =
        w (b' 0 / b' 1 * aux_sym_6470 D b' ^ 8) ^ 7 * w (b' 0 / b' 1) := by
      rw [← map_pow, ← map_pow, ← map_mul]; congr 1; ring
    have hT : w (b' 0 / b' 1 * aux_sym_6470 D b' ^ 7) ≠ 0 := fun h => by
      have k := key
      rw [h, zero_pow (by norm_num)] at k
      exact mul_ne_zero (pow_ne_zero _ hX) h_step_37854 k.symm
    have hl := congrArg aux_sym_6360 key
    rw [aux_lem_27474 hT, aux_lem_10854 (pow_ne_zero _ hX) h_step_37854, aux_lem_27474 hX, h0] at hl
    have h_step_12408 : w (b' 1 / b' 3) ≠ 0 :=
      (Valuation.ne_zero_iff w).2 (div_ne_zero (h_step_49532 1) (h_step_49532 3))
    have h_step_35672 : aux_sym_6360 Θ ≤ aux_sym_6360 (w (b' 1 / b' 3)) := aux_le_lem_8142 h_step_23845 hc1
    have hM : aux_sym_6360 (max (w 2 ^ 7 * Θ ^ 4 / w (b' 1 / b' 3) ^ 3) (Θ ^ 7)) < 0 := by
      rcases max_choice (w 2 ^ 7 * Θ ^ 4 / w (b' 1 / b' 3) ^ 3) (Θ ^ 7) with h | h <;> rw [h]
      · rw [aux_eq_lem_7237 (mul_ne_zero (pow_ne_zero _ aux_sym_5848) (pow_ne_zero _ h_step_23845))
          (pow_ne_zero _ h_step_12408), aux_lem_10854 (pow_ne_zero _ aux_sym_5848) (pow_ne_zero _ h_step_23845), aux_lem_27474 aux_sym_5848,
          aux_lem_27474 h_step_23845, aux_lem_27474 h_step_12408]
        push_cast; linarith
      · rw [aux_lem_27474 h_step_23845]; push_cast; linarith
    have h_step_9608 := aux_le_lem_8142 hT hc3
    push_cast at hl
    exact ValuationDerivationNs7.aux_lt_lem_1288 (by linarith)
  · by_cases hY : w (b' 0 / b' 1 * aux_sym_8124 D (S.δ d) b' ^ 8) = 0
    · rw [hY]; exact zero_lt_one
    have key : w ((b' 0 / b' 1) ^ 2 * aux_sym_8124 D (S.δ d) b' ^ 14) ^ 4 =
        w (b' 0 / b' 1 * aux_sym_8124 D (S.δ d) b' ^ 8) ^ 7 * w (b' 0 / b' 1) := by
      rw [← map_pow, ← map_pow, ← map_mul]; congr 1; ring
    have aux_sym_5952 : w ((b' 0 / b' 1) ^ 2 * aux_sym_8124 D (S.δ d) b' ^ 14) ≠ 0 := fun h => by
      have k := key
      rw [h, zero_pow (by norm_num)] at k
      exact mul_ne_zero (pow_ne_zero _ hY) h_step_37854 k.symm
    have hl := congrArg aux_sym_6360 key
    rw [aux_lem_27474 aux_sym_5952, aux_lem_10854 (pow_ne_zero _ hY) h_step_37854, aux_lem_27474 hY, h0] at hl
    push_cast at hl
    rcases max_choice (w 2 ^ 7) (w (b' 0 / b' 1) ^ 2) with h | h <;> rw [h] at h_step_8279
    · have h_step_3082 := aux_le_lem_8142 aux_sym_5952 h_step_8279
      rw [aux_lem_27474 aux_sym_5848] at h_step_3082
      push_cast at h_step_3082
      exact ValuationDerivationNs7.aux_lt_lem_1288 (by linarith)
    · have h_step_21241 : w (b' 0 / b' 1 * aux_sym_8124 D (S.δ d) b' ^ 8) ^ 7 * w (b' 0 / b' 1) ≤
          w (b' 0 / b' 1) ^ 8 := by
        rw [← key, show w (b' 0 / b' 1) ^ 8 = (w (b' 0 / b' 1) ^ 2) ^ 4 by rw [← pow_mul]]
        exact pow_le_pow_left' h_step_8279 4
      rcases (aux_sym_2097 (mul_ne_zero (pow_ne_zero _ hY) h_step_37854) (pow_ne_zero _ h_step_37854)).1 h_step_21241 with h | h
      · rw [aux_lem_10854 (pow_ne_zero _ hY) h_step_37854, aux_lem_27474 hY, aux_lem_27474 h_step_37854, h0] at h
        push_cast at h
        exact ValuationDerivationNs7.aux_lt_lem_1288 (by linarith)
      · obtain ⟨hlg, aux_sym_1338⟩ := h
        rw [aux_lem_10337 (pow_ne_zero _ hY) h_step_37854, aux_eq_lem_11043 hY, aux_eq_lem_11043 h_step_37854] at aux_sym_1338
        rw [aux_lem_10854 (pow_ne_zero _ hY) h_step_37854, aux_lem_27474 hY, aux_lem_27474 h_step_37854, h0] at hlg
        push_cast at aux_sym_1338 hlg
        refine (aux_sym_6745 hY one_ne_zero).2 (.inr ⟨?_, ?_⟩)
        · rw [aux_sym_1385]; linarith
        · rw [aux_lem_10182]; linarith

theorem of_derivation_lem_48 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (ψ : F) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (h2 : (2 : F) ≠ 0)
    (hl : lam D u ≠ 0) :
    aux_sym_8124 D δ u - aux_sym_8124 D δ' u =
      (δ (u 0 / u 1) - δ' (u 0 / u 1) - ψ * D (u 0 / u 1)) / (2 * (u 0 / u 1)) -
        (δ (u 1 / u 3) - δ' (u 1 / u 3) - ψ * D (u 1 / u 3)) / (2 * (u 1 / u 3)) * aux_sym_6470 D u := by
  have hg : u 0 / u 1 ≠ 0 := div_ne_zero (hu 0) (hu 1)
  have hh : u 1 / u 3 ≠ 0 := div_ne_zero (hu 1) (hu 3)
  simp only [aux_sym_8124, aux_sym_4775, symbol, aux_sym_6470, lam, aux_sym_165] at hl ⊢
  generalize u 0 / u 1 = g at hg hl ⊢
  generalize u 1 / u 3 = h at hh hl ⊢
  have h_step_39816 : D h ≠ 0 := by
    intro e
    simp [e] at hl
  field_simp
  ring

theorem le_of_valuation_lem_362 {F : Type} [Field F] (v : Valuation F Γ) (x g : F)
    (h : v x ≤ v 2 * v g) : v (x / (2 * g)) ≤ 1 := by
  rw [map_div₀, map_mul]
  exact div_le_one_of_le₀ h zero_le

theorem aux_lt_lem_723 {X T A J : Γ} (hX : X ≠ 0) (h_step_53387 : X ≤ max 1 T) (h_step_37854 : A ≠ 0)
    (h_step_42651 : aux_sym_9748 A = 0) (h_step_4202 : aux_sym_9748 (A * T ^ 8) = 0) (hA : A < 1) (ht : A * T ^ 8 < 1)
    (hj : 1 ≤ A * J ^ 8) : aux_sym_6360 X < aux_sym_6360 J := by
  have aux_sym_5952 : J ≠ 0 := by
    rintro rfl
    simp at hj
  have h_step_22731 : aux_sym_6360 A < 0 := by
    rcases (aux_sym_6745 h_step_37854 one_ne_zero).1 hA with c | ⟨_, c⟩
    · simpa [aux_sym_1385] using c
    · rw [aux_lem_10182, h_step_42651] at c
      exact absurd c (lt_irrefl 0)
  have h_step_37372 : A * J ^ 8 ≠ 0 := mul_ne_zero h_step_37854 (pow_ne_zero _ aux_sym_5952)
  have h_step_10623 := aux_lem_27474 aux_sym_5952 8
  push_cast at h_step_10623
  have h_step_27118 : 0 ≤ aux_sym_6360 A + 8 * aux_sym_6360 J := by
    rcases (aux_sym_2097 one_ne_zero h_step_37372).1 hj with c | ⟨c, _⟩
    · rw [aux_sym_1385, aux_lem_10854 h_step_37854 (pow_ne_zero _ aux_sym_5952), h_step_10623] at c
      linarith
    · rw [aux_sym_1385, aux_lem_10854 h_step_37854 (pow_ne_zero _ aux_sym_5952), h_step_10623] at c
      linarith
  have hX1 : X ≤ 1 → aux_sym_6360 X ≤ 0 := by
    intro h
    rcases (aux_sym_2097 hX one_ne_zero).1 h with c | ⟨c, _⟩
    · rw [aux_sym_1385] at c
      linarith
    · rw [aux_sym_1385] at c
      linarith
  by_cases hT : T = 0
  · subst hT
    rw [max_eq_left zero_le] at h_step_53387
    have := hX1 h_step_53387
    linarith
  · have h_step_44646 : A * T ^ 8 ≠ 0 := mul_ne_zero h_step_37854 (pow_ne_zero _ hT)
    have h_step_2578 := aux_lem_27474 hT 8
    push_cast at h_step_2578
    have h_step_27572 : aux_sym_6360 A + 8 * aux_sym_6360 T < 0 := by
      rcases (aux_sym_6745 h_step_44646 one_ne_zero).1 ht with c | ⟨_, c⟩
      · rw [aux_sym_1385, aux_lem_10854 h_step_37854 (pow_ne_zero _ hT), h_step_2578] at c
        exact c
      · rw [aux_lem_10182, h_step_4202] at c
        exact absurd c (lt_irrefl 0)
    rcases le_max_iff.1 h_step_53387 with h | h
    · have := hX1 h
      linarith
    · rcases (aux_sym_2097 hX hT).1 h with c | ⟨c, _⟩
      · linarith
      · linarith

theorem eq_of_derivation_lem_658 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] {D :
    Derivation K F F}
    (S : aux_sym_348 2 K F D) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (hA : S.aux_sym_6643 (u 0 / u 1) < 1)
    (ht : S.aux_sym_6643 (u 0 / u 1 * aux_sym_6470 D u ^ 8) < 1) (d : S.Dir)
    (hj : 1 ≤ S.aux_sym_6643 (u 0 / u 1 * aux_sym_8124 D (S.δ d) u ^ 8)) (d' : S.Dir) :
    S.w d' (u 0 / u 1 * aux_sym_8124 D (S.δ d') u ^ 8) = S.w d' (u 0 / u 1 * aux_sym_8124 D (S.δ d) u ^ 8) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  obtain ⟨φ', hφ'⟩ := S.compat d'
  simp only [Nat.cast_ofNat] at hφ hφ'
  suffices key : S.w d' (aux_sym_8124 D (S.δ d') u) = S.w d' (aux_sym_8124 D (S.δ d) u) by
    rw [map_mul, map_mul, map_pow, map_pow, key]
  by_cases hab : aux_sym_8124 D (S.δ d) u = aux_sym_8124 D (S.δ d') u
  · rw [hab]
  have h_step_15702 : (2 : F) ≠ 0 := by
    have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [e]
    exact (map_ne_zero (algebraMap K F)).2 two_ne_zero
  have hl : lam D u ≠ 0 := by
    intro hl
    apply hab
    simp [aux_sym_8124, hl]
  have hd := of_derivation_lem_48 D (S.δ d) (S.δ d') (φ - φ') u hu h_step_15702 hl
  have aux_sym_7917 : ∀ g, S.aux_sym_6643 (S.δ d g - S.δ d' g - (φ - φ') * D g) ≤ S.aux_sym_6643 2 * S.aux_sym_6643 g := by
    intro g
    have e : S.δ d g - S.δ d' g - (φ - φ') * D g =
        (S.δ d g - S.δ0 g - φ * D g) - (S.δ d' g - S.δ0 g - φ' * D g) := by ring
    rw [e]
    exact (Valuation.map_sub _ _ _).trans (max_le (hφ g) (hφ' g))
  have hX : S.aux_sym_6643 (aux_sym_8124 D (S.δ d) u - aux_sym_8124 D (S.δ d') u) ≤ max 1 (S.aux_sym_6643 (aux_sym_6470 D u)) := by
    rw [hd]
    refine (Valuation.map_sub _ _ _).trans (max_le_max ?_ ?_)
    · exact le_of_valuation_lem_362 _ _ _ (aux_sym_7917 _)
    · rw [map_mul]
      exact mul_le_of_le_one_left'
        (le_of_valuation_lem_362 _ _ _ (aux_sym_7917 _))
  have aux_sym_8036 : aux_sym_8124 D (S.δ d) u - aux_sym_8124 D (S.δ d') u ≠ 0 := sub_ne_zero.2 hab
  have h_step_37854 : S.aux_sym_6643 (u 0 / u 1) ≠ 0 := (Valuation.ne_zero_iff _).2 (div_ne_zero (hu 0) (hu 1))
  have h_step_4202 := S.aux_sym_4058 (u 0 / u 1 * aux_sym_6470 D u ^ 8)
  rw [map_mul, map_pow] at h_step_4202 ht hj
  have hlt := aux_lt_lem_723 ((Valuation.ne_zero_iff _).2 aux_sym_8036) hX h_step_37854 (S.aux_sym_4058 _) h_step_4202 hA ht hj
  have ha0 : aux_sym_8124 D (S.δ d) u ≠ 0 := by
    intro e
    rw [e, map_zero] at hj
    simp at hj
  have hw : S.w d' (aux_sym_8124 D (S.δ d) u - aux_sym_8124 D (S.δ d') u) < S.w d' (aux_sym_8124 D (S.δ d) u) := by
    refine (aux_sym_6745 ((Valuation.ne_zero_iff _).2 aux_sym_8036) ((Valuation.ne_zero_iff _).2 ha0)).2 (.inl ?_)
    rw [S.size, S.size]
    exact hlt
  have e : aux_sym_8124 D (S.δ d') u = aux_sym_8124 D (S.δ d) u - (aux_sym_8124 D (S.δ d) u - aux_sym_8124 D (S.δ d') u) := by ring
  rw [e]
  exact Valuation.map_sub_eq_of_lt_left _ hw

theorem lt_of_derivation_lem_9 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B :
    Set F}
    {T : (F → F) → (F → F) → Set F} (C : AuxNs2334 D B T) (P : Set C.V) (val : (Σ x, (C.S x).Dir) → Γ)
    (h1 : ∀ x ∈ P, ∀ d, val ⟨x, d⟩ ≠ 0 → 0 ≤ aux_sym_6360 (val ⟨x, d⟩) →
      (∀ d', val ⟨x, d'⟩ ≠ 0 ∧ aux_sym_6360 (val ⟨x, d'⟩) = aux_sym_6360 (val ⟨x, d⟩)) ∧
      ((∀ d', 0 ≤ aux_sym_9748 (val ⟨x, d'⟩)) → ∀ d', aux_sym_9748 (val ⟨x, d'⟩) = 0))
    (h2 : ∀ e e', C.Edge e e' → e.1 ∈ P → val e ≠ 0 → val e' ≠ 0 ∧ aux_sym_9748 (val e') = -aux_sym_9748 (val e) ∧
      ∃ l : ℝ, 0 < l ∧ aux_sym_6360 (val e') = aux_sym_6360 (val e) - l * aux_sym_9748 (val e))
    (h3 : ∀ x ∈ P, ∀ d, (¬ ∃ e', C.Edge ⟨x, d⟩ e') → 0 ≤ aux_sym_9748 (val ⟨x, d⟩))
    (h4 : ∀ e e', C.Edge e e' → e.1 ∈ P → e'.1 ∉ P → val e' < 1)
    (hout : ∃ x, x ∉ P) (e : Σ x, (C.S x).Dir) (he : e.1 ∈ P) (aux_sym_8036 : val e ≠ 0) : aux_sym_6360 (val e) < 0 :=
        by
  by_contra hc
  rw [not_lt] at hc
  have := C.finite
  let A : Set C.V := {x | x ∈ P ∧ ∃ d, val ⟨x, d⟩ ≠ 0 ∧ 0 ≤ aux_sym_6360 (val ⟨x, d⟩)}
  let m : C.V → ℝ := fun x => if h : x ∈ A then aux_sym_6360 (val ⟨x, h.2.choose⟩) else 0
  have hm : ∀ x ∈ P, ∀ d, val ⟨x, d⟩ ≠ 0 → 0 ≤ aux_sym_6360 (val ⟨x, d⟩) → m x = aux_sym_6360 (val ⟨x, d⟩) :=
    fun x hx d n c => by
      have h : x ∈ A := ⟨hx, d, n, c⟩
      simp only [m, dif_pos h]
      exact ((h1 x hx d n c).1 _).2
  obtain ⟨x0, ⟨hx0, d0, n1, aux_sym_8407⟩, hx⟩ :=
    Set.exists_max_image A m (Set.toFinite _) ⟨e.1, he, e.2, aux_sym_8036, hc⟩
  rw [hm x0 hx0 d0 n1 aux_sym_8407] at hx
  set M := aux_sym_6360 (val ⟨x0, d0⟩)
  have top : ∀ x ∈ P, (∃ d, val ⟨x, d⟩ ≠ 0 ∧ aux_sym_6360 (val ⟨x, d⟩) = M) →
      ∀ d, val ⟨x, d⟩ ≠ 0 ∧ aux_sym_6360 (val ⟨x, d⟩) = M ∧ aux_sym_9748 (val ⟨x, d⟩) = 0 := by
    rintro x hxP ⟨d, n, c⟩
    obtain ⟨p, q⟩ := h1 x hxP d n (by rw [c]; exact aux_sym_8407)
    refine fun d' => ⟨(p d').1, (p d').2.trans c, q (fun d' => ?_) d'⟩
    by_cases hE : ∃ e', C.Edge ⟨x, d'⟩ e'
    · obtain ⟨e', aux_sym_7719⟩ := hE
      obtain ⟨n', -, l, hl, el⟩ := h2 _ _ aux_sym_7719 hxP (p d').1
      by_contra hn
      have : (aux_sym_9748 (val ⟨x, d'⟩) : ℝ) < 0 := by exact_mod_cast not_le.1 hn
      have lt : M < aux_sym_6360 (val e') := by rw [el, (p d').2, c]; nlinarith
      by_cases hP' : e'.1 ∈ P
      · have aux_sym_1749 : 0 ≤ aux_sym_6360 (val ⟨e'.1, e'.2⟩) := aux_sym_8407.trans lt.le
        exact absurd (hm e'.1 hP' e'.2 n' aux_sym_1749 ▸ hx e'.1 ⟨hP', e'.2, n', aux_sym_1749⟩) (not_le.2 lt)
      · have h_step_14482 : 1 < val e' := (aux_sym_6745 one_ne_zero n').2 (.inl (by rw [aux_sym_1385]; linarith))
        exact absurd (h4 _ _ aux_sym_7719 hxP hP') (not_lt.2 h_step_14482.le)
    · exact h3 x hxP d' hE
  have all := aux_lem_26346 C (fun x => x ∈ P ∧ ∃ d, val ⟨x, d⟩ ≠ 0 ∧ aux_sym_6360 (val ⟨x, d⟩) = M)
    (fun e e' aux_sym_7719 h => by
      obtain ⟨n, c, o⟩ := top _ h.1 h.2 e.2
      obtain ⟨n', o', l, -, el⟩ := h2 _ _ aux_sym_7719 h.1 n
      have aux_sym_2908 : aux_sym_6360 (val e') = M := by
        rw [el, show aux_sym_9748 (val e) = 0 from o, show aux_sym_6360 (val e) = M from c]; simp
      have hP' : e'.1 ∈ P := by
        by_contra hP'
        have aux_sym_543 : aux_sym_9748 (val e') = 0 := by rw [o', show aux_sym_9748 (val e) = 0 from o]; simp
        exact absurd (h4 _ _ aux_sym_7719 h.1 hP')
          (not_lt.2 (aux_le_lem_6031 n' (by rw [aux_sym_2908]; exact aux_sym_8407) aux_sym_543))
      exact ⟨hP', e'.2, n', aux_sym_2908⟩) ⟨hx0, d0, n1, rfl⟩
  obtain ⟨y, hy⟩ := hout
  exact hy (all y).1

theorem aux_ne_zero_lem_1109 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  intro h
  apply two_ne_zero (α := K)
  apply (algebraMap K F).injective
  rw [map_ofNat, h, map_zero]

theorem eq_zero_of_derivation_lem_107 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (g : F) (a : Fin 4 → F) :
    aux_sym_9748 (S.aux_sym_6643 g / aux_sym_4 S.aux_sym_6643 a ^ 2) = 0 := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty fun i => S.aux_sym_6643 (a i)
  unfold aux_sym_4
  rw [hi, ← map_pow, ← map_div₀]
  exact S.aux_sym_4058 _

theorem eq_zero_of_derivation_lem_115 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (u : Fin 4 → F) : aux_sym_9748 (aux_sym_6666 D S.aux_sym_6643 S.δ0 u) = 0 := by
  unfold aux_sym_6666
  rcases max_choice (aux_sym_7712 D S.aux_sym_6643 S.δ0 u) (aux_sym_7712 D S.aux_sym_6643 S.δ0 (aux_sym_648 u)) with h | h <;> rw [h] <;>
    · unfold aux_sym_7712 aux_sym_9215; exact eq_zero_of_derivation_lem_107 S _ _

theorem eq_of_derivation_lem_159 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {B : Set F} (C : AuxNs2334 D B fun δ _ => finsetDef_2 D δ u)
    (y z : C.V) : (C.S y).aux_sym_6643 2 = (C.S z).aux_sym_6643 2 := by
  have h2 := aux_ne_zero_lem_1109 (K := K) (F := F)
  have hc : ∀ x d, aux_sym_9748 ((C.S x).w d 2) = 0 := fun x d => by
    have := (C.S x).const d 2
    rwa [map_ofNat] at this
  refine aux_lem_26346 C (fun x => (C.S x).aux_sym_6643 2 = (C.S z).aux_sym_6643 2) (fun e e' he h => ?_) rfl y
  have hm : (2 : F) ∈ finsetDef_2 D ((C.S e.1).δ e.2) u := by
    unfold finsetDef_2
    exact aux_mem_lem_1255 (by norm_num) (List.mem_append_left _ (by unfold aux_sym_6426.aux_sym_1281; simp))
  have n : (C.S e.1).w e.2 2 ≠ 0 := by simpa using h2
  obtain ⟨-, l, -, hl⟩ := aux_ne_zero_lem_763 C he hm n
  rw [← h]
  refine aux_eq_lem_1849 (by simpa using h2) (by simpa using h2) ?_ (by rw [(C.S _).aux_sym_4058, (C.S _).aux_sym_4058])
  rw [← (C.S e'.1).size e'.2, hl, hc, (C.S e.1).size]
  simp

theorem eq_of_valuation_derivation_lem_183 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) :
    ∃ g, aux_sym_7712 D w δ b = w g := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun i => w (aux_sym_9590 w b i)
  unfold aux_sym_7712 aux_sym_9215
  refine ⟨aux_sym_9590 w b 0 * aux_sym_9590 w b 1 * aux_sym_3429 D δ (aux_sym_9590 w b)
    (if w (aux_sym_9590 w b 0) < w (aux_sym_9590 w b 1) then 1 / 7 else 0) ^ 4 / aux_sym_9590 w b j ^ 2, ?_⟩
  rw [map_div₀, map_pow]
  unfold aux_sym_4
  rw [hj]

theorem ne_zero_of_valuation_derivation_lem_10 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w w' : Valuation F Γ} (δ : F → F) {b : Fin 4 → F}
    (hb : ∀ i, b i ≠ 0) (hc : ∀ i j, w (b i) < w (b j) ↔ w' (b i) < w' (b j))
    (h : aux_sym_7712 D w δ b ≠ 0) : aux_sym_7712 D w' δ b ≠ 0 := by
  have hs : aux_sym_9590 w b = aux_sym_9590 w' b := by unfold aux_sym_9590; simp only [hc 1 0, hc 3 2]
  obtain ⟨aux_sym_5270, e0⟩ : ∃ k, aux_sym_9590 w' b 0 = b k := ⟨_, rfl⟩
  obtain ⟨aux_sym_5336, e1⟩ : ∃ k, aux_sym_9590 w' b 1 = b k := ⟨_, rfl⟩
  unfold aux_sym_7712 aux_sym_9215 at h ⊢
  rw [hs, e0, e1] at h
  simp only [hc aux_sym_5270 aux_sym_5336] at h
  rw [e0, e1]
  refine div_ne_zero (fun h0 => h ?_) (pow_ne_zero _ ?_)
  · rw [map_eq_zero] at h0
    rw [h0, map_zero, zero_div]
  · unfold aux_sym_4
    refine (lt_of_lt_of_le ?_
      (Finset.le_sup (f := fun i => w' (aux_sym_9590 w' b i)) (Finset.mem_univ 0))).ne'
    simpa [e0, zero_lt_iff] using hb aux_sym_5270

theorem eq_of_derivation_lem_227 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hs : aux_sym_6426.aux_sym_9970 D u) {B : Set F}
    (C : AuxNs2334 D B fun δ _ => finsetDef_2 D δ u) (e e' : Σ x, (C.S x).Dir) (he : C.Edge e e')
    (b : Fin 4 → F) (aux_sym_4348 : b ∈ [u, aux_sym_648 u]) {M : Γ} (aux_sym_7333 : M ≠ 0) (hMod : aux_sym_9748 M = 0)
    (h : aux_sym_7712 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) b = M) :
    aux_sym_7712 D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) b = M := by
  obtain ⟨len, -, hBe⟩ := lt_of_derivation_lem_43 hs C e e' he
  obtain ⟨h_step_15650, h_step_18928⟩ := hBe b aux_sym_4348
  rw [h, hMod] at h_step_15650 h_step_18928
  simp only [neg_zero, Int.cast_zero, mul_zero, sub_zero] at h_step_15650 h_step_18928
  obtain ⟨hδ, -, l, -, hg⟩ := C.edge e e' he
  have aux_sym_5513 : (C.S e.1).δ e.2 = (C.S e'.1).δ e'.2 := hδ
  have hbu : ∀ i, ∃ k, b i = u k := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at aux_sym_4348
    rcases aux_sym_4348 with rfl | rfl
    · exact fun i => ⟨i, rfl⟩
    · intro i; fin_cases i
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
  have h_step_8747 : ∀ i, b i ≠ 0 := fun i => by
    obtain ⟨k, hk⟩ := hbu i
    rw [hk]
    exact hs.ne k
  have hmem : ∀ i j, b j / b i ∈ finsetDef_2 D ((C.S e.1).δ e.2) u := fun i j => by
    obtain ⟨k, hk⟩ := hbu i
    obtain ⟨k', hk'⟩ := hbu j
    rw [hk, hk']
    exact mem_of_list_lem_32 (by norm_num) (List.mem_append_left _ (mem_of_derivation_lem D _ u k'))
      (List.mem_append_left _ (mem_of_derivation_lem D _ u k)) (hs.ne k)
  have hcmp : ∀ i j, (C.S e.1).w e.2 (b i) < (C.S e.1).w e.2 (b j) ↔
      (C.S e'.1).w e'.2 (b i) < (C.S e'.1).w e'.2 (b j) := fun i j => by
    have := (hg _ (hmem i j)).2.2
    rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa using h_step_8747 i)),
      div_le_one₀ (zero_lt_iff.2 (by simpa using h_step_8747 i))] at this
    rw [← not_le, ← not_le, this]
  have hne' : aux_sym_7712 D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) b ≠ 0 := by
    rw [← aux_sym_5513]
    exact ne_zero_of_valuation_derivation_lem_10 D _ h_step_8747 hcmp (by rw [h]; exact aux_sym_7333)
  exact aux_eq_lem_1849 hne' aux_sym_7333 h_step_18928 (h_step_15650.trans hMod.symm)

theorem eq_of_derivation_lem_239 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hs : aux_sym_6426.aux_sym_9970 D u)
    (hu : auxDef_14074 K u fun _ e => e = 0 ∨ 7 ≤ e) {B : Set F} (hB : aux_sym_3174 D u ⊆ B)
    (C : AuxNs2334 D B fun δ _ => finsetDef_2 D δ u) {L Θ : Γ} (hN : ∀ x, auxDef_8484 u (C.S x) L Θ)
    (aux_sym_5944 : ∀ x, auxDef_7717 u (C.S x) Θ) (h_step_16762 : auxDef_10568) (h_step_52333 : auxDef_13485) (h_step_26938 : auxDef_13461) (x : C.V)
    (hx : ∀ y, aux_sym_6666 D (C.S y).aux_sym_6643 (C.S y).δ0 u ≤ aux_sym_6666 D (C.S x).aux_sym_6643 (C.S x).δ0 u) (b : Fin 4 → F)
    (hb : b ∈ [u, aux_sym_648 u]) (z : C.V) (d0 : (C.S z).Dir)
    (h0 : aux_sym_7712 D ((C.S z).w d0) ((C.S z).δ d0) b = aux_sym_6666 D (C.S x).aux_sym_6643 (C.S x).δ0 u)
    (hQ : aux_sym_6360 ((C.S z).aux_sym_6643 (b 0)) ≠ aux_sym_6360 ((C.S z).aux_sym_6643 (b 1))) :
    ∀ d, aux_sym_7712 D ((C.S z).w d) ((C.S z).δ d) b = aux_sym_6666 D (C.S x).aux_sym_6643 (C.S x).δ0 u := by
  set M := aux_sym_6666 D (C.S x).aux_sym_6643 (C.S x).δ0 u with hM
  have hT := of_derivation_lem_216 hs hu hB C hN aux_sym_5944 h_step_16762 h_step_26938 x hx
  have h2 := aux_ne_zero_lem_1109 (K := K) (F := F)
  have hΘ : Θ ≠ 0 := (hN x).2.2.1
  have h_step_16030 : (C.S x).aux_sym_6643 2 ^ 4 * Θ ^ 2 ≤ M := hT.1
  have aux_sym_7333 : M ≠ 0 := fun h0 => mul_ne_zero (pow_ne_zero 4 (by simpa using h2))
    (pow_ne_zero 2 hΘ) (le_antisymm (h0 ▸ h_step_16030) zero_le')
  have hMod : aux_sym_9748 M = 0 := eq_zero_of_derivation_lem_115 _ u
  obtain ⟨-, Y, h_step_33655, h_step_38981, h_step_10406, h_step_24084⟩ := h_step_16762 K F D u hs (C.S z) L Θ (hN z) (aux_sym_5944 z)
  have h_step_9368 : Y < M := lt_of_lt_of_le h_step_10406
    (max_le (hx z) (by rw [eq_of_derivation_lem_159 C z x]; exact h_step_16030))
  have h_step_5897 : aux_sym_6360 Y < aux_sym_6360 M := by
    rcases (aux_sym_6745 h_step_33655 aux_sym_7333).1 h_step_9368 with h | ⟨-, h⟩
    · exact h
    · rw [hMod, h_step_38981] at h
      exact absurd h (lt_irrefl _)
  have hy := h_step_24084 d0 b hb
  rw [h0, max_eq_left h_step_9368.le] at hy
  have hy0 : Y < aux_sym_7712 D (C.S z).aux_sym_6643 (C.S z).δ0 b := by
    rcases lt_or_ge Y (aux_sym_7712 D (C.S z).aux_sym_6643 (C.S z).δ0 b) with h | hle
    · exact h
    rw [max_eq_right hle] at hy
    linarith
  rw [max_eq_left hy0.le] at hy
  have aux_sym_4616 : aux_sym_9748 (aux_sym_7712 D (C.S z).aux_sym_6643 (C.S z).δ0 b) = 0 := by
    obtain ⟨g, hg⟩ := eq_of_valuation_derivation_lem_183 D (C.S z).aux_sym_6643 (C.S z).δ0 b
    rw [hg]
    exact (C.S z).aux_sym_4058 g
  have heq : aux_sym_7712 D (C.S z).aux_sym_6643 (C.S z).δ0 b = M :=
    aux_eq_lem_1849 (zero_le'.trans_lt hy0).ne' aux_sym_7333 hy.symm (by rw [aux_sym_4616, hMod])
  have hyz : aux_sym_6666 D (C.S z).aux_sym_6643 (C.S z).δ0 u = M := by
    refine le_antisymm (hx z) ?_
    rw [← heq]
    have hb' := hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
    rcases hb' with h | h <;> rw [h] <;> unfold aux_sym_6666
    exacts [le_max_left _ _, le_max_right _ _]
  have hxz : ∀ y', aux_sym_6666 D (C.S y').aux_sym_6643 (C.S y').δ0 u ≤ aux_sym_6666 D (C.S z).aux_sym_6643 (C.S z).δ0 u :=
    fun y' => (hx y').trans hyz.ge
  have h_step_15173 := of_derivation_lem_216 hs hu hB C hN aux_sym_5944 h_step_16762 h_step_26938 z hxz
  have hnm := (eq_of_derivation_lem_746 hs (C.S z) (hN z) b hb hQ).1
  intro d
  rw [← hyz]
  exact h_step_52333 K F D u hs (C.S z) L Θ (hN z) (aux_sym_5944 z) h_step_15173 hnm b hb (heq.trans hyz.symm) d

theorem ne_zero_of_derivation_lem_4 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K
    F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : aux_sym_6426.aux_sym_9970 D u) (hu : auxDef_14074 K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {B : Set F} (hB : aux_sym_3174 D u ⊆ B) (C : AuxNs2334 D B fun δ _ => finsetDef_2 D δ u) {L Θ : Γ}
    (hN : ∀ x, auxDef_8484 u (C.S x) L Θ) (aux_sym_5944 : ∀ x, auxDef_7717 u (C.S x) Θ) (h_step_16762 : auxDef_10568) (h_step_52333 : auxDef_13485) (h_step_26938 :
        auxDef_13461)
    (x : C.V) (hx : ∀ y, aux_sym_6666 D (C.S y).aux_sym_6643 (C.S y).δ0 u ≤ aux_sym_6666 D (C.S x).aux_sym_6643 (C.S x).δ0 u) (b : Fin 4 →
        F)
    (hb : b ∈ [u, aux_sym_648 u]) (y : C.V) (d' : (C.S y).Dir)
    (hya : aux_sym_7712 D ((C.S y).w d') ((C.S y).δ d') b = aux_sym_6666 D (C.S x).aux_sym_6643 (C.S x).δ0 u)
    (hQ : aux_sym_6360 ((C.S y).aux_sym_6643 (b 0)) ≠ aux_sym_6360 ((C.S y).aux_sym_6643 (b 1))) :
    aux_sym_6666 D (C.S x).aux_sym_6643 (C.S x).δ0 u ≠ 0 ∧ aux_sym_9748 (aux_sym_6666 D (C.S x).aux_sym_6643 (C.S x).δ0 u) = 0 ∧
    ∀ z, Relation.ReflTransGen (fun z z' : C.V => aux_sym_6360 ((C.S z).aux_sym_6643 (b 0)) ≠ aux_sym_6360 ((C.S z).aux_sym_6643 (b 1)) ∧
      aux_sym_6360 ((C.S z').aux_sym_6643 (b 0)) ≠ aux_sym_6360 ((C.S z').aux_sym_6643 (b 1)) ∧ ∃ d d'', C.Edge ⟨z, d⟩ ⟨z', d''⟩) y z →
    ∀ d, aux_sym_7712 D ((C.S z).w d) ((C.S z).δ d) b = aux_sym_6666 D (C.S x).aux_sym_6643 (C.S x).δ0 u := by
  have hT := of_derivation_lem_216 hs hu hB C hN aux_sym_5944 h_step_16762 h_step_26938 x hx
  have h2 := aux_ne_zero_lem_1109 (K := K) (F := F)
  have hΘ : Θ ≠ 0 := (hN x).2.2.1
  have aux_sym_7333 : aux_sym_6666 D (C.S x).aux_sym_6643 (C.S x).δ0 u ≠ 0 := fun h0 =>
    mul_ne_zero (pow_ne_zero 4 (by simpa using h2)) (pow_ne_zero 2 hΘ)
      (le_antisymm (h0 ▸ hT.1) zero_le')
  have hMod := eq_zero_of_derivation_lem_115 (C.S x) u
  refine ⟨aux_sym_7333, hMod, fun z hz => ?_⟩
  induction hz with
  | refl => exact eq_of_derivation_lem_239 hs hu hB C hN aux_sym_5944 h_step_16762 h_step_52333 h_step_26938 x hx b hb y d' hya hQ
  | tail _ hr ih =>
    obtain ⟨-, hQ', d, d'', he⟩ := hr
    exact eq_of_derivation_lem_239 hs hu hB C hN aux_sym_5944 h_step_16762 h_step_52333 h_step_26938 x hx b hb _ d''
      (eq_of_derivation_lem_227 hs C _ _ he b hb aux_sym_7333 hMod (ih d)) hQ'

end ValuationDerivationNs7


theorem lt_of_derivation_lem_93 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : aux_sym_6426.aux_sym_9970 D u) (hu : auxDef_14074 K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {B : Set F} (hB : aux_sym_3174 D u ⊆ B) (C : AuxNs2334 D B fun δ _ => finsetDef_2 D δ u) {L Θ : Γ}
    (hN : ∀ x, auxDef_8484 u (C.S x) L Θ) (aux_sym_5944 : ∀ x, auxDef_7717 u (C.S x) Θ) (h_step_16762 : auxDef_10568) (h_step_52333 : auxDef_13485) (h_step_26938 :
        auxDef_13461) (x : C.V) (hM : AuxNs3684 u (C.S x))
    (hx : ∀ y, aux_sym_6666 D (C.S y).aux_sym_6643 (C.S y).δ0 u ≤ aux_sym_6666 D (C.S x).aux_sym_6643 (C.S x).δ0 u) (b : Fin 4 → F) (hb : b
        ∈ [u, aux_sym_648 u]) (y : C.V) (d' : (C.S y).Dir)
    (aux_sym_9899 : valuationDef_23 (C.S y) (C.q y d') (finsetDef_2 D ((C.S y).δ d') u) d')
    (hya : aux_sym_7712 D ((C.S y).w d') ((C.S y).δ d') b = aux_sym_6666 D (C.S x).aux_sym_6643 (C.S x).δ0 u)
    (aux_sym_1338 : aux_sym_9748 ((C.S y).w d' (aux_sym_9590 ((C.S y).w d') b 0 / aux_sym_9590 ((C.S y).w d') b 1)) ≠ 0) :
    (C.S y).w d' (aux_sym_9590 ((C.S y).w d') b 0 / aux_sym_9590 ((C.S y).w d') b 1 * aux_sym_8124 D ((C.S y).δ d') (aux_sym_9590 ((C.S
        y).w d') b) ^ 8) < 1 := by
  have aux_sym_989 : ∀ i, b i ≠ 0 := by
    rcases List.mem_cons.1 hb with rfl | h
    · exact hs.ne
    · rw [List.mem_singleton.1 h]
      intro i; fin_cases i <;> simp [aux_sym_648, hs.ne]
  have aux_sym_8090 : ∀ (w : Valuation F Γ) i, aux_sym_9590 w b i ≠ 0 := fun w i => by
    obtain ⟨j, hj⟩ := (ValuationDerivationNs7.eq_of_valuation_lem_398 w b i).1
    rw [hj]; exact aux_sym_989 j
  have aux_sym_5369 : ∀ z (d : (C.S z).Dir), aux_sym_6360 ((C.S z).w d (aux_sym_9590 ((C.S z).w d) b 0 / aux_sym_9590 ((C.S z).w d) b 1))
      =
      -|aux_sym_6360 ((C.S z).aux_sym_6643 (b 0)) - aux_sym_6360 ((C.S z).aux_sym_6643 (b 1))| := fun z d => by
    rw [(ValuationDerivationNs7.le_of_valuation_lem_155 _ b (aux_sym_989 0) (aux_sym_989 1)).2, (C.S z).size, (C.S z).size]
  have h_step_13577 : ∀ z (d : (C.S z).Dir), aux_sym_9748 ((C.S z).w d (aux_sym_9590 ((C.S z).w d) b 0 / aux_sym_9590 ((C.S z).w d) b
      1)) ≠ 0 →
      (C.S z).w d (aux_sym_9590 ((C.S z).w d) b 0 / aux_sym_9590 ((C.S z).w d) b 1) < 1 := fun z d h =>
    lt_of_le_of_ne (ValuationDerivationNs7.le_of_valuation_lem_155 _ b (aux_sym_989 0) (aux_sym_989 1)).1 fun e => h (by rw [e,
        aux_lem_10182])
  by_cases h_step_34435 : aux_sym_6360 ((C.S y).aux_sym_6643 (b 0)) = aux_sym_6360 ((C.S y).aux_sym_6643 (b 1))
  · refine (ValuationDerivationNs7.lt_of_derivation_lem_134 hs (C.S y) (hN y) d' b hb (h_step_13577 y d' aux_sym_1338) ?_).2
    rw [aux_sym_5369, h_step_34435, sub_self, abs_zero, neg_zero]
  obtain ⟨h_step_33655, h_step_38981, h_step_37212⟩ := ValuationDerivationNs7.ne_zero_of_derivation_lem_4 hs hu hB C hN aux_sym_5944 h_step_16762 h_step_52333 h_step_26938 x
      hx b hb y d' hya h_step_34435
  set R : C.V → C.V → Prop := fun z z' => aux_sym_6360 ((C.S z).aux_sym_6643 (b 0)) ≠ aux_sym_6360 ((C.S z).aux_sym_6643 (b 1)) ∧
    aux_sym_6360 ((C.S z').aux_sym_6643 (b 0)) ≠ aux_sym_6360 ((C.S z').aux_sym_6643 (b 1)) ∧ ∃ d d'', C.Edge ⟨z, d⟩ ⟨z', d''⟩ with hR
  set P : Set C.V := {z | Relation.ReflTransGen R y z} with hP
  have hPQ : ∀ z ∈ P, aux_sym_6360 ((C.S z).aux_sym_6643 (b 0)) ≠ aux_sym_6360 ((C.S z).aux_sym_6643 (b 1)) := fun z hz => by
    induction hz with
    | refl => exact h_step_34435
    | tail _ h _ => exact h.2.1
  have hxP : x ∉ P := fun h => (ValuationDerivationNs7.eq_of_derivation_lem_746 hs (C.S x) (hN x) b hb (hPQ x
      h)).1 hM
  let aux_sym_415 : (Σ z, (C.S z).Dir) → Γ := fun e => (C.S e.1).w e.2
    (aux_sym_9590 ((C.S e.1).w e.2) b 0 / aux_sym_9590 ((C.S e.1).w e.2) b 1 * aux_sym_6470 D (aux_sym_9590 ((C.S e.1).w e.2) b) ^ 8)
  let h_step_49812 : (Σ z, (C.S z).Dir) → Γ := fun e => (C.S e.1).w e.2
    (aux_sym_9590 ((C.S e.1).w e.2) b 0 / aux_sym_9590 ((C.S e.1).w e.2) b 1 *
      aux_sym_8124 D ((C.S e.1).δ e.2) (aux_sym_9590 ((C.S e.1).w e.2) b) ^ 8)
  have h_step_44630 : ∀ e e', C.Edge e e' → e.1 ∈ P → aux_sym_415 e ≠ 0 → aux_sym_415 e' ≠ 0 ∧ aux_sym_9748 (aux_sym_415 e') = -aux_sym_9748 (aux_sym_415 e)
      ∧
      ∃ l : ℝ, 0 < l ∧ aux_sym_6360 (aux_sym_415 e') = aux_sym_6360 (aux_sym_415 e) - l * aux_sym_9748 (aux_sym_415 e) := fun e e' he _ aux_sym_8036 => by
    obtain ⟨h_step_3689, -, l, hl, hg⟩ := ValuationDerivationNs7.lt_of_derivation_lem_67 hs C e e' he b hb
    have := hg _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only [aux_sym_415] at aux_sym_8036 ⊢
    rw [h_step_3689]
    exact ⟨by simpa using aux_sym_8036, this.1, l, hl, this.2⟩
  have h_step_36780 : ∀ e e', C.Edge e e' → e.1 ∈ P → h_step_49812 e ≠ 0 → h_step_49812 e' ≠ 0 ∧ aux_sym_9748 (h_step_49812 e') = -aux_sym_9748 (h_step_49812 e)
      ∧
      ∃ l : ℝ, 0 < l ∧ aux_sym_6360 (h_step_49812 e') = aux_sym_6360 (h_step_49812 e) - l * aux_sym_9748 (h_step_49812 e) := fun e e' he _ aux_sym_8036 => by
    obtain ⟨h_step_3689, hδ, l, hl, hg⟩ := ValuationDerivationNs7.lt_of_derivation_lem_67 hs C e e' he b hb
    have := hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    simp only [h_step_49812] at aux_sym_8036 ⊢
    rw [h_step_3689, hδ]
    exact ⟨by simpa using aux_sym_8036, this.1, l, hl, this.2⟩
  have h3 : ∀ z ∈ P, ∀ d, (¬ ∃ e', C.Edge ⟨z, d⟩ e') → 0 ≤ aux_sym_9748 (aux_sym_415 ⟨z, d⟩) ∧ 0 ≤ aux_sym_9748 (h_step_49812 ⟨z, d⟩)
      :=
      fun z hz d hno => by
    rcases C.kinds z d with h | h | h
    · exact absurd h hno
    · exact ValuationDerivationNs7.le_of_derivation_lem_135 hs hB (C.S z) (C.q z d) d h b hb
    · exact ValuationDerivationNs7.le_of_derivation_lem_16 hs hu (C.S z) (hN z) h_step_26938 d (C.q z d) h b hb
        (by rw [h_step_37212 z hz d]; exact h_step_33655) (by rw [h_step_37212 z hz d]; exact h_step_38981)
  have h4 : ∀ e e', C.Edge e e' → e.1 ∈ P → e'.1 ∉ P → aux_sym_415 e' < 1 ∧ h_step_49812 e' < 1 := fun e e' he hP1
      hP2 => by
    have hQ' : aux_sym_6360 ((C.S e'.1).aux_sym_6643 (b 0)) = aux_sym_6360 ((C.S e'.1).aux_sym_6643 (b 1)) := by
      by_contra aux_sym_8036
      exact hP2 (Relation.ReflTransGen.tail hP1 ⟨hPQ _ hP1, aux_sym_8036, e.2, e'.2, he⟩)
    obtain ⟨h_step_3689, -, l, hl, hg⟩ := ValuationDerivationNs7.lt_of_derivation_lem_67 hs C e e' he b hb
    obtain ⟨ho, hlg⟩ := hg _ (List.mem_cons_self ..)
    have h0 : aux_sym_6360 ((C.S e'.1).w e'.2 (aux_sym_9590 ((C.S e'.1).w e'.2) b 0 / aux_sym_9590 ((C.S e'.1).w e'.2) b 1)) = 0
        := by
      rw [aux_sym_5369, hQ', sub_self, abs_zero, neg_zero]
    have hneg : aux_sym_6360 ((C.S e.1).w e.2 (aux_sym_9590 ((C.S e.1).w e.2) b 0 / aux_sym_9590 ((C.S e.1).w e.2) b 1)) < 0 :=
        by
      rw [aux_sym_5369]; exact neg_neg_iff_pos.2 (abs_pos.2 (sub_ne_zero.2 (hPQ _ hP1)))
    have h_step_15650 : aux_sym_9748 ((C.S e'.1).w e'.2 (aux_sym_9590 ((C.S e'.1).w e'.2) b 0 / aux_sym_9590 ((C.S e'.1).w e'.2) b 1)) ≠
        0 := by
      rw [h_step_3689, ho]
      intro h
      rw [neg_eq_zero] at h
      have h_step_51736 := h0
      rw [h_step_3689, hlg, h] at h_step_51736
      simp only [Int.cast_zero, mul_zero, sub_zero] at h_step_51736
      linarith
    exact ValuationDerivationNs7.lt_of_derivation_lem_134 hs (C.S e'.1) (hN e'.1) e'.2 b hb (h_step_13577 _ _ h_step_15650) h0
  have hT : ∀ e : Σ z, (C.S z).Dir, e.1 ∈ P → aux_sym_415 e ≠ 0 → aux_sym_6360 (aux_sym_415 e) < 0 := by
    refine ValuationDerivationNs7.lt_of_derivation_lem_9 C P aux_sym_415 (fun z hz d aux_sym_8036 _ => ?_) h_step_44630 (fun z hz d hno
        => (h3 z hz d hno).1)
      (fun e e' he h1 h2 => (h4 e e' he h1 h2).1) ⟨x, hxP⟩
    have hc := (ValuationDerivationNs7.eq_of_derivation_lem_746 hs (C.S z) (hN z) b hb (hPQ z hz)).2
    have aux_sym_6589 : ∀ d', aux_sym_415 ⟨z, d'⟩ = (C.S z).w d' (aux_sym_9590 (C.S z).aux_sym_6643 b 0 / aux_sym_9590 (C.S z).aux_sym_6643 b 1 *
        aux_sym_6470 D (aux_sym_9590 (C.S z).aux_sym_6643 b) ^ 8) := fun d' => by simp only [aux_sym_415]; rw [hc d']
    simp only [aux_sym_6589] at aux_sym_8036 ⊢
    exact ⟨fun d' => ⟨by simpa using aux_sym_8036, by rw [(C.S z).size, (C.S z).size]⟩,
      fun h => ValuationDerivationNs7.eq_zero_of_derivation_lem_56 (C.S z) _ h⟩
  have aux_sym_5952 : ∀ e : Σ z, (C.S z).Dir, e.1 ∈ P → h_step_49812 e ≠ 0 → aux_sym_6360 (h_step_49812 e) < 0 := by
    refine ValuationDerivationNs7.lt_of_derivation_lem_9 C P h_step_49812 (fun z hz d aux_sym_8036 hlg => ?_) h_step_36780 (fun z hz d
        hno => (h3 z hz d hno).2)
      (fun e e' he h1 h2 => (h4 e e' he h1 h2).2) ⟨x, hxP⟩
    have hc := (ValuationDerivationNs7.eq_of_derivation_lem_746 hs (C.S z) (hN z) b hb (hPQ z hz)).2
    set b' := aux_sym_9590 (C.S z).aux_sym_6643 b with hb'
    have aux_sym_6589 : ∀ d', h_step_49812 ⟨z, d'⟩ = (C.S z).w d' (b' 0 / b' 1 * aux_sym_8124 D ((C.S z).δ d') b' ^ 8) := fun d'
        => by
      simp only [h_step_49812]; rw [hc d']
    have hA : (C.S z).aux_sym_6643 (b' 0 / b' 1) < 1 := by
      refine ValuationDerivationNs7.aux_lt_lem_1288 ?_
      rw [(ValuationDerivationNs7.le_of_valuation_lem_155 _ b (aux_sym_989 0) (aux_sym_989 1)).2]
      exact neg_neg_iff_pos.2 (abs_pos.2 (sub_ne_zero.2 (hPQ _ hz)))
    have ht : (C.S z).aux_sym_6643 (b' 0 / b' 1 * aux_sym_6470 D b' ^ 8) < 1 := by
      by_cases h0 : b' 0 / b' 1 * aux_sym_6470 D b' ^ 8 = 0
      · rw [h0, map_zero]; exact zero_lt_one
      have h_step_37996 : aux_sym_415 ⟨z, d⟩ = (C.S z).w d (b' 0 / b' 1 * aux_sym_6470 D b' ^ 8) := by simp only [aux_sym_415]; rw
          [hc d]
      have := hT ⟨z, d⟩ hz (by rw [h_step_37996]; simpa using h0)
      rw [h_step_37996, (C.S z).size] at this
      exact ValuationDerivationNs7.aux_lt_lem_1288 this
    rw [aux_sym_6589] at aux_sym_8036 hlg
    have hj : 1 ≤ (C.S z).aux_sym_6643 (b' 0 / b' 1 * aux_sym_8124 D ((C.S z).δ d) b' ^ 8) :=
      ValuationDerivationNs7.aux_le_lem_6031 (by simpa using aux_sym_8036) (by rw [← (C.S z).size d]; exact
          hlg) ((C.S z).aux_sym_4058 _)
    have hu' : ∀ i, b' i ≠ 0 := aux_sym_8090 _
    have key := ValuationDerivationNs7.eq_of_derivation_lem_658 (C.S z) b' hu' hA ht d hj
    simp only [aux_sym_6589, key]
    exact ⟨fun d' => ⟨by simpa using aux_sym_8036, by rw [(C.S z).size, (C.S z).size]⟩,
      fun h => ValuationDerivationNs7.eq_zero_of_derivation_lem_56 (C.S z) _ h⟩
  have h_step_49800 : y ∈ P := Relation.ReflTransGen.refl
  show h_step_49812 ⟨y, d'⟩ < 1
  by_cases h0 : h_step_49812 ⟨y, d'⟩ = 0
  · rw [h0]; exact zero_lt_one
  · exact ValuationDerivationNs7.aux_lt_lem_1288 (aux_sym_5952 ⟨y, d'⟩ h_step_49800 h0)

theorem aux_eq_lem_7313 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_6360 (a / b) = aux_sym_6360 a - aux_sym_6360 b := by
  have := aux_lem_10854 (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at this
  linarith

theorem aux_eq_lem_9325 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_9748 (a / b) = aux_sym_9748 a - aux_sym_9748 b := by
  have := aux_lem_10337 (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at this
  omega

theorem aux_lem_26374 {a0 a1 a3 T J t Θ Y Z : Γ} (h0 : a0 ≠ 0) (h1 : a1 ≠ 0) (h3 : a3 ≠ 0)
    (hT : T ≠ 0) (aux_sym_5952 : J ≠ 0) (ht : t ≠ 0) (hΘ : Θ ≠ 0) (h_step_36049 : aux_sym_9748 t = 0) (h_step_33401 : aux_sym_9748 Θ = 0)
    (hY : Y = a0 * a1 * (T * J / t ^ 2) ^ 4 / a3 ^ 2)
    (aux_sym_5944 : Z = a0 * a1 * (T ^ 2 / t ^ 3) ^ 4 / a3 ^ 2)
    (hq : a1 / a3 = Θ) (hj : a0 / a1 * J ^ 8 < 1) (h_step_43784 : Z ≤ (t ^ 3) ^ 4 * Θ ^ 2)
    (h_step_7003 : t ^ 4 * Θ ^ 2 ≤ Y) (h_step_6712 : aux_sym_9748 Y = 0) : False := by
  have nz : ∀ {x : Γ}, x ≠ 0 → ∀ n : ℕ, x ^ n ≠ 0 := fun h n => pow_ne_zero n h
  have h_step_5984 : aux_sym_6360 Y = aux_sym_6360 a0 + aux_sym_6360 a1 + 4 * (aux_sym_6360 T + aux_sym_6360 J - 2 * aux_sym_6360 t) - 2 * aux_sym_6360 a3 := by
    rw [hY]
    simp (disch := simp [h0, h1, h3, hT, aux_sym_5952, ht]) only [aux_eq_lem_7313, aux_lem_10854, aux_lem_27474]
    push_cast; ring
  have h_step_52802 : aux_sym_9748 Y = aux_sym_9748 a0 + aux_sym_9748 a1 + 4 * (aux_sym_9748 T + aux_sym_9748 J - 2 * aux_sym_9748 t) - 2 * aux_sym_9748 a3 := by
    rw [hY]
    simp (disch := simp [h0, h1, h3, hT, aux_sym_5952, ht]) only [aux_eq_lem_9325, aux_lem_10337, aux_eq_lem_11043]
    push_cast; ring
  have h_step_37881 : aux_sym_6360 Z = aux_sym_6360 a0 + aux_sym_6360 a1 + 4 * (2 * aux_sym_6360 T - 3 * aux_sym_6360 t) - 2 * aux_sym_6360 a3 := by
    rw [aux_sym_5944]
    simp (disch := simp [h0, h1, h3, hT, aux_sym_5952, ht]) only [aux_eq_lem_7313, aux_lem_10854, aux_lem_27474]
    push_cast; ring
  have h_step_32016 : aux_sym_9748 Z = aux_sym_9748 a0 + aux_sym_9748 a1 + 4 * (2 * aux_sym_9748 T - 3 * aux_sym_9748 t) - 2 * aux_sym_9748 a3 := by
    rw [aux_sym_5944]
    simp (disch := simp [h0, h1, h3, hT, aux_sym_5952, ht]) only [aux_eq_lem_9325, aux_lem_10337, aux_eq_lem_11043]
    push_cast; ring
  have hlq : aux_sym_6360 Θ = aux_sym_6360 a1 - aux_sym_6360 a3 := by rw [← hq, aux_eq_lem_7313 h1 h3]
  have h_step_1349 : aux_sym_9748 Θ = aux_sym_9748 a1 - aux_sym_9748 a3 := by rw [← hq, aux_eq_lem_9325 h1 h3]
  have h_step_37854 : a0 / a1 * J ^ 8 ≠ 0 := mul_ne_zero (div_ne_zero h0 h1) (nz aux_sym_5952 _)
  have h_step_22731 : aux_sym_6360 (a0 / a1 * J ^ 8) = aux_sym_6360 a0 - aux_sym_6360 a1 + 8 * aux_sym_6360 J := by
    simp (disch := simp [h0, h1, h3, hT, aux_sym_5952, ht]) only [aux_eq_lem_7313, aux_lem_10854, aux_lem_27474]
    push_cast; ring
  have h_step_6825 : aux_sym_9748 (a0 / a1 * J ^ 8) = aux_sym_9748 a0 - aux_sym_9748 a1 + 8 * aux_sym_9748 J := by
    simp (disch := simp [h0, h1, h3, hT, aux_sym_5952, ht]) only [aux_eq_lem_9325, aux_lem_10337, aux_eq_lem_11043]
    push_cast; ring
  have aux_sym_9176 : (t ^ 3) ^ 4 * Θ ^ 2 ≠ 0 := mul_ne_zero (nz (nz ht _) _) (nz hΘ _)
  have hB0 : t ^ 4 * Θ ^ 2 ≠ 0 := mul_ne_zero (nz ht _) (nz hΘ _)
  have h_step_33655 : Y ≠ 0 := by
    rw [hY]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero h0 h1)
      (nz (div_ne_zero (mul_ne_zero hT aux_sym_5952) (nz ht _)) _)) (nz h3 _)
  have h_step_1054 : Z ≠ 0 := by
    rw [aux_sym_5944]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero h0 h1)
      (nz (div_ne_zero (nz hT _) (nz ht _)) _)) (nz h3 _)
  have h_step_25284 : aux_sym_6360 ((t ^ 3) ^ 4 * Θ ^ 2) = 12 * aux_sym_6360 t + 2 * aux_sym_6360 Θ := by
    simp (disch := simp [ht, hΘ]) only [aux_lem_10854, aux_lem_27474]
    push_cast; ring
  have h_step_10594 : aux_sym_9748 ((t ^ 3) ^ 4 * Θ ^ 2) = 12 * aux_sym_9748 t + 2 * aux_sym_9748 Θ := by
    simp (disch := simp [ht, hΘ]) only [aux_lem_10337, aux_eq_lem_11043]
    push_cast; ring
  have h_step_50404 : aux_sym_6360 (t ^ 4 * Θ ^ 2) = 4 * aux_sym_6360 t + 2 * aux_sym_6360 Θ := by
    simp (disch := simp [ht, hΘ]) only [aux_lem_10854, aux_lem_27474]
    push_cast; ring
  have e1 := (aux_sym_2097 h_step_1054 aux_sym_9176).1 h_step_43784
  have e2 := (aux_sym_2097 hB0 h_step_33655).1 h_step_7003
  have aux_sym_7858 := (aux_sym_6745 h_step_37854 one_ne_zero).1 hj
  rw [aux_sym_1385, aux_lem_10182] at aux_sym_7858
  rcases e1 with e1 | ⟨e1, f1⟩ <;> rcases e2 with e2 | ⟨e2, -⟩ <;> rcases aux_sym_7858 with aux_sym_7858 | ⟨aux_sym_7858, aux_sym_2616⟩ <;>
    linarith

theorem eq_of_valuation_lem_245 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    aux_sym_9590 w (aux_sym_648 u) = aux_sym_648 (aux_sym_9590 w u) := by
  funext i
  by_cases h1 : w (u 1) < w (u 0) <;> by_cases h2 : w (u 3) < w (u 2) <;>
    fin_cases i <;> simp [aux_sym_9590, aux_sym_648, h1, h2, Equiv.swap_apply_def]

theorem eq_of_valuation_lem_400 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (i : Fin 4) :
    (∃ j, aux_sym_9590 w b i = b j) ∧ ∃ j, aux_sym_9590 w b j = b i := by
  simp only [aux_sym_9590, Function.comp_apply]
  set σ1 : Perm (Fin 4) := if w (b 1) < w (b 0) then swap 0 1 else 1
  set σ2 : Perm (Fin 4) := if w (b 3) < w (b 2) then swap 2 3 else 1
  exact ⟨⟨_, rfl⟩, σ2.symm (σ1.symm i), by simp⟩

theorem le_of_valuation_lem_372 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (aux_sym_9590 w b 0) ≤ w (aux_sym_9590 w b 1) ∧ w (aux_sym_9590 w b 2) ≤ w (aux_sym_9590 w b 3) ∧
      aux_sym_9590 w b 0 + aux_sym_9590 w b 1 = b 0 + b 1 := by
  simp only [aux_sym_9590, Function.comp_apply]
  by_cases h1 : w (b 1) < w (b 0) <;> by_cases h2 : w (b 3) < w (b 2) <;>
    simp [h1, h2, Equiv.swap_apply_def, le_of_lt, not_lt.1, add_comm]

theorem of_derivation_lem_158 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : aux_sym_6426.aux_sym_9970 D u) (hu : auxDef_14074 K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {L Θ : Γ} (S : aux_sym_348 2 K F D) (hN : auxDef_8484 u S L Θ) (h_step_26938 : auxDef_13461)
    (b : Fin 4 → F) (hb : b ∈ [u, aux_sym_648 u]) (d : S.Dir) (q : F → F) (aux_sym_9899 : valuationDef_23 S q (finsetDef_2 D (S.δ
        d) u) d)
    (h_step_25909 : auxDef_657 u S Θ d)
    (h_step_7003 : S.w d 2 ^ 4 * Θ ^ 2 ≤ aux_sym_7712 D (S.w d) (S.δ d) b) (aux_sym_4616 : aux_sym_9748 (aux_sym_7712 D (S.w d) (S.δ d) b) = 0)
    (aux_sym_1338 : aux_sym_9748 (S.w d (aux_sym_9590 (S.w d) b 0 / aux_sym_9590 (S.w d) b 1)) ≠ 0)
    (hj : S.w d (aux_sym_9590 (S.w d) b 0 / aux_sym_9590 (S.w d) b 1 * aux_sym_8124 D (S.δ d) (aux_sym_9590 (S.w d) b) ^ 8) < 1) : False
        := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hN' := hN
  obtain ⟨-, -, h_step_23845, h_step_28879, -, -, h_step_17529⟩ := hN'
  obtain ⟨-, h_step_44168, hH, h_step_47210⟩ := h_step_17529 d
  have hE := (h_step_26938 K F D u hs S L Θ hN hu d q aux_sym_9899)
  have h_step_46257 : S.aux_sym_6643 8 = S.w d 8 := by
    have h_step_30105 : (8 : F) ≠ 0 := by norm_num
    refine aux_eq_lem_1849 (by simp [h_step_30105]) (by simp [h_step_30105]) (S.size d 8).symm ?_
    have := S.const d 8
    rw [map_ofNat] at this
    rw [S.aux_sym_4058, this]
  have h_step_43444 : aux_sym_9748 (S.w d 2) = 0 := by
    have := S.const d 2
    rwa [map_ofNat] at this
  set w := S.w d with hw
  set δ := S.δ d with hδ
  set c := aux_sym_9590 w b with hc
  have hmem : c ∈ [aux_sym_9590 w u, aux_sym_648 (aux_sym_9590 w u)] := by
    rcases List.mem_pair.1 hb with h | h
    · rw [hc, h]; exact List.mem_cons_self
    · rw [hc, h, eq_of_valuation_lem_245]; simp
  have h_step_9969 : AuxNs6656 D w δ c Θ := by
    rcases List.mem_pair.1 hmem with h | h <;> rw [h] <;> assumption
  have h_step_51171 : ∀ i, ∃ k, c i = u k := fun i => by
    obtain ⟨j, hj⟩ := (eq_of_valuation_lem_400 w b i).1
    rw [show c i = b j from hj]
    rcases List.mem_pair.1 hb with h | h <;> rw [h]
    · exact ⟨j, rfl⟩
    · fin_cases j
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
  have h_step_52628 : ∀ k, ∃ i, c i = u k := fun k => by
    rcases List.mem_pair.1 hb with h | h
    · obtain ⟨i, hi⟩ := (eq_of_valuation_lem_400 w b k).2
      exact ⟨i, (show c i = _ from hi).trans (by rw [h])⟩
    · obtain ⟨i, hi⟩ := (eq_of_valuation_lem_400 w b (![2, 3, 0, 1] k)).2
      exact ⟨i, (show c i = _ from hi).trans (by rw [h]; fin_cases k <;> rfl)⟩
  have aux_sym_8036 : ∀ i, w (c i) ≠ 0 := fun i => by
    obtain ⟨k, hk⟩ := h_step_51171 i
    rw [hk, Valuation.ne_zero_iff]
    exact hs.ne k
  obtain ⟨aux_sym_3145, h23, hsum⟩ := le_of_valuation_lem_372 w b
  have hlt : w (c 0) < w (c 1) := by
    refine lt_of_le_of_ne aux_sym_3145 fun h => aux_sym_1338 ?_
    rw [map_div₀, h, div_self (aux_sym_8036 1), aux_lem_10182]
  have aux_sym_1264 : w (c 0 + c 1) = w (c 1) := Valuation.map_add_eq_of_lt_right _ hlt
  have hsum' : w (c 0 + c 1) = w (u 0 + u 1) := by
    rw [hc, hsum]
    rcases List.mem_pair.1 hb with h | h <;> rw [h]
    · have e := hs.eq
      rw [Fin.sum_univ_four] at e
      have e' : aux_sym_648 u 0 + aux_sym_648 u 1 = -(u 0 + u 1) := by
        simp only [aux_sym_648, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination e
      rw [e', Valuation.map_neg]
  have h13 : w (c 1) ≤ w (c 3) := by
    by_contra h
    rw [not_le] at h
    have hmax : aux_sym_4 w u ≤ w (c 1) := Finset.sup_le fun k _ => by
      obtain ⟨i, hi⟩ := h_step_52628 k
      rw [← hi]
      fin_cases i
      exacts [aux_sym_3145, le_rfl, h23.trans h.le, h.le]
    rw [← hsum', aux_sym_1264] at h_step_44168
    exact absurd (h_step_44168.trans_le hmax) (lt_irrefl _)
  have h3 : w (c 3) = aux_sym_4 w c :=
    le_antisymm (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 3))
      (Finset.sup_le fun i _ => by fin_cases i; exacts [aux_sym_3145.trans h13, h13, h23, le_rfl])
  have hq : w (c 1 / c 3) = Θ := by
    have := (h_step_9969 h3).2.2.2.2
    rwa [if_neg (by rw [aux_sym_1264]; exact lt_irrefl _)] at this
  have h2 : w 2 ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact two_ne_zero
  have h_step_33655 : aux_sym_9215 D w δ c ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.2 (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h_step_23845))) h_step_7003).ne'
  obtain ⟨-, -, -, h_step_21241⟩ := hE c hmem
  obtain ⟨h_step_10767, h_step_5948⟩ := h_step_21241 aux_sym_1338 h_step_33655 aux_sym_4616
  have h_step_38057 := h_step_25909 c hmem h_step_10767
  have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow]; norm_num
  have h_step_16458 : w 8 = w 2 ^ 3 := by rw [← map_pow]; norm_num
  have hT : w (aux_sym_6470 D c) ≠ 0 := fun h => h_step_33655 (by rw [h_step_5948]; simp [h])
  have aux_sym_5952 : w (aux_sym_8124 D δ c) ≠ 0 := fun h => h_step_33655 (by rw [h_step_5948]; simp [h])
  refine aux_lem_26374 (Y := aux_sym_9215 D w δ c) (Z := w (c 0 * c 1 * (aux_sym_6470 D c ^ 2 / 8) ^ 4 / c 3 ^ 2))
      (aux_sym_8036 0) (aux_sym_8036 1) (aux_sym_8036 3) hT aux_sym_5952 h2 h_step_23845
    h_step_43444 h_step_28879 ?_ ?_
    (by rw [← map_div₀]; exact hq) ?_ ?_ h_step_7003 aux_sym_4616
  · rw [h_step_5948]; simp only [map_mul, map_div₀, map_pow, h4]
  · simp only [map_mul, map_div₀, map_pow, h_step_16458]
  · simpa only [map_mul, map_div₀, map_pow] using hj
  · rwa [h_step_46257, h_step_16458] at h_step_38057


end ValuationDerivationNs16

theorem aux_lem_29142 : auxDef_12799 := by
  intro h_step_16762 h_step_52333 h_step_13732 h_step_26938 K F _ _ _ _ _ D u hs hu B hB C L Θ aux_sym_3246
  have hN : ∀ x, auxDef_8484 u (C.S x) L Θ := fun x => (aux_sym_3246 x).1
  have aux_sym_5944 : ∀ x, auxDef_7717 u (C.S x) Θ := fun x => (aux_sym_3246 x).2.1
  obtain ⟨x, hM, hx⟩ := ValuationDerivationNs16.le_of_derivation_lem_117 hs hu hB C hN aux_sym_5944 h_step_16762 h_step_52333 h_step_26938
  have hT := ValuationDerivationNs16.of_derivation_lem_216 hs hu hB C hN aux_sym_5944 h_step_16762 h_step_26938 x hx
  obtain ⟨b, hb, d, hlt, hya⟩ := h_step_13732 K F D u hs (C.S x) L Θ (hN x) (aux_sym_5944 x) hT hM
  obtain ⟨y, d', aux_sym_9899, h_step_23960, h_step_14943, h_step_7003, aux_sym_4616, aux_sym_1338⟩ :=
    ValuationDerivationNs16.ne_zero_of_derivation_lem_20 hs hu hB C hN aux_sym_5944 h_step_16762 h_step_52333 h_step_26938 x hM hx b hb d hlt hya
  exact ValuationDerivationNs16.of_derivation_lem_158 hs hu (C.S y) (hN y) h_step_26938 b hb d' (C.q y d') aux_sym_9899
    (((aux_sym_3246 y).2.2 d').resolve_left h_step_23960) h_step_7003 aux_sym_4616 aux_sym_1338
    (ValuationDerivationNs16.lt_of_derivation_lem_93 hs hu hB C hN aux_sym_5944 h_step_16762 h_step_52333 h_step_26938 x hM hx b hb y d' aux_sym_9899 h_step_14943 aux_sym_1338)

end aux_sym_5167.AuxNs1603
