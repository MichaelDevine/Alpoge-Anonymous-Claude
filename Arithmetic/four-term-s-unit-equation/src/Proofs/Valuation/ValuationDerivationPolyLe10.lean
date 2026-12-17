import Proofs.Valuation.ValuationDerivationPoly8

noncomputable section
namespace aux_sym_5167.AuxNs1900.aux_sym_3252
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 aux_sym_5167.AuxNs1900 aux_sym_5167.AuxNs1900.aux_sym_7915 aux_sym_5167.AuxNs1900.aux_sym_5576

variable {K F : Type} [NormedField K] [Field F] [Algebra K F] {D : Derivation K F F}
local notation "ι" => algebraMap K F

theorem aux_le_lem_1915 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≤ b) : aux_sym_6360 a ≤ aux_sym_6360 b := by
  rcases (aux_sym_2097 ha hb).1 h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le
theorem aux_lt_lem_558 {a b : Γ} (ha : a ≠ 0) (h : b = 0 ∨ aux_sym_6360 b < aux_sym_6360 a) : b < a := by
  rcases h with h | h
  · rw [h]; exact zero_lt_iff.2 ha
  · by_cases hb : b = 0
    · rw [hb]; exact zero_lt_iff.2 ha
    exact lt_of_le_of_ne ((aux_sym_2097 hb ha).2 (Or.inl h)) fun e => by rw [e] at h; exact lt_irrefl _ h

theorem aux_sym_94 (S : aux_sym_348 2 K F D) {g h : F} (hg : g ≠ 0) (hh : S.aux_sym_6643 h = 0 ∨ aux_sym_6360 (S.aux_sym_6643 h) < aux_sym_6360 (S.aux_sym_6643 g)) :
    S.aux_sym_6643 (g + h) = S.aux_sym_6643 g ∧ ∀ d, S.w d (g + h) = S.w d g := by
  have l := aux_lt_lem_558 ((Valuation.ne_zero_iff _).2 hg) hh
  exact ⟨S.aux_sym_6643.map_add_eq_of_lt_left l, fun d => (S.w d).map_add_eq_of_lt_left (aux_lt_lem_290 (S := S) d l)⟩

variable {base : Set F} {aux_sym_10853 : (F → F) → Set F}

theorem lt_of_complex_lem_7 (C : Complex 2 K F D base aux_sym_10853) {z z' : C.V} {d : (C.S z).Dir} {d' : (C.S z').Dir}
    (he : C.Edge ⟨z, d⟩ ⟨z', d'⟩) {g t : F} (k : ℕ) (hg0 : g ≠ 0) (aux_sym_9449 : t ≠ 0)
    (hT : g ∈ aux_sym_10853 ((C.S z).δ d) ∧ t ∈ aux_sym_10853 ((C.S z).δ d)) (h0 : aux_sym_6360 ((C.S z).aux_sym_6643 t) = 0) :
    ∃ len : ℝ, 0 < len ∧ aux_decl_26 (C.S z') g t k =
      aux_decl_26 (C.S z) g t k - len * (aux_sym_9748 ((C.S z).w d g) - k * min 0 (aux_sym_9748 ((C.S z).w d t)) : ℤ) := by
  obtain ⟨-, len, hlen, hl⟩ := C.edge _ _ he
  have eg := (hl g hT.1).2.1
  have aux_sym_4369 := (hl t hT.2).2.1
  rw [(C.S z').size, (C.S z).size] at eg aux_sym_4369
  refine ⟨len, hlen, ?_⟩
  unfold aux_decl_26
  rw [eg, aux_sym_4369, h0, max_self]
  rcases le_total 0 (aux_sym_9748 ((C.S z).w d t)) with h | h
  · rw [min_eq_left h, max_eq_left (by nlinarith [show (0 : ℝ) ≤ aux_sym_9748 ((C.S z).w d t) by exact_mod_cast h])]
    push_cast; ring
  · rw [min_eq_right h, max_eq_right (by nlinarith [show (aux_sym_9748 ((C.S z).w d t) : ℝ) ≤ 0 by exact_mod_cast h])]
    push_cast; ring

theorem le_of_valuation_subalgebra_lem_2 (C : Complex 2 K F D base aux_sym_10853) {z : C.V} (d : (C.S z).Dir) {g t : F} (k : ℕ) (hg0 : g ≠ 0)
    (aux_sym_9449 : t ≠ 0) (aux_sym_8993 : t ∈ base) (hT : g ∈ aux_sym_10853 ((C.S z).δ d) ∧ t ∈ aux_sym_10853 ((C.S z).δ d) ∧ t⁻¹ ∈ aux_sym_10853 ((C.S z).δ d))
    (aux_sym_10493 : aux_sym_6360 ((C.S z).aux_sym_6643 t) = 0 → ∀ d, aux_sym_9748 ((C.S z).w d t) = 0)
    (hE : ∀ z' d', C.Edge ⟨z, d⟩ ⟨z', d'⟩ → aux_decl_26 (C.S z') g t k ≤ aux_decl_26 (C.S z) g t k)
    (hF : ∀ R : Subalgebra K F, (∀ x ∈ base, x ∈ R ∧ x⁻¹ ∈ R) → (∀ x ∈ R, D x ∈ R ∧ (C.S z).δ d x ∈ R) → g ∈ R)
    (hU : ∀ u : Valuation F Γ, aux_sym_9762 K u → (∀ x, u ((C.S z).δ d x) ≤ u x) → u g ≤ max 1 (u t) ^ k) :
    0 ≤ aux_sym_8446 (C.S z) g t k d := by
  have aux_sym_5630 : ∀ d, (C.S z).w d t ≠ 0 := fun d => (Valuation.ne_zero_iff _).2 aux_sym_9449
  rcases C.kinds z d with ⟨⟨z', d'⟩, he⟩ | ⟨R, hR, hR'⟩ | ⟨n, -, u, hu1, hu2, -, hu3, hu⟩
  · obtain ⟨len, hlen, e⟩ := lt_of_complex_lem_22 C he k hg0 aux_sym_9449 hT aux_sym_10493
    have := hE z' d' he
    rw [e] at this
    have : (0 : ℝ) ≤ aux_sym_8446 (C.S z) g t k d := by
      by_contra h; push_neg at h; nlinarith
    exact_mod_cast this
  · have aux_sym_9350 := (hR' g (hF R hR fun x hx => ⟨(hR' x hx).1, (hR' x hx).2.1⟩)).2.2
    have aux_sym_2141 := (hR' t (hR t aux_sym_8993).1).2.2
    have aux_sym_4208 := (hR' t⁻¹ (hR t aux_sym_8993).2).2.2
    rw [map_inv₀, aux_eq_lem_4225 (aux_sym_5630 d)] at aux_sym_4208
    have : aux_sym_9748 ((C.S z).w d t) = 0 := by omega
    unfold aux_sym_8446; rw [this]; simp only [mul_zero, ite_self, sub_zero]; exact aux_sym_9350
  · have hP : aux_sym_9762 K u := ⟨hu1, hu2⟩
    have aux_sym_10248 := hU u hP hu3
    obtain ⟨eg, -⟩ := hu g hT.1
    obtain ⟨aux_sym_4369, aux_sym_799⟩ := hu t hT.2.1
    obtain ⟨-, hi1⟩ := hu t⁻¹ hT.2.2
    have un : ∀ x : F, x ≠ 0 → u x ≠ 0 := fun x hx => (Valuation.ne_zero_iff _).2 hx
    unfold aux_sym_8446; rw [eg]
    rcases lt_trichotomy (aux_sym_6360 ((C.S z).aux_sym_6643 t)) 0 with h | h | h
    · rw [if_neg (not_lt.2 h.le)]
      have := aux_sym_799 (aux_lt_lem_754 (aux_sym_5630 d) (by rw [(C.S z).size]; exact h)).le
      rw [max_eq_left this, one_pow] at aux_sym_10248
      simpa using aux_le_lem_1947 (un g hg0) (hu1 g) aux_sym_10248
    · rw [if_neg (by rw [h]; exact lt_irrefl _)]
      have := aux_sym_799 (aux_le_lem_3676 (aux_sym_5630 d) (by rw [(C.S z).size, h]) (by rw [aux_sym_10493 h d]))
      rw [max_eq_left this, one_pow] at aux_sym_10248
      simpa using aux_le_lem_1947 (un g hg0) (hu1 g) aux_sym_10248
    · rw [if_pos h, aux_sym_4369]
      have h1 : (C.S z).w d t⁻¹ ≤ 1 := by
        rw [map_inv₀]; exact (inv_lt_one_of_one_lt₀ (aux_lt_lem_1264 (aux_sym_5630 d) (by rw [(C.S z).size]; exact h))).le
      have := aux_le_lem_1947 (un _ (inv_ne_zero aux_sym_9449)) (hu1 _) (hi1 h1)
      rw [map_inv₀, aux_eq_lem_4225 (un t aux_sym_9449)] at this
      have h_step_13165 : 1 ≤ u t := aux_le_lem_10442 (un t aux_sym_9449) (hu1 t) (by omega)
      rw [max_eq_right h_step_13165] at aux_sym_10248
      rcases (aux_sym_2097 (un g hg0) (pow_ne_zero _ (un t aux_sym_9449))).1 aux_sym_10248 with h' | ⟨-, h'⟩
      · rw [hu1, aux_lem_27474 (un t aux_sym_9449), hu1, mul_zero] at h'; exact absurd h' (lt_irrefl _)
      · rw [aux_eq_lem_11043 (un t aux_sym_9449)] at h'; omega

theorem le_of_valuation_subalgebra_lem (C : Complex 2 K F D base aux_sym_10853) {z : C.V} (d : (C.S z).Dir) {g t : F} (k : ℕ) (hg0 : g ≠ 0)
    (aux_sym_9449 : t ≠ 0) (aux_sym_8993 : t ∈ base) (hT : g ∈ aux_sym_10853 ((C.S z).δ d) ∧ t ∈ aux_sym_10853 ((C.S z).δ d))
    (h0 : aux_sym_6360 ((C.S z).aux_sym_6643 t) = 0)
    (hE : ∀ z' d', C.Edge ⟨z, d⟩ ⟨z', d'⟩ → aux_decl_26 (C.S z') g t k ≤ aux_decl_26 (C.S z) g t k)
    (hF : ∀ R : Subalgebra K F, (∀ x ∈ base, x ∈ R ∧ x⁻¹ ∈ R) → (∀ x ∈ R, D x ∈ R ∧ (C.S z).δ d x ∈ R) → g ∈ R)
    (hU : ∀ u : Valuation F Γ, aux_sym_9762 K u → (∀ x, u ((C.S z).δ d x) ≤ u x) → u g ≤ max 1 (u t) ^ k) :
    k * min 0 (aux_sym_9748 ((C.S z).w d t)) ≤ aux_sym_9748 ((C.S z).w d g) := by
  rcases C.kinds z d with ⟨⟨z', d'⟩, he⟩ | ⟨R, hR, hR'⟩ | ⟨n, -, u, hu1, hu2, -, hu3, hu⟩
  · obtain ⟨len, hlen, e⟩ := lt_of_complex_lem_7 C he k hg0 aux_sym_9449 hT h0
    have := hE z' d' he
    rw [e] at this
    have : (0 : ℝ) ≤ ((aux_sym_9748 ((C.S z).w d g) - k * min 0 (aux_sym_9748 ((C.S z).w d t)) : ℤ) : ℝ) := by
      by_contra h; push_neg at h; nlinarith
    have h2 : 0 ≤ aux_sym_9748 ((C.S z).w d g) - k * min 0 (aux_sym_9748 ((C.S z).w d t)) := by exact_mod_cast this
    omega
  · have aux_sym_9350 := (hR' g (hF R hR fun x hx => ⟨(hR' x hx).1, (hR' x hx).2.1⟩)).2.2
    have aux_sym_2141 := (hR' t (hR t aux_sym_8993).1).2.2
    have : min 0 (aux_sym_9748 ((C.S z).w d t)) = 0 := min_eq_left aux_sym_2141
    rw [this, mul_zero]; exact aux_sym_9350
  · have hP : aux_sym_9762 K u := ⟨hu1, hu2⟩
    have aux_sym_10248 := hU u hP hu3
    obtain ⟨eg, -⟩ := hu g hT.1
    obtain ⟨aux_sym_4369, -⟩ := hu t hT.2
    have un : ∀ x : F, x ≠ 0 → u x ≠ 0 := fun x hx => (Valuation.ne_zero_iff _).2 hx
    rw [eg, aux_sym_4369]
    rcases le_total 0 (aux_sym_9748 (u t)) with h | h
    · rw [min_eq_left h, mul_zero]
      rw [max_eq_left (aux_le_lem_3676 (un t aux_sym_9449) (by rw [hu1]) h), one_pow] at aux_sym_10248
      exact aux_le_lem_1947 (un g hg0) (hu1 g) aux_sym_10248
    · rw [min_eq_right h]
      rw [max_eq_right (aux_le_lem_10442 (un t aux_sym_9449) (hu1 t) h)] at aux_sym_10248
      rcases (aux_sym_2097 (un g hg0) (pow_ne_zero _ (un t aux_sym_9449))).1 aux_sym_10248 with h' | ⟨-, h'⟩
      · rw [hu1, aux_lem_27474 (un t aux_sym_9449), hu1, mul_zero] at h'; exact absurd h' (lt_irrefl _)
      · rw [aux_eq_lem_11043 (un t aux_sym_9449)] at h'; exact h'

theorem aux_eq_zero_lem_380 (S : aux_sym_348 2 K F D) {g t : F} (k : ℕ) (nonneg : ∀ d, 0 ≤ aux_sym_8446 S g t k d) : ∀ d, aux_sym_8446 S g t k d = 0 := by
  have fg := S.fin g
  have aux_sym_8806 := S.fin t
  have fin : (Function.support fun d => aux_sym_8446 S g t k d).Finite := by
    refine (fg.union aux_sym_8806).subset fun d hd => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
    exact hd (by simp [aux_sym_8446, h.1, h.2])
  have sum : ∑ᶠ d, aux_sym_8446 S g t k d = 0 := by
    unfold aux_sym_8446
    by_cases h : 0 < aux_sym_6360 (S.aux_sym_6643 t)
    · simp only [if_pos h]
      rw [finsum_sub_distrib fg (aux_sym_8806.subset fun d hd => by
        simp only [Function.mem_support, ne_eq] at hd ⊢; exact fun e => hd (by rw [e, mul_zero])),
        ← mul_finsum (fun d => aux_sym_9748 (S.w d t)) (k : ℤ), S.sum g, S.sum t]; simp
    · simp only [if_neg h, mul_zero, sub_zero]; exact S.sum g
  intro d
  refine le_antisymm ?_ (nonneg d)
  rw [← sum]; exact single_le_finsum d fin nonneg

section aux_sym_425
variable (C : Complex 2 K F D base aux_sym_10853) (aux_sym_7938 : (F → F) → F) (t : F) (k : ℕ) (θ : ℝ)

def aux_sym_5168 (z : C.V) : ℝ := if aux_sym_7938 (C.S z).δ0 = 0 then θ else aux_decl_26 (C.S z) (aux_sym_7938 (C.S z).δ0) t k

structure AuxStruct302 : Prop where
  tm : ∀ δ, aux_sym_7938 δ ∈ aux_sym_10853 δ ∧ t ∈ aux_sym_10853 δ ∧ t⁻¹ ∈ aux_sym_10853 δ
  aux_sym_5923 : ∀ R : Subalgebra K F, (∀ x ∈ base, x ∈ R ∧ x⁻¹ ∈ R) → ∀ δ : F → F, (∀ x ∈ R, D x ∈ R ∧ δ x ∈ R) → aux_sym_7938 δ ∈ R
  pl : ∀ (δ : F → F) (u : Valuation F Γ), aux_sym_9762 K u → (∀ x, u (δ x) ≤ u x) → u (aux_sym_7938 δ) ≤ max 1 (u t) ^ k
  cl : ∀ z (d : (C.S z).Dir), (C.S z).aux_sym_6643 (aux_sym_7938 ((C.S z).δ d) - aux_sym_7938 (C.S z).δ0) = 0 ∨
    aux_sym_6360 ((C.S z).aux_sym_6643 (aux_sym_7938 ((C.S z).δ d) - aux_sym_7938 (C.S z).δ0)) ≤ θ + k * max 0 (aux_sym_6360 ((C.S z).aux_sym_6643 t))
end aux_sym_425

variable {C : Complex 2 K F D base aux_sym_10853} {aux_sym_7938 : (F → F) → F} {t : F} {k : ℕ} {θ : ℝ}

theorem aux_eq_lem_15960 (hF : AuxStruct302 C aux_sym_7938 t k θ) {z : C.V} (h0 : aux_sym_7938 (C.S z).δ0 ≠ 0)
    (hM : θ < aux_decl_26 (C.S z) (aux_sym_7938 (C.S z).δ0) t k) (d : (C.S z).Dir) :
    (C.S z).aux_sym_6643 (aux_sym_7938 ((C.S z).δ d)) = (C.S z).aux_sym_6643 (aux_sym_7938 (C.S z).δ0) ∧
      ∀ d', (C.S z).w d' (aux_sym_7938 ((C.S z).δ d)) = (C.S z).w d' (aux_sym_7938 (C.S z).δ0) := by
  have := aux_sym_94 (C.S z) h0 (h := aux_sym_7938 ((C.S z).δ d) - aux_sym_7938 (C.S z).δ0) (by
    rcases hF.cl z d with h | h
    · exact Or.inl h
    · right; unfold aux_decl_26 at hM; linarith)
  rwa [add_sub_cancel] at this

theorem aux_le_lem_3044 (hF : AuxStruct302 C aux_sym_7938 t k θ) (z : C.V) (d : (C.S z).Dir) (hd : aux_sym_7938 ((C.S z).δ d) ≠ 0) :
    aux_decl_26 (C.S z) (aux_sym_7938 ((C.S z).δ d)) t k ≤ max (aux_sym_5168 C aux_sym_7938 t k θ z) θ := by
  have e : aux_sym_7938 ((C.S z).δ d) = aux_sym_7938 (C.S z).δ0 + (aux_sym_7938 ((C.S z).δ d) - aux_sym_7938 (C.S z).δ0) := by ring
  have nd : (C.S z).aux_sym_6643 (aux_sym_7938 ((C.S z).δ d)) ≠ 0 := (Valuation.ne_zero_iff _).2 hd
  have aux_sym_3670 := (C.S z).aux_sym_6643.map_add (aux_sym_7938 (C.S z).δ0) (aux_sym_7938 ((C.S z).δ d) - aux_sym_7938 (C.S z).δ0)
  rw [← e] at aux_sym_3670
  unfold aux_sym_5168 aux_decl_26
  rcases max_cases ((C.S z).aux_sym_6643 (aux_sym_7938 (C.S z).δ0)) ((C.S z).aux_sym_6643 (aux_sym_7938 ((C.S z).δ d) - aux_sym_7938 (C.S z).δ0)) with ⟨hm, -⟩ | ⟨hm, -⟩
  · rw [hm] at aux_sym_3670
    by_cases h0 : aux_sym_7938 (C.S z).δ0 = 0
    · rw [h0, map_zero] at aux_sym_3670; exact absurd (le_antisymm aux_sym_3670 zero_le') nd
    · rw [if_neg h0]
      have := aux_le_lem_1915 nd ((Valuation.ne_zero_iff _).2 h0) aux_sym_3670
      exact le_max_of_le_left (by linarith)
  · rw [hm] at aux_sym_3670
    have aux_sym_3183 : (C.S z).aux_sym_6643 (aux_sym_7938 ((C.S z).δ d) - aux_sym_7938 (C.S z).δ0) ≠ 0 := fun e0 => by
      rw [e0] at aux_sym_3670; exact nd (le_antisymm aux_sym_3670 zero_le')
    have l1 := aux_le_lem_1915 nd aux_sym_3183 aux_sym_3670
    rcases hF.cl z d with h | h
    · exact absurd h aux_sym_3183
    · exact le_max_of_le_right (by linarith)

theorem aux_eq_zero_lem_627 (hF : AuxStruct302 C aux_sym_7938 t k θ) {z : C.V} (aux_sym_9449 : t ≠ 0) (aux_sym_8993 : t ∈ base)
    (aux_sym_10493 : aux_sym_6360 ((C.S z).aux_sym_6643 t) = 0 → ∀ d, aux_sym_9748 ((C.S z).w d t) = 0)
    (hM : θ < aux_sym_5168 C aux_sym_7938 t k θ z) (hmax : ∀ z', aux_sym_5168 C aux_sym_7938 t k θ z' ≤ aux_sym_5168 C aux_sym_7938 t k θ z) :
    (∀ d, aux_sym_8446 (C.S z) (aux_sym_7938 (C.S z).δ0) t k d = 0) ∧
      ∀ z' d d', C.Edge ⟨z, d⟩ ⟨z', d'⟩ → aux_sym_5168 C aux_sym_7938 t k θ z' = aux_sym_5168 C aux_sym_7938 t k θ z := by
  have h0 : aux_sym_7938 (C.S z).δ0 ≠ 0 := fun h => by unfold aux_sym_5168 at hM; rw [if_pos h] at hM; exact lt_irrefl _ hM
  have aux_sym_8077 : aux_sym_5168 C aux_sym_7938 t k θ z = aux_decl_26 (C.S z) (aux_sym_7938 (C.S z).δ0) t k := by unfold aux_sym_5168; rw [if_neg h0]
  rw [aux_sym_8077] at hM hmax
  have cd := aux_eq_lem_15960 hF h0 hM
  have nd : ∀ d, aux_sym_7938 ((C.S z).δ d) ≠ 0 := fun d h => by
    have := (cd d).1; rw [h, map_zero] at this; exact h0 ((Valuation.zero_iff _).1 this.symm)
  have pd : ∀ d, aux_decl_26 (C.S z) (aux_sym_7938 ((C.S z).δ d)) t k = aux_decl_26 (C.S z) (aux_sym_7938 (C.S z).δ0) t k := fun d => by
    unfold aux_decl_26; rw [(cd d).1]
  have aux_sym_3399 : ∀ d z' d', C.Edge ⟨z, d⟩ ⟨z', d'⟩ → aux_decl_26 (C.S z') (aux_sym_7938 ((C.S z).δ d)) t k ≤ aux_decl_26 (C.S z) (aux_sym_7938 ((C.S z).δ d)) t k := by
    intro d z' d' he
    have h_step_18751 : (C.S z).δ d = (C.S z').δ d' := (C.edge _ _ he).1
    rw [pd d, h_step_18751]
    refine (aux_le_lem_3044 hF z' d' (h_step_18751 ▸ nd d)).trans (max_le (hmax z') hM.le)
  have nonneg : ∀ d, 0 ≤ aux_sym_8446 (C.S z) (aux_sym_7938 (C.S z).δ0) t k d := fun d => by
    have := le_of_valuation_subalgebra_lem_2 C d k (nd d) aux_sym_9449 aux_sym_8993 (hF.tm _) aux_sym_10493 (aux_sym_3399 d)
      (fun R hR hR' => hF.aux_sym_5923 R hR _ hR') (fun u hu hu' => hF.pl _ u hu hu')
    unfold aux_sym_8446 at this ⊢; rwa [(cd d).2 d] at this
  have zero := aux_eq_zero_lem_380 (C.S z) k nonneg
  refine ⟨zero, fun z' d d' he => le_antisymm (aux_sym_8077 ▸ hmax z') ?_⟩
  have h_step_18751 : (C.S z).δ d = (C.S z').δ d' := (C.edge _ _ he).1
  obtain ⟨len, -, e⟩ := lt_of_complex_lem_22 C he k (nd d) aux_sym_9449 (hF.tm _) aux_sym_10493
  have h_step_18726 : aux_sym_8446 (C.S z) (aux_sym_7938 ((C.S z).δ d)) t k d = 0 := by
    have := zero d; unfold aux_sym_8446 at this ⊢; rwa [(cd d).2 d]
  rw [h_step_18726, Int.cast_zero, mul_zero, sub_zero, pd d] at e
  have := aux_le_lem_3044 hF z' d' (h_step_18751 ▸ nd d)
  rw [← h_step_18751, e] at this
  rw [aux_sym_8077]
  rcases le_max_iff.1 this with h | h
  · exact h
  · exact absurd h (not_le.2 hM)

theorem aux_eq_lem_4581 (hF : AuxStruct302 C aux_sym_7938 t k θ) (aux_sym_9449 : t ≠ 0) (aux_sym_8993 : t ∈ base)
    (aux_sym_10493 : ∀ z : C.V, ¬ complexDef_615 C t z → aux_sym_6360 ((C.S z).aux_sym_6643 t) = 0 → ∀ d, aux_sym_9748 ((C.S z).w d t) = 0) {z : C.V}
    (hM : θ < aux_sym_5168 C aux_sym_7938 t k θ z) (hmax : ∀ z', aux_sym_5168 C aux_sym_7938 t k θ z' ≤ aux_sym_5168 C aux_sym_7938 t k θ z) {x0 : C.V} (hx0 : complexDef_615 C t x0) :
    ∃ x, complexDef_615 C t x ∧ aux_sym_5168 C aux_sym_7938 t k θ x = aux_sym_5168 C aux_sym_7938 t k θ z := by
  have key : ∀ y, Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) z y →
      (∃ x, complexDef_615 C t x ∧ aux_sym_5168 C aux_sym_7938 t k θ x = aux_sym_5168 C aux_sym_7938 t k θ z) ∨ aux_sym_5168 C aux_sym_7938 t k θ y = aux_sym_5168 C aux_sym_7938 t k θ z := by
    intro y hy
    induction hy with
    | refl => exact Or.inr rfl
    | @tail y y' _ h_step_17688 ih =>
      rcases ih with h | h
      · exact Or.inl h
      · by_cases aux_sym_6589 : complexDef_615 C t y
        · exact Or.inl ⟨y, aux_sym_6589, h⟩
        · obtain ⟨d, d', he⟩ := h_step_17688
          right
          have := (aux_eq_zero_lem_627 hF aux_sym_9449 aux_sym_8993 (aux_sym_10493 y aux_sym_6589) (by rw [h]; exact hM) (fun z' => by rw [h]; exact hmax z')).2 y' d d' he
          rw [this, h]
  rcases key x0 (aux_sym_6605 C _ _) with h | h
  · exact h
  · exact ⟨x0, hx0, h⟩

theorem le_of_valuation_lem_78 {t : F} {w : Valuation F Γ} (hw : w ∈ AuxNs417 K t) (c : K) : 1 ≤ w (t - ι c) := by
  have e := hw.2 (Polynomial.X - Polynomial.C c)
  have h1 : (1 : ℕ) ∈ (Polynomial.X - Polynomial.C c).support := by
    rw [Polynomial.mem_support_iff, Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C,
      if_neg one_ne_zero, sub_zero]; exact one_ne_zero
  have := Finset.le_sup (f := fun n => w (ι ((Polynomial.X - Polynomial.C c).coeff n))) h1
  rw [← e] at this
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C, if_neg one_ne_zero, sub_zero,
    map_one, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at this
  exact this

theorem both (S : aux_sym_348 2 K F D) {A B : F} {M : ℝ} (hA : A ≠ 0) (h_step_32240 : aux_sym_6360 (S.aux_sym_6643 A) = M) (hM : 0 < M)
    (hB : B = 0 ∨ aux_sym_6360 (S.aux_sym_6643 B) ≤ M) (hs : S.aux_sym_6643 (A + B) ≤ 1) : B ≠ 0 ∧ aux_sym_6360 (S.aux_sym_6643 B) = M := by
  have aux_sym_4 : S.aux_sym_6643 A ≠ 0 := (Valuation.ne_zero_iff _).2 hA
  by_contra hc
  have lt : S.aux_sym_6643 B = 0 ∨ aux_sym_6360 (S.aux_sym_6643 B) < aux_sym_6360 (S.aux_sym_6643 A) := by
    by_cases aux_sym_3389 : B = 0
    · exact Or.inl (by rw [aux_sym_3389, map_zero])
    · right; rcases hB with h | h
      · exact absurd h aux_sym_3389
      · rw [h_step_32240]; exact lt_of_le_of_ne h fun e => hc ⟨aux_sym_3389, e⟩
  have := (aux_sym_94 S hA lt).1
  rw [this] at hs
  have := aux_sym_7012 aux_sym_4 hs
  linarith

theorem aux_sym_10461 {h_step_31909 : (F → F) → F} (hF : AuxStruct302 C aux_sym_7938 t 3 θ) (hF' : AuxStruct302 C h_step_31909 t 3 θ) (hθ : θ < 0) (aux_sym_9449 : t ≠ 0)
    (aux_sym_8993 : t ∈ base) {x : C.V} (hx : complexDef_615 C t x) {M : ℝ} (hM : 0 < M)
    (hY : ∀ z, aux_sym_5168 C aux_sym_7938 t 3 θ z ≤ M) (hY' : ∀ z, aux_sym_5168 C h_step_31909 t 3 θ z ≤ M)
    (hat : aux_sym_5168 C aux_sym_7938 t 3 θ x = M ∨ aux_sym_5168 C h_step_31909 t 3 θ x = M)
    (hs : (C.S x).aux_sym_6643 (t ^ 7 * aux_sym_7938 (C.S x).δ0 + h_step_31909 (C.S x).δ0) ≤ 1) : False := by
  set S := C.S x with hS
  have t1 : S.aux_sym_6643 t = 1 := eq_of_valuation_lem_453 hx
  have aux_sym_7933 : aux_sym_6360 (S.aux_sym_6643 t) = 0 := by rw [t1, aux_sym_1385]
  have aux_sym_5630 : ∀ d, S.w d t ≠ 0 := fun d => (Valuation.ne_zero_iff _).2 aux_sym_9449
  have h_step_44437 : ∀ g : F, aux_decl_26 S g t 3 = aux_sym_6360 (S.aux_sym_6643 g) := fun g => by unfold aux_decl_26; rw [aux_sym_7933, max_self, mul_zero, sub_zero]
  have aux_sym_9634 : ∀ (G : (F → F) → F), G S.δ0 ≠ 0 → aux_sym_5168 C G t 3 θ x = aux_sym_6360 (S.aux_sym_6643 (G S.δ0)) := fun G h => by
    unfold aux_sym_5168; rw [if_neg h, h_step_44437]
  have aux_sym_1305 : ∀ (G : (F → F) → F), G S.δ0 = 0 ∨ aux_sym_6360 (S.aux_sym_6643 (G S.δ0)) ≤ aux_sym_5168 C G t 3 θ x := fun G => by
    by_cases h : G S.δ0 = 0
    · exact Or.inl h
    · exact Or.inr (aux_sym_9634 G h).ge
  have aux_sym_1493 : ∀ g : F, S.aux_sym_6643 (t ^ 7 * g) = S.aux_sym_6643 g := fun g => by rw [map_mul, map_pow, t1, one_pow, one_mul]
  obtain ⟨aux_sym_3415, aux_sym_856, h_step_23158, h_step_35579⟩ : aux_sym_7938 S.δ0 ≠ 0 ∧ aux_sym_6360 (S.aux_sym_6643 (aux_sym_7938 S.δ0)) = M ∧ h_step_31909 S.δ0 ≠ 0 ∧ aux_sym_6360 (S.aux_sym_6643 (h_step_31909 S.δ0)) = M := by
    rcases hat with h | h
    · have h0 : aux_sym_7938 S.δ0 ≠ 0 := fun e => by unfold aux_sym_5168 at h; rw [if_pos e] at h; linarith
      have hm : aux_sym_6360 (S.aux_sym_6643 (aux_sym_7938 S.δ0)) = M := by rw [← aux_sym_9634 _ h0]; exact h
      have := both S (A := t ^ 7 * aux_sym_7938 S.δ0) (B := h_step_31909 S.δ0) (mul_ne_zero (pow_ne_zero _ aux_sym_9449) h0) (by rw [aux_sym_1493, hm]) hM
        (by rcases aux_sym_1305 h_step_31909 with e | e; exact Or.inl e; exact Or.inr (e.trans (hY' x))) hs
      exact ⟨h0, hm, this⟩
    · have h0 : h_step_31909 S.δ0 ≠ 0 := fun e => by unfold aux_sym_5168 at h; rw [if_pos e] at h; linarith
      have hm : aux_sym_6360 (S.aux_sym_6643 (h_step_31909 S.δ0)) = M := by rw [← aux_sym_9634 _ h0]; exact h
      have := both S (A := h_step_31909 S.δ0) (B := t ^ 7 * aux_sym_7938 S.δ0) h0 hm hM
        (by rcases aux_sym_1305 aux_sym_7938 with e | e
            · exact Or.inl (by rw [e, mul_zero])
            · exact Or.inr (by rw [aux_sym_1493]; exact e.trans (hY x))) (by rwa [add_comm])
      have aux_sym_3415 : aux_sym_7938 S.δ0 ≠ 0 := fun e => this.1 (by rw [e, mul_zero])
      exact ⟨aux_sym_3415, by rw [← aux_sym_1493]; exact this.2, h0, hm⟩
  have aux_sym_4989 : ∀ (G : (F → F) → F), AuxStruct302 C G t 3 θ → G S.δ0 ≠ 0 → aux_sym_6360 (S.aux_sym_6643 (G S.δ0)) = M →
      (∀ z, aux_sym_5168 C G t 3 θ z ≤ M) → ∀ d, 3 * min 0 (aux_sym_9748 (S.w d t)) ≤ aux_sym_9748 (S.w d (G S.δ0)) := by
    intro G hG aux_sym_6713 aux_sym_3479 h_step_6722 d
    have hM' : θ < aux_decl_26 S (G S.δ0) t 3 := by rw [h_step_44437, aux_sym_3479]; linarith
    have cd := aux_eq_lem_15960 hG aux_sym_6713 hM'
    have nd : G (S.δ d) ≠ 0 := fun h => by
      have := (cd d).1; rw [h, map_zero] at this; exact aux_sym_6713 ((Valuation.zero_iff _).1 this.symm)
    have := le_of_valuation_subalgebra_lem C d 3 nd aux_sym_9449 aux_sym_8993 ⟨(hG.tm _).1, (hG.tm _).2.1⟩ aux_sym_7933 (fun z' d' he => by
        have h_step_18751 : S.δ d = (C.S z').δ d' := (C.edge _ _ he).1
        rw [h_step_18751]
        refine (aux_le_lem_3044 hG z' d' (h_step_18751 ▸ nd)).trans (max_le (h_step_6722 z') ?_) |>.trans (le_of_eq ?_)
        · linarith
        · rw [← h_step_18751, h_step_44437, (cd d).1, aux_sym_3479])
      (fun R hR hR' => hG.aux_sym_5923 R hR _ hR') (fun u hu hu' => hG.pl _ u hu hu')
    rwa [(cd d).2 d] at this
  have h_step_25304 := aux_sym_4989 aux_sym_7938 hF aux_sym_3415 aux_sym_856 hY
  have h_step_4920 := aux_sym_4989 h_step_31909 hF' h_step_23158 h_step_35579 hY'
  have aux_sym_6453 : ∀ d, aux_sym_9748 (S.w d (h_step_31909 S.δ0)) = 7 * aux_sym_9748 (S.w d t) + aux_sym_9748 (S.w d (aux_sym_7938 S.δ0)) := by
    intro d
    have a0 : S.w d (t ^ 7 * aux_sym_7938 S.δ0) ≠ 0 := (Valuation.ne_zero_iff _).2 (mul_ne_zero (pow_ne_zero _ aux_sym_9449) aux_sym_3415)
    have aux_sym_3389 : S.w d (h_step_31909 S.δ0) ≠ 0 := (Valuation.ne_zero_iff _).2 h_step_23158
    have aux_sym_10762 : aux_sym_9748 (S.w d (t ^ 7 * aux_sym_7938 S.δ0)) = 7 * aux_sym_9748 (S.w d t) + aux_sym_9748 (S.w d (aux_sym_7938 S.δ0)) := by
      rw [map_mul, map_pow, aux_lem_10337 (pow_ne_zero _ (aux_sym_5630 d)) ((Valuation.ne_zero_iff _).2 aux_sym_3415), aux_eq_lem_11043 (aux_sym_5630 d)]; push_cast; ring
    rw [← aux_sym_10762]
    by_contra aux_sym_8036
    have la : aux_sym_6360 (S.w d (t ^ 7 * aux_sym_7938 S.δ0)) = M := by rw [S.size, aux_sym_1493, aux_sym_856]
    have lb : aux_sym_6360 (S.w d (h_step_31909 S.δ0)) = M := by rw [S.size, h_step_35579]
    have aux_sym_4289 : aux_sym_6360 (S.w d (t ^ 7 * aux_sym_7938 S.δ0 + h_step_31909 S.δ0)) ≤ 0 := by
      rw [S.size]
      by_cases z0 : t ^ 7 * aux_sym_7938 S.δ0 + h_step_31909 S.δ0 = 0
      · rw [z0, map_zero]; simp [aux_sym_6360]
      · exact aux_sym_7012 ((Valuation.ne_zero_iff _).2 z0) hs
    rcases lt_or_gt_of_ne (show S.w d (t ^ 7 * aux_sym_7938 S.δ0) ≠ S.w d (h_step_31909 S.δ0) from fun e => aux_sym_8036 (by rw [e])) with h | h
    · rw [(S.w d).map_add_eq_of_lt_right h, lb] at aux_sym_4289; linarith
    · rw [(S.w d).map_add_eq_of_lt_left h, la] at aux_sym_4289; linarith
  have some : ∃ d, aux_sym_9748 (S.w d t) ≠ 0 := by
    by_contra h
    push_neg at h
    obtain ⟨c, hc⟩ := S.regular t fun d => aux_le_lem_3676 (aux_sym_5630 d) (by rw [S.size, aux_sym_7933]) (by rw [h d])
    exact not_lt.2 (le_of_valuation_lem_78 hx c) hc
  have nonneg : ∀ d, 0 ≤ aux_sym_9748 (S.w d (h_step_31909 S.δ0)) - 5 * aux_sym_9748 (S.w d t) := fun d => by
    have := h_step_25304 d; have := h_step_4920 d; have := aux_sym_6453 d
    rcases le_total 0 (aux_sym_9748 (S.w d t)) with h | h
    · rw [min_eq_left h] at *; omega
    · rw [min_eq_right h] at *; omega
  have aux_sym_4598 := S.fin (h_step_31909 S.δ0)
  have aux_sym_8806 := S.fin t
  have fin : (Function.support fun d => aux_sym_9748 (S.w d (h_step_31909 S.δ0)) - 5 * aux_sym_9748 (S.w d t)).Finite := by
    refine (aux_sym_4598.union aux_sym_8806).subset fun d hd => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
    exact hd (by simp [h.1, h.2])
  have sum : ∑ᶠ d, (aux_sym_9748 (S.w d (h_step_31909 S.δ0)) - 5 * aux_sym_9748 (S.w d t)) = 0 := by
    rw [finsum_sub_distrib aux_sym_4598 (aux_sym_8806.subset fun d hd => by
        simp only [Function.mem_support, ne_eq] at hd ⊢; exact fun e => hd (by rw [e, mul_zero])),
      ← mul_finsum (fun d => aux_sym_9748 (S.w d t)) (5 : ℤ), S.sum, S.sum]; simp
  obtain ⟨d, hd⟩ := some
  have := single_le_finsum d fin nonneg
  rw [sum] at this
  have := h_step_25304 d; have := h_step_4920 d; have := aux_sym_6453 d
  rcases le_total 0 (aux_sym_9748 (S.w d t)) with h | h
  · rw [min_eq_left h] at *; omega
  · rw [min_eq_right h] at *; omega

theorem aux_le_lem_2682 {h_step_31909 : (F → F) → F} (hF : AuxStruct302 C aux_sym_7938 t 3 θ) (hF' : AuxStruct302 C h_step_31909 t 3 θ) (hθ : θ < 0) (aux_sym_9449 : t ≠ 0)
    (aux_sym_8993 : t ∈ base) (aux_sym_10493 : ∀ z : C.V, ¬ complexDef_615 C t z → aux_sym_6360 ((C.S z).aux_sym_6643 t) = 0 → ∀ d, aux_sym_9748 ((C.S z).w d t) = 0)
    {x0 : C.V} (hx0 : complexDef_615 C t x0)
    (hs : ∀ x, complexDef_615 C t x → (C.S x).aux_sym_6643 (t ^ 7 * aux_sym_7938 (C.S x).δ0 + h_step_31909 (C.S x).δ0) ≤ 1) :
    ∀ z, aux_sym_5168 C aux_sym_7938 t 3 θ z ≤ 0 ∧ aux_sym_5168 C h_step_31909 t 3 θ z ≤ 0 := by
  haveI := C.finite
  haveI : Nonempty C.V := ⟨C.root⟩
  obtain ⟨z, hz⟩ := Finite.exists_max fun z => max (aux_sym_5168 C aux_sym_7938 t 3 θ z) (aux_sym_5168 C h_step_31909 t 3 θ z)
  have hY : ∀ z', aux_sym_5168 C aux_sym_7938 t 3 θ z' ≤ max (aux_sym_5168 C aux_sym_7938 t 3 θ z) (aux_sym_5168 C h_step_31909 t 3 θ z) :=
    fun z' => (le_max_left _ _).trans (hz z')
  have hY' : ∀ z', aux_sym_5168 C h_step_31909 t 3 θ z' ≤ max (aux_sym_5168 C aux_sym_7938 t 3 θ z) (aux_sym_5168 C h_step_31909 t 3 θ z) :=
    fun z' => (le_max_right _ _).trans (hz z')
  suffices h : max (aux_sym_5168 C aux_sym_7938 t 3 θ z) (aux_sym_5168 C h_step_31909 t 3 θ z) ≤ 0 from fun z' => ⟨(hY z').trans h, (hY' z').trans h⟩
  by_contra hM
  push_neg at hM
  rcases max_choice (aux_sym_5168 C aux_sym_7938 t 3 θ z) (aux_sym_5168 C h_step_31909 t 3 θ z) with e | e
  · obtain ⟨x, hx, hxe⟩ := aux_eq_lem_4581 hF aux_sym_9449 aux_sym_8993 aux_sym_10493 (z := z) (by rw [← e]; linarith) (fun z' => by rw [← e]; exact hY z') hx0
    exact aux_sym_10461 hF hF' hθ aux_sym_9449 aux_sym_8993 hx hM hY hY' (Or.inl (by rw [hxe, e])) (hs x hx)
  · obtain ⟨x, hx, hxe⟩ := aux_eq_lem_4581 hF' aux_sym_9449 aux_sym_8993 aux_sym_10493 (z := z) (by rw [← e]; linarith) (fun z' => by rw [← e]; exact hY' z') hx0
    exact aux_sym_10461 hF hF' hθ aux_sym_9449 aux_sym_8993 hx hM hY hY' (Or.inr (by rw [hxe, e])) (hs x hx)

theorem conv {w : Valuation F Γ} {g t : F} {k : ℕ} (hg : g ≠ 0) (ht : t ≠ 0) (aux_sym_5533 : aux_sym_6360 (w g) = 0) (aux_sym_10808 : aux_sym_6360 (w t) = 0)
    (ho : k * min 0 (aux_sym_9748 (w t)) ≤ aux_sym_9748 (w g)) : w g ≤ max 1 (w t) ^ k := by
  have aux_sym_10007 : w g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have aux_sym_5630 : w t ≠ 0 := (Valuation.ne_zero_iff _).2 ht
  rcases le_total 0 (aux_sym_9748 (w t)) with h | h
  · rw [min_eq_left h, mul_zero] at ho
    rw [max_eq_left (aux_le_lem_3676 aux_sym_5630 aux_sym_10808.le h), one_pow]
    exact aux_le_lem_3676 aux_sym_10007 aux_sym_5533.le ho
  · rw [min_eq_right h] at ho
    rw [max_eq_right (aux_le_lem_10442 aux_sym_5630 aux_sym_10808 h)]
    refine (aux_sym_2097 aux_sym_10007 (pow_ne_zero _ aux_sym_5630)).2 (Or.inr ⟨by rw [aux_lem_27474 aux_sym_5630, aux_sym_10808, aux_sym_5533, mul_zero], ?_⟩)
    rw [aux_eq_lem_11043 aux_sym_5630]; exact ho

theorem aux_le_lem_9848 (hF : AuxStruct302 C aux_sym_7938 t k θ) (hθ : θ < 0) (aux_sym_9449 : t ≠ 0) (aux_sym_8993 : t ∈ base) (hb : ∀ z, aux_sym_5168 C aux_sym_7938 t k θ z ≤ 0)
    {x : C.V} (hx : complexDef_615 C t x) (d : (C.S x).Dir) :
    (C.S x).w d (aux_sym_7938 (C.S x).δ0) ≤ max 1 ((C.S x).w d t) ^ k := by
  have t1 : (C.S x).aux_sym_6643 t = 1 := eq_of_valuation_lem_453 hx
  have aux_sym_7933 : aux_sym_6360 ((C.S x).aux_sym_6643 t) = 0 := by rw [t1, aux_sym_1385]
  have h_step_44437 : ∀ g : F, aux_decl_26 (C.S x) g t k = aux_sym_6360 ((C.S x).aux_sym_6643 g) := fun g => by unfold aux_decl_26; rw [aux_sym_7933, max_self, mul_zero, sub_zero]
  by_cases aux_sym_6713 : aux_sym_7938 (C.S x).δ0 = 0
  · rw [aux_sym_6713, map_zero]; exact zero_le'
  have hl : aux_sym_6360 ((C.S x).aux_sym_6643 (aux_sym_7938 (C.S x).δ0)) ≤ 0 := by
    have := hb x; unfold aux_sym_5168 at this; rw [if_neg aux_sym_6713, h_step_44437] at this; exact this
  rcases hl.lt_or_eq with h | h
  · exact (aux_lt_lem_684 (S := C.S x) d (aux_lt_lem_754 ((Valuation.ne_zero_iff _).2 aux_sym_6713) h)).le.trans
      (one_le_pow₀ (le_max_left _ _))
  · have hM' : θ < aux_decl_26 (C.S x) (aux_sym_7938 (C.S x).δ0) t k := by rw [h_step_44437, h]; exact hθ
    have cd := aux_eq_lem_15960 hF aux_sym_6713 hM'
    have nd : aux_sym_7938 ((C.S x).δ d) ≠ 0 := fun e => by
      have := (cd d).1; rw [e, map_zero] at this; exact aux_sym_6713    ((Valuation.zero_iff _).1 this.symm)
    have := le_of_valuation_subalgebra_lem C d k nd aux_sym_9449 aux_sym_8993 ⟨(hF.tm _).1, (hF.tm  _).2.1⟩ aux_sym_7933 (fun z' d' he => by
        have h_step_18751 : (C.S x).δ d = (C.S z').δ d' := (C.edge _    _ he).1
        rw [h_step_18751]
        refine (aux_le_lem_3044 hF z' d' (h_step_18751 ▸ nd)).trans (max_le     (hb z') hθ.le) |>.trans (le_of_eq ?_)
        rw [← h_step_18751, h_step_44437, (cd d).1, h])
      (fun R hR hR' => hF.aux_sym_5923 R hR _ hR') (fun u hu hu' =>     hF.pl _ u hu hu')
    rw [(cd d).2 d] at this
    exact conv aux_sym_6713 aux_sym_9449 (by rw [(C.S x).size, h]) (by rw [(C.S x).size, aux_sym_7933]) this

end aux_sym_5167.AuxNs1900.aux_sym_3252
