import Proofs.Valuation.ValuationDerivationPoly8

noncomputable section
namespace aux_sym_5167.AuxNs1900.aux_sym_3200
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 aux_sym_5167.AuxNs1900 aux_sym_5167.AuxNs1900.aux_sym_7915 aux_sym_5167.AuxNs1900.aux_sym_5576

variable {K F : Type} [NormedField K] [Field F] [Algebra K F] {D : Derivation K F F}
local notation "ι" => algebraMap K F

theorem aux_le_lem_15 (S : aux_sym_348 2 K F D) (hN : norm_aux K S.aux_sym_6643) {c : K} (hc : ‖c‖ ≤ 1) (d : S.Dir) :
    S.w d (ι c) ≤ 1 := by
  have : S.aux_sym_6643 (ι c) ≤ 1 := by
    have := (hN c 1).2 (by rw [norm_one]; exact hc); rwa [map_one, Valuation.map_one] at this
  exact aux_le_lem_10680 d this (S.const d c)

theorem aux_sym_3768 (S : aux_sym_348 2 K F D) {c : K} {d : S.Dir} (h : S.w d (ι c) < 1) (d' : S.Dir) :
    S.w d' (ι c) < 1 := by
  by_cases c0 : ι c = 0
  · rw [c0, Valuation.map_zero]; exact zero_lt_one
  have n : ∀ d, S.w d (ι c) ≠ 0 := fun d => (Valuation.ne_zero_iff _).2 c0
  have l : aux_sym_6360 (S.w d (ι c)) < 0 := by
    rcases (aux_sym_7012 (n d) h.le).lt_or_eq with h' | h'
    · exact h'
    · exact absurd (aux_eq_lem_12113 (n d) one_ne_zero (by rw [h', aux_sym_1385]) (by rw [S.const, aux_lem_10182])) h.ne
  rw [S.size] at l
  exact aux_lt_lem_754 (n d') (by rw [S.size]; exact l)

theorem norm_le_lem_297 (S : aux_sym_348 2 K F D) (hN : norm_aux K S.aux_sym_6643) {c : K} {d : S.Dir} (h : S.w d (ι c) ≤ 1) :
    ‖c‖ ≤ 1 := by
  by_cases c0 : ι c = 0
  · rw [(map_eq_zero_iff _ (algebraMap K F).injective).1 c0, norm_zero]; exact zero_le_one
  have n := (Valuation.ne_zero_iff S.aux_sym_6643).2 c0
  have l := aux_sym_7012 ((Valuation.ne_zero_iff _).2 c0) h
  rw [S.size] at l
  have : S.aux_sym_6643 (ι c) ≤ 1 := aux_le_lem_3676 n l (by rw [S.aux_sym_4058])
  have := (hN c 1).1 (by rwa [map_one, Valuation.map_one])
  rwa [norm_one] at this

section
variable {base : Set F} {aux_sym_10853 : (F → F) → Set F} (C : Complex 2 K F D base aux_sym_10853)

theorem aux_le_lem_9695 {t g : F} (k : ℕ) (aux_sym_9449 : t ≠ 0) (hg0 : g ≠ 0) (hb : g ∈ base ∧ t ∈ base)
    (hT : ∀ δ, g ∈ aux_sym_10853 δ ∧ t ∈ aux_sym_10853 δ ∧ t⁻¹ ∈ aux_sym_10853 δ) (hgl : g ∈ AuxNs1678 K t k)
    (hmax : ∀ z, aux_decl_26 (C.S z) g t k ≤ 0) {x : C.V} (hx : complexDef_615 C t x) (hle : (C.S x).aux_sym_6643 g ≤ 1)
    (d : (C.S x).Dir) : (C.S x).w d g ≤ max 1 ((C.S x).w d t) ^ k := by
  have aux_sym_10007 : ∀ (S : aux_sym_348 2 K F D) d, S.w d g ≠ 0 := fun S d => (Valuation.ne_zero_iff _).2 hg0
  have aux_sym_5630 : ∀ (S : aux_sym_348 2 K F D) d, S.w d t ≠ 0 := fun S d => (Valuation.ne_zero_iff _).2 aux_sym_9449
  have aux_sym_10808 : aux_sym_6360 ((C.S x).w d t) = 0 := by rw [(C.S x).size, eq_of_valuation_lem_453 hx, aux_sym_1385]
  have aux_sym_5533 : aux_sym_6360 ((C.S x).w d g) ≤ 0 := by
    rw [(C.S x).size]; exact aux_sym_7012 ((Valuation.ne_zero_iff _).2 hg0) hle
  rcases aux_sym_5533.lt_or_eq with hl | hl
  · exact (aux_lt_lem_754 (aux_sym_10007 _ d) hl).le.trans (one_le_pow₀ (le_max_left _ _))
  have Q : (0 ≤ aux_sym_9748 ((C.S x).w d t) → 0 ≤ aux_sym_9748 ((C.S x).w d g)) ∧
      (aux_sym_9748 ((C.S x).w d t) < 0 → k * aux_sym_9748 ((C.S x).w d t) ≤ aux_sym_9748 ((C.S x).w d g)) := by
    rcases C.kinds x d with ⟨⟨z', d'⟩, he⟩ | ⟨R, hR, hR'⟩ | ⟨n, -, u, hu1, hu2, -, -, hu⟩
    · obtain ⟨-, len, hlen, hl'⟩ := C.edge _ _ he
      have eg := (hl' g (hT _).1).2.1
      have aux_sym_4369 := (hl' t (hT _).2.1).2.1
      simp only [] at eg aux_sym_4369
      rw [(C.S z').size] at eg aux_sym_4369
      have hm := hmax z'
      unfold aux_decl_26 at hm
      rw [eg, aux_sym_4369, hl, aux_sym_10808] at hm
      constructor
      · intro h
        have : max 0 (0 - len * (aux_sym_9748 ((C.S x).w d t) : ℝ)) = 0 :=
          max_eq_left (by have h0 : (0 : ℝ) ≤ aux_sym_9748 ((C.S x).w d t) := (by exact_mod_cast h); nlinarith)
        rw [this] at hm
        have : (0 : ℝ) ≤ aux_sym_9748 ((C.S x).w d g) := by by_contra b; push_neg at b; nlinarith
        exact_mod_cast this
      · intro h
        have h' : (aux_sym_9748 ((C.S x).w d t) : ℝ) < 0 := by exact_mod_cast h
        have : max 0 (0 - len * (aux_sym_9748 ((C.S x).w d t) : ℝ)) = 0 - len * aux_sym_9748 ((C.S x).w d t) :=
          max_eq_right (by nlinarith)
        rw [this] at hm
        have : (k : ℝ) * aux_sym_9748 ((C.S x).w d t) ≤ aux_sym_9748 ((C.S x).w d g) := by
          by_contra b; push_neg at b; nlinarith
        exact_mod_cast this
    · have aux_sym_9350 := (hR' g (hR g hb.1).1).2.2
      have aux_sym_2141 := (hR' t (hR t hb.2).1).2.2
      have aux_sym_4208 := (hR' t⁻¹ (hR t hb.2).2).2.2
      rw [map_inv₀, aux_eq_lem_4225 (aux_sym_5630 _ d)] at aux_sym_4208
      exact ⟨fun _ => aux_sym_9350, fun h => by omega⟩
    · have hP : aux_sym_9762 K u := ⟨hu1, hu2⟩
      have aux_sym_10248 := hgl u hP
      obtain ⟨eg, -⟩ := hu g (hT _).1
      obtain ⟨aux_sym_4369, -⟩ := hu t (hT _).2.1
      have un : ∀ y : F, y ≠ 0 → u y ≠ 0 := fun y hy => (Valuation.ne_zero_iff _).2 hy
      rw [eg, aux_sym_4369]
      constructor
      · intro h
        have : u t ≤ 1 := aux_le_lem_3676 (un t aux_sym_9449) (by rw [hu1]) h
        rw [max_eq_left this, one_pow] at aux_sym_10248
        exact aux_le_lem_1947 (un g hg0) (hu1 g) aux_sym_10248
      · intro h
        have h_step_13165 : 1 ≤ u t := aux_le_lem_10442 (un t aux_sym_9449) (hu1 t) h.le
        rw [max_eq_right h_step_13165] at aux_sym_10248
        rcases (aux_sym_2097 (un g hg0) (pow_ne_zero _ (un t aux_sym_9449))).1 aux_sym_10248 with h' | ⟨-, h'⟩
        · rw [hu1, aux_lem_27474 (un t aux_sym_9449), hu1, mul_zero] at h'; exact absurd h' (lt_irrefl _)
        · rwa [aux_eq_lem_11043 (un t aux_sym_9449)] at h'
  rcases le_or_gt 0 (aux_sym_9748 ((C.S x).w d t)) with h | h
  · have : (C.S x).w d t ≤ 1 := aux_le_lem_3676 (aux_sym_5630 _ d) aux_sym_10808.le h
    rw [max_eq_left this, one_pow]
    exact aux_le_lem_3676 (aux_sym_10007 _ d) hl.le (Q.1 h)
  · have h_step_13165 : 1 ≤ (C.S x).w d t := aux_le_lem_10442 (aux_sym_5630 _ d) aux_sym_10808 h.le
    rw [max_eq_right h_step_13165]
    refine (aux_sym_2097 (aux_sym_10007 _ d) (pow_ne_zero _ (aux_sym_5630 _ d))).2 (Or.inr ⟨?_, ?_⟩)
    · rw [aux_lem_27474 (aux_sym_5630 _ d), aux_sym_10808, hl, mul_zero]
    · rw [aux_eq_lem_11043 (aux_sym_5630 _ d)]; exact Q.2 h
end

theorem aux_lem_7566 {α : Type*} {r : α → α → Prop} {P : α → Prop} (h : ∀ a b, r a b → P a → P b) {a b : α}
    (hab : Relation.TransGen r a b) (ha : P a) : P b := by
  induction hab with
  | single hs => exact h _ _ hs ha
  | tail _ hs ih => exact h _ _ hs ih

section steps
variable [IsUltrametricDist K] [IsAlgClosed K] {base : Set F} {aux_sym_10853 : (F → F) → Set F} (C : Complex 2 K F D base aux_sym_10853)

theorem le_of_valuation_lem_272 {v : Valuation F Γ} {t : F} (aux_sym_9449 : t ≠ 0) (h : v t⁻¹ ≤ 1) : 1 ≤ v t :=
  calc (1 : Γ) = v (t * t⁻¹) := by rw [mul_inv_cancel₀ aux_sym_9449, Valuation.map_one]
    _ = v t * v t⁻¹ := Valuation.map_mul _ _ _
    _ ≤ v t * 1 := mul_le_mul_right h _
    _ = v t := mul_one _

theorem inv_le_one' {v : Valuation F Γ} {t : F} (aux_sym_9449 : t ≠ 0) (h : 1 ≤ v t) : v t⁻¹ ≤ 1 := by
  by_contra b
  rw [not_le] at b
  have : (1 : Γ) < v t * v t⁻¹ := lt_of_lt_of_le b (le_mul_of_one_le_left' h)
  rw [← Valuation.map_mul, mul_inv_cancel₀ aux_sym_9449, Valuation.map_one] at this
  exact lt_irrefl _ this

theorem aux_eq_lem_416 (hN : ∀ x, norm_aux K (C.S x).aux_sym_6643) {t m : F} (aux_sym_9449 : t ≠ 0) (h_step_23726 : ∀ δ, t ∈ aux_sym_10853 δ ∧ t⁻¹ ∈ aux_sym_10853 δ)
    (hm : m = 1 ∨ m = t) {e1 e2 : Σ x, (C.S x).Dir} (hs : AuxNs57 C t e1 e2)
    (h : (C.S e1.1).w e1.2 m = max 1 ((C.S e1.1).w e1.2 t)) :
    (C.S e2.1).w e2.2 m = max 1 ((C.S e2.1).w e2.2 t) := by
  cases hs with
  | edge he =>
    obtain ⟨-, len, -, hl⟩ := C.edge _ _ he
    have c1 := (hl t (h_step_23726 _).1).2.2
    have c2 := (hl t⁻¹ (h_step_23726 _).2).2.2
    rcases hm with rfl | rfl
    · rw [Valuation.map_one] at h ⊢
      have : (C.S e1.1).w e1.2 t ≤ 1 := by
        have := le_max_right 1 ((C.S e1.1).w e1.2 t); rwa [← h] at this
      exact (max_eq_left (c1.1 this)).symm
    · have : 1 ≤ (C.S e1.1).w e1.2 m := by
        have := le_max_left 1 ((C.S e1.1).w e1.2 m); rwa [← h] at this
      exact (max_eq_right (le_of_valuation_lem_272 aux_sym_9449 (c2.1 (inv_le_one' aux_sym_9449 this)))).symm
  | aux_sym_7863 d d' hz =>
    dsimp only at h ⊢
    rename_i z
    have hns : ¬ ((C.S z).aux_sym_6643 t = 1 ∧ ∀ c : K, ¬ (C.S z).aux_sym_6643 (t - ι c) < 1) := fun ⟨a, b⟩ =>
      hz (aux_lem_11373 _ (hN z) a b)
    rcases aux_sym_194 (C.S z) hns with hl | hg
    · rw [max_eq_left (hl d)] at h; rw [max_eq_left (hl d')]
      rcases hm with rfl | rfl
      · exact Valuation.map_one _
      · have aux_sym_7933 : aux_sym_6360 ((C.S z).aux_sym_6643 m) = 0 := by rw [← (C.S z).size d, h, aux_sym_1385]
        exact flat (C.S z) aux_sym_9449 hns aux_sym_7933 d'
    · rw [max_eq_right (hg d).le] at h; rw [max_eq_right (hg d').le]
      rcases hm with rfl | rfl
      · rw [Valuation.map_one] at h; exact absurd h (hg d).ne
      · rfl

theorem eq_of_valuation_lem_66 {v : Valuation F Γ} {g m : F} (k : ℕ) (hg : v g ≠ 0) (hm : v m ≠ 0) :
    aux_sym_6360 (v (g / m ^ k)) = aux_sym_6360 (v g) - k * aux_sym_6360 (v m) := by
  rw [map_div₀, Valuation.map_pow, div_eq_mul_inv, aux_lem_10854 hg (inv_ne_zero (pow_ne_zero _ hm)),
    aux_eq_lem_503 (pow_ne_zero _ hm), aux_lem_27474 hm]; ring

theorem eq_of_valuation_lem_254 {v : Valuation F Γ} {g m : F} (k : ℕ) (hg : v g ≠ 0) (hm : v m ≠ 0) :
    aux_sym_9748 (v (g / m ^ k)) = aux_sym_9748 (v g) - k * aux_sym_9748 (v m) := by
  rw [map_div₀, Valuation.map_pow, div_eq_mul_inv, aux_lem_10337 hg (inv_ne_zero (pow_ne_zero _ hm)),
    aux_eq_lem_4225 (pow_ne_zero _ hm), aux_eq_lem_11043 hm]; ring

theorem aux_sym_16 (hN : ∀ x, norm_aux K (C.S x).aux_sym_6643) {t g m : F} (k : ℕ) (aux_sym_9449 : t ≠ 0) (hg0 : g ≠ 0)
    (hm : m = 1 ∨ m = t) {z : C.V} (hz : ¬ complexDef_615 C t z) {d : (C.S z).Dir}
    (h : (C.S z).w d m = max 1 ((C.S z).w d t)) :
    aux_sym_6360 ((C.S z).aux_sym_6643 (g / m ^ k)) = aux_decl_26 (C.S z) g t k ∧ ∀ d'', aux_sym_9748 ((C.S z).w d'' (g / m ^ k)) = aux_sym_8446 (C.S z) g t k d'' := by
  have hns : ¬ ((C.S z).aux_sym_6643 t = 1 ∧ ∀ c : K, ¬ (C.S z).aux_sym_6643 (t - ι c) < 1) := fun ⟨a, b⟩ =>
    hz (aux_lem_11373 _ (hN z) a b)
  have m0 : m ≠ 0 := by rcases hm with rfl | rfl; exacts [one_ne_zero, aux_sym_9449]
  have aux_sym_7789 : ∀ (v : Valuation F Γ) {y : F}, y ≠ 0 → v y ≠ 0 := fun v y hy => (Valuation.ne_zero_iff _).2 hy
  unfold aux_decl_26 aux_sym_8446
  rcases lt_trichotomy (aux_sym_6360 ((C.S z).aux_sym_6643 t)) 0 with hl | hl | hl
  ·
    have aux_sym_9905 : (C.S z).w d t < 1 := aux_lt_lem_754 (aux_sym_7789 _ aux_sym_9449) (by rw [(C.S z).size]; exact hl)
    have e1 : m = 1 := by
      rcases hm with rfl | rfl
      · rfl
      · rw [max_eq_left aux_sym_9905.le] at h; exact absurd h aux_sym_9905.ne
    subst e1
    simp only [one_pow, div_one, max_eq_left hl.le, mul_zero, sub_zero, if_neg (not_lt.2 hl.le), implies_true,
      and_self]
  · have fl := flat (C.S z) aux_sym_9449 hns hl
    have aux_sym_3055 : (C.S z).aux_sym_6643 t = 1 := aux_eq_lem_12113 (aux_sym_7789 _ aux_sym_9449) one_ne_zero (by rw [hl, aux_sym_1385]) (by rw [(C.S z).aux_sym_4058, aux_lem_10182])
    refine ⟨?_, fun d'' => ?_⟩
    · rw [eq_of_valuation_lem_66 k (aux_sym_7789 _ hg0) (aux_sym_7789 _ m0), hl, max_self, mul_zero, sub_zero]
      rcases hm with rfl | rfl
      · rw [Valuation.map_one, aux_sym_1385, mul_zero, sub_zero]
      · rw [aux_sym_3055, aux_sym_1385, mul_zero, sub_zero]
    · rw [eq_of_valuation_lem_254 k (aux_sym_7789 _ hg0) (aux_sym_7789 _ m0), if_neg (by rw [hl]; exact lt_irrefl _), mul_zero, sub_zero]
      rcases hm with rfl | rfl
      · rw [Valuation.map_one, aux_lem_10182, mul_zero, sub_zero]
      · rw [fl d'', aux_lem_10182, mul_zero, sub_zero]
  ·
    have aux_sym_4488 : 1 < (C.S z).w d t := aux_lt_lem_1264 (aux_sym_7789 _ aux_sym_9449) (by rw [(C.S z).size]; exact hl)
    have e1 : m = t := by
      rcases hm with rfl | rfl
      · rw [Valuation.map_one, max_eq_right aux_sym_4488.le] at h; exact absurd h.symm aux_sym_4488.ne'
      · rfl
    subst e1
    refine ⟨?_, fun d'' => ?_⟩
    · rw [eq_of_valuation_lem_66 k (aux_sym_7789 _ hg0) (aux_sym_7789 _ aux_sym_9449), max_eq_right hl.le]
    · rw [eq_of_valuation_lem_254 k (aux_sym_7789 _ hg0) (aux_sym_7789 _ aux_sym_9449), if_pos hl]

theorem lt_of_norm_lem_4 (hN : ∀ x, norm_aux K (C.S x).aux_sym_6643) {t g m : F} (k : ℕ) (aux_sym_9449 : t ≠ 0) (hg0 : g ≠ 0)
    (hb : g ∈ base ∧ t ∈ base) (hT : ∀ δ, g ∈ aux_sym_10853 δ ∧ t ∈ aux_sym_10853 δ ∧ t⁻¹ ∈ aux_sym_10853 δ)
    (h_step_17829 : ∀ δ, g / m ^ k ∈ aux_sym_10853 δ) (hgl : g ∈ AuxNs1678 K t k) (hmax : ∀ z, aux_decl_26 (C.S z) g t k ≤ 0)
    (hlast : ∀ e e', C.Edge e e' → ∀ g ∈ aux_sym_10853 ((C.S e.1).δ e.2), ∀ c : K, (C.S e.1).w e.2 g ≤ 1 →
      (C.S e.1).w e.2 (g - ι c) < 1 → (C.S e'.1).w e'.2 (g - ι c) < 1)
    (hm : m = 1 ∨ m = t) {c : K} (hc : ‖c‖ ≤ 1) {e1 e2 : Σ x, (C.S x).Dir} (hs : AuxNs57 C t e1 e2)
    (hI : (C.S e1.1).w e1.2 m = max 1 ((C.S e1.1).w e1.2 t))
    (aux_sym_6589 : (C.S e1.1).w e1.2 (g / m ^ k - ι c) < 1) : (C.S e2.1).w e2.2 (g / m ^ k - ι c) < 1 := by
  cases hs with
  | edge he =>
    refine hlast _ _ he _ (h_step_17829 _) c ?_ aux_sym_6589
    rw [show g / m ^ k = (g / m ^ k - ι c) + ι c by ring]
    exact (Valuation.map_add _ _ _).trans (max_le aux_sym_6589.le (aux_le_lem_15 _ (hN _) hc _))
  | aux_sym_7863 d d' hz =>
    dsimp only at hI aux_sym_6589 ⊢
    rename_i z
    have m0 : m ≠ 0 := by rcases hm with rfl | rfl; exacts [one_ne_zero, aux_sym_9449]
    have x0 : g / m ^ k ≠ 0 := div_ne_zero hg0 (pow_ne_zero _ m0)
    have aux_sym_7789 : ∀ (v : Valuation F Γ) {y : F}, y ≠ 0 → v y ≠ 0 := fun v y hy => (Valuation.ne_zero_iff _).2 hy
    obtain ⟨hlg, aux_sym_1338⟩ := aux_sym_16 C hN k aux_sym_9449 hg0 hm hz hI
    have aux_sym_10493 : ∀ z : C.V, ¬ complexDef_615 C t z → aux_sym_6360 ((C.S z).aux_sym_6643 t) = 0 → ∀ d, aux_sym_9748 ((C.S z).w d t) = 0 :=
      fun z hz h0 d => by rw [flat (C.S z) aux_sym_9449 (fun ⟨a, b⟩ => hz (aux_lem_11373 _ (hN z) a b)) h0 d, aux_lem_10182]
    rcases (hmax z).lt_or_eq with hp | hp
    · have xl : ∀ d'', (C.S z).w d'' (g / m ^ k) < 1 := fun d'' =>
        aux_lt_lem_754 (aux_sym_7789 _ x0) (by rw [(C.S z).size, hlg]; exact hp)
      have cl : (C.S z).w d (ι c) < 1 := by
        rw [show ι c = g / m ^ k - (g / m ^ k - ι c) by ring]
        exact (Valuation.map_sub _ _ _).trans_lt (max_lt (xl d) aux_sym_6589)
      exact (Valuation.map_sub _ _ _).trans_lt (max_lt (xl d') (aux_sym_3768 _ cl d'))
    · have h_step_5434 : ∀ z', aux_decl_26 (C.S z') g t k ≤ aux_decl_26 (C.S z) g t k := fun z' => (hmax z').trans hp.symm.le
      have h_step_8053 := aux_lem_22251 C k hg0 aux_sym_9449 h_step_5434 aux_sym_10493 hz hb hT hgl
      have x1 : ∀ d'', (C.S z).w d'' (g / m ^ k) ≤ 1 := fun d'' =>
        aux_le_lem_3676 (aux_sym_7789 _ x0) (by rw [(C.S z).size, hlg, hp]) (by rw [aux_sym_1338, h_step_8053])
      obtain ⟨c', hc'⟩ := (C.S z).regular _ x1
      have l' : ∀ d'', (C.S z).w d'' (g / m ^ k - ι c') < 1 := fun d'' => aux_lt_lem_684 (S := C.S z) d'' hc'
      have cd : (C.S z).w d (ι (c' - c)) < 1 := by
        rw [map_sub, show ι c' - ι c = (g / m ^ k - ι c) - (g / m ^ k - ι c') by ring]
        exact (Valuation.map_sub _ _ _).trans_lt (max_lt aux_sym_6589 (l' d))
      have h_step_32550 := aux_sym_3768 _ cd d'
      rw [map_sub] at h_step_32550
      rw [show g / m ^ k - ι c = (g / m ^ k - ι c') + (ι c' - ι c) by ring]
      exact (Valuation.map_add _ _ _).trans_lt (max_lt (l' d') h_step_32550)
end steps

section aux_sym_1480
variable [IsUltrametricDist K] [IsAlgClosed K] {base : Set F} {aux_sym_10853 : (F → F) → Set F}
  {C : Complex 2 K F D base aux_sym_10853}

theorem aux_sym_1605 (core : Core C) (hN : ∀ x, norm_aux K (C.S x).aux_sym_6643) (hc : ∀ x, aux_sym_6426.auxDef_7427 (C.S x) ∅) {t : F}
    (hcov : ∀ w ∈ AuxNs417 K t, ∃ x, (C.S x).aux_sym_6643.IsEquiv w) (x0 : {x // complexDef_615 C t x}) (G : Set (ℕ × F))
    (hD : D t ≠ 0) (h1 : (1 : F) ∈ base) (aux_sym_8993 : t ∈ base) (h_step_4260 : ∀ s ∈ G, s.2 ∈ base)
    (hT : ∀ δ, t ∈ aux_sym_10853 δ ∧ t⁻¹ ∈ aux_sym_10853 δ ∧ ∀ s ∈ G, s.2 ∈ aux_sym_10853 δ ∧ s.2 / t ^ s.1 ∈ aux_sym_10853 δ)
    (hlast : ∀ e e', C.Edge e e' → ∀ g ∈ aux_sym_10853 ((C.S e.1).δ e.2), ∀ c : K, (C.S e.1).w e.2 g ≤ 1 →
      (C.S e.1).w e.2 (g - ι c) < 1 → (C.S e'.1).w e'.2 (g - ι c) < 1) :
    (aux_sym_288 hc hcov x0).AuxNs1035 G := by
  rintro ⟨k, g⟩ hs hgl hle
  dsimp only at hgl hle ⊢
  have aux_sym_9449 : t ≠ 0 := fun h => hD (by rw [h, map_zero])
  have h_step_23726 : ∀ δ, t ∈ aux_sym_10853 δ ∧ t⁻¹ ∈ aux_sym_10853 δ := fun δ => ⟨(hT δ).1, (hT δ).2.1⟩
  have h_step_23583 : ∀ {m : F}, m = 1 ∨ m = t → ∀ {e1 e2 : Σ x, (C.S x).Dir}, Relation.TransGen (AuxNs57 C t) e1 e2 →
      (C.S e1.1).w e1.2 m = max 1 ((C.S e1.1).w e1.2 t) → (C.S e2.1).w e2.2 m = max 1 ((C.S e2.1).w e2.2 t) :=
by
    intro m hm e1 e2 p h
    exact aux_lem_7566 (P := fun e : (Σ x, (C.S x).Dir) => (C.S e.1).w e.2 m = max 1 ((C.S e.1).w e.2 t))
      (fun _ _ s h => aux_eq_lem_416 C hN aux_sym_9449 h_step_23726 hm s h) p h
  have mem : ∀ {m : F}, m ∈ ({1, t} : Set F) → m = 1 ∨ m = t := fun hm => by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hm
  by_cases hg0 : g = 0
  · subst hg0
    refine ⟨fun x d => by rw [Valuation.map_zero]; exact zero_le', fun e e' he m hm h => ⟨h_step_23583 (mem hm) he h, 0, ?_, ?_⟩⟩
    · rw [zero_div, map_zero, sub_zero, Valuation.map_zero]; exact zero_lt_one
    · rw [zero_div, map_zero, sub_zero, Valuation.map_zero]; exact zero_lt_one
  have h_step_7668 : ∀ δ, g ∈ aux_sym_10853 δ ∧ t ∈ aux_sym_10853 δ ∧ t⁻¹ ∈ aux_sym_10853 δ := fun δ => ⟨((hT δ).2.2 _ hs).1, (hT δ).1, (hT δ).2.1⟩
  have hb : g ∈ base ∧ t ∈ base := ⟨h_step_4260 _ hs, aux_sym_8993⟩
  have aux_sym_4613 : ∀ x, complexDef_615 C t x → (C.S x).aux_sym_6643 g ≤ 1 := fun x hx => by
    have := hle _ hx 1 (by rw [norm_one]); rwa [map_one, Valuation.map_one] at this
  have hlg : ∀ x, complexDef_615 C t x → aux_sym_6360 ((C.S x).aux_sym_6643 g) ≤ 0 := fun x hx =>
    aux_sym_7012 ((Valuation.ne_zero_iff _).2 hg0) (aux_sym_4613 x hx)
  have hmax := aux_sym_7991 C core hN k hg0 hD h1 hb h_step_7668 hgl hlg
  have g1 : ∀ (x : {x // complexDef_615 C t x}) d, (C.S x.1).w d g ≤ max 1 ((C.S x.1).w d t) ^ k := fun x d =>
    aux_le_lem_9695 C k aux_sym_9449 hg0 hb h_step_7668 hgl hmax x.2 (aux_sym_4613 _ x.2) d
  refine ⟨fun x d => g1 x d, fun e e' he m hm h => ?_⟩
  change (C.S e.1.1).w e.2 m = max 1 ((C.S e.1.1).w e.2 t) at h
  change (C.S e'.1.1).w e'.2 m = max 1 ((C.S e'.1.1).w e'.2 t) ∧ ∃ c : K,
    (C.S e.1.1).w e.2 (g / m ^ k - ι c) < 1 ∧ (C.S e'.1.1).w e'.2 (g / m ^ k - ι c) < 1
  have hm' := mem hm
  have m0 : m ≠ 0 := by rcases hm' with rfl | rfl; exacts [one_ne_zero, aux_sym_9449]
  have h_step_17829 : ∀ δ, g / m ^ k ∈ aux_sym_10853 δ := fun δ => by
    rcases hm' with rfl | rfl
    · rw [one_pow, div_one]; exact ((hT δ).2.2 _ hs).1
    · exact ((hT δ).2.2 _ hs).2
  have st : (C.S e.1.1).w e.2 (g / m ^ k) ≤ 1 := by
    have hw : (C.S e.1.1).w e.2 m ≠ 0 := (Valuation.ne_zero_iff _).2 m0
    rw [map_div₀, Valuation.map_pow, div_le_one₀ (zero_lt_iff.2 (pow_ne_zero _ hw))]
    have := g1 e.1 e.2; rwa [← h] at this
  obtain ⟨c, h_step_8070⟩ := (C.S e.1.1).value e.2 _ st
  have hc : ‖c‖ ≤ 1 := by
    refine norm_le_lem_297 (C.S e.1.1) (hN _) (d := e.2) ?_
    rw [show ι c = g / m ^ k - (g / m ^ k - ι c) by ring]
    exact (Valuation.map_sub _ _ _).trans (max_le st h_step_8070.le)
  have res := aux_lem_7566 (P := fun e : (Σ x, (C.S x).Dir) => (C.S e.1).w e.2 m = max 1 ((C.S e.1).w e.2 t) ∧
      (C.S e.1).w e.2 (g / m ^ k - ι c) < 1)
    (fun _ _ s ⟨hI, aux_sym_6589⟩ => ⟨aux_eq_lem_416 C hN aux_sym_9449 h_step_23726 hm' s hI,
      lt_of_norm_lem_4 C hN k aux_sym_9449 hg0 hb h_step_7668 h_step_17829 hgl hmax hlast hm' hc s hI aux_sym_6589⟩) he ⟨h, h_step_8070⟩
  exact ⟨res.1, c, h_step_8070, res.2⟩
end aux_sym_1480

end aux_sym_5167.AuxNs1900.aux_sym_3200
