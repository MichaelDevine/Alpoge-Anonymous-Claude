import Proofs.IntermediateField.IntermediateFieldValuationDerivation67

noncomputable section

namespace aux_sym_5167.aux_sym_4461

open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 IntermediateField

namespace AuxNs6071

theorem aux_eq_lem_11907 {α : Type} {p q : α → Prop} (h : ∀ x, p x ↔ q x) (hp : ∃ x, p x)
    (hq : ∃ x, q x) : hp.choose = hq.choose := by
  obtain rfl : p = q := funext fun x => propext (h x)
  rfl

section sumDef_166
variable {F : Type} [Field F]

theorem of_list_lem_4 {N M : ℕ} {L : List F} (h : N ≤ M) : auxDef_1897 N L ⊆ auxDef_1897 M L := by
  rintro g ⟨e, he, rfl⟩
  exact ⟨e, fun i => (he i).trans (by exact_mod_cast h), rfl⟩

theorem mem_of_list_lem_41 {L : List F} {x : F} (hx : x ∈ L) : x ∈ auxDef_1897 1 L := by
  obtain ⟨n, rfl⟩ := List.get_of_mem hx
  refine ⟨Pi.single n 1, fun i => ?_, ?_⟩
  · by_cases h : i = n
    · subst h; simp
    · simp [h]
  · rw [Finset.prod_eq_single n (fun b _ hb => by simp [hb]) (by simp)]
    simp

theorem mem_of_list_lem_63 {L : List F} (N : ℕ) : (1 : F) ∈ auxDef_1897 N L :=
  ⟨0, fun _ => by simp, by simp⟩

theorem mem_of_list_lem_39 {N : ℕ} {L : List F} {g : F} (hg : g ∈ auxDef_1897 N L) : g⁻¹ ∈ auxDef_1897 N L := by
  obtain ⟨e, he, rfl⟩ := hg
  refine ⟨-e, fun i => by simpa using he i, ?_⟩
  rw [← Finset.prod_inv_distrib]
  simp [zpow_neg]

theorem mem_of_list_lem_9 {N M : ℕ} {L : List F} {g h : F} (hg : g ∈ auxDef_1897 N L)
    (hh : h ∈ auxDef_1897 M L) (h0 : g * h ≠ 0) : g * h ∈ auxDef_1897 (N + M) L := by
  obtain ⟨e, he, rfl⟩ := hg
  obtain ⟨e', aux_sym_7719, rfl⟩ := hh
  have hg0 := Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul h0)
  have aux_sym_8602 := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h0)
  refine ⟨e + e', fun i => ?_, ?_⟩
  · have h1 := abs_add_le (e i) (e' i)
    have h2 := he i
    have h3 := aux_sym_7719 i
    show |e i + e' i| ≤ ((N + M : ℕ) : ℤ)
    push_cast
    linarith
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hL : L.get i = 0
    · have h1 : e i = 0 := by
        by_contra aux_sym_8036
        exact hg0 i (Finset.mem_univ _) (by rw [hL, zero_zpow _ aux_sym_8036])
      have h2 : e' i = 0 := by
        by_contra aux_sym_8036
        exact aux_sym_8602 i (Finset.mem_univ _) (by rw [hL, zero_zpow _ aux_sym_8036])
      simp [h1, h2]
    · exact (zpow_add₀ hL _ _).symm

end sumDef_166

section Rep
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
  (w w' : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F)

def aux_sym_96 (N : ℕ) (f : Valuation F Γ → Γ) : Prop :=
  ∃ g ∈ auxDef_1897 N (aux_sym_1281 D δ a ζ), f w = w g ∧ f w' = w' g

def AuxNs2654 (b : Fin 4 → F) : Prop := ∃ k i, b = aux_sym_634 k (aux_sym_425 ζ i a)

variable {D w w' δ a ζ}

theorem aux_eq_zero_lem_934 (b : Fin 4 → F) (i : Fin 4) : aux_sym_68 D b i i = 0 := by simp [aux_sym_68]

theorem aux_mem_lem_1717 (i j : Fin 4) : aux_sym_68 D a i j ∈ aux_sym_1281 D δ a ζ := by
  simp only [aux_sym_1281, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_finRange,
    List.mem_ofFn, true_and]
  exact Or.inl (Or.inr ⟨i, j, rfl⟩)

theorem aux_mem_lem_1017 (j : Fin 4) : a j ∈ aux_sym_1281 D δ a ζ := by
  simp only [aux_sym_1281, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_finRange,
    List.mem_ofFn, true_and]
  exact Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))

theorem aux_mem_lem_2161 : (2 : F) ∈ aux_sym_1281 D δ a ζ := by
  simp [aux_sym_1281]

theorem list_mem_lem_13 {b : Fin 4 → F} (hb : AuxNs2654 a ζ b) : ∀ x ∈
    ([aux_sym_246 b, aux_sym_2142 D δ b, aux_decl_519 D δ b, auxDef_6083 D δ b, auxDef_6083 D δ ![b 0, b 2, b 1, b 3]] ++
      List.ofFn (aux_sym_3 D δ b)), x ∈ aux_sym_1281 D δ a ζ := by
  obtain ⟨k, i, rfl⟩ := hb
  intro x hx
  unfold aux_sym_1281
  exact List.mem_append.2 (Or.inr (List.mem_flatMap.2 ⟨i, List.mem_finRange _,
    List.mem_flatMap.2 ⟨k, List.mem_finRange _, hx⟩⟩))

theorem aux_lem_22072 {N : ℕ} (hN : 1 ≤ N) : aux_sym_96 D w w' δ a ζ N fun _ => 0 :=
  ⟨aux_sym_68 D a 0 0, of_list_lem_4 hN (mem_of_list_lem_41 (aux_mem_lem_1717 0 0)), by simp [aux_eq_zero_lem_934],
    by simp [aux_eq_zero_lem_934]⟩

theorem aux_lem_21447 (N : ℕ) : aux_sym_96 D w w' δ a ζ N fun _ => 1 :=
  ⟨1, mem_of_list_lem_63 N, by simp, by simp⟩

theorem aux_lem_21971 {N M : ℕ} {f : Valuation F Γ → Γ} (hf : aux_sym_96 D w w' δ a ζ N f) (h : N ≤ M) :
    aux_sym_96 D w w' δ a ζ M f :=
  let ⟨g, hg, h1, h2⟩ := hf; ⟨g, of_list_lem_4 h hg, h1, h2⟩

theorem aux_lem_14460 {x : F} (hx : x ∈ aux_sym_1281 D δ a ζ) : aux_sym_96 D w w' δ a ζ 1 fun v => v x :=
  ⟨x, mem_of_list_lem_41 hx, rfl, rfl⟩

theorem aux_lem_18978 {N M : ℕ} {f h : Valuation F Γ → Γ} (hf : aux_sym_96 D w w' δ a ζ N f)
    (hh : aux_sym_96 D w w' δ a ζ M h) (hN : 1 ≤ N) : aux_sym_96 D w w' δ a ζ (N + M) fun v => f v * h v := by
  obtain ⟨g, hg, e1, e2⟩ := hf
  obtain ⟨g', hg', h_step_44587, h_step_21217⟩ := hh
  by_cases h0 : g * g' = 0
  · obtain ⟨z, hz, aux_sym_7014, aux_sym_619⟩ := aux_lem_22072 (D := D) (w := w) (w' := w') (δ := δ) (a := a) (ζ := ζ)
      (N := N + M) (by omega)
    refine ⟨z, hz, ?_, ?_⟩
    · show f w * h w = w z
      rw [e1, h_step_44587, ← Valuation.map_mul, h0, Valuation.map_zero]; exact aux_sym_7014
    · show f w' * h w' = w' z
      rw [e2, h_step_21217, ← Valuation.map_mul, h0, Valuation.map_zero]; exact aux_sym_619
  · exact ⟨g * g', mem_of_list_lem_9 hg hg' h0, by simp only [e1, h_step_44587, Valuation.map_mul],
      by simp only [e2, h_step_21217, Valuation.map_mul]⟩

theorem aux_lem_8840 {N : ℕ} {f : Valuation F Γ → Γ} (hf : aux_sym_96 D w w' δ a ζ N f) :
    aux_sym_96 D w w' δ a ζ N fun v => (f v)⁻¹ := by
  obtain ⟨g, hg, e1, e2⟩ := hf
  exact ⟨g⁻¹, mem_of_list_lem_39 hg, by simp only [e1, map_inv₀], by simp only [e2, map_inv₀]⟩

theorem of_valuation_lem_24 {N M : ℕ} {f h : Valuation F Γ → Γ} (hf : aux_sym_96 D w w' δ a ζ N f)
    (hh : aux_sym_96 D w w' δ a ζ M h) (hN : 1 ≤ N) : aux_sym_96 D w w' δ a ζ (N + M) fun v => f v / h v := by
  simpa only [div_eq_mul_inv] using aux_lem_18978 hf (aux_lem_8840 hh) hN

theorem aux_lem_8620 {N : ℕ} {f : Valuation F Γ → Γ} (hf : aux_sym_96 D w w' δ a ζ N f) (hN : 1 ≤ N)
    (k : ℕ) : aux_sym_96 D w w' δ a ζ (N * (k + 1)) fun v => f v ^ (k + 1) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    have h := aux_lem_18978 ih hf (le_trans hN (Nat.le_mul_of_pos_right _ (Nat.succ_pos k)))
    have e : N * (k + 1 + 1) = N * (k + 1) + N := by ring
    rw [e]
    simpa only [pow_succ] using h

theorem of_valuation_lem_40 {N M : ℕ} {f h : Valuation F Γ → Γ} (c : Valuation F Γ → Prop)
    [∀ v, Decidable (c v)] (hc : c w ↔ c w') (hf : aux_sym_96 D w w' δ a ζ N f)
    (hh : aux_sym_96 D w w' δ a ζ M h) : aux_sym_96 D w w' δ a ζ (max N M) fun v => if c v then f v else h v := by
  by_cases h1 : c w
  · obtain ⟨g, hg, e1, e2⟩ := hf
    exact ⟨g, of_list_lem_4 (le_max_left _ _) hg, by simp only [if_pos h1, e1],
      by simp only [if_pos (hc.1 h1), e2]⟩
  · obtain ⟨g, hg, e1, e2⟩ := hh
    exact ⟨g, of_list_lem_4 (le_max_right _ _) hg, by simp only [if_neg h1, e1],
      by simp only [if_neg (fun h2 => h1 (hc.2 h2)), e2]⟩

section Zeta

theorem eq_of_valuation_lem_444 (hζ : ζ ^ 8 = -1) (v : Valuation F Γ) : v ζ = 1 := by
  have h : v ζ ^ 8 = 1 := by rw [← Valuation.map_pow, hζ, Valuation.map_neg, Valuation.map_one]
  exact (pow_eq_one_iff_of_nonneg zero_le' (by norm_num)).1 h

theorem aux_eq_zero_lem_243 [CharZero F] (hζ : ζ ^ 8 = -1) : D ζ = 0 := by
  have h := congrArg D hζ
  rw [Derivation.leibniz_pow, map_neg, Derivation.map_one_eq_zero, neg_zero] at h
  have hz : ζ ≠ 0 := by
    rintro rfl
    norm_num at hζ
  simpa [smul_eq_mul, nsmul_eq_mul, hz] using h

def aux_sym_8905 : Fin 4 → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]]

theorem aux_eq_lem_14126 (k j : Fin 4) (x : Fin 4 → F) : aux_sym_634 k x j = x (aux_sym_8905 k j) := by
  fin_cases k <;> fin_cases j <;> rfl

theorem aux_eq_lem_7482 (k k' j : Fin 4) : aux_sym_8905 k' (aux_sym_8905 k j) = aux_sym_8905 (aux_sym_8905 k' k) j := by
  revert k k' j; decide

def sf : Fin 3 → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![0, 2, 1, 3], ![0, 3, 2, 1]]

theorem aux_sym_1432 (i : Fin 3) (j : Fin 4) :
    ∃ c : F, (c = 1 ∨ c = ζ) ∧ aux_sym_425 ζ i a j = c * a (sf i j) := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact ⟨1, Or.inl rfl, (one_mul _).symm⟩
    | exact ⟨ζ, Or.inr rfl, rfl⟩

theorem eq_of_valuation_lem_43 [CharZero F] (hζ : ζ ^ 8 = -1) {c1 c2 : F} (h1 : c1 = 1 ∨ c1 = ζ)
    (h2 : c2 = 1 ∨ c2 = ζ) (x y : F) (v : Valuation F Γ) :
    v (c1 * x * D (c2 * y) - c2 * y * D (c1 * x)) = v (x * D y - y * D x) := by
  have hc : ∀ c : F, (c = 1 ∨ c = ζ) → D c = 0 ∧ v c = 1 := by
    rintro c (rfl | rfl)
    · exact ⟨Derivation.map_one_eq_zero D, Valuation.map_one v⟩
    · exact ⟨aux_eq_zero_lem_243 hζ, eq_of_valuation_lem_444 hζ v⟩
  obtain ⟨d1, v1⟩ := hc c1 h1
  obtain ⟨d2, v2⟩ := hc c2 h2
  have e : c1 * x * D (c2 * y) - c2 * y * D (c1 * x) = c1 * c2 * (x * D y - y * D x) := by
    simp only [Derivation.leibniz, d1, d2, smul_eq_mul, mul_zero, add_zero, smul_zero]
    ring
  rw [e, Valuation.map_mul, Valuation.map_mul, v1, v2, one_mul, one_mul]

theorem aux_lem_2585 {b : Fin 4 → F} (hb : AuxNs2654 a ζ b) (k : Fin 4) : AuxNs2654 a ζ (aux_sym_634 k b) := by
  obtain ⟨k', i, rfl⟩ := hb
  exact ⟨aux_sym_8905 k' k, i, funext fun j => by simp only [aux_eq_lem_14126, aux_eq_lem_7482]⟩

theorem aux_lem_18255 : AuxNs2654 a ζ a := ⟨0, 0, rfl⟩

theorem aux_lem_21889 (q : Fin 3 × Bool) : AuxNs2654 a ζ (aux_sym_78 a ζ q) := by
  obtain ⟨i, s⟩ := q
  cases s
  · exact ⟨0, i, rfl⟩
  · exact ⟨2, i, rfl⟩

theorem valuation_eq_lem_2 (hζ : ζ ^ 8 = -1) {b : Fin 4 → F} (hb : AuxNs2654 a ζ b) (j : Fin 4) :
    ∃ j', ∀ v : Valuation F Γ, v (b j) = v (a j') := by
  obtain ⟨k, i, rfl⟩ := hb
  obtain ⟨c, hc, e⟩ := aux_sym_1432 (a := a) (ζ := ζ) i (aux_sym_8905 k j)
  refine ⟨sf i (aux_sym_8905 k j), fun v => ?_⟩
  rw [aux_eq_lem_14126, e, Valuation.map_mul]
  rcases hc with rfl | rfl
  · rw [Valuation.map_one, one_mul]
  · rw [eq_of_valuation_lem_444 hζ v, one_mul]

theorem valuation_eq_lem_3 [CharZero F] (hζ : ζ ^ 8 = -1) {b : Fin 4 → F} (hb : AuxNs2654 a ζ b) (i j : Fin 4) :
    ∃ i' j', ∀ v : Valuation F Γ, v (aux_sym_68 D b i j) = v (aux_sym_68 D a i' j') := by
  obtain ⟨k, l, rfl⟩ := hb
  obtain ⟨c1, hc1, e1⟩ := aux_sym_1432 (a := a) (ζ := ζ) l (aux_sym_8905 k i)
  obtain ⟨c2, aux_sym_514, e2⟩ := aux_sym_1432 (a := a) (ζ := ζ) l (aux_sym_8905 k j)
  refine ⟨sf l (aux_sym_8905 k i), sf l (aux_sym_8905 k j), fun v => ?_⟩
  simp only [aux_sym_68, aux_eq_lem_14126, e1, e2]
  exact eq_of_valuation_lem_43 hζ hc1 aux_sym_514 _ _ v

end Zeta

section aux_sym_5586
variable (H : ∀ g ∈ aux_sym_10853 D δ a ζ, (w g ≤ 1 ↔ w' g ≤ 1))
include H

theorem aux_sym_158 {N M : ℕ} {f h : Valuation F Γ → Γ} (hf : aux_sym_96 D w w' δ a ζ N f)
    (hh : aux_sym_96 D w w' δ a ζ M h) (hNM : N + M ≤ 200) : f w ≤ h w ↔ f w' ≤ h w' := by
  obtain ⟨g, hg, e1, e2⟩ := hf
  obtain ⟨g', hg', h_step_44587, h_step_21217⟩ := hh
  rw [e1, e2, h_step_44587, h_step_21217]
  by_cases h0 : g = 0
  · simp [h0]
  have hn : ∀ v : Valuation F Γ, ¬ v g ≤ 0 := fun v aux_sym_6589 =>
    h0 ((Valuation.zero_iff v).1 (le_antisymm aux_sym_6589 zero_le'))
  by_cases h_step_51736 : g' = 0
  · simp only [h_step_51736, Valuation.map_zero]
    exact iff_of_false (hn w) (hn w')
  have hm : g * g'⁻¹ ∈ auxDef_1897 200 (aux_sym_1281 D δ a ζ) :=
    of_list_lem_4 hNM (mem_of_list_lem_9 hg (mem_of_list_lem_39 hg') (mul_ne_zero h0 (inv_ne_zero h_step_51736)))
  have := H _ hm
  have p1 : 0 < w g' := (Valuation.pos_iff w).2 h_step_51736
  have p2 : 0 < w' g' := (Valuation.pos_iff w').2 h_step_51736
  simp only [Valuation.map_mul, map_inv₀, ← div_eq_mul_inv, Valuation.map_div, div_le_one₀ p1,
    div_le_one₀ p2]
    at this
  exact this

theorem iff_of_valuation_lem_17 {N M : ℕ} {f h : Valuation F Γ → Γ} (hf : aux_sym_96 D w w' δ a ζ N f)
    (hh : aux_sym_96 D w w' δ a ζ M h) (hNM : N + M ≤ 200) : f w < h w ↔ f w' < h w' := by
  rw [← not_le, ← not_le, aux_sym_158 H hh hf (by omega)]

theorem iff_of_valuation_lem_6 {N M : ℕ} {f h : Valuation F Γ → Γ} (hf : aux_sym_96 D w w' δ a ζ N f)
    (hh : aux_sym_96 D w w' δ a ζ M h) (hNM : N + M ≤ 200) : f w = h w ↔ f w' = h w' := by
  rw [le_antisymm_iff, le_antisymm_iff, aux_sym_158 H hf hh hNM, aux_sym_158 H hh hf (by omega)]

theorem aux_lem_25014 {N M : ℕ} {f h : Valuation F Γ → Γ} (hf : aux_sym_96 D w w' δ a ζ N f)
    (hh : aux_sym_96 D w w' δ a ζ M h) (hNM : N + M ≤ 200) :
    aux_sym_96 D w w' δ a ζ (max N M) fun v => max (f v) (h v) := by
  have hc := aux_sym_158 H hf hh hNM
  by_cases h1 : f w ≤ h w
  · obtain ⟨g, hg, e1, e2⟩ := hh
    refine ⟨g, of_list_lem_4 (le_max_right _ _) hg, ?_, ?_⟩
    · show max (f w) (h w) = w g
      rw [max_eq_right h1, e1]
    · show max (f w') (h w') = w' g
      rw [max_eq_right (hc.1 h1), e2]
  · have h2 : ¬ f w' ≤ h w' := fun h2 => h1 (hc.2 h2)
    obtain ⟨g, hg, e1, e2⟩ := hf
    refine ⟨g, of_list_lem_4 (le_max_left _ _) hg, ?_, ?_⟩
    · show max (f w) (h w) = w g
      rw [max_eq_left (not_le.1 h1).le, e1]
    · show max (f w') (h w') = w' g
      rw [max_eq_left (not_le.1 h2).le, e2]

theorem aux_lem_32451 {N M : ℕ} {f h : Valuation F Γ → Γ} (hf : aux_sym_96 D w w' δ a ζ N f)
    (hh : aux_sym_96 D w w' δ a ζ M h) (hNM : N + M ≤ 200) :
    aux_sym_96 D w w' δ a ζ (max N M) fun v => min (f v) (h v) := by
  have hc := aux_sym_158 H hf hh hNM
  by_cases h1 : f w ≤ h w
  · obtain ⟨g, hg, e1, e2⟩ := hf
    refine ⟨g, of_list_lem_4 (le_max_left _ _) hg, ?_, ?_⟩
    · show min (f w) (h w) = w g
      rw [min_eq_left h1, e1]
    · show min (f w') (h w') = w' g
      rw [min_eq_left (hc.1 h1), e2]
  · have h2 : ¬ f w' ≤ h w' := fun h2 => h1 (hc.2 h2)
    obtain ⟨g, hg, e1, e2⟩ := hh
    refine ⟨g, of_list_lem_4 (le_max_right _ _) hg, ?_, ?_⟩
    · show min (f w) (h w) = w g
      rw [min_eq_right (not_le.1 h1).le, e1]
    · show min (f w') (h w') = w' g
      rw [min_eq_right (not_le.1 h2).le, e2]

theorem finset_of_valuation_lem {ι : Type} [Fintype ι] [Nonempty ι] {N : ℕ} (f : ι → Valuation F Γ → Γ)
    (hf : ∀ i, aux_sym_96 D w w' δ a ζ N (f i)) (hN : N + N ≤ 200) :
    aux_sym_96 D w w' δ a ζ N fun v => Finset.univ.sup fun i => f i v := by
  obtain ⟨i0, -, aux_sym_8999⟩ := Finset.exists_max_image Finset.univ (fun i => f i w)
    Finset.univ_nonempty
  have h_step_3861 : ∀ i, f i w' ≤ f i0 w' := fun i =>
    (aux_sym_158 H (hf i) (hf i0) hN).1 (aux_sym_8999 i (Finset.mem_univ _))
  obtain ⟨g, hg, e1, e2⟩ := hf i0
  refine ⟨g, hg, ?_, ?_⟩
  · show (Finset.univ.sup fun i => f i w) = w g
    rw [← e1]
    exact le_antisymm (Finset.sup_le fun i _ => aux_sym_8999 i (Finset.mem_univ _))
      (Finset.le_sup (f := fun i => f i w) (Finset.mem_univ i0))
  · show (Finset.univ.sup fun i => f i w') = w' g
    rw [← e2]
    exact le_antisymm (Finset.sup_le fun i _ => h_step_3861 i)
      (Finset.le_sup (f := fun i => f i w') (Finset.mem_univ i0))

end aux_sym_5586

section AuxStruct121
variable [CharZero F] (H : ∀ g ∈ aux_sym_10853 D δ a ζ, (w g ≤ 1 ↔ w' g ≤ 1)) (hζ : ζ ^ 8 = -1)

theorem aux_lem_20447 : aux_sym_96 D w w' δ a ζ 1 fun v => v 2 := aux_lem_14460 aux_mem_lem_2161

theorem aux_lem_5354 : aux_sym_96 D w w' δ a ζ 2 fun v => v 4 := by
  obtain ⟨g, hg, e1, e2⟩ := aux_lem_8620 (aux_lem_20447 (D := D) (w := w) (w' := w') (δ := δ) (a := a)
    (ζ := ζ)) le_rfl 1
  have e : ∀ v : Valuation F Γ, v 4 = v 2 ^ 2 := fun v => by
    rw [← Valuation.map_pow]; norm_num
  exact ⟨g, hg, by show w 4 = w g; rw [e]; exact e1, by show w' 4 = w' g; rw [e]; exact e2⟩

variable {b : Fin 4 → F} (hb : AuxNs2654 a ζ b)
include H hζ hb

theorem aux_lem_12900 (j : Fin 4) : aux_sym_96 D w w' δ a ζ 1 fun v => v (b j) := by
  obtain ⟨j', hj⟩ := valuation_eq_lem_2 hζ hb j
  exact ⟨a j', mem_of_list_lem_41 (aux_mem_lem_1017 j'), hj w, hj w'⟩

theorem aux_lem_27513 (i j : Fin 4) : aux_sym_96 D w w' δ a ζ 1 fun v => v (aux_sym_68 D b i j) := by
  obtain ⟨i', j', hj⟩ := valuation_eq_lem_3 (D := D) hζ hb i j
  exact ⟨aux_sym_68 D a i' j', mem_of_list_lem_41 (aux_mem_lem_1717 i' j'), hj w, hj w'⟩

theorem aux_lem_5102 : aux_sym_96 D w w' δ a ζ 1 fun v => aux_sym_4 v b :=
  finset_of_valuation_lem H (fun i v => v (b i)) (fun i => aux_lem_12900 H hζ hb i) (by norm_num)

theorem aux_lem_17202 : aux_sym_96 D w w' δ a ζ 2 fun v => aux_sym v b :=
  aux_lem_21971 (of_valuation_lem_24 (aux_lem_25014 H (aux_lem_12900 H hζ hb 0) (aux_lem_12900 H hζ hb 1) (by norm_num))
    (aux_lem_5102 H hζ hb) (by norm_num)) (by norm_num)

theorem aux_lem_17058 : aux_sym_96 D w w' δ a ζ 9 fun v => aux_sym_5 v b :=
  aux_lem_21971 (of_valuation_lem_24 (aux_lem_14460 (list_mem_lem_13 hb _ (by simp)))
    (aux_lem_8620 (aux_lem_5102 H hζ hb) le_rfl 7) le_rfl) (by norm_num)

theorem aux_lem_14114 : aux_sym_96 D w w' δ a ζ 3 fun v => aux_sym_2030 D v b :=
  aux_lem_21971 (of_valuation_lem_24 (aux_lem_27513 H hζ hb 0 1) (aux_lem_8620 (aux_lem_5102 H hζ hb) le_rfl 1) le_rfl)
    (by norm_num)

theorem aux_lem_3730 (k : Fin 4) : aux_sym_96 D w w' δ a ζ 4 fun v => aux_sym_6281 D v δ b k :=
  aux_lem_21971 (of_valuation_lem_24 (aux_lem_14460 (list_mem_lem_13 hb _
    (List.mem_append.2 (Or.inr ((List.mem_ofFn' _ _).2 ⟨k, rfl⟩)))))
    (aux_lem_8620 (aux_lem_5102 H hζ hb) le_rfl 2) le_rfl) (by norm_num)

theorem aux_lem_29517 : aux_sym_96 D w w' δ a ζ 4 fun v => aux_sym_9735 D v δ b :=
  finset_of_valuation_lem H (fun k v => aux_sym_6281 D v δ b k) (fun k => aux_lem_3730 H hζ hb k) (by norm_num)

theorem aux_lem_28242 : aux_sym_96 D w w' δ a ζ 3 fun v => aux_sym_2 D v b :=
  aux_lem_21971 (of_valuation_lem_24 (finset_of_valuation_lem H (fun (q : Fin 4 × Fin 4) v => v (aux_sym_68 D b q.1 q.2))
    (fun (q : Fin 4 × Fin 4) => aux_lem_27513 H hζ hb q.1 q.2) (by norm_num))
    (aux_lem_8620 (aux_lem_5102 H hζ hb) le_rfl 1) le_rfl) (by norm_num)

theorem aux_lem_27083 : aux_sym_96 D w w' δ a ζ 3 fun v => aux_sym_6 D v b :=
  aux_lem_21971 (of_valuation_lem_24 (aux_lem_25014 H (aux_lem_27513 H hζ hb 0 1) (aux_lem_27513 H hζ hb 2 3) (by norm_num))
    (aux_lem_8620 (aux_lem_5102 H hζ hb) le_rfl 1) (by norm_num)) (by norm_num)

theorem aux_lem_14869 : aux_sym_96 D w w' δ a ζ 2 fun v => aux_sym_43 v b :=
  aux_lem_21971 (of_valuation_lem_24 (aux_lem_32451 H
    (aux_lem_25014 H (aux_lem_12900 H hζ hb 0) (aux_lem_12900 H hζ hb 1) (by norm_num))
    (aux_lem_25014 H (aux_lem_12900 H hζ hb 2) (aux_lem_12900 H hζ hb 3) (by norm_num)) (by norm_num))
    (aux_lem_5102 H hζ hb) (by norm_num)) (by norm_num)

theorem aux_lem_32625 : aux_sym_96 D w w' δ a ζ 56 fun v => aux_sym_7 D v b :=
  aux_lem_21971 (of_valuation_lem_24
    (aux_lem_18978 (aux_lem_8620 (aux_lem_28242 H hζ hb) (by norm_num) 3) (aux_lem_8620 (aux_lem_17058 H hζ hb) (by norm_num) 1)
      (by norm_num))
    (aux_lem_18978 (aux_lem_8620 (aux_lem_17202 H hζ hb) (by norm_num) 3)
      (aux_lem_25014 H (aux_lem_17058 H hζ hb) (aux_lem_18978 aux_lem_5354 (aux_lem_8620 (aux_lem_17202 H hζ hb) (by norm_num) 7)
        (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num)

theorem aux_lem_22761 : aux_sym_96 D w w' δ a ζ 56 fun v => aux_sym_2658 D v δ b :=
  aux_lem_21971 (aux_lem_25014 H
    (aux_lem_25014 H (aux_lem_8620 (aux_lem_18978 (aux_lem_27083 H hζ hb) (aux_lem_28242 H hζ hb) (by norm_num)) (by norm_num) 1)
      (aux_lem_32625 H hζ hb) (by norm_num))
    (of_valuation_lem_40 (fun v => aux_sym_5 v b < aux_sym v b ^ 8)
      (iff_of_valuation_lem_17 H (aux_lem_17058 H hζ hb) (aux_lem_8620 (aux_lem_17202 H hζ hb) (by norm_num) 7) (by norm_num))
      (aux_lem_8620 (aux_lem_14460 (list_mem_lem_13 hb _ (by simp))) le_rfl 1) (aux_lem_22072 le_rfl))
    (by norm_num)) (by norm_num)

theorem aux_lem_20463 : aux_sym_96 D w w' δ a ζ 2 fun v => aux_sym_8363 D v δ b :=
  aux_lem_21971 (aux_lem_18978 (aux_lem_5102 H hζ hb)
    (of_valuation_lem_40 (fun v => v (b 0) = aux_sym_4 v b)
      (iff_of_valuation_lem_6 H (aux_lem_12900 H hζ hb 0) (aux_lem_5102 H hζ hb) (by norm_num))
      (aux_lem_14460 (list_mem_lem_13 hb _ (by simp)))
      (of_valuation_lem_40 (fun v => v (b 2) = aux_sym_4 v b)
        (iff_of_valuation_lem_6 H (aux_lem_12900 H hζ hb 2) (aux_lem_5102 H hζ hb) (by norm_num))
        (aux_lem_14460 (list_mem_lem_13 hb _ (by simp))) (aux_lem_14460 (list_mem_lem_13 hb _ (by simp)))))
    le_rfl) (by norm_num)

theorem aux_lem_24959 : aux_sym_96 D w w' δ a ζ 2 fun v => finsetDef_69 D v δ b :=
  finset_of_valuation_lem H (fun k v => aux_sym_8363 D v δ (aux_sym_634 k b)) (fun k => aux_lem_20463 H hζ (aux_lem_2585 hb k))
    (by norm_num)

theorem aux_lem_30197 : aux_sym_96 D w w' δ a ζ 6 fun v => auxDef_5415 D v δ b :=
  aux_lem_21971 (of_valuation_lem_40 (fun v => aux_sym_2658 D v δ b ≤ (v 2 * (aux_sym v b * aux_sym_2 D v b) ^ 2) ^ 2)
    (aux_sym_158 H (aux_lem_22761 H hζ hb) (aux_lem_8620 (aux_lem_18978 aux_lem_20447 (aux_lem_8620 (aux_lem_18978 (aux_lem_17202 H hζ hb)
      (aux_lem_28242 H hζ hb) (by norm_num)) (by norm_num) 1) le_rfl) (by norm_num) 1) (by norm_num))
    (aux_lem_18978 (aux_lem_27083 H hζ hb) (aux_lem_28242 H hζ hb) (by norm_num)) (aux_lem_24959 H hζ hb)) (by norm_num)

theorem aux_iff_lem_829 : aux_sym_644 D w δ b ↔ aux_sym_644 D w' δ b := by
  have e1 := iff_of_valuation_lem_17 H (aux_lem_17202 H hζ hb) (aux_lem_21447 1) (by norm_num)
  have hac : AuxNs2654 a ζ (aux_sym_648 b) := aux_lem_2585 hb 2
  unfold aux_sym_644
  by_cases h : aux_sym w b < 1
  · have h' : aux_sym w' b < 1 := e1.1 h
    rw [if_pos h, if_pos h']
    exact and_congr
      (iff_of_valuation_lem_17 H (aux_lem_14114 H hζ hb) (aux_lem_18978 (aux_lem_17202 H hζ hb) (aux_lem_28242 H hζ hb) (by norm_num))
        (by norm_num))
      (iff_of_valuation_lem_17 H (aux_lem_3730 H hζ hb 2) (aux_lem_18978 (aux_lem_17202 H hζ hb) (aux_lem_28242 H hζ hb) (by norm_num))
        (by norm_num))
  · have h' : ¬ aux_sym w' b < 1 := fun h' => h (e1.2 h')
    rw [if_neg h, if_neg h']
    exact and_congr (iff_of_valuation_lem_6 H (aux_lem_17202 H hζ hac) (aux_lem_21447 1) (by norm_num))
      (and_congr (iff_of_valuation_lem_17 H (aux_lem_17058 H hζ hb) (aux_lem_21447 1) (by norm_num))
        (and_congr (iff_of_valuation_lem_17 H (aux_lem_27083 H hζ hb) (aux_lem_28242 H hζ hb) (by norm_num))
          (iff_of_valuation_lem_17 H (aux_lem_29517 H hζ hb) (aux_lem_28242 H hζ hb) (by norm_num))))

theorem aux_iff_lem_1611 : aux_sym_7087 w b ↔ aux_sym_7087 w' b :=
  iff_of_valuation_lem_17 H (aux_lem_17058 H hζ hb) (aux_lem_18978 aux_lem_5354 (aux_lem_8620 (aux_lem_14869 H hζ hb) (by norm_num) 7)
    (by norm_num)) (by norm_num)

end AuxStruct121

end Rep

end AuxNs6071

open AuxNs6071

theorem AuxNs6071 : auxDef_2509 := by
  intro K F _ _ _ _ D w w' δ a ζ hζ _ H
  have hch : ∀ q, AuxNs2654 a ζ (aux_sym_78 a ζ q) := aux_lem_21889
  have hR : ∀ q, aux_sym_644 D w δ (aux_sym_78 a ζ q) ↔ aux_sym_644 D w' δ (aux_sym_78 a ζ q) := fun q => aux_iff_lem_829 H hζ (hch q)
  have hE : ∀ q, aux_sym w (aux_sym_78 a ζ q) < 1 ↔ aux_sym w' (aux_sym_78 a ζ q) < 1 := fun q =>
    iff_of_valuation_lem_17 H (aux_lem_17202 H hζ (hch q)) (aux_lem_21447 1) (by norm_num)
  have hxi : aux_sym_96 D w w' δ a ζ 200 fun v => aux_sym_5675 D v δ a ζ := by
    by_cases h1 : ∃ q, aux_sym_644 D w δ (aux_sym_78 a ζ q)
    · have h_step_48525 : ∃ q, aux_sym_644 D w' δ (aux_sym_78 a ζ q) := let ⟨q, hq⟩ := h1; ⟨q, (hR q).1 hq⟩
      have hc : h1.choose = h_step_48525.choose := aux_eq_lem_11907 hR h1 h_step_48525
      obtain ⟨g, hg, e1, e2⟩ := aux_lem_22761 H hζ (hch h1.choose)
      refine ⟨g, of_list_lem_4 (by norm_num) hg, ?_, ?_⟩
      · show aux_sym_5675 D w δ a ζ = w g
        rw [aux_sym_5675, dif_pos h1]; exact e1
      · show aux_sym_5675 D w' δ a ζ = w' g
        rw [aux_sym_5675, dif_pos h_step_48525, ← hc]; exact e2
    · have h_step_48525 : ¬ ∃ q, aux_sym_644 D w' δ (aux_sym_78 a ζ q) := fun ⟨q, hq⟩ => h1 ⟨q, (hR q).2 hq⟩
      by_cases h2 : ∃ q, aux_sym w (aux_sym_78 a ζ q) < 1
      · have h2' : ∃ q, aux_sym w' (aux_sym_78 a ζ q) < 1 := let ⟨q, hq⟩ := h2; ⟨q, (hE q).1 hq⟩
        have hc : h2.choose = h2'.choose := aux_eq_lem_11907 hE h2 h2'
        obtain ⟨g, hg, e1, e2⟩ := aux_lem_8620 (aux_lem_25014 H
          (aux_lem_18978 (aux_lem_14114 H hζ (hch h2.choose)) (aux_lem_28242 H hζ aux_lem_18255) (by norm_num))
          (aux_lem_8620 (aux_lem_3730 H hζ (hch h2.choose) 2) (by norm_num) 1) (by norm_num))
          (by norm_num) 1
        refine ⟨g, of_list_lem_4 (by norm_num) hg, ?_, ?_⟩
        · show aux_sym_5675 D w δ a ζ = w g
          rw [aux_sym_5675, dif_neg h1, dif_pos h2]; exact e1
        · show aux_sym_5675 D w' δ a ζ = w' g
          rw [aux_sym_5675, dif_neg h_step_48525, dif_pos h2', ← hc]; exact e2
      · have h2' : ¬ ∃ q, aux_sym w' (aux_sym_78 a ζ q) < 1 := fun ⟨q, hq⟩ => h2 ⟨q, (hE q).2 hq⟩
        obtain ⟨g, hg, e1, e2⟩ := aux_lem_8620 (aux_lem_25014 H (aux_lem_28242 H hζ aux_lem_18255)
          (aux_lem_29517 H hζ aux_lem_18255) (by norm_num)) (by norm_num) 3
        refine ⟨g, of_list_lem_4 (by norm_num) hg, ?_, ?_⟩
        · show aux_sym_5675 D w δ a ζ = w g
          rw [aux_sym_5675, dif_neg h1, dif_neg h2]; exact e1
        · show aux_sym_5675 D w' δ a ζ = w' g
          rw [aux_sym_5675, dif_neg h_step_48525, dif_neg h2']; exact e2
  have aux_sym_9403 : aux_sym_96 D w w' δ a ζ 200 fun v => aux_sym_261 D v δ a ζ := by
    by_cases h1 : ∃ q, aux_sym_644 D w δ (aux_sym_78 a ζ q)
    · have h_step_48525 : ∃ q, aux_sym_644 D w' δ (aux_sym_78 a ζ q) := let ⟨q, hq⟩ := h1; ⟨q, (hR q).1 hq⟩
      have hc : h1.choose = h_step_48525.choose := aux_eq_lem_11907 hR h1 h_step_48525
      obtain ⟨g, hg, e1, e2⟩ := aux_lem_30197 H hζ (hch h1.choose)
      refine ⟨g, of_list_lem_4 (by norm_num) hg, ?_, ?_⟩
      · show aux_sym_261 D w δ a ζ = w g
        rw [aux_sym_261, dif_pos h1]; exact e1
      · show aux_sym_261 D w' δ a ζ = w' g
        rw [aux_sym_261, dif_pos h_step_48525, ← hc]; exact e2
    · have h_step_48525 : ¬ ∃ q, aux_sym_644 D w' δ (aux_sym_78 a ζ q) := fun ⟨q, hq⟩ => h1 ⟨q, (hR q).2 hq⟩
      by_cases h2 : ∃ q, aux_sym w (aux_sym_78 a ζ q) < 1
      · have h2' : ∃ q, aux_sym w' (aux_sym_78 a ζ q) < 1 := let ⟨q, hq⟩ := h2; ⟨q, (hE q).1 hq⟩
        have hc : h2.choose = h2'.choose := aux_eq_lem_11907 hE h2 h2'
        obtain ⟨g, hg, e1, e2⟩ := aux_lem_24959 H hζ (hch h2.choose)
        refine ⟨g, of_list_lem_4 (by norm_num) hg, ?_, ?_⟩
        · show aux_sym_261 D w δ a ζ = w g
          rw [aux_sym_261, dif_neg h1, dif_pos h2]; exact e1
        · show aux_sym_261 D w' δ a ζ = w' g
          rw [aux_sym_261, dif_neg h_step_48525, dif_pos h2', ← hc]; exact e2
      · have h2' : ¬ ∃ q, aux_sym w' (aux_sym_78 a ζ q) < 1 := fun ⟨q, hq⟩ => h2 ⟨q, (hE q).2 hq⟩
        obtain ⟨g, hg, e1, e2⟩ := aux_lem_24959 H hζ aux_lem_18255
        refine ⟨g, of_list_lem_4 (by norm_num) hg, ?_, ?_⟩
        · show aux_sym_261 D w δ a ζ = w g
          rw [aux_sym_261, dif_neg h1, dif_neg h2]; exact e1
        · show aux_sym_261 D w' δ a ζ = w' g
          rw [aux_sym_261, dif_neg h_step_48525, dif_neg h2']; exact e2
  have hep : aux_sym_96 D w w' δ a ζ 200 fun v => aux_sym_2 D v a := aux_lem_21971 (aux_lem_28242 H hζ aux_lem_18255) (by norm_num)
  refine ⟨?_, fun q => ⟨hR q, aux_iff_lem_1611 H hζ (hch q), ?_⟩⟩
  · intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl
    exacts [hxi, aux_sym_9403, hep]
  · intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl | rfl
    exacts [aux_lem_21971 (aux_lem_17202 H hζ (hch q)) (by norm_num),
      aux_lem_21971 (aux_lem_14869 H hζ (hch q)) (by norm_num),
      aux_lem_21971 (aux_lem_27083 H hζ (hch q)) (by norm_num), aux_lem_21971 (aux_lem_17058 H hζ (hch q)) (by norm_num)]

end aux_sym_5167.aux_sym_4461
