import Proofs.IntermediateField.IntermediateFieldValuationDerivation67

noncomputable section

namespace aux_sym_5167.aux_sym_4461

open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 IntermediateField

namespace AuxNs5069

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem aux_sym_896 (w : Valuation F Γ) (b : Fin 4 → F) (i : Fin 4) : w (b i) ≤ aux_sym_4 w b :=
  Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)

theorem of_valuation_lem_9 (w : Valuation F Γ) (b : Fin 4 → F) :
    aux_sym_4 w b = max (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp
  · simp only [max_le_iff]
    exact ⟨⟨aux_sym_896 w b 0, aux_sym_896 w b 1⟩, aux_sym_896 w b 2, aux_sym_896 w b 3⟩

theorem lt_of_valuation_lem_125 (w : Valuation F Γ) (b : Fin 4 → F) (h : ∀ i, b i ≠ 0) : 0 < aux_sym_4 w b :=
  lt_of_lt_of_le ((Valuation.pos_iff w).2 (h 0)) (aux_sym_896 w b 0)

theorem aux_lem_29753 (w : Valuation F Γ) {x y : F} {N : Γ} (hm : max (w x) (w y) = N)
    (hs : w (x ^ 8 - y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  have hx : w x ≤ N := hm ▸ le_max_left _ _
  have hy : w y ≤ N := hm ▸ le_max_right _ _
  by_contra hc
  rcases lt_or_eq_of_le hx with hx' | hx'
  · have hy' : w y = N := by
      rcases max_choice (w x) (w y) with h | h <;> rw [h] at hm
      · exact absurd hm (ne_of_lt hx')
      · exact hm
    have h_step_21241 : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow, hy']; exact pow_lt_pow_left₀ hx' zero_le (by norm_num)
    rw [Valuation.map_sub_swap, Valuation.map_sub_eq_of_lt_left _ h_step_21241, map_pow, hy'] at hs
    exact lt_irrefl _ hs
  · have hy' : w y < N := lt_of_le_of_ne hy fun h => hc ⟨hx', h⟩
    have h_step_21241 : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow, hx']; exact pow_lt_pow_left₀ hy' zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ h_step_21241, map_pow, hx'] at hs
    exact lt_irrefl _ hs

end AuxNs5069

namespace AuxNs5069
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def valuationDerivationFinsetDef_3 (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) : Γ :=
  Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2)

theorem aux_sym_1973 (w : Valuation F Γ) (b : Fin 4 → F) : aux_sym_4 w (aux_sym_648 b) = aux_sym_4 w b := by
  rw [of_valuation_lem_9, of_valuation_lem_9]; simp [aux_sym_648, max_comm]

theorem aux_sym_9216 (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (aux_sym_8036 : ∀ i, b i ≠ 0) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h : aux_sym_644 D w δ b) :
    (max (w (b 0)) (w (b 1)) < aux_sym_4 w b ∧ w (b 2) = aux_sym_4 w b ∧ w (b 3) = aux_sym_4 w b) ∨
    ((∀ i, w (b i) = aux_sym_4 w b) ∧ w (aux_sym_68 D b 0 1) < valuationDerivationFinsetDef_3 D w b ∧ w (aux_sym_68 D b 2 3) < valuationDerivationFinsetDef_3 D w b) := by
  have hN := lt_of_valuation_lem_125 w b aux_sym_8036
  have h_step_22137 : (0 : Γ) < aux_sym_4 w b ^ 8 := pow_pos hN 8
  have hbe : b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8 := by linear_combination -heq
  unfold aux_sym_644 at h
  split_ifs at h with hem
  · left
    have hm : max (w (b 0)) (w (b 1)) < aux_sym_4 w b := by
      rwa [aux_sym, div_lt_one₀ hN] at hem
    have h23 : max (w (b 2)) (w (b 3)) = aux_sym_4 w b := by
      rw [of_valuation_lem_9 w b] at hm ⊢
      rcases max_choice (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) with h' | h' <;>
        rw [h'] at hm ⊢
      · exact absurd hm (lt_irrefl _)
    have hs : w (b 2 ^ 8 - b 3 ^ 8) < aux_sym_4 w b ^ 8 := by
      rw [hbe]
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) ?_
      rw [map_pow, map_pow]
      exact max_lt (pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_left _ _) hm) zero_le (by norm_num))
        (pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_right _ _) hm) zero_le (by norm_num))
    exact ⟨hm, aux_lem_29753 w h23 hs⟩
  · right
    obtain ⟨h_step_32188, hnb, hnn, -⟩ := h
    have h_step_51421 : max (w (b 0)) (w (b 1)) = aux_sym_4 w b := by
      refine le_antisymm (max_le (aux_sym_896 w b 0) (aux_sym_896 w b 1)) ?_
      rw [aux_sym, div_lt_one₀ hN] at hem
      exact not_lt.1 hem
    have h_step_38127 : max (w (b 2)) (w (b 3)) = aux_sym_4 w b := by
      rw [aux_sym, aux_sym_1973, div_eq_one_iff_eq (ne_of_gt hN)] at h_step_32188
      rw [← h_step_32188]; simp [aux_sym_648]
    have hs : w (b 0 ^ 8 - b 1 ^ 8) < aux_sym_4 w b ^ 8 := by
      rwa [aux_sym_5, div_lt_one₀ h_step_22137] at hnb
    have hs' : w (b 2 ^ 8 - b 3 ^ 8) < aux_sym_4 w b ^ 8 := by rwa [hbe]
    obtain ⟨h0, h1⟩ := aux_lem_29753 w h_step_51421 hs
    obtain ⟨h2, h3⟩ := aux_lem_29753 w h_step_38127 hs'
    refine ⟨fun i => by fin_cases i <;> assumption, ?_⟩
    have hN2 : (0 : Γ) < aux_sym_4 w b ^ 2 := pow_pos hN 2
    rw [aux_sym_6, aux_sym_2, div_lt_div_iff_of_pos_right hN2, max_lt_iff] at hnn
    exact hnn

end AuxNs5069

namespace AuxNs5069
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem eq_of_valuation_derivation_lem_291 (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (i j : Fin 4) :
    w (aux_sym_68 D a j i) = w (aux_sym_68 D a i j) := by
  rw [← Valuation.map_neg]; congr 1; simp only [aux_sym_68]; ring

theorem transfer (D : Derivation K F F) (w : Valuation F Γ) (a b : Fin 4 → F) (σ : Fin 4 → Fin 4)
    (hσ : Function.Surjective σ) (c : Fin 4 → F) (hc : ∀ x, D (c x) = 0) (hw : ∀ x, w (c x) = 1)
    (hb : ∀ x, b x = c x * a (σ x)) :
    (∀ x, w (b x) = w (a (σ x))) ∧ (∀ x y, w (aux_sym_68 D b x y) = w (aux_sym_68 D a (σ x) (σ y))) ∧
      aux_sym_4 w b = aux_sym_4 w a ∧ valuationDerivationFinsetDef_3 D w b = valuationDerivationFinsetDef_3 D w a := by
  have h1 : ∀ x, w (b x) = w (a (σ x)) := fun x => by rw [hb, map_mul, hw, one_mul]
  have h2 : ∀ x y, w (aux_sym_68 D b x y) = w (aux_sym_68 D a (σ x) (σ y)) := fun x y => by
    have : aux_sym_68 D b x y = c x * c y * aux_sym_68 D a (σ x) (σ y) := by
      simp only [aux_sym_68, hb, Derivation.leibniz, hc, smul_eq_mul]; ring
    rw [this, map_mul, map_mul, hw, hw, one_mul, one_mul]
  refine ⟨h1, h2, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · exact Finset.sup_le fun x _ => (h1 x).symm ▸ aux_sym_896 w a (σ x)
  · refine Finset.sup_le fun y _ => ?_
    obtain ⟨x, rfl⟩ := hσ y
    exact (h1 x) ▸ aux_sym_896 w b x
  · refine Finset.sup_le fun q _ => ?_
    rw [h2]; exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D a q.1 q.2))
      (Finset.mem_univ (σ q.1, σ q.2))
  · refine Finset.sup_le fun q _ => ?_
    obtain ⟨x, hx⟩ := hσ q.1
    obtain ⟨y, hy⟩ := hσ q.2
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2))
      (Finset.mem_univ (x, y))
    simp only at this
    rw [h2, hx, hy] at this
    exact this

theorem aux_sym_1883 (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a b : Fin 4 → F)
    (σ : Fin 4 → Fin 4) (hσ : Function.Surjective σ) (c : Fin 4 → F) (hc : ∀ x, D (c x) = 0)
    (hw : ∀ x, w (c x) = 1) (hb : ∀ x, b x = c x * a (σ x))
    (aux_sym_8036 : ∀ i, b i ≠ 0) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h : aux_sym_644 D w δ b) :
    (w (a (σ 0)) < aux_sym_4 w a ∧ w (a (σ 1)) < aux_sym_4 w a ∧ w (a (σ 2)) = aux_sym_4 w a ∧
      w (a (σ 3)) = aux_sym_4 w a) ∨
    ((∀ i, w (a i) = aux_sym_4 w a) ∧ w (aux_sym_68 D a (σ 0) (σ 1)) < valuationDerivationFinsetDef_3 D w a ∧
      w (aux_sym_68 D a (σ 1) (σ 0)) < valuationDerivationFinsetDef_3 D w a ∧ w (aux_sym_68 D a (σ 2) (σ 3)) < valuationDerivationFinsetDef_3 D w a ∧
      w (aux_sym_68 D a (σ 3) (σ 2)) < valuationDerivationFinsetDef_3 D w a) := by
  obtain ⟨h1, h2, h3, h4⟩ := transfer D w a b σ hσ c hc hw hb
  rcases aux_sym_9216 D w δ b aux_sym_8036 heq h with ⟨hm, hb2, h_step_52102⟩ | ⟨aux_sym_3246, hp, hq⟩
  · left
    rw [max_lt_iff, h1, h1, h3] at hm
    rw [h1, h3] at hb2 h_step_52102
    exact ⟨hm.1, hm.2, hb2, h_step_52102⟩
  · right
    rw [h2, h4] at hp hq
    refine ⟨fun i => ?_, hp, by rwa [eq_of_valuation_derivation_lem_291], hq, by rwa [eq_of_valuation_derivation_lem_291]⟩
    obtain ⟨x, rfl⟩ := hσ i
    rw [← h1, aux_sym_3246 x, h3]

end AuxNs5069

namespace AuxNs5069
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem aux_sym_3261 [CharZero F] (D : Derivation K F F) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
  have h := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
  have h_step_21241 : (8 : F) * (a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) -
      a 2 ^ 7 * D (a 2)) = 0 := by
    push_cast at h; linear_combination h
  rcases mul_eq_zero.1 h_step_21241 with h | h
  · norm_num at h
  · linear_combination h

theorem aux_sym_4326 (w : Valuation F Γ) {x y z : F} {M : Γ} (h : x + y + z = 0) (hx : w x < M)
    (hy : w y < M) : w z < M := by
  have : z = -(x + y) := by linear_combination h
  rw [this, Valuation.map_neg]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hx hy)

theorem aux_lem_6606 (w : Valuation F Γ) {u p : F} {N E : Γ} (hN : 0 < N) (hu : w u = N) :
    w (u ^ 7 * p) < N ^ 7 * E ↔ w p < E := by
  rw [map_mul, map_pow, hu]
  have h7 : (0 : Γ) < N ^ 7 := pow_pos hN 7
  constructor
  · intro h; by_contra h'
    exact absurd (mul_le_mul_of_nonneg_left (not_lt.1 h') (le_of_lt h7)) (not_le.2 h)
  · intro h; exact mul_lt_mul_of_pos_left h h7

theorem lt_of_valuation_lem_192 (w : Valuation F Γ) {u1 aux_sym_8753 aux_sym_10939 p1 p2 aux_sym_838 : F} {N E : Γ} (hN : 0 < N)
    (h1 : w u1 = N) (h2 : w aux_sym_8753 = N) (h3 : w aux_sym_10939 = N)
    (h : u1 ^ 7 * p1 + aux_sym_8753 ^ 7 * p2 + aux_sym_10939 ^ 7 * aux_sym_838 = 0) (hp1 : w p1 < E) (hp2 : w p2 < E) :
    w aux_sym_838 < E :=
  (aux_lem_6606 w hN h3).1 (aux_sym_4326 w h ((aux_lem_6606 w hN h1).2 hp1) ((aux_lem_6606 w hN h2).2 hp2))

theorem of_valuation_derivation_lem_61 (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F)
    (h : ∀ x y : Fin 4, x < y → w (aux_sym_68 D a x y) < valuationDerivationFinsetDef_3 D w a) : False := by
  have hE : (0 : Γ) < valuationDerivationFinsetDef_3 D w a := lt_of_le_of_lt zero_le (h 0 1 (by decide))
  have : valuationDerivationFinsetDef_3 D w a < valuationDerivationFinsetDef_3 D w a := by
    refine (Finset.sup_lt_iff hE).2 fun q _ => ?_
    obtain ⟨x, y⟩ := q
    rcases lt_trichotomy x y with hxy | rfl | hxy
    · exact h x y hxy
    · simpa [aux_sym_68] using hE
    · rw [eq_of_valuation_derivation_lem_291]; exact h y x hxy
  exact lt_irrefl _ this

theorem aux_sym_359 [CharZero F] (D : Derivation K F F) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    (a 1) ^ 7 * aux_sym_68 D a 1 0 + (a 2) ^ 7 * aux_sym_68 D a 2 0 + (a 3) ^ 7 * aux_sym_68 D a 0 3 = 0 ∧
    (a 0) ^ 7 * aux_sym_68 D a 0 1 + (a 3) ^ 7 * aux_sym_68 D a 3 1 + (a 2) ^ 7 * aux_sym_68 D a 1 2 = 0 ∧
    (a 0) ^ 7 * aux_sym_68 D a 0 2 + (a 3) ^ 7 * aux_sym_68 D a 3 2 + (a 1) ^ 7 * aux_sym_68 D a 2 1 = 0 := by
  have hd := aux_sym_3261 D a heq
  refine ⟨?_, ?_, ?_⟩ <;> simp only [aux_sym_68]
  · linear_combination (-(D (a 0))) * heq + a 0 * hd
  · linear_combination (D (a 1)) * heq - a 1 * hd
  · linear_combination (D (a 2)) * heq - a 2 * hd

variable [CharZero F] (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F)

theorem aux_lem_5265 (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (aux_sym_8036 : ∀ i, a i ≠ 0)
    (aux_sym_3246 : ∀ i, w (a i) = aux_sym_4 w a) (aux_sym_3145 : w (aux_sym_68 D a 0 1) < valuationDerivationFinsetDef_3 D w a)
    (h23 : w (aux_sym_68 D a 2 3) < valuationDerivationFinsetDef_3 D w a) (h_step_32407 : w (aux_sym_68 D a 0 2) < valuationDerivationFinsetDef_3 D w a)
    (h13 : w (aux_sym_68 D a 1 3) < valuationDerivationFinsetDef_3 D w a) : False := by
  have hN := lt_of_valuation_lem_125 w a aux_sym_8036
  obtain ⟨aux_sym_6612, r1, -⟩ := aux_sym_359 D a heq
  have h_step_12017 := lt_of_valuation_lem_192 w hN (aux_sym_3246 1) (aux_sym_3246 2) (aux_sym_3246 3) aux_sym_6612 (by rwa [eq_of_valuation_derivation_lem_291]) (by rwa [eq_of_valuation_derivation_lem_291])
  have h12 := lt_of_valuation_lem_192 w hN (aux_sym_3246 0) (aux_sym_3246 3) (aux_sym_3246 2) r1 aux_sym_3145 (by rwa [eq_of_valuation_derivation_lem_291])
  refine of_valuation_derivation_lem_61 D w a fun x y hxy => ?_
  fin_cases x <;> fin_cases y <;> first | exact absurd hxy (by decide) | assumption

theorem aux_lem_29952 (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (aux_sym_8036 : ∀ i, a i ≠ 0)
    (aux_sym_3246 : ∀ i, w (a i) = aux_sym_4 w a) (aux_sym_3145 : w (aux_sym_68 D a 0 1) < valuationDerivationFinsetDef_3 D w a)
    (h23 : w (aux_sym_68 D a 2 3) < valuationDerivationFinsetDef_3 D w a) (h_step_12017 : w (aux_sym_68 D a 0 3) < valuationDerivationFinsetDef_3 D w a)
    (h12 : w (aux_sym_68 D a 1 2) < valuationDerivationFinsetDef_3 D w a) : False := by
  have hN := lt_of_valuation_lem_125 w a aux_sym_8036
  obtain ⟨aux_sym_6612, r1, -⟩ := aux_sym_359 D a heq
  have aux_sym_2837 : (a 1) ^ 7 * aux_sym_68 D a 1 0 + (a 3) ^ 7 * aux_sym_68 D a 0 3 + (a 2) ^ 7 * aux_sym_68 D a 2 0 = 0 := by
    linear_combination aux_sym_6612
  have h_step_2610 : (a 0) ^ 7 * aux_sym_68 D a 0 1 + (a 2) ^ 7 * aux_sym_68 D a 1 2 + (a 3) ^ 7 * aux_sym_68 D a 3 1 = 0 := by
    linear_combination r1
  have h_step_32407 := lt_of_valuation_lem_192 w hN (aux_sym_3246 1) (aux_sym_3246 3) (aux_sym_3246 2) aux_sym_2837 (by rwa [eq_of_valuation_derivation_lem_291]) h_step_12017
  have h13 := lt_of_valuation_lem_192 w hN (aux_sym_3246 0) (aux_sym_3246 2) (aux_sym_3246 3) h_step_2610 aux_sym_3145 h12
  rw [eq_of_valuation_derivation_lem_291] at h_step_32407 h13
  refine of_valuation_derivation_lem_61 D w a fun x y hxy => ?_
  fin_cases x <;> fin_cases y <;> first | exact absurd hxy (by decide) | assumption

theorem aux_lem_12722 (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (aux_sym_8036 : ∀ i, a i ≠ 0)
    (aux_sym_3246 : ∀ i, w (a i) = aux_sym_4 w a) (h_step_32407 : w (aux_sym_68 D a 0 2) < valuationDerivationFinsetDef_3 D w a)
    (h13 : w (aux_sym_68 D a 1 3) < valuationDerivationFinsetDef_3 D w a) (h_step_12017 : w (aux_sym_68 D a 0 3) < valuationDerivationFinsetDef_3 D w a)
    (h12 : w (aux_sym_68 D a 1 2) < valuationDerivationFinsetDef_3 D w a) : False := by
  have hN := lt_of_valuation_lem_125 w a aux_sym_8036
  obtain ⟨-, r1, r2⟩ := aux_sym_359 D a heq
  have h_step_2610 : (a 3) ^ 7 * aux_sym_68 D a 3 1 + (a 2) ^ 7 * aux_sym_68 D a 1 2 + (a 0) ^ 7 * aux_sym_68 D a 0 1 = 0 := by
    linear_combination r1
  have h_step_5276 : (a 0) ^ 7 * aux_sym_68 D a 0 2 + (a 1) ^ 7 * aux_sym_68 D a 2 1 + (a 3) ^ 7 * aux_sym_68 D a 3 2 = 0 := by
    linear_combination r2
  have aux_sym_3145 := lt_of_valuation_lem_192 w hN (aux_sym_3246 3) (aux_sym_3246 2) (aux_sym_3246 0) h_step_2610 (by rwa [eq_of_valuation_derivation_lem_291]) h12
  have h23 := lt_of_valuation_lem_192 w hN (aux_sym_3246 0) (aux_sym_3246 1) (aux_sym_3246 3) h_step_5276 h_step_32407 (by rwa [eq_of_valuation_derivation_lem_291])
  rw [eq_of_valuation_derivation_lem_291] at h23
  refine of_valuation_derivation_lem_61 D w a fun x y hxy => ?_
  fin_cases x <;> fin_cases y <;> first | exact absurd hxy (by decide) | assumption

end AuxNs5069

namespace AuxNs5069
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def sig (q : Fin 3 × Bool) : Fin 4 → Fin 4 :=
  if q.2 then ![![2, 3, 0, 1], ![1, 3, 0, 2], ![2, 1, 0, 3]] q.1
  else ![![0, 1, 2, 3], ![0, 2, 1, 3], ![0, 3, 2, 1]] q.1

def aux_sym_56 (ζ : F) (i : Fin 3) : Fin 4 → F := if i = 2 then ![1, ζ, 1, ζ] else fun _ => 1

theorem aux_sym_10176 (q : Fin 3 × Bool) : Function.Surjective (sig q) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> decide

theorem aux_sym_7565 (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) (x : Fin 4) :
    aux_sym_78 a ζ q x = aux_sym_56 ζ q.1 x * a (sig q x) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> fin_cases x <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, sig, aux_sym_56]

theorem eq_of_valuation_lem_344 (w : Valuation F Γ) {ζ : F} (hz : ζ ^ 8 = -1) : w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← map_pow, hz, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with h' | h' | h'
  · exact absurd h (ne_of_lt (pow_lt_one₀ zero_le h' (by norm_num)))
  · exact h'
  · exact absurd h (ne_of_gt (one_lt_pow₀ h' (by norm_num)))

theorem eq_zero_of_derivation_lem_57 [CharZero F] (D : Derivation K F F) {ζ : F} (hz : ζ ^ 8 = -1) : D ζ = 0 := by
  have h := congrArg D hz
  rw [Derivation.leibniz_pow, map_neg, Derivation.map_one_eq_zero, neg_zero] at h
  simp only [nsmul_eq_mul, smul_eq_mul] at h
  have hζ : ζ ≠ 0 := by rintro rfl; norm_num at hz
  rcases mul_eq_zero.1 h with h | h
  · norm_num at h
  rcases mul_eq_zero.1 h with h | h
  · exact absurd (pow_eq_zero_iff (by norm_num) |>.1 h) hζ
  · exact h

theorem aux_sym_9232 [CharZero F] (D : Derivation K F F) {ζ : F} (hz : ζ ^ 8 = -1) (i : Fin 3)
    (x : Fin 4) :
    D (aux_sym_56 ζ i x) = 0 := by
  have := eq_zero_of_derivation_lem_57 D hz
  unfold aux_sym_56; split_ifs <;> fin_cases x <;> simp [this]

theorem eq_of_valuation_lem_149 (w : Valuation F Γ) {ζ : F} (hz : ζ ^ 8 = -1) (i : Fin 3) (x : Fin 4) :
    w (aux_sym_56 ζ i x) = 1 := by
  have := eq_of_valuation_lem_344 w hz
  unfold aux_sym_56; split_ifs <;> fin_cases x <;> simp [this]

theorem aux_lem_1210 [CharZero F] (D : Derivation K F F) (a : Fin 4 → F) {ζ : F} (hz : ζ ^ 8 = -1)
    (hs : aux_sym_9970 D a) (q : Fin 3 × Bool) : aux_sym_9970 D (aux_sym_78 a ζ q) := by
  have hζ : ζ ≠ 0 := by rintro rfl; norm_num at hz
  have hD := eq_zero_of_derivation_lem_57 D hz
  obtain ⟨heq, aux_sym_8036, ⟨aux_sym_9003, aux_sym_6212, aux_sym_2337⟩, h_step_27897⟩ := hs
  refine ⟨?_, fun x => ?_, ?_, fun x y hxy => ?_⟩
  · obtain ⟨i, s⟩ := q
    fin_cases i <;> cases s <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, mul_pow, hz] <;>
      first | linear_combination heq | linear_combination -heq
  · rw [aux_sym_7565]; exact mul_ne_zero (by unfold aux_sym_56; split_ifs <;> fin_cases x <;> simp [hζ]) (aux_sym_8036 _)
  · obtain ⟨i, s⟩ := q
    fin_cases i <;> cases s <;> refine ⟨?_, ?_, ?_⟩ <;> intro h <;>
      simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, mul_pow, hz] at h <;>
      first
      | exact aux_sym_9003 (by linear_combination h) | exact aux_sym_9003 (by linear_combination -h)
      | exact aux_sym_9003 (by linear_combination h + heq) | exact aux_sym_9003 (by linear_combination h - heq)
      | exact aux_sym_9003 (by linear_combination -h + heq) | exact aux_sym_9003 (by linear_combination -h - heq)
      | exact aux_sym_6212 (by linear_combination h) | exact aux_sym_6212 (by linear_combination -h)
      | exact aux_sym_6212 (by linear_combination h + heq) | exact aux_sym_6212 (by linear_combination h - heq)
      | exact aux_sym_6212 (by linear_combination -h + heq) | exact aux_sym_6212 (by linear_combination -h - heq)
      | exact aux_sym_2337 (by linear_combination h) | exact aux_sym_2337 (by linear_combination -h)
      | exact aux_sym_2337 (by linear_combination h + heq)
  · have hinj : Function.Injective (sig q) := Finite.injective_iff_surjective.2 (aux_sym_10176 q)
    have : aux_sym_68 D (aux_sym_78 a ζ q) x y = aux_sym_56 ζ q.1 x * aux_sym_56 ζ q.1 y * aux_sym_68 D a (sig q x) (sig q y) := by
      simp only [aux_sym_68, aux_sym_7565, Derivation.leibniz, aux_sym_9232 D hz, smul_eq_mul]; ring
    rw [this]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) (h_step_27897 _ _ fun h => hxy (hinj h)) <;>
      (unfold aux_sym_56; split_ifs <;> fin_cases x <;> fin_cases y <;> simp [hζ])

end AuxNs5069

namespace AuxNs5069
variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]

theorem lt_of_valuation_derivation_lem_2 (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) {ζ : F}
    (hz : ζ ^ 8 = -1) (hs : aux_sym_9970 D a) (q : Fin 3 × Bool) (h : aux_sym_644 D w δ (aux_sym_78 a ζ q)) :
    (w (a (sig q 0)) < aux_sym_4 w a ∧ w (a (sig q 1)) < aux_sym_4 w a ∧ w (a (sig q 2)) = aux_sym_4 w a ∧
      w (a (sig q 3)) = aux_sym_4 w a) ∨
    (w (a 0) = aux_sym_4 w a ∧ w (a 1) = aux_sym_4 w a ∧ w (a 2) = aux_sym_4 w a ∧ w (a 3) = aux_sym_4 w a ∧
      w (aux_sym_68 D a (sig q 0) (sig q 1)) < valuationDerivationFinsetDef_3 D w a ∧
      w (aux_sym_68 D a (sig q 1) (sig q 0)) < valuationDerivationFinsetDef_3 D w a ∧ w (aux_sym_68 D a (sig q 2) (sig q 3)) < valuationDerivationFinsetDef_3 D w a ∧
      w (aux_sym_68 D a (sig q 3) (sig q 2)) < valuationDerivationFinsetDef_3 D w a) := by
  have hb := aux_lem_1210 D a hz hs q
  rcases aux_sym_1883 D w δ a (aux_sym_78 a ζ q) (sig q) (aux_sym_10176 q) (aux_sym_56 ζ q.1) (aux_sym_9232 D hz q.1)
    (eq_of_valuation_lem_149 w hz q.1) (aux_sym_7565 a ζ q) hb.ne hb.eq h with h | ⟨aux_sym_3246, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨aux_sym_3246 0, aux_sym_3246 1, aux_sym_3246 2, aux_sym_3246 3, h⟩

set_option maxHeartbeats 800000 in
theorem aux_lem_392 (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) {ζ : F}
    (hz : ζ ^ 8 = -1) (hs : aux_sym_9970 D a) (q q' : Fin 3 × Bool) (h : aux_sym_644 D w δ (aux_sym_78 a ζ q))
    (h' : aux_sym_644 D w δ (aux_sym_78 a ζ q')) : q'.1 = q.1 := by
  have aux_sym_7635 := lt_of_valuation_derivation_lem_2 D w δ a hz hs q h
  have aux_sym_4725 := lt_of_valuation_derivation_lem_2 D w δ a hz hs q' h'
  by_contra aux_sym_8036
  have heq := hs.eq
  have h_step_10306 := hs.ne
  obtain ⟨i, s⟩ := q
  obtain ⟨i', s'⟩ := q'
  fin_cases i <;> fin_cases i' <;> simp at aux_sym_8036 <;> cases s <;> cases s' <;>
    simp [sig] at aux_sym_7635 aux_sym_4725 <;>
    rcases aux_sym_7635 with ⟨x1, aux_sym_9368, aux_sym_9616, aux_sym_647⟩ | ⟨x1, aux_sym_9368, aux_sym_9616, aux_sym_647, aux_sym_3929, aux_sym_3541, aux_sym_3114, aux_sym_8301⟩ <;>
    rcases aux_sym_4725 with ⟨aux_sym_2778, y2, h_step_28263, aux_sym_9215⟩ | ⟨aux_sym_2778, y2, h_step_28263, aux_sym_9215, h_step_20990, h_step_31393, h_step_34923, h_step_15348⟩ <;>
    first
    | order
    | exact aux_lem_5265 D w a heq h_step_10306 (fun i => by fin_cases i <;> assumption) ‹_› ‹_› ‹_› ‹_›
    | exact aux_lem_29952 D w a heq h_step_10306 (fun i => by fin_cases i <;> assumption) ‹_› ‹_› ‹_› ‹_›
    | exact aux_lem_12722 D w a heq h_step_10306 (fun i => by fin_cases i <;> assumption) ‹_› ‹_› ‹_› ‹_›

end AuxNs5069

namespace AuxNs5069
variable {K F : Type} [Field K] [Field F] [Algebra K F]

section approx
variable (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ)
include hap

theorem aux_sym_4819 (x y : F) : w (δ (x * y) - x * δ y - y * δ x) ≤ w 2 * (w x * w y) := by
  have h := hap.mul x y
  simpa only [Nat.cast_ofNat] using h

theorem aux_sym_4130 : w (δ 1) ≤ w 2 := by
  have h := aux_sym_4819 w δ hap 1 1
  rw [one_mul, one_mul, map_one, mul_one, mul_one] at h
  have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
  rwa [e, Valuation.map_neg] at h

theorem aux_le_lem_8785 (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x * y) / (x * y) - δ x / x - δ y / y) ≤ w 2 := by
  have e : δ (x * y) / (x * y) - δ x / x - δ y / y = (δ (x * y) - x * δ y - y * δ x) / (x * y) := by
    field_simp; ring
  have hp : (0 : Γ) < w x * w y := by
    rw [← map_mul]; exact (Valuation.pos_iff w).2 (mul_ne_zero hx hy)
  rw [e, Valuation.map_div, map_mul, div_le_iff₀ hp]
  exact aux_sym_4819 w δ hap x y

theorem aux_lem_15515 (x : F) (hx : x ≠ 0) (n : ℕ) :
    w (δ (x ^ (n + 1)) / x ^ (n + 1) - (n + 1 : F) * (δ x / x)) ≤ w 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : δ (x ^ (n + 1 + 1)) / x ^ (n + 1 + 1) - ((n + 1 + 1 : ℕ) : F) * (δ x / x) =
        (δ (x ^ (n + 1) * x) / (x ^ (n + 1) * x) - δ (x ^ (n + 1)) / x ^ (n + 1) - δ x / x) +
        (δ (x ^ (n + 1)) / x ^ (n + 1) - (n + 1 : F) * (δ x / x)) := by
      rw [pow_succ]; push_cast; ring
    push_cast at e ⊢
    rw [e]
    exact le_trans (Valuation.map_add _ _ _)
      (max_le (aux_le_lem_8785 w δ hap _ _ (pow_ne_zero _ hx) hx) ih)

theorem aux_le_lem_6663 (h : F) (hh : h ≠ 0) : w (δ h⁻¹ / h⁻¹ + δ h / h) ≤ w 2 := by
  have l := aux_le_lem_8785 w δ hap h h⁻¹ hh (inv_ne_zero hh)
  rw [mul_inv_cancel₀ hh, div_one] at l
  have e : δ h⁻¹ / h⁻¹ + δ h / h = δ 1 - (δ 1 - δ h / h - δ h⁻¹ / h⁻¹) := by ring
  rw [e]
  refine le_trans (Valuation.map_sub _ _ _) (max_le (aux_sym_4130 w δ hap) l)

theorem aux_le_lem_388 (hw : w 2 < 1) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g / h ^ 8) / (g / h ^ 8) - δ g / g + 8 * (δ h / h)) ≤ w 2 := by
  have hk : h⁻¹ ≠ 0 := inv_ne_zero hh
  have e1 := aux_le_lem_8785 w δ hap g (h⁻¹ ^ 8) hg (pow_ne_zero _ hk)
  have e2 := aux_lem_15515 w δ hap h⁻¹ hk 7
  have aux_sym_7858 := aux_le_lem_6663 w δ hap h hh
  have aux_sym_1230 : w (8 : F) ≤ 1 := by
    have : (8 : F) = 2 ^ 3 := by norm_num
    rw [this, map_pow]; exact pow_le_one₀ zero_le (le_of_lt hw)
  have hq : g / h ^ 8 = g * h⁻¹ ^ 8 := by rw [inv_pow, div_eq_mul_inv]
  have e : δ (g / h ^ 8) / (g / h ^ 8) - δ g / g + 8 * (δ h / h) =
      (δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g - δ (h⁻¹ ^ 8) / h⁻¹ ^ 8) +
      (δ (h⁻¹ ^ (7 + 1)) / h⁻¹ ^ (7 + 1) - ((7 : ℕ) + 1 : F) * (δ h⁻¹ / h⁻¹)) +
      8 * (δ h⁻¹ / h⁻¹ + δ h / h) := by
    rw [hq]; norm_num; ring
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
    (max_le e1 e2)) ?_)
  rw [map_mul]
  calc w 8 * w (δ h⁻¹ / h⁻¹ + δ h / h) ≤ 1 * w 2 := mul_le_mul' aux_sym_1230 aux_sym_7858
    _ = w 2 := one_mul _

end approx

theorem aux_decl_871 (D : Derivation K F F) (δ : F → F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    symbol D δ g h + symbol D δ (g / h ^ 8) h⁻¹ =
      -((δ (g / h ^ 8) / (g / h ^ 8) - δ g / g + 8 * (δ h / h)) * (D h / h)) -
      (δ h⁻¹ / h⁻¹ + δ h / h) * (D g / g - 8 * (D h / h)) := by
  unfold symbol
  rw [Derivation.leibniz_div, Derivation.leibniz_inv, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  generalize δ (g / h ^ 8) = A
  generalize δ h⁻¹ = B
  generalize δ g = C
  generalize δ h = E
  field_simp
  ring

end AuxNs5069

namespace AuxNs5069
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem aux_eq_lem_810 (b : Fin 4 → F) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    aux_sym_246 (aux_sym_648 b) = aux_sym_246 b := by
  simp only [aux_sym_246, aux_sym_648, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination -heq

theorem aux_lem_11282 (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) (aux_sym_8036 : ∀ i, b i ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hbe : aux_sym_246 b ≠ 0) (h2 : (2 : F) ≠ 0) :
    aux_sym_2142 D δ b - aux_sym_2142 D δ (aux_sym_648 b) =
      -(aux_sym_246 b / b 3 ^ 8 * lam D b ^ 2 *
        ((δ ((aux_sym_246 b / b 3 ^ 8) / (b 1 / b 3) ^ 8) / ((aux_sym_246 b / b 3 ^ 8) / (b 1 / b 3) ^ 8) -
          δ (aux_sym_246 b / b 3 ^ 8) / (aux_sym_246 b / b 3 ^ 8) + 8 * (δ (b 1 / b 3) / (b 1 / b 3))) / 2) /
        (b 1 / b 3) ^ 4) -
      4 * (δ (b 1 / b 3)⁻¹ / (b 1 / b 3)⁻¹ + δ (b 1 / b 3) / (b 1 / b 3)) * lam D b *
        (b 0 / b 3) ^ 7 * (aux_sym_68 D b 1 0 / (b 1 * b 3)) / (b 1 / b 3) ^ 4 := by
  have h0 := aux_sym_8036 0; have h1 := aux_sym_8036 1; have h3 := aux_sym_8036 3
  have hg : aux_sym_246 b / b 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero _ h3)
  have hh : b 1 / b 3 ≠ 0 := div_ne_zero h1 h3
  have s := aux_decl_871 D δ (aux_sym_246 b / b 3 ^ 8) (b 1 / b 3) hg hh
  have aux_sym_10896 : aux_sym_2142 D δ (aux_sym_648 b) = aux_sym_246 b * -lam D b *
      symbol D δ ((aux_sym_246 b / b 3 ^ 8) / (b 1 / b 3) ^ 8) (b 1 / b 3)⁻¹ / (2 * b 3 ^ 4 * b 1 ^ 4) := by
    have e2 : aux_sym_246 b / b 1 ^ 8 = (aux_sym_246 b / b 3 ^ 8) / (b 1 / b 3) ^ 8 := by
      rw [div_pow]; field_simp
    have aux_sym_7858 : b 3 / b 1 = (b 1 / b 3)⁻¹ := by rw [inv_div]
    have aux_sym_755 : lam D (aux_sym_648 b) = -lam D b := by
      simp only [lam, aux_sym_68, aux_sym_648]; simp; field_simp; ring
    rw [← e2, ← aux_sym_7858, ← aux_sym_755, ← aux_eq_lem_810 b heq]
    rfl
  have aux_sym_442 : D (b 1 / b 3) / (b 1 / b 3) = lam D b := by
    simp only [lam, aux_sym_68]; rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
  have aux_sym_9945 : D (aux_sym_246 b / b 3 ^ 8) / (aux_sym_246 b / b 3 ^ 8) - 8 * (D (b 1 / b 3) / (b 1 / b 3)) =
      8 * b 0 ^ 7 * aux_sym_68 D b 1 0 / (aux_sym_246 b * b 1) := by
    have hb : aux_sym_246 b = b 0 ^ 8 - b 1 ^ 8 := rfl
    rw [Derivation.leibniz_div, Derivation.leibniz_div, hb, map_sub, Derivation.leibniz_pow,
      Derivation.leibniz_pow, Derivation.leibniz_pow]
    rw [hb] at hbe
    simp only [smul_eq_mul, nsmul_eq_mul, aux_sym_68]
    have h_step_41068 : b 0 ^ 8 - b 1 ^ 8 ≠ 0 := hbe
    field_simp
    ring
  rw [aux_sym_10896]
  unfold aux_sym_2142
  rw [aux_sym_9945, aux_sym_442] at s
  generalize δ ((aux_sym_246 b / b 3 ^ 8) / (b 1 / b 3) ^ 8) = A at s ⊢
  generalize δ (b 1 / b 3)⁻¹ = B at s ⊢
  generalize δ (aux_sym_246 b / b 3 ^ 8) = C at s ⊢
  generalize δ (b 1 / b 3) = E at s ⊢
  generalize symbol D δ (aux_sym_246 b / b 3 ^ 8) (b 1 / b 3) = X at s ⊢
  generalize symbol D δ ((aux_sym_246 b / b 3 ^ 8) / (b 1 / b 3) ^ 8) (b 1 / b 3)⁻¹ = Y at s ⊢
  linear_combination (norm := skip) (aux_sym_246 b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4)) * s
  field_simp
  ring

end AuxNs5069

namespace AuxNs5069
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem of_valuation_lem_38 (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (aux_sym_8036 : ∀ i, b i ≠ 0) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hbe : aux_sym_246 b ≠ 0)
    (h2 : (2 : F) ≠ 0) (hw : w 2 < 1) (hap : aux_sym_49 2 w δ) (aux_sym_3246 : ∀ i, w (b i) = aux_sym_4 w b) :
    w (aux_sym_2142 D δ b - aux_sym_2142 D δ (aux_sym_648 b)) ≤ max (aux_sym_5 w b * aux_sym_2 D w b ^ 2) (aux_sym_6 D w b * aux_sym_2 D w b) := by
  have hN := lt_of_valuation_lem_125 w b aux_sym_8036
  have aux_sym_6804 : aux_sym_4 w b ≠ 0 := ne_of_gt hN
  have hg : aux_sym_246 b / b 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero _ (aux_sym_8036 3))
  have hh : b 1 / b 3 ≠ 0 := div_ne_zero (aux_sym_8036 1) (aux_sym_8036 3)
  have h_step_15417 := aux_le_lem_388 w δ hap hw (aux_sym_246 b / b 3 ^ 8) (b 1 / b 3) hg hh
  have h_step_36734 := aux_le_lem_6663 w δ hap (b 1 / b 3) hh
  rw [aux_lem_11282 D δ b aux_sym_8036 heq hbe h2]
  generalize (δ ((aux_sym_246 b / b 3 ^ 8) / (b 1 / b 3) ^ 8) / ((aux_sym_246 b / b 3 ^ 8) / (b 1 / b 3) ^ 8) -
    δ (aux_sym_246 b / b 3 ^ 8) / (aux_sym_246 b / b 3 ^ 8) + 8 * (δ (b 1 / b 3) / (b 1 / b 3))) = e1 at h_step_15417 ⊢
  generalize (δ (b 1 / b 3)⁻¹ / (b 1 / b 3)⁻¹ + δ (b 1 / b 3) / (b 1 / b 3)) = e2 at h_step_36734 ⊢
  have aux_sym_9138 : w (aux_sym_246 b / b 3 ^ 8) = aux_sym_5 w b := by rw [Valuation.map_div, map_pow, aux_sym_3246 3]; rfl
  have aux_sym_1808 : w (b 1 / b 3) = 1 := by rw [Valuation.map_div, aux_sym_3246, aux_sym_3246, div_self aux_sym_6804]
  have wr : w (b 0 / b 3) = 1 := by rw [Valuation.map_div, aux_sym_3246, aux_sym_3246, div_self aux_sym_6804]
  have hN2 : (0 : Γ) < aux_sym_4 w b ^ 2 := pow_pos hN 2
  have wl : w (lam D b) ≤ aux_sym_2 D w b := by
    rw [lam, Valuation.map_div, map_mul, aux_sym_3246, aux_sym_3246, ← sq, aux_sym_2, div_le_div_iff_of_pos_right hN2]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2)) (Finset.mem_univ (3, 1))
  have wp : w (aux_sym_68 D b 1 0 / (b 1 * b 3)) ≤ aux_sym_6 D w b := by
    rw [Valuation.map_div, map_mul, aux_sym_3246, aux_sym_3246, ← sq, aux_sym_6, div_le_div_iff_of_pos_right hN2,
      eq_of_valuation_derivation_lem_291]
    exact le_max_left _ _
  have h_step_26232 : (0 : Γ) < w 2 := (Valuation.pos_iff w).2 h2
  have aux_sym_4648 : w (4 : F) ≤ 1 := by
    have : (4 : F) = 2 ^ 2 := by norm_num
    rw [this, map_pow]; exact pow_le_one₀ zero_le (le_of_lt hw)
  refine le_trans (Valuation.map_sub _ _ _) (max_le_max ?_ ?_)
  · rw [Valuation.map_neg, Valuation.map_div, map_pow, aux_sym_1808, one_pow, div_one, map_mul, map_mul,
      map_pow, aux_sym_9138, Valuation.map_div]
    calc aux_sym_5 w b * w (lam D b) ^ 2 * (w e1 / w 2) ≤ aux_sym_5 w b * aux_sym_2 D w b ^ 2 * 1 :=
          mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le wl 2))
            ((div_le_one₀ h_step_26232).2 h_step_15417)
      _ = aux_sym_5 w b * aux_sym_2 D w b ^ 2 := mul_one _
  · rw [Valuation.map_div, map_pow, aux_sym_1808, one_pow, div_one, map_mul, map_mul, map_mul, map_mul,
      map_pow, wr, one_pow, mul_one]
    have h42 : w 4 * w e2 ≤ 1 := mul_le_one' aux_sym_4648 (le_trans h_step_36734 (le_of_lt hw))
    calc w 4 * w e2 * w (lam D b) * w (aux_sym_68 D b 1 0 / (b 1 * b 3)) ≤ 1 * aux_sym_2 D w b * aux_sym_6 D w b :=
          mul_le_mul' (mul_le_mul' h42 wl) wp
      _ = aux_sym_6 D w b * aux_sym_2 D w b := by rw [one_mul, mul_comm]

end AuxNs5069

namespace AuxNs5069
variable {K F : Type} [Field K] [Field F] [Algebra K F]

omit [Field F] in
theorem aux_eq_lem_1238 (b : Fin 4 → F) : aux_sym_648 (aux_sym_648 b) = b := by
  funext x; fin_cases x <;> rfl

theorem le_of_valuation_lem_114 (w : Valuation F Γ) (b : Fin 4 → F) (aux_sym_8036 : ∀ i, b i ≠ 0) : aux_sym w b ≤ 1 := by
  rw [aux_sym, div_le_one₀ (lt_of_valuation_lem_125 w b aux_sym_8036)]
  exact max_le (aux_sym_896 w b 0) (aux_sym_896 w b 1)

theorem aux_eq_lem_7162 (w : Valuation F Γ) (M : Γ) (x y : F) (hd : w (x - y) ^ 2 ≤ M) :
    max M (w x ^ 2) = max M (w y ^ 2) := by
  have key : ∀ u v : F, w (u - v) ^ 2 ≤ M → w u ^ 2 ≤ max M (w v ^ 2) := by
    intro u v h
    have t := w.map_add v (u - v)
    rw [add_sub_cancel] at t
    rcases le_total (w v) (w (u - v)) with h' | h'
    · rw [max_eq_right h'] at t
      exact le_max_of_le_left (le_trans (pow_le_pow_left₀ zero_le t 2) h)
    · rw [max_eq_left h'] at t
      exact le_max_of_le_right (pow_le_pow_left₀ zero_le t 2)
  have hd' : w (y - x) ^ 2 ≤ M := by rwa [Valuation.map_sub_swap]
  exact le_antisymm (max_le (le_max_left _ _) (key x y hd))
    (max_le (le_max_left _ _) (key y x hd'))

theorem eq_of_valuation_lem_145 (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    aux_sym_2 D w (aux_sym_648 b) = aux_sym_2 D w b := by
  have t := transfer D w b (aux_sym_648 b) ![2, 3, 0, 1] (by decide) (fun _ => 1)
    (fun _ => Derivation.map_one_eq_zero D) (fun _ => map_one w)
    (fun x => by fin_cases x <;> simp [aux_sym_648])
  show valuationDerivationFinsetDef_3 D w (aux_sym_648 b) / aux_sym_4 w (aux_sym_648 b) ^ 2 = valuationDerivationFinsetDef_3 D w b / aux_sym_4 w b ^ 2
  rw [t.2.2.2, aux_sym_1973]

theorem eq_of_valuation_lem_420 (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    aux_sym_6 D w (aux_sym_648 b) = aux_sym_6 D w b := by
  unfold aux_sym_6; rw [aux_sym_1973, max_comm]; rfl

theorem eq_of_valuation_lem_256 (w : Valuation F Γ) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) : aux_sym_5 w (aux_sym_648 b) = aux_sym_5 w b := by
  unfold aux_sym_5; rw [aux_eq_lem_810 b heq, aux_sym_1973]

theorem eq_of_valuation_derivation_lem_60 (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) :
    finsetDef_69 D w δ (aux_sym_648 b) = finsetDef_69 D w δ b := by
  have hk : ∀ k, aux_sym_634 k (aux_sym_648 b) = aux_sym_634 (![2, 3, 0, 1] k) b := by
    intro k; funext x; fin_cases k <;> fin_cases x <;> rfl
  unfold finsetDef_69
  simp only [hk]
  apply le_antisymm
  · exact Finset.sup_le fun k _ =>
      Finset.le_sup (f := fun k => aux_sym_8363 D w δ (aux_sym_634 k b)) (Finset.mem_univ _)
  · refine Finset.sup_le fun k _ => ?_
    obtain ⟨j, rfl⟩ : ∃ j, ![(2 : Fin 4), 3, 0, 1] j = k := by fin_cases k <;> decide
    exact Finset.le_sup (f := fun k => aux_sym_8363 D w δ (aux_sym_634 (![2, 3, 0, 1] k) b)) (Finset.mem_univ j)

theorem aux_lem_28390 [CharZero F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (b : Fin 4 → F) (hs : aux_sym_9970 D b) (hw : w 2 < 1) (hap : aux_sym_49 2 w δ) (hr : aux_sym_644 D w δ b)
    (hr' : aux_sym_644 D w δ (aux_sym_648 b)) :
    aux_sym_2658 D w δ b = aux_sym_2658 D w δ (aux_sym_648 b) ∧ auxDef_5415 D w δ b = auxDef_5415 D w δ (aux_sym_648 b) := by
  have aux_sym_8036 := hs.ne
  have heq := hs.eq
  have hbe : aux_sym_246 b ≠ 0 := sub_ne_zero.2 hs.off.1
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hN := lt_of_valuation_lem_125 w b aux_sym_8036
  have hem : aux_sym w b = 1 := by
    by_contra hc
    have hlt : aux_sym w b < 1 := lt_of_le_of_ne (le_of_valuation_lem_114 w b aux_sym_8036) hc
    have aux_sym_4352 := hr'
    unfold aux_sym_644 at aux_sym_4352
    have ha : ¬ aux_sym w (aux_sym_648 b) < 1 := by
      rcases aux_sym_9216 D w δ b aux_sym_8036 heq hr with ⟨-, h2', h_step_54981⟩ | ⟨aux_sym_3246, -⟩
      · rw [aux_sym, aux_sym_1973, div_lt_one₀ hN]
        simp [aux_sym_648, h2', h_step_54981]
      · rw [aux_sym, div_lt_one₀ hN] at hlt
        exact absurd hlt (by rw [aux_sym_3246 0, aux_sym_3246 1, max_self]; exact lt_irrefl _)
    rw [ite_eq_right_of_eq_false _ _ (eq_false ha), aux_eq_lem_1238] at aux_sym_4352
    exact hc aux_sym_4352.1
  have hr1 := hr
  unfold aux_sym_644 at hr1
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hem]; exact lt_irrefl 1))] at hr1
  obtain ⟨h_step_7172, hnb, -, -⟩ := hr1
  have aux_sym_3246 : ∀ i, w (b i) = aux_sym_4 w b := by
    rcases aux_sym_9216 D w δ b aux_sym_8036 heq hr with ⟨hm, -⟩ | ⟨aux_sym_3246, -⟩
    · rw [aux_sym, div_eq_one_iff_eq (ne_of_gt hN)] at hem
      exact absurd hm (by rw [hem]; exact lt_irrefl _)
    · exact aux_sym_3246
  have close := of_valuation_lem_38 D w δ b aux_sym_8036 heq hbe h2 hw hap aux_sym_3246
  have h_step_5563 : (0 : Γ) < w 4 := (Valuation.pos_iff w).2 (by norm_num)
  have aux_sym_4648 : w (4 : F) ≤ 1 := by
    have : (4 : F) = 2 ^ 2 := by norm_num
    rw [this, map_pow]; exact pow_le_one₀ zero_le (le_of_lt hw)
  have hpos : aux_sym_5 w b ^ 2 * aux_sym_2 D w b ^ 4 ≤ aux_sym_7 D w b := by
    rw [aux_sym_7, hem, one_pow, one_pow, one_mul, mul_one]
    rw [le_div_iff₀ (lt_of_lt_of_le h_step_5563 (le_max_right _ _)), mul_comm (aux_sym_2 D w b ^ 4)]
    exact mul_le_of_le_one_right zero_le (max_le (le_of_lt hnb) aux_sym_4648)
  have hd : w (aux_sym_2142 D δ b - aux_sym_2142 D δ (aux_sym_648 b)) ^ 2 ≤
      max ((aux_sym_6 D w b * aux_sym_2 D w b) ^ 2) (aux_sym_7 D w b) := by
    refine le_trans (pow_le_pow_left₀ zero_le close 2) ?_
    rcases le_total (aux_sym_5 w b * aux_sym_2 D w b ^ 2) (aux_sym_6 D w b * aux_sym_2 D w b) with h | h
    · rw [max_eq_right h]; exact le_max_left _ _
    · rw [max_eq_left h]; refine le_max_of_le_right (le_trans (le_of_eq ?_) hpos)
      rw [mul_pow, ← pow_mul]
  have hz2 : aux_sym_2658 D w δ b = aux_sym_2658 D w δ (aux_sym_648 b) := by
    unfold aux_sym_2658
    rw [eq_of_valuation_lem_420, eq_of_valuation_lem_145, eq_of_valuation_lem_256 w b heq, h_step_7172, hem, one_pow]
    have hp : aux_sym_7 D w (aux_sym_648 b) = aux_sym_7 D w b := by
      unfold aux_sym_7; rw [eq_of_valuation_lem_256 w b heq, eq_of_valuation_lem_145, hem, h_step_7172]
    rw [hp, ite_eq_left_of_eq_true _ _ (eq_true hnb), ite_eq_left_of_eq_true _ _ (eq_true hnb)]
    exact aux_eq_lem_7162 w _ _ _ hd
  refine ⟨hz2, ?_⟩
  unfold auxDef_5415
  rw [← hz2, hem, h_step_7172, eq_of_valuation_lem_145, eq_of_valuation_lem_420, eq_of_valuation_derivation_lem_60]

end AuxNs5069

theorem AuxNs5069 : auxDef_3769 := by
  intro _ K F _ _ _ _ _ D w δ a ζ hw hap hz hs q
  have : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  refine ⟨AuxNs5069.aux_lem_1210 D a hz hs q, fun hq => ?_⟩
  have hex : ∃ q, aux_sym_644 D w δ (aux_sym_78 a ζ q) := ⟨q, hq⟩
  have key : ∀ q0, aux_sym_644 D w δ (aux_sym_78 a ζ q0) → q0.1 = q.1 →
      aux_sym_2658 D w δ (aux_sym_78 a ζ q0) = aux_sym_2658 D w δ (aux_sym_78 a ζ q) ∧
      auxDef_5415 D w δ (aux_sym_78 a ζ q0) = auxDef_5415 D w δ (aux_sym_78 a ζ q) := by
    intro q0 h0 h1
    obtain ⟨i, s⟩ := q
    obtain ⟨i0, s0⟩ := q0
    simp only at h1
    subst h1
    have hb : aux_sym_9970 D (aux_sym_425 ζ i0 a) := by
      simpa [aux_sym_78, aux_sym_389] using AuxNs5069.aux_lem_1210 D a hz hs (i0, false)
    cases s0 <;> cases s
    · exact ⟨rfl, rfl⟩
    · simp only [aux_sym_78, aux_sym_389] at h0 hq ⊢
      exact AuxNs5069.aux_lem_28390 D w δ _ hb hw hap h0 hq
    · simp only [aux_sym_78, aux_sym_389] at h0 hq ⊢
      obtain ⟨e1, e2⟩ := AuxNs5069.aux_lem_28390 D w δ _ hb hw hap hq h0
      exact ⟨e1.symm, e2.symm⟩
    · exact ⟨rfl, rfl⟩
  have hu := AuxNs5069.aux_lem_392 D w δ a hz hs q hex.choose hq hex.choose_spec
  refine ⟨?_, ?_, fun q' hq' => AuxNs5069.aux_lem_392 D w δ a hz hs q q' hq hq'⟩
  · unfold aux_sym_5675; rw [dite_eq_left_of_eq_true (eq_true hex)]; exact (key _ hex.choose_spec hu).1
  · unfold aux_sym_261; rw [dite_eq_left_of_eq_true (eq_true hex)]; exact (key _ hex.choose_spec hu).2

end aux_sym_5167.aux_sym_4461
