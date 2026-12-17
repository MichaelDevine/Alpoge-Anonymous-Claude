import Proofs.IntermediateField.IntermediateFieldValuationDerivation67

noncomputable section

namespace aux_sym_5167.aux_sym_4461

open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 IntermediateField


namespace AuxNs5711


def mk (r : ℝ) (n : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem aux_sym_10709 {x : Γ} (hx : x ≠ 0) : x = mk (aux_sym_6360 x) (-aux_sym_9748 x) := by
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  simp only [mk, aux_sym_6360, aux_sym_9748, hx, dite_false, WithZero.unzero_coe, neg_neg]
  rfl

theorem aux_eq_lem_3309 {x : Γ} (hx : x ≠ 0) : ∃ r n, x = mk r n := ⟨_, _, aux_sym_10709 hx⟩

theorem aux_eq_lem_14351 (r : ℝ) (n : ℤ) : aux_sym_6360 (mk r n) = r := by
  simp [aux_sym_6360, mk]

theorem aux_lem_11150 (r : ℝ) (n : ℤ) : aux_sym_9748 (mk r n) = -n := by
  simp [aux_sym_9748, mk]

theorem aux_ne_zero_lem_10 (r : ℝ) (n : ℤ) : mk r n ≠ 0 := WithZero.coe_ne_zero

theorem aux_iff_lem_43 {r r' : ℝ} {n n' : ℤ} : mk r n ≤ mk r' n' ↔ r < r' ∨ (r = r' ∧ n ≤ n') := by
  simp only [mk, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  exact Prod.Lex.toLex_le_toLex

theorem aux_iff_lem_9 {r r' : ℝ} {n n' : ℤ} : mk r n < mk r' n' ↔ r < r' ∨ (r = r' ∧ n < n') := by
  simp only [mk, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
  exact Prod.Lex.toLex_lt_toLex

theorem aux_lem_581 (r r' : ℝ) (n n' : ℤ) : mk r n * mk r' n' = mk (r + r') (n + n') := by
  simp only [mk, ← WithZero.coe_mul, ← ofAdd_add]
  rfl

theorem aux_sym_291 : (1 : Γ) = mk 0 0 := rfl

theorem aux_eq_lem_705 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_6360 (x * y) = aux_sym_6360 x + aux_sym_6360 y ∧ aux_sym_9748 (x * y) = aux_sym_9748 x + aux_sym_9748 y := by
  obtain ⟨r, n, rfl⟩ := aux_eq_lem_3309 hx
  obtain ⟨r', n', rfl⟩ := aux_eq_lem_3309 hy
  rw [aux_lem_581]
  refine ⟨by simp [aux_eq_lem_14351], ?_⟩
  simp only [aux_lem_11150]
  ring

theorem aux_lt_lem_1332 {x y : Γ} (hy : y ≠ 0) (h : x = 0 ∨ aux_sym_6360 x < aux_sym_6360 y) : x < y := by
  rcases h with h | h
  · rw [h]; exact zero_lt_iff.mpr hy
  · by_cases hx : x = 0
    · rw [hx]; exact zero_lt_iff.mpr hy
    obtain ⟨r, n, rfl⟩ := aux_eq_lem_3309 hx
    obtain ⟨r', n', rfl⟩ := aux_eq_lem_3309 hy
    simp only [aux_eq_lem_14351] at h
    exact aux_iff_lem_9.mpr (Or.inl h)

theorem aux_iff_lem_58 {x : Γ} (hx : x ≠ 0) (h : aux_sym_6360 x = 0) : x ≤ 1 ↔ 0 ≤ aux_sym_9748 x := by
  obtain ⟨r, n, rfl⟩ := aux_eq_lem_3309 hx
  simp only [aux_eq_lem_14351] at h
  subst h
  rw [aux_sym_291, aux_iff_lem_43, aux_lem_11150]
  simp only [lt_irrefl, false_or, true_and]
  omega



structure AuxStruct10 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w u : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (z : K) : Prop where
  aux_sym_2761 : z ^ 8 = -1
  aux_sym_3958 : aux_sym_9970 D a
  fld_512 : auxDef_1794 K a
  place : aux_sym_9762 K u
  reg : ∀ g, u g ≤ 1 → u (D g) ≤ 1
  del : ∀ g, u (δ g) ≤ u g
  aux_sym_7714 : ∀ g ∈ aux_sym_10853 D δ a (algebraMap K F z), aux_sym_9748 (w g) = aux_sym_9748 (u g) ∧ (w g ≤ 1 → u g ≤ 1)

def AuxStruct121 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (b : Fin 4 → F) : Prop :=
  ∃ i k, b = aux_sym_634 k (aux_sym_425 ζ i a)

def auxDef_5139 {F : Type} [Field F] (w u : Valuation F Γ) (g : F) : Prop :=
  aux_sym_9748 (w g) = aux_sym_9748 (u g) ∧ (u g ≤ 1 → 0 ≤ aux_sym_9748 (w g))

theorem ne_zero_of_list_prod_lem {F : Type} [Field F] (L : List F) (e : Fin L.length → ℤ)
    (h : ∏ i, L.get i ^ e i = 0) : ∃ i, L.get i = 0 ∧ e i ≠ 0 := by
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp h
  refine ⟨i, ?_, ?_⟩
  · by_contra aux_sym_8036
    exact zpow_ne_zero _ aux_sym_8036 hi
  · intro he
    rw [he, zpow_zero] at hi
    exact one_ne_zero hi

theorem prod_eq_of_list_lem_8 {F : Type} [Field F] (L : List F) (i : Fin L.length) :
    ∏ j, L.get j ^ (Pi.single i (1 : ℤ) : Fin L.length → ℤ) j = L.get i := by
  rw [Fintype.prod_eq_single i (fun j hj => by simp [hj])]
  simp

theorem le_of_list_lem_20 {F : Type} [Field F] (L : List F) :
    (∀ x ∈ L, x ∈ auxDef_1897 1 L) ∧ (1 : F) ∈ auxDef_1897 0 L ∧
    (∀ (N M : ℕ) (g h : F), g ∈ auxDef_1897 N L → h ∈ auxDef_1897 M L → g * h ∈ auxDef_1897 (N + M) L) ∧
    (∀ (N : ℕ) (g : F), g ∈ auxDef_1897 N L → g⁻¹ ∈ auxDef_1897 N L) ∧
    (∀ (N M : ℕ) (g : F), N ≤ M → g ∈ auxDef_1897 N L → g ∈ auxDef_1897 M L) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, rfl⟩ := List.get_of_mem hx
    refine ⟨Pi.single i 1, fun j => ?_, (prod_eq_of_list_lem_8 L i).symm⟩
    by_cases hj : j = i <;> simp [hj]
  · exact ⟨0, fun i => by simp, by simp⟩
  · rintro N M g h ⟨e, he, rfl⟩ ⟨f, hf, rfl⟩
    by_cases h0 : (∏ i, L.get i ^ e i) * ∏ i, L.get i ^ f i = 0
    · rw [h0]
      have hex : ∃ i, L.get i = 0 ∧ (e i ≠ 0 ∨ f i ≠ 0) := by
        rcases mul_eq_zero.mp h0 with h1 | h1
        · obtain ⟨i, hi, aux_sym_5070⟩ := ne_zero_of_list_prod_lem L e h1
          exact ⟨i, hi, Or.inl aux_sym_5070⟩
        · obtain ⟨i, hi, aux_sym_5070⟩ := ne_zero_of_list_prod_lem L f h1
          exact ⟨i, hi, Or.inr aux_sym_5070⟩
      obtain ⟨i, hi, aux_sym_5070⟩ := hex
      have h1 : (1 : ℤ) ≤ ((N + M : ℕ) : ℤ) := by
        have hN : (0 : ℤ) ≤ N := Nat.cast_nonneg N
        have hM : (0 : ℤ) ≤ M := Nat.cast_nonneg M
        push_cast
        rcases aux_sym_5070 with aux_sym_5070 | aux_sym_5070
        · have := he i
          have := Int.one_le_abs aux_sym_5070
          linarith
        · have := hf i
          have := Int.one_le_abs aux_sym_5070
          linarith
      refine ⟨Pi.single i 1, fun j => le_trans ?_ h1, ?_⟩
      · by_cases hj : j = i <;> simp [hj]
      · rw [prod_eq_of_list_lem_8, hi]
    · refine ⟨e + f, fun i => ?_, ?_⟩
      · calc |(e + f) i| ≤ |e i| + |f i| := abs_add_le _ _
          _ ≤ N + M := add_le_add (he i) (hf i)
          _ = ((N + M : ℕ) : ℤ) := by push_cast; ring
      · rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Pi.add_apply]
        by_cases hi : L.get i = 0
        · have he0 : e i = 0 := by
            by_contra aux_sym_8036
            apply h0
            exact mul_eq_zero.mpr
              (Or.inl (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, zero_zpow _ aux_sym_8036])))
          have aux_sym_706 : f i = 0 := by
            by_contra aux_sym_8036
            apply h0
            exact mul_eq_zero.mpr
              (Or.inr (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, zero_zpow _ aux_sym_8036])))
          rw [he0, aux_sym_706]
          simp
        · exact (zpow_add₀ hi _ _).symm
  · rintro N g ⟨e, he, rfl⟩
    refine ⟨-e, fun i => by simpa using he i, ?_⟩
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Pi.neg_apply, zpow_neg]
  · rintro N M g hNM ⟨e, he, rfl⟩
    exact ⟨e, fun i => (he i).trans (by exact_mod_cast hNM), rfl⟩

theorem aux_eq_lem_6514 {F : Type} [Field F] (k : Fin 4) :
    ∃ π : Equiv.Perm (Fin 4), ∀ (x : Fin 4 → F) j, aux_sym_634 k x j = x (π j) := by
  fin_cases k
  · exact ⟨1, fun x j => by fin_cases j <;> simp [aux_sym_634]⟩
  · exact ⟨Equiv.swap 0 1 * Equiv.swap 2 3, fun x j => by
      fin_cases j <;> simp [aux_sym_634, Equiv.swap_apply_def]⟩
  · exact ⟨Equiv.swap 0 2 * Equiv.swap 1 3, fun x j => by
      fin_cases j <;> simp [aux_sym_634, aux_sym_648, Equiv.swap_apply_def]⟩
  · exact ⟨Equiv.swap 0 3 * Equiv.swap 1 2, fun x j => by
      fin_cases j <;> simp [aux_sym_634, Equiv.swap_apply_def]⟩

theorem aux_eq_lem_3032 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (i : Fin 3) :
    ∃ (σ : Equiv.Perm (Fin 4)) (e : Fin 4 → ℕ), ∀ j, aux_sym_425 ζ i a j = ζ ^ e j * a (σ j) := by
  fin_cases i
  · exact ⟨1, fun _ => 0, fun j => by fin_cases j <;> simp [aux_sym_425]⟩
  · exact ⟨Equiv.swap 1 2, fun _ => 0, fun j => by
      fin_cases j <;> simp [aux_sym_425, Equiv.swap_apply_def]⟩
  · exact ⟨Equiv.swap 1 3, ![0, 1, 0, 1], fun j => by
      fin_cases j <;> simp [aux_sym_425, Equiv.swap_apply_def]⟩

theorem aux_eq_lem_14435 {F : Type} [Field F] (k k' : Fin 4) (x : Fin 4 → F) :
    ∃ k'', aux_sym_634 k (aux_sym_634 k' x) = aux_sym_634 k'' x := by
  fin_cases k <;> fin_cases k' <;>
  first
  | (refine ⟨0, ?_⟩; funext j; fin_cases j <;> simp [aux_sym_634, aux_sym_648] <;> done)
  | (refine ⟨1, ?_⟩; funext j; fin_cases j <;> simp [aux_sym_634, aux_sym_648] <;> done)
  | (refine ⟨2, ?_⟩; funext j; fin_cases j <;> simp [aux_sym_634, aux_sym_648] <;> done)
  | (refine ⟨3, ?_⟩; funext j; fin_cases j <;> simp [aux_sym_634, aux_sym_648] <;> done)

theorem aux_eq_lem_9189 {F : Type} [Field F] (k : Fin 4) (x : Fin 4 → F)
    (h : x 0 ^ 8 + x 3 ^ 8 = x 1 ^ 8 + x 2 ^ 8) :
    aux_sym_634 k x 0 ^ 8 + aux_sym_634 k x 3 ^ 8 = aux_sym_634 k x 1 ^ 8 + aux_sym_634 k x 2 ^ 8 := by
  fin_cases k <;> simp [aux_sym_634, aux_sym_648] <;>
    first | linear_combination h | linear_combination -h

theorem aux_eq_lem_11313 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (i : Fin 3)
    (hz : ζ ^ 8 = -1) (h : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    aux_sym_425 ζ i a 0 ^ 8 + aux_sym_425 ζ i a 3 ^ 8 = aux_sym_425 ζ i a 1 ^ 8 + aux_sym_425 ζ i a 2 ^ 8 := by
  fin_cases i <;> simp [aux_sym_425]
  · linear_combination h
  · linear_combination h
  · linear_combination h + (a 1 ^ 8 - a 3 ^ 8) * hz

theorem aux_eq_lem_9539 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) :
    AuxStruct121 a ζ a ∧ (∀ q, AuxStruct121 a ζ (aux_sym_78 a ζ q)) ∧ (∀ b k, AuxStruct121 a ζ b → AuxStruct121 a ζ (aux_sym_634 k b)) ∧
    (∀ b, AuxStruct121 a ζ b → ∃ (σ : Equiv.Perm (Fin 4)) (e : Fin 4 → ℕ), ∀ j, b j = ζ ^ e j * a (σ j)) ∧
    (ζ ^ 8 = -1 → a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 → ∀ b, AuxStruct121 a ζ b →
      b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) := by
  refine ⟨⟨0, 0, by funext j; fin_cases j <;> simp [aux_sym_634, aux_sym_425]⟩, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, s⟩
    cases s
    · exact ⟨i, 0, by simp [aux_sym_78, aux_sym_389, aux_sym_634]⟩
    · exact ⟨i, 2, by simp [aux_sym_78, aux_sym_389, aux_sym_634]⟩
  · rintro b k ⟨i, k', rfl⟩
    obtain ⟨k'', h⟩ := aux_eq_lem_14435 k k' (aux_sym_425 ζ i a)
    exact ⟨i, k'', h⟩
  · rintro b ⟨i, k, rfl⟩
    obtain ⟨π, hπ⟩ := aux_eq_lem_6514 (F := F) k
    obtain ⟨σ, e, he⟩ := aux_eq_lem_3032 a ζ i
    exact ⟨σ * π, e ∘ π, fun j => by rw [hπ, he]; rfl⟩
  · rintro hz ha b ⟨i, k, rfl⟩
    exact aux_eq_lem_9189 k _ (aux_eq_lem_11313 a ζ i hz ha)

theorem mem_of_derivation_lem_41 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) :
    (2 : F) ∈ aux_sym_1281 D δ a ζ ∧ (∀ j, a j ∈ aux_sym_1281 D δ a ζ) ∧ (∀ p q, aux_sym_68 D a p q ∈ aux_sym_1281 D δ a ζ) ∧
    ∀ b, AuxStruct121 a ζ b → aux_sym_246 b ∈ aux_sym_1281 D δ a ζ ∧ aux_sym_2142 D δ b ∈ aux_sym_1281 D δ a ζ ∧
      aux_decl_519 D δ b ∈ aux_sym_1281 D δ a ζ ∧ auxDef_6083 D δ b ∈ aux_sym_1281 D δ a ζ ∧
      auxDef_6083 D δ ![b 0, b 2, b 1, b 3] ∈ aux_sym_1281 D δ a ζ ∧ ∀ m, aux_sym_3 D δ b m ∈ aux_sym_1281 D δ a ζ := by
  refine ⟨by simp [aux_sym_1281], fun j => ?_, fun p q => ?_, fun b hb => ?_⟩
  · simp only [aux_sym_1281, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_ofFn]
    exact Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))
  · simp only [aux_sym_1281, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_ofFn]
    exact Or.inl (Or.inr ⟨p, List.mem_finRange p, q, rfl⟩)
  · obtain ⟨i, k, rfl⟩ := hb
    simp only [aux_sym_1281, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_ofFn]
    refine ⟨?_, ?_, ?_, ?_, ?_, fun m => ?_⟩ <;>
      exact Or.inr ⟨i, List.mem_finRange i, k, List.mem_finRange k, by simp⟩

theorem le_of_valuation_derivation_lem_21 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Valuation F Γ) (b : Fin 4 → F) (reg : ∀ g, u g ≤ 1 → u (D g) ≤ 1) (i j : Fin 4)
    (hij : u (b j) ≤ u (b i)) : u (aux_sym_68 D b i j) ≤ u (b i) ^ 2 := by
  by_cases hi : b i = 0
  · have hj : b j = 0 := by
      rw [hi, Valuation.map_zero] at hij
      exact (Valuation.zero_iff u).mp (le_antisymm hij zero_le)
    simp [aux_sym_68, hi, hj]
  · obtain ⟨q, hq⟩ : ∃ q, b j = q * b i := ⟨b j / b i, (div_mul_cancel₀ _ hi).symm⟩
    have hui : u (b i) ≠ 0 := (Valuation.ne_zero_iff u).mpr hi
    have aux_sym_1386 : u q ≤ 1 := by
      have h1 : u q * u (b i) ≤ u (b i) := by rw [← Valuation.map_mul, ← hq]; exact hij
      calc u q = u q * u (b i) * (u (b i))⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hui, mul_one]
        _ ≤ u (b i) * (u (b i))⁻¹ := mul_le_mul' h1 le_rfl
        _ = 1 := mul_inv_cancel₀ hui
    have aux_sym_7039 : aux_sym_68 D b i j = b i ^ 2 * D q := by
      simp only [aux_sym_68, hq, Derivation.leibniz, smul_eq_mul]
      ring
    rw [aux_sym_7039, Valuation.map_mul, Valuation.map_pow]
    calc u (b i) ^ 2 * u (D q) ≤ u (b i) ^ 2 * 1 := mul_le_mul' le_rfl (reg q aux_sym_1386)
      _ = u (b i) ^ 2 := mul_one _

theorem le_of_valuation_derivation_lem_358 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Valuation F Γ) (b : Fin 4 → F) (μ : Γ) (reg : ∀ g, u g ≤ 1 → u (D g) ≤ 1)
    (hb : ∀ j, u (b j) ≤ μ) (i j : Fin 4) : u (aux_sym_68 D b i j) ≤ μ ^ 2 := by
  rcases le_total (u (b j)) (u (b i)) with h | h
  · exact (le_of_valuation_derivation_lem_21 D u b reg i j h).trans (pow_le_pow_left' (hb i) 2)
  · have hs : aux_sym_68 D b i j = -aux_sym_68 D b j i := by simp only [aux_sym_68]; ring
    rw [hs, Valuation.map_neg]
    exact (le_of_valuation_derivation_lem_21 D u b reg j i h).trans               (pow_le_pow_left' (hb j) 2)

theorem eq_of_derivation_lem_609 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b c : Fin 4 → F) (k : Fin 4) :
    aux_sym_14 D b c k = c (k.succAbove 2) * aux_sym_68 D b (k.succAbove 0) (k.succAbove 1)
      - c (k.succAbove 1) * aux_sym_68 D b (k.succAbove 0) (k.succAbove 2)
      + c (k.succAbove 0) * aux_sym_68 D b (k.succAbove 1) (k.succAbove 2) := by
  simp only [aux_sym_14, Matrix.det_fin_three, aux_sym_68, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem le_of_valuation_derivation_lem_65 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (μ : Γ)
    (reg : ∀ g, u g ≤ 1 → u (D g) ≤ 1) (del : ∀ g, u (δ g) ≤ u g) (hb : ∀ j, u (b j) ≤ μ) :
    (∀ i j, u (aux_sym_68 D b i j) ≤ μ ^ 2) ∧ (∀ k, u (aux_sym_14 D b (δ ∘ b) k) ≤ μ ^ 3) ∧
    u (aux_sym_246 b) ≤ μ ^ 8 := by
  have aux_sym_7039 := le_of_valuation_derivation_lem_358 D u b μ reg hb
  refine ⟨aux_sym_7039, fun k => ?_, ?_⟩
  · have ht : ∀ r p q, u (δ (b r) * aux_sym_68 D b p q) ≤ μ ^ 3 := by
      intro r p q
      rw [Valuation.map_mul]
      calc u (δ (b r)) * u (aux_sym_68 D b p q) ≤ μ * μ ^ 2 :=
            mul_le_mul' ((del _).trans (hb r)) (aux_sym_7039 p q)
        _ = μ ^ 3 := (pow_succ' μ 2).symm
    rw [eq_of_derivation_lem_609]
    simp only [Function.comp_apply]
    exact Valuation.map_add_le u (Valuation.map_sub_le u (ht _ _ _) (ht _ _ _)) (ht _ _ _)
  · simp only [aux_sym_246]
    refine Valuation.map_sub_le u ?_ ?_ <;> rw [Valuation.map_pow] <;>
      exact pow_le_pow_left' (hb _) 8

theorem le_of_valuation_lem_241 {F : Type} [Field F] (u : Valuation F Γ) {x c n : F} (hc : c ≠ 0)
    (hx : x * c = n) (hn : u n ≤ u c) : u x ≤ 1 := by
  have hpos : 0 < u c := zero_lt_iff.mpr ((Valuation.ne_zero_iff u).mpr hc)
  refine le_of_mul_le_mul_right (a := u c) ?_ hpos
  rw [← Valuation.map_mul, hx, one_mul]
  exact hn

theorem le_of_valuation_lem_354 {F : Type} [Field F] (u : Valuation F Γ) {x y : F} {s t : Γ}
    (hx : u x ≤ s) (hy : u y ≤ t) : u (x * y) ≤ s * t := by
  rw [Valuation.map_mul]
  exact mul_le_mul' hx hy

theorem le_of_valuation_lem_311 {F : Type} [Field F] (u : Valuation F Γ) {x : F} {s : Γ}
    (hx : u x ≤ s) (n : ℕ) : u (x ^ n) ≤ s ^ n := by
  rw [Valuation.map_pow]
  exact pow_le_pow_left' hx n

theorem le_of_valuation_derivation_lem_22 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (μ : Γ) (h2 : u 2 = 1)
    (hm : ∀ k, u (aux_sym_14 D b (δ ∘ b) k) ≤ μ ^ 3) (k : Fin 4) : u (aux_sym_3 D δ b k) ≤ μ ^ 3 := by
  have h4 : u 4 = 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, Valuation.map_mul, h2, one_mul]
  unfold aux_sym_3
  rw [Valuation.map_mul, h4, one_mul]
  exact hm k

theorem le_of_valuation_derivation_lem_408 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (μ : Γ)
    (reg : ∀ g, u g ≤ 1 → u (D g) ≤ 1) (del : ∀ g, u (δ g) ≤ u g) (h2 : u 2 = 1)
    (hb : ∀ j, u (b j) ≤ μ) (aux_sym_8036 : ∀ j, b j ≠ 0) :
    (u (b 0) = μ → u (aux_decl_519 D δ b * b 0) ≤ 1) ∧ (u (b 2) = μ → u (auxDef_6083 D δ b * b 2) ≤ 1) ∧
    ((∀ j, u (b j) = μ) → u (aux_sym_2142 D δ b) ≤ 1) := by
  obtain ⟨aux_sym_7039, aux_sym_2099, hbe⟩ := le_of_valuation_derivation_lem_65 D u δ b μ reg del hb
  have hmi := le_of_valuation_derivation_lem_22 D u δ b μ h2 aux_sym_2099
  have hb1 : ∀ j, u (b j) ≤ μ ^ 1 := fun j => (pow_one μ).symm ▸ hb j
  refine ⟨fun h0 => ?_, fun h0 => ?_, fun aux_sym_3246 => ?_⟩
  · refine le_of_valuation_lem_241 u (c := b 0 ^ 6) (pow_ne_zero _ (aux_sym_8036 0)) (n := aux_sym_3 D δ b 0 ^ 2 +
      b 1 * b 2 * aux_sym_68 D b 1 3 * aux_sym_68 D b 2 3) ?_ ?_
    · have := aux_sym_8036 0
      unfold aux_decl_519
      field_simp
    · rw [Valuation.map_pow, h0]
      refine Valuation.map_add_le u ?_ ?_
      · have := le_of_valuation_lem_311 u (hmi 0) 2
        rwa [← pow_mul] at this
      · have := le_of_valuation_lem_354 u (le_of_valuation_lem_354 u (le_of_valuation_lem_354 u (hb1 1) (hb1 2))
          (aux_sym_7039 1 3)) (aux_sym_7039 2 3)
        rwa [← pow_add, ← pow_add, ← pow_add] at this
  · refine le_of_valuation_lem_241 u (c := b 2 ^ 13) (pow_ne_zero _ (aux_sym_8036 2)) (n := b 0 ^ 7 *
      aux_sym_3 D δ b 2 ^ 2 + aux_sym_68 D b 1 3 * (b 2 ^ 8 * b 3 * aux_sym_68 D b 0 1 + aux_sym_246 b * b 0 * aux_sym_68 D b 1 3))
      ?_ ?_
    · have := aux_sym_8036 2
      unfold auxDef_6083
      field_simp
    · rw [Valuation.map_pow, h0]
      refine Valuation.map_add_le u ?_ ?_
      · have aux_sym_10106 := le_of_valuation_lem_311 u (hmi 2) 2
        rw [← pow_mul] at aux_sym_10106
        have := le_of_valuation_lem_354 u (le_of_valuation_lem_311 u (hb 0) 7) aux_sym_10106
        rwa [← pow_add] at this
      · have hA := le_of_valuation_lem_354 u (le_of_valuation_lem_354 u (le_of_valuation_lem_311 u (hb 2) 8) (hb1 3))
          (aux_sym_7039 0 1)
        have hB := le_of_valuation_lem_354 u (le_of_valuation_lem_354 u hbe (hb1 0)) (aux_sym_7039 1 3)
        rw [← pow_add, ← pow_add] at hA hB
        have := le_of_valuation_lem_354 u (aux_sym_7039 1 3) (Valuation.map_add_le u hA hB)
        rwa [← pow_add] at this
  · by_cases hz : aux_sym_246 b = 0
    · unfold aux_sym_2142
      rw [hz, zero_mul, zero_mul, zero_div, Valuation.map_zero]
      exact zero_le
    have h_step_41701 : (2 : F) ≠ 0 := by
      intro h
      rw [h, Valuation.map_zero] at h2
      exact zero_ne_one h2
    have hμ : μ ≠ 0 := by
      rw [← aux_sym_3246 1]
      exact (Valuation.ne_zero_iff u).mpr (aux_sym_8036 1)
    have aux_sym_6910 : u (lam D b) ≤ 1 := by
      refine le_of_valuation_lem_241 u (c := b 1 * b 3) (mul_ne_zero (aux_sym_8036 1) (aux_sym_8036 3)) (n := aux_sym_68 D b 3 1)
        ?_ ?_
      · have := aux_sym_8036 1
        have := aux_sym_8036 3
        unfold lam
        field_simp
      · rw [Valuation.map_mul, aux_sym_3246 1, aux_sym_3246 3, ← pow_two]
        exact aux_sym_7039 3 1
    have hg : u (aux_sym_246 b / b 3 ^ 8) ≤ 1 := by
      refine le_of_valuation_lem_241 u (c := b 3 ^ 8) (pow_ne_zero _ (aux_sym_8036 3)) (n := aux_sym_246 b) ?_ ?_
      · have := aux_sym_8036 3
        field_simp
      · rw [Valuation.map_pow, aux_sym_3246 3]
        exact hbe
    have hh : u (b 1 / b 3) ≤ 1 := by
      rw [Valuation.map_div, aux_sym_3246 1, aux_sym_3246 3, div_self hμ]
    have hN : u (δ (aux_sym_246 b / b 3 ^ 8) * D (b 1 / b 3) - δ (b 1 / b 3) * D (aux_sym_246 b / b 3 ^ 8))
        ≤ 1 := by
      refine le_trans (Valuation.map_sub u _ _) (max_le ?_ ?_)
      · rw [Valuation.map_mul]
        exact mul_le_one' (le_trans (del _) hg) (reg _ hh)
      · rw [Valuation.map_mul]
        exact mul_le_one' (le_trans (del _) hh) (reg _ hg)
    refine le_of_valuation_lem_241 u (c := 2 * b 1 ^ 5) (mul_ne_zero h_step_41701 (pow_ne_zero _ (aux_sym_8036 1)))
      (n := lam D b * (δ (aux_sym_246 b / b 3 ^ 8) * D (b 1 / b 3) -
        δ (b 1 / b 3) * D (aux_sym_246 b / b 3 ^ 8)) * b 3 ^ 5) ?_ ?_
    · have := aux_sym_8036 1
      have := aux_sym_8036 3
      unfold aux_sym_2142 symbol
      generalize δ (aux_sym_246 b / b 3 ^ 8) * D (b 1 / b 3) - δ (b 1 / b 3) * D (aux_sym_246 b / b 3 ^ 8) = N
      field_simp
    · rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow,
        Valuation.map_pow, h2, aux_sym_3246 1, aux_sym_3246 3, one_mul]
      calc u (lam D b) * u _ * μ ^ 5 ≤ 1 * 1 * μ ^ 5 :=
            mul_le_mul' (mul_le_mul' aux_sym_6910 hN) le_rfl
        _ = μ ^ 5 := by rw [one_mul, one_mul]

theorem aux_eq_lem_6374 (r : ℝ) (n : ℤ) (k : ℕ) : mk r n ^ k = mk (k * r) (k * n) := by
  induction k with
  | zero => rw [pow_zero, aux_sym_291]; simp
  | succ k ih =>
    rw [pow_succ, ih, aux_lem_581]
    push_cast
    congr 1 <;> ring

theorem aux_eq_lem_3422 {x : Γ} (h : x ^ 8 = 1) : x = 1 := by
  have hx : x ≠ 0 := by
    rintro rfl
    simp at h
  obtain ⟨r, n, rfl⟩ := aux_eq_lem_3309 hx
  rw [aux_eq_lem_6374, aux_sym_291] at h
  have h1 := congrArg aux_sym_6360 h
  have h2 := congrArg aux_sym_9748 h
  simp only [aux_eq_lem_14351, aux_lem_11150] at h1 h2
  push_cast at h1 h2
  have hr : r = 0 := by linarith
  have hn : n = 0 := by omega
  rw [hr, hn, aux_sym_291]

theorem eq_of_valuation_lem_133 {F : Type} [Field F] (v : Valuation F Γ) {ζ : F} (hz : ζ ^ 8 = -1) :
    v ζ = 1 := by
  apply aux_eq_lem_3422
  rw [← map_pow, hz, Valuation.map_neg, map_one]

theorem eq_of_valuation_lem_482 {F : Type} [Field F] (v : Valuation F Γ) {ζ : F} (hz : v ζ = 1)
    {a b : Fin 4 → F} {σ : Equiv.Perm (Fin 4)} {e : Fin 4 → ℕ}
    (he : ∀ j, b j = ζ ^ e j * a (σ j)) (j : Fin 4) : v (b j) = v (a (σ j)) := by
  rw [he, map_mul, map_pow, hz, one_pow, one_mul]

theorem eq_of_valuation_lem_40 {F : Type} [Field F] (v : Valuation F Γ) {a b : Fin 4 → F}
    (σ : Equiv.Perm (Fin 4)) (aux_sym_6589 : ∀ j, v (b j) = v (a (σ j))) : aux_sym_4 v b = aux_sym_4 v a := by
  unfold aux_sym_4
  apply le_antisymm
  · refine Finset.sup_le fun j _ => ?_
    rw [aux_sym_6589]
    exact Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ _)
  · refine Finset.sup_le fun j _ => ?_
    have := Finset.le_sup (f := fun i => v (b i)) (Finset.mem_univ (σ.symm j))
    simpa [aux_sym_6589] using this

theorem mem_of_derivation_lem_43 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) {x y : F} (hx : x ∈ aux_sym_1281 D δ a ζ)
    (hy : y ∈ aux_sym_1281 D δ a ζ) : x / y ∈ aux_sym_10853 D δ a ζ ∧ x * y ∈ aux_sym_10853 D δ a ζ := by
  obtain ⟨h1, -, hmul, hinv, hmono⟩ := le_of_list_lem_20 (aux_sym_1281 D δ a ζ)
  refine ⟨?_, ?_⟩
  · rw [div_eq_mul_inv]
    exact hmono 2 200 _ (by norm_num) (hmul 1 1 _ _ (h1 x hx) (hinv 1 _ (h1 y hy)))
  · exact hmono 2 200 _ (by norm_num) (hmul 1 1 _ _ (h1 x hx) (h1 y hy))

theorem iff_of_valuation_lem_25 {F : Type} [Field F] (v : Valuation F Γ) {x y : F} (hy : y ≠ 0) :
    v (x / y) ≤ 1 ↔ v x ≤ v y := by
  have hvy : v y ≠ 0 := (Valuation.ne_zero_iff v).mpr hy
  rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.mpr hvy)]

theorem ne_zero_of_valuation_derivation_lem_12 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w u : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (z : K)
    (h : AuxStruct10 D w u δ a z) (b : Fin 4 → F) (hb : AuxStruct121 a (algebraMap K F z) b) :
    (∀ j, b j ≠ 0) ∧ b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 ∧ aux_sym_4 w b = aux_sym_4 w a ∧
    aux_sym_4 u b = aux_sym_4 u a ∧ aux_sym_4 u a ≠ 0 ∧ (∀ j j', w (b j) ≤ w (b j') → u (b j) ≤ u (b j')) ∧
    (∀ j j', j ≠ j' → max (u (b j)) (u (b j')) = aux_sym_4 u a) ∧ u 2 = 1 ∧ aux_sym_9748 (w 4) = 0 ∧ w 4 ≠ 0 := by
  set ζ := algebraMap K F z with h_step_35449
  have h_step_40277 : ζ ^ 8 = -1 := by rw [h_step_35449, ← map_pow, h.aux_sym_2761, map_neg, map_one]
  obtain ⟨-, -, -, h_step_3546, h_step_19103⟩ := aux_eq_lem_9539 a ζ
  obtain ⟨σ, e, he⟩ := h_step_3546 b hb
  have aux_sym_4691 : ζ ≠ 0 := by
    intro h0
    rw [h0] at h_step_40277
    norm_num at h_step_40277
  have hw := eq_of_valuation_lem_482 w (eq_of_valuation_lem_133 w h_step_40277) he
  have hu := eq_of_valuation_lem_482 u (eq_of_valuation_lem_133 u h_step_40277) he
  obtain ⟨h2g, h_step_30175, -, -⟩ := mem_of_derivation_lem_41 D δ a ζ
  have hK : ∀ c : K, c ≠ 0 → algebraMap K F c ≠ 0 := fun c hc =>
    (map_ne_zero_iff _ (algebraMap K F).injective).mpr hc
  have h4 : (4 : F) ≠ 0 := by
    have := hK 4 (by norm_num)
    rwa [map_ofNat] at this
  have aux_sym_3753 : ∀ c : K, c ≠ 0 → u (algebraMap K F c) = 1 := by
    intro c hc
    have aux_sym_8036 : u (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff u).mpr (hK c hc)
    rw [aux_sym_10709 aux_sym_8036, h.place.1, h.place.2 c, neg_zero, aux_sym_291]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [he j]
    exact mul_ne_zero (pow_ne_zero _ aux_sym_4691) (h.aux_sym_3958.ne _)
  · exact h_step_19103 h_step_40277 h.aux_sym_3958.eq b hb
  · exact eq_of_valuation_lem_40 w σ hw
  · exact eq_of_valuation_lem_40 u σ hu
  · intro h0
    have hle : u (a 0) ≤ aux_sym_4 u a := Finset.le_sup (f := fun i => u (a i)) (Finset.mem_univ 0)
    rw [h0, le_zero_iff, Valuation.zero_iff] at hle
    exact h.aux_sym_3958.ne 0 hle
  · intro j j' h_step_34372
    rw [hw, hw] at h_step_34372
    rw [hu, hu]
    have aux_sym_8036 := h.aux_sym_3958.ne (σ j')
    have hmem := (mem_of_derivation_lem_43 D δ a ζ (h_step_30175 (σ j)) (h_step_30175 (σ j'))).1
    have hs := (h.aux_sym_7714 _ hmem).2 ((iff_of_valuation_lem_25 w aux_sym_8036).mpr h_step_34372)
    exact (iff_of_valuation_lem_25 u aux_sym_8036).mp hs
  · intro j j' h_step_34372
    rw [hu, hu]
    exact h.fld_512 u h.place (σ j) (σ j') (σ.injective.ne h_step_34372)
  · have := aux_sym_3753 2 two_ne_zero
    rwa [map_ofNat] at this
  · have hmem : (4 : F) ∈ aux_sym_10853 D δ a ζ := by
      rw [show (4 : F) = 2 * 2 by norm_num]
      exact (mem_of_derivation_lem_43 D δ a ζ h2g h2g).2
    rw [(h.aux_sym_7714 4 hmem).1]
    have := aux_sym_3753 4 (by norm_num)
    rw [map_ofNat] at this
    rw [this, aux_sym_291, aux_lem_11150, neg_zero]
  · exact (Valuation.ne_zero_iff w).mpr h4

theorem alg_hom_eq_of_valuation_lem_21 {K F : Type} [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
    {z : K} (hz : z ^ 8 = -1) : v (algebraMap K F z) = 1 := by
  have h_step_21241 : v (algebraMap K F z) ^ 8 = 1 := by
    rw [← map_pow, ← map_pow, hz, map_neg, map_one, Valuation.map_neg, Valuation.map_one]
  rcases lt_trichotomy (v (algebraMap K F z)) 1 with h | h | h
  · exact absurd h_step_21241 (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
  · exact h
  · exact absurd h_step_21241 (ne_of_gt (one_lt_pow₀ h (by norm_num)))

theorem alg_hom_eq_of_derivation_lem_30 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (z : K) (n : ℕ) (x : F) : D (algebraMap K F z ^ n * x) = algebraMap K F z ^ n * D x := by
  rw [← map_pow, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero,
    smul_eq_mul]

theorem mem_of_list_lem_50 {F : Type} [Field F] (L : List F) (N : ℕ) (g : F)
    (hg : g ∈ auxDef_1897 N L) : ∀ k : ℕ, g ^ k ∈ auxDef_1897 (k * N) L
  | 0 => by simpa using (le_of_list_lem_20 L).2.1
  | k + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact (le_of_list_lem_20 L).2.2.1 _ _ _ _ (mem_of_list_lem_50 L N g hg k) hg

theorem of_valuation_lem_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (w u : Valuation F Γ) (T : Set F) (hP : aux_sym_9762 K u)
    (hs : ∀ g ∈ T, aux_sym_9748 (w g) = aux_sym_9748 (u g) ∧ (w g ≤ 1 → u g ≤ 1)) {g c : F} (hg : g ∈ T)
    (hw : w c = 1) (hu : u c = 1) : auxDef_5139 w u (g * c) := by
  simp only [auxDef_5139, map_mul, hw, hu, mul_one]
  refine ⟨(hs g hg).1, fun h1 => ?_⟩
  by_cases h0 : u g = 0
  · have : g = 0 := (Valuation.zero_iff u).mp h0
    rw [this, map_zero]
    simp [aux_sym_9748]
  · rw [(hs g hg).1]
    exact (aux_iff_lem_58 h0 (hP.1 g)).mp h1

theorem of_valuation_derivation_lem_13 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w u : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (z : K)
    (h : AuxStruct10 D w u δ a z) (b : Fin 4 → F) (hb : AuxStruct121 a (algebraMap K F z) b) :
    (∀ j j', auxDef_5139 w u (b j / b j')) ∧ (∀ p q j, auxDef_5139 w u (aux_sym_68 D b p q / b j ^ 2)) ∧
    (∀ j, auxDef_5139 w u (aux_sym_246 b / b j ^ 8)) ∧ (∀ m j, auxDef_5139 w u (aux_sym_3 D δ b m / b j ^ 3)) ∧
    (∀ j, auxDef_5139 w u (aux_decl_519 D δ b * b j)) ∧ (∀ j, auxDef_5139 w u (auxDef_6083 D δ b * b j)) ∧
    (∀ j, auxDef_5139 w u (auxDef_6083 D δ ![b 0, b 2, b 1, b 3] * b j)) ∧ auxDef_5139 w u (aux_sym_2142 D δ b) := by
  set ζ := algebraMap K F z with hζ
  obtain ⟨σ, e, he⟩ := (aux_eq_lem_9539 a ζ).2.2.2.1 b hb
  have hC := mem_of_derivation_lem_41 D δ a ζ
  have hA := le_of_list_lem_20 (aux_sym_1281 D δ a ζ)
  have g1 : ∀ x, x ∈ aux_sym_1281 D δ a ζ → x ∈ auxDef_1897 1 (aux_sym_1281 D δ a ζ) := hA.1
  have fin : ∀ N g, N ≤ 200 → g ∈ auxDef_1897 N (aux_sym_1281 D δ a ζ) → g ∈ aux_sym_10853 D δ a ζ :=
    fun N g hN hg => hA.2.2.2.2 N 200 g hN hg
  have S : ∀ g c, g ∈ aux_sym_10853 D δ a ζ → w c = 1 → u c = 1 → auxDef_5139 w u (g * c) :=
    fun g c hg hw hu => of_valuation_lem_4 w u _ h.place h.aux_sym_7714 hg hw hu
  have hr : ∀ v : Valuation F Γ, v ζ = 1 := fun v => alg_hom_eq_of_valuation_lem_21 v h.aux_sym_2761
  have hDz : ∀ (n : ℕ) (x : F), D (ζ ^ n * x) = ζ ^ n * D x := fun n x => alg_hom_eq_of_derivation_lem_30 D z n x
  have mul := hA.2.2.1
  have inv := hA.2.2.2.1
  have aux_sym_9569 := mem_of_list_lem_50 (aux_sym_1281 D δ a ζ)
  have ga : ∀ j, a j ∈ auxDef_1897 1 (aux_sym_1281 D δ a ζ) := fun j => g1 _ (hC.2.1 j)
  have hc := hC.2.2.2 b hb
  refine ⟨fun j j' => ?_, fun p q j => ?_, fun j => ?_, fun m j => ?_, fun j => ?_, fun j => ?_,
    fun j => ?_, ?_⟩
  · have : b j / b j' = (a (σ j) * (a (σ j'))⁻¹) * (ζ ^ e j * (ζ ^ e j')⁻¹) := by
      simp only [he]; ring
    rw [this]
    exact S _ _ (fin _ _ (by norm_num) (mul _ _ _ _ (ga _) (inv _ _ (ga _))))
      (by simp [hr]) (by simp [hr])
  · have : aux_sym_68 D b p q / b j ^ 2 =
        (aux_sym_68 D a (σ p) (σ q) * (a (σ j) ^ 2)⁻¹) * (ζ ^ e p * ζ ^ e q * ((ζ ^ e j) ^ 2)⁻¹) := by
      simp only [aux_sym_68, he, hDz]; ring
    rw [this]
    exact S _ _ (fin _ _ (by norm_num) (mul _ _ _ _ (g1 _ (hC.2.2.1 _ _))
      (inv _ _ (aux_sym_9569 1 _ (ga _) 2)))) (by simp [hr]) (by simp [hr])
  · have : aux_sym_246 b / b j ^ 8 = (aux_sym_246 b * (a (σ j) ^ 8)⁻¹) * ((ζ ^ e j) ^ 8)⁻¹ := by
      rw [he j]; ring
    rw [this]
    exact S _ _ (fin _ _ (by norm_num) (mul _ _ _ _ (g1 _ hc.1)
      (inv _ _ (aux_sym_9569 1 _ (ga _) 8)))) (by simp [hr]) (by simp [hr])
  · have : aux_sym_3 D δ b m / b j ^ 3 = (aux_sym_3 D δ b m * (a (σ j) ^ 3)⁻¹) * ((ζ ^ e j) ^ 3)⁻¹ := by
      rw [he j]; ring
    rw [this]
    exact S _ _ (fin _ _ (by norm_num) (mul _ _ _ _ (g1 _ (hc.2.2.2.2.2 m))
      (inv _ _ (aux_sym_9569 1 _ (ga _) 3)))) (by simp [hr]) (by simp [hr])
  · have : aux_decl_519 D δ b * b j = (aux_decl_519 D δ b * a (σ j)) * ζ ^ e j := by rw [he j]; ring
    rw [this]
    exact S _ _ (fin _ _ (by norm_num) (mul _ _ _ _ (g1 _ hc.2.2.1)         (ga _)))
      (by simp [hr]) (by simp [hr])
  · have : auxDef_6083 D δ b * b j = (auxDef_6083 D δ b * a (σ j)) * ζ ^ e j := by rw [he j]; ring
    rw [this]
    exact S _ _ (fin _ _ (by norm_num) (mul _ _ _ _ (g1 _ hc.2.2.2.1)       (ga _)))
      (by simp [hr]) (by simp [hr])
  · have : auxDef_6083 D δ ![b 0, b 2, b 1, b 3] * b j =
        (auxDef_6083 D δ ![b 0, b 2, b 1, b 3] * a (σ j)) * ζ ^ e j := by rw [he j]; ring
    rw [this]
    exact S _ _ (fin _ _ (by norm_num) (mul _ _ _ _ (g1 _ hc.2.2.2.2.1) (ga _)))
      (by simp [hr]) (by simp [hr])
  · rw [← mul_one (aux_sym_2142 D δ b)]
    exact S _ _ (fin _ _ (by norm_num) (g1 _ hc.2.1)) (by simp) (by simp)

theorem le_of_valuation_derivation_lem_280 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w u : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (z : K)
    (h : AuxStruct10 D w u δ a z) (b : Fin 4 → F) (hb : AuxStruct121 a (algebraMap K F z) b) :
    ∃ aux_sym_5270, w (b aux_sym_5270) = aux_sym_4 w b ∧ u (b aux_sym_5270) = aux_sym_4 u a ∧ ∀ j, u (b j) ≤ aux_sym_4 u a := by
  obtain ⟨_, _, _, hu, _, h_step_26621, _⟩ := ne_zero_of_valuation_derivation_lem_12 D w u δ a z h b hb
  obtain ⟨aux_sym_5270, -, aux_sym_6142⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (b i))
  have hle : ∀ j, u (b j) ≤ aux_sym_4 u a := fun j => by
    rw [← hu]
    exact Finset.le_sup (f := fun i => u (b i)) (Finset.mem_univ j)
  refine ⟨aux_sym_5270, aux_sym_6142.symm, le_antisymm (hle aux_sym_5270) ?_, hle⟩
  rw [← hu]
  show Finset.univ.sup (fun i => u (b i)) ≤ u (b aux_sym_5270)
  refine Finset.sup_le fun j _ => h_step_26621 j aux_sym_5270 ?_
  exact le_of_le_of_eq (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ j)) aux_sym_6142

theorem le_of_valuation_lem_126 {F : Type} [Field F] (w u : Valuation F Γ) (b : Fin 4 → F) (μ : Γ)
    (aux_sym_5270 : Fin 4) (n : ℕ) (g : F) (hw : w (b aux_sym_5270) = aux_sym_4 w b) (hu : u (b aux_sym_5270) = μ) (hμ : μ ≠ 0)
    (hg : u g ≤ μ ^ n) (hs : auxDef_5139 w u (g / b aux_sym_5270 ^ n)) : 0 ≤ aux_sym_9748 (w g / aux_sym_4 w b ^ n) := by
  rw [← hw, ← Valuation.map_pow, ← Valuation.map_div]
  refine hs.2 ?_
  rw [Valuation.map_div, Valuation.map_pow, hu]
  exact (div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero n hμ))).mpr hg

theorem ne_zero_of_valuation_derivation_lem_29 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w u : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (z : K)
    (h : AuxStruct10 D w u δ a z) (b : Fin 4 → F) (hb : AuxStruct121 a (algebraMap K F z) b) :
    0 ≤ aux_sym_9748 (aux_sym_2 D w b) ∧ aux_sym_9748 (aux_sym w b) = 0 ∧ aux_sym w b ≠ 0 ∧ 0 ≤ aux_sym_9748 (aux_sym_6 D w b) ∧
    0 ≤ aux_sym_9748 (aux_sym_5 w b) ∧ 0 ≤ aux_sym_9748 (aux_sym_2030 D w b) := by
  obtain ⟨aux_sym_8036, _, _, _, hμ, h_step_26621, hmax, _⟩ := ne_zero_of_valuation_derivation_lem_12 D w u δ a z h b hb
  obtain ⟨aux_sym_8683, aux_sym_7039, hbe, _⟩ := of_valuation_derivation_lem_13 D w u δ a z h b hb
  obtain ⟨aux_sym_5270, hw, hu, hle⟩ := le_of_valuation_derivation_lem_280 D w u δ a z h b hb
  obtain ⟨aux_sym_8433, -, h_step_40315⟩ := le_of_valuation_derivation_lem_65 D u δ b (aux_sym_4 u a) h.reg h.del hle
  have hP : ∀ p q, 0 ≤ aux_sym_9748 (w (aux_sym_68 D b p q) / aux_sym_4 w b ^ 2) := fun p q =>
    le_of_valuation_lem_126 w u b _ aux_sym_5270 2 _ hw hu hμ (aux_sym_8433 p q) (aux_sym_7039 p q aux_sym_5270)
  have hem : ∃ j, w (b j) = max (w (b 0)) (w (b 1)) ∧ u (b j) = aux_sym_4 u a := by
    rcases le_total (w (b 0)) (w (b 1)) with aux_sym_3145 | h_step_42554
    · refine ⟨1, (max_eq_right aux_sym_3145).symm, ?_⟩
      have := hmax 0 1 (by decide)
      rwa [max_eq_right (h_step_26621 0 1 aux_sym_3145)] at this
    · refine ⟨0, (max_eq_left h_step_42554).symm, ?_⟩
      have := hmax 0 1 (by decide)
      rwa [max_eq_left (h_step_26621 1 0 h_step_42554)] at this
  obtain ⟨j, hj, h_step_32457⟩ := hem
  have h_step_3203 : aux_sym w b = w (b j / b aux_sym_5270) := by
    show max (w (b 0)) (w (b 1)) / aux_sym_4 w b = _
    rw [Valuation.map_div, hw, hj]
  refine ⟨?_, ?_, ?_, ?_, le_of_valuation_lem_126 w u b _ aux_sym_5270 8 _ hw hu hμ h_step_40315 (hbe aux_sym_5270), hP 0 1⟩
  · obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2))
    show 0 ≤ aux_sym_9748 ((Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2)) / aux_sym_4 w b ^ 2)
    rw [hq]
    exact hP q.1 q.2
  · rw [h_step_3203, (aux_sym_8683 j aux_sym_5270).1, Valuation.map_div, h_step_32457, hu, div_self hμ, aux_sym_291, aux_lem_11150, neg_zero]
  · rw [h_step_3203]
    exact (Valuation.ne_zero_iff w).mpr (div_ne_zero (aux_sym_8036 j) (aux_sym_8036 aux_sym_5270))
  · show 0 ≤ aux_sym_9748 (max (w (aux_sym_68 D b 0 1)) (w (aux_sym_68 D b 2 3)) / aux_sym_4 w b ^ 2)
    rcases max_choice (w (aux_sym_68 D b 0 1)) (w (aux_sym_68 D b 2 3)) with hm | hm <;> rw [hm]
    · exact hP 0 1
    · exact hP 2 3

theorem eq_of_valuation_lem_15 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    ∃ j, w (b j) = aux_sym_4 w b := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (b i))
  exact ⟨j, hj.symm⟩

theorem eq_of_valuation_lem_30 {F : Type} [Field F] (w u : Valuation F Γ) (b : Fin 4 → F)
    (hmono : ∀ j j', w (b j) ≤ w (b j') → u (b j) ≤ u (b j')) (aux_sym_3336 : Fin 4)
    (hj0 : w (b aux_sym_3336) = aux_sym_4 w b) : u (b aux_sym_3336) = aux_sym_4 u b := by
  apply le_antisymm
  · exact Finset.le_sup (f := fun i => u (b i)) (Finset.mem_univ aux_sym_3336)
  · refine Finset.sup_le fun j _ => hmono j aux_sym_3336 ?_
    rw [hj0]
    exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ j)

theorem eq_of_valuation_lem_415 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (h_step_19103 : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h0 : w (b 0) ≠ aux_sym_4 w b)
    (h2 : w (b 2) ≠ aux_sym_4 w b) : w (b 1) = aux_sym_4 w b := by
  have hle : ∀ j, w (b j) ≤ aux_sym_4 w b := fun j =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ j)
  by_contra h1
  obtain ⟨aux_sym_3336, hj0⟩ := eq_of_valuation_lem_15 w b
  have h3 : w (b 3) = aux_sym_4 w b := by
    fin_cases aux_sym_3336
    exacts [absurd hj0 h0, absurd hj0 h1, absurd hj0 h2, hj0]
  have aux_sym_7933 : w (b 0) < aux_sym_4 w b := lt_of_le_of_ne (hle 0) h0
  have l1 : w (b 1) < aux_sym_4 w b := lt_of_le_of_ne (hle 1) h1
  have aux_sym_1247 : w (b 2) < aux_sym_4 w b := lt_of_le_of_ne (hle 2) h2
  have e1 : w (b 0 ^ 8 + b 3 ^ 8) = aux_sym_4 w b ^ 8 := by
    rw [Valuation.map_add_eq_of_lt_right, map_pow, h3]
    rw [map_pow, map_pow, h3]
    exact pow_lt_pow_left₀ aux_sym_7933 zero_le (by norm_num)
  have e2 : w (b 1 ^ 8 + b 2 ^ 8) < aux_sym_4 w b ^ 8 := by
    apply Valuation.map_add_lt
    · rw [map_pow]; exact pow_lt_pow_left₀ l1 zero_le (by norm_num)
    · rw [map_pow]; exact pow_lt_pow_left₀ aux_sym_1247 zero_le (by norm_num)
  rw [h_step_19103] at e1
  exact absurd e1 (ne_of_lt e2)

theorem le_of_valuation_derivation_lem_327 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w u : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (z : K)
    (h : AuxStruct10 D w u δ a z) (b : Fin 4 → F) (hb : AuxStruct121 a (algebraMap K F z) b) :
    (∀ k, 0 ≤ aux_sym_9748 (aux_sym_6281 D w δ b k)) ∧ 0 ≤ aux_sym_9748 (aux_sym_8363 D w δ b) := by
  obtain ⟨aux_sym_8036, h_step_19103, -, h_step_13830, h_step_53406, hmono, -, hu2, -, -⟩ := ne_zero_of_valuation_derivation_lem_12 D w u δ a z h b hb
  obtain ⟨-, -, -, h_step_17760, h_step_5078, h_step_16681, h_step_29167, -⟩ := of_valuation_derivation_lem_13 D w u δ a z h b hb
  have hbu : ∀ j, u (b j) ≤ aux_sym_4 u b := fun j =>
    Finset.le_sup (f := fun i => u (b i)) (Finset.mem_univ j)
  have hE := le_of_valuation_derivation_lem_408 D u δ b (aux_sym_4 u b) h.reg h.del hu2 hbu aux_sym_8036
  constructor
  · intro k
    obtain ⟨aux_sym_3336, hj0⟩ := eq_of_valuation_lem_15 w b
    have h_step_50228 := eq_of_valuation_lem_30 w u b hmono aux_sym_3336 hj0
    have hD := (le_of_valuation_derivation_lem_65 D u δ b (aux_sym_4 u b) h.reg h.del hbu).2.1 k
    have h_step_14865 : u 4 = 1 := by
      have h4 : (4 : F) = 2 * 2 := by norm_num
      rw [h4, map_mul, hu2, one_mul]
    have hle : u (aux_sym_3 D δ b k / b aux_sym_3336 ^ 3) ≤ 1 := by
      rw [map_div₀, map_pow, h_step_50228, aux_sym_3, map_mul, h_step_14865, one_mul]
      exact div_le_one_of_le₀ hD zero_le
    have hk := (h_step_17760 k aux_sym_3336).2 hle
    rw [map_div₀, map_pow, hj0] at hk
    exact hk
  · unfold aux_sym_8363
    split_ifs with hA hB
    · have hk := (h_step_5078 0).2 (hE.1 (eq_of_valuation_lem_30 w u b hmono 0 hA))
      rw [map_mul, hA, mul_comm] at hk
      exact hk
    · have hk := (h_step_16681 2).2 (hE.2.1 (eq_of_valuation_lem_30 w u b hmono 2 hB))
      rw [map_mul, hB, mul_comm] at hk
      exact hk
    · have hw1 := eq_of_valuation_lem_415 w b h_step_19103 hA hB
      have hb' : ∀ j, u (![b 0, b 2, b 1, b 3] j) ≤ aux_sym_4 u b := by
        intro j
        fin_cases j <;> simp [hbu]
      have hne' : ∀ j, ![b 0, b 2, b 1, b 3] j ≠ 0 := by
        intro j
        fin_cases j <;> simp [aux_sym_8036]
      have h_step_42058 := le_of_valuation_derivation_lem_408 D u δ ![b 0, b 2, b 1, b 3] (aux_sym_4 u b) h.reg h.del hu2 hb' hne'
      have hu1 : u (b 1) = aux_sym_4 u b := eq_of_valuation_lem_30 w u b hmono 1 hw1
      have hle : u (auxDef_6083 D δ ![b 0, b 2, b 1, b 3] * b 1) ≤ 1 := h_step_42058.2.1 hu1
      have hk := (h_step_29167 1).2 hle
      rw [map_mul, hw1, mul_comm] at hk
      exact hk

theorem eq_of_valuation_lem_260 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F) :
    aux_sym_4 v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => v (c i)) (Finset.mem_univ _)

theorem eq_of_valuation_lem_385 {F : Type} [Field F] (v : Valuation F Γ) (x y : F)
    (h : v (x ^ 8 - y ^ 8) < max (v x) (v y) ^ 8) : v x = v y := by
  by_contra aux_sym_8036
  rcases lt_or_gt_of_ne aux_sym_8036 with hlt | hlt
  · have h_step_21241 : v (x ^ 8) < v (y ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ h_step_21241, map_pow, max_eq_right hlt.le] at h
    exact lt_irrefl _ h
  · have h_step_21241 : v (y ^ 8) < v (x ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ h_step_21241, map_pow, max_eq_left hlt.le] at h
    exact lt_irrefl _ h

theorem le_of_valuation_derivation_lem_235 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w u : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (z : K)
    (h : AuxStruct10 D w u δ a z) (b : Fin 4 → F) (hb : AuxStruct121 a (algebraMap K F z) b) :
    aux_sym_644 D w δ b → aux_sym_5 w b < aux_sym w b ^ 8 → 0 ≤ aux_sym_9748 (w (aux_sym_2142 D δ b)) := by
  intro hR hnb
  obtain ⟨aux_sym_8036, h_step_19103, -, -, -, hmono, hmax, hu2, -, -⟩ := ne_zero_of_valuation_derivation_lem_12 D w u δ a z h b hb
  have hw0 : w (b 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr (aux_sym_8036 0)
  have hN : aux_sym_4 w b ≠ 0 := by
    have hle : w (b 0) ≤ aux_sym_4 w b := by
      rw [eq_of_valuation_lem_260]; exact le_max_of_le_left (le_max_left _ _)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hw0) hle)
  have aux_sym_6804 : 0 < aux_sym_4 w b ^ 8 := pow_pos (zero_lt_iff.mpr hN) 8
  have hbe : w (aux_sym_246 b) < max (w (b 0)) (w (b 1)) ^ 8 := by
    unfold aux_sym_5 aux_sym at hnb
    rw [div_pow] at hnb
    exact (div_lt_div_iff_of_pos_right aux_sym_6804).mp hnb
  have aux_sym_3145 : w (b 0) = w (b 1) := eq_of_valuation_lem_385 w _ _ hbe
  have h_step_7168 : max (w (b 2)) (w (b 3)) = aux_sym_4 w b := by
    unfold aux_sym_644 at hR
    split_ifs at hR with hem
    · unfold aux_sym at hem
      rw [div_lt_one₀ (zero_lt_iff.mpr hN), eq_of_valuation_lem_260] at hem
      rw [eq_of_valuation_lem_260]
      have hP : max (w (b 0)) (w (b 1)) < max (w (b 2)) (w (b 3)) := by
        rcases lt_max_iff.mp hem with h' | h'
        · exact absurd h' (lt_irrefl _)
        · exact h'
      exact (max_eq_right hP.le).symm
    · have h_step_30052 : aux_sym_4 w (aux_sym_648 b) = aux_sym_4 w b := by
        rw [eq_of_valuation_lem_260, eq_of_valuation_lem_260]
        simp only [aux_sym_648, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        exact max_comm _ _
      have hA := hR.1
      unfold aux_sym at hA
      rw [h_step_30052, div_eq_one_iff_eq hN] at hA
      simpa only [aux_sym_648, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using hA
  have h23 : w (b 2) = w (b 3) := by
    apply eq_of_valuation_lem_385 w
    have h_step_41068 : aux_sym_246 b = b 2 ^ 8 - b 3 ^ 8 := by unfold aux_sym_246; linear_combination h_step_19103
    rw [← h_step_41068, h_step_7168]
    have hM : max (w (b 0)) (w (b 1)) ≤ aux_sym_4 w b := by rw [eq_of_valuation_lem_260]; exact le_max_left _ _
    exact lt_of_lt_of_le hbe (pow_le_pow_left₀ zero_le hM 8)
  have h_step_7411 : u (b 0) = u (b 1) := le_antisymm (hmono 0 1 aux_sym_3145.le) (hmono 1 0 aux_sym_3145.ge)
  have h_step_16743 : u (b 2) = u (b 3) := le_antisymm (hmono 2 3 h23.le) (hmono 3 2 h23.ge)
  have h_step_39727 := hmax 0 1 (by decide)
  have h_step_23490 := hmax 2 3 (by decide)
  rw [← h_step_7411, max_self] at h_step_39727
  rw [← h_step_16743, max_self] at h_step_23490
  have aux_sym_3246 : ∀ j, u (b j) = aux_sym_4 u a := by
    intro j
    fin_cases j
    exacts [h_step_39727, h_step_7411 ▸ h_step_39727, h_step_23490, h_step_16743 ▸ h_step_23490]
  have hE := (le_of_valuation_derivation_lem_408 D u δ b (aux_sym_4 u a) h.reg h.del hu2 (fun j => (aux_sym_3246 j).le) aux_sym_8036).2.2 aux_sym_3246
  exact (of_valuation_derivation_lem_13 D w u δ a z h b hb).2.2.2.2.2.2.2.2 hE

theorem aux_eq_zero_lem_2087 : aux_sym_9748 (0 : Γ) = 0 := by simp [aux_sym_9748]

theorem aux_eq_zero_lem_1543 : aux_sym_9748 (1 : Γ) = 0 := by rw [aux_sym_291, aux_lem_11150, neg_zero]

theorem aux_eq_lem_6278 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_9748 (x * y) = aux_sym_9748 x + aux_sym_9748 y :=
  (aux_eq_lem_705 hx hy).2

theorem aux_eq_lem_4933 (x : Γ) : aux_sym_9748 x⁻¹ = -aux_sym_9748 x := by
  by_cases hx : x = 0
  · rw [hx, inv_zero, aux_eq_zero_lem_2087, neg_zero]
  have h1 := aux_eq_lem_6278 hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, aux_eq_zero_lem_1543] at h1
  omega

theorem aux_eq_lem_14327 (x : Γ) (n : ℕ) : aux_sym_9748 (x ^ n) = n * aux_sym_9748 x := by
  by_cases hx : x = 0
  · subst hx
    rcases n with _ | n
    · rw [pow_zero, aux_eq_zero_lem_1543, aux_eq_zero_lem_2087, mul_zero]
    · rw [zero_pow (Nat.succ_ne_zero n), aux_eq_zero_lem_2087, mul_zero]
  induction n with
  | zero => rw [pow_zero, aux_eq_zero_lem_1543]; simp
  | succ n ih =>
    rw [pow_succ, aux_eq_lem_6278 (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem aux_le_lem_8174 {x y : Γ} (hx : 0 ≤ aux_sym_9748 x) (hy : 0 ≤ aux_sym_9748 y) : 0 ≤ aux_sym_9748 (x * y) := by
  by_cases h0 : x = 0
  · rw [h0, zero_mul, aux_eq_zero_lem_2087]
  by_cases h1 : y = 0
  · rw [h1, mul_zero, aux_eq_zero_lem_2087]
  rw [aux_eq_lem_6278 h0 h1]
  omega

theorem aux_le_lem_2923 {x : Γ} (hx : 0 ≤ aux_sym_9748 x) (n : ℕ) : 0 ≤ aux_sym_9748 (x ^ n) := by
  rw [aux_eq_lem_14327]
  exact mul_nonneg (Int.natCast_nonneg n) hx

theorem aux_le_lem_3507 {x y : Γ} (hx : 0 ≤ aux_sym_9748 x) (hy : 0 ≤ aux_sym_9748 y) : 0 ≤ aux_sym_9748 (max x y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx

theorem le_of_finset_lem_150 {ι : Type} (s : Finset ι) (f : ι → Γ) (hf : ∀ i, 0 ≤ aux_sym_9748 (f i)) :
    0 ≤ aux_sym_9748 (s.sup f) := by
  apply Finset.sup_induction (p := fun x : Γ => 0 ≤ aux_sym_9748 x)
  · have hb : (⊥ : Γ) = 0 := le_antisymm bot_le zero_le
    show 0 ≤ aux_sym_9748 ⊥
    rw [hb, aux_eq_zero_lem_2087]
  · intro x hx y hy
    rcases le_total x y with h | h
    · rw [sup_of_le_right h]; exact hy
    · rw [sup_of_le_left h]; exact hx
  · intro i _
    exact hf i

theorem aux_le_lem_8001 {e n m f : Γ} (he : 0 ≤ aux_sym_9748 e) (hn : 0 ≤ aux_sym_9748 n) (hm : aux_sym_9748 m = 0)
    (hm0 : m ≠ 0) (hf : aux_sym_9748 f = 0) (aux_sym_706 : f ≠ 0) :
    0 ≤ aux_sym_9748 (e ^ 4 * n ^ 2 / (m ^ 4 * max n (f * m ^ 8))) := by
  by_cases he0 : e = 0
  · rw [he0, zero_pow (by norm_num), zero_mul, zero_div, aux_eq_zero_lem_2087]
  by_cases aux_sym_1930 : n = 0
  · rw [aux_sym_1930, zero_pow (by norm_num), mul_zero, zero_div, aux_eq_zero_lem_2087]
  have hc : aux_sym_9748 (f * m ^ 8) = 0 := by
    rw [aux_eq_lem_6278 aux_sym_706 (pow_ne_zero _ hm0), aux_eq_lem_14327, hf, hm]
    simp
  have aux_sym_7333 : max n (f * m ^ 8) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr aux_sym_1930) (le_max_left _ _))
  have hM : aux_sym_9748 (max n (f * m ^ 8)) = aux_sym_9748 n ∨ aux_sym_9748 (max n (f * m ^ 8)) = 0 := by
    rcases le_total n (f * m ^ 8) with h | h
    · right; rw [max_eq_right h, hc]
    · left; rw [max_eq_left h]
  rw [div_eq_mul_inv, aux_eq_lem_6278 (mul_ne_zero (pow_ne_zero _ he0) (pow_ne_zero _ aux_sym_1930))
    (inv_ne_zero (mul_ne_zero (pow_ne_zero _ hm0) aux_sym_7333)), aux_eq_lem_4933,
    aux_eq_lem_6278 (pow_ne_zero _ he0) (pow_ne_zero _ aux_sym_1930),
    aux_eq_lem_6278 (pow_ne_zero _ hm0) aux_sym_7333, aux_eq_lem_14327, aux_eq_lem_14327,
    aux_eq_lem_14327, hm]
  push_cast
  rcases hM with h | h <;> rw [h] <;> omega

theorem le_of_valuation_derivation_lem_385 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (h4 : aux_sym_9748 (w 4) = 0) (h_step_6129 : w 4 ≠ 0)
    (hc : ∀ b, AuxStruct121 a ζ b → 0 ≤ aux_sym_9748 (aux_sym_2 D w b) ∧ aux_sym_9748 (aux_sym w b) = 0 ∧ aux_sym w b ≠ 0 ∧
      0 ≤ aux_sym_9748 (aux_sym_6 D w b) ∧ 0 ≤ aux_sym_9748 (aux_sym_5 w b) ∧ 0 ≤ aux_sym_9748 (aux_sym_2030 D w b) ∧ (∀ k, 0 ≤ aux_sym_9748 (aux_sym_6281 D w δ b k)) ∧
      0 ≤ aux_sym_9748 (aux_sym_8363 D w δ b) ∧ (aux_sym_644 D w δ b → aux_sym_5 w b < aux_sym w b ^ 8 → 0 ≤ aux_sym_9748 (w (aux_sym_2142 D δ b)))) :
    0 ≤ aux_sym_9748 (aux_sym_5675 D w δ a ζ) ∧ 0 ≤ aux_sym_9748 (aux_sym_261 D w δ a ζ) := by
  have hB := aux_eq_lem_9539 a ζ
  have hz2 : ∀ b, AuxStruct121 a ζ b → aux_sym_644 D w δ b → 0 ≤ aux_sym_9748 (aux_sym_2658 D w δ b) := by
    intro b hb hR
    obtain ⟨hep, hem, h_step_16991, hnn, hnb, -, -, -, h_step_20143⟩ := hc b hb
    unfold aux_sym_2658
    refine aux_le_lem_3507 (aux_le_lem_3507 (aux_le_lem_2923 (aux_le_lem_8174 hnn hep) 2) ?_) ?_
    · unfold aux_sym_7
      exact aux_le_lem_8001 hep hnb hem h_step_16991 h4 h_step_6129
    · split_ifs with hlt
      · exact aux_le_lem_2923 (h_step_20143 hR hlt) 2
      · rw [aux_eq_zero_lem_2087]
  have h_step_33569 : ∀ b, AuxStruct121 a ζ b → 0 ≤ aux_sym_9748 (finsetDef_69 D w δ b) := by
    intro b hb
    unfold finsetDef_69
    exact le_of_finset_lem_150 _ _ fun k => (hc _ (hB.2.2.1 b k hb)).2.2.2.2.2.2.2.1
  obtain ⟨h_step_10010, -, -, -, -, -, h_step_12287, -, -⟩ := hc a hB.1
  refine ⟨?_, ?_⟩
  · unfold aux_sym_5675
    split_ifs with h1 h2
    · exact hz2 _ (hB.2.1 _) h1.choose_spec
    · obtain ⟨-, -, -, -, -, hpn, hmn, -, -⟩ := hc _ (hB.2.1 h2.choose)
      exact aux_le_lem_2923 (aux_le_lem_3507 (aux_le_lem_8174 hpn h_step_10010)
        (aux_le_lem_2923 (hmn 2) 2)) 2
    · exact aux_le_lem_2923 (aux_le_lem_3507 h_step_10010 (le_of_finset_lem_150 _ _ h_step_12287)) 4
  · unfold aux_sym_261
    split_ifs with h1 h2
    · unfold auxDef_5415
      split_ifs
      · obtain ⟨hep, -, -, hnn, -⟩ := hc _ (hB.2.1 h1.choose)
        exact aux_le_lem_8174 hnn hep
      · exact h_step_33569 _ (hB.2.1 _)
    · exact h_step_33569 _ (hB.2.1 _)
    · exact h_step_33569 _ hB.1

end AuxNs5711

theorem AuxNs5711 : auxDef_12683 := by
  intro K F _ _ _ _ _ D S a z X hz h_step_2799 h_step_43945 d n hn h_step_13132
  obtain ⟨u, hlg, hcst, hD, h_step_25383, h_step_8076⟩ := h_step_13132
  have reg : ∀ g, u g ≤ 1 → u (D g) ≤ 1 := by
    intro g hg
    by_cases h_step_5815 : D g = 0
    · rw [h_step_5815, map_zero]; exact zero_le
    have hg0 : g ≠ 0 := fun h0 => h_step_5815 (by rw [h0, map_zero])
    have h_step_2567 : u g ≠ 0 := (Valuation.ne_zero_iff u).mpr hg0
    have h_step_51465 : u (D g) ≠ 0 := (Valuation.ne_zero_iff u).mpr h_step_5815
    rw [AuxNs5711.aux_iff_lem_58 h_step_2567 (hlg g)] at hg
    rw [AuxNs5711.aux_iff_lem_58 h_step_51465 (hlg _)]
    exact le_trans hn ((hD g h_step_5815).1 hg)
  have hS : AuxNs5711.AuxStruct10 D (S.w d) u (S.δ d) a z :=
    ⟨hz, h_step_2799, h_step_43945, ⟨hlg, hcst⟩, reg, h_step_25383, h_step_8076⟩
  have hB := AuxNs5711.aux_eq_lem_9539 a (algebraMap K F z)
  have hc : ∀ b, AuxNs5711.AuxStruct121 a (algebraMap K F z) b → _ := fun b hb =>
    let h1 := AuxNs5711.ne_zero_of_valuation_derivation_lem_29 D (S.w d) u (S.δ d) a z hS b hb
    let h2 := AuxNs5711.le_of_valuation_derivation_lem_327 D (S.w d) u (S.δ d) a z hS b hb
    let h3 := AuxNs5711.le_of_valuation_derivation_lem_235 D (S.w d) u (S.δ d) a z hS b hb
    And.intro h1.1 (And.intro h1.2.1 (And.intro h1.2.2.1 (And.intro h1.2.2.2.1 (And.intro
      h1.2.2.2.2.1 (And.intro h1.2.2.2.2.2 (And.intro h2.1 (And.intro h2.2 h3)))))))
  have hF := AuxNs5711.ne_zero_of_valuation_derivation_lem_12 D (S.w d) u (S.δ d) a z hS a hB.1
  obtain ⟨hx, he⟩ := AuxNs5711.le_of_valuation_derivation_lem_385 D (S.w d) (S.δ d) a (algebraMap K F z)
    hF.2.2.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2.2.2 hc
  refine ⟨hx, he, (AuxNs5711.ne_zero_of_valuation_derivation_lem_29 D (S.w d) u (S.δ d) a z hS a hB.1).1, fun q => ?_⟩
  have hq := AuxNs5711.ne_zero_of_valuation_derivation_lem_29 D (S.w d) u (S.δ d) a z hS _ (hB.2.1 q)
  exact ⟨hq.2.1, hq.2.2.2.1, hq.2.2.2.2.1⟩

end aux_sym_5167.aux_sym_4461
