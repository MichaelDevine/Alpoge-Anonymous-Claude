import Proofs.Valuation.ValuationDerivationAlgHom4

noncomputable section

namespace aux_sym_5167.AuxNs1603

open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 aux_sym_5167.aux_sym_6426
open Equiv

namespace AuxNs3356

structure Loc {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (t : F) : Prop where
  t0 : t ≠ 0
  lt : v t < 1
  D1 : ∀ g, v (D g) ≤ v g * (v t)⁻¹
  aux_sym_1531 : ∀ g, v g ≤ 1 → v (D g) ≤ 1
  δle : ∀ g, v (δ g) ≤ v g
  aux_sym_2745 : ∀ c : K, c ≠ 0 → v (algebraMap K F c) = 1

end AuxNs3356

namespace AuxNs3356

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def mk (p : ℝ × ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex p) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem aux_eq_lem_14351 (p : ℝ × ℤ) : aux_sym_6360 (mk p) = p.1 := by
  simp [aux_sym_6360, mk]

theorem aux_lem_11150 (p : ℝ × ℤ) : aux_sym_9748 (mk p) = -p.2 := by
  simp [aux_sym_9748, mk]

theorem aux_ne_zero_lem_10 (p : ℝ × ℤ) : mk p ≠ 0 := WithZero.coe_ne_zero

theorem aux_lem_581 (p q : ℝ × ℤ) : mk p * mk q = mk (p + q) := by
  unfold mk; rw [← WithZero.coe_mul, ← ofAdd_add]; rfl

theorem aux_lem_4047 (p : ℝ × ℤ) : (mk p)⁻¹ = mk (-p) := by
  unfold mk; rw [← WithZero.coe_inv, ← ofAdd_neg]; rfl

theorem aux_eq_lem_18 : mk 0 = 1 := by
  unfold mk; rfl

theorem aux_sym_10709 {a : Γ} (ha : a ≠ 0) : a = mk (aux_sym_6360 a, -aux_sym_9748 a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  simp [mk, aux_sym_6360, aux_sym_9748]

theorem aux_iff_lem_9 (p q : ℝ × ℤ) : mk p < mk q ↔ toLex p < toLex q := by
  unfold mk
  rw [WithZero.coe_lt_coe]
  exact Multiplicative.ofAdd_lt

theorem aux_sym_8994 : aux_sym_9748 (0 : Γ) = 0 := by simp [aux_sym_9748]

theorem aux_sym_3619 : aux_sym_6360 (0 : Γ) = 0 := by simp [aux_sym_6360]

theorem aux_lem_10337 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_9748 (a * b) = aux_sym_9748 a + aux_sym_9748 b := by
  rw [aux_sym_10709 ha, aux_sym_10709 hb, aux_lem_581]
  simp only [aux_lem_11150, Prod.snd_add]; ring

theorem aux_lem_10854 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_6360 (a * b) = aux_sym_6360 a + aux_sym_6360 b := by
  rw [aux_sym_10709 ha, aux_sym_10709 hb, aux_lem_581]
  simp only [aux_eq_lem_14351, Prod.fst_add]

theorem aux_eq_lem_4225 (a : Γ) : aux_sym_9748 a⁻¹ = -aux_sym_9748 a := by
  by_cases ha : a = 0
  · simp [ha, aux_sym_8994]
  · rw [aux_sym_10709 ha, aux_lem_4047]
    simp only [aux_lem_11150, Prod.snd_neg]

theorem aux_eq_lem_503 (a : Γ) : aux_sym_6360 a⁻¹ = -aux_sym_6360 a := by
  by_cases ha : a = 0
  · simp [ha, aux_sym_3619]
  · rw [aux_sym_10709 ha, aux_lem_4047]
    simp only [aux_eq_lem_14351, Prod.fst_neg]

theorem aux_lem_10182 : aux_sym_9748 (1 : Γ) = 0 := by
  rw [← aux_eq_lem_18, aux_lem_11150]; simp

theorem aux_sym_1385 : aux_sym_6360 (1 : Γ) = 0 := by
  rw [← aux_eq_lem_18, aux_eq_lem_14351]; simp

theorem aux_eq_lem_11043 (a : Γ) (n : ℕ) : aux_sym_9748 (a ^ n) = n * aux_sym_9748 a := by
  induction n with
  | zero => simp [aux_lem_10182]
  | succ k ih =>
    by_cases ha : a = 0
    · simp [ha, aux_sym_8994]
    · rw [pow_succ, aux_lem_10337 (pow_ne_zero _ ha) ha, ih]; push_cast; ring

theorem aux_lem_27474 (a : Γ) (n : ℕ) : aux_sym_6360 (a ^ n) = n * aux_sym_6360 a := by
  induction n with
  | zero => simp [aux_sym_1385]
  | succ k ih =>
    by_cases ha : a = 0
    · simp [ha, aux_sym_3619]
    · rw [pow_succ, aux_lem_10854 (pow_ne_zero _ ha) ha, ih]; push_cast; ring

theorem aux_eq_lem_522 (a : Γ) (n : ℤ) : aux_sym_9748 (a ^ n) = n * aux_sym_9748 a := by
  cases n with
  | ofNat k => rw [Int.ofNat_eq_natCast, zpow_natCast, aux_eq_lem_11043]
  | negSucc k => rw [zpow_negSucc, aux_eq_lem_4225, aux_eq_lem_11043, Int.negSucc_eq]; push_cast; ring

theorem aux_eq_lem_2543 (a : Γ) (n : ℤ) : aux_sym_6360 (a ^ n) = n * aux_sym_6360 a := by
  cases n with
  | ofNat k => rw [Int.ofNat_eq_natCast, zpow_natCast, aux_lem_27474]; push_cast; ring
  | negSucc k => rw [zpow_negSucc, aux_eq_lem_503, aux_lem_27474, Int.negSucc_eq]; push_cast; ring

theorem aux_eq_lem_12649 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_9748 (a / b) = aux_sym_9748 a - aux_sym_9748 b := by
  rw [div_eq_mul_inv, aux_lem_10337 ha (inv_ne_zero hb), aux_eq_lem_4225]; ring

theorem aux_eq_lem_15955 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (hl : aux_sym_6360 a = aux_sym_6360 b) (ho : aux_sym_9748 a = aux_sym_9748 b) :
    a = b := by
  rw [aux_sym_10709 ha, aux_sym_10709 hb, hl, ho]

theorem aux_sym_59 {a : Γ} (ha : a ≠ 0) : a < 1 ↔ aux_sym_6360 a < 0 ∨ (aux_sym_6360 a = 0 ∧ 0 < aux_sym_9748 a) := by
  conv_lhs => rw [aux_sym_10709 ha, ← aux_eq_lem_18, aux_iff_lem_9, Prod.Lex.toLex_lt_toLex]
  simp only [Prod.fst_zero, Prod.snd_zero]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, by omega⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, by omega⟩

theorem aux_lt_lem_629 {a : Γ} (ha : a ≠ 0) (h : aux_sym_6360 a < 0) : a < 1 :=
  (aux_sym_59 ha).mpr (Or.inl h)

theorem aux_lt_lem_171 {a : Γ} (ha : a ≠ 0) (h1 : a < 1) (h0 : aux_sym_9748 a = 0) : aux_sym_6360 a < 0 := by
  rcases (aux_sym_59 ha).mp h1 with h | ⟨_, h2⟩
  · exact h
  · omega

theorem ne_zero_of_valuation_lem_41 {v : Valuation F Γ} (hP : ∀ g, aux_sym_6360 (v g) = 0) {t : F} (ht : aux_sym_9748 (v t) = 1) :
    t ≠ 0 ∧ v t < 1 := by
  have t0 : t ≠ 0 := by
    rintro rfl; rw [map_zero, aux_sym_8994] at ht; exact absurd ht (by norm_num)
  refine ⟨t0, (aux_sym_59 ((Valuation.ne_zero_iff v).mpr t0)).mpr (Or.inr ⟨hP t, by omega⟩)⟩

theorem eq_of_valuation_lem_383 {v : Valuation F Γ} (hP : ∀ g, aux_sym_6360 (v g) = 0) {t : F} (ht : aux_sym_9748 (v t) = 1)
    {g : F} (hg : g ≠ 0) : v g = v t ^ aux_sym_9748 (v g) := by
  have t0 := (ne_zero_of_valuation_lem_41 hP ht).1
  refine aux_eq_lem_15955 ((Valuation.ne_zero_iff v).mpr hg)
    (zpow_ne_zero _ ((Valuation.ne_zero_iff v).mpr t0)) ?_ ?_
  · rw [aux_eq_lem_2543, hP, hP]; ring
  · rw [aux_eq_lem_522, ht]; ring

theorem iff_of_valuation_lem_22 {v : Valuation F Γ} (hP : ∀ g, aux_sym_6360 (v g) = 0) {t : F} (ht : aux_sym_9748 (v t) = 1)
    {g : F} (hg : g ≠ 0) (n : ℤ) : v g ≤ v t ^ n ↔ n ≤ aux_sym_9748 (v g) := by
  obtain ⟨t0, aux_sym_4070⟩ := ne_zero_of_valuation_lem_41 hP ht
  have aux_sym_5862 : 0 < v t := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr t0)
  conv_lhs => rw [eq_of_valuation_lem_383 hP ht hg]
  exact zpow_le_zpow_iff_right_of_lt_one₀ aux_sym_5862 aux_sym_4070

theorem aux_lem_25991 {D : Derivation K F F} {v : Valuation F Γ} {δ : F → F} {t : F}
    (hP : aux_sym_9762 K v) (ht : aux_sym_9748 (v t) = 1)
    (hD : ∀ g, D g ≠ 0 → (0 ≤ aux_sym_9748 (v g) → 0 ≤ aux_sym_9748 (v (D g))) ∧
      -1 ≤ aux_sym_9748 (v (D g)) - aux_sym_9748 (v g))
    (hδ : ∀ g, v (δ g) ≤ v g) : Loc D v δ t := by
  obtain ⟨t0, aux_sym_4070⟩ := ne_zero_of_valuation_lem_41 hP.1 ht
  have aux_sym_5630 : v t ≠ 0 := (Valuation.ne_zero_iff v).mpr t0
  refine ⟨t0, aux_sym_4070, fun g => ?_, fun g hg => ?_, hδ, fun c hc => ?_⟩
  · by_cases h_step_5815 : D g = 0
    · rw [h_step_5815, map_zero]; exact zero_le'
    have hg : g ≠ 0 := by rintro rfl; exact h_step_5815 (map_zero D)
    have h1 := (hD g h_step_5815).2
    have e : v g * (v t)⁻¹ = v t ^ (aux_sym_9748 (v g) - 1) := by
      conv_lhs => rw [eq_of_valuation_lem_383 hP.1 ht hg]
      rw [zpow_sub₀ aux_sym_5630, zpow_one, div_eq_mul_inv]
    rw [e, iff_of_valuation_lem_22 hP.1 ht h_step_5815]; omega
  · by_cases h_step_5815 : D g = 0
    · rw [h_step_5815, map_zero]; exact zero_le'
    have hg0 : g ≠ 0 := by rintro rfl; exact h_step_5815 (map_zero D)
    have h0 : 0 ≤ aux_sym_9748 (v g) := by
      rw [← iff_of_valuation_lem_22 hP.1 ht hg0 0, zpow_zero]; exact hg
    have := (hD g h_step_5815).1 h0
    rw [← zpow_zero (v t), iff_of_valuation_lem_22 hP.1 ht h_step_5815]; exact this
  · have hc' : algebraMap K F c ≠ 0 := (map_ne_zero (algebraMap K F)).mpr hc
    rw [eq_of_valuation_lem_383 hP.1 ht hc', hP.2 c, zpow_zero]

def aux_sym_1065 (w v : Valuation F Γ) (g : F) : Prop := aux_sym_9748 (w g) = aux_sym_9748 (v g)

theorem aux_sym_1065.mul {w v : Valuation F Γ} {g h : F} (h1 : aux_sym_1065 w v g) (h2 : aux_sym_1065 w v h) :
    aux_sym_1065 w v (g * h) := by
  unfold aux_sym_1065 at *
  by_cases hg : g = 0
  · simp [hg]
  by_cases hh : h = 0
  · simp [hh]
  rw [map_mul, map_mul, aux_lem_10337 ((Valuation.ne_zero_iff w).mpr hg)
    ((Valuation.ne_zero_iff w).mpr hh),
    aux_lem_10337 ((Valuation.ne_zero_iff v).mpr hg) ((Valuation.ne_zero_iff v).mpr hh), h1, h2]

theorem aux_sym_1065.aux_decl_130 {w v : Valuation F Γ} {g : F} (h1 : aux_sym_1065 w v g) : aux_sym_1065 w v g⁻¹ := by
  unfold aux_sym_1065 at *
  rw [map_inv₀, map_inv₀, aux_eq_lem_4225, aux_eq_lem_4225, h1]

theorem aux_sym_1065.aux_decl_448 {w v : Valuation F Γ} {g h : F} (h1 : aux_sym_1065 w v g) (h2 : aux_sym_1065 w v h) :
    aux_sym_1065 w v (g / h) := by
  rw [div_eq_mul_inv]; exact h1.mul h2.aux_decl_130

theorem aux_sym_1065.pow {w v : Valuation F Γ} {g : F} (h1 : aux_sym_1065 w v g) (n : ℕ) : aux_sym_1065 w v (g ^ n) := by
  unfold aux_sym_1065 at *
  rw [map_pow, map_pow, aux_eq_lem_11043, aux_eq_lem_11043, h1]

theorem aux_sym_1065.aux_sym_191 {w v : Valuation F Γ} {g : F} (h1 : aux_sym_1065 w v g) : aux_sym_1065 w v (-g) := by
  unfold aux_sym_1065 at *
  rw [Valuation.map_neg, Valuation.map_neg]; exact h1

theorem aux_sym_1065.aux_sym_62 {w v : Valuation F Γ} : aux_sym_1065 w v (1 : F) := by
  unfold aux_sym_1065; rw [map_one, map_one]

theorem aux_sym_1065.aux_sym_2745 {w v : Valuation F Γ} (hw : ∀ c : K, aux_sym_9748 (w (algebraMap K F c)) = 0)
    (aux_sym_6589 : ∀ c : K, aux_sym_9748 (v (algebraMap K F c)) = 0) (c : K) : aux_sym_1065 w v (algebraMap K F c) := by
  unfold aux_sym_1065; rw [hw c, aux_sym_6589 c]

theorem aux_sym_1065.aux_sym_121 {w v : Valuation F Γ} (hw : ∀ c : K, aux_sym_9748 (w (algebraMap K F c)) = 0)
    (aux_sym_6589 : ∀ c : K, aux_sym_9748 (v (algebraMap K F c)) = 0) (n : ℕ) : aux_sym_1065 w v (n : F) := by
  rw [← map_natCast (algebraMap K F) n]; exact aux_sym_1065.aux_sym_2745 hw aux_sym_6589 _

theorem aux_sym_1065.aux_decl_223 {w v : Valuation F Γ} (hw : ∀ c : K, aux_sym_9748 (w (algebraMap K F c)) = 0)
    (aux_sym_6589 : ∀ c : K, aux_sym_9748 (v (algebraMap K F c)) = 0) (n : ℕ) [n.AtLeastTwo] :
    aux_sym_1065 w v (OfNat.ofNat n : F) := by
  rw [← map_ofNat (algebraMap K F) n]; exact aux_sym_1065.aux_sym_2745 hw aux_sym_6589 _

theorem mem_of_list_lem_34 {L : List F} {x : F} (hx : x ∈ L) {N : ℕ} (hN : 1 ≤ N) :
    x ∈ auxDef_1897 N L := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
  refine ⟨fun j => if j = i then 1 else 0, fun j => ?_, ?_⟩
  · by_cases h : j = i <;> simp [h] <;> omega
  · rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ i) h

theorem mem_of_list_lem_32 {L : List F} {x y : F} (hx : x ∈ L) (hy : y ∈ L) (hy0 : y ≠ 0) {N : ℕ}
    (hN : 1 ≤ N) : x / y ∈ auxDef_1897 N L := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hy
  by_cases hij : i = j
  · subst hij
    exact ⟨fun _ => 0, fun _ => by simp, by simpa using hy0⟩
  refine ⟨fun k => if k = i then 1 else if k = j then -1 else 0, fun k => ?_, ?_⟩
  · have hN' : (1 : ℤ) ≤ N := by exact_mod_cast hN
    by_cases h1 : k = i <;> by_cases h2 : k = j <;> simp [h1, h2, Ne.symm hij] <;> omega
  · rw [Fintype.prod_eq_mul i j hij]
    · simp [Ne.symm hij, div_eq_mul_inv]
    · intro k hk; simp [hk.1, hk.2]

def aux_sym_9390 (D : Derivation K F F) (δ : F → F) (u : Fin 4 → F) : List F :=
  aux_sym_6426.aux_sym_1281 D δ u ++ (Finset.univ : Finset (Perm (Fin 4))).toList.flatMap fun σ =>
    aux_sym_8124 D δ (u ∘ σ) :: aux_sym_8883 D δ (u ∘ σ) :: [0, 1, 1 / 7, 1 / 8].flatMap fun c =>
      [aux_sym_364 D (u ∘ σ) c, aux_sym_3429 D δ (u ∘ σ) c]

theorem eq_of_derivation_lem_494 (D : Derivation K F F) (δ : F → F) (u : Fin 4 → F) :
    finsetDef_2 D δ u = auxDef_1897 100 (aux_sym_9390 D δ u) := rfl

variable {D : Derivation K F F} {δ : F → F} {u : Fin 4 → F}

theorem aux_mem_lem_438 {g : F} (hg : g ∈ aux_sym_9390 D δ u) : g ∈ finsetDef_2 D δ u := by
  rw [eq_of_derivation_lem_494]; exact mem_of_list_lem_34 hg (by norm_num)

theorem aux_mem_lem_2656 {x y : F} (hx : x ∈ aux_sym_9390 D δ u) (hy : y ∈ aux_sym_9390 D δ u) (hy0 : y ≠ 0) :
    x / y ∈ finsetDef_2 D δ u := by
  rw [eq_of_derivation_lem_494]; exact mem_of_list_lem_32 hx hy hy0 (by norm_num)

theorem aux_mem_lem_2061 (i : Fin 4) : u i ∈ aux_sym_9390 D δ u := by
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i, rfl⟩))))

theorem aux_mem_lem_1808 (i j : Fin 4) : u i + u j ∈ aux_sym_9390 D δ u := by
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_append_left _
        (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩)))

theorem aux_mem_lem_1582 (i j : Fin 4) : aux_sym_165 D (u i / u j) ∈ aux_sym_9390 D δ u := by
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_append_left _
        (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩)))

theorem mem_of_list_lem_57 (σ : Perm (Fin 4)) {g : F}
    (hg : g ∈ aux_sym_8124 D δ (u ∘ σ) :: aux_sym_8883 D δ (u ∘ σ) :: ([0, 1, 1 / 7, 1 / 8] : List F).flatMap
      fun c => [aux_sym_364 D (u ∘ σ) c, aux_sym_3429 D δ (u ∘ σ) c]) : g ∈ aux_sym_9390 D δ u := by
  unfold aux_sym_9390
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨⇑σ, ?_, hg⟩)
  simp

theorem aux_mem_lem_1133 (σ : Perm (Fin 4)) : aux_sym_8124 D δ (u ∘ σ) ∈ aux_sym_9390 D δ u := mem_of_list_lem_57 σ (by simp)

theorem aux_mem_lem_1752 (σ : Perm (Fin 4)) : aux_sym_8883 D δ (u ∘ σ) ∈ aux_sym_9390 D δ u := mem_of_list_lem_57 σ (by simp)

theorem aux_sym_7110 (σ : Perm (Fin 4)) {c : F} (hc : c = 0 ∨ c = 1 ∨ c = 1 / 7 ∨ c = 1 / 8) :
    aux_sym_364 D (u ∘ σ) c ∈ aux_sym_9390 D δ u :=
  mem_of_list_lem_57 σ (by rcases hc with rfl | rfl | rfl | rfl <;> simp)

theorem aux_sym_3158 (σ : Perm (Fin 4)) {c : F} (hc : c = 0 ∨ c = 1 ∨ c = 1 / 7 ∨ c = 1 / 8) :
    aux_sym_3429 D δ (u ∘ σ) c ∈ aux_sym_9390 D δ u :=
  mem_of_list_lem_57 σ (by rcases hc with rfl | rfl | rfl | rfl <;> simp)

end

end AuxNs3356


namespace AuxNs3356

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
  {v : Valuation F Γ} {δ : F → F} {t : F}

theorem aux_le_lem_8639 (H : Loc D v δ t) : 0 < v t ∧ 1 ≤ (v t)⁻¹ := by
  have h0 : v t ≠ 0 := (Valuation.ne_zero_iff v).2 H.t0
  have hp : 0 < v t := lt_of_le_of_ne zero_le (Ne.symm h0)
  exact ⟨hp, (one_le_inv₀ hp).2 H.lt.le⟩

theorem aux_lem_5181 {x y : F} {a b : Γ} (hx : v x ≤ a) (hy : v y ≤ b) : v (x * y) ≤ a * b := by
  rw [map_mul]; exact mul_le_mul' hx hy

theorem aux_eq_lem_3736 {x y : F} (hy : v y = 1) : v (x / y) = v x := by
  rw [map_div₀, hy, div_one]

theorem aux_le_lem_8304 {x : F} (hx : v x ≤ 1) : v (x / t) ≤ (v t)⁻¹ := by
  rw [map_div₀, div_eq_mul_inv]; exact mul_le_of_le_one_left' hx

theorem aux_eq_lem_10994 (H : Loc D v δ t) {n : ℕ} (hn : (n : F) ≠ 0) : v (n : F) = 1 := by
  have e : (n : F) = algebraMap K F (n : K) := (map_natCast (algebraMap K F) n).symm
  rw [e]
  exact H.aux_sym_2745 _ (fun h => hn (by rw [e, h, map_zero]))

theorem aux_eq_lem_9255 [CharZero F] (H : Loc D v δ t) : v (2 : F) = 1 := by
  have h := aux_eq_lem_10994 H (n := 2) (by norm_num)
  simpa using h

theorem aux_le_lem_689 (H : Loc D v δ t) {g : F} (hg : g ≠ 0) : v (aux_sym_165 D g) ≤ (v t)⁻¹ := by
  have aux_sym_6589 : v g ≠ 0 := (Valuation.ne_zero_iff v).2 hg
  unfold aux_sym_165
  rw [map_div₀, div_eq_mul_inv]
  calc v (D g) * (v g)⁻¹ ≤ v g * (v t)⁻¹ * (v g)⁻¹ := mul_le_mul' (H.D1 g) le_rfl
    _ = (v t)⁻¹ := by rw [mul_right_comm, mul_inv_cancel₀ aux_sym_6589, one_mul]

theorem aux_le_lem_7995 (H : Loc D v δ t) {g : F} (hg : v g = 1) : v (aux_sym_165 D g) ≤ 1 := by
  unfold aux_sym_165; rw [map_div₀, hg, div_one]; exact H.aux_sym_1531 g hg.le

theorem aux_le_lem_317 (H : Loc D v δ t) {g : F} (hg : g ≠ 0) : v (δ g / g) ≤ 1 := by
  have aux_sym_6589 : v g ≠ 0 := (Valuation.ne_zero_iff v).2 hg
  rw [map_div₀, div_eq_mul_inv]
  calc v (δ g) * (v g)⁻¹ ≤ v g * (v g)⁻¹ := mul_le_mul' (H.δle g) le_rfl
    _ = 1 := mul_inv_cancel₀ aux_sym_6589

theorem aux_eq_lem_2604 {g G : F} (hg : g ≠ 0) (hG : G ≠ 0) :
    symbol D δ g G = δ g / g * aux_sym_165 D G - δ G / G * aux_sym_165 D g := by
  unfold symbol aux_sym_165; field_simp

theorem aux_le_lem_7269 [CharZero F] (H : Loc D v δ t) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0)
    (hl : v (lam D b) = 1) (B : Γ) (hB : 1 ≤ B) (hom : v (aux_sym_165 D (b 0 / b 1)) ≤ B) :
    v (aux_sym_8124 D δ b) ≤ B := by
  have hg : b 0 / b 1 ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have hG : b 1 / b 3 ≠ 0 := div_ne_zero (hb 1) (hb 3)
  unfold aux_sym_8124 aux_sym_4775
  rw [aux_eq_lem_3736 hl, aux_eq_lem_3736 (aux_eq_lem_9255 H), aux_eq_lem_2604 hg hG]
  apply Valuation.map_sub_le
  · calc _ ≤ 1 * 1 := aux_lem_5181 (aux_le_lem_317 H hg) (show v (aux_sym_165 D (b 1 / b 3)) ≤ 1 from le_of_eq hl)
      _ ≤ B := by rw [one_mul]; exact hB
  · calc _ ≤ 1 * B := aux_lem_5181 (aux_le_lem_317 H hG) hom
      _ = B := one_mul B

theorem aux_le_lem_9099 (H : Loc D v δ t) (b : Fin 4 → F) (hl : v (lam D b) = 1)
    (htA : v (aux_sym_6470 D b) ≤ (v t)⁻¹) (c : F) (hc : v c ≤ 1) :
    v (aux_sym_364 D b c) ≤ (v t)⁻¹ * (v t)⁻¹ := by
  have hP := (aux_le_lem_8639 H).2
  unfold aux_sym_364
  apply Valuation.map_add_le
  apply Valuation.map_add_le
  · calc v (aux_sym_6470 D b) ≤ (v t)⁻¹ * 1 := by rw [mul_one]; exact htA
      _ ≤ _ := mul_le_mul' le_rfl hP
  · rw [aux_eq_lem_3736 hl]
    calc v (D (aux_sym_6470 D b)) ≤ v (aux_sym_6470 D b) * (v t)⁻¹ := H.D1 _
      _ ≤ _ := mul_le_mul' htA le_rfl
  · calc _ ≤ 1 * ((v t)⁻¹ * (v t)⁻¹) :=
        aux_lem_5181 hc (by rw [map_pow, sq]; exact mul_le_mul' htA htA)
      _ = _ := one_mul _

theorem aux_le_lem_9313 (H : Loc D v δ t) (b : Fin 4 → F) (hl : v (lam D b) = 1)
    (htA : v (aux_sym_6470 D b) ≤ 1) (c : F) (hc : v c ≤ 1) : v (aux_sym_364 D b c) ≤ 1 := by
  unfold aux_sym_364
  apply Valuation.map_add_le
  apply Valuation.map_add_le
  · exact htA
  · rw [aux_eq_lem_3736 hl]; exact H.aux_sym_1531 _ htA
  · rw [map_mul, map_pow]; exact mul_le_one' hc (pow_le_one' htA 2)

theorem aux_eq_lem_2239 [CharZero F] (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) (hl : lam D b ≠ 0) (c : F) :
    aux_sym_3429 D δ b c = δ (aux_sym_6470 D b) - δ (b 1 / b 3) / (b 1 / b 3) * (aux_sym_364 D b c - aux_sym_6470 D b) +
      c * aux_sym_6470 D b * (δ (b 0 / b 1) / (b 0 / b 1)) := by
  have hg : b 0 / b 1 ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have hG : b 1 / b 3 ≠ 0 := div_ne_zero (hb 1) (hb 3)
  have aux_sym_989 := hb 0
  have hb1 := hb 1
  have h_step_52102 := hb 3
  have e1 : aux_sym_165 D (b 1 / b 3) = lam D b := rfl
  have e2 : aux_sym_165 D (b 0 / b 1) = aux_sym_6470 D b * lam D b := by
    show aux_sym_165 D (b 0 / b 1) = aux_sym_165 D (b 0 / b 1) / lam D b * lam D b
    field_simp
  unfold aux_sym_3429 aux_sym_364 aux_sym_8124 aux_sym_4775
  rw [aux_eq_lem_2604 hg hG, e1, e2]
  generalize δ (aux_sym_6470 D b) = aux_sym_8729
  generalize D (aux_sym_6470 D b) = aux_sym_5471
  generalize aux_sym_6470 D b = T
  field_simp
  ring

theorem aux_le_lem_7689 [CharZero F] (H : Loc D v δ t) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0)
    (hl : v (lam D b) = 1) (B : Γ) (_hB : 1 ≤ B) (htA : v (aux_sym_6470 D b) ≤ B) (c : F)
    (hc : v c ≤ 1) : v (aux_sym_3429 D δ b c) ≤ max (v (aux_sym_364 D b c)) B := by
  have h_step_17229 : lam D b ≠ 0 := (Valuation.ne_zero_iff v).1 (by rw [hl]; exact one_ne_zero)
  have hg : b 0 / b 1 ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have hG : b 1 / b 3 ≠ 0 := div_ne_zero (hb 1) (hb 3)
  rw [aux_eq_lem_2239 b hb h_step_17229 c]
  apply Valuation.map_add_le
  apply Valuation.map_sub_le
  · exact ((H.δle _).trans htA).trans (le_max_right _ _)
  · calc _ ≤ 1 * max (v (aux_sym_364 D b c)) B :=
        aux_lem_5181 (aux_le_lem_317 H hG) (Valuation.map_sub_le v (le_max_left _ _) (htA.trans (le_max_right _ _)))
      _ = _ := one_mul _
  · calc _ ≤ 1 * B * 1 := aux_lem_5181 (aux_lem_5181 hc htA) (aux_le_lem_317 H hg)
      _ ≤ _ := by rw [one_mul, mul_one]; exact le_max_right _ _

theorem aux_le_lem_6642 [CharZero F] (H : Loc D v δ t) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) (m : ℕ)
    (hm0 : 0 < m) (hm : v (b 0 / b 1) = v t ^ m) (hl : v (lam D b) = 1) :
    v (aux_sym_364 D b ((m : F)⁻¹)) ≤ (v t)⁻¹ := by
  obtain ⟨hp, hP⟩ := aux_le_lem_8639 H
  have hg : b 0 / b 1 ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have aux_sym_9449 := H.t0
  have aux_sym_1617 : (m : F) ≠ 0 := Nat.cast_ne_zero.2 hm0.ne'
  have h_step_17229 : lam D b ≠ 0 := (Valuation.ne_zero_iff v).1 (by rw [hl]; exact one_ne_zero)
  obtain ⟨h, hh⟩ : ∃ h, h = b 0 / b 1 / t ^ m := ⟨_, rfl⟩
  have h_step_41484 : v h = 1 := by
    rw [hh, map_div₀, hm, map_pow, div_self (pow_ne_zero _ hp.ne')]
  have h0 : h ≠ 0 := (Valuation.ne_zero_iff v).1 (by rw [h_step_41484]; exact one_ne_zero)
  have h_step_52012 : b 0 / b 1 = t ^ m * h := by
    rw [hh]; field_simp
  obtain ⟨β, hβ⟩ : ∃ β, β = D h / h := ⟨_, rfl⟩
  have hO : aux_sym_165 D (b 0 / b 1) = m * D t / t + β := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [hβ]
    unfold aux_sym_165
    rw [h_step_52012, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    push_cast
    field_simp
    ring
  have aux_sym_9857 : D (aux_sym_165 D (b 0 / b 1)) = m * D (D t) / t - m * D t ^ 2 / t ^ 2 + D β := by
    rw [hO, map_add D, Derivation.leibniz_div, Derivation.leibniz, Derivation.map_natCast]
    simp only [smul_eq_mul, mul_zero, add_zero]
    field_simp
  have aux_sym_1439 : aux_sym_364 D b ((m : F)⁻¹) = (m * D t / t + β) / lam D b -
      (m * D t / t + β) * D (lam D b) / lam D b ^ 3 +
      (m * D (D t) / t + 2 * D t * β / t + D β + β ^ 2 / m) / lam D b ^ 2 := by
    have htA : aux_sym_6470 D b = aux_sym_165 D (b 0 / b 1) / lam D b := rfl
    unfold aux_sym_364
    rw [htA, Derivation.leibniz_div, aux_sym_9857, hO]
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [aux_sym_1439]
  have h_step_21322 : v (D t) ≤ 1 := H.aux_sym_1531 t H.lt.le
  have h_step_43868 : v (D (D t)) ≤ 1 := H.aux_sym_1531 _ h_step_21322
  have h_step_10953 : v β ≤ 1 := by rw [hβ, map_div₀, h_step_41484, div_one]; exact H.aux_sym_1531 h h_step_41484.le
  have h_step_28697 : v (D β) ≤ 1 := H.aux_sym_1531 _ h_step_10953
  have hvm : v (m : F) = 1 := aux_eq_lem_10994 H aux_sym_1617
  have h_step_33471 : v (m * D t / t + β) ≤ (v t)⁻¹ := by rw [← hO]; exact aux_le_lem_689 H hg
  have h_step_44293 : v (D (lam D b)) ≤ 1 := H.aux_sym_1531 _ hl.le
  have h_step_27671 : v (lam D b ^ 3) = 1 := by rw [map_pow, hl, one_pow]
  have aux_sym_7560 : v (lam D b ^ 2) = 1 := by rw [map_pow, hl, one_pow]
  apply Valuation.map_add_le
  apply Valuation.map_sub_le
  · rw [aux_eq_lem_3736 hl]; exact h_step_33471
  · rw [aux_eq_lem_3736 h_step_27671]
    calc _ ≤ (v t)⁻¹ * 1 := aux_lem_5181 h_step_33471 h_step_44293
      _ = _ := mul_one _
  · rw [aux_eq_lem_3736 aux_sym_7560]
    apply Valuation.map_add_le
    apply Valuation.map_add_le
    apply Valuation.map_add_le
    · apply aux_le_lem_8304
      calc _ ≤ 1 * 1 := aux_lem_5181 hvm.le h_step_43868
        _ = 1 := one_mul 1
    · apply aux_le_lem_8304
      calc _ ≤ 1 * 1 * 1 := aux_lem_5181 (aux_lem_5181 (aux_eq_lem_9255 H).le h_step_21322) h_step_10953
        _ = 1 := by rw [one_mul, one_mul]
    · exact h_step_28697.trans hP
    · rw [map_div₀, hvm, div_one, map_pow]; exact (pow_le_one' h_step_10953 2).trans hP

theorem aux_eq_zero_lem_564 [CharZero F] (H : Loc D v δ t) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) (m : ℕ)
    (hm : v (b 0 / b 1) = v t ^ m) (h_step_21739 : v (b 1 / b 3) = 1) (hl : v (lam D b) = 1) :
    v (aux_sym_6470 D b) ≤ (v t)⁻¹ ∧ v (aux_sym_8124 D δ b) ≤ (v t)⁻¹ ∧
    (∀ c : F, v c ≤ 1 → v (aux_sym_364 D b c) ≤ (v t ^ 2)⁻¹) ∧
    (∀ c : F, v c ≤ 1 → v (aux_sym_3429 D δ b c) ≤ max (v (aux_sym_364 D b c)) (v t)⁻¹) ∧
    (m = 0 → v (aux_sym_6470 D b) ≤ 1 ∧ v (aux_sym_8124 D δ b) ≤ 1 ∧
      ∀ c : F, v c ≤ 1 → v (aux_sym_364 D b c) ≤ 1 ∧ v (aux_sym_3429 D δ b c) ≤ 1) ∧
    (0 < m → v (aux_sym_364 D b ((m : F)⁻¹)) ≤ (v t)⁻¹) := by
  obtain ⟨hp, hP⟩ := aux_le_lem_8639 H
  have hg : b 0 / b 1 ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have htA : v (aux_sym_6470 D b) ≤ (v t)⁻¹ := by
    show v (aux_sym_165 D (b 0 / b 1) / lam D b) ≤ _
    rw [aux_eq_lem_3736 hl]; exact aux_le_lem_689 H hg
  refine ⟨htA, aux_le_lem_7269 H b hb hl _ hP (aux_le_lem_689 H hg), fun c hc => ?_,
    fun c hc => aux_le_lem_7689 H b hb hl _ hP htA c hc, fun h0 => ?_,
    fun hm0 => aux_le_lem_6642 H b hb m hm0 hm hl⟩
  · rw [← inv_pow, sq]; exact aux_le_lem_9099 H b hl htA c hc
  · have hm1 : v (b 0 / b 1) = 1 := by rw [hm, h0, pow_zero]
    have hom : v (aux_sym_165 D (b 0 / b 1)) ≤ 1 := aux_le_lem_7995 H hm1
    have h_step_46097 : v (aux_sym_6470 D b) ≤ 1 := by
      show v (aux_sym_165 D (b 0 / b 1) / lam D b) ≤ _
      rw [aux_eq_lem_3736 hl]; exact hom
    refine ⟨h_step_46097, aux_le_lem_7269 H b hb hl 1 le_rfl hom, fun c hc => ⟨aux_le_lem_9313 H b hl h_step_46097 c hc, ?_⟩⟩
    exact (aux_le_lem_7689 H b hb hl 1 le_rfl h_step_46097 c hc).trans (max_le (aux_le_lem_9313 H b hl h_step_46097 c hc) le_rfl)

end

end AuxNs3356

namespace AuxNs3356

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem aux_sym_233 {a : Γ} (h : a ≠ 0) : 0 < a := lt_of_le_of_ne zero_le' (Ne.symm h)

theorem aux_eq_lem_1593 (v : Valuation F Γ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_9748 (v (x * y)) = aux_sym_9748 (v x) + aux_sym_9748 (v y) := by
  rw [map_mul]; exact aux_lem_10337 ((Valuation.ne_zero_iff v).2 hx) ((Valuation.ne_zero_iff v).2 hy)

theorem aux_eq_lem_12639 (v : Valuation F Γ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_9748 (v (x / y)) = aux_sym_9748 (v x) - aux_sym_9748 (v y) := by
  rw [map_div₀]; exact aux_eq_lem_12649 ((Valuation.ne_zero_iff v).2 hx) ((Valuation.ne_zero_iff v).2 hy)

theorem aux_eq_lem_14155 (v : Valuation F Γ) (x : F) (n : ℕ) : aux_sym_9748 (v (x ^ n)) = n * aux_sym_9748 (v x) := by
  rw [map_pow]; exact aux_eq_lem_11043 _ n


def aux_sym_10311 : Perm (Fin 4) := swap 0 2 * swap 1 3

theorem aux_eq_lem_10592 (f : Fin 4 → F) : aux_sym_648 f = f ∘ aux_sym_10311 := by
  funext i; fin_cases i <;> rfl

theorem aux_eq_lem_1238 (f : Fin 4 → F) : aux_sym_648 (aux_sym_648 f) = f := by
  funext i; fin_cases i <;> rfl

theorem aux_eq_lem_4404 (u : Fin 4 → F) (τ : Perm (Fin 4)) : aux_sym_648 (u ∘ τ) = u ∘ ⇑(τ * aux_sym_10311) := by
  rw [aux_eq_lem_10592, Perm.coe_mul]; rfl

theorem aux_sym_896 (w : Valuation F Γ) (f : Fin 4 → F) (i : Fin 4) : w (f i) ≤ aux_sym_4 w f :=
  Finset.le_sup (f := fun j => w (f j)) (Finset.mem_univ i)

theorem eq_of_valuation_lem_186 (w : Valuation F Γ) (f : Fin 4 → F) : ∃ i, aux_sym_4 w f = w (f i) := by
  obtain ⟨i, -, h⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun j => w (f j))
  exact ⟨i, h⟩

theorem aux_sym_7268 (w : Valuation F Γ) (f : Fin 4 → F) (τ : Perm (Fin 4)) :
    aux_sym_4 w (f ∘ τ) = aux_sym_4 w f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => aux_sym_896 w f (τ i)
  · refine Finset.sup_le fun i _ => ?_
    have := aux_sym_896 w (f ∘ τ) (τ.symm i)
    simpa using this

theorem aux_sym_2500 {w : Valuation F Γ} {b : Fin 4 → F} (aux_sym_3145 : w (b 0) ≤ w (b 1))
    (h23 : w (b 2) ≤ w (b 3)) : aux_sym_4 w b = w (b 1) ∨ aux_sym_4 w b = w (b 3) := by
  obtain ⟨i, hi⟩ := eq_of_valuation_lem_186 w b
  match i, hi with
  | 0, hi => exact Or.inl (le_antisymm (hi.trans_le aux_sym_3145) (aux_sym_896 w b 1))
  | 1, hi => exact Or.inl hi
  | 2, hi => exact Or.inr (le_antisymm (hi.trans_le h23) (aux_sym_896 w b 3))
  | 3, hi => exact Or.inr hi

theorem aux_eq_lem_16065 {g : F} (hg : g ≠ 0) : aux_sym_165 D g⁻¹ = -aux_sym_165 D g := by
  simp only [aux_sym_165, Derivation.leibniz_inv, smul_eq_mul]
  field_simp

structure aux_sym_340 (D : Derivation K F F) (w v : Valuation F Γ) (δ : F → F) (t : F)
    (u : Fin 4 → F) : Prop where
  loc : Loc D v δ t
  aux_sym_9334 : ∀ g, aux_sym_6360 (v g) = 0
  aux_sym_3879 : aux_sym_9748 (v t) = 1
  tr : ∀ g ∈ finsetDef_2 D δ u, aux_sym_9748 (w g) = aux_sym_9748 (v g) ∧ (w g ≤ 1 → v g ≤ 1)
  aux_sym_1733 : ∀ c : K, aux_sym_9748 (w (algebraMap K F c)) = 0
  aux_sym_5049 : ∀ c : K, aux_sym_9748 (v (algebraMap K F c)) = 0
  aux_sym_4409 : w 7 = 1
  ne : ∀ i, u i ≠ 0
  off : ∀ i j, i ≠ j → u i + u j ≠ 0
  aux_sym_2072 : ∀ i, aux_sym_9748 (v (u i)) - aux_sym_9748 (aux_sym_4 v u) = 0 ∨ 7 ≤ aux_sym_9748 (v (u i)) - aux_sym_9748 (aux_sym_4 v u)

section
variable [CharZero F] {w v : Valuation F Γ} {δ : F → F} {t : F} {u : Fin 4 → F}

theorem aux_sym_340.aux_sym_3925 (E : aux_sym_340 D w v δ t u) {g : F} (hg : g ∈ aux_sym_9390 D δ u) : aux_sym_1065 w v g :=
  (E.tr g (aux_mem_lem_438 hg)).1

theorem aux_sym_340.aux_sym_10015 (E : aux_sym_340 D w v δ t u) (n : ℕ) : aux_sym_1065 w v (n : F) := by
  have := aux_sym_1065.aux_sym_2745 E.aux_sym_1733 E.aux_sym_5049 (n : K); simpa using this

theorem aux_sym_340.aux_lem_474 (E : aux_sym_340 D w v δ t u) {x : F} (n : ℤ) :
    v x ≤ v t ^ n ↔ (x ≠ 0 → n ≤ aux_sym_9748 (v x)) := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [iff_of_valuation_lem_22 E.aux_sym_9334 E.aux_sym_3879 hx]; exact ⟨fun h _ => h, fun h => h hx⟩

theorem aux_sym_340.aux_le_lem_10173 (E : aux_sym_340 D w v δ t u) {x : F} (h : v x ≤ 1) (hx : x ≠ 0) : 0 ≤ aux_sym_9748 (v x) :=
  (E.aux_lem_474 0).1 (by rwa [zpow_zero]) hx

theorem aux_sym_340.aux_le_lem_8582 (E : aux_sym_340 D w v δ t u) {x : F} (h : v x ≤ (v t)⁻¹) (hx : x ≠ 0) :
    -1 ≤ aux_sym_9748 (v x) :=
  (E.aux_lem_474 (-1)).1 (by rwa [zpow_neg_one]) hx

theorem aux_sym_340.aux_le_lem_9468 (E : aux_sym_340 D w v δ t u) {x : F} (h : v x ≤ (v t ^ 2)⁻¹) (hx : x ≠ 0) :
    -2 ≤ aux_sym_9748 (v x) :=
  (E.aux_lem_474 (-2)).1 (by simpa [zpow_neg] using h) hx

theorem aux_sym_340.aux_sym_7789 (E : aux_sym_340 D w v δ t u) {n : ℕ} (hn : n ≠ 0) : v (n : F) = 1 := by
  have ho : aux_sym_9748 (v (n : F)) = 0 := by have := E.aux_sym_5049 (n : K); simpa using this
  rw [eq_of_valuation_lem_383 E.aux_sym_9334 E.aux_sym_3879 (Nat.cast_ne_zero.2 hn), ho, zpow_zero]

theorem aux_sym_340.aux_sym_277 (E : aux_sym_340 D w v δ t u) {x y : F} (hx : x ∈ aux_sym_9390 D δ u) (hy : y ∈ aux_sym_9390 D δ u)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (h : aux_sym_9748 (v y) < aux_sym_9748 (v x)) : w x < w y := by
  by_contra hc
  simp only [not_lt] at hc
  have h1 : w (y / x) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (aux_sym_233 ((Valuation.ne_zero_iff w).2 hx0))]; exact hc
  have h2 := (E.tr _ (aux_mem_lem_2656 hy hx hx0)).2 h1
  have h3 := E.aux_le_lem_10173 h2 (div_ne_zero hy0 hx0)
  rw [aux_eq_lem_12639 v hy0 hx0] at h3
  omega

theorem aux_sym_340.aux_le_lem_3760 (E : aux_sym_340 D w v δ t u) {x y : F} (hx : x ∈ aux_sym_9390 D δ u) (hy : y ∈ aux_sym_9390 D δ u)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (h : w x ≤ w y) : aux_sym_9748 (v y) ≤ aux_sym_9748 (v x) := by
  by_contra hc; simp only [not_le] at hc
  exact absurd h (not_le.2 (E.aux_sym_277 hy hx hy0 hx0 hc))

theorem aux_sym_340.aux_sym_10365 (E : aux_sym_340 D w v δ t u) {x : F} (hx : aux_sym_1065 w v x)
    (h : x ≠ 0 → 0 ≤ aux_sym_9748 (v x)) : 0 ≤ aux_sym_9748 (w x) := by
  by_cases h0 : x = 0
  · rw [h0, map_zero, aux_sym_8994]
  · rw [show aux_sym_9748 (w x) = aux_sym_9748 (v x) from hx]; exact h h0

theorem aux_sym_340.aux_sym_4199 (E : aux_sym_340 D w v δ t u) {a c : F} (ha : aux_sym_1065 w v a) (hc : aux_sym_1065 w v c)
    (hac : aux_sym_1065 w v (a + c)) (hlt : v a < v c) : w (a + c) = w c := by
  have ha' : aux_sym_9748 (w a) = aux_sym_9748 (v a) := ha
  have hc' : aux_sym_9748 (w c) = aux_sym_9748 (v c) := hc
  have h_step_51276 : aux_sym_9748 (w (a + c)) = aux_sym_9748 (v (a + c)) := hac
  by_cases ha0 : a = 0
  · rw [ha0, zero_add]
  have hc0 : c ≠ 0 := by
    rintro rfl; rw [map_zero] at hlt; exact not_lt_zero hlt
  have h_step_36113 : v (a + c) = v c := Valuation.map_add_eq_of_lt_right v hlt
  have aux_sym_1338 : aux_sym_9748 (v a) ≠ aux_sym_9748 (v c) := by
    intro h
    exact hlt.ne (aux_eq_lem_15955 ((Valuation.ne_zero_iff v).2 ha0) ((Valuation.ne_zero_iff v).2 hc0)
      (by rw [E.aux_sym_9334, E.aux_sym_9334]) h)
  rcases lt_trichotomy (w a) (w c) with h | h | h
  · exact Valuation.map_add_eq_of_lt_right w h
  · exact absurd (by rw [← ha', ← hc', h]) aux_sym_1338
  · exfalso
    have h1 : w (a + c) = w a := Valuation.map_add_eq_of_lt_left w h
    apply aux_sym_1338
    rw [← ha', ← h1, h_step_51276, h_step_36113]

theorem aux_sym_340.aux_le_lem_67 (E : aux_sym_340 D w v δ t u) (i : Fin 4) : aux_sym_9748 (aux_sym_4 v u) ≤ aux_sym_9748 (v (u i)) := by
  rcases E.aux_sym_2072 i with h | h <;> omega

theorem aux_sym_340.aux_eq_lem_210 (E : aux_sym_340 D w v δ t u) : ∃ j, aux_sym_9748 (aux_sym_4 v u) = aux_sym_9748 (v (u j)) := by
  obtain ⟨j, hj⟩ := eq_of_valuation_lem_186 v u; exact ⟨j, by rw [hj]⟩

theorem aux_sym_9110 {δ : F → F} {b : Fin 4 → F} {τ : Perm (Fin 4)} (hb : b = u ∘ τ) (i : Fin 4) :
    b i ∈ aux_sym_9390 D δ u := by
  rw [hb]; exact aux_mem_lem_2061 (τ i)

theorem aux_sym_340.aux_sym_6407 (E : aux_sym_340 D w v δ t u) {b : Fin 4 → F} {τ : Perm (Fin 4)} (hb : b = u ∘ τ)
    (i : Fin 4) : b i ≠ 0 ∧ aux_sym_9748 (aux_sym_4 v u) ≤ aux_sym_9748 (v (b i)) ∧
      (aux_sym_9748 (v (b i)) - aux_sym_9748 (aux_sym_4 v u) = 0 ∨ 7 ≤ aux_sym_9748 (v (b i)) - aux_sym_9748 (aux_sym_4 v u)) := by
  subst hb; exact ⟨E.ne _, E.aux_le_lem_67 (τ i), E.aux_sym_2072 (τ i)⟩

theorem aux_sym_340.aux_eq_lem_1359 (E : aux_sym_340 D w v δ t u) {b : Fin 4 → F} {τ : Perm (Fin 4)} (hb : b = u ∘ τ)
    {j : Fin 4} (hj : ∀ i, w (b i) ≤ w (b j)) : aux_sym_9748 (v (b j)) = aux_sym_9748 (aux_sym_4 v u) := by
  obtain ⟨k, hk⟩ := E.aux_eq_lem_210
  have h1 : aux_sym_9748 (v (b j)) ≤ aux_sym_9748 (v (b (τ.symm k))) :=
    E.aux_le_lem_3760 (aux_sym_9110 hb _) (aux_sym_9110 hb _) (E.aux_sym_6407 hb _).1 (E.aux_sym_6407 hb _).1 (hj _)
  have h2 : b (τ.symm k) = u k := by rw [hb]; simp
  rw [h2] at h1
  have := (E.aux_sym_6407 hb j).2.1
  omega

theorem aux_sym_9365 {v : Valuation F Γ} {δ : F → F} {t : F} (H : Loc D v δ t) (h2 : v (2 : F) = 1)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : v (aux_sym_4775 D δ g h) ≤ (v t)⁻¹ := by
  have h_step_9735 := (Valuation.ne_zero_iff v).2 hg
  have h_step_41484 := (Valuation.ne_zero_iff v).2 hh
  have hnum : v (δ g * D h - δ h * D g) ≤ v g * v h * (v t)⁻¹ := by
    apply Valuation.map_sub_le
    · rw [map_mul]
      calc v (δ g) * v (D h) ≤ v g * (v h * (v t)⁻¹) := mul_le_mul' (H.δle g) (H.D1 h)
        _ = v g * v h * (v t)⁻¹ := (mul_assoc _ _ _).symm
    · rw [map_mul]
      calc v (δ h) * v (D g) ≤ v h * (v g * (v t)⁻¹) := mul_le_mul' (H.δle h) (H.D1 g)
        _ = v g * v h * (v t)⁻¹ := by rw [← mul_assoc, mul_comm (v h)]
  have hgh : v g * v h ≠ 0 := mul_ne_zero h_step_9735 h_step_41484
  simp only [aux_sym_4775, symbol, map_div₀, map_mul, h2, div_one]
  calc v (δ g * D h - δ h * D g) / (v g * v h) ≤ v g * v h * (v t)⁻¹ / (v g * v h) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' hnum le_rfl
    _ = (v t)⁻¹ := by rw [mul_comm (v g * v h), mul_div_assoc, div_self hgh, mul_one]

theorem aux_sym_340.aux_eq_lem_14667 (E : aux_sym_340 D w v δ t u) (τ : Perm (Fin 4)) {b : Fin 4 → F} (hb : b = u ∘ τ)
    {L Θ : Γ} (aux_sym_3145 : w (b 0) ≤ w (b 1)) (h3 : w (b 3) = aux_sym_4 w b) (hH : AuxNs6656 D w δ b Θ)
    (hΘ : Θ ≠ 0) (h_step_13920 : aux_sym_9748 Θ = 0) (hL : w (lam D b) = L) (h_step_15150 : aux_sym_9748 L = 0) (h_step_14704 : L ≠ 0) :
    aux_sym_9748 (v (b 1)) = aux_sym_9748 (v (b 3)) := by
  have aux_sym_768 : ∀ i, b i ∈ aux_sym_9390 D δ u := aux_sym_9110 hb
  have bne : ∀ i, b i ≠ 0 := fun i => (E.aux_sym_6407 hb i).1
  have aux_sym_1026 : ∀ i, aux_sym_1065 w v (b i) := fun i => E.aux_sym_3925 (aux_sym_768 i)
  have h_step_27707 : aux_sym_9748 (v (b 3)) = aux_sym_9748 (aux_sym_4 v u) := E.aux_eq_lem_1359 hb (j := 3) (fun i => h3 ▸ aux_sym_896 w b i)
  have h13 : aux_sym_9748 (v (b 3)) ≤ aux_sym_9748 (v (b 1)) :=
    E.aux_le_lem_3760 (aux_sym_768 1) (aux_sym_768 3) (bne 1) (bne 3) (h3 ▸ aux_sym_896 w b 1)
  have h_step_42554 : aux_sym_9748 (v (b 1)) ≤ aux_sym_9748 (v (b 0)) := E.aux_le_lem_3760 (aux_sym_768 0) (aux_sym_768 1) (bne 0) (bne 1) aux_sym_3145
  have hk := (E.aux_sym_6407 hb 1).2.2
  have h_step_6516 : aux_sym_9748 (w (b 1 / b 3)) = aux_sym_9748 (v (b 1 / b 3)) := (aux_sym_1026 1).aux_decl_448 (aux_sym_1026 3)
  have aux_sym_4070 : aux_sym_9748 (w (lam D b)) = aux_sym_9748 (v (lam D b)) := by
    have : aux_sym_1065 w v (lam D b) := by rw [hb]; exact E.aux_sym_3925 (aux_mem_lem_1582 (τ 1) (τ 3))
    exact this
  have h_step_17229 : lam D b ≠ 0 := by intro h0; rw [h0, map_zero] at hL; exact h_step_14704 hL.symm
  have hlo : aux_sym_9748 (v (lam D b)) = 0 := by rw [← aux_sym_4070, hL, h_step_15150]
  have h_step_50178 : w (b 1 / b 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (div_ne_zero (bne 1) (bne 3))
  have hlast := (hH h3).2.2.2.2
  split_ifs at hlast with hA
  · have h_step_54353 : b 1 * aux_sym_8883 D δ b / lam D b ≠ 0 := by
      intro h0
      rw [h0, map_zero, zero_pow two_ne_zero] at hlast
      exact mul_ne_zero hΘ h_step_50178 hlast.symm
    have tX : aux_sym_9748 (w (b 1 * aux_sym_8883 D δ b / lam D b)) = aux_sym_9748 (v (b 1 * aux_sym_8883 D δ b / lam D b)) := by
      have : aux_sym_1065 w v (aux_sym_8883 D δ b) := by rw [hb]; exact E.aux_sym_3925 (aux_mem_lem_1752 τ)
      have : aux_sym_1065 w v (lam D b) := aux_sym_4070
      exact ((aux_sym_1026 1).mul ‹aux_sym_1065 w v (aux_sym_8883 D δ b)›).aux_decl_448 this
    have he := congrArg aux_sym_9748 hlast
    rw [aux_eq_lem_11043, aux_lem_10337 hΘ h_step_50178, h_step_13920, h_step_6516, tX, aux_eq_lem_12639 v (bne 1) (bne 3)] at he
    have hs0 : b 0 + b 1 ≠ 0 := by rw [hb]; exact E.off _ _ (by simp)
    have h_step_41509 : b 1 / b 3 ≠ 0 := div_ne_zero (bne 1) (bne 3)
    have h_step_8519 : (b 0 + b 1) / b 3 ≠ 0 := div_ne_zero hs0 (bne 3)
    have hXe : b 1 * aux_sym_8883 D δ b / lam D b =
        (b 0 + b 1) * aux_sym_4775 D δ (b 1 / b 3) ((b 0 + b 1) / b 3) / (b 3 * lam D b) := by
      have := bne 1; have := bne 3
      simp only [aux_sym_8883]; field_simp
    have hj0 : aux_sym_4775 D δ (b 1 / b 3) ((b 0 + b 1) / b 3) ≠ 0 := by
      intro h0; apply h_step_54353; rw [hXe, h0]; ring
    have h_step_13812 := E.aux_le_lem_8582 (aux_sym_9365 E.loc (by simpa using E.aux_sym_7789 (n := 2) (by norm_num)) h_step_41509 h_step_8519) hj0
    have aux_sym_8090 : aux_sym_9748 (v (b 1)) ≤ aux_sym_9748 (v (b 0 + b 1)) := by
      refine (E.aux_lem_474 _).1 ?_ hs0
      apply Valuation.map_add_le
      · exact (E.aux_lem_474 _).2 (fun _ => h_step_42554)
      · exact (E.aux_lem_474 _).2 (fun _ => le_refl _)
    rw [hXe, aux_eq_lem_12639 v (mul_ne_zero hs0 hj0) (mul_ne_zero (bne 3) h_step_17229), aux_eq_lem_1593 v hs0 hj0,
      aux_eq_lem_1593 v (bne 3) h_step_17229, hlo] at he
    omega
  · have he := congrArg aux_sym_9748 hlast
    rw [h_step_6516, h_step_13920, aux_eq_lem_12639 v (bne 1) (bne 3)] at he
    omega

theorem aux_sym_340.aux_ne_zero_lem_610 (E : aux_sym_340 D w v δ t u) (τ : Perm (Fin 4)) {b : Fin 4 → F} (hb : b = u ∘ τ)
    {L Θ : Γ} (aux_sym_3145 : w (b 0) ≤ w (b 1)) (h23 : w (b 2) ≤ w (b 3))
    (hS : w (b 0 + b 1) < aux_sym_4 w b) (hsum : w (b 2 + b 3) = w (b 0 + b 1))
    (hH : AuxNs6656 D w δ b Θ) (h_step_47210 : AuxNs6656 D w δ (aux_sym_648 b) Θ) (hΘ : Θ ≠ 0) (h_step_13920 : aux_sym_9748 Θ = 0)
    (hL : w (lam D b) = L) (hL' : w (lam D (aux_sym_648 b)) = L) (h_step_14704 : L ≠ 0) (h_step_15150 : aux_sym_9748 L = 0) :
    aux_sym_9748 (w (b 1 / b 3)) = 0 ∧ 0 ≤ aux_sym_9748 (aux_sym_9215 D w δ b) ∧
    (8 ∣ aux_sym_9748 (w (b 0 / b 1)) → 0 ≤ aux_sym_9748 (w (b 0 / b 1 * aux_sym_6470 D b ^ 8)) ∧
      0 ≤ aux_sym_9748 (w (b 0 / b 1 * aux_sym_8124 D δ b ^ 8))) ∧
    (w (b 0) < w (b 1) → w (b 2) = w (b 3)) ∧
    (w (b 2) = w (b 3) → 0 ≤ aux_sym_9748 (aux_sym_6603 D w b)) ∧
    (aux_sym_9748 (w (b 0 / b 1)) ≠ 0 → w (b 0) < w (b 1) ∧
      (aux_sym_9215 D w δ b ≠ 0 → aux_sym_9748 (aux_sym_9215 D w δ b) = 0 → aux_sym_9748 (w (b 0 / b 1)) = 8 ∧
        aux_sym_9215 D w δ b = w (b 0 * b 1 * (aux_sym_6470 D b * aux_sym_8124 D δ b / 4) ^ 4 / b 3 ^ 2) ∧
        aux_sym_6603 D w b = w (b 0 * b 1 * (aux_sym_6470 D b ^ 2 / 8) ^ 4 / b 3 ^ 2)) ∧
      (aux_sym_6603 D w b ≠ 0 → aux_sym_9748 (aux_sym_6603 D w b) = 0 → aux_sym_9748 (w (b 0 / b 1)) = 8 ∧
        aux_sym_6603 D w b = w (b 0 * b 1 * (aux_sym_6470 D b ^ 2 / 8) ^ 4 / b 3 ^ 2))) := by
  have aux_sym_768 : ∀ i, b i ∈ aux_sym_9390 D δ u := aux_sym_9110 hb
  have bne : ∀ i, b i ≠ 0 := fun i => (E.aux_sym_6407 hb i).1
  have aux_sym_1026 : ∀ i, aux_sym_1065 w v (b i) := fun i => E.aux_sym_3925 (aux_sym_768 i)
  have hA : aux_sym_9748 (v (b 1)) = aux_sym_9748 (v (b 3)) := by
    rcases aux_sym_2500 aux_sym_3145 h23 with h | h
    · have hb' : aux_sym_648 b = u ∘ ⇑(τ * aux_sym_10311) := by rw [hb, aux_eq_lem_4404]
      have hn : aux_sym_4 w (aux_sym_648 b) = aux_sym_4 w b := by rw [aux_eq_lem_10592, aux_sym_7268]
      have h' := E.aux_eq_lem_14667 (τ * aux_sym_10311) hb' (L := L)  (Θ := Θ) h23 (by rw [hn]; exact h.symm) h_step_47210 hΘ
        h_step_13920 hL' h_step_15150 h_step_14704
      exact h'.symm
    · exact E.aux_eq_lem_14667 τ hb aux_sym_3145 h.symm hH hΘ h_step_13920 hL h_step_15150 h_step_14704
  have h_step_40022 : aux_sym_9748 (v (b 1)) = aux_sym_9748 (aux_sym_4 v u) := by
    rcases aux_sym_2500 aux_sym_3145 h23 with h | h
    · exact E.aux_eq_lem_1359 hb (j := 1) (fun i => h ▸ aux_sym_896 w b i)
    · rw [hA]; exact E.aux_eq_lem_1359 hb (j := 3) (fun i => h ▸ aux_sym_896 w b i)
  have h_step_27707 : aux_sym_9748 (v (b 3)) = aux_sym_9748 (aux_sym_4 v u) := by rw [← hA]; exact h_step_40022
  have h_step_42554 : aux_sym_9748 (v (b 1)) ≤ aux_sym_9748 (v (b 0)) := E.aux_le_lem_3760 (aux_sym_768 0) (aux_sym_768 1) (bne 0) (bne 1) aux_sym_3145
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = aux_sym_9748 (v (b 0)) - aux_sym_9748 (aux_sym_4 v u) :=
    ⟨(aux_sym_9748 (v (b 0)) - aux_sym_9748 (aux_sym_4 v u)).toNat, Int.toNat_of_nonneg (by omega)⟩
  have h_step_18030 : m = 0 ∨ 7 ≤ m := by have := (E.aux_sym_6407 hb 0).2.2; omega
  have hom : aux_sym_9748 (v (b 0 / b 1)) = m := by rw [aux_eq_lem_12639 v (bne 0) (bne 1), h_step_40022, hm]
  have h_step_31256 : aux_sym_9748 (w (b 0 / b 1)) = m := by
    have : aux_sym_9748 (w (b 0 / b 1)) = aux_sym_9748 (v (b 0 / b 1)) := (aux_sym_1026 0).aux_decl_448 (aux_sym_1026 1)
    rw [this, hom]
  have hvm : v (b 0 / b 1) = v t ^ m := by
    rw [eq_of_valuation_lem_383 E.aux_sym_9334 E.aux_sym_3879 (div_ne_zero (bne 0) (bne 1)), hom, zpow_natCast]
  have h_step_46759 : v (b 1 / b 3) = 1 := by
    rw [eq_of_valuation_lem_383 E.aux_sym_9334 E.aux_sym_3879 (div_ne_zero (bne 1) (bne 3)), aux_eq_lem_12639 v (bne 1) (bne 3), hA, sub_self,
      zpow_zero]
  have aux_sym_5232 : aux_sym_1065 w v (lam D b) := by rw [hb]; exact E.aux_sym_3925 (aux_mem_lem_1582 (τ 1) (τ 3))
  have h_step_17229 : lam D b ≠ 0 := by intro h0; rw [h0, map_zero] at hL; exact h_step_14704 hL.symm
  have h_step_756 : v (lam D b) = 1 := by
    rw [eq_of_valuation_lem_383 E.aux_sym_9334 E.aux_sym_3879 h_step_17229, ← show aux_sym_9748 (w (lam D b)) = aux_sym_9748 (v (lam D b)) from aux_sym_5232, hL, h_step_15150,
      zpow_zero]
  obtain ⟨h_step_46232, h_step_5995, h_step_6821, h_step_30338, aux_sym_2105, aux_sym_998⟩ := aux_eq_zero_lem_564 E.loc b bne m hvm h_step_46759 h_step_756
  have h_step_50289 : aux_sym_1065 w v (aux_sym_6470 D b) := by
    rw [hb]; exact (E.aux_sym_3925 (aux_mem_lem_1582 (τ 0) (τ 1))).aux_decl_448 (E.aux_sym_3925 (aux_mem_lem_1582 (τ 1) (τ 3)))
  have h_step_37822 : aux_sym_1065 w v (aux_sym_8124 D δ b) := by rw [hb]; exact E.aux_sym_3925 (aux_mem_lem_1133 τ)
  have h_step_10435 : ∀ c : F, (c = 0 ∨ c = 1 ∨ c = 1 / 7 ∨ c = 1 / 8) → aux_sym_1065 w v (aux_sym_364 D b c) := by
    intro c hc; rw [hb]; exact E.aux_sym_3925 (aux_sym_7110 τ hc)
  have h_step_14997 : ∀ c : F, (c = 0 ∨ c = 1 ∨ c = 1 / 7 ∨ c = 1 / 8) → aux_sym_1065 w v (aux_sym_3429 D δ b c) := by
    intro c hc; rw [hb]; exact E.aux_sym_3925 (aux_sym_3158 τ hc)
  have h_step_6727 : v (1 / 7 : F) = 1 := by
    rw [map_div₀, map_one, show (7 : F) = ((7 : ℕ) : F) by norm_num, E.aux_sym_7789 (by norm_num), div_one]
  have hv1 : v (1 : F) ≤ 1 := le_of_eq (map_one v)
  have aux_sym_10642 : v (0 : F) ≤ 1 := by rw [map_zero]; exact zero_le'
  have hlt : 0 < m → w (b 0) < w (b 1) := fun h =>
    E.aux_sym_277 (aux_sym_768 0) (aux_sym_768 1) (bne 0) (bne 1) (by omega)
  have h_step_1774 : m = 7 → v (aux_sym_364 D b (1 / 7)) ≤ (v t)⁻¹ := by
    intro h7; have := aux_sym_998 (by omega); subst h7; simpa [one_div] using this
  have h_step_39993 : m = 8 → v (aux_sym_364 D b (1 / 8)) ≤ (v t)⁻¹ := by
    intro h_step_21241; have := aux_sym_998 (by omega); subst h_step_21241; simpa [one_div] using this
  have h_step_6967 : v t ≠ 0 := (Valuation.ne_zero_iff v).2 E.loc.t0
  have hπ : (v t)⁻¹ ≤ (v t ^ 2)⁻¹ := by
    rw [inv_le_inv₀ (aux_sym_233 h_step_6967) (aux_sym_233 (pow_ne_zero 2 h_step_6967))]
    calc v t ^ 2 = v t * v t := sq _
      _ ≤ v t * 1 := mul_le_mul' le_rfl E.loc.lt.le
      _ = v t := mul_one _
  have h_step_34414 : v t ^ (-1 : ℤ) < v t ^ (-2 : ℤ) :=
    zpow_lt_zpow_right_of_lt_one₀ (aux_sym_233 h_step_6967) E.loc.lt (by norm_num)
  have h_step_28378 : v (1 / 8 : F) = 1 := by
    rw [map_div₀, map_one, show (8 : F) = ((8 : ℕ) : F) by norm_num, E.aux_sym_7789 (by norm_num), div_one]
  have h_step_7607 : ∀ i, w (b i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).2 (bne i)
  have h_step_38675 : aux_sym_1065 w v (56 : F) := by simpa using E.aux_sym_10015 56
  have h_step_45161 : aux_sym_1065 w v (28 : F) := by simpa using E.aux_sym_10015 28
  have h_step_36647 : aux_sym_9748 (v (56 : F)) = 0 := by
    rw [show (56 : F) = ((56 : ℕ) : F) by norm_num, E.aux_sym_7789 (by norm_num), aux_lem_10182]
  have h_step_34615 : aux_sym_9748 (v (28 : F)) = 0 := by
    rw [show (28 : F) = ((28 : ℕ) : F) by norm_num, E.aux_sym_7789 (by norm_num), aux_lem_10182]
  have Ha : aux_sym_9748 (w (b 1 / b 3)) = 0 := by
    rw [show aux_sym_9748 (w (b 1 / b 3)) = aux_sym_9748 (v (b 1 / b 3)) from (aux_sym_1026 1).aux_decl_448 (aux_sym_1026 3),
      aux_eq_lem_12639 v (bne 1) (bne 3), hA, sub_self]
  have h_step_50828 : w (b 0) < w (b 1) → aux_sym_4 w b = w (b 3) ∧ w (b 2) = w (b 3) := by
    intro h
    have e1 : w (b 0 + b 1) = w (b 1) := Valuation.map_add_eq_of_lt_right w h
    have hn : aux_sym_4 w b = w (b 3) := by
      rcases aux_sym_2500 aux_sym_3145 h23 with h' | h'
      · rw [e1, h'] at hS; exact absurd hS (lt_irrefl _)
      · exact h'
    refine ⟨hn, ?_⟩
    by_contra aux_sym_8036
    have h2 : w (b 2) < w (b 3) := lt_of_le_of_ne h23 aux_sym_8036
    have e2 : w (b 2 + b 3) = w (b 3) := Valuation.map_add_eq_of_lt_right w h2
    rw [e2, e1] at hsum
    rw [e1, hn, hsum] at hS
    exact lt_irrefl _ hS
  have h_step_40425 : 0 ≤ aux_sym_9748 (aux_sym_9215 D w δ b) := by
    obtain ⟨j, hj, h_step_45832⟩ : ∃ j, aux_sym_4 w b = w (b j) ∧ aux_sym_9748 (v (b j)) = aux_sym_9748 (aux_sym_4 v u) := by
      rcases aux_sym_2500 aux_sym_3145 h23 with h | h
      · exact ⟨1, h, h_step_40022⟩
      · exact ⟨3, h, h_step_27707⟩
    have key : ∀ c : F, (c = 0 ∨ c = 1 / 7) → (0 < m → c = 1 / 7) →
        0 ≤ aux_sym_9748 (w (b 0 * b 1 * aux_sym_3429 D δ b c ^ 4) / aux_sym_4 w b ^ 2) := by
      intro c hc aux_sym_7610
      rw [hj, ← map_pow, ← map_div₀]
      have hvc : v c ≤ 1 := by rcases hc with rfl | rfl; exact aux_sym_10642; exact h_step_6727.le
      have aux_sym_3296 : aux_sym_1065 w v (aux_sym_3429 D δ b c) := h_step_14997 c (by rcases hc with rfl | rfl <;> simp)
      apply E.aux_sym_10365 ((((aux_sym_1026 0).mul (aux_sym_1026 1)).mul (aux_sym_3296.pow 4)).aux_decl_448 ((aux_sym_1026 j).pow 2))
      intro hx
      have hy0 : aux_sym_3429 D δ b c ≠ 0 := by intro h0; apply hx; rw [h0]; ring
      rw [aux_eq_lem_12639 v (mul_ne_zero (mul_ne_zero (bne 0) (bne 1)) (pow_ne_zero _ hy0))
        (pow_ne_zero _ (bne j)), aux_eq_lem_1593 v (mul_ne_zero (bne 0) (bne 1)) (pow_ne_zero _ hy0),
        aux_eq_lem_1593 v (bne 0) (bne 1), aux_eq_lem_14155, aux_eq_lem_14155, h_step_45832, h_step_40022]
      rcases h_step_18030 with h0 | h7
      · have := E.aux_le_lem_10173 ((aux_sym_2105 h0).2.2 c hvc).2 hy0
        push_cast; omega
      · by_cases h_step_32990 : m = 7
        · have h_step_39693 := aux_sym_7610 (by omega); subst h_step_39693
          have h2 : v (aux_sym_3429 D δ b (1 / 7)) ≤ (v t)⁻¹ :=
            (h_step_30338 (1 / 7) h_step_6727.le).trans (max_le (h_step_1774 h_step_32990) le_rfl)
          have := E.aux_le_lem_8582 h2 hy0
          push_cast; omega
        · have h2 : v (aux_sym_3429 D δ b c) ≤ (v t ^ 2)⁻¹ := (h_step_30338 c hvc).trans (max_le (h_step_6821 c hvc) hπ)
          have := E.aux_le_lem_9468 h2 hy0
          push_cast; omega
    unfold aux_sym_9215
    split_ifs with hc
    · exact key _ (Or.inr rfl) (fun _ => rfl)
    · exact key _ (Or.inl rfl) (fun h => absurd (hlt h) hc)
  have Hc : 8 ∣ aux_sym_9748 (w (b 0 / b 1)) → 0 ≤ aux_sym_9748 (w (b 0 / b 1 * aux_sym_6470 D b ^ 8)) ∧
      0 ≤ aux_sym_9748 (w (b 0 / b 1 * aux_sym_8124 D δ b ^ 8)) := by
    intro h_step_21241
    rw [h_step_31256] at h_step_21241
    have h_step_38544 : m = 0 ∨ 8 ≤ m := by omega
    constructor
    · apply E.aux_sym_10365 (((aux_sym_1026 0).aux_decl_448 (aux_sym_1026 1)).mul (h_step_50289.pow 8))
      intro hx
      have h0 : aux_sym_6470 D b ≠ 0 := by intro h0; apply hx; rw [h0]; ring
      rw [aux_eq_lem_1593 v (div_ne_zero (bne 0) (bne 1)) (pow_ne_zero _ h0), aux_eq_lem_14155, hom]
      rcases h_step_38544 with h | h
      · have := E.aux_le_lem_10173 (aux_sym_2105 h).1 h0; push_cast; omega
      · have := E.aux_le_lem_8582 h_step_46232 h0; push_cast; omega
    · apply E.aux_sym_10365 (((aux_sym_1026 0).aux_decl_448 (aux_sym_1026 1)).mul (h_step_37822.pow 8))
      intro hx
      have h0 : aux_sym_8124 D δ b ≠ 0 := by intro h0; apply hx; rw [h0]; ring
      rw [aux_eq_lem_1593 v (div_ne_zero (bne 0) (bne 1)) (pow_ne_zero _ h0), aux_eq_lem_14155, hom]
      rcases h_step_38544 with h | h
      · have := E.aux_le_lem_10173 (aux_sym_2105 h).2.1 h0; push_cast; omega
      · have := E.aux_le_lem_8582 h_step_5995 h0; push_cast; omega
  have aux_sym_1830 : w (b 2) = w (b 3) → 0 ≤ aux_sym_9748 (aux_sym_6603 D w b) := by
    intro h_step_51975
    have h2n : aux_sym_9748 (v (b 2)) = aux_sym_9748 (aux_sym_4 v u) := by
      have := congrArg aux_sym_9748 h_step_51975
      rw [show aux_sym_9748 (w (b 2)) = aux_sym_9748 (v (b 2)) from aux_sym_1026 2,
        show aux_sym_9748 (w (b 3)) = aux_sym_9748 (v (b 3)) from aux_sym_1026 3] at this
      omega
    have key : ∀ c : F, (c = 1 ∨ c = 1 / 7) → (0 < m → c = 1 / 7) →
        0 ≤ aux_sym_9748 (w (b 0 * b 1 * b 3 * aux_sym_364 D b c ^ 4 / b 2 ^ 3)) := by
      intro c hc aux_sym_7610
      have hvc : v c ≤ 1 := by rcases hc with rfl | rfl; exact hv1; exact h_step_6727.le
      have aux_sym_3296 : aux_sym_1065 w v (aux_sym_364 D b c) := h_step_10435 c (by rcases hc with rfl | rfl <;> simp)
      apply E.aux_sym_10365 (((((aux_sym_1026 0).mul (aux_sym_1026 1)).mul (aux_sym_1026 3)).mul (aux_sym_3296.pow 4)).aux_decl_448 ((aux_sym_1026 2).pow 3))
      intro hx
      have h_step_18726 : aux_sym_364 D b c ≠ 0 := by intro h0; apply hx; rw [h0]; ring
      have h_step_18781 := mul_ne_zero (bne 0) (bne 1)
      have h_step_33315 := mul_ne_zero h_step_18781 (bne 3)
      rw [aux_eq_lem_12639 v (mul_ne_zero h_step_33315 (pow_ne_zero _ h_step_18726)) (pow_ne_zero _ (bne 2)),
        aux_eq_lem_1593 v h_step_33315 (pow_ne_zero _ h_step_18726), aux_eq_lem_1593 v h_step_18781 (bne 3), aux_eq_lem_1593 v (bne 0) (bne 1),
        aux_eq_lem_14155, aux_eq_lem_14155, h_step_40022, h_step_27707, h2n]
      rcases h_step_18030 with h0 | h7
      · have := E.aux_le_lem_10173 ((aux_sym_2105 h0).2.2 c hvc).1 h_step_18726
        push_cast; omega
      · by_cases h_step_32990 : m = 7
        · have h_step_39693 := aux_sym_7610 (by omega); subst h_step_39693
          have := E.aux_le_lem_8582 (h_step_1774 h_step_32990) h_step_18726
          push_cast; omega
        · have := E.aux_le_lem_9468 (h_step_6821 c hvc) h_step_18726
          push_cast; omega
    unfold aux_sym_6603
    split_ifs with hc
    · exact key _ (Or.inr rfl) (fun _ => rfl)
    · exact key _ (Or.inl rfl) (fun h => absurd (hlt h) hc)
  have aux_sym_8701 : aux_sym_9748 (w (b 0 / b 1)) ≠ 0 → w (b 0) < w (b 1) ∧
      (aux_sym_9215 D w δ b ≠ 0 → aux_sym_9748 (aux_sym_9215 D w δ b) = 0 → aux_sym_9748 (w (b 0 / b 1)) = 8 ∧
        aux_sym_9215 D w δ b = w (b 0 * b 1 * (aux_sym_6470 D b * aux_sym_8124 D δ b / 4) ^ 4 / b 3 ^ 2) ∧
        aux_sym_6603 D w b = w (b 0 * b 1 * (aux_sym_6470 D b ^ 2 / 8) ^ 4 / b 3 ^ 2)) ∧
      (aux_sym_6603 D w b ≠ 0 → aux_sym_9748 (aux_sym_6603 D w b) = 0 → aux_sym_9748 (w (b 0 / b 1)) = 8 ∧
        aux_sym_6603 D w b = w (b 0 * b 1 * (aux_sym_6470 D b ^ 2 / 8) ^ 4 / b 3 ^ 2)) := by
    intro h_step_10306
    rw [h_step_31256] at h_step_10306 ⊢
    have mpos : 0 < m := by omega
    have h_step_21696 := hlt mpos
    obtain ⟨hn3, h_step_51975⟩ := h_step_50828 h_step_21696
    have h2n : aux_sym_9748 (v (b 2)) = aux_sym_9748 (aux_sym_4 v u) := by
      have := congrArg aux_sym_9748 h_step_51975
      rw [show aux_sym_9748 (w (b 2)) = aux_sym_9748 (v (b 2)) from aux_sym_1026 2,
        show aux_sym_9748 (w (b 3)) = aux_sym_9748 (v (b 3)) from aux_sym_1026 3] at this
      omega
    have aux_sym_5223 : aux_sym_9215 D w δ b = w (b 0 * b 1 * aux_sym_3429 D δ b (1 / 7) ^ 4 / b 3 ^ 2) := by
      unfold aux_sym_9215; rw [if_pos h_step_21696, hn3, ← map_pow, ← map_div₀]
    have aux_sym_3994 : aux_sym_6603 D w b = w (b 0 * b 1 * b 3 * aux_sym_364 D b (1 / 7) ^ 4 / b 2 ^ 3) := by
      unfold aux_sym_6603; rw [if_pos h_step_21696]
    have h_step_38833 : aux_sym_364 D b (1 / 7) = aux_sym_364 D b (1 / 8) + aux_sym_6470 D b ^ 2 / 56 := by unfold aux_sym_364; ring
    have h_step_18951 : aux_sym_3429 D δ b (1 / 7) = aux_sym_3429 D δ b (1 / 8) + aux_sym_6470 D b * aux_sym_8124 D δ b / 28 := by
      unfold aux_sym_3429; ring
    have h_step_41337 := h_step_10435 (1 / 7) (by simp)
    have h_step_10189 := h_step_10435 (1 / 8) (by simp)
    have h_step_48942 := h_step_14997 (1 / 7) (by simp)
    have h_step_29911 := h_step_14997 (1 / 8) (by simp)
    have h_step_32801 : aux_sym_1065 w v (aux_sym_6470 D b ^ 2 / 56) := (h_step_50289.pow 2).aux_decl_448 h_step_38675
    have h_step_29064 : aux_sym_1065 w v (aux_sym_6470 D b * aux_sym_8124 D δ b / 28) := (h_step_50289.mul h_step_37822).aux_decl_448 h_step_45161
    have dom : ∀ x : F, v x ≤ (v t)⁻¹ → ∀ y : F, y ≠ 0 → aux_sym_9748 (v y) = -2 → v x < v y := by
      intro x hx y hy hyo
      rw [eq_of_valuation_lem_383 E.aux_sym_9334 E.aux_sym_3879 hy, hyo]
      exact lt_of_le_of_lt (by rwa [zpow_neg_one]) h_step_34414
    have h_step_52430 : m = 8 → aux_sym_6470 D b ≠ 0 → aux_sym_9748 (v (aux_sym_6470 D b)) = -1 →
        aux_sym_6603 D w b = w (b 0 * b 1 * (aux_sym_6470 D b ^ 2 / 8) ^ 4 / b 3 ^ 2) := by
      intro h_step_21241 aux_sym_9449 hto
      have hy : aux_sym_6470 D b ^ 2 / 56 ≠ 0 := div_ne_zero (pow_ne_zero _ aux_sym_9449) (by norm_num)
      have hyo : aux_sym_9748 (v (aux_sym_6470 D b ^ 2 / 56)) = -2 := by
        rw [aux_eq_lem_12639 v (pow_ne_zero _ aux_sym_9449) (by norm_num), aux_eq_lem_14155, hto, h_step_36647]; norm_num
      have hW : w (aux_sym_364 D b (1 / 7)) = w (aux_sym_6470 D b ^ 2 / 56) := by
        rw [h_step_38833]
        exact E.aux_sym_4199 h_step_10189 h_step_32801 (by rw [← h_step_38833]; exact h_step_41337) (dom _ (h_step_39993 h_step_21241) _ hy hyo)
      have e1 : b 0 * b 1 * b 3 * aux_sym_364 D b (1 / 7) ^ 4 / b 2 ^ 3 =
          b 0 * b 1 / b 3 ^ 2 * (b 3 / b 2) ^ 3 * aux_sym_364 D b (1 / 7) ^ 4 := by
        have := bne 2; have := bne 3; field_simp
      have e2 : b 0 * b 1 * (aux_sym_6470 D b ^ 2 / 8) ^ 4 / b 3 ^ 2 =
          b 0 * b 1 / b 3 ^ 2 * (aux_sym_6470 D b ^ 2 / 56 * 7) ^ 4 := by ring
      have h32 : w (b 3 / b 2) = 1 := by rw [map_div₀, h_step_51975, div_self (h_step_7607 3)]
      rw [aux_sym_3994, e1, e2]
      simp only [map_mul, map_pow]
      rw [hW, h32, E.aux_sym_4409]
      simp only [one_pow, mul_one]
    refine ⟨h_step_21696, ?_, ?_⟩
    · intro hy0 hyo
      have h_step_24675 : aux_sym_3429 D δ b (1 / 7) ≠ 0 := by intro h0; apply hy0; rw [aux_sym_5223, h0]; simp
      have h_step_51180 : (m : ℤ) + 4 * aux_sym_9748 (v (aux_sym_3429 D δ b (1 / 7))) = 0 := by
        rw [aux_sym_5223, show aux_sym_9748 (w (b 0 * b 1 * aux_sym_3429 D δ b (1 / 7) ^ 4 / b 3 ^ 2)) =
          aux_sym_9748 (v (b 0 * b 1 * aux_sym_3429 D δ b (1 / 7) ^ 4 / b 3 ^ 2)) from
          (((aux_sym_1026 0).mul (aux_sym_1026 1)).mul (h_step_48942.pow 4)).aux_decl_448 ((aux_sym_1026 3).pow 2)] at hyo
        rw [aux_eq_lem_12639 v (mul_ne_zero (mul_ne_zero (bne 0) (bne 1)) (pow_ne_zero _ h_step_24675))
          (pow_ne_zero _ (bne 3)), aux_eq_lem_1593 v (mul_ne_zero (bne 0) (bne 1)) (pow_ne_zero _ h_step_24675),
          aux_eq_lem_1593 v (bne 0) (bne 1), aux_eq_lem_14155, aux_eq_lem_14155, h_step_40022, h_step_27707] at hyo
        push_cast at hyo; omega
      have hy2 := E.aux_le_lem_9468 ((h_step_30338 _ h_step_6727.le).trans (max_le (h_step_6821 _ h_step_6727.le) hπ)) h_step_24675
      have h_step_26300 : m = 7 → -1 ≤ aux_sym_9748 (v (aux_sym_3429 D δ b (1 / 7))) := fun h7 =>
        E.aux_le_lem_8582 ((h_step_30338 _ h_step_6727.le).trans (max_le (h_step_1774 h7) le_rfl)) h_step_24675
      have h_step_38544 : m = 8 := by
        by_cases h7 : m = 7
        · have := h_step_26300 h7; omega
        · omega
      have h_step_50254 : aux_sym_9748 (v (aux_sym_3429 D δ b (1 / 7))) = -2 := by omega
      have h_step_35764 : v (aux_sym_3429 D δ b (1 / 8)) ≤ (v t)⁻¹ :=
        (h_step_30338 _ h_step_28378.le).trans (max_le (h_step_39993 h_step_38544) le_rfl)
      have h_step_12261 : v (aux_sym_3429 D δ b (1 / 7)) = v t ^ (-2 : ℤ) := by
        rw [eq_of_valuation_lem_383 E.aux_sym_9334 E.aux_sym_3879 h_step_24675, h_step_50254]
      have h_step_8410 : v (aux_sym_3429 D δ b (1 / 8)) < v (aux_sym_3429 D δ b (1 / 7)) := by
        rw [h_step_12261]; exact lt_of_le_of_lt (by rwa [zpow_neg_one]) h_step_34414
      have aux_sym_3332 : v (aux_sym_6470 D b * aux_sym_8124 D δ b / 28) = v (aux_sym_3429 D δ b (1 / 7)) := by
        have : aux_sym_6470 D b * aux_sym_8124 D δ b / 28 = aux_sym_3429 D δ b (1 / 7) - aux_sym_3429 D δ b (1 / 8) := by
          rw [h_step_18951]; ring
        rw [this, Valuation.map_sub_swap, Valuation.map_sub_eq_of_lt_right v h_step_8410]
      have h_step_12647 : aux_sym_6470 D b * aux_sym_8124 D δ b / 28 ≠ 0 := by
        intro h0; rw [h0, map_zero] at aux_sym_3332; exact h_step_24675 ((Valuation.zero_iff v).1 aux_sym_3332.symm)
      have aux_sym_9449 : aux_sym_6470 D b ≠ 0 := by intro h0; apply h_step_12647; rw [h0]; ring
      have hj0 : aux_sym_8124 D δ b ≠ 0 := by intro h0; apply h_step_12647; rw [h0]; ring
      have h_step_38680 : aux_sym_9748 (v (aux_sym_6470 D b)) + aux_sym_9748 (v (aux_sym_8124 D δ b)) = -2 := by
        have := congrArg aux_sym_9748 aux_sym_3332
        rw [aux_eq_lem_12639 v (mul_ne_zero aux_sym_9449 hj0) (by norm_num), aux_eq_lem_1593 v aux_sym_9449 hj0, h_step_34615, h_step_50254] at this
        omega
      have hto := E.aux_le_lem_8582 h_step_46232 aux_sym_9449
      have h_step_45832 := E.aux_le_lem_8582 h_step_5995 hj0
      have hW : w (aux_sym_3429 D δ b (1 / 7)) = w (aux_sym_6470 D b * aux_sym_8124 D δ b / 28) := by
        rw [h_step_18951]
        exact E.aux_sym_4199 h_step_29911 h_step_29064 (by rw [← h_step_18951]; exact h_step_48942) (by rw [aux_sym_3332]; exact h_step_8410)
      refine ⟨by omega, ?_, h_step_52430 h_step_38544 aux_sym_9449 (by omega)⟩
      have aux_sym_7858 : b 0 * b 1 * aux_sym_3429 D δ b (1 / 7) ^ 4 / b 3 ^ 2 =
          b 0 * b 1 / b 3 ^ 2 * aux_sym_3429 D δ b (1 / 7) ^ 4 := by ring
      have aux_sym_755 : b 0 * b 1 * (aux_sym_6470 D b * aux_sym_8124 D δ b / 4) ^ 4 / b 3 ^ 2 =
          b 0 * b 1 / b 3 ^ 2 * (aux_sym_6470 D b * aux_sym_8124 D δ b / 28 * 7) ^ 4 := by ring
      rw [aux_sym_5223, aux_sym_7858, aux_sym_755]
      simp only [map_mul, map_pow]
      rw [hW, E.aux_sym_4409]
      simp only [mul_one]
    · intro h_step_18726 h_step_49849
      have h_step_55400 : aux_sym_364 D b (1 / 7) ≠ 0 := by intro h0; apply h_step_18726; rw [aux_sym_3994, h0]; simp
      have h_step_18781 := mul_ne_zero (bne 0) (bne 1)
      have h_step_33315 := mul_ne_zero h_step_18781 (bne 3)
      have h_step_51180 : (m : ℤ) + 4 * aux_sym_9748 (v (aux_sym_364 D b (1 / 7))) = 0 := by
        rw [aux_sym_3994, show aux_sym_9748 (w (b 0 * b 1 * b 3 * aux_sym_364 D b (1 / 7) ^ 4 / b 2 ^ 3)) =
          aux_sym_9748 (v (b 0 * b 1 * b 3 * aux_sym_364 D b (1 / 7) ^ 4 / b 2 ^ 3)) from
          ((((aux_sym_1026 0).mul (aux_sym_1026 1)).mul (aux_sym_1026 3)).mul (h_step_41337.pow 4)).aux_decl_448 ((aux_sym_1026 2).pow 3)] at h_step_49849
        rw [aux_eq_lem_12639 v (mul_ne_zero h_step_33315 (pow_ne_zero _ h_step_55400)) (pow_ne_zero _ (bne 2)),
          aux_eq_lem_1593 v h_step_33315 (pow_ne_zero _ h_step_55400), aux_eq_lem_1593 v h_step_18781 (bne 3), aux_eq_lem_1593 v (bne 0) (bne 1),
          aux_eq_lem_14155, aux_eq_lem_14155, h_step_40022, h_step_27707, h2n] at h_step_49849
        push_cast at h_step_49849; omega
      have hz2 := E.aux_le_lem_9468 (h_step_6821 _ h_step_6727.le) h_step_55400
      have h_step_43238 : m = 7 → -1 ≤ aux_sym_9748 (v (aux_sym_364 D b (1 / 7))) := fun h7 => E.aux_le_lem_8582 (h_step_1774 h7) h_step_55400
      have h_step_38544 : m = 8 := by
        by_cases h7 : m = 7
        · have := h_step_43238 h7; omega
        · omega
      have h_step_24955 : aux_sym_9748 (v (aux_sym_364 D b (1 / 7))) = -2 := by omega
      have htA : aux_sym_6470 D b ≠ 0 ∧ aux_sym_9748 (v (aux_sym_6470 D b)) = -1 := by
        by_contra hc
        have hle : v (aux_sym_6470 D b ^ 2 / 56) ≤ v t ^ (-1 : ℤ) := by
          rw [E.aux_lem_474]
          intro hx
          have aux_sym_9449 : aux_sym_6470 D b ≠ 0 := by intro h0; apply hx; rw [h0]; ring
          have := E.aux_le_lem_8582 h_step_46232 aux_sym_9449
          have h' : aux_sym_9748 (v (aux_sym_6470 D b)) ≠ -1 := fun h => hc ⟨aux_sym_9449, h⟩
          rw [aux_eq_lem_12639 v (pow_ne_zero _ aux_sym_9449) (by norm_num), aux_eq_lem_14155, h_step_36647]
          push_cast; omega
        have hz : v (aux_sym_364 D b (1 / 7)) ≤ v t ^ (-1 : ℤ) := by
          rw [h_step_38833]; exact Valuation.map_add_le v (by rw [zpow_neg_one]; exact h_step_39993 h_step_38544) hle
        have := (E.aux_lem_474 _).1 hz h_step_55400
        omega
      exact ⟨by omega, h_step_52430 h_step_38544 htA.1 htA.2⟩
  exact ⟨Ha, h_step_40425, Hc, fun h => (h_step_50828 h).2, aux_sym_1830, aux_sym_8701⟩

end

theorem lt_of_valuation_lem_123 (w : Valuation F Γ) (u : Fin 4 → F) :
    aux_sym_9590 w u 0 = if w (u 1) < w (u 0) then u 1 else u 0 := by
  unfold aux_sym_9590; split_ifs <;> rfl

theorem lt_of_valuation_lem_128 (w : Valuation F Γ) (u : Fin 4 → F) :
    aux_sym_9590 w u 1 = if w (u 1) < w (u 0) then u 0 else u 1 := by
  unfold aux_sym_9590; split_ifs <;> rfl

theorem lt_of_valuation_lem_45 (w : Valuation F Γ) (u : Fin 4 → F) :
    aux_sym_9590 w u 2 = if w (u 3) < w (u 2) then u 3 else u 2 := by
  unfold aux_sym_9590; split_ifs <;> rfl

theorem lt_of_valuation_lem_121 (w : Valuation F Γ) (u : Fin 4 → F) :
    aux_sym_9590 w u 3 = if w (u 3) < w (u 2) then u 2 else u 3 := by
  unfold aux_sym_9590; split_ifs <;> rfl

theorem iff_of_valuation_lem_39 (w : Valuation F Γ) (u : Fin 4 → F) : ∃ τ : Perm (Fin 4),
    aux_sym_9590 w u = u ∘ ⇑τ ∧ w (aux_sym_9590 w u 0) ≤ w (aux_sym_9590 w u 1) ∧ w (aux_sym_9590 w u 2) ≤ w (aux_sym_9590 w u 3) ∧
    aux_sym_9590 w u 0 + aux_sym_9590 w u 1 = u 0 + u 1 ∧ aux_sym_9590 w u 2 + aux_sym_9590 w u 3 = u 2 + u 3 ∧
    (w (aux_sym_9590 w u 2) = w (aux_sym_9590 w u 3) ↔ w (u 2) = w (u 3)) := by
  refine ⟨(if w (u 1) < w (u 0) then swap 0 1 else 1) *
    (if w (u 3) < w (u 2) then swap 2 3 else 1), by unfold aux_sym_9590; rw [Perm.coe_mul], ?_⟩
  rw [lt_of_valuation_lem_123, lt_of_valuation_lem_128, lt_of_valuation_lem_45, lt_of_valuation_lem_121]
  by_cases h1 : w (u 1) < w (u 0) <;> by_cases h2 : w (u 3) < w (u 2) <;>
    simp only [h1, h2, ↓reduceIte]
  · exact ⟨h1.le, h2.le, add_comm _ _, add_comm _ _, eq_comm⟩
  · exact ⟨h1.le, not_lt.1 h2, add_comm _ _, trivial, trivial⟩
  · exact ⟨not_lt.1 h1, h2.le, trivial, add_comm _ _, eq_comm⟩
  · exact ⟨not_lt.1 h1, not_lt.1 h2, trivial, trivial, trivial⟩

theorem aux_decl_21 : auxDef_13461 := by
  unfold auxDef_13461 aux_sym_5167.AuxNs1603.auxDef_2306 aux_sym_8690
  intro K F _ _ _ _ _ D u hu S L Θ hN h_step_31185 d q hE
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨h_step_14704, h_step_15150, h_step_23845, h_step_13920, -, -, h_step_17529⟩ := hN
  obtain ⟨aux_sym_6910, hS, hH, h_step_47210⟩ := h_step_17529 d
  obtain ⟨v, aux_sym_10432, ⟨t, ht⟩, h_step_50115, h_step_32545, h_step_37996⟩ := hE
  have aux_sym_4409 : S.w d 7 = 1 := by
    have h_step_53095 : (7 : F) = algebraMap K F 7 := (map_ofNat (algebraMap K F) 7).symm
    have h_step_48093 : (7 : F) ≠ 0 := by norm_num
    have hw0 : S.aux_sym_6643 7 = 1 := by
      have h2 : S.aux_sym_6643 2 < 1 := S.small
      have h_step_21241 : S.aux_sym_6643 8 < 1 := by
        rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]
        exact pow_lt_one₀ zero_le' h2 (by norm_num)
      rw [show (7 : F) = 8 - 1 by norm_num,
        Valuation.map_sub_eq_of_lt_right _ (by rwa [map_one]), map_one]
    apply aux_eq_lem_15955 ((Valuation.ne_zero_iff _).2 h_step_48093) one_ne_zero
    · rw [S.size, hw0, aux_sym_1385]
    · rw [h_step_53095, S.const d, aux_lem_10182]
  have E : aux_sym_340 D (S.w d) v (S.δ d) t u :=
    { loc := aux_lem_25991 aux_sym_10432 ht h_step_50115 (fun g => (h_step_32545 g).1)
      aux_sym_9334 := aux_sym_10432.1
      aux_sym_3879 := ht
      tr := h_step_37996
      aux_sym_1733 := S.const d
      aux_sym_5049 := aux_sym_10432.2
      aux_sym_4409 := aux_sym_4409
      ne := hu.ne
      off := hu.off
      aux_sym_2072 := fun i => by have := h_step_31185 v aux_sym_10432 ⟨t, ht⟩ i; exact this }
  obtain ⟨τ, hB, aux_sym_3145, h23, h_step_23173, h_step_13929, -⟩ := iff_of_valuation_lem_39 (S.w d) u
  have h_step_14865 : u 0 + u 1 + u 2 + u 3 = 0 := by rw [← Fin.sum_univ_four]; exact hu.eq
  have hnB : aux_sym_4 (S.w d) (aux_sym_9590 (S.w d) u) = aux_sym_4 (S.w d) u := by rw [hB, aux_sym_7268]
  have hnA : aux_sym_4 (S.w d) (aux_sym_648 (aux_sym_9590 (S.w d) u)) = aux_sym_4 (S.w d) u := by
    rw [aux_eq_lem_10592, aux_sym_7268, hnB]
  have hsB : S.w d (aux_sym_9590 (S.w d) u 2 + aux_sym_9590 (S.w d) u 3) =
      S.w d (aux_sym_9590 (S.w d) u 0 + aux_sym_9590 (S.w d) u 1) := by
    rw [h_step_23173, h_step_13929, show u 2 + u 3 = -(u 0 + u 1) by linear_combination h_step_14865, Valuation.map_neg]
  have hSB : S.w d (aux_sym_9590 (S.w d) u 0 + aux_sym_9590 (S.w d) u 1) < aux_sym_4 (S.w d) (aux_sym_9590 (S.w d) u) := by
    rw [h_step_23173, hnB]; exact hS
  have h_step_22731 : S.w d (lam D (aux_sym_648 (aux_sym_9590 (S.w d) u))) = L := by
    have aux_sym_8036 : aux_sym_9590 (S.w d) u 1 / aux_sym_9590 (S.w d) u 3 ≠ 0 := by
      rw [hB]; exact div_ne_zero (hu.ne _) (hu.ne _)
    have : lam D (aux_sym_648 (aux_sym_9590 (S.w d) u)) = -lam D (aux_sym_9590 (S.w d) u) := by
      show aux_sym_165 D (aux_sym_9590 (S.w d) u 3 / aux_sym_9590 (S.w d) u 1) = -aux_sym_165 D (aux_sym_9590 (S.w d) u 1 / aux_sym_9590 (S.w d) u 3)
      rw [← inv_div, aux_eq_lem_16065 aux_sym_8036]
    rw [this, Valuation.map_neg, aux_sym_6910]
  have hA' : aux_sym_648 (aux_sym_9590 (S.w d) u) = u ∘ ⇑(τ * aux_sym_10311) := by rw [hB, aux_eq_lem_4404]
  have aux_sym_5883 := E.aux_ne_zero_lem_610 τ hB aux_sym_3145 h23 hSB hsB hH h_step_47210 h_step_23845 h_step_13920 aux_sym_6910 h_step_22731 h_step_14704 h_step_15150
  have aux_sym_4497 := E.aux_ne_zero_lem_610 (τ * aux_sym_10311) hA' h23 aux_sym_3145
    (by rw [hnA]; exact hsB.trans_lt (by rw [h_step_23173]; exact hS))
    hsB.symm h_step_47210 (by rw [aux_eq_lem_1238]; exact hH) h_step_23845 h_step_13920 h_step_22731
    (by rw [aux_eq_lem_1238]; exact aux_sym_6910) h_step_14704 h_step_15150
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · obtain ⟨aux_sym_9324, aux_sym_6256, aux_sym_491, -, -, aux_sym_6687⟩ := aux_sym_5883
    exact ⟨aux_sym_9324, aux_sym_6256, aux_sym_491, fun hm h1 h2 => ⟨((aux_sym_6687 hm).2.1 h1 h2).1, ((aux_sym_6687 hm).2.1 h1 h2).2.1⟩⟩
  · obtain ⟨aux_sym_9324, aux_sym_6256, aux_sym_491, -, -, aux_sym_6687⟩ := aux_sym_4497
    exact ⟨aux_sym_9324, aux_sym_6256, aux_sym_491, fun hm h1 h2 => ⟨((aux_sym_6687 hm).2.1 h1 h2).1, ((aux_sym_6687 hm).2.1 h1 h2).2.1⟩⟩

end AuxNs3356

theorem AuxNs3356 : auxDef_13461 := by
  exact AuxNs3356.aux_decl_21

end aux_sym_5167.AuxNs1603
