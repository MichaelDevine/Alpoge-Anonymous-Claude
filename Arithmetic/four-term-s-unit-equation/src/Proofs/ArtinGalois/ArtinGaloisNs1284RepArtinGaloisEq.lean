import Proofs.ArtinGalois.ArtinGaloisNs1284AbsSumNe

noncomputable section

namespace Arithmetic2.ArtinGaloisNs1284

open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 IntermediateField

namespace CombinatoricsGraphFinalNs

theorem artin_galois_eq_lem_7498 {α : Type} {p q : α → Prop} (h : ∀ x, p x ↔ q x) (hp : ∃ x, p x)
    (hq : ∃ x, q x) : hp.choose = hq.choose := by
  obtain rfl : p = q := funext fun x => propext (h x)
  rfl

section IsInjSumExistsPred6
variable {F : Type} [Field F]

theorem artin_galois_mem_lem_70 {N M : ℕ} {L : List F} (h : N ≤ M) : IsPolynomialRingsLePred30 N L ⊆ IsPolynomialRingsLePred30 M L := by
  rintro g ⟨e, he, rfl⟩
  exact ⟨e, fun i => (he i).trans (by exact_mod_cast h), rfl⟩

theorem artin_galois_mem_lem_838 {L : List F} {x : F} (hx : x ∈ L) : x ∈ IsPolynomialRingsLePred30 1 L := by
  obtain ⟨n, rfl⟩ := List.get_of_mem hx
  refine ⟨Pi.single n 1, fun i => ?_, ?_⟩
  · by_cases h : i = n
    · subst h; simp
    · simp [h]
  · rw [Finset.prod_eq_single n (fun b _ hb => by simp [hb]) (by simp)]
    simp

theorem artin_galois_mem_lem_1296 {L : List F} (N : ℕ) : (1 : F) ∈ IsPolynomialRingsLePred30 N L :=
  ⟨0, fun _ => by simp, by simp⟩

theorem artin_galois_mem_lem_826 {N : ℕ} {L : List F} {g : F} (hg : g ∈ IsPolynomialRingsLePred30 N L) : g⁻¹ ∈ IsPolynomialRingsLePred30 N L := by
  obtain ⟨e, he, rfl⟩ := hg
  refine ⟨-e, fun i => by simpa using he i, ?_⟩
  rw [← Finset.prod_inv_distrib]
  simp [zpow_neg]

theorem artin_galois_mem_lem_196 {N M : ℕ} {L : List F} {g h : F} (hg : g ∈ IsPolynomialRingsLePred30 N L)
    (hh : h ∈ IsPolynomialRingsLePred30 M L) (h0 : g * h ≠ 0) : g * h ∈ IsPolynomialRingsLePred30 (N + M) L := by
  obtain ⟨e, he, rfl⟩ := hg
  obtain ⟨e', matrix_linear_eq_zero_lem_1192, rfl⟩ := hh
  have hg0 := Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul h0)
  have infPlaceFinPlaceDiscrDef := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h0)
  refine ⟨e + e', fun i => ?_, ?_⟩
  · have h1 := abs_add_le (e i) (e' i)
    have h2 := he i
    have h3 := matrix_linear_eq_zero_lem_1192 i
    show |e i + e' i| ≤ ((N + M : ℕ) : ℤ)
    push_cast
    linarith
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hL : L.get i = 0
    · have h1 : e i = 0 := by
        by_contra coeff_ne_zero_of_val_lem
        exact hg0 i (Finset.mem_univ _) (by rw [hL, zero_zpow _ coeff_ne_zero_of_val_lem])
      have h2 : e' i = 0 := by
        by_contra coeff_ne_zero_of_val_lem
        exact infPlaceFinPlaceDiscrDef i (Finset.mem_univ _) (by rw [hL, zero_zpow _ coeff_ne_zero_of_val_lem])
      simp [h1, h2]
    · exact (zpow_add₀ hL _ _).symm

end IsInjSumExistsPred6

section Rep
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
  (w w' : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F)

def CoreArithmeticNs42 (N : ℕ) (f : Valuation F Γ → Γ) : Prop :=
  ∃ g ∈ IsPolynomialRingsLePred30 N (complex_analytic_eq_lem_98 D δ a ζ), f w = w g ∧ f w' = w' g

def PolynomialRingsNs852 (b : Fin 4 → F) : Prop := ∃ k i, b = coreArithmeticDef_182 k (lin_indep_exists_lem ζ i a)

variable {D w w' δ a ζ}

theorem artin_galois_eq_zero_lem_404 (b : Fin 4 → F) (i : Fin 4) : mvpoly_poly_coeff_ne_zero_lem D b i i = 0 := by simp [mvpoly_poly_coeff_ne_zero_lem]

theorem artin_galois_mem_lem_856 (i j : Fin 4) : mvpoly_poly_coeff_ne_zero_lem D a i j ∈ complex_analytic_eq_lem_98 D δ a ζ := by
  simp only [complex_analytic_eq_lem_98, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_finRange,
    List.mem_ofFn, true_and]
  exact Or.inl (Or.inr ⟨i, j, rfl⟩)

theorem artin_galois_mem_lem_496 (j : Fin 4) : a j ∈ complex_analytic_eq_lem_98 D δ a ζ := by
  simp only [complex_analytic_eq_lem_98, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_finRange,
    List.mem_ofFn, true_and]
  exact Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))

theorem artin_galois_mem_lem_1102 : (2 : F) ∈ complex_analytic_eq_lem_98 D δ a ζ := by
  simp [complex_analytic_eq_lem_98]

theorem artin_galois_mem_lem_1004 {b : Fin 4 → F} (hb : PolynomialRingsNs852 a ζ b) : ∀ x ∈
    ([artinGaloisDef_44 b, coreArithmeticDef_576 D δ b, coreArithmeticDef_394 D δ b, coreArithmeticDef_1270 D δ b, coreArithmeticDef_1270 D δ ![b 0, b 2, b 1, b 3]] ++
      List.ofFn (polynomial_rings_eq_lem D δ b)), x ∈ complex_analytic_eq_lem_98 D δ a ζ := by
  obtain ⟨k, i, rfl⟩ := hb
  intro x hx
  unfold complex_analytic_eq_lem_98
  exact List.mem_append.2 (Or.inr (List.mem_flatMap.2 ⟨i, List.mem_finRange _,
    List.mem_flatMap.2 ⟨k, List.mem_finRange _, hx⟩⟩))

theorem combinatorics_graph_eventually_lem_28 {N : ℕ} (hN : 1 ≤ N) : CoreArithmeticNs42 D w w' δ a ζ N fun _ => 0 :=
  ⟨mvpoly_poly_coeff_ne_zero_lem D a 0 0, artin_galois_mem_lem_70 hN (artin_galois_mem_lem_838 (artin_galois_mem_lem_856 0 0)), by simp [artin_galois_eq_zero_lem_404],
    by simp [artin_galois_eq_zero_lem_404]⟩

theorem artin_galois_eventually_lem_120 (N : ℕ) : CoreArithmeticNs42 D w w' δ a ζ N fun _ => 1 :=
  ⟨1, artin_galois_mem_lem_1296 N, by simp, by simp⟩

theorem artin_galois_prop_lem_2054 {N M : ℕ} {f : Valuation F Γ → Γ} (hf : CoreArithmeticNs42 D w w' δ a ζ N f) (h : N ≤ M) :
    CoreArithmeticNs42 D w w' δ a ζ M f :=
  let ⟨g, hg, h1, h2⟩ := hf; ⟨g, artin_galois_mem_lem_70 h hg, h1, h2⟩

theorem artin_galois_le_lem_1576 {x : F} (hx : x ∈ complex_analytic_eq_lem_98 D δ a ζ) : CoreArithmeticNs42 D w w' δ a ζ 1 fun v => v x :=
  ⟨x, artin_galois_mem_lem_838 hx, rfl, rfl⟩

theorem combinatorics_graph_eventually_lem_20 {N M : ℕ} {f h : Valuation F Γ → Γ} (hf : CoreArithmeticNs42 D w w' δ a ζ N f)
    (hh : CoreArithmeticNs42 D w w' δ a ζ M h) (hN : 1 ≤ N) : CoreArithmeticNs42 D w w' δ a ζ (N + M) fun v => f v * h v := by
  obtain ⟨g, hg, e1, e2⟩ := hf
  obtain ⟨g', hg', h_step_hyp_50370, h_finrank_eq_hyp_16⟩ := hh
  by_cases h0 : g * g' = 0
  · obtain ⟨z, hz, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := combinatorics_graph_eventually_lem_28 (D := D) (w := w) (w' := w') (δ := δ) (a := a) (ζ := ζ)
      (N := N + M) (by omega)
    refine ⟨z, hz, ?_, ?_⟩
    · show f w * h w = w z
      rw [e1, h_step_hyp_50370, ← Valuation.map_mul, h0, Valuation.map_zero]; exact matrix_linear_mem_lem_1776
    · show f w' * h w' = w' z
      rw [e2, h_finrank_eq_hyp_16, ← Valuation.map_mul, h0, Valuation.map_zero]; exact matrix_linear_ne_zero_lem_38
  · exact ⟨g * g', artin_galois_mem_lem_196 hg hg' h0, by simp only [e1, h_step_hyp_50370, Valuation.map_mul],
      by simp only [e2, h_finrank_eq_hyp_16, Valuation.map_mul]⟩

theorem artin_galois_eventually_lem_58 {N : ℕ} {f : Valuation F Γ → Γ} (hf : CoreArithmeticNs42 D w w' δ a ζ N f) :
    CoreArithmeticNs42 D w w' δ a ζ N fun v => (f v)⁻¹ := by
  obtain ⟨g, hg, e1, e2⟩ := hf
  exact ⟨g⁻¹, artin_galois_mem_lem_826 hg, by simp only [e1, map_inv₀], by simp only [e2, map_inv₀]⟩

theorem artin_galois_eq_lem_6780 {N M : ℕ} {f h : Valuation F Γ → Γ} (hf : CoreArithmeticNs42 D w w' δ a ζ N f)
    (hh : CoreArithmeticNs42 D w w' δ a ζ M h) (hN : 1 ≤ N) : CoreArithmeticNs42 D w w' δ a ζ (N + M) fun v => f v / h v := by
  simpa only [div_eq_mul_inv] using combinatorics_graph_eventually_lem_20 hf (artin_galois_eventually_lem_58 hh) hN

theorem artin_galois_eventually_lem_54 {N : ℕ} {f : Valuation F Γ → Γ} (hf : CoreArithmeticNs42 D w w' δ a ζ N f) (hN : 1 ≤ N)
    (k : ℕ) : CoreArithmeticNs42 D w w' δ a ζ (N * (k + 1)) fun v => f v ^ (k + 1) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    have h := combinatorics_graph_eventually_lem_20 ih hf (le_trans hN (Nat.le_mul_of_pos_right _ (Nat.succ_pos k)))
    have e : N * (k + 1 + 1) = N * (k + 1) + N := by ring
    rw [e]
    simpa only [pow_succ] using h

theorem artin_galois_eq_lem_8510 {N M : ℕ} {f h : Valuation F Γ → Γ} (c : Valuation F Γ → Prop)
    [∀ v, Decidable (c v)] (hc : c w ↔ c w') (hf : CoreArithmeticNs42 D w w' δ a ζ N f)
    (hh : CoreArithmeticNs42 D w w' δ a ζ M h) : CoreArithmeticNs42 D w w' δ a ζ (max N M) fun v => if c v then f v else h v := by
  by_cases h1 : c w
  · obtain ⟨g, hg, e1, e2⟩ := hf
    exact ⟨g, artin_galois_mem_lem_70 (le_max_left _ _) hg, by simp only [if_pos h1, e1],
      by simp only [if_pos (hc.1 h1), e2]⟩
  · obtain ⟨g, hg, e1, e2⟩ := hh
    exact ⟨g, artin_galois_mem_lem_70 (le_max_right _ _) hg, by simp only [if_neg h1, e1],
      by simp only [if_neg (fun h2 => h1 (hc.2 h2)), e2]⟩

section Zeta

theorem artin_galois_eq_lem_9542 (hζ : ζ ^ 8 = -1) (v : Valuation F Γ) : v ζ = 1 := by
  have h : v ζ ^ 8 = 1 := by rw [← Valuation.map_pow, hζ, Valuation.map_neg, Valuation.map_one]
  exact (pow_eq_one_iff_of_nonneg zero_le' (by norm_num)).1 h

theorem artin_galois_eq_zero_lem_72 [CharZero F] (hζ : ζ ^ 8 = -1) : D ζ = 0 := by
  have h := congrArg D hζ
  rw [Derivation.leibniz_pow, map_neg, Derivation.map_one_eq_zero, neg_zero] at h
  have hz : ζ ≠ 0 := by
    rintro rfl
    norm_num at hζ
  simpa [smul_eq_mul, nsmul_eq_mul, hz] using h

def core_arithmetic_ne_zero_lem_632 : Fin 4 → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]]

theorem artin_galois_lt_lem_782 (k j : Fin 4) (x : Fin 4 → F) : coreArithmeticDef_182 k x j = x (core_arithmetic_ne_zero_lem_632 k j) := by
  fin_cases k <;> fin_cases j <;> rfl

theorem artin_galois_eq_lem_4650 (k k' j : Fin 4) : core_arithmetic_ne_zero_lem_632 k' (core_arithmetic_ne_zero_lem_632 k j) = core_arithmetic_ne_zero_lem_632 (core_arithmetic_ne_zero_lem_632 k' k) j := by
  revert k k' j; decide

def sf : Fin 3 → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![0, 2, 1, 3], ![0, 3, 2, 1]]

theorem artin_galois_eq_lem_1188 (i : Fin 3) (j : Fin 4) :
    ∃ c : F, (c = 1 ∨ c = ζ) ∧ lin_indep_exists_lem ζ i a j = c * a (sf i j) := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact ⟨1, Or.inl rfl, (one_mul _).symm⟩
    | exact ⟨ζ, Or.inr rfl, rfl⟩

theorem artin_galois_eq_lem_1280 [CharZero F] (hζ : ζ ^ 8 = -1) {c1 c2 : F} (h1 : c1 = 1 ∨ c1 = ζ)
    (h2 : c2 = 1 ∨ c2 = ζ) (x y : F) (v : Valuation F Γ) :
    v (c1 * x * D (c2 * y) - c2 * y * D (c1 * x)) = v (x * D y - y * D x) := by
  have hc : ∀ c : F, (c = 1 ∨ c = ζ) → D c = 0 ∧ v c = 1 := by
    rintro c (rfl | rfl)
    · exact ⟨Derivation.map_one_eq_zero D, Valuation.map_one v⟩
    · exact ⟨artin_galois_eq_zero_lem_72 hζ, artin_galois_eq_lem_9542 hζ v⟩
  obtain ⟨d1, v1⟩ := hc c1 h1
  obtain ⟨d2, v2⟩ := hc c2 h2
  have e : c1 * x * D (c2 * y) - c2 * y * D (c1 * x) = c1 * c2 * (x * D y - y * D x) := by
    simp only [Derivation.leibniz, d1, d2, smul_eq_mul, mul_zero, add_zero, smul_zero]
    ring
  rw [e, Valuation.map_mul, Valuation.map_mul, v1, v2, one_mul, one_mul]

theorem artin_galois_eq_lem_754 {b : Fin 4 → F} (hb : PolynomialRingsNs852 a ζ b) (k : Fin 4) : PolynomialRingsNs852 a ζ (coreArithmeticDef_182 k b) := by
  obtain ⟨k', i, rfl⟩ := hb
  exact ⟨core_arithmetic_ne_zero_lem_632 k' k, i, funext fun j => by simp only [artin_galois_lt_lem_782, artin_galois_eq_lem_4650]⟩

theorem artin_galois_eq_lem_5708 : PolynomialRingsNs852 a ζ a := ⟨0, 0, rfl⟩

theorem artin_galois_eq_lem_6856 (q : Fin 3 × Bool) : PolynomialRingsNs852 a ζ (complex_analytic_eq_lem_4 a ζ q) := by
  obtain ⟨i, s⟩ := q
  cases s
  · exact ⟨0, i, rfl⟩
  · exact ⟨2, i, rfl⟩

theorem artin_galois_eq_lem_998 (hζ : ζ ^ 8 = -1) {b : Fin 4 → F} (hb : PolynomialRingsNs852 a ζ b) (j : Fin 4) :
    ∃ j', ∀ v : Valuation F Γ, v (b j) = v (a j') := by
  obtain ⟨k, i, rfl⟩ := hb
  obtain ⟨c, hc, e⟩ := artin_galois_eq_lem_1188 (a := a) (ζ := ζ) i (core_arithmetic_ne_zero_lem_632 k j)
  refine ⟨sf i (core_arithmetic_ne_zero_lem_632 k j), fun v => ?_⟩
  rw [artin_galois_lt_lem_782, e, Valuation.map_mul]
  rcases hc with rfl | rfl
  · rw [Valuation.map_one, one_mul]
  · rw [artin_galois_eq_lem_9542 hζ v, one_mul]

theorem artin_galois_eq_lem_1582 [CharZero F] (hζ : ζ ^ 8 = -1) {b : Fin 4 → F} (hb : PolynomialRingsNs852 a ζ b) (i j : Fin 4) :
    ∃ i' j', ∀ v : Valuation F Γ, v (mvpoly_poly_coeff_ne_zero_lem D b i j) = v (mvpoly_poly_coeff_ne_zero_lem D a i' j') := by
  obtain ⟨k, l, rfl⟩ := hb
  obtain ⟨c1, hc1, e1⟩ := artin_galois_eq_lem_1188 (a := a) (ζ := ζ) l (core_arithmetic_ne_zero_lem_632 k i)
  obtain ⟨c2, norm_le_lem_26, e2⟩ := artin_galois_eq_lem_1188 (a := a) (ζ := ζ) l (core_arithmetic_ne_zero_lem_632 k j)
  refine ⟨sf l (core_arithmetic_ne_zero_lem_632 k i), sf l (core_arithmetic_ne_zero_lem_632 k j), fun v => ?_⟩
  simp only [mvpoly_poly_coeff_ne_zero_lem, artin_galois_lt_lem_782, e1, e2]
  exact artin_galois_eq_lem_1280 hζ hc1 norm_le_lem_26 _ _ v

end Zeta

section SchemesCurvesNs522
variable (H : ∀ g ∈ sum_eq_lem_2612 D δ a ζ, (w g ≤ 1 ↔ w' g ≤ 1))
include H

theorem val_mem_lem {N M : ℕ} {f h : Valuation F Γ → Γ} (hf : CoreArithmeticNs42 D w w' δ a ζ N f)
    (hh : CoreArithmeticNs42 D w w' δ a ζ M h) (hNM : N + M ≤ 200) : f w ≤ h w ↔ f w' ≤ h w' := by
  obtain ⟨g, hg, e1, e2⟩ := hf
  obtain ⟨g', hg', h_step_hyp_50370, h_finrank_eq_hyp_16⟩ := hh
  rw [e1, e2, h_step_hyp_50370, h_finrank_eq_hyp_16]
  by_cases h0 : g = 0
  · simp [h0]
  have hn : ∀ v : Valuation F Γ, ¬ v g ≤ 0 := fun v core_arithmetic_eq_lem_15176 =>
    h0 ((Valuation.zero_iff v).1 (le_antisymm core_arithmetic_eq_lem_15176 zero_le'))
  by_cases h_deriv_hyp_28 : g' = 0
  · simp only [h_deriv_hyp_28, Valuation.map_zero]
    exact iff_of_false (hn w) (hn w')
  have hm : g * g'⁻¹ ∈ IsPolynomialRingsLePred30 200 (complex_analytic_eq_lem_98 D δ a ζ) :=
    artin_galois_mem_lem_70 hNM (artin_galois_mem_lem_196 hg (artin_galois_mem_lem_826 hg') (mul_ne_zero h0 (inv_ne_zero h_deriv_hyp_28)))
  have := H _ hm
  have p1 : 0 < w g' := (Valuation.pos_iff w).2 h_deriv_hyp_28
  have p2 : 0 < w' g' := (Valuation.pos_iff w').2 h_deriv_hyp_28
  simp only [Valuation.map_mul, map_inv₀, ← div_eq_mul_inv, Valuation.map_div, div_le_one₀ p1,
    div_le_one₀ p2]
    at this
  exact this

theorem artin_galois_iff_lem_366 {N M : ℕ} {f h : Valuation F Γ → Γ} (hf : CoreArithmeticNs42 D w w' δ a ζ N f)
    (hh : CoreArithmeticNs42 D w w' δ a ζ M h) (hNM : N + M ≤ 200) : f w < h w ↔ f w' < h w' := by
  rw [← not_le, ← not_le, val_mem_lem H hh hf (by omega)]

theorem artin_galois_iff_lem_158 {N M : ℕ} {f h : Valuation F Γ → Γ} (hf : CoreArithmeticNs42 D w w' δ a ζ N f)
    (hh : CoreArithmeticNs42 D w w' δ a ζ M h) (hNM : N + M ≤ 200) : f w = h w ↔ f w' = h w' := by
  rw [le_antisymm_iff, le_antisymm_iff, val_mem_lem H hf hh hNM, val_mem_lem H hh hf (by omega)]

theorem convex_measure_eq_lem_5666 {N M : ℕ} {f h : Valuation F Γ → Γ} (hf : CoreArithmeticNs42 D w w' δ a ζ N f)
    (hh : CoreArithmeticNs42 D w w' δ a ζ M h) (hNM : N + M ≤ 200) :
    CoreArithmeticNs42 D w w' δ a ζ (max N M) fun v => max (f v) (h v) := by
  have hc := val_mem_lem H hf hh hNM
  by_cases h1 : f w ≤ h w
  · obtain ⟨g, hg, e1, e2⟩ := hh
    refine ⟨g, artin_galois_mem_lem_70 (le_max_right _ _) hg, ?_, ?_⟩
    · show max (f w) (h w) = w g
      rw [max_eq_right h1, e1]
    · show max (f w') (h w') = w' g
      rw [max_eq_right (hc.1 h1), e2]
  · have h2 : ¬ f w' ≤ h w' := fun h2 => h1 (hc.2 h2)
    obtain ⟨g, hg, e1, e2⟩ := hf
    refine ⟨g, artin_galois_mem_lem_70 (le_max_left _ _) hg, ?_, ?_⟩
    · show max (f w) (h w) = w g
      rw [max_eq_left (not_le.1 h1).le, e1]
    · show max (f w') (h w') = w' g
      rw [max_eq_left (not_le.1 h2).le, e2]

theorem convex_measure_eq_lem_7490 {N M : ℕ} {f h : Valuation F Γ → Γ} (hf : CoreArithmeticNs42 D w w' δ a ζ N f)
    (hh : CoreArithmeticNs42 D w w' δ a ζ M h) (hNM : N + M ≤ 200) :
    CoreArithmeticNs42 D w w' δ a ζ (max N M) fun v => min (f v) (h v) := by
  have hc := val_mem_lem H hf hh hNM
  by_cases h1 : f w ≤ h w
  · obtain ⟨g, hg, e1, e2⟩ := hf
    refine ⟨g, artin_galois_mem_lem_70 (le_max_left _ _) hg, ?_, ?_⟩
    · show min (f w) (h w) = w g
      rw [min_eq_left h1, e1]
    · show min (f w') (h w') = w' g
      rw [min_eq_left (hc.1 h1), e2]
  · have h2 : ¬ f w' ≤ h w' := fun h2 => h1 (hc.2 h2)
    obtain ⟨g, hg, e1, e2⟩ := hh
    refine ⟨g, artin_galois_mem_lem_70 (le_max_right _ _) hg, ?_, ?_⟩
    · show min (f w) (h w) = w g
      rw [min_eq_right (not_le.1 h1).le, e1]
    · show min (f w') (h w') = w' g
      rw [min_eq_right (not_le.1 h2).le, e2]

theorem artin_galois_eq_lem_1408 {ι : Type} [Fintype ι] [Nonempty ι] {N : ℕ} (f : ι → Valuation F Γ → Γ)
    (hf : ∀ i, CoreArithmeticNs42 D w w' δ a ζ N (f i)) (hN : N + N ≤ 200) :
    CoreArithmeticNs42 D w w' δ a ζ N fun v => Finset.univ.sup fun i => f i v := by
  obtain ⟨i0, -, matrix_linear_eq_zero_lem_1390⟩ := Finset.exists_max_image Finset.univ (fun i => f i w)
    Finset.univ_nonempty
  have h_step_hyp_4400 : ∀ i, f i w' ≤ f i0 w' := fun i =>
    (val_mem_lem H (hf i) (hf i0) hN).1 (matrix_linear_eq_zero_lem_1390 i (Finset.mem_univ _))
  obtain ⟨g, hg, e1, e2⟩ := hf i0
  refine ⟨g, hg, ?_, ?_⟩
  · show (Finset.univ.sup fun i => f i w) = w g
    rw [← e1]
    exact le_antisymm (Finset.sup_le fun i _ => matrix_linear_eq_zero_lem_1390 i (Finset.mem_univ _))
      (Finset.le_sup (f := fun i => f i w) (Finset.mem_univ i0))
  · show (Finset.univ.sup fun i => f i w') = w' g
    rw [← e2]
    exact le_antisymm (Finset.sup_le fun i _ => h_step_hyp_4400 i)
      (Finset.le_sup (f := fun i => f i w') (Finset.mem_univ i0))

end SchemesCurvesNs522

section ComplexAnalyticNs64
variable [CharZero F] (H : ∀ g ∈ sum_eq_lem_2612 D δ a ζ, (w g ≤ 1 ↔ w' g ≤ 1)) (hζ : ζ ^ 8 = -1)

theorem artin_galois_eq_lem_6424 : CoreArithmeticNs42 D w w' δ a ζ 1 fun v => v 2 := artin_galois_le_lem_1576 artin_galois_mem_lem_1102

theorem artin_galois_eq_lem_1642 : CoreArithmeticNs42 D w w' δ a ζ 2 fun v => v 4 := by
  obtain ⟨g, hg, e1, e2⟩ := artin_galois_eventually_lem_54 (artin_galois_eq_lem_6424 (D := D) (w := w) (w' := w') (δ := δ) (a := a)
    (ζ := ζ)) le_rfl 1
  have e : ∀ v : Valuation F Γ, v 4 = v 2 ^ 2 := fun v => by
    rw [← Valuation.map_pow]; norm_num
  exact ⟨g, hg, by show w 4 = w g; rw [e]; exact e1, by show w' 4 = w' g; rw [e]; exact e2⟩

variable {b : Fin 4 → F} (hb : PolynomialRingsNs852 a ζ b)
include H hζ hb

theorem artin_galois_eq_lem_4000 (j : Fin 4) : CoreArithmeticNs42 D w w' δ a ζ 1 fun v => v (b j) := by
  obtain ⟨j', hj⟩ := artin_galois_eq_lem_998 hζ hb j
  exact ⟨a j', artin_galois_mem_lem_838 (artin_galois_mem_lem_496 j'), hj w, hj w'⟩

theorem artin_galois_eq_lem_8722 (i j : Fin 4) : CoreArithmeticNs42 D w w' δ a ζ 1 fun v => v (mvpoly_poly_coeff_ne_zero_lem D b i j) := by
  obtain ⟨i', j', hj⟩ := artin_galois_eq_lem_1582 (D := D) hζ hb i j
  exact ⟨mvpoly_poly_coeff_ne_zero_lem D a i' j', artin_galois_mem_lem_838 (artin_galois_mem_lem_856 i' j'), hj w, hj w'⟩

theorem artin_galois_eq_lem_1546 : CoreArithmeticNs42 D w w' δ a ζ 1 fun v => norm_le_lem v b :=
  artin_galois_eq_lem_1408 H (fun i v => v (b i)) (fun i => artin_galois_eq_lem_4000 H hζ hb i) (by norm_num)

theorem artin_galois_eq_lem_5364 : CoreArithmeticNs42 D w w' δ a ζ 2 fun v => IsCoreArithmeticEqPred v b :=
  artin_galois_prop_lem_2054 (artin_galois_eq_lem_6780 (convex_measure_eq_lem_5666 H (artin_galois_eq_lem_4000 H hζ hb 0) (artin_galois_eq_lem_4000 H hζ hb 1) (by norm_num))
    (artin_galois_eq_lem_1546 H hζ hb) (by norm_num)) (by norm_num)

theorem artin_galois_eq_lem_5320 : CoreArithmeticNs42 D w w' δ a ζ 9 fun v => absDef v b :=
  artin_galois_prop_lem_2054 (artin_galois_eq_lem_6780 (artin_galois_le_lem_1576 (artin_galois_mem_lem_1004 hb _ (by simp)))
    (artin_galois_eventually_lem_54 (artin_galois_eq_lem_1546 H hζ hb) le_rfl 7) le_rfl) (by norm_num)

theorem artin_galois_eq_lem_4346 : CoreArithmeticNs42 D w w' δ a ζ 3 fun v => suppCoeffSumDef_2 D v b :=
  artin_galois_prop_lem_2054 (artin_galois_eq_lem_6780 (artin_galois_eq_lem_8722 H hζ hb 0 1) (artin_galois_eventually_lem_54 (artin_galois_eq_lem_1546 H hζ hb) le_rfl 1) le_rfl)
    (by norm_num)

theorem artin_galois_eq_lem_1128 (k : Fin 4) : CoreArithmeticNs42 D w w' δ a ζ 4 fun v => mvpolyPolySumDef_62 D v δ b k :=
  artin_galois_prop_lem_2054 (artin_galois_eq_lem_6780 (artin_galois_le_lem_1576 (artin_galois_mem_lem_1004 hb _
    (List.mem_append.2 (Or.inr ((List.mem_ofFn' _ _).2 ⟨k, rfl⟩)))))
    (artin_galois_eventually_lem_54 (artin_galois_eq_lem_1546 H hζ hb) le_rfl 2) le_rfl) (by norm_num)

theorem artin_galois_eq_lem_9332 : CoreArithmeticNs42 D w w' δ a ζ 4 fun v => matrix_linear_ne_zero_lem_760 D v δ b :=
  artin_galois_eq_lem_1408 H (fun k v => mvpolyPolySumDef_62 D v δ b k) (fun k => artin_galois_eq_lem_1128 H hζ hb k) (by norm_num)

theorem artin_galois_eq_lem_8958 : CoreArithmeticNs42 D w w' δ a ζ 3 fun v => tensor_liouville_eq_lem D v b :=
  artin_galois_prop_lem_2054 (artin_galois_eq_lem_6780 (artin_galois_eq_lem_1408 H (fun (q : Fin 4 × Fin 4) v => v (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2))
    (fun (q : Fin 4 × Fin 4) => artin_galois_eq_lem_8722 H hζ hb q.1 q.2) (by norm_num))
    (artin_galois_eventually_lem_54 (artin_galois_eq_lem_1546 H hζ hb) le_rfl 1) le_rfl) (by norm_num)

theorem artin_galois_eq_lem_8602 : CoreArithmeticNs42 D w w' δ a ζ 3 fun v => polynomial_rings_eq_lem_2 D v b :=
  artin_galois_prop_lem_2054 (artin_galois_eq_lem_6780 (convex_measure_eq_lem_5666 H (artin_galois_eq_lem_8722 H hζ hb 0 1) (artin_galois_eq_lem_8722 H hζ hb 2 3) (by norm_num))
    (artin_galois_eventually_lem_54 (artin_galois_eq_lem_1546 H hζ hb) le_rfl 1) (by norm_num)) (by norm_num)

theorem artin_galois_eq_lem_4582 : CoreArithmeticNs42 D w w' δ a ζ 2 fun v => matrix_linear_eq_of_mvpoly_poly_lem_4 v b :=
  artin_galois_prop_lem_2054 (artin_galois_eq_lem_6780 (convex_measure_eq_lem_7490 H
    (convex_measure_eq_lem_5666 H (artin_galois_eq_lem_4000 H hζ hb 0) (artin_galois_eq_lem_4000 H hζ hb 1) (by norm_num))
    (convex_measure_eq_lem_5666 H (artin_galois_eq_lem_4000 H hζ hb 2) (artin_galois_eq_lem_4000 H hζ hb 3) (by norm_num)) (by norm_num))
    (artin_galois_eq_lem_1546 H hζ hb) (by norm_num)) (by norm_num)

theorem artin_galois_eq_lem_10328 : CoreArithmeticNs42 D w w' δ a ζ 56 fun v => coreArithmeticDef D v b :=
  artin_galois_prop_lem_2054 (artin_galois_eq_lem_6780
    (combinatorics_graph_eventually_lem_20 (artin_galois_eventually_lem_54 (artin_galois_eq_lem_8958 H hζ hb) (by norm_num) 3) (artin_galois_eventually_lem_54 (artin_galois_eq_lem_5320 H hζ hb) (by norm_num) 1)
      (by norm_num))
    (combinatorics_graph_eventually_lem_20 (artin_galois_eventually_lem_54 (artin_galois_eq_lem_5364 H hζ hb) (by norm_num) 3)
      (convex_measure_eq_lem_5666 H (artin_galois_eq_lem_5320 H hζ hb) (combinatorics_graph_eventually_lem_20 artin_galois_eq_lem_1642 (artin_galois_eventually_lem_54 (artin_galois_eq_lem_5364 H hζ hb) (by norm_num) 7)
        (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num)

theorem artin_galois_lt_lem_604 : CoreArithmeticNs42 D w w' δ a ζ 56 fun v => IsCoreArithmeticLtPred20 D v δ b :=
  artin_galois_prop_lem_2054 (convex_measure_eq_lem_5666 H
    (convex_measure_eq_lem_5666 H (artin_galois_eventually_lem_54 (combinatorics_graph_eventually_lem_20 (artin_galois_eq_lem_8602 H hζ hb) (artin_galois_eq_lem_8958 H hζ hb) (by norm_num)) (by norm_num) 1)
      (artin_galois_eq_lem_10328 H hζ hb) (by norm_num))
    (artin_galois_eq_lem_8510 (fun v => absDef v b < IsCoreArithmeticEqPred v b ^ 8)
      (artin_galois_iff_lem_366 H (artin_galois_eq_lem_5320 H hζ hb) (artin_galois_eventually_lem_54 (artin_galois_eq_lem_5364 H hζ hb) (by norm_num) 7) (by norm_num))
      (artin_galois_eventually_lem_54 (artin_galois_le_lem_1576 (artin_galois_mem_lem_1004 hb _ (by simp))) le_rfl 1) (combinatorics_graph_eventually_lem_28 le_rfl))
    (by norm_num)) (by norm_num)

theorem artin_galois_eq_lem_6432 : CoreArithmeticNs42 D w w' δ a ζ 2 fun v => derivDef_100 D v δ b :=
  artin_galois_prop_lem_2054 (combinatorics_graph_eventually_lem_20 (artin_galois_eq_lem_1546 H hζ hb)
    (artin_galois_eq_lem_8510 (fun v => v (b 0) = norm_le_lem v b)
      (artin_galois_iff_lem_158 H (artin_galois_eq_lem_4000 H hζ hb 0) (artin_galois_eq_lem_1546 H hζ hb) (by norm_num))
      (artin_galois_le_lem_1576 (artin_galois_mem_lem_1004 hb _ (by simp)))
      (artin_galois_eq_lem_8510 (fun v => v (b 2) = norm_le_lem v b)
        (artin_galois_iff_lem_158 H (artin_galois_eq_lem_4000 H hζ hb 2) (artin_galois_eq_lem_1546 H hζ hb) (by norm_num))
        (artin_galois_le_lem_1576 (artin_galois_mem_lem_1004 hb _ (by simp))) (artin_galois_le_lem_1576 (artin_galois_mem_lem_1004 hb _ (by simp)))))
    le_rfl) (by norm_num)

theorem artin_galois_eq_lem_7826 : CoreArithmeticNs42 D w w' δ a ζ 2 fun v => coreArithmeticDef_458 D v δ b :=
  artin_galois_eq_lem_1408 H (fun k v => derivDef_100 D v δ (coreArithmeticDef_182 k b)) (fun k => artin_galois_eq_lem_6432 H hζ (artin_galois_eq_lem_754 hb k))
    (by norm_num)

theorem artin_galois_iff_lem_794 : CoreArithmeticNs42 D w w' δ a ζ 6 fun v => IsCoreArithmeticLePred184 D v δ b :=
  artin_galois_prop_lem_2054 (artin_galois_eq_lem_8510 (fun v => IsCoreArithmeticLtPred20 D v δ b ≤ (v 2 * (IsCoreArithmeticEqPred v b * tensor_liouville_eq_lem D v b) ^ 2) ^ 2)
    (val_mem_lem H (artin_galois_lt_lem_604 H hζ hb) (artin_galois_eventually_lem_54 (combinatorics_graph_eventually_lem_20 artin_galois_eq_lem_6424 (artin_galois_eventually_lem_54 (combinatorics_graph_eventually_lem_20 (artin_galois_eq_lem_5364 H hζ hb)
      (artin_galois_eq_lem_8958 H hζ hb) (by norm_num)) (by norm_num) 1) le_rfl) (by norm_num) 1) (by norm_num))
    (combinatorics_graph_eventually_lem_20 (artin_galois_eq_lem_8602 H hζ hb) (artin_galois_eq_lem_8958 H hζ hb) (by norm_num)) (artin_galois_eq_lem_7826 H hζ hb)) (by norm_num)

theorem artin_galois_iff_lem_314 : CombinatoricsGraphNs72 D w δ b ↔ CombinatoricsGraphNs72 D w' δ b := by
  have e1 := artin_galois_iff_lem_366 H (artin_galois_eq_lem_5364 H hζ hb) (artin_galois_eventually_lem_120 1) (by norm_num)
  have hac : PolynomialRingsNs852 a ζ (core_arithmetic_prop_lem_170 b) := artin_galois_eq_lem_754 hb 2
  unfold CombinatoricsGraphNs72
  by_cases h : IsCoreArithmeticEqPred w b < 1
  · have h' : IsCoreArithmeticEqPred w' b < 1 := e1.1 h
    rw [if_pos h, if_pos h']
    exact and_congr
      (artin_galois_iff_lem_366 H (artin_galois_eq_lem_4346 H hζ hb) (combinatorics_graph_eventually_lem_20 (artin_galois_eq_lem_5364 H hζ hb) (artin_galois_eq_lem_8958 H hζ hb) (by norm_num))
        (by norm_num))
      (artin_galois_iff_lem_366 H (artin_galois_eq_lem_1128 H hζ hb 2) (combinatorics_graph_eventually_lem_20 (artin_galois_eq_lem_5364 H hζ hb) (artin_galois_eq_lem_8958 H hζ hb) (by norm_num))
        (by norm_num))
  · have h' : ¬ IsCoreArithmeticEqPred w' b < 1 := fun h' => h (e1.2 h')
    rw [if_neg h, if_neg h']
    exact and_congr (artin_galois_iff_lem_158 H (artin_galois_eq_lem_5364 H hζ hac) (artin_galois_eventually_lem_120 1) (by norm_num))
      (and_congr (artin_galois_iff_lem_366 H (artin_galois_eq_lem_5320 H hζ hb) (artin_galois_eventually_lem_120 1) (by norm_num))
        (and_congr (artin_galois_iff_lem_366 H (artin_galois_eq_lem_8602 H hζ hb) (artin_galois_eq_lem_8958 H hζ hb) (by norm_num))
          (artin_galois_iff_lem_366 H (artin_galois_eq_lem_9332 H hζ hb) (artin_galois_eq_lem_8958 H hζ hb) (by norm_num))))

theorem abs_iff_lem_180 : MatrixLinearExpansionNs w b ↔ MatrixLinearExpansionNs w' b :=
  artin_galois_iff_lem_366 H (artin_galois_eq_lem_5320 H hζ hb) (combinatorics_graph_eventually_lem_20 artin_galois_eq_lem_1642 (artin_galois_eventually_lem_54 (artin_galois_eq_lem_4582 H hζ hb) (by norm_num) 7)
    (by norm_num)) (by norm_num)

end ComplexAnalyticNs64

end Rep

end CombinatoricsGraphFinalNs

open CombinatoricsGraphFinalNs

theorem CombinatoricsGraphFinalNs : IsWittSubspaceIffPred4 := by
  intro K F _ _ _ _ D w w' δ a ζ hζ _ H
  have hch : ∀ q, PolynomialRingsNs852 a ζ (complex_analytic_eq_lem_4 a ζ q) := artin_galois_eq_lem_6856
  have hR : ∀ q, CombinatoricsGraphNs72 D w δ (complex_analytic_eq_lem_4 a ζ q) ↔ CombinatoricsGraphNs72 D w' δ (complex_analytic_eq_lem_4 a ζ q) := fun q => artin_galois_iff_lem_314 H hζ (hch q)
  have hE : ∀ q, IsCoreArithmeticEqPred w (complex_analytic_eq_lem_4 a ζ q) < 1 ↔ IsCoreArithmeticEqPred w' (complex_analytic_eq_lem_4 a ζ q) < 1 := fun q =>
    artin_galois_iff_lem_366 H (artin_galois_eq_lem_5364 H hζ (hch q)) (artin_galois_eventually_lem_120 1) (by norm_num)
  have hxi : CoreArithmeticNs42 D w w' δ a ζ 200 fun v => IsCoreArithmeticExistsPred278 D v δ a ζ := by
    by_cases h1 : ∃ q, CombinatoricsGraphNs72 D w δ (complex_analytic_eq_lem_4 a ζ q)
    · have h_eq_hyp_8490 : ∃ q, CombinatoricsGraphNs72 D w' δ (complex_analytic_eq_lem_4 a ζ q) := let ⟨q, hq⟩ := h1; ⟨q, (hR q).1 hq⟩
      have hc : h1.choose = h_eq_hyp_8490.choose := artin_galois_eq_lem_7498 hR h1 h_eq_hyp_8490
      obtain ⟨g, hg, e1, e2⟩ := artin_galois_lt_lem_604 H hζ (hch h1.choose)
      refine ⟨g, artin_galois_mem_lem_70 (by norm_num) hg, ?_, ?_⟩
      · show IsCoreArithmeticExistsPred278 D w δ a ζ = w g
        rw [IsCoreArithmeticExistsPred278, dif_pos h1]; exact e1
      · show IsCoreArithmeticExistsPred278 D w' δ a ζ = w' g
        rw [IsCoreArithmeticExistsPred278, dif_pos h_eq_hyp_8490, ← hc]; exact e2
    · have h_eq_hyp_8490 : ¬ ∃ q, CombinatoricsGraphNs72 D w' δ (complex_analytic_eq_lem_4 a ζ q) := fun ⟨q, hq⟩ => h1 ⟨q, (hR q).2 hq⟩
      by_cases h2 : ∃ q, IsCoreArithmeticEqPred w (complex_analytic_eq_lem_4 a ζ q) < 1
      · have h2' : ∃ q, IsCoreArithmeticEqPred w' (complex_analytic_eq_lem_4 a ζ q) < 1 := let ⟨q, hq⟩ := h2; ⟨q, (hE q).1 hq⟩
        have hc : h2.choose = h2'.choose := artin_galois_eq_lem_7498 hE h2 h2'
        obtain ⟨g, hg, e1, e2⟩ := artin_galois_eventually_lem_54 (convex_measure_eq_lem_5666 H
          (combinatorics_graph_eventually_lem_20 (artin_galois_eq_lem_4346 H hζ (hch h2.choose)) (artin_galois_eq_lem_8958 H hζ artin_galois_eq_lem_5708) (by norm_num))
          (artin_galois_eventually_lem_54 (artin_galois_eq_lem_1128 H hζ (hch h2.choose) 2) (by norm_num) 1) (by norm_num))
          (by norm_num) 1
        refine ⟨g, artin_galois_mem_lem_70 (by norm_num) hg, ?_, ?_⟩
        · show IsCoreArithmeticExistsPred278 D w δ a ζ = w g
          rw [IsCoreArithmeticExistsPred278, dif_neg h1, dif_pos h2]; exact e1
        · show IsCoreArithmeticExistsPred278 D w' δ a ζ = w' g
          rw [IsCoreArithmeticExistsPred278, dif_neg h_eq_hyp_8490, dif_pos h2', ← hc]; exact e2
      · have h2' : ¬ ∃ q, IsCoreArithmeticEqPred w' (complex_analytic_eq_lem_4 a ζ q) < 1 := fun ⟨q, hq⟩ => h2 ⟨q, (hE q).2 hq⟩
        obtain ⟨g, hg, e1, e2⟩ := artin_galois_eventually_lem_54 (convex_measure_eq_lem_5666 H (artin_galois_eq_lem_8958 H hζ artin_galois_eq_lem_5708)
          (artin_galois_eq_lem_9332 H hζ artin_galois_eq_lem_5708) (by norm_num)) (by norm_num) 3
        refine ⟨g, artin_galois_mem_lem_70 (by norm_num) hg, ?_, ?_⟩
        · show IsCoreArithmeticExistsPred278 D w δ a ζ = w g
          rw [IsCoreArithmeticExistsPred278, dif_neg h1, dif_neg h2]; exact e1
        · show IsCoreArithmeticExistsPred278 D w' δ a ζ = w' g
          rw [IsCoreArithmeticExistsPred278, dif_neg h_eq_hyp_8490, dif_neg h2']; exact e2
  have abs_exists_lem_488 : CoreArithmeticNs42 D w w' δ a ζ 200 fun v => matrix_linear_eq_lem_166 D v δ a ζ := by
    by_cases h1 : ∃ q, CombinatoricsGraphNs72 D w δ (complex_analytic_eq_lem_4 a ζ q)
    · have h_eq_hyp_8490 : ∃ q, CombinatoricsGraphNs72 D w' δ (complex_analytic_eq_lem_4 a ζ q) := let ⟨q, hq⟩ := h1; ⟨q, (hR q).1 hq⟩
      have hc : h1.choose = h_eq_hyp_8490.choose := artin_galois_eq_lem_7498 hR h1 h_eq_hyp_8490
      obtain ⟨g, hg, e1, e2⟩ := artin_galois_iff_lem_794 H hζ (hch h1.choose)
      refine ⟨g, artin_galois_mem_lem_70 (by norm_num) hg, ?_, ?_⟩
      · show matrix_linear_eq_lem_166 D w δ a ζ = w g
        rw [matrix_linear_eq_lem_166, dif_pos h1]; exact e1
      · show matrix_linear_eq_lem_166 D w' δ a ζ = w' g
        rw [matrix_linear_eq_lem_166, dif_pos h_eq_hyp_8490, ← hc]; exact e2
    · have h_eq_hyp_8490 : ¬ ∃ q, CombinatoricsGraphNs72 D w' δ (complex_analytic_eq_lem_4 a ζ q) := fun ⟨q, hq⟩ => h1 ⟨q, (hR q).2 hq⟩
      by_cases h2 : ∃ q, IsCoreArithmeticEqPred w (complex_analytic_eq_lem_4 a ζ q) < 1
      · have h2' : ∃ q, IsCoreArithmeticEqPred w' (complex_analytic_eq_lem_4 a ζ q) < 1 := let ⟨q, hq⟩ := h2; ⟨q, (hE q).1 hq⟩
        have hc : h2.choose = h2'.choose := artin_galois_eq_lem_7498 hE h2 h2'
        obtain ⟨g, hg, e1, e2⟩ := artin_galois_eq_lem_7826 H hζ (hch h2.choose)
        refine ⟨g, artin_galois_mem_lem_70 (by norm_num) hg, ?_, ?_⟩
        · show matrix_linear_eq_lem_166 D w δ a ζ = w g
          rw [matrix_linear_eq_lem_166, dif_neg h1, dif_pos h2]; exact e1
        · show matrix_linear_eq_lem_166 D w' δ a ζ = w' g
          rw [matrix_linear_eq_lem_166, dif_neg h_eq_hyp_8490, dif_pos h2', ← hc]; exact e2
      · have h2' : ¬ ∃ q, IsCoreArithmeticEqPred w' (complex_analytic_eq_lem_4 a ζ q) < 1 := fun ⟨q, hq⟩ => h2 ⟨q, (hE q).2 hq⟩
        obtain ⟨g, hg, e1, e2⟩ := artin_galois_eq_lem_7826 H hζ artin_galois_eq_lem_5708
        refine ⟨g, artin_galois_mem_lem_70 (by norm_num) hg, ?_, ?_⟩
        · show matrix_linear_eq_lem_166 D w δ a ζ = w g
          rw [matrix_linear_eq_lem_166, dif_neg h1, dif_neg h2]; exact e1
        · show matrix_linear_eq_lem_166 D w' δ a ζ = w' g
          rw [matrix_linear_eq_lem_166, dif_neg h_eq_hyp_8490, dif_neg h2']; exact e2
  have hep : CoreArithmeticNs42 D w w' δ a ζ 200 fun v => tensor_liouville_eq_lem D v a := artin_galois_prop_lem_2054 (artin_galois_eq_lem_8958 H hζ artin_galois_eq_lem_5708) (by norm_num)
  refine ⟨?_, fun q => ⟨hR q, abs_iff_lem_180 H hζ (hch q), ?_⟩⟩
  · intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl
    exacts [hxi, abs_exists_lem_488, hep]
  · intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl | rfl
    exacts [artin_galois_prop_lem_2054 (artin_galois_eq_lem_5364 H hζ (hch q)) (by norm_num),
      artin_galois_prop_lem_2054 (artin_galois_eq_lem_4582 H hζ (hch q)) (by norm_num),
      artin_galois_prop_lem_2054 (artin_galois_eq_lem_8602 H hζ (hch q)) (by norm_num), artin_galois_prop_lem_2054 (artin_galois_eq_lem_5320 H hζ (hch q)) (by norm_num)]

end Arithmetic2.ArtinGaloisNs1284
