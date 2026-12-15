module
public import Proofs.ArtinGalois.CurvesLogStruct42

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement

namespace AbelianHeightsSpanNs

section Span
variable {F : Type} [Field F]

def AbelianHeightsSpanNs4 {ι : Type} [Fintype ι] (x : ι → F) (N : ℕ) (u : F) : Prop :=
  ∃ n : ι → ℤ, (∀ k, |n k| ≤ N) ∧ u = ∑ k, (n k : F) * x k

namespace AbelianHeightsSpanNs4
variable {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → F} {z : κ → F}

theorem mvpoly_poly_eq_lem_20 (N : ℕ) : AbelianHeightsSpanNs4 x N 0 := ⟨0, fun k => by simp, by simp⟩

theorem mono {N M : ℕ} {u : F} (h : AbelianHeightsSpanNs4 x N u) (hNM : N ≤ M) : AbelianHeightsSpanNs4 x M u := by
  obtain ⟨n, hn, rfl⟩ := h
  exact ⟨n, fun k => (hn k).trans (by exact_mod_cast hNM), rfl⟩

theorem wittSubspaceDef_20 [DecidableEq ι] (k : ι) : AbelianHeightsSpanNs4 x 1 (x k) :=
  ⟨Pi.single k 1, fun l => by by_cases h : l = k <;> simp [h], by simp [Pi.single_apply]⟩

theorem add {N M : ℕ} {u v : F} (hu : AbelianHeightsSpanNs4 x N u) (core_arithmetic_eq_lem_15176 : AbelianHeightsSpanNs4 x M v) : AbelianHeightsSpanNs4 x (N + M) (u + v) := by
  obtain ⟨n, hn, rfl⟩ := hu
  obtain ⟨n', hn', rfl⟩ := core_arithmetic_eq_lem_15176
  refine ⟨n + n', fun k => ?_, ?_⟩
  · simp only [Pi.add_apply]; push_cast
    exact (abs_add_le _ _).trans (add_le_add (hn k) (hn' k))
  · simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]

theorem mvpoly_poly_eq_lem_14 {N : ℕ} {u : F} (hu : AbelianHeightsSpanNs4 x N u) : AbelianHeightsSpanNs4 x N (-u) := by
  obtain ⟨n, hn, rfl⟩ := hu
  exact ⟨-n, fun k => by simpa using hn k, by simp [Finset.sum_neg_distrib]⟩

theorem core_arithmetic_prop_lem_12 {N M : ℕ} {u v : F} (hu : AbelianHeightsSpanNs4 x N u) (core_arithmetic_eq_lem_15176 : AbelianHeightsSpanNs4 x M v) : AbelianHeightsSpanNs4 x (N + M) (u - v) := by
  rw [sub_eq_add_neg]; exact hu.add core_arithmetic_eq_lem_15176.mvpoly_poly_eq_lem_14

theorem combinatorics_graph_prop_lem {N : ℕ} {u : F} (hu : AbelianHeightsSpanNs4 x N u) (c : ℤ) : AbelianHeightsSpanNs4 x (c.natAbs * N) ((c : F) * u) := by
  obtain ⟨n, hn, rfl⟩ := hu
  refine ⟨fun k => c * n k, fun k => ?_, ?_⟩
  · rw [abs_mul]; push_cast
    exact mul_le_mul (by simp) (hn k) (abs_nonneg _) (by positivity)
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_; push_cast; ring

theorem polynomial_rings_eq_zero_lem_4 {N : ℕ} {u : F} (hu : AbelianHeightsSpanNs4 x N u) (c : ℕ) : AbelianHeightsSpanNs4 x (c * N) ((c : F) * u) := by
  simpa using hu.combinatorics_graph_prop_lem (c : ℤ)

theorem core_arithmetic_prop_lem_8 {α : Type} (s : Finset α) (u : α → F) {N : ℕ} (h : ∀ a ∈ s, AbelianHeightsSpanNs4 x N (u a)) :
    AbelianHeightsSpanNs4 x (s.card * N) (∑ a ∈ s, u a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvpoly_poly_eq_lem_20 (x := x) 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, add_mul, one_mul, add_comm _ N]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem mul {N M : ℕ} {u v : F} (hu : AbelianHeightsSpanNs4 x N u) (core_arithmetic_eq_lem_15176 : AbelianHeightsSpanNs4 z M v) :
    AbelianHeightsSpanNs4 (fun p : ι × κ => x p.1 * z p.2) (N * M) (u * v) := by
  obtain ⟨n, hn, rfl⟩ := hu
  obtain ⟨n', hn', rfl⟩ := core_arithmetic_eq_lem_15176
  refine ⟨fun p => n p.1 * n' p.2, fun p => ?_, ?_⟩
  · rw [abs_mul]; push_cast
    exact mul_le_mul (hn _) (hn' _) (abs_nonneg _) (by positivity)
  · rw [Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    push_cast; ring

end AbelianHeightsSpanNs4
end Span

section h_step_hyp_30324
variable {F : Type} [Field F] [NumberField F]
open Height

private lemma log_height_le_lem_120 {ι : Type} [Finite ι] (L : ι → F) (hL : ∀ i, L i = 0 ∨ L i = 1 ∨ L i = -1) :
    logHeight L ≤ 0 := by
  classical
  let f : ι → Fin 3 := fun i => if L i = 0 then 0 else if L i = 1 then 1 else 2
  have hf : L = ![(0 : F), 1, -1] ∘ f := by
    ext i
    have h1 : (-1 : F) ≠ 1 := by norm_num
    have h0 : (-1 : F) ≠ 0 := by norm_num
    rcases hL i with h | h | h <;> simp [f, h, h1, h0]
  have h3 : logHeight ![(0 : F), 1, -1] = 0 := by
    rw [logHeight_cons_zero, ← logHeight₁_div_eq_logHeight]
    simp [logHeight₁_neg, logHeight₁_one]
  rw [hf]; exact (logHeight_comp_le f _).trans h3.le

omit [NumberField F] in
private lemma abelian_heights_lt_of_sum_lem (N k : ℕ) (hk : k ≤ N) (s : F) :
    ∑ r : Fin N, (if (r : ℕ) < k then s else 0) = k * s := by
  rw [Fin.sum_univ_eq_sum_range (fun r => if r < k then s else 0), ← Finset.sum_filter]
  have : (Finset.range N).filter (· < k) = Finset.range k := by
    ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [this]; simp

private lemma log_height_log_le_of_abs_lem_4 {ι : Type} [Fintype ι] (n : ι → ℤ) (N : ℕ) (hn : ∀ i, |n i| ≤ N) :
    logHeight (fun i => (n i : F)) ≤ totalWeight F * Real.log N := by
  let L : ι × Fin N → F := fun p => if (p.2 : ℕ) < (n p.1).natAbs then ((n p.1).sign : F) else 0
  have hrep : (fun i => (n i : F)) = fun i => ∑ r, L (i, r) * (fun _ : Fin N => (1 : F)) r := by
    ext i
    simp only [mul_one, L]
    rw [abelian_heights_lt_of_sum_lem N _ (by have := hn i; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this)]
    conv_lhs => rw [← Int.sign_mul_natAbs (n i)]
    push_cast; rw [Int.abs_eq_natAbs, Int.cast_natCast, mul_comm]
  rw [hrep]
  refine (logHeight_linearMap_apply_le L _).trans ?_
  have hL : logHeight L ≤ 0 := log_height_le_lem_120 L fun p => by
    simp only [L]
    split_ifs
    · rcases Int.sign_trichotomy (n p.1) with h | h | h <;> simp [h]
    · simp
  have h1 : logHeight (fun _ : Fin N => (1 : F)) = 0 :=
    show logHeight (1 : Fin N → F) = 0 from logHeight_one
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  linarith

theorem log_height_log_card_le_lem {ι ι' : Type} [Fintype ι] [Fintype ι'] (x : ι → F) (y : ι' → F) (N : ℕ)
    (h : ∀ j, AbelianHeightsSpanNs4 x N (y j)) :
    logHeight y ≤ totalWeight F * (Real.log (Fintype.card ι) + Real.log N) + logHeight x := by
  choose n hn hy using h
  have hrep : y = fun j => ∑ k, (fun p : ι' × ι => (n p.1 p.2 : F)) (j, k) * x k := funext hy
  rw [hrep]
  refine (logHeight_linearMap_apply_le (fun p : ι' × ι => (n p.1 p.2 : F)) x).trans ?_
  have := log_height_log_le_of_abs_lem_4 (F := F) (fun p : ι' × ι => n p.1 p.2) N fun p => hn p.1 p.2
  rw [Nat.card_eq_fintype_card]
  nlinarith
end h_step_hyp_30324

section Poly
variable {F : Type} [Field F]

def polynomialRingsDef_130 (A : F[X][X]) : F[X][X] := A.sum fun i a => monomial i (derivative a)

theorem poly_deriv_supp_eq_lem_2 (A : F[X][X]) (i : ℕ) : (polynomialRingsDef_130 A).coeff i = derivative (A.coeff i) := by
  classical
  simp only [polynomialRingsDef_130, Polynomial.sum_def, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (fun hi => by simp [Polynomial.notMem_support_iff.mp hi])]
  simp

theorem abelian_heights_le_lem_180 (A B : F[X][X]) : polynomialRingsDef_130 (A + B) = polynomialRingsDef_130 A + polynomialRingsDef_130 B := by
  ext1 i; simp [poly_deriv_supp_eq_lem_2]

theorem artin_galois_prop_lem_2202 {A : F[X][X]} {a b : ℕ} (h : DegreeLe A a) (hab : a ≤ b) : DegreeLe A b :=
  ⟨h.1.trans hab, fun i => (h.2 i).trans hab⟩

theorem combinatorics_graph_prop_lem_150 {A B : F[X][X]} {a b : ℕ} (hA : DegreeLe A a) (hB : DegreeLe B b) :
    DegreeLe (A * B) (a + b) := by
  refine ⟨natDegree_mul_le.trans (add_le_add hA.1 hB.1), fun k => ?_⟩
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun p _ =>
    natDegree_mul_le.trans (add_le_add (hA.2 _) (hB.2 _))

theorem coeff_nat_deg_eq_lem_16 {A B : F[X][X]} {a : ℕ} (hA : DegreeLe A a) (hB : DegreeLe B a) : DegreeLe (A + B) a :=
  ⟨(natDegree_add_le _ _).trans (max_le hA.1 hB.1), fun k => by
    rw [coeff_add]; exact (natDegree_add_le _ _).trans (max_le (hA.2 k) (hB.2 k))⟩

theorem coeff_nat_deg_eq_lem_8 {A : F[X][X]} {a : ℕ} (hA : DegreeLe A a) : DegreeLe (-A) a :=
  ⟨by rw [natDegree_neg]; exact hA.1, fun k => by rw [coeff_neg, natDegree_neg]; exact hA.2 k⟩

theorem nat_deg_le_lem_104 {A B : F[X][X]} {a : ℕ} (hA : DegreeLe A a) (hB : DegreeLe B a) : DegreeLe (A - B) a := by
  rw [sub_eq_add_neg]; exact coeff_nat_deg_eq_lem_16 hA (coeff_nat_deg_eq_lem_8 hB)

theorem coeff_lt_of_nat_deg_lem {p : F[X]} {a : ℕ} (hp : p.natDegree ≤ a) : DegreeLe (C p) a :=
  ⟨by simp, fun k => by rw [coeff_C]; split_ifs <;> simp [hp]⟩

theorem deriv_nat_deg_abs_eq_lem {A : F[X][X]} {a : ℕ} (hA : DegreeLe A a) : DegreeLe (polynomialRingsDef_130 A) a := by
  refine ⟨?_, fun k => by rw [poly_deriv_supp_eq_lem_2]; exact natDegree_derivative_le _ |>.trans (by have := hA.2 k; omega)⟩
  refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
  rw [poly_deriv_supp_eq_lem_2, coeff_eq_zero_of_natDegree_lt (hA.1.trans_lt hi)]; simp

theorem deriv_coeff_eq_lem_10 {A : F[X][X]} {a : ℕ} (hA : DegreeLe A a) : DegreeLe (derivative A) a := by
  refine ⟨natDegree_derivative_le _ |>.trans (by have := hA.1; omega), fun k => ?_⟩
  rw [coeff_derivative]
  exact natDegree_mul_le.trans (by
    have := hA.2 (k + 1); have h2 : ((↑k : F[X]) + 1).natDegree = 0 := by
      rw [show ((↑k : F[X]) + 1) = C ((k : F) + 1) by simp]; exact natDegree_C _
    omega)
end Poly

section AbelianHeightsSpanNs2
variable {F : Type} [Field F] {ι κ : Type} [Fintype ι] [Fintype κ]

def AbelianHeightsSpanNs2 (x : ι → F) (N : ℕ) (A : F[X][X]) : Prop := ∀ i j, AbelianHeightsSpanNs4 x N ((A.coeff i).coeff j)

namespace AbelianHeightsSpanNs2
variable {x : ι → F} {z : κ → F}

theorem mono {N M : ℕ} {A : F[X][X]} (h : AbelianHeightsSpanNs2 x N A) (hNM : N ≤ M) : AbelianHeightsSpanNs2 x M A :=
  fun i j => (h i j).mono hNM

theorem add {N M : ℕ} {A B : F[X][X]} (hA : AbelianHeightsSpanNs2 x N A) (hB : AbelianHeightsSpanNs2 x M B) :
    AbelianHeightsSpanNs2 x (N + M) (A + B) := fun i j => by simpa using (hA i j).add (hB i j)

theorem core_arithmetic_prop_lem_12 {N M : ℕ} {A B : F[X][X]} (hA : AbelianHeightsSpanNs2 x N A) (hB : AbelianHeightsSpanNs2 x M B) :
    AbelianHeightsSpanNs2 x (N + M) (A - B) := fun i j => by simpa using (hA i j).core_arithmetic_prop_lem_12 (hB i j)

theorem polynomial_rings_eq_zero_lem_4 {N : ℕ} {A : F[X][X]} (hA : AbelianHeightsSpanNs2 x N A) (c : ℕ) : AbelianHeightsSpanNs2 x (c * N) ((c : F[X][X]) * A) :=
  fun i j => by
    rw [show (c : F[X][X]) = C (C (c : F)) by simp, coeff_C_mul, coeff_C_mul]
    exact (hA i j).polynomial_rings_eq_zero_lem_4 c

theorem polynomialRingsDef_130 {N a : ℕ} {A : F[X][X]} (hA : AbelianHeightsSpanNs2 x N A) (hd : DegreeLe A a) :
    AbelianHeightsSpanNs2 x (a * N) (polynomialRingsDef_130 A) := fun i j => by
  rw [poly_deriv_supp_eq_lem_2, coeff_derivative]
  by_cases hj : j + 1 ≤ a
  · rw [show (A.coeff i).coeff (j + 1) * ((j : F) + 1) = ((j + 1 : ℕ) : F) * (A.coeff i).coeff (j + 1) by
      push_cast; ring]
    exact ((hA i (j + 1)).polynomial_rings_eq_zero_lem_4 (j + 1)).mono (Nat.mul_le_mul_right _ hj)
  · rw [coeff_eq_zero_of_natDegree_lt (by have := hd.2 i; omega), zero_mul]; exact AbelianHeightsSpanNs4.mvpoly_poly_eq_lem_20 _

theorem mvpoly_poly_deriv_mem_lem {N a : ℕ} {A : F[X][X]} (hA : AbelianHeightsSpanNs2 x N A) (hd : DegreeLe A a) :
    AbelianHeightsSpanNs2 x (a * N) (derivative A) := fun i j => by
  rw [coeff_derivative]
  by_cases hi : i + 1 ≤ a
  · rw [show ((↑i : F[X]) + 1) = C ((i + 1 : ℕ) : F) by simp, coeff_mul_C, mul_comm ((A.coeff (i + 1)).coeff j)]
    exact ((hA (i + 1) j).polynomial_rings_eq_zero_lem_4 (i + 1)).mono (Nat.mul_le_mul_right _ hi)
  · rw [coeff_eq_zero_of_natDegree_lt (p := A) (by have := hd.1; omega)]; simpa using AbelianHeightsSpanNs4.mvpoly_poly_eq_lem_20 _

theorem mul {N M a b : ℕ} {A B : F[X][X]} (hA : AbelianHeightsSpanNs2 x N A) (hB : AbelianHeightsSpanNs2 z M B) (ha : DegreeLe A a)
    (hb : DegreeLe B b) :
    AbelianHeightsSpanNs2 (fun p : ι × κ => x p.1 * z p.2) ((a + b + 1) * ((a + b + 1) * (N * M))) (A * B) := fun k l => by
  have hAB := combinatorics_graph_prop_lem_150 ha hb
  by_cases hk : k ≤ a + b
  · by_cases hl : l ≤ a + b
    · rw [coeff_mul, finsetSum_coeff]
      refine (AbelianHeightsSpanNs4.core_arithmetic_prop_lem_8 _ _ fun p _ => ?_).mono (Nat.mul_le_mul (by simp; omega) le_rfl)
      rw [coeff_mul]
      exact (AbelianHeightsSpanNs4.core_arithmetic_prop_lem_8 _ _ fun q _ => (hA _ _).mul (hB _ _)).mono (Nat.mul_le_mul (by simp; omega) le_rfl)
    · rw [coeff_eq_zero_of_natDegree_lt (by have := hAB.2 k; omega)]; exact AbelianHeightsSpanNs4.mvpoly_poly_eq_lem_20 _
  · rw [coeff_eq_zero_of_natDegree_lt (p := A * B) (by have := hAB.1; omega)]; simpa using AbelianHeightsSpanNs4.mvpoly_poly_eq_lem_20 _
end AbelianHeightsSpanNs2
end AbelianHeightsSpanNs2

section Family
variable {F : Type} [Field F]

def coeffAbsDef_6 {r : ℕ} (Ps : Fin r → F[X][X]) (s : ℕ) : Option (Fin r × Fin (s + 1) × Fin (s + 1)) → F
  | none => 1
  | some p => ((Ps p.1).coeff p.2.1).coeff p.2.2

theorem abelian_heights_prop_lem_312 {r : ℕ} (Ps : Fin r → F[X][X]) {s : ℕ} (hs : ∀ k, DegreeLe (Ps k) s) (k : Fin r) :
    AbelianHeightsSpanNs2 (coeffAbsDef_6 Ps s) 1 (Ps k) := fun i j => by
  classical
  by_cases hi : i ≤ s
  · by_cases hj : j ≤ s
    · exact AbelianHeightsSpanNs4.wittSubspaceDef_20 (x := coeffAbsDef_6 Ps s) (some (k, ⟨i, by omega⟩, ⟨j, by omega⟩))
    · rw [coeff_eq_zero_of_natDegree_lt (by have := (hs k).2 i; omega)]; exact AbelianHeightsSpanNs4.mvpoly_poly_eq_lem_20 _
  · rw [coeff_eq_zero_of_natDegree_lt (p := Ps k) (by have := (hs k).1; omega)]; simpa using AbelianHeightsSpanNs4.mvpoly_poly_eq_lem_20 _

theorem log_height_sum_le_lem_18 (m : ℕ) : DegreeLe (m : F[X][X]) 0 := by
  rw [show (m : F[X][X]) = C (m : F[X]) by simp]
  exact coeff_lt_of_nat_deg_lem (by simp)

end Family

section Heights
variable {F : Type} [Field F] [NumberField F]
open Height

theorem log_height_sum_le_lem_26 {ι : Type} [Fintype ι] (v : ι → F) :
    logHeight (fun o : Option ι => o.elim 1 v) ≤ ∑ i, logHeight₁ (v i) := by
  classical
  let y : (ι → Fin 2) → F := fun S => ∏ i, ![1, v i] (S i)
  let f : Option ι → ι → Fin 2 := fun o => o.elim (fun _ => 0) fun i j => if j = i then 1 else 0
  have hyf : (fun o : Option ι => o.elim 1 v) = y ∘ f := by
    ext o
    cases o with
    | none => simp [y, f]
    | some i =>
      simp only [Option.elim_some, Function.comp_apply, y, f]
      rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
      simp
  have hy : logHeight y = ∑ i, logHeight ![1, v i] :=
    logHeight_fun_prod_eq (x := fun i => ![1, v i]) fun i h => by simpa using congrFun h 0
  rw [hyf]
  refine (logHeight_comp_le f y).trans (le_of_eq ?_)
  rw [hy]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [logHeight_swap, ← logHeight₁_eq_logHeight]

theorem log_height_finrank_coeff_le_lem_2 : ((totalWeight F : ℕ) : ℝ) = finrank ℚ F := by
  exact_mod_cast NumberField.totalWeight_eq_finrank F

theorem log_height_finrank_le_of_coeff_abs_lem {r : ℕ} (Ps : Fin r → F[X][X]) (s : ℕ) {h : ℝ}
    (hh : ∀ k i j, ht ((Ps k).coeff i |>.coeff j) ≤ h) :
    logHeight (coeffAbsDef_6 Ps s) / finrank ℚ F ≤ r * (s + 1) ^ 2 * h := by
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have e : coeffAbsDef_6 Ps s = fun o => o.elim 1 fun p => ((Ps p.1).coeff p.2.1).coeff p.2.2 := by
    ext o; cases o <;> rfl
  rw [e, div_le_iff₀ hF]
  refine (log_height_sum_le_lem_26 _).trans ?_
  have : ∀ p : Fin r × Fin (s + 1) × Fin (s + 1), logHeight₁ (((Ps p.1).coeff p.2.1).coeff p.2.2) ≤
      h * finrank ℚ F := fun p => by
    have := hh p.1 p.2.1 p.2.2
    unfold ht at this
    rwa [div_le_iff₀ hF] at this
  refine (Finset.sum_le_sum fun p _ => this p).trans (le_of_eq ?_)
  simp [Finset.sum_const, Fintype.card_prod]; ring

theorem log_height_finrank_log_le_lem_2 {ι : Type} [Fintype ι] {x : ι → F} {N : ℕ} (hN : 1 ≤ N) {k : ι} (hk : x k = 1) {u : F}
    (hu : AbelianHeightsSpanNs4 x N u) :
    ht u ≤ Real.log (Fintype.card ι) + Real.log N + logHeight x / finrank ℚ F := by
  classical
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have h1 : AbelianHeightsSpanNs4 x N 1 := by rw [← hk]; exact (AbelianHeightsSpanNs4.wittSubspaceDef_20 k).mono hN
  have := log_height_log_card_le_lem x ![u, 1] N fun j => by
    fin_cases j
    · exact hu
    · exact h1
  rw [log_height_finrank_coeff_le_lem_2] at this
  unfold ht
  rw [logHeight₁_eq_logHeight, div_le_iff₀ hF, add_mul, div_mul_cancel₀ _ hF.ne']
  linarith
end Heights


end AbelianHeightsSpanNs

end Corollaries.Curves
