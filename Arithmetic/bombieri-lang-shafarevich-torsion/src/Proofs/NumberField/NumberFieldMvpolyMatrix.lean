import Proofs.MvPolynomial.MvpolyPolyMatrixEq35
import Proofs.NumberField.NumberFieldPolyMatrix8
import Proofs.NumberField.NumberFieldPlaceFinrankEq17

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_10004
open MvPolynomial hiding funext
open Matrix
open Module (finrank)
variable {K L : Type} [Field K] [Field L] {N e e' k l m : ℕ} {X Y : Set (auxDef_270 K N)}
open Height
variable [NumberField K] [NumberField L] {ι κ : Type} [Fintype ι] [Fintype κ] {U V : ℝ}

def aux_sym_2211 (x : ι → K) : ℝ := logHeight x / finrank ℚ K
theorem aux_sym_8026 (x : auxDef_270 K N) : ht x = aux_sym_2211 x := rfl
theorem aux_sym_295 (K : Type) [Field K] [NumberField K] : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 Module.finrank_pos
theorem aux_le_lem_8466 (x : ι → K) : 0 ≤ aux_sym_2211 x := div_nonneg (logHeight_nonneg x) (aux_sym_295 K).le
theorem aux_eq_lem_6960 (x : ι → K) {c : K} (h : c ≠ 0) : aux_sym_2211 (c • x) = aux_sym_2211 x := by rw [aux_sym_2211, logHeight_smul_eq_logHeight x h, aux_sym_2211]
theorem aux_lem_26450 (x : ι → K) (n : ℕ) : aux_sym_2211 (x ^ n) = n * aux_sym_2211 x := by rw [aux_sym_2211, logHeight_pow, mul_div_assoc, aux_sym_2211]
theorem of_ring_hom_lem_126 (s : K →+* L) (x : ι → K) : aux_sym_2211 (s ∘ x) = aux_sym_2211 x := by
  rw [aux_sym_2211, aux_sym_2211, div_eq_div_iff (aux_sym_295 L).ne' (aux_sym_295 K).ne', mul_comm, mul_comm (logHeight x)]
  exact AuxNs604.M.aux_lem_6705 K L ι s x
theorem aux_eq_zero_lem_513 : aux_sym_2211 (0 : ι → K) = 0 := by rw [aux_sym_2211, logHeight_zero, zero_div]
theorem aux_lem_4545 (x : ι → K) (y : κ → K) : aux_sym_2211 (fun a : ι × κ => x a.1 * y a.2) ≤ aux_sym_2211 x + aux_sym_2211 y := by
  have z := add_nonneg (aux_le_lem_8466 x) (aux_le_lem_8466 y)
  obtain rfl | a := eq_or_ne x 0
  · simp only [Pi.zero_apply, zero_mul]; exact aux_eq_zero_lem_513.trans_le z
  obtain rfl | b := eq_or_ne y 0
  · simp only [Pi.zero_apply, mul_zero]; exact aux_eq_zero_lem_513.trans_le z
  rw [aux_sym_2211, logHeight_fun_mul_eq a b, add_div]; rfl
theorem aux_le_lem_9645 {x : ι → K} {y : κ → K} (h : ∀ a, y a = 0 ∨ ∃ b, y a = x b ∨ y a = -x b) : aux_sym_2211 y ≤ aux_sym_2211 x := by
  have : ∀ a, ∃ s : Fin 2 × ι ⊕ Unit, y a = Sum.elim (fun p => ![-1, 1] p.1 * x p.2) (0 : Unit → K) s := fun a => by
    rcases h a with h | ⟨b, h | h⟩
    exacts [⟨.inr (), h⟩, ⟨.inl (1, b), by simpa using h⟩, ⟨.inl (0, b), by simpa using h⟩]
  choose g hg using this
  have := aux_lem_4545 ![-1, 1] x
  rw [show aux_sym_2211 ![(-1 : K), 1] = 0 by rw [aux_sym_2211, ← logHeight₁_eq_logHeight, logHeight₁_neg, logHeight₁_one, zero_div],
    zero_add] at this
  rw [show y = _ ∘ g from funext hg]
  exact (div_le_div_of_nonneg_right ((logHeight_comp_le g _).trans (logHeight_sumElim_zero_eq _).le) (aux_sym_295 K).le).trans this
theorem card_sum_le_lem_47 [Nonempty κ] (A : ι × κ → K) (x : κ → K) :
    aux_sym_2211 (fun j => ∑ i, A (j, i) * x i) ≤ Fintype.card κ + aux_sym_2211 A + aux_sym_2211 x := by
  have := logHeight_linearMap_apply_le A x
  rw [NumberField.totalWeight_eq_finrank, Nat.card_eq_fintype_card] at this
  rw [aux_sym_2211, aux_sym_2211, aux_sym_2211, add_assoc, ← add_div, ← sub_le_iff_le_add, ← sub_div, div_le_iff₀' (aux_sym_295 K)]
  linarith [mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg (Fintype.card κ))) (aux_sym_295 K).le]
theorem small {ρ W : Type} [AddCommGroup W] [Module K W] (R : ρ → κ → K) {J : ℝ} (aux_sym_9461 : 0 ≤ J) (hR : ∀ i, aux_sym_2211 (R i) ≤ J)
    (φ : (κ → K) →ₗ[K] W) (h : ∃ v, φ v ≠ 0 ∧ ∀ i, R i ⬝ᵥ v = 0) :
    ∃ v, φ v ≠ 0 ∧ (∀ i, R i ⬝ᵥ v = 0) ∧ aux_sym_2211 v ≤ Fintype.card κ * J + Fintype.card κ ^ 2 := by
  classical
  obtain ⟨v, ⟨v1, v2⟩, aux_sym_6281⟩ := (measure fun v : κ → K => (Finset.univ.filter fun a => v a ≠ 0).card).wf.has_min _ h
  obtain ⟨w, aux_sym_6643, aux_sym_3055, aux_sym_2416⟩ := AuxNs604.aux_sym_8862 (Sum.elim R fun a : {a // v a = 0} => Pi.single a.1 1) (J * finrank ℚ K)
    (mul_nonneg aux_sym_9461 (aux_sym_295 K).le) (by
      rintro (i | a) <;> refine (div_le_iff₀ (aux_sym_295 K)).1 ?_
      · exact hR i
      · refine le_trans (aux_le_lem_9645 (x := (0 : Unit → K) ^ 0) fun b => ?_) (by rwa [aux_lem_26450, Nat.cast_zero, zero_mul])
        by_cases c : b = a <;> simp [c])
    ⟨v, fun z => v1 (by rw [z, map_zero]), by rintro (i | a); exacts [v2 i, by simp [a.2]]⟩
  have aux_sym_9490 : ∀ a, v a = 0 → w a = 0 := fun a z => by simpa using aux_sym_3055 (.inr ⟨a, z⟩)
  refine ⟨w, fun z => ?_, fun i => aux_sym_3055 (.inl i), ?_⟩
  · obtain ⟨a, ha⟩ := Function.ne_iff.1 aux_sym_6643
    replace ha : w a ≠ 0 := ha
    refine aux_sym_6281 (v - (v a / w a) • w) ⟨by rwa [map_sub, map_smul, z, smul_zero, sub_zero], fun i => by
      rw [dotProduct_sub, dotProduct_smul, v2, show R i ⬝ᵥ w = 0 from aux_sym_3055 (.inl i), smul_zero, sub_zero]⟩
      (Finset.card_lt_card ⟨fun b => ?_, fun c => ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact mt fun c => by simp [c, aux_sym_9490 b c]
    · simpa [ha] using c (Finset.mem_filter.2 ⟨Finset.mem_univ a, mt (aux_sym_9490 a) ha⟩)
  · have : Real.log ((Fintype.card κ).factorial : ℝ) ≤ Fintype.card κ ^ 2 :=
      (Real.log_le_log (by positivity) (show _ ≤ (Fintype.card κ : ℝ) ^ Fintype.card κ by
        exact_mod_cast Nat.factorial_le_pow _)).trans (by
        rw [Real.log_pow, sq]
        exact mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
    rw [aux_sym_2211, div_le_iff₀ (aux_sym_295 K)]
    nlinarith [aux_sym_295 K]
def aux_sym_6281 (K : Type) [Field K] (N m : ℕ) (μ : Fin (N + 1) → Fin (m + 1)) : AuxNs223 K N :=
  if ∑ i, (μ i : ℕ) = m then ∏ i, MvPolynomial.X i ^ (μ i : ℕ) else 0
omit [NumberField K] in
theorem aux_lem_21225 (μ) : (aux_sym_6281 K N m μ).IsHomogeneous m := by
  unfold aux_sym_6281
  split_ifs with h
  · have := IsHomogeneous.prod (R := K) Finset.univ _ _ fun i _ => isHomogeneous_X_pow i (μ i : ℕ)
    rwa [h] at this
  · exact isHomogeneous_zero _ _ _
omit [NumberField K] in
theorem sum_eq_lem_565 {G : AuxNs223 K N} (h : G.IsHomogeneous m) : ∃ c : _ → K, ∑ μ, c μ • aux_sym_6281 K N m μ = G := by
  rw [← Submodule.mem_span_range_iff_exists_fun, G.as_sum]
  refine Submodule.sum_mem _ fun ν z => ?_
  have d : ν.degree = m := by_contra fun w => mem_support_iff.1 z (h.coeff_eq_zero w)
  rw [monomial_eq, ← smul_eq_C_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun i => ⟨ν i, Nat.lt_succ_of_le (d ▸ ν.le_degree i)⟩,
    if_pos (ν.degree_eq_sum.symm.trans d)⟩)
theorem eval_le_lem_20 (x : auxDef_270 K N) (h : x ≠ 0) : aux_sym_2211 (fun μ => eval x (aux_sym_6281 K N m μ)) ≤ m * ht x := by
  have := logHeight_fun_prod_eq (K := K) (α := Fin m) (ι := fun _ => Fin (N + 1)) (x := fun _ => x) fun _ => h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  rw [ht, ← mul_div_assoc, ← this]
  refine aux_le_lem_9645 fun μ => ?_
  unfold aux_sym_6281
  split_ifs with c
  · let j : Fin m ≃ Σ i, Fin (μ i) := Fintype.equivOfCardEq (by simp [c])
    refine .inr ⟨fun a => (j a).1, .inl ?_⟩
    rw [j.prod_comp fun p => x p.1, Fintype.prod_sigma]
    simp
  · exact .inl (map_zero _)
def aux_decl_24 (y : auxDef_270 K N) (b : κ → K) (i j : Fin (N + 1)) (q : Fin (N + 1) × κ) : K :=
  ((if q.1 = j then y i else 0) - if q.1 = i then y j else 0) * b q.2
omit [NumberField K] in
theorem aux_eq_lem_6689 (y : auxDef_270 K N) (b : κ → K) (i j c) :
    aux_decl_24 y b i j ⬝ᵥ c = y i * ∑ a, c (j, a) * b a - y j * ∑ a, c (i, a) * b a := by
  simp only [aux_decl_24, dotProduct, Fintype.sum_prod_type_right, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum, mul_assoc, mul_comm (b _)]
theorem aux_le_lem_8713 (y : auxDef_270 K N) (b : κ → K) (i j) : aux_sym_2211 (aux_decl_24 y b i j) ≤ ht y + aux_sym_2211 b :=
  (aux_lem_4545 (fun l => (if l = j then y i else 0) - if l = i then y j else 0) b).trans (add_le_add_left (aux_le_lem_9645 fun l => by
    split_ifs with a b b
    exacts [.inl (by rw [← a, ← b, sub_self]), .inr ⟨_, .inl (sub_zero _)⟩, .inr ⟨_, .inr (zero_sub _)⟩,
      .inl (sub_self _)]) _)
theorem rel (t : aux_sym_328 K N m) (B : κ → AuxNs223 K N) (hB : ∀ a, (B a).IsHomogeneous m)
    (s : ∀ i, ∃ c : κ → K, ∑ a, c a • B a = t.F i) (g : AuxStruct27 (2 * m) X) {J : ℝ} (aux_sym_9461 : 0 ≤ J)
    (h : ∀ x ∈ X, ht (t.aux_sym_47 x) + aux_sym_2211 (fun a => eval x (B a)) ≤ J) : ∃ (c : Fin (N + 1) × κ → K) (r : K), r ≠ 0 ∧
      (∀ i, ∑ a, c (i, a) • B a = C r * t.F i) ∧
      aux_sym_2211 c ≤ ((N + 1) * Fintype.card κ) * J + ((N + 1) * Fintype.card κ) ^ 2 := by
  classical
  let φ : (Fin (N + 1) × κ → K) →ₗ[K] Fin (N + 1) → AuxNs223 K N :=
    .pi fun i => Fintype.linearCombination K B ∘ₗ LinearMap.funLeft K K (Prod.mk i)
  have hφ : ∀ c i, φ c i = ∑ a, c (i, a) • B a := fun c i => Fintype.linearCombination_apply _ _ _
  let R := fun p : X × Fin (N + 1) × Fin (N + 1) => aux_decl_24 (t.aux_sym_47 p.1) (fun a => eval p.1.1 (B a)) p.2.1 p.2.2
  have hR : ∀ p c, R p ⬝ᵥ c = t.aux_sym_47 p.1 p.2.1 * eval p.1.1 (φ c p.2.2) - t.aux_sym_47 p.1 p.2.2 * eval p.1.1 (φ c p.2.1) :=
    fun p c => by simp only [R, aux_eq_lem_6689, hφ, map_sum, smul_eval]
  choose c hc using s
  have e : φ (fun q => c q.1 q.2) = t.F := funext fun i => (hφ _ i).trans (hc i)
  obtain ⟨v, v1, v2, v3⟩ := small R aux_sym_9461 (fun p => (aux_le_lem_8713 _ _ _ _).trans (h _ p.1.2)) φ
    ⟨_, fun z => t.aux_ne_zero_lem_1096 one_ne_zero (funext fun i => by rw [aux_sym_328.aux_sym_47, ← e, z]; exact map_zero _), fun p => by
      rw [hR, e]; exact sub_eq_zero.2 (mul_comm _ _)⟩
  obtain ⟨r, hr⟩ := t.eq_of_eval_lem_3 (G := φ v) (fun i => hφ v i ▸ IsHomogeneous.sum _ _ _ fun a _ =>
    (homogeneousSubmodule _ K m).smul_mem _ (hB a)) g fun x y i j =>
      sub_eq_zero.1 ((hR (⟨x, y⟩, i, j) v).symm.trans (v2 _))
  exact ⟨v, r, fun z => v1 (funext fun i => by simp [hr, z]), fun i => (hφ v i).symm.trans (hr i), by simpa using v3⟩
theorem eval_le_of_card_sum_lem [Nonempty κ] (t : aux_sym_328 K N m) (B : κ → AuxNs223 K N) (hB : ∀ a, (B a).IsHomogeneous m)
    (s : ∀ i, ∃ c : κ → K, ∑ a, c a • B a = t.F i) (g : AuxStruct27 (2 * m) X) {J n : ℝ} (aux_sym_9461 : 0 ≤ J)
    (hn : (N + 1) * Fintype.card κ ≤ n) (h : ∀ x ∈ X, ht (t.aux_sym_47 x) + aux_sym_2211 (fun a => eval x (B a)) ≤ J) (z : auxDef_270 K N) :
    ht (t.aux_sym_47 z) ≤ aux_sym_2211 (fun a => eval z (B a)) + (n * J + 2 * n ^ 2) := by
  obtain ⟨c, r, aux_sym_6612, a, b⟩ := rel t B hB s g aux_sym_9461 h
  have := card_sum_le_lem_47 c fun a => eval z (B a)
  rw [show (fun j => ∑ i, c (j, i) * eval z (B i)) = r • t.aux_sym_47 z from funext fun j => by
    simpa [smul_eval, aux_sym_328.aux_sym_47] using congrArg (eval z) (a j), aux_eq_lem_6960 _ aux_sym_6612] at this
  have aux_sym_5336 : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have aux_sym_5555 : (Fintype.card κ : ℝ) ≤ (N + 1) * Fintype.card κ := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
  generalize ((N : ℝ) + 1) * Fintype.card κ = w at *
  rw [aux_sym_8026]
  nlinarith
def aux_sym_2745 (N e : ℕ) : ℕ := 4 * ((N + 1) ^ 2 * (e + 1) ^ (N + 1)) ^ 2
theorem AuxNs1402.aux_sym_47 {f : aux_sym_328 K N e} (h : f.AuxNs8 X Y) (b : AuxNs1402 V Y) : ∀ x ∈ X, ht (f.aux_sym_47 x) ≤ V := fun x y =>
  let ⟨_, c0, z⟩ := h x y
  (aux_eq_lem_6960 _ c0).symm.trans_le (b _ z).2
theorem aux_le_lem_7038 {J : ℝ} (aux_sym_7338 : 0 ≤ U) (h : J ≤ 2 * (e + 1) * U) :
    ((N + 1) ^ 2 * (e + 1) ^ (N + 1)) * J + 2 * ((N + 1) ^ 2 * (e + 1) ^ (N + 1)) ^ 2 ≤ aux_sym_2745 N e * (U + 1) := by
  have a : (1 : ℝ) ≤ e + 1 := le_add_of_nonneg_left (by positivity)
  have b : (e : ℝ) + 1 ≤ (N + 1) ^ 2 * (e + 1) ^ (N + 1) := (le_self_pow₀ a N.succ_ne_zero).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (le_add_of_nonneg_left N.cast_nonneg)))
  rw [aux_sym_2745]
  push_cast
  generalize ((N : ℝ) + 1) ^ 2 * (e + 1) ^ (N + 1) = n at *
  nlinarith [mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b zero_le_two) aux_sym_7338))
    (zero_le_one.trans (a.trans b)), mul_nonneg (sq_nonneg n) aux_sym_7338]
theorem AuxNs1402.aux_sym_189 (g : AuxStruct27 k X) (a : AuxNs1402 U X) : 0 ≤ U :=
  let ⟨x, y, _⟩ := g.ex (aux_lem_25493 fun _ _ => trivial)
  (aux_le_lem_8466 x).trans (a x y).2
theorem aux_le_lem_5239 {f : aux_sym_328 K N e} (h : f.AuxNs8 X Y) (g : AuxStruct27 (2 * e) X) (a : AuxNs1402 U X) (b : AuxNs1402 U Y) {z : auxDef_270 K N}
    (z0 : z ≠ 0) : ht (f.aux_sym_47 z) ≤ e * ht z + aux_sym_2745 N e * (U + 1) := by
  have aux_sym_7338 := a.aux_sym_189 g
  have aux_sym_3759 := N.cast_nonneg (α := ℝ)
  have e0 := e.cast_nonneg (α := ℝ)
  refine (eval_le_of_card_sum_lem f (aux_sym_6281 K N e) aux_lem_21225 (fun i => sum_eq_lem_565 (f.hom i)) g (J := U + e * U) (by positivity) ?_ (fun x y =>
    add_le_add (b.aux_sym_47 h x y) ((eval_le_lem_20 x (a x y).1).trans (mul_le_mul_of_nonneg_left (a x y).2 e0))) z).trans
    (add_le_add (eval_le_lem_20 z z0) (aux_le_lem_7038 aux_sym_7338 (by nlinarith [mul_nonneg e0 aux_sym_7338])))
  simp only [Fintype.card_fun, Fintype.card_fin]
  push_cast
  gcongr
  nlinarith
theorem le_of_mvpoly_ideal_lem_8 {f : aux_sym_328 K N e} (aux_sym_7111 : ∀ i, MvPolynomial.X i ^ (m + e) ∈ Ideal.span (Set.range f.F)) (h : f.AuxNs8 X Y)
    (g : AuxStruct27 (2 * (m + e)) X) (a : AuxNs1402 U X) (b : AuxNs1402 U Y) {z : auxDef_270 K N} (z0 : z ≠ 0) :
    e * ht z ≤ ht (f.aux_sym_47 z) + aux_sym_2745 N (m + e) * (U + 1) := by
  have aux_sym_7338 := a.aux_sym_189 g
  have e0 := e.cast_nonneg (α := ℝ)
  have k : ∀ x : auxDef_270 K N, x ≠ 0 → aux_sym_2211 (fun p : _ × Fin (N + 1) => eval x (aux_sym_6281 K N m p.1 * f.F p.2)) ≤
      m * ht x + ht (f.aux_sym_47 x) := fun x y => by
    simp only [map_mul]
    exact (aux_lem_4545 (fun μ => eval x (aux_sym_6281 K N m μ)) (f.aux_sym_47 x)).trans (add_le_add_left (eval_le_lem_20 x y) _)
  have := eval_le_of_card_sum_lem (aux_sym_328.aux_sym_9569 K N (m + e)) _ (fun p : _ × Fin (N + 1) => (aux_lem_21225 p.1).mul (f.hom p.2)) (fun i => by
      obtain ⟨q, aux_sym_1323, aux_sym_1492⟩ := mvpoly_sum_eq_of_ideal_lem_3 f.hom (isHomogeneous_X_pow i _) (aux_sym_7111 i)
      choose c hc using fun j => sum_eq_lem_565 (aux_sym_1323 j)
      refine ⟨fun p => c p.2 p.1, Eq.trans ?_ aux_sym_1492⟩
      simp only [Fintype.sum_prod_type_right, ← hc, Finset.sum_mul, smul_mul_assoc])
    g (J := (m + e : ℕ) * U + (m * U + U)) (by positivity) ?_ (fun x y => add_le_add (by
      rw [aux_sym_328.aux_eq_lem_11545, aux_sym_8026, aux_lem_26450]
      exact mul_le_mul_of_nonneg_left (a x y).2 (by positivity)) ((k x (a x y).1).trans
      (add_le_add (mul_le_mul_of_nonneg_left (a x y).2 (by positivity)) (b.aux_sym_47 h x y)))) z |>.trans
    (add_le_add (k z z0) (aux_le_lem_7038 (N := N) (e := m + e) aux_sym_7338 (by push_cast; nlinarith [mul_nonneg e0 aux_sym_7338])))
  · rw [aux_sym_328.aux_eq_lem_11545, aux_sym_8026, aux_lem_26450, ← aux_sym_8026, Nat.cast_add] at this
    linarith
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    push_cast
    rw [mul_comm (_ ^ _) ((N : ℝ) + 1), ← mul_assoc, ← sq]
    gcongr
    linarith
theorem AuxNs1402.map (a : AuxNs1402 U X) (s : K →+* L) : AuxNs1402 U ((s ∘ ·) '' X) := by
  rintro _ ⟨x, y, rfl⟩
  exact ⟨fun z => (a x y).1 (funext fun i => (map_eq_zero s).1 (congrFun z i)), (of_ring_hom_lem_126 s x).trans_le (a x y).2⟩
theorem aux_le_lem_5898 {u : GL (Fin (N + 1)) K} (h : Frame ((u.1 *ᵥ ·) '' X)) (a : AuxNs1402 U X) (z : auxDef_270 K N) :
    ht (u.1 *ᵥ z) ≤ ht z + 2 * (N + 1) ^ 4 * (U + 1) := by
  let S := {x ∈ X | ht (u.1 *ᵥ x) ≤ 0}
  have one : aux_sym_2211 ((0 : Unit → K) ^ 0) ≤ 0 := by rw [aux_lem_26450, Nat.cast_zero, zero_mul]
  have fr : Frame ((u.1 *ᵥ ·) '' S) := ⟨h.1.imp fun x y => ⟨⟨y.1, (congrArg ht y.2).trans_le
      ((aux_le_lem_9645 fun _ => .inr ⟨(), .inl (by simp)⟩).trans one)⟩, y.2⟩,
    fun i => (h.2 i).imp fun c w => ⟨w.1, w.2.imp fun x y => ⟨⟨y.1, (congrArg ht y.2).trans_le
      ((aux_le_lem_9645 fun b => by by_cases n : b = i <;> simp [n]).trans ((aux_eq_lem_6960 _ w.1).trans_le one))⟩, y.2⟩⟩⟩
  have aux_sym_7338 : 0 ≤ U := h.1.elim fun x y => (aux_le_lem_8466 x).trans (a x y.1).2
  let R := fun p : S × Fin (N + 1) × Fin (N + 1) => aux_decl_24 (u.1 *ᵥ p.1.1) p.1.1 p.2.1 p.2.2
  have hR : ∀ p c, R p ⬝ᵥ c = (u.1 *ᵥ p.1.1) p.2.1 * (of (Function.curry c) *ᵥ p.1.1) p.2.2 -
      (u.1 *ᵥ p.1.1) p.2.2 * (of (Function.curry c) *ᵥ p.1.1) p.2.1 := fun p c => aux_eq_lem_6689 _ _ _ _ _
  obtain ⟨v, v1, v2, v3⟩ := small R aux_sym_7338 (fun p => (aux_le_lem_8713 _ _ _ _).trans
    ((add_le_add p.1.2.2 (a _ p.1.2.1).2).trans_eq (zero_add _))) LinearMap.id
    ⟨fun q => u.1 q.1 q.2, fun w => u.ne_zero (Matrix.ext fun i j => congrFun w (i, j)), fun p => by
      rw [hR]; exact sub_eq_zero.2 (mul_comm _ _)⟩
  obtain ⟨t, ht'⟩ := fr.aux_decl_414 (RingHom.id K) (RingHom.id K) (A := of (Function.curry v) * u⁻¹.1) (by
    rintro _ ⟨x, y, rfl⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (aux_sym_328.aux_eq_lem_12787 u x ▸ (aux_sym_328.aux_sym_378 u).aux_ne_zero_lem_1096 (a x y.1).1)
    replace hi : (u.1 *ᵥ x) i ≠ 0 := hi
    refine ⟨(of (Function.curry v) *ᵥ x) i / (u.1 *ᵥ x) i, funext fun j => ?_⟩
    change (_ *ᵥ u.1 *ᵥ x) j = _ * (u.1 *ᵥ x) j
    rw [mulVec_mulVec, Units.inv_mul_cancel_right, div_mul_eq_mul_div, eq_div_iff hi]
    linear_combination (hR (⟨x, y⟩, i, j) v).symm.trans (v2 _))
  rw [Units.mul_inv_eq_iff_eq_mul, smul_mul_assoc, one_mul] at ht'
  have := card_sum_le_lem_47 v z
  rw [show (fun j => ∑ i, v (j, i) * z i) = t • u.1 *ᵥ z from (congrArg (· *ᵥ z) ht').trans (smul_mulVec _ _ _),
    aux_eq_lem_6960 _ fun w => v1 (funext fun q => by simpa [w] using congrFun₂ ht' q.1 q.2)] at this
  simp only [Fintype.card_prod, Fintype.card_fin] at v3 this
  push_cast at v3 this
  have n1 : (1 : ℝ) ≤ N + 1 := le_add_of_nonneg_left N.cast_nonneg
  have aux_sym_6544 := le_self_pow₀ n1 four_ne_zero
  have aux_sym_1186 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ n1 (by norm_num : 2 ≤ 4)) aux_sym_7338
  rw [aux_sym_8026, aux_sym_8026]
  nlinarith [mul_nonneg (pow_nonneg (zero_le_one.trans n1) 4) aux_sym_7338]

end aux_sym_10004
