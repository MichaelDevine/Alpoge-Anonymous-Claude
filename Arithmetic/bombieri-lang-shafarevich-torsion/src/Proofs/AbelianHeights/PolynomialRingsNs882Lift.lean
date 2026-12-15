import Proofs.MatrixLinear.CCoreArithmeticNs2062
import Mathlib.Combinatorics.Nullstellensatz
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs1172.C.PolynomialRingsNs882
open MvPolynomial Matrix Height
open PolynomialRingsNs (ArtinGaloisStruct462 PolynomialRingsNs232)
open ArtinGaloisNs3042 (affineHeight WittSubspaceNs70 matrix_linear_exists_lem_724)
open Fintype (card)
open ArtinGaloisNs2890 (finrank_le_lem_6)
variable {ι κ : Type} [Fintype ι] [Fintype κ] {H : ℝ} {k m n e : ℕ} {a b : ArtinGaloisStruct462} {A : CombinatoricsGraphNs8 2} {y : MatrixLinearStruct196 2}

theorem lift (x : ι → ArtinGaloisStruct462) : ∃ (K : WittSubspaceNs70) (y : ι → K.F), x = fun i => (y i : ArtinGaloisStruct462) := ⟨.gen x, fun i => ⟨_, WittSubspaceNs70.witt_subspace_mem_lem_370 x i⟩, rfl⟩
theorem log_height_finrank_exists_lem_6 (a b : ArtinGaloisStruct462) : ∃ (K : WittSubspaceNs70) (x y : K.F), a = x ∧ b = y :=
  ⟨.gen ![a, b], ⟨_, WittSubspaceNs70.witt_subspace_mem_lem_370 _ 0⟩, ⟨_, WittSubspaceNs70.witt_subspace_mem_lem_370 _ 1⟩, rfl, rfl⟩
theorem log_height_finrank_eq_lem (K : WittSubspaceNs70) (x : K.F) : affineHeight ![1, (x : ArtinGaloisStruct462)] = logHeight₁ x / Module.finrank ℚ K.F := by
  rw [show ![1, (x : ArtinGaloisStruct462)] = fun i => ((![1, x] i : K.F) : ArtinGaloisStruct462) from funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩), matrix_linear_exists_lem_724,
    logHeight_swap, logHeight₁_eq_logHeight]
def S (H : ℝ) (n : ℕ) (a : ArtinGaloisStruct462) : Prop := affineHeight ![1, a] ≤ n * H
theorem S.mono (h : 1 ≤ H) (p : S H m a) (l : m ≤ n) : S H n a :=
  le_trans p (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (zero_le_one.trans h))
theorem S.mul (p : S H m a) (q : S H n b) : S H (m + n) (a * b) := by
  obtain ⟨K, x, y, rfl, rfl⟩ := log_height_finrank_exists_lem_6 a b
  have := div_le_div_of_nonneg_right (logHeight₁_mul_le x y) (finrank_le_lem_6 K.F).le
  rw [add_div, ← log_height_finrank_eq_lem, ← log_height_finrank_eq_lem, ← log_height_finrank_eq_lem] at this
  rw [S, Nat.cast_add, add_mul]
  exact this.trans (add_le_add p q)
theorem S.add (h : 1 ≤ H) (p : S H m a) (q : S H n b) : S H (m + n + 1) (a + b) := by
  obtain ⟨K, x, y, rfl, rfl⟩ := log_height_finrank_exists_lem_6 a b
  have := div_le_div_of_nonneg_right (logHeight₁_add_le x y) (finrank_le_lem_6 K.F).le
  rw [add_div, add_div, ← log_height_finrank_eq_lem, ← log_height_finrank_eq_lem, ← log_height_finrank_eq_lem, NumberField.totalWeight_eq_finrank, mul_div_cancel_left₀ _ (finrank_le_lem_6 K.F).ne'] at this
  rw [S] at p q
  refine this.trans ?_
  push_cast
  linarith [Real.log_two_lt_d9]
theorem S.mvpoly_poly_eq_lem_14 (p : S H m a) : S H m (-a) := by
  obtain ⟨K, x, -, rfl, -⟩ := log_height_finrank_exists_lem_6 a 0
  have := log_height_finrank_eq_lem K (-x)
  rw [logHeight₁_neg, ← log_height_finrank_eq_lem] at this
  exact this.trans_le p
theorem S.core_arithmetic_prop_lem_12 (h : 1 ≤ H) (p : S H m a) (q : S H n b) : S H (m + n + 1) (a - b) := sub_eq_add_neg a b ▸ p.add h q.mvpoly_poly_eq_lem_14
theorem S.mvpoly_poly_eq_lem : S H 0 1 := (log_height_finrank_eq_lem (.gen ![0]) 1).trans_le (by simp)
theorem S.mvpoly_poly_eq_lem_20 : S H 0 0 := (log_height_finrank_eq_lem (.gen ![0]) 0).trans_le (by simp)
theorem S.pow (p : S H m a) (k : ℕ) : S H (k * m) (a ^ k) := by
  induction k with
  | zero => rw [pow_zero, zero_mul]; exact .mvpoly_poly_eq_lem
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul p
theorem S.polynomial_rings_eq_of_mvpoly_poly_lem_4 (h : 1 ≤ H) (n : ℕ) : S H n n := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact .mvpoly_poly_eq_lem_20
  | succ n ih => rw [Nat.cast_succ]; exact ih.add h .mvpoly_poly_eq_lem
theorem S.core_arithmetic_prop_lem_8 (h : 1 ≤ H) {τ : Type} {s : Finset τ} {x : τ → ArtinGaloisStruct462} (p : ∀ i ∈ s, S H m (x i)) :
    S H (s.card * (m + 1)) (∑ i ∈ s, x i) := by
  induction s using Finset.cons_induction with
  | empty => exact S.mvpoly_poly_eq_lem_20.mono h (Nat.zero_le _)
  | cons i s z ih =>
    rw [Finset.sum_cons, Finset.card_cons]
    exact ((p i (Finset.mem_cons_self _ _)).add h (ih fun j u => p j (Finset.mem_cons_of_mem u))).mono h (le_of_eq (by ring))
theorem S.prod_eq_lem_2 (p : ∀ i, S H m (y i)) (α : Fin 3 → ℕ) : S H ((∑ i, α i) * m) (∏ i, y i ^ α i) := by
  rw [Fin.prod_univ_three, Fin.sum_univ_three, add_mul, add_mul]
  exact (((p 0).pow _).mul ((p 1).pow _)).mul ((p 2).pow _)
theorem coreArithmeticDef_100 (d : A.totalDegree ≤ e) : A.support.card ≤ (e + 1) ^ 3 :=
  (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ => Finset.range (e + 1)) (fun α i => α i)
    (fun _ z => Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_range_succ_iff.2
      ((monomial_le_degreeOf i z).trans ((degreeOf_le_totalDegree _ _).trans d)))) DFunLike.coe_injective.injOn).trans_eq (by simp)
theorem supp_coeff_tot_deg_le_lem_6 {α} (z : α ∈ A.support) : ∑ i, α i ≤ A.totalDegree :=
  (Finsupp.sum_fintype _ _ fun _ => rfl).symm.trans_le (le_totalDegree z)
theorem S.ev (h : 1 ≤ H) (d : A.totalDegree ≤ e) (c : ∀ α ∈ A.support, S H k (A.coeff α)) (p : ∀ i, S H m (y i)) :
    S H ((e + 1) ^ 3 * (k + e * m + 1)) (eval y A) := by
  rw [eval_eq']
  exact (S.core_arithmetic_prop_lem_8 h fun α z => ((c α z).mul (S.prod_eq_lem_2 p α)).mono h
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ ((supp_coeff_tot_deg_le_lem_6 z).trans d)) _)).mono h (Nat.mul_le_mul_right _ (coreArithmeticDef_100 d))
theorem suppCoeffDef {x : ι → ArtinGaloisStruct462} (p : ∀ i, S H m (x i)) : affineHeight x ≤ card ι * (m * H) := by
  classical
  obtain ⟨K, y, rfl⟩ := lift x
  have u : logHeight y ≤ ∑ s, logHeight ![1, y s] := by
    rw [← logHeight_fun_prod_eq (K := K.F) (α := ι) (ι := fun _ => Fin 2) (x := fun s => ![1, y s]) fun _ e =>
      one_ne_zero (congrFun e 0)]
    refine le_of_eq_of_le (congrArg _ (funext fun k => ?_)) (logHeight_comp_le (fun k => Pi.single k 1) _)
    rw [Function.comp_apply, Finset.prod_eq_single k (fun s _ z => by simp [z]) (by simp)]
    simp
  rw [matrix_linear_exists_lem_724]
  refine (div_le_div_of_nonneg_right u (finrank_le_lem_6 _).le).trans ?_
  rw [Finset.sum_div, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun s _ => ?_
  rw [logHeight_swap, ← logHeight₁_eq_logHeight, ← log_height_finrank_eq_lem]
  exact p s
theorem core_arithmetic_prop_lem_12 (x : ι → ArtinGaloisStruct462) (f : κ → ι) : affineHeight (x ∘ f) ≤ affineHeight x := by
  obtain ⟨K, y, rfl⟩ := lift x
  exact ((matrix_linear_exists_lem_724 K (y ∘ f)).trans_le (div_le_div_of_nonneg_right (logHeight_comp_le f y) (finrank_le_lem_6 _).le)).trans_eq (matrix_linear_exists_lem_724 K y).symm
theorem abelian_heights_ne_zero_lem_116 (R : ι → κ → ArtinGaloisStruct462) {J : ℝ} (ConvexMeasureNs1902 : 0 ≤ J) (r : ∀ i, affineHeight (R i) ≤ J) {v : κ → ArtinGaloisStruct462} {o : κ} (n : v o ≠ 0)
    (z : ∀ i, R i ⬝ᵥ v = 0) : ∃ w : κ → ArtinGaloisStruct462, w o ≠ 0 ∧ (∀ i, R i ⬝ᵥ w = 0) ∧ affineHeight w ≤ card κ * J + card κ ^ 2 := by
  obtain ⟨K, R, v, rfl, rfl⟩ : ∃ (K : WittSubspaceNs70) (R' : ι → κ → K.F) (v' : κ → K.F),
      (R = fun i k => (R' i k : ArtinGaloisStruct462)) ∧ v = fun k => (v' k : ArtinGaloisStruct462) :=
    ⟨.gen (Sum.elim (fun a : ι × κ => R a.1 a.2) v), fun i k => ⟨_, WittSubspaceNs70.witt_subspace_mem_lem_370 _ (.inl (i, k))⟩,
      fun k => ⟨_, WittSubspaceNs70.witt_subspace_mem_lem_370 _ (.inr k)⟩, rfl, rfl⟩
  have c : ∀ i (w : κ → K.F), ((fun k => (R i k : ArtinGaloisStruct462)) ⬝ᵥ fun k => (w k : ArtinGaloisStruct462)) = (R i ⬝ᵥ w : K.F) := fun i w =>
    ((algebraMap K.F ArtinGaloisStruct462).map_dotProduct _ _).symm
  obtain ⟨w, a, b, d⟩ := ArtinGaloisNs2890.small R ConvexMeasureNs1902 (fun i => (matrix_linear_exists_lem_724 K _).symm.trans_le (r i)) (.proj o : (κ → K.F) →ₗ[K.F] K.F)
    ⟨v, fun e => n (congrArg Subtype.val e), fun i => Subtype.ext ((c i v).symm.trans (z i))⟩
  exact ⟨_, fun e => a (Subtype.ext e), fun i => (c i w).trans (congrArg _ (b i)), (matrix_linear_exists_lem_724 K w).trans_le d⟩
theorem sum_ne_zero_of_tot_deg_lem (h : 1 ≤ H) (A : κ → CombinatoricsGraphNs8 2) (d : ∀ s, (A s).totalDegree ≤ e)
    (p : ∀ y : MatrixLinearStruct196 2, (∀ i, S H e (y i)) → ∀ s, S H m (eval y (A s))) {v : κ → ArtinGaloisStruct462} {o : κ} (n : v o ≠ 0)
    (z : ∑ s, v s • A s = 0) : ∃ w : κ → ArtinGaloisStruct462, w o ≠ 0 ∧ ∑ s, w s • A s = 0 ∧ affineHeight w ≤ (card κ ^ 2 * (m + 1) : ℕ) * H := by
  classical
  have c : ∀ (y : MatrixLinearStruct196 2) (w : κ → ArtinGaloisStruct462), (fun s => eval y (A s)) ⬝ᵥ w = eval y (∑ s, w s • A s) := fun y w => by
    simp [dotProduct, smul_eval, mul_comm]
  obtain ⟨w, a, b, u⟩ := abelian_heights_ne_zero_lem_116 (fun (y : Fin 3 → Fin (e + 1)) s => eval (fun i => ((y i : ℕ) : ArtinGaloisStruct462)) (A s))
    (J := card κ * (m * H)) (by positivity) (fun y => suppCoeffDef (p _ fun i => (S.polynomial_rings_eq_of_mvpoly_poly_lem_4 h _).mono h (y i).is_le)) n fun y => by rw [c, z, map_zero]
  refine ⟨w, a, eq_zero_of_eval_zero_at_prod_finset _ (fun _ => (Finset.range (e + 1)).image Nat.cast) (fun i => ?_) fun x hx => ?_,
    u.trans ?_⟩
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree _ _).trans
      (totalDegree_finsetSum_le fun s _ => (totalDegree_smul_le _ _).trans (d s)))
  · choose y core_arithmetic_le_lem_1694 y2 using fun i => Finset.mem_image.1 (hx i)
    rw [← c, ← show (fun i => (y i : ArtinGaloisStruct462)) = x from funext y2]
    exact b fun i => ⟨y i, Finset.mem_range.1 (core_arithmetic_le_lem_1694 i)⟩
  · push_cast
    linarith [mul_nonneg (sq_nonneg (card κ : ℝ)) (sub_nonneg.2 h)]
theorem IsAbsExistsPred156 (h : 1 ≤ H) (g : CoreArithmeticNs2062 2) (G : PolynomialRingsNs232 A) (hk : 2 * A.totalDegree * g.d ≤ k) (he : g.d * (2 * k) = e)
    (p : ∀ y : MatrixLinearStruct196 2, (∀ i, S H e (y i)) → S H m (eval y A) ∧ ∀ i, S H m (g.matrix_linear_exists_lem_20 y i)) : ∃ V, ArtinGaloisNs220 (2 * k) V ∧
      IsPolyCoeffNatDegNeZeroPred V ≤ (((k + 1) * (k + 1) + (e + 1) ^ 3) ^ 2 * (2 * k * m + (m + e * e) + 1) : ℕ) * H ∧ A ∣ g.pull V := by
  classical
  obtain ⟨ν, val_fld_3136, h_eq_hyp_9326⟩ : ∃ ν : Fin (k + 1) × Fin (k + 1) → Fin 3 →₀ ℕ, ν.Injective ∧ ∀ u, ∑ i, ν u i = 2 * k :=
    ⟨fun u => Finsupp.equivFunOnFinite.symm ![u.1, u.2, 2 * k - u.1 - u.2],
      fun u u' z => Prod.ext (Fin.ext (DFunLike.congr_fun z 0)) (Fin.ext (DFunLike.congr_fun z 1)), fun u => by
        have := u.1.2
        have := u.2.2
        rw [Fin.sum_univ_three]
        show (u.1 + u.2 + (2 * k - u.1 - u.2) : ℕ) = _
        omega⟩
  have hm : ∀ u, (monomial (ν u) (1 : ArtinGaloisStruct462)).IsHomogeneous (2 * k) := fun u =>
    isHomogeneous_monomial _ ((Finsupp.degree_eq_sum _).trans (h_eq_hyp_9326 u))
  have cf : ∀ (c : _ → ArtinGaloisStruct462) u, (∑ u, c u • monomial (ν u) (1 : ArtinGaloisStruct462)).coeff (ν u) = c u := fun c u => by
    simp [coeff_sum, coeff_monomial, val_fld_3136.eq_iff]
  have polynomial_rings_iff_lem_218 := fun (c : _ → ArtinGaloisStruct462) u (n : c u ≠ 0) => PolynomialRingsNs232.tot_deg_eq_lem_24 (A := ∑ u, c u • monomial (ν u) (1 : ArtinGaloisStruct462))
    (.sum _ _ _ fun u _ => (homogeneousSubmodule _ ArtinGaloisStruct462 _).smul_mem _ (hm u)) fun z => n (by rw [← cf c u, z]; simp)
  have pl : ∀ c : _ → ArtinGaloisStruct462, ∑ u, c u • g.pull (monomial (ν u) 1) = g.pull (∑ u, c u • monomial (ν u) 1) := fun c => by
    simp only [map_sum, map_smul]
  have ev : ∀ (y : MatrixLinearStruct196 2) α, eval y (monomial α 1) = ∏ i, y i ^ α i := fun y α => by
    rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  obtain ⟨c, c0, Q, q⟩ := PolynomialRingsNs.sum_ne_zero_of_card_tot_deg_lem_2 G _ _ (fun u => g.matrix_linear_eq_lem_4342 (hm u)) (by
    rw [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.mul_le_mul_right k hk, Nat.mul_le_mul_left A.totalDegree g.d_pos])
  obtain ⟨o, ho⟩ := Function.ne_iff.1 c0
  have F := g.tot_deg_ne_zero_lem_4 (polynomial_rings_iff_lem_218 c o ho).1
  rw [(polynomial_rings_iff_lem_218 c o ho).2, ← pl, q, he] at F
  have dq := (totalDegree_mul_of_isDomain G.1 (right_ne_zero_of_mul F.1.1)).symm.trans F.2
  obtain ⟨w, polynomial_rings_lt_lem_158, abelianHeightsDef_260, complexAnalyticDef_38⟩ := sum_ne_zero_of_tot_deg_lem h (Sum.elim (fun u => g.pull (monomial (ν u) 1)) fun α : Q.support => A * monomial α.1 1)
    (e := e) (m := 2 * k * m + (m + e * e)) (Sum.forall.2 ⟨fun u => he ▸ (g.matrix_linear_eq_lem_4342 (hm u)).totalDegree_le, fun α =>
      (totalDegree_mul _ _).trans ((Nat.add_le_add_left ((totalDegree_monomial_le _ _).trans (le_totalDegree α.2)) _).trans dq.le)⟩)
    (fun y s => Sum.forall.2 ⟨fun u => by
      rw [Sum.elim_inl, show eval y _ = eval (g.matrix_linear_exists_lem_20 y) _ from g.matrix_linear_eq_lem_7390 y _, ev]
      exact (S.prod_eq_lem_2 (p y s).2 _).mono h (h_eq_hyp_9326 u ▸ Nat.le_add_right _ _), fun α => by
      rw [Sum.elim_inr, map_mul, ev]
      exact ((p y s).1.mul (S.prod_eq_lem_2 s _)).mono h ((Nat.add_le_add_left (Nat.mul_le_mul_right _ ((supp_coeff_tot_deg_le_lem_6 α.2).trans (by omega))) _).trans
        (Nat.le_add_left _ _))⟩)
    (v := Sum.elim c fun α => -Q.coeff α.1) (o := .inl o) ho (by
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, q, neg_smul, ← mul_smul_comm, smul_monomial, smul_eq_mul, mul_one,
        Finset.sum_neg_distrib, ← Finset.mul_sum]
      rw [Finset.sum_coe_sort Q.support fun α => monomial α (Q.coeff α), support_sum_monomial_coeff, mul_neg, add_neg_cancel])
  refine ⟨_, ⟨(polynomial_rings_iff_lem_218 (w ∘ .inl) o polynomial_rings_lt_lem_158).1, (polynomial_rings_iff_lem_218 _ o polynomial_rings_lt_lem_158).2.le⟩, le_trans ?_ (complexAnalyticDef_38.trans ?_), ?_⟩
  · have : ∀ α : (∑ u, (w ∘ .inl) u • monomial (ν u) (1 : ArtinGaloisStruct462)).support, ∃ u, ν u = α := fun α => by_contra fun z =>
      mem_support_iff.1 α.2 (by simp [coeff_sum, coeff_monomial, not_exists.1 z])
    choose u hu using this
    exact le_of_eq_of_le (congrArg affineHeight (funext fun α => by rw [← hu α, cf]; rfl)) (core_arithmetic_prop_lem_12 w (.inl ∘ u))
  · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    have := coreArithmeticDef_100 (A := Q) (e := e) (by omega)
    gcongr
  · rw [Fintype.sum_sum_type, add_eq_zero_iff_eq_neg] at abelianHeightsDef_260
    rw [← pl]
    exact (dvd_neg.2 (Finset.dvd_sum fun α _ => by rw [smul_eq_C_mul]; exact (dvd_mul_right _ _).mul_left _)).trans abelianHeightsDef_260.symm.dvd
variable {f : CoreArithmeticNs2062 2}
theorem mvpoly_poly_tot_deg_ne_zero_lem (s : CoreArithmeticNs3798 f H) (m0 : 0 < m) (p : ∀ i, S H m (y i)) (r : ℕ) :
    ∀ i, S H (((f.d + 1) ^ 3 * (f.d + 2)) ^ r * m) (f.matrix_linear_exists_lem_20^[r] y i) := by
  induction r with
  | zero => rwa [pow_zero, one_mul]
  | succ r ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc, mul_assoc]
    have : 0 < ((f.d + 1) ^ 3 * (f.d + 2)) ^ r * m := by positivity
    exact fun i => (S.ev (k := 1) s.2.1 (f.hom i).totalDegree_le (fun α _ => (s.2.2.2 i α).trans_eq (by simp)) ih).mono s.2.1
      (Nat.mul_le_mul_left _ (by nlinarith))
theorem IsDerivExistsPred14 (s : CoreArithmeticNs3798 f H) (p : ∀ i, S H m (y i)) : S H (18 * ((f.d + 1) ^ 3 * (f.d + 2 + f.d * m + 1)) + 5) (eval y f.matrix_linear_eq_lem_128) := by
  have h := s.2.1
  have u : ∀ i j, S H _ (eval y (pderiv j (f.F i))) := fun i j =>
    have d := ((f.hom i).pderiv (i := j)).totalDegree_le.trans (Nat.sub_le _ _)
    S.ev (k := f.d + 2) h d (fun α z => by
      have := (monomial_le_degreeOf j z).trans ((degreeOf_le_totalDegree _ _).trans d)
      rw [coeff_pderiv]
      exact (S.mul (m := 1) ((s.2.2.2 i _).trans_eq (by simp)) ((S.polynomial_rings_eq_of_mvpoly_poly_lem_4 h _).add h .mvpoly_poly_eq_lem)).mono h (by omega)) p
  have t := fun i j k => ((u 0 i).mul (u 1 j)).mul (u 2 k)
  rw [PolynomialRingsNs.ArtinGaloisNs82.matrix_linear_eq_lem_128, det_fin_three]
  simp only [map_add, map_sub, map_mul, of_apply]
  exact ((((((t 0 1 2).core_arithmetic_prop_lem_12 h (t 0 2 1)).core_arithmetic_prop_lem_12 h (t 1 0 2)).add h (t 1 2 0)).add h (t 2 0 1)).core_arithmetic_prop_lem_12 h (t 2 1 0)).mono h (by omega)
theorem abelian_heights_exists_lem_94 (s : CoreArithmeticNs3798 f H) {L r : ℕ} (l : r ≤ L) : ∃ V, ArtinGaloisNs220 (T 5 (L + f.d)) V ∧ IsPolyCoeffNatDegNeZeroPred V ≤ (T 32 (L + f.d) : ℕ) * H ∧
    f.matrix_linear_eq_lem_128 ∣ (f.pow r).pull V := by
  have J := PolynomialRingsNs232.tot_deg_eq_lem_24 f.matrix_det_deriv_eq_lem_26 f.matrix_linear_ne_zero_lem_274
  have d0 := f.d_pos
  obtain ⟨V, a, b, c⟩ := IsAbsExistsPred156 s.2.1 (f.pow r) J.1 (k := 6 * f.d * f.d ^ r) (by
    rw [J.2, f.abs_eq_lem_504]; exact Nat.mul_le_mul_right _ (by omega)) (congrArg (· * _) (f.abs_eq_lem_504 r)) fun y p =>
      ⟨(IsDerivExistsPred14 s p).mono s.2.1 (Nat.le_add_right _ _), fun i => by
        rw [f.abs_eq_lem_822]; exact (mvpoly_poly_tot_deg_ne_zero_lem s (by positivity) p r i).mono s.2.1 (Nat.le_add_left _ _)⟩
  have hr : r ≤ T 0 (L + f.d) := core_arithmetic_le_lem_5026 0
  have hd : f.d ≤ T 0 (L + f.d) := core_arithmetic_le_lem_5026 0
  refine ⟨V, ⟨a.1, a.2.trans (tensorLiouvilleDef_134 5 0 ?_)⟩,
    b.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (tensorLiouvilleDef_134 30 0 ?_)) (zero_le_one.trans s.2.1)), c⟩
  all_goals
    repeat' first | exact Le.coreArithmeticDef_56 (by with_reducible assumption) | (apply Le.core_arithmetic_eq_lem_126; decide) | apply Le.add | apply Le.mul | apply Le.pow

end PolynomialRingsNs1172.C.PolynomialRingsNs882
