module
public import Proofs.CoreArithmetic.BinaryValuesWittSubspaceNs1170

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.BinaryValues
open MvPolynomial Arithmetic2.V.EffectiveForm NumberField Height Filter

namespace WittSubspaceNs1170

theorem mvpoly_poly_supp_eventually_lem_6 {σ : Type} (H : MvPolynomial σ ℤ) : ∀ᶠ g in atTop, Bounded2 g H := by
  filter_upwards [eventually_ge_atTop H.totalDegree,
    eventually_ge_atTop (∑ a ∈ H.support, (H.coeff a).natAbs)] with g h₁ h₂
  exact ⟨h₁, h₂.trans Nat.lt_two_pow_self.le⟩

theorem mvpoly_poly_abs_eq_lem_76 (σ : Type) [Finite σ] (e : ℕ) : {H : MvPolynomial σ ℤ | Bounded2 e H}.Finite := by
  classical
  let mon : (σ → Fin (e + 1)) → σ →₀ ℕ := fun v => Finsupp.equivFunOnFinite.symm fun i => v i
  have h_step_hyp_18768 : ∀ H : MvPolynomial σ ℤ, Bounded2 e H → ∀ a ∈ H.support, ∃ v, mon v = a :=
    fun H hH a ha => ⟨fun i => ⟨a i, Nat.lt_succ_of_le
      ((Finsupp.le_degree i a).trans ((le_totalDegree ha).trans hH.1))⟩,
      Finsupp.ext fun i => by simp [mon]⟩
  have hcoeff : ∀ H : MvPolynomial σ ℤ, Bounded2 e H → ∀ a, (H.coeff a).natAbs ≤ 2 ^ e :=
    fun H hH a => by
    by_cases ha : a ∈ H.support
    · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha).trans hH.2
    · simp [notMem_support_iff.1 ha]
  refine Set.Finite.of_injOn (f := fun H v => H.coeff (mon v))
    (t := Set.univ.pi fun _ => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e)) (fun H hH v _ => ?_)
    (fun H hH H' h_lt_hyp_1960 h => ?_) (Set.Finite.pi fun _ => Set.finite_Icc _ _)
  · have := hcoeff H hH (mon v)
    exact abs_le.1 (by rw [Int.abs_eq_natAbs]; exact_mod_cast this)
  · ext a
    by_cases ha : a ∈ H.support
    · obtain ⟨v, rfl⟩ := h_step_hyp_18768 H hH a ha
      exact congrFun h v
    by_cases ha' : a ∈ H'.support
    · obtain ⟨v, rfl⟩ := h_step_hyp_18768 H' h_lt_hyp_1960 a ha'
      exact congrFun h v
    rw [notMem_support_iff.1 ha, notMem_support_iff.1 ha']

theorem matrix_linear_exists_lem_1398 (g : BinaryPolynomial) :
    ∃ (D : ℚ) (G : MvPolynomial (Fin 2) ℤ), D ≠ 0 ∧ map (Int.castRingHom ℚ) G = C D * g := by
  classical
  let N : ℕ := ∏ m ∈ g.support, (g.coeff m).den
  have hN : (N : ℚ) ≠ 0 := by
    simp only [N, Nat.cast_prod]
    exact Finset.prod_ne_zero_iff.2 fun m _ => by exact_mod_cast (g.coeff m).den_nz
  refine ⟨N, ∑ m ∈ g.support, monomial m (((N / (g.coeff m).den : ℕ) : ℤ) * (g.coeff m).num), hN, ?_⟩
  ext m
  simp only [map_sum, map_monomial, coeff_sum, coeff_monomial, coeff_C_mul]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · have hd : (g.coeff m).den ∣ N := Finset.dvd_prod_of_mem _ hm
    simp only [eq_intCast, Int.cast_mul, Int.cast_natCast]
    rw [Nat.cast_div hd (by exact_mod_cast (g.coeff m).den_nz)]
    conv_rhs => rw [← Rat.num_div_den (g.coeff m)]
    ring
  · rw [notMem_support_iff.1 hm, mul_zero]

theorem abelian_heights_eq_of_mvpoly_poly_lem_68 (p : Fin 2 → ℤ) (Q : MvPolynomial (Fin 2) ℤ) :
    aeval (fun t => (p t : ℚ)) Q = ((eval p Q : ℤ) : ℚ) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [map_intCast]
  | add q r hq hr => simp only [map_add, Int.cast_add, hq, hr]
  | mul_X q i hq => simp only [map_mul, aeval_X, eval_X, Int.cast_mul, hq]

theorem artin_galois_eq_of_mvpoly_poly_lem_66 (Q : MvPolynomial (Fin 2) ℤ) (z : ℤ × ℤ) :
    ((eval ![z.1, z.2] Q : ℤ) : ℚ) = eval ![(z.1 : ℚ), (z.2 : ℚ)] (map (Int.castRingHom ℚ) Q) := by
  have matrix_linear_exists_lem_288 : ![(z.1 : ℚ), (z.2 : ℚ)] = fun t => ((![z.1, z.2] t : ℤ) : ℚ) := by
    funext t
    fin_cases t <;> rfl
  rw [matrix_linear_exists_lem_288, ← abelian_heights_eq_of_mvpoly_poly_lem_68, eval_map, aeval_def, algebraMap_int_eq]

theorem mvpoly_poly_supp_le_lem_78 (Q : MvPolynomial (Fin 2) ℤ) (z : ℤ × ℤ) :
    |((eval ![z.1, z.2] Q : ℤ) : ℝ)| ≤
      (∑ m ∈ Q.support, |(Q.coeff m : ℝ)|) * matrix_linear_le_lem_4 z ^ (Q.support.sup fun m => m 0 + m 1) := by
  have h1 : |(z.1 : ℝ)| ≤ matrix_linear_le_lem_4 z := by unfold matrix_linear_le_lem_4; linarith [abs_nonneg (z.2 : ℝ)]
  have h2 : |(z.2 : ℝ)| ≤ matrix_linear_le_lem_4 z := by unfold matrix_linear_le_lem_4; linarith [abs_nonneg (z.1 : ℝ)]
  have hs : 1 ≤ matrix_linear_le_lem_4 z := by unfold matrix_linear_le_lem_4; linarith [abs_nonneg (z.1 : ℝ), abs_nonneg (z.2 : ℝ)]
  rw [eval_eq', Int.cast_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [Int.cast_mul, abs_mul, Int.cast_prod, Fin.prod_univ_two]
  gcongr
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_pow, abs_mul, abs_pow]
  calc |(z.1 : ℝ)| ^ m 0 * |(z.2 : ℝ)| ^ m 1 ≤ matrix_linear_le_lem_4 z ^ m 0 * matrix_linear_le_lem_4 z ^ m 1 := by gcongr
    _ = matrix_linear_le_lem_4 z ^ (m 0 + m 1) := (pow_add _ _ _).symm
    _ ≤ matrix_linear_le_lem_4 z ^ (Q.support.sup fun m => m 0 + m 1) :=
      pow_le_pow_right₀ hs (Finset.le_sup (f := fun m : Fin 2 →₀ ℕ => m 0 + m           1) hm)

theorem log_height_finrank_log_le_lem_4 (n : ℤ) {A s : ℝ} {D : ℕ} (hA : 0 ≤ A) (hs : 1 ≤ s)
    (h : |(n : ℝ)| ≤ A * s ^ D) : logHeight₁ (n : ℚ) ≤ Real.log (1 + A) + D * Real.log s := by
  rw [Rat.logHeight₁_eq_log_max]
  simp only [Rat.num_intCast, Rat.den_intCast]
  have h_eq_hyp_5872 : 1 ≤ s ^ D := one_le_pow₀ hs
  have hpos : (0 : ℝ) < ((max n.natAbs 1 : ℕ) : ℝ) := by positivity
  rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log hpos ?_
  rw [Nat.cast_max, Nat.cast_one, Nat.cast_natAbs, Int.cast_abs]
  refine max_le ?_ ?_ <;> nlinarith [abs_nonneg (n : ℝ)]

theorem deriv_eq_zero_of_mvpoly_poly_lem_2 {σ ν : Type} (j : ν) (P : MvPolynomial σ ℤ) :
    pderiv (Sum.inr j) (rename (Sum.inl : σ → σ ⊕ ν) P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, Derivation.leibniz, pderiv_X, Pi.single_apply]

theorem witt_subspace_eq_of_fin_place_lem_62 (w : FinitePlace ℚ) (n : ℤ) : w (n : ℚ) = 1 ∨ w ((n : ℚ) + 1) = 1 := by
  have hna : IsNonarchimedean (w : ℚ → ℝ) := fun a b => map_add_le_max w a b
  have hle : ∀ k : ℤ, w (k : ℚ) ≤ 1 := fun k =>
    hna.apply_intCast_le_one (by simp) (by simp) (fun a => by simp)
  by_contra h
  push_neg at h
  have h0 : w (n : ℚ) < 1 := lt_of_le_of_ne (hle n) h.1
  have h1 : w ((n : ℚ) + 1) < 1 := lt_of_le_of_ne (by exact_mod_cast hle (n + 1)) h.2
  have h2 := map_add_le_max w ((n : ℚ) + 1) (-(n : ℚ))
  rw [add_neg_cancel_comm, map_one, map_neg_eq_map] at h2
  exact absurd h2 (not_le.2 (max_lt h1 h0))

theorem inf_place_log_eq_of_sum_lem_6 (q : ℚ) :
    ∑ v : InfinitePlace ℚ, (v.mult : ℝ) * Real.log (v q) = Real.log |(q : ℝ)| := by
  rw [Fintype.sum_unique]
  have core_arithmetic_eq_lem_15176 : (default : InfinitePlace ℚ) = Rat.infinitePlace := Subsingleton.elim _ _
  rw [core_arithmetic_eq_lem_15176, InfinitePlace.mult, if_pos Rat.isReal_infinitePlace, Rat.infinitePlace_apply]
  simp

theorem witt_subspace_eq_lem_2228 {x : Fin 2 ⊕ Fin 4 → ℚ} {v : Fin 2 → Fin 2 ⊕ Fin 4 → ℚ} (I : Fin 2 → Fin 2 ⊕ Fin 4)
    (core_arithmetic_eq_lem_15176 : ∀ s t, v s (I t) = if s = t then 1 else 0) : matrixDetDef_4 x v I = 1 / (x (I 0) * x (I 1)) := by
  unfold matrixDetDef_4
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, core_arithmetic_eq_lem_15176]
  simp
  ring

def combinatorics_graph_eq_of_finrank_lem (G₁ G₂ : MvPolynomial (Fin 2) ℤ) : Fin 4 → MvPolynomial (Fin 2) ℤ := ![X 0 + 1, X 1 + 1, G₁, G₂]

def matrix_linear_prop_lem_2 (P : Fin 4 → MvPolynomial (Fin 2) ℤ) (j : Fin 4) : MvPolynomial (Fin 2 ⊕ Fin 4) ℤ :=
  X (Sum.inr j) - rename Sum.inl (P j)

def lift (P : Fin 4 → MvPolynomial (Fin 2) ℤ) (z : ℤ × ℤ) : Fin 2 ⊕ Fin 4 → ℚ :=
  Sum.elim (fun t => ((eval ![z.1, z.2] (X t) : ℤ) : ℚ)) fun j => ((eval ![z.1, z.2] (P j) : ℤ) : ℚ)

def tangent_2 (P : Fin 4 → MvPolynomial (Fin 2) ℤ) (z : ℤ × ℤ) : Fin 2 → Fin 2 ⊕ Fin 4 → ℚ := fun s =>
  Sum.elim (fun t => if s = t then 1 else 0) fun j => ((eval ![z.1, z.2] (pderiv s (P j)) : ℤ) : ℚ)

theorem witt_subspace_eq_of_mvpoly_poly_lem_196 (P : Fin 4 → MvPolynomial (Fin 2) ℤ) (z : ℤ × ℤ) (Q : MvPolynomial (Fin 2) ℤ) :
    aeval (lift P z) (rename Sum.inl Q) = ((eval ![z.1, z.2] Q : ℤ) : ℚ) := by
  have h : lift P z ∘ Sum.inl = fun t => ((![z.1, z.2] t : ℤ) : ℚ) := by
    funext t
    simp [lift]
  rw [aeval_rename, h, abelian_heights_eq_of_mvpoly_poly_lem_68]

theorem witt_subspace_prop_of_mvpoly_poly_lem_40 (P : Fin 4 → MvPolynomial (Fin 2) ℤ) (z : ℤ × ℤ) :
    Tangent2 (matrix_linear_prop_lem_2 P) (lift P z) (tangent_2 P z) := by
  refine ⟨fun i => ?_, ?_, fun s t => rfl, fun s i => ?_⟩
  · rw [matrix_linear_prop_lem_2, map_sub, witt_subspace_eq_of_mvpoly_poly_lem_196, aeval_X]
    simp [lift]
  · have h : (Matrix.of fun i j => aeval (lift P z) (pderiv (Sum.inr j) (matrix_linear_prop_lem_2 P i))) = 1 := by
      ext i j
      simp [matrix_linear_prop_lem_2, deriv_eq_zero_of_mvpoly_poly_lem_2, pderiv_X, Pi.single_apply, Matrix.one_apply, eq_comm]
    rw [h, Matrix.det_one]
    exact one_ne_zero
  · rw [Fintype.sum_sum_type]
    simp only [matrix_linear_prop_lem_2, map_sub, pderiv_X, deriv_eq_zero_of_mvpoly_poly_lem_2,
      pderiv_rename Sum.inl_injective, witt_subspace_eq_of_mvpoly_poly_lem_196, tangent_2]
    simp [Pi.single_apply]

end WittSubspaceNs1170

open WittSubspaceNs1170 in
theorem witt_subspace_eq_lem_260 : WittSubspaceNs1170 := by
  intro e PolynomialRingsPointsNs h_le_hyp_1532 g₁ g₂ ε hε
  set MatrixLinearNs904 : BinaryPolynomial := pderiv 0 g₁ * pderiv 1 g₂ - pderiv 1 g₁ * pderiv 0 g₂ with h_step_hyp_17242
  by_cases h_lt_hyp_1466 : MatrixLinearNs904 = 0
  · refine ⟨1, 0, one_ne_zero, fun z _ => ?_⟩
    rw [h_lt_hyp_1466]
    simp [val, ev]
  have hg₁ : g₁ ≠ 0 := fun h => h_lt_hyp_1466 (by simp [h_step_hyp_17242, h])
  have hg₂ : g₂ ≠ 0 := fun h => h_lt_hyp_1466 (by simp [h_step_hyp_17242, h])
  obtain ⟨D₁, G₁, h_le_hyp_11480, hG₁⟩ := matrix_linear_exists_lem_1398 g₁
  obtain ⟨D₂, G₂, h_le_hyp_440, hG₂⟩ := matrix_linear_exists_lem_1398 g₂
  set P := combinatorics_graph_eq_of_finrank_lem G₁ G₂ with hP
  let Q : Fin 2 ⊕ Fin 4 → MvPolynomial (Fin 2) ℤ := Sum.elim X P
  let A : Fin 2 ⊕ Fin 4 → ℝ := fun l => ∑ m ∈ (Q l).support, |((Q l).coeff m : ℝ)|
  let Dg : Fin 2 ⊕ Fin 4 → ℕ := fun l => (Q l).support.sup fun m => m 0 + m 1
  set K₁ : ℝ := ∑ l, Real.log (1 + A l) with hK₁
  set PolynomialRingsNs280 : ℕ := ∑ l, Dg l with h_step_hyp_24056
  have hA : ∀ l, 0 ≤ A l := fun l => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h_le_hyp_7756 : 0 ≤ K₁ := Finset.sum_nonneg fun l _ => Real.log_nonneg (by linarith [hA l])
  obtain ⟨g, h_le_hyp_6990, hgB, h_lt_hyp_1080⟩ : ∃ g : ℕ, 6 ≤ g ∧ (∀ i, Bounded2 g (matrix_linear_prop_lem_2 P i)) ∧ (PolynomialRingsNs280 : ℝ) ≤ ε * (g + 1) := by
    obtain ⟨g, h1, h2, h3⟩ := ((eventually_ge_atTop 6).and ((eventually_all.2 fun i =>
      mvpoly_poly_supp_eventually_lem_6 (matrix_linear_prop_lem_2 P i)).and (eventually_ge_atTop ⌈(PolynomialRingsNs280 : ℝ) / ε⌉₊))).exists
    refine ⟨g, h1, h2, ?_⟩
    have h4 : (PolynomialRingsNs280 : ℝ) / ε ≤ g := (Nat.le_ceil _).trans (by exact_mod_cast h3)
    rw [div_le_iff₀ hε] at h4
    nlinarith
  have hS := mvpoly_poly_abs_eq_lem_76 (Fin 2) (e g)
  classical
  set E : BinaryPolynomial := ∏ R ∈ hS.toFinset.filter (· ≠ 0), map (Int.castRingHom ℚ) R with hE
  set H : BinaryPolynomial := g₁ * g₂ * MatrixLinearNs904 * E with hH
  set K₀ : ℝ := (PolynomialRingsPointsNs g (Module.finrank ℚ ℚ) : ℝ) * (1 + Real.log |(discr ℚ : ℝ)|) with hK₀
  have h_nat_deg_ne_zero_hyp_8 : E ≠ 0 := Finset.prod_ne_zero_iff.2 fun R hR h =>
    (Finset.mem_filter.1 hR).2 (map_injective _ Int.cast_injective (h.trans (map_zero _).symm))
  refine ⟨H, Real.exp (K₁ + K₀), ?_, fun z hz => ?_⟩
  · simp only [hH]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hg₁ hg₂) h_lt_hyp_1466) h_nat_deg_ne_zero_hyp_8
  set pt : Fin 2 → ℚ := ![(z.1 : ℚ), (z.2 : ℚ)] with matrix_linear_exists_lem_288
  have zmodDef_48 : ∀ f : BinaryPolynomial, val f z = eval pt f := fun f => rfl
  rw [zmodDef_48] at hz
  simp only [hH, map_mul] at hz
  obtain ⟨⟨⟨h_step_hyp_14232, h_step_hyp_2798⟩, h_card_hyp_38⟩, h_eq_hyp_752⟩ := by
    simpa only [mul_ne_zero_iff] using hz
  set x := lift P z with hx
  set v := tangent_2 P z with core_arithmetic_eq_lem_15176
  have hcard : Fintype.card (Fin 2 ⊕ Fin 4) ≤ g := by simp; omega
  rcases h_le_hyp_1532 g (Fin 2) (Fin 4) (matrix_linear_prop_lem_2 P) hcard hgB ℚ x v (witt_subspace_prop_of_mvpoly_poly_lem_40 P z) with
    ⟨R, h_step_hyp_14068, hRb, hR⟩ | core_arithmetic_eq_lem_7230
  ·
    exfalso
    apply h_eq_hyp_752
    simp only [hE, map_prod]
    refine Finset.prod_eq_zero (i := R) (Finset.mem_filter.2 ⟨hS.mem_toFinset.2 hRb, h_step_hyp_14068⟩) ?_
    have h : aeval (x ∘ Sum.inl) R = aeval (lift P z) (rename Sum.inl R) := by
      rw [aeval_rename]
    rw [h, witt_subspace_eq_of_mvpoly_poly_lem_196] at hR
    rw [matrix_linear_exists_lem_288, ← artin_galois_eq_of_mvpoly_poly_lem_66]
    exact_mod_cast hR
  have h_step_hyp_25874 : ∀ (G : MvPolynomial (Fin 2) ℤ) (D : ℚ) (g' : BinaryPolynomial), map (Int.castRingHom ℚ) G = C D * g' →
      ((eval ![z.1, z.2] G : ℤ) : ℚ) = D * eval pt g' ∧
      ∀ s, ((eval ![z.1, z.2] (pderiv s G) : ℤ) : ℚ) = D * eval pt (pderiv s g') := by
    intro G D g' hG
    refine ⟨by rw [artin_galois_eq_of_mvpoly_poly_lem_66, hG]; simp [matrix_linear_exists_lem_288], fun s => ?_⟩
    rw [artin_galois_eq_of_mvpoly_poly_lem_66, ← pderiv_map, hG, pderiv_C_mul]
    simp [matrix_linear_exists_lem_288]
  obtain ⟨h_step_hyp_31256, h_step_hyp_54082⟩ := h_step_hyp_25874 G₁ D₁ g₁ hG₁
  obtain ⟨h_step_hyp_62006, h_step_hyp_9560⟩ := h_step_hyp_25874 G₂ D₂ g₂ hG₂
  let a : InfinitePlace ℚ → Fin 2 → Fin 2 ⊕ Fin 4 := fun _ => ![Sum.inr 2, Sum.inr 3]
  have h_eq_hyp_1068 : matrixDetDef_4 x v ![Sum.inr 2, Sum.inr 3] = eval pt MatrixLinearNs904 / (eval pt g₁ * eval pt g₂) := by
    have e₁ : ∀ s, v s (Sum.inr 2) = D₁ * eval pt (pderiv s g₁) := fun s => h_step_hyp_54082 s
    have e₂ : ∀ s, v s (Sum.inr 3) = D₂ * eval pt (pderiv s g₂) := fun s => h_step_hyp_9560 s
    have f₁ : x (Sum.inr 2) = D₁ * eval pt g₁ := h_step_hyp_31256
    have f₂ : x (Sum.inr 3) = D₂ * eval pt g₂ := h_step_hyp_62006
    have h_lt_hyp_794 : eval pt MatrixLinearNs904 = eval pt (pderiv 0 g₁) * eval pt (pderiv 1 g₂) -
        eval pt (pderiv 1 g₁) * eval pt (pderiv 0 g₂) := by
      rw [h_step_hyp_17242, map_sub, map_mul, map_mul]
    unfold matrixDetDef_4
    rw [Matrix.det_fin_two]
    show v 0 (Sum.inr 2) / x (Sum.inr 2) * (v 1 (Sum.inr 3) / x (Sum.inr 3)) -
      v 0 (Sum.inr 3) / x (Sum.inr 3) * (v 1 (Sum.inr 2) / x (Sum.inr 2)) = _
    rw [e₁, e₁, e₂, e₂, f₁, f₂, h_lt_hyp_794]
    field_simp
  let c : FinitePlace ℚ → Fin 2 → Fin 2 ⊕ Fin 4 := fun w t =>
    if w (x (Sum.inl t)) = 1 then Sum.inl t else (![Sum.inr 0, Sum.inr 1] : Fin 2 → Fin 2 ⊕ Fin 4) t
  have h_step_hyp_868 : ∀ s t : Fin 2, v s ((![Sum.inr 0, Sum.inr 1] : Fin 2 → Fin 2 ⊕ Fin 4) t) =
      if s = t then 1 else 0 := by
    intro s t
    fin_cases s <;> fin_cases t <;>
      simp [core_arithmetic_eq_lem_15176, tangent_2, hP, combinatorics_graph_eq_of_finrank_lem, pderiv_X, Pi.single_apply, Derivation.map_one_eq_zero]
  have hvc : ∀ w s t, v s (c w t) = if s = t then 1 else 0 := by
    intro w s t
    by_cases h : w (x (Sum.inl t)) = 1
    · simp only [c, if_pos h]
      rfl
    · simp only [c, if_neg h]
      exact h_step_hyp_868 s t
  have hunit : ∀ (w : FinitePlace ℚ) (t : Fin 2), w (x (c w t)) = 1 := by
    intro w t
    simp only [c]
    split_ifs with h
    · exact h
    · have h' := (witt_subspace_eq_of_fin_place_lem_62 w (![z.1, z.2] t)).resolve_left (by simpa [hx, lift] using h)
      fin_cases t <;> simpa [hx, lift, hP, combinatorics_graph_eq_of_finrank_lem] using h'
  have h_mem_hyp_1720 : ∀ w, matrixDetDef_4 x v (c w) = 1 / (x (c w 0) * x (c w 1)) := fun w =>
    witt_subspace_eq_lem_2228 (c w) (hvc w)
  have hxc : ∀ w t, x (c w t) ≠ 0 := fun w t h => by
    have := hunit w t
    rw [h, map_zero] at this
    exact zero_ne_one this
  have hsum := core_arithmetic_eq_lem_7230 a c (fun _ => by
      rw [h_eq_hyp_1068]; exact div_ne_zero h_card_hyp_38 (mul_ne_zero h_step_hyp_14232 h_step_hyp_2798))
    (fun w => by rw [h_mem_hyp_1720]; exact one_div_ne_zero (mul_ne_zero (hxc w 0) (hxc w 1)))
  have hframe : Arithmetic2.V.infPlaceFinPlaceDef_4 (matrixDetDef_4 x v) (fun I s => x (I s)) a c =
      Real.log |((eval pt MatrixLinearNs904 / (eval pt g₁ * eval pt g₂) : ℚ) : ℝ)| := by
    simp only [Arithmetic2.V.infPlaceFinPlaceDef_4]
    rw [finsum_eq_zero_of_forall_eq_zero fun w => ?_, add_zero]
    · simp only [a]
      rw [h_eq_hyp_1068, inf_place_log_eq_of_sum_lem_6]
    · have coeff_ne_zero_of_val_lem : ¬ ∃ i, w (x (c w i)) ≠ 1 := by
        push_neg
        exact hunit w
      rw [if_neg coeff_ne_zero_of_val_lem, h_mem_hyp_1720, map_div₀, map_one, map_mul, hunit w 0, hunit w 1]
      simp
  rw [hframe, ← hK₀] at hsum
  have hs1 : 1 ≤ matrix_linear_le_lem_4 z := by unfold matrix_linear_le_lem_4; linarith [abs_nonneg (z.1 : ℝ), abs_nonneg (z.2 : ℝ)]
  have hL : 0 ≤ Real.log (matrix_linear_le_lem_4 z) := Real.log_nonneg hs1
  have hxQ : ∀ l, x l = ((eval ![z.1, z.2] (Q l) : ℤ) : ℚ) := by
    rintro (t | j) <;> rfl
  have h_eq_hyp_7622 : ∑ l, logHeight₁ (x l) ≤ K₁ + PolynomialRingsNs280 * Real.log (matrix_linear_le_lem_4 z) := by
    calc ∑ l, logHeight₁ (x l) ≤ ∑ l, (Real.log (1 + A l) + Dg l * Real.log (matrix_linear_le_lem_4 z)) :=
          Finset.sum_le_sum fun l _ => by
            rw [hxQ]
            exact log_height_finrank_log_le_lem_4 _ (hA l) hs1 (mvpoly_poly_supp_le_lem_78 (Q l) z)
      _ = K₁ + PolynomialRingsNs280 * Real.log (matrix_linear_le_lem_4 z) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hK₁, h_step_hyp_24056, Nat.cast_sum]
  have hgp : (0 : ℝ) < g + 1 := by positivity
  have h_eq_hyp_1326 : Real.log |((eval pt MatrixLinearNs904 / (eval pt g₁ * eval pt g₂) : ℚ) : ℝ)| ≤
      K₁ + K₀ + ε * Real.log (matrix_linear_le_lem_4 z) := by
    have h1 : (1 / (g + 1 : ℝ)) * ∑ l, logHeight₁ (x l) ≤ K₁ + ε * Real.log (matrix_linear_le_lem_4 z) := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hgp]
      have hg0 : (0 : ℝ) ≤ g := by positivity
      nlinarith [mul_nonneg h_le_hyp_7756 hg0, mul_nonneg (sub_nonneg.2 h_lt_hyp_1080) hL]
    linarith
  have hq : (0 : ℝ) < |((eval pt MatrixLinearNs904 / (eval pt g₁ * eval pt g₂) : ℚ) : ℝ)| := by
    apply abs_pos.2
    exact_mod_cast div_ne_zero h_card_hyp_38 (mul_ne_zero h_step_hyp_14232 h_step_hyp_2798)
  have hgg : (0 : ℝ) < |((eval pt g₁ * eval pt g₂ : ℚ) : ℝ)| := by
    apply abs_pos.2
    exact_mod_cast mul_ne_zero h_step_hyp_14232 h_step_hyp_2798
  have matrix_linear_eq_lem_5150 : Real.exp (K₁ + K₀ + ε * Real.log (matrix_linear_le_lem_4 z)) = Real.exp (K₁ + K₀) * matrix_linear_le_lem_4 z ^ ε := by
    rw [Real.exp_add, Real.rpow_def_of_pos (by linarith), mul_comm ε]
  rw [Real.log_le_iff_le_exp hq, matrix_linear_eq_lem_5150, Rat.cast_div, abs_div, div_le_iff₀ hgg] at h_eq_hyp_1326
  simp only [zmodDef_48, map_mul]
  exact h_eq_hyp_1326

end Arithmetic2.Deduction.BinaryValues
