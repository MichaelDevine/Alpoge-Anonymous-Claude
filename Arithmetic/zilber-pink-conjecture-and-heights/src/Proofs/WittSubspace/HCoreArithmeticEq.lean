import Proofs.MatrixLinear.MatrixLinearNs1846NormSum14
import Proofs.MatrixLinear.MatrixLinearNs2118MatrixLinearEq
import Proofs.MatrixLinear.PolynomialRingsNs1004MatrixLinearNs120

set_option autoImplicit false
noncomputable section
namespace PureShimura.W.PolynomialRingsNs1122.H
export PureShimura.MatrixLinearNs1846 (CombinatoricsGraphNs186 CoreArithmeticNs86 FinrankSubmoduleAbsStruct2 CombinatoricsGraphNs12 CoreArithmeticNs3798 MvpolyPolyStruct108 IsDetExistsPred2 IsSubmoduleExistsPred60 CardStruct2 IsSubmoduleLogAbsExistsPred coreArithmeticDef_2398 MatrixLinearNs70 PolynomialRingsNs852 IsMatrixLinearExistsPred276 IsValExistsPred110 IsMatrixLinearLtPred50 IsMatrixLinearExistsPred270 ConvexMeasureNs1988 IsArtinGaloisExistsPred38 IsDetAbsExistsPred2 IsMatrixLinearExistsPred560 IsLinIndepExistsPred22)
open MvPolynomial Matrix
variable {A κ : Type} [Fintype κ] {Y : Set A} {a : A → ℂ} {b : A → κ → ℂ} {k e Δ Q : ℕ} {B : ℝ}

omit [Fintype κ] in
theorem _root_.PureShimura.MatrixLinearNs1846.CoreArithmeticNs3798.core_arithmetic_eq_lem_15082 {σ : Type} {w : σ → ℕ} {z : A → σ → ℂ} (h : CoreArithmeticNs3798 Y w z e Δ Q B) : W.CoreArithmeticNs3798 Y w z e Δ Q B :=
  ⟨h.complex_analytic_eq_zero_of_mvpoly_poly_lem_12, h.deg, h.matrix_linear_nonempty_lem_12.imp fun _ a => ⟨a.1, fun y m => (a.2.1 y m).imp fun _ b => ⟨b.1, fun i => (b.2 i).core_arithmetic_eq_lem_15082⟩, a.2.2⟩⟩
theorem small (h : CoreArithmeticNs3798 Y (fun o : Option κ => o.elim k fun _ => 1) (fun y o => o.elim (a y) (b y)) e Δ Q B) (hB : 0 ≤ B)
    (M : Fin (e + 1) → κ → ℤ) (n : ℕ) (H : MvPolynomial (Option (Fin (e + 1))) ℂ) (B₁ : ℝ) (mvpoly_poly_eq_lem_1986 : 0 ≤ B₁)
    (hM : ∀ j, ∑ i, |(M j i : ℝ)| ≤ Real.exp B₁) (hQ : n * k ≤ Q) (n0 : 0 < n)
    (h1 : IsWeightedHomogeneous (fun o : Option (Fin (e + 1)) => o.elim k fun _ => 1) H (n * k))
    (h2 : ∀ μ ∈ H.support, μ none ≤ n) (h3 : H.coeff (Finsupp.single none n) = 1)
    (h4 : ∀ y ∈ Y, eval (fun o : Option _ => o.elim (a y) (mvpoly_poly_le_of_submodule_lem M (b y))) H = 0) (ρ : ℕ) (hρ : (n * k + n + 1) ^ (e + 2) ≤ ρ) :
    ∃ d, d ≠ 0 ∧ CombinatoricsGraphNs186 (ρ * ((n * k + n : ℕ) * (B₁ + B) + ρ)) d ∧
      W.CombinatoricsGraphNs12 Y (ρ + (n * (ρ * ((n * k + n : ℕ) * (B₁ + B) + ρ)) + k * B₁)) k (fun y => d * a y) b ∧
      ∃ G : MvPolynomial (Option (Fin (e + 1))) ℂ, G.support ⊆ H.support ∧ G.coeff (Finsupp.single none n) = d ∧
        (∀ μ, CombinatoricsGraphNs186 (ρ * ((n * k + n : ℕ) * (B₁ + B) + ρ)) (G.coeff μ)) ∧
        ∀ y ∈ Y, eval (fun o : Option _ => o.elim (a y) (mvpoly_poly_le_of_submodule_lem M (b y))) G = 0 := by
  classical
  obtain ⟨S, sY, s1, s2⟩ := h.matrix_linear_nonempty_lem_12
  choose! l convexMeasureDef_642 l1 using s1
  set w' : Option (Fin (e + 1)) → ℕ := fun o => o.elim k fun _ => 1
  let u : A → Option (Fin (e + 1)) → ℂ := fun y o => o.elim (a y) (mvpoly_poly_le_of_submodule_lem M (b y))
  have wt : ∀ μ ∈ H.support, μ none * k + ∑ j, μ (some j) = n * k := fun μ hμ => by
    have := h1 (mem_support_iff.1 hμ)
    simpa [Finsupp.weight_eq_sum, Fintype.sum_option, w'] using this
  have sz : ∀ μ ∈ H.support, ∑ o, μ o ≤ n * k + n := fun μ hμ => by
    have := wt μ hμ
    have := h2 μ hμ
    rw [Fintype.sum_option]; omega
  have cd : H.support.card ≤ ρ := by
    refine le_trans (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ => Finset.range (n * k + n + 1))
      (fun μ => (μ : _ → ℕ)) (fun μ hμ => ?_) fun μ _ ν _ h => DFunLike.coe_injective h) (by simpa using hρ)
    exact Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun o => Finset.mem_range.2 (Nat.lt_succ_of_le
      ((Finset.single_le_sum (f := μ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)).trans (sz μ hμ))))
  let m : S → H.support → ℂ := fun y μ => ∏ o, (l y ^ w' o * u y o) ^ μ.1 o
  let G : (H.support → ℂ) → MvPolynomial (Option (Fin (e + 1))) ℂ := fun v => ∑ μ, monomial μ.1 (v μ)
  have polyDef_88 : ∀ v, IsWeightedHomogeneous w' (G v) (n * k) := fun v => IsWeightedHomogeneous.sum _ _ _ fun μ _ =>
    isWeightedHomogeneous_monomial _ _ _ (h1 (mem_support_iff.1 μ.2))
  have ge : ∀ v x, eval x (G v) = ∑ μ, v μ * ∏ o, x o ^ μ.1 o := fun v x => by
    simp only [G, map_sum, eval_monomial, Finsupp.prod_pow]
  have artinGaloisDef_1108 : ∀ v (y : S), m y ⬝ᵥ v = l y ^ (n * k) * eval (u y) (G v) := fun v y => by
    rw [dotProduct_comm]
    exact (ge v _).symm.trans (ArtinGaloisNs3004.tensorLiouvilleDef_6 (RingHom.id ℂ) (polyDef_88 v) _ _)
  have hz : ∀ y μ, CombinatoricsGraphNs186 ((n * k + n : ℕ) * (B₁ + B)) (m y μ) := fun y μ => by
    refine MatrixLinearNs1846.P.mono (MatrixLinearNs1846.P.sum_prod_mem_of_mvpoly_poly_lem _ _ (fun o => μ.1 o * (B₁ + B)) fun o _ => MatrixLinearNs1846.P.pow ?_ _) ?_
    · cases o with
      | none => exact MatrixLinearNs1846.P.mono (l1 y y.2 none) (by linarith)
      | some j =>
        have := MatrixLinearNs1846.P.matrix_linear_prop_of_mvpoly_poly_lem_16 Finset.univ (M j) _ (fun i _ => l1 y y.2 (some i)) (hM j)
        simpa [u, w', mvpoly_poly_le_of_submodule_lem, Finset.mul_sum, mul_left_comm] using this
    · rw [← Finset.sum_mul, ← Nat.cast_sum]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (sz _ μ.2)) (by linarith)
  let μ₀ : H.support := ⟨Finsupp.single none n, mem_support_iff.2 (h3 ▸ one_ne_zero)⟩
  obtain ⟨v, ⟨v1, v2⟩, v0⟩ := MatrixLinearNs852.IsCoreArithmeticExistsPred22 (MatrixLinearNs1846.P.matrix_linear_eq_lem_8390 _ _ m _ ρ (by positivity) hz ((Submodule.finrank_le _).trans (by simpa using cd))
    (fun μ => H.coeff μ.1) fun y => by
      rw [artinGaloisDef_1108, show G _ = H from (Finset.sum_coe_sort H.support fun μ => monomial μ (H.coeff μ)).trans H.as_sum.symm,
        h4 y (sY y.2), mul_zero]) (j := μ₀) (h3 ▸ one_ne_zero)
  have ev : ∀ y, eval (fun o : Option κ => o.elim (a y) (b y)) (aeval (fun o : Option (Fin (e + 1)) =>
      o.elim (X none) (mvpoly_poly_le_of_submodule_lem M fun i => (X (some i) : MvPolynomial (Option κ) ℂ))) (G v)) = eval (u y) (G v) := fun y => by
    refine (comp_aeval_apply _ (aeval _) _).trans ?_
    rw [← aeval_eq_eval (u y)]
    congr 2
    funext o
    cases o <;> simp [artin_galois_prop_of_mvpoly_poly_lem_394, u]
  have coeffDef_70 : ∀ y ∈ Y, eval (u y) (G v) = 0 := fun y hy => by
    rw [← ev]
    refine s2 _ hQ _ (ArtinGaloisNs3004.matrix_linear_eq_of_matrix_lem (fun o => ?_) (polyDef_88 v)) (fun x hx => ?_) y hy
    · cases o
      exacts [isWeightedHomogeneous_X ℂ _ none, weighted_homog_prop_of_mvpoly_poly_lem_52 _ M _ (fun i => isWeightedHomogeneous_X ℂ _ (some i)) _]
    · rw [ev]
      exact (mul_eq_zero.1 ((artinGaloisDef_1108 v ⟨x, hx⟩).symm.trans (v1 _))).resolve_left (pow_ne_zero _ (convexMeasureDef_642 x hx))
  have lt : ∀ μ ∈ Finset.univ.erase μ₀, μ.1 none < n := fun μ hμ => lt_of_le_of_ne (h2 _ μ.2) fun e => by
    have := wt _ μ.2
    rw [e, Nat.add_eq_left, Finset.sum_eq_zero_iff] at this
    refine (Finset.mem_erase.1 hμ).1 (Subtype.ext (Finsupp.ext fun o => ?_))
    cases o
    · simp [μ₀, e]
    · simp [μ₀, this]
  have matrix_linear_le_lem_2338 : ∀ μ : H.support, ∑ j, μ.1 (some j) = (n - μ.1 none) * k := fun μ => by
    have := wt _ μ.2
    rw [Nat.sub_mul]; omega
  have matrixLinearDef_936 : ∀ μ ∉ H.support, (G v).coeff μ = 0 := fun μ hμ => by
    rw [coeff_sum]
    exact Finset.sum_eq_zero fun ν _ => by rw [coeff_monomial, if_neg fun e : ν.1 = μ => hμ (e ▸ ν.2)]
  have g1 : ∀ μ : H.support, (G v).coeff μ.1 = v μ := fun μ => by
    simp only [G, coeff_sum, coeff_monomial, Subtype.val_inj, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  generalize val_fld_5392 : (ρ : ℝ) * ((n * k + n : ℕ) * (B₁ + B) + ρ) = B₃ at v2
  have polynomial_rings_eq_lem_3516 : 0 ≤ B₃ := by rw [← val_fld_5392]; positivity
  have submoduleDef_248 : ∀ μ : H.support, CombinatoricsGraphNs186 (n * B₃) (v μ * v μ₀ ^ (n - 1 - μ.1 none)) := fun μ => by
    refine MatrixLinearNs1846.P.mono (MatrixLinearNs1846.P.mul (v2 μ) (MatrixLinearNs1846.P.pow (v2 μ₀) _)) ?_
    rw [← one_add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega)) polynomial_rings_eq_lem_3516
  refine ⟨v μ₀, v0, v2 _, ArtinGaloisNs3004.schemes_curves_prop_of_scheme_lem_40 Y _ (Real.exp (n * B₃ + k * B₁)) k n _ _ (Finset.univ.erase μ₀) (fun μ => μ.1 none)
    (fun μ => C (v μ * v μ₀ ^ (n - 1 - μ.1 none)) * ∏ j, mvpoly_poly_le_of_submodule_lem M X j ^ μ.1 (some j)) lt (fun μ _ => ⟨?_, ?_⟩) (fun y hy => ?_)
    (Real.exp_pos _).le (fun σ x μ hμ => ?_) ?_, G v, fun μ hμ => by_contra fun hn => mem_support_iff.1 hμ (matrixLinearDef_936 μ hn), g1 μ₀,
    fun μ => by
      by_cases hμ : μ ∈ H.support
      · exact (g1 ⟨μ, hμ⟩).symm ▸ v2 _
      · exact (matrixLinearDef_936 μ hμ).symm ▸ MatrixLinearNs1846.P.mvpoly_poly_eq_lem_20, coeffDef_70⟩
  · rw [← matrix_linear_le_lem_2338]
    refine IsHomogeneous.C_mul (IsHomogeneous.prod _ _ _ fun j _ => ?_) _
    simpa using IsHomogeneous.pow (weighted_homog_prop_of_mvpoly_poly_lem_52 1 M X (fun i => isHomogeneous_X ℂ i) j) (μ.1 (some j))
  · exact mul_mem (ArtinGaloisNs3004.witt_subspace_mem_lem_442 (submoduleDef_248 μ).1) (prod_mem fun j _ => pow_mem (sum_mem fun i _ =>
      mul_mem (intCast_mem _ _) (ArtinGaloisNs3004.mvpoly_poly_coeff_mem_lem_62 i)) _)
  · have h5 := congrArg (v μ₀ ^ (n - 1) * ·) (coeffDef_70 y hy)
    simp only [ge, mul_zero] at h5
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ μ₀), mul_add, Finset.mul_sum] at h5
    refine Eq.trans (congrArg₂ _ ?_ (Finset.sum_congr rfl fun μ hμ => ?_)) h5
    · obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero n0.ne'
      have : ∏ o, u y o ^ μ₀.1 o = a y ^ (n' + 1) := by simp [μ₀, u, Fintype.prod_option]
      rw [this, Nat.succ_sub_one, Nat.succ_eq_add_one]
      ring
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_sub_one_of_lt (lt μ hμ))
      simp only [map_mul, eval_C, map_prod, map_pow, artin_galois_prop_of_mvpoly_poly_lem_394, eval_X, Fintype.prod_option, u, Option.elim, hd,
        Nat.add_sub_cancel_left]
      ring
  · have h5 : ∀ j, ‖eval₂Hom σ.toRingHom x (mvpoly_poly_le_of_submodule_lem M X j)‖ ≤ Real.exp B₁ * ‖x‖ := fun j => by
      rw [artin_galois_prop_of_mvpoly_poly_lem_394, mvpoly_poly_le_of_submodule_lem]
      refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (hM j) (norm_nonneg _)))
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul, Complex.norm_intCast, eval₂Hom_X']
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x i) (abs_nonneg _)
    rw [map_mul, eval₂Hom_C, map_prod, norm_mul, norm_prod, Real.exp_add, mul_assoc, mul_pow, Real.exp_nat_mul B₁,
      ← mul_pow (Real.exp B₁), ← pow_mul, mul_comm k, ← matrix_linear_le_lem_2338, ← Finset.prod_pow_eq_pow_sum]
    refine mul_le_mul (((submoduleDef_248 μ).2 σ).trans (le_self_pow₀ (Real.one_le_exp (by positivity)) (by have := lt μ hμ; omega)))
      (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_) (by positivity) (by positivity)
    rw [map_pow, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h5 j) _
  · rw [Real.exp_add ρ]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (Real.add_one_le_exp _)) (Real.exp_pos _).le
    have : (Finset.univ.erase μ₀).card ≤ ρ := Finset.card_erase_le.trans (by simpa using cd)
    exact_mod_cast Nat.succ_le_succ this
theorem matrix_linear_prop_of_mvpoly_poly_lem_2 {M : Fin (e + 1) → κ → ℤ} {n : ℕ} {H G : MvPolynomial (Option (Fin (e + 1))) ℂ} {d : ℂ} {B₃ : ℝ} (linear_recurrence_eq_lem_476 : 0 < k)
    (h : W.CombinatoricsGraphNs12 Y B k (fun y => d * a y) b) (h1 : IsWeightedHomogeneous (fun o : Option (Fin (e + 1)) => o.elim k fun _ => 1) H (n * k))
    (h2 : ∀ μ ∈ H.support, μ none ≤ n) (g1 : G.support ⊆ H.support) (d0 : d ≠ 0) (g2 : G.coeff (Finsupp.single none n) = d)
    (coreArithmeticDef_2204 : ∀ μ, CombinatoricsGraphNs186 B₃ (G.coeff μ)) (artin_galois_eq_lem_10278 : ∀ y ∈ Y, eval (fun o : Option _ => o.elim (a y) (mvpoly_poly_le_of_submodule_lem M (b y))) G = 0) (polynomial_rings_eq_lem_3516 : 0 ≤ B₃)
    (l : ((n * k + n + 1 : ℕ) : ℝ) ^ (e + 2) + B₃ + Fintype.card κ + n ≤ B) : CombinatoricsGraphNs12 Y B k (fun y => d * a y) b := by
  classical
  refine ⟨h, fun y hy s β z => ?_⟩
  have polyDef_88 : IsWeightedHomogeneous (PolynomialRingsNs1568.A.core_arithmetic_eq_lem_20546 k) G (n * k) := fun μ m => h1 (mem_support_iff.1 (g1 (mem_support_iff.2 m)))
  have wt : ∀ μ ∈ G.support, μ none * k + ∑ j, μ (some j) = n * k := fun μ m => by
    simpa [Finsupp.weight_eq_sum, Fintype.sum_option] using polyDef_88 (mem_support_iff.1 m)
  have cd : G.support.card ≤ (n * k + n + 1) ^ (e + 2) := by
    refine le_trans (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ => Finset.range (n * k + n + 1))
      (fun μ => (μ : _ → ℕ)) (fun μ m => ?_) fun μ _ ν _ h => DFunLike.coe_injective h) (by simp)
    have := wt μ m
    have := h2 μ (g1 m)
    exact Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun o => Finset.mem_range.2 (Nat.lt_succ_of_le
      ((Finset.single_le_sum (f := μ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)).trans (by rw [Fintype.sum_option]; omega))))
  have o := MatrixLinearNs1676.MatrixLinearNs2118.mvpoly_poly_tot_deg_le_lem_236 h hy fun i => (z i).core_arithmetic_eq_lem_15082
  by_cases h_ne_zero_hyp_1158 : β < 0
  · refine ⟨o.1, o.2, .inl (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε e0 => ?_))⟩
    have := (MatrixLinearNs1676.MatrixLinearNs2118.mvpoly_poly_tot_deg_le_lem_236 h hy (l := s) (β' := (Real.log ε - B) / k) fun i => by
      rw [by_contra fun c => h_ne_zero_hyp_1158.not_ge ((z i).polynomial_rings_eq_lem_2 c)]; exact W.MatrixLinearNs852.mvpoly_poly_eq_lem_20).2 (RingEquiv.refl ℂ)
    rwa [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 linear_recurrence_eq_lem_476.ne'), add_sub_cancel, Real.exp_log e0, ← zero_add ε] at this
  rw [not_lt] at h_ne_zero_hyp_1158
  have ex : ∀ x : ℝ, x ≤ Real.exp x := fun x => by linarith [MatrixLinearNs1846.core_arithmetic_eq_zero_lem_780 x]
  obtain ⟨K, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := MatrixLinearNs1846.exp_exists_of_card_lem G.support (fun μ _ => coreArithmeticDef_2204 μ) polynomial_rings_eq_lem_3516 (by positivity) (le_trans (by exact_mod_cast cd)
    (ex (((n * k + n + 1 : ℕ) : ℝ) ^ (e + 2))))
  obtain ⟨L, l1, sqrtNormIntegralDef⟩ := MatrixLinearNs1846.exp_exists_of_card_lem Finset.univ (fun i _ => z i) h_ne_zero_hyp_1158 (Nat.cast_nonneg (Fintype.card κ)) (ex _)
  have c1 : ∀ μ, G.coeff μ ∈ K ⊔ L := fun μ => by
    by_cases m : μ ∈ G.support
    exacts [(le_sup_left : K ≤ _) (linear_recurrence_eq_lem_500 μ m), by rw [notMem_support_iff.1 m]; exact zero_mem _]
  have c2 : (optionEquivLeft ℂ _ G).coeff n = C d := MvPolynomial.ext _ _ fun ν => by
    rw [optionEquivLeft_coeff_coeff, coeff_C]
    split_ifs with c
    · rw [← c, ← g2]
      exact congrArg G.coeff (Finsupp.ext fun o => by cases o <;> simp)
    · refine by_contra fun m => c (Finsupp.ext fun j => Eq.symm ?_)
      have := wt _ (mem_support_iff.2 m)
      simp only [Finsupp.optionElim_apply_none, Finsupp.optionElim_apply_some, Nat.add_eq_left] at this
      exact Finset.sum_eq_zero_iff.1 this j (Finset.mem_univ j)
  obtain ⟨N, n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := (linear_recurrence_eq_lem_486.abs_eq_lem_14 l1).matrix_linear_exists_of_poly_lem (p := CoreArithmeticNs3740.PolynomialRingsNs1004.coreArithmeticDef_62 G (mvpoly_poly_le_of_submodule_lem M fun i => s * b y i)) (d := s ^ k * a y) (y := n)
    (fun c => d0 (by simpa [CoreArithmeticNs3740.PolynomialRingsNs1004.coreArithmeticDef_62, c2] using congrArg (Polynomial.coeff · n) c)) (fun i => by
      rw [CoreArithmeticNs3740.PolynomialRingsNs1004.coreArithmeticDef_62, Polynomial.coeff_map]
      exact eval₂_mem (fun μ _ => by rw [optionEquivLeft_coeff_coeff]; exact c1 _) fun j => sum_mem fun i _ =>
        mul_mem (intCast_mem _ _) ((le_sup_right : L ≤ _) (sqrtNormIntegralDef i (Finset.mem_univ i))))
    ((CoreArithmeticNs3740.PolynomialRingsNs1004.mvpoly_poly_nat_deg_le_lem_56 G fun o => o.elim (s ^ k * a y) (mvpoly_poly_le_of_submodule_lem M fun i => s * b y i)).trans (Eq.trans (congrArg (eval · G) (funext fun o => by
      cases o <;> simp [mvpoly_poly_le_of_submodule_lem, Finset.mul_sum, mul_left_comm])) ((ArtinGaloisNs3004.tensorLiouvilleDef_6 (RingHom.id ℂ) polyDef_88 s _).trans (mul_eq_zero_of_right _ (artin_galois_eq_lem_10278 y hy)))))
    (le_trans (Nat.cast_le.2 (Polynomial.natDegree_map_le.trans ((natDegree_optionEquivLeft ℂ G).le.trans
      (degreeOf_le_iff.2 fun μ m => h2 μ (g1 m))))) (ex n))
  refine .convexMeasureDef_16 o n1 (mul_left_comm d _ _ ▸ mul_mem (polynomial_rings_not_lem_24 (g2 ▸ c1 _)) convexMeasureDef_106) ((add_le_add (MatrixLinearNs1846.tot_deg_le_lem_164 (by positivity) (by positivity)) (MatrixLinearNs1846.core_arithmetic_eq_zero_lem_780 _)).trans
    ((MatrixLinearNs1846.tot_deg_le_lem_164 (by positivity) (by positivity)).trans (sub_le_sub_right (Real.exp_le_exp.2 ?_) 1)))
  have := mul_le_mul_of_nonneg_right (Nat.one_le_cast.2 linear_recurrence_eq_lem_476 : (1 : ℝ) ≤ k) h_ne_zero_hyp_1158
  linarith
theorem rel : MvpolyPolyStruct108 := by
  refine fun e => ⟨((e + 1) ^ (e + 1) + 3) * (2 * e + 10 + 2), fun A κ _ Y a b k Δ B abs_ne_zero_lem_140 hB h ⟨I, hI⟩ hi => ?_⟩
  obtain ⟨M, n, H, m1, n1, n0, h1, h2, h3, h4⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 h.core_arithmetic_eq_lem_15082 I hI hi
  generalize hE : (e + 1) ^ (e + 1) = E at h ⊢
  generalize hδ : (e + 1) * (Δ * (e + 1) ^ e) = δ at m1
  have d0 : n ≤ δ := n1.trans (hδ ▸ Nat.le_mul_of_pos_left _ (by omega))
  have d1 : δ + 1 ≤ (Δ + k + 2) ^ (E + 1) := by
    have : E < (Δ + k + 2) ^ E := Nat.lt_pow_self (by omega)
    rw [← hδ, mul_left_comm, ← pow_succ', hE, pow_succ]
    nlinarith
  have d2 : (δ + 1) * (k + 2) ≤ (Δ + k + 2) ^ (E + 3) :=
    (Nat.mul_le_mul d1 (by omega : k + 2 ≤ Δ + k + 2)).trans (by rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega))
  have d3 : n * k + n + 1 ≤ (δ + 1) * (k + 2) := by nlinarith [Nat.mul_le_mul_right k d0]
  obtain ⟨d, core_arithmetic_le_lem_3474, combinatorics_graph_eq_lem_3330, matrix_eq_zero_lem_198, G, g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩ := small h hB M n H (Fintype.card κ * (2 * (δ + 1))) (by positivity) (fun j => by
    rw [Real.exp_nat_mul]
    refine le_trans (by exact_mod_cast m1 j) (pow_le_pow_left₀ (a := 2 * ((δ : ℝ) + 1)) (by positivity) ?_ _)
    linarith [Real.add_one_le_exp (2 * ((δ : ℝ) + 1))])
    (le_trans (by omega) (d2.trans (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega))))) n0 h1 h2 h3 h4 _ le_rfl
  have c0 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have linear_recurrence_eq_lem_476 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have CoreArithmeticNs646 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  rw [pow_mul]
  have abelianHeightsDef_260 : (Δ + k + Fintype.card κ + B + 2 : ℝ) ≤ (Δ + k + Fintype.card κ + B + 2) ^ (E + 3) :=
    le_self_pow₀ (by linarith) (by omega)
  have complexAnalyticDef_38 : ∀ x : ℕ, x ≤ (δ + 1) * (k + 2) → (x : ℝ) ≤ (Δ + k + Fintype.card κ + B + 2) ^ (E + 3) := fun x hx =>
    le_trans (by exact_mod_cast hx.trans d2) (pow_le_pow_left₀ (a := (Δ + k + 2 : ℝ)) (by positivity) (by linarith) _)
  generalize (Δ + k + Fintype.card κ + B + 2 : ℝ) ^ (E + 3) = W at abelianHeightsDef_260 complexAnalyticDef_38 ⊢
  obtain ⟨r1, r2⟩ := abelian_heights_le_lem_14 W ((n * k + n + 1) ^ (e + 2) : ℕ) (n * k + n : ℕ) n k B (Fintype.card κ * (2 * (δ + 1))) e (by linarith)
    (by positivity) hB (by positivity) (by positivity) (by exact_mod_cast n0) linear_recurrence_eq_lem_476
    (by rw [Nat.cast_pow]; exact pow_le_pow_left₀ (by positivity) (complexAnalyticDef_38 _ d3) _) (complexAnalyticDef_38 _ (by omega)) (complexAnalyticDef_38 _ (by omega))
    (by linarith) (by linarith) (by
      rw [sq]
      exact mul_le_mul (by linarith) (by exact_mod_cast complexAnalyticDef_38 (2 * (δ + 1)) (by nlinarith)) (by positivity) (by linarith))
  have u : ∀ i ≤ 2 * e + 10, W ^ i ≤ W ^ (2 * e + 10) := fun i => pow_le_pow_right₀ (by linarith)
  have u0 : 2 ≤ W := by linarith
  have u1 := u 1 (by omega)
  have core_arithmetic_eq_lem_20322 := (pow_le_pow_left₀ (by positivity) (complexAnalyticDef_38 _ d3) (e + 2)).trans (u _ (by omega))
  have wittMvpolyPolyDef_84 := complexAnalyticDef_38 n (by omega)
  have u4 : 4 * W ^ (2 * e + 10) ≤ W ^ (2 * e + 10 + 2) := by
    rw [pow_add W (2 * e + 10) 2, mul_comm (4 : ℝ)]
    exact mul_le_mul_of_nonneg_left (show (4 : ℝ) ≤ W ^ 2 by nlinarith) (by positivity)
  rw [pow_one] at u1
  have h_lt_hyp_1872 : W ^ (2 * e + 10) ≤ W ^ (2 * e + 10 + 2) := by linarith
  exact ⟨d, core_arithmetic_le_lem_3474, MatrixLinearNs1846.P.mono combinatorics_graph_eq_lem_3330 (r1.trans h_lt_hyp_1872), matrix_linear_prop_of_mvpoly_poly_lem_2 abs_ne_zero_lem_140 (matrix_linear_le_lem_2452 matrix_eq_zero_lem_198 (r2.trans h_lt_hyp_1872)) h1 h2 g1 core_arithmetic_le_lem_3474 g2 (fun μ => MatrixLinearNs1846.P.mono (coreArithmeticDef_2204 μ) r1) artin_galois_eq_lem_10278
    (by linarith) (by linarith)⟩

end PureShimura.W.PolynomialRingsNs1122.H
