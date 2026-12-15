module
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs610DerivEq262

@[expose] public section

noncomputable section
namespace Corollaries.CombinatoricsGraphNs610
open Polynomial Real Height Arithmetic2.V.EffectiveForm CombinatoricsGraphNs360

namespace AbelianHeightsNs484

theorem NatDegAbsStruct {G : ℕ → ℕ} (zero : CombinatoricsGraphNs908 G) {n d d' N : ℕ} {J : ℝ} (matrix_eq_zero_lem_168 : 1 ≤ J)
    (hd : d ≤ n) (hd' : d' ≤ n) (hN : N = 2 * n ^ 2 + 1) (w : Fin N → Fin 2 → ℤ)
    (h_ideal_hyp_148 : ∀ i k, |(w i k : ℝ)| ≤ exp J) {i₀ i₁ : Fin N} {pr submoduleMatrixMatrixDef_2 : ℚ[X]} (hpr : pr.natDegree ≤ d)
    (hqr : submoduleMatrixMatrixDef_2.natDegree ≤ d') (τ : Fin N → ℚ) (hp : ∀ i, pr.eval (τ i) = w i 0)
    (hq : ∀ i, submoduleMatrixMatrixDef_2.eval (τ i) = w i 1) (h0 : τ i₀ = 0) (h1 : τ i₁ = 1) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (u : MatrixLinearStruct354 d d' N → F), MatrixLinearNs134 (mvpolyPolyDef_368 d d' N w i₀ i₁) u ∧
      ∀ v, logHeight₁ (u v) ≤ G (2 * n ^ 2 + 2 * n + 3) * (1 + (J + log (n + 2))) := by
  have infPlaceFinPlaceDiscrDef : 0 ≤ J + log (n + 2) := by
    have : 0 ≤ log ((n : ℝ) + 2) := log_nonneg (by linarith)
    linarith
  have h_step_hyp_39680 : exp (J + log (n + 2)) = exp J * (n + 2) := by rw [exp_add, exp_log (by positivity)]
  set u₀ : MatrixLinearStruct354 d d' N → ℚ := Sum.elim (fun j => pr.coeff j) (Sum.elim (fun j => submoduleMatrixMatrixDef_2.coeff j) τ) with h_ne_zero_hyp_810
  have h_exists_hyp_20 : MatrixLinearNs134 (mvpolyPolyDef_368 d d' N w i₀ i₁) (fun v => algebraMap ℚ (AlgebraicClosure ℚ) (u₀ v)) := by
    rw [sum_iff_lem_86]
    refine ⟨fun i => ?_, fun i => ?_, ?_, ?_⟩
    · have h2 := hp i
      rw [eval_eq_sum_range' (n := d + 1) (by omega)] at h2
      simp only [h_ne_zero_hyp_810, Sum.elim_inl, Sum.elim_inr, ← map_pow, ← map_mul, ← map_sum]
      rw [Fin.sum_univ_eq_sum_range (fun j => pr.coeff j * τ i ^ j), h2]
      simp
    · have h2 := hq i
      rw [eval_eq_sum_range' (n := d' + 1) (by omega)] at h2
      simp only [h_ne_zero_hyp_810, Sum.elim_inl, Sum.elim_inr, ← map_pow, ← map_mul, ← map_sum]
      rw [Fin.sum_univ_eq_sum_range (fun j => submoduleMatrixMatrixDef_2.coeff j * τ i ^ j), h2]
      simp
    · simp [h_ne_zero_hyp_810, h0]
    · simp [h_ne_zero_hyp_810, h1]
  have h_card_eq_hyp_72 : Fintype.card (MatrixLinearStruct354 d d' N) ≤ 2 * n ^ 2 + 2 * n + 3 := by
    simp only [MatrixLinearStruct354, Fintype.card_sum, Fintype.card_fin]
    omega
  have h_eq_hyp_6796 : ∀ f ∈ mvpolyPolyDef_368 d d' N w i₀ i₁, Sized2 (2 * n ^ 2 + 2 * n + 3) (J + log (n + 2)) f := by
    refine combinatorics_graph_mem_of_abs_lem_6 (by omega) (fun i k => ?_) ?_
    · have hmax : ((max d d' + 1 : ℕ) : ℝ) ≤ n + 1 := by exact_mod_cast (by omega : max d d' + 1 ≤ n + 1)
      have h_exp_hyp_176 : (1 : ℝ) ≤ exp J := one_le_exp (by linarith)
      rw [h_step_hyp_39680]
      push_cast at hmax ⊢
      nlinarith [h_ideal_hyp_148 i k]
    · have h_exp_hyp_176 : (1 : ℝ) ≤ exp J := one_le_exp (by linarith)
      rw [h_step_hyp_39680]
      nlinarith
  obtain ⟨F, h_step_hyp_48996, h_step_hyp_12512, u, -, h_step_hyp_12176, h_eq_hyp_7622⟩ := zero _ _ _ _ h_card_eq_hyp_72 infPlaceFinPlaceDiscrDef h_eq_hyp_6796 ⟨_, h_exists_hyp_20⟩
  exact ⟨F, h_step_hyp_48996, h_step_hyp_12512, u, h_step_hyp_12176, h_eq_hyp_7622⟩

theorem abelian_heights_prop_of_inj_nat_deg_lem {F : Type} [Field F] [CharZero F] {n N : ℕ} {P A : ℚ[X][X]} {B p q : ℚ[X]}
    (hPdeg : Corollaries.Curves.DegreeLe P n)
    (h_step_hyp_17138 : ∀ (Ω : Type) [Field Ω] [CharZero Ω] (x y : Ω), aevalAeval x y P = 0 → aeval x B ≠ 0 →
      aeval (aevalAeval x y A / aeval x B) p = x ∧ aeval (aevalAeval x y A / aeval x B) q = y)
    (hp0 : 0 < p.natDegree) (hpn : p.natDegree ≤ n) (matrix_linear_lt_lem_254 : q.natDegree ≤ n) (hN : 2 * n ^ 2 < N)
    (w : Fin N → Fin 2 → ℤ) (h_inj_hyp_256 : Function.Injective w) (hw0 : ∀ i, P.evalEval (w i 0 : ℚ) (w i 1 : ℚ) = 0)
    (hwB : ∀ i, B.eval (w i 0 : ℚ) ≠ 0) (i₀ i₁ : Fin N) (u : MatrixLinearStruct354 p.natDegree q.natDegree N → F)
    (hz : MatrixLinearNs134 (mvpolyPolyDef_368 p.natDegree q.natDegree N w i₀ i₁) u) (j : Fin (p.natDegree + 1)) :
    u (Sum.inl j) = algebraMap ℚ F ((p.comp (C (polynomial_rings_exists_lem_18 A B (w i₁) - polynomial_rings_exists_lem_18 A B (w i₀)) * X +
      C (polynomial_rings_exists_lem_18 A B (w i₀)))).coeff j) := by
  rw [sum_iff_lem_86] at hz
  obtain ⟨hxF, polynomial_rings_eq_lem_5492, h_step_hyp_2356, h_mem_hyp_3122⟩ := hz
  set s : Fin N → ℚ := fun i => polynomial_rings_exists_lem_18 A B (w i) with hs
  set σ : Fin N → F := fun i => u (Sum.inr (Sum.inr i)) with hσ
  set pt : F[X] := ∑ j : Fin (p.natDegree + 1), C (u (Sum.inl j)) * X ^ (j : ℕ) with matrix_linear_exists_lem_288
  set core_arithmetic_eq_lem_856 : F[X] := ∑ j : Fin (q.natDegree + 1), C (u (Sum.inr (Sum.inl j))) * X ^ (j : ℕ) with hqt
  have h_step_hyp_43776 : ∀ m : ℤ, (m : F) = algebraMap ℚ F (m : ℚ) := fun m => by simp
  have h_step_hyp_32090 : ∀ i, pt.eval (σ i) = algebraMap ℚ F (w i 0 : ℚ) := fun i => by
    rw [← h_step_hyp_43776, ← hxF i]; simp [matrix_linear_exists_lem_288, eval_finsetSum, hσ]
  have h_step_hyp_53706 : ∀ i, core_arithmetic_eq_lem_856.eval (σ i) = algebraMap ℚ F (w i 1 : ℚ) := fun i => by
    rw [← h_step_hyp_43776, ← polynomial_rings_eq_lem_5492 i]; simp [hqt, eval_finsetSum, hσ]
  have h_inj_hyp_160 : Function.Injective σ := by
    intro i j hij
    apply h_inj_hyp_256
    funext k
    fin_cases k
    · have h1 := (h_step_hyp_32090 i).symm.trans ((congrArg pt.eval hij).trans (h_step_hyp_32090 j))
      exact_mod_cast (algebraMap ℚ F).injective h1
    · have h1 := (h_step_hyp_53706 i).symm.trans ((congrArg core_arithmetic_eq_lem_856.eval hij).trans (h_step_hyp_53706 j))
      exact_mod_cast (algebraMap ℚ F).injective h1
  have h_nat_deg_le_hyp_84 : pt.natDegree ≤ p.natDegree :=
    natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have h_nat_deg_le_hyp_94 : core_arithmetic_eq_lem_856.natDegree ≤ q.natDegree :=
    natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ (r : F) (R : ℚ[X][X]), (aevalAeval pt core_arithmetic_eq_lem_856 R).eval r = aevalAeval (pt.eval r) (core_arithmetic_eq_lem_856.eval r) R :=
    fun r R => by simpa [coe_aeval_eq_eval] using deriv_eq_lem_262 ((Polynomial.aeval r).restrictScalars ℚ) pt core_arithmetic_eq_lem_856 R
  have h_step_hyp_10132 : ∀ (r : F) (R : ℚ[X]), (aeval pt R).eval r = aeval (pt.eval r) R := fun r R => by
    simpa [coe_aeval_eq_eval] using (aeval_algHom_apply ((Polynomial.aeval r).restrictScalars ℚ) pt R).symm
  have hcast : ∀ (x y : ℚ) (R : ℚ[X][X]),
      aevalAeval (algebraMap ℚ F x) (algebraMap ℚ F y) R = algebraMap ℚ F (R.evalEval x y) := fun x y R => by
    rw [← coe_aevalAeval_eq_evalEval]
    exact (deriv_eq_lem_262 (Algebra.ofId ℚ F) x y R).symm
  have h_step_hyp_29596 : aevalAeval pt core_arithmetic_eq_lem_856 P = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ h_inj_hyp_160 (fun i => ?_) ?_
    · rw [matrix_linear_eq_of_mvpoly_poly_lem_12, h_step_hyp_32090, h_step_hyp_53706, hcast, hw0 i, map_zero]
    · refine (nat_deg_le_lem_186 pt core_arithmetic_eq_lem_856 hPdeg).trans_lt ?_
      have h1 := Nat.mul_le_mul_left n (h_nat_deg_le_hyp_84.trans hpn)
      have h2 := Nat.mul_le_mul_left n (h_nat_deg_le_hyp_94.trans matrix_linear_lt_lem_254)
      simp only [Fintype.card_fin]
      nlinarith
  have h_exists_hyp_30 : aeval pt B ≠ 0 := by
    intro h0
    have h1 := congrArg (eval (σ i₀)) h0
    rw [h_step_hyp_10132, h_step_hyp_32090, aeval_algebraMap_apply, eval_zero, coe_aeval_eq_eval] at h1
    exact hwB i₀ ((algebraMap ℚ F).injective (h1.trans (map_zero _).symm))
  obtain ⟨t, core_arithmetic_eq_lem_1284, htp, -, htA⟩ := polynomial_rings_exists_of_mvpoly_poly_lem_52 h_step_hyp_17138 hp0 h_nat_deg_le_hyp_84 h_step_hyp_29596 h_exists_hyp_30
  have h_step_hyp_18536 : ∀ i, t.eval (σ i) = algebraMap ℚ F (s i) := by
    intro i
    have h1 := congrArg (eval (σ i)) htA
    rw [eval_mul, h_step_hyp_10132, matrix_linear_eq_of_mvpoly_poly_lem_12, h_step_hyp_32090, h_step_hyp_53706, hcast, aeval_algebraMap_apply, coe_aeval_eq_eval] at h1
    rw [hs]
    simp only [polynomial_rings_exists_lem_18, map_div₀]
    exact eq_div_of_mul_eq (by simpa using hwB i) h1
  have matrix_linear_exists_lem_1318 : t.coeff 0 = algebraMap ℚ F (s i₀) := by
    have h1 := h_step_hyp_18536 i₀
    rw [eq_X_add_C_of_natDegree_le_one core_arithmetic_eq_lem_1284] at h1
    simpa [hσ, h_step_hyp_2356] using h1
  have h_val_eq_hyp_8 : t.coeff 1 = algebraMap ℚ F (s i₁ - s i₀) := by
    have h1 := h_step_hyp_18536 i₁
    rw [eq_X_add_C_of_natDegree_le_one core_arithmetic_eq_lem_1284] at h1
    simp only [hσ, h_mem_hyp_3122, eval_add, eval_mul, eval_C, eval_X, mul_one] at h1
    rw [map_sub, ← h1, matrix_linear_exists_lem_1318]
    ring
  have h_step_hyp_9302 : t = (C (s i₁ - s i₀) * X + C (s i₀)).map (algebraMap ℚ F) := by
    rw [eq_X_add_C_of_natDegree_le_one core_arithmetic_eq_lem_1284, matrix_linear_exists_lem_1318, h_val_eq_hyp_8]
    simp [Polynomial.map_add, Polynomial.map_mul]
  have h_step_hyp_41216 : pt = (p.comp (C (s i₁ - s i₀) * X + C (s i₀))).map (algebraMap ℚ F) := by
    rw [← htp, h_step_hyp_9302, Polynomial.map_comp, ← combinatorics_graph_eq_lem_1662]
  have hc : pt.coeff j = u (Sum.inl j) := by
    rw [matrix_linear_exists_lem_288, finsetSum_coeff, Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      rw [coeff_C_mul_X_pow]
      split_ifs with h'
      · exact absurd (Fin.ext h'.symm) hb
      · rfl
    · simp
  rw [← hc, h_step_hyp_41216, coeff_map]

theorem abs_le_lem_1106 {n : ℕ} {d J Γ G' H x : ℝ} {k : ℤ} (hH : H = Γ * (1 + (J + log (n + 2)))) (matrix_eq_zero_lem_168 : 1 ≤ J)
    (hd : d ≤ n) (hΓ : 1 ≤ Γ) (hG : (n + 5) ^ 2 * Γ ≤ G') (hx : |x| ≤ exp J)
    (hk : |(k : ℝ)| ≤ exp ((d + 4) * H) * (d + 1 + |x|)) : |(k : ℝ)| ≤ exp (G' * J) := by
  have h_exp_hyp_176 : (1 : ℝ) ≤ exp J := one_le_exp (by linarith)
  have hsum : d + 1 + |x| ≤ exp (J + log (n + 2)) := by
    rw [exp_add, exp_log (by positivity)]
    have hnz : (0 : ℝ) ≤ n := by positivity
    nlinarith
  calc |(k : ℝ)| ≤ exp ((d + 4) * H) * (d + 1 + |x|) := hk
    _ ≤ exp ((d + 4) * H) * exp (J + log (n + 2)) := mul_le_mul_of_nonneg_left hsum (exp_pos _).le
    _ = exp ((d + 4) * H + (J + log (n + 2))) := (exp_add _ _).symm
    _ ≤ exp (G' * J) := exp_le_exp.2 (by rw [hH]; exact core_arithmetic_le_lem_6780 matrix_eq_zero_lem_168 hd hΓ hG)

theorem card_exists_of_nat_deg_lem {G' : ℕ → ℕ} {n : ℕ} {J : ℝ} {T T₀ : Finset (Fin 2 → ℤ)} (hT₀ : T₀ ⊆ T)
    (hcard : T.card ≤ G' n * T₀.card) {pr submoduleMatrixMatrixDef_2 : ℚ[X]} (hpr : pr.natDegree ≤ G' n) (hqr : submoduleMatrixMatrixDef_2.natDegree ≤ G' n)
    (τ : (Fin 2 → ℤ) → ℚ) (hτ : ∀ z ∈ T₀, pr.eval (τ z) = z 0 ∧ submoduleMatrixMatrixDef_2.eval (τ z) = z 1) {a : ℤ} (ha : a ≠ 0)
    (hk : ∀ z ∈ T₀, ∃ k : ℤ, (k : ℚ) = a * τ z ∧ |(k : ℝ)| ≤ exp (G' n * J)) :
    ∃ (p : Fin 2 → ℚ[X]) (T' : Finset (Fin 2 → ℤ)), T' ⊆ T ∧ T.card ≤ G' n * T'.card ∧
      (∀ i, (p i).natDegree ≤ G' n) ∧ ∀ x ∈ T', ∃ s : ℤ, |(s : ℝ)| ≤ exp (G' n * J) ∧ ∀ i, (p i).eval (s : ℚ) = x i := by
  have matrixLinearDef_1242 : (C ((a : ℚ)⁻¹) * X).natDegree ≤ 1 := by simpa using natDegree_C_mul_X_pow_le ((a : ℚ)⁻¹) 1
  refine ⟨![pr.comp (C ((a : ℚ)⁻¹) * X), submoduleMatrixMatrixDef_2.comp (C ((a : ℚ)⁻¹) * X)], T₀, hT₀, hcard, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact natDegree_comp_le.trans ((Nat.mul_le_mul hpr matrixLinearDef_1242).trans (by simp))
    · exact natDegree_comp_le.trans ((Nat.mul_le_mul hqr matrixLinearDef_1242).trans (by simp))
  · intro z hz
    obtain ⟨k, h_le_hyp_10258, abs_eq_lem_1206⟩ := hk z hz
    refine ⟨k, abs_eq_lem_1206, ?_⟩
    have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha
    have hka : (a : ℚ)⁻¹ * k = τ z := by rw [h_le_hyp_10258, ← mul_assoc, inv_mul_cancel₀ ha', one_mul]
    intro i
    fin_cases i
    · simp [eval_comp, hka, (hτ z hz).1]
    · simp [eval_comp, hka, (hτ z hz).2]

end AbelianHeightsNs484

open AbelianHeightsNs484 in
theorem abelian_heights_eq_lem_1718 (G G' : ℕ → ℕ) (hG : Arithmetic2.V.EffectiveForm.Lift G G') (zero : CombinatoricsGraphNs908 G) : AbelianHeightsNs484 G' := by
  intro n J P T matrix_eq_zero_lem_168 h_step_hyp_1450 hPdeg IsConvexMeasureExistsPred82 h_step_hyp_53180
  obtain ⟨A, B, p, q, hB0, h_le_hyp_1628, hp0, hpn, matrix_linear_lt_lem_254, h_step_hyp_17138⟩ := h_step_hyp_53180
  classical
  obtain ⟨val_fld_2938, h_cont_hyp_150⟩ := abelian_heights_le_lem_6 hG n
  have h_le_hyp_6478 : ((n + 5) ^ 2 * G (2 * n ^ 2 + 2 * n + 3) : ℝ) ≤ G' n := by exact_mod_cast h_cont_hyp_150
  have h_le_hyp_3780 : (1 : ℝ) ≤ G (2 * n ^ 2 + 2 * n + 3) := by exact_mod_cast val_fld_2938
  have hn : 1 ≤ n := hp0.trans_le hpn
  have h_le_hyp_724 : 2 * n ^ 2 + 2 * n + 3 ≤ G (2 * n ^ 2 + 2 * n + 3) :=
    le_trans ((Nat.lt_pow_self (by omega : 1 < 2 * n ^ 2 + 2 * n + 3 + 2)).le.trans' (by omega)) (hG.1.2 _)
  have h_step_hyp_55716 : (n + 5) ^ 2 * (2 * n ^ 2 + 2 * n + 3) ≤ G' n := le_trans (Nat.mul_le_mul_left _ h_le_hyp_724) h_cont_hyp_150
  have h_ne_zero_hyp_784 : n * n + 1 ≤ G' n := by nlinarith
  have witt_subspace_eq_zero_lem_174 : ∀ z ∈ T, P.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0 := fun z hz => (IsConvexMeasureExistsPred82 z hz).2
  set T₀ := T.filter (fun z => B.eval (z 0 : ℚ) ≠ 0) with hT₀
  have hcard : T.card ≤ T₀.card + n * n := by
    have h2 := combinatorics_graph_le_lem_2 h_step_hyp_1450 hPdeg.1 hB0 h_le_hyp_1628 T witt_subspace_eq_zero_lem_174
    have h1 : T ⊆ T₀ ∪ T.filter (fun z => B.eval (z 0 : ℚ) = 0) := by
      intro z hz
      by_cases h : B.eval (z 0 : ℚ) = 0 <;> simp [hT₀, hz, h]
    exact (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans (by omega))
  by_cases h_step_hyp_47216 : T₀.card ≤ 2 * n ^ 2
  · left
    have h1 : T.card ≤ G' n := by nlinarith
    have h2 : (1 : ℝ) ≤ exp (J / (n + 1)) := one_le_exp (by positivity)
    have h3 : (T.card : ℝ) ≤ G' n := by exact_mod_cast h1
    have h4 : (0 : ℝ) ≤ G' n := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 h4]
  right
  set N := 2 * n ^ 2 + 1 with hN
  obtain ⟨S, hST, h_card_le_hyp_104⟩ := Finset.exists_subset_card_eq (show N ≤ T₀.card by omega)
  let e : S ≃ Fin N := S.equivFin.trans (finCongr h_card_le_hyp_104)
  set w : Fin N → Fin 2 → ℤ := fun i => (e.symm i : Fin 2 → ℤ) with hw
  have h_mem_hyp_3222 : ∀ i, w i ∈ T₀ := fun i => hST (e.symm i).2
  have h_inj_hyp_256 : Function.Injective w := fun i j h => e.symm.injective (Subtype.ext h)
  have hw0 : ∀ i, P.evalEval (w i 0 : ℚ) (w i 1 : ℚ) = 0 := fun i => witt_subspace_eq_zero_lem_174 _ (Finset.mem_filter.1 (h_mem_hyp_3222 i)).1
  have hwB : ∀ i, B.eval (w i 0 : ℚ) ≠ 0 := fun i => (Finset.mem_filter.1 (h_mem_hyp_3222 i)).2
  have prop_fld_854 : 3 ≤ N := by nlinarith
  set i₀ : Fin N := ⟨0, by omega⟩
  set i₁ : Fin N := ⟨1, by omega⟩
  set s : Fin N → ℚ := fun i => polynomial_rings_exists_lem_18 A B (w i) with hs
  have h_step_hyp_14074 : ∀ i, p.eval (s i) = w i 0 ∧ q.eval (s i) = w i 1 := fun i => matrix_linear_exists_lem_1188 h_step_hyp_17138 (hw0 i) (hwB i)
  have h_inj_hyp_90 : Function.Injective s := by
    intro i j h
    apply h_inj_hyp_256
    funext k
    fin_cases k
    · exact_mod_cast (h_step_hyp_14074 i).1.symm.trans ((congrArg p.eval h).trans (h_step_hyp_14074 j).1)
    · exact_mod_cast (h_step_hyp_14074 i).2.symm.trans ((congrArg q.eval h).trans (h_step_hyp_14074 j).2)
  have h_step_hyp_26216 : s i₁ - s i₀ ≠ 0 := sub_ne_zero.2 (h_inj_hyp_90.ne (by simp [i₀, i₁, Fin.ext_iff]))
  set tr : ℚ[X] := C (s i₁ - s i₀) * X + C (s i₀) with matrix_linear_mem_lem_1702
  have h_nat_deg_hyp_2 : tr.natDegree = 1 := natDegree_linear h_step_hyp_26216
  set pr := p.comp tr with hpr
  set submoduleMatrixMatrixDef_2 := q.comp tr with hqr
  have h_nat_deg_hyp_4 : pr.natDegree = p.natDegree := by rw [hpr, natDegree_comp, h_nat_deg_hyp_2, mul_one]
  have h_nat_deg_hyp_54 : submoduleMatrixMatrixDef_2.natDegree = q.natDegree := by rw [hqr, natDegree_comp, h_nat_deg_hyp_2, mul_one]
  set τ : (Fin 2 → ℤ) → ℚ := fun z => (polynomial_rings_exists_lem_18 A B z - s i₀) / (s i₁ - s i₀) with hτ
  have h_mem_hyp_296 : ∀ z ∈ T₀, pr.eval (τ z) = z 0 ∧ submoduleMatrixMatrixDef_2.eval (τ z) = z 1 := by
    intro z hz
    have hz' := Finset.mem_filter.1 hz
    have h := matrix_linear_exists_lem_1188 h_step_hyp_17138 (witt_subspace_eq_zero_lem_174 z hz'.1) hz'.2
    have h_step_hyp_18114 : tr.eval (τ z) = polynomial_rings_exists_lem_18 A B z := by
      simp only [matrix_linear_mem_lem_1702, hτ, eval_add, eval_mul, eval_C, eval_X]
      field_simp
      ring
    simp only [hpr, hqr, eval_comp, h_step_hyp_18114]
    exact h
  have h_le_hyp_8702 : τ (w i₀) = 0 := by simp [hτ, s]
  have hτ1 : τ (w i₁) = 1 := by simp only [hτ]; exact div_self h_step_hyp_26216
  obtain ⟨F, h_step_hyp_48996, h_step_hyp_12512, u, h_step_hyp_12176, h_eq_hyp_7622⟩ := NatDegAbsStruct zero matrix_eq_zero_lem_168 hpn matrix_linear_lt_lem_254 hN w
    (fun i k => (IsConvexMeasureExistsPred82 (w i) (Finset.mem_filter.1 (h_mem_hyp_3222 i)).1).1 k) h_nat_deg_hyp_4.le h_nat_deg_hyp_54.le (fun i => τ (w i))
    (fun i => (h_mem_hyp_296 _ (h_mem_hyp_3222 i)).1) (fun i => (h_mem_hyp_296 _ (h_mem_hyp_3222 i)).2) h_le_hyp_8702 hτ1
  set H : ℝ := G (2 * n ^ 2 + 2 * n + 3) * (1 + (J + log (n + 2))) with hH
  have h_ne_zero_hyp_280 : 0 ≤ H := by
    have : 0 ≤ log ((n : ℝ) + 2) := log_nonneg (by linarith)
    positivity
  have h_log_height_hyp_60 : ∀ j, logHeight₁ (pr.coeff j) ≤ H := by
    intro j
    by_cases hj : j ≤ p.natDegree
    · calc logHeight₁ (pr.coeff j) ≤ logHeight₁ (algebraMap ℚ F (pr.coeff j)) := log_height_le_lem_138 _
        _ = logHeight₁ (u (Sum.inl ⟨j, by omega⟩)) := by
          rw [abelian_heights_prop_of_inj_nat_deg_lem hPdeg h_step_hyp_17138 hp0 hpn matrix_linear_lt_lem_254 (by omega) w h_inj_hyp_256 hw0 hwB i₀ i₁ u h_step_hyp_12176]
        _ ≤ H := h_eq_hyp_7622 _
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), logHeight₁_zero]
      exact h_ne_zero_hyp_280
  obtain ⟨a, ha, hk⟩ := nat_deg_abs_le_of_log_height_coeff_lem pr (by omega) h_ne_zero_hyp_280 h_log_height_hyp_60
  have h1 : 1 ≤ T₀.card := by omega
  refine card_exists_of_nat_deg_lem (Finset.filter_subset _ _) (by nlinarith) (h_nat_deg_hyp_4.le.trans (by nlinarith))
    (h_nat_deg_hyp_54.le.trans (by nlinarith)) τ h_mem_hyp_296 ha (fun z hz => ?_)
  obtain ⟨k, h_le_hyp_10258, abs_eq_lem_1206⟩ := hk (τ z) (z 0) (h_mem_hyp_296 z hz).1
  rw [h_nat_deg_hyp_4] at abs_eq_lem_1206
  exact ⟨k, h_le_hyp_10258, abs_le_lem_1106 hH matrix_eq_zero_lem_168 (by exact_mod_cast hpn) h_le_hyp_3780 h_le_hyp_6478 ((IsConvexMeasureExistsPred82 z (Finset.mem_filter.1 hz).1).1 0) abs_eq_lem_1206⟩

end Corollaries.CombinatoricsGraphNs610
