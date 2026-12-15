import Proofs.CoreArithmetic.PolynomialRingsNs78CoreArithmeticNs2530
import Proofs.MatrixLinear.TMatrixLinearNs1734
import Proofs.PolynomialRings.PAbsEqZero

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs78
open PureShimura ArtinGaloisNs2270 Matrix MvPolynomial PureShimura.MatrixLinearNs1772.Q PureShimura.PolynomialRingsNs1568.T PureShimura.Z.ConvexMeasureSitesNs
open W (CombinatoricsGraphNs186 CoreArithmeticNs86 CoreArithmeticNs6)

theorem IsWittSubspaceLePred4 {Y : Type} (X : Set Y) {r : ℕ} (θ : Y → Fin r → ℂ) (w : ℕ) : ∃ (r' : ℕ) (μ : Fin r' → Fin r →₀ ℕ), (∀ i, (μ i).degree = w) ∧
    LinearIndependent ℂ (fun i (y : X) => eval (θ y) (monomial (μ i) (1 : ℂ))) ∧ ∀ P : MvPolynomial (Fin r) ℂ, P.IsHomogeneous w →
      ∃ x : Fin r' → ℂ, ∀ y ∈ X, eval (θ y) P = x ⬝ᵥ fun i => eval (θ y) (monomial (μ i) 1) := by
  haveI : Finite {μ : Fin r →₀ ℕ // μ.degree = w} := ((Finsupp.finite_of_degree_le w).subset fun _ (h : _ = w) => h.le).to_subtype
  obtain ⟨κ, a, ia, sp, li⟩ := exists_linearIndependent' ℂ fun (μ : {μ : Fin r →₀ ℕ // μ.degree = w}) (y : X) =>
    eval (θ y) (monomial μ.1 (1 : ℂ))
  haveI := Finite.of_injective a ia
  obtain ⟨r', ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  refine ⟨r', fun i => (a (e.symm i)).1, fun i => (a _).2, li.comp _ e.symm.injective, fun P h => ?_⟩
  rw [← e.symm.surjective.range_comp] at sp
  obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (sp.ge (sum_mem fun μ (m : μ ∈ P.support) =>
    Submodule.smul_mem _ (P.coeff μ) (x := fun y : X => eval (θ y) (monomial μ (1 : ℂ)))
      (Submodule.subset_span ⟨⟨μ, by_contra fun n => mem_support_iff.1 m (h.coeff_eq_zero n)⟩, rfl⟩)))
  refine ⟨x, fun y m => ?_⟩
  have := congrFun hx ⟨y, m⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp] at this
  refine Eq.trans ?_ this.symm
  rw [eval_eq]
  exact Finset.sum_congr rfl fun μ _ => by rw [eval_monomial, one_mul, Finsupp.prod]
theorem integrable_eq_of_cont_lem_12 {Y κ : Type} {X : Set Y} {k : ℕ} {b : Y → κ → ℂ} {Q : MvPolynomial κ ℂ} (q : Q.IsHomogeneous k) :
    W.Int X Set.univ k (fun y => eval (b y) Q) b := by
  refine ⟨Polynomial.X - Polynomial.C Q, Polynomial.monic_X_sub_C Q, fun m => ⟨?_, fun _ => trivial⟩,
    fun x _ => by rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, sub_self]⟩
  rw [Polynomial.natDegree_X_sub_C]
  rcases m with _ | _ | m
  exacts [by simpa using q.neg, by simpa using isHomogeneous_one _ _, by simpa [Polynomial.coeff_X] using isHomogeneous_zero _ _ _]

theorem hasDerivDef_8 (matrix_linear_le_of_matrix_lem_2 : PolynomialRingsNs1568.IsMvpolyPolyValIffPred2) (S : WittSubspaceNs1120) : CardCoeffStruct2 S := by
  rintro D n R R' abs_lt_lem_418 sz ⟨matrix_linear_le_lem_238, k, abs_exists_lem_148, wt⟩ ⟨c₁, l1, matrixLinearDef_666⟩ ⟨c, lc, r, z, mvpolyPolyDef_720, polynomial_rings_eq_lem_2330⟩ lR hp
  have kl := det_le_lem_40 abs_lt_lem_418 sz
  have ArtinGaloisNs1956 : R ≤ R' := (IsIdealAbsExistsPred le_rfl).trans lR
  have h_step_hyp_35950 : ContainsSpecialLinear R' := abs_lt_lem_418.trans ArtinGaloisNs1956
  refine ⟨c, IsIdealAbsExistsPred (lc.trans ArtinGaloisNs1956), r, z, mvpolyPolyDef_720, fun w em => ?_⟩
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = (det_le_lem_16 D + 5) ^ c + k + (S.C D).r 3 + 3 := ⟨_, rfl⟩
  have h_le_hyp_14580 : Δ ≤ A 11 R := hΔ.trans_le (ArtinGaloisNs2270.ad abs_lt_lem_418 (ArtinGaloisNs2270.ad abs_lt_lem_418 (ArtinGaloisNs2270.ad abs_lt_lem_418 (tensorPower abs_lt_lem_418 (ArtinGaloisNs2270.ad abs_lt_lem_418 kl (IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide))) (IsIdealAbsExistsPred lc)) (IsIdealAbsExistsPred abs_exists_lem_148)) (IsIdealAbsExistsPred matrix_linear_le_lem_238)) (IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide)))
  obtain ⟨Ξ, s1, s2⟩ := polynomial_rings_eq_lem_2330 ((Δ + 2) ^ c₁)
  have h_log_hyp_48 : (det_le_lem_16 D + (Δ + 2) ^ c₁ + 5) ^ c ≤ A 20 R := up (tensorPower abs_lt_lem_418 (ArtinGaloisNs2270.ad abs_lt_lem_418 (ArtinGaloisNs2270.ad abs_lt_lem_418 (up kl) (tensorPower abs_lt_lem_418 (ArtinGaloisNs2270.ad abs_lt_lem_418 h_le_hyp_14580 (IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide))) (IsIdealAbsExistsPred l1)))
    (IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide))) (IsIdealAbsExistsPred lc))
  obtain ⟨-, -, -, polynomial_rings_lt_lem_158, lw⟩ := em.pos
  obtain ⟨r', μ, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ := IsWittSubspaceLePred4 D.X ((S.C D).θ 3) w
  have val_fld_1812 : ∀ i, (monomial (μ i) (1 : ℂ)).IsHomogeneous w := fun i => isHomogeneous_monomial _ (m1 i)
  have val_fld_5106 : ∀ i, D.ArtinGaloisNs1316 3 (k * w) fun y => eval ((S.C D).θ 3 y) (monomial (μ i) 1) := fun i => (wt.2 _ _).2 ⟨_, val_fld_1812 i, fun _ _ => rfl⟩
  have WittSubspaceNs1172 : (R' : ℝ) ≤ (w * R' : ℕ) := Nat.cast_le.2 (Nat.le_mul_of_pos_left _ polynomial_rings_lt_lem_158)
  obtain ⟨d, ρ, d0, hz, t⟩ := matrixLinearDef_666 D _ 3 w (z D 3) Δ le_rfl (by omega) (core_arithmetic_le_lem_3348 em (by omega)) k w _ _ r' ((S.C D).θ 3) (z D 3)
    (fun y i => eval ((S.C D).θ 3 y) (monomial (μ i) 1)) Ξ (w * R' : ℕ) (Nat.cast_nonneg _) wt.1 polynomial_rings_lt_lem_158 (by omega) s1 (ArtinGaloisNs2080.P.mvpoly_poly_eq_lem_2286 wt) em.polynomial_rings_iff_lem_218 log_sum_prod_exists_lem
    (fun f => (wt.2 _ _).trans ⟨fun ⟨P, a, b⟩ => (abelian_heights_eq_lem_2914 P a).imp fun _ e y m => (b y m).trans (e y m), fun ⟨x, e⟩ =>
      ⟨∑ i, C (x i) * monomial (μ i) 1, IsHomogeneous.sum _ _ _ fun i _ => (val_fld_1812 i).C_mul _, fun y m => by
        rw [e y m, map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_mul, eval_C]⟩⟩)
    (fun i => ⟨integrable_eq_of_cont_lem_12 (val_fld_1812 i), em.int 3 k _ three_pos (mul_comm k w ▸ val_fld_5106 i)⟩) (matrix_linear_eq_lem_11158 matrix_linear_le_of_matrix_lem_2 em) (fun _ => core_arithmetic_eq_lem_22044 em) fun y m => by
      obtain ⟨n0, s, s0, p⟩ := hp y (MatrixLinearNs1676.MatrixLinearNs2072.abelian_heights_le_lem_1046 (s2 y m).1 h_log_hyp_48)
      refine ⟨polynomial_rings_ne_zero_lem_172 ⟨n0, s, s0, p⟩ WittSubspaceNs1172, polynomial_rings_ne_zero_lem_172 (s2 y m).2 ((Nat.cast_le.2 (h_log_hyp_48.trans lR)).trans WittSubspaceNs1172), fun o => ?_, s ^ w, pow_ne_zero _ s0,
        fun i => ?_⟩
      · obtain ⟨i, n1⟩ := Function.ne_iff.1 n0
        obtain ⟨x, e⟩ := abelian_heights_eq_lem_2914 (X i ^ w) (isHomogeneous_X_pow i w)
        exact pow_ne_zero w n1 (by simpa using (e y (s1.1 m)).trans ((congrArg _ o).trans (dotProduct_zero x)))
      · rw [← polynomial_rings_eq_of_mvpoly_poly_lem_856 (val_fld_1812 i), eval_monomial, one_mul, Finsupp.prod]
        refine W.MatrixLinearNs852.mono (W.MatrixLinearNs852.sum_prod_mem_of_mvpoly_poly_lem _ _ _ fun j _ => W.MatrixLinearNs852.pow (p j) (μ i j)) (le_of_eq ?_)
        rw [← Finset.sum_mul, ← Nat.cast_sum, ← Nat.cast_mul, ← m1 i, Finsupp.degree_apply]
  have IsCoreArithmeticExistsPred468 : ρ ≠ 0 := by
    rintro rfl
    obtain ⟨i, n1⟩ := Function.ne_iff.1 (core_arithmetic_eq_lem_22044 em CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62)
    have := (polynomial_rings_prop_lem_1936 (t.2 i) CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62).2 (.refl ℂ)
    rw [zero_smul, show (RingEquiv.refl ℂ) ∘ (0 : Fin ((S.C D).r 3) → ℂ) = 0 from rfl, norm_zero, zero_pow polynomial_rings_lt_lem_158.ne', mul_zero] at this
    exact mul_ne_zero d0 (pow_ne_zero _ n1) (norm_le_zero_iff.1 this)
  obtain ⟨τ, e⟩ := IsAlgClosed.exists_pow_nat_eq (ρ⁻¹ ^ w) wt.1
  have t2 := matrix_linear_eq_lem_6332 t (σ := fun _ => ρ⁻¹) (τ := fun _ => τ) fun _ => e.symm
  simp only [inv_smul_smul₀ IsCoreArithmeticExistsPred468] at t2
  have sqrtNormIntegralDef : Δ ≤ R' := (up h_le_hyp_14580).trans lR
  have core_arithmetic_le_lem_1308 : ((Δ : ℝ) + (w * R' : ℕ) + 2) ^ c₁ ≤ (A 9 R' : ℕ) := by
    exact_mod_cast up (k := 9) (tensorPower h_step_hyp_35950 (ArtinGaloisNs2270.ad h_step_hyp_35950 (ArtinGaloisNs2270.ad h_step_hyp_35950 (IsIdealAbsExistsPred sqrtNormIntegralDef) (core_arithmetic_le_lem_90 (j := 0) h_step_hyp_35950 (show w ≤ R' by omega) le_rfl)) (IsAbelianHeightsLePred24 h_step_hyp_35950 (by decide)))
      (IsIdealAbsExistsPred (l1.trans ArtinGaloisNs1956)))
  exact ⟨τ, d, k, IsIdealAbsExistsPred (abs_exists_lem_148.trans ArtinGaloisNs1956), ne_zero_pow wt.1.ne' (e.trans_ne (pow_ne_zero _ (inv_ne_zero IsCoreArithmeticExistsPred468))), d0, W.MatrixLinearNs852.mono hz core_arithmetic_le_lem_1308, wt.1,
    matrix_linear_lt_lem_376 ⟨t2.2, t2.1⟩ core_arithmetic_le_lem_1308⟩

end PureShimuraBounds.PolynomialRingsNs78
