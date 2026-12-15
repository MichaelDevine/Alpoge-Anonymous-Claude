import Proofs.MatrixLinear.MatrixLinearNs150ArtinGaloisExists
import Proofs.MatrixLinear.MatrixLinearNs1370MatrixLinearEq
import Proofs.MatrixLinear.AMatrixLinearNs16

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.MatrixLinearNs1370
open Matrix NormedSpace Filter Topology CoreArithmeticNs170 PureShimura.L PureShimura.MatrixLinearNs826.MatrixLinearNs1796
open W (coreArithmeticDef_224 artin_galois_iff_lem_86 IsMvpolyPolyExistsPred54 IsPolynomialRingsNeZeroPred CoreArithmeticNs4008 Pair IsMatrixPrimeNormExistsPred4 WittSubspaceNs304)
open CoreArithmeticNs3740 (euclid_norm_eq_lem_8 ArtinGaloisNs2300)
open CoreArithmeticNs3740.A
variable {D D₀ : PolynomialRingsNs280} {m : ℕ} {ρ : Fin D.n → CoreArithmeticNs1920 m ℚ} {ψ a : CoreArithmeticNs1920 m ℚ} {z A A' Y : CoreArithmeticNs1920 m ℝ} {t : Fin 2 → CoreArithmeticNs1920 D.n ℚ} {e : Fin 2 → CoreArithmeticNs1920 m ℚ}
  {g g' : CoreArithmeticNs1920 D.n ℝ} {y : IsPolynomialRingsEqPred490 D.n ℝ}

theorem cont_matrix_mem_lem : Continuous (exp : CoreArithmeticNs1920 m ℝ → CoreArithmeticNs1920 m ℝ) := by open scoped Matrix.Norms.Operator in exact exp_continuous
theorem cont_eq_lem_10 (h : g ∈ CoreArithmeticNs4008 D) : g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 := ⟨mul_nonsing_inv _ (closed_abs_eq_lem_4 h).1.1, nonsing_inv_mul _ (closed_abs_eq_lem_4 h).1.1⟩
theorem propIndicator {P : CoreArithmeticNs1920 D.n ℝ → Prop} (o : P 1) (k : ∀ g x, P g → P (exp (ad D.L ℝ x) * g)) : ∀ g ∈ CoreArithmeticNs4008 D, P g :=
  linear_recurrence_le_lem_38 isPreconnected_connectedComponentIn subset_rfl matrix_linear_mem_lem_1212 univ_mem (fun g _ x _ _ => ⟨k g x, fun u => by
    simpa only [← mul_assoc, matrix_linear_eq_lem_11984, mul_eq_one_comm.1 (core_arithmetic_eq_lem_19690 (ad D.L ℝ x)), one_mul] using k _ (-x) u⟩) o
theorem matrix_eq_lem_2070 {n : ℕ} {A B C : CoreArithmeticNs1920 n ℝ} (i : A⁻¹ * A = 1) (h : A * B = C * A) : A⁻¹ * C = B * A⁻¹ := by
  rw [← mul_one (_ * C), ← mul_eq_one_comm.1 i, mul_assoc, ← mul_assoc C, ← h, ← mul_assoc, ← mul_assoc, i, one_mul]
theorem matrix_linear_mem_lem_1292 {U E : Fin 2 → CoreArithmeticNs1920 m ℝ} {p : CoreArithmeticNs1920 m ℝ} (i : ∀ j, (U j)⁻¹ * U j = 1) (c : U 0 * p = p * U 0) :
    (U 0 * E 0 * (U 0)⁻¹ * p).rank = (E 0 * p).rank ∧
      (U 1 * E 1 * (U 1)⁻¹ * (U 0 * E 0 * (U 0)⁻¹ * p)).rank = (E 1 * (U 1)⁻¹ * U 0 * E 0 * p).rank := by
  have l := fun B : CoreArithmeticNs1920 m ℝ => rank_mul_eq_left_of_isUnit_det _ B (isUnit_det_of_right_inverse (i 0))
  have r := fun j (B : CoreArithmeticNs1920 m ℝ) => rank_mul_eq_right_of_isUnit_det _ B (isUnit_det_of_left_inverse (i j))
  rw [mul_assoc _ _ p, matrix_eq_lem_2070 (i 0) c, ← mul_assoc, ← mul_assoc, l, l]
  simp only [mul_assoc, r, and_self]
variable (ρ a Y) in
def MatrixLinearNs332 (t : CoreArithmeticNs1920 D.n ℚ) : Prop := Commute Y (artin_galois_iff_lem_86 a) ∧ ∀ x, artin_galois_iff_lem_86 t *ᵥ x = x → Commute Y (combinatoricsGraphDef_26 ρ x)
theorem MatrixLinearNs332.val_lt_lem_128 {t} (h : MatrixLinearNs332 ρ a Y t) (u : Lift ρ ψ a g A) (u' : Lift ρ ψ a g' A') (i : g * g' = 1) (c : g' * artin_galois_iff_lem_86 t = artin_galois_iff_lem_86 t * g') :
    MatrixLinearNs332 ρ a (A * Y * A') t := ⟨(Commute.mul_left u.2.1 h.1).mul_left u'.2.1, fun x f => show _ = _ by
  rw [mul_assoc, u'.2.2, ← mul_assoc, mul_assoc A, (h.2 _ (by rw [mulVec_mulVec, ← c, ← mulVec_mulVec, f])).eq, ← mul_assoc, u.2.2,
    mulVec_mulVec, i, one_mulVec, mul_assoc, mul_assoc, mul_assoc]⟩
section
variable (p : Pair D m ρ ψ a z t e)
include p
theorem artin_galois_le_lem_3720 (h : g ∈ CoreArithmeticNs4008 D) (u : Lift ρ ψ a g A) : Lift ρ ψ a g⁻¹ A⁻¹ := have i := det_abs_eq_lem_8 p u
  ⟨by rw [← congrArg (A⁻¹ᵀ * · * A⁻¹) u.1, mul_assoc, mul_assoc, i.2.1, mul_one, ← mul_assoc, ← transpose_mul, i.2.1, transpose_one, one_mul],
    matrix_eq_lem_2070 i.1 u.2.1, fun x => matrix_eq_lem_2070 i.1 (by rw [u.2.2, mulVec_mulVec, (cont_eq_lem_10 h).1, one_mulVec])⟩
theorem matrix_linear_eq_lem_13958 (i) : Commute (artin_galois_iff_lem_86 (e i)) (artin_galois_iff_lem_86 a) := Commute.map (p.inv i).2.2.2.2.2.1.symm matrixDef_730
theorem complexAnalyticDef_42 (i) : artin_galois_iff_lem_86 (e i) * artin_galois_iff_lem_86 (e i) = artin_galois_iff_lem_86 (e i) := (map_mul matrixDef_730 _ _).symm.trans (congrArg matrixDef_730 (p.inv i).2.2.2.1)
theorem coeff_abs_eq_zero_lem (i) : artin_galois_iff_lem_86 (t i) * artin_galois_iff_lem_86 (t i) = 1 := (map_mul matrixDef_730 _ _).symm.trans ((congrArg matrixDef_730 (p.inv i).2.1).trans (map_one matrixDef_730))
theorem matrix_linear_exists_lem_1232 (u : Lift ρ ψ a g A) (i) : A * artin_galois_iff_lem_86 (e i) * A⁻¹ * (A * artin_galois_iff_lem_86 (e i) * A⁻¹) = A * artin_galois_iff_lem_86 (e i) * A⁻¹ := by
  rw [mul_assoc, mul_assoc A _ A⁻¹, ← mul_assoc A⁻¹, (det_abs_eq_lem_8 p u).1, one_mul, mul_assoc, ← mul_assoc (artin_galois_iff_lem_86 _), complexAnalyticDef_42 p]
end
theorem ArtinGaloisStruct12 (d : ArtinGaloisNs2300 ρ ψ a y z t e) : ∃ p ∈ Algebra.adjoin ℝ {artin_galois_iff_lem_86 a}, p ≠ 0 ∧ p * p = p ∧ ∃ η > 0, ∀ (g : Fin 2 → _) (A : Fin 2 → CoreArithmeticNs1920 m ℝ),
    (∀ i, g i ∈ CoreArithmeticNs4008 D ∧ Lift ρ ψ a (g i) (A i) ∧ ∀ u, euclid_norm_eq_lem_8 D y ((g i * artin_galois_iff_lem_86 (t i) * (g i)⁻¹ - artin_galois_iff_lem_86 (t i)) *ᵥ u) ≤ η * euclid_norm_eq_lem_8 D y u) →
    (A 0 * artin_galois_iff_lem_86 (e 0) * (A 0)⁻¹ * p).rank ≤ (A 1 * artin_galois_iff_lem_86 (e 1) * (A 1)⁻¹ * (A 0 * artin_galois_iff_lem_86 (e 0) * (A 0)⁻¹ * p)).rank + 2 := by
  obtain ⟨p, mp, p0, pp, gen⟩ := d.gen
  have q := d.pair.1
  let 𝓔 : Fin 2 → Set (CoreArithmeticNs1920 m ℝ) := fun i => {E | ∃ c C, c ∈ CoreArithmeticNs4008 D ∧ c * artin_galois_iff_lem_86 (t i) = artin_galois_iff_lem_86 (t i) * c ∧ Lift ρ ψ a c C ∧ E = C * artin_galois_iff_lem_86 (e i) * C⁻¹}
  have artin_galois_mem_lem_526 : ∀ i, (𝓔 i).Finite := fun i => matrix_linear_eq_lem_9672 (by rintro _ ⟨c, C, -, -, u, rfl⟩; exact matrix_linear_exists_lem_1232 q u i) (by
    rintro _ ⟨c, C, h, k, u, rfl⟩ _ ⟨c', C', h', k', u', rfl⟩
    have z := ((show MatrixLinearNs332 ρ a (artin_galois_iff_lem_86 (e i)) (t i) from ⟨matrix_linear_eq_lem_13958 q i, fun x f => ((MatrixLinearNs150.matrix_linear_iff_lem_1178 (R := ℝ) q i x).1 f).symm⟩).val_lt_lem_128 u' (artin_galois_le_lem_3720 q h' u') (cont_eq_lem_10 h').1
      (matrix_eq_lem_2070 (cont_eq_lem_10 h').2 k')).val_lt_lem_128 (artin_galois_le_lem_3720 q h u) u (cont_eq_lem_10 h).2 k
    generalize C' * artin_galois_iff_lem_86 (e i) * C'⁻¹ = Y at z
    have : artin_galois_iff_lem_86 (e i) * _ = _ * artin_galois_iff_lem_86 (e i) := matrix_linear_mem_of_submodule_lem_230 (W := (Subalgebra.centralizer ℝ {artin_galois_iff_lem_86 (e i)}).toSubmodule)
      (S := (fun b => (b, b)) '' insert a {b | ∃ x, t i *ᵥ x = x ∧ b = ∑ k, x k • ρ k}) (fun c h => by
        rintro _ rfl
        exact Commute.map (d.cen i c (h _ ⟨a, .inl rfl, rfl⟩) fun x f => h _ ⟨_, .inr ⟨x, f, rfl⟩, rfl⟩).symm matrixDef_730) (x := C⁻¹ * Y * C) (by
        rintro _ ⟨_, rfl | ⟨x, f, rfl⟩, rfl⟩
        exacts [z.1, show _ * artin_galois_iff_lem_86 _ = artin_galois_iff_lem_86 _ * _ from sum_eq_lem_2360 (ρ := ρ) x ▸ z.2 _ ((matrix_eq_lem_1592 _ x).trans (congrArg matrix_linear_prop_of_prime_lem_26 f))]) _ rfl
    simpa only [mul_assoc, (det_abs_eq_lem_8 q u).2.1, mul_one, ← mul_assoc C C⁻¹, one_mul] using congrArg (C * · * C⁻¹) this)
  have c := (contDef_18 ρ).continuous_of_finiteDimensional
  obtain ⟨h_step_hyp_54108, h₀, O₁, h₁, hO⟩ := mem_nhds_prod_iff.1 ((eventually_all_finite (artin_galois_mem_lem_526 0)).2 fun E₀ _ => (eventually_all_finite (artin_galois_mem_lem_526 1)).2 fun E₁ _ =>
    ((show Continuous fun x : IsPolynomialRingsEqPred490 D.n ℝ × IsPolynomialRingsEqPred490 D.n ℝ => E₁ * exp (-contDef_18 ρ x.2) * exp (contDef_18 ρ x.1) * E₀ * p from (((continuous_const.mul
      (cont_matrix_mem_lem.comp (c.comp continuous_snd).neg)).mul (cont_matrix_mem_lem.comp (c.comp continuous_fst))).mul continuous_const).mul continuous_const).tendsto'
        (0, 0) (E₁ * (E₀ * p)) (by simp [mul_assoc])).eventually (matrix_linear_eventually_lem_52 _))
  have mvpoly_poly_tot_deg_exists_lem_18 : ∀ i, CombinatoricsGraphNs1064.CoreArithmeticNs1730 D (artin_galois_iff_lem_86 (t i)) := fun i =>
    ⟨⟨isUnit_det_of_right_inverse (coeff_abs_eq_zero_lem q i), submodule_abs_mem_lem_16 (q.inv i).1.2.2⟩, (q.inv i).1.2.2.2⟩
  choose η val_fld_3528 hη using fun i => artin_galois_eq_lem_3022 (WittSubspaceNs26.matrix_linear_eq_zero_lem_1240 d.cut.matrix_linear_eq_lem_14106.2.2.2) (matrix_linear_eventually_lem_72 (mvpoly_poly_tot_deg_exists_lem_18 i) (coeff_abs_eq_zero_lem q i) (sum_ne_zero_of_abs_lem (inter_mem h₀ h₁)))
  refine ⟨p, mp, p0, pp, min (η 0) (η 1), lt_min (val_fld_3528 0) (val_fld_3528 1), fun g A h => ?_⟩
  have : ∀ i, ∃ x ∈ h_step_hyp_54108 ∩ O₁, ∃ c C, c ∈ CoreArithmeticNs4008 D ∧ c * artin_galois_iff_lem_86 (t i) = artin_galois_iff_lem_86 (t i) * c ∧ Lift ρ ψ a c C ∧ A i = exp (combinatoricsGraphDef_26 ρ x) * C := fun i => by
    obtain ⟨m, l, k⟩ := h i
    have s : g i * artin_galois_iff_lem_86 (t i) * (g i)⁻¹ * (g i * artin_galois_iff_lem_86 (t i) * (g i)⁻¹) = 1 := by
      rw [mul_assoc, mul_assoc (g i) _ _⁻¹, ← mul_assoc _⁻¹, (cont_eq_lem_10 m).2, one_mul, mul_assoc, ← mul_assoc (artin_galois_iff_lem_86 _), coeff_abs_eq_zero_lem q, one_mul, (cont_eq_lem_10 m).1]
    obtain ⟨u, ⟨mu, o⟩, e⟩ := hη i _ (fun u => (k u).trans (mul_le_mul_of_nonneg_right (by fin_cases i <;> simp) (MatrixLinearNs2072.matrix_linear_le_lem_2120 d.cut.matrix_linear_eq_lem_14106.2.2.2 u)))
      ⟨isUnit_det_of_right_inverse s, MatrixLinearNs2814.mul (MatrixLinearNs2814.mul (closed_abs_eq_lem_4 m).1.2 (mvpoly_poly_tot_deg_exists_lem_18 i).1.2) (closed_abs_eq_lem_4 (matrix_eventually_lem m)).1.2⟩ s
    obtain ⟨x, o', rfl⟩ := o (closed_abs_eq_lem_4 mu).1
    exact ⟨x, o', _, _, matrix_linear_mem_lem_2124 (matrix_eventually_lem mu) m, by
      rw [← mul_assoc, ← matrix_eq_lem_2070 (cont_eq_lem_10 mu).2 e.symm, mul_assoc, mul_assoc, mul_assoc, (cont_eq_lem_10 m).2, mul_one], matrix_linear_eq_lem_102 (artin_galois_le_lem_3720 q mu (matrix_linear_eq_lem_616 q x)) l, by
      rw [← mul_assoc, (det_abs_eq_lem_8 q (matrix_linear_eq_lem_616 q x)).2.1, one_mul]⟩
  choose x o c C polynomial_rings_eq_of_matrix_lem_166 k u e₁ using this
  have r₁ := matrix_linear_mem_lem_1292 (E := fun i => artin_galois_iff_lem_86 (e i)) (fun i => (det_abs_eq_lem_8 q (u i)).1) (linear_recurrence_eq_of_matrix_lem_16 (u 0).2.1 mp)
  have r₂ := matrix_linear_mem_lem_1292 (E := fun i => C i * artin_galois_iff_lem_86 (e i) * (C i)⁻¹) (fun i => (det_abs_eq_lem_8 q (matrix_linear_eq_lem_616 q (x i))).1) (linear_recurrence_eq_of_matrix_lem_16 (matrix_linear_eq_lem_616 q (x 0)).2.1 mp)
  have r₃ := gen c C fun i => ⟨polynomial_rings_eq_of_matrix_lem_166 i, k i, .of_mul_eq_one _ (det_abs_eq_lem_8 q (u i)).2.1, (u i).2.1, fun j => by
    rw [← submodule_mem_lem_64, (u i).2.2, mulVec_single_one]; rfl⟩
  have r₄ := hO (Set.mk_mem_prod (o 0).1 (o 1).2) _ ⟨_, _, polynomial_rings_eq_of_matrix_lem_166 0, k 0, u 0, rfl⟩ _ ⟨_, _, polynomial_rings_eq_of_matrix_lem_166 1, k 1, u 1, rfl⟩
  simp only [e₁, Matrix.mul_inv_rev, Matrix.exp_neg, ← complex_analytic_eq_lem_734, mul_assoc] at r₁ r₂ r₃ r₄ ⊢
  omega

theorem matrix_eq_lem_2226 (h : g ∈ CoreArithmeticNs4008 D) (w) : euclid_norm_eq_lem_8 D (g *ᵥ y) (g *ᵥ w) = euclid_norm_eq_lem_8 D y w := by
  rw [euclid_norm_eq_lem_8, CombinatoricsGraphNs1064.P.matrix_linear_eq_zero_lem_1236 (closed_abs_eq_lem_4 h).1, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mulVec_mulVec, mul_assoc,
    (cont_eq_lem_10 h).2, mul_one, one_mulVec, euclid_norm_eq_lem_8]
theorem mvpolyPolyDef_720 {n n' : ℕ} {L : MatrixMatrixSumStruct n} {L' : MatrixMatrixSumStruct n'} {π : Matrix (Fin n) (Fin n') ℝ} {y y'} (h : ad L ℝ y * π = π * ad L' ℝ y') :
    matrixDef_210 L y * π = π * matrixDef_210 L' y' := by
  simp only [matrixDef_210, pow_two, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, h, Matrix.mul_assoc]
theorem matrix_linear_le_lem_1596 (hy : y ∈ D.X) (c : LinearRecurrenceNs142 D g) (i : g * g = g) (w) : euclid_norm_eq_lem_8 D y (g *ᵥ w) ≤ euclid_norm_eq_lem_8 D y w := by
  have k : ∀ {f}, LinearRecurrenceNs142 D f → f * f = f → euclid_norm_eq_lem_8 D y (f *ᵥ w) = w ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ f *ᵥ w := fun c i => by
    rw [euclid_norm_eq_lem_8, WittSubspaceNs26.matrix_linear_mem_lem_2632, WittSubspaceNs26.matrix_linear_mem_lem_2632, mulVec_mulVec w, mvpolyPolyDef_720 (c y), ← mulVec_mulVec, matrix_linear_eq_lem_12614, matrix_linear_eq_lem_12614, c.ad, c.ad, ← c w, mul_assoc,
      ← mul_assoc _ _ (ad _ _ _), i]
  have := MatrixLinearNs2072.matrix_linear_le_lem_2120 hy ((1 - g) *ᵥ w)
  rw [k (fun x => by rw [mul_sub, sub_mul, c x, mul_one, one_mul]) (by simp [mul_sub, sub_mul, i]), sub_mulVec, one_mulVec, mulVec_sub,
    dotProduct_sub, ← k c i] at this
  exact sub_nonneg.1 this
variable {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {s : Matrix (Fin D₀.n) (Fin D.n) ℝ} (c : MatrixLinearNs16 D g) (S : Sc D₀ D (g * submoduleMatrixMatrixDef_2 ι) g s)
include S
theorem norm_ne_zero_of_deriv_inj_lem : s * (g * submoduleMatrixMatrixDef_2 ι) * s = s := by rw [Matrix.mul_assoc, S.mvpolyPolyIdealDef_138, S.polynomial_rings_eq_lem_2330]
theorem matrix_linear_eq_lem_6134 (x) : ad D₀.L ℝ (s *ᵥ x) * (s * (g * submoduleMatrixMatrixDef_2 ι)) = ad D₀.L ℝ (s *ᵥ x) := by rw [S.pm.1, ← S.pm.1.ad, mulVec_mulVec, norm_ne_zero_of_deriv_inj_lem S]
include c
theorem matrix_eq_lem_1350 (x) : s * ad D.L ℝ x = ad D₀.L ℝ (s *ᵥ x) * s := by
  rw [← matrix_linear_eq_lem_6134 S, S.pm.1, Matrix.mul_assoc s, Matrix.mul_assoc s, ← S.ad, mulVec_mulVec, S.mvpolyPolyIdealDef_138, c.1.ad, ← Matrix.mul_assoc, S.polynomial_rings_eq_lem_2330]
theorem matrix_linear_eq_lem_7760 (y u) : euclid_norm_eq_lem_8 D (coreArithmeticDef_224 ι y) ((g * submoduleMatrixMatrixDef_2 ι) *ᵥ u) = euclid_norm_eq_lem_8 D₀ y ((s * (g * submoduleMatrixMatrixDef_2 ι)) *ᵥ u) := by
  have : ad D.L ℝ (coreArithmeticDef_224 ι y) * (g * submoduleMatrixMatrixDef_2 ι) = g * submoduleMatrixMatrixDef_2 ι * ad D₀.L ℝ y := by
    rw [← S.tensor_liouville_eq_lem, ← Matrix.mul_assoc, c.1, ← c.1.ad, show g *ᵥ coreArithmeticDef_224 ι y = _ from mulVec_mulVec y g (submoduleMatrixMatrixDef_2 ι), S.ad, Matrix.mul_assoc,
      Matrix.mul_assoc _ (ad _ _ _), S.pm.1, ← Matrix.mul_assoc, ← Matrix.mul_assoc _ s, S.mvpolyPolyIdealDef_138]
  rw [euclid_norm_eq_lem_8, euclid_norm_eq_lem_8, WittSubspaceNs26.matrix_linear_mem_lem_2632, WittSubspaceNs26.matrix_linear_mem_lem_2632, mulVec_mulVec u (matrixDef_210 _ _), mulVec_mulVec u (matrixDef_210 _ _), mvpolyPolyDef_720 this, mvpolyPolyDef_720 (S.pm.1 y), ← mulVec_mulVec u _ (matrixDef_210 _ _),
    ← mulVec_mulVec u _ (matrixDef_210 _ _),
    matrix_linear_eq_lem_12614, matrix_linear_eq_lem_12614, S.ad, S.ad, S.pm.1.ad, S.pm.1.ad, ← Matrix.mul_assoc, trace_mul_comm]
  simp only [Matrix.mul_assoc]
theorem tensor_liouville_eventually_of_tendsto_lem_6 {y} (h : y ∈ D₀.X) (h' : coreArithmeticDef_224 ι y ∈ D.X) {B : CoreArithmeticNs1920 D.n ℝ} {η : ℝ} (val_fld_3528 : 0 ≤ η) (k : ∀ v, euclid_norm_eq_lem_8 D (coreArithmeticDef_224 ι y) (B *ᵥ v) ≤ η * euclid_norm_eq_lem_8 D (coreArithmeticDef_224 ι y) v)
    (u) : euclid_norm_eq_lem_8 D₀ y ((s * B * (g * submoduleMatrixMatrixDef_2 ι)) *ᵥ u) ≤ η * euclid_norm_eq_lem_8 D₀ y u := by
  rw [← mulVec_mulVec, ← mulVec_mulVec _ s, ← norm_ne_zero_of_deriv_inj_lem S, ← mulVec_mulVec _ _ s, ← matrix_linear_eq_lem_7760 c S, mulVec_mulVec _ _ s, S.mvpolyPolyIdealDef_138]
  exact ((matrix_linear_le_lem_1596 h' c.1 c.2.1 _).trans (k _)).trans (mul_le_mul_of_nonneg_left (matrix_linear_eq_lem_7760 c S y u ▸ matrix_linear_le_lem_1596 h S.pm.1 S.pm.2.1 u) val_fld_3528)

end PureShimura.MatrixLinearNs1676.MatrixLinearNs1370
