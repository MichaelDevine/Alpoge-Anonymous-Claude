import Proofs.LinearRecurrence.KAbsMeasurable
import Proofs.MatrixLinear.LMatrixLinearMemPart3
import Proofs.CoreArithmetic.MatrixLinearNs806CoreArithmeticEqPart2

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura.ArtinGaloisNs3102.K
open Matrix Polynomial PureShimura.L
open Lie (matrix_linear_le_of_matrix_lem_2 MatrixLinearNs34)
open NormedSpace (exp)
open ArtinGaloisNs880 (MatrixLinearNs2040 MatrixLinearNs2044)
open TensorLiouvilleNs180 (ConvexMeasureConeNs2)
variable {n m : ℕ} {D D₁ : PolynomialRingsNs280} {y : IsPolynomialRingsEqPred490 D.n ℝ}

theorem matrix_linear_eq_zero_lem_1696 (h : y ∈ D.X) : ∃ U, D.CoreArithmeticNs236 U y ∧ U ≤ D.submoduleDef_14 y ∧ D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 y) ≤ U := by
  obtain ⟨U, s, a, b⟩ : ∃ U, D.Sub U ∧ matrixLinearDef_666 (D.submoduleDef_14 y) ⊓ D.pp y ≤ matrixLinearDef_666 U ∧ ∀ V, D.Sub V → matrixLinearDef_666 (D.submoduleDef_14 y) ⊓ D.pp y ≤ matrixLinearDef_666 V → U ≤ V :=
    ⟨sInf {V | D.Sub V ∧ matrixLinearDef_666 (D.submoduleDef_14 y) ⊓ D.pp y ≤ matrixLinearDef_666 V}, submodule_mem_lem_366 fun _ => And.left, fun _ c => submodule_iff_lem_170.2 fun _ d => d.2 c,
      fun V c d => sInf_le ⟨c, d⟩⟩
  have le := b _ (matrix_linear_eq_lem_13516 h).2.1 inf_le_left
  have c : ∀ x ∈ D.submoduleDef_14 y, ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 x ∈ matrixLinearDef_666 U := fun x k => a ⟨(abelian_heights_eq_lem_404 (matrix_linear_eq_lem_13516 h)).2.2 x k, _, rfl⟩
  have e : ∀ w, w ∈ MatrixLinearNs806.matrixLinearDef_916 D (D.submoduleDef_14 y) U ↔ ∀ x ∈ D.submoduleDef_14 y, ad D.L ℚ w *ᵥ x ∈ U := fun w => by simp [MatrixLinearNs806.matrixLinearDef_916, matrix_eq_lem_1910 w]
  refine ⟨U, ⟨⟨h, s, fun x k => c x (le k)⟩, fun V d f => b V d ((le_inf a inf_le_right).trans f)⟩, le, Submodule.span_le.2 ?_⟩
  rintro _ ⟨x, k, x', k', rfl⟩
  refine (e x).1 ((show D.submoduleDef_14 y ≤ MatrixLinearNs806.matrixLinearDef_916 D (D.submoduleDef_14 y) U from sInf_le ⟨fun w p w' p' => (e _).2 fun z q => ?_, matrix_linear_iff_lem_1258.2 fun φ => (e _).2 fun z q =>
    submodule_mem_lem_92 φ y z ▸ matrix_linear_iff_lem_1258.1 (c z q) φ⟩) k) x' k'
  rw [matrix_linear_eq_lem_4996, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  exact sub_mem ((e w).1 p _ (le ((e w').1 p' z q))) ((e w').1 p' _ (le ((e w).1 p z q)))
theorem abs_exists_lem_148 {l : ℕ} [Fact l.Prime] (j : ℚ_[l] →+* ℂ) {u : ℕ → CoreArithmeticNs1920 n ℤ} {v : ℕ → CoreArithmeticNs1920 m ℤ} {a : CoreArithmeticNs1920 n ℤ_[l]} {b : CoreArithmeticNs1920 m ℤ_[l]} {α β}
    (h : CoreArithmeticNs2200 u v α β) (p : ∀ j i i', (l : ℤ_[l]) ^ j ∣ a i i' - u (l ^ j) i i') (q : ∀ j i i', (l : ℤ_[l]) ^ j ∣ b i i' - v (l ^ j) i i') :
    wittSubspaceDef_28 j b * coeff_deg_sum_mem_lem α = coeff_deg_sum_mem_lem β * wittSubspaceDef_28 j a := by
  obtain ⟨d, A, B, d0, e, f, c⟩ := h
  have k : b * A.map Int.cast = B.map Int.cast * a := Matrix.ext fun i i' => sub_eq_zero.1 (by_contra fun z => by
    obtain ⟨s, t⟩ := FiniteMultiplicity.of_not_isUnit PadicInt.p_nonunit z
    have := dvd_sub (dvd_add (Int.cast_dvd_cast (α := ℤ_[l]) _ _ (c _ (pow_pos (NeZero.pos l) (s + 1)) i i')) (by
      exact_mod_cast Finset.dvd_sum (s := .univ) fun r _ => (q (s + 1) i r).mul_right (A r i')))
      (by exact_mod_cast Finset.dvd_sum (s := .univ) fun r _ => (p (s + 1) r i').mul_left (B i r))
    exact t (show _ ∣ ∑ r, b i r * A r i' - ∑ r, B i r * a r i' by simpa [Matrix.mul_apply, mul_sub, sub_mul] using this))
  have g : ∀ {A : Matrix (Fin m) (Fin n) ℤ} {α}, A.map (Int.cast : ℤ → ℚ) = (d : ℚ) • α →
      (A.map Int.cast).map (j.comp PadicInt.Coe.ringHom) = (d : ℂ) • coeff_deg_sum_mem_lem α := fun e => Matrix.ext fun i i' => by
    simpa using congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ e i i')
  replace k := Matrix.map_mul.symm.trans ((congrArg (Matrix.map · (j.comp PadicInt.Coe.ringHom)) k).trans Matrix.map_mul)
  rw [g e, g f, Matrix.mul_smul, Matrix.smul_mul] at k
  exact smul_right_injective _ (Nat.cast_ne_zero.2 d0.ne') k
theorem mvpoly_poly_eq_lem_130 (Q : MatrixLinearNs2040 m ℂ) (X : Matrix (Fin m) (Fin n) ℂ) (Y : Matrix (Fin n) (Fin m) ℂ) : 
    ∃ Q', ∀ g : CoreArithmeticNs1920 n ℂ, mvpoly_poly_eq_lem_1066 Q' g = mvpoly_poly_eq_lem_1066 Q (X * g * Y) :=
  ⟨Q.aeval fun i => ∑ b, (∑ a, .C (X i.1 a) * .X (a, b)) * .C (Y b i.2), fun g => (MvPolynomial.comp_aeval_apply _
    (MvPolynomial.aeval _) Q).trans (congrArg (Q.eval ·) (funext fun i => by simp [Matrix.mul_apply]))⟩
theorem artin_galois_eq_lem_6632 {α : Matrix (Fin m) (Fin n) ℚ} (h : Function.Injective α.mulVec) : ∃ β : Matrix (Fin n) (Fin m) ℚ, β * α = 1 :=
  let ⟨f, e⟩ := (toLin' α).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h)
  ⟨LinearMap.toMatrix' f, toLin'.injective (by rw [toLin'_mul, toLin'_toMatrix', e, toLin'_one])⟩
theorem matrix_eq_lem_2252 {k : ℕ} (α : Matrix (Fin m) (Fin n) ℚ) (β : Matrix (Fin n) (Fin k) ℚ) : coeff_deg_sum_mem_lem (α * β) = coeff_deg_sum_mem_lem α * coeff_deg_sum_mem_lem β :=
  Matrix.map_mul (f := Rat.castHom ℂ)
theorem matrix_mem_lem_142 : coeff_deg_sum_mem_lem (1 : CoreArithmeticNs1920 n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem matrix_exists_lem_186 (α : Matrix (Fin m) (Fin n) ℚ) (y : IsPolynomialRingsEqPred490 n ℝ) : coeff_deg_sum_mem_lem α *ᵥ core_arithmetic_le_lem_90 y = core_arithmetic_le_lem_90 (submoduleMatrixMatrixDef_2 α *ᵥ y) :=
  (mulVec_smul _ _ _).trans (congrArg _ (funext fun i => by simp [mulVec, dotProduct, mvpoly_poly_eq_lem_10, submoduleMatrixMatrixDef_2]))
theorem log_card_sum_le_lem {φ : Matrix (Fin D.n) (Fin D₁.n) ℂ} (h : ∀ x, φ * ad D₁.L ℂ x = ad D.L ℂ (φ *ᵥ x) * φ) {c : IsPolynomialRingsEqPred490 D.n ℂ}
    (z : ad D.L ℂ c * φ = 0) {x x' : IsPolynomialRingsEqPred490 D₁.n ℂ} (a : ArtinGaloisNs2546 D.L (φ *ᵥ x + c)) (k : CoreArithmeticNs3204 (matrix_linear_le_of_matrix_lem_2 D₁.L ℂ) x x') : ∃ l : List (IsPolynomialRingsEqPred490 D.n ℂ),
      (∀ Z ∈ l, (∃ w, Z = φ *ᵥ w) ∧ ad D.L ℂ Z ^ 3 = 0) ∧ MatrixLinearNs34 D.L (l.map D.e2).prod ∧ (l.map D.e2).prod *ᵥ (φ *ᵥ x + c) = φ *ᵥ x' + c := by
  have s : ∀ a b, φ *ᵥ a + c - (φ *ᵥ b + c) = φ *ᵥ (a - b) := fun a b => by rw [add_sub_add_right_eq_sub, mulVec_sub]
  have b : ∀ a b, matrix_linear_le_of_matrix_lem_2 D.L ℂ (φ *ᵥ a + c) (φ *ᵥ b + c) = φ *ᵥ matrix_linear_le_of_matrix_lem_2 D₁.L ℂ a b := fun a b => by
    rw [matrix_linear_le_of_matrix_lem_2, matrix_linear_le_of_matrix_lem_2, matrix_linear_eq_lem_7480, add_mulVec, mulVec_add, mulVec_add, matrix_eq_lem_1910 _ c, matrix_linear_eq_zero_lem_986]
    simp only [mulVec_mulVec, z, h, zero_mulVec, neg_zero, add_zero]
  induction k with
  | refl => exact ⟨[], by simp, ⟨isUnit_one, fun x => by simp⟩, one_mulVec _⟩
  | @tail _ q k e i =>
    obtain ⟨l, l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308⟩ := i
    obtain ⟨Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := matrix_linear_eq_lem_120 (y := φ *ᵥ q + c) (abs_eq_lem_666 (matrix_eq_lem_2710 (φ *ᵥ · + c) _ s b k) a).1
      (by rw [b, s, s]; exact e.imp (congrArg _) (congrArg _))
    exact ⟨Z :: l, List.forall_mem_cons.2 ⟨⟨matrix_linear_mem_lem_1776.elim (fun e => ⟨_, e.trans (s _ _)⟩) fun e => ⟨_, e.trans (s _ _)⟩, matrix_linear_ne_zero_lem_38⟩, l1⟩,
      ⟨(IsUnit.of_mul_eq_one _ (matrix_linear_eq_zero_lem_1054 matrix_linear_ne_zero_lem_38)).mul sqrtNormIntegralDef.1, (core_arithmetic_eq_lem_6198 matrix_linear_ne_zero_lem_38).mul sqrtNormIntegralDef.2⟩, (mulVec_mulVec _ _ _).symm.trans (core_arithmetic_le_lem_1308 ▸ matrix_linear_mem_lem_616.symm)⟩

theorem matrix_linear_eq_lem_4026 : IsLinearRecurrenceEqPred116 := fun _ _ sum_iff_lem_44 matrix_linear_mem_of_mvpoly_poly_lem_134 _ artin_galois_prop_lem_3082 schemes_curves_eq_lem_1218 hul S ht D y k hk l _ j => by
  obtain ⟨_, t, u1, core_arithmetic_eq_lem_20322⟩ := matrix_linear_eq_zero_lem_1696 hk.1
  obtain ⟨D₁, φ, matrix_linear_iff_lem_120, i, rfl⟩ := artin_galois_prop_lem_3082.1 D _ y t
  obtain ⟨D', α, U₀, ho, i', ⟨s1, E, p, s2, witt_subspace_eq_lem_2272⟩, m, complex_analytic_eq_lem_252⟩ := hul D₁ matrix_linear_iff_lem_120.1
  obtain ⟨r₀, _, r2, matrix_linear_le_lem_2338⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 D' U₀ ⟨s1, E, p, s2, witt_subspace_eq_lem_2272⟩
  have sumDef_200 := ho.2 _ matrix_linear_iff_lem_120.1.1.1
  obtain ⟨a1, a2⟩ := artin_galois_prop_lem_3082.2 D₁ D (S.C _) (S.C _) φ _ y matrix_linear_iff_lem_120
  obtain ⟨a3, polynomial_rings_le_lem_1128⟩ := artin_galois_prop_lem_3082.2 D₁ D' (S.C _) (S.C _) α D₁.y₀ _ ⟨matrix_linear_iff_lem_120.1, sumDef_200, fun x _ => ⟨fun x' _ => by
    rw [mulVec_mulVec, ho.1, mulVec_mulVec], by rw [← matrix_eq_lem_1592, mulVec_mulVec, mulVec_mulVec, submodule_abs_mem_lem_16 ho]; rfl⟩⟩
  obtain ⟨k₁, l1, h1⟩ := (a2 k).1 i hk
  obtain ⟨k₂, sqrtNormIntegralDef, h2⟩ := (polynomial_rings_le_lem_1128 k₁).2 ho rfl h1
  obtain ⟨h', c', hu⟩ := ht D' ⟨E, p, s2⟩ r₀ r2 _ k₂ (matrix_linear_le_lem_2338 _ sumDef_200 (submodule_matrix_iff_lem_6.1 (matrix_linear_iff_lem_1258.2 fun _ => m _))) h2 l j
  obtain ⟨ρ, mvpoly_poly_eq_lem_1986, -⟩ := schemes_curves_eq_lem_1218 D _ k y l hk
  obtain ⟨ρ₁, polynomial_rings_eq_lem_4406, -⟩ := schemes_curves_eq_lem_1218 D₁ _ k₁ _ l h1
  obtain ⟨ψ, e1⟩ := artin_galois_eq_lem_6632 i
  obtain ⟨β, e2⟩ := artin_galois_eq_lem_6632 i'
  replace e2 := (matrix_eq_lem_2252 _ _).symm.trans ((congrArg coeff_deg_sum_mem_lem e2).trans matrix_mem_lem_142)
  have hα : ∀ x, coeff_deg_sum_mem_lem α * ad D₁.L ℂ x = ad D'.L ℂ (coeff_deg_sum_mem_lem α *ᵥ x) * coeff_deg_sum_mem_lem α := artin_galois_eq_lem_9362 (Rat.castHom ℂ) ho.1
  have hφ : ∀ x, coeff_deg_sum_mem_lem φ * ad D₁.L ℂ x = ad D.L ℂ (coeff_deg_sum_mem_lem φ *ᵥ x) * coeff_deg_sum_mem_lem φ := artin_galois_eq_lem_9362 (Rat.castHom ℂ) fun x => ext_iff_mulVec.2 fun x' => by
    rw [← mulVec_mulVec, (matrix_linear_iff_lem_120.2.2 x trivial).1 x' trivial, mulVec_mulVec]
  have g : ∀ σ a, ConvexMeasureConeNs2 k₂ σ → MatrixLinearNs2044 (S.C D') σ _ _ a → wittSubspaceDef_28 j a * coeff_deg_sum_mem_lem α = coeff_deg_sum_mem_lem α * wittSubspaceDef_28 j (ρ₁ σ) ∧ wittSubspaceDef_28 j (ρ σ) * coeff_deg_sum_mem_lem φ = coeff_deg_sum_mem_lem φ * wittSubspaceDef_28 j (ρ₁ σ) :=
    fun σ a f ⟨w, p, q⟩ =>
      let ⟨_, p1, witt_subspace_eq_lem_336⟩ := ((polynomial_rings_eq_lem_4406 σ fun z h => f z (sqrtNormIntegralDef h)).1 _).2 rfl
      let ⟨_, p2, core_arithmetic_exists_lem_182⟩ := ((mvpoly_poly_eq_lem_1986 σ fun z h => f z (sqrtNormIntegralDef (l1 h))).1 _).2 rfl
      ⟨abs_exists_lem_148 j (a3 _ _ _ p1 p) witt_subspace_eq_lem_336 q, abs_exists_lem_148 j (a1 _ _ _ p1 p2) witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182⟩
  have lin : ∀ X Y Z : CoreArithmeticNs1920 D'.n ℂ, (∀ σ a, ConvexMeasureConeNs2 k₂ σ → MatrixLinearNs2044 (S.C D') σ _ _ a → X * wittSubspaceDef_28 j a * Y = Z) → X * ad D'.L ℂ h' * Y = 0 :=
    fun X Y Z h => by
      have k : ∀ z, z ≠ 0 → X * deriv_coeff_abs_mem_lem (ad D'.L ℂ h') z * Y = Z := fun z z0 => Matrix.ext fun a b => by
        obtain ⟨Q, e⟩ := mvpoly_poly_eq_lem_130 (.X (a, b) - .C (Z a b)) X Y
        simpa [mvpoly_poly_eq_lem_1066, sub_eq_zero] using (e _).symm.trans (hu Q (fun σ a f m => by rw [e, h σ a f m]; simp [mvpoly_poly_eq_lem_1066]) z z0)
      have := sub_eq_zero.2 ((k 2 two_ne_zero).trans (k 2⁻¹ (inv_ne_zero two_ne_zero)).symm)
      rwa [← sub_mul, ← mul_sub, show deriv_coeff_abs_mem_lem _ 2 - deriv_coeff_abs_mem_lem _ 2⁻¹ = (3 / 2 : ℂ) • ad D'.L ℂ h' by simp only [deriv_coeff_abs_mem_lem, inv_inv]; module,
        mul_smul_comm, smul_mul_assoc, smul_eq_zero_iff_right (by norm_num)] at this
  have n1 : ad D'.L ℂ h' * coeff_deg_sum_mem_lem α = coeff_deg_sum_mem_lem α * (coeff_deg_sum_mem_lem β * ad D'.L ℂ h' * coeff_deg_sum_mem_lem α) := by
    have := congrArg (· * coeff_deg_sum_mem_lem α) (lin (1 - coeff_deg_sum_mem_lem α * coeff_deg_sum_mem_lem β) (coeff_deg_sum_mem_lem α * coeff_deg_sum_mem_lem β) 0 fun σ a f m => by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc _ _ (coeff_deg_sum_mem_lem α), (g σ a f m).1, ← Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_assoc _ (coeff_deg_sum_mem_lem β), e2]
      simp)
    simpa only [Matrix.mul_assoc, e2, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, Matrix.zero_mul, sub_eq_zero] using this
  obtain ⟨h, artin_galois_eq_lem_8148⟩ := matrix_linear_exists_of_matrix_lem_38 D₁.mem (δ := coeff_deg_sum_mem_lem β * ad D'.L ℂ h' * coeff_deg_sum_mem_lem α) fun x => by
    generalize coeff_deg_sum_mem_lem β * ad D'.L ℂ h' * coeff_deg_sum_mem_lem α = δ at n1
    have : coeff_deg_sum_mem_lem α * ad D₁.L ℂ (δ *ᵥ x) = coeff_deg_sum_mem_lem α * (δ * ad D₁.L ℂ x - ad D₁.L ℂ x * δ) := by
      rw [hα, mulVec_mulVec, ← n1, ← mulVec_mulVec, matrix_linear_eq_lem_4996, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, n1, ← hα,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, n1, ← hα, Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_assoc]
    simpa only [← Matrix.mul_assoc, e2, one_mul] using congrArg (coeff_deg_sum_mem_lem β * ·) this
  rw [artin_galois_eq_lem_8148] at n1
  have c := complex_analytic_eq_lem_252 _ h h' (matrix_exists_lem_186 α _ ▸ matrix_linear_eq_lem_1486 (connectedComponentIn_subset _ _ sumDef_200)) (matrix_exists_lem_186 α _ ▸ c') n1 fun b z => by
    refine (Submodule.span_le (p := LinearMap.ker (ad D'.L ℂ h').mulVecLin)).2 ?_ ((matrix_linear_mem_of_submodule_lem_112
      (U := D'.cen (LinearMap.range α.mulVecLin))).2 fun f => matrix_linear_iff_lem_1120.2 ?_)
    · rintro _ ⟨x, a, rfl⟩
      obtain ⟨d, B, -, d0, e, -⟩ := MatrixLinearNs806.core_arithmetic_exists_lem_586 x x
      have e' : (vecMulVec B 1).map (Int.cast : ℤ → ℚ) = (d : ℚ) • vecMulVec x (1 : IsPolynomialRingsEqPred490 D'.n ℚ) := Matrix.ext fun s t => by
        simpa [vecMulVec, submoduleDef_248] using congrFun e s
      have hB := matrix_linear_iff_lem_1038.1 (submodule_iff_lem_144 (e ▸ Submodule.smul_mem _ _ a : submoduleDef_248 B ∈ _)) (submoduleMatrixMatrixDef_2 α *ᵥ D₁.y₀)
        (submodule_matrix_iff_lem_6.1 (matrix_linear_iff_lem_1258.2 fun _ => LinearMap.mem_range_self _ _))
      have := lin 1 (coeff_deg_sum_mem_lem (vecMulVec x 1)) _ fun σ a f ⟨w, p, q⟩ => (congrArg (· * _) (one_mul _)).trans (abs_exists_lem_148 j (u := 1) (a := 1)
        ⟨d, _, _, d0, e', e', fun N MatrixLinearNs996 s t => by
          rw [Pi.one_apply, mul_one]
          simpa [Matrix.mul_apply, vecMulVec, mulVec, dotProduct] using sum_iff_lem_44 D' _ σ _ w p B hB N s MatrixLinearNs996⟩
        (fun _ s t => by simp [one_apply]) q)
      rw [one_mul] at this
      exact funext fun s => by simpa [Matrix.mul_apply, vecMulVec, mulVec, dotProduct] using congrFun₂ this s s
    rintro _ ⟨x, rfl⟩
    have := congrArg (· *ᵥ fun i => (x i : ℂ)) z
    simp only [← mulVec_mulVec, matrix_eq_lem_1910 b, zero_mulVec, neg_eq_zero] at this
    rw [show ad D'.L ℂ _ = coeff_deg_sum_mem_lem (ad D'.L ℚ (α *ᵥ x)) from Matrix.ext fun s t => by simp [ad, Matrix.sum_apply, mulVec, dotProduct]] at this
    exact funext fun s => by simpa [mulVec, dotProduct, ← Rat.smul_def] using congrArg f (congrFun this s)
  have z : ad D.L ℂ (core_arithmetic_le_lem_90 y - coeff_deg_sum_mem_lem φ *ᵥ core_arithmetic_le_lem_90 D₁.y₀) * coeff_deg_sum_mem_lem φ = 0 := by
    rw [matrix_linear_eq_lem_7996, Matrix.sub_mul, ← hφ, core_arithmetic_le_lem_90, core_arithmetic_le_lem_90, matrix_linear_eq_zero_lem_1314, matrix_linear_eq_zero_lem_1314, Matrix.smul_mul, Matrix.mul_smul,
      matrix_eq_lem_400, matrix_eq_lem_400, sub_eq_zero]
    refine congrArg _ (Matrix.ext fun s t => ?_)
    simpa [Matrix.mul_apply, mulVec, dotProduct, matrix_linear_prop_of_prime_lem_26, submoduleMatrixMatrixDef_2, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)] using
      congrArg Complex.ofReal (congrFun (matrix_linear_iff_lem_120.2.2 (Pi.single t 1) trivial).2 s)
  obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := log_card_sum_le_lem (φ := coeff_deg_sum_mem_lem φ) hφ z (by rw [add_sub_cancel]; exact matrix_linear_eq_lem_1486 (connectedComponentIn_subset _ _ hk.1)) c
  rw [add_sub_cancel] at complexAnalyticDef_128
  refine ⟨_, w.get, _, fun s => (abelianHeightsDef_260 _ (w.get_mem s)).imp_left ?_, rfl, fun A Q a q x x0 => ?_⟩
  · rintro ⟨v, e⟩
    rw [e, mulVec_eq_sum]
    exact sum_mem fun t _ => (op_smul_eq_smul (v t) ((coeff_deg_sum_mem_lem φ)ᵀ t)).symm ▸ Submodule.smul_mem _ (v t) (Submodule.subset_span
      ⟨_, submodule_iff_lem_144 (u1 ⟨Pi.single t 1, rfl⟩), funext fun r => by simp [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26]⟩)
  obtain ⟨B, rfl⟩ : ∃ B, A = φ * B := ⟨ψ * A, ext_iff_mulVec.2 fun v => by
    obtain ⟨v', e⟩ := core_arithmetic_eq_lem_20322 (a v)
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← e, mulVecLin_apply, mulVec_mulVec v' ψ, e1, one_mulVec]⟩
  obtain ⟨Q', e⟩ := mvpoly_poly_eq_lem_130 Q (coeff_deg_sum_mem_lem φ * coeff_deg_sum_mem_lem β) (coeff_deg_sum_mem_lem α * coeff_deg_sum_mem_lem B)
  have k : ∀ {X : CoreArithmeticNs1920 D'.n ℂ} {Y : CoreArithmeticNs1920 D₁.n ℂ}, X * coeff_deg_sum_mem_lem α = coeff_deg_sum_mem_lem α * Y → coeff_deg_sum_mem_lem φ * coeff_deg_sum_mem_lem β * X * (coeff_deg_sum_mem_lem α * coeff_deg_sum_mem_lem B) = coeff_deg_sum_mem_lem φ * Y * coeff_deg_sum_mem_lem B := fun h => by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc _ _ (coeff_deg_sum_mem_lem α), h, ← Matrix.mul_assoc, Matrix.mul_assoc _ (coeff_deg_sum_mem_lem β), e2, Matrix.mul_one]
  rw [List.ofFn_comp' w.get, List.ofFn_get, show 1 + _ + _ = deriv_coeff_abs_mem_lem (ad D.L ℂ (core_arithmetic_le_lem_90 y)) x by
    simp only [deriv_coeff_abs_mem_lem, PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem, PolynomialRingsNs280.pm, PolynomialRingsNs280.artinGaloisDef_152, core_arithmetic_le_lem_90, matrix_linear_eq_zero_lem_1314, _root_.smul_pow, neg_sq, Complex.I_sq]; module, ← matrix_eq_lem_1496 (complexAnalyticDef_38.2 _).symm,
    mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 complexAnalyticDef_38.1), complexAnalyticDef_128, matrix_eq_lem_2252, ← Matrix.mul_assoc,
    matrix_eq_lem_1496 (B := ad D₁.L ℂ h) (by rw [matrix_linear_eq_lem_7480, Matrix.add_mul, z, add_zero]; exact (hφ h).symm), ← k (matrix_eq_lem_1496 n1 x), ← e]
  refine hu Q' (fun σ b f m => ?_) x x0
  rw [e, k (g σ b f m).1, ← (g σ b f m).2, Matrix.mul_assoc, ← matrix_eq_lem_2252]
  exact q σ _ (fun z h => f z (sqrtNormIntegralDef (l1 h))) (((mvpoly_poly_eq_lem_1986 σ fun z h => f z (sqrtNormIntegralDef (l1 h))).1 _).2 rfl)

end PureShimura.ArtinGaloisNs3102.K
