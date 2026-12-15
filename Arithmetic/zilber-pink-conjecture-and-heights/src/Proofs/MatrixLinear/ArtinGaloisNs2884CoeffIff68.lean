import Proofs.CoreArithmetic.CoreArithmeticNs3380MatrixEq2668
import Proofs.ArtinGalois.ArtinGaloisNs2498ArtinGaloisMem

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568.ArtinGaloisNs2884
open Matrix Finset CoreArithmeticNs3164 CoreArithmeticNs3380 PureShimura.L
open E (AlgClosureLoc10)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
section
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} [Field K] {a y : IsPolynomialRingsEqPred490 n K} {c : ℕ} {i : ℤ}
theorem coeff_iff_lem_68 : y ∈ wt L a i ↔ ad L K a *ᵥ y = (i : K) • y := Module.End.mem_eigenspace_iff
theorem matrix_linear_eq_of_abs_lem_14 (z : MatrixLinearNs2588 L c a) {M : Type} [AddCommGroup M] {f g : IsPolynomialRingsEqPred490 n K →+ M}
    (h : ∀ i : ℤ, |i| ≤ c → ∀ y ∈ wt L a i, f y = g y) (y : IsPolynomialRingsEqPred490 n K) : f y = g y := by
  have m : y ∈ ⨆ i : Set.Icc (-c : ℤ) c, wt L a i := by rw [iSup_subtype]; exact z.ge trivial
  exact Submodule.iSup_induction _ (motive := fun y => f y = g y) m (fun i => h i (abs_le.2 i.2)) (by simp)
    fun x y p q => by rw [map_add, map_add, p, q]
theorem IsMatrixLinearLePred76 {m : ℕ} {A B : Matrix (Fin m) (Fin n) K} (h : ∀ j, A *ᵥ Pi.single j 1 = B *ᵥ Pi.single j 1) : A = B :=
  ext fun i j => by simpa using congrFun (h j) i
theorem matrix_linear_eq_of_matrix_abs_lem_2 (z : MatrixLinearNs2588 L c a) {m : ℕ} {A B : Matrix (Fin m) (Fin n) K} (h : ∀ i : ℤ, |i| ≤ c → ∀ y ∈ wt L a i, A *ᵥ y = B *ᵥ y) :
    A = B := IsMatrixLinearLePred76 fun _ => matrix_linear_eq_of_abs_lem_14 z (f := A.mulVecLin.toAddMonoidHom) (g := B.mulVecLin.toAddMonoidHom) h _
theorem matrix_linear_mem_lem_306 {A : CoreArithmeticNs1920 n K} (h : A * ad L K a = ad L K a * A) (m : y ∈ wt L a i) : A *ᵥ y ∈ wt L a i := coeff_iff_lem_68.2 (by
  rw [mulVec_mulVec, ← h, ← mulVec_mulVec, coeff_iff_lem_68.1 m, mulVec_smul])
theorem matrix_linear_eq_lem_10580 (z : MatrixLinearNs2588 L c a) {g A : CoreArithmeticNs1920 n K} {f : ℤ → K} (k : ∀ i, ∀ y ∈ wt L a i, g *ᵥ y = f i • y)
    (h : A * ad L K a = ad L K a * A) : A * g = g * A := matrix_linear_eq_of_matrix_abs_lem_2 z fun i _ y m => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, k i y m, k i _ (matrix_linear_mem_lem_306 h m), mulVec_smul]
theorem submodule_eq_zero_lem_22 {e : CoreArithmeticNs1920 n K} (h : e ∈ cen L K) (a : IsPolynomialRingsEqPred490 n K) : ad L K (e *ᵥ a) = e * ad L K a := IsMatrixLinearLePred76 fun j => by
  rw [matrix_eq_lem_1910, mulVec_mulVec, ← h, ← mulVec_mulVec, matrix_eq_lem_1910, mulVec_neg, neg_neg, mulVec_mulVec]
variable {T : Submodule K (IsPolynomialRingsEqPred490 n K)} (R : MatrixLinearNs932 L T)
theorem sum_eq_lem_2046 (h : a ∈ T) (y : IsPolynomialRingsEqPred490 n K) : ad L K a *ᵥ y = ∑ j, R.α j a • R.π j *ᵥ y := by
  have := (R.norm_le_of_matrix_abs_lem_2 a h).1 _ (R.dec y).1
  rw [mulVec_sub, sub_eq_zero, mulVec_sum] at this
  refine this.trans (sum_congr rfl fun j _ => ?_)
  obtain ⟨t, e⟩ := Submodule.mem_span_singleton.1 ((R.dec y).2 j)
  rw [← e, mulVec_smul, ((R.norm_le_of_matrix_abs_lem_2 a h).2 j).1, smul_comm]
theorem matrix_linear_eq_zero_lem_442 (h : a ∈ T) (m : y ∈ wt L a i) (j : Fin R.m) : R.π j *ᵥ y = 0 ∨ R.α j a = i := by
  have := congrArg (R.π j *ᵥ ·) ((sum_eq_lem_2046 R h y).symm.trans (coeff_iff_lem_68.1 m))
  simp only [mulVec_sum, mulVec_smul] at this
  rw [sum_eq_single j (fun k _ d => ?_) (by simp)] at this
  · obtain ⟨t, e⟩ := Submodule.mem_span_singleton.1 ((R.dec y).2 j)
    rw [show R.π j *ᵥ R.π j *ᵥ y = R.π j *ᵥ y by rw [← e, mulVec_smul, (R.matrix_linear_iff_of_submodule_lem_24 j).2.1], ← sub_eq_zero, ← sub_smul,
      smul_eq_zero, sub_eq_zero] at this
    exact this.symm
  · obtain ⟨t, e⟩ := Submodule.mem_span_singleton.1 ((R.dec y).2 k)
    rw [← e, mulVec_smul, (R.matrix_linear_iff_of_submodule_lem_24 k).2.2.1 j d.symm, smul_zero, smul_zero]
theorem abs_le_lem_466 (h : a ∈ T) (z : MatrixLinearNs2588 L c a) (j : Fin R.m) : ∃ k : ℤ, |k| ≤ c ∧ R.α j a = k := by_contra fun d => (R.matrix_linear_iff_of_submodule_lem_24 j).1 (by
  rw [← (R.matrix_linear_iff_of_submodule_lem_24 j).2.1, matrix_linear_eq_of_matrix_abs_lem_2 z (B := 0) fun i b y m => ((matrix_linear_eq_zero_lem_442 R h m j).resolve_right fun e => d ⟨i, b, e⟩).trans
    (zero_mulVec _).symm, zero_mulVec])
end
section
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {a : IsPolynomialRingsEqPred490 n ℂ} {c : ℕ} {u u' : ℂ} {g g' : CoreArithmeticNs1920 n ℂ}
theorem matrix_linear_eq_lem_6578 (h : MatrixLinearNs44 L a u g) (h' : MatrixLinearNs44 L a u' g') : MatrixLinearNs44 L a (u * u') (g * g') := fun i y m => by
  rw [← mulVec_mulVec, h' i y m, mulVec_smul, h i y m, smul_smul, mul_zpow, mul_comm]
theorem complex_analytic_eq_lem_226 (z : MatrixLinearNs2588 L c a) (h : MatrixLinearNs44 L a u g) (h' : MatrixLinearNs44 L a u g') : g = g' := matrix_linear_eq_of_matrix_abs_lem_2 z fun i _ y m => (h i y m).trans (h' i y m).symm
theorem matrix_linear_eq_lem_9952 (z : MatrixLinearNs2588 L c a) (u0 : u ≠ 0) (h : MatrixLinearNs44 L a u g) : MatrixLinearNs2814 L g := fun x =>
  matrix_linear_eq_of_abs_lem_14 z (f := (AddMonoidHom.mulLeft g).comp (matrixDef_478 L ℂ).toAddMonoidHom)
    (g := (AddMonoidHom.mulRight g).comp (matrixDef_478 L ℂ ∘ₗ mulVecLin g).toAddMonoidHom) (fun i _ x m => matrix_linear_eq_of_matrix_abs_lem_2 z fun j _ y m' => by
      change (g * ad L ℂ x) *ᵥ y = (ad L ℂ (g *ᵥ x) * g) *ᵥ y
      rw [← mulVec_mulVec, ← mulVec_mulVec, h (i + j) _ (coeff_iff_lem_68.2 (by
        rw [matrix_linear_eq_lem_128, coeff_iff_lem_68.1 m, coeff_iff_lem_68.1 m', matrix_linear_eq_zero_lem_1314, smul_mulVec, mulVec_smul, Int.cast_add, add_smul])), h i x m, h j y m', matrix_linear_eq_zero_lem_1314,
        smul_mulVec, mulVec_smul, smul_smul, zpow_add₀ u0]) x
end
section
variable (v : Val ℂ) {r : ℝ} {u : ℂ}
theorem abs_le_lem_2400 (r1 : 1 ≤ r) (a : v.ν u ≤ r) (b : v.ν u⁻¹ ≤ r) {c : ℕ} {k : ℤ} (h : |k| ≤ c) : v.ν (u ^ k - 1) ≤ r ^ c := by
  refine (sub_eq_add_neg _ (1 : ℂ) ▸ v.sum_le_lem_288 _ _).trans (max_le ?_ (by simpa using one_le_pow₀ r1))
  obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [zpow_natCast, map_pow]
    exact (pow_le_pow_left₀ (v.ν.nonneg _) a _).trans (pow_le_pow_right₀ r1 (by simpa using h))
  · rw [← _root_.inv_zpow', zpow_natCast, map_pow]
    exact (pow_le_pow_left₀ (v.ν.nonneg _) b _).trans (pow_le_pow_right₀ r1 (by simpa using h))
theorem abs_le_lem_1284 (r1 : r ≤ 1) (a : v.ν (u - 1) ≤ r) (m : ℕ) : v.ν (u ^ m - 1) ≤ r := by
  induction m with
  | zero => simpa using (v.ν.nonneg _).trans a
  | succ m h =>
    rw [show u ^ (m + 1) - 1 = (u ^ m - 1) * (u - 1) + ((u ^ m - 1) + (u - 1)) by ring]
    exact (v.sum_le_lem_288 _ _).trans (max_le ((map_mul _ _ _).trans_le ((mul_le_of_le_one_right (v.ν.nonneg _) (a.trans r1)).trans h))
      ((v.sum_le_lem_288 _ _).trans (max_le h a)))
theorem abs_le_lem_2462 (r1 : r ≤ 1) (a : v.ν (u - 1) ≤ r) (b : v.ν (u⁻¹ - 1) ≤ r) (k : ℤ) : v.ν (u ^ k - 1) ≤ r := by
  obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
  · exact zpow_natCast u m ▸ abs_le_lem_1284 v r1 a m
  · rw [← _root_.inv_zpow', zpow_natCast]; exact abs_le_lem_1284 v r1 b m
variable (pl : IsFinrankLogPrimeExistsPred) {q : ℕ} (q0 : 0 < q) (σ : ℂ ≃+* ℂ)
include pl q0
theorem matrix_linear_le_lem_1422 (h : IsIntegral ℤ (q * u)) : v.ν (σ u) ≤ (v.ν q)⁻¹ := by
  have := (pl 2).2.1 v _ (map_isIntegral_int σ h)
  rw [map_mul, map_natCast, map_mul] at this
  exact (le_inv_mul_iff₀ (v.ν.pos (Nat.cast_ne_zero.2 q0.ne'))).2 this |>.trans_eq (mul_one _)
theorem matrix_linear_le_of_matrix_lem_40 {a b : Type} {A : Matrix a b ℂ} (h : PolynomialRingsNs1866 q A) : MatrixLinearNs2280 v (v.ν q)⁻¹ (A.map σ) := fun i j => matrix_linear_le_lem_1422 v pl q0 σ (h i j)
theorem matrix_linear_le_lem_14 : 1 ≤ (v.ν q)⁻¹ := by simpa using matrix_linear_le_lem_1422 v pl q0 (.refl ℂ) (u := 1) (by simpa using isIntegral_natCast q)
end
theorem tor (pl : IsFinrankLogPrimeExistsPred) {D : PolynomialRingsNs280} {x : IsPolynomialRingsEqPred490 D.n ℝ} {𝔱 : MatrixLinearNs1520 D.n} {δ : CoreArithmeticNs1920 D.n ℚ} {R : MatrixLinearNs932 D.L (core_arithmetic_le_lem 𝔱)} {L : AlgClosureLoc10} {q q₁ c : ℕ}
    (IsMvpolyPolyCoeffNeZeroPred : ArtinGaloisNs2632 x δ R L q) (d : q ∣ q₁) (q0 : 0 < q₁) {a : IsPolynomialRingsEqPred490 D.n ℂ} (h : a ∈ core_arithmetic_le_lem 𝔱)
    (z : MatrixLinearNs2588 D.L c a) : ∃ g : ℂ → CoreArithmeticNs1920 D.n ℂ, ∀ u, u ≠ 0 → MatrixLinearNs44 D.L a u (g u) ∧ (∀ s ∈ core_arithmetic_le_lem 𝔱, g u *ᵥ s = s) ∧
      (∃ k ∈ G D.L ℂ, k.1 = g u ∧ k⁻¹.1 = g u⁻¹) ∧ ((∃ k : _ → ℤ, g u = 1 + ∑ j, (u ^ k j - 1) • R.π j) ∧ ∀ F, SchemesCurvesNs116 F →
        (∀ z ∈ L, star z = z → z ∈ F) → u ∈ L ⊔ F → u * star u = 1 → IsMatrixMemPred6 F (g u)) ∧ ∀ (v : Val ℂ) (σ : ℂ ≃+* ℂ) r,
        0 ≤ r → (∀ k : ℤ, |k| ≤ c → v.ν (σ u ^ k - 1) ≤ r) → MatrixLinearNs2280 v (r * (v.ν q₁)⁻¹) ((g u - 1).map σ) := by
  choose k linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 using abs_le_lem_466 R h z
  have co : ∀ u, MatrixLinearNs44 D.L a u (1 + ∑ j, (u ^ k j - 1) • R.π j) := fun u i y m => by
    have e : ∀ f : ℤ → ℂ, ∑ j, f (k j) • R.π j *ᵥ y = f i • ∑ j, R.π j *ᵥ y := fun f => by
      rw [smul_sum]
      refine sum_congr rfl fun j _ => ?_
      rcases matrix_linear_eq_zero_lem_442 R h m j with e | e
      · rw [e, smul_zero, smul_zero]
      · rw [Int.cast_injective ((linear_recurrence_eq_lem_500 j).symm.trans e)]
    have e' := (coeff_iff_lem_68.1 m).symm.trans (sum_eq_lem_2046 R h y)
    simp only [linear_recurrence_eq_lem_500, e Int.cast] at e'
    simp only [add_mulVec, one_mulVec, sum_mulVec, smul_mulVec, e fun j => u ^ j - 1]
    rcases eq_or_ne i 0 with rfl | i0
    · simp
    · rw [← smul_right_injective _ (Int.cast_ne_zero.2 i0) e', sub_smul, one_smul, add_sub_cancel]
  refine ⟨_, fun u u0 => ⟨co u, fun s m => by simp [add_mulVec, sum_mulVec, smul_mulVec, fun j => (R.matrix_linear_iff_of_submodule_lem_24 j).2.2.2 s m], ?_,
    ⟨⟨k, rfl⟩, fun F t r m e i j => ArtinGaloisNs2498.artin_galois_mem_lem_210 IsMvpolyPolyCoeffNeZeroPred.pt.2.2 t r ?_ ?_⟩, fun v σ r abelianHeightsDef_526 b i j => ?_⟩⟩
  · have e := complex_analytic_eq_lem_226 z (matrix_linear_eq_lem_6578 (co u) (co u⁻¹)) (g' := 1) fun i y _ => by rw [mul_inv_cancel₀ u0, _root_.one_zpow, one_smul, one_mulVec]
    exact ⟨⟨_, _, e, mul_eq_one_comm.1 e⟩, ⟨⟨matrix_linear_eq_lem_9952 z u0 (co _), matrix_linear_eq_lem_9952 z (inv_ne_zero u0) (co _)⟩,
      submodule_exists_lem_18.2 fun w m => matrix_linear_eq_lem_10580 z (co u) (m a)⟩, rfl, rfl⟩
  · rw [Matrix.add_apply, Matrix.sum_apply, one_apply]
    exact add_mem (by split_ifs; exacts [one_mem _, zero_mem _]) (sum_mem fun l _ => mul_mem (sub_mem (zpow_mem m _) (one_mem _))
      ((le_sup_left : L ≤ _) ((IsMvpolyPolyCoeffNeZeroPred.pr l).2.2.1 i j)))
  · have inv : Function.Involutive R.matrix_linear_eq_lem_8260 := fun l => R.inj _ _ fun s m => by rw [((R.norm_le_of_matrix_abs_lem_2 s m).2 _).2, ((R.norm_le_of_matrix_abs_lem_2 s m).2 _).2, neg_neg]
    rw [Matrix.add_apply, Matrix.sum_apply, star_add, star_sum, ← inv.bijective.sum_comp fun l => ((u ^ k l - 1) • R.π l) i j]
    congr 1
    · rw [one_apply]; split_ifs <;> simp
    refine sum_congr rfl fun l _ => ?_
    rw [Matrix.smul_apply, Matrix.smul_apply, ← (IsMvpolyPolyCoeffNeZeroPred.pr l).2.2.2.2.1, show k (R.matrix_linear_eq_lem_8260 l) = -k l from Int.cast_injective (α := ℂ) (by
      rw [Int.cast_neg, ← linear_recurrence_eq_lem_500, ← linear_recurrence_eq_lem_500, ((R.norm_le_of_matrix_abs_lem_2 a h).2 _).2]), star_smul, star_sub, star_one, star_zpow₀,
      eq_inv_of_mul_eq_one_right e, _root_.inv_zpow', map_apply]
  · simp only [add_sub_cancel_left, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, map_sub,
      map_zpow₀, map_one]
    exact sum_le_lem_10 _ (mul_nonneg abelianHeightsDef_526 (inv_nonneg.2 (v.ν.nonneg _))) fun l _ => (map_mul _ _ _).trans_le
      (mul_le_mul (b _ (linear_recurrence_eq_lem_486 l)) (matrix_linear_le_of_matrix_lem_40 v pl q0 σ (matrix_linear_mem_lem_1378 (IsMvpolyPolyCoeffNeZeroPred.pr l).2.1 d) i j) (v.ν.nonneg _) abelianHeightsDef_526)
section
variable {D D₁ : PolynomialRingsNs280} {F : AlgClosureLoc10} {ε : CoreArithmeticNs1920 D.n ℂ} {q : ℕ} (b : MatrixLinearNs2072 D D₁ F ε q) {m : Type}
theorem matrix_eq_lem_348 {a b : Type} (A : Matrix a b ℚ) (σ : ℂ ≃+* ℂ) : (polynomial_rings_eq_of_matrix_lem_166 A).map σ = polynomial_rings_eq_of_matrix_lem_166 A := ext fun _ _ => map_ratCast σ _
theorem matrix_eq_lem_2202 {a b c : Type} [Fintype b] (A : Matrix a b ℚ) (B : Matrix b c ℚ) : polynomial_rings_eq_of_matrix_lem_166 (A * B) = polynomial_rings_eq_of_matrix_lem_166 A * polynomial_rings_eq_of_matrix_lem_166 B :=
  Matrix.map_mul (f := Rat.castHom ℂ)
theorem matrix_sum_mem_lem_12 {n : ℕ} : polynomial_rings_eq_of_matrix_lem_166 (1 : CoreArithmeticNs1920 n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem matrix_sum_mem_lem_24 (A : Matrix (Fin D₁.n) m ℂ) : A = ∑ σ ∈ b.s, b.J.map σ * (b.J'.map σ * A) := by
  simp only [← Matrix.mul_assoc, ← Matrix.map_mul]
  rw [← Matrix.sum_mul, b.rat.2.2.2.2.2, Matrix.one_mul]
theorem matrix_eq_lem_2036 {A B : Matrix (Fin D₁.n) m ℚ} (h : b.J' * polynomial_rings_eq_of_matrix_lem_166 A = b.J' * polynomial_rings_eq_of_matrix_lem_166 B) : A = B :=
  Matrix.map_injective (Rat.cast_injective (α := ℂ)) ((matrix_sum_mem_lem_24 b (polynomial_rings_eq_of_matrix_lem_166 A)).trans ((sum_congr rfl fun σ _ => by
    rw [← matrix_eq_lem_348 A σ, ← matrix_eq_lem_348 B σ, ← Matrix.map_mul, h, Matrix.map_mul]).trans (matrix_sum_mem_lem_24 b (polynomial_rings_eq_of_matrix_lem_166 B)).symm))
theorem matrix_linear_eq_lem_7056 : b.J' * polynomial_rings_eq_of_matrix_lem_166 (matrixMatrixDef_208 ℚ b.ι) = ε := by
  have := congrArg (b.J' * ·) b.combinatoricsGraphDef_306.2.2.2.1
  simp only [← Matrix.mul_assoc, b.combinatoricsGraphDef_306.1, b.combinatoricsGraphDef_306.2.2.1] at this
  exact (congrArg _ (ext fun _ _ => Rat.cast_intCast _)).trans this
theorem matrix_linear_eq_lem_5532 (e : ε ∈ cen D.L ℂ) (y : IsPolynomialRingsEqPred490 D₁.n ℂ) : b.J' * ad D₁.L ℂ y = ad D.L ℂ (b.J' *ᵥ y) * b.J' := by
  have := congrArg (b.J' * ·) ((submodule_eq_zero_lem_22 b.combinatoricsGraphDef_306.2.2.2.2.1 y).symm.trans ((congrArg _ (mulVec_mulVec _ _ _).symm).trans (b.combinatoricsGraphDef_306.2.2.2.2.2.2 _)))
  simp only [← Matrix.mul_assoc, b.combinatoricsGraphDef_306.1, b.combinatoricsGraphDef_306.2.2.1] at this
  rw [this, e, Matrix.mul_assoc, b.combinatoricsGraphDef_306.2.2.1]
theorem matrix_linear_eq_lem_2540 {X : GL (Fin D₁.n) ℂ} {Y : GL (Fin D.n) ℂ} {J : Matrix (Fin D.n) (Fin D₁.n) ℂ} (h : J * X.1 = Y.1 * J) :
    J * X⁻¹.1 = Y⁻¹.1 * J := by
  rw [← Matrix.one_mul (J * _), ← Y.inv_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Y.1, ← h, Matrix.mul_assoc, X.mul_inv, Matrix.mul_one]
theorem val_mem_lem (pl : IsFinrankLogPrimeExistsPred) {l : CoreArithmeticInjNs2} (v : CoreArithmeticNs226 l) {r : ℝ} (abelianHeightsDef_526 : 0 ≤ r) {X : CoreArithmeticNs1920 D₁.n ℚ_[l]} (h : ∀ σ : ℂ ≃+* ℂ, ∃ Y : CoreArithmeticNs1920 D.n ℂ,
    b.J'.map σ * X.map v.κ = Y * b.J'.map σ ∧ MatrixLinearNs2280 v.toVal r (Y - 1)) : MatrixLinearNs2280 (polynomialRingsDef_1212 l) (max ((v.ν q)⁻¹ * (r * (v.ν q)⁻¹)) 1) X := by
  have p := inv_nonneg.2 (v.ν.nonneg q)
  have : MatrixLinearNs2280 v.toVal ((v.ν q)⁻¹ * (r * (v.ν q)⁻¹)) (X.map v.κ - 1) := fun i j => by
    rw [matrix_sum_mem_lem_24 b (_ - 1), Matrix.sum_apply]
    refine sum_le_lem_10 _ (by positivity) fun σ _ => (matrix_linear_le_of_matrix_lem_40 _ pl b.complexAnalyticDef_134.2.1 σ b.rat.2.2.1).mul ?_ p (by positivity) i j
    obtain ⟨Y, e, k⟩ := h σ
    simpa only [Matrix.mul_sub, Matrix.sub_mul, e, Matrix.mul_one, Matrix.one_mul] using
      k.mul (matrix_linear_le_of_matrix_lem_40 _ pl b.complexAnalyticDef_134.2.1 σ b.rat.2.2.2.1) abelianHeightsDef_526 p
  exact fun i j => (v.nm _).ge.trans (by
    simpa using (matrix_eq_lem_2668 this (le_max_left _ _)).add (matrix_eq_lem_2668 mvpoly_poly_matrix_le_lem_16 (le_max_right _ _)) i j)
end
end PureShimura.CoreArithmeticNs2568.ArtinGaloisNs2884
