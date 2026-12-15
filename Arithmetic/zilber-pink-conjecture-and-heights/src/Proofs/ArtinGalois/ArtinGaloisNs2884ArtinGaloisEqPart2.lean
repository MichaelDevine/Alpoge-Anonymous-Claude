import Proofs.MatrixLinear.ArtinGaloisNs2884CoeffIff68
import Proofs.MatrixLinear.MatrixLinearNs2232MatrixSumProd

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568.ArtinGaloisNs2884
open Matrix Finset CoreArithmeticNs1486 CoreArithmeticNs3164 CoreArithmeticNs3380 PureShimura.L NumberField
open E (AlgClosureLoc10)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
open W (coreArithmeticDef_224)
section
variable {D D₁ : PolynomialRingsNs280} {F : AlgClosureLoc10} {ε : CoreArithmeticNs1920 D.n ℂ} {q : ℕ} (b : MatrixLinearNs2072 D D₁ F ε q) {A : MatrixLinearNs1452 D₁.n}
theorem artin_galois_eq_lem_6236 {A₀ : CoreArithmeticNs1920 D.n ℂ} (h : b.J' * polynomial_rings_eq_of_matrix_lem_166 A.1 = A₀ * b.J') {l : CoreArithmeticInjNs2} (v : CoreArithmeticNs226 l) (σ : ℂ ≃+* ℂ) :
    b.J'.map σ * (convexMeasureDef_662 l A).1.map v.κ = A₀.map σ * b.J'.map σ := by
  rw [← Matrix.map_mul, ← h, Matrix.map_mul, matrix_eq_lem_348]
  exact congrArg _ (ext fun _ _ => map_ratCast v.κ _)
theorem matrix_linear_prop_lem_2056 {k : GL (Fin D.n) ℂ} (h : b.CoreArithmeticNs3786 A k.1) : b.J' * polynomial_rings_eq_of_matrix_lem_166 A⁻¹.1 = k⁻¹.1 * b.J' :=
  matrix_linear_eq_lem_2540 (X := GeneralLinearGroup.map (Rat.castHom ℂ) A) h.2
theorem matrix_prime_eq_lem_4 {n : ℕ} (A : CoreArithmeticNs1920 n ℂ) (σ : ℂ ≃+* ℂ) : (A - 1).map σ = A.map σ - 1 := by
  rw [Matrix.map_sub _ (map_sub σ), Matrix.map_one _ (map_zero σ) (map_one σ)]
theorem polynomial_rings_le_lem_1166 (pl : IsFinrankLogPrimeExistsPred) {k : GL (Fin D.n) ℂ} (h : b.CoreArithmeticNs3786 A k.1) {l : CoreArithmeticInjNs2} (v : CoreArithmeticNs226 l) {r R : ℝ} (abelianHeightsDef_526 : 0 ≤ r)
    (a : ∀ σ : ℂ ≃+* ℂ, MatrixLinearNs2280 v.toVal r ((k.1 - 1).map σ) ∧ MatrixLinearNs2280 v.toVal r ((k⁻¹.1 - 1).map σ))
    (e : (v.ν q)⁻¹ * (r * (v.ν q)⁻¹) ≤ R) (ArtinGaloisNs1956 : 1 ≤ R) : AbelianHeightsNs314 (polynomialRingsDef_1212 l) R (convexMeasureDef_662 l A) :=
  artin_galois_le_lem_50 ⟨val_mem_lem b pl v abelianHeightsDef_526 fun σ => ⟨_, artin_galois_eq_lem_6236 b h.2 v σ, matrix_prime_eq_lem_4 _ σ ▸ (a σ).1⟩,
    val_mem_lem b pl v abelianHeightsDef_526 fun σ => ⟨_, artin_galois_eq_lem_6236 b (matrix_linear_prop_lem_2056 b h) v σ, matrix_prime_eq_lem_4 _ σ ▸ (a σ).2⟩⟩ (max_le e ArtinGaloisNs1956)
theorem submodule_eq_lem_266 (card_eq_lem_106 : IsCoprimeNormIffPred) (e : ε ∈ cen D.L ℂ) {k : GL (Fin D.n) ℂ} (g : k ∈ G D.L ℂ) (h : b.CoreArithmeticNs3786 A k.1) {𝔱 : MatrixLinearNs1520 D.n} {x : IsPolynomialRingsEqPred490 D.n ℝ}
    (a : D.ConvexMeasureNs1540 𝔱 x) (f : ∀ s ∈ core_arithmetic_le_lem 𝔱, k.1 *ᵥ s = s) : A ∈ Q D₁ ∧ coreArithmeticDef_224 A.1 (coreArithmeticDef_224 (matrixMatrixDef_208 ℚ b.ι) x) = coreArithmeticDef_224 (matrixMatrixDef_208 ℚ b.ι) x := by
  have : coreArithmeticDef_224 A.1 (coreArithmeticDef_224 (matrixMatrixDef_208 ℚ b.ι) x) = coreArithmeticDef_224 (matrixMatrixDef_208 ℚ b.ι) x := by
    change submoduleMatrixMatrixDef_2 _ *ᵥ submoduleMatrixMatrixDef_2 _ *ᵥ _ = submoduleMatrixMatrixDef_2 _ *ᵥ _
    rw [mulVec_mulVec, ← matrix_eq_lem_2850]
    refine MatrixLinearNs806.MatrixLinearNs2232.matrix_linear_mem_of_matrix_lem_70 (fun s m => ?_) x a.2.2
    have := matrix_eq_lem_2036 b (A := A.1 * matrixMatrixDef_208 ℚ b.ι * replicateCol Unit s) (B := matrixMatrixDef_208 ℚ b.ι * replicateCol Unit s) (by
      rw [matrix_eq_lem_2202, matrix_eq_lem_2202, matrix_eq_lem_2202, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.2, Matrix.mul_assoc k.1, matrix_linear_eq_lem_7056,
        ← submodule_exists_lem_18.1 g.2 ε e, Matrix.mul_assoc]
      exact congrArg _ (ext fun i _ => congrFun (f (fun i => (s i : ℂ)) (Submodule.subset_span ⟨s, m, funext fun _ =>
        Complex.ofReal_ratCast _⟩)) i))
    rw [matrix_eq_lem_1592, matrix_eq_lem_1592]
    exact congrArg matrix_linear_prop_of_prime_lem_26 (funext fun i => congrFun₂ this i ())
  exact ⟨((card_eq_lem_106 D₁).1 A h.1).2.2 ⟨_, b.complexAnalyticDef_134.2.2.1.2.2.2.1 x a.1, this.symm ▸ b.complexAnalyticDef_134.2.2.1.2.2.2.1 x a.1⟩, this⟩
end
theorem matrix_linear_le_lem_374 {n : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} [Field K] {k : GL (Fin n) K} (g : k ∈ G L K) {a : IsPolynomialRingsEqPred490 n K} (h : k.1 *ᵥ a = a) :
    k.1 * ad L K a = ad L K a * k.1 := by
  have : MatrixLinearNs2814 L k.1 := g.1.1
  rw [this a, h]
theorem matrix_sum_eq_lem_132 {n : ℕ} {L : MatrixMatrixSumStruct n} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : IsPolynomialRingsEqPred490 n R) :
    ad L S (f ∘ x) = (ad L R x).map f := ext fun i j => by simp [ad, Matrix.sum_apply]
theorem sum_eq_lem_322 {n : ℕ} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : CoreArithmeticNs1920 n R) (x : IsPolynomialRingsEqPred490 n R) :
    A.map f *ᵥ (f ∘ x) = f ∘ (A *ᵥ x) := funext fun i => (f.map_mulVec A x i).symm
theorem norm_le_lem_358 {l : CoreArithmeticInjNs2} (v : CoreArithmeticNs226 l) (N : ℕ) : v.ν N = ‖(N : ℚ_[l])‖ := by rw [← v.nm, map_natCast v.κ]
theorem artin_galois_le_lem_1338 {x y m a : ℝ} (m0 : 0 < m) (a0 : 0 < a) (h : x ≤ 1) (k : m ≤ y * a) : x / y ≤ m⁻¹ * a := by
  have sumDef_200 : 0 < y := (mul_pos_iff_of_pos_right a0).1 (m0.trans_le k)
  rw [div_le_iff₀ sumDef_200, mul_assoc, le_inv_mul_iff₀ m0, mul_comm a]
  exact (mul_le_of_le_one_right m0.le h).trans k

set_option maxHeartbeats 800000 in
theorem artin_galois_eq_lem_1714 (cls : IsFinrankPrimeValExistsPred) (ex : IsMatrixExistsPred210) (card_eq_lem_106 : IsCoprimeNormIffPred) (pl : IsFinrankLogPrimeExistsPred) : normSumDef_14 := by
  intro c₁
  obtain ⟨cc, cls⟩ := cls (c₁ * c₁)
  refine ⟨(6 + 1 + 1) * cc + c₁ + 5, fun D D' D₁ i c q q₁ s τ b qq hn hF sp => ?_⟩
  have q0 := b.complexAnalyticDef_134.2.1
  have h_eq_hyp_9224 := s.det_le_lem_16.1.fa.2.2.1
  have ex := (ex _ _ _ _ _ b h_eq_hyp_9224).2.1
  have cm := ArtinGaloisNs2498.artin_galois_eq_lem_6168 s.IsMvpolyPolyCoeffNeZeroPred.1.pt.2.2 s.fl.1
  obtain ⟨_, idealDef_218, matrixLinearDef_724⟩ := s.fl.2.2.2.2.2.2
  obtain ⟨polyDef_88, hh⟩ := tor pl s.IsMvpolyPolyCoeffNeZeroPred.1 qq q0 τ.submoduleDef_184.mem.1 τ.submoduleDef_184.ty.sum_prop_of_coeff_lem.1
  obtain ⟨convexMeasureDef_464, hx⟩ := tor pl s.IsMvpolyPolyCoeffNeZeroPred.1 qq q0 τ.submoduleDef_184.mem.2.1 τ.submoduleDef_184.ty.sum_prop_of_coeff_lem.2.1
  obtain ⟨u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4⟩ := s.un
  obtain ⟨abelianHeightsDef_260, -, complexAnalyticDef_38, -, complexAnalyticDef_128, complexAnalyticDef_66, h_le_hyp_11112, -⟩ := s.det_le_lem_16.1.ww
  have u0 := left_ne_zero_of_mul_eq_one core_arithmetic_eq_lem_20322
  obtain ⟨co, f1, ⟨k₁, g1, e1, h_step_hyp_50370⟩, core_arithmetic_le_lem_4728, n1⟩ := hh _ u0
  obtain ⟨δ, h_eq_hyp_8010⟩ := ex k₁ g1 (e1 ▸ core_arithmetic_le_lem_4728.2 _ s.fl.1 s.fl.2.1 ((le_sup_left : s.L ≤ _) u1) core_arithmetic_eq_lem_20322)
  obtain ⟨w, zmodZmodDef_172⟩ := ex _ abelianHeightsDef_260 fun x y => have := s.fl.1.1; ArtinGaloisNs2498.artin_galois_mem_lem_222 fun σ a =>
    congrFun₂ (h_le_hyp_11112 σ (ext fun x y => a _ (s.fl.2.2.1 x y).2)) x y
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (i.p ^ q₁.factorization i.p * i.p' ^ q₁.factorization i.p') ^ 3 := ⟨_, rfl⟩
  obtain ⟨-, -, -, pp, h_step_hyp_18796, -, polynomialRingsDef_1072, -⟩ := s.hy
  have CoreArithmeticNs3418 : 0 < Q := hQ ▸ pow_pos (mul_pos (pow_pos pp.pos _) (pow_pos h_step_hyp_18796.pos _)) 3
  obtain ⟨π, m, matrixLinearDef_738, m0, hm, -, h_step_hyp_35446, h_step_hyp_25978⟩ := cls (s.L ⊔ i.F) Q τ.𝓛 τ.a τ.v ((IntermediateField.finrank_sup_le _ _).trans
    (Nat.mul_le_mul (by
      have := s.IsMvpolyPolyCoeffNeZeroPred.1.pt.2.2.1
      have := s.IsMvpolyPolyCoeffNeZeroPred.2.1.pt.2.2.1
      exact (IntermediateField.finrank_le_of_le_right le_sup_left).trans (s.IsMvpolyPolyCoeffNeZeroPred.2.2.trans (by omega))) hF)) CoreArithmeticNs3418 fun l artin_galois_le_lem_818 h =>
    (τ.pl l artin_galois_le_lem_818).1 (((Nat.Prime.dvd_mul l.2).1 (l.2.dvd_of_dvd_pow (hQ ▸ h))).elim
      (fun h => (l.2.dvd_of_dvd_pow h).mul_right _) fun h => (l.2.dvd_of_dvd_pow h).mul_left _)
  have mp : ∀ l : CoreArithmeticInjNs2, 0 < (τ.v l).ν m := fun l => (τ.v l).ν.pos (Nat.cast_ne_zero.2 m0.ne')
  have lp : ∀ (l : CoreArithmeticInjNs2) k, (1 : ℝ) ≤ l.1 ^ k := fun l k => one_le_pow₀ (sum_le_lem_8 l).le
  have h_eq_hyp_7588 : ∀ l σ, ¬ (l ∈ τ.𝓛 ∧ ∃ ρ, (τ.v l).ArtinGaloisNs78 ρ ∧ CoreArithmeticNs3388 (s.L ⊔ i.F) σ ρ) → (τ.v l).ν m ≤ (τ.v l).ν (σ π) * 1 := fun l σ h =>
    pow_zero (l.1 : ℝ) ▸ (h_step_hyp_25978 l σ 0 (Or.inr ⟨rfl, h⟩)).1
  have h_step_hyp_4332 : ∀ l (σ : ℂ ≃+* ℂ), (τ.v l).ν (σ π) ≤ 1 ∧ (τ.v l).ν m ≤ (τ.v l).ν (σ π) * l.1 ^ τ.a l := fun l σ => by
    by_cases h : l ∈ τ.𝓛 ∧ ∃ ρ, (τ.v l).ArtinGaloisNs78 ρ ∧ CoreArithmeticNs3388 (s.L ⊔ i.F) σ ρ
    · have := h_step_hyp_25978 l σ _ (Or.inl ⟨rfl, h⟩)
      exact ⟨(le_mul_of_one_le_right ((τ.v l).ν.nonneg _) (lp l _)).trans this.2, this.1⟩
    · exact ⟨by simpa using (h_step_hyp_25978 l σ 0 (Or.inr ⟨rfl, h⟩)).2, (h_eq_hyp_7588 l σ h).trans
        (mul_le_mul_of_nonneg_left (lp l _) ((τ.v l).ν.nonneg _))⟩
  have h_eq_hyp_8246 : π ≠ 0 := fun h => (mp ⟨2, Nat.prime_two⟩).not_ge (by simpa [h] using (h_step_hyp_4332 ⟨2, Nat.prime_two⟩ (.refl ℂ)).2)
  have h_step_hyp_4124 : π / star π ≠ 0 := div_ne_zero h_eq_hyp_8246 (star_ne_zero.2 h_eq_hyp_8246)
  obtain ⟨artinGaloisDef_132, f2, ⟨k₂, g2, e2, h_finrank_eq_hyp_16⟩, core_arithmetic_le_lem_2850, -⟩ := hx _ h_step_hyp_4124
  obtain ⟨t, complexAnalyticDef_140⟩ := ex k₂ g2 (e2 ▸ core_arithmetic_le_lem_2850.2 _ s.fl.1 s.fl.2.1 (div_mem matrixLinearDef_738 (cm.2.2 starRingAut π matrixLinearDef_738).1) (by
    rw [star_div₀, star_star, div_mul_div_cancel₀ (star_ne_zero.2 h_eq_hyp_8246), div_self h_eq_hyp_8246]))
  have IsCombinatoricsGraphLePred60 : ∀ (l : CoreArithmeticInjNs2) (σ : ℂ ≃+* ℂ) ζ r, ζ ≠ 0 → 0 ≤ r → (∀ k : ℤ, |k| ≤ (2 : ℕ) → (τ.v l).ν (σ ζ ^ k - 1) ≤ r) →
      MatrixLinearNs2280 (τ.v l).toVal (r * ((τ.v l).ν q₁)⁻¹) ((convexMeasureDef_464 ζ - 1).map σ) ∧ MatrixLinearNs2280 (τ.v l).toVal (r * ((τ.v l).ν q₁)⁻¹) ((convexMeasureDef_464 ζ⁻¹ - 1).map σ) :=
    fun l σ ζ r z abelianHeightsDef_526 h => ⟨(hx ζ z).2.2.2.2 _ σ r abelianHeightsDef_526 h, (hx _ (inv_ne_zero z)).2.2.2.2 _ σ r abelianHeightsDef_526 fun k a => by
      rw [map_inv₀, _root_.inv_zpow']; exact h _ (by rwa [abs_neg])⟩
  have h_step_hyp_9794 : ∀ (l : CoreArithmeticInjNs2) (σ : ℂ ≃+* ℂ) a, 1 ≤ a → (τ.v l).ν m ≤ (τ.v l).ν (σ π) * a → (τ.v l).ν m ≤ (τ.v l).ν (σ (star π)) * a →
      ∀ k : ℤ, |k| ≤ (2 : ℕ) → (τ.v l).ν (σ (π / star π) ^ k - 1) ≤ (((τ.v l).ν m)⁻¹ * a) ^ 2 := fun l σ a a1 h h' k =>
    abs_le_lem_2400 _ (one_le_mul_of_one_le_of_one_le (matrix_linear_le_lem_14 _ pl m0) a1) (by
      rw [map_div₀, map_div₀]; exact artin_galois_le_lem_1338 (mp l) (one_pos.trans_le a1) (h_step_hyp_4332 l σ).1 h') (by
      rw [map_div₀, inv_div, map_div₀]; exact artin_galois_le_lem_1338 (mp l) (one_pos.trans_le a1) (h_step_hyp_4332 l (starRingAut.trans σ)).1 h)
  have fin : ∀ (l : CoreArithmeticInjNs2) (a : ℝ), 1 ≤ a → let R := ‖((q₁ * m : ℕ) : ℚ_[l]) ^ ((6 + 1 + 1) * cc + c₁ + 5)‖⁻¹ * a ^ 2
      ((τ.v l).ν q₁)⁻¹ * ((((τ.v l).ν m)⁻¹ * a) ^ 2 * ((τ.v l).ν q₁)⁻¹ * ((τ.v l).ν q₁)⁻¹) ≤ R ∧ 1 ≤ R := fun l a a1 => by
    have mvpoly_poly_eq_lem_1986 := matrix_linear_le_lem_14 (τ.v l).toVal pl q0
    have polynomial_rings_eq_lem_4406 := matrix_linear_le_lem_14 (τ.v l).toVal pl m0
    have polynomial_rings_eq_lem_3516 := one_le_mul_of_one_le_of_one_le mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
    rw [norm_pow, ← inv_pow, ← norm_le_lem_358 (τ.v l), Nat.cast_mul, map_mul, mul_inv]
    generalize ((τ.v l).ν q₁)⁻¹ = x at *
    generalize ((τ.v l).ν m)⁻¹ = y at *
    refine ⟨le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ polynomial_rings_eq_lem_3516 (by omega : 3 ≤ _)) (sq_nonneg a)),
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ polynomial_rings_eq_lem_3516) (one_le_pow₀ a1)⟩
    exact (le_mul_of_one_le_right (by positivity) polynomial_rings_eq_lem_4406).trans_eq (by ring)
  have deriv_norm_integral_le_lem_2 : ∀ (A : MatrixLinearNs1452 D₁.n) (k : GL (Fin D.n) ℂ), b.CoreArithmeticNs3786 A k.1 → (∀ (v : Val ℂ) (σ : ℂ ≃+* ℂ), MatrixLinearNs2280 v ((v.ν q₁)⁻¹ ^ (c + 1)) ((k.1 - 1).map σ) ∧
      MatrixLinearNs2280 v ((v.ν q₁)⁻¹ ^ (c + 1)) ((k⁻¹.1 - 1).map σ)) → PolynomialRingsNs1684.CoreArithmeticNs3878 (q₁ ^ ((6 + 1 + 1) * cc + c₁ + 5)) A.1 := fun A k h a =>
    ((card_eq_lem_106 D₁).2.1 _ A (pow_pos q0 _)).1.1 fun l => by
      have mvpoly_poly_eq_lem_1986 := matrix_linear_le_lem_14 (τ.v l).toVal pl q0
      rw [Nat.cast_pow, norm_pow, ← inv_pow, ← norm_le_lem_358 (τ.v l)]
      exact polynomial_rings_le_lem_1166 b pl h (τ.v l) (by positivity) (a _) (by
        rw [← pow_succ, ← pow_succ']; exact pow_le_pow_right₀ mvpoly_poly_eq_lem_1986 (by omega)) (one_le_pow₀ mvpoly_poly_eq_lem_1986)
  have matrix_eq_lem_2652 : ∀ (A : MatrixLinearNs1452 D₁.n) (k : GL (Fin D.n) ℂ), k ∈ G D.L ℂ → b.CoreArithmeticNs3786 A k.1 → k.1 *ᵥ τ.x = τ.x → A.1 * t.1 = t.1 * A.1 :=
    fun A k g h f => matrix_eq_lem_2036 b (by
      rw [matrix_eq_lem_2202, matrix_eq_lem_2202, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.2, complexAnalyticDef_140.2, Matrix.mul_assoc, Matrix.mul_assoc, h.2, complexAnalyticDef_140.2,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, e2, matrix_linear_eq_lem_10580 τ.submoduleDef_184.ty.sum_prop_of_coeff_lem.2.1 artinGaloisDef_132 (matrix_linear_le_lem_374 g f)])
  have h_eq_hyp_5590 := submodule_eq_lem_266 b card_eq_lem_106 h_eq_hyp_9224 g1 h_eq_hyp_8010 s.IsMvpolyPolyCoeffNeZeroPred.1.pt.1 (e1 ▸ f1)
  have h_step_hyp_35734 := submodule_eq_lem_266 b card_eq_lem_106 h_eq_hyp_9224 abelianHeightsDef_260 zmodZmodDef_172 s.IsMvpolyPolyCoeffNeZeroPred.1.pt.1 fun a m => (complexAnalyticDef_38 a m).1
  refine ⟨δ, w, t, _, m, ?_, zmodZmodDef_172, h_eq_hyp_8010, e1 ▸ co, m0, hm.trans ((artin_galois_le_of_nat_deg_lem (a := 6 + 1 + 1) ?_ _).trans
    (Nat.pow_le_pow_right (by omega) (by omega))), ?_, ⟨(submodule_eq_lem_266 b card_eq_lem_106 h_eq_hyp_9224 g2 complexAnalyticDef_140 s.IsMvpolyPolyCoeffNeZeroPred.1.pt.1 (e2 ▸ f2)).1, submodule_exists_lem_18.2 ?_⟩, fun l => ?_⟩
  · rintro rfl
    have k := congrArg (· * b.J) h_eq_hyp_8010.2
    simp only [Units.val_one, matrix_sum_mem_lem_12, Matrix.mul_one, Matrix.mul_assoc, b.combinatoricsGraphDef_306.1, ← submodule_exists_lem_18.1 g1.2 _ h_eq_hyp_9224] at k
    refine τ.submoduleDef_184.ty.mem.2.2.2.2.1 (matrix_linear_eq_zero_lem_210 D.mem ?_)
    rw [← τ.submoduleDef_184.ty.mem.1, ← s.det_le_lem_16.1.fa.2.1, ← mulVec_mulVec, τ.submoduleDef_184.ty.mem.1, submodule_eq_zero_lem_22 h_eq_hyp_9224]
    refine matrix_linear_eq_of_matrix_abs_lem_2 τ.submoduleDef_184.ty.sum_prop_of_coeff_lem.1 fun j a y m => ?_
    have := congrArg (· *ᵥ y) k
    simp only [← mulVec_mulVec, e1, co j y m, mulVec_smul] at this
    rw [← mulVec_mulVec, coeff_iff_lem_68.1 m, mulVec_smul, zero_mulVec, smul_eq_zero, Int.cast_eq_zero, or_iff_not_imp_left]
    refine fun ideal_zmod_eventually_lem => (smul_eq_zero.1 (show (s.u ^ j - 1) • s.ε *ᵥ y = 0 by rw [sub_smul, one_smul, ← this, sub_self])).resolve_left
      (sub_ne_zero.2 fun e => u4 j.natAbs (Int.natAbs_pos.2 ideal_zmod_eventually_lem) (by have := abs_le.1 a; omega) ?_)
    rcases j.natAbs_eq with h | h <;> rw [h] at e
    · rwa [zpow_natCast] at e
    · rwa [_root_.zpow_neg, inv_eq_one, zpow_natCast] at e
  · rw [add_assoc]
    refine matrix_linear_le_lem_944 (by omega) ?_ (by have := Nat.le_of_dvd q0 qq; rw [pow_one]; omega)
    rw [hQ]
    exact artin_galois_le_of_nat_deg_lem (a := 2) (sq (q₁ + 2) ▸ Nat.mul_le_mul ((Nat.ordProj_le _ q0.ne').trans (by omega))
      ((Nat.ordProj_le _ q0.ne').trans (by omega))) 3
  · have ub : ∀ (v : Val ℂ) (σ : ℂ ≃+* ℂ), v.ν (σ s.u) ≤ (v.ν q₁)⁻¹ := fun v σ => matrix_linear_le_lem_1422 v pl q0 σ (by
      obtain ⟨k, rfl⟩ := qq
      rw [Nat.cast_mul, mul_right_comm]; exact wittMvpolyPolyDef_84.mul (isIntegral_natCast k))
    have IsFinrankHasSumSumExistsPred : ∀ (v : Val ℂ) (σ : ℂ ≃+* ℂ) (A : CoreArithmeticNs1920 D.n ℂ), PolynomialRingsNs1866 q A → MatrixLinearNs2280 v ((v.ν q₁)⁻¹ ^ (c + 1)) ((A - 1).map σ) := fun v σ A h => by
      rw [matrix_prime_eq_lem_4, sub_eq_add_neg]
      exact matrix_eq_lem_2668 ((matrix_linear_le_of_matrix_lem_40 v pl q0 σ (matrix_linear_mem_lem_1378 h qq)).add (matrix_eq_lem_1926 (matrix_eq_lem_2668 mvpoly_poly_matrix_le_lem_16 (matrix_linear_le_lem_14 v pl q0))))
        (le_self_pow₀ (matrix_linear_le_lem_14 v pl q0) (by omega))
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl)
    · refine ⟨h_eq_hyp_5590.1, deriv_norm_integral_le_lem_2 _ _ h_eq_hyp_8010 fun v σ => ?_, h_eq_hyp_5590.2⟩
      have p := pow_nonneg (inv_nonneg.2 (v.ν.nonneg q₁)) c
      have tensor_liouville_eq_lem_620 : v.ν (σ s.u)⁻¹ ≤ (v.ν q₁)⁻¹ := by rw [← map_inv₀ σ, ← eq_inv_of_mul_eq_one_right core_arithmetic_eq_lem_20322]; exact ub v (starRingAut.trans σ)
      rw [e1, h_step_hyp_50370, pow_succ]
      exact ⟨n1 v σ _ p fun k => abs_le_lem_2400 v (matrix_linear_le_lem_14 v pl q0) (ub v σ) tensor_liouville_eq_lem_620, (hh _ (inv_ne_zero u0)).2.2.2.2 v σ _ p fun k =>
        abs_le_lem_2400 v (matrix_linear_le_lem_14 v pl q0) (map_inv₀ σ s.u ▸ tensor_liouville_eq_lem_620) (by rw [map_inv₀ σ, inv_inv]; exact ub v σ)⟩
    · exact ⟨h_step_hyp_35734.1, deriv_norm_integral_le_lem_2 _ _ zmodZmodDef_172 fun v σ => ⟨IsFinrankHasSumSumExistsPred v σ _ complexAnalyticDef_128, IsFinrankHasSumSumExistsPred v σ _ complexAnalyticDef_66⟩, h_step_hyp_35734.2⟩
  · rintro _ (rfl | rfl)
    exacts [matrix_eq_lem_2652 _ _ g1 h_eq_hyp_8010 (e1 ▸ f1 _ τ.submoduleDef_184.mem.2.1), matrix_eq_lem_2652 _ _ abelianHeightsDef_260 zmodZmodDef_172 (complexAnalyticDef_38 _ τ.submoduleDef_184.mem.2.1).1]
  have tb : ∀ r R, 0 ≤ r → (∀ (σ : ℂ ≃+* ℂ) (k : ℤ), |k| ≤ (2 : ℕ) → (τ.v l).ν (σ (π / star π) ^ k - 1) ≤ r) →
      ((τ.v l).ν q₁)⁻¹ * (r * ((τ.v l).ν q₁)⁻¹ * ((τ.v l).ν q₁)⁻¹) ≤ R ∧ 1 ≤ R → AbelianHeightsNs314 (polynomialRingsDef_1212 l) R (convexMeasureDef_662 l t) := fun r R abelianHeightsDef_526 h k =>
    polynomial_rings_le_lem_1166 b pl complexAnalyticDef_140 (τ.v l) (mul_nonneg abelianHeightsDef_526 (inv_nonneg.2 ((τ.v l).ν.nonneg _))) (fun σ => e2 ▸ h_finrank_eq_hyp_16 ▸ IsCombinatoricsGraphLePred60 l σ _ r h_step_hyp_4124 abelianHeightsDef_526 (h σ)) k.1 k.2
  refine ⟨fun h => ?_, fun h => by
    simpa only [one_pow, mul_one] using tb _ _ (sq_nonneg _) (fun σ => h_step_hyp_9794 l σ 1 le_rfl (h_eq_hyp_7588 l σ fun k => h k.1)
      (h_eq_hyp_7588 l (starRingAut.trans σ) fun k => h k.1)) (fin l 1 le_rfl), fun artin_galois_le_lem_818 => ⟨pow_mul' (l.1 : ℝ) 2 _ ▸ tb _ _ (sq_nonneg _)
        (fun σ => h_step_hyp_9794 l σ _ (lp l _) (h_step_hyp_4332 l σ).2 (h_step_hyp_4332 l (starRingAut.trans σ)).2) (fin l _ (lp l _)), fun β t₀ d abs_exists_lem_148 => ?_⟩⟩
  · have matrix_linear_eq_lem_4104 := (τ.v l).ν.pos (Nat.cast_ne_zero.2 q0.ne')
    have mvpoly_poly_eq_lem_1986 : (τ.v l).ν q₁ ^ 3 < 1 := pow_lt_one₀ matrix_linear_eq_lem_4104.le (by
      rw [norm_le_lem_358, norm_integral_eq_of_measurable_lem l q0]
      exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (sum_le_lem_8 l) (l.2.factorization_pos_of_dvd q0.ne' (h.trans (polynomialRingsDef_1072.trans qq))).ne')) three_ne_zero
    have polynomial_rings_eq_lem_4406 : ∀ σ : ℂ ≃+* ℂ, (τ.v l).ν (σ π - 1) ≤ (τ.v l).ν q₁ ^ 3 := fun σ => by
      have := (pl 2).2.1 (τ.v l).toVal _ (map_isIntegral_int σ h_step_hyp_35446)
      rw [map_div₀, map_div₀, map_natCast, map_sub, map_one, div_le_one ((τ.v l).ν.pos (Nat.cast_ne_zero.2 CoreArithmeticNs3418.ne'))] at this
      refine this.trans ?_
      rw [norm_le_lem_358, norm_le_lem_358, norm_integral_eq_of_measurable_lem l q0, norm_integral_eq_of_measurable_lem l CoreArithmeticNs3418, inv_pow, ← pow_mul]
      refine inv_anti₀ (one_pos.trans_le (lp l _)) (pow_le_pow_right₀ (sum_le_lem_8 l).le ((l.2.pow_dvd_iff_le_factorization CoreArithmeticNs3418.ne').1 ?_))
      rw [hQ, pow_mul]
      refine pow_dvd_pow_of_dvd ?_ 3
      rcases (Nat.Prime.dvd_mul l.2).1 h with h | h
      · rw [(Nat.prime_dvd_prime_iff_eq l.2 pp).1 h]; exact dvd_mul_right _ _
      · rw [(Nat.prime_dvd_prime_iff_eq l.2 h_step_hyp_18796).1 h]; exact dvd_mul_left _ _
    have polynomial_rings_eq_lem_3516 : ∀ σ σ' : ℂ ≃+* ℂ, (τ.v l).ν (σ π / σ' π - 1) ≤ (τ.v l).ν q₁ ^ 3 := fun σ σ' => by
      have k := (τ.v l).sum_le_lem_288 (σ' π) (-(σ' π - 1))
      rw [(τ.v l).ν.map_neg, neg_sub, add_sub_cancel, map_one] at k
      replace k := (le_max_iff.1 k).resolve_right ((polynomial_rings_eq_lem_4406 σ').trans_lt mvpoly_poly_eq_lem_1986).not_ge
      rw [div_sub_one ((map_ne_zero σ').2 h_eq_hyp_8246), map_div₀, show σ π - σ' π = σ π - 1 + -(σ' π - 1) by ring]
      exact (div_le_self ((τ.v l).ν.nonneg _) k).trans (((τ.v l).sum_le_lem_288 _ _).trans
        (max_le (polynomial_rings_eq_lem_4406 σ) (((τ.v l).ν.map_neg _).trans_le (polynomial_rings_eq_lem_4406 σ'))))
    exact tb _ _ (by positivity) (fun σ k _ => abs_le_lem_2462 _ mvpoly_poly_eq_lem_1986.le (by rw [map_div₀]; exact polynomial_rings_eq_lem_3516 σ (starRingAut.trans σ)) (by
      rw [map_div₀, inv_div]; exact polynomial_rings_eq_lem_3516 (starRingAut.trans σ) σ) k) ⟨by field_simp; rfl, le_rfl⟩
  have key : ∀ σ : ℂ ≃+* ℂ, ∃ (ρ : ℂ ≃+* ℂ) (ζ : ℂ), ζ ≠ 0 ∧ b.J'.map σ * (mvpoly_poly_eq_zero_of_prime_val_lem (τ.v l) (d.t₀⁻¹ * convexMeasureDef_662 l t)).1 = (convexMeasureDef_464 ζ).map ρ * b.J'.map σ ∧
      ∀ k : ℤ, |k| ≤ (2 : ℕ) → (τ.v l).ν (ρ ζ ^ k - 1) ≤ (((τ.v l).ν m)⁻¹ * 1) ^ 2 := fun σ => by
    have h_step_hyp_61070 : ∀ σ : ℂ ≃+* ℂ, b.J'.map σ * (mvpoly_poly_eq_zero_of_prime_val_lem (τ.v l) (convexMeasureDef_662 l t)).1 = k₂.1.map σ * b.J'.map σ := artin_galois_eq_lem_6236 b complexAnalyticDef_140.2 (τ.v l)
    rw [map_mul, map_inv, Units.val_mul, ← Matrix.mul_assoc]
    by_cases h : ∃ ρ, (τ.v l).ArtinGaloisNs78 ρ ∧ CoreArithmeticNs3388 i.F σ ρ
    · obtain ⟨ρ, supp_coeff_eq_lem_16, complex_analytic_eq_lem_432⟩ := h
      have convexMeasureDef_642 : (l.1 : ℂ) ^ τ.a l ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 l.2.ne_zero)
      obtain ⟨cl, -, ⟨k₃, -, matrix_linear_eq_lem_9940, h_sum_hyp_146⟩, -⟩ := hx _ convexMeasureDef_642
      have MatrixLinearNs2180 : b.J' * (mvpoly_poly_eq_zero_of_prime_val_lem (τ.v l) d.t₀).1 = k₃.1 * b.J' := IsMatrixLinearLePred76 fun j => by
        have := matrix_linear_eq_of_abs_lem_14 d.ty.1.sum_prop_of_coeff_lem.2.1
          (f := (b.J' * d.t₀.1.map (τ.v l).κ).mulVecLin.toAddMonoidHom.comp ((τ.v l).κ.toAddMonoidHom.compLeft _))
          (g := (k₃.1 * b.J').mulVecLin.toAddMonoidHom.comp ((τ.v l).κ.toAddMonoidHom.compLeft _)) (fun i _ y m => by
            change _ *ᵥ ((τ.v l).κ ∘ y) = _ *ᵥ ((τ.v l).κ ∘ y)
            rw [← mulVec_mulVec, ← mulVec_mulVec, matrix_linear_eq_lem_9940, cl i _ (coeff_iff_lem_68.2 (by
              rw [← abs_exists_lem_148.on.2.2.2, mulVec_mulVec, ← matrix_linear_eq_lem_5532 b h_eq_hyp_9224, ← mulVec_mulVec, matrix_sum_eq_lem_132, sum_eq_lem_322, coeff_iff_lem_68.1 m, ← mulVec_smul]
              exact congrArg _ (funext fun _ => by simp))), sum_eq_lem_322, d.tt.2.2 i y m, ← mulVec_smul]
            exact congrArg _ (funext fun _ => by simp [_root_.zpow_mul])) (Pi.single j 1)
        rwa [show (Pi.single j 1 : _ → ℂ) = (τ.v l).κ ∘ Pi.single j 1 from funext fun k => by
          simp [Pi.single_apply, apply_ite (τ.v l).κ]]
      have z0 := mul_ne_zero (inv_ne_zero convexMeasureDef_642) h_step_hyp_4124
      have o := h_eq_hyp_7588 l starRingAut fun ⟨_, ρ, supp_coeff_eq_lem_16, complex_analytic_eq_lem_432⟩ => by
        obtain ⟨a, ha, a0⟩ := s.IsMvpolyPolyCoeffNeZeroPred.1.pt.2.2.2.1
        exact a0 (Complex.conj_eq_iff_im.1 ((complex_analytic_eq_lem_432 a ((le_sup_left : s.L ≤ _) ha)).trans (sp l artin_galois_le_lem_818 ρ supp_coeff_eq_lem_16 (fun z hz =>
          (complex_analytic_eq_lem_432 z ((le_sup_right : i.F ≤ _) hz)).symm.trans (s.fl.1.2 z hz ρ).2) a ha)))
      have o' := h_step_hyp_25978 l (.refl ℂ) _ (Or.inl ⟨rfl, artin_galois_le_lem_818, .refl ℂ, fun _ => rfl, fun _ _ => rfl⟩)
      have e : (τ.v l).ν (((l.1 : ℂ) ^ τ.a l)⁻¹ * (π / star π)) = (τ.v l).ν π * l.1 ^ τ.a l / (τ.v l).ν (star π) := by
        rw [map_mul, map_inv₀, map_pow, map_div₀, norm_le_lem_358, Padic.norm_p, inv_pow, inv_inv]; ring
      refine ⟨ρ, _, z0, ?_, fun k => abs_le_lem_2400 _ (by simpa using matrix_linear_le_lem_14 _ pl m0) (by
        rw [(τ.v l).iso ρ supp_coeff_eq_lem_16, e]; exact artin_galois_le_lem_1338 (mp l) one_pos o'.2 o) (by
        rw [map_inv₀, (τ.v l).iso ρ supp_coeff_eq_lem_16, e, inv_div]; exact artin_galois_le_lem_1338 (mp l) one_pos (h_step_hyp_4332 l starRingAut).1 (o'.1.trans_eq (mul_one _).symm))⟩
      rw [show b.J'.map σ = b.J'.map ρ from ext fun x y => complex_analytic_eq_lem_432 _ (b.rat.2.1 x y), show (mvpoly_poly_eq_zero_of_prime_val_lem (τ.v l) d.t₀)⁻¹.1 =
        (mvpoly_poly_eq_zero_of_prime_val_lem (τ.v l) d.t₀)⁻¹.1.map ρ from ext fun _ _ => (supp_coeff_eq_lem_16 _).symm, ← Matrix.map_mul, matrix_linear_eq_lem_2540 MatrixLinearNs2180, Matrix.map_mul, Matrix.mul_assoc, h_step_hyp_61070,
        ← Matrix.mul_assoc, ← Matrix.map_mul, e2, h_sum_hyp_146, complex_analytic_eq_lem_226 τ.submoduleDef_184.ty.sum_prop_of_coeff_lem.2.1 (matrix_linear_eq_lem_6578 (hx _ (inv_ne_zero convexMeasureDef_642)).1 artinGaloisDef_132) (hx _ z0).1]
    · have k : (1 - d.e₁) * d.t₀.1 = 1 - d.e₁ := by
        rw [matrix_linear_eq_lem_10580 d.ty.1.sum_prop_of_coeff_lem.2.1 d.tt.2.2 (by rw [sub_mul, mul_sub, d.cut.1, one_mul, mul_one])]
        refine IsMatrixLinearLePred76 fun j => ?_
        rw [← mulVec_mulVec, d.tt.2.2 0 _ (coeff_iff_lem_68.2 (by
          rw [mulVec_mulVec, mul_sub, ← d.cut.1, ← submodule_eq_zero_lem_22 d.cut.1, d.cut.2.2.2.1, mul_one, sub_self, zero_mulVec, Int.cast_zero,
            zero_smul])), mul_zero, zpow_zero, one_smul]
      have MatrixLinearNs2180 : b.J'.map σ * (mvpoly_poly_eq_zero_of_prime_val_lem (τ.v l) d.t₀).1 = (1 : GL _ ℂ).1 * b.J'.map σ := by
        have := congrArg (b.J'.map σ * (τ.v l).κ.mapMatrix ·) k
        simp only [map_mul, map_sub, map_one, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, RingHom.mapMatrix_apply,
          (abs_exists_lem_148.off σ h).1, sub_zero] at this
        exact this.trans (Matrix.one_mul _).symm
      exact ⟨σ, _, h_step_hyp_4124, by rw [matrix_linear_eq_lem_2540 MatrixLinearNs2180, inv_one, Units.val_one, Matrix.one_mul, h_step_hyp_61070, e2], h_step_hyp_9794 l σ 1 le_rfl
        (h_eq_hyp_7588 l σ fun ⟨_, ρ, supp_coeff_eq_lem_16, complex_analytic_eq_lem_432⟩ => h ⟨ρ, supp_coeff_eq_lem_16, fun z hz => complex_analytic_eq_lem_432 z ((le_sup_right : i.F ≤ _) hz)⟩)
        (h_eq_hyp_7588 l (starRingAut.trans σ) fun ⟨_, ρ, supp_coeff_eq_lem_16, complex_analytic_eq_lem_432⟩ => h ⟨ρ, supp_coeff_eq_lem_16, fun z hz =>
          (congrArg σ (s.fl.1.2 z hz ρ).2).symm.trans (complex_analytic_eq_lem_432 z ((le_sup_right : i.F ≤ _) hz))⟩)⟩
  have abelianHeightsDef_526 := mul_nonneg (sq_nonneg (((τ.v l).ν m)⁻¹ * 1)) (inv_nonneg.2 ((τ.v l).ν.nonneg q₁))
  refine artin_galois_le_lem_50 ⟨val_mem_lem b pl (τ.v l) abelianHeightsDef_526 fun σ => ?_, val_mem_lem b pl (τ.v l) abelianHeightsDef_526 fun σ => ?_⟩
    ((max_le (fin l 1 le_rfl).1 (fin l 1 le_rfl).2).trans_eq (by rw [one_pow, mul_one])) <;> obtain ⟨ρ, ζ, z0, e, h⟩ := key σ
  · exact ⟨_, e, matrix_prime_eq_lem_4 _ ρ ▸ (IsCombinatoricsGraphLePred60 l ρ ζ _ z0 (sq_nonneg _) h).1⟩
  · obtain ⟨-, -, ⟨k₄, -, matrix_linear_eq_lem_662, h_eq_hyp_4658⟩, -⟩ := hx _ z0
    exact ⟨k₄⁻¹.1.map ρ, matrix_linear_eq_lem_2540 (Y := GeneralLinearGroup.map ρ.toRingHom k₄) (e.trans (by rw [← matrix_linear_eq_lem_662]; rfl)),
      matrix_prime_eq_lem_4 _ ρ ▸ h_eq_hyp_4658 ▸ (IsCombinatoricsGraphLePred60 l ρ ζ _ z0 (sq_nonneg _) h).2⟩

end PureShimura.CoreArithmeticNs2568.ArtinGaloisNs2884
