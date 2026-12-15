module
public import Proofs.WittSubspace.AbelianHeightsMvpolyPoly220
public import Proofs.WittSubspace.WittSubspaceNs510LogSuppLe

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 NumberField Height Module SharpForm
  WittSubspaceNs510

private theorem artin_galois_prop_of_mvpoly_poly_lem_286 {𝒞 : Cone} {d₀ d' g e b a a' k p₁ p₂ : ℕ} {a₀ : 𝒞.θ}
    {α : 𝒞.A} {complex_analytic_eq_lem_98 : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)}
    (h_mem_hyp_2074 : Ideal.span (complex_analytic_eq_lem_98 : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) = 𝒞.I)
    (hgp : IsMvpolyPolyIdealNeZeroPred14) (hsplit : IsPrimeEqPred2) (h_mem_hyp_2430 : IsWittPrimeEqPred2)
    (coreArithmeticDef_2274 : IsPrimeLePred94) (hnz : IsWittPrimeLePred)
    (hp₁ : ∀ (p : ℕ) [Fact p.Prime], p₁ < p →
      ∀ x : Fin d' → ArtinGaloisNs1088 p (𝒞.θ ⊕ 𝒞.η) (MatrixLinearNs370.AlgClosureLoc6 p), (∀ j, 𝒞.IsWittSubspacePropPred52 (x j)) →
        ∃ P : 𝒞.Φ → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) 𝒞.depth, 𝒞.IsPrimePropPred4 p g e b P ∧
          ∀ j, ∃ f, ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (x j) (P f) ≠ 0)
    (hp₂ : ∀ (p : ℕ) [Fact p.Prime], p₂ < p → a * b ≤ p →
      ∀ P : 𝒞.Φ → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) 𝒞.depth, 𝒞.IsPrimePropPred4 p g e b P →
        ∀ c : Bool, ∃ R, IsPrimePropPred34 (d₀ := d₀) (d' := d') p g a b a' a₀ c P R)
    (ζ : SharpForm 𝒞 d₀ d' → ℤ)
    (hζ : ∀ i, eval ζ (absDef_142 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0)
    (τ : SharpForm 𝒞 d₀ d' → ℝ) (τ₀ : ℝ) (hτ : ∀ l, absDef_4 true l → τ l = τ₀) (h_step_hyp_15398 : 0 ≤ τ₀)
    (hk₁ : p₁ ≤ k) (hk₂ : p₂ ≤ k) (hab : a * b ≤ k) (hka : a' + 2 ≤ k)
    (p : ℕ) [Fact p.Prime] (hkp : k < p)
    (hM : ¬ (p : ℤ) ∣ eval ζ (polyDerivProdDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)) :
    ∃ P R : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : SharpForm 𝒞 d₀ d' => 2),
      P ∈ IsSubmoduleAbsLePred p _ _ 1 k ∧ R ∈ IsSubmoduleAbsLePred p _ _ 1 k ∧ P ∈ IsSubmoduleAbsLePred p _ _ τ (a' * τ₀) ∧
      ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) ζ) P ≠ 0 ∧
      ∀ (S : Type) [Field S] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S] (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S),
        (∀ j, aeval x (IsMvpolyPolyPropPred68 (d₀ := d₀) (d' := d') complex_analytic_eq_lem_98 g e a a' j) = 0) →
        IsUnit ((aeval x (polyDerivProdDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
        ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x P = ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x (IsPolynomialRingsExistsPred102 p _ _ (X (norm_iff_lem 2)) * R) := by
  classical
  set x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') (MatrixLinearNs370.AlgClosureLoc6 p) := wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) ζ with hx
  have h_step_hyp_20072 : ∀ i, aeval x (absDef_142 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0 := by
    intro i
    rw [hx, witt_eq_of_mvpoly_poly_lem, hζ i, Int.cast_zero]
  have hunit : IsUnit ((aeval x (polyDerivProdDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) := by
    rw [hx, witt_eq_of_mvpoly_poly_lem, witt_coeff_eq_of_prime_lem_6, isUnit_iff_ne_zero]
    intro h
    exact hM ((CharP.intCast_eq_zero_iff (MatrixLinearNs370.AlgClosureLoc6 p) p _).mp h)
  have h_dvd_hyp_238 : (X (den true) : mvpolyPolyDef_678 𝒞 d₀ d') ∣
      polyDerivProdDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α := by
    unfold polyDerivProdDef
    exact ((((((dvd_mul_right _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _)
  have h_step_hyp_47480 : wittSubspaceDef_208 (detDef_34 (polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true) d'
      (aeval (mvpolyPolyDef_974 true) (𝒞.Δ α))) ∣ polyDerivProdDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α := by
    unfold polyDerivProdDef
    exact (dvd_mul_left _ _).mul_right _
  have hden : IsUnit ((x (den true)).coeff 0) := by
    have := coeff_prop_of_mvpoly_poly_lem_76 h_dvd_hyp_238 x hunit
    rwa [aeval_X] at this
  have hΔ := coeff_prop_of_mvpoly_poly_lem_76 h_step_hyp_47480 x hunit
  obtain ⟨ρ, hρ, -, -⟩ := hsplit 𝒞 d₀ d' a₀ α true p (MatrixLinearNs370.AlgClosureLoc6 p) x hunit
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ σ, ((polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (wittDef_36 x)).eval
      (ρ σ) = 0 := by
    intro σ
    rw [hρ, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ σ) (by simp)
  have hy : ∀ σ, 𝒞.IsWittSubspacePropPred52 (wittDef_32 true x (ρ σ)) := fun σ =>
    h_mem_hyp_2430 𝒞 d₀ d' g α p (MatrixLinearNs370.AlgClosureLoc6 p) x (ρ σ) (fun i => h_step_hyp_20072 (Sum.inl (true, i))) hden hΔ
      (witt_subspace_prop_of_mvpoly_poly_lem_138 σ)
  obtain ⟨P, h_step_hyp_61874, h_step_hyp_14566⟩ := hp₁ p (by omega) (fun σ => wittDef_32 true x (ρ σ)) hy
  have hab' : a * b ≤ p := by omega
  obtain ⟨R, hR⟩ := hp₂ p (by omega) hab' P h_step_hyp_61874 true
  obtain ⟨R', hR'⟩ := hp₂ p (by omega) hab' P h_step_hyp_61874 false
  have h_le_hyp_14476 : ((a' : ℝ) + 2) ≤ k := by exact_mod_cast hka
  refine ⟨R, IsPolynomialRingsExistsPred102 p _ _ (X (norm_iff_lem 4)) * IsPolynomialRingsExistsPred102 p _ _ (X (norm_iff_lem 3)) * R' +
    IsPolynomialRingsExistsPred102 p _ _ (X (norm_iff_lem 5)) * R, ?_, ?_, ?_, ?_, ?_⟩
  · exact witt_subspace_mem_lem_394 (by linarith) hR.1
  · have h4 := witt_subspace_mem_lem_518 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (norm_iff_lem 4 : SharpForm 𝒞 d₀ d')
    have h3 := witt_subspace_mem_lem_518 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (norm_iff_lem 3 : SharpForm 𝒞 d₀ d')
    have h5 := witt_subspace_mem_lem_518 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (norm_iff_lem 5 : SharpForm 𝒞 d₀ d')
    refine Submodule.add_mem _ ?_ ?_
    · exact witt_subspace_mem_lem_394 (by linarith)
        (WittSubspaceNs510.witt_subspace_mem_lem_190 (WittSubspaceNs510.witt_subspace_mem_lem_190 h4 h3) hR'.1)
    · exact witt_subspace_mem_lem_394 (by linarith) (WittSubspaceNs510.witt_subspace_mem_lem_190 h5 hR.1)
  · rw [mul_comm]
    exact witt_subspace_mem_lem_262 hR.1 hR.2.1 hτ h_step_hyp_15398
  · exact hnz 𝒞 d₀ d' g e b a a' a₀ α p hab' P h_step_hyp_61874 R hR x ρ h_step_hyp_20072 hunit hρ h_step_hyp_14566
  · intro S _ _ y hy' hUy
    have : CharP S p :=
      charP_of_injective_algebraMap (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) S).injective p
    have h_step_hyp_39478 : ∀ j, aeval y (absDef_142 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' j) = 0 :=
      ((hgp 𝒞 d₀ d' g e a a' a₀ α complex_analytic_eq_lem_98 h_mem_hyp_2074).2 p S y hUy).mpr hy'
    have h_eq_hyp_2952 := coreArithmeticDef_2274 𝒞 d₀ d' g e b a a' a₀ α p hab' P h_step_hyp_61874 R R' hR hR' S y h_step_hyp_39478 hUy
    have h1 := h_step_hyp_39478 (Sum.inr (Sum.inr 1))
    have h2 := h_step_hyp_39478 (Sum.inr (Sum.inr 2))
    simp only [absDef_142, absAbsDef_4, map_sub, map_mul, map_add, aeval_X, map_one] at h1 h2
    have h_eq_hyp_8490 : (y (norm_iff_lem 0)).coeff 0 = (y (norm_iff_lem 2)).coeff 0 * (y (norm_iff_lem 3)).coeff 0 := by
      rw [← WittVector.mul_coeff_zero, sub_eq_zero.mp h1]
    have h2' : (y (norm_iff_lem 4)).coeff 0 * (y (norm_iff_lem 1)).coeff 0 +
        (y (norm_iff_lem 5)).coeff 0 * (y (norm_iff_lem 2)).coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, ← WittVector.mul_coeff_zero, ← WittVector.add_coeff_zero,
        sub_eq_zero.mp h2, WittVector.one_coeff_zero]
    have h_coeff_sum_eq_hyp_2 : ((y (norm_iff_lem 4)).coeff 0) ^ p * ((y (norm_iff_lem 1)).coeff 0) ^ p +
        ((y (norm_iff_lem 5)).coeff 0) ^ p * ((y (norm_iff_lem 2)).coeff 0) ^ p = 1 := by
      rw [← mul_pow, ← mul_pow, ← add_pow_char, h2', one_pow]
    have h0p : ((y (norm_iff_lem 0)).coeff 0) ^ p =
        ((y (norm_iff_lem 2)).coeff 0) ^ p * ((y (norm_iff_lem 3)).coeff 0) ^ p := by
      rw [h_eq_hyp_8490, mul_pow]
    simp only [map_mul, map_add, coeff_eq_lem_564] at h_eq_hyp_2952 ⊢
    linear_combination (-(ev (MatrixLinearNs370.AlgClosureLoc6 p) _ y R)) * h_coeff_sum_eq_hyp_2 +
      ((y (norm_iff_lem 4)).coeff 0) ^ p * h_eq_hyp_2952 +
      ((y (norm_iff_lem 4)).coeff 0) ^ p * (ev (MatrixLinearNs370.AlgClosureLoc6 p) _ y R') * h0p

private structure ArtinGaloisNs2174 where
  val_fld_5572 : ℕ → ℕ
  coreArithmeticDef_538 : ℕ → ℕ → ℕ → ℕ → ℕ
  val_fld_4276 : ℕ → ℕ → ℕ
  val_fld_1010 : ℕ → ℕ → ℕ
  abs_eq_lem_156 : ℕ → ℕ → ℕ → ℕ
  matrixLinearDef_756 : ℕ → ℕ → ℕ
  val_fld_900 : ℕ → ℕ


private def ArtinGaloisNs2174.power_2 (K : ArtinGaloisNs2174) (n : ℕ) : ℕ := K.val_fld_5572 n + 1

private def ArtinGaloisNs2174.artinGaloisDef_1110 (K : ArtinGaloisNs2174) (N d n : ℕ) : ℕ :=
  K.val_fld_4276 (N + d) (K.power_2 n)

private def ArtinGaloisNs2174.artinGaloisDef_594 (K : ArtinGaloisNs2174) (N d n : ℕ) : ℕ :=
  K.coreArithmeticDef_538 (N + d) n (K.power_2 n) (K.artinGaloisDef_1110 N d n) + 1

private def ArtinGaloisNs2174.size (K : ArtinGaloisNs2174) (N d n : ℕ) : ℕ :=
  K.abs_eq_lem_156 (N + d) (K.power_2 n) (K.artinGaloisDef_1110 N d n)

private def ArtinGaloisNs2174.degree_2 (K : ArtinGaloisNs2174) (N d n : ℕ) : ℕ :=
  1 + K.power_2 n * N + K.artinGaloisDef_1110 N d n + 2 + N + K.val_fld_1010 (N + d) (K.power_2 n) + K.size N d n +
    K.size N d n * (K.size N d n + 1)

private def ArtinGaloisNs2174.artinGaloisDef_160 (K : ArtinGaloisNs2174) (N d n : ℕ) : ℕ :=
  K.degree_2 N d n + K.size N d n

private def ArtinGaloisNs2174.artinGaloisDef_472 (K : ArtinGaloisNs2174) (N d n : ℕ) : ℕ :=
  64 * K.artinGaloisDef_594 N d n * (n + 1) - 1

private def ArtinGaloisNs2174.artinGaloisDef_10 (K : ArtinGaloisNs2174) (N d n : ℕ) : ℕ :=
  K.matrixLinearDef_756 (K.artinGaloisDef_160 N d n) (K.artinGaloisDef_472 N d n) +
    4 * (n + 1) * K.artinGaloisDef_1110 N d n * K.artinGaloisDef_594 N d n + 1

private def ArtinGaloisNs2174.bound (K : ArtinGaloisNs2174) (N d n : ℕ) : ℕ :=
  K.coreArithmeticDef_538 (N + d) n (K.power_2 n) (K.artinGaloisDef_1110 N d n) +
    N * (N * K.artinGaloisDef_10 N d n + K.val_fld_900 N)

private theorem ArtinGaloisNs2174.computable_eq_lem_1238 (K : ArtinGaloisNs2174)
    (h₁ : Computable K.val_fld_5572)
    (hC : Computable (fun x : ℕ × ℕ × ℕ × ℕ => K.coreArithmeticDef_538 x.1 x.2.1 x.2.2.1 x.2.2.2))
    (ha : Computable₂ K.val_fld_4276) (hp : Computable₂ K.val_fld_1010)
    (hF : Computable (fun x : ℕ × ℕ × ℕ => K.abs_eq_lem_156 x.1 x.2.1 x.2.2))
    (matrix_eq_zero_lem_168 : Computable₂ K.matrixLinearDef_756) (hc : Computable K.val_fld_900) :
    Computable (fun x : ℕ × ℕ × ℕ => K.bound x.1 x.2.1 x.2.2) := by
  have add : Computable₂ ((· + ·) : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
  have mul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
  have sub : Computable₂ ((· - ·) : ℕ → ℕ → ℕ) := Primrec.nat_sub.to_comp
  have cN : Computable (fun x : ℕ × ℕ × ℕ => x.1) := Computable.fst
  have cd : Computable (fun x : ℕ × ℕ × ℕ => x.2.1) := Computable.fst.comp Computable.snd
  have cn : Computable (fun x : ℕ × ℕ × ℕ => x.2.2) := Computable.snd.comp Computable.snd
  have cc : ∀ c : ℕ, Computable (fun _ : ℕ × ℕ × ℕ => c) := fun c => Computable.const c
  have h_computable_hyp_6 : Computable (fun x : ℕ × ℕ × ℕ => x.1 + x.2.1) := add.comp cN cd
  have cpow : Computable (fun x : ℕ × ℕ × ℕ => K.power_2 x.2.2) := add.comp (h₁.comp cn) (cc 1)
  have polynomial_rings_eq_lem_5104 : Computable (fun x : ℕ × ℕ × ℕ => K.artinGaloisDef_1110 x.1 x.2.1 x.2.2) := ha.comp h_computable_hyp_6 cpow
  have mvpoly_poly_coeff_le_lem_92 : Computable (fun x : ℕ × ℕ × ℕ =>
      K.coreArithmeticDef_538 (x.1 + x.2.1) x.2.2 (K.power_2 x.2.2) (K.artinGaloisDef_1110 x.1 x.2.1 x.2.2)) :=
    hC.comp (h_computable_hyp_6.pair (cn.pair (cpow.pair polynomial_rings_eq_lem_5104)))
  have h_computable_hyp_80 : Computable (fun x : ℕ × ℕ × ℕ => K.artinGaloisDef_594 x.1 x.2.1 x.2.2) := add.comp mvpoly_poly_coeff_le_lem_92 (cc 1)
  have polynomial_rings_le_lem_448 : Computable (fun x : ℕ × ℕ × ℕ => K.size x.1 x.2.1 x.2.2) :=
    hF.comp (h_computable_hyp_6.pair (cpow.pair polynomial_rings_eq_lem_5104))
  have cp : Computable (fun x : ℕ × ℕ × ℕ => K.val_fld_1010 (x.1 + x.2.1) (K.power_2 x.2.2)) :=
    hp.comp h_computable_hyp_6 cpow
  have h_computable_hyp_62 : Computable (fun x : ℕ × ℕ × ℕ => K.degree_2 x.1 x.2.1 x.2.2) :=
    add.comp (add.comp (add.comp (add.comp (add.comp (add.comp (add.comp (cc 1)
      (mul.comp cpow cN)) polynomial_rings_eq_lem_5104) (cc 2)) cN) cp) polynomial_rings_le_lem_448) (mul.comp polynomial_rings_le_lem_448 (add.comp polynomial_rings_le_lem_448 (cc 1)))
  have cls : Computable (fun x : ℕ × ℕ × ℕ => K.artinGaloisDef_160 x.1 x.2.1 x.2.2) :=
    add.comp h_computable_hyp_62 polynomial_rings_le_lem_448
  have h_computable_hyp_2 : Computable (fun x : ℕ × ℕ × ℕ => K.artinGaloisDef_472 x.1 x.2.1 x.2.2) :=
    sub.comp (mul.comp (mul.comp (cc 64) h_computable_hyp_80) (add.comp cn (cc 1))) (cc 1)
  have complex_analytic_mem_lem_36 : Computable (fun x : ℕ × ℕ × ℕ => K.artinGaloisDef_10 x.1 x.2.1 x.2.2) :=
    add.comp (add.comp (matrix_eq_zero_lem_168.comp cls h_computable_hyp_2)
      (mul.comp (mul.comp (mul.comp (cc 4) (add.comp cn (cc 1))) polynomial_rings_eq_lem_5104) h_computable_hyp_80)) (cc 1)
  exact add.comp mvpoly_poly_coeff_le_lem_92 (mul.comp cN (add.comp (mul.comp cN complex_analytic_mem_lem_36) (hc.comp cN)))


private theorem artin_galois_not_lem_18 {c C' J n a J₀ l v : ℝ} (hC' : 0 < C')
    (h_lt_hyp_1466 : 0 ≤ J) (hn : 0 ≤ n) (ha : 1 ≤ a) (hJ₀ : 0 ≤ J₀)
    (h_eq_hyp_322 : v ≤ (c * ((l + C') / (16 * C' * (J + 1))) + 1 / (64 * C' * (n + 1))) *
      (16 * C' * (J + 1)))
    (h_eq_hyp_1620 : c * l + a * J / (2 * (n + 1)) ≤ v)
    (matrix_eq_zero_lem_168 : J₀ + 4 * (n + 1) * c * C' + 1 < J) : False := by
  have hq : 0 < n + 1 := by linarith
  have hJ1 : 0 < J + 1 := by linarith
  have e1 : (c * ((l + C') / (16 * C' * (J + 1))) + 1 / (64 * C' * (n + 1))) *
      (16 * C' * (J + 1)) = c * (l + C') + (J + 1) / (4 * (n + 1)) := by
    field_simp; ring
  rw [e1] at h_eq_hyp_322
  set w := J / (4 * (n + 1)) with hw
  have hA : a * J / (2 * (n + 1)) = 2 * a * w := by rw [hw]; field_simp; ring
  have hB : (J + 1) / (4 * (n + 1)) = w + 1 / (4 * (n + 1)) := by rw [hw]; ring
  rw [hA] at h_eq_hyp_1620
  rw [hB] at h_eq_hyp_322
  have hw0 : 0 ≤ w := div_nonneg h_lt_hyp_1466 (by positivity)
  have h_le_hyp_3960 : 2 * w ≤ 2 * a * w := by
    have := mul_le_mul_of_nonneg_right ha hw0
    linarith
  have h1 : w ≤ c * C' + 1 / (4 * (n + 1)) := by linarith
  have h_lt_hyp_1398 : J = 4 * (n + 1) * w := by rw [hw]; field_simp
  have hu : 4 * (n + 1) * (1 / (4 * (n + 1))) = 1 := by field_simp
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * (n + 1) by positivity)
  have h2 : J ≤ 4 * (n + 1) * (c * C') + 1 := by linarith
  linarith

private theorem artin_galois_prop_lem_1156 (K : ArtinGaloisNs2174)
    (hJ₀ : MvpolyPolyCoeffStruct48 K.matrixLinearDef_756)
    (hgp : IsMvpolyPolyIdealNeZeroPred14) (hF : IsMvpolyPolyCardLePred8 K.abs_eq_lem_156)
    (hsplit : IsPrimeEqPred2) (submodule_le_lem_172 : IsPrimeExistsPred178 K.val_fld_4276 K.val_fld_1010)
    (coreArithmeticDef_2274 : IsPrimeLePred94) (hnz : IsWittPrimeLePred)
    (h_mem_hyp_2430 : IsWittPrimeEqPred2) (core_arithmetic_eq_lem_3266 : IsFinrankEqZeroPred8 K.val_fld_5572 K.coreArithmeticDef_538)
    {𝒞 : Cone} {g e b N : ℕ} {p₀ : ℕ → ℕ} (hN : 𝒞.AbelianHeightsNs38 N) (hg : 0 < g) (h_le_hyp_7400 : g ≤ N)
    (heN : e ≤ N) (h_le_hyp_5800 : b ≤ N) (h_step_hyp_7254 : 𝒞.IsWeightedHomogPrimeTotDegExistsPred2 g e b p₀) {d n : ℕ} (hp₀ : p₀ d ≤ N)
    (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    (hd : finrank ℚ L' ≤ d) (t : 𝒞.θ → L) (y : 𝒞.η → L')
    (hadj : IntermediateField.adjoin L (Set.range y) = ⊤)
    (hrel : ∀ G ∈ 𝒞.I, aeval (𝒞.abelianHeightsDef_86 t y) G = 0) {α : 𝒞.A}
    (hα : aeval (𝒞.abelianHeightsDef_86 t y) (𝒞.Δ α) ≠ 0) {a₀ : 𝒞.θ} (ha₀ : t a₀ ≠ 0)
    (matrix_eq_zero_lem_168 : (K.artinGaloisDef_10 N d n : ℝ) < logHeight t / finrank ℚ L)
    (core_arithmetic_eq_lem_15176 : (e + 1 / (n + 1 : ℝ)) * (logHeight t / finrank ℚ L) +
             g * (Real.log |(discr L : ℝ)| / finrank ℚ L) +
             (K.coreArithmeticDef_538 (N + d) n (K.power_2 n) (K.artinGaloisDef_1110 N d n) : ℝ) <
      g * (logHeight (fun f => aeval (𝒞.abelianHeightsDef_86 t y) (𝒞.W f)) / finrank ℚ L')) : False := by
  classical
  have h_finrank_lt_hyp_10 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have h_finrank_lt_hyp_24 : 0 < finrank ℚ L' := Module.finrank_pos
  have h_finrank_le_hyp_30 : finrank ℚ L ≤ finrank ℚ L' :=
    LinearMap.finrank_le_finrank_of_injective
      (f := (algebraMap L L').toRatAlgHom.toLinearMap) (algebraMap L L').injective
  have h_lt_hyp_1466 : 0 ≤ logHeight t / finrank ℚ L := div_nonneg (logHeight_nonneg _) h_finrank_lt_hyp_10.le
  obtain ⟨complex_analytic_eq_lem_98, q, h_mem_hyp_2074, hcard, h_ideal_mem_hyp_38, -, hθ, hη, hΦ, -, hwt, hk₁, hW, hΔ, -⟩ := id hN
  have hN' : 𝒞.AbelianHeightsNs38 (N + d) := witt_subspace_prop_lem_428 hN (Nat.le_add_right _ _)
  obtain ⟨ζ, h_step_hyp_25356, h_step_hyp_6742, h_step_hyp_18788, h_step_hyp_15280, h_step_hyp_29496, h_step_hyp_15406⟩ :=
    core_arithmetic_eq_lem_3266 𝒞 (N + d) g e d n hN' hg (by omega) (by omega) (by omega) (K.power_2 n)
      (by unfold ArtinGaloisNs2174.power_2; omega) (finrank ℚ L) (finrank ℚ L') (K.artinGaloisDef_1110 N d n)
      a₀ α L L' rfl rfl hd t y hadj hrel hα ha₀ core_arithmetic_eq_lem_15176
  have log_height_finrank_log_le_lem_8 : IsMvpolyPolyPropPred88 (IsMvpolyPolyPropPred68 (d₀ := finrank ℚ L) (d' := finrank ℚ L') complex_analytic_eq_lem_98 g e
        (K.power_2 n) (K.artinGaloisDef_1110 N d n)) (K.size N d n) ∧
      (polyDerivProdDef (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α).totalDegree ≤
        K.size N d n ∧
      ∀ m, |(polyDerivProdDef (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α).coeff m| ≤
        K.size N d n :=
    hF 𝒞 (N + d) (finrank ℚ L) (finrank ℚ L') g e (K.power_2 n) (K.artinGaloisDef_1110 N d n) a₀ α complex_analytic_eq_lem_98
      (by omega) (fun G hG => ⟨(h_ideal_mem_hyp_38 G hG).1.trans (by omega),
        fun m => ((h_ideal_mem_hyp_38 G hG).2 m).trans (by omega)⟩) (by omega) (by omega) (by omega)
      (by omega) (fun y => (hwt y).trans (by omega))
      (fun f => ⟨(hW f).1.trans (by omega), fun m => ((hW f).2 m).trans (by omega)⟩)
      ((hΔ α).1.trans (by omega)) (fun m => ((hΔ α).2 m).trans (by omega)) (by omega) (by omega)
      (by omega) (by omega)
  have coeff_ne_zero_of_val_lem : ∀ l, (X l : mvpolyPolyDef_678 𝒞 (finrank ℚ L) (finrank ℚ L')) ∣
      polyDerivProdDef (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α → ζ l ≠ 0 := by
    rintro l ⟨c, hc⟩ h0
    apply h_step_hyp_6742
    rw [hc, eval_mul, eval_X, h0, zero_mul]
  have hρ := ((hgp 𝒞 (finrank ℚ L) (finrank ℚ L') g e (K.power_2 n) (K.artinGaloisDef_1110 N d n) a₀ α complex_analytic_eq_lem_98
    h_mem_hyp_2074).1 ζ
    (coeff_ne_zero_of_val_lem _ (by unfold polyDerivProdDef; exact ((((((dvd_mul_right _ _).mul_right _).mul_right _).mul_right
      _).mul_right  _).mul_right _)))
    (coeff_ne_zero_of_val_lem _ (by unfold polyDerivProdDef; exact ((((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right
      _).mul_right  _).mul_right _)))
    (coeff_ne_zero_of_val_lem _ (by unfold polyDerivProdDef; exact (((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right
      _).mul_right  _)))).mp h_step_hyp_25356
  set J := logHeight t / finrank ℚ L with h_log_height_sum_hyp_2
  set CoreArithmeticNs966 : ℝ := (K.coreArithmeticDef_538 (N + d) n (K.power_2 n) (K.artinGaloisDef_1110 N d n) : ℝ) with h_step_hyp_55372
  set C' : ℝ := (K.artinGaloisDef_594 N d n : ℝ) with h_step_hyp_56450
  have hC' : C' = CoreArithmeticNs966 + 1 := by
    rw [h_step_hyp_56450, h_step_hyp_55372]; simp only [ArtinGaloisNs2174.artinGaloisDef_594]; push_cast; ring
  have h_le_hyp_12582 : 0 ≤ CoreArithmeticNs966 := Nat.cast_nonneg _
  have h_lt_hyp_996 : 0 < C' := by linarith
  have h_le_hyp_6374 : ∀ l, Arithmetic2.artinGaloisDef (ζ l) ≤ C' * (J + 1) := fun l =>
    (h_step_hyp_15280 l).trans (by rw [hC']; nlinarith)
  set J' : ℝ := 16 * C' * (J + 1) with h_step_hyp_27812
  have hJ1 : 0 < J + 1 := by linarith
  have h_lt_hyp_512 : 0 < J' := by positivity
  set τ₀ : ℝ := (Arithmetic2.artinGaloisDef (ζ (den true)) + C') / J' with h_step_hyp_50594
  have h_step_hyp_30348 : τ₀ * J' = Arithmetic2.artinGaloisDef (ζ (den true)) + C' := div_mul_cancel₀ _ h_lt_hyp_512.ne'
  have h_step_hyp_5078 := log_le_lem_1324 (ζ (den true))
  have h_le_hyp_10232 : 0 ≤ τ₀ := div_nonneg (by linarith) h_lt_hyp_512.le
  set τ : SharpForm 𝒞 (finrank ℚ L) (finrank ℚ L') → ℝ :=
    fun l => if absDef_4 true l then τ₀ else 1 / 8 with h_step_hyp_22742
  have hab : K.power_2 n * b ≤ K.power_2 n * N := Nat.mul_le_mul_left _ h_le_hyp_5800
  have h_abs_le_hyp_124 : 0 ≤ C' * J := mul_nonneg h_lt_hyp_996.le h_lt_hyp_1466
  have h_eq_hyp_322 := hJ₀ (SharpForm 𝒞 (finrank ℚ L) (finrank ℚ L'))
    (mvpolyPolyDef_1442 𝒞 (finrank ℚ L') complex_analytic_eq_lem_98)
    (IsMvpolyPolyPropPred68 (d₀ := finrank ℚ L) (d' := finrank ℚ L') complex_analytic_eq_lem_98 g e (K.power_2 n)
      (K.artinGaloisDef_1110 N d n)) (polyDerivProdDef (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α)
    (K.artinGaloisDef_160 N d n) (K.degree_2 N d n) (K.artinGaloisDef_472 N d n)
    (witt_subspace_prop_of_mvpoly_poly_lem_156 log_height_finrank_log_le_lem_8.1 (Nat.le_add_left _ _)) (log_height_finrank_log_le_lem_8.2.1.trans (Nat.le_add_left _ _))
    (fun m => (log_height_finrank_log_le_lem_8.2.2 m).trans (by unfold ArtinGaloisNs2174.artinGaloisDef_160; omega))
    (by unfold ArtinGaloisNs2174.degree_2; omega) (Nat.le_add_right _ _)
    J' ζ τ (norm_iff_lem 2) (K.artinGaloisDef_1110 N d n * τ₀)
    (eval ζ (polyDerivProdDef (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α)) ?_ ?_ hρ h_step_hyp_18788
    (mul_nonneg (Nat.cast_nonneg _) h_le_hyp_10232) h_step_hyp_6742 dvd_rfl ?_ ?_
  rotate_left
  · have h1 : K.matrixLinearDef_756 (K.artinGaloisDef_160 N d n) (K.artinGaloisDef_472 N d n) ≤
        K.artinGaloisDef_10 N d n := by unfold ArtinGaloisNs2174.artinGaloisDef_10; omega
    have h_eq_hyp_8490 : (K.matrixLinearDef_756 (K.artinGaloisDef_160 N d n) (K.artinGaloisDef_472 N d n) : ℝ) ≤
        K.artinGaloisDef_10 N d n := by exact_mod_cast h1
    have h2 : J + 1 ≤ J' := by rw [h_step_hyp_27812]; nlinarith
    linarith
  · intro l
    by_cases hl : absDef_4 true l
    · simp only [h_step_hyp_22742, hl, ↓reduceIte]
      refine ⟨?_, h_le_hyp_10232, ?_⟩
      · rw [h_step_hyp_30348]; linarith [h_step_hyp_29496 l hl]
      · rw [div_le_iff₀ h_lt_hyp_512, h_step_hyp_27812]; linarith [h_le_hyp_6374 (den true)]
    · simp only [h_step_hyp_22742, hl, ↓reduceIte]
      refine ⟨?_, by norm_num, le_rfl⟩
      rw [h_step_hyp_27812]; linarith [h_le_hyp_6374 l]
  · have hB : 0 ≤ C' * (J + 1) := by positivity
    have combinatorics_graph_ne_zero_lem_98 := log_supp_le_of_mvpoly_poly_lem_4 (polyDerivProdDef  (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α) ζ
      _ hB h_le_hyp_6374
    have diff_on_diff_exists_lem_8 := log_supp_le_of_mvpoly_poly_lem_2
      (polyDerivProdDef (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α) (K.size N d n)
      log_height_finrank_log_le_lem_8.1.1 log_height_finrank_log_le_lem_8.2.1 log_height_finrank_log_le_lem_8.2.2
    have IsPolyCoeffNatDegLePred6 : ((polyDerivProdDef (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α).totalDegree
        : ℝ) ≤ K.size N d n := by exact_mod_cast log_height_finrank_log_le_lem_8.2.1
    have core_arithmetic_exists_lem_758 : K.size N d n + K.size N d n * (K.size N d n + 1) ≤ K.degree_2 N d n := by
      unfold ArtinGaloisNs2174.degree_2; omega
    have hk : (K.size N d n : ℝ) + K.size N d n * (K.size N d n + 1) ≤ K.degree_2 N d n := by
      exact_mod_cast core_arithmetic_exists_lem_758
    have h_le_hyp_8136 : C' * (J + 1) ≤ J' := by rw [h_step_hyp_27812]; nlinarith
    have h_le_hyp_9142 : 1 ≤ J' := by rw [h_step_hyp_27812]; nlinarith
    have hs0 : (0 : ℝ) ≤ K.size N d n := Nat.cast_nonneg _
    have e1 := mul_le_mul IsPolyCoeffNatDegLePred6 h_le_hyp_8136 hB hs0
    have e2 : (K.size N d n : ℝ) * (K.size N d n + 1) ≤
        K.size N d n * (K.size N d n + 1) * J' := le_mul_of_one_le_right (by positivity) h_le_hyp_9142
    have matrix_linear_eq_lem_9940 := mul_le_mul_of_nonneg_right hk h_lt_hyp_512.le
    linarith
  · intro p _ hkp h_not_hyp_164
    exact artin_galois_prop_of_mvpoly_poly_lem_286 (a' := K.artinGaloisDef_1110 N d n) h_mem_hyp_2074 hgp hsplit h_mem_hyp_2430 coreArithmeticDef_2274 hnz
      (witt_subspace_exists_of_prime_lem h_step_hyp_7254 hd h_finrank_lt_hyp_24)
      (submodule_le_lem_172 𝒞 (N + d) (finrank ℚ L) (finrank ℚ L') g e b (K.power_2 n) a₀ (by omega) (by omega)
        (by omega) (by omega) (by omega))
      ζ h_step_hyp_25356 τ τ₀ (fun l hl => by simp only [h_step_hyp_22742, hl, ↓reduceIte]) h_le_hyp_10232
      (k := K.degree_2 N d n) (by unfold ArtinGaloisNs2174.degree_2; omega)
      (by unfold ArtinGaloisNs2174.degree_2; omega)
      (le_trans hab (by unfold ArtinGaloisNs2174.degree_2; omega))
      (by unfold ArtinGaloisNs2174.degree_2; omega) p hkp h_not_hyp_164
  have hn' : ((K.artinGaloisDef_472 N d n : ℕ) : ℝ) + 1 = 64 * C' * (n + 1) := by
    have hpos : 1 ≤ 64 * K.artinGaloisDef_594 N d n * (n + 1) := by
      unfold ArtinGaloisNs2174.artinGaloisDef_594; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h : K.artinGaloisDef_472 N d n + 1 = 64 * K.artinGaloisDef_594 N d n * (n + 1) := by
      unfold ArtinGaloisNs2174.artinGaloisDef_472; omega
    rw [h_step_hyp_56450]; exact_mod_cast h
  rw [hn', log_le_lem_416 h_step_hyp_18788] at h_eq_hyp_322
  have h_le_hyp_2962 : (1 : ℝ) ≤ K.power_2 n := by
    have : 1 ≤ K.power_2 n := by unfold ArtinGaloisNs2174.power_2; omega
    exact_mod_cast this
  have h_finrank_le_hyp_52 : (K.artinGaloisDef_10 N d n : ℝ) =
      K.matrixLinearDef_756 (K.artinGaloisDef_160 N d n) (K.artinGaloisDef_472 N d n) +
        4 * (n + 1) * K.artinGaloisDef_1110 N d n * C' + 1 := by
    rw [h_step_hyp_56450]; simp only [ArtinGaloisNs2174.artinGaloisDef_10]; push_cast; ring
  rw [h_finrank_le_hyp_52] at matrix_eq_zero_lem_168
  exact artin_galois_not_lem_18 h_lt_hyp_996 h_lt_hyp_1466 (Nat.cast_nonneg n) h_le_hyp_2962 (Nat.cast_nonneg _) h_eq_hyp_322 h_step_hyp_15406 matrix_eq_zero_lem_168

private theorem artin_galois_prop_lem_1270 (K : ArtinGaloisNs2174) (hJ₀ : MvpolyPolyCoeffStruct48 K.matrixLinearDef_756)
    (hgp : IsMvpolyPolyIdealNeZeroPred14) (hF : IsMvpolyPolyCardLePred8 K.abs_eq_lem_156)
    (hsplit : IsPrimeEqPred2) (submodule_le_lem_172 : IsPrimeExistsPred178 K.val_fld_4276 K.val_fld_1010)
    (coreArithmeticDef_2274 : IsPrimeLePred94) (hnz : IsWittPrimeLePred)
    (h_mem_hyp_2430 : IsWittPrimeEqPred2) (core_arithmetic_eq_lem_3266 : IsFinrankEqZeroPred8 K.val_fld_5572 K.coreArithmeticDef_538)
    (h_step_hyp_23952 : IsLogHeightFinrankEqZeroPred K.val_fld_900)
    {𝒞 : Cone} {g e b N : ℕ} {p₀ : ℕ → ℕ} (hN : 𝒞.AbelianHeightsNs38 N) (hg : 0 < g) (h_le_hyp_7400 : g ≤ N)
    (heN : e ≤ N) (h_le_hyp_5800 : b ≤ N) (h_step_hyp_7254 : 𝒞.IsWeightedHomogPrimeTotDegExistsPred2 g e b p₀) {d n : ℕ} (hp₀ : p₀ d ≤ N)
    (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    (hd : finrank ℚ L' ≤ d) (t : 𝒞.θ → L) (y : 𝒞.η → L')
    (hadj : IntermediateField.adjoin L (Set.range y) = ⊤)
    (hrel : ∀ G ∈ 𝒞.I, aeval (𝒞.abelianHeightsDef_86 t y) G = 0) {α : 𝒞.A}
    (hα : aeval (𝒞.abelianHeightsDef_86 t y) (𝒞.Δ α) ≠ 0) {a₀ : 𝒞.θ} (ha₀ : t a₀ ≠ 0) :
    g * logHeight (fun f => aeval (𝒞.abelianHeightsDef_86 t y) (𝒞.W f)) / finrank ℚ L' ≤
      (e + 1 / (n + 1 : ℝ)) * logHeight t / finrank ℚ L +
        (g * (Real.log |(discr L : ℝ)| / finrank ℚ L) + (K.bound N d n : ℝ)) := by
  classical
  have h_finrank_lt_hyp_10 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have h_finrank_lt_hyp_24 : 0 < finrank ℚ L' := Module.finrank_pos
  have h_finrank_le_hyp_30 : finrank ℚ L ≤ finrank ℚ L' :=
    LinearMap.finrank_le_finrank_of_injective
      (f := (algebraMap L L').toRatAlgHom.toLinearMap) (algebraMap L L').injective
  have h_lt_hyp_1466 : 0 ≤ logHeight t / finrank ℚ L := div_nonneg (logHeight_nonneg _) h_finrank_lt_hyp_10.le
  have hdisc : 0 ≤ Real.log |(discr L : ℝ)| / finrank ℚ L := by
    refine div_nonneg (Real.log_nonneg ?_) h_finrank_lt_hyp_10.le
    have h := discr_ne_zero L
    have : (1 : ℤ) ≤ |discr L| := Int.one_le_abs h
    exact_mod_cast this
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have h_log_height_le_hyp_12 : 0 ≤ logHeight (fun f => aeval (𝒞.abelianHeightsDef_86 t y) (𝒞.W f)) / finrank ℚ L' :=
    div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have hbound : ((K.bound N d n : ℕ) : ℝ) =
      (K.coreArithmeticDef_538 (N + d) n (K.power_2 n) (K.artinGaloisDef_1110 N d n) : ℝ) +
        N * (N * (K.artinGaloisDef_10 N d n : ℝ) + K.val_fld_900 N) := by
    simp only [ArtinGaloisNs2174.bound]; push_cast; ring
  have val_fld_5594 : (0 : ℝ) ≤ (K.coreArithmeticDef_538 (N + d) n (K.power_2 n) (K.artinGaloisDef_1110 N d n) : ℝ) :=
    Nat.cast_nonneg _
  rw [mul_div_assoc, mul_div_assoc]
  by_cases matrix_eq_zero_lem_168 : logHeight t / finrank ℚ L ≤ K.artinGaloisDef_10 N d n
  · have h1 := h_step_hyp_23952 𝒞 N hN L L' t y hrel
    rw [mul_div_assoc] at h1
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_step_hyp_60412, -, -, -⟩ := id hN
    have hk₁ : (𝒞.k₁ : ℝ) ≤ N := by exact_mod_cast h_step_hyp_60412
    have h_le_hyp_2156 : (g : ℝ) ≤ N := by exact_mod_cast h_le_hyp_7400
    have h2 : (𝒞.k₁ : ℝ) * (logHeight t / finrank ℚ L) ≤ N * K.artinGaloisDef_10 N d n :=
      mul_le_mul hk₁ matrix_eq_zero_lem_168 h_lt_hyp_1466 (Nat.cast_nonneg _)
    have h3 : logHeight (fun f => aeval (𝒞.abelianHeightsDef_86 t y) (𝒞.W f)) / finrank ℚ L' ≤
        N * K.artinGaloisDef_10 N d n + K.val_fld_900 N := by linarith
    have h4 : (g : ℝ) * (logHeight (fun f => aeval (𝒞.abelianHeightsDef_86 t y) (𝒞.W f)) /
        finrank ℚ L') ≤ N * (N * K.artinGaloisDef_10 N d n + K.val_fld_900 N) :=
      mul_le_mul h_le_hyp_2156 h3 h_log_height_le_hyp_12 (Nat.cast_nonneg _)
    have h5 : 0 ≤ (e + 1 / (n + 1 : ℝ)) * (logHeight t / finrank ℚ L) :=
      mul_nonneg (by positivity) h_lt_hyp_1466
    have core_arithmetic_eq_lem_23628 := mul_nonneg hg0 hdisc
    rw [hbound]
    linarith
  · push Not at matrix_eq_zero_lem_168
    by_contra h_step_hyp_43232
    push Not at h_step_hyp_43232
    have h7 : (0 : ℝ) ≤ N * (N * (K.artinGaloisDef_10 N d n : ℝ) + K.val_fld_900 N) := by positivity
    rw [hbound] at h_step_hyp_43232
    exact artin_galois_prop_lem_1156 K hJ₀ hgp hF hsplit submodule_le_lem_172 coreArithmeticDef_2274 hnz h_mem_hyp_2430 core_arithmetic_eq_lem_3266 hN hg h_le_hyp_7400 heN h_le_hyp_5800 h_step_hyp_7254 hp₀
      L L' hd t y hadj hrel hα ha₀ matrix_eq_zero_lem_168 (by linarith)

theorem artin_galois_eq_lem_2374 : IsWittSubspaceEqPred766 := by
  intro hL hgp hsize hsplit hnorm coreArithmeticDef_2274 hnz h_mem_hyp_2430 h_step_hyp_6498 hgen hcone
  obtain ⟨J₀, h_step_hyp_2224, hJ₀⟩ := hL
  obtain ⟨F, hFc, hF⟩ := hsize
  obtain ⟨a', p₀, h_step_hyp_45504, h_step_hyp_38062, submodule_le_lem_172⟩ := hnorm
  obtain ⟨a₁, C, h_step_hyp_37148, h_compact_hyp_6, core_arithmetic_eq_lem_3266⟩ := h_step_hyp_6498
  obtain ⟨MatrixLinearNs1762, h_step_hyp_49550, h_step_hyp_23952⟩ := hcone
  let K : ArtinGaloisNs2174 := ⟨a₁, C, a', p₀, F, J₀, MatrixLinearNs1762⟩
  refine ⟨K.bound, K.computable_eq_lem_1238 h_step_hyp_37148 h_compact_hyp_6 h_step_hyp_45504 h_step_hyp_38062 hFc h_step_hyp_2224 h_step_hyp_49550, ?_⟩
  intro 𝒞 g e b N h_step_hyp_54826 hN hg h_le_hyp_7400 heN h_le_hyp_5800 h_step_hyp_7254 d n h_diff_hyp_26
  refine hgen 𝒞 g e d _ _ ?_
  intro L L' _ _ _ _ _ hd' t y hadj hrel hΔ ht
  obtain ⟨α, hα⟩ := hΔ
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, t a₀ ≠ 0 := by
    by_contra h; push Not at h; exact ht (funext h)
  exact artin_galois_prop_lem_1270 K hJ₀ hgp hF hsplit submodule_le_lem_172 coreArithmeticDef_2274 hnz h_mem_hyp_2430 core_arithmetic_eq_lem_3266 h_step_hyp_23952 hN hg h_le_hyp_7400 heN h_le_hyp_5800 h_step_hyp_7254 h_diff_hyp_26
    L L' hd' t y hadj hrel hα ha₀

end Arithmetic2.AbelianHeights
