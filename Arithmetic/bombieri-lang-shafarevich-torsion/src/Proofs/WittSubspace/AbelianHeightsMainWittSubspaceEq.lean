module
public import Proofs.WittSubspace.AbelianHeightsMvpolyPoly220
public import Proofs.WittSubspace.WittSubspaceSectionsNsSectionsWittSubspaceEq
public import Proofs.WittSubspace.AbelianHeightsWittSubspaceEqPart7
public import Proofs.CombinatoricsGraph.AbelianHeightsMatrixEqNat

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 SharpForm WittSubspaceSectionsNs

section Main

variable {𝒞 : Cone} {d₀ d' : ℕ} {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem witt_subspace_eq_of_witt_poly_lem (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S) (ρ : WittVector p S)
    (q r : Polynomial (mvpolyPolyDef_678 𝒞 d₀ d')) :
    wittPolyWittDef x ρ (q.comp r) = (q.map (wittDef_36 x)).eval (wittPolyWittDef x ρ r) := by
  simp [wittPolyWittDef, Polynomial.map_comp, Polynomial.eval_comp]

private theorem witt_subspace_eq_of_witt_mvpoly_lem (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S) (ρ : WittVector p S)
    (f : 𝒞.θ ⊕ 𝒞.η → Polynomial (mvpolyPolyDef_678 𝒞 d₀ d'))
    (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    wittPolyWittDef x ρ (aeval f G) = aeval (fun v => wittPolyWittDef x ρ (f v)) G := by
  induction G using MvPolynomial.induction_on with
  | C n => simp
  | add G H hG hH => simp [hG, hH]
  | mul_X G v hG => simp [hG]

private theorem witt_subspace_eq_of_witt_mvpoly_lem_10 (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S) (c : Bool)
    (ρ : WittVector p S) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    wittPolyWittDef x ρ (aeval (mvpolyPolyDef_974 c) G) = aeval (wittDef_32 c x ρ) G :=
  witt_subspace_eq_of_witt_mvpoly_lem x ρ _ G

private theorem witt_coeff_eq_of_poly_lem (q : Polynomial (WittVector p S)) (r : WittVector p S) :
    (q.eval r).coeff 0 = (q.map WittVector.constantCoeff).eval (r.coeff 0) := by
  rw [← WittVector.constantCoeff_apply, ← WittVector.constantCoeff_apply, Polynomial.eval_map,
    ← Polynomial.eval₂_id, Polynomial.hom_eval₂, RingHom.comp_id]

private theorem witt_subspace_prop_of_witt_poly_lem_8 (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S) (c : Bool)
    (ρ : Fin d' → WittVector p S)
    (hρ : ∀ h : Polynomial (WittVector p S),
      detDef_34 ((polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (wittDef_36 x)) d' h =
        ∏ σ, h.eval (ρ σ))
    (h : Polynomial (mvpolyPolyDef_678 𝒞 d₀ d')) :
    (wittDef_36 x (detDef_34 (polySumDef c) d' h)).coeff 0 = ∏ σ, (wittPolyWittDef x (ρ σ) h).coeff 0 := by
  rw [witt_subspace_eq_lem_2398 _ (witt_subspace_prop_lem_532 c), hρ, ← WittVector.constantCoeff_apply, map_prod]
  rfl

private theorem witt_subspace_eq_zero_lem_144 (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S)
    (h₁ : IsUnit (x (den true)))
    (h₂ : IsUnit (x (den false))) (h₃ : IsUnit (x wittSubspaceDef_268)) (E : mvpolyPolyDef_678 𝒞 d₀ d')
    (hE : aeval x (wittSubspaceDef_208 E) = 0) : wittDef_36 x E = 0 := by
  obtain ⟨u, hu, he⟩ := witt_subspace_exists_lem_60 x h₁ h₂ h₃ E
  rw [he] at hE
  exact hu.mul_right_eq_zero.1 hE

private theorem coeff_ne_zero_lem_12 (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S)
    (h₁ : IsUnit (x (den true))) (h₂ : IsUnit (x (den false))) (h₃ : IsUnit (x wittSubspaceDef_268))
    (E : mvpolyPolyDef_678 𝒞 d₀ d') (hE : (aeval x (wittSubspaceDef_208 E)).coeff 0 ≠ 0) :
    (wittDef_36 x E).coeff 0 ≠ 0 := by
  obtain ⟨u, -, he⟩ := witt_subspace_exists_lem_60 x h₁ h₂ h₃ E
  rw [he, WittVector.mul_coeff_zero] at hE
  exact right_ne_zero_of_mul hE

private theorem coeff_eq_lem_564 [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S] (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S)
    (l : SharpForm 𝒞 d₀ d') :
    ev (MatrixLinearNs370.AlgClosureLoc6 p) (primeDef_182 𝒞 d₀ d') x (IsPolynomialRingsExistsPred102 p _ _ (X l)) = (x l).coeff 0 ^ p := by
  have hu : (threeSiteGhzOrWittVar p (primeDef_182 𝒞 d₀ d') (MatrixLinearNs370.AlgClosureLoc6 p) l).coeff 0 =
      X ⟨(l, 0), by simp [primeDef_182]⟩ := by
    simp [threeSiteGhzOrWittVar, primeDef_182]
  have hx : ev (MatrixLinearNs370.AlgClosureLoc6 p) (primeDef_182 𝒞 d₀ d') x (X ⟨(l, 0), by simp [primeDef_182]⟩) =
      (x l).coeff 0 :=
    MvPolynomial.aeval_X _ _
  rw [IsPolynomialRingsExistsPred102, MvPolynomial.aeval_X, hu, map_pow, hx]
  simp [primeDef_182]

private theorem witt_subspace_eq_lem_2842 (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S) (c : Bool) :
    wittDef_36 x (X (den c)) = x (den c) := by
  cases c <;> simp [wittDef_36, wittDef_106, den, absDef_458, absDef_244]

private theorem witt_subspace_prop_lem_182 {S : Type} [Field S] (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S)
    (a₀ : 𝒞.θ) (α : 𝒞.A)
    (hunit :
      IsUnit ((aeval x (polyDerivProdDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0)) :
    (x (den true)).coeff 0 ≠ 0 ∧ (x (den false)).coeff 0 ≠ 0 ∧
    (x wittSubspaceDef_268).coeff 0 ≠ 0 ∧
    (∀ c, (aeval x (wittSubspaceDef_208 (detDef_34 (polySumDef c) d'
      ((Polynomial.derivative (polySumDef_8 c)).comp (polyDef_12 c))))).coeff 0 ≠ 0) ∧
    (∀ c, (aeval x (wittSubspaceDef_208 (detDef_34 (polySumDef c) d' (polyDef_16 c)))).coeff 0 ≠ 0) ∧
    (aeval x (wittSubspaceDef_208 (detDef_34 (polySumDef true) d'
      (aeval (mvpolyPolyDef_974 true) (𝒞.Δ α))))).coeff 0 ≠ 0 ∧
    (aeval x (wittSubspaceDef_208 wittSubspaceDef_412)).coeff 0 ≠ 0 := by
  have h := hunit.ne_zero
  rw [← WittVector.constantCoeff_apply] at h
  simp only [polyDerivProdDef, map_mul, Fintype.prod_bool, aeval_X, mul_ne_zero_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, ⟨⟨⟨-, h_step_hyp_24056⟩, h_le_hyp_1668⟩, ⟨⟨-, hDf⟩, hGf⟩⟩⟩, -⟩, hΔ⟩, hN⟩ := h
  rw [WittVector.constantCoeff_apply] at h₁ h₂ h₃ h_step_hyp_24056 h_le_hyp_1668 hDf hGf hΔ hN
  exact ⟨h₁, h₂, h₃, fun c => by cases c; exacts [hDf, h_step_hyp_24056],
    fun c => by cases c; exacts [hGf, h_le_hyp_1668], hΔ, hN⟩

private theorem poly_deriv_eq_of_witt_lem_2 [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S] (g a b : ℕ) (a₀ : 𝒞.θ) (c : Bool)
    (P : 𝒞.Φ → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) 𝒞.depth) (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S)
    (ρ : WittVector p S) :
    coreArithmeticDef_1616 g a b a₀ c P x ρ =
      (wittPolyWittDef x ρ ((Polynomial.derivative (polySumDef_8 c)).comp (polyDef_12 c))).coeff 0 ^ (p * g * a) *
        (∑ f, (wittPolyWittDef x ρ (polyDef_36 c f)).coeff 0 ^ p *
          ev (MatrixLinearNs370.AlgClosureLoc6 p) 𝒞.depth (wittDef_32 c x ρ) (P f)) ^ a *
        ((wittDef_32 c x ρ (Sum.inl a₀)).coeff 0) ^ (p - a * b) := by
  rw [coreArithmeticDef_1616, witt_subspace_eq_of_witt_poly_lem]
  rfl

private theorem witt_subspace_prop_lem_120 (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S) (g : ℕ) (c : Bool)
    (polynomial_rings_eq_lem_148 : ∀ i, wittDef_36 x (absAbsSumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i) = 0)
    (r : WittVector p S)
    (hr : ((polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (wittDef_36 x)).eval r = 0) :
    ∑ f, wittPolyWittDef x r (polyDef_36 c f) * aeval (wittDef_32 c x r) (𝒞.W f) ^ g =
      wittPolyWittDef x r (polyDef_16 c) ^ g := by
  have h := witt_subspace_eq_zero_of_witt_poly_lem x c _ r (fun k => polynomial_rings_eq_lem_148 (Sum.inr (Sum.inr k))) hr
  rw [map_sub, map_sum, map_pow, sub_eq_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [map_mul, map_pow, witt_subspace_eq_of_witt_mvpoly_lem_10]

private theorem witt_subspace_eq_lem_2040 {K : Type*} [Field K] {p a b g e k₁ wp matrix_linear_mem_lem_2754 : ℕ}
    (hab : a * b ≤ p) (hw : a * e + 1 + matrix_linear_mem_lem_2754 = a * g * k₁ + wp) (D D' G G' μ Y T T' : K) (hμ : μ ≠ 0)
    (h : T' * G ^ (p * g) * μ ^ (p * g * k₁) = T * G' ^ (p * g) * μ ^ (p * e + b)) :
    D' ^ (p * g * a) * T' ^ a * (μ * Y) ^ (p - a * b) * ((D * G) ^ (g * a)) ^ p * (μ ^ matrix_linear_mem_lem_2754) ^ p =
      D ^ (p * g * a) * T ^ a * Y ^ (p - a * b) * ((D' * G') ^ (g * a)) ^ p * (μ ^ wp) ^ p := by
  obtain ⟨q, rfl⟩ : ∃ q, p = a * b + q := ⟨p - a * b, by omega⟩
  have hq : a * b + q - a * b = q := by omega
  rw [hq]
  have h' : (T' * G ^ ((a * b + q) * g) * μ ^ ((a * b + q) * g * k₁)) ^ a =
      (T * G' ^ ((a * b + q) * g) * μ ^ ((a * b + q) * e + b)) ^ a := by rw [h]
  apply mul_right_cancel₀ (pow_ne_zero ((a * b + q) * g * k₁ * a) hμ)
  have E : (μ ^ wp) ^ (a * b + q) * μ ^ ((a * b + q) * g * k₁ * a) =
      μ ^ ((a * b + q) * (a * e + 1 + matrix_linear_mem_lem_2754)) := by
    rw [← pow_mul, ← pow_add, hw]
    congr 1
    ring
  linear_combination (D' ^ ((a * b + q) * g * a) * D ^ ((a * b + q) * g * a) * Y ^ q *
      μ ^ (q + matrix_linear_mem_lem_2754 * (a * b + q))) * h' -
    (D ^ ((a * b + q) * g * a) * T ^ a * Y ^ q * ((D' * G') ^ (g * a)) ^ (a * b + q)) * E

end Main

private theorem witt_eq_of_prime_lem_16 {p : ℕ} [Fact p.Prime] {ι : Type} (dep : ι → ℕ) {S T : Type}
    [CommRing S] [CommRing T] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) T]
    (φ : S →ₐ[MatrixLinearNs370.AlgClosureLoc6 p] T) (x : ArtinGaloisNs1088 p ι S) (Q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) dep) :
    ev (MatrixLinearNs370.AlgClosureLoc6 p) dep (fun l => WittVector.map (φ : S →+* T) (x l)) Q =
      φ (ev (MatrixLinearNs370.AlgClosureLoc6 p) dep x Q) := by
  simp only [ev]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 1

private theorem witt_eq_of_mvpoly_lem_68 {p : ℕ} [Fact p.Prime] {ι : Type} {S T : Type} [CommRing S]
    [CommRing T] (φ : S →+* T) (x : ι → WittVector p S) (E : MvPolynomial ι ℤ) :
    aeval (fun l => WittVector.map φ (x l)) E = WittVector.map φ (aeval x E) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

private theorem witt_subspace_prop_of_prime_lem_32 (hsplit : IsPrimeEqPred2) {𝒞 : Cone}
    {d₀ d' g e b a a' : ℕ}
    {a₀ : 𝒞.θ} {α : 𝒞.A} {p : ℕ} [Fact p.Prime] (hab : a * b ≤ p)
    {P : 𝒞.Φ → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) 𝒞.depth} (hP : 𝒞.IsPrimePropPred4 p g e b P)
    {R R' : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (primeDef_182 𝒞 d₀ d')}
    (hR : IsPrimePropPred34 p g a b a' a₀ true P R) (hR' : IsPrimePropPred34 p g a b a' a₀ false P R')
    (S : Type) [Field S] [IsAlgClosed S] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S]
    (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S)
    (h_step_hyp_20072 : ∀ i, aeval x (absDef_142 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0)
    (hunit :
      IsUnit ((aeval x (polyDerivProdDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0)) :
    ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x (IsPolynomialRingsExistsPred102 p _ _ (X (norm_iff_lem 1)) * R) =
      ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x (IsPolynomialRingsExistsPred102 p _ _ (X (norm_iff_lem 0)) * R') := by
  classical
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) S).injective p
  obtain ⟨hn₁, hn₂, hn₃, hD, hG, hΔ, hN⟩ := witt_subspace_prop_lem_182 x a₀ α hunit
  have hu₁ := WittVector.isUnit_of_coeff_zero_ne_zero _ hn₁
  have hu₂ := WittVector.isUnit_of_coeff_zero_ne_zero _ hn₂
  have hu₃ := WittVector.isUnit_of_coeff_zero_ne_zero _ hn₃
  have h_step_hyp_13042 :
      ∀ c i, wittDef_36 x (absAbsSumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i) = 0 :=
    fun c i => witt_subspace_eq_zero_lem_144 x hu₁ hu₂ hu₃ _ (h_step_hyp_20072 (Sum.inl (c, i)))
  have h_step_hyp_10702 :
      ∀ i, wittDef_36 x (polyAbsDef_2 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') i) = 0 :=
    fun i => witt_subspace_eq_zero_lem_144 x hu₁ hu₂ hu₃ _ (h_step_hyp_20072 (Sum.inr (Sum.inl i)))
  have h_step_hyp_14294 :
      x (norm_iff_lem 0) * wittDef_36 x (wittSubspaceDef_70 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a') =
        x (norm_iff_lem 1) *
          wittDef_36 x (wittSubspaceDef_272 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a') := by
    obtain ⟨u, hu, h₁, h₂⟩ := witt_eq_lem_220 x hu₁ hu₂ hu₃
      (wittSubspaceDef_70 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a') (wittSubspaceDef_272 g e a a')
    have h := h_step_hyp_20072 (Sum.inr (Sum.inr 0))
    simp only [absDef_142, absAbsDef_4, map_sub, map_mul, aeval_X, h₁, h₂] at h
    apply hu.mul_left_cancel
    linear_combination h
  obtain ⟨ρ, hc, hinj, hnorm⟩ := hsplit 𝒞 d₀ d' a₀ α true p S x hunit
  obtain ⟨ρ', hc', -, h_log_height_hyp_62⟩ := hsplit 𝒞 d₀ d' a₀ α false p S x hunit
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ σ,
      ((polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (wittDef_36 x)).eval (ρ σ) =
        0 := by
    intro σ
    rw [hc, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ σ) (by simp)
  set h_witt_hyp_12 : Fin d' → WittVector p S := fun σ => wittPolyWittDef x (ρ σ) polyDef_6
  set lam : Fin d' → WittVector p S := fun σ => wittPolyWittDef x (ρ σ) polyDef_56
  have h_step_hyp_4034 : ∀ σ,
      ((polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') false).map (wittDef_36 x)).eval (h_witt_hyp_12 σ) =
        0 := by
    intro σ
    have h := witt_subspace_eq_zero_of_witt_poly_lem x true _ (ρ σ) (fun k => h_step_hyp_10702 (Sum.inl k)) (witt_subspace_prop_of_mvpoly_poly_lem_138 σ)
    rwa [witt_subspace_eq_of_witt_poly_lem] at h
  have hinv : ∀ σ,
      ((polyDef_124 (𝒞 := 𝒞) (d₀ := d₀) (d' := d')).map (wittDef_36 x)).eval (h_witt_hyp_12 σ) =
        ρ σ := by
    intro σ
    have h := witt_subspace_eq_zero_of_witt_poly_lem x true _ (ρ σ) (fun k => h_step_hyp_10702 (Sum.inr (Sum.inl k))) (witt_subspace_prop_of_mvpoly_poly_lem_138 σ)
    rw [map_sub, witt_subspace_eq_of_witt_poly_lem, sub_eq_zero] at h
    rw [h]
    simp [wittPolyWittDef]
  have matrix_linear_exists_lem_288 : ∀ σ, wittDef_32 false x (h_witt_hyp_12 σ) =
      fun v => lam σ ^ 𝒞.mvpolyPolyIdealDef v * wittDef_32 true x (ρ σ) v := by
    intro σ
    funext v
    have h := witt_subspace_eq_zero_of_witt_poly_lem x true _ (ρ σ) (fun k => h_step_hyp_10702 (Sum.inr (Sum.inr (v, k)))) (witt_subspace_prop_of_mvpoly_poly_lem_138 σ)
    rw [map_sub, witt_subspace_eq_of_witt_poly_lem, map_mul, map_pow, sub_eq_zero] at h
    exact h
  have h_inj_hyp_128 : Function.Injective fun σ => (h_witt_hyp_12 σ).coeff 0 := by
    intro σ τ hστ
    apply hinj
    simp only at hστ ⊢
    rw [← hinv σ, ← hinv τ, witt_coeff_eq_of_poly_lem, witt_coeff_eq_of_poly_lem, hστ]
  have h_inj_hyp_196 : Function.Injective h_witt_hyp_12 := fun σ τ h => h_inj_hyp_128 (by simp only [h])
  have hms := witt_subspace_eq_of_poly_inj_lem ρ' h_witt_hyp_12 h_inj_hyp_196 (fun σ => by rw [← hc']; exact h_step_hyp_4034 σ)
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ {M : Type} [CommMonoid M] (F : WittVector p S → M),
      ∏ τ, F (ρ' τ) = ∏ σ, F (h_witt_hyp_12 σ) := by
    intro M _ F
    rw [Finset.prod_eq_multiset_prod, Finset.prod_eq_multiset_prod,
      show (Finset.univ.val.map fun τ => F (ρ' τ)) = (Finset.univ.val.map ρ').map F from
        (Multiset.map_map F ρ' _).symm, hms, Multiset.map_map]
    rfl
  have h_mem_hyp_1054 : (polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') false).map (wittDef_36 x) =
      ∏ σ, (Polynomial.X - Polynomial.C (h_witt_hyp_12 σ)) := by
    rw [hc']
    exact mvpoly_poly_tot_deg_le_lem_206 fun r => Polynomial.X - Polynomial.C r
  have h_step_hyp_46110 : ∀ h : Polynomial (WittVector p S),
      detDef_34 ((polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') false).map (wittDef_36 x)) d' h =
        ∏ σ, h.eval (h_witt_hyp_12 σ) := fun h => by
    rw [h_log_height_hyp_62 h]
    exact mvpoly_poly_tot_deg_le_lem_206 fun r => h.eval r
  have hroots : ∀ (c : Bool) (r : Fin d' → WittVector p S),
      (∀ h : Polynomial (WittVector p S),
        detDef_34 ((polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (wittDef_36 x)) d' h =
          ∏ σ, h.eval (r σ)) →
      ∀ (E : Polynomial (mvpolyPolyDef_678 𝒞 d₀ d')),
        (aeval x (wittSubspaceDef_208 (detDef_34 (polySumDef c) d' E))).coeff 0 ≠ 0 →
        ∀ σ, (wittPolyWittDef x (r σ) E).coeff 0 ≠ 0 := by
    intro c r hr E hE σ
    have h := coeff_ne_zero_lem_12 x hu₁ hu₂ hu₃ _ hE
    rw [witt_subspace_prop_of_witt_poly_lem_8 x c r hr] at h
    exact Finset.prod_ne_zero_iff.mp h σ (Finset.mem_univ σ)
  have hμ : ∀ σ, (lam σ).coeff 0 ≠ 0 := hroots true ρ hnorm _ hN
  have h_step_hyp_31806 : ∀ σ, (wittPolyWittDef x (ρ σ) (polyDef_16 true)).coeff 0 ≠ 0 :=
    hroots true ρ hnorm _ (hG true)
  have h_le_hyp_6126 : ∀ σ, (wittPolyWittDef x (h_witt_hyp_12 σ) (polyDef_16 false)).coeff 0 ≠ 0 :=
    hroots false h_witt_hyp_12 h_step_hyp_46110 _ (hG false)
  have hDs : ∀ σ, (wittPolyWittDef x (h_witt_hyp_12 σ)
      ((Polynomial.derivative (polySumDef_8 false)).comp (polyDef_12 false))).coeff 0 ≠ 0 :=
    hroots false h_witt_hyp_12 h_step_hyp_46110 _ (hD false)
  have h_mem_hyp_2074 : Submodule.span _ (𝒞.mvpolyPolyDef_816 : Set _) = 𝒞.I :=
    Classical.choose_spec (IsNoetherian.noetherian 𝒞.I)
  have hy : ∀ σ, 𝒞.IsWittSubspacePropPred52 (wittDef_32 true x (ρ σ)) := by
    intro σ
    refine ⟨fun G h_mem_hyp_2910 => ?_, α, ?_⟩
    · have hle : 𝒞.I ≤ RingHom.ker (aeval (wittDef_32 true x (ρ σ))).toRingHom := by
        rw [← h_mem_hyp_2074]
        refine Submodule.span_le.mpr fun G hG => ?_
        have h := witt_subspace_eq_zero_of_witt_poly_lem x true _ (ρ σ)
          (fun k => h_step_hyp_13042 true (Sum.inr (Sum.inl (⟨G, hG⟩, k)))) (witt_subspace_prop_of_mvpoly_poly_lem_138 σ)
        rw [witt_subspace_eq_of_witt_mvpoly_lem_10] at h
        exact RingHom.mem_ker.mpr h
      exact RingHom.mem_ker.mp (hle h_mem_hyp_2910)
    · have h := hroots true ρ hnorm _ hΔ σ
      rw [witt_subspace_eq_of_witt_mvpoly_lem_10] at h
      exact Ne.isUnit h
  have hw : a * e + 1 + (-(mvpolyPolyDef_838 (𝒞 := 𝒞) g e a)).toNat =
      a * g * 𝒞.k₁ + (mvpolyPolyDef_838 (𝒞 := 𝒞) g e a).toNat := by
    have h1 := Int.toNat_sub_toNat_neg (mvpolyPolyDef_838 (𝒞 := 𝒞) g e a)
    have h2 : mvpolyPolyDef_838 (𝒞 := 𝒞) g e a = a * ((e : ℤ) - g * 𝒞.k₁) + 1 := rfl
    zify
    linear_combination -h1 - h2
  have hw1 : 𝒞.mvpolyPolyIdealDef (Sum.inl a₀) = 1 := rfl
  have h_eq_hyp_2502 : ∀ σ, coreArithmeticDef_1616 g a b a₀ false P x (h_witt_hyp_12 σ) *
      (((wittPolyWittDef x (ρ σ) ((Polynomial.derivative (polySumDef_8 true)).comp
        (polyDef_12 true))).coeff 0 *
        (wittPolyWittDef x (ρ σ) (polyDef_16 true)).coeff 0) ^ (g * a)) ^ p *
      ((lam σ).coeff 0 ^ (-(mvpolyPolyDef_838 (𝒞 := 𝒞) g e a)).toNat) ^ p =
      coreArithmeticDef_1616 g a b a₀ true P x (ρ σ) *
      (((wittPolyWittDef x (h_witt_hyp_12 σ) ((Polynomial.derivative (polySumDef_8 false)).comp
        (polyDef_12 false))).coeff 0 *
        (wittPolyWittDef x (h_witt_hyp_12 σ) (polyDef_16 false)).coeff 0) ^ (g * a)) ^ p *
      ((lam σ).coeff 0 ^ (mvpolyPolyDef_838 (𝒞 := 𝒞) g e a).toNat) ^ p := by
    intro σ
    have hs := coeff_sum_prop_of_witt_lem hP (wittDef_32 true x (ρ σ)) (hy σ) (lam σ) (hμ σ)
      (fun f => wittPolyWittDef x (ρ σ) (polyDef_36 true f))
      (fun f => wittPolyWittDef x (h_witt_hyp_12 σ) (polyDef_36 false f))
      (wittPolyWittDef x (ρ σ) (polyDef_16 true)) (wittPolyWittDef x (h_witt_hyp_12 σ) (polyDef_16 false)) (h_step_hyp_31806 σ)
      (witt_subspace_prop_lem_120 x g true (h_step_hyp_13042 true) (ρ σ) (witt_subspace_prop_of_mvpoly_poly_lem_138 σ))
      (by rw [← matrix_linear_exists_lem_288 σ]; exact witt_subspace_prop_lem_120 x g false (h_step_hyp_13042 false) (h_witt_hyp_12 σ) (h_step_hyp_4034 σ))
    rw [poly_deriv_eq_of_witt_lem_2, poly_deriv_eq_of_witt_lem_2, matrix_linear_exists_lem_288 σ]
    simp only [hw1, pow_one, WittVector.mul_coeff_zero]
    exact witt_subspace_eq_lem_2040 hab hw _ _ _ _ _ _ _ _ (hμ σ) hs
  have hNF : ∀ (c : Bool) (r : Fin d' → WittVector p S),
      (∀ h : Polynomial (WittVector p S),
        detDef_34 ((polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (wittDef_36 x)) d' h =
          ∏ σ, h.eval (r σ)) →
      (wittDef_36 x (polyDerivDef_6 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g a c)).coeff 0 =
        ∏ σ, ((wittPolyWittDef x (r σ) ((Polynomial.derivative (polySumDef_8 c)).comp
          (polyDef_12 c))).coeff 0 *
          (wittPolyWittDef x (r σ) (polyDef_16 c)).coeff 0) ^ (g * a) := by
    intro c r hr
    rw [polyDerivDef_6, witt_subspace_prop_of_witt_poly_lem_8 x c r hr]
    refine Finset.prod_congr rfl fun σ _ => ?_
    simp only [map_pow, map_mul, ← WittVector.constantCoeff_apply]
  have hL : (wittDef_36 x (wittSubspaceDef_412 (𝒞 := 𝒞) (d₀ := d₀) (d' := d'))).coeff 0 =
      ∏ σ, (lam σ).coeff 0 := witt_subspace_prop_of_witt_poly_lem_8 x true ρ hnorm _
  have h_step_hyp_52294 :
      (wittDef_36 x (wittSubspaceDef_272 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a')).coeff 0 =
      (x (den true)).coeff 0 ^ a' *
        (∏ σ, ((wittPolyWittDef x (ρ σ) ((Polynomial.derivative (polySumDef_8 true)).comp
          (polyDef_12 true))).coeff 0 * (wittPolyWittDef x (ρ σ) (polyDef_16 true)).coeff 0) ^ (g * a)) *
        (∏ σ, (lam σ).coeff 0) ^ (-(mvpolyPolyDef_838 (𝒞 := 𝒞) g e a)).toNat := by
    rw [← hL, ← hNF true ρ hnorm, ← witt_subspace_eq_lem_2842 x true]
    simp only [wittSubspaceDef_272, map_mul, map_pow, ← WittVector.constantCoeff_apply]
  have h_eq_hyp_1110 :
      (wittDef_36 x (wittSubspaceDef_70 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a')).coeff 0 =
      (x (den false)).coeff 0 ^ a' *
        (∏ σ, ((wittPolyWittDef x (h_witt_hyp_12 σ) ((Polynomial.derivative (polySumDef_8 false)).comp
          (polyDef_12 false))).coeff 0 *
            (wittPolyWittDef x (h_witt_hyp_12 σ) (polyDef_16 false)).coeff 0) ^ (g * a)) *
        (∏ σ, (lam σ).coeff 0) ^ (mvpolyPolyDef_838 (𝒞 := 𝒞) g e a).toNat := by
    rw [← hL, ← hNF false h_witt_hyp_12 h_step_hyp_46110, ← witt_subspace_eq_lem_2842 x false]
    simp only [wittSubspaceDef_70, map_mul, map_pow, ← WittVector.constantCoeff_apply]
  have matrix_linear_eq_lem_8968 := congrArg (fun w : WittVector p S => w.coeff 0 ^ p) h_step_hyp_14294
  simp only [WittVector.mul_coeff_zero, h_step_hyp_52294, h_eq_hyp_1110] at matrix_linear_eq_lem_8968
  have h_eq_hyp_322 : (∏ σ, coreArithmeticDef_1616 g a b a₀ false P x (h_witt_hyp_12 σ)) *
      (∏ σ, ((wittPolyWittDef x (ρ σ) ((Polynomial.derivative (polySumDef_8 true)).comp
        (polyDef_12 true))).coeff 0 *
          (wittPolyWittDef x (ρ σ) (polyDef_16 true)).coeff 0) ^ (g * a)) ^ p *
      ((∏ σ, (lam σ).coeff 0) ^ (-(mvpolyPolyDef_838 (𝒞 := 𝒞) g e a)).toNat) ^ p =
      (∏ σ, coreArithmeticDef_1616 g a b a₀ true P x (ρ σ)) *
      (∏ σ, ((wittPolyWittDef x (h_witt_hyp_12 σ) ((Polynomial.derivative (polySumDef_8 false)).comp
        (polyDef_12 false))).coeff 0 *
          (wittPolyWittDef x (h_witt_hyp_12 σ) (polyDef_16 false)).coeff 0) ^ (g * a)) ^ p *
      ((∏ σ, (lam σ).coeff 0) ^ (mvpolyPolyDef_838 (𝒞 := 𝒞) g e a).toNat) ^ p := by
    simp only [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun σ _ => h_eq_hyp_2502 σ
  rw [map_mul, map_mul, coeff_eq_lem_564, coeff_eq_lem_564,
    hR.2.2 S x ρ (fun i => h_step_hyp_20072 (Sum.inl (true, i))) (Ne.isUnit hn₁) hc,
    hR'.2.2 S x h_witt_hyp_12 (fun i => h_step_hyp_20072 (Sum.inl (false, i))) (Ne.isUnit hn₂) h_mem_hyp_1054]
  have h_coeff_hyp_18 : ((x (den false)).coeff 0 ^ a' *
        (∏ σ, ((wittPolyWittDef x (h_witt_hyp_12 σ) ((Polynomial.derivative (polySumDef_8 false)).comp
          (polyDef_12 false))).coeff 0 *
            (wittPolyWittDef x (h_witt_hyp_12 σ) (polyDef_16 false)).coeff 0) ^ (g * a)) *
        (∏ σ, (lam σ).coeff 0) ^ (mvpolyPolyDef_838 (𝒞 := 𝒞) g e a).toNat) ^ p ≠ 0 := by
    refine pow_ne_zero _ (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hn₂) ?_) ?_)
    · exact Finset.prod_ne_zero_iff.mpr fun σ _ => pow_ne_zero _ (mul_ne_zero (hDs σ) (h_le_hyp_6126 σ))
    · exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun σ _ => hμ σ)
  apply mul_right_cancel₀ h_coeff_hyp_18
  linear_combination (-((x (norm_iff_lem 1)).coeff 0 ^ p * (x (den true)).coeff 0 ^ (p * a') *
      (x (den false)).coeff 0 ^ (p * a'))) * h_eq_hyp_322 -
    ((x (den false)).coeff 0 ^ (p * a') * ∏ σ, coreArithmeticDef_1616 g a b a₀ false P x (h_witt_hyp_12 σ)) * matrix_linear_eq_lem_8968

public theorem witt_subspace_eq_lem_3142 : IsPrimeLePred94 := by
  intro 𝒞 d₀ d' g e b a a' a₀ α p _ hab P hP R R' hR hR' S _ _ x h_step_hyp_20072 hunit
  let φ : S →ₐ[MatrixLinearNs370.AlgClosureLoc6 p] AlgebraicClosure S :=
    IsScalarTower.toAlgHom (MatrixLinearNs370.AlgClosureLoc6 p) S (AlgebraicClosure S)
  have hφ : Function.Injective φ := φ.toRingHom.injective
  have key := witt_subspace_prop_of_prime_lem_32 (witt_subspace_eq_lem_2866 combinatorics_graph_eq_lem_3088) hab hP hR
    hR' (AlgebraicClosure S)
    (fun l => WittVector.map (φ : S →+* AlgebraicClosure S) (x l))
    (fun i => by rw [witt_eq_of_mvpoly_lem_68, h_step_hyp_20072 i, map_zero])
    (by rw [witt_eq_of_mvpoly_lem_68, WittVector.map_coeff]; exact hunit.map φ)
  rw [witt_eq_of_prime_lem_16, witt_eq_of_prime_lem_16] at key
  exact hφ key

end Arithmetic2.AbelianHeights
