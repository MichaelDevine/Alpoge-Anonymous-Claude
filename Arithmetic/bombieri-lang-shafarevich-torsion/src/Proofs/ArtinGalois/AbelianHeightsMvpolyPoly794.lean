module
public import Proofs.WittSubspace.AbelianHeightsSystemWittSubspace858

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 NumberField Height Module SharpForm

private def WittSubspaceNs72.mvpolyPolyDef_794 {ι : Type} [DecidableEq ι] (V : WittSubspaceNs72 ι)
    (D : MvPolynomial ι ℤ) : WittSubspaceNs72 ι where
  dependent := V.dependent
  eqn := V.eqn
  Δ := V.Δ * D
  matrix_det_dvd_fld := V.matrix_det_dvd_fld.mul_right D

private theorem log_supp_le_of_mvpoly_poly_lem_4 {ι : Type} (F : MvPolynomial ι ℤ) (z : ι → ℤ) (B : ℝ) (hB : 0 ≤ B)
    (hz : ∀ l, Arithmetic2.artinGaloisDef (z l) ≤ B) :
    Arithmetic2.artinGaloisDef (eval z F) ≤
      F.totalDegree * B + Real.log (1 + ∑ m ∈ F.support, |((F.coeff m : ℤ) : ℝ)|) := by
  set E := Real.exp B with h_step_hyp_46612
  have val_fld_2826 : 1 ≤ E := Real.one_le_exp hB
  have h_abs_hyp_52 : ∀ l, |((z l : ℤ) : ℝ)| ≤ E := by
    intro l
    have h := hz l
    unfold Arithmetic2.artinGaloisDef at h
    have hpos : 0 < max 1 |((z l : ℤ) : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
    calc |((z l : ℤ) : ℝ)| ≤ max 1 |((z l : ℤ) : ℝ)| := le_max_right _ _
      _ = Real.exp (Real.log (max 1 |((z l : ℤ) : ℝ)|)) := (Real.exp_log hpos).symm
      _ ≤ E := Real.exp_le_exp.mpr h
  set D := F.totalDegree
  set T := ∑ m ∈ F.support, |((F.coeff m : ℤ) : ℝ)|
  have h_step_hyp_18768 : ∀ m ∈ F.support, |∏ i ∈ m.support, ((z i : ℤ) : ℝ) ^ m i| ≤ E ^ D := by
    intro m hm
    rw [Finset.abs_prod]
    calc ∏ i ∈ m.support, |((z i : ℤ) : ℝ) ^ m i| ≤ ∏ i ∈ m.support, E ^ m i := by
          gcongr with i
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (h_abs_hyp_52 i) _
      _ = E ^ (m.sum fun _ e => e) := by rw [Finset.prod_pow_eq_pow_sum]; rfl
      _ ≤ E ^ D := pow_le_pow_right₀ val_fld_2826 (le_totalDegree hm)
  have habs : |((eval z F : ℤ) : ℝ)| ≤ T * E ^ D := by
    rw [eval_eq]
    push_cast
    calc _ ≤ ∑ m ∈ F.support, |((F.coeff m : ℤ) : ℝ) * ∏ i ∈ m.support, ((z i : ℤ) : ℝ) ^ m i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ F.support, |((F.coeff m : ℤ) : ℝ)| * E ^ D := Finset.sum_le_sum fun m hm => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h_step_hyp_18768 m hm) (abs_nonneg _)
      _ = T * E ^ D := by rw [Finset.sum_mul]
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h_le_hyp_2940 : 1 ≤ E ^ D := one_le_pow₀ val_fld_2826
  have hmax : max 1 |((eval z F : ℤ) : ℝ)| ≤ (1 + T) * E ^ D :=
    max_le (by nlinarith) (by nlinarith)
  unfold Arithmetic2.artinGaloisDef
  calc Real.log (max 1 |((eval z F : ℤ) : ℝ)|) ≤ Real.log ((1 + T) * E ^ D) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
    _ = D * B + Real.log (1 + T) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, h_step_hyp_46612, Real.log_exp]
        ring

private theorem witt_subspace_mem_lem_190 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {ω : ι → ℝ}
    {γ γ' : ℝ} {F G : CoreArithmeticNs16 K dep} (hF : F ∈ IsSubmoduleAbsLePred p dep K ω γ) (hG : G ∈ IsSubmoduleAbsLePred p dep K ω γ') :
    F * G ∈ IsSubmoduleAbsLePred p dep K ω (γ + γ') := by
  classical
  rw [IsSubmoduleAbsLePred, mem_restrictSupport_iff] at hF hG ⊢
  intro m hm
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (support_mul F G (Finset.mem_coe.mp hm))
  have h₁ : deg_ne_lem p ω m₁ ≤ γ := hF (Finset.mem_coe.mpr hm₁)
  have h₂ : deg_ne_lem p ω m₂ ≤ γ' := hG (Finset.mem_coe.mpr hm₂)
  change deg_ne_lem p ω (m₁ + m₂) ≤ γ + γ'
  simp only [deg_ne_lem, map_add] at h₁ h₂ ⊢
  exact add_le_add h₁ h₂

private theorem witt_subspace_mem_lem_394 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {ω : ι → ℝ}
    {γ γ' : ℝ} (h : γ ≤ γ') {F : CoreArithmeticNs16 K dep} (hF : F ∈ IsSubmoduleAbsLePred p dep K ω γ) : F ∈ IsSubmoduleAbsLePred p dep K ω γ' := by
  rw [IsSubmoduleAbsLePred, mem_restrictSupport_iff] at hF ⊢
  exact fun m hm => (show deg_ne_lem p ω m ≤ γ from hF hm).trans h

private theorem coeff_eq_lem_592 {p : ℕ} {ι K : Type} [Field K] (l : ι) :
    ∃ v : ConvexMeasureNs106 (fun _ : ι => 2), v.1 = (l, 0) ∧
      (threeSiteGhzOrWittVar p (fun _ : ι => 2) K l).coeff 0 = (X v : CoreArithmeticNs16 K fun _ : ι => 2) :=
  ⟨⟨(l, 0), by norm_num⟩, rfl, by simp [threeSiteGhzOrWittVar, WittVector.coeff_mk]⟩

private theorem witt_subspace_mem_lem_518 {p : ℕ} [Fact p.Prime] {ι K : Type} [Field K] (l : ι) :
    IsPolynomialRingsExistsPred102 p (fun _ : ι => 2) K (X l) ∈ IsSubmoduleAbsLePred p (fun _ : ι => 2) K 1 1 := by
  obtain ⟨v, core_arithmetic_eq_lem_15176, hu⟩ := coeff_eq_lem_592 (p := p) (K := K) l
  rw [IsPolynomialRingsExistsPred102, aeval_X, hu, show (2 : ℕ) - 1 = 1 from rfl, pow_one, X_pow_eq_monomial, IsSubmoduleAbsLePred,
    mem_restrictSupport_iff]
  intro m hm
  have hm' := support_monomial_subset (Finset.mem_coe.mp hm)
  rw [Finset.mem_singleton] at hm'
  subst hm'
  change deg_ne_lem p 1 _ ≤ 1
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  simp only [deg_ne_lem, val_iff_lem_160, Pi.one_apply, one_mul, Finsupp.weight_apply]
  rw [Finsupp.sum_single_index (by simp), core_arithmetic_eq_lem_15176, nsmul_eq_mul]
  field_simp
  simp

private theorem witt_subspace_mem_lem_262 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    {ω : ι → ℝ} {c γ : ℝ} {T : ι → Prop} {F : CoreArithmeticNs16 K dep} (hF : F ∈ IsSubmoduleAbsLePred p dep K 1 γ)
    (hT : ∀ v ∈ F.vars, T v.1.1) (hω : ∀ l, T l → ω l = c) (hc : 0 ≤ c) :
    F ∈ IsSubmoduleAbsLePred p dep K ω (c * γ) := by
  rw [IsSubmoduleAbsLePred, mem_restrictSupport_iff] at hF ⊢
  intro m hm
  have h₁ : deg_ne_lem p 1 m ≤ γ := hF hm
  have h₂ : deg_ne_lem p ω m = c * deg_ne_lem p 1 m := by
    simp only [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => ?_
    rw [hω _ (hT v ((mem_vars_iff_mem_support v).2 ⟨m, Finset.mem_coe.mp hm, core_arithmetic_eq_lem_15176⟩))]
    simp only [Pi.one_apply]
    ring
  change deg_ne_lem p ω m ≤ c * γ
  rw [h₂]
  exact mul_le_mul_of_nonneg_left h₁ hc

private theorem witt_eq_of_mvpoly_poly_lem {p : ℕ} [Fact p.Prime] {ι K : Type} [CommRing K] (z : ι → ℤ)
    (F : MvPolynomial ι ℤ) : aeval (wittDef_82 p K z) F = ((eval z F : ℤ) : WittVector p K) := by
  induction F using MvPolynomial.induction_on with
  | C n => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf, wittDef_82]

private theorem witt_coeff_eq_of_prime_lem_6 {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] (n : ℤ) :
    (n : WittVector p K).coeff 0 = (n : K) :=
  map_intCast (WittVector.constantCoeff (p := p) (R := K)) n

private theorem coeff_eq_lem_564 {p : ℕ} {ι S K : Type} [Field K] [CommRing S]
    [Algebra K S] (x : ArtinGaloisNs1088 p ι S) (l : ι) :
    ev K (fun _ : ι => 2) x (IsPolynomialRingsExistsPred102 p (fun _ : ι => 2) K (X l)) = (x l).coeff 0 ^ p := by
  obtain ⟨v, core_arithmetic_eq_lem_15176, hu⟩ := coeff_eq_lem_592 (p := p) (K := K) l
  rw [IsPolynomialRingsExistsPred102, aeval_X, hu, show (2 : ℕ) - 1 = 1 from rfl, pow_one, map_pow, ev, aeval_X, core_arithmetic_eq_lem_15176]

private theorem artin_galois_exists_of_prime_lem_8 {𝒞 : Cone} {g e b : ℕ} (h_step_hyp_7254 : 𝒞.IsWeightedHomogPrimeTotDegExistsPred g e b) (d : ℕ) :
    ∃ p₁ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₁ < p →
      ∀ x : Fin d → ArtinGaloisNs1088 p (𝒞.θ ⊕ 𝒞.η) (MatrixLinearNs370.AlgClosureLoc6 p), (∀ j, 𝒞.IsWittSubspacePropPred52 (x j)) →
        ∃ P : 𝒞.Φ → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) 𝒞.depth, 𝒞.IsPrimePropPred4 p g e b P ∧
          ∀ j, ∃ f, ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (x j) (P f) ≠ 0 := by
  obtain ⟨p₀, hp₀⟩ := h_step_hyp_7254 d
  refine ⟨p₀, fun p _ hp x hx => ?_⟩
  obtain ⟨P, h₁, h₂, h₃⟩ := hp₀ p hp x hx
  exact ⟨P, ⟨h₁, h₃⟩, h₂⟩

private theorem coeff_prop_of_mvpoly_poly_lem_76 {p : ℕ} [Fact p.Prime] {ι S : Type} [CommRing S]
    {F G : MvPolynomial ι ℤ} (hFG : F ∣ G) (y : ArtinGaloisNs1088 p ι S) (h : IsUnit ((aeval y G).coeff 0)) :
    IsUnit ((aeval y F).coeff 0) := by
  obtain ⟨H, rfl⟩ := hFG
  rw [map_mul, WittVector.mul_coeff_zero] at h
  exact isUnit_of_mul_isUnit_left h

private theorem artin_galois_prop_lem_276 {𝒞 : Cone} {d₀ d' g e b a a' k : ℕ} {a₀ : 𝒞.θ} {α : 𝒞.A}
    [DecidableEq (SharpForm 𝒞 d₀ d')] (V : WittSubspaceNs72 (SharpForm 𝒞 d₀ d'))
    (hV : ∀ j, V.Δ * absDef_142 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' j ∈
      Ideal.span (Set.range V.eqn))
    (hsplit : IsPrimeEqPred2) (h_mem_hyp_2430 : IsWittPrimeEqPred2) {p₁ p₂ p₃ p₄ : ℕ}
    (hp₁ : ∀ (p : ℕ) [Fact p.Prime], p₁ < p →
      ∀ x : Fin d' → ArtinGaloisNs1088 p (𝒞.θ ⊕ 𝒞.η) (MatrixLinearNs370.AlgClosureLoc6 p), (∀ j, 𝒞.IsWittSubspacePropPred52 (x j)) →
        ∃ P : 𝒞.Φ → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) 𝒞.depth, 𝒞.IsPrimePropPred4 p g e b P ∧
          ∀ j, ∃ f, ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (x j) (P f) ≠ 0)
    (hp₂ : ∀ (p : ℕ) [Fact p.Prime], p₂ < p → a * b ≤ p →
      ∀ P : 𝒞.Φ → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) 𝒞.depth, 𝒞.IsPrimePropPred4 p g e b P →
        ∀ c : Bool, ∃ R, IsPrimePropPred34 (d₀ := d₀) (d' := d') p g a b a' a₀ c P R)
    (hp₃ : ∀ (p : ℕ) [Fact p.Prime], p₃ < p → a * b ≤ p →
      ∀ (P : 𝒞.Φ → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) 𝒞.depth), 𝒞.IsPrimePropPred4 p g e b P →
      ∀ R R' : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (primeDef_182 𝒞 d₀ d'),
        IsPrimePropPred34 p g a b a' a₀ true P R → IsPrimePropPred34 p g a b a' a₀ false P R' →
        ∀ (S : Type) [Field S] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S] (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S),
          (∀ i, aeval x (absDef_142 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) →
          IsUnit ((aeval x (polyDerivProdDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
          ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x (IsPolynomialRingsExistsPred102 p _ _ (X (norm_iff_lem 1)) * R) =
            ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x (IsPolynomialRingsExistsPred102 p _ _ (X (norm_iff_lem 0)) * R'))
    (hp₄ : ∀ (p : ℕ) [Fact p.Prime], p₄ < p → a * b ≤ p →
      ∀ (P : 𝒞.Φ → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) 𝒞.depth), 𝒞.IsPrimePropPred4 p g e b P →
      ∀ R : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (primeDef_182 𝒞 d₀ d'), IsPrimePropPred34 p g a b a' a₀ true P R →
      ∀ (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') (MatrixLinearNs370.AlgClosureLoc6 p))
        (ρ : Fin d' → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)),
        (∀ i, aeval x (absDef_142 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) →
        IsUnit ((aeval x (polyDerivProdDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
        (polySumDef true).map (wittDef_36 x) = ∏ σ, (Polynomial.X - Polynomial.C (ρ σ)) →
        (∀ σ, ∃ f, ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittDef_32 true x (ρ σ)) (P f) ≠ 0) →
        ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x R ≠ 0)
    (ζ : SharpForm 𝒞 d₀ d' → ℤ)
    (hζ : ∀ i, eval ζ (absDef_142 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0)
    (τ : SharpForm 𝒞 d₀ d' → ℝ) (τ₀ : ℝ) (hτ : ∀ l, absDef_4 true l → τ l = τ₀) (h_step_hyp_15398 : 0 ≤ τ₀)
    (hk₁ : p₁ ≤ k) (hk₂ : p₂ ≤ k) (hk₃ : p₃ ≤ k) (hk₄ : p₄ ≤ k) (hab : a * b ≤ k)
    (hka : a' + 2 ≤ k) (p : ℕ) [Fact p.Prime] (hkp : k < p)
    (hM : ¬ (p : ℤ) ∣ eval ζ (V.Δ * polyDerivProdDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)) :
    ∃ P R : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : SharpForm 𝒞 d₀ d' => 2),
      P ∈ IsSubmoduleAbsLePred p _ _ 1 k ∧ R ∈ IsSubmoduleAbsLePred p _ _ 1 k ∧ P ∈ IsSubmoduleAbsLePred p _ _ τ (a' * τ₀) ∧
      ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) ζ) P ≠ 0 ∧
      ∀ (S : Type) [Field S] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S] (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S),
        (V.mvpolyPolyDef_794 (polyDerivProdDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).IsWittSubspacePropPred52 x →
        ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x P = ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x (IsPolynomialRingsExistsPred102 p _ _ (X (norm_iff_lem 2)) * R) := by
  classical
  set x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') (MatrixLinearNs370.AlgClosureLoc6 p) := wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) ζ with hx
  have h_step_hyp_20072 : ∀ i, aeval x (absDef_142 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0 := by
    intro i
    rw [hx, witt_eq_of_mvpoly_poly_lem, hζ i, Int.cast_zero]
  have hnd : ¬ (p : ℤ) ∣ eval ζ (polyDerivProdDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α) := by
    intro h
    apply hM
    rw [eval_mul]
    exact Dvd.dvd.mul_left h _
  have hunit : IsUnit ((aeval x (polyDerivProdDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) := by
    rw [hx, witt_eq_of_mvpoly_poly_lem, witt_coeff_eq_of_prime_lem_6, isUnit_iff_ne_zero]
    intro h
    exact hnd ((CharP.intCast_eq_zero_iff (MatrixLinearNs370.AlgClosureLoc6 p) p _).mp h)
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
    · exact witt_subspace_mem_lem_394 (by linarith) (witt_subspace_mem_lem_190 (witt_subspace_mem_lem_190 h4 h3) hR'.1)
    · exact witt_subspace_mem_lem_394 (by linarith) (witt_subspace_mem_lem_190 h5 hR.1)
  · rw [mul_comm]
    exact witt_subspace_mem_lem_262 hR.1 hR.2.1 hτ h_step_hyp_15398
  · exact hp₄ p (by omega) hab' P h_step_hyp_61874 R hR x ρ h_step_hyp_20072 hunit hρ h_step_hyp_14566
  · intro S _ _ y hy'
    have : CharP S p :=
      charP_of_injective_algebraMap (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) S).injective p
    obtain ⟨heq, hu⟩ := hy'
    have hu' : IsUnit ((aeval y (V.Δ * polyDerivProdDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff
        0) := hu
    have h_ne_zero_hyp_1348 : aeval y V.Δ ≠ 0 := by
      intro h0
      have := coeff_prop_of_mvpoly_poly_lem_76 (dvd_mul_right V.Δ _) y hu'
      rw [h0, WittVector.zero_coeff] at this
      exact not_isUnit_zero this
    have hUy := coeff_prop_of_mvpoly_poly_lem_76 (dvd_mul_left _ V.Δ) y hu'
    have h_step_hyp_39478 : ∀ j, aeval y (absDef_142 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' j) = 0 := by
      intro j
      have hle : Ideal.span (Set.range V.eqn) ≤ RingHom.ker (aeval y).toRingHom :=
        Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact RingHom.mem_ker.mpr (heq i))
      have h0 : aeval y (V.Δ * absDef_142 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' j) = 0 :=
        RingHom.mem_ker.mp (hle (hV j))
      rw [map_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_left h_ne_zero_hyp_1348
    have coreArithmeticDef_2274 := hp₃ p (by omega) hab' P h_step_hyp_61874 R R' hR hR' S y h_step_hyp_39478 hUy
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
    simp only [map_mul, map_add, coeff_eq_lem_564] at coreArithmeticDef_2274 ⊢
    linear_combination (-(ev (MatrixLinearNs370.AlgClosureLoc6 p) _ y R)) * h_coeff_sum_eq_hyp_2 +
      ((y (norm_iff_lem 4)).coeff 0) ^ p * coreArithmeticDef_2274 +
      ((y (norm_iff_lem 4)).coeff 0) ^ p * (ev (MatrixLinearNs370.AlgClosureLoc6 p) _ y R') * h0p

private theorem witt_subspace_eq_of_mvpoly_poly_lem_244 {ι K : Type} [CommRing K] (z : ι → ℤ)
    (F : MvPolynomial ι ℤ) : aeval (fun l => (z l : K)) F = ((eval z F : ℤ) : K) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add F G hF hG => simp [hF, hG]
  | mul_X F l hF => simp [hF]

private theorem log_le_lem_1324 (x : ℤ) : 0 ≤ Arithmetic2.artinGaloisDef x := Real.log_nonneg (le_max_left _ _)

private theorem log_le_lem_416 {x : ℤ} (hx : 0 < x) : Arithmetic2.artinGaloisDef x = Real.log ((x : ℤ) : ℝ) := by
  have h1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  unfold Arithmetic2.artinGaloisDef
  rw [abs_of_pos (by linarith), max_eq_right h1]

private theorem FinrankStruct104 (hL : PrimeStruct66) (hS : MvpolyPolyIdealStruct120) (hsplit : IsPrimeEqPred2)
    (hnorm : IsPrimeExistsPred116) (coreArithmeticDef_2274 : IsPrimeExistsPred84) (hnz : IsWittPrimeExistsPred2)
    (h_mem_hyp_2430 : IsWittPrimeEqPred2) (h_step_hyp_6498 : IsFinrankExistsPred50) (hcone : IsLogHeightFinrankExistsPred12)
    (𝒞 : Cone) (g e b : ℕ) (hg : 0 < g) (h_step_hyp_7254 : 𝒞.IsWeightedHomogPrimeTotDegExistsPred g e b) (d : ℕ) (ε : ℝ) (hε : 0 < ε)
    (d₀ d' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A) :
    ∃ LinearRecurrenceNs138 : ℝ, ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L']
      [Algebra L L'], finrank ℚ L = d₀ → finrank ℚ L' = d' → d' ≤ d →
      ∀ (t : 𝒞.θ → L) (y : 𝒞.η → L'), IntermediateField.adjoin L (Set.range y) = ⊤ →
      (∀ G ∈ 𝒞.I, aeval (𝒞.abelianHeightsDef_86 t y) G = 0) → aeval (𝒞.abelianHeightsDef_86 t y) (𝒞.Δ α) ≠ 0 →
      t a₀ ≠ 0 →
      g * logHeight (fun f => aeval (𝒞.abelianHeightsDef_86 t y) (𝒞.W f)) / finrank ℚ L' ≤
        (e + ε) * logHeight t / finrank ℚ L +
          (g * (Real.log |(discr L : ℝ)| / finrank ℚ L) + LinearRecurrenceNs138) := by
  classical
  obtain ⟨a₁, ha₁⟩ := h_step_hyp_6498 𝒞 g e d ε hg hε
  set a : ℕ := max a₁ 1 with h_step_hyp_7092
  have ha : (1 : ℝ) ≤ a := by exact_mod_cast le_max_right a₁ 1
  obtain ⟨C₁, hC₁⟩ := hcone 𝒞
  obtain ⟨a', p₂, hp₂⟩ := hnorm 𝒞 d₀ d' g e b a a₀
  obtain ⟨p₃, hp₃⟩ := coreArithmeticDef_2274 𝒞 d₀ d' g e b a a' a₀ α
  obtain ⟨p₄, hp₄⟩ := hnz 𝒞 d₀ d' g e b a a' a₀ α
  obtain ⟨p₁, hp₁⟩ := artin_galois_exists_of_prime_lem_8 h_step_hyp_7254 d'
  obtain ⟨C, hC⟩ := ha₁ a (le_max_left _ _) d₀ d' a' a₀ α
  obtain ⟨m, V, -, h_step_hyp_35314, h_step_hyp_52216⟩ := hS (SharpForm 𝒞 d₀ d') (absSumDef_4 𝒞 d')
    (absDef_142 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a')
  set PolynomialRingsPointsNs : ℝ := max C 1
  have h_le_hyp_13700 : 1 ≤ PolynomialRingsPointsNs := le_max_right _ _
  have h_le_hyp_11276 : C ≤ PolynomialRingsPointsNs := le_max_left _ _
  set V' : Fin m → WittSubspaceNs72 (SharpForm 𝒞 d₀ d') :=
    fun s => (V s).mvpolyPolyDef_794 (polyDerivProdDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)
  set k : ℕ := (1 + a * b + (a' + 2) + p₁ + p₂ + p₃ + p₄) + ∑ s, ((V' s).Δ.totalDegree +
    ⌈Real.log (1 + ∑ n ∈ (V' s).Δ.support, |(((V' s).Δ.coeff n : ℤ) : ℝ)|)⌉₊) with hk
  have core_arithmetic_exists_lem_758 : 0 < k := by omega
  set η : ℝ := ε * a / (32 * PolynomialRingsPointsNs) with h_step_hyp_5492
  have hη : 0 < η := by positivity
  have hJ₀ := fun s => hL (SharpForm 𝒞 d₀ d') (V' s) k core_arithmetic_exists_lem_758 η hη
  choose J₀ hJ₀ using hJ₀
  set J₁ : ℝ := ∑ s, |J₀ s| + 4 * a' * PolynomialRingsPointsNs / (ε * a) + 1 with hJ₁
  have h_step_hyp_1454 : 0 ≤ ∑ s, |J₀ s| := Finset.sum_nonneg fun s _ => abs_nonneg _
  refine ⟨max C (g * 𝒞.k₁ * J₁ + g * |C₁| + 1), ?_⟩
  intro L L' _ _ _ _ _ h_le_hyp_4022 h_lt_hyp_2014 hd' t y hadj hrel hα ht
  have h_finrank_lt_hyp_10 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have h_lt_hyp_1466 : 0 ≤ logHeight t / finrank ℚ L := div_nonneg (logHeight_nonneg _) h_finrank_lt_hyp_10.le
  have hdisc : 0 ≤ Real.log |(discr L : ℝ)| / finrank ℚ L := by
    refine div_nonneg (Real.log_nonneg ?_) h_finrank_lt_hyp_10.le
    have h := discr_ne_zero L
    have : (1 : ℤ) ≤ |discr L| := Int.one_le_abs h
    exact_mod_cast this
  by_cases matrix_eq_zero_lem_168 : logHeight t / finrank ℚ L ≤ J₁
  · have h1 := hC₁ L L' t y hrel
    rw [mul_div_assoc] at h1
    have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
    have h_le_hyp_906 : (0 : ℝ) ≤ 𝒞.k₁ := Nat.cast_nonneg _
    have h2 : (g : ℝ) * (logHeight (fun f => aeval (𝒞.abelianHeightsDef_86 t y) (𝒞.W f)) / finrank ℚ L') ≤
        g * (𝒞.k₁ * J₁ + |C₁|) := by
      refine mul_le_mul_of_nonneg_left (h1.trans ?_) hg0
      gcongr
      exact le_abs_self _
    have h3 : 0 ≤ (e + ε) * logHeight t / finrank ℚ L := by
      rw [mul_div_assoc]; exact mul_nonneg (by positivity) h_lt_hyp_1466
    have h4 : 0 ≤ (g : ℝ) * (Real.log |(discr L : ℝ)| / finrank ℚ L) := mul_nonneg hg0 hdisc
    have h5 := le_max_right C (g * 𝒞.k₁ * J₁ + g * |C₁| + 1)
    rw [mul_div_assoc]
    nlinarith
  · push Not at matrix_eq_zero_lem_168
    by_contra h_step_hyp_43232
    push Not at h_step_hyp_43232
    have core_arithmetic_eq_lem_15176 : (e + ε) * (logHeight t / d₀) + g * (Real.log |(discr L : ℝ)| / d₀) + C <
        g * (logHeight (fun f => aeval (𝒞.abelianHeightsDef_86 t y) (𝒞.W f)) / d') := by
      rw [← h_le_hyp_4022, ← h_lt_hyp_2014]
      rw [mul_div_assoc, mul_div_assoc] at h_step_hyp_43232
      linarith [le_max_left C (g * 𝒞.k₁ * J₁ + g * |C₁| + 1)]
    obtain ⟨ζ, h_step_hyp_25356, h_step_hyp_6742, h_step_hyp_18788, h_step_hyp_15280, h_step_hyp_29496, h_step_hyp_15406⟩ :=
      hC L L' h_le_hyp_4022 h_lt_hyp_2014 hd' t y hadj hrel hα ht core_arithmetic_eq_lem_15176
    rw [h_le_hyp_4022] at matrix_eq_zero_lem_168 h_lt_hyp_1466
    set J : ℝ := logHeight t / d₀ with h_log_height_sum_hyp_2
    obtain ⟨s, det_eq_lem_56, h_step_hyp_44192⟩ := h_step_hyp_52216 ℚ (fun l => (ζ l : ℚ)) (by
      intro j; rw [witt_subspace_eq_of_mvpoly_poly_lem_244, h_step_hyp_25356 j, Int.cast_zero])
    have h_step_hyp_2274 : ∀ i, eval ζ ((V s).eqn i) = 0 := by
      intro i; have := det_eq_lem_56 i; rw [witt_subspace_eq_of_mvpoly_poly_lem_244] at this; exact_mod_cast this
    have h_step_hyp_22152 : eval ζ (V s).Δ ≠ 0 := by
      intro h; apply h_step_hyp_44192; rw [witt_subspace_eq_of_mvpoly_poly_lem_244, h, Int.cast_zero]
    set J' : ℝ := 8 * PolynomialRingsPointsNs * (J + 1) with hJ'
    have hJ1 : 1 ≤ J + 1 := by linarith
    have h_abs_le_hyp_124 : PolynomialRingsPointsNs ≤ PolynomialRingsPointsNs * (J + 1) := le_mul_of_one_le_right (by linarith) hJ1
    have h_step_hyp_62864 : J + 1 ≤ J' :=
      (one_mul (J + 1)).symm.le.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
    have h_le_hyp_3472 : 8 ≤ J' := by
      have := mul_le_mul_of_nonneg_left h_abs_le_hyp_124 (show (0 : ℝ) ≤ 8 by norm_num)
      rw [hJ']; linarith
    set τ₀ : ℝ := (Arithmetic2.artinGaloisDef (ζ (den true)) + PolynomialRingsPointsNs) / J' with h_step_hyp_15398
    have h_step_hyp_30348 : τ₀ * J' = Arithmetic2.artinGaloisDef (ζ (den true)) + PolynomialRingsPointsNs := div_mul_cancel₀ _ (by linarith)
    have h_step_hyp_5078 := log_le_lem_1324 (ζ (den true))
    have h_le_hyp_10232 : 0 ≤ τ₀ := div_nonneg (by linarith) (by linarith)
    set τ : SharpForm 𝒞 d₀ d' → ℝ := fun l => if absDef_4 true l then τ₀ else 1 / 4 with hτ
    have h_le_hyp_6374 : ∀ l, Arithmetic2.artinGaloisDef (ζ l) ≤ PolynomialRingsPointsNs * (J + 1) := fun l =>
      (h_step_hyp_15280 l).trans (mul_le_mul_of_nonneg_right h_le_hyp_11276 (by linarith))
    have h_eq_hyp_322 := hJ₀ s J' ζ τ (norm_iff_lem 2) (a' * τ₀) (eval ζ (V' s).Δ) ?_ ?_ ?_ h_step_hyp_18788
      (by positivity) ?_ dvd_rfl ?_ ?_
    · rw [log_le_lem_416 h_step_hyp_18788] at h_eq_hyp_322
      have h_step_hyp_60698 : η * J' = ε * a * (J + 1) / 4 := by
        rw [h_step_hyp_5492, hJ']; field_simp; ring
      have h1 : ((a' : ℝ) * τ₀ + η) * J' = a' * (Arithmetic2.artinGaloisDef (ζ (den true)) + PolynomialRingsPointsNs) +
          ε * a * (J + 1) / 4 := by
        rw [add_mul, mul_assoc, h_step_hyp_30348, h_step_hyp_60698]
      rw [h1] at h_eq_hyp_322
      have h_eq_hyp_6022 : 0 < ε * a := by positivity
      have h2 : 4 * a' * PolynomialRingsPointsNs / (ε * a) < J - 1 := by linarith
      rw [div_lt_iff₀ h_eq_hyp_6022] at h2
      linarith
    · have : J₀ s ≤ ∑ s, |J₀ s| := (le_abs_self _).trans
        (Finset.single_le_sum (f := fun s => |J₀ s|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ s))
      have : 0 ≤ 4 * a' * PolynomialRingsPointsNs / (ε * a) := by positivity
      linarith
    · intro l
      by_cases hl : absDef_4 true l
      · simp only [hτ, hl, ↓reduceIte]
        refine ⟨?_, h_le_hyp_10232, ?_⟩
        · rw [h_step_hyp_30348]; linarith [h_step_hyp_29496 l hl, h_le_hyp_11276]
        · rw [div_le_iff₀ (by linarith), hJ']
          linarith [h_le_hyp_6374 (den true)]
      · simp only [hτ, hl, ↓reduceIte]
        refine ⟨?_, by norm_num, le_rfl⟩
        rw [hJ']
        linarith [h_le_hyp_6374 l]
    · intro i; exact h_step_hyp_2274 i
    · change eval ζ ((V s).Δ * polyDerivProdDef a₀ α) ≠ 0
      rw [eval_mul]; exact mul_ne_zero h_step_hyp_22152 h_step_hyp_6742
    · have hB : 0 ≤ PolynomialRingsPointsNs * (J + 1) := mul_nonneg (by linarith) (by linarith)
      have combinatorics_graph_ne_zero_lem_98 := log_supp_le_of_mvpoly_poly_lem_4 (V' s).Δ ζ _ hB h_le_hyp_6374
      have IsPolyCoeffNatDegLePred6 : ((V' s).Δ.totalDegree : ℝ) +
          Real.log (1 + ∑ n ∈ (V' s).Δ.support, |(((V' s).Δ.coeff n : ℤ) : ℝ)|) ≤ k := by
        have h1 := Finset.single_le_sum (f := fun s => (V' s).Δ.totalDegree +
          ⌈Real.log (1 + ∑ n ∈ (V' s).Δ.support, |(((V' s).Δ.coeff n : ℤ) : ℝ)|)⌉₊)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
        have h2 := Nat.le_ceil (Real.log (1 + ∑ n ∈ (V' s).Δ.support,
          |(((V' s).Δ.coeff n : ℤ) : ℝ)|))
        have h3 : (V' s).Δ.totalDegree + ⌈Real.log (1 + ∑ n ∈ (V' s).Δ.support,
            |(((V' s).Δ.coeff n : ℤ) : ℝ)|)⌉₊ ≤ k := by
          omega
        have h4 : (((V' s).Δ.totalDegree + ⌈Real.log (1 + ∑ n ∈ (V' s).Δ.support,
            |(((V' s).Δ.coeff n : ℤ) : ℝ)|)⌉₊ : ℕ) : ℝ) ≤ k := by exact_mod_cast h3
        push_cast at h4
        linarith
      have hs0 : 0 ≤ ∑ n ∈ (V' s).Δ.support, |(((V' s).Δ.coeff n : ℤ) : ℝ)| :=
        Finset.sum_nonneg (fun n _ => abs_nonneg _)
      have h_log_le_hyp_998 : 0 ≤ Real.log (1 + ∑ n ∈ (V' s).Δ.support, |(((V' s).Δ.coeff n : ℤ) : ℝ)|) :=
        Real.log_nonneg (by linarith)
      have h_step_hyp_53686 : (0 : ℝ) ≤ (V' s).Δ.totalDegree := Nat.cast_nonneg _
      have h_le_hyp_8136 : PolynomialRingsPointsNs * (J + 1) ≤ J' := by rw [hJ']; linarith
      have e1 := mul_le_mul_of_nonneg_left h_le_hyp_8136 h_step_hyp_53686
      have e2 : Real.log (1 + ∑ n ∈ (V' s).Δ.support, |(((V' s).Δ.coeff n : ℤ) : ℝ)|) ≤
          Real.log (1 + ∑ n ∈ (V' s).Δ.support, |(((V' s).Δ.coeff n : ℤ) : ℝ)|) * J' :=
        le_mul_of_one_le_right h_log_le_hyp_998 (by linarith)
      have matrix_linear_eq_lem_9940 := mul_le_mul_of_nonneg_right IsPolyCoeffNatDegLePred6 (show (0 : ℝ) ≤ J' by linarith)
      linarith
    · intro p _ hkp h_not_hyp_164
      exact artin_galois_prop_lem_276 (V s) (h_step_hyp_35314 s) hsplit h_mem_hyp_2430 hp₁ hp₂ hp₃ hp₄ ζ h_step_hyp_25356 τ τ₀
        (fun l hl => by simp only [hτ, hl, ↓reduceIte]) h_le_hyp_10232 (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) p hkp h_not_hyp_164

theorem artin_galois_eq_lem_8176 : IsWittSubspaceEqPred1414 := by
  intro hL hS hsplit hnorm coreArithmeticDef_2274 hnz h_mem_hyp_2430 h_step_hyp_6498 hgen hcone 𝒞 g e b hg h_step_hyp_7254 d ε hε
  have key := FinrankStruct104 hL hS hsplit hnorm coreArithmeticDef_2274 hnz h_mem_hyp_2430 h_step_hyp_6498 hcone 𝒞 g e b hg h_step_hyp_7254 d ε hε
  choose LinearRecurrenceNs138 hCs using key
  refine ⟨∑ i : Fin (d + 1) × Fin (d + 1) × 𝒞.θ × 𝒞.A, |LinearRecurrenceNs138 i.1 i.2.1 i.2.2.1 i.2.2.2|,
    hgen 𝒞 g e d ε _ ?_⟩
  intro L L' _ _ _ _ _ hd' t y hadj hrel hΔ ht
  obtain ⟨α, hα⟩ := hΔ
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, t a₀ ≠ 0 := by
    by_contra h; push Not at h; exact ht (funext h)
  have hd₀ : finrank ℚ L ≤ finrank ℚ L' :=
    LinearMap.finrank_le_finrank_of_injective
      (f := (algebraMap L L').toRatAlgHom.toLinearMap) (algebraMap L L').injective
  have h1 := hCs (finrank ℚ L) (finrank ℚ L') a₀ α L L' rfl rfl hd' t y hadj hrel hα ha₀
  refine h1.trans ?_
  gcongr
  exact (le_abs_self _).trans (Finset.single_le_sum
    (f := fun i : Fin (d + 1) × Fin (d + 1) × 𝒞.θ × 𝒞.A => |LinearRecurrenceNs138 i.1 i.2.1 i.2.2.1 i.2.2.2|)
    (fun _ _ => abs_nonneg _)
    (Finset.mem_univ (⟨finrank ℚ L, by omega⟩, ⟨finrank ℚ L', by omega⟩, a₀, α)))

end Arithmetic2.AbelianHeights
