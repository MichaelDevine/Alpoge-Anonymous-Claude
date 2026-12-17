module
public import Proofs.WittVector.WittIntermediateFieldNumberField5

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 NumberField Height Module AuxNs1303

private def AuxNs426.mvpolyDef_179 {ι : Type} [DecidableEq ι] (V : AuxNs426 ι)
    (D : MvPolynomial ι ℤ) : AuxNs426 ι where
  dependent := V.dependent
  eqn := V.eqn
  Δ := V.Δ * D
  matrix_fld_6 := V.matrix_fld_6.mul_right D

private theorem eval_le_of_mvpoly_lem_2 {ι : Type} (F : MvPolynomial ι ℤ) (z : ι → ℤ) (B : ℝ) (hB : 0 ≤ B)
    (hz : ∀ l, aux_sym_5167.aux_sym_17 (z l) ≤ B) :
    aux_sym_5167.aux_sym_17 (eval z F) ≤
      F.totalDegree * B + Real.log (1 + ∑ m ∈ F.support, |((F.coeff m : ℤ) : ℝ)|) := by
  set E := Real.exp B with h_step_41183
  have aux_sym_4735 : 1 ≤ E := Real.one_le_exp hB
  have h_step_18620 : ∀ l, |((z l : ℤ) : ℝ)| ≤ E := by
    intro l
    have h := hz l
    unfold aux_sym_5167.aux_sym_17 at h
    have hpos : 0 < max 1 |((z l : ℤ) : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
    calc |((z l : ℤ) : ℝ)| ≤ max 1 |((z l : ℤ) : ℝ)| := le_max_right _ _
      _ = Real.exp (Real.log (max 1 |((z l : ℤ) : ℝ)|)) := (Real.exp_log hpos).symm
      _ ≤ E := Real.exp_le_exp.mpr h
  set D := F.totalDegree
  set T := ∑ m ∈ F.support, |((F.coeff m : ℤ) : ℝ)|
  have h_step_16576 : ∀ m ∈ F.support, |∏ i ∈ m.support, ((z i : ℤ) : ℝ) ^ m i| ≤ E ^ D := by
    intro m hm
    rw [Finset.abs_prod]
    calc ∏ i ∈ m.support, |((z i : ℤ) : ℝ) ^ m i| ≤ ∏ i ∈ m.support, E ^ m i := by
          gcongr with i
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (h_step_18620 i) _
      _ = E ^ (m.sum fun _ e => e) := by rw [Finset.prod_pow_eq_pow_sum]; rfl
      _ ≤ E ^ D := pow_le_pow_right₀ aux_sym_4735 (le_totalDegree hm)
  have habs : |((eval z F : ℤ) : ℝ)| ≤ T * E ^ D := by
    rw [eval_eq]
    push_cast
    calc _ ≤ ∑ m ∈ F.support, |((F.coeff m : ℤ) : ℝ) * ∏ i ∈ m.support, ((z i : ℤ) : ℝ) ^ m i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ F.support, |((F.coeff m : ℤ) : ℝ)| * E ^ D := Finset.sum_le_sum fun m hm => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h_step_16576 m hm) (abs_nonneg _)
      _ = T * E ^ D := by rw [Finset.sum_mul]
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h_step_10826 : 1 ≤ E ^ D := one_le_pow₀ aux_sym_4735
  have hmax : max 1 |((eval z F : ℤ) : ℝ)| ≤ (1 + T) * E ^ D :=
    max_le (by nlinarith) (by nlinarith)
  unfold aux_sym_5167.aux_sym_17
  calc Real.log (max 1 |((eval z F : ℤ) : ℝ)|) ≤ Real.log ((1 + T) * E ^ D) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
    _ = D * B + Real.log (1 + T) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, h_step_41183, Real.log_exp]
        ring

private theorem aux_sym_3570 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {ω : ι → ℝ}
    {γ γ' : ℝ} {F G : AuxStruct4 K dep} (hF : F ∈ submoduleDef_45 p dep K ω γ) (hG : G ∈ submoduleDef_45 p dep K ω γ') :
    F * G ∈ submoduleDef_45 p dep K ω (γ + γ') := by
  classical
  rw [submoduleDef_45, mem_restrictSupport_iff] at hF hG ⊢
  intro m hm
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (support_mul F G (Finset.mem_coe.mp hm))
  have h₁ : aux_sym_377 p ω m₁ ≤ γ := hF (Finset.mem_coe.mpr hm₁)
  have h₂ : aux_sym_377 p ω m₂ ≤ γ' := hG (Finset.mem_coe.mpr hm₂)
  change aux_sym_377 p ω (m₁ + m₂) ≤ γ + γ'
  simp only [aux_sym_377, map_add] at h₁ h₂ ⊢
  exact add_le_add h₁ h₂

private theorem aux_sym_6652 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {ω : ι → ℝ}
    {γ γ' : ℝ} (h : γ ≤ γ') {F : AuxStruct4 K dep} (hF : F ∈ submoduleDef_45 p dep K ω γ) : F ∈ submoduleDef_45 p dep K ω γ' := by
  rw [submoduleDef_45, mem_restrictSupport_iff] at hF ⊢
  exact fun m hm => (show aux_sym_377 p ω m ≤ γ from hF hm).trans h

private theorem coeff_eq_lem_116 {p : ℕ} {ι K : Type} [Field K] (l : ι) :
    ∃ v : aux_sym_384 (fun _ : ι => 2), v.1 = (l, 0) ∧
      (aux_sym_3790 p (fun _ : ι => 2) K l).coeff 0 = (X v : AuxStruct4 K fun _ : ι => 2) :=
  ⟨⟨(l, 0), by norm_num⟩, rfl, by simp [aux_sym_3790, WittVector.coeff_mk]⟩

private theorem aux_mem_lem_2213 {p : ℕ} [Fact p.Prime] {ι K : Type} [Field K] (l : ι) :
    aux_sym_2528 p (fun _ : ι => 2) K (X l) ∈ submoduleDef_45 p (fun _ : ι => 2) K 1 1 := by
  obtain ⟨v, aux_sym_6589, hu⟩ := coeff_eq_lem_116 (p := p) (K := K) l
  rw [aux_sym_2528, aeval_X, hu, show (2 : ℕ) - 1 = 1 from rfl, pow_one, X_pow_eq_monomial, submoduleDef_45,
    mem_restrictSupport_iff]
  intro m hm
  have hm' := support_monomial_subset (Finset.mem_coe.mp hm)
  rw [Finset.mem_singleton] at hm'
  subst hm'
  change aux_sym_377 p 1 _ ≤ 1
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  simp only [aux_sym_377, aux_sym_3308, Pi.one_apply, one_mul, Finsupp.weight_apply]
  rw [Finsupp.sum_single_index (by simp), aux_sym_6589, nsmul_eq_mul]
  field_simp
  simp

private theorem aux_mem_lem_1158 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    {ω : ι → ℝ} {c γ : ℝ} {T : ι → Prop} {F : AuxStruct4 K dep} (hF : F ∈ submoduleDef_45 p dep K 1 γ)
    (hT : ∀ v ∈ F.vars, T v.1.1) (hω : ∀ l, T l → ω l = c) (hc : 0 ≤ c) :
    F ∈ submoduleDef_45 p dep K ω (c * γ) := by
  rw [submoduleDef_45, mem_restrictSupport_iff] at hF ⊢
  intro m hm
  have h₁ : aux_sym_377 p 1 m ≤ γ := hF hm
  have h₂ : aux_sym_377 p ω m = c * aux_sym_377 p 1 m := by
    simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v aux_sym_6589 => ?_
    rw [hω _ (hT v ((mem_vars_iff_mem_support v).2 ⟨m, Finset.mem_coe.mp hm, aux_sym_6589⟩))]
    simp only [Pi.one_apply]
    ring
  change aux_sym_377 p ω m ≤ c * γ
  rw [h₂]
  exact mul_le_mul_of_nonneg_left h₁ hc

private theorem witt_aeval_eq_of_mvpoly_lem_2 {p : ℕ} [Fact p.Prime] {ι K : Type} [CommRing K] (z : ι → ℤ)
    (F : MvPolynomial ι ℤ) : aeval (wittDef_21 p K z) F = ((eval z F : ℤ) : WittVector p K) := by
  induction F using MvPolynomial.induction_on with
  | C n => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf, wittDef_21]

private theorem witt_coeff_eq_of_prime_lem_4 {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] (n : ℤ) :
    (n : WittVector p K).coeff 0 = (n : K) :=
  map_intCast (WittVector.constantCoeff (p := p) (R := K)) n

private theorem coeff_eq_lem_109 {p : ℕ} {ι S K : Type} [Field K] [CommRing S]
    [Algebra K S] (x : aux_sym_3628 p ι S) (l : ι) :
    ev K (fun _ : ι => 2) x (aux_sym_2528 p (fun _ : ι => 2) K (X l)) = (x l).coeff 0 ^ p := by
  obtain ⟨v, aux_sym_6589, hu⟩ := coeff_eq_lem_116 (p := p) (K := K) l
  rw [aux_sym_2528, aeval_X, hu, show (2 : ℕ) - 1 = 1 from rfl, pow_one, map_pow, ev, aeval_X, aux_sym_6589]

private theorem prime_ne_zero_lem_6 {𝒞 : Cone} {g e b : ℕ} (h_step_6366 : 𝒞.auxDef_208 g e b) (d : ℕ) :
    ∃ p₁ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₁ < p →
      ∀ x : Fin d → aux_sym_3628 p (𝒞.θ ⊕ 𝒞.η) (aux_sym_1256.aux_sym_7932 p), (∀ j, 𝒞.aux_decl_954 (x j)) →
        ∃ P : 𝒞.Φ → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) 𝒞.depth, 𝒞.wittMvpolyPrimeDef_6 p g e b P ∧
          ∀ j, ∃ f, ev (aux_sym_1256.aux_sym_7932 p) _ (x j) (P f) ≠ 0 := by
  obtain ⟨p₀, hp₀⟩ := h_step_6366 d
  refine ⟨p₀, fun p _ hp x hx => ?_⟩
  obtain ⟨P, h₁, h₂, h₃⟩ := hp₀ p hp x hx
  exact ⟨P, ⟨h₁, h₃⟩, h₂⟩

private theorem coeff_aeval_of_mvpoly_lem_13 {p : ℕ} [Fact p.Prime] {ι S : Type} [CommRing S]
    {F G : MvPolynomial ι ℤ} (hFG : F ∣ G) (y : aux_sym_3628 p ι S) (h : IsUnit ((aeval y G).coeff 0)) :
    IsUnit ((aeval y F).coeff 0) := by
  obtain ⟨H, rfl⟩ := hFG
  rw [map_mul, WittVector.mul_coeff_zero] at h
  exact isUnit_of_mul_isUnit_left h

private theorem ne_zero_of_witt_poly_lem {𝒞 : Cone} {d₀ d' g e b a a' k : ℕ} {a₀ : 𝒞.θ} {α : 𝒞.A}
    [DecidableEq (AuxNs1303 𝒞 d₀ d')] (V : AuxNs426 (AuxNs1303 𝒞 d₀ d'))
    (hV : ∀ j, V.Δ * auxDef_3151 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' j ∈
      Ideal.span (Set.range V.eqn))
    (hsplit : wittPolyPrimeDef) (h_step_31441 : wittPrimeCoeffDef_24) {p₁ p₂ p₃ p₄ : ℕ}
    (hp₁ : ∀ (p : ℕ) [Fact p.Prime], p₁ < p →
      ∀ x : Fin d' → aux_sym_3628 p (𝒞.θ ⊕ 𝒞.η) (aux_sym_1256.aux_sym_7932 p), (∀ j, 𝒞.aux_decl_954 (x j)) →
        ∃ P : 𝒞.Φ → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) 𝒞.depth, 𝒞.wittMvpolyPrimeDef_6 p g e b P ∧
          ∀ j, ∃ f, ev (aux_sym_1256.aux_sym_7932 p) _ (x j) (P f) ≠ 0)
    (hp₂ : ∀ (p : ℕ) [Fact p.Prime], p₂ < p → a * b ≤ p →
      ∀ P : 𝒞.Φ → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) 𝒞.depth, 𝒞.wittMvpolyPrimeDef_6 p g e b P →
        ∀ c : Bool, ∃ R, wittPolyPrimeDef_19 (d₀ := d₀) (d' := d') p g a b a' a₀ c P R)
    (hp₃ : ∀ (p : ℕ) [Fact p.Prime], p₃ < p → a * b ≤ p →
      ∀ (P : 𝒞.Φ → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) 𝒞.depth), 𝒞.wittMvpolyPrimeDef_6 p g e b P →
      ∀ R R' : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_7386 𝒞 d₀ d'),
        wittPolyPrimeDef_19 p g a b a' a₀ true P R → wittPolyPrimeDef_19 p g a b a' a₀ false P R' →
        ∀ (S : Type) [Field S] [Algebra (aux_sym_1256.aux_sym_7932 p) S] (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S),
          (∀ i, aeval x (auxDef_3151 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) →
          IsUnit ((aeval x (polyAevalProdDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
          ev (aux_sym_1256.aux_sym_7932 p) _ x (aux_sym_2528 p _ _ (X (aux_sym_195 1)) * R) =
            ev (aux_sym_1256.aux_sym_7932 p) _ x (aux_sym_2528 p _ _ (X (aux_sym_195 0)) * R'))
    (hp₄ : ∀ (p : ℕ) [Fact p.Prime], p₄ < p → a * b ≤ p →
      ∀ (P : 𝒞.Φ → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) 𝒞.depth), 𝒞.wittMvpolyPrimeDef_6 p g e b P →
      ∀ R : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_7386 𝒞 d₀ d'), wittPolyPrimeDef_19 p g a b a' a₀ true P R →
      ∀ (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') (aux_sym_1256.aux_sym_7932 p))
        (ρ : Fin d' → WittVector p (aux_sym_1256.aux_sym_7932 p)),
        (∀ i, aeval x (auxDef_3151 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) →
        IsUnit ((aeval x (polyAevalProdDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
        (polySumDef_4 true).map (wittRingHomEvalDef x) = ∏ σ, (Polynomial.X - Polynomial.C (ρ σ)) →
        (∀ σ, ∃ f, ev (aux_sym_1256.aux_sym_7932 p) _ (wittEvalDef true x (ρ σ)) (P f) ≠ 0) →
        ev (aux_sym_1256.aux_sym_7932 p) _ x R ≠ 0)
    (ζ : AuxNs1303 𝒞 d₀ d' → ℤ)
    (hζ : ∀ i, eval ζ (auxDef_3151 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0)
    (τ : AuxNs1303 𝒞 d₀ d' → ℝ) (τ₀ : ℝ) (hτ : ∀ l, aux_sym_107 true l → τ l = τ₀) (h_step_13602 : 0 ≤ τ₀)
    (hk₁ : p₁ ≤ k) (hk₂ : p₂ ≤ k) (hk₃ : p₃ ≤ k) (hk₄ : p₄ ≤ k) (hab : a * b ≤ k)
    (hka : a' + 2 ≤ k) (p : ℕ) [Fact p.Prime] (hkp : k < p)
    (hM : ¬ (p : ℤ) ∣ eval ζ (V.Δ * polyAevalProdDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)) :
    ∃ P R : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : AuxNs1303 𝒞 d₀ d' => 2),
      P ∈ submoduleDef_45 p _ _ 1 k ∧ R ∈ submoduleDef_45 p _ _ 1 k ∧ P ∈ submoduleDef_45 p _ _ τ (a' * τ₀) ∧
      ev (aux_sym_1256.aux_sym_7932 p) _ (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) ζ) P ≠ 0 ∧
      ∀ (S : Type) [Field S] [Algebra (aux_sym_1256.aux_sym_7932 p) S] (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S),
        (V.mvpolyDef_179 (polyAevalProdDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).aux_decl_954 x →
        ev (aux_sym_1256.aux_sym_7932 p) _ x P = ev (aux_sym_1256.aux_sym_7932 p) _ x (aux_sym_2528 p _ _ (X (aux_sym_195 2)) * R) := by
  classical
  set x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') (aux_sym_1256.aux_sym_7932 p) := wittDef_21 p (aux_sym_1256.aux_sym_7932 p) ζ with hx
  have h_step_17762 : ∀ i, aeval x (auxDef_3151 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0 := by
    intro i
    rw [hx, witt_aeval_eq_of_mvpoly_lem_2, hζ i, Int.cast_zero]
  have hnd : ¬ (p : ℤ) ∣ eval ζ (polyAevalProdDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α) := by
    intro h
    apply hM
    rw [eval_mul]
    exact Dvd.dvd.mul_left h _
  have hunit : IsUnit ((aeval x (polyAevalProdDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) := by
    rw [hx, witt_aeval_eq_of_mvpoly_lem_2, witt_coeff_eq_of_prime_lem_4, isUnit_iff_ne_zero]
    intro h
    exact hnd ((CharP.intCast_eq_zero_iff (aux_sym_1256.aux_sym_7932 p) p _).mp h)
  have h_step_49923 : (X (den true) : mvpolyDef_152 𝒞 d₀ d') ∣
      polyAevalProdDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α := by
    unfold polyAevalProdDef
    exact ((((((dvd_mul_right _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _)
  have h_step_41973 : auxDef_2382 (aux_sym_9797 (polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true) d'
      (aeval (auxDef_9411 true) (𝒞.Δ α))) ∣ polyAevalProdDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α := by
    unfold polyAevalProdDef
    exact (dvd_mul_left _ _).mul_right _
  have hden : IsUnit ((x (den true)).coeff 0) := by
    have := coeff_aeval_of_mvpoly_lem_13 h_step_49923 x hunit
    rwa [aeval_X] at this
  have hΔ := coeff_aeval_of_mvpoly_lem_13 h_step_41973 x hunit
  obtain ⟨ρ, hρ, -, -⟩ := hsplit 𝒞 d₀ d' a₀ α true p (aux_sym_1256.aux_sym_7932 p) x hunit
  have aux_sym_5102 : ∀ σ, ((polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (wittRingHomEvalDef x)).eval
      (ρ σ) = 0 := by
    intro σ
    rw [hρ, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ σ) (by simp)
  have hy : ∀ σ, 𝒞.aux_decl_954 (wittEvalDef true x (ρ σ)) := fun σ =>
    h_step_31441 𝒞 d₀ d' g α p (aux_sym_1256.aux_sym_7932 p) x (ρ σ) (fun i => h_step_17762 (Sum.inl (true, i))) hden hΔ
      (aux_sym_5102 σ)
  obtain ⟨P, h_step_54779, h_step_12843⟩ := hp₁ p (by omega) (fun σ => wittEvalDef true x (ρ σ)) hy
  have hab' : a * b ≤ p := by omega
  obtain ⟨R, hR⟩ := hp₂ p (by omega) hab' P h_step_54779 true
  obtain ⟨R', hR'⟩ := hp₂ p (by omega) hab' P h_step_54779 false
  have h_step_52356 : ((a' : ℝ) + 2) ≤ k := by exact_mod_cast hka
  refine ⟨R, aux_sym_2528 p _ _ (X (aux_sym_195 4)) * aux_sym_2528 p _ _ (X (aux_sym_195 3)) * R' +
    aux_sym_2528 p _ _ (X (aux_sym_195 5)) * R, ?_, ?_, ?_, ?_, ?_⟩
  · exact aux_sym_6652 (by linarith) hR.1
  · have h4 := aux_mem_lem_2213 (p := p) (K := aux_sym_1256.aux_sym_7932 p) (aux_sym_195 4 : AuxNs1303 𝒞 d₀ d')
    have h3 := aux_mem_lem_2213 (p := p) (K := aux_sym_1256.aux_sym_7932 p) (aux_sym_195 3 : AuxNs1303 𝒞 d₀ d')
    have h5 := aux_mem_lem_2213 (p := p) (K := aux_sym_1256.aux_sym_7932 p) (aux_sym_195 5 : AuxNs1303 𝒞 d₀ d')
    refine Submodule.add_mem _ ?_ ?_
    · exact aux_sym_6652 (by linarith) (aux_sym_3570 (aux_sym_3570 h4 h3) hR'.1)
    · exact aux_sym_6652 (by linarith) (aux_sym_3570 h5 hR.1)
  · rw [mul_comm]
    exact aux_mem_lem_1158 hR.1 hR.2.1 hτ h_step_13602
  · exact hp₄ p (by omega) hab' P h_step_54779 R hR x ρ h_step_17762 hunit hρ h_step_12843
  · intro S _ _ y hy'
    have : CharP S p :=
      charP_of_injective_algebraMap (algebraMap (aux_sym_1256.aux_sym_7932 p) S).injective p
    obtain ⟨heq, hu⟩ := hy'
    have hu' : IsUnit ((aeval y (V.Δ * polyAevalProdDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff
        0) := hu
    have h_step_37387 : aeval y V.Δ ≠ 0 := by
      intro h0
      have := coeff_aeval_of_mvpoly_lem_13 (dvd_mul_right V.Δ _) y hu'
      rw [h0, WittVector.zero_coeff] at this
      exact not_isUnit_zero this
    have hUy := coeff_aeval_of_mvpoly_lem_13 (dvd_mul_left _ V.Δ) y hu'
    have h_step_34879 : ∀ j, aeval y (auxDef_3151 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' j) = 0 := by
      intro j
      have hle : Ideal.span (Set.range V.eqn) ≤ RingHom.ker (aeval y).toRingHom :=
        Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact RingHom.mem_ker.mpr (heq i))
      have h0 : aeval y (V.Δ * auxDef_3151 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' j) = 0 :=
        RingHom.mem_ker.mp (hle (hV j))
      rw [map_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_left h_step_37387
    have aux_sym_8526 := hp₃ p (by omega) hab' P h_step_54779 R R' hR hR' S y h_step_34879 hUy
    have h1 := h_step_34879 (Sum.inr (Sum.inr 1))
    have h2 := h_step_34879 (Sum.inr (Sum.inr 2))
    simp only [auxDef_3151, auxDef_5003, map_sub, map_mul, map_add, aeval_X, map_one] at h1 h2
    have h_step_48525 : (y (aux_sym_195 0)).coeff 0 = (y (aux_sym_195 2)).coeff 0 * (y (aux_sym_195 3)).coeff 0 := by
      rw [← WittVector.mul_coeff_zero, sub_eq_zero.mp h1]
    have h2' : (y (aux_sym_195 4)).coeff 0 * (y (aux_sym_195 1)).coeff 0 +
        (y (aux_sym_195 5)).coeff 0 * (y (aux_sym_195 2)).coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, ← WittVector.mul_coeff_zero, ← WittVector.add_coeff_zero,
        sub_eq_zero.mp h2, WittVector.one_coeff_zero]
    have h_step_34589 : ((y (aux_sym_195 4)).coeff 0) ^ p * ((y (aux_sym_195 1)).coeff 0) ^ p +
        ((y (aux_sym_195 5)).coeff 0) ^ p * ((y (aux_sym_195 2)).coeff 0) ^ p = 1 := by
      rw [← mul_pow, ← mul_pow, ← add_pow_char, h2', one_pow]
    have h0p : ((y (aux_sym_195 0)).coeff 0) ^ p =
        ((y (aux_sym_195 2)).coeff 0) ^ p * ((y (aux_sym_195 3)).coeff 0) ^ p := by
      rw [h_step_48525, mul_pow]
    simp only [map_mul, map_add, coeff_eq_lem_109] at aux_sym_8526 ⊢
    linear_combination (-(ev (aux_sym_1256.aux_sym_7932 p) _ y R)) * h_step_34589 +
      ((y (aux_sym_195 4)).coeff 0) ^ p * aux_sym_8526 +
      ((y (aux_sym_195 4)).coeff 0) ^ p * (ev (aux_sym_1256.aux_sym_7932 p) _ y R') * h0p

private theorem aux_sym_6259 {ι K : Type} [CommRing K] (z : ι → ℤ)
    (F : MvPolynomial ι ℤ) : aeval (fun l => (z l : K)) F = ((eval z F : ℤ) : K) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add F G hF hG => simp [hF, hG]
  | mul_X F l hF => simp [hF]

private theorem aux_le_lem_8631 (x : ℤ) : 0 ≤ aux_sym_5167.aux_sym_17 x := Real.log_nonneg (le_max_left _ _)

private theorem log_eq_lem_33 {x : ℤ} (hx : 0 < x) : aux_sym_5167.aux_sym_17 x = Real.log ((x : ℤ) : ℝ) := by
  have h1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  unfold aux_sym_5167.aux_sym_17
  rw [abs_of_pos (by linarith), max_eq_right h1]

private theorem intermediate_field_number_field_ne_zero_lem_2 (hL : primeEvalDef_4) (hS : mvpolyIdealAevalDef_11) (hsplit : wittPolyPrimeDef)
    (hnorm : primeDef_92) (aux_sym_8526 : primeCoeffAevalDef) (hnz : wittPolyPrimeDef_3)
    (h_step_31441 : wittPrimeCoeffDef_24) (h_step_5677 : intermediateFieldNumberFieldFinrankDef_13) (hcone : numberFieldFinrankAevalDef_2)
    (𝒞 : Cone) (g e b : ℕ) (hg : 0 < g) (h_step_6366 : 𝒞.auxDef_208 g e b) (d : ℕ) (ε : ℝ) (hε : 0 < ε)
    (d₀ d' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A) :
    ∃ aux_sym_8737 : ℝ, ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L']
      [Algebra L L'], finrank ℚ L = d₀ → finrank ℚ L' = d' → d' ≤ d →
      ∀ (t : 𝒞.θ → L) (y : 𝒞.η → L'), IntermediateField.adjoin L (Set.range y) = ⊤ →
      (∀ G ∈ 𝒞.I, aeval (𝒞.aux_sym_1161 t y) G = 0) → aeval (𝒞.aux_sym_1161 t y) (𝒞.Δ α) ≠ 0 →
      t a₀ ≠ 0 →
      g * logHeight (fun f => aeval (𝒞.aux_sym_1161 t y) (𝒞.W f)) / finrank ℚ L' ≤
        (e + ε) * logHeight t / finrank ℚ L +
          (g * (Real.log |(discr L : ℝ)| / finrank ℚ L) + aux_sym_8737) := by
  classical
  obtain ⟨a₁, ha₁⟩ := h_step_5677 𝒞 g e d ε hg hε
  set a : ℕ := max a₁ 1 with h_step_6211
  have ha : (1 : ℝ) ≤ a := by exact_mod_cast le_max_right a₁ 1
  obtain ⟨C₁, hC₁⟩ := hcone 𝒞
  obtain ⟨a', p₂, hp₂⟩ := hnorm 𝒞 d₀ d' g e b a a₀
  obtain ⟨p₃, hp₃⟩ := aux_sym_8526 𝒞 d₀ d' g e b a a' a₀ α
  obtain ⟨p₄, hp₄⟩ := hnz 𝒞 d₀ d' g e b a a' a₀ α
  obtain ⟨p₁, hp₁⟩ := prime_ne_zero_lem_6 h_step_6366 d'
  obtain ⟨C, hC⟩ := ha₁ a (le_max_left _ _) d₀ d' a' a₀ α
  obtain ⟨m, V, -, h_step_31131, h_step_46223⟩ := hS (AuxNs1303 𝒞 d₀ d') (auxDef_3009 𝒞 d')
    (auxDef_3151 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a')
  set aux_sym_584 : ℝ := max C 1
  have h_step_49581 : 1 ≤ aux_sym_584 := le_max_right _ _
  have h_step_40364 : C ≤ aux_sym_584 := le_max_left _ _
  set V' : Fin m → AuxNs426 (AuxNs1303 𝒞 d₀ d') :=
    fun s => (V s).mvpolyDef_179 (polyAevalProdDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)
  set k : ℕ := (1 + a * b + (a' + 2) + p₁ + p₂ + p₃ + p₄) + ∑ s, ((V' s).Δ.totalDegree +
    ⌈Real.log (1 + ∑ n ∈ (V' s).Δ.support, |(((V' s).Δ.coeff n : ℤ) : ℝ)|)⌉₊) with hk
  have aux_sym_6142 : 0 < k := by omega
  set η : ℝ := ε * a / (32 * aux_sym_584) with h_step_4823
  have hη : 0 < η := by positivity
  have hJ₀ := fun s => hL (AuxNs1303 𝒞 d₀ d') (V' s) k aux_sym_6142 η hη
  choose J₀ hJ₀ using hJ₀
  set J₁ : ℝ := ∑ s, |J₀ s| + 4 * a' * aux_sym_584 / (ε * a) + 1 with hJ₁
  have h_step_1239 : 0 ≤ ∑ s, |J₀ s| := Finset.sum_nonneg fun s _ => abs_nonneg _
  refine ⟨max C (g * 𝒞.k₁ * J₁ + g * |C₁| + 1), ?_⟩
  intro L L' _ _ _ _ _ h_step_14704 h_step_48712 hd' t y hadj hrel hα ht
  have h_step_16552 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have h_step_35628 : 0 ≤ logHeight t / finrank ℚ L := div_nonneg (logHeight_nonneg _) h_step_16552.le
  have hdisc : 0 ≤ Real.log |(discr L : ℝ)| / finrank ℚ L := by
    refine div_nonneg (Real.log_nonneg ?_) h_step_16552.le
    have h := discr_ne_zero L
    have : (1 : ℤ) ≤ |discr L| := Int.one_le_abs h
    exact_mod_cast this
  by_cases aux_sym_5952 : logHeight t / finrank ℚ L ≤ J₁
  · have h1 := hC₁ L L' t y hrel
    rw [mul_div_assoc] at h1
    have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
    have h_step_3198 : (0 : ℝ) ≤ 𝒞.k₁ := Nat.cast_nonneg _
    have h2 : (g : ℝ) * (logHeight (fun f => aeval (𝒞.aux_sym_1161 t y) (𝒞.W f)) / finrank ℚ L') ≤
        g * (𝒞.k₁ * J₁ + |C₁|) := by
      refine mul_le_mul_of_nonneg_left (h1.trans ?_) hg0
      gcongr
      exact le_abs_self _
    have h3 : 0 ≤ (e + ε) * logHeight t / finrank ℚ L := by
      rw [mul_div_assoc]; exact mul_nonneg (by positivity) h_step_35628
    have h4 : 0 ≤ (g : ℝ) * (Real.log |(discr L : ℝ)| / finrank ℚ L) := mul_nonneg hg0 hdisc
    have h5 := le_max_right C (g * 𝒞.k₁ * J₁ + g * |C₁| + 1)
    rw [mul_div_assoc]
    nlinarith
  · push Not at aux_sym_5952
    by_contra h_step_38176
    push Not at h_step_38176
    have aux_sym_6589 : (e + ε) * (logHeight t / d₀) + g * (Real.log |(discr L : ℝ)| / d₀) + C <
        g * (logHeight (fun f => aeval (𝒞.aux_sym_1161 t y) (𝒞.W f)) / d') := by
      rw [← h_step_14704, ← h_step_48712]
      rw [mul_div_assoc, mul_div_assoc] at h_step_38176
      linarith [le_max_left C (g * 𝒞.k₁ * J₁ + g * |C₁| + 1)]
    obtain ⟨ζ, h_step_22426, h_step_5890, h_step_16593, h_step_13502, h_step_26066, h_step_13609⟩ :=
      hC L L' h_step_14704 h_step_48712 hd' t y hadj hrel hα ht aux_sym_6589
    rw [h_step_14704] at aux_sym_5952 h_step_35628
    set J : ℝ := logHeight t / d₀ with h_step_5234
    obtain ⟨s, aux_sym_1899, h_step_39041⟩ := h_step_46223 ℚ (fun l => (ζ l : ℚ)) (by
      intro j; rw [aux_sym_6259, h_step_22426 j, Int.cast_zero])
    have h_step_1950 : ∀ i, eval ζ ((V s).eqn i) = 0 := by
      intro i; have := aux_sym_1899 i; rw [aux_sym_6259] at this; exact_mod_cast this
    have h_step_19591 : eval ζ (V s).Δ ≠ 0 := by
      intro h; apply h_step_39041; rw [aux_sym_6259, h, Int.cast_zero]
    set J' : ℝ := 8 * aux_sym_584 * (J + 1) with hJ'
    have hJ1 : 1 ≤ J + 1 := by linarith
    have h_step_23322 : aux_sym_584 ≤ aux_sym_584 * (J + 1) := le_mul_of_one_le_right (by linarith) hJ1
    have h_step_55648 : J + 1 ≤ J' :=
      (one_mul (J + 1)).symm.le.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
    have h_step_12633 : 8 ≤ J' := by
      have := mul_le_mul_of_nonneg_left h_step_23322 (show (0 : ℝ) ≤ 8 by norm_num)
      rw [hJ']; linarith
    set τ₀ : ℝ := (aux_sym_5167.aux_sym_17 (ζ (den true)) + aux_sym_584) / J' with h_step_13602
    have h_step_26787 : τ₀ * J' = aux_sym_5167.aux_sym_17 (ζ (den true)) + aux_sym_584 := div_mul_cancel₀ _ (by linarith)
    have h_step_4471 := aux_le_lem_8631 (ζ (den true))
    have h_step_36499 : 0 ≤ τ₀ := div_nonneg (by linarith) (by linarith)
    set τ : AuxNs1303 𝒞 d₀ d' → ℝ := fun l => if aux_sym_107 true l then τ₀ else 1 / 4 with hτ
    have h_step_22909 : ∀ l, aux_sym_5167.aux_sym_17 (ζ l) ≤ aux_sym_584 * (J + 1) := fun l =>
      (h_step_13502 l).trans (mul_le_mul_of_nonneg_right h_step_40364 (by linarith))
    have h_step_2030 := hJ₀ s J' ζ τ (aux_sym_195 2) (a' * τ₀) (eval ζ (V' s).Δ) ?_ ?_ ?_ h_step_16593
      (by positivity) ?_ dvd_rfl ?_ ?_
    · rw [log_eq_lem_33 h_step_16593] at h_step_2030
      have h_step_53726 : η * J' = ε * a * (J + 1) / 4 := by
        rw [h_step_4823, hJ']; field_simp; ring
      have h1 : ((a' : ℝ) * τ₀ + η) * J' = a' * (aux_sym_5167.aux_sym_17 (ζ (den true)) + aux_sym_584) +
          ε * a * (J + 1) / 4 := by
        rw [add_mul, mul_assoc, h_step_26787, h_step_53726]
      rw [h1] at h_step_2030
      have h_step_34576 : 0 < ε * a := by positivity
      have h2 : 4 * a' * aux_sym_584 / (ε * a) < J - 1 := by linarith
      rw [div_lt_iff₀ h_step_34576] at h2
      linarith
    · have : J₀ s ≤ ∑ s, |J₀ s| := (le_abs_self _).trans
        (Finset.single_le_sum (f := fun s => |J₀ s|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ s))
      have : 0 ≤ 4 * a' * aux_sym_584 / (ε * a) := by positivity
      linarith
    · intro l
      by_cases hl : aux_sym_107 true l
      · simp only [hτ, hl, ↓reduceIte]
        refine ⟨?_, h_step_36499, ?_⟩
        · rw [h_step_26787]; linarith [h_step_26066 l hl, h_step_40364]
        · rw [div_le_iff₀ (by linarith), hJ']
          linarith [h_step_22909 (den true)]
      · simp only [hτ, hl, ↓reduceIte]
        refine ⟨?_, by norm_num, le_rfl⟩
        rw [hJ']
        linarith [h_step_22909 l]
    · intro i; exact h_step_1950 i
    · change eval ζ ((V s).Δ * polyAevalProdDef a₀ α) ≠ 0
      rw [eval_mul]; exact mul_ne_zero h_step_19591 h_step_5890
    · have hB : 0 ≤ aux_sym_584 * (J + 1) := mul_nonneg (by linarith) (by linarith)
      have aux_sym_2101 := eval_le_of_mvpoly_lem_2 (V' s).Δ ζ _ hB h_step_22909
      have aux_sym_8921 : ((V' s).Δ.totalDegree : ℝ) +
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
      have h_step_46413 : 0 ≤ Real.log (1 + ∑ n ∈ (V' s).Δ.support, |(((V' s).Δ.coeff n : ℤ) : ℝ)|) :=
        Real.log_nonneg (by linarith)
      have h_step_47511 : (0 : ℝ) ≤ (V' s).Δ.totalDegree := Nat.cast_nonneg _
      have h_step_29197 : aux_sym_584 * (J + 1) ≤ J' := by rw [hJ']; linarith
      have e1 := mul_le_mul_of_nonneg_left h_step_29197 h_step_47511
      have e2 : Real.log (1 + ∑ n ∈ (V' s).Δ.support, |(((V' s).Δ.coeff n : ℤ) : ℝ)|) ≤
          Real.log (1 + ∑ n ∈ (V' s).Δ.support, |(((V' s).Δ.coeff n : ℤ) : ℝ)|) * J' :=
        le_mul_of_one_le_right h_step_46413 (by linarith)
      have aux_sym_7858 := mul_le_mul_of_nonneg_right aux_sym_8921 (show (0 : ℝ) ≤ J' by linarith)
      linarith
    · intro p _ hkp h_step_41104
      exact ne_zero_of_witt_poly_lem (V s) (h_step_31131 s) hsplit h_step_31441 hp₁ hp₂ hp₃ hp₄ ζ h_step_22426 τ τ₀
        (fun l hl => by simp only [hτ, hl, ↓reduceIte]) h_step_36499 (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) p hkp h_step_41104

theorem aux_lem_25947 : auxDef_12744 := by
  intro hL hS hsplit hnorm aux_sym_8526 hnz h_step_31441 h_step_5677 hgen hcone 𝒞 g e b hg h_step_6366 d ε hε
  have key := intermediate_field_number_field_ne_zero_lem_2 hL hS hsplit hnorm aux_sym_8526 hnz h_step_31441 h_step_5677 hcone 𝒞 g e b hg h_step_6366 d ε hε
  choose aux_sym_8737 hCs using key
  refine ⟨∑ i : Fin (d + 1) × Fin (d + 1) × 𝒞.θ × 𝒞.A, |aux_sym_8737 i.1 i.2.1 i.2.2.1 i.2.2.2|,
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
    (f := fun i : Fin (d + 1) × Fin (d + 1) × 𝒞.θ × 𝒞.A => |aux_sym_8737 i.1 i.2.1 i.2.2.1 i.2.2.2|)
    (fun _ _ => abs_nonneg _)
    (Finset.mem_univ (⟨finrank ℚ L, by omega⟩, ⟨finrank ℚ L', by omega⟩, a₀, α)))

end aux_sym_5167.aux_sym_6953
