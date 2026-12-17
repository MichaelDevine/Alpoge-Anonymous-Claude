module
public import Proofs.WittVector.WittIntermediateFieldNumberField
public import Proofs.WittVector.WittMvpolyPolyEq20
public import Proofs.WittVector.WittMvpolyPolyEq12
public import Proofs.WittVector.WittPolyMatrix

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 AuxNs1303 WittMvpolyNs10

section Main

variable {𝒞 : Cone} {d₀ d' : ℕ} {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem eval_eq_of_witt_poly_lem (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S) (ρ : WittVector p S)
    (q r : Polynomial (mvpolyDef_152 𝒞 d₀ d')) :
    auxDef_5564 x ρ (q.comp r) = (q.map (wittRingHomEvalDef x)).eval (auxDef_5564 x ρ r) := by
  simp [auxDef_5564, Polynomial.map_comp, Polynomial.eval_comp]

private theorem aeval_eq_of_witt_mvpoly_lem (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S) (ρ : WittVector p S)
    (f : 𝒞.θ ⊕ 𝒞.η → Polynomial (mvpolyDef_152 𝒞 d₀ d'))
    (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    auxDef_5564 x ρ (aeval f G) = aeval (fun v => auxDef_5564 x ρ (f v)) G := by
  induction G using MvPolynomial.induction_on with
  | C n => simp
  | add G H hG hH => simp [hG, hH]
  | mul_X G v hG => simp [hG]

private theorem aeval_eq_of_witt_mvpoly_lem_2 (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S) (c : Bool)
    (ρ : WittVector p S) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    auxDef_5564 x ρ (aeval (auxDef_9411 c) G) = aeval (wittEvalDef c x ρ) G :=
  aeval_eq_of_witt_mvpoly_lem x ρ _ G

private theorem coeff_eval_lem_4 (q : Polynomial (WittVector p S)) (r : WittVector p S) :
    (q.eval r).coeff 0 = (q.map WittVector.constantCoeff).eval (r.coeff 0) := by
  rw [← WittVector.constantCoeff_apply, ← WittVector.constantCoeff_apply, Polynomial.eval_map,
    ← Polynomial.eval₂_id, Polynomial.hom_eval₂, RingHom.comp_id]

private theorem coeff_prod_eq_of_witt_lem (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S) (c : Bool)
    (ρ : Fin d' → WittVector p S)
    (hρ : ∀ h : Polynomial (WittVector p S),
      aux_sym_9797 ((polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (wittRingHomEvalDef x)) d' h =
        ∏ σ, h.eval (ρ σ))
    (h : Polynomial (mvpolyDef_152 𝒞 d₀ d')) :
    (wittRingHomEvalDef x (aux_sym_9797 (polySumDef_4 c) d' h)).coeff 0 = ∏ σ, (auxDef_5564 x (ρ σ) h).coeff 0 := by
  rw [eq_of_poly_ring_hom_lem_37 _ (poly_lem_93 c), hρ, ← WittVector.constantCoeff_apply, map_prod]
  rfl

private theorem eq_zero_of_aeval_lem_3 (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S)
    (h₁ : IsUnit (x (den true)))
    (h₂ : IsUnit (x (den false))) (h₃ : IsUnit (x auxDef_3142)) (E : mvpolyDef_152 𝒞 d₀ d')
    (hE : aeval x (auxDef_2382 E) = 0) : wittRingHomEvalDef x E = 0 := by
  obtain ⟨u, hu, he⟩ := aeval_lem_19 x h₁ h₂ h₃ E
  rw [he] at hE
  exact hu.mul_right_eq_zero.1 hE

private theorem coeff_ne_zero_of_aeval_lem (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S)
    (h₁ : IsUnit (x (den true))) (h₂ : IsUnit (x (den false))) (h₃ : IsUnit (x auxDef_3142))
    (E : mvpolyDef_152 𝒞 d₀ d') (hE : (aeval x (auxDef_2382 E)).coeff 0 ≠ 0) :
    (wittRingHomEvalDef x E).coeff 0 ≠ 0 := by
  obtain ⟨u, -, he⟩ := aeval_lem_19 x h₁ h₂ h₃ E
  rw [he, WittVector.mul_coeff_zero] at hE
  exact right_ne_zero_of_mul hE

private theorem coeff_eq_lem_109 [Algebra (aux_sym_1256.aux_sym_7932 p) S] (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S)
    (l : AuxNs1303 𝒞 d₀ d') :
    ev (aux_sym_1256.aux_sym_7932 p) (aux_sym_7386 𝒞 d₀ d') x (aux_sym_2528 p _ _ (X l)) = (x l).coeff 0 ^ p := by
  have hu : (aux_sym_3790 p (aux_sym_7386 𝒞 d₀ d') (aux_sym_1256.aux_sym_7932 p) l).coeff 0 =
      X ⟨(l, 0), by simp [aux_sym_7386]⟩ := by
    simp [aux_sym_3790, aux_sym_7386]
  have hx : ev (aux_sym_1256.aux_sym_7932 p) (aux_sym_7386 𝒞 d₀ d') x (X ⟨(l, 0), by simp [aux_sym_7386]⟩) =
      (x l).coeff 0 :=
    MvPolynomial.aeval_X _ _
  rw [aux_sym_2528, MvPolynomial.aeval_X, hu, map_pow, hx]
  simp [aux_sym_7386]

private theorem aux_eq_lem_13297 (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S) (c : Bool) :
    wittRingHomEvalDef x (X (den c)) = x (den c) := by
  cases c <;> simp [wittRingHomEvalDef, wittDef_32, den, aux_sym_8554, aux_sym_4458]

private theorem poly_coeff_ne_zero_lem_4 {S : Type} [Field S] (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S)
    (a₀ : 𝒞.θ) (α : 𝒞.A)
    (hunit :
      IsUnit ((aeval x (polyAevalProdDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0)) :
    (x (den true)).coeff 0 ≠ 0 ∧ (x (den false)).coeff 0 ≠ 0 ∧
    (x auxDef_3142).coeff 0 ≠ 0 ∧
    (∀ c, (aeval x (auxDef_2382 (aux_sym_9797 (polySumDef_4 c) d'
      ((Polynomial.derivative (polySumDef_16 c)).comp (polyDef_29 c))))).coeff 0 ≠ 0) ∧
    (∀ c, (aeval x (auxDef_2382 (aux_sym_9797 (polySumDef_4 c) d' (polyDef_33 c)))).coeff 0 ≠ 0) ∧
    (aeval x (auxDef_2382 (aux_sym_9797 (polySumDef_4 true) d'
      (aeval (auxDef_9411 true) (𝒞.Δ α))))).coeff 0 ≠ 0 ∧
    (aeval x (auxDef_2382 auxDef_4775)).coeff 0 ≠ 0 := by
  have h := hunit.ne_zero
  rw [← WittVector.constantCoeff_apply] at h
  simp only [polyAevalProdDef, map_mul, Fintype.prod_bool, aeval_X, mul_ne_zero_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, ⟨⟨⟨-, h_step_21322⟩, h_step_6257⟩, ⟨⟨-, hDf⟩, hGf⟩⟩⟩, -⟩, hΔ⟩, hN⟩ := h
  rw [WittVector.constantCoeff_apply] at h₁ h₂ h₃ h_step_21322 h_step_6257 hDf hGf hΔ hN
  exact ⟨h₁, h₂, h₃, fun c => by cases c; exacts [hDf, h_step_21322],
    fun c => by cases c; exacts [hGf, h_step_6257], hΔ, hN⟩

private theorem poly_coeff_of_witt_lem_2 [Algebra (aux_sym_1256.aux_sym_7932 p) S] (g a b : ℕ) (a₀ : 𝒞.θ) (c : Bool)
    (P : 𝒞.Φ → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) 𝒞.depth) (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S)
    (ρ : WittVector p S) :
    auxDef_7641 g a b a₀ c P x ρ =
      (auxDef_5564 x ρ ((Polynomial.derivative (polySumDef_16 c)).comp (polyDef_29 c))).coeff 0 ^ (p * g * a) *
        (∑ f, (auxDef_5564 x ρ (polyDef_56 c f)).coeff 0 ^ p *
          ev (aux_sym_1256.aux_sym_7932 p) 𝒞.depth (wittEvalDef c x ρ) (P f)) ^ a *
        ((wittEvalDef c x ρ (Sum.inl a₀)).coeff 0) ^ (p - a * b) := by
  rw [auxDef_7641, eval_eq_of_witt_poly_lem]
  rfl

private theorem aeval_sum_of_witt_lem (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S) (g : ℕ) (c : Bool)
    (aux_sym_446 : ∀ i, wittRingHomEvalDef x (aevalSumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i) = 0)
    (r : WittVector p S)
    (hr : ((polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (wittRingHomEvalDef x)).eval r = 0) :
    ∑ f, auxDef_5564 x r (polyDef_56 c f) * aeval (wittEvalDef c x r) (𝒞.W f) ^ g =
      auxDef_5564 x r (polyDef_33 c) ^ g := by
  have h := eq_zero_of_witt_poly_lem x c _ r (fun k => aux_sym_446 (Sum.inr (Sum.inr k))) hr
  rw [map_sub, map_sum, map_pow, sub_eq_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [map_mul, map_pow, aeval_eq_of_witt_mvpoly_lem_2]

private theorem aux_lem_19142 {K : Type*} [Field K] {p a b g e k₁ wp aux_sym_10673 : ℕ}
    (hab : a * b ≤ p) (hw : a * e + 1 + aux_sym_10673 = a * g * k₁ + wp) (D D' G G' μ Y T T' : K) (hμ : μ ≠ 0)
    (h : T' * G ^ (p * g) * μ ^ (p * g * k₁) = T * G' ^ (p * g) * μ ^ (p * e + b)) :
    D' ^ (p * g * a) * T' ^ a * (μ * Y) ^ (p - a * b) * ((D * G) ^ (g * a)) ^ p * (μ ^ aux_sym_10673) ^ p =
      D ^ (p * g * a) * T ^ a * Y ^ (p - a * b) * ((D' * G') ^ (g * a)) ^ p * (μ ^ wp) ^ p := by
  obtain ⟨q, rfl⟩ : ∃ q, p = a * b + q := ⟨p - a * b, by omega⟩
  have hq : a * b + q - a * b = q := by omega
  rw [hq]
  have h' : (T' * G ^ ((a * b + q) * g) * μ ^ ((a * b + q) * g * k₁)) ^ a =
      (T * G' ^ ((a * b + q) * g) * μ ^ ((a * b + q) * e + b)) ^ a := by rw [h]
  apply mul_right_cancel₀ (pow_ne_zero ((a * b + q) * g * k₁ * a) hμ)
  have E : (μ ^ wp) ^ (a * b + q) * μ ^ ((a * b + q) * g * k₁ * a) =
      μ ^ ((a * b + q) * (a * e + 1 + aux_sym_10673)) := by
    rw [← pow_mul, ← pow_add, hw]
    congr 1
    ring
  linear_combination (D' ^ ((a * b + q) * g * a) * D ^ ((a * b + q) * g * a) * Y ^ q *
      μ ^ (q + aux_sym_10673 * (a * b + q))) * h' -
    (D ^ ((a * b + q) * g * a) * T ^ a * Y ^ q * ((D' * G') ^ (g * a)) ^ (a * b + q)) * E

end Main

private theorem witt_ring_hom_of_alg_hom_lem_2 {p : ℕ} [Fact p.Prime] {ι : Type} (dep : ι → ℕ) {S T : Type}
    [CommRing S] [CommRing T] [Algebra (aux_sym_1256.aux_sym_7932 p) S] [Algebra (aux_sym_1256.aux_sym_7932 p) T]
    (φ : S →ₐ[aux_sym_1256.aux_sym_7932 p] T) (x : aux_sym_3628 p ι S) (Q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) dep) :
    ev (aux_sym_1256.aux_sym_7932 p) dep (fun l => WittVector.map (φ : S →+* T) (x l)) Q =
      φ (ev (aux_sym_1256.aux_sym_7932 p) dep x Q) := by
  simp only [ev]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 1

private theorem witt_aeval_eq_of_mvpoly_lem_6 {p : ℕ} [Fact p.Prime] {ι : Type} {S T : Type} [CommRing S]
    [CommRing T] (φ : S →+* T) (x : ι → WittVector p S) (E : MvPolynomial ι ℤ) :
    aeval (fun l => WittVector.map φ (x l)) E = WittVector.map φ (aeval x E) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

private theorem of_prime_coeff_lem_2 (hsplit : wittPolyPrimeDef) {𝒞 : Cone}
    {d₀ d' g e b a a' : ℕ}
    {a₀ : 𝒞.θ} {α : 𝒞.A} {p : ℕ} [Fact p.Prime] (hab : a * b ≤ p)
    {P : 𝒞.Φ → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) 𝒞.depth} (hP : 𝒞.wittMvpolyPrimeDef_6 p g e b P)
    {R R' : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_7386 𝒞 d₀ d')}
    (hR : wittPolyPrimeDef_19 p g a b a' a₀ true P R) (hR' : wittPolyPrimeDef_19 p g a b a' a₀ false P R')
    (S : Type) [Field S] [IsAlgClosed S] [Algebra (aux_sym_1256.aux_sym_7932 p) S]
    (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S)
    (h_step_17762 : ∀ i, aeval x (auxDef_3151 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0)
    (hunit :
      IsUnit ((aeval x (polyAevalProdDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0)) :
    ev (aux_sym_1256.aux_sym_7932 p) _ x (aux_sym_2528 p _ _ (X (aux_sym_195 1)) * R) =
      ev (aux_sym_1256.aux_sym_7932 p) _ x (aux_sym_2528 p _ _ (X (aux_sym_195 0)) * R') := by
  classical
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (aux_sym_1256.aux_sym_7932 p) S).injective p
  obtain ⟨hn₁, hn₂, hn₃, hD, hG, hΔ, hN⟩ := poly_coeff_ne_zero_lem_4 x a₀ α hunit
  have hu₁ := WittVector.isUnit_of_coeff_zero_ne_zero _ hn₁
  have hu₂ := WittVector.isUnit_of_coeff_zero_ne_zero _ hn₂
  have hu₃ := WittVector.isUnit_of_coeff_zero_ne_zero _ hn₃
  have h_step_11500 :
      ∀ c i, wittRingHomEvalDef x (aevalSumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i) = 0 :=
    fun c i => eq_zero_of_aeval_lem_3 x hu₁ hu₂ hu₃ _ (h_step_17762 (Sum.inl (c, i)))
  have h_step_9400 :
      ∀ i, wittRingHomEvalDef x (polyDef_206 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') i) = 0 :=
    fun i => eq_zero_of_aeval_lem_3 x hu₁ hu₂ hu₃ _ (h_step_17762 (Sum.inr (Sum.inl i)))
  have h_step_12597 :
      x (aux_sym_195 0) * wittRingHomEvalDef x (auxDef_788 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a') =
        x (aux_sym_195 1) *
          wittRingHomEvalDef x (auxDef_3161 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a') := by
    obtain ⟨u, hu, h₁, h₂⟩ := witt_aeval_eq_lem x hu₁ hu₂ hu₃
      (auxDef_788 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a') (auxDef_3161 g e a a')
    have h := h_step_17762 (Sum.inr (Sum.inr 0))
    simp only [auxDef_3151, auxDef_5003, map_sub, map_mul, aeval_X, h₁, h₂] at h
    apply hu.mul_left_cancel
    linear_combination h
  obtain ⟨ρ, hc, hinj, hnorm⟩ := hsplit 𝒞 d₀ d' a₀ α true p S x hunit
  obtain ⟨ρ', hc', -, h_step_42136⟩ := hsplit 𝒞 d₀ d' a₀ α false p S x hunit
  have aux_sym_5102 : ∀ σ,
      ((polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (wittRingHomEvalDef x)).eval (ρ σ) =
        0 := by
    intro σ
    rw [hc, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ σ) (by simp)
  set h_step_36315 : Fin d' → WittVector p S := fun σ => auxDef_5564 x (ρ σ) polyDef_11
  set lam : Fin d' → WittVector p S := fun σ => auxDef_5564 x (ρ σ) polyDef_82
  have h_step_3552 : ∀ σ,
      ((polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') false).map (wittRingHomEvalDef x)).eval (h_step_36315 σ) =
        0 := by
    intro σ
    have h := eq_zero_of_witt_poly_lem x true _ (ρ σ) (fun k => h_step_9400 (Sum.inl k)) (aux_sym_5102 σ)
    rwa [eval_eq_of_witt_poly_lem] at h
  have hinv : ∀ σ,
      ((polyDef_184 (𝒞 := 𝒞) (d₀ := d₀) (d' := d')).map (wittRingHomEvalDef x)).eval (h_step_36315 σ) =
        ρ σ := by
    intro σ
    have h := eq_zero_of_witt_poly_lem x true _ (ρ σ) (fun k => h_step_9400 (Sum.inr (Sum.inl k))) (aux_sym_5102 σ)
    rw [map_sub, eval_eq_of_witt_poly_lem, sub_eq_zero] at h
    rw [h]
    simp [auxDef_5564]
  have aux_sym_2202 : ∀ σ, wittEvalDef false x (h_step_36315 σ) =
      fun v => lam σ ^ 𝒞.aux_sym_257 v * wittEvalDef true x (ρ σ) v := by
    intro σ
    funext v
    have h := eq_zero_of_witt_poly_lem x true _ (ρ σ) (fun k => h_step_9400 (Sum.inr (Sum.inr (v, k)))) (aux_sym_5102 σ)
    rw [map_sub, eval_eq_of_witt_poly_lem, map_mul, map_pow, sub_eq_zero] at h
    exact h
  have h_step_21209 : Function.Injective fun σ => (h_step_36315 σ).coeff 0 := by
    intro σ τ hστ
    apply hinj
    simp only at hστ ⊢
    rw [← hinv σ, ← hinv τ, coeff_eval_lem_4, coeff_eval_lem_4, hστ]
  have h_step_32859 : Function.Injective h_step_36315 := fun σ τ h => h_step_21209 (by simp only [h])
  have hms := finset_multiset_eq_of_poly_lem ρ' h_step_36315 h_step_32859 (fun σ => by rw [← hc']; exact h_step_3552 σ)
  have aux_sym_8200 : ∀ {M : Type} [CommMonoid M] (F : WittVector p S → M),
      ∏ τ, F (ρ' τ) = ∏ σ, F (h_step_36315 σ) := by
    intro M _ F
    rw [Finset.prod_eq_multiset_prod, Finset.prod_eq_multiset_prod,
      show (Finset.univ.val.map fun τ => F (ρ' τ)) = (Finset.univ.val.map ρ').map F from
        (Multiset.map_map F ρ' _).symm, hms, Multiset.map_map]
    rfl
  have h_step_13127 : (polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') false).map (wittRingHomEvalDef x) =
      ∏ σ, (Polynomial.X - Polynomial.C (h_step_36315 σ)) := by
    rw [hc']
    exact aux_sym_8200 fun r => Polynomial.X - Polynomial.C r
  have h_step_40695 : ∀ h : Polynomial (WittVector p S),
      aux_sym_9797 ((polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') false).map (wittRingHomEvalDef x)) d' h =
        ∏ σ, h.eval (h_step_36315 σ) := fun h => by
    rw [h_step_42136 h]
    exact aux_sym_8200 fun r => h.eval r
  have hroots : ∀ (c : Bool) (r : Fin d' → WittVector p S),
      (∀ h : Polynomial (WittVector p S),
        aux_sym_9797 ((polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (wittRingHomEvalDef x)) d' h =
          ∏ σ, h.eval (r σ)) →
      ∀ (E : Polynomial (mvpolyDef_152 𝒞 d₀ d')),
        (aeval x (auxDef_2382 (aux_sym_9797 (polySumDef_4 c) d' E))).coeff 0 ≠ 0 →
        ∀ σ, (auxDef_5564 x (r σ) E).coeff 0 ≠ 0 := by
    intro c r hr E hE σ
    have h := coeff_ne_zero_of_aeval_lem x hu₁ hu₂ hu₃ _ hE
    rw [coeff_prod_eq_of_witt_lem x c r hr] at h
    exact Finset.prod_ne_zero_iff.mp h σ (Finset.mem_univ σ)
  have hμ : ∀ σ, (lam σ).coeff 0 ≠ 0 := hroots true ρ hnorm _ hN
  have h_step_28050 : ∀ σ, (auxDef_5564 x (ρ σ) (polyDef_33 true)).coeff 0 ≠ 0 :=
    hroots true ρ hnorm _ (hG true)
  have h_step_22058 : ∀ σ, (auxDef_5564 x (h_step_36315 σ) (polyDef_33 false)).coeff 0 ≠ 0 :=
    hroots false h_step_36315 h_step_40695 _ (hG false)
  have hDs : ∀ σ, (auxDef_5564 x (h_step_36315 σ)
      ((Polynomial.derivative (polySumDef_16 false)).comp (polyDef_29 false))).coeff 0 ≠ 0 :=
    hroots false h_step_36315 h_step_40695 _ (hD false)
  have h_step_26873 : Submodule.span _ (𝒞.mvpolyFinsetDef_9 : Set _) = 𝒞.I :=
    Classical.choose_spec (IsNoetherian.noetherian 𝒞.I)
  have hy : ∀ σ, 𝒞.aux_decl_954 (wittEvalDef true x (ρ σ)) := by
    intro σ
    refine ⟨fun G h_step_37741 => ?_, α, ?_⟩
    · have hle : 𝒞.I ≤ RingHom.ker (aeval (wittEvalDef true x (ρ σ))).toRingHom := by
        rw [← h_step_26873]
        refine Submodule.span_le.mpr fun G hG => ?_
        have h := eq_zero_of_witt_poly_lem x true _ (ρ σ)
          (fun k => h_step_11500 true (Sum.inr (Sum.inl (⟨G, hG⟩, k)))) (aux_sym_5102 σ)
        rw [aeval_eq_of_witt_mvpoly_lem_2] at h
        exact RingHom.mem_ker.mpr h
      exact RingHom.mem_ker.mp (hle h_step_37741)
    · have h := hroots true ρ hnorm _ hΔ σ
      rw [aeval_eq_of_witt_mvpoly_lem_2] at h
      exact Ne.isUnit h
  have hw : a * e + 1 + (-(auxDef_7992 (𝒞 := 𝒞) g e a)).toNat =
      a * g * 𝒞.k₁ + (auxDef_7992 (𝒞 := 𝒞) g e a).toNat := by
    have h1 := Int.toNat_sub_toNat_neg (auxDef_7992 (𝒞 := 𝒞) g e a)
    have h2 : auxDef_7992 (𝒞 := 𝒞) g e a = a * ((e : ℤ) - g * 𝒞.k₁) + 1 := rfl
    zify
    linear_combination -h1 - h2
  have hw1 : 𝒞.aux_sym_257 (Sum.inl a₀) = 1 := rfl
  have h_step_14244 : ∀ σ, auxDef_7641 g a b a₀ false P x (h_step_36315 σ) *
      (((auxDef_5564 x (ρ σ) ((Polynomial.derivative (polySumDef_16 true)).comp
        (polyDef_29 true))).coeff 0 *
        (auxDef_5564 x (ρ σ) (polyDef_33 true)).coeff 0) ^ (g * a)) ^ p *
      ((lam σ).coeff 0 ^ (-(auxDef_7992 (𝒞 := 𝒞) g e a)).toNat) ^ p =
      auxDef_7641 g a b a₀ true P x (ρ σ) *
      (((auxDef_5564 x (h_step_36315 σ) ((Polynomial.derivative (polySumDef_16 false)).comp
        (polyDef_29 false))).coeff 0 *
        (auxDef_5564 x (h_step_36315 σ) (polyDef_33 false)).coeff 0) ^ (g * a)) ^ p *
      ((lam σ).coeff 0 ^ (auxDef_7992 (𝒞 := 𝒞) g e a).toNat) ^ p := by
    intro σ
    have hs := coeff_sum_of_witt_lem_3 hP (wittEvalDef true x (ρ σ)) (hy σ) (lam σ) (hμ σ)
      (fun f => auxDef_5564 x (ρ σ) (polyDef_56 true f))
      (fun f => auxDef_5564 x (h_step_36315 σ) (polyDef_56 false f))
      (auxDef_5564 x (ρ σ) (polyDef_33 true)) (auxDef_5564 x (h_step_36315 σ) (polyDef_33 false)) (h_step_28050 σ)
      (aeval_sum_of_witt_lem x g true (h_step_11500 true) (ρ σ) (aux_sym_5102 σ))
      (by rw [← aux_sym_2202 σ]; exact aeval_sum_of_witt_lem x g false (h_step_11500 false) (h_step_36315 σ) (h_step_3552 σ))
    rw [poly_coeff_of_witt_lem_2, poly_coeff_of_witt_lem_2, aux_sym_2202 σ]
    simp only [hw1, pow_one, WittVector.mul_coeff_zero]
    exact aux_lem_19142 hab hw _ _ _ _ _ _ _ _ (hμ σ) hs
  have hNF : ∀ (c : Bool) (r : Fin d' → WittVector p S),
      (∀ h : Polynomial (WittVector p S),
        aux_sym_9797 ((polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (wittRingHomEvalDef x)) d' h =
          ∏ σ, h.eval (r σ)) →
      (wittRingHomEvalDef x (polyDef_207 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g a c)).coeff 0 =
        ∏ σ, ((auxDef_5564 x (r σ) ((Polynomial.derivative (polySumDef_16 c)).comp
          (polyDef_29 c))).coeff 0 *
          (auxDef_5564 x (r σ) (polyDef_33 c)).coeff 0) ^ (g * a) := by
    intro c r hr
    rw [polyDef_207, coeff_prod_eq_of_witt_lem x c r hr]
    refine Finset.prod_congr rfl fun σ _ => ?_
    simp only [map_pow, map_mul, ← WittVector.constantCoeff_apply]
  have hL : (wittRingHomEvalDef x (auxDef_4775 (𝒞 := 𝒞) (d₀ := d₀) (d' := d'))).coeff 0 =
      ∏ σ, (lam σ).coeff 0 := coeff_prod_eq_of_witt_lem x true ρ hnorm _
  have h_step_46287 :
      (wittRingHomEvalDef x (auxDef_3161 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a')).coeff 0 =
      (x (den true)).coeff 0 ^ a' *
        (∏ σ, ((auxDef_5564 x (ρ σ) ((Polynomial.derivative (polySumDef_16 true)).comp
          (polyDef_29 true))).coeff 0 * (auxDef_5564 x (ρ σ) (polyDef_33 true)).coeff 0) ^ (g * a)) *
        (∏ σ, (lam σ).coeff 0) ^ (-(auxDef_7992 (𝒞 := 𝒞) g e a)).toNat := by
    rw [← hL, ← hNF true ρ hnorm, ← aux_eq_lem_13297 x true]
    simp only [auxDef_3161, map_mul, map_pow, ← WittVector.constantCoeff_apply]
  have h_step_6393 :
      (wittRingHomEvalDef x (auxDef_788 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a')).coeff 0 =
      (x (den false)).coeff 0 ^ a' *
        (∏ σ, ((auxDef_5564 x (h_step_36315 σ) ((Polynomial.derivative (polySumDef_16 false)).comp
          (polyDef_29 false))).coeff 0 *
            (auxDef_5564 x (h_step_36315 σ) (polyDef_33 false)).coeff 0) ^ (g * a)) *
        (∏ σ, (lam σ).coeff 0) ^ (auxDef_7992 (𝒞 := 𝒞) g e a).toNat := by
    rw [← hL, ← hNF false h_step_36315 h_step_40695, ← aux_eq_lem_13297 x false]
    simp only [auxDef_788, map_mul, map_pow, ← WittVector.constantCoeff_apply]
  have aux_sym_7039 := congrArg (fun w : WittVector p S => w.coeff 0 ^ p) h_step_12597
  simp only [WittVector.mul_coeff_zero, h_step_46287, h_step_6393] at aux_sym_7039
  have h_step_2030 : (∏ σ, auxDef_7641 g a b a₀ false P x (h_step_36315 σ)) *
      (∏ σ, ((auxDef_5564 x (ρ σ) ((Polynomial.derivative (polySumDef_16 true)).comp
        (polyDef_29 true))).coeff 0 *
          (auxDef_5564 x (ρ σ) (polyDef_33 true)).coeff 0) ^ (g * a)) ^ p *
      ((∏ σ, (lam σ).coeff 0) ^ (-(auxDef_7992 (𝒞 := 𝒞) g e a)).toNat) ^ p =
      (∏ σ, auxDef_7641 g a b a₀ true P x (ρ σ)) *
      (∏ σ, ((auxDef_5564 x (h_step_36315 σ) ((Polynomial.derivative (polySumDef_16 false)).comp
        (polyDef_29 false))).coeff 0 *
          (auxDef_5564 x (h_step_36315 σ) (polyDef_33 false)).coeff 0) ^ (g * a)) ^ p *
      ((∏ σ, (lam σ).coeff 0) ^ (auxDef_7992 (𝒞 := 𝒞) g e a).toNat) ^ p := by
    simp only [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun σ _ => h_step_14244 σ
  rw [map_mul, map_mul, coeff_eq_lem_109, coeff_eq_lem_109,
    hR.2.2 S x ρ (fun i => h_step_17762 (Sum.inl (true, i))) (Ne.isUnit hn₁) hc,
    hR'.2.2 S x h_step_36315 (fun i => h_step_17762 (Sum.inl (false, i))) (Ne.isUnit hn₂) h_step_13127]
  have h_step_11946 : ((x (den false)).coeff 0 ^ a' *
        (∏ σ, ((auxDef_5564 x (h_step_36315 σ) ((Polynomial.derivative (polySumDef_16 false)).comp
          (polyDef_29 false))).coeff 0 *
            (auxDef_5564 x (h_step_36315 σ) (polyDef_33 false)).coeff 0) ^ (g * a)) *
        (∏ σ, (lam σ).coeff 0) ^ (auxDef_7992 (𝒞 := 𝒞) g e a).toNat) ^ p ≠ 0 := by
    refine pow_ne_zero _ (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hn₂) ?_) ?_)
    · exact Finset.prod_ne_zero_iff.mpr fun σ _ => pow_ne_zero _ (mul_ne_zero (hDs σ) (h_step_22058 σ))
    · exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun σ _ => hμ σ)
  apply mul_right_cancel₀ h_step_11946
  linear_combination (-((x (aux_sym_195 1)).coeff 0 ^ p * (x (den true)).coeff 0 ^ (p * a') *
      (x (den false)).coeff 0 ^ (p * a'))) * h_step_2030 -
    ((x (den false)).coeff 0 ^ (p * a') * ∏ σ, auxDef_7641 g a b a₀ false P x (h_step_36315 σ)) * aux_sym_7039

public theorem aux_lem_29326 : primeCoeffAevalDef_2 := by
  intro 𝒞 d₀ d' g e b a a' a₀ α p _ hab P hP R R' hR hR' S _ _ x h_step_17762 hunit
  let φ : S →ₐ[aux_sym_1256.aux_sym_7932 p] AlgebraicClosure S :=
    IsScalarTower.toAlgHom (aux_sym_1256.aux_sym_7932 p) S (AlgebraicClosure S)
  have hφ : Function.Injective φ := φ.toRingHom.injective
  have key := of_prime_coeff_lem_2 (aux_lem_26921 aux_lem_16838) hab hP hR
    hR' (AlgebraicClosure S)
    (fun l => WittVector.map (φ : S →+* AlgebraicClosure S) (x l))
    (fun i => by rw [witt_aeval_eq_of_mvpoly_lem_6, h_step_17762 i, map_zero])
    (by rw [witt_aeval_eq_of_mvpoly_lem_6, WittVector.map_coeff]; exact hunit.map φ)
  rw [witt_ring_hom_of_alg_hom_lem_2, witt_ring_hom_of_alg_hom_lem_2] at key
  exact hφ key

end aux_sym_5167.aux_sym_6953
