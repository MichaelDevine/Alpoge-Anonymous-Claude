module
public import Proofs.NumberField.NumberFieldMatrixAlgHom2
public import Proofs.PowerSeries.PowerSeriesZmodPrime2
import Mathlib.RingTheory.Valuation.Integral

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical WithZero

@[instance_reducible]
private noncomputable def matrixZmodDef_27 (p : ℕ) : MulAction SL(2, ℤ) (Fin 2 → ZMod p) where
  smul g b := (g.1.map ((↑) : ℤ → ZMod p)).mulVec b
  one_smul b := by
    show ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec b = b
    simp
  mul_smul g h b := by
    show ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec b =
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec b)
    rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
    exact congrArg (· *ᵥ b) (Matrix.map_mul (f := Int.castRingHom (ZMod p)))

private lemma matrix_ne_zero_lem_7 {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠ 0 := by
  intro h
  have aux_sym_6395 : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    rw [show g.1.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix g.1 from rfl,
      ← RingHom.map_det, Matrix.SpecialLinearGroup.det_coe, map_one]
  apply hb
  have := congrArg (Matrix.mulVec (g.1.map ((↑) : ℤ → ZMod p)).adjugate) h
  rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, aux_sym_6395, one_smul, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this

private lemma mvpoly_poly_mem_of_complex_lem_3 {ι : Type} [Fintype ι] [DecidableEq ι] (S : Finset (Equiv.Perm ι))
    (f : ι → ℍ → ℂ) (τ : ℍ) (a : ι) (g : Option ι → Polynomial ℂ) (hg0 : g none = Polynomial.X)
    (hg1 : ∀ b, g (some b) = if b = a then 1 else 0) :
    MvPolynomial.eval₂Hom Polynomial.C g (∏ e ∈ S, (MvPolynomial.X none -
      ∑ b, MvPolynomial.X (some b) * MvPolynomial.C (f (e b) τ))) =
    ∏ e ∈ S, (Polynomial.X - Polynomial.C (f (e a) τ)) := by
  rw [map_prod]
  refine Finset.prod_congr rfl fun e _ => ?_
  simp only [map_sub, map_sum, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, hg0,
    hg1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma of_prime_lem_134 {p : ℕ} [Fact p.Prime] {y : ℂ}
    (hy : y ∈ aux_sym_540 p) : IsIntegral ℤ y := by
  have hle : aux_sym_540 p ≤ (integralClosure ℤ ℂ).toSubring := by
    unfold aux_sym_540
    refine Subring.closure_le.2 (Set.singleton_subset_iff.2 ?_)
    have aux_sym_5406 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
        AddChar.map_zero_eq_one]
    show IsIntegral ℤ _
    refine ⟨Polynomial.X ^ p - Polynomial.C 1,
      Polynomial.monic_X_pow_sub_C 1 (Fact.out : p.Prime).ne_zero, ?_⟩
    simp [aux_sym_5406]
  exact hle hy

private lemma le_of_number_field_ring_hom_lem (hT : AuxStruct167) {M : Type} [Field M] [NumberField M]
    (ιM : M →+* ℂ) (p : ℕ) [Fact p.Prime] (w' : HeightOneSpectrum (𝓞 M)) (τ₀ : ℍ) (j₀ : M)
    (aux_sym_1391 : ιM j₀ = aux_sym_10519 τ₀) (hj₁ : w'.valuation M j₀ ≤ 1) {a : Fin 2 → ZMod p} (ha : a ≠ 0)
    (y : M) (hy : ιM y = aux_sym_3180 0 p * zmodComplexDef_17 0 p a τ₀) : w'.valuation M y ≤ 1 := by
  set T := (w'.valuation M).integer
  have h_step_8929 : (w'.valuation M).Integers T := Valuation.integer.integers _
  have hinj : Function.Injective ιM := ιM.injective
  set R : Subring ℂ := T.map ιM
  set B : Subalgebra R ℂ := integralClosure R ℂ
  have hAB : ∀ z ∈ aux_sym_540 p, z ∈ B := fun z hz =>
    (of_prime_lem_134 hz).tower_top
  have h_step_35353 : aux_sym_10519 τ₀ ∈ R := aux_sym_1391 ▸ ⟨j₀, hj₁, rfl⟩
  have h_step_27973 : aux_sym_10519 τ₀ ∈ B := isIntegral_algebraMap (R := R) (x := ⟨aux_sym_10519 τ₀, h_step_35353⟩)
  let _ := matrixZmodDef_27 p
  set Ξ : (Fin 2 → ZMod p) → ℍ → ℂ :=
    fun b τ => if b = 0 then 0 else (aux_sym_3180 0 p : ℂ) * zmodComplexDef_17 0 p b τ
  have aux_sym_4200 : ∀ b, ∃ β : ℕ → ℂ, (∀ n, β n ∈ aux_sym_540 p) ∧ AuxNs6266 p p (Ξ b) β := by
    intro b
    by_cases hb : b = 0
    · have h0 : Ξ b = fun _ => 0 := funext fun τ => by simp [Ξ, hb]
      refine ⟨0, fun _ => zero_mem _, ?_⟩
      rw [h0]
      exact ⟨mdifferentiable_const, fun τ => by simp [hasSum_zero]⟩
    · obtain ⟨β, hβ, hE⟩ := hT.fld_1800 0 p b hb
      have h1 : Ξ b = fun τ => (aux_sym_3180 0 p : ℂ) * zmodComplexDef_17 0 p b τ :=
        funext fun τ => by simp [Ξ, hb]
      exact ⟨β, hβ, h1 ▸ hE⟩
  have hinv : ∀ (g : SL(2, ℤ)) b τ, Ξ (g • b) (g • τ) = Ξ b τ := by
    intro g b τ
    change Ξ ((g.1.map ((↑) : ℤ → ZMod p)).mulVec b) (g • τ) = Ξ b τ
    by_cases hb : b = 0
    · simp [Ξ, hb]
    · simp only [Ξ, hb, matrix_ne_zero_lem_7 g hb, ↓reduceIte]
      rw [hT.fld_2885 0 p g b τ]
  obtain ⟨H, hH⟩ := hT.symmetric (aux_sym_540 p) (Fin 2 → ZMod p) p p Ξ
    (Fact.out : p.Prime).pos aux_sym_4200 hinv
  let ψ : Polynomial (aux_sym_540 p) →+* B :=
    Polynomial.eval₂RingHom ((aux_sym_540 p).subtype.codRestrict B fun z => hAB z z.2)
      ⟨aux_sym_10519 τ₀, h_step_27973⟩
  have hψ : (algebraMap B ℂ).comp ψ =
      Polynomial.eval₂RingHom (aux_sym_540 p).subtype (aux_sym_10519 τ₀) := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp [ψ]
      rfl
    · simp [ψ]
  let aux_sym_9892 : Option (Fin 2 → ZMod p) → Polynomial B :=
    fun o => o.elim Polynomial.X fun b => if b = a then 1 else 0
  let aux_sym_2037 : Option (Fin 2 → ZMod p) → Polynomial ℂ :=
    fun o => o.elim Polynomial.X fun b => if b = a then 1 else 0
  let Q : Polynomial B := MvPolynomial.eval₂Hom Polynomial.C aux_sym_9892 (MvPolynomial.map ψ H)
  have key : ∀ Hc : MvPolynomial (Option (Fin 2 → ZMod p)) B,
      (MvPolynomial.eval₂Hom Polynomial.C aux_sym_9892 Hc).map (algebraMap B ℂ) =
        MvPolynomial.eval₂Hom Polynomial.C aux_sym_2037 (MvPolynomial.map (algebraMap B ℂ) Hc) := by
    intro Hc
    induction Hc using MvPolynomial.induction_on with
    | C c => simp
    | add f g hf hg => simp only [map_add, Polynomial.map_add, hf, hg]
    | mul_X f o hf =>
      simp only [map_mul, Polynomial.map_mul, hf, MvPolynomial.map_X, MvPolynomial.eval₂Hom_X']
      congr 1
      cases o with
      | none => simp [aux_sym_9892, aux_sym_2037]
      | some b => by_cases h : b = a <;> simp [aux_sym_9892, aux_sym_2037, h]
  have hQ := congrArg (MvPolynomial.eval₂Hom Polynomial.C aux_sym_2037) (hH τ₀)
  rw [← hψ, ← MvPolynomial.map_map, ← key,
    mvpoly_poly_mem_of_complex_lem_3 _ _ _ a aux_sym_2037 rfl fun b => rfl] at hQ
  have h_step_16576 : (Q.map (algebraMap B ℂ)).Monic := by
    rw [← hQ]
    exact Polynomial.monic_prod_of_monic _ _ fun e _ => Polynomial.monic_X_sub_C _
  have h_step_30683 : Q.Monic := Polynomial.monic_of_injective Subtype.val_injective h_step_16576
  have aux_sym_5102 : (Q.map (algebraMap B ℂ)).eval (Ξ a τ₀) = 0 := by
    rw [← hQ, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (i := Equiv.refl _) ?_ (by simp)
    refine Finset.mem_filter.2 ⟨?_, 1, fun b => one_smul _ b⟩
    convert Finset.mem_univ (Equiv.refl (Fin 2 → ZMod p))
  have h_step_31160 : IsIntegral B (Ξ a τ₀) := ⟨Q, h_step_30683, by rw [← Polynomial.eval_map]; exact aux_sym_5102⟩
  obtain ⟨P, h_step_1237, hP⟩ : IsIntegral R (Ξ a τ₀) := isIntegral_trans _ h_step_31160
  let eT : T ≃+* R := T.equivMapOfInjective ιM hinj
  have h_step_54420 : ιM y = Ξ a τ₀ := by simp only [hy, Ξ, ha, ↓reduceIte]
  have hint : IsIntegral T y := by
    refine ⟨P.map (eT.symm : R →+* T), h_step_1237.map _, hinj ?_⟩
    rw [Polynomial.hom_eval₂, map_zero, h_step_54420, Polynomial.eval₂_map, ← hP]
    congr 1
    ext x
    change ιM ((eT.symm x : T) : M) = (x : ℂ)
    rw [← Subring.coe_equivMapOfInjective_apply T ιM hinj, RingEquiv.apply_symm_apply]
  exact h_step_8929.mem_of_integral hint

private lemma eq_of_number_field_lem_27 {M : Type} [Field M] [NumberField M] {p : ℕ}
    {w' : HeightOneSpectrum (𝓞 M)} (hw' : ((6 * p : ℕ) : 𝓞 M) ∉ w'.asIdeal) {n : ℕ}
    (hn : n ∣ 6 * p) : w'.valuation M (n : M) = 1 := by
  obtain ⟨k, hk⟩ := hn
  rw [← map_natCast (algebraMap (𝓞 M) M), HeightOneSpectrum.valuation_eq_one_iff_notMem]
  intro h
  exact hw' (by rw [hk, Nat.cast_mul]; exact w'.asIdeal.mul_mem_right _ h)

private lemma aux_eq_lem_4578 {x : ℤᵐ⁰} (h : x ^ 12 = 1) : x = 1 := by
  rcases lt_trichotomy x 1 with hx | hx | hx
  · exact absurd h (pow_lt_one₀ zero_le hx (by norm_num)).ne
  · exact hx
  · exact absurd h (one_lt_pow' hx (by norm_num)).ne'

theorem eq_of_number_field_ring_hom_lem_4 (hT : AuxStruct167) {M : Type} [Field M] [NumberField M]
    (ιM : M →+* ℂ) (p : ℕ) [Fact p.Prime] (hp : 7 ≤ p) (w' : HeightOneSpectrum (𝓞 M))
    (hw' : ((6 * p : ℕ) : 𝓞 M) ∉ w'.asIdeal) (τ₀ : ℍ) (j₀ : M) (aux_sym_1391 : ιM j₀ = aux_sym_10519 τ₀)
    (h_step_14551 : w'.valuation M j₀ = 1) (h_step_40915 : w'.valuation M (j₀ - 1728) = 1)
    (Ξ : (Fin 2 → ZMod p) → M) (h_step_53136 : ∀ v, v ≠ 0 → ιM (Ξ v) = aux_sym_3180 0 p * zmodComplexDef_17 0 p v τ₀)
    (a b : Fin 2 → ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hab' : a ≠ -b) :
    w'.valuation M (Ξ a - Ξ b) = 1 := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hinj : Function.Injective ιM := ιM.injective
  have h_step_30348 : w'.valuation M ((12 * p : ℕ) : M) = 1 := by
    rw [show 12 * p = 2 * (6 * p) by ring, Nat.cast_mul, map_mul,
      eq_of_number_field_lem_27 hw' (Dvd.dvd.mul_right (by norm_num) p),
      eq_of_number_field_lem_27 hw' dvd_rfl, one_mul]
  have hvp : w'.valuation M (p : M) = 1 := eq_of_number_field_lem_27 hw' (dvd_mul_left p 6)
  have hj0 : j₀ ≠ 0 := fun h => by simp [h] at h_step_14551
  have hj1 : j₀ - 1728 ≠ 0 := fun h => by simp [h] at h_step_40915
  set c₄ := complexDef_157 τ₀ with h_step_16618
  set c₆ := complexDef_214 τ₀ with h_step_7942
  set Δ := complexDef_55 τ₀ with h_step_9088
  have aux_sym_5952 : c₄ ^ 3 / Δ = ιM j₀ := by rw [aux_sym_1391, ← hT.aux_sym_4549 τ₀]; rfl
  have h_step_23762 : ιM j₀ ≠ 0 := (map_ne_zero ιM).2 hj0
  have hΔ : Δ ≠ 0 := fun h => h_step_23762 (by rw [← aux_sym_5952, h, div_zero])
  have hc₄ : c₄ ≠ 0 := fun h => h_step_23762 (by rw [← aux_sym_5952, h]; simp)
  have hrel : 1728 * Δ = c₄ ^ 3 - c₆ ^ 2 := by
    rw [h_step_9088, complexDef_55]; ring
  have hJ' : c₆ ^ 2 / Δ = ιM (j₀ - 1728) := by
    rw [map_sub, ← aux_sym_5952, map_ofNat, eq_comm, eq_div_iff hΔ, sub_mul, div_mul_cancel₀ _ hΔ]
    linear_combination -hrel
  have h_step_48336 : c₆ ≠ 0 := fun h =>
    (map_ne_zero ιM).2 hj1 (by rw [← hJ', h]; simp)
  set D : M := ((12 * p : ℕ) : M) ^ 12 * j₀ ^ 4 * (j₀ - 1728) ^ 6 with h_step_29743
  have h_step_50115 : w'.valuation M D = 1 := by
    simp only [h_step_29743, map_mul, map_pow, h_step_30348, h_step_14551, h_step_40915, one_pow, one_mul]
  have hD0 : D ≠ 0 := fun h => by simp [h] at h_step_50115
  let U : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → M := fun x => (Ξ x.1 - Ξ x.2) ^ 12 / D
  have h_step_34519 : ∀ x : (Fin 2 → ZMod p) × (Fin 2 → ZMod p), x.1 ≠ 0 → x.2 ≠ 0 →
      ιM (U x) = zmodComplexDef_13 p x.1 x.2 τ₀ := by
    intro x h₁ h₂
    have h_step_38123 : ιM D = ((12 * p : ℕ) : ℂ) ^ 12 * (c₄ ^ 3 / Δ) ^ 4 * (c₆ ^ 2 / Δ) ^ 6 := by
      rw [aux_sym_5952, hJ', h_step_29743]; simp only [map_mul, map_pow, map_natCast]
    have h12 : ((12 * p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
    simp only [U, map_div₀, map_pow, map_sub, h_step_53136 _ h₁, h_step_53136 _ h₂, h_step_38123]
    simp only [aux_sym_3180, zmodComplexDef_17, zmodComplexDef_13, Fin.val_zero, zero_add, pow_one]
    rw [← h_step_16618, ← h_step_7942, ← h_step_9088]
    field_simp
  have h_step_3658 : ∀ v, v ≠ 0 → w'.valuation M (Ξ v) ≤ 1 := fun v aux_sym_6589 =>
    le_of_number_field_ring_hom_lem hT ιM p w' τ₀ j₀ aux_sym_1391 h_step_14551.le aux_sym_6589 (Ξ v) (h_step_53136 v aux_sym_6589)
  have hint : ∀ x : (Fin 2 → ZMod p) × (Fin 2 → ZMod p), x.1 ≠ 0 → x.2 ≠ 0 →
      w'.valuation M (U x) ≤ 1 := by
    intro x h₁ h₂
    simp only [U, map_div₀, map_pow, h_step_50115, div_one]
    refine pow_le_one' ((w'.valuation M).map_sub _ _ |>.trans (max_le (h_step_3658 _ h₁) (h_step_3658 _ h₂))) _
  obtain ⟨s, k, m, c, y, aux_sym_10975, hk, hs, -, hy, h_step_52055, aux_sym_8200⟩ :=
    zmod_complex_ne_zero_lem_4 hT.symmetric hT.aux_sym_1287 p a b ha hb hab hab'
  set u : M := (∏ x ∈ s, (p : M) ^ 24 * U x) ^ k with hu
  have h_step_21537 : ιM u = c := by
    rw [← aux_sym_8200 τ₀, hu, map_pow, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun x hx => ?_
    rw [map_mul, map_pow, map_natCast]
    exact congrArg _ (h_step_34519 x (hs x hx).1 (hs x hx).2.1)
  have hc0 : c ≠ 0 := by
    intro h
    have hp' : ((p : ℂ) ^ m) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp0)
    exact hp' (by rw [← h_step_52055, h, zero_mul])
  have hu0 : u ≠ 0 := fun h => hc0 (by rw [← h_step_21537, h, map_zero])
  set y' : M := (p : M) ^ m / u with h_step_11084
  have h_step_23642 : ιM y' = y := by
    rw [h_step_11084, map_div₀, map_pow, map_natCast, h_step_21537, ← h_step_52055]
    field_simp
  have h_step_52311 : IsIntegral ℤ y' :=
    (isIntegral_algHom_iff ιM.toIntAlgHom hinj).1 (h_step_23642 ▸ of_prime_lem_134 hy)
  have h_step_37032 : w'.valuation M y' ≤ 1 := w'.valuation_le_one (⟨y', h_step_52311⟩ : 𝓞 M)
  have huy : u * y' = (p : M) ^ m := by rw [h_step_11084, mul_div_cancel₀ _ hu0]
  have aux_sym_1561 : 1 ≤ w'.valuation M u := by
    refine not_lt.1 fun hlt => ?_
    have h := congrArg (w'.valuation M) huy
    rw [map_mul, map_pow (w'.valuation M) (p : M) m, hvp, one_pow] at h
    exact (mul_lt_one_of_lt_of_le hlt h_step_37032).ne h
  have hvu : w'.valuation M u = (∏ x ∈ s, w'.valuation M (U x)) ^ k := by
    rw [hu, map_pow, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [map_mul, map_pow, hvp, one_pow, one_mul]
  have h_step_43471 : w'.valuation M (U (a, b)) = 1 := by
    refine le_antisymm (hint (a, b) ha hb) (not_lt.1 fun hlt => ?_)
    have hlt' : ∏ x ∈ s, w'.valuation M (U x) < 1 := by
      rw [← Finset.mul_prod_erase s _ aux_sym_10975]
      refine mul_lt_one_of_lt_of_le hlt (Finset.prod_le_one fun x hx => ?_)
      have hxs := hs x (Finset.mem_of_mem_erase hx)
      exact hint x hxs.1 hxs.2.1
    have h := pow_lt_one₀ zero_le hlt' hk.ne'
    rw [← hvu] at h
    exact absurd aux_sym_1561 (not_le.2 h)
  have aux_sym_5406 : (Ξ a - Ξ b) ^ 12 = U (a, b) * D := by
    simp only [U]
    rw [div_mul_cancel₀ _ hD0]
  have h12 : w'.valuation M (Ξ a - Ξ b) ^ 12 = 1 := by
    rw [← map_pow, aux_sym_5406, map_mul, h_step_43471, h_step_50115, one_mul]
  exact aux_eq_lem_4578 h12

end AuxNs3019
