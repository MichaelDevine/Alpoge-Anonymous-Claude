module
public import Proofs.AbelianHeights.MatrixLinearNs12PrimeSpectrumPrime
public import Proofs.AbelianHeights.MatrixLinearNs12ArtinGaloisEq

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open Corollaries IsDedekindDomain NumberField Matrix
open scoped Classical

namespace ArtinGaloisNs2908

theorem abelian_heights_eq_lem_2160 {F : Type} [Field F] (W : WeierstrassCurve F)
    (σ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (T : SchemesCurvesStruct92 W) :
    schemesCurvesDef_452 W (σ * τ) T = schemesCurvesDef_452 W σ (schemesCurvesDef_452 W τ T) := by
  simp only [schemesCurvesDef_452]
  rw [WeierstrassCurve.Affine.Point.map_map]
  rfl

theorem artin_galois_eq_zero_of_zmod_lem {V : Type*} [AddCommGroup V] {p : ℕ} (e : (Fin 2 → ZMod p) →+ V)
    (a : Fin 2 → ZMod p) : p • e a = 0 := by
  rw [← map_nsmul]
  have h : p • a = 0 := by
    ext i
    simp
  rw [h, map_zero]

theorem artin_galois_eq_lem_2716 {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ)
    (L : IntermediateField F (AlgebraicClosure F))
    (hL : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, σ ∈ L.fixingSubgroup →
      ∀ T : SchemesCurvesStruct92 W, p • T = 0 → schemesCurvesDef_452 W σ T = T)
    (T : SchemesCurvesStruct92 (W.baseChange L)) (σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L)
    (hT : p • T = 0) : schemesCurvesDef_452 (W.baseChange L) σ T = T := by
  have : Algebra.IsAlgebraic L (AlgebraicClosure F) := Algebra.IsAlgebraic.tower_top (K := F) L
  have : IsAlgClosure L (AlgebraicClosure F) := ⟨inferInstance, inferInstance⟩
  let φ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure F :=
    IsAlgClosure.equiv L (AlgebraicClosure L) (AlgebraicClosure F)
  let h_step_hyp_36816 : AlgebraicClosure F ≃ₐ[L] AlgebraicClosure F := (φ.symm.trans σ).trans φ
  have hτ : h_step_hyp_36816.restrictScalars F ∈ L.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact h_step_hyp_36816.commutes ⟨x, hx⟩
  let Φ := WeierstrassCurve.Affine.Point.map (W' := W.baseChange L)
    (φ : AlgebraicClosure L →ₐ[L] AlgebraicClosure F)
  have key : Φ (schemesCurvesDef_452 _ σ T) = schemesCurvesDef_452 W (h_step_hyp_36816.restrictScalars F) (Φ T) := by
    cases T with
    | zero => rfl
    | some x y h =>
      simp only [Φ, schemesCurvesDef_452, WeierstrassCurve.Affine.Point.map_some]
      congr 1 <;> simp [h_step_hyp_36816]
  apply WeierstrassCurve.Affine.Point.map_injective (W' := W.baseChange L)
    (f := (φ : AlgebraicClosure L →ₐ[L] AlgebraicClosure F))
  change Φ _ = Φ T
  rw [key]
  have h := map_nsmul Φ p T
  rw [hT, map_zero] at h
  exact hL _ hτ (Φ T) h.symm

theorem artin_galois_eq_of_matrix_zmod_lem {p : ℕ} {A B : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (h : ∀ v, v ᵥ* A = v ᵥ* B) : A = B := by
  ext i j
  simpa using congrFun (h (Pi.single i 1)) j

theorem artin_galois_prop_of_matrix_prime_lem_4 {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1) (h_step_hyp_12358 : IsMatrixDetPrimeEqPred)
    {V : Type*} [AddCommGroup V] (e₁ e₂ : (Fin 2 → ZMod p) →+ V)
    (h₁ : Function.Injective e₁) (h₂ : Function.Injective e₂)
    (h₁₂ : ∀ b, ∃ a, e₂ b = e₁ a) (h₂₁ : ∀ a, ∃ b, e₁ a = e₂ b)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (matrix_eq_zero_lem_168 : MatrixLinearNs2686 J) (f : V →+ V) (s : ℤˣ)
    (hf : ∀ a b, f (e₁ a) = e₁ b → f (e₁ (a ᵥ* J)) = (s : ℤ) • e₁ (b ᵥ* J))
    (g : Matrix (Fin 2) (Fin 2) (ZMod p)) (hg : ∀ b, f (e₂ b) = e₂ (b ᵥ* g)) (diff_det_eq_of_matrix_lem_6 : g.det = 1)
    (h_step_hyp_36490 : ∀ a, f (f (f (e₁ a))) = e₁ a) (a : Fin 2 → ZMod p) : f (e₁ a) = e₁ a := by
  choose h_eq_hyp_5784 h_step_hyp_2508 using h₁₂
  let χ₀ : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
    AddMonoidHom.mk' h_eq_hyp_5784 (fun b b' => h₁ (by rw [map_add, ← h_step_hyp_2508, ← h_step_hyp_2508, ← h_step_hyp_2508, map_add]))
  have hχ₀ : ∀ b, e₂ b = e₁ (χ₀ b) := h_step_hyp_2508
  have hbij : Function.Bijective (χ₀.toZModLinearMap p) := by
    refine ⟨fun b b' h => h₂ ?_, fun a => ?_⟩
    · rw [hχ₀, hχ₀]
      exact congrArg e₁ h
    · obtain ⟨b, hb⟩ := h₂₁ a
      exact ⟨b, h₁ (by rw [hb]; exact (hχ₀ b).symm)⟩
  let χ := LinearEquiv.ofBijective (χ₀.toZModLinearMap p) hbij
  have hχ : ∀ b, e₂ b = e₁ (χ b) := hχ₀
  let m : (Fin 2 → ZMod p) →ₗ[ZMod p] (Fin 2 → ZMod p) :=
    χ.toLinearMap ∘ₗ Matrix.toLin' gᵀ ∘ₗ χ.symm.toLinearMap
  let M := (LinearMap.toMatrix' m)ᵀ
  have hmM : ∀ a, a ᵥ* M = m a := fun a => by
    simp only [M, Matrix.vecMul_transpose, LinearMap.toMatrix'_mulVec]
  have hM : ∀ a, f (e₁ a) = e₁ (a ᵥ* M) := by
    intro a
    have h1 : e₁ a = e₂ (χ.symm a) := by rw [hχ, LinearEquiv.apply_symm_apply]
    rw [h1, hg, hχ, hmM]
    simp [m, Matrix.mulVec_transpose]
  have h_det_prod_eq_hyp : M.det = 1 := by
    rw [Matrix.det_transpose, LinearMap.det_toMatrix']
    simp only [m]
    rw [LinearMap.det_conj, LinearMap.det_toLin', Matrix.det_transpose, diff_det_eq_of_matrix_lem_6]
  have h_step_hyp_2980 : M ^ 3 = 1 := by
    refine artin_galois_eq_of_matrix_zmod_lem fun v => h₁ ?_
    rw [Matrix.vecMul_one, pow_three', ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, ← hM, ← hM,
      ← hM, h_step_hyp_36490]
  have hcomm : M * J = J * M ∨ M * J = -(J * M) := by
    have key : ∀ v, v ᵥ* (J * M) = (s : ℤ) • v ᵥ* (M * J) := by
      intro v
      apply h₁
      rw [map_zsmul, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, ← hM]
      exact hf v _ (hM v)
    rcases Int.units_eq_one_or s with rfl | rfl
    · left
      exact (artin_galois_eq_of_matrix_zmod_lem fun v => by simpa using key v).symm
    · right
      refine artin_galois_eq_of_matrix_zmod_lem fun v => ?_
      have := key v
      simp only [Units.val_neg, Units.val_one, neg_smul, one_smul] at this
      rw [Matrix.vecMul_neg, this, neg_neg]
  have h1 := h_step_hyp_12358 p hp3 J M matrix_eq_zero_lem_168 h_det_prod_eq_hyp hcomm h_step_hyp_2980
  rw [hM, h1, Matrix.vecMul_one]

theorem zmod_prop_of_prime_lem_8 (p : ℕ) [Fact p.Prime] :
    IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p) : ℂ) p := by
  refine ⟨?_, fun l hl => ?_⟩
  · rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  · rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one,
      ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at hl
    exact (ZMod.natCast_eq_zero_iff l p).mp (ZMod.injective_stdAddChar hl)

theorem artin_galois_eq_of_ideal_prime_lem_4 {R : Type*} [CommRing R] [IsDomain R] (P : Ideal R) {p : ℕ}
    [hp : Fact p.Prime] (hpP : (p : R) ∉ P) {ζ : R} (hζ : IsPrimitiveRoot ζ p) (k : ℕ)
    (h : ζ ^ k - ζ ∈ P) : ζ ^ k = ζ := by
  by_contra coeff_ne_zero_of_val_lem
  have h_step_hyp_40630 : ζ ^ (p - 1) * ζ = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel hp.out.one_lt.le, hζ.pow_eq_one]
  have hnd : ¬ p ∣ k + (p - 1) := by
    rintro ⟨q, hq⟩
    apply coeff_ne_zero_of_val_lem
    calc ζ ^ k = ζ ^ k * (ζ ^ (p - 1) * ζ) := by rw [h_step_hyp_40630, mul_one]
      _ = ζ ^ (k + (p - 1)) * ζ := by rw [pow_add]; ring
      _ = ζ := by rw [hq, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  have hμ : IsPrimitiveRoot (ζ ^ (k + (p - 1))) p :=
    hζ.pow_of_coprime _ ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hnd).symm
  have mvpoly_poly_tot_deg_le_lem_206 : (p : R) = ∏ ν ∈ primitiveRoots p R, (1 - ν) := by
    have := congrArg (Polynomial.eval 1) (Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hμ)
    rw [Polynomial.eval_one_cyclotomic_prime, Polynomial.eval_prod] at this
    simpa using this
  have hdvd : (1 - ζ ^ (k + (p - 1))) ∣ (p : R) :=
    mvpoly_poly_tot_deg_le_lem_206 ▸ Finset.dvd_prod_of_mem _ ((mem_primitiveRoots hp.out.pos).2 hμ)
  have hmem : 1 - ζ ^ (k + (p - 1)) ∈ P := by
    have h2 : 1 - ζ ^ (k + (p - 1)) = -(ζ ^ (p - 1) * (ζ ^ k - ζ)) := by
      rw [pow_add, mul_sub, mul_comm (ζ ^ (p - 1)) ζ, mul_comm ζ, h_step_hyp_40630]
      ring
    rw [h2]
    exact P.neg_mem_iff.mpr (P.mul_mem_left _ h)
  exact hpP (P.mem_of_dvd hdvd hmem)

theorem artin_galois_eq_of_matrix_det_lem_24 {p : ℕ} {t : ZMod p} {g : Matrix (Fin 2) (Fin 2) (ZMod p)} (diff_det_eq_of_matrix_lem_6 : g.det = 1)
    (h : ∀ a : Fin 2 → ZMod p, ![a 0, t * a 1] ᵥ* g = a) : t = 1 := by
  have h0 := congrFun (h ![1, 0]) 0
  have h1 := congrFun (h ![1, 0]) 1
  have h2 := congrFun (h ![0, 1]) 1
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h0 h1 h2
  rw [Matrix.det_fin_two] at diff_det_eq_of_matrix_lem_6
  linear_combination (-t) * diff_det_eq_of_matrix_lem_6 + h2 + (t * g 1 1) * h0 - (t * g 1 0) * h1

theorem ideal_prop_of_prime_spectrum_val_lem {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (p : ℕ)
    (hw : w.valuation F (6 * p : F) = 1) : (p : 𝓞 F) ∉ w.asIdeal := by
  intro hmem
  have h1 : w.valuation F (algebraMap (𝓞 F) F p) < 1 := (w.valuation_lt_one_iff_mem _).2 hmem
  have core_arithmetic_eq_lem_23628 : w.valuation F (algebraMap (𝓞 F) F 6) ≤ 1 := w.valuation_le_one _
  simp only [map_natCast, map_ofNat] at h1 core_arithmetic_eq_lem_23628
  rw [map_mul] at hw
  have : w.valuation F 6 * w.valuation F p < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_left' core_arithmetic_eq_lem_23628) h1
  exact this.ne hw

theorem abelian_heights_exists_of_prime_lem_4 {p : ℕ} (hp : p.Prime) (h_le_hyp_12504 : 20 ≤ p) (hp3 : p % 3 = 1) :
    ∃ n, IsPrimeZmodDvdPred p n 17 10 := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h_dvd_hyp_98 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  have h_le_hyp_4630 : p % 3 = 2 ∧ 17 = 1 ∧ 10 = 2 ∨ p % 3 = 1 ∧ 17 = 17 ∧ 10 = 10 := Or.inr ⟨hp3, rfl, rfl⟩
  rcases h_dvd_hyp_98 with h | h | h | h
  · exact ⟨7, by norm_num, Nat.dvd_of_mod_eq_zero (by omega), h_le_hyp_4630⟩
  · exact ⟨13, by norm_num, Nat.dvd_of_mod_eq_zero (by omega), h_le_hyp_4630⟩
  · exact ⟨19, by norm_num, Nat.dvd_of_mod_eq_zero (by omega), h_le_hyp_4630⟩
  · exact ⟨1, by norm_num, Nat.dvd_of_mod_eq_zero (by omega), h_le_hyp_4630⟩

theorem coprime_ne_zero_lem_8 {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0)
    (ι : AlgebraicClosure F →+* ℂ) :
    ι (algebraMap F _ W.c₄) ^ 3 ≠ ι (algebraMap F _ W.c₆) ^ 2 := by
  intro h
  have h2 : ι (algebraMap F _ (W.c₄ ^ 3 - W.c₆ ^ 2)) = 0 := by
    rw [map_sub, map_sub, map_pow, map_pow, map_pow, map_pow, h, sub_self]
  rw [← W.c_relation, map_eq_zero, map_eq_zero] at h2
  exact hΔ ((mul_eq_zero.mp h2).resolve_left (by norm_num))

end ArtinGaloisNs2908


open ArtinGaloisNs2908 in
theorem prime_eq_lem_88 : ArtinGaloisNs2908 := by
  intro hD h_mem_hyp_3206 h_step_hyp_12358 h_mem_hyp_686 h_step_hyp_61222 h_step_hyp_36902 hMod F _ _ W p hΔ hp h_le_hyp_12504 hN hp3 w hw hj
  have h_le_hyp_9768 : Fact p.Prime := ⟨hp⟩
  obtain ⟨L, h_finite_hyp_216, h_step_hyp_56852, h_step_hyp_63436⟩ := h_mem_hyp_3206 F W p hΔ (by omega)
  have : NumberField L := NumberField.of_module_finite F L
  obtain ⟨n, hn⟩ := abelian_heights_exists_of_prime_lem_4 hp h_le_hyp_12504 hp3
  obtain ⟨κ, hκ⟩ := h_step_hyp_61222 n hn.1
  obtain ⟨ρ, hρ⟩ := h_step_hyp_36902 p (by omega)
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure F) := Algebra.IsAlgebraic.trans ℚ F _
  obtain ⟨ι⟩ : Nonempty (AlgebraicClosure F →+* ℂ) := inferInstance
  obtain ⟨τ, μ, -, absDef_164, -⟩ := hMod _ _ (coprime_ne_zero_lem_8 W hΔ ι)
  obtain ⟨e₂, val_fld_632, ζ, he₂, -, h_step_hyp_17750, hact⟩ := h_mem_hyp_686 F W p n 17 10 κ ρ ι τ μ hΔ h_le_hyp_12504 hn hκ hρ absDef_164
  obtain ⟨e₁, J, he₁, matrix_eq_zero_lem_168, hnorm⟩ := hN
  have hζ : IsPrimitiveRoot ζ p := by
    have hc := zmod_prop_of_prime_lem_8 p
    rw [← h_step_hyp_17750] at hc
    exact (IsPrimitiveRoot.map_iff_of_injective ι.injective).mp hc
  have h_mem_hyp_834 : ∀ σ ∈ L.fixingSubgroup, σ ζ = ζ := by
    intro σ hσ
    obtain ⟨t, g, h_step_hyp_28446, h_zmod_eq_hyp_50, -⟩ := hact σ
    have matrixLinearDef_1304 : ∀ a, ![a 0, t * a 1] ᵥ* g.1 = a := fun a =>
      he₂.1 (by rw [← h_zmod_eq_hyp_50]; exact (h_step_hyp_63436 σ).1 hσ _ (artin_galois_eq_zero_of_zmod_lem e₂ a))
    rw [h_step_hyp_28446, artin_galois_eq_of_matrix_det_lem_24 g.2 matrixLinearDef_1304, ZMod.val_one, pow_one]
  have h_mem_hyp_3942 : ζ ∈ L := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup L]
    exact fun σ => h_mem_hyp_834 σ.1 σ.2
  have h_step_hyp_6618 : IsPrimitiveRoot (⟨ζ, h_mem_hyp_3942⟩ : L) p :=
    (IsPrimitiveRoot.map_iff_of_injective (f := L.val) Subtype.val_injective).mp hζ
  have := w.isMaximal
  obtain ⟨⟨P, hP, h_eq_hyp_998⟩⟩ := (inferInstance : Nonempty (w.asIdeal.primesOver (𝓞 L)))
  let w' : HeightOneSpectrum (𝓞 L) := ⟨P, hP, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot P⟩
  have h_eq_hyp_5534 : w'.asIdeal.under (𝓞 F) = w.asIdeal := h_eq_hyp_998.over.symm
  have hpP : ((p : ℕ) : 𝓞 L) ∉ w'.asIdeal := fun hmem =>
    ideal_prop_of_prime_spectrum_val_lem w p hw (h_eq_hyp_5534 ▸ Ideal.mem_comap.mpr (by simpa using hmem))
  let G := L ≃ₐ[F] L
  have hcard := Ideal.card_inertia_eq_ramificationIdxIn (G := G) w.asIdeal w'.asIdeal
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx w.asIdeal w'.asIdeal G] at hcard
  have h_eq_hyp_1590 : ¬ 3 ∣ w'.asIdeal.ramificationIdx (𝓞 F) := by
    intro h3
    rw [← hcard] at h3
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 3 h3
    have hx3 : orderOf (x : G) = 3 := by rw [Subgroup.orderOf_coe, hx]
    obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := L)
      (E := AlgebraicClosure F) x.1
    obtain ⟨t, g, h_step_hyp_28446, h_zmod_eq_hyp_50, -⟩ := hact σ
    have hz : x.1 • h_step_hyp_6618.toInteger - h_step_hyp_6618.toInteger ∈ w'.asIdeal := Ideal.mem_inertia.mp x.2 _
    have hzt : x.1 • h_step_hyp_6618.toInteger = h_step_hyp_6618.toInteger ^ t.val := by
      apply RingOfIntegers.coe_injective
      apply Subtype.val_injective
      rw [← hσ]
      change ((AlgEquiv.restrictNormalHom L σ (⟨ζ, h_mem_hyp_3942⟩ : L) : L) : AlgebraicClosure F) = _
      rw [AlgEquiv.restrictNormalHom_apply]
      exact h_step_hyp_28446
    rw [hzt] at hz
    have ht : t = 1 := by
      have h := artin_galois_eq_of_ideal_prime_lem_4 w'.asIdeal hpP h_step_hyp_6618.toInteger_isPrimitiveRoot t.val hz
      have h' := h_step_hyp_6618.toInteger_isPrimitiveRoot.pow_inj (ZMod.val_lt t) hp.one_lt
        (h.trans (pow_one _).symm)
      exact ZMod.val_injective p (by rw [h', ZMod.val_one])
    subst ht
    have hg : ∀ b, schemesCurvesDef_452 W σ (e₂ b) = e₂ (b ᵥ* g.1) := fun b => by
      rw [h_zmod_eq_hyp_50]
      congr 2
      ext i
      fin_cases i <;> simp
    have h_mem_hyp_2798 : σ ^ 3 ∈ L.fixingSubgroup := by
      rw [← IntermediateField.restrictNormalHom_ker, MonoidHom.mem_ker, map_pow, hσ, ← hx3,
        pow_orderOf_eq_one]
    have h_step_hyp_36490 : ∀ a, schemesCurvesDef_452 W σ (schemesCurvesDef_452 W σ (schemesCurvesDef_452 W σ (e₁ a))) = e₁ a := fun a => by
      rw [← abelian_heights_eq_lem_2160, ← abelian_heights_eq_lem_2160, ← pow_three']
      exact (h_step_hyp_63436 _).1 h_mem_hyp_2798 _ (artin_galois_eq_zero_of_zmod_lem e₁ a)
    obtain ⟨s, hs⟩ := hnorm σ
    have hfix := artin_galois_prop_of_matrix_prime_lem_4 hp3 h_step_hyp_12358 e₁ e₂ he₁.1 he₂.1
      (fun b => by obtain ⟨a, ha⟩ := he₁.2 _ (artin_galois_eq_zero_of_zmod_lem e₂ b); exact ⟨a, ha.symm⟩)
      (fun a => by obtain ⟨b, hb⟩ := he₂.2 _ (artin_galois_eq_zero_of_zmod_lem e₁ a); exact ⟨b, hb.symm⟩)
      J matrix_eq_zero_lem_168 (schemesCurvesDef_452 W σ) s hs g.1 hg g.2 h_step_hyp_36490
    have h_step_hyp_33240 : σ ∈ L.fixingSubgroup := (h_step_hyp_63436 σ).2 fun T hT => by
      obtain ⟨a, rfl⟩ := he₁.2 T hT
      exact hfix a
    rw [← IntermediateField.restrictNormalHom_ker, MonoidHom.mem_ker, hσ] at h_step_hyp_33240
    rw [h_step_hyp_33240, orderOf_one] at hx3
    exact absurd hx3 (by norm_num)
  have h_ideal_hyp_142 : w'.asIdeal.LiesOver w.asIdeal := h_eq_hyp_998
  have h_witt_ne_zero_hyp : (W.baseChange L).Δ = algebraMap F L W.Δ := by simp [WeierstrassCurve.baseChange]
  have h_lt_hyp_4 : jInv (W.baseChange L) = algebraMap F L (jInv W) := by
    simp [jInv, WeierstrassCurve.baseChange, map_div₀]
  have h_le_hyp_9434 : w'.valuation L (6 * p : L) = 1 := by
    have h := HeightOneSpectrum.valuation_liesOver (A := 𝓞 F) (K := F) (B := 𝓞 L) L w w'
      (6 * p : F)
    rw [hw, one_pow, map_mul, map_natCast, map_ofNat] at h
    exact h.symm
  have h3 := hD L (W.baseChange L) p (by rw [h_witt_ne_zero_hyp]; exact (map_ne_zero _).2 hΔ) hp (by omega)
    (artin_galois_eq_lem_2716 W p L fun σ hσ => (h_step_hyp_63436 σ).1 hσ) w' h_le_hyp_9434
    (by rw [h_lt_hyp_4, AbelianHeightsNs428.abelian_heights_eq_of_prime_spectrum_lem_6 w w' _ h_eq_hyp_5534]; exact mul_nonneg (by positivity) hj)
  rw [h_witt_ne_zero_hyp, AbelianHeightsNs428.abelian_heights_eq_of_prime_spectrum_lem_6 w w' _ h_eq_hyp_5534] at h3
  exact (Int.prime_three.dvd_or_dvd h3).resolve_left fun h => h_eq_hyp_1590 (Int.natCast_dvd_natCast.mp h)

end Arithmetic2.Variants.MatrixLinearNs12
