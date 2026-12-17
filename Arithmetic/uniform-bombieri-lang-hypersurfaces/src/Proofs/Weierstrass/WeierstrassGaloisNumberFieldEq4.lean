module
public import Proofs.NumberField.NumberFieldMatrixAlgHom2
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix17
public import Proofs.NumberField.NumberFieldMvpolyMatrix95
public import Proofs.NumberField.NumberFieldMatrixDetNeZero6
public import Proofs.NumberField.NumberFieldValuationPoly3
public import Proofs.NumberField.NumberFieldMatrixDetEqZero3
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix7
public import Proofs.Complex.ComplexFinsetCard
public import Proofs.Matrix.MatrixComplexFilterEqZero

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

open Classical in
private lemma aux_lem_9771 {K L L' : Type} [Field K] [Field L] [Field L'] [Algebra K L] [Algebra K L']
    (W : WeierstrassCurve K) (f : L →ₐ[K] L') (P : (W.baseChange L).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W) f P).xRep 0 = f (P.xRep 0) := by
  cases P
  exacts [(map_one f).symm, rfl]

open Classical in
private lemma weierstrass_alg_hom_lem_2 {K L : Type} [Field K] [Field L] [Algebra K L] (k : Fin 3) (p : ℕ)
    (W : WeierstrassCurve K) (σ : L ≃ₐ[K] L) (P : (W.baseChange L).toAffine.Point) :
    σ (weierstrassAlgHomDef_6 k p W P) =
      weierstrassAlgHomDef_6 k p W (WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[K] L) P) := by
  fin_cases k <;>
  simp only [weierstrassAlgHomDef_6, aux_lem_9771, map_mul, map_div₀, map_add, map_pow, map_natCast, map_ofNat,
    AlgEquiv.commutes, AlgEquiv.coe_toAlgHom]

private lemma lt_of_valuation_lem_114 {M : Type} [Field M]
    (v : Valuation M (WithZero (Multiplicative ℤ))) {a b c : M}
    (hab : v (a - b) < 1) (hbc : v (b - c) < 1) : v (a - c) < 1 := by
  rw [show a - c = (a - b) + (b - c) by ring]
  exact v.map_add_lt hab hbc

private lemma matrix_ne_zero_of_det_zmod_lem {p : ℕ} [Fact p.Prime]
    {B : Matrix (Fin 2) (Fin 2) (ZMod p)} (hB : B.det ≠ 0) {v : Fin 2 → ZMod p} (aux_sym_6589 : v ≠ 0) :
    B.mulVec v ≠ 0 := by
  intro h
  have := congrArg (Matrix.mulVec B.adjugate) h
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this
  exact aux_sym_6589 ((smul_eq_zero.1 this).resolve_left hB)

private lemma aux_lem_9719 (g : SL(2, ℤ)) {τ σ : ℍ} (h : g • τ = σ) : aux_sym_9908 g.1 τ σ := by
  refine ⟨by simp, ?_⟩
  have hD : ((g 1 0 : ℤ) : ℂ) * τ + ((g 1 1 : ℤ) : ℂ) ≠ 0 := by
    intro h0
    have aux_sym_6739 := congrArg Complex.im h0
    have aux_sym_8919 := congrArg Complex.re h0
    simp at aux_sym_6739 aux_sym_8919
    have hc : g 1 0 = 0 := by
      rcases aux_sym_6739 with h | h
      · exact_mod_cast h
      · exact absurd h τ.im_pos.ne'
    have hd : g 1 1 = 0 := by simpa [hc] using aux_sym_8919
    have aux_sym_6395 := g.2
    rw [Matrix.det_fin_two] at aux_sym_6395
    simp [hc, hd] at aux_sym_6395
  have e := congrArg UpperHalfPlane.coe h
  rw [coe_specialLinearGroup_apply] at e
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast] at e
  rw [div_eq_iff hD] at e
  rw [e]
  ring

private lemma aux_lem_3749 {X Y : Matrix (Fin 2) (Fin 2) ℤ} {τ σ ρ : ℍ} (hX : aux_sym_9908 X τ σ)
    (hY : aux_sym_9908 Y σ ρ) : aux_sym_9908 (Y * X) τ ρ := by
  refine ⟨by rw [Matrix.det_mul]; exact mul_pos hY.1 hX.1, ?_⟩
  obtain ⟨-, hX⟩ := hX
  obtain ⟨-, hY⟩ := hY
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul]
  linear_combination ((X 1 0 : ℂ) * τ + X 1 1) * hY + ((Y 0 0 : ℂ) - Y 1 0 * ρ) * hX

private lemma of_matrix_lem_51 (g : SL(2, ℤ)) {A : Matrix (Fin 2) (Fin 2) ℤ} {τ : ℍ}
    (h : aux_sym_9908 A τ τ) : aux_sym_9908 (g.1 * (A * (g⁻¹).1)) (g • τ) (g • τ) :=
  aux_lem_3749 (aux_lem_3749 (aux_lem_9719 g⁻¹ (inv_smul_smul g τ)) h) (aux_lem_9719 g rfl)

private lemma matrix_lem_77 {X : Matrix (Fin 2) (Fin 2) ℤ} {τ : ℍ} (h : aux_sym_9908 X τ τ) :
    aux_sym_9908 X.adjugate τ τ := by
  refine ⟨by simpa [Matrix.det_adjugate] using h.1, ?_⟩
  simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    Int.cast_neg]
  linear_combination -h.2

private lemma aux_eq_lem_16248 {c : ℕ} (hc : c = 0 ∨ c = 1728) : aux_sym_10519 (complexDef_102 c) = c := by
  rcases hc with rfl | rfl
  · have h : complexDef_102 0 = UpperHalfPlane.ρ := by
      apply UpperHalfPlane.ext
      apply Complex.ext <;> simp [complexDef_102, UpperHalfPlane.ρ]
    rw [h, aux_eq_zero_lem_29]
    simp
  · have h : complexDef_102 1728 = UpperHalfPlane.I := by simp [complexDef_102]
    rw [h, aux_eq_lem_5386]
    norm_num

private lemma eq_of_weierstrass_ring_hom_lem_12 {F F' : Type} [Field F] [Field F'] (f : F →+* F') (W : WeierstrassCurve F) :
    aux_sym_4971 (W.map f) = f (aux_sym_4971 W) := by
  simp [aux_sym_4971, map_div₀, map_pow]

private lemma aux_eq_lem_6643 (c : ℕ) (g U : SL(2, ℤ))
    (hU : U • (g • complexDef_102 c) = g • complexDef_102 c) :
    ∃ U₀ ∈ finsetDef_139 c, U = g * U₀ * g⁻¹ := by
  refine ⟨g⁻¹ * U * g, (aux_iff_lem_2063 c _).1 ?_, by group⟩
  rw [mul_smul, mul_smul, hU, inv_smul_smul]

open Classical in
theorem matrix_det_eq_of_weierstrass_lem_3 (hT : AuxStruct167) {K L : Type} [Field K]
    [NumberField K] [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime] (hp : 1000 ≤ p) (W : WeierstrassCurve K)
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) (τ : ℍ)
    (hτ : ∃ Λ : PeriodPair, weierstrassComplexDef_10 (W.map (ι.comp (algebraMap K L))) Λ ∧
      (τ : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L W.b₂) / 12) (hΔ : W.Δ ≠ 0)
    (l : ℕ) (hl : l.Prime) (h_step_20083 : 5 ≤ l) (aux_sym_2101 : l ≠ p) (q : HeightOneSpectrum (𝓞 K))
    (hq : Ideal.absNorm q.asIdeal = l) (w : HeightOneSpectrum (𝓞 L))
    (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (hj : (aux_sym_4971 W = 0 ∧ l % 3 = 1) ∨ (aux_sym_4971 W = 1728 ∧ l % 4 = 1))
    (σ : L ≃ₐ[K] L) (hσ : algHomDef_140 l w σ) (h_step_35598 : Matrix (Fin 2) (Fin 2) (ZMod p))
    (h_step_3737 : ∀ v, WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[K] L) (e v) = e (h_step_35598.mulVec v)) :
    ∃ A' : Matrix (Fin 2) (Fin 2) ℤ, A'.det = l ∧ aux_sym_9908 A' τ τ ∧
      A'.map ((↑) : ℤ → ZMod p) = h_step_35598 := by
  classical
  have h_step_6784 : 7 ≤ p := by omega
  obtain ⟨Λ, hΛ, h_step_25667, -⟩ := id hτ
  have h_step_47578 : (W.map (ι.comp (algebraMap K L))).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).2 hΔ
  have h_step_34390 : aux_sym_10519 τ = (ι.comp (algebraMap K L)) (aux_sym_4971 W) := by
    rw [eq_of_weierstrass_complex_lem_7 hT.aux_sym_4549 _ h_step_47578 Λ hΛ τ h_step_25667, eq_of_weierstrass_ring_hom_lem_12]
  obtain ⟨c, hc, hjc, aux_sym_446⟩ : ∃ c : ℕ, (c = 0 ∨ c = 1728) ∧ aux_sym_4971 W = c ∧
      ((c = 0 ∧ l % 3 = 1) ∨ (c ≠ 0 ∧ l % 4 = 1)) := by
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨0, Or.inl rfl, by simpa using h1, Or.inl ⟨rfl, h2⟩⟩
    · exact ⟨1728, Or.inr rfl, by rw [h1]; norm_num, Or.inr ⟨by norm_num, h2⟩⟩
  obtain ⟨g, hg⟩ : ∃ g : SL(2, ℤ), g • complexDef_102 c = τ :=
    (hT.aux_sym_1287.2 _ _).1 (by rw [aux_eq_lem_16248 hc, h_step_34390, hjc, map_natCast])
  obtain ⟨A₀, hA₀, h_step_22074⟩ := matrix_det_eq_lem_38 c l hl aux_sym_446
  set A : Matrix (Fin 2) (Fin 2) ℤ := g.1 * (A₀ * (g⁻¹).1) with h_step_53407
  have hA : A.det = l := by
    rw [h_step_53407, Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
      Matrix.SpecialLinearGroup.det_coe, hA₀, one_mul, mul_one]
  have h_step_45515 : aux_sym_9908 A τ τ := by
    rw [← hg]
    exact of_matrix_lem_51 g h_step_22074
  set k := auxDef_13531 c with hk
  set Ξ : (Fin 2 → ZMod p) → L := fun v => weierstrassAlgHomDef_6 k p W (e v) with h_step_13879
  have h_step_53136 : ∀ v, v ≠ 0 → ι (Ξ v) = aux_sym_3180 k p * zmodComplexDef_17 k p v τ := fun v aux_sym_6589 =>
    eq_of_weierstrass_number_field_lem_3 ι p W e he τ hτ hΔ k v aux_sym_6589
  have h_step_45958 : ((l : 𝓞 L)) ∈ w.asIdeal := by
    have hlq : ((l : 𝓞 K)) ∈ q.asIdeal := by
      have h := Ideal.absNorm_mem q.asIdeal
      rw [hq] at h
      exact_mod_cast h
    rw [← hw, Ideal.mem_comap, map_natCast] at hlq
    exact hlq
  have hcop : Nat.gcd l (6 * p) = 1 := by
    refine Nat.Coprime.mul_right ?_ ((Nat.coprime_primes hl Fact.out).2 aux_sym_2101)
    refine (Nat.Prime.coprime_iff_not_dvd hl).2 fun h => ?_
    have aux_sym_10106 := Nat.le_of_dvd (by norm_num) h
    interval_cases l
    all_goals omega
  have h_step_14477 : ((6 * p : ℕ) : 𝓞 L) ∉ w.asIdeal := by
    intro aux_sym_10106
    have h := Nat.gcd_eq_gcd_ab l (6 * p)
    rw [hcop] at h
    have h' := congrArg (Int.cast : ℤ → 𝓞 L) h
    push_cast at h' aux_sym_10106
    have h1 : (1 : 𝓞 L) ∈ w.asIdeal := by
      rw [h']
      exact add_mem (Ideal.mul_mem_right _ _ h_step_45958) (Ideal.mul_mem_right _ _ aux_sym_10106)
    exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  have hint : ∀ v, v ≠ 0 → w.valuation L (Ξ v) ≤ 1 := fun v aux_sym_6589 =>
    le_of_number_field_matrix_lem_2 hT ι p w hl τ A hA h_step_45515 k v aux_sym_6589 _ (h_step_53136 v aux_sym_6589)
  have h_step_43967 : ∀ v, σ (Ξ v) = Ξ (h_step_35598.mulVec v) := fun v => by
    simp only [h_step_13879, weierstrass_alg_hom_lem_2, h_step_3737]
  have aux_sym_8036 : ∀ v, v ≠ 0 → h_step_35598.mulVec v ≠ 0 := by
    intro v aux_sym_6589 h
    have h1 := h_step_3737 v
    rw [h, map_zero] at h1
    have h2 : e v = 0 := WeierstrassCurve.Affine.Point.map_injective (W' := W)
      (f := (σ : L →ₐ[K] L)) (by rw [h1, map_zero])
    exact aux_sym_6589 (he.1 (by rw [h2, map_zero]))
  have h_step_34589 : ∀ v, v ≠ 0 → w.valuation L (Ξ (h_step_35598.mulVec v) - Ξ v ^ l) < 1 := fun v aux_sym_6589 => by
    rw [← h_step_43967 v]
    exact hσ _ (hint v aux_sym_6589)
  have hsep : ∀ a b, a ≠ 0 → b ≠ 0 → w.valuation L (Ξ a - Ξ b) < 1 →
      ∃ U : SL(2, ℤ), U • τ = τ ∧ b = (U.1.map ((↑) : ℤ → ZMod p)).mulVec a := by
    intro a b ha hb hab
    by_contra hcon
    push Not at hcon
    refine hab.ne (eq_of_number_field_matrix_lem_8 hT ι p h_step_6784 w h_step_14477 c g Ξ
      (fun v aux_sym_6589 => by rw [hg]; exact h_step_53136 v aux_sym_6589) a b ha hb fun U hU => hcon U ?_)
    rwa [hg] at hU
  set μ : Finset (Matrix (Fin 2) (Fin 2) (ZMod p)) := (finsetDef_139 c).image
    fun U₀ => ((g * U₀ * g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map ((↑) : ℤ → ZMod p)
    with hμ
  have h_step_53772 : μ.card ≤ 6 := Finset.card_image_le.trans (card_le_lem_240 c)
  have h_step_21465 : ∀ U : SL(2, ℤ), U • τ = τ → U.1.map ((↑) : ℤ → ZMod p) ∈ μ := by
    intro U hU
    rw [← hg] at hU
    obtain ⟨U₀, hU₀, rfl⟩ := aux_eq_lem_6643 c g U hU
    exact Finset.mem_image_of_mem _ hU₀
  obtain ⟨V₁, hV₁⟩ : ∃ V, V ∈ μ := ⟨_, Finset.mem_image_of_mem _ (aux_mem_lem_1014 c)⟩
  have h_step_31773 : ∀ V ∈ μ, ∃ U : SL(2, ℤ), aux_sym_9908 U.1 τ τ ∧
      U.1.map ((↑) : ℤ → ZMod p) = V := by
    intro V hV
    obtain ⟨U₀, hU₀, rfl⟩ := Finset.mem_image.1 hV
    refine ⟨g * U₀ * g⁻¹, aux_lem_9719 _ ?_, rfl⟩
    rw [← hg, mul_smul, mul_smul, inv_smul_smul, (aux_iff_lem_2063 c U₀).2 hU₀]
  set B : Matrix (Fin 2) (Fin 2) (ZMod p) := A.map ((↑) : ℤ → ZMod p) with hB
  have h_step_27787 : (l : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact aux_sym_2101 ((Nat.prime_dvd_prime_iff_eq Fact.out hl).1 h).symm
  have aux_sym_5060 : ∀ Z : Matrix (Fin 2) (Fin 2) ℤ,
      Z.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix Z := fun _ => rfl
  have h_step_51131 : B.det = l := by
    rw [hB, aux_sym_5060, ← RingHom.map_det, hA]
    simp
  have h_step_3820 : ∀ v, v ≠ 0 → B.mulVec v ≠ 0 := fun v aux_sym_6589 =>
    matrix_ne_zero_of_det_zmod_lem (h_step_51131 ▸ h_step_27787) aux_sym_6589
  have h_step_9266 : ∀ X Y : Matrix (Fin 2) (Fin 2) ℤ,
      (X * Y).map ((↑) : ℤ → ZMod p) = X.map ((↑) : ℤ → ZMod p) * Y.map ((↑) : ℤ → ZMod p) :=
    fun X Y => by rw [aux_sym_5060, aux_sym_5060, aux_sym_5060, map_mul]
  rcases aux_sym_8741 hT ι p l hl h_step_20083 aux_sym_2101 w h_step_45958 τ A hA h_step_45515 k Ξ h_step_53136 with h1 | h2
  ·
    have aux_sym_2202 : ∀ a, ∃ U ∈ μ, h_step_35598.mulVec a = U.mulVec (B.mulVec a) := by
      intro a
      by_cases ha : a = 0
      · exact ⟨V₁, hV₁, by simp [ha]⟩
      have hc : w.valuation L (Ξ (B.mulVec a) - Ξ (h_step_35598.mulVec a)) < 1 :=
        lt_of_valuation_lem_114 _ (h1 a ha) (by rw [Valuation.map_sub_swap]; exact h_step_34589 a ha)
      obtain ⟨U, hU, heq⟩ := hsep _ _ (h_step_3820 a ha) (aux_sym_8036 a ha) hc
      exact ⟨_, h_step_21465 U hU, heq⟩
    obtain ⟨V, hV, h_step_52978⟩ := hT.linear p μ h_step_35598 B h_step_6784 h_step_53772 aux_sym_2202
    obtain ⟨U, h_step_16255, rfl⟩ := h_step_31773 V hV
    refine ⟨U.1 * A, by rw [Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe, hA, one_mul],
      aux_lem_3749 h_step_45515 h_step_16255, ?_⟩
    rw [h_step_9266, h_step_52978]
  ·
    have aux_sym_2202 : ∀ a, ∃ U ∈ μ, (h_step_35598 * B).mulVec a =
        U.mulVec (((l : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))).mulVec a) := by
      intro a
      by_cases ha : a = 0
      · exact ⟨V₁, hV₁, by simp [ha]⟩
      have hla : (l : ZMod p) • a ≠ 0 := smul_ne_zero h_step_27787 ha
      have hc : w.valuation L (Ξ ((l : ZMod p) • a) - Ξ (h_step_35598.mulVec (B.mulVec a))) < 1 := by
        rw [Valuation.map_sub_swap]
        exact lt_of_valuation_lem_114 _ (h_step_34589 _ (h_step_3820 a ha)) (h2 a ha)
      obtain ⟨U, hU, heq⟩ := hsep _ _ hla (aux_sym_8036 _ (h_step_3820 a ha)) hc
      refine ⟨_, h_step_21465 U hU, ?_⟩
      rw [← Matrix.mulVec_mulVec, heq, Matrix.smul_mulVec, Matrix.one_mulVec]
    obtain ⟨V, hV, h_step_52978⟩ := hT.linear p μ (h_step_35598 * B) _ h_step_6784 h_step_53772 aux_sym_2202
    have h_step_36715 : h_step_35598 = V * B.adjugate := by
      have h3 : (l : ZMod p) • h_step_35598 = (l : ZMod p) • (V * B.adjugate) := by
        have h4 := congrArg (· * B.adjugate) h_step_52978
        simp only [Matrix.mul_assoc, Matrix.mul_adjugate, h_step_51131, Matrix.mul_smul, Matrix.mul_one,
          Matrix.smul_mul] at h4
        exact h4
      exact smul_right_injective _ h_step_27787 h3
    have hadj : A.adjugate.map ((↑) : ℤ → ZMod p) = B.adjugate := by
      rw [hB, aux_sym_5060, aux_sym_5060, RingHom.map_adjugate]
    have h_step_7980 : A.adjugate.det = l := by
      rw [Matrix.det_adjugate, hA]
      simp
    obtain ⟨U, h_step_16255, rfl⟩ := h_step_31773 V hV
    refine ⟨U.1 * A.adjugate, by rw [Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe, h_step_7980, one_mul],
      aux_lem_3749 (matrix_lem_77 h_step_45515) h_step_16255, ?_⟩
    rw [h_step_9266, hadj, h_step_36715]

end AuxNs3019
