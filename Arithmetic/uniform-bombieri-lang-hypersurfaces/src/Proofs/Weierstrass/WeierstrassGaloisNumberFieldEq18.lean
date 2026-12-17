module
public import Proofs.NumberField.NumberFieldValuationMatrix4
public import Proofs.NumberField.NumberFieldMvpolyPoly74
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrixNeZero9
public import Proofs.NumberField.NumberFieldPlaceMatrixEq15
public import Proofs.Complex.ComplexFinsetCard
public import Proofs.Matrix.MatrixZmodPrimeEq17

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

section Helpers

private lemma aux_eq_lem_2662 {p : ℕ} (A B : SL(2, ℤ)) :
    (A * B).1.map ((↑) : ℤ → ZMod p) = A.1.map (↑) * B.1.map (↑) :=
  (Int.castRingHom (ZMod p)).mapMatrix.map_mul A.1 B.1

private lemma zmod_eq_lem_264 {p : ℕ} (g : SL(2, ℤ)) :
    g.1.map ((↑) : ℤ → ZMod p) * (g⁻¹).1.map (↑) = 1 := by
  rw [← aux_eq_lem_2662, mul_inv_cancel]
  simp

private lemma zmod_eq_lem_120 {p : ℕ} (g : SL(2, ℤ)) :
    (g⁻¹).1.map ((↑) : ℤ → ZMod p) * g.1.map (↑) = 1 := by
  rw [← aux_eq_lem_2662, inv_mul_cancel]
  simp

private lemma aux_le_lem_4310 {K : Subfield ℂ} (v' : Valuation K ℝ≥0) {A : Subring ℂ}
    (hA : ∀ z ∈ A, ∃ h : z ∈ K, v' ⟨z, h⟩ ≤ 1) {y : ℂ} (hy : y ∈ K) (hint : IsIntegral A y) :
    v' ⟨y, hy⟩ ≤ 1 := by
  let f : A →+* v'.integer :=
    { toFun := fun z => ⟨⟨z, (hA z z.2).1⟩, (hA z z.2).2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  obtain ⟨Q, h_step_30683, hQ⟩ := hint
  have hint' : IsIntegral v'.integer (⟨y, hy⟩ : K) := by
    refine ⟨Q.map f, h_step_30683.map f, Subtype.val_injective ?_⟩
    change K.subtype (Polynomial.eval₂ (algebraMap v'.integer K) ⟨y, hy⟩ (Q.map f)) = K.subtype 0
    rw [Polynomial.hom_eval₂, Polynomial.eval₂_map, map_zero]
    exact hQ
  exact (Valuation.integer.integers v').mem_of_integral hint'

end Helpers

section Torsion

variable {F L : Type} [Field F] [Field L] [Algebra F L]

private lemma aux_lem_9771 {W : WeierstrassCurve F} (σ : L ≃ₐ[F] L) (P : (W.baseChange L).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) P).xRep 0 = σ (P.xRep 0) := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [WeierstrassCurve.Affine.Point.map, WeierstrassCurve.Affine.Point.xRep]
  · simp [WeierstrassCurve.Affine.Point.map_some]

private lemma eq_of_weierstrass_matrix_lem_4 {W : WeierstrassCurve F} {p : ℕ}
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} {σ : L ≃ₐ[F] L}
    {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (hM : AuxNs2996 e σ M) (k : Fin 3)
    (a : Fin 2 → ZMod p) : σ (weierstrassAlgHomZmodDef_6 e k a) = weierstrassAlgHomZmodDef_6 e k (M *ᵥ a) := by
  have hx : σ ((e a).xRep 0) = (e (M *ᵥ a)).xRep 0 := by
    rw [← hM a, aux_lem_9771]
  fin_cases k <;>
    simp [weierstrassAlgHomZmodDef_6, map_div₀, map_mul, map_add, map_pow, AlgEquiv.commutes, hx, map_ofNat]

end Torsion

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem zmod_eq_of_weierstrass_valuation_lem
    (h_step_8035 : matrixZmodDef_19) (h_step_25124 : zmodComplexDef_3) (h_step_30533 : ringHomZmodComplexDef) (aux_sym_7253 : zmodDef_293)
    (h_step_18403 : zmodComplexDef_18) (h_step_8352 : matrixZmodFinsetDef) (aux_sym_5952 : auxDef_3268) (h_step_8187 : polyIdealAlgHomDef_3)
    (h_step_22712 : polyIdealAlgHomDef)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ}
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P : aux_decl_720 F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : algHomComapDef_4 w v) (h_step_35262 : aux_sym_7900 v (6 * p : F) = 0)
    (hj : v.valuation F (aux_sym_4971 W) ≤ 1) {c : ℕ} (hc : c = 0 ∨ c = 1728) {g : SL(2, ℤ)}
    (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K) (v' : Valuation K ℝ≥0) (aux_sym_9549 : numberFieldValuationRingHomDef ι w K hK v')
    (h_step_828 : subfieldZmodComplexDef K p c)
    (hg : numberFieldValuationRingHomDef_4 ι w p (auxDef_13531 c) P.τ (complexDef_102 c) g K v') {σ : L ≃ₐ[F] L}
    {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (hσ : AuxNs3302 w σ) (hM : AuxNs2996 P.e σ M) :
    ∃ U : SL(2, ℤ), U • complexDef_102 c = complexDef_102 c ∧
      M = (g * U * g⁻¹).1.map ((↑) : ℤ → ZMod p) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  set k := auxDef_13531 c with hk
  set τ₀ := complexDef_102 c with h_step_13602
  set G : Matrix (Fin 2) (Fin 2) (ZMod p) := g.1.map ((↑) : ℤ → ZMod p) with hG
  set aux_sym_5294 : Matrix (Fin 2) (Fin 2) (ZMod p) := (g⁻¹).1.map ((↑) : ℤ → ZMod p) with h_step_28050
  have h_step_7300 : G * aux_sym_5294 = 1 := zmod_eq_lem_264 g
  have h_step_15938 : aux_sym_5294 * G = 1 := zmod_eq_lem_120 g
  have h_step_26510 : ∀ b, b ≠ 0 → aux_sym_5294 *ᵥ b ≠ 0 := by
    intro b hb h
    apply hb
    have := congrArg (G *ᵥ ·) h
    simp only [mulVec_mulVec, h_step_7300, one_mulVec, mulVec_zero] at this
    exact this
  have h_step_25479 : ∀ b, zmodComplexDef_17 k p b (g • τ₀) = zmodComplexDef_17 k p (aux_sym_5294 *ᵥ b) τ₀ := by
    intro b
    have h := h_step_8035 k p g (aux_sym_5294 *ᵥ b) τ₀
    rwa [mulVec_mulVec, h_step_7300, one_mulVec] at h
  have h_step_44372 := eq_of_weierstrass_matrix_lem_4 hM k
  have h_step_29088 : ∀ a, a ≠ 0 → M *ᵥ a ≠ 0 := by
    intro a ha h0
    apply ha
    apply P.aux_sym_8880
    apply WeierstrassCurve.Affine.Point.map_injective (W' := W) (f := (σ : L →ₐ[F] L))
    rw [hM a, h0, map_zero, map_zero]
  have hι : ∀ a, a ≠ 0 → ι (weierstrassAlgHomZmodDef_6 P.e k a) = zmodComplexDef_17 k p a P.τ :=
    fun a ha => eq_of_weierstrass_ring_hom_lem_19 hΔ P k ha
  have hint : ∀ b, b ≠ 0 → w.valuation L (weierstrassAlgHomZmodDef_6 P.e k b) ≤ 1 := by
    intro b hb
    obtain ⟨h₁, h₂, hle, hlt⟩ := hg b hb
    set x := weierstrassAlgHomZmodDef_6 P.e k b with hx
    by_cases hx0 : x = 0
    · simp [hx0]
    have e : (⟨ι x, hK x⟩ : K) = (⟨_, h₁⟩ - ⟨_, h₂⟩) + ⟨_, h₂⟩ := by
      rw [sub_add_cancel]
      exact Subtype.ext (hι b hb)
    have h1 : v' ⟨ι x, hK x⟩ ≤ 1 := by
      rw [e]
      exact (v'.map_add _ _).trans (max_le hlt.le hle)
    rw [aux_sym_9549 x hx0, zpow_le_one_iff_right₀ one_lt_two, neg_nonpos] at h1
    unfold aux_sym_7900 at h1
    rw [neg_nonneg, ← WithZero.exp_le_exp, WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx0),
      WithZero.exp_zero] at h1
    exact h1
  have h_step_18966 : ∀ a, a ≠ 0 → ∀ (h₁ : zmodComplexDef_17 k p (M *ᵥ a) P.τ ∈ K) (h₂ : zmodComplexDef_17 k p a P.τ ∈ K),
      v' (⟨_, h₁⟩ - ⟨_, h₂⟩) < 1 := by
    intro a ha h₁ h₂
    set x := weierstrassAlgHomZmodDef_6 P.e k (M *ᵥ a) - weierstrassAlgHomZmodDef_6 P.e k a with hx
    have e : (⟨_, h₁⟩ - ⟨_, h₂⟩ : K) = ⟨ι x, hK x⟩ :=
      Subtype.ext (by
        change _ - _ = ι x
        rw [hx, map_sub, hι a ha, hι _ (h_step_29088 a ha)])
    rw [e]
    by_cases hx0 : x = 0
    · have : (⟨ι x, hK x⟩ : K) = 0 := Subtype.ext (by simp [hx0])
      rw [this, map_zero]
      exact zero_lt_one
    have hlt : w.valuation L x < 1 := by
      have := hσ _ (hint a ha)
      rwa [h_step_44372] at this
    rw [aux_sym_9549 x hx0, zpow_lt_one_iff_right₀ one_lt_two, neg_neg_iff_pos]
    have aux_sym_10642 : w.valuation L x ≠ 0 := (Valuation.ne_zero_iff _).2 hx0
    have hl : WithZero.log (w.valuation L x) < 0 := by
      rwa [WithZero.log_lt_iff_lt_exp aux_sym_10642, WithZero.exp_zero]
    unfold aux_sym_7900
    omega
  have hcyc : ∀ z ∈ aux_sym_540 p, ∃ h : z ∈ K, v' ⟨z, h⟩ ≤ 1 := by
    have hle : aux_sym_540 p ≤ (v'.integer).map K.subtype := by
      rw [aux_sym_540, Subring.closure_le, Set.singleton_subset_iff]
      have hprim : IsPrimitiveRoot (ι ζ) p := hζ.map_of_injective ι.injective
      have aux_sym_5406 : ((ZMod.stdAddChar (1 : ZMod p) : ℂ)) ^ p = 1 := by
        rw [← AddChar.map_nsmul_eq_pow]
        simp
      obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one aux_sym_5406
      refine ⟨⟨ι (ζ ^ i), hK _⟩, ?_, by simp [hi]⟩
      have h1 : (⟨ι (ζ ^ i), hK _⟩ : K) ^ p = 1 := by
        apply Subtype.ext
        simp only [SubmonoidClass.coe_pow, OneMemClass.coe_one]
        rw [← map_pow, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, map_one]
      have h2 : v' ⟨ι (ζ ^ i), hK _⟩ ^ p = 1 := by rw [← map_pow, h1, map_one]
      have h3 : v' ⟨ι (ζ ^ i), hK _⟩ ≤ 1 := by
        by_contra h
        push Not at h
        exact (one_lt_pow₀ h hp0).ne' h2
      exact (Valuation.mem_integer_iff _ _).2 h3
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Subring.mem_map.1 (hle hz)
    exact ⟨y.2, hy⟩
  have h_step_14477 : v' ((6 * p : ℕ) : K) = 1 := by
    have hx0 : ((6 * p : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have e : ((6 * p : ℕ) : K) = ⟨ι ((6 * p : ℕ) : L), hK _⟩ :=
      Subtype.ext (by
        show _ = ι _
        rw [map_natCast]
        norm_cast)
    have ho : aux_sym_7900 w ((6 * p : ℕ) : L) = 0 := by
      have : ((6 * p : ℕ) : L) = algebraMap F L (6 * p : F) := by
        rw [map_mul, map_natCast, map_ofNat]
        push_cast
        ring
      rw [this, alg_hom_eq_lem_345 hwv, h_step_35262, mul_zero]
    rw [e, aux_sym_9549 _ hx0, ho, neg_zero, zpow_zero]
  have hsep : ∀ a, a ≠ 0 → ∃ U ∈ finsetDef_139 c,
      aux_sym_5294 *ᵥ (M *ᵥ a) = (U.1.map ((↑) : ℤ → ZMod p)) *ᵥ (aux_sym_5294 *ᵥ a) := by
    intro a ha
    by_contra aux_sym_8036
    push Not at aux_sym_8036
    obtain ⟨hne', m, hy⟩ := complex_ne_of_matrix_zmod_lem_3 h_step_8187 (h_step_26510 a ha)
      (h_step_26510 _ (h_step_29088 a ha)) aux_sym_8036
    obtain ⟨h₁, h₂, -, h_step_7099⟩ := hg a ha
    obtain ⟨h₁', h₂', -, h_step_26711⟩ := hg (M *ᵥ a) (h_step_29088 a ha)
    rw [← h_step_25479, ← h_step_25479] at hne' hy
    set D : K := ⟨_, h₂'⟩ - ⟨_, h₂⟩ with hD
    have hD0 : D ≠ 0 := fun h => hne' (by simpa [hD, sub_eq_zero] using congrArg Subtype.val h)
    have h_step_48656 : v' D < 1 := by
      have e : D = (⟨_, h₂'⟩ - ⟨_, h₁'⟩) + ((⟨_, h₁'⟩ - ⟨_, h₁⟩) + (⟨_, h₁⟩ - ⟨_, h₂⟩)) := by
        rw [hD]
        ring
      rw [e]
      refine v'.map_add_lt ?_ (v'.map_add_lt (h_step_18966 a ha h₁' h₁) h_step_7099)
      rw [Valuation.map_sub_swap]
      exact h_step_26711
    set Y : K := ((6 * p : ℕ) : K) ^ m / D with hY
    have h_step_43800 : (Y : ℂ) = (6 * p : ℂ) ^ m /
        (zmodComplexDef_17 k p (M *ᵥ a) (g • τ₀) - zmodComplexDef_17 k p a (g • τ₀)) := by
      rw [hY, hD]
      push_cast
      rfl
    have h_step_36684 : v' Y ≤ 1 := by
      have := aux_le_lem_4310 v' hcyc Y.2 (by rw [h_step_43800]; exact hy)
      exact this
    have h_step_12743 : Y * D = ((6 * p : ℕ) : K) ^ m := div_mul_cancel₀ _ hD0
    have aux_sym_1515 := congrArg v' h_step_12743
    rw [map_mul, map_pow, h_step_14477, one_pow] at aux_sym_1515
    have hlt : v' Y * v' D < 1 :=
      calc v' Y * v' D ≤ 1 * v' D := mul_le_mul_left h_step_36684 _
        _ < 1 := by rwa [one_mul]
    exact hlt.ne aux_sym_1515
  have hconj : ∀ U : SL(2, ℤ),
      (g * U * g⁻¹).1.map ((↑) : ℤ → ZMod p) = G * U.1.map (↑) * aux_sym_5294 := by
    intro U
    rw [aux_eq_lem_2662, aux_eq_lem_2662]
  set μ := (finsetDef_139 c).image
    (fun U : SL(2, ℤ) => (g * U * g⁻¹).1.map ((↑) : ℤ → ZMod p)) with hμ
  have hcard : μ.card ≤ 6 := Finset.card_image_le.trans (card_le_lem_240 c)
  obtain ⟨U', h_step_4645, hMU⟩ := h_step_8352 p μ M 1 (by omega) hcard (fun a => by
    by_cases ha : a = 0
    · exact ⟨_, Finset.mem_image_of_mem _ (aux_mem_lem_1014 c), by simp [ha]⟩
    · obtain ⟨U, hU, h_step_36029⟩ := hsep a ha
      refine ⟨_, Finset.mem_image_of_mem _ hU, ?_⟩
      rw [one_mulVec, hconj, ← mulVec_mulVec, ← mulVec_mulVec, ← h_step_36029, mulVec_mulVec, h_step_7300,
        one_mulVec])
  obtain ⟨U, hU, rfl⟩ := Finset.mem_image.1 h_step_4645
  exact ⟨U, (aux_iff_lem_2063 c U).2 hU, by rw [hMU, Matrix.mul_one]⟩

end AuxNs3019
