module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix15
public import Proofs.Weierstrass.WeierstrassValuationMvpoly2
public import Proofs.NumberField.NumberFieldMvpolyPoly74
public import Proofs.NumberField.NumberFieldMatrixDet41
public import Proofs.NumberField.NumberFieldPlaceMatrixEq15
public import Proofs.NumberField.NumberFieldValuationMatrix4
public import Proofs.Weierstrass.WeierstrassGaloisNumberFieldLe6
public import Proofs.Weierstrass.WeierstrassGaloisNumberField23
public import Proofs.Weierstrass.WeierstrassGaloisNumberFieldEq27
public import Proofs.NumberField.NumberFieldMatrixTraceEqZero
public import Proofs.NumberField.NumberFieldMatrixDet49
public import Proofs.Weierstrass.WeierstrassGaloisNumberFieldLe5
public import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationEq13

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

section Helpers

variable {p : ℕ} [Fact p.Prime]

private lemma le_of_number_field_lem_29 {K : Type} [Field K] [NumberField K]
    {v : HeightOneSpectrum (𝓞 K)} {x : K} (h : 0 ≤ aux_sym_7900 v x) : v.valuation K x ≤ 1 := by
  have h' : WithZero.log (v.valuation K x) ≤ 0 := by
    unfold aux_sym_7900 at h
    linarith
  simpa using WithZero.le_exp_of_log_le h'

lemma trace_zmod_eq_lem (g U : SL(2, ℤ)) :
    ((g * U * g⁻¹).1.map ((↑) : ℤ → ZMod p)).trace = (U.1.trace : ZMod p) := by
  have h : (g * U * g⁻¹).1.trace = U.1.trace := by
    have hg : (g⁻¹).1 * g.1 = 1 := congrArg Subtype.val (inv_mul_cancel g)
    rw [show (g * U * g⁻¹).1 = g.1 * U.1 * (g⁻¹).1 from rfl, Matrix.trace_mul_cycle, hg,
      Matrix.one_mul]
  rw [← h, Matrix.trace_fin_two, Matrix.trace_fin_two]
  simp

lemma ne_of_zmod_lem_10 {g U : SL(2, ℤ)}
    (h : ∀ s : ZMod p, (g * U * g⁻¹).1.map ((↑) : ℤ → ZMod p) ≠ s • 1) : ∀ s : ℤ, U.1 ≠ s • 1 := by
  intro s hs
  apply h s
  have e : (g * U * g⁻¹).1 = s • 1 := by
    have hg : g.1 * (g⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel g)
    rw [show (g * U * g⁻¹).1 = g.1 * U.1 * (g⁻¹).1 from rfl, hs, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, hg]
  ext i j
  rw [Matrix.map_apply, e]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

end Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

lemma eq_zero_of_weierstrass_matrix_lem
    (h_step_8035 : matrixZmodDef_19) (h_step_25124 : zmodComplexDef_3) (aux_sym_7253 : zmodDef_293) (h_step_18403 : zmodComplexDef_18)
    (h_step_19722 : mvpolyPolyRingHomDef) (h_step_8352 : matrixZmodFinsetDef) (h_step_40867 : complexDef_569) (aux_sym_5952 : auxDef_3268)
    (h_step_8187 : polyIdealAlgHomDef_3) (h_step_22712 : polyIdealAlgHomDef)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 37 ≤ p) {ι : L →+* ℂ}
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P : aux_decl_720 F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : algHomComapDef_4 w v) (h_step_35262 : aux_sym_7900 v (6 * p : F) = 0)
    (hj : v.valuation F (aux_sym_4971 W) ≤ 1) {σ : L ≃ₐ[F] L} {M : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hσ : AuxNs3302 w σ) (hM : AuxNs2996 P.e σ M) (hns : ∀ s : ZMod p, M ≠ s • 1) :
    ∃ c : ℕ, (c = 0 ∨ c = 1728) ∧ v.valuation F (aux_sym_4971 W - c) < 1 := by
  by_contra aux_sym_8036
  push Not at aux_sym_8036
  have h0 := aux_sym_8036 0 (Or.inl rfl)
  have h1728 := aux_sym_8036 1728 (Or.inr rfl)
  simp only [Nat.cast_zero, sub_zero, Nat.cast_ofNat] at h0 h1728
  obtain ⟨s, hs⟩ := zmod_eq_of_weierstrass_matrix_lem h_step_8035 h_step_25124 aux_sym_7253 h_step_18403 h_step_19722 h_step_8352 h_step_40867 aux_sym_5952 h_step_8187 h_step_22712 hΔ hp hζ
    P hwv h_step_35262 hj (not_lt.2 h0) (not_lt.2 h1728) hσ hM
  exact hns s hs

lemma valuation_subfield_eq_zero_of_ring_hom_lem (h_step_8035 : matrixZmodDef_19) (h_step_25124 : zmodComplexDef_3)
    (h_step_18403 : zmodComplexDef_18) (h_step_19722 : mvpolyPolyRingHomDef) (h_step_22712 : polyIdealAlgHomDef) (aux_sym_5952 : auxDef_3268)
    (ι : L →+* ℂ) (w : HeightOneSpectrum (𝓞 L)) (p : ℕ) [Fact p.Prime] :
    ∃ (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K) (v' : Valuation K ℝ≥0), numberFieldValuationRingHomDef ι w K hK v' ∧
      ∀ c : ℕ, (c = 0 ∨ c = 1728) → subfieldZmodComplexDef K p c := by
  obtain ⟨S₀, h_step_11691, h_step_30206, h_step_511⟩ :=
    zmod_complex_mem_of_prime_lem h_step_8035 h_step_25124 h_step_18403 h_step_19722 h_step_22712 aux_sym_5952 p (c := 0) (Or.inl rfl)
  obtain ⟨S₁, hS₁, h_step_32444, h_step_47173⟩ :=
    zmod_complex_mem_of_prime_lem h_step_8035 h_step_25124 h_step_18403 h_step_19722 h_step_22712 aux_sym_5952 p (c := 1728) (Or.inr rfl)
  have h_step_49188 : ∀ s ∈ S₀ ∪ S₁, IsAlgebraic ℚ s := by
    rintro s (hs | hs)
    exacts [h_step_30206 s hs, h_step_32444 s hs]
  obtain ⟨K, hK, v', hSK, aux_sym_9549⟩ := valuation_subfield_mem_of_number_field_lem ι w (S₀ ∪ S₁) (h_step_11691.union hS₁) h_step_49188
  refine ⟨K, hK, v', aux_sym_9549, fun c hc γ k a b => ?_⟩
  rcases hc with rfl | rfl
  · exact ⟨hSK (Set.mem_union_left _ (h_step_511 γ k a b).1), hSK (Set.mem_union_left _ (h_step_511 γ k a b).2)⟩
  · exact ⟨hSK (Set.mem_union_right _ (h_step_47173 γ k a b).1),
      hSK (Set.mem_union_right _ (h_step_47173 γ k a b).2)⟩

theorem alg_hom_of_weierstrass_matrix_lem
    (h_step_8035 : matrixZmodDef_19) (h_step_25124 : zmodComplexDef_3) (h_step_30533 : ringHomZmodComplexDef) (aux_sym_7253 : zmodDef_293)
    (h_step_18403 : zmodComplexDef_18) (h_step_19722 : mvpolyPolyRingHomDef) (h_step_8352 : matrixZmodFinsetDef) (h_step_40867 : complexDef_569)
    (h_step_23508 : complexDef_539) (aux_sym_5952 : auxDef_3268) (h_step_23143 : valuationMvpolyPolyDef_2) (h_step_8187 : polyIdealAlgHomDef_3)
    (h_step_22712 : polyIdealAlgHomDef) (h_step_21208 : mvpolyIdealAlgHomDef_6)
    (h_step_35325 : matrixDetZmodDef_7) (h_step_9927 : matrixDetTraceDef_11)
    {W₁ W₂ : WeierstrassCurve F} (hΔ₁ : W₁.Δ ≠ 0) (h_step_12010 : W₂.Δ ≠ 0) {p : ℕ} [Fact p.Prime]
    (h_step_7970 : 100 ≤ p) {ι : L →+* ℂ} {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P₁ : aux_decl_720 F L W₁ p ι ζ)
    (P₂ : aux_decl_720 F L W₂ p ι ζ) {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → aux_sym_540 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → aux_sym_540 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : AuxNs1031 t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ht : t ≠ 0) (ρ : L) (hρ : ι ρ = R ψ P₁.τ P₂.τ) (h_step_22640 : ρ ≠ 0)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)} (hwv : algHomComapDef_4 w v)
    (h_step_35262 : aux_sym_7900 v (6 * p : F) = 0)
    (h₁ : 0 ≤ aux_sym_7900 v (aux_sym_4971 W₁)) (h₂ : 0 ≤ aux_sym_7900 v (aux_sym_4971 W₂))
    (h_step_28688 : numberFieldDef_110 v (aux_sym_4971 W₁) ∨ numberFieldDef_110 v (aux_sym_4971 W₂))
    (h_step_6623 : ∃ (σ : L ≃ₐ[F] L) (M₁ M₂ : Matrix (Fin 2) (Fin 2) (ZMod p)), AuxNs3302 w σ ∧
      AuxNs2996 P₁.e σ M₁ ∧ AuxNs2996 P₂.e σ M₂ ∧ (∀ s : ZMod p, M₁ ≠ s • 1) ∧
      matrixTraceZmodDef ψ M₁ M₂)
    (hτ : P₁.τ = P₂.τ ∨ ∀ (σ : L ≃ₐ[F] L) (M₁ M₂ : Matrix (Fin 2) (Fin 2) (ZMod p)),
      AuxNs2996 P₁.e σ M₁ → AuxNs2996 P₂.e σ M₂ → ψ * M₁ = M₂ * ψ) :
    auxDef_1645 p A N ρ (algebraMap F L (aux_sym_4971 W₁)) (algebraMap F L (aux_sym_4971 W₂)) w
      (auxDef_3039 (F := F) w * auxDef_7919 p) := by
  obtain ⟨σ, M₁, M₂, hσ, hM₁, hM₂, hns, hcomp⟩ := h_step_6623
  have hv₁ := le_of_number_field_lem_29 h₁
  have hv₂ := le_of_number_field_lem_29 h₂
  have h_step_43690 : ψ.det ≠ 0 := hψ ▸ ht
  have aux_sym_6395 : IsUnit ψ.det := isUnit_iff_ne_zero.2 h_step_43690
  have h_step_23711 : IsUnit ψ := (Matrix.isUnit_iff_isUnit_det ψ).2 aux_sym_6395
  have h_step_17146 : ∀ s : ZMod p, M₂ ≠ s • 1 := by
    intro s hs
    rcases hcomp with h | ⟨h, -⟩
    · apply hns s
      refine h_step_23711.mul_left_cancel ?_
      rw [h, hs, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    · exact hns s (h.trans hs)
  have aux_sym_6778 : M₁.trace = M₂.trace := by
    rcases hcomp with h | ⟨h, -⟩
    · have e : M₂ = ψ * M₁ * ψ⁻¹ := by
        rw [h, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ aux_sym_6395, Matrix.mul_one]
      rw [e, Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul _ aux_sym_6395, Matrix.one_mul]
    · rw [h]
  have hp : 37 ≤ p := by omega
  obtain ⟨c₁, hc₁, h_step_36653⟩ := eq_zero_of_weierstrass_matrix_lem h_step_8035 h_step_25124 aux_sym_7253 h_step_18403 h_step_19722 h_step_8352 h_step_40867 aux_sym_5952 h_step_8187 h_step_22712 hΔ₁ hp hζ
    P₁ hwv h_step_35262 hv₁ hσ hM₁ hns
  obtain ⟨c₂, hc₂, h_step_20841⟩ := eq_zero_of_weierstrass_matrix_lem h_step_8035 h_step_25124 aux_sym_7253 h_step_18403 h_step_19722 h_step_8352 h_step_40867 aux_sym_5952 h_step_8187 h_step_22712 h_step_12010 hp hζ
    P₂ hwv h_step_35262 hv₂ hσ hM₂ h_step_17146
  obtain ⟨K, hK, v', aux_sym_9549, h_step_828⟩ :=
    valuation_subfield_eq_zero_of_ring_hom_lem h_step_8035 h_step_25124 h_step_18403 h_step_19722 h_step_22712 aux_sym_5952 ι w p
  obtain ⟨g₁, hm₁⟩ := exists_of_weierstrass_valuation_lem h_step_8035 h_step_25124 aux_sym_7253 h_step_18403 h_step_19722 h_step_40867 aux_sym_5952 h_step_8187 h_step_22712 hΔ₁ hp hζ P₁ hwv h_step_35262
    hc₁ h_step_36653 K hK v' aux_sym_9549 (h_step_828 c₁ hc₁)
  obtain ⟨g₂', h_step_28665⟩ := exists_of_weierstrass_valuation_lem h_step_8035 h_step_25124 aux_sym_7253 h_step_18403 h_step_19722 h_step_40867 aux_sym_5952 h_step_8187 h_step_22712 h_step_12010 hp hζ P₂ hwv h_step_35262
    hc₂ h_step_20841 K hK v' aux_sym_9549 (h_step_828 c₂ hc₂)
  obtain ⟨U₁, hU₁, h_step_26077⟩ := zmod_eq_of_weierstrass_valuation_lem h_step_8035 h_step_25124 h_step_30533 aux_sym_7253 h_step_18403 h_step_8352 aux_sym_5952 h_step_8187 h_step_22712
    hΔ₁ hp hζ P₁ hwv h_step_35262 hv₁ hc₁ K hK v' aux_sym_9549 (h_step_828 c₁ hc₁) hm₁ hσ hM₁
  obtain ⟨h_step_38619, h_step_43455, h_step_22151⟩ := zmod_eq_of_weierstrass_valuation_lem h_step_8035 h_step_25124 h_step_30533 aux_sym_7253 h_step_18403 h_step_8352 aux_sym_5952 h_step_8187 h_step_22712
    h_step_12010 hp hζ P₂ hwv h_step_35262 hv₂ hc₂ K hK v' aux_sym_9549 (h_step_828 c₂ hc₂) h_step_28665 hσ hM₂
  have hc : c₁ = c₂ := by
    have e : ((U₁.1.trace : ℤ) : ZMod p) = ((h_step_38619.1.trace : ℤ) : ZMod p) := by
      rw [← trace_zmod_eq_lem g₁ U₁, ← trace_zmod_eq_lem g₂' h_step_38619, ← h_step_26077, ← h_step_22151, aux_sym_6778]
    have t₁ := trace_ne_zero_lem_2 c₁ U₁ hU₁ (ne_of_zmod_lem_10 (h_step_26077 ▸ hns))
    have t₂ := trace_ne_zero_lem_2 c₂ h_step_38619 h_step_43455 (ne_of_zmod_lem_10 (h_step_22151 ▸ h_step_17146))
    rcases hc₁ with rfl | rfl <;> rcases hc₂ with rfl | rfl
    · rfl
    · rcases t₁.1 rfl with h | h <;> rw [h, t₂.2 (by norm_num)] at e <;> simp at e
    · rcases t₂.1 rfl with h | h <;> rw [h, t₁.2 (by norm_num)] at e <;> simp at e
    · rfl
  subst hc
  obtain ⟨g₂, hm₂, hg⟩ : ∃ g₂ : SL(2, ℤ),
      numberFieldValuationRingHomDef_4 ι w p (auxDef_13531 c₁) P₂.τ (complexDef_102 c₁) g₂ K v' ∧
        (ψ * M₁ = M₂ * ψ ∨ g₁ = g₂) := by
    rcases hτ with h | h
    · exact ⟨g₁, h ▸ hm₁, Or.inr rfl⟩
    · exact ⟨g₂', h_step_28665, Or.inl (h σ M₁ M₂ hM₁ hM₂)⟩
  obtain ⟨U₂, hU₂, h_step_5360⟩ := zmod_eq_of_weierstrass_valuation_lem h_step_8035 h_step_25124 h_step_30533 aux_sym_7253 h_step_18403 h_step_8352 aux_sym_5952 h_step_8187 h_step_22712
    h_step_12010 hp hζ P₂ hwv h_step_35262 hv₂ hc₁ K hK v' aux_sym_9549 (h_step_828 c₁ hc₁) hm₂ hσ hM₂
  obtain ⟨s, hcard, hs⟩ := matrix_finset_eq_of_det_lem h_step_35325 h_step_9927 h_step_7970 c₁ hU₁ hU₂ h_step_43690
    (by rw [← h_step_26077]; exact hns) (by rw [← h_step_26077, ← h_step_5360]; exact hcomp)
    (by rw [← h_step_26077, ← h_step_5360]; exact hg)
  have h_step_9445 := of_weierstrass_valuation_lem h_step_8035 h_step_25124 h_step_30533 aux_sym_7253 h_step_18403 h_step_19722 h_step_8352 h_step_40867 h_step_23508 aux_sym_5952 h_step_23143 h_step_8187 h_step_22712 h_step_21208
    hΔ₁ h_step_12010 hp hζ P₁ P₂ hR ψ hψ ρ hρ h_step_22640 hwv h_step_35262 hc₁ h_step_36653 h_step_20841 K hK v' aux_sym_9549 (h_step_828 c₁ hc₁) hm₁ hm₂
    (hR.order ψ _ _ s hψ hs)
  replace h_step_9445 := (div_le_div_of_nonneg_left (b := 3) (by positivity) (by split_ifs <;> norm_num)
    (by split_ifs <;> norm_num)).trans h_step_9445
  push_cast at h_step_9445
  have hb : ∀ j : F, 0 ≤ aux_sym_7900 v j → min 0 (aux_sym_7900 w (algebraMap F L j) : ℝ) = 0 := by
    intro j hj
    rw [alg_hom_eq_lem_345 hwv]
    have : (0 : ℤ) ≤ auxDef_3039 (F := F) w * aux_sym_7900 v j := mul_nonneg (by positivity) hj
    exact min_eq_left (by exact_mod_cast this)
  unfold auxDef_1645 auxDef_9287 auxDef_7919
  rw [hb _ h₁, hb _ h₂, ← hcard]
  have e : (N : ℝ) * (auxDef_3039 (F := F) w * ((s.card : ℝ) / 3)) =
      (N * s.card * auxDef_3039 (F := F) w : ℝ) / 3 := by ring
  linarith

end AuxNs3019
