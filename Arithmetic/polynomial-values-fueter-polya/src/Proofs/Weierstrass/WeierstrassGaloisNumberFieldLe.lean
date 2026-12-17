module
public import Proofs.NumberField.NumberFieldValuationMatrix4
public import Proofs.NumberField.NumberFieldMvpolyPoly74
public import Proofs.NumberField.NumberFieldPlaceMatrixEq15
public import Proofs.NumberField.NumberFieldValuationPoly19
public import Proofs.NumberField.NumberFieldValuationMvpolyMem3
public import Proofs.Valuation.ValuationMvpolyMatrixLe3
import Proofs.Weierstrass.WeierstrassNumberFieldMatrix7

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

section Helpers

private lemma aux_sym_5099 {K : Type} [Field K] (v : Valuation K ℝ≥0) (n : ℕ) :
    v (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    exact (v.map_add _ _).trans (max_le ih (le_of_eq v.map_one))

private lemma lt_of_number_field_lem_5 {F : Type} [Field F] [NumberField F]
    {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0) (h : v.valuation F x < 1) :
    0 < aux_sym_7900 v x := by
  have aux_sym_8036 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  unfold aux_sym_7900
  rw [neg_pos, WithZero.log_lt_iff_lt_exp aux_sym_8036, WithZero.exp_zero]
  exact h

private lemma le_of_nnreal_lem_116 {a b : ℝ} (h : (2 : ℝ≥0) ^ a ≤ (2 : ℝ≥0) ^ b) : a ≤ b := by
  have h' := NNReal.coe_le_coe.2 h
  rw [NNReal.coe_rpow, NNReal.coe_rpow, NNReal.coe_ofNat] at h'
  exact (Real.rpow_le_rpow_left_iff one_lt_two).1 h'

end Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

omit [NumberField F] [NumberField L] [FiniteDimensional F L] [IsGalois F L] in
private lemma alg_hom_eq_of_weierstrass_ring_hom_lem_5 (aux_sym_5952 : auxDef_3268) {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ}
    [Fact p.Prime] {ι : L →+* ℂ} {ζ : L} (P : aux_decl_720 F L W p ι ζ) :
    aux_sym_10519 P.τ = ι (algebraMap F L (aux_sym_4971 W)) := by
  obtain ⟨Λ, hΛ, hτ, -⟩ := P.lattice
  have h_step_49070 : (W.map (ι.comp (algebraMap F L))).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).2 hΔ
  rw [eq_of_weierstrass_complex_lem_7 aux_sym_5952 _ h_step_49070 Λ hΛ P.τ hτ]
  simp [aux_sym_4971, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]

omit [FiniteDimensional F L] [IsGalois F L] in
private lemma alg_hom_nnreal_le_of_valuation_lem {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 L)}
    (hwv : algHomComapDef_4 w v) {ι : L →+* ℂ} (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K)
    (v' : Valuation K ℝ≥0) (aux_sym_9549 : numberFieldValuationRingHomDef ι w K hK v') {j : F} {c : ℕ}
    (hj : v.valuation F (j - c) < 1) :
    v' ⟨ι (algebraMap F L (j - c)), hK _⟩ ≤ (2 : ℝ≥0) ^ (-(auxDef_3039 (F := F) w : ℤ)) := by
  by_cases h0 : j - c = 0
  · have : (⟨ι (algebraMap F L (j - c)), hK _⟩ : K) = 0 := by
      ext
      simp [h0]
    rw [this, map_zero]
    positivity
  rw [aux_sym_9549 _ ((map_ne_zero _).2 h0), alg_hom_eq_lem_345 hwv]
  have h1 : 1 ≤ aux_sym_7900 v (j - c) := lt_of_number_field_lem_5 h0 hj
  apply zpow_le_zpow_right₀ one_le_two
  have : (0 : ℤ) ≤ auxDef_3039 (F := F) w := by positivity
  nlinarith

theorem of_weierstrass_valuation_lem
    (h_step_8035 : matrixZmodDef_19) (h_step_25124 : zmodComplexDef_3) (h_step_30533 : ringHomZmodComplexDef) (aux_sym_7253 : zmodDef_293)
    (h_step_18403 : zmodComplexDef_18) (h_step_19722 : mvpolyPolyRingHomDef) (h_step_8352 : matrixZmodFinsetDef) (h_step_40867 : complexDef_569)
    (h_step_23508 : complexDef_539) (aux_sym_5952 : auxDef_3268) (h_step_23143 : valuationMvpolyPolyDef_2) (h_step_8187 : polyIdealAlgHomDef_3)
    (h_step_22712 : polyIdealAlgHomDef) (h_step_21208 : mvpolyIdealAlgHomDef_6)
    {W₁ W₂ : WeierstrassCurve F} (hΔ₁ : W₁.Δ ≠ 0) (h_step_12010 : W₂.Δ ≠ 0) {p : ℕ} [Fact p.Prime]
    (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P₁ : aux_decl_720 F L W₁ p ι ζ)
    (P₂ : aux_decl_720 F L W₂ p ι ζ) {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → aux_sym_540 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → aux_sym_540 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : AuxNs1031 t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ρ : L) (hρ : ι ρ = R ψ P₁.τ P₂.τ)
    (h_step_22640 : ρ ≠ 0) {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)}
    (hwv : algHomComapDef_4 w v) (h_step_35262 : aux_sym_7900 v (6 * p : F) = 0) {c : ℕ} (hc : c = 0 ∨ c = 1728)
    (hc₁ : v.valuation F (aux_sym_4971 W₁ - c) < 1) (hc₂ : v.valuation F (aux_sym_4971 W₂ - c) < 1)
    {g₁ g₂ : SL(2, ℤ)} (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K) (v' : Valuation K ℝ≥0)
    (aux_sym_9549 : numberFieldValuationRingHomDef ι w K hK v') (h_step_828 : subfieldZmodComplexDef K p c)
    (hm₁ : numberFieldValuationRingHomDef_4 ι w p (auxDef_13531 c) P₁.τ (complexDef_102 c) g₁ K v')
    (hm₂ : numberFieldValuationRingHomDef_4 ι w p (auxDef_13531 c) P₂.τ (complexDef_102 c) g₂ K v')
    (s : Finset (Matrix (Fin 2) (Fin 2) ℤ))
    (hs : ∀ X ∈ s, AuxNs1222 ψ X ∧ aux_sym_9908 X (g₁ • complexDef_102 c) (g₂ • complexDef_102 c) ∧ -X ∉ s) :
    (N * s.card * auxDef_3039 (F := F) w : ℝ) / 3 ≤ aux_sym_7900 w ρ := by
  classical
  set μ₀ := N * s.card with hμ₀
  set e' : ℕ := if c = 0 then 3 else 2 with aux_sym_7719
  have h_step_34226 : 0 < e' := by rw [aux_sym_7719]; split_ifs <;> norm_num
  have h_step_54394 : (e' : ℝ) ≤ 3 := by rw [aux_sym_7719]; split_ifs <;> norm_num
  obtain ⟨T₁, hl₁, he₁, hv₁, h_step_35534, hu₁⟩ := zmod_complex_le_of_valuation_lem h_step_8035 h_step_25124 h_step_18403 h_step_8352
    aux_sym_5952 h_step_22712 hp hζ hwv h_step_35262 hc K hK v' aux_sym_9549 h_step_828 hm₁ μ₀
  obtain ⟨T₂, hl₂, he₂, hv₂, h_step_12123, hu₂⟩ := zmod_complex_le_of_valuation_lem h_step_8035 h_step_25124 h_step_18403 h_step_8352
    aux_sym_5952 h_step_22712 hp hζ hwv h_step_35262 hc K hK v' aux_sym_9549 h_step_828 hm₂ μ₀
  obtain ⟨Q, h_step_30683, hQi, h_step_3913, h_step_37700⟩ := mvpoly_poly_eq_zero_of_valuation_lem h_step_21208 hζ hR ψ hψ K hK v' aux_sym_9549 s hs hl₁ hl₂
    he₁ he₂ hv₁ hv₂
  have hj₁ : aux_sym_10519 P₁.τ ∈ K := (alg_hom_eq_of_weierstrass_ring_hom_lem_5 aux_sym_5952 hΔ₁ P₁) ▸ hK _
  have hj₂ : aux_sym_10519 P₂.τ ∈ K := (alg_hom_eq_of_weierstrass_ring_hom_lem_5 aux_sym_5952 h_step_12010 P₂) ▸ hK _
  have hy : R ψ P₁.τ P₂.τ * T₁ P₁.τ * T₂ P₂.τ ∈ K :=
    mul_mem (mul_mem (hρ ▸ hK ρ) h_step_35534) h_step_12123
  set x : Fin 2 → K := ![⟨_, hj₁⟩, ⟨_, hj₂⟩] with hx
  set y : K := ⟨_, hy⟩ with h_step_11123
  have aux_sym_5102 := h_step_37700 P₁.τ P₂.τ hj₁ hj₂ hy
  have h_step_18966 : ∀ k, v' (x k - (c : K)) ≤ (2 : ℝ≥0) ^ (-(auxDef_3039 (F := F) w : ℤ)) := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · have e : x 0 - (c : K) = ⟨ι (algebraMap F L (aux_sym_4971 W₁ - c)), hK _⟩ := by
        ext
        simp [x, alg_hom_eq_of_weierstrass_ring_hom_lem_5 aux_sym_5952 hΔ₁ P₁]
      rw [e]
      exact alg_hom_nnreal_le_of_valuation_lem hwv K hK v' aux_sym_9549 hc₁
    · have e : x 1 - (c : K) = ⟨ι (algebraMap F L (aux_sym_4971 W₂ - c)), hK _⟩ := by
        ext
        simp [x, alg_hom_eq_of_weierstrass_ring_hom_lem_5 aux_sym_5952 h_step_12010 P₂]
      rw [e]
      exact alg_hom_nnreal_le_of_valuation_lem hwv K hK v' aux_sym_9549 hc₂
  have h_step_1831 : (2 : ℝ≥0) ^ (-(auxDef_3039 (F := F) w : ℤ)) ≤ 1 :=
    zpow_le_one_of_nonpos₀ one_le_two (by simp)
  have hint : ∀ k, v' ((fun _ => (c : K)) k) ≤ 1 ∧ v' (x k) ≤ 1 := by
    intro k
    refine ⟨aux_sym_5099 v' c, ?_⟩
    have e : x k = (x k - (c : K)) + (c : K) := by ring
    rw [e]
    exact (v'.map_add _ _).trans
      (max_le ((h_step_18966 k).trans h_step_1831) (aux_sym_5099 v' c))
  have h_step_9445 := h_step_23143 K v' μ₀ (fun _ => e') (fun _ => (c : K)) x Q y (fun _ => h_step_34226) h_step_30683 hint
    (fun i m => mvpoly_coeff_le_of_valuation_lem_3 v' c _ (hQi i) m)
    (fun i m hm => eq_zero_of_mvpoly_subfield_lem_2 h_step_23508 aux_sym_5952 hc _ g₁ g₂ _ (h_step_3913 i) m hm) aux_sym_5102
  have hyv : v' y = (2 : ℝ≥0) ^ (-aux_sym_7900 w ρ) := by
    have e : y = ⟨ι ρ, hK ρ⟩ * ⟨_, h_step_35534⟩ * ⟨_, h_step_12123⟩ := by
      ext
      simp [y, hρ]
    rw [e, map_mul, map_mul, hu₁, hu₂, mul_one, mul_one, aux_sym_9549 ρ h_step_22640]
  set B : ℝ≥0 := (2 : ℝ≥0) ^ (-(auxDef_3039 (F := F) w : ℝ) / e') with hB
  have hsup : (⨆ k, (v' (x k - (fun _ => (c : K)) k) : ℝ≥0) ^ ((1 : ℝ) / e')) ≤ B := by
    refine ciSup_le fun k => ?_
    have h1 := NNReal.rpow_le_rpow (h_step_18966 k) (by positivity : (0 : ℝ) ≤ 1 / e')
    refine h1.trans (le_of_eq ?_)
    rw [hB, ← NNReal.rpow_intCast, ← NNReal.rpow_mul]
    congr 1
    push_cast
    ring
  have hfin := h_step_9445.trans (pow_le_pow_left₀ (by positivity) hsup μ₀)
  rw [hyv, hB, ← NNReal.rpow_natCast, ← NNReal.rpow_mul, ← NNReal.rpow_intCast] at hfin
  have aux_sym_4200 := le_of_nnreal_lem_116 hfin
  have key : (auxDef_3039 (F := F) w : ℝ) * μ₀ / e' ≤ aux_sym_7900 w ρ := by
    have : -(auxDef_3039 (F := F) w : ℝ) / e' * μ₀ = -((auxDef_3039 (F := F) w : ℝ) *
      μ₀ / e') := by ring
    rw [Int.cast_neg] at aux_sym_4200
    linarith
  have h3 : (auxDef_3039 (F := F) w : ℝ) * μ₀ / 3 ≤ (auxDef_3039 (F := F) w : ℝ) * μ₀ / e' :=
    div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (by exact_mod_cast h_step_34226) h_step_54394
  have aux_sym_7858 : (N * s.card * auxDef_3039 (F := F) w : ℝ) / 3 =
      (auxDef_3039 (F := F) w : ℝ) * μ₀ / 3 := by
    rw [hμ₀]
    push_cast
    ring
  rw [aux_sym_7858]
  exact h3.trans key

end AuxNs3019
