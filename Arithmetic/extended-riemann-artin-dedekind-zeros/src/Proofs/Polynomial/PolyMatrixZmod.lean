module

public import Proofs.Polynomial.PolyMatrixFinset15
public import Proofs.Polynomial.PolyMatrixDetNeZero3
public import Proofs.Polynomial.PolyMatrixZmodLe2

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial

namespace AuxNs5834

variable {A : aux_sym_279} {k : ℕ} (F : AuxNs5834 A k)

def polyDef_141 (ℓ : Nat.Primes) (𝔟 : AuxNs4727 A.M) (b i : ℕ) : (A.pl ℓ).T.Sub (Fin b × Fin k) :=
  AuxStruct26.Sub.aux_decl_151 fun v => (A.aux_sym_2528 ℓ (𝔟.aux_sym_3864 (F.E.g v) b)).map (polyMatrixCoeffDef_3 (((F.polyFinsetProdDef_3 v).comp (Polynomial.X + Polynomial.C (F.node v))) ^ i) b b)

theorem zmod_ennreal_le_lem (ℓ : Nat.Primes) {𝔟 : AuxNs4727 A.M} (h_step_1602 : 𝔟.AuxNs586) {b i : ℕ} (hb : 1 ≤ b) (aux_sym_6026 : b ≤ i)
    (hi : i ≤ 2 * F.aux_sym_7579) {ε : ℝ} (hε : 0 < ε) : ∃ e : ℕ,
      ENNReal.ofReal (𝔟.aux_sym_332 * (i * b - (b : ℝ) ^ 2 / 2) * ∑ v, (padicValInt ℓ (F.aux_sym_8326 v) : ℝ)) ≤
        (A.pl ℓ).T.rel ((A.aux_sym_2528 ℓ (𝔟.b e)).map (F.matrixDef_120 b e)) (F.polyDef_141 ℓ 𝔟 b i) +
          ENNReal.ofReal (∑ v, F.auxDef_12490 ℓ v * aux_sym_9833.aux_sym_61 ℓ 𝔟 (F.node v : ZMod ℓ) b) + ENNReal.ofReal ε := by
  obtain ⟨e, he⟩ := AuxNs2610.poly_zmod_le_lem F ℓ h_step_1602 hb aux_sym_6026 hi hε
  refine ⟨e, ?_⟩
  have hU := AuxNs2610.poly_ennreal_lem F ℓ 𝔟 b i
  have h_step_35581 := AuxStruct318.aux_le_lem_7259 (A.pl ℓ).T.toAuxStruct318
    (AuxStruct26.Sub.aux_decl_151 fun v => A.aux_sym_2528 ℓ (𝔟.aux_sym_3864 (F.E.g v) b))
    ((A.aux_sym_2528 ℓ (𝔟.b e)).map (F.matrixDef_120 b e) ⊔ F.polyDef_141 ℓ 𝔟 b i) (F.polyDef_141 ℓ 𝔟 b i)
  rw [AuxStruct318.aux_eq_lem_15046] at h_step_35581
  unfold polyDef_141 at h_step_35581 ⊢
  rw [hU] at h_step_35581
  set s : ℝ := ∑ v, (padicValInt ℓ (F.aux_sym_8326 v) : ℝ) with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun v _ => Nat.cast_nonneg _
  have h_step_18446 : (b : ℝ) ≤ i := by exact_mod_cast aux_sym_6026
  have aux_sym_989 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have hq : 0 ≤ (i * b - (b : ℝ) ^ 2 / 2) := by nlinarith
  rcases lt_or_ge 𝔟.aux_sym_332 0 with hr | hr
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hr.le hq) hs0)]
    exact zero_le
  · have hy : 0 ≤ 𝔟.aux_sym_332 * ((b : ℝ) ^ 2 / 2) * s := by positivity
    have hx : 0 ≤ 𝔟.aux_sym_332 * (i * b - (b : ℝ) ^ 2 / 2) * s := by positivity
    have hsum : 𝔟.aux_sym_332 * (i * b) * s = 𝔟.aux_sym_332 * (i * b - (b : ℝ) ^ 2 / 2) * s + 𝔟.aux_sym_332 * ((b : ℝ) ^ 2 / 2) * s := by
      ring
    rw [hsum, ENNReal.ofReal_add hx hy] at h_step_35581
    have h2 := h_step_35581.trans (add_le_add he le_rfl)
    have hfin : ENNReal.ofReal (𝔟.aux_sym_332 * ((b : ℝ) ^ 2 / 2) * s) ≠ ⊤ := ENNReal.ofReal_ne_top
    refine (ENNReal.add_le_add_iff_right hfin).1 ?_
    calc ENNReal.ofReal (𝔟.aux_sym_332 * (i * b - (b : ℝ) ^ 2 / 2) * s) + ENNReal.ofReal (𝔟.aux_sym_332 * ((b : ℝ) ^ 2 / 2) * s)
        ≤ _ := h2
      _ = _ := by ring

end AuxNs5834

end aux_sym_10207.aux_sym_4778
