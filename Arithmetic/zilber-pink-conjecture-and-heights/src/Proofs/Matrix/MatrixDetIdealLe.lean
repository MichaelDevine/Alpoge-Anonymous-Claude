module
public import Proofs.Matrix.MatrixDetIdealLe3
import Proofs.Measure.MeasurePolyMatrixLe10
import Proofs.Measure.MeasurePolyMatrixEq20
import Proofs.Measure.MeasureIntegrableIntegralLe35
import Proofs.Measure.MeasureFilterDist26
import Proofs.Topology.FilterContinuousDistEqZero2

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 aux_sym_10033

theorem AuxNs4528.dist_le_of_nnreal_lem_14 {K : Type} [Field K] [Infinite K] {Λ : AuxNs1460 K} {N : aux_sym_3844.{0} K} (ξ : AuxNs4528 Λ N)
    (x : OnePoint K) (Φ : N.F) {a₀ : ℝ≥0} (ha : 0 < a₀) :
    dist (ξ.aux_sym_347 x) Φ ^ 2 ≤ aux_sym_2804 Φ ^ 2 + aux_sym_2804 ξ ^ 2 - 2 * AuxNs4528.aux_sym_281 x (a₀ • Φ) ξ / a₀ := by
  have h1 := AuxNs4528.aux_le_lem_9326 (ξ := ξ) (s := x) (z := a₀ • Φ)
  rw [aux_sym_10020.aux_sym_1725] at h1
  have ha' : (0 : ℝ) < a₀ := ha
  have h2 : AuxNs4528.aux_sym_281 x (a₀ • Φ) ξ / a₀ ≤ aux_sym_6129 Φ (ξ.aux_sym_347 x) := by
    rw [div_le_iff₀ ha']; linarith
  rw [aux_sym_10020.dist_lem, AuxNs4528.aux_eq_lem_8989, aux_sym_10020.aux_sym_876 (ξ.aux_sym_347 x) Φ, mul_div_assoc]
  linarith

namespace aux_sym_5890
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : AuxNs281 𝔽 O M P 𝔓} {ι : O →+* aux_sym_7243 P} {R : aux_sym_3844.{0} (aux_sym_7243 P)}
  (Z : aux_sym_5890 B ι R)

theorem le_of_matrix_det_lem_8 {k : ℕ} (D : aux_sym_10033.AuxStruct29 M k) (hk : 2 ≤ k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀) (a₀ : ℝ≥0)
    {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1) {x : OnePoint (aux_sym_7243 P)} (hgx : g.map ι = aux_sym_439 x)
    (hoff : D.aux_sym_10349 (aux_sym_1536 (toF g))) {q : ℕ} (hq : 2 * (R₀ + 3) ≤ q) {Or : ℝ} (hOr : Z.aux_sym_83 D.aux_sym_228 x q ≤ Or)
    {Φ : R.F} {e₁ : ℝ} (he : dist (Z.auxDef_6224 ((k : ℝ≥0)⁻¹ • D.aux_sym_228.aux_sym_347 (aux_sym_1536 (toF g)))) (a₀ • Φ) ≤ e₁)
    {t : ℝ≥0} (ht : t ≤ a₀) :
    t * (aux_sym_2804 (D.aux_sym_228.aux_sym_347 (aux_sym_1536 (toF g))) ^ 2 / k - Or - e₁ * aux_sym_2804 (Z.auxDef_9229 D.aux_sym_228)) / ((k : ℝ) * a₀ ^ 2) ≤
      AuxNs4528.aux_sym_281 x (t • Φ) (Z.aux_decl_713 D.aux_sym_228 k a₀) := by
  have aux_sym_6640 : 1 ≤ k := by omega
  have aux_sym_6142 : (k : ℝ≥0) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have h_step_53081 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have aux_sym_6395 : (toF g : Matrix (Fin 2) (Fin 2) 𝔽).det ≠ 0 := by
    rw [show (toF g : Matrix (Fin 2) (Fin 2) 𝔽) = (algebraMap O 𝔽).mapMatrix g from rfl, ← RingHom.map_det, hg,
      map_one]
    exact one_ne_zero
  have hct := aux_le_lem_2016 D hk aux_sym_6395 hoff (k : ℝ≥0) (by push_cast; linarith) aux_sym_6142 D.aux_sym_228
  rw [AuxStruct209.aux_eq_lem_7502 (c := D.aux_sym_228) hoff.1, NNReal.coe_natCast] at hct
  have hI := D.aux_lem_3719 hoff.1
  have h_step_10213 : (D.aux_sym_5734 : ℝ) ≤ k * R₀ := by
    have : D.aux_sym_5734 ≤ k * R₀ := by
      unfold aux_sym_10033.AuxStruct29.aux_sym_5734
      calc ∑ v, D.R v ≤ ∑ _v : Fin k, R₀ := Finset.sum_le_sum fun v _ => hR v
        _ = k * R₀ := by simp
    exact_mod_cast this
  have hinv : ((k : ℝ≥0)⁻¹ : ℝ≥0) ≠ 0 := inv_ne_zero aux_sym_6142
  have hlo : ((k : ℝ≥0)⁻¹ • D.aux_sym_228.aux_sym_347 (aux_sym_1536 (toF g))).step (-((R₀ + 1 : ℕ) : ℝ)) = ⊤ := by
    rw [aux_sym_6440.aux_sym_10291 hinv]
    apply top_unique
    rw [← hI.2.1]
    apply (D.aux_sym_228.aux_sym_347 (aux_sym_1536 (toF g))).anti
    rw [NNReal.coe_inv, NNReal.coe_natCast, div_inv_eq_mul]
    push_cast
    nlinarith
  have hhi : ((k : ℝ≥0)⁻¹ • D.aux_sym_228.aux_sym_347 (aux_sym_1536 (toF g))).step ((R₀ + 1 : ℕ) : ℝ) = ⊥ := by
    rw [aux_sym_6440.aux_sym_10291 hinv]
    apply bot_unique
    rw [← hI.2.2]
    apply (D.aux_sym_228.aux_sym_347 (aux_sym_1536 (toF g))).anti
    rw [NNReal.coe_inv, NNReal.coe_natCast, div_inv_eq_mul]
    push_cast
    have : (1 : ℝ) ≤ k := by exact_mod_cast aux_sym_6640
    nlinarith
  have h_step_23599 := Z.le_of_matrix_det_lem_3 D.aux_sym_228 hg hgx hlo hhi (q := q) (by omega)
  have hlip := AuxNs4528.dist_le_lem_345 (ξ := Z.auxDef_9229 D.aux_sym_228) (s := x)
    (z := Z.auxDef_6224 ((k : ℝ≥0)⁻¹ • D.aux_sym_228.aux_sym_347 (aux_sym_1536 (toF g)))) (z' := a₀ • Φ)
  have hn := aux_sym_10020.aux_sym_6881 (Z.auxDef_9229 D.aux_sym_228)
  have h5 := mul_le_mul_of_nonneg_right he hn
  have hA : aux_sym_2804 (D.aux_sym_228.aux_sym_347 (aux_sym_1536 (toF g))) ^ 2 / k - Or - e₁ * aux_sym_2804 (Z.auxDef_9229 D.aux_sym_228) ≤
      AuxNs4528.aux_sym_281 x (a₀ • Φ) (Z.auxDef_9229 D.aux_sym_228) := by linarith
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ a₀ by simp) with ha | ha
  · have aux_sym_9449 : t = 0 := le_antisymm (by rw [ha]; exact ht) (by simp)
    subst aux_sym_9449
    rw [aux_sym_10020.nnreal_eq_zero_lem_2, AuxNs4528.aux_eq_zero_lem_1836]
    simp
  · have ha' : (0 : ℝ) < a₀ := ha
    set s : ℝ≥0 := t / a₀ with hs
    have hs1 : s ≤ 1 := div_le_one_of_le₀ ht (by simp)
    have h_step_39632 : AuxNs355.aux_sym_3431 (0 : R.F) (a₀ • Φ) (s : ℝ) = t • Φ := by
      rw [aux_sym_10020.AuxNs3948.eq_of_nnreal_lem_538 _ hs1, smul_smul, hs, div_mul_cancel₀ t ha.ne']
    have h_step_48339 := AuxNs4528.aux_lem_17396 (ξ := Z.aux_decl_713 D.aux_sym_228 k a₀) (s := x) 0 (a₀ • Φ) (s : ℝ)
      ⟨s.2, by exact_mod_cast hs1⟩
    simp only at h_step_48339
    rw [h_step_39632, AuxNs4528.aux_eq_zero_lem_1836, mul_zero, zero_add, Z.eq_of_nnreal_lem_409] at h_step_48339
    have h_step_2664 : (s : ℝ) = t / a₀ := by rw [hs, NNReal.coe_div]
    rw [h_step_2664] at h_step_48339
    have hka : (0 : ℝ) < k * a₀ := mul_pos h_step_53081 ha'
    calc (t : ℝ) * (aux_sym_2804 (D.aux_sym_228.aux_sym_347 (aux_sym_1536 (toF g))) ^ 2 / k - Or - e₁ * aux_sym_2804 (Z.auxDef_9229 D.aux_sym_228)) / (k * a₀ ^ 2)
        = (t / a₀) * ((aux_sym_2804 (D.aux_sym_228.aux_sym_347 (aux_sym_1536 (toF g))) ^ 2 / k - Or - e₁ * aux_sym_2804 (Z.auxDef_9229 D.aux_sym_228)) /
            (k * a₀)) := by field_simp
      _ ≤ (t / a₀) * (AuxNs4528.aux_sym_281 x (a₀ • Φ) (Z.auxDef_9229 D.aux_sym_228) / (k * a₀)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hA hka.le) (by positivity)
      _ ≤ AuxNs4528.aux_sym_281 x (t • Φ) (Z.aux_decl_713 D.aux_sym_228 k a₀) := h_step_48339

theorem dist_le_of_matrix_det_lem {k : ℕ} (D : aux_sym_10033.AuxStruct29 M k) (hk : 2 ≤ k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀)
    {a₀ : ℝ≥0} (ha : 0 < a₀) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1) {x : OnePoint (aux_sym_7243 P)}
    (hgx : g.map ι = aux_sym_439 x) (hoff : D.aux_sym_10349 (aux_sym_1536 (toF g))) {q : ℕ} (hq : 2 * (R₀ + 3) ≤ q) {Or : ℝ}
    (hOr : Z.aux_sym_83 D.aux_sym_228 x q ≤ Or) {Φ : R.F} {e₁ : ℝ}
    (he : dist (Z.auxDef_6224 ((k : ℝ≥0)⁻¹ • D.aux_sym_228.aux_sym_347 (aux_sym_1536 (toF g)))) (a₀ • Φ) ≤ e₁) :
    dist ((Z.aux_decl_713 D.aux_sym_228 k a₀).aux_sym_347 x) Φ ^ 2 ≤ aux_sym_2804 Φ ^ 2 + aux_sym_2804 (Z.aux_decl_713 D.aux_sym_228 k a₀) ^ 2 -
      2 * ((aux_sym_2804 (D.aux_sym_228.aux_sym_347 (aux_sym_1536 (toF g))) ^ 2 / k - Or - e₁ * aux_sym_2804 (Z.auxDef_9229 D.aux_sym_228)) / ((k : ℝ) * a₀ ^ 2)) := by
  have h := Z.le_of_matrix_det_lem_8 D hk hR a₀ hg hgx hoff hq hOr he (le_refl a₀)
  have h2 := AuxNs4528.dist_le_of_nnreal_lem_14 (Z.aux_decl_713 D.aux_sym_228 k a₀) x Φ ha
  have ha' : (0 : ℝ) < a₀ := ha
  have h3 : (aux_sym_2804 (D.aux_sym_228.aux_sym_347 (aux_sym_1536 (toF g))) ^ 2 / k - Or - e₁ * aux_sym_2804 (Z.auxDef_9229 D.aux_sym_228)) / ((k : ℝ) * a₀ ^ 2) ≤
      AuxNs4528.aux_sym_281 x (a₀ • Φ) (Z.aux_decl_713 D.aux_sym_228 k a₀) / a₀ := by
    rw [le_div_iff₀ ha']
    calc _ = (a₀ : ℝ) * (aux_sym_2804 (D.aux_sym_228.aux_sym_347 (aux_sym_1536 (toF g))) ^ 2 / k - Or - e₁ * aux_sym_2804 (Z.auxDef_9229 D.aux_sym_228)) /
          ((k : ℝ) * a₀ ^ 2) := by ring
      _ ≤ _ := h
  rw [mul_div_assoc] at h2
  linarith

end aux_sym_5890

end aux_sym_9833.Field
