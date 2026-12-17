module
public import Proofs.Measure.MeasureZmodDist67
public import Proofs.Measure.MeasureDistExpLe6
public import Proofs.Measure.MeasureDistLogLe20
public import Proofs.Prime.PrimeLogNnrealEq2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

private theorem aux_le_lem_9138 {S G : ℝ} (hS : 100 ≤ S) (hG : S ^ 9 ≤ G) :
    1 ≤ G ∧ 1000 * S ^ 3 ≤ G ^ 2 ∧ 4000 * S ^ 2 ≤ G ^ 2 ∧ 3 * G + 4 * 10 ^ 8 * S ^ 4 ≤ G ^ 2 := by
  have hS1 : 1 ≤ S := by linarith
  have h2 : (10 : ℝ) ^ 4 ≤ S ^ 2 := by nlinarith
  have h4 : (10 : ℝ) ^ 8 ≤ S ^ 4 := by nlinarith
  have h3 : 0 ≤ S ^ 3 := by positivity
  have h_step_34948 : S ^ 5 ≤ S ^ 9 := pow_le_pow_right₀ hS1 (by norm_num)
  have h5 : 1000 * S ^ 3 ≤ S ^ 5 := by nlinarith
  have h_step_5302 : (10 : ℝ) ^ 10 ≤ S ^ 5 := by
    have : S ^ 5 = S ^ 4 * S := by ring
    nlinarith
  have h_step_21241 : 4 * 10 ^ 8 * S ^ 4 ≤ S ^ 9 := by
    have : S ^ 9 = S ^ 4 * S ^ 5 := by ring
    nlinarith
  have h_step_1348 : (100 : ℝ) ≤ S ^ 9 := by nlinarith
  have aux_sym_4939 : 1 ≤ G := by linarith
  have h_step_35702 : G ≤ G ^ 2 := by nlinarith
  refine ⟨aux_sym_4939, by linarith, by nlinarith, by nlinarith⟩

private theorem log_le_lem_867 {S : ℝ} (hS : 100 ≤ S) :
    0 ≤ 20 * S * (1 + Real.log (S / S⁻¹ ^ 10)) ∧ S * (20 * S * (1 + Real.log (S / S⁻¹ ^ 10))) ≤ 240 * S ^ 3 ∧
      0 ≤ 2000 * (S + 1) ∧ S * (2000 * (S + 1)) ≤ 4000 * S ^ 2 := by
  have hS0 : 0 < S := by linarith
  have he : S / S⁻¹ ^ 10 = S ^ 11 := by field_simp
  have hl : Real.log (S / S⁻¹ ^ 10) = 11 * Real.log S := by rw [he, Real.log_pow]; norm_num
  have h_step_17229 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have aux_sym_2961 : Real.log S ≤ S := by linarith [Real.log_le_sub_one_of_pos hS0]
  rw [hl]
  refine ⟨by positivity, ?_, by positivity, by nlinarith⟩
  have : 1 + 11 * Real.log S ≤ 12 * S := by linarith
  have h_step_41701 : 0 ≤ 20 * S * S := by positivity
  nlinarith [mul_le_mul_of_nonneg_left this h_step_41701]

private theorem dist_le_of_nnreal_lem_13 (w : AuxNs1686) {a : w.A.M.F} {R h_step_14586 S δ : ℝ} (ha : IsRat w.d a R h_step_14586) (hR : 0 ≤ R)
    (h_step_4549 : 0 ≤ h_step_14586) {v : ∀ P : Nat.Primes, (w.A.res P).M.F} (aux_sym_6589 : ∀ P, dist (w.A.auxDef_6224 P a) (v P) ≤ δ)
    {c : ℝ≥0} (hc : (c : ℝ) ≤ S) :
    IsRat w.d (c • a) (S * R) (S * h_step_14586) ∧ ∀ P, dist (w.A.auxDef_6224 P (c • a)) (c • v P) ≤ S * δ := by
  refine ⟨(ha.smul w.aux_sym_8186 c).mono (mul_le_mul_of_nonneg_right hc hR) (mul_le_mul_of_nonneg_right hc h_step_4549),
    fun P => ?_⟩
  rw [aux_sym_279.eq_of_nnreal_lem_449, aux_sym_10020.dist_eq_of_nnreal_lem]
  exact mul_le_mul hc (aux_sym_6589 P) dist_nonneg ((NNReal.coe_nonneg c).trans hc)

private theorem aux_lem_27740 (w : AuxNs1686) (ω : AuxNs26) {Q δ : ℝ} (hQ : 100 ≤ Q) (hδ : 1 / Q ≤ δ) (hδ₁ : δ ≤ 1)
    (hΛ : Q ^ 10 ≤ ω.Λ) {c b : w.A.M.F} {aux_sym_491 h_step_27860 aux_sym_7990 aux_sym_9057 : ℝ} (h_step_44942 : aux_sym_491 ≤ Q) (hRb : h_step_27860 ≤ Q) (hBc : aux_sym_7990 ≤ Q)
    (h_step_16121 : aux_sym_9057 ≤ Q) (hc : IsRat w.d c aux_sym_491 aux_sym_7990) (hb : IsRat w.d b h_step_27860 aux_sym_9057)
    {t u : ∀ P : Nat.Primes, (w.A.res P).M.F} {ε e e' : ℝ}
    (hct : ω.AuxNs6603 ε fun P => dist (w.A.auxDef_6224 P c) (t P) ≤ e) (hbu : ∀ P, dist (w.A.auxDef_6224 P b) (u P) ≤ e') :
    ∃ c', IsRat w.d c' (aux_sym_491 + h_step_27860 + δ) (aux_sym_7990 + aux_sym_9057 + 10 ^ 4 * (aux_sym_491 + h_step_27860 + 1) * Real.log Q) ∧
      ω.AuxNs6603 (ε + δ) fun P => dist (w.A.auxDef_6224 P c') (t P ⊞₂ u P) ≤ e + e' + δ := by
  obtain ⟨c', hc', -, hm⟩ := dist_log_le_lem_26 w.aux_sym_8186 ω hQ hδ hδ₁ h_step_44942 hRb hBc h_step_16121 hΛ hc hb
  refine ⟨c', hc', AuxNs26.AuxNs6603.mono ω (AuxNs26.AuxNs6603.aux_decl_400 ω hct hm) le_rfl fun P _ h => ?_⟩
  obtain ⟨h1, h2, -⟩ := h
  have h3 := dist_lem_19 (w.A.auxDef_6224 P c) (w.A.auxDef_6224 P b) (t P) (u P)
  have h4 := dist_triangle (w.A.auxDef_6224 P c') (w.A.auxDef_6224 P c ⊞₂ w.A.auxDef_6224 P b) (t P ⊞₂ u P)
  linarith [hbu P]

private theorem aux_le_lem_6712 {S L δ B R H k : ℝ} (hS : 100 ≤ S) (h_step_14704 : 0 ≤ L) (hL : L ≤ 2 * S) (hδ : δ ≤ 1)
    (aux_sym_9068 : k ≤ 3) (hR : R ≤ (1 + 250 * k) * S ^ 3) (hH : H ≤ B + k * 10 ^ 8 * S ^ 4) :
    R + 240 * S ^ 3 + δ ≤ (1 + 250 * (k + 1)) * S ^ 3 ∧
      H + 4000 * S ^ 2 + 10 ^ 4 * (R + 240 * S ^ 3 + 1) * L ≤ B + (k + 1) * 10 ^ 8 * S ^ 4 := by
  have aux_sym_6639 : 1 ≤ S ^ 3 := one_le_pow₀ (by linarith)
  have h2 : (10 : ℝ) ^ 4 ≤ S ^ 2 := by nlinarith
  have h4 : 4000 * S ^ 2 ≤ S ^ 4 := by
    have : S ^ 4 = S ^ 2 * S ^ 2 := by ring
    nlinarith
  refine ⟨by nlinarith, ?_⟩
  have hk' := mul_le_mul_of_nonneg_right aux_sym_9068 (by positivity : (0 : ℝ) ≤ S ^ 3)
  have hX : R + 240 * S ^ 3 + 1 ≤ 992 * S ^ 3 := by nlinarith
  have h_step_24291 : (R + 240 * S ^ 3 + 1) * L ≤ 992 * S ^ 3 * (2 * S) :=
    (mul_le_mul_of_nonneg_right hX h_step_14704).trans (mul_le_mul_of_nonneg_left hL (by positivity))
  have aux_sym_2784 : S ^ 3 * S = S ^ 4 := by ring
  nlinarith

private theorem aux_sym_186 (w : AuxNs1686) (ω : AuxNs26) {S G B k : ℝ} (hS : 100 ≤ S) (aux_sym_8491 : S ^ 9 ≤ G)
    (hB : B ≤ 3 * G) (aux_sym_5417 : Real.log G ≤ S) (hΛ : G ^ 1000 ≤ ω.Λ) (aux_sym_9068 : k ≤ 3) {c b : w.A.M.F}
    (hc : IsRat w.d c ((1 + 250 * k) * S ^ 3) (B + k * 10 ^ 8 * S ^ 4))
    (hb : IsRat w.d b (240 * S ^ 3) (4000 * S ^ 2)) {t u : ∀ P : Nat.Primes, (w.A.res P).M.F} {ε e e' : ℝ}
    (hct : ω.AuxNs6603 ε fun P => dist (w.A.auxDef_6224 P c) (t P) ≤ e) (hbu : ∀ P, dist (w.A.auxDef_6224 P b) (u P) ≤ e') :
    ∃ c', IsRat w.d c' ((1 + 250 * (k + 1)) * S ^ 3) (B + (k + 1) * 10 ^ 8 * S ^ 4) ∧
      ω.AuxNs6603 (ε + S⁻¹ ^ 10) fun P => dist (w.A.auxDef_6224 P c') (t P ⊞₂ u P) ≤ e + e' + S⁻¹ ^ 10 := by
  obtain ⟨aux_sym_4939, h_step_48568, h_step_32445, h_step_27561⟩ := aux_le_lem_9138 hS aux_sym_8491
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hδ1 : S⁻¹ ^ 10 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hS1)
  have hQ : 100 ≤ G ^ 2 := by nlinarith
  have h_step_12902 : 1 / G ^ 2 ≤ S⁻¹ ^ 10 := by
    have h_step_42554 : S ^ 10 ≤ G ^ 2 := by
      calc S ^ 10 = (S ^ 5) ^ 2 := by ring
        _ ≤ G ^ 2 := pow_le_pow_left₀ (by positivity)
          ((pow_le_pow_right₀ hS1 (by norm_num : 5 ≤ 9)).trans aux_sym_8491) 2
    rw [inv_pow, one_div]
    exact inv_anti₀ (by positivity) h_step_42554
  have h_step_51723 : (G ^ 2) ^ 10 ≤ ω.Λ := by
    calc (G ^ 2) ^ 10 = G ^ 20 := by ring
      _ ≤ G ^ 1000 := pow_le_pow_right₀ aux_sym_4939 (by norm_num)
      _ ≤ ω.Λ := hΛ
  have h_step_14704 : 0 ≤ Real.log (G ^ 2) := Real.log_nonneg (by nlinarith)
  have hL : Real.log (G ^ 2) ≤ 2 * S := by rw [Real.log_pow]; push_cast; linarith
  have aux_sym_6639 : (0 : ℝ) ≤ S ^ 3 := by positivity
  have aux_sym_2784 : (0 : ℝ) ≤ S ^ 4 := by positivity
  have h_step_44942 : (1 + 250 * k) * S ^ 3 ≤ G ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right aux_sym_9068 aux_sym_6639]
  have hBc : B + k * 10 ^ 8 * S ^ 4 ≤ G ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right aux_sym_9068 aux_sym_2784]
  obtain ⟨c', hc', hm⟩ :=
    aux_lem_27740 w ω hQ h_step_12902 hδ1 h_step_51723 h_step_44942 (by linarith) hBc h_step_32445 hc hb hct hbu
  obtain ⟨h1, h2⟩ := aux_le_lem_6712 (B := B) hS h_step_14704 hL hδ1 aux_sym_9068 le_rfl le_rfl
  exact ⟨c', hc'.mono h1 h2, hm⟩

private theorem aux_le_lem_7952 {S : ℝ} (hS : 100 ≤ S) :
    1001 * S ^ 3 ≤ S ^ 7 ∧ 4 * 10 ^ 8 * S ^ 4 ≤ S ^ 30 ∧ 4 * S⁻¹ ^ 10 ≤ S⁻¹ ^ 9 ∧
      4 * (S * S⁻¹ ^ 10 + S⁻¹ ^ 10) ≤ S⁻¹ ^ 8 := by
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have h2 : (10 : ℝ) ^ 4 ≤ S ^ 2 := by nlinarith
  have h4 : (10 : ℝ) ^ 8 ≤ S ^ 4 := by
    have : S ^ 4 = S ^ 2 * S ^ 2 := by ring
    nlinarith
  have h5 : (10 : ℝ) ^ 10 ≤ S ^ 5 := by
    have : S ^ 5 = S ^ 4 * S := by ring
    nlinarith
  have h_step_10603 : S ^ 5 ≤ S ^ 26 := pow_le_pow_right₀ hS1 (by norm_num)
  have hu0 : 0 < S⁻¹ := by positivity
  have hu : S⁻¹ ≤ 1 / 100 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hS
  have h_step_13458 : S * S⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  have h_step_52225 : 0 ≤ S⁻¹ ^ 8 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : S ^ 7 = S ^ 3 * S ^ 4 := by ring
    nlinarith [(by positivity : (0 : ℝ) ≤ S ^ 3)]
  · have : S ^ 30 = S ^ 4 * S ^ 26 := by ring
    nlinarith [(by positivity : (0 : ℝ) ≤ S ^ 4)]
  · have : S⁻¹ ^ 10 = S⁻¹ ^ 9 * S⁻¹ := by ring
    nlinarith [(by positivity : (0 : ℝ) ≤ S⁻¹ ^ 9)]
  · have e1 : S * S⁻¹ ^ 10 = S⁻¹ ^ 8 * S⁻¹ := by
      calc S * S⁻¹ ^ 10 = (S * S⁻¹) * (S⁻¹ ^ 8 * S⁻¹) := by ring
        _ = S⁻¹ ^ 8 * S⁻¹ := by rw [h_step_13458, one_mul]
    have e2 : S⁻¹ ^ 10 = S⁻¹ ^ 8 * (S⁻¹ * S⁻¹) := by ring
    rw [e1, e2]
    have : S⁻¹ * S⁻¹ ≤ S⁻¹ := by nlinarith
    nlinarith

theorem AuxNs1686.dist_le_of_nnreal_finset_lem (w : AuxNs1686) {ω : AuxNs26} {S G : ℝ} (hreg : AuxNs6363 ω S G) {y₀ : w.A.M.F}
    {B : ℝ} (hy₀ : IsRat w.d y₀ (S ^ 3) B) (hB : B ≤ 3 * G) {Γ Γ' : Type} {Z : aux_sym_1797 → Γ} {X' : aux_sym_1797 → Γ'}
    (aux_sym_5944 : Loc Z) (hX' : Loc X') (h_step_29535 : H Z ≤ S ^ 2) (h_step_37984 : H X' ≤ S ^ 2) {I I' : Finset aux_sym_247}
    (hI : H (aux_sym_9859 I) ≤ S ^ 2) (hI' : H (aux_sym_9859 I') ≤ S ^ 2) {θ T : ℝ≥0} (hθ : (θ : ℝ) ≤ S) (hT : (T : ℝ) ≤ S) :
    ∃ y, IsRat w.d y (S ^ 7) (B + S ^ 30) ∧ ω.AuxNs6603 (S⁻¹ ^ 9) fun P =>
      dist (w.A.auxDef_6224 P y) ((((w.A.auxDef_6224 P y₀ ⊞₂ θ • aux_sym_9505 (w.A.res P) X') ⊞₂ T • aux_sym_9505 (w.A.res P) Z) ⊞₂
        T • finsetDef_215 (w.A.res P) I) ⊞₂ θ • finsetDef_215 (w.A.res P) I') ≤ S⁻¹ ^ 8 := by
  obtain ⟨hS, h_step_50900, h_step_46111, hΛ⟩ := hreg
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have aux_sym_8491 : S ^ 9 ≤ G := (pow_le_pow_right₀ hS1 (by norm_num : 9 ≤ 50)).trans h_step_50900
  obtain ⟨hr0, hr, aux_sym_8602, hh⟩ := log_le_lem_867 hS
  have aux_sym_6035 : 0 < S⁻¹ ^ 10 := by positivity
  have hδ1 : S⁻¹ ^ 10 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hS1)
  have hn : ∀ J : Finset aux_sym_247, H (aux_sym_9859 J) ≤ S ^ 2 → aux_sym_2804 (finsetDef_215 w.A.toAuxStruct53 J) ≤ S := fun J aux_sym_5952 => by
    have h := (eq_of_finset_lem_109 (W := w.A.toAuxStruct53) J).2
    nlinarith [aux_sym_6881 (finsetDef_215 w.A.toAuxStruct53 J)]
  obtain ⟨a1, aux_sym_4153, -, hv1⟩ := dist_log_le_lem_12 w.aux_sym_8186 hX' hS1 aux_sym_6035 hδ1 h_step_37984
  obtain ⟨a2, aux_sym_2090, -, aux_sym_3543⟩ := dist_log_le_lem_12 w.aux_sym_8186 aux_sym_5944 hS1 aux_sym_6035 hδ1 h_step_29535
  obtain ⟨a3, aux_sym_8664, -, h_step_38136⟩ := dist_log_le_of_finset_lem_3 w.aux_sym_8186 I hS1 aux_sym_6035 hδ1 (hn I hI)
  obtain ⟨aux_sym_6438, ha4, -, h_step_4784⟩ := dist_log_le_of_finset_lem_3 w.aux_sym_8186 I' hS1 aux_sym_6035 hδ1 (hn I' hI')
  obtain ⟨hb1, h_step_48479⟩ := dist_le_of_nnreal_lem_13 w aux_sym_4153 hr0 aux_sym_8602 hv1 hθ
  obtain ⟨hb2, h_step_29690⟩ := dist_le_of_nnreal_lem_13 w aux_sym_2090 hr0 aux_sym_8602 aux_sym_3543 hT
  obtain ⟨h_step_52102, h_step_48719⟩ := dist_le_of_nnreal_lem_13 w aux_sym_8664 hr0 aux_sym_8602 h_step_38136 hT
  obtain ⟨h_step_34045, h_step_12522⟩ := dist_le_of_nnreal_lem_13 w ha4 hr0 aux_sym_8602 h_step_4784 hθ
  have hy : IsRat w.d y₀ ((1 + 250 * 0) * S ^ 3) (B + 0 * 10 ^ 8 * S ^ 4) := hy₀.mono (by norm_num) (by norm_num)
  have m0 : ω.AuxNs6603 0 fun P => dist (w.A.auxDef_6224 P y₀) (w.A.auxDef_6224 P y₀) ≤ 0 :=
    AuxNs26.aux_lem_2689 ω fun P _ => by simp
  obtain ⟨c1, hc1, m1⟩ := aux_sym_186 w ω hS aux_sym_8491 hB h_step_46111 hΛ (by norm_num) hy (hb1.mono hr hh) m0 h_step_48479
  obtain ⟨c2, aux_sym_514, aux_sym_1112⟩ :=
    aux_sym_186 w ω hS aux_sym_8491 hB h_step_46111 hΛ (by norm_num) hc1 (hb2.mono hr hh) m1 h_step_29690
  obtain ⟨aux_sym_10146, hc3, aux_sym_9946⟩ :=
    aux_sym_186 w ω hS aux_sym_8491 hB h_step_46111 hΛ (by norm_num) aux_sym_514 (h_step_52102.mono hr hh) aux_sym_1112 h_step_48719
  obtain ⟨aux_sym_10046, h_step_8279, aux_sym_3185⟩ :=
    aux_sym_186 w ω hS aux_sym_8491 hB h_step_46111 hΛ (by norm_num) hc3 (h_step_34045.mono hr hh) aux_sym_9946 h_step_12522
  obtain ⟨f1, f2, aux_sym_2616, aux_sym_9157⟩ := aux_le_lem_7952 hS
  refine ⟨aux_sym_10046, h_step_8279.mono (by norm_num; linarith) (by norm_num; linarith), ?_⟩
  exact AuxNs26.AuxNs6603.mono ω aux_sym_3185 (by linarith) fun P _ h => h.trans (by linarith)

end aux_sym_9833
