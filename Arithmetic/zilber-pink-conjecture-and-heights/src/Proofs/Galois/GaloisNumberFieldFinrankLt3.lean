module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs13
public import Proofs.Prime.PrimeLogNnrealEq2
import Proofs.Measure.MeasurableMeasureIntegralEq38
import Proofs.Measure.MeasureIntegrableGaloisEq2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

namespace AuxNs1686
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

private theorem card_lt_lem_6 : (0 : ℝ) < Fintype.card w.D := by
  have h := Module.finrank_eq_card_basis w.b
  have h0 : 0 < Module.finrank ℚ L := Module.finrank_pos
  rw [h] at h0
  exact_mod_cast h0

private theorem aux_eq_lem_3357 {P : Nat.Primes} (hP : P ∈ w.aux_sym_5458) (y : w.W.M.F) : w.aux_sym_27 P y = w.auxDef_6224 (w.auxDef_7721 P hP) y := by
  unfold AuxNs1686.aux_sym_27
  rw [dif_pos hP]
  rfl

private theorem card_lt_of_finset_sum_lem {ω : AuxNs26} (hω : w.AuxStruct101 ω) (f : aux_sym_360 L → ℝ) (hf : ∀ q, 0 ≤ f q) {B K : ℝ}
    (hK : 0 < K) (hB : ∀ T : Finset (aux_sym_360 L), ∑ q ∈ T, f q * w.logCardDef_9 q ≤ B) :
    ω.AuxNs6603 ((Fintype.card w.D : ℝ) * B / (K * ω.Λ)) fun P => ∀ hP : P ∈ w.aux_sym_5458, f (w.auxDef_7721 P hP) < K := by
  classical
  set g : Nat.Primes → ℝ := fun P => if hP : P ∈ w.aux_sym_5458 then f (w.auxDef_7721 P hP) else 0 with hg
  have hg0 : ∀ P, 0 ≤ g P := by
    intro P
    simp only [hg]
    split_ifs
    · exact hf _
    · exact le_rfl
  have hd := card_lt_lem_6 w
  have hT := hB (ω.S.attach.image fun P => w.auxDef_7721 P.1 (hω P.2))
  rw [Finset.sum_image (by
    intro P _ Q _ hPQ
    exact Subtype.ext (congrArg (fun q : aux_sym_360 L => q.1.P) hPQ))] at hT
  have key : ∑ P ∈ ω.S.attach, g P * Real.log P =
      (Fintype.card w.D : ℝ) * ∑ P ∈ ω.S.attach, f (w.auxDef_7721 P.1 (hω P.2)) * w.logCardDef_9 (w.auxDef_7721 P.1 (hω P.2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    simp only [hg, dif_pos (hω P.2), aux_sym_9833.Field.Ext.logCardDef_9, AuxNs1686.auxDef_7721]
    field_simp
  have hsum : ∑ P ∈ ω.S, g P * Real.log P ≤ (Fintype.card w.D : ℝ) * B := by
    calc ∑ P ∈ ω.S, g P * Real.log P = ∑ P ∈ ω.S.attach, g P * Real.log P :=
          (Finset.sum_attach ω.S (fun P => g P * Real.log P)).symm
      _ = _ := key
      _ ≤ _ := mul_le_mul_of_nonneg_left hT hd.le
  refine AuxNs26.AuxNs6603.mono ω (AuxNs26.lt_of_log_sum_lem ω g hg0 hK hsum) le_rfl ?_
  intro P _ h hP
  simpa [hg, dif_pos hP] using h

theorem dist_le_lem_28 {x x' : w.W.M.F} {R R' B B' e e' δ S : ℝ} (hx : w.aux_sym_49 x R B e)
    (hx' : w.aux_sym_49 x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) :
    ∃ y z : w.W.M.F, dist y x ≤ e + 2 * δ ∧ dist z x' ≤ e' + 2 * δ ∧ w.AuxNs1526 (y ⊞₂ z) ∧
      aux_sym_740 (y ⊞₂ z) (R + R' + 4 * δ) ∧ w.aux_decl_136 (y ⊞₂ z) ≤ B + B' + w.aux_sym_9065 * S * (2 * S / δ) ∧
      ∀ (ω : AuxNs26), w.AuxStruct101 ω → ∀ (K : ℝ), 0 < K →
        ω.AuxNs6603 ((Fintype.card w.D : ℝ) * (B + B' + w.aux_sym_9065 * S * (2 * S / δ)) / (K * ω.Λ)) fun P =>
          dist (w.aux_sym_27 P (y ⊞₂ z)) (w.aux_sym_27 P y ⊞₂ w.aux_sym_27 P z) ^ 2 ≤ 8 * S * K ∧
            dist y z ^ 2 ≤ dist (w.aux_sym_27 P y) (w.aux_sym_27 P z) ^ 2 + 8 * S * K := by
  obtain ⟨y₀, hy₀, hdy⟩ := hx
  obtain ⟨z₀, hz₀, h_step_24935⟩ := hx'
  obtain ⟨y, z, f, h1, h2, h3, h4, h5, aux_sym_706, aux_sym_6822, h_step_23599⟩ :=
    aux_sym_9833.Field.AuxStruct6.dist_log_le_lem_22 w.toAuxStruct6 w.fld_2853.box hy₀ hz₀ hδ hS hS'
  have h_step_12408 : 0 ≤ R := aux_sym_4249.aux_sym_1256.aux_sym_740.aux_sym_189 hy₀.range (aux_sym_9833.Field.MeasureIntegrableNs25.aux_sym_1852 w.toExt)
  have hS0 : 0 < S := by linarith
  have hc : 0 ≤ w.aux_sym_9065 * S := mul_nonneg (by linarith [w.fld_2853.hundred]) hS0.le
  have hq : 0 < 2 * S / δ := div_pos (by linarith) hδ
  have aux_sym_5417 : Real.log (2 * S / δ) ≤ 2 * S / δ := (Real.log_le_sub_one_of_pos hq).trans (by linarith)
  have hH : B + B' + w.aux_sym_9065 * S * Real.log (2 * S / δ) ≤ B + B' + w.aux_sym_9065 * S * (2 * S / δ) := by
    linarith [mul_le_mul_of_nonneg_left aux_sym_5417 hc]
  refine ⟨y, z, (dist_triangle y y₀ x).trans (by linarith), (dist_triangle z z₀ x').trans (by linarith), h3, h4,
    h5.trans hH, ?_⟩
  intro ω hω K hK
  refine AuxNs26.AuxNs6603.mono ω (card_lt_of_finset_sum_lem w hω f aux_sym_706 hK fun T => (aux_sym_6822 T).trans hH) le_rfl ?_
  intro P h_step_32314 hP
  have hSp : P ∈ w.aux_sym_5458 := hω h_step_32314
  have hSK : 8 * S * f (w.auxDef_7721 P hSp) ≤ 8 * S * K :=
    mul_le_mul_of_nonneg_left (hP hSp).le (by linarith)
  obtain ⟨hr1, aux_sym_4352⟩ := h_step_23599 (w.auxDef_7721 P hSp)
  simp only [aux_eq_lem_3357 w hSp]
  exact ⟨hr1.trans hSK, aux_sym_4352.trans (add_le_add le_rfl hSK)⟩

theorem dist_le_lem_156 (P : Nat.Primes) (x x' : w.W.M.F) : dist (w.aux_sym_27 P x) (w.aux_sym_27 P x') ≤ dist x x' := by
  unfold AuxNs1686.aux_sym_27
  split_ifs with hP
  · exact aux_sym_9833.Field.AuxStruct6.aux_lem_20003 w.toAuxStruct6 _ x x'
  · simp

theorem dist_sqrt_le_lem_4 {x x' : w.W.M.F} {R R' B B' e e' δ S K η ε : ℝ} (hx : w.aux_sym_49 x R B e)
    (hx' : w.aux_sym_49 x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) (hK : 0 < K)
    (ω : AuxNs26) (hω : w.AuxStruct101 ω) (h : ω.AuxNs6603 ε fun P => dist (w.aux_sym_27 P x) (w.aux_sym_27 P x') ≤ η)
    (hε : ε + (Fintype.card w.D : ℝ) * (B + B' + w.aux_sym_9065 * S * (2 * S / δ)) / (K * ω.Λ) < 1) :
    dist x x' ≤ η + 2 * (e + e' + 4 * δ) + Real.sqrt (8 * S * K) := by
  have h_step_12408 : 0 ≤ R := by
    obtain ⟨y₀, hy₀, -⟩ := hx
    exact aux_sym_4249.aux_sym_1256.aux_sym_740.aux_sym_189 hy₀.range (aux_sym_9833.Field.MeasureIntegrableNs25.aux_sym_1852 w.toExt)
  have hS0 : 0 ≤ S := by linarith
  obtain ⟨y, z, hyx, hzx, -, -, -, aux_sym_3246⟩ := w.dist_le_lem_28 hx hx' hδ hS hS'
  obtain ⟨P, -, hP1, -, hP2⟩ := AuxNs26.AuxNs6603.exists ω (AuxNs26.AuxNs6603.aux_decl_400 ω h (aux_sym_3246 ω hω K hK)) hε
  have hr1 := w.dist_le_lem_156 P y x
  have aux_sym_4352 := w.dist_le_lem_156 P x' z
  have h_step_30032 : dist (w.aux_sym_27 P y) (w.aux_sym_27 P z) ≤ e + 2 * δ + η + (e' + 2 * δ) := by
    have := dist_triangle4 (w.aux_sym_27 P y) (w.aux_sym_27 P x) (w.aux_sym_27 P x') (w.aux_sym_27 P z)
    rw [dist_comm x' z] at aux_sym_4352
    linarith
  set s := Real.sqrt (8 * S * K) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have aux_sym_4074 : s ^ 2 = 8 * S * K := Real.sq_sqrt (by positivity)
  have ha0 : 0 ≤ dist (w.aux_sym_27 P y) (w.aux_sym_27 P z) := dist_nonneg
  have aux_sym_6653 : 0 ≤ dist y z := dist_nonneg
  have hyz : dist y z ≤ dist (w.aux_sym_27 P y) (w.aux_sym_27 P z) + s := by
    nlinarith [mul_nonneg ha0 hs0]
  have := dist_triangle4 x y z x'
  rw [dist_comm x y] at this
  linarith

theorem aux_sym_49.mono {x : w.W.M.F} {R R' B B' e e' : ℝ} (h : w.aux_sym_49 x R B e) (hR : R ≤ R') (hB : B ≤ B')
    (he : e ≤ e') : w.aux_sym_49 x R' B' e' := by
  obtain ⟨y, hy, hd⟩ := h
  exact ⟨y, ⟨hy.fin, hy.mean, hy.range.mono hR, hy.ht.trans hB⟩, hd.trans he⟩

theorem aux_sym_49.of_dist_lem_15 {x x' : w.W.M.F} {R B e r : ℝ} (h : w.aux_sym_49 x R B e) (hx : dist x x' ≤ r) :
    w.aux_sym_49 x' R B (e + r) := by
  obtain ⟨y, hy, hd⟩ := h
  exact ⟨y, hy, (dist_triangle y x x').trans (by linarith)⟩

end AuxNs1686

end aux_sym_9833.Field.AuxNs305
