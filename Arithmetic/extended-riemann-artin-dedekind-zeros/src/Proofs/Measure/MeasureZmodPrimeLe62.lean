module
public import Proofs.Measure.MeasurableMeasureZmodMem
public import Proofs.Measure.MeasurableMeasurePrime9
public import Proofs.Measure.MeasurePolyAlgHomEq
public import Proofs.Measure.MeasurableMeasurePoly
public import Proofs.Measure.MeasurableMeasureIntegrableLe25
public import Proofs.Measure.MeasurePolyZmodLe2
public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.Measure.MeasureZmodPrimeEq51
public import Proofs.ZMod.ZmodPrimeNnrealMem

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs4689

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs214

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {r n : ℕ}
  {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)}

theorem zmod_le_of_finset_card_lem (hW : aux_sym_9833.auxDef_5356) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : NnrealStruct2 p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → AuxNs269)
    (hℓ : ∀ v, (ℓ v).aux_sym_205 p = v) {B : Set ℝ} (hB : measurableDef L B)
    {e : ℕ} (he : Odd e) (s : AuxNs269) :
    ∃ u : AuxNs269, ∀ (Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)) {Δ : Type} {Z' : aux_sym_1797 → Δ}
      {y : OnePoint (ZMod p) → W.M.F}, (∀ v ∈ N, aux_sym_34 Z' (y v)) → AuxNs2909 Z → Indep Z Z' →
      aux_sym_2804 (zmodDef_159 S n (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e) Z u) ^ 2 ≤
        aux_sym_6129 (zmodFinsetDef_15 S L r N ℓ y Z s) (zmodDef_159 S n (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e) Z u) := by
  classical
  obtain ⟨f, g, hfg, hδ, c, hcd, hfix, aux_sym_10268⟩ := zmod_sum_ne_zero_of_finset_lem N hN he
  obtain ⟨t, ht⟩ := aux_sym_10268 s
  refine ⟨t, fun Z Δ Z' y hy aux_sym_5944 h_step_29191 => ?_⟩
  have hK : auxDef_3059 n (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e) := AuxNs4331.of_measurable_lem_25 L hB.1 e
  have hKI : auxDef_13596 p (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e) := (aux_eq_zero_lem_1337 L hB hrp he 0).2.2.2.2.2.2.2
  have hP := fun v : OnePoint (ZMod p) => aux_eq_zero_lem_1337 L hB hrp he (e - c v)
  set u : OnePoint (ZMod p) → W.M.F := fun v => if v ∈ N then y v else 0 with hu
  have h_step_41377 : ∀ v, AuxNs3134 (u v) := by
    intro v
    by_cases aux_sym_6589 : v ∈ N
    · simp only [hu, if_pos aux_sym_6589]
      exact (hy v aux_sym_6589).aux_lem_32935 h_step_29191.2.1
    · simp only [hu, if_neg aux_sym_6589]
      exact (aux_sym_4249.aux_sym_1256.AuxNs423.aux_sym_10174 (X := W.M.F) Z').aux_lem_32935 h_step_29191.2.1
  have key := AuxNs1905.sum_le_of_zmod_finset_lem_9 S hW hn aux_sym_5944 hK hKI f g hfg hδ N (fun v => e - c v) hfix
    (fun v => aux_sym_10145 r L.a (auxDef_12375 L.a B e) (e - c v) L.b) (fun v => nnrealDef_165 r L.a (auxDef_12375 L.a B e) (e - c v) L.b L.c)
    (fun v => (hP v).1) (fun v h0 => (hP v).2.2.2.2.2.1 h0) (fun v => (hP v).2.1) (fun v => (hP v).2.2.2.1)
    (fun v i l μ hμ _ => (hP v).2.2.2.2.2.2.1 i l μ hμ) ℓ ℓ hℓ hℓ (fun v _ => (hP v).2.2.1) u h_step_41377 s t ht
  have hsum := sum_le_of_zmod_finset_lem_13 L hB hrp he N hN c (aux_sym_6382 f g) hcd
  have hT : aux_sym_2804 (zmodDef_159 S n (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e) Z t) ^ 2 =
      primeSumDef p n (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e) (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e) := by
    rw [← aux_sym_2604]
    exact aux_eq_lem_2989 S hK hK aux_sym_5944 t
  have aux_sym_9320 : zmodFinsetDef_15 S L r N ℓ y Z s = aux_sym_312 p N (fun v =>
      zmodDef_159 S n (aux_sym_10145 r L.a (auxDef_12375 L.a B e) (e - c v) L.b) Z (ℓ v) ⊞₂
        zmodDef_159 S n (nnrealDef_165 r L.a (auxDef_12375 L.a B e) (e - c v) L.b L.c) Z (ℓ v) ⊞₂ u v) (s.aux_sym_205 p) := by
    unfold zmodFinsetDef_15
    refine aux_eq_lem_16612 (fun v aux_sym_6589 => ?_) _
    rw [← aux_eq_lem_12746 S (hP v).1 (hP v).2.1 aux_sym_5944, (hP v).2.2.2.2.1]
    simp only [hu, if_pos aux_sym_6589]
  rw [hT, aux_sym_9320]
  exact le_trans hsum key

end aux_sym_10207.AuxNs4689
