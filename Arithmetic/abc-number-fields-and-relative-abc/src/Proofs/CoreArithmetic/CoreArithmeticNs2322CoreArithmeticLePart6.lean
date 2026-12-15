import Proofs.CoreArithmetic.CoreArithmeticNs2322CoreArithmeticLePart7

noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs2322
open PlacedTensorLiouville
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs CoreArithmeticNs3364)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (absDef_456)

variable {T : Arithmetic2.WittSubspaceNs848} {s : CoreArithmeticNs3364} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}

private theorem CoreArithmeticNs940.core_arithmetic_le_lem_5732 (L : CoreArithmeticNs940 T s m dp w ε) {r : Arithmetic2.WittSubspaceNs74 T.ι T.V} (hr : r ∈ T.rules)
    {f : Arithmetic2.ArtinGaloisNs2550 T.ι T.V} (hf : f ∈ r.pl) {S S' : L.𝔏} (h : S ≤ S') : L.primeDef_258 r f S S' ≤ 0 := by
  have h0 : ConvexMeasureNs2062.rel S S' = 0 := by simp [ConvexMeasureNs2062.rel, inf_eq_left.mpr h]
  simpa [h0] using L.convex_measure_le_lem_498 r hr f hf S S'

theorem core_arithmetic_le_lem_4060 : IsCoreArithmeticEqPred2226 := by
  intro h_eq_hyp_1614 _ h_step_hyp_44432 h_step_hyp_12804 h_step_hyp_2040 h_step_hyp_61184 h_step_hyp_36606 T s m dp w ε L hH hε hw r hr f hf
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · have h' := hH.core_arithmetic_mem_lem_184
      simp [h] at h'
      exact absurd h' (by norm_num)
    · exact h
  have h_le_hyp_550 : 7 * m ^ 2 ≤ w := by nlinarith
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w by nlinarith)
  set M : ArtinGaloisJoinNs (ArtinGaloisNs1958 T) := G.CoreArithmeticNs3364.M T.dep s (V := ArtinGaloisNs1088 T)
  set O : ArtinGaloisJoinNs (ArtinGaloisNs1958 T) := G.CoreArithmeticNs3364.CoreArithmeticNs16 T.dep s (V := ArtinGaloisNs1088 T)
  set Y : ArtinGaloisJoinNs (ArtinGaloisNs1958 T) := .atom (G.CoreArithmeticNs3364.sum_ne_zero_of_abs_lem T.dep s ((r.z, true) : ArtinGaloisNs1088 T) {f.ϖ} r.θ)
  set Y' : ArtinGaloisJoinNs (ArtinGaloisNs1958 T) := .atom (G.CoreArithmeticNs3364.sum_ne_zero_of_abs_lem T.dep s (0 : ArtinGaloisNs1088 T) {f.ϖ} (f.g + r.θ))
  have h_card_le_hyp_46 : ((M ⊓ Y) ⊔ O).CoreArithmeticNs186 (fun a => ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m a ∧ ArtinGaloisNs1958.absDef_18 T (some r.z) a) :=
    h_step_hyp_44432 T s m hH r.z {f.ϖ} r.θ ((h_step_hyp_36606 T hH.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.2
  have h_step_hyp_18290 : ((M ⊓ Y') ⊔ O).CoreArithmeticNs186 (fun a => ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m a ∧ ArtinGaloisNs1958.absDef_18 T none a) :=
    h_step_hyp_12804 T s m hH (.atom (.t T.o {f.ϖ} (f.g + r.θ))) ⟨((h_step_hyp_61184 T hH.wf r hr).2 f hf).2, hH.wf.zero⟩
  have sZ : absDef_456 (M ⊓ Y) + absDef_456 O ≤ w := by
    have h : absDef_456 (M ⊓ Y) + absDef_456 O ≤ 7 * m ^ 2 * 1 := h_step_hyp_2040 T s m hH true (.atom (.t r.z {f.ϖ} r.θ))
    linarith
  have schemesCurvesDef_228 : absDef_456 M + absDef_456 Y' ≤ w := by
    have h : absDef_456 M + absDef_456 Y' + absDef_456 O ≤ 7 * m ^ 2 * 1 :=
      h_step_hyp_2040 T s m hH false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
    linarith
  have card_abs_le_lem_14 := h_eq_hyp_1614 T s m dp w ε L hε (some r.z) (M ⊓ Y) O h_card_le_hyp_46.1 h_card_le_hyp_46.2 sZ
  have card_abs_le_lem_42 := h_eq_hyp_1614 T s m dp w ε L hε none M Y' h_step_hyp_18290.1.1 h_step_hyp_18290.1.2 schemesCurvesDef_228
  have con : L.primeDef_258 r f (Y.eval L.val) (Y'.eval L.val) ≤ ε := L.con r hr f hf
  have split := L.convex_measure_le_lem_1374 r hr f hf (M ⊓ Y) O (M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val)
  have meet := L.convex_measure_le_lem_662 r hr f hf M Y' (M.eval L.val ⊓ Y.eval L.val)
  have artin_galois_mem_lem_968 := L.convex_measure_le_lem_3112 r hr f hf (M.eval L.val ⊓ Y.eval L.val) (M.eval L.val ⊓ Y'.eval L.val)
    (M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val)
  have core_arithmetic_eq_zero_of_det_lem := L.convex_measure_le_lem_3112 r hr f hf (M.eval L.val ⊓ Y.eval L.val) (Y.eval L.val) (Y'.eval L.val)
  have h1 := L.core_arithmetic_le_lem_5732 hr hf
    (le_sup_right : O.eval L.val ≤ M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val)
  have h2 := L.core_arithmetic_le_lem_5732 hr hf
    (le_sup_left : M.eval L.val ⊓ Y'.eval L.val ≤ M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val)
  have h3 := L.core_arithmetic_le_lem_5732 hr hf (inf_le_left : M.eval L.val ⊓ Y.eval L.val ≤ M.eval L.val)
  have h4 := L.core_arithmetic_le_lem_5732 hr hf (inf_le_right : M.eval L.val ⊓ Y.eval L.val ≤ Y.eval L.val)
  simp only [ArtinGaloisJoinNs.core_arithmetic_eq_lem_4156, ArtinGaloisJoinNs.core_arithmetic_eq_lem_8768] at card_abs_le_lem_14 card_abs_le_lem_42 split meet
  have h_le_hyp_12450 : ε ≤ w * ε := by nlinarith
  show L.primeDef_258 r f (M.eval L.val ⊓ Y.eval L.val ⊔ O.eval L.val) (M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val) ≤ 7 * w * ε
  linarith

end Arithmetic2.E.CoreArithmeticNs2322
