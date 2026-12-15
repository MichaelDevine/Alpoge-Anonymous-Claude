import Proofs.CombinatoricsGraph.CoreArithmeticNs1428CardAbsLe
import Proofs.CoreArithmetic.CoreArithmeticNs1428CoreArithmeticLe
import Proofs.CoreArithmetic.CoreArithmeticNs1428CoreArithmeticEqPart3
import Proofs.CombinatoricsGraph.CoreArithmeticNs1428CombinatoricsGraphIff
import Proofs.CoreArithmetic.CoreArithmeticNs1428MatrixEqNorm

noncomputable section

namespace ExplicitBounds.CoreArithmeticNs1428
open PlacedTensorLiouville Arithmetic2
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs CoreArithmeticNs3364)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (absDef_456)

variable {T : Arithmetic2.WittSubspaceNs848} {s : CoreArithmeticNs3364} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}

private theorem core_arithmetic_eq_zero_lem_480 {𝔏 : Type} [Lattice 𝔏] [ConvexMeasureNs2062 𝔏] {a b : 𝔏} (hab : a ≤ b) :
    ConvexMeasureNs2062.rel a b = 0 := by
  simp [ConvexMeasureNs2062.rel, inf_eq_left.mpr hab]

private theorem CoreArithmeticNs910.core_arithmetic_le_lem_2166 (L : CoreArithmeticNs910 T s m dp w ε)
    {r : Arithmetic2.WittSubspaceNs74 T.ι T.V} (hr : r ∈ T.rules) {f : Arithmetic2.ArtinGaloisNs2550 T.ι T.V} (hf : f ∈
        r.pl)
    {S S' : L.carrier} (h : S ≤ S') : L.val_fld_788 r f S S' ≤ 0 := by
  simpa [core_arithmetic_eq_zero_lem_480 h] using L.prop_fld_1852 r hr f hf S S'

private theorem CoreArithmeticNs400.matrix_linear_le_lem_14 (h : CoreArithmeticNs400 T s m) : 1 ≤ m := by
  refine Nat.one_le_iff_ne_zero.mpr fun h0 => ?_
  have h1 := h.prop_fld_966
  norm_num [h0] at h1

theorem CoreArithmeticNs910.core_arithmetic_le_lem_4420 (L : CoreArithmeticNs910 T s m dp w ε) (h : CoreArithmeticNs400 T s m)
    (hε : 0 ≤ ε) (hw : 14 * m ^ 3 ≤ w) (r : Arithmetic2.WittSubspaceNs74 T.ι T.V) (hr : r ∈ T.rules)
    (f : Arithmetic2.ArtinGaloisNs2550 T.ι T.V) (hf : f ∈ r.pl) :
    L.val_fld_788 r f (L.wittSubspaceDef_966 T true (.atom (.t r.z {f.ϖ} r.θ)))
      (L.wittSubspaceDef_966 T false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) ≤ 7 * w *
          ε := by
  have hm := h.matrix_linear_le_lem_14
  have h_le_hyp_550 : 7 * m ^ 2 ≤ w := by nlinarith
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w by nlinarith)
  set M : ArtinGaloisJoinNs (CoreArithmeticNs1098 T) := G.CoreArithmeticNs3364.M T.dep s
  set O : ArtinGaloisJoinNs (CoreArithmeticNs1098 T) := G.CoreArithmeticNs3364.CoreArithmeticNs16 T.dep s
  set Y : ArtinGaloisJoinNs (CoreArithmeticNs1098 T) := .atom (G.CoreArithmeticNs3364.sum_ne_zero_of_abs_lem T.dep s ((r.z, true) : CoreArithmeticStruct68 T) {f.ϖ}
      r.θ)
  set Y' : ArtinGaloisJoinNs (CoreArithmeticNs1098 T) := .atom (G.CoreArithmeticNs3364.sum_ne_zero_of_abs_lem T.dep s (0 : CoreArithmeticStruct68 T) {f.ϖ} (f.g +
      r.θ))
  have h_card_le_hyp_46 : ((M ⊓ Y) ⊔ O).CoreArithmeticNs186
      (fun a => CoreArithmeticNs1098.MatrixLinearNs106 T m a ∧ CoreArithmeticNs1098.absDef_152 T (some r.z) a) :=
    combinatorics_graph_eq_lem_1274 T s m h r.z {f.ϖ} r.θ
      ((core_arithmetic_le_lem_2202 T h.val_fld_320 T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.2
  have h_step_hyp_18290 : ((M ⊓ Y') ⊔ O).CoreArithmeticNs186
      (fun a => CoreArithmeticNs1098.MatrixLinearNs106 T m a ∧ CoreArithmeticNs1098.absDef_152 T none a) :=
    combinatorics_graph_le_lem_2262 T s m h (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
      ⟨((combinatorics_graph_eq_lem_2786 T h.val_fld_320 r hr).2 f hf).2, h.val_fld_320.zero⟩
  have h_ne_zero_hyp_1822 : absDef_456 (M ⊓ Y) + absDef_456 O ≤ 7 * m ^ 2 * 1 :=
    combinatorics_graph_eq_lem_2372 T s m h true (.atom (.t r.z {f.ϖ} r.θ))
  have h_eq_hyp_2826 : absDef_456 M + absDef_456 Y' + absDef_456 O ≤ 7 * m ^ 2 * 1 :=
    combinatorics_graph_eq_lem_2372 T s m h false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
  have card_abs_le_lem_14 := L.core_arithmetic_le_lem_6534 hε (some r.z) (M ⊓ Y) O h_card_le_hyp_46.1 h_card_le_hyp_46.2 (by omega)
  have card_abs_le_lem_42 := L.core_arithmetic_le_lem_6534 hε none M Y' h_step_hyp_18290.1.1 h_step_hyp_18290.1.2 (by omega)
  have sum_ne_zero_of_abs_lem : L.val_fld_788 r f (Y.eval L.value) (Y'.eval L.value) ≤ ε :=
    L.prop_fld_1380 r hr f hf
  have split := L.prop_fld_1840 r hr f hf (M ⊓ Y) O
    (M.eval L.value ⊓ Y'.eval L.value ⊔ O.eval L.value)
  have meet := L.prop_fld_924 r hr f hf M Y' (M.eval L.value ⊓ Y.eval L.value)
  have artin_galois_mem_lem_968 := L.prop_fld_1004 r hr f hf (M.eval L.value ⊓ Y.eval L.value)
    (M.eval L.value ⊓ Y'.eval L.value) (M.eval L.value ⊓ Y'.eval L.value ⊔ O.eval L.value)
  have core_arithmetic_eq_zero_of_det_lem := L.prop_fld_1004 r hr f hf (M.eval L.value ⊓ Y.eval L.value) (Y.eval L.value)
    (Y'.eval L.value)
  have h1 := L.core_arithmetic_le_lem_2166 hr hf (le_sup_right (a := M.eval L.value ⊓ Y'.eval L.value)
    (b := O.eval L.value))
  have h2 := L.core_arithmetic_le_lem_2166 hr hf (le_sup_left (a := M.eval L.value ⊓ Y'.eval L.value)
    (b := O.eval L.value))
  have h3 := L.core_arithmetic_le_lem_2166 hr hf
    (inf_le_left (a := M.eval L.value) (b := Y.eval L.value))
  have h4 := L.core_arithmetic_le_lem_2166 hr hf
    (inf_le_right (a := M.eval L.value) (b := Y.eval L.value))
  simp only [ArtinGaloisJoinNs.core_arithmetic_eq_lem_4156] at card_abs_le_lem_14 split
  have h_le_hyp_12450 : ε ≤ w * ε := by nlinarith
  change L.val_fld_788 r f (M.eval L.value ⊓ Y.eval L.value ⊔ O.eval L.value)
    (M.eval L.value ⊓ Y'.eval L.value ⊔ O.eval L.value) ≤ 7 * w * ε
  linarith

theorem CoreArithmeticNs910.core_arithmetic_le_lem_1732 (L : CoreArithmeticNs910 T s m dp w ε) (h : CoreArithmeticNs400 T s m)
    (hε : 0 ≤ ε) (hw : 14 * m ^ 3 ≤ w) (r : Arithmetic2.WittSubspaceNs74 T.ι T.V) (hr : r ∈ T.rules)
    (f : Arithmetic2.ArtinGaloisNs2550 T.ι T.V) (hf : f ∈ r.pl) :
    L.val_fld_788 r f (L.wittSubspaceDef_966 T true r.S) (L.wittSubspaceDef_966 T false (r.K T.o)) ≤
      dp r.z f.ϖ * (f.g * s.N) * (ConvexMeasureNs2062.rel (L.wittSubspaceDef_966 T true r.S) (L.wittSubspaceDef_966
          T false f.P) +
        ConvexMeasureNs2062.rel (L.wittSubspaceDef_966 T true r.S) (L.wittSubspaceDef_966 T true (.atom (.t r.z
            {f.ϖ} r.θ)))) +
        10 * w * ε := by
  set S := L.wittSubspaceDef_966 T true r.S
  set K := L.wittSubspaceDef_966 T false (r.K T.o)
  set P := L.wittSubspaceDef_966 T false f.P
  set O := L.wittSubspaceDef_966 T false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
  set t := L.wittSubspaceDef_966 T true (.atom (.t r.z {f.ϖ} r.θ))
  have hm := h.matrix_linear_le_lem_14
  obtain ⟨h_step_hyp_22166, h_step_hyp_45344⟩ := (combinatorics_graph_eq_lem_2786 T h.val_fld_320 r hr).2 f hf
  have h_le_hyp_9422 : absDef_456 f.P ≤ T.k :=
    ((core_arithmetic_le_lem_2202 T h.val_fld_320 T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.1
  have hP := combinatorics_graph_le_lem_2262 T s m h f.P h_step_hyp_22166
  have hO := combinatorics_graph_le_lem_2262 T s m h (.atom (.t T.o {f.ϖ} (f.g +
      r.θ)))
    ⟨h_step_hyp_45344, h.val_fld_320.zero⟩
  have log_height_finrank_log_le_lem_8 : absDef_456 (coreArithmeticDef_440 T s false f.P) +
      absDef_456 (coreArithmeticDef_440 T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) ≤ w :=
              by
    have h1 := combinatorics_graph_eq_lem_2372 T s m h false f.P
    have h2 := combinatorics_graph_eq_lem_2372 T s m h false (.atom (.t T.o {f.ϖ} (f.g +
        r.θ)))
    have h3 : 7 * m ^ 2 * absDef_456 f.P ≤ 7 * m ^ 2 * m :=
      Nat.mul_le_mul_left _ (h_le_hyp_9422.trans h.mvpoly_poly_le_lem_180)
    have h4 : 7 * m ^ 2 * 1 ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ hm
    simp only [absDef_456] at h2
    nlinarith
  have h_le_hyp_444 : P ⊓ O ≤ K := (core_arithmetic_le_lem_5314 T s L.value r).2 f hf
  have e1 := L.prop_fld_1004 r hr f hf S (P ⊓ O) K
  have e2 := L.prop_fld_1852 r hr f hf (P ⊓ O) K
  rw [core_arithmetic_eq_zero_lem_480 h_le_hyp_444, mul_zero] at e2
  have matrix_linear_eq_lem_9940 := L.prop_fld_924 r hr f hf (coreArithmeticDef_440 T s false f.P)
    (coreArithmeticDef_440 T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) S
  have matrix_linear_eq_lem_662 := L.prop_fld_1004 r hr f hf S t O
  have matrix_linear_eq_lem_8308 := L.prop_fld_1852 r hr f hf S P
  have core_arithmetic_eq_lem_18972 := L.prop_fld_1852 r hr f hf S t
  have h_eq_hyp_5750 := L.core_arithmetic_le_lem_4420 h hε hw r hr f hf
  have witt_subspace_eq_lem_2668 := L.core_arithmetic_le_lem_6534 hε none _ _ hP hO log_height_finrank_log_le_lem_8
  change L.val_fld_788 r f S (P ⊓ O) ≤ L.val_fld_788 r f S P + L.val_fld_788 r f S O +
    L.val_fld_2466 P O at matrix_linear_eq_lem_9940
  change L.val_fld_2466 P O ≤ 3 * w * ε at witt_subspace_eq_lem_2668
  rw [mul_add]
  linarith

end ExplicitBounds.CoreArithmeticNs1428
