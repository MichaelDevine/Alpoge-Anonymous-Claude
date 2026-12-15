module

public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiMatrixLinearStruct4
import Proofs.ConvexMeasure.PlacedTensorLiouvilleCombinatoricsGraphEq
import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraphIff
import Proofs.CoreArithmetic.CoreArithmeticNs3404CardProdLe

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
variable {I I' J : Finset matrixDef_658} {j : ℕ}

def CMFieldProperties.split (h : I ⊆ J) (h' : I' ⊆ J) (ω : CMFieldProperties J j) : CMFieldProperties I j × CMFieldProperties I' j := (ω.tensor_liouville_le_lem_2 h, ω.tensor_liouville_le_lem_2 h')

theorem CMFieldProperties.inj_eq_lem_466 (h : I ⊆ J) (h' : I' ⊆ J) (matrix_eq_zero_lem_168 : J ⊆ I ∪ I') :
    Function.Injective (CMFieldProperties.split h h' : CMFieldProperties J j → _) := by
  intro ω ω' e
  refine Subtype.ext (funext fun i => funext fun n => ?_)
  rcases mem_union.1 (matrix_eq_zero_lem_168 n.2) with hn | hn
  · exact congrArg (fun η : CMFieldProperties I j × CMFieldProperties I' j => η.1.1 i ⟨n, hn⟩) e
  · exact congrArg (fun η : CMFieldProperties I j × CMFieldProperties I' j => η.2.1 i ⟨n, hn⟩) e

private theorem CMFieldProperties.combinatorics_graph_iff_lem_190 {Y : ConvexMeasureNs106 matrixDef_658} {ω ω' : CMFieldProperties I j} :
    ω.convexMeasureDef_462 Y = ω'.convexMeasureDef_462 Y ↔ ∀ i, Y (extend_2 I (ω.1 i)) (extend_2 I (ω'.1 i)) := by
  simp only [funext_iff, CMFieldProperties.convexMeasureDef_462, IsSubmoduleIffPred, Finset.ext_iff, mem_filter, mem_univ, true_and]
  exact forall_congr' fun _ => ⟨fun h => (h _).2 (Y.refl _), fun h _ => ⟨Y.trans (Y.symm h), Y.trans h⟩⟩

theorem CMFieldProperties.combinatorics_graph_iff_lem_230 (h : I ⊆ J) (h' : I' ⊆ J) {Y Y' : ConvexMeasureNs106 matrixDef_658} (hY : Y.ArtinGaloisNs2186 I) (hY' : Y'.ArtinGaloisNs2186 I') (ω ω' : CMFieldProperties J j) :
    ω.convexMeasureDef_462 (Y ⊓ Y') = ω'.convexMeasureDef_462 (Y ⊓ Y') ↔
      (ω.tensor_liouville_le_lem_2 h).convexMeasureDef_462 Y = (ω'.tensor_liouville_le_lem_2 h).convexMeasureDef_462 Y ∧ (ω.tensor_liouville_le_lem_2 h').convexMeasureDef_462 Y' = (ω'.tensor_liouville_le_lem_2 h').convexMeasureDef_462 Y' := by
  rw [← CMFieldProperties.combinatorics_graph_iff_lem_150 h hY, ← CMFieldProperties.combinatorics_graph_iff_lem_150 h' hY']
  simp only [CMFieldProperties.combinatorics_graph_iff_lem_190]
  exact forall_and

private theorem combinatorics_graph_le_lem_1948 (h : I ⊆ J) (h' : I' ⊆ J) {Y Y' : ConvexMeasureNs106 matrixDef_658} (hY : Y.ArtinGaloisNs2186 I) (hY' : Y'.ArtinGaloisNs2186 I') :
    #(univ.image (CMFieldProperties.convexMeasureDef_462 (Y ⊓ Y') : CMFieldProperties J j → ConvexMeasureNs544 J j)) ≤
      #(univ.image (CMFieldProperties.convexMeasureDef_462 Y : CMFieldProperties I j → ConvexMeasureNs544 I j)) *
        #(univ.image (CMFieldProperties.convexMeasureDef_462 Y' : CMFieldProperties I' j → ConvexMeasureNs544 I' j)) := by
  let pair (ω : CMFieldProperties J j) := ((ω.tensor_liouville_le_lem_2 h).convexMeasureDef_462 Y, (ω.tensor_liouville_le_lem_2 h').convexMeasureDef_462 Y')
  have hfac : Function.FactorsThrough (CMFieldProperties.convexMeasureDef_462 (Y ⊓ Y')) pair := fun ω ω' e =>
    (CMFieldProperties.combinatorics_graph_iff_lem_230 h h' hY hY' ω ω').2 (Prod.ext_iff.1 e)
  rw [← card_product]
  refine card_le_card_of_surjOn (Function.extend pair (CMFieldProperties.convexMeasureDef_462 (Y ⊓ Y')) fun _ _ => ∅) fun z hz => ?_
  obtain ⟨ω, -, rfl⟩ := mem_image.1 hz
  exact ⟨pair ω, mem_coe.2 (mem_product.2 ⟨mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _)⟩),
    hfac.extend_apply _ ω⟩

private theorem combinatorics_graph_lt_lem_508 (hj : #I ≤ j) (Y : ConvexMeasureNs106 matrixDef_658) :
    (0 : ℝ) < #(univ.image (CMFieldProperties.convexMeasureDef_462 Y : CMFieldProperties I j → ConvexMeasureNs544 I j)) :=
  have := CMFieldProperties.schemes_curves_nonempty_of_mvpoly_poly_lem hj
  Nat.cast_pos.2 (card_pos.2 (univ_nonempty.image _))

theorem combinatorics_graph_le_of_disjoint_lem_2 (I I' : Finset matrixDef_658) (hd : Disjoint I I') : ∃ C : ℝ, ∀ (j : ℕ), #(I ∪ I') ≤ j →
    ∀ Y Y' : ConvexMeasureNs106 matrixDef_658, Y.ArtinGaloisNs2186 I → Y'.ArtinGaloisNs2186 I' →
      logDef_70 (Y ⊓ Y') (I ∪ I') j ≤ logDef_70 Y I j + logDef_70 Y' I' j ∧
      logDef_70 Y I j + logDef_70 Y' I' j ≤ logDef_70 (Y ⊓ Y') (I ∪ I') j + C * (j + 1) := by
  obtain ⟨C, hC⟩ := abs_le_lem_2136 I
  obtain ⟨C', hC'⟩ := abs_le_lem_2136 I'
  obtain ⟨C'', hC''⟩ := abs_le_lem_2136 (I ∪ I')
  refine ⟨C + C' + C'', fun j hj Y Y' hY hY' => ⟨?_, ?_⟩⟩
  · have hI := (card_le_card (subset_union_left (s₂ := I'))).trans hj
    have hI' := (card_le_card (subset_union_right (s₁ := I))).trans hj
    rw [logDef_70, logDef_70, logDef_70, ← Real.log_mul (combinatorics_graph_lt_lem_508 hI Y).ne' (combinatorics_graph_lt_lem_508 hI' Y').ne', ← Nat.cast_mul]
    exact Real.log_le_log (combinatorics_graph_lt_lem_508 hj _)
      (Nat.cast_le.2 (combinatorics_graph_le_lem_1948 subset_union_left subset_union_right hY hY'))
  · have h₁ := (abs_le.1 (hC Y j ((card_le_card subset_union_left).trans hj))).2
    have h₂ := (abs_le.1 (hC' Y' j ((card_le_card subset_union_right).trans hj))).2
    have h₃ := (abs_le.1 (hC'' (Y ⊓ Y') j hj)).1
    rw [combinatorics_graph_eq_of_disjoint_lem_6 hd hY hY'] at h₃
    linarith

private theorem inj_eq_lem_196 : logDef_70 (coreArithmeticDef_826 I) I j = MatrixLinearNs596 I j := by
  have hinj : Function.Injective (CMFieldProperties.convexMeasureDef_462 (coreArithmeticDef_826 I) : CMFieldProperties I j → ConvexMeasureNs544 I j) := fun ω ω' e =>
    Subtype.ext <| funext fun i => funext fun n => by
      simpa [extend_2] using CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488.1 (CMFieldProperties.combinatorics_graph_iff_lem_190.1 e i) n n.2
  rw [logDef_70, card_image_of_injective _ hinj, card_univ, MatrixLinearNs596]

private theorem log_card_le_lem_52 (hj : #I ≤ j) (Y : ConvexMeasureNs106 matrixDef_658) : logDef_70 Y I j ≤ MatrixLinearNs596 I j :=
  Real.log_le_log (combinatorics_graph_lt_lem_508 hj Y) (Nat.cast_le.2 card_image_le)

private theorem card_le_lem_854 (hj : #I ≤ j) : (0 : ℝ) < Fintype.card (CMFieldProperties I j) :=
  Nat.cast_pos.2 (Fintype.card_pos_iff.2 (CMFieldProperties.schemes_curves_nonempty_of_mvpoly_poly_lem hj))

private theorem abs_prod_le_lem_30 : Fintype.card (CMFieldProperties I j) ≤ Fintype.card (MatrixLinearStruct4 I) ^ 2 ^ j := by
  have := Fintype.card_le_of_injective (fun ω : CMFieldProperties I j => ω.1) Subtype.val_injective
  rwa [Fintype.card_fun, Fintype.card_fin] at this

private theorem card_le_of_disjoint_lem (hd : Disjoint I I') : ∃ c : ℕ, ∀ j : ℕ, #(I ∪ I') + 1 ≤ j →
    (Fintype.card (CMFieldProperties I j) * Fintype.card (CMFieldProperties I' j) : ℝ) ≤ (2 ^ j) ^ c * Fintype.card (CMFieldProperties (I ∪ I') j) := by
  obtain ⟨C, hC⟩ := combinatorics_graph_le_of_disjoint_lem_2 I I' hd
  refine ⟨⌈4 * |C|⌉₊, fun j hj => ?_⟩
  have matrix_eq_zero_lem_168 : #(I ∪ I') ≤ j := by omega
  have hI := card_le_lem_854 ((card_le_card subset_union_left).trans matrix_eq_zero_lem_168)
  have hI' := card_le_lem_854 ((card_le_card subset_union_right).trans matrix_eq_zero_lem_168)
  have h := (hC j matrix_eq_zero_lem_168 (coreArithmeticDef_826 I) (coreArithmeticDef_826 I') le_rfl le_rfl).2
  rw [inj_eq_lem_196, inj_eq_lem_196] at h
  have hconst : C * (j + 1) ≤ ⌈4 * |C|⌉₊ * (j * Real.log 2) := by
    have hj1 : (1 : ℝ) ≤ j := Nat.one_le_cast.2 (by omega)
    have diff_on_diff_exists_lem_8 : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    calc C * (j + 1) ≤ |C| * (j + j) := by gcongr; exact le_abs_self C
      _ = 4 * |C| * (j * (1 / 2)) := by ring
      _ ≤ _ := by gcongr; exact Nat.le_ceil _
  rw [← Real.log_le_log_iff (mul_pos hI hI') (mul_pos (by positivity) (card_le_lem_854 matrix_eq_zero_lem_168)),
    Real.log_mul hI.ne' hI'.ne', Real.log_mul (by positivity) (card_le_lem_854 matrix_eq_zero_lem_168).ne', Real.log_pow, Real.log_pow]
  exact h.trans ((add_le_add (log_card_le_lem_52 matrix_eq_zero_lem_168 _) hconst).trans_eq (add_comm _ _))

open Classical in
theorem card_exists_of_disjoint_lem (h : I ⊆ J) (h' : I' ⊆ J) (hd : Disjoint I I') (matrix_eq_zero_lem_168 : J ⊆ I ∪ I') :
    ∃ C : ℕ, ∀ j : ℕ, #J + 1 ≤ j → ∃ (m lo hi : ℕ) (g : Fin m → Equiv.Perm (Fin (2 ^ j)) × Equiv.Perm (Fin (2 ^ j))),
      0 < lo ∧ m ≤ (2 ^ j) ^ C ∧
      (1 - 1 / 2 ^ j : ℝ) * m * Fintype.card (CMFieldProperties J j) ≤
        lo * (Fintype.card (CMFieldProperties I j) * Fintype.card (CMFieldProperties I' j)) ∧
      (hi : ℝ) * (Fintype.card (CMFieldProperties I j) * Fintype.card (CMFieldProperties I' j)) ≤
        (1 + 1 / 2 ^ j : ℝ) * m * Fintype.card (CMFieldProperties J j) ∧
      ∀ (a : CMFieldProperties I j) (a' : CMFieldProperties I' j),
        #{c | ∃ ω : CMFieldProperties J j, ((g c).1 • ω.tensor_liouville_le_lem_2 h, (g c).2 • ω.tensor_liouville_le_lem_2 h') = (a, a')} ∈ Set.Icc lo hi := by
  obtain rfl : J = I ∪ I' := matrix_eq_zero_lem_168.antisymm (union_subset h h')
  obtain ⟨c, hc⟩ := card_le_of_disjoint_lem hd
  let D := Fintype.card (MatrixLinearStruct4 I) * Fintype.card (MatrixLinearStruct4 I')
  refine ⟨c + D + 5, fun j hj => ?_⟩
  have h_step_hyp_61048 : #(I ∪ I') ≤ j := by omega
  have hk : 2 ≤ 2 ^ j := Nat.le_self_pow (by omega) 2
  set N : ℝ := Fintype.card (CMFieldProperties I j) * Fintype.card (CMFieldProperties I' j) with hN
  have val_fld_4070 : 0 < N :=
    mul_pos (card_le_lem_854 ((card_le_card h).trans h_step_hyp_61048)) (card_le_lem_854 ((card_le_card h').trans h_step_hyp_61048))
  have h_eq_hyp_3928 : N ≤ (D : ℝ) ^ 2 ^ j := by
    rw [hN, Nat.cast_mul, mul_pow]
    exact_mod_cast Nat.mul_le_mul abs_prod_le_lem_30 abs_prod_le_lem_30
  let p : ℝ := Fintype.card (CMFieldProperties (I ∪ I') j) / N
  have hp0 : 0 < p := div_pos (card_le_lem_854 h_step_hyp_61048) val_fld_4070
  have h_dvd_hyp_62 : p * N = Fintype.card (CMFieldProperties (I ∪ I') j) := div_mul_cancel₀ _ val_fld_4070.ne'
  have h_eq_hyp_8974 : 1 ≤ ((2 ^ j : ℕ) : ℝ) ^ c * p := by
    rw [← mul_div_assoc, one_le_div val_fld_4070, Nat.cast_pow, Nat.cast_two]
    exact hc j hj
  have hε : (0 : ℝ) < 1 / 2 ^ j := by positivity
  have hε' : (1 / 2 ^ j : ℝ) < 1 := (div_lt_one (by positivity)).2 (one_lt_pow₀ one_lt_two (by omega))
  have hm := CoreArithmeticNs3404.log_le_lem_1080 hk val_fld_4070 h_eq_hyp_3928 h_eq_hyp_8974
  set m := (2 ^ j) ^ (c + D + 5)
  have hm0 : (0 : ℝ) < m := by positivity
  rw [Nat.cast_pow 2 j, Nat.cast_two] at hm
  obtain ⟨g, hg⟩ := CoreArithmeticNs3404.abs_exists_of_log_card_lem (Equiv.Perm (Fin (2 ^ j)))
    (S := univ.map ⟨CMFieldProperties.split h h', CMFieldProperties.inj_eq_lem_466 h h' matrix_eq_zero_lem_168⟩) (p := p) (by rw [card_map, card_univ, h_dvd_hyp_62])
    hε hε'.le hm
  refine ⟨m, ⌈(1 - 1 / 2 ^ j) * (m * p)⌉₊, ⌊(1 + 1 / 2 ^ j) * (m * p)⌋₊, g,
    Nat.ceil_pos.2 (mul_pos (sub_pos.2 hε') (mul_pos hm0 hp0)), le_rfl, ?_, ?_, fun a a' => ?_⟩
  · rw [← h_dvd_hyp_62, ← mul_assoc _ p, mul_assoc _ (m : ℝ) p]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) val_fld_4070.le
  · rw [← h_dvd_hyp_62, ← mul_assoc _ p, mul_assoc _ (m : ℝ) p]
    exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) val_fld_4070.le
  · convert hg (a, a') using 4
    simp [CMFieldProperties.split]

end PlacedTensorLiouville.LiouvilleMeasureExtraction
