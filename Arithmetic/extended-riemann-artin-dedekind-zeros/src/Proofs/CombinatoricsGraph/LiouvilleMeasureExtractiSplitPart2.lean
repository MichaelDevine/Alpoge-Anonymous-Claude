module

public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiMatrixLinearStruct4Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleCombinatoricsGraphEqPart2
import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraphIffPart2
import Proofs.CoreArithmetic.CoreArithmeticNs3404CardProdLePart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
variable {I I' J : Finset matrixDef_658} {j : ℕ}

def CMFieldProperties.split (h : I ⊆ J) (h' : I' ⊆ J) (ω : CMFieldProperties J j) : CMFieldProperties I j × CMFieldProperties I' j :=
  (ω.tensor_liouville_le_lem_2 h, ω.tensor_liouville_le_lem_2 h')

theorem CMFieldProperties.inj_eq_lem_466 (h : I ⊆ J) (h' : I' ⊆ J) (matrix_eq_zero_lem_168 : J ⊆ I ∪ I') :
    Function.Injective (CMFieldProperties.split h h' : CMFieldProperties J j → _) := by
  intro ω ω' e
  simp only [CMFieldProperties.split, Prod.mk.injEq] at e
  refine Subtype.ext (funext fun i => funext fun n => ?_)
  rcases mem_union.1 (matrix_eq_zero_lem_168 n.2) with hn | hn
  exacts [congrArg (·.1 i ⟨n, hn⟩) e.1, congrArg (·.1 i ⟨n, hn⟩) e.2]

private theorem CMFieldProperties.combinatorics_graph_iff_lem_190 {Y : ConvexMeasureNs106 matrixDef_658} {ω ω' : CMFieldProperties I j} :
    ω.convexMeasureDef_462 Y = ω'.convexMeasureDef_462 Y ↔ ∀ i, Y (extend_2 I (ω.1 i)) (extend_2 I (ω'.1 i)) := by
  simp only [funext_iff, CMFieldProperties.convexMeasureDef_462, IsSubmoduleIffPred, Finset.ext_iff, mem_filter, mem_univ, true_and]
  exact forall_congr' fun i => ⟨fun e => (e _).2 (Y.refl' _),
    fun e _ => ⟨Y.trans' (Y.symm' e), Y.trans' e⟩⟩

theorem CMFieldProperties.combinatorics_graph_iff_lem_230 (h : I ⊆ J) (h' : I' ⊆ J) {Y Y' : ConvexMeasureNs106 matrixDef_658} (hY : Y.ArtinGaloisNs2186 I) (hY' : Y'.ArtinGaloisNs2186 I')
    (ω ω' : CMFieldProperties J j) :
    ω.convexMeasureDef_462 (Y ⊓ Y') = ω'.convexMeasureDef_462 (Y ⊓ Y') ↔
      (ω.tensor_liouville_le_lem_2 h).convexMeasureDef_462 Y = (ω'.tensor_liouville_le_lem_2 h).convexMeasureDef_462 Y ∧ (ω.tensor_liouville_le_lem_2 h').convexMeasureDef_462 Y' = (ω'.tensor_liouville_le_lem_2 h').convexMeasureDef_462 Y' := by
  rw [← CMFieldProperties.combinatorics_graph_iff_lem_150 h hY, ← CMFieldProperties.combinatorics_graph_iff_lem_150 h' hY']
  simp only [CMFieldProperties.combinatorics_graph_iff_lem_190, ← forall_and]
  exact forall_congr' fun _ => Setoid.inf_iff_and

private theorem combinatorics_graph_le_lem_1948 (h : I ⊆ J) (h' : I' ⊆ J) {Y Y' : ConvexMeasureNs106 matrixDef_658} (hY : Y.ArtinGaloisNs2186 I)
    (hY' : Y'.ArtinGaloisNs2186 I') :
    #(univ.image (CMFieldProperties.convexMeasureDef_462 (Y ⊓ Y') : CMFieldProperties J j → ConvexMeasureNs544 J j)) ≤
      #(univ.image (CMFieldProperties.convexMeasureDef_462 Y : CMFieldProperties I j → ConvexMeasureNs544 I j)) *
        #(univ.image (CMFieldProperties.convexMeasureDef_462 Y' : CMFieldProperties I' j → ConvexMeasureNs544 I' j)) := by
  let P := fun ω : CMFieldProperties J j => ((ω.tensor_liouville_le_lem_2 h).convexMeasureDef_462 Y, (ω.tensor_liouville_le_lem_2 h').convexMeasureDef_462 Y')
  have hP : Function.FactorsThrough (CMFieldProperties.convexMeasureDef_462 (Y ⊓ Y')) P :=
    fun ⦃_ _⦄ e => (CMFieldProperties.combinatorics_graph_iff_lem_230 h h' hY hY' _ _).2 (Prod.ext_iff.1 e)
  rw [← card_product]
  refine card_le_card_of_surjOn (Function.extend P (CMFieldProperties.convexMeasureDef_462 (Y ⊓ Y')) fun _ _ => ∅) ?_
  intro x hx
  obtain ⟨ω, -, rfl⟩ := mem_image.1 (mem_coe.1 hx)
  exact ⟨P ω, by simp [P], hP.extend_apply _ ω⟩

private theorem combinatorics_graph_lt_lem_508 (hj : #I ≤ j) (Y : ConvexMeasureNs106 matrixDef_658) :
    (0 : ℝ) < #(univ.image (CMFieldProperties.convexMeasureDef_462 Y : CMFieldProperties I j → ConvexMeasureNs544 I j)) := by
  obtain ⟨ω⟩ := CMFieldProperties.schemes_curves_nonempty_of_mvpoly_poly_lem hj
  exact_mod_cast card_pos.2 ⟨_, mem_image_of_mem _ (mem_univ ω)⟩

theorem combinatorics_graph_le_of_disjoint_lem_2 (I I' : Finset matrixDef_658) (hd : Disjoint I I') :
    ∃ C : ℝ, ∀ (j : ℕ), #(I ∪ I') ≤ j →
    ∀ Y Y' : ConvexMeasureNs106 matrixDef_658, Y.ArtinGaloisNs2186 I → Y'.ArtinGaloisNs2186 I' →
      logDef_70 (Y ⊓ Y') (I ∪ I') j ≤ logDef_70 Y I j + logDef_70 Y' I' j ∧
      logDef_70 Y I j + logDef_70 Y' I' j ≤ logDef_70 (Y ⊓ Y') (I ∪ I') j + C * (j + 1) := by
  obtain ⟨C₁, h₁⟩ := abs_le_lem_2136 I
  obtain ⟨C₂, h₂⟩ := abs_le_lem_2136 I'
  obtain ⟨C₃, h₃⟩ := abs_le_lem_2136 (I ∪ I')
  refine ⟨C₁ + C₂ + C₃, fun j matrix_eq_zero_lem_168 Y Y' hY hY' => ?_⟩
  have hI := (card_le_card subset_union_left).trans matrix_eq_zero_lem_168
  have hI' := (card_le_card subset_union_right).trans matrix_eq_zero_lem_168
  refine ⟨?_, ?_⟩
  · have := combinatorics_graph_le_lem_1948 (j := j) subset_union_left subset_union_right hY hY'
    unfold logDef_70
    rw [← Real.log_mul (combinatorics_graph_lt_lem_508 hI Y).ne' (combinatorics_graph_lt_lem_508 hI' Y').ne']
    exact Real.log_le_log (combinatorics_graph_lt_lem_508 matrix_eq_zero_lem_168 _) (by exact_mod_cast this)
  · obtain ⟨-, b₁⟩ := abs_le.1 (h₁ Y j hI)
    obtain ⟨-, b₂⟩ := abs_le.1 (h₂ Y' j hI')
    obtain ⟨a₃, -⟩ := abs_le.1 (h₃ (Y ⊓ Y') j matrix_eq_zero_lem_168)
    rw [combinatorics_graph_eq_of_disjoint_lem_6 hd hY hY', mul_add] at a₃
    linarith

private theorem inj_eq_lem_196 : logDef_70 (coreArithmeticDef_826 I) I j = MatrixLinearNs596 I j := by
  have inj : Function.Injective (CMFieldProperties.convexMeasureDef_462 (coreArithmeticDef_826 I) : CMFieldProperties I j → ConvexMeasureNs544 I j) := by
    refine fun ω ω' e => Subtype.ext (funext fun i => funext fun n => ?_)
    have e' : (fun n : I => extend_2 I (ω.1 i) n) = fun n : I => extend_2 I (ω'.1 i) n :=
      CMFieldProperties.combinatorics_graph_iff_lem_190.1 e i
    simpa [extend_2] using congrFun e' n
  rw [logDef_70, MatrixLinearNs596, card_image_of_injective _ inj, card_univ]

private theorem log_card_le_lem_52 (hj : #I ≤ j) (Y : ConvexMeasureNs106 matrixDef_658) : logDef_70 Y I j ≤ MatrixLinearNs596 I j :=
  Real.log_le_log (combinatorics_graph_lt_lem_508 hj Y) (by exact_mod_cast card_image_le.trans_eq card_univ)

private theorem card_le_lem_854 (hj : #I ≤ j) : (0 : ℝ) < Fintype.card (CMFieldProperties I j) := by
  have := CMFieldProperties.schemes_curves_nonempty_of_mvpoly_poly_lem hj
  exact_mod_cast Fintype.card_pos

private theorem abs_prod_le_lem_30 : Fintype.card (CMFieldProperties I j) ≤ Fintype.card (MatrixLinearStruct4 I) ^ 2 ^ j := by
  have := Fintype.card_le_of_injective (fun ω : CMFieldProperties I j => ω.1) Subtype.val_injective
  rwa [Fintype.card_fun, Fintype.card_fin] at this

private theorem card_le_of_disjoint_lem (hd : Disjoint I I') :
    ∃ c : ℕ, ∀ j : ℕ, #(I ∪ I') + 1 ≤ j →
    (Fintype.card (CMFieldProperties I j) * Fintype.card (CMFieldProperties I' j) : ℝ) ≤
      (2 ^ j) ^ c * Fintype.card (CMFieldProperties (I ∪ I') j) := by
  obtain ⟨C, hC⟩ := combinatorics_graph_le_of_disjoint_lem_2 I I' hd
  refine ⟨⌈4 * |C|⌉₊, fun j hj => ?_⟩
  have matrix_eq_zero_lem_168 : #(I ∪ I') ≤ j := by omega
  have hI := (card_le_card subset_union_left).trans matrix_eq_zero_lem_168
  have hI' := (card_le_card subset_union_right).trans matrix_eq_zero_lem_168
  have key := (hC j matrix_eq_zero_lem_168 (coreArithmeticDef_826 I) (coreArithmeticDef_826 I') le_rfl le_rfl).2
  rw [inj_eq_lem_196, inj_eq_lem_196] at key
  have hle := log_card_le_lem_52 matrix_eq_zero_lem_168 (coreArithmeticDef_826 I ⊓ coreArithmeticDef_826 I')
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have h_mem_hyp_1386 : C * (j + 1) ≤ ⌈4 * |C|⌉₊ * j * Real.log 2 := by
    have hX : (j + 1 : ℝ) ≤ 4 * (j * Real.log 2) := by nlinarith [Real.log_two_gt_d9]
    linarith [mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity : (0 : ℝ) ≤ j + 1),
      mul_le_mul_of_nonneg_left hX (abs_nonneg C),
      mul_le_mul_of_nonneg_right (Nat.le_ceil (4 * |C|)) (by positivity : (0 : ℝ) ≤ j * Real.log 2)]
  have hW := card_le_lem_854 matrix_eq_zero_lem_168
  rw [← Real.log_le_log_iff (mul_pos (card_le_lem_854 hI) (card_le_lem_854 hI')) (by positivity),
    Real.log_mul (card_le_lem_854 hI).ne' (card_le_lem_854 hI').ne',
    Real.log_mul (by positivity) hW.ne', Real.log_pow, Real.log_pow]
  unfold MatrixLinearNs596 at key hle
  linarith

open Classical in
theorem card_exists_of_disjoint_lem (h : I ⊆ J) (h' : I' ⊆ J) (hd : Disjoint I I') (matrix_eq_zero_lem_168 : J ⊆ I ∪ I') :
    ∃ C : ℕ, ∀ j : ℕ, #J + 1 ≤ j →
      ∃ (m lo hi : ℕ) (g : Fin m → Equiv.Perm (Fin (2 ^ j)) × Equiv.Perm (Fin (2 ^ j))),
      0 < lo ∧ m ≤ (2 ^ j) ^ C ∧
      (1 - 1 / 2 ^ j : ℝ) * m * Fintype.card (CMFieldProperties J j) ≤
        lo * (Fintype.card (CMFieldProperties I j) * Fintype.card (CMFieldProperties I' j)) ∧
      (hi : ℝ) * (Fintype.card (CMFieldProperties I j) * Fintype.card (CMFieldProperties I' j)) ≤
        (1 + 1 / 2 ^ j : ℝ) * m * Fintype.card (CMFieldProperties J j) ∧
      ∀ (a : CMFieldProperties I j) (a' : CMFieldProperties I' j),
        #{c | ∃ ω : CMFieldProperties J j, ((g c).1 • ω.tensor_liouville_le_lem_2 h, (g c).2 • ω.tensor_liouville_le_lem_2 h') = (a, a')} ∈
          Set.Icc lo hi := by
  obtain rfl : J = I ∪ I' := Subset.antisymm matrix_eq_zero_lem_168 (union_subset h h')
  obtain ⟨c, hc⟩ := card_le_of_disjoint_lem hd
  set D := Fintype.card (MatrixLinearStruct4 I) * Fintype.card (MatrixLinearStruct4 I')
  refine ⟨c + D + 5, fun j hj => ?_⟩
  have h_step_hyp_61048 : #(I ∪ I') ≤ j := by omega
  have hI := (card_le_card subset_union_left).trans h_step_hyp_61048
  have hI' := (card_le_card subset_union_right).trans h_step_hyp_61048
  have hW := card_le_lem_854 h_step_hyp_61048
  set N : ℝ := Fintype.card (CMFieldProperties I j) * Fintype.card (CMFieldProperties I' j)
  have hN : 0 < N := mul_pos (card_le_lem_854 hI) (card_le_lem_854 hI')
  set p : ℝ := Fintype.card (CMFieldProperties (I ∪ I') j) / N
  have h_dvd_hyp_62 : p * N = Fintype.card (CMFieldProperties (I ∪ I') j) := div_mul_cancel₀ _ hN.ne'
  have hp0 : 0 < p := div_pos hW hN
  have hk : 2 ≤ 2 ^ j := Nat.le_self_pow (by omega) 2
  have hε : (1 : ℝ) / 2 ^ j < 1 :=
    (div_lt_one (by positivity)).2 (one_lt_pow₀ one_lt_two (by omega))
  have h_eq_hyp_3928 : N ≤ (D : ℝ) ^ 2 ^ j := by
    simp only [N]
    exact_mod_cast (Nat.mul_le_mul (abs_prod_le_lem_30 (I := I) (j := j))
      (abs_prod_le_lem_30 (I := I') (j := j))).trans_eq (mul_pow _ _ _).symm
  have hp : 1 ≤ ((2 ^ j : ℕ) : ℝ) ^ c * p := by
    rw [← mul_div_assoc, le_div_iff₀ hN, one_mul]; push_cast; exact hc j (by omega)
  have hm := CoreArithmeticNs3404.log_le_lem_1080 hk hN h_eq_hyp_3928 hp
  push_cast at hm
  obtain ⟨g, hg⟩ := CoreArithmeticNs3404.abs_exists_of_log_card_lem (Equiv.Perm (Fin (2 ^ j)))
    (S := univ.map ⟨CMFieldProperties.split h h', CMFieldProperties.inj_eq_lem_466 h h' matrix_eq_zero_lem_168⟩) (p := p) (ε := 1 / 2 ^ j)
    (by rw [card_map, card_univ]; exact h_dvd_hyp_62) (by positivity) hε.le
    (m := (2 ^ j) ^ (c + D + 5)) (by push_cast; exact hm)
  set q : ℝ := ((2 ^ j) ^ (c + D + 5) : ℕ) * p with hq
  have polynomial_rings_eq_lem_1442 : 0 < q := mul_pos (by positivity) hp0
  refine ⟨_, ⌈(1 - 1 / 2 ^ j) * q⌉₊, ⌊(1 + 1 / 2 ^ j) * q⌋₊, g,
    Nat.ceil_pos.2 (mul_pos (by linarith) polynomial_rings_eq_lem_1442), le_rfl, ?_, ?_, fun a a' => ?_⟩
  · calc _ = (1 - 1 / 2 ^ j) * q * N := by rw [hq, ← h_dvd_hyp_62]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hN.le
  · calc _ ≤ (1 + 1 / 2 ^ j) * q * N :=
          mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg (by positivity) polynomial_rings_eq_lem_1442.le)) hN.le
      _ = _ := by rw [hq, ← h_dvd_hyp_62]; ring
  · simpa [CMFieldProperties.split] using hg (a, a')

end PlacedTensorLiouville.LiouvilleMeasureExtraction
