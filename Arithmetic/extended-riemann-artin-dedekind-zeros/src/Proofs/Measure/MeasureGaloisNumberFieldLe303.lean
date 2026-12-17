module

public import Proofs.Measure.MeasureGaloisNumberField204
public import Proofs.Measure.MeasureGaloisNumberField95
import Proofs.Measure.MeasureFinsetCard2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs1799
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.AuxNs3964

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem dist_sum_le_of_finset_lem_6 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (aux_sym_4518 s u) (aux_sym_4518 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold aux_sym_4518
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_lem_19 _ _ _ _).trans (add_le_add le_rfl ih)

theorem dist_card_le_lem_8 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m r : ℕ) (a : ν → aux_sym_4209 L) (q q' : ν → ℕ)
      [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i))
      (X' : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q' i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ →
      (∀ i, E.AuxNs2627 m (a i) (q i)) → (∀ i, E.AuxNs2627 m (a i) (q' i)) → (∀ i, E.AuxNs2658 m r (E.Z ^ k')⁻¹ (a i)) →
      (∀ i, E.AuxNs421 m r (q i)) → (∀ i, E.AuxNs421 m r (q' i)) → E.auxDef_4480 X → E.auxDef_4480 X' →
      (∀ i, aux_sym_297 (fun o => E.aux_sym_81 r (X i) o ≠ E.aux_sym_81 r (X' i) o) ≤ E.sc.τ / 8) →
      dist (E.S.aux_sym_27 (E.finsetDef_88 a q X)) (E.S.aux_sym_27 (E.finsetDef_88 a q' X')) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₀, hc₀⟩ := dist_finset_le_lem_15 (L := L) κ (k + 2)
  refine ⟨κ + k + 2, c₀, ?_⟩
  intro E hE ν _ _ m r a q q' _ _ X X' hν h_step_34073 h_step_9430 h_step_31698 h_step_51285 h_step_41836 aux_sym_5952 hJ' hpr
  have h_step_13827 : 0 < E.Z := lt_of_lt_of_le (by norm_num) E.aux_sym_5516
  have h1 := hc₀ E hE m a q X hν h_step_34073 aux_sym_5952
  have h2 := hc₀ E hE m a q' X' hν h_step_9430 hJ'
  have hU : ∀ i, AuxNs2909 (X i) := ((aux_sym_4249.aux_sym_1256.aux_iff_lem_1763 (E := X)).mp aux_sym_5952).1
  have hU' : ∀ i, AuxNs2909 (X' i) := ((aux_sym_4249.aux_sym_1256.aux_iff_lem_1763 (E := X')).mp hJ').1
  have hmid : dist (aux_sym_4518 Finset.univ fun i => E.aux_sym_74 (a i) (q i) (X i))
      (aux_sym_4518 Finset.univ fun i => E.aux_sym_74 (a i) (q' i) (X' i)) ≤
        (Fintype.card ν : ℝ) * (E.Z ^ (κ + k + 2))⁻¹ := by
    refine (dist_sum_le_of_finset_lem_6 _ _ _).trans ?_
    calc ∑ i, dist (E.aux_sym_74 (a i) (q i) (X i)) (E.aux_sym_74 (a i) (q' i) (X' i))
        ≤ ∑ _i : ν, (E.Z ^ (κ + k + 2))⁻¹ :=
          Finset.sum_le_sum fun i _ =>
            h_step_31698 i (q i) (q' i) (X i) (X' i) (h_step_51285 i) (h_step_41836 i) (hU i) (hU' i) (hpr i)
      _ = (Fintype.card ν : ℝ) * (E.Z ^ (κ + k + 2))⁻¹ := by simp
  set t : ℝ := (E.Z ^ k)⁻¹ with ht
  have aux_sym_9449 : 0 ≤ t := by positivity
  have aux_sym_969 : (E.Z ^ (k + 2))⁻¹ = t * (E.Z ^ 2)⁻¹ := by rw [ht, pow_add, mul_inv]
  have h_step_3248 : (E.Z ^ (κ + k + 2))⁻¹ = (E.Z ^ κ)⁻¹ * (E.Z ^ (k + 2))⁻¹ := by
    rw [show κ + k + 2 = κ + (k + 2) by ring, pow_add, mul_inv]
  have hcard : (Fintype.card ν : ℝ) * (E.Z ^ κ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]
    exact (div_le_one (pow_pos h_step_13827 κ)).mpr hν
  have h_step_34970 : (Fintype.card ν : ℝ) * (E.Z ^ (κ + k + 2))⁻¹ ≤ (E.Z ^ (k + 2))⁻¹ := by
    rw [h_step_3248, ← mul_assoc]
    calc (Fintype.card ν : ℝ) * (E.Z ^ κ)⁻¹ * (E.Z ^ (k + 2))⁻¹ ≤ 1 * (E.Z ^ (k + 2))⁻¹ :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (E.Z ^ (k + 2))⁻¹ := one_mul _
  have hZ2 : 3 * (E.Z ^ 2)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    nlinarith [E.aux_sym_5516]
  have key : 3 * (E.Z ^ (k + 2))⁻¹ ≤ t := by
    rw [aux_sym_969]
    calc 3 * (t * (E.Z ^ 2)⁻¹) = t * (3 * (E.Z ^ 2)⁻¹) := by ring
      _ ≤ t * 1 := mul_le_mul_of_nonneg_left hZ2 aux_sym_9449
      _ = t := mul_one t
  rw [dist_comm] at h2
  calc dist (E.S.aux_sym_27 (E.finsetDef_88 a q X)) (E.S.aux_sym_27 (E.finsetDef_88 a q' X'))
      ≤ dist (E.S.aux_sym_27 (E.finsetDef_88 a q X)) (aux_sym_4518 Finset.univ fun i => E.aux_sym_74 (a i) (q i) (X i)) +
          dist (aux_sym_4518 Finset.univ fun i => E.aux_sym_74 (a i) (q i) (X i))
            (aux_sym_4518 Finset.univ fun i => E.aux_sym_74 (a i) (q' i) (X' i)) +
          dist (aux_sym_4518 Finset.univ fun i => E.aux_sym_74 (a i) (q' i) (X' i)) (E.S.aux_sym_27 (E.finsetDef_88 a q' X')) :=
        dist_triangle4 _ _ _ _
    _ ≤ (E.Z ^ (k + 2))⁻¹ + (E.Z ^ (k + 2))⁻¹ + (E.Z ^ (k + 2))⁻¹ := by
        gcongr
        exact hmid.trans h_step_34970
    _ = 3 * (E.Z ^ (k + 2))⁻¹ := by ring
    _ ≤ t := key

end aux_sym_10207.AuxNs1799

end
