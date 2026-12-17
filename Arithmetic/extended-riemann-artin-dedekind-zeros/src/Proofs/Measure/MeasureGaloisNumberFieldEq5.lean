module

public import Proofs.Measure.MeasureGaloisNumberField221
public import Proofs.Measure.MeasureGaloisNumberFieldEq95
public import Proofs.Measure.MeasureGaloisNumberFieldLe39
public import Proofs.Measure.MeasureGaloisNumberFieldExists18

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs3204.AuxNs6324
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem dist_eq_lem_153 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] (x : X) :
    aux_sym_2804 x = dist x 0 := by
  have h := dist_eq_lem_127 (0 : X) x
  rw [aux_sym_3680] at h
  rw [← h, dist_comm]

private theorem aux_le_lem_2197 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] (x y : X) :
    aux_sym_2804 (x ⊞₂ y) ≤ aux_sym_2804 x + aux_sym_2804 y := by
  have h := dist_lem_19 x y (0 : X) 0
  rw [aux_sym_4274] at h
  simpa only [dist_eq_lem_153] using h

private theorem eq_zero_of_finset_lem_19 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {ι : Type} (s : Finset ι) :
    aux_sym_4518 s (fun _ => (0 : X)) = 0 := by
  unfold aux_sym_4518
  generalize s.toList = l
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons, List.foldr_cons, ih, aux_sym_4274]

private theorem sum_le_of_finset_lem_38 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {ι : Type}
    (s : Finset ι) (u : ι → X) : aux_sym_2804 (aux_sym_4518 s u) ≤ ∑ i ∈ s, aux_sym_2804 (u i) := by
  have h := dist_sum_le_of_finset_lem_2 s u (fun _ => (0 : X))
  rw [eq_zero_of_finset_lem_19] at h
  simpa only [dist_eq_lem_153] using h

theorem aux_le_lem_6440 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs6642, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ X₀ : aux_sym_1797 → aux_sym_8728 E.w.D F.q, AuxNs2909 (fun ω => (X₀ ω, fun k => F.aux_sym_2741 k ω)) →
      aux_sym_2804 (auxDef_1587 F X₀) ≤ 2 * E.Z ^ κ * E.sc.T := by
  intro κ
  obtain ⟨c₁, hc₁⟩ := AuxNs6324.aux_lem_3488 (L := L)
  obtain ⟨c₂, hc₂⟩ := aux_sym_10207.AuxNs3964.log_nnreal_le_lem_2 (L := L) κ
  refine ⟨c₁ + c₂, ?_⟩
  intro E hE F hM X₀ hU
  classical
  have hq₁ : aux_sym_10207.aux_sym_7570 E.w E.sc F.m F.q₁ := hc₁ E (hE.mono (by omega)) F
  have h_step_36059 : AuxNs2909 X₀ := aux_sym_1069.aux_sym_9113 (E := X₀) (E' := fun ω k => F.aux_sym_2741 k ω) hU
  have hXs : AuxNs2909 (fun ω k => F.aux_sym_2741 k ω) := aux_sym_1069.aux_sym_10511 (E := X₀) (E' := fun ω k => F.aux_sym_2741 k ω) hU
  have h_step_6856 : ∀ k, AuxNs2909 (F.aux_sym_2741 k) := ((aux_iff_lem_1763 (E := F.aux_sym_2741)).mp hXs).1
  have hM1 : (1 : ℝ) ≤ F.M := by exact_mod_cast F.aux_sym_4649
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z ^ κ := hM1.trans hM
  have hrd : ∀ (q : ℕ) [NeZero q] (X : aux_sym_1797 → aux_sym_8728 E.w.D q), aux_sym_10207.aux_sym_7570 E.w E.sc F.m q → AuxNs2909 X →
      aux_sym_2804 (E.ℛ.aux_sym_3555 F.y q X) ≤ E.sc.T := by
    intro q _ X hq hX
    have h := hc₂ E (hE.mono (by omega)) (ν := Unit) (μ := Empty) F.m (fun _ => F.y) (fun _ => q)
      (fun _ => X) (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun j => j.elim)
      (by simpa using aux_sym_1266) (by simpa using zero_le_one.trans aux_sym_1266)
      (fun _ => ⟨F.fld_1701, F.m_le_n, F.fld_90, AuxNs6324.aux_sym_2173 F, hq⟩)
      (fun _ => hX) (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
    have h' : E.AuxNs458 (E.ℛ.aux_sym_3555 F.y q X) := by
      simpa [aux_sym_4518] using h
    exact h'.1.2
  have hy₀ : aux_sym_2804 (E.ℛ.aux_sym_3555 F.y F.q X₀) ≤ E.sc.T := hrd F.q X₀ F.adm h_step_36059
  have aux_sym_3988 : aux_sym_2804 F.aux_sym_7479 ≤ F.M * E.sc.T := by
    show aux_sym_2804 (aux_sym_4518 Finset.univ fun k => E.ℛ.aux_sym_3555 F.y F.q₁ (F.aux_sym_2741 k)) ≤ F.M * E.sc.T
    refine (sum_le_of_finset_lem_38 _ _).trans ?_
    calc ∑ k : Fin F.M, aux_sym_2804 (E.ℛ.aux_sym_3555 F.y F.q₁ (F.aux_sym_2741 k)) ≤ ∑ _k : Fin F.M, E.sc.T :=
          Finset.sum_le_sum fun k _ => hrd F.q₁ (F.aux_sym_2741 k) hq₁ (h_step_6856 k)
      _ = F.M * E.sc.T := by simp
  have aux_sym_4786 : 0 ≤ E.sc.T :=
    (show 0 ≤ aux_sym_2804 (E.ℛ.aux_sym_3555 F.y F.q X₀) by rw [dist_eq_lem_153]; exact dist_nonneg).trans hy₀
  calc aux_sym_2804 (auxDef_1587 F X₀) ≤ aux_sym_2804 (E.ℛ.aux_sym_3555 F.y F.q X₀) + aux_sym_2804 F.aux_sym_7479 := aux_le_lem_2197 _ _
    _ ≤ E.sc.T + F.M * E.sc.T := add_le_add hy₀ aux_sym_3988
    _ = (F.M + 1) * E.sc.T := by ring
    _ ≤ 2 * E.Z ^ κ * E.sc.T := mul_le_mul_of_nonneg_right (by linarith) aux_sym_4786

end aux_sym_10207.AuxNs3964.AuxNs3204.AuxNs6324

end
