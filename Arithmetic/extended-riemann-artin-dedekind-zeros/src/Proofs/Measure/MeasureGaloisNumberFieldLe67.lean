module
public import Proofs.Measure.MeasureGaloisNumberFieldEq17
public import Proofs.Measure.MeasureGaloisNumberField8
public import Proofs.Measure.MeasureGaloisNumberField169
public import Proofs.Measure.MeasureGaloisNumberFieldLe202
public import Proofs.Measure.MeasureGaloisNumberField189

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs2255.MeasureGaloisNs171
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_1798 {E : AuxNs3964 L} (x y : E.w.W.M.F) : aux_sym_2804 (x ⊞₂ y) ≤ aux_sym_2804 x + aux_sym_2804 y := by
  have h1 : dist (x ⊞₂ y) x = aux_sym_2804 y := by
    rw [dist_comm]
    exact aux_sym_10020.dist_eq_lem_127 x y
  have h2 := dist_triangle (x ⊞₂ y) x 0
  change dist (x ⊞₂ y) 0 ≤ dist x 0 + aux_sym_2804 y
  linarith

theorem sum_le_of_finset_lem_86 {E : AuxNs3964 L} {ι : Type} (s : Finset ι) (u : ι → E.w.W.M.F) :
    aux_sym_2804 (aux_sym_4518 s u) ≤ ∑ i ∈ s, aux_sym_2804 (u i) := by
  unfold aux_sym_4518
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (aux_le_lem_1798 _ _).trans (by linarith)

theorem aux_sym_8059 {E : AuxNs3964 L} (u : Empty → E.w.W.M.F) : aux_sym_4518 Finset.univ u = 0 := by
  simp [aux_sym_4518]

theorem finset_eq_lem_112 {E : AuxNs3964 L} (u : Unit → E.w.W.M.F) : aux_sym_4518 Finset.univ u = u () := by
  simp [aux_sym_4518]

theorem aux_sym_4323 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs6642, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ w : Fin F.M → ℝ≥0, w ≤ 1 → E.AuxNs458 (F.aux_sym_4159 w) ∧ (F.aux_sym_4159 w).aux_sym_181 = 0 ∧ aux_sym_2804 (F.aux_sym_4159 w) ≤ E.Z ^ (κ + 1) := by
  intro κ
  obtain ⟨c₁, h₁⟩ := aux_sym_10207.AuxNs1799.log_nnreal_le_lem_2 (L := L) κ
  obtain ⟨c₂, h₂⟩ := MeasureGaloisNs200.aux_le_lem_1443 (L := L)
  obtain ⟨c₃, h₃⟩ := aux_sym_10207.AuxNs3964.card_le_lem_311 (L := L) 0
  refine ⟨max c₁ (max c₂ c₃), fun E hE F hM w hw => ?_⟩
  have h_step_20940 : E.AuxNs149 c₁ := hE.mono (le_max_left _ _)
  have h_step_26162 : E.AuxNs149 c₂ := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have h_step_29921 : E.AuxNs149 c₃ := hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  have aux_sym_5944 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have h_step_34073 : E.AuxNs2627 F.m F.c F.q := (h₂ E h_step_26162 F).1 F.c (by simp) F.q (by simp)
  have hU : ∀ k, AuxNs2909 (E.aux_sym_10502 F.X (F.aux_sym_2741 k)) := (MeasureGaloisNs227.aux_lem_21088 F).2.2.1
  have hT : E.AuxNs458 (F.aux_sym_4159 w) := by
    have h := h₁ E h_step_20940 (ν := Fin F.M) (μ := Empty) F.m (fun _ => F.c) (fun _ => F.q)
      (fun k => E.aux_sym_10502 F.X (F.aux_sym_2741 k)) (fun _ => PUnit) (fun j => j.elim) w (fun _ => 0)
      (by simpa using hM) (by simp; positivity) (fun _ => h_step_34073) hU (fun j => j.elim) (fun j => j.elim)
      (fun k => hw k) (fun j => j.elim)
    rw [aux_sym_8059, aux_sym_4274] at h
    exact h
  refine ⟨hT, hT.1.1, ?_⟩
  have h_step_54076 : ∀ k, aux_sym_2804 (F.aux_sym_3549 k) ≤ E.Z := by
    intro k
    have h := h₃ E h_step_29921 (ν := Unit) F.m (fun _ => F.c) (fun _ => F.q) (fun _ => E.aux_sym_10502 F.X (F.aux_sym_2741 k))
      (by simp) (fun _ => h_step_34073) (fun _ => hU k)
    simpa [AuxNs3964.finsetDef_88, finset_eq_lem_112, AuxNs6642.aux_sym_3549] using h
  calc aux_sym_2804 (F.aux_sym_4159 w) ≤ ∑ k, aux_sym_2804 (w k • F.aux_sym_3549 k) := sum_le_of_finset_lem_86 _ _
    _ ≤ ∑ _k : Fin F.M, E.Z := by
        gcongr with k
        rw [aux_eq_lem_14871]
        have hwk : (w k : ℝ) ≤ 1 := by exact_mod_cast hw k
        have hn := aux_sym_6881 (F.aux_sym_3549 k)
        nlinarith [h_step_54076 k, (w k).2]
    _ = F.M * E.Z := by simp
    _ ≤ E.Z ^ κ * E.Z := by gcongr
    _ = E.Z ^ (κ + 1) := by ring

end aux_sym_10207.AuxNs3964.AuxNs2255.MeasureGaloisNs171

end
