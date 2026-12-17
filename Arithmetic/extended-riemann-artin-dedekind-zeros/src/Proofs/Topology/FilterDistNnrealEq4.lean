module
public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Measure.MeasurableMeasureZmod34

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.FilterDistNs

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 AuxNs355

variable {K : Type} [Field K] {W : AuxStruct53 K} {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

theorem aux_eq_lem_897 (g : auxDef_4947) (x : W.M.F) : aux_sym_2804 (g • x) = aux_sym_2804 x := by
  unfold aux_sym_2804
  conv_lhs => rw [← aux_sym_9332 (X := W.M.F) g]
  exact dist_smul g x 0

theorem aux_eq_lem_5687 {A : aux_sym_1797 → Γ} {A₀ : aux_sym_1797 → Δ} (hu : AuxNs2909 (aux_sym_352 A A₀)) :
    ∃ N : W.M.F, aux_sym_9505 W A = aux_sym_9505 W (aux_sym_352 A A₀) ⊞₂ N ∧ aux_sym_2804 N = aux_sym_2804 (aux_sym_9505 W A₀) := by
  obtain ⟨B, hB⟩ := AuxNs2909.aux_exists_lem_448 hu
  obtain ⟨B₁, B₂, hS, h1, h2⟩ := aux_sym_788.aux_lem_18055 hB hu
  obtain ⟨g, I₁, I₂, hd, v1, _c1, v2, c2, v, _c⟩ := hS
  have e1 : aux_sym_9505 W A = g • aux_sym_9505 W (aux_sym_9859 I₁) := by
    rw [← h1.top, ← aux_sym_788.aux_sym_155 (W := W) (⟨g, I₁⟩ : aux_sym_788)]
    unfold aux_sym_788.top; rw [v1]
  have e2 : aux_sym_9505 W A₀ = g • aux_sym_9505 W (aux_sym_9859 I₂) := by
    rw [← h2.top, ← aux_sym_788.aux_sym_155 (W := W) (⟨g, I₂⟩ : aux_sym_788)]
    unfold aux_sym_788.top; rw [v2]
  have e : aux_sym_9505 W (aux_sym_352 A A₀) = g • aux_sym_9505 W (aux_sym_9859 (I₁ ∪ I₂)) := by
    rw [← hB.top, ← aux_sym_788.aux_sym_155 (W := W) (⟨g, I₁ ∪ I₂⟩ : aux_sym_788)]
    unfold aux_sym_788.top; rw [v]
  refine ⟨g • finsetDef_215 W I₂, ?_, ?_⟩
  · rw [e1, e, ← aux_sym_5795, ← aux_sym_155 hd]
  · rw [aux_eq_lem_897, e2, aux_eq_lem_897]
    have h1 := (eq_of_finset_lem_109 (W := W) I₂).2
    have h2 := aux_eq_lem_12804 (W := W) (of_finset_lem_390 I₂)
    exact (sq_eq_sq₀ (aux_sym_6881 _) (aux_sym_6881 _)).1 (h1.trans h2.symm)

theorem dist_le_of_nnreal_lem_81 {A : aux_sym_1797 → Γ} {A₀ : aux_sym_1797 → Δ} (hu : AuxNs2909 (aux_sym_352 A A₀)) (G : W.M.F) {ρ : ℝ≥0}
    (hρ : 0 < ρ) :
    dist (aux_decl_921 A (G ⊞₂ ρ • aux_sym_9505 W A₀)) (aux_sym_9505 W A) ^ 2 ≤
      aux_sym_2804 G ^ 2 + aux_sym_2804 (aux_sym_9505 W A) ^ 2 - 2 * (aux_sym_6129 G (aux_sym_9505 W (aux_sym_352 A A₀)) - aux_sym_6129 G (aux_sym_9505 W A₀)) + aux_sym_2804 G ^ 2 / ρ := by
  obtain ⟨hA, hA₀, hi⟩ := aux_sym_3104.1 hu
  have hl : Loc A := hA.1
  have hl₀ : Loc A₀ := hA₀.1
  obtain ⟨N, hN, h_step_45970⟩ := aux_eq_lem_5687 (W := W) hu
  obtain ⟨hP, hP0⟩ := aux_sym_9780 (W := W) hi
  set F₀ := aux_sym_9505 W A₀ with hF₀
  set z := G ⊞₂ ρ • F₀ with hz
  have hc := aux_lem_5172 (X := W.M.F) A
  have hcc := AuxNs5943.aux_sym_571 hc.1 hc.2
  have hpr : ∀ u, aux_decl_921 A u = proj {y : W.M.F | aux_sym_34 A y} u := fun u => rfl
  have hfix : aux_sym_34 A₀ (ρ • F₀) := fun g hg => by
    rw [nnreal_eq_lem_4, aux_sym_9660 hl₀ g hg]
  have h0 : aux_decl_921 A (0 ⊞₂ ρ • F₀) = 0 := by
    rw [aux_sym_3680, aux_eq_lem_13788 hi hfix]
    exact (aux_iff_lem_2107 _).1 (AuxNs3846.smul (aux_lem_13361 hl₀) ρ)
  have hy : aux_sym_2804 (aux_decl_921 A z) ≤ aux_sym_2804 G := by
    have h1 := (aux_lem_19695 hcc).dist_le_mul z (0 ⊞₂ ρ • F₀)
    rw [← hpr, ← hpr, h0] at h1
    have h2 := dist_lem_19 G (ρ • F₀) 0 (ρ • F₀)
    rw [dist_self, add_zero] at h2
    unfold aux_sym_2804
    simp only [NNReal.coe_one, one_mul] at h1
    exact h1.trans h2
  have h_step_50015 : aux_sym_6129 (aux_sym_9505 W (aux_sym_352 A A₀)) F₀ = aux_sym_2804 F₀ ^ 2 := by
    have h3 : aux_sym_6129 F₀ (aux_sym_9505 W A) = 0 := by rw [aux_sym_876]; exact hP0
    rw [hP, aux_sym_876, aux_sym_7494, show aux_sym_6129 F₀ (F₀ ⊞₂ aux_sym_9505 W A) = (aux_sym_2804 F₀ ^ 2 + aux_sym_2804 (F₀ ⊞₂ aux_sym_9505 W A) ^ 2 -
      dist F₀ (F₀ ⊞₂ aux_sym_9505 W A) ^ 2) / 2 from rfl, aux_eq_lem_15214, h3, dist_eq_lem_127]
    ring
  have h_step_7754 : aux_sym_6129 G (aux_sym_9505 W (aux_sym_352 A A₀)) + ρ * aux_sym_2804 F₀ ^ 2 ≤ aux_sym_6129 z (aux_sym_9505 W (aux_sym_352 A A₀)) := by
    have h := aux_lem_27896 (aux_sym_9505 W (aux_sym_352 A A₀)) G (ρ • F₀)
    rw [eq_of_nnreal_lem_359, h_step_50015] at h
    rw [aux_sym_876 z, aux_sym_876 G]; exact h
  set g := aux_sym_2804 G with hg
  set s := aux_sym_2804 F₀ with hs
  set i := aux_sym_6129 G F₀ with hi'
  have hg0 : 0 ≤ g := aux_sym_6881 _
  have hs0 : 0 ≤ s := aux_sym_6881 _
  have h_step_22640 : (0 : ℝ) < ρ := hρ
  have hig : |i| ≤ g * s := aux_le_lem_2748 _ _
  have hz2 : aux_sym_2804 z ^ 2 = g ^ 2 + ρ ^ 2 * s ^ 2 + 2 * ρ * i := by
    rw [hz, aux_eq_lem_15214, aux_eq_lem_14871, eq_of_nnreal_lem_359]; ring
  set t := g ^ 2 / (2 * ρ) with ht
  have aux_sym_4050 : t * (2 * ρ) = g ^ 2 := by rw [ht]; field_simp
  have aux_sym_9449 : 0 ≤ t := by positivity
  have h_step_12408 : 0 ≤ ρ * s ^ 2 + i + t := by
    have aux_sym_8999 : -(g * s) ≤ i := (abs_le.1 hig).1
    nlinarith [sq_nonneg ((ρ : ℝ) * s - g), mul_pos h_step_22640 h_step_22640]
  have hzs : aux_sym_2804 z * s ≤ ρ * s ^ 2 + i + t := by
    have hsq : (aux_sym_2804 z * s) ^ 2 ≤ (ρ * s ^ 2 + i + t) ^ 2 := by
      have : (ρ * s ^ 2 + i + t) ^ 2 - (aux_sym_2804 z * s) ^ 2 = (i + t) ^ 2 := by
        rw [mul_pow, hz2]; nlinarith [aux_sym_4050]
      nlinarith [sq_nonneg (i + t)]
    nlinarith [aux_sym_6881 z, sq_nonneg (aux_sym_2804 z * s - (ρ * s ^ 2 + i + t)), mul_nonneg (aux_sym_6881 z) hs0]
  have h_step_46842 : -(ρ * s ^ 2 + i + t) ≤ aux_sym_6129 z N := by
    have h := aux_le_lem_2748 z N
    rw [h_step_45970] at h
    linarith [(abs_le.1 h).1]
  have h_step_19002 : aux_sym_6129 G (aux_sym_9505 W (aux_sym_352 A A₀)) - i - t ≤ aux_sym_6129 z (aux_sym_9505 W A) := by
    have h := aux_lem_27896 z (aux_sym_9505 W (aux_sym_352 A A₀)) N
    rw [← hN] at h
    linarith
  have hpc := (dist_le_lem_121 hc.1 hc.2 z).2.2.2.2 (aux_sym_9505 W A) (aux_sym_9660 hl)
  rw [← hpr, dist_comm] at hpc
  have hy2 : aux_sym_2804 (aux_decl_921 A z) ^ 2 ≤ g ^ 2 := pow_le_pow_left₀ (aux_sym_6881 _) hy 2
  have h_step_36891 : g ^ 2 / ρ = 2 * t := by rw [ht]; field_simp
  rw [h_step_36891]
  nlinarith [hpc, hy2, h_step_19002]

end aux_sym_10207.Filter.FilterDistNs
