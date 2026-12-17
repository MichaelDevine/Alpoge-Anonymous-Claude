module

public import Proofs.Measure.MeasureGaloisNumberField26
public import Proofs.Measure.MeasureGaloisNumberFieldLe75
public import Proofs.Measure.MeasureGaloisNumberFieldLe241
public import Proofs.Measure.MeasurableMeasureGalois6
public import Proofs.Measure.MeasureGaloisNumberField169
public import Proofs.Galois.GaloisNumberFieldDistEq7

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs6805
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem aux_eq_lem_4949 {X : Type*} [MetricSpace X] [aux_sym_10020 X] (x y : X) : aux_sym_6129 x y = aux_sym_6129 y x := by
  simp only [aux_sym_6129, dist_comm]
  ring

private theorem aux_lem_11713 (E : AuxNs3964 L) {m n s : ℕ} {G : ℕ → AuxNs2220 L} (hG : E.AuxNs232 m n G)
    (hs : s ≤ n) : E.AuxNs423 m s (G s) := by
  obtain ⟨h0, aux_sym_5024, hle⟩ := hG
  exact ⟨G, ⟨h0, fun i hi => aux_sym_5024 i (lt_of_lt_of_le hi hs), fun i hi => hle i (le_trans hi hs)⟩, rfl⟩

private theorem aux_le_lem_9258 {Z : ℝ} (aux_sym_5944 : 2 ≤ Z) (κ k : ℕ) :
    2 * (Z ^ (κ + 1) * (Z ^ (k + κ + 2))⁻¹) ≤ (Z ^ k)⁻¹ := by
  have h_step_1054 : (0 : ℝ) < Z := by linarith
  have hκ : Z ^ (κ + 1) * (Z ^ (k + κ + 2))⁻¹ = (Z ^ (k + 1))⁻¹ := by
    rw [show k + κ + 2 = (κ + 1) + (k + 1) by ring, pow_add Z (κ + 1) (k + 1), mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ h_step_1054.ne'), one_mul]
  rw [hκ, pow_succ, mul_inv]
  have h1 : 0 < (Z ^ k)⁻¹ := by positivity
  have h2 : 2 * Z⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one h_step_1054]
    exact aux_sym_5944
  nlinarith

theorem aux_decl_914 (hH : AuxNs305.expNnrealDef_4 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → AuxNs2220 L) (t : ι → ℕ × ℕ)
      (q q' : ι → ℕ) [∀ z, NeZero (q z)] [∀ z, NeZero (q' z)] (X : ∀ z, aux_sym_1797 → aux_sym_8728 E.w.D (q z)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → AuxNs1802 E m r₁ r₂ F F' → AuxNs2209 E m r₁ r₂ t q → AuxNs2209 E m r₁ r₂ t q' →
      E.auxDef_4480 X →
      ∃ X' : ∀ z, aux_sym_1797 → aux_sym_8728 E.w.D (q' z), E.auxDef_4480 X' ∧ E.auxDef_846 F F' t q X ≤ E.auxDef_846 F F' t q' X' + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₁, h_step_14193⟩ := AuxNs3964.dist_card_le_lem_8 (L := L) κ (k + κ + 2)
  obtain ⟨c₂, h_step_51366⟩ := AuxNs3964.aux_le_lem_10346 (L := L) hH k'
  obtain ⟨c₃, hN⟩ := AuxNs3964.card_le_lem_311 (L := L) κ
  obtain ⟨c₄, h_step_46096⟩ := MeasureGaloisNs90.aux_le_lem_4337 (L := L)
  refine ⟨max (max c₁ c₂) (max c₃ c₄), ?_⟩
  intro E hE ι _ _ m r₁ r₂ F F' t q q' _ _ X hι hS hP hP' hX
  have h_step_20940 : E.AuxNs149 c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have h_step_26162 : E.AuxNs149 c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have h_step_29921 : E.AuxNs149 c₃ := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have h_step_27359 : E.AuxNs149 c₄ := hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  obtain ⟨hm1, h_step_38147, hmn, h_step_25315, hF, hF', -⟩ := hS
  obtain ⟨ht, hq, h_step_290⟩ := hP
  obtain ⟨-, hq', h_step_26342⟩ := hP'
  obtain ⟨X', hX', h_step_30175⟩ := h_step_46096 E h_step_27359 m (r₁ + r₂) q q' X hq hq' hX
  refine ⟨X', hX', ?_⟩
  have h_step_31698 : ∀ {n s : ℕ} {G : ℕ → AuxNs2220 L}, E.AuxNs232 m n G → s ≤ n → n ≤ r₁ + r₂ →
      E.AuxNs2658 m (r₁ + r₂) (E.Z ^ k')⁻¹ (E.aux_sym_205 (G s)) := by
    intro n s G hG hs hn
    have h_step_48637 : (s : ℝ) ≤ E.Z ^ 3 := le_trans (Nat.cast_le.mpr (hs.trans hn)) h_step_25315
    exact AuxNs3964.AuxNs2658.mono le_rfl (hs.trans hn) le_rfl
      (h_step_51366 E h_step_26162 m s (G s) hm1 h_step_38147 hmn h_step_48637 (aux_lem_11713 E hG hs))
  have h_step_34073 : ∀ {n s p : ℕ} {G : ℕ → AuxNs2220 L}, E.AuxNs232 m n G → s ≤ n → aux_sym_7570 E.w E.sc m p →
      E.AuxNs2627 m (E.aux_sym_205 (G s)) p := fun hG hs hA =>
    ⟨hm1, hmn, h_step_38147, AuxNs1137.aux_lem_30752 E (aux_lem_11713 E hG hs), hA⟩
  have h_step_8017 := h_step_14193 E h_step_20940 m (r₁ + r₂) (fun z => E.aux_sym_205 (F (t z).1)) q q' X X' hι
    (fun z => h_step_34073 hF (ht z).1 (h_step_290 z)) (fun z => h_step_34073 hF (ht z).1 (h_step_26342 z))
    (fun z => h_step_31698 hF (ht z).1 (Nat.le_add_right _ _)) hq hq' hX hX' h_step_30175
  have h_step_33835 := h_step_14193 E h_step_20940 m (r₁ + r₂) (fun z => E.aux_sym_205 (F' (t z).2)) q q' X X' hι
    (fun z => h_step_34073 hF' (ht z).2 (h_step_290 z)) (fun z => h_step_34073 hF' (ht z).2 (h_step_26342 z))
    (fun z => h_step_31698 hF' (ht z).2 (Nat.le_add_left _ _)) hq hq' hX hX' h_step_30175
  have h_step_45997 : ∀ z, AuxNs2909 (X z) := fun z => ((aux_sym_4249.aux_sym_1256.aux_iff_lem_1763 (E := X)).1 hX).1 z
  have h_step_14372 : ∀ z, AuxNs2909 (X' z) := fun z => ((aux_sym_4249.aux_sym_1256.aux_iff_lem_1763 (E := X')).1 hX').1 z
  have hnA : aux_sym_2804 (E.S.aux_sym_27 (E.finsetDef_88 (fun z => E.aux_sym_205 (F (t z).1)) q X)) ≤ E.Z ^ (κ + 1) := by
    rw [aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.aux_lem_22442 (S := E.S)]
    exact hN E h_step_29921 m (fun z => E.aux_sym_205 (F (t z).1)) q X hι (fun z => h_step_34073 hF (ht z).1 (h_step_290 z)) h_step_45997
  have hnB : aux_sym_2804 (E.S.aux_sym_27 (E.finsetDef_88 (fun z => E.aux_sym_205 (F' (t z).2)) q' X')) ≤ E.Z ^ (κ + 1) := by
    rw [aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.aux_lem_22442 (S := E.S)]
    exact hN E h_step_29921 m (fun z => E.aux_sym_205 (F' (t z).2)) q' X' hι (fun z => h_step_34073 hF' (ht z).2 (h_step_26342 z)) h_step_14372
  have h1 := aux_le_lem_3977 (E.S.aux_sym_27 (E.finsetDef_88 (fun z => E.aux_sym_205 (F (t z).1)) q X)) (E.S.aux_sym_27 (E.finsetDef_88 (fun z => E.aux_sym_205 (F' (t z).2)) q X)) (E.S.aux_sym_27 (E.finsetDef_88 (fun z => E.aux_sym_205 (F' (t z).2)) q' X'))
  have h2 := aux_le_lem_3977 (E.S.aux_sym_27 (E.finsetDef_88 (fun z => E.aux_sym_205 (F' (t z).2)) q' X')) (E.S.aux_sym_27 (E.finsetDef_88 (fun z => E.aux_sym_205 (F (t z).1)) q X)) (E.S.aux_sym_27 (E.finsetDef_88 (fun z => E.aux_sym_205 (F (t z).1)) q' X'))
  rw [aux_eq_lem_4949 (E.S.aux_sym_27 (E.finsetDef_88 (fun z => E.aux_sym_205 (F' (t z).2)) q' X')) (E.S.aux_sym_27 (E.finsetDef_88 (fun z => E.aux_sym_205 (F (t z).1)) q X)), aux_eq_lem_4949 (E.S.aux_sym_27 (E.finsetDef_88 (fun z => E.aux_sym_205 (F' (t z).2)) q' X')) (E.S.aux_sym_27 (E.finsetDef_88 (fun z => E.aux_sym_205 (F (t z).1)) q' X'))] at h2
  have h_step_1054 : (0 : ℝ) ≤ (E.Z ^ (k + κ + 2))⁻¹ := by
    have : (0 : ℝ) < E.Z := lt_of_lt_of_le (by norm_num) E.aux_sym_5516
    positivity
  have e1 : aux_sym_2804 (E.S.aux_sym_27 (E.finsetDef_88 (fun z => E.aux_sym_205 (F (t z).1)) q X)) * dist (E.S.aux_sym_27 (E.finsetDef_88 (fun z => E.aux_sym_205 (F' (t z).2)) q X)) (E.S.aux_sym_27 (E.finsetDef_88 (fun z => E.aux_sym_205 (F' (t z).2)) q' X')) ≤ E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 2))⁻¹ :=
    mul_le_mul hnA h_step_33835 dist_nonneg (le_trans (aux_sym_6881 _) hnA)
  have e2 : aux_sym_2804 (E.S.aux_sym_27 (E.finsetDef_88 (fun z => E.aux_sym_205 (F' (t z).2)) q' X')) * dist (E.S.aux_sym_27 (E.finsetDef_88 (fun z => E.aux_sym_205 (F (t z).1)) q X)) (E.S.aux_sym_27 (E.finsetDef_88 (fun z => E.aux_sym_205 (F (t z).1)) q' X')) ≤ E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 2))⁻¹ :=
    mul_le_mul hnB h_step_8017 dist_nonneg (le_trans (aux_sym_6881 _) hnB)
  have h_step_1806 := aux_le_lem_9258 (le_trans (by norm_num) E.aux_sym_5516) κ k
  unfold AuxNs3964.auxDef_846
  have h_step_48525 := (abs_le.mp h1).2
  have h2' := (abs_le.mp h2).2
  linarith

end aux_sym_10207.AuxNs3964.AuxNs6805

end
