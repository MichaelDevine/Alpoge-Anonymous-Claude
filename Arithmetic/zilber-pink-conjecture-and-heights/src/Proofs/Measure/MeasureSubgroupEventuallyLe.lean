module
public import Proofs.Measure.MeasureEventuallyFilterLe45
public import Proofs.Measure.MeasurePrimeEventuallyDefs2
public import Proofs.Measure.MeasureEventuallyFilterLe30
public import Proofs.Measure.MeasureSubgroupEventually2

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.Lift
variable [aux_sym_5167.aux_sym_2357.AuxNs34]
open aux_sym_10020 AuxNs355
section Cone
variable {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] [MulAction auxDef_4947 X] [IsIsometricSMul auxDef_4947 X]
  [SMulCommClass auxDef_4947 ℝ≥0 X]
end Cone
variable {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {C₀ : ℕ}
private theorem aux_le_lem_6129 {l R N : ℝ} {c : ℕ} (hl : 3 ≤ l) (h0 : 0 ≤ R) (hR : R ≤ l ^ c)
    (hN : l ^ (5 * c + 1) ≤ N) : 3 * (R ^ 2 / N) / l⁻¹ ^ c ≤ (l⁻¹ ^ c) ^ 2 := by
  have h_step_17229 : 0 < l := by linarith
  have aux_sym_6804 : 0 < N := lt_of_lt_of_le (by positivity) hN
  calc 3 * (R ^ 2 / N) / l⁻¹ ^ c ≤ l * ((l ^ c) ^ 2 / l ^ (5 * c + 1)) / l⁻¹ ^ c := by gcongr
    _ = (l⁻¹ ^ c) ^ 2 := by
      simp only [inv_pow]
      field_simp
      ring
theorem _root_.aux_sym_5167.aux_sym_2357.subgroup_eventually_le_lem (hA : aux_decl_646 d C) (h₀ : 10 ≤ C₀) (c : ℕ)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C : ℝ)] (h_step_16647 : 30 * c + 19 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.be) : ∃ C' : ℕ, C' = 30 * c + 17 ∧ (∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ (S : Subgroup auxDef_4947) [Finite S]
    (v : A.M.F) (R B : ℝ), IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (subgroupDef_10 S v) ≤ 2 * s.aux_sym_1530 c ∧
      AuxNs6603 (2 * s.aux_sym_1530 c) fun p : aux_sym_4191 C₀ s.J => dist (A.auxDef_6224 p.1 w) (subgroupDef_10 S (A.auxDef_6224 p.1 v)) ≤ 2 * s.aux_sym_1530 c) := by
  obtain ⟨C', h_step_21568, hC'⟩ := aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_5 hA h₀ (5 * c + 2) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [hC',
    aux_sym_5167.aux_sym_2357.eventually_le_lem_19 3 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_lt_lem_7] with s mean hl ⟨_, _, pos, anti⟩ S _ v R B aux_sym_6589 hR hB
  clear h_step_16647 h_step_21568
  have := Fintype.ofFinite S
  have h1 : 1 ≤ s.lam := by linarith
  set N := ⌈s.lam ^ (5 * c + 1)⌉₊
  have low : s.lam ^ (5 * c + 1) ≤ N := Nat.le_ceil _
  have hN : 0 < N := Nat.ceil_pos.2 (by positivity)
  have up : (N : ℝ) ≤ s.lam ^ (5 * c + 2) := by
    have : (N : ℝ) < s.lam ^ (5 * c + 1) + 1 := Nat.ceil_lt_add_one (by positivity)
    have : 1 ≤ s.lam ^ (5 * c + 1) := one_le_pow₀ h1
    rw [pow_succ s.lam (5 * c + 1)]
    nlinarith
  have aux_sym_10642 : aux_sym_2804 v ≤ R := (aux_sym_6589.range.aux_sym_9458 A.mass).1
  have small := aux_le_lem_6129 hl ((aux_sym_6881 v).trans aux_sym_10642) hR low
  have h_step_31902 : s.aux_sym_1530 c ≤ 1 := by simpa [Sc.aux_sym_1530] using anti (Nat.zero_le c)
  have h_step_52791 : s.aux_sym_1530 (5 * c + 2) ≤ s.aux_sym_1530 c := anti (by omega)
  obtain ⟨θ, hθ, h_step_53384⟩ := AuxNs6603.choice (C₀ := C₀) (J := s.J) (ε' := 0)
    (fun θ : Fin N → S => dist (aux_sym_1581 (aux_sym_4036 θ v) N) (subgroupDef_10 S v) ^ 2)
    (fun θ p => dist (aux_sym_1581 (aux_sym_4036 θ (A.auxDef_6224 p.1 v)) N) (subgroupDef_10 S (A.auxDef_6224 p.1 v)) ^ 2)
    (fun _ => sq_nonneg _) (fun _ _ => sq_nonneg _) (dist_le_of_subgroup_lem_2 S aux_sym_10642 hN) (pos c)
    (AuxNs6603.aux_lem_362 le_rfl fun p => dist_le_of_subgroup_lem_2 S ((aux_eq_lem_3563 p.1 v).2.trans_le aux_sym_10642) hN)
  have rat : ∀ i < N, IsRat d (aux_sym_4036 θ v i) R B := fun i hi => by
    rw [aux_sym_4036, dite_eq_left hi]
    exact aux_sym_6589.g hA _
  obtain ⟨w, hw, aux_sym_3679, h_step_34424⟩ := mean _ N R B hN rat up (hR.trans (pow_le_pow_right₀ h1 (by omega))) hB
  refine ⟨w, hw, ?_, (h_step_34424.aux_decl_400 h_step_53384).mono (by linarith) fun p ⟨h₁, h₂⟩ => ?_⟩
  · have : dist (aux_sym_1581 (aux_sym_4036 θ v) N) (subgroupDef_10 S v) ≤ s.aux_sym_1530 c :=
      (sq_le_sq₀ dist_nonneg (pos c).le).1 (hθ.trans ((le_div_self (by positivity) (pos c) h_step_31902).trans small))
    linarith [dist_triangle w (aux_sym_1581 (aux_sym_4036 θ v) N) (subgroupDef_10 S v)]
  · simp only [eq_of_subgroup_lem_15] at h₁
    have := (sq_le_sq₀ dist_nonneg (pos c).le).1 (h₂.trans small)
    linarith [dist_triangle (A.auxDef_6224 p.1 w) (aux_sym_1581 (aux_sym_4036 θ (A.auxDef_6224 p.1 v)) N) (subgroupDef_10 S (A.auxDef_6224 p.1 v))]
end aux_sym_4249.aux_sym_1256.Lift
