module

public import Proofs.Measure.MeasureEventuallyFilterLe4

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.Lift
open aux_sym_10020 AuxNs355

def subgroupFinsetDef_8 {Γ : Type} (Z : aux_sym_1797 → Γ) (I : Finset aux_sym_247) : Subgroup auxDef_4947 where
  carrier := {g | aux_decl_574 g Z = Z ∧ Renaming g.1 I}
  mul_mem' hg hh := ⟨aux_iff_lem_827.2 (mul_mem (aux_iff_lem_827.1 hg.1) (aux_iff_lem_827.1 hh.1)), hg.2.mul hh.2⟩
  one_mem' := ⟨rfl, Renaming.aux_sym_62 I⟩
  inv_mem' hg := ⟨aux_iff_lem_827.2 (inv_mem (aux_iff_lem_827.1 hg.1)), hg.2.aux_decl_130⟩

theorem of_finset_lem_45 {Γ : Type} (Z : aux_sym_1797 → Γ) (I : Finset aux_sym_247) : Finite (subgroupFinsetDef_8 Z I) :=
  haveI := of_finset_lem_343 I
  Finite.of_injective (fun g : subgroupFinsetDef_8 Z I => (⟨g.1.1, g.2.2⟩ : subgroupFinsetDef_3 I)) fun _ _ h =>
    Subtype.ext (Subtype.ext (Subtype.mk.inj h))

section Cone
variable {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] [MulAction auxDef_4947 X] [IsIsometricSMul auxDef_4947 X]
  [SMulCommClass auxDef_4947 ℝ≥0 X]

abbrev subgroupDef_10 (S : Subgroup auxDef_4947) (u : X) : X := proj {y | ∀ g ∈ S, g • y = y} u

theorem aux_lem_21884 (S : Subgroup auxDef_4947) : AuxNs2133 {y : X | ∀ g ∈ S, g • y = y} :=
  (aux_eq_lem_13789 (S : Set auxDef_4947)).1.aux_sym_571 (aux_eq_lem_13789 (S : Set auxDef_4947)).2
theorem dist_le_of_subgroup_lem (S : Subgroup auxDef_4947) (u u' : X) : dist (subgroupDef_10 S u) (subgroupDef_10 S u') ≤ dist u u' := by
  simpa only [NNReal.coe_one, one_mul] using (aux_lem_19695 (aux_lem_21884 S)).dist_le_mul u u'

theorem eventually_filter_le_lem_116 {Γ : Type} {Z : aux_sym_1797 → Γ} (aux_sym_5944 : Loc Z) (u : X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ I in atTop, dist (subgroupDef_10 (subgroupFinsetDef_8 Z I) u) (aux_decl_921 Z u) ≤ ε := by
  obtain ⟨I, -, hI⟩ := dist_le_of_finset_lem aux_sym_5944 u hε ∅
  filter_upwards [eventually_ge_atTop I] with I' hI'
  have e : {y : X | ∀ g ∈ subgroupFinsetDef_8 Z I', g • y = y} = {y | ∀ g : auxDef_4947, aux_decl_574 g Z = Z → Renaming g.1 I' → g • y = y} :=
    Set.ext fun _ => ⟨fun h g h₁ h₂ => h g ⟨h₁, h₂⟩, fun h g hg => h g hg.1 hg.2⟩
  rw [subgroupDef_10, e]
  exact hI I' hI'

def aux_sym_4036 {S : Subgroup auxDef_4947} {N : ℕ} (θ : Fin N → S) (u : X) (i : ℕ) : X :=
  if h : i < N then (θ ⟨i, h⟩).1 • u else u

theorem dist_le_of_subgroup_lem_2 (S : Subgroup auxDef_4947) [Fintype S] {u : X} {R : ℝ} (hu : aux_sym_2804 u ≤ R) {N : ℕ} (hN : 0 < N) :
    (𝔼 θ : Fin N → S, dist (aux_sym_1581 (aux_sym_4036 θ u) N) (subgroupDef_10 S u) ^ 2) ≤ R ^ 2 / N := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  refine (dist_card_le_of_subgroup_lem S u hN).trans ?_
  gcongr
  exact aux_sym_6881 u
end Cone

variable {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {C₀ : ℕ}

theorem eq_of_subgroup_lem_15 (P) {S : Subgroup auxDef_4947} {N : ℕ} (θ : Fin N → S) (v : A.M.F) (i : ℕ) :
    A.auxDef_6224 P (aux_sym_4036 θ v i) = aux_sym_4036 θ (A.auxDef_6224 P v) i := by
  unfold aux_sym_4036
  split_ifs
  exacts [aux_eq_lem_8263 P _ v, rfl]

private theorem aux_le_lem_6129 {l R N : ℝ} {c : ℕ} (hl : 3 ≤ l) (h0 : 0 ≤ R) (hR : R ≤ l ^ c)
    (hN : l ^ (5 * c + 1) ≤ N) : 3 * (R ^ 2 / N) / l⁻¹ ^ c ≤ (l⁻¹ ^ c) ^ 2 := by
  have h_step_17229 : 0 < l := by linarith
  have aux_sym_6804 : 0 < N := lt_of_lt_of_le (by positivity) hN
  calc 3 * (R ^ 2 / N) / l⁻¹ ^ c ≤ l * ((l ^ c) ^ 2 / l ^ (5 * c + 1)) / l⁻¹ ^ c := by gcongr
    _ = (l⁻¹ ^ c) ^ 2 := by
      simp only [inv_pow]
      field_simp
      ring

theorem subgroup_eventually_le_lem (hA : aux_decl_646 d C) (h₀ : 10 ≤ C₀) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in aux_decl_282, ∀ (S : Subgroup auxDef_4947) [Finite S]
    (v : A.M.F) (R B : ℝ), IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (subgroupDef_10 S v) ≤ 2 * s.aux_sym_1530 c ∧
      AuxNs6603 (2 * s.aux_sym_1530 c) fun p : aux_sym_4191 C₀ s.J => dist (A.auxDef_6224 p.1 w) (subgroupDef_10 S (A.auxDef_6224 p.1 v)) ≤ 2 * s.aux_sym_1530 c := by
  obtain ⟨C', hC'⟩ := eventually_dist_le_lem_5 hA h₀ (5 * c + 2)
  refine ⟨C', ?_⟩
  filter_upwards [hC', eventually_le_lem_19 3, eventually_lt_lem_7] with s mean hl ⟨_, _, pos, anti⟩ S _ v R B aux_sym_6589 hR hB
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
