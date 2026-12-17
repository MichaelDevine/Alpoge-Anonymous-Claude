module

public import Proofs.Measure.MeasureEventuallyFilterLe45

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
  have := of_finset_lem_343 I
  Finite.of_injective (fun g : subgroupFinsetDef_8 Z I => (⟨g.1.1, g.2.2⟩ : subgroupFinsetDef_3 I))
    fun _ _ e => Subtype.ext (Subtype.ext (congrArg Subtype.val e :))

section Cone
variable {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] [MulAction auxDef_4947 X] [IsIsometricSMul auxDef_4947 X]
  [SMulCommClass auxDef_4947 ℝ≥0 X]

abbrev subgroupDef_10 (S : Subgroup auxDef_4947) (u : X) : X := proj {y | ∀ g ∈ S, g • y = y} u

theorem aux_lem_21884 (S : Subgroup auxDef_4947) : AuxNs2133 {y : X | ∀ g ∈ S, g • y = y} :=
  (aux_eq_lem_13789 (S : Set auxDef_4947)).1.aux_sym_571 (aux_eq_lem_13789 _).2

theorem dist_le_of_subgroup_lem (S : Subgroup auxDef_4947) (u u' : X) : dist (subgroupDef_10 S u) (subgroupDef_10 S u') ≤ dist u u' := by
  simpa only [NNReal.coe_one, one_mul] using (aux_lem_19695 (aux_lem_21884 (X := X) S)).dist_le_mul u u'

theorem eventually_filter_le_lem_116 {Γ : Type} {Z : aux_sym_1797 → Γ} (aux_sym_5944 : Loc Z) (u : X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ I in atTop, dist (subgroupDef_10 (subgroupFinsetDef_8 Z I) u) (aux_decl_921 Z u) ≤ ε := by
  obtain ⟨I, -, h⟩ := dist_le_of_finset_lem aux_sym_5944 u hε ∅
  refine eventually_atTop.2 ⟨I, fun I' hI' => ?_⟩
  have e : {y : X | ∀ g ∈ subgroupFinsetDef_8 Z I', g • y = y} =
      {y | ∀ g : auxDef_4947, aux_decl_574 g Z = Z → Renaming g.1 I' → g • y = y} :=
    Set.ext fun y => ⟨fun h g hg hr => h g ⟨hg, hr⟩, fun h g hg => h g hg.1 hg.2⟩
  rw [subgroupDef_10, e]
  exact h I' hI'

def aux_sym_4036 {S : Subgroup auxDef_4947} {N : ℕ} (θ : Fin N → S) (u : X) (i : ℕ) : X :=
  if h : i < N then (θ ⟨i, h⟩).1 • u else u

theorem dist_le_of_subgroup_lem_2 (S : Subgroup auxDef_4947) [Fintype S] {u : X} {R : ℝ} (hu : aux_sym_2804 u ≤ R) {N : ℕ}
    (hN : 0 < N) :
    (𝔼 θ : Fin N → S, dist (aux_sym_1581 (aux_sym_4036 θ u) N) (subgroupDef_10 S u) ^ 2) ≤ R ^ 2 / N := by
  have h0 : 0 ≤ aux_sym_2804 u := dist_nonneg
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow]
  exact (dist_card_le_of_subgroup_lem S u hN).trans (by gcongr)

end Cone

variable {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {C₀ : ℕ}

theorem eq_of_subgroup_lem_15 (P) {S : Subgroup auxDef_4947} {N : ℕ} (θ : Fin N → S) (v : A.M.F) (i : ℕ) :
    A.auxDef_6224 P (aux_sym_4036 θ v i) = aux_sym_4036 θ (A.auxDef_6224 P v) i := by
  unfold aux_sym_4036
  split_ifs
  exacts [aux_eq_lem_8263 P _ v, rfl]

private theorem aux_le_lem_6129 {l R N : ℝ} {c : ℕ} (hl : 3 ≤ l) (h0 : 0 ≤ R) (hR : R ≤ l ^ c)
    (hN : l ^ (5 * c + 1) ≤ N) : 3 * (R ^ 2 / N) / l⁻¹ ^ c ≤ (l⁻¹ ^ c) ^ 2 := by
  have x0 : 0 < l ^ c := pow_pos (by linarith) c
  have e : l ^ (5 * c + 1) = (l ^ c) ^ 5 * l := by rw [← pow_mul, pow_succ, mul_comm c]
  have aux_sym_3759 : 0 < N := by nlinarith [pow_pos x0 5]
  have key : 3 * (R ^ 2 / N) * (l ^ c) ^ 3 ≤ 1 := by
    rw [mul_div_assoc', div_mul_eq_mul_div, div_le_one aux_sym_3759]
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hR 2) (pow_pos x0 3).le,
      pow_pos x0 5]
  rw [inv_pow, div_le_iff₀ (inv_pos.2 x0), show (l ^ c)⁻¹ ^ 2 * (l ^ c)⁻¹ = 1 / (l ^ c) ^ 3 by ring,
    le_div_iff₀ (by positivity)]
  exact key

theorem subgroup_eventually_le_lem (hA : aux_decl_646 d C) (h₀ : 10 ≤ C₀) (c : ℕ) :
    ∃ C' : ℕ, ∀ᶠ s : Sc in aux_decl_282, ∀ (S : Subgroup auxDef_4947) [Finite S]
    (v : A.M.F) (R B : ℝ), IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (subgroupDef_10 S v) ≤ 2 * s.aux_sym_1530 c ∧
      AuxNs6603 (2 * s.aux_sym_1530 c) fun p : aux_sym_4191 C₀ s.J =>
        dist (A.auxDef_6224 p.1 w) (subgroupDef_10 S (A.auxDef_6224 p.1 v)) ≤ 2 * s.aux_sym_1530 c := by
  obtain ⟨C', ops⟩ := eventually_dist_le_lem_5 hA h₀ (5 * c + 2)
  refine ⟨C', ?_⟩
  filter_upwards [ops, eventually_le_lem_19 3, eventually_lt_lem_7] with s ops hl ⟨_, _, pos, anti⟩ S _ v R B aux_sym_6589 hR hB
  have := Fintype.ofFinite S
  have aux_sym_8261 := (aux_sym_6589.range.aux_sym_9458 (aux_eq_lem_4943 A)).1
  obtain ⟨N, hN, hN'⟩ : ∃ N : ℕ, s.lam ^ (5 * c + 1) ≤ N ∧ (N : ℝ) ≤ s.lam ^ (5 * c + 2) := by
    have := Nat.ceil_lt_add_one (pow_pos (by linarith : (0 : ℝ) < s.lam) (5 * c + 1)).le
    have := one_le_pow₀ (n := 5 * c + 1) (by linarith : (1 : ℝ) ≤ s.lam)
    exact ⟨_, Nat.le_ceil _, by nlinarith [pow_succ s.lam (5 * c + 1)]⟩
  have aux_sym_3759 : 0 < N := Nat.cast_pos.1 ((pow_pos (by linarith) _).trans_le hN)
  have aux_sym_10448 : 3 * (R ^ 2 / N) / s.aux_sym_1530 c ≤ s.aux_sym_1530 c ^ 2 :=
    aux_le_lem_6129 hl (dist_nonneg.trans aux_sym_8261) hR hN
  have t1 : s.aux_sym_1530 c ≤ 1 := by simpa [Sc.aux_sym_1530] using anti (Nat.zero_le c)
  have aux_sym_9739 : s.aux_sym_1530 (5 * c + 2) ≤ s.aux_sym_1530 c := anti (by omega)
  have sq : ∀ x : ℝ, x ^ 2 ≤ 3 * (R ^ 2 / N) / s.aux_sym_1530 c → 0 ≤ x → x ≤ s.aux_sym_1530 c := fun x hx h =>
    (pow_le_pow_iff_left₀ h (pos c).le two_ne_zero).1 (hx.trans aux_sym_10448)
  obtain ⟨θ, h_step_51522, hθ⟩ := AuxNs6603.choice
    (fun θ : Fin N → S => dist (aux_sym_1581 (aux_sym_4036 θ v) N) (subgroupDef_10 S v) ^ 2)
    (fun θ p => dist (aux_sym_1581 (aux_sym_4036 θ (A.auxDef_6224 p.1 v)) N) (subgroupDef_10 S (A.auxDef_6224 p.1 v)) ^ 2)
    (fun _ => by positivity) (fun _ _ => by positivity) (dist_le_of_subgroup_lem_2 S aux_sym_8261 aux_sym_3759) (pos c)
    (AuxNs6603.aux_lem_362 (le_refl 0) fun p => dist_le_of_subgroup_lem_2 S ((aux_eq_lem_3563 p.1 v).2.trans_le aux_sym_8261) aux_sym_3759)
  obtain ⟨w, rat, aux_sym_3679, aux_sym_1167⟩ := ops (aux_sym_4036 θ v) N R B aux_sym_3759
    (fun i hi => by rw [aux_sym_4036, dif_pos hi]; exact aux_sym_6589.g hA _) hN'
    (hR.trans (pow_le_pow_right₀ (by linarith) (by omega))) hB
  have aux_sym_1305 := sq _ (h_step_51522.trans (le_div_self (by positivity) (pos c) t1)) dist_nonneg
  refine ⟨w, rat, (dist_triangle _ _ _).trans (by linarith),
    (aux_sym_1167.aux_decl_400 hθ).mono (by linarith) fun p hp => ?_⟩
  rw [congrArg (aux_sym_1581 · N) (funext (eq_of_subgroup_lem_15 p.1 θ v))] at hp
  linarith [sq _ hp.2 dist_nonneg,
    dist_triangle (A.auxDef_6224 p.1 w) (aux_sym_1581 (aux_sym_4036 θ (A.auxDef_6224 p.1 v)) N) (subgroupDef_10 S (A.auxDef_6224 p.1 v))]

end aux_sym_4249.aux_sym_1256.Lift
