module
public import Proofs.Measure.MeasurePrimeEventuallyLe5
import Proofs.Measure.MeasureSubgroupEventually2
import Proofs.Measure.MeasureZmodPrimeEq25
import Proofs.Measure.MeasureZmodFilterLe30
import Proofs.Measure.MeasureFilterEnnrealEq10
import Proofs.Measure.MeasureIntegrableIntegralLe42
public import Proofs.Measure.MeasurePrimeEventuallyDefs2
public import Proofs.Measure.MeasureSubgroupEventuallyLe
public import Proofs.Measure.MeasureZmodPrimeLe8
public import Proofs.Measure.MeasureSubgroupZmod4

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
variable [aux_sym_5167.aux_sym_2357.AuxNs34]
open aux_sym_10020
variable {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {n C₀ : ℕ}
abbrev _root_.aux_sym_5167.aux_sym_2357.AuxStruct302 (A : aux_sym_279) (n C₀ : ℕ) (s : Sc) := ∀ p : aux_sym_4191 C₀ s.J, AuxNs2966 (p := p.1) (A.res p.1) n s.lam (aux_sym_5167.aux_sym_2357.aux_sym_36 s)
def _root_.aux_sym_5167.aux_sym_2357.AuxNs1031 {s : Sc} (𝒮 : aux_sym_5167.aux_sym_2357.AuxStruct302 A n C₀ s) (ς e : ℝ) (y : A.M.F)
    (x : ∀ p : aux_sym_4191 C₀ s.J, (aux_sym_1797 → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F) (V : aux_sym_1797 → ℤ) : Prop :=
  AuxNs6603 ς fun p => ∀ E, aux_sym_7357 s E V → dist (A.auxDef_6224 p.1 y) ((𝒮 p).aux_decl_62 (x p E)) ≤ e
section Inc
variable {p : ℕ} [Fact p.Prime] [NeZero p] {aux_sym_1473 : zmodPrimeDef_17 p} {lam η : ℝ} (S : AuxNs2966 aux_sym_1473 n lam η)
end Inc
namespace AuxNs1031
variable {s : Sc} {𝒮 : aux_sym_5167.aux_sym_2357.AuxStruct302 A n C₀ s} {ς e : ℝ} {y : A.M.F}
  {x : ∀ p : aux_sym_4191 C₀ s.J, (aux_sym_1797 → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F} {V : aux_sym_1797 → ℤ}
theorem _root_.aux_sym_5167.aux_sym_2357.AuxNs1031.mono (h : aux_sym_5167.aux_sym_2357.AuxNs1031 𝒮 ς e y x V) {h_step_23893 e' : ℝ} (h_step_43546 : ς ≤ h_step_23893) (he : e ≤ e') : aux_sym_5167.aux_sym_2357.AuxNs1031 𝒮 h_step_23893 e' y x V :=
  AuxNs6603.mono h h_step_43546 fun _ H E hE => (H E hE).trans he
theorem _root_.aux_sym_5167.aux_sym_2357.AuxNs1031.g (h : aux_sym_5167.aux_sym_2357.AuxNs1031 𝒮 ς e y x V) (hx : ∀ p, Eqv (x p)) (hV : Loc V) (g : auxDef_4947) :
    aux_sym_5167.aux_sym_2357.AuxNs1031 𝒮 ς e (g • y) x (aux_decl_574 g V) := AuxNs6603.mono h le_rfl fun p H E hE => by
  have back : ∀ {Γ : Type} (Z : aux_sym_1797 → Γ), aux_decl_574 g⁻¹ (aux_decl_574 g Z) = Z ∧ aux_decl_574 g (aux_decl_574 g⁻¹ Z) = Z := fun Z =>
    ⟨funext fun ω => congrArg Z (g.1.symm_apply_apply ω), funext fun ω => congrArg Z (g.1.apply_symm_apply ω)⟩
  have hat := hE.aux_decl_574 (hV.aux_decl_574 g) g⁻¹
  rw [(back V).1] at hat
  rw [← (back E).2, ← hx p g _ hat.1, AuxNs2966.aux_eq_lem_13208, aux_eq_lem_8263, _root_.dist_smul]
  exact H _ hat
end AuxNs1031
private theorem _root_.aux_sym_5167.aux_sym_2357.zmod_eventually_le_lem_3 (n C₀ : ℕ)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (n : ℝ)] [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C₀ : ℝ)] : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ p : aux_sym_4191 C₀ s.J,
    Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ n))) ≤ s.J := by
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_log_le_lem_5,
    aux_sym_5167.aux_sym_2357.aux_lem_28924 (n * (C₀ + 1)) 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_7295 n C₀) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_lem_13,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_14 2 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))] with s h_step_53267 hl ⟨ht, _, aux_sym_5952⟩ h2 p
  have hp : ((p.1 : ℕ) : ℝ) ≤ s.J ^ (C₀ + 1) := by
    rw [pow_succ']
    exact p.2.2.trans (by gcongr)
  rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  have := Real.log_le_log (by exact_mod_cast p.1.2.pos) hp
  rw [Real.log_pow] at this
  calc n * Real.log (p.1 : ℕ) ≤ n * (((C₀ + 1 : ℕ) : ℝ) * (aux_sym_5167.aux_sym_2357.aux_decl_268 s)) := by gcongr; exact this.trans (mul_le_mul_of_nonneg_left h_step_53267 (by positivity))
    _ = n * (C₀ + 1) * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ 1 := by push_cast; ring
    _ ≤ s.J := hl.trans aux_sym_5952
set_option linter.unusedVariables false in
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_le_lem_57 (h₀ : 10 ≤ C₀) (c : ℕ)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (n : ℝ)] [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C₀ : ℝ)] (h_step_16647 : 4 * c + 5 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.be) : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ (𝒮 : aux_sym_5167.aux_sym_2357.AuxStruct302 A n C₀ s) (ς e : ℝ) (y : A.M.F) x
    (V V' : aux_sym_1797 → ℤ), (∀ p, Eqv (x p) ∧ Le (x p) (aux_sym_9505 (𝒮 p).W)) → AuxNs2627 s n C₀ V' →
    aux_sym_297 (fun ω => V ω ≠ V' ω) ≤ 2 * s.J⁻¹ ^ 5 → aux_sym_5167.aux_sym_2357.AuxNs1031 𝒮 ς e y x V → aux_sym_5167.aux_sym_2357.AuxNs1031 𝒮 ς (e + s.aux_sym_1530 c) y x V' := by
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_le_lem_22 (c + 1) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.zmod_eventually_le_lem_3 n C₀,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_14 4 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_19 4 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_lt_lem_7]
    with s aux_sym_2300 card aux_sym_5952 hl ⟨_, _, _, anti⟩ 𝒮 ς e y x V V' hx aux_sym_1480 h_step_14616 h
  clear h_step_16647
  refine AuxNs6603.mono h le_rfl fun p H E hE => ?_
  obtain ⟨E₀, aux_sym_4795, aux_sym_3679⟩ := aux_sym_1480.2 p
  have aux_sym_3336 : 0 ≤ s.J⁻¹ := by positivity
  have aux_sym_5151 : s.J⁻¹ ≤ 1 / 4 := by rw [one_div]; gcongr
  have hat : aux_sym_7357 s E₀ V := by
    refine ⟨aux_sym_4795, (AuxNs1721.aux_le_lem_2945 aux_sym_3679 h_step_14616 fun ω h₁ h₂ => ?_).trans ?_⟩
    · rw [not_not] at h₁ h₂ ⊢
      rw [h₁, aux_sym_4713, aux_sym_4713, h₂]
    · nlinarith [mul_le_mul_of_nonneg_left aux_sym_5151 (pow_nonneg aux_sym_3336 4)]
  have aux_sym_6434 : aux_sym_297 (fun ω => E₀ ω ≠ E ω) ≤ s.J⁻¹ ^ 3 := by
    refine (AuxNs1721.aux_le_lem_2945 aux_sym_3679 hE.2 fun ω h₁ h₂ => ?_).trans ?_
    · rw [not_not] at h₁ h₂ ⊢
      rw [h₁, h₂]
    · nlinarith [mul_le_mul_of_nonneg_left aux_sym_5151 (pow_nonneg aux_sym_3336 4), mul_le_mul_of_nonneg_left aux_sym_5151 (pow_nonneg aux_sym_3336 3),
        pow_nonneg aux_sym_3336 3]
  have aux_sym_8482 : s.J⁻¹ ^ 3 ≤ 1 / 2 := (pow_le_pow_left₀ aux_sym_3336 aux_sym_5151 3).trans (by norm_num)
  have le : distDef_23 0 (x p) fun E => (1 : ℝ≥0) • aux_sym_9505 (𝒮 p).W E := by simpa only [one_smul] using aux_sym_85.1 (hx p).2
  have move := dist_log_le_of_nnreal_lem_4 (hx p).1 le aux_sym_4795 hE.1 aux_sym_6434 aux_sym_8482
  have aux_sym_4185 := (aux_sym_2300 _ _ (pow_nonneg aux_sym_3336 3) le_rfl (card p)).trans (anti (Nat.le_succ c))
  have four : 4 ≤ s.lam ^ (c + 1) := hl.trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero c))
  refine (dist_triangle _ _ _).trans (add_le_add (H E₀ hat) ?_)
  rw [AuxNs2966.dist_eq_lem_118]
  refine move.trans (le_trans ?_ aux_sym_4185)
  rw [mul_zero, zero_add, NNReal.coe_one, mul_one]
  gcongr
variable (hA : aux_decl_646 d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_eq_zero_lem_3 (c : ℕ)
    (h_step_16647 : 4 * c + 5 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.be) : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ (𝒮 : aux_sym_5167.aux_sym_2357.AuxStruct302 A n C₀ s) (ς e R B : ℝ) (y : A.M.F) x (V : aux_sym_1797 → ℤ),
    (∀ p E, AuxNs2909 E → AuxNs3858 (x p E) ∧ aux_sym_2804 (x p E) ≤ 1 ∧ (x p E).aux_sym_181 = 0) → AuxNs2627 s n C₀ V → ς < 1 → e ≤ 1 / 2 →
    IsRat d y R B → aux_sym_5167.aux_sym_2357.AuxNs1031 𝒮 ς e y x V →
    ∃ y', IsRat d y' ((aux_sym_5167.aux_sym_2357.aux_decl_268 s) + 1) B ∧ aux_sym_5167.aux_sym_2357.AuxNs1031 𝒮 ς (e + s.aux_sym_1530 c) y' x V := by
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_2 (c + 1) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.zmod_eventually_exists_lem,
    aux_sym_5167.aux_sym_2357.eventually_lt_lem_8 h₀,
    aux_sym_5167.aux_sym_2357.aux_lem_1510 100 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_lem_13,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_50 2 0 0 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_lt_lem_7]
    with s clip hat hn ht ⟨_, aux_sym_4070, _⟩ small ⟨_, _, _, anti⟩ 𝒮 ς e R B y x V hx aux_sym_1480 h_step_43546 he hy h
  clear h_step_16647
  set a := (aux_sym_5167.aux_sym_2357.aux_decl_268 s).toNNReal
  have ha : (a : ℝ) = (aux_sym_5167.aux_sym_2357.aux_decl_268 s) := Real.coe_toNNReal _ (by linarith)
  have root : 10 * √(aux_sym_5167.aux_sym_2357.aux_decl_268 s) ≤ (aux_sym_5167.aux_sym_2357.aux_decl_268 s) := by
    have : 10 ≤ √(aux_sym_5167.aux_sym_2357.aux_decl_268 s) := Real.le_sqrt_of_sq_le (by linarith)
    nlinarith [Real.mul_self_sqrt (show 0 ≤ (aux_sym_5167.aux_sym_2357.aux_decl_268 s) by linarith)]
  have aux_sym_3679 : ∀ p E, AuxNs2909 E → dist (A.auxDef_6224 p.1 y) ((𝒮 p).aux_decl_62 (x p E)) ≤ e →
      dist (A.auxDef_6224 p.1 (y.aux_decl_133 a)).aux_sym_2728 ((𝒮 p).aux_decl_62 (x p E)) ≤ e + s.aux_sym_1530 (c + 1) ∧
        |(y.aux_decl_133 a).aux_sym_181| ≤ e + s.aux_sym_1530 (c + 1) := fun p E hE H => by
    obtain ⟨sub, hn, mean⟩ := hx p E hE
    have h₁ := clip (x p E) a sub (ha.trans_le (aux_sym_4070.trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero c))))
      ((mul_le_of_le_one_right (by positivity) hn).trans (root.trans_eq ha.symm))
    have h₂ := (aux_sym_6440.of_nnreal_lem_366 a).dist_le_mul (A.auxDef_6224 p.1 y) ((𝒮 p).aux_decl_62 (x p E))
    rw [← AuxNs2966.dist_eq_lem_118, AuxNs2966.eq_of_nnreal_lem_210, dist_comm] at h₁
    rw [NNReal.coe_one, one_mul, ← aux_sym_279.eq_of_nnreal_lem_417] at h₂
    have h₃ := (dist_triangle _ _ _).trans (add_le_add (h₂.trans H) h₁)
    have h₄ := dist_le_lem_184 (L := (A.res p.1).M.Sub Unit) (A.res p.1).mass (A.auxDef_6224 p.1 (y.aux_decl_133 a))
      (((𝒮 p).aux_eq_lem_14053 _).1.trans mean)
    rw [aux_sym_279.aux_eq_lem_3563] at h₄
    exact ⟨h₄.1.trans h₃, h₄.2.trans h₃⟩
  obtain ⟨p, hp⟩ := AuxNs6603.aux_sym_3478 h h_step_43546 hn
  obtain ⟨E, hE⟩ := hat aux_sym_1480 p
  have mean := (aux_sym_3679 p E hE.1 (hp E hE)).2
  have aux_sym_8482 : s.aux_sym_1530 (c + 1) ≤ 1 / 2 := by
    have := anti (show 0 + 0 + 1 ≤ c + 1 by omega)
    rw [pow_zero, Sc.aux_sym_1530, Sc.aux_sym_1530, pow_zero] at small
    rw [Sc.aux_sym_1530, Sc.aux_sym_1530] at this
    rw [Sc.aux_sym_1530]
    linarith
  refine ⟨_, (hy.aux_decl_133 hA a).mono (by linarith) le_rfl, AuxNs6603.mono h le_rfl fun p H E hE => ?_⟩
  rw [Lift.aux_eq_lem_12875]
  exact (aux_sym_3679 p E hE.1 (H E hE)).1.trans (by linarith [anti (Nat.le_succ c)])
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_13 (c : ℕ)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C : ℝ)] (h_step_16647 : 30 * c + 49 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.be) : ∃ C' : ℕ, C' = 30 * c + 47 ∧ (∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ (𝒮 : aux_sym_5167.aux_sym_2357.AuxStruct302 A n C₀ s) {Γ : Type} (Z : aux_sym_1797 → Γ) (v : A.M.F)
    (R B : ℝ) (aux_sym_2231 : ∀ p, (𝒮 p).W.M.F), Loc Z → IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (aux_decl_921 Z v) ≤ s.aux_sym_1530 c ∧ AuxNs6603 (s.aux_sym_1530 c) fun p =>
      dist (A.auxDef_6224 p.1 w) ((𝒮 p).aux_decl_62 (aux_decl_921 Z (aux_sym_2231 p))) ≤ dist (A.auxDef_6224 p.1 v) ((𝒮 p).aux_decl_62 (aux_sym_2231 p)) + s.aux_sym_1530 c) := by
  obtain ⟨C', h_step_21568, hC'⟩ := aux_sym_5167.aux_sym_2357.subgroup_eventually_le_lem hA h₀ (c + 1) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [hC',
    aux_sym_5167.aux_sym_2357.eventually_le_lem_50 3 0 c (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_19 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_lt_lem_7]
    with s mean small hl ⟨_, _, pos, _⟩ 𝒮 Γ Z v R B aux_sym_2231 aux_sym_5944 aux_sym_6589 hR hB
  clear h_step_16647 h_step_21568
  rw [pow_zero, mul_one, add_zero] at small
  have h_step_23458 := pos (c + 1)
  obtain ⟨I, hI, hIP⟩ := ((Lift.eventually_filter_le_lem_116 aux_sym_5944 v h_step_23458).and
    (eventually_all.2 fun p => Lift.eventually_filter_le_lem_116 aux_sym_5944 (aux_sym_2231 p) h_step_23458)).exists
  have := Lift.of_finset_lem_45 Z I
  obtain ⟨w, hw, aux_sym_3679, h_step_34424⟩ := mean (Lift.subgroupFinsetDef_8 Z I) v R B aux_sym_6589 (hR.trans (pow_le_pow_right₀ hl c.le_succ)) hB
  refine ⟨w, hw, (dist_triangle _ _ _).trans ((add_le_add aux_sym_3679 hI).trans (by linarith)),
    h_step_34424.mono (by linarith) fun p h₁ => ?_⟩
  have h₂ := Lift.dist_le_of_subgroup_lem (Lift.subgroupFinsetDef_8 Z I) (A.auxDef_6224 p.1 v) ((𝒮 p).aux_decl_62 (aux_sym_2231 p))
  have h₃ := hIP p
  rw [← AuxNs2966.dist_eq_lem_118, AuxNs2966.eq_of_subgroup_lem_30] at h₃
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add_three h₁ h₂ h₃).trans (by linarith))
theorem _root_.aux_sym_5167.aux_sym_2357.aux_sym_1175 (c : ℕ)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C : ℝ)] (h_step_16647 : 30 * c + 79 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.be) : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ (𝒮 : aux_sym_5167.aux_sym_2357.AuxStruct302 A n C₀ s) (v : A.M.F) (R B : ℝ) (aux_sym_2231 : ∀ p, (𝒮 p).W.M.F),
    IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 → AuxNs6603 (s.aux_sym_1530 c) fun p =>
      aux_sym_2804 (aux_sym_10645 (aux_sym_2231 p)) ≤ dist (A.auxDef_6224 p.1 v) ((𝒮 p).aux_decl_62 (aux_sym_2231 p)) + s.aux_sym_1530 c := by
  obtain ⟨C', h_step_21568, hC'⟩ := aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_13 (n := n) hA h₀ (c + 1) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))
  filter_upwards [hC',
    aux_sym_5167.aux_sym_2357.eventually_le_lem_50 2 0 c (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_19 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_lt_lem_7]
    with s proj small hl ⟨_, _, pos, anti⟩ 𝒮 v R B aux_sym_2231 aux_sym_6589 hR hB
  clear h_step_16647 h_step_21568
  rw [pow_zero, mul_one, add_zero] at small
  obtain ⟨w, -, aux_sym_3679, h_step_34424⟩ := proj 𝒮 (fun _ => ()) v R B aux_sym_2231 ⟨∅, fun _ _ _ => rfl⟩ aux_sym_6589
    (hR.trans (pow_le_pow_right₀ hl c.le_succ)) hB
  rw [aux_eq_lem_8332, (aux_iff_lem_2107 v).1 (aux_lem_17726 aux_sym_6589.mean)] at aux_sym_3679
  refine h_step_34424.mono (anti c.le_succ) fun p h => ?_
  rw [aux_eq_lem_8332] at h
  have := dist_triangle_left ((𝒮 p).aux_decl_62 (aux_sym_10645 (aux_sym_2231 p))) 0 (A.auxDef_6224 p.1 w)
  rw [← aux_sym_2804, ← aux_sym_2804, ((𝒮 p).aux_eq_lem_14053 _).2, (aux_eq_lem_3563 p.1 w).2, aux_sym_2804.eq_1 w] at this
  linarith
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_12 (c : ℕ)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C : ℝ)] (h_step_16647 : 36 * c + 183 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.be) : ∃ C' : ℕ, C' = 36 * c + 183 ∧ (∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ (𝒮 : aux_sym_5167.aux_sym_2357.AuxStruct302 A n C₀ s) {q q' : ℕ} (B : Box q q') (z : A.M.F)
    (R D : ℝ) (aux_sym_2814 : ∀ p, (𝒮 p).W.M.F), 2 ≤ q → 2 ≤ q' → Real.log q + Real.log q' ≤ (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ 2 → IsRat d z R D →
    R ≤ s.lam ^ c → D ≤ s.J → (∀ p, aux_sym_34 (aux_sym_352 B.X B.Y) (aux_sym_2814 p)) →
    ∃ w, IsRat d w (3 * R + 3 * s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ 2) (3 * D + s.lam ^ C') ∧ dist w (aux_decl_921 B.X w) ≤ s.aux_sym_1530 c ∧
      aux_sym_2804 w ≤ 3 * aux_sym_2804 z + 2 * s.lam * √(Real.log q + Real.log q') + 20 ∧ AuxNs6603 (s.aux_sym_1530 c) fun p =>
        let e := 3 * dist (A.auxDef_6224 p.1 z) ((𝒮 p).aux_decl_62 (aux_sym_2814 p)) + 20
        let u := aux_sym_5078 (nnrealDef_214 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam) B (aux_sym_2814 p)
        dist (B.g 6 • A.auxDef_6224 p.1 w) ((𝒮 p).aux_decl_62 (aux_decl_921 B.aux_sym_9640 u)) ≤ e ∧ aux_sym_2804 (aux_sym_10645 u) ≤ e ∧ aux_sym_2804 (aux_sym_10645 (aux_decl_921 B.aux_sym_9640 u)) ≤ e) := by
  obtain ⟨C₁, h_step_21568, pre⟩ := aux_sym_5167.aux_sym_2357.zmod_eventually_le_lem_2 hA h₀ (c + 3) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))
  obtain ⟨C₂, h_step_5753, proj⟩ := aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_13 (n := n) hA h₀ (c + 3) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))
  set m := C₁ + C₂
  refine ⟨m + 1, by omega, ?_⟩
  filter_upwards [pre,
    proj,
    aux_sym_5167.aux_sym_2357.aux_sym_1175 (n := n) hA h₀ (c + 3) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_58 h₀,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_19 18 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.aux_lem_28924 1 2 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.aux_lem_1510 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_51 3 m (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_14 2 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_50 5 0 c (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_lt_lem_7]
    with s pre proj aux_sym_1175 aux_sym_650 hl aux_sym_4070 ht hm aux_sym_5952 small ⟨_, _, pos, anti⟩ 𝒮 q q' B z R D aux_sym_2814 hq hq' aux_sym_6188 hz hR hD fix
  clear h_step_16647 h_step_21568 h_step_5753
  have h1 : 1 ≤ s.lam := by linarith
  have aux_sym_9569 : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h1
  have h_step_31902 : s.aux_sym_1530 (c + 3) ≤ 1 := by simpa [Sc.aux_sym_1530] using anti (Nat.zero_le (c + 3))
  have h_step_28 : 5 * s.aux_sym_1530 (c + 3) ≤ s.aux_sym_1530 c := by
    rw [pow_zero, mul_one] at small
    linarith [anti (show c + 0 + 1 ≤ c + 3 by omega)]
  have step : ∀ a, 18 * s.lam ^ a ≤ s.lam ^ (a + 1) := fun a => by
    rw [pow_succ, mul_comm]
    gcongr
  have pm : s.lam ^ C₁ ≤ s.lam ^ m ∧ s.lam ^ C₂ ≤ s.lam ^ m ∧ 0 ≤ s.lam ^ m :=
    ⟨aux_sym_9569 (by omega), aux_sym_9569 (by omega), by positivity⟩
  have low : 18 ≤ s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ 2 := hl.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ ht))
  have range : 3 * R + 3 * s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ 2 ≤ s.lam ^ (c + 3) := by
    nlinarith [step c, step (c + 2), aux_sym_9569 (show c + 1 ≤ c + 2 by omega), aux_sym_9569 (show 2 ≤ c + 2 by omega),
      mul_le_mul_of_nonneg_left aux_sym_4070 (show 0 ≤ s.lam by linarith), pow_nonneg (show 0 ≤ s.lam by linarith) c]
  have height : 3 * D + 3 * s.lam ^ m ≤ 2 * s.J ^ 2 := by nlinarith
  rw [← Lift.log_eq_lem_13 B hq hq'] at aux_sym_6188 ⊢
  obtain ⟨v, h_step_40236, h_step_16933, h_step_28242⟩ := pre (fun i => B.g (aux_sym_1186 i) • z) R D B.I (nnrealDef_214 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam) (fun _ => hz.g hA _)
    (hR.trans (aux_sym_9569 (by omega))) hD aux_sym_6188 (aux_sym_5167.aux_sym_2357.aux_le_lem_6638 (by linarith))
  obtain ⟨u, h_step_18533, h_step_44979, h_step_52320⟩ := proj 𝒮 (aux_sym_9859 B.I) v _ _ (fun p => aux_sym_5944 p.1 (fun i => (aux_sym_1186 i : ℤ))
    (fun i => B.g (aux_sym_1186 i) • aux_sym_2814 p) 6 ⊞₂ nnrealDef_214 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam • finsetDef_215 (𝒮 p).W B.I) (of_finset_lem_335 _).1 h_step_40236 (by linarith)
    (by linarith)
  have h_step_18210 : Loc B.aux_sym_9640 := Loc.aux_decl_574 ⟨_, finset_lem_55 q B.aux_sym_7812⟩ _
  obtain ⟨w, h_step_50519, h_step_32571, h_step_45367⟩ := proj 𝒮 B.aux_sym_9640 u _ _ (fun p => aux_sym_5078 (nnrealDef_214 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam) B (aux_sym_2814 p)) h_step_18210 h_step_18533
    (by linarith) (by linarith)
  have h_step_43108 := aux_sym_1175 𝒮 u _ _ (fun p => aux_sym_5078 (nnrealDef_214 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam) B (aux_sym_2814 p)) h_step_18533 (by linarith) (by linarith)
  have h_step_1389 := aux_sym_1175 𝒮 w _ _ (fun p => aux_decl_921 B.aux_sym_9640 (aux_sym_5078 (nnrealDef_214 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam) B (aux_sym_2814 p))) h_step_50519 (by linarith) (by linarith)
  refine ⟨(B.g 6)⁻¹ • w, (h_step_50519.g hA _).mono (by linarith) (by linarith [step m]), ?_, ?_,
    ((((h_step_28242.aux_decl_400 h_step_52320).aux_decl_400 h_step_45367).aux_decl_400 h_step_43108).aux_decl_400 h_step_1389).mono (by linarith) ?_⟩
  ·
    have cc := (aux_lem_5172 (X := A.M.F) B.aux_sym_9640).1.aux_sym_571 (aux_lem_5172 B.aux_sym_9640).2
    rw [← _root_.dist_smul (B.g 6), aux_eq_lem_10587, smul_inv_smul]
    exact ((AuxNs355.dist_le_lem_261 cc w (AuxNs355.aux_sym_5184 cc u)).trans h_step_32571).trans (by linarith [pos (c + 3)])
  · have aux_sym_10007 : ∀ (g : auxDef_4947) (y : A.M.F), aux_sym_2804 (g • y) = aux_sym_2804 y := fun g y => by
      rw [aux_sym_2804, aux_sym_2804, ← _root_.dist_smul g y, aux_sym_9332]
    have h₁ := Lift.aux_le_lem_8409 B.aux_sym_9640 u
    have h₂ := Lift.aux_le_lem_8409 (aux_sym_9859 B.I) v
    simp only [aux_sym_10007, Fin.sum_univ_three] at h_step_16933 ⊢
    unfold aux_sym_2804 at h₁ h₂ h_step_16933 ⊢
    linarith [dist_triangle w (aux_decl_921 B.aux_sym_9640 u) 0, dist_triangle u (aux_decl_921 (aux_sym_9859 B.I) v) 0]
  · rintro p ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩
    have h₁ := h₁ fun i => (𝒮 p).aux_decl_62 (B.g (aux_sym_1186 i) • aux_sym_2814 p)
    rw [← Lift.of_nnreal_lem_339 B hq hq' (aux_sym_650 p) _ (fix p), AuxNs2966.aux_eq_lem_1073, AuxNs2966.eq_of_nnreal_lem_250, AuxNs2966.eq_of_finset_lem_386,
      AuxNs2966.eq_of_zmod_lem_85 _ (zmod_injective_lem (aux_sym_650 p))] at h₂
    have aux_sym_5829 : ∀ g : auxDef_4947, dist (A.auxDef_6224 p.1 (g • z)) ((𝒮 p).aux_decl_62 (g • aux_sym_2814 p)) = dist (A.auxDef_6224 p.1 z) ((𝒮 p).aux_decl_62 (aux_sym_2814 p)) :=
      fun g => by rw [aux_eq_lem_8263, AuxNs2966.aux_eq_lem_13208, _root_.dist_smul]
    simp only [aux_sym_5829, Fin.sum_univ_three] at h₁
    have h₂ := h₂.trans (add_le_add_left h₁ _)
    rw [aux_eq_lem_8263, smul_inv_smul]
    exact ⟨by linarith, by linarith [pos (c + 3)], by linarith⟩
end aux_sym_4249.aux_sym_1256
