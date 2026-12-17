module

public import Proofs.General.AuxLemmas1415
public import Proofs.Measure.MeasureLinearMapZmodEqZero3
public import Proofs.Measure.MeasurableMeasureSubmodule5
public import Proofs.General.NnrealEq13
public import Proofs.Topology.TendstoNhdsFilter25
public import Proofs.Measure.MeasureFilterDistDefs2
public import Proofs.Measure.MeasurableMeasureAlgHomDefs2
public import Proofs.Measure.MeasureZmodPrime81
public import Proofs.Measure.MeasureAlgHomSubgroup2

@[expose] public section

open Filter
noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129
open aux_sym_10207.AuxNs2450 aux_sym_4249 aux_sym_4249.aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_4249.AuxNs4096.AuxNs2134
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019)

variable {p : ℕ} [Fact p.Prime]

private theorem aux_lem_17766 (D e : ℕ) (t : aux_sym_7932 p) : auxDef_13542 (D + e) t ^ p ^ e = auxDef_13542 D t := by
  apply (iterateFrobeniusEquiv (aux_sym_7932 p) p D).injective
  conv_rhs => rw [auxDef_13542, RingEquiv.apply_symm_apply,
    ← (iterateFrobeniusEquiv (aux_sym_7932 p) p (D + e)).apply_symm_apply t]
  simp only [auxDef_13542, iterateFrobeniusEquiv_apply, iterateFrobenius_def, ← pow_mul, ← pow_add, add_comm e D]

private theorem aux_eq_lem_16611 (D e : ℕ) (a : ℝ) :
    auxDef_820 p (D + e) (a + 1 / (p : ℝ) ^ D) = auxDef_820 p (D + e) a + ((p ^ e : ℕ) : ℤ) := by
  have hq : (p : ℝ) ^ D ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  unfold auxDef_820
  rw [← Int.floor_add_natCast]
  congr 1
  rw [pow_add]
  push_cast
  field_simp

private def AuxNs6599 {K : Type} [Field K] {M : aux_sym_3844.{0} K} (N : AuxNs5727 M) (p D : ℕ) (u : (aux_sym_340 M)ˣ) : Prop :=
  ∃ φ : ℝ → Kˣ, AuxNs3632 φ ∧ AuxStruct325 p D φ ∧ u.1 = N.aux_sym_262 fun a => (φ a : K)

section Periodic
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {N : AuxNs5727 M} {D : ℕ}

omit [Fact p.Prime] in
private theorem AuxNs6599.aux_decl_130 {u : (aux_sym_340 M)ˣ} (h : AuxNs6599 N p D u) : AuxNs6599 N p D u⁻¹ := by
  obtain ⟨φ, hs, hper, hu⟩ := h
  refine ⟨fun a => (φ a)⁻¹, hs.map _, fun a => by simp only [hper a], Units.inv_eq_of_mul_eq_one_right ?_⟩
  beta_reduce
  rw [hu, AuxNs5727.aux_sym_262, AuxNs5727.aux_sym_262, ← aux_eq_lem_7004 (hs.map Units.val) (hs.map fun x : Kˣ => ((x⁻¹ : Kˣ) : K)),
    ← aux_eq_lem_3111 (C := N.aux_decl_89)]
  congr 1
  funext a
  simp

omit [Fact p.Prime] in
private theorem AuxNs6599.aux_sym_3679 {u : (aux_sym_340 M)ˣ} (h : AuxNs6599 N p D u) {c : ℝ} {y : M.F} (hy : N.aux_sym_122 p D c y) :
    aux_sym_7087 (auxDef_4375 u • y) y (c / (p : ℝ) ^ D) := by
  obtain ⟨φ, hs, hper, hu⟩ := h
  obtain ⟨ψ, hs', h_step_12871, hu'⟩ := AuxNs6599.aux_decl_130 ⟨φ, hs, hper, hu⟩
  refine aux_iff_lem_300.2 ⟨?_, ?_⟩
  · rw [hu]
    exact hy _ (hs.map _) fun a => by simp only [hper a]
  · rw [hu']
    exact hy _ (hs'.map _) fun a => by simp only [h_step_12871 a]
end Periodic

section aux_sym_8238
variable {m : ℕ} {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} (X : AuxNs2134 m Ω κ)

private theorem aux_lem_23882 (D e : ℕ) (s : (aux_sym_7932 p)ˣ) :
    AuxNs6599 (X.aux_sym_1545 0) p D (((X.aux_sym_1545 0).tor p D (s ^ p ^ e))⁻¹ * (X.aux_sym_1545 0).tor p (D + e) s) := by
  refine ⟨fun a => s ^ (auxDef_820 p (D + e) a - ((p ^ e : ℕ) : ℤ) * auxDef_820 p D a),
    ((AuxNs3632.aux_lem_555 (measurable_id.mul_const _).floor).map₂ (AuxNs3632.aux_lem_555 (measurable_id.mul_const _).floor)
      fun k k' : ℤ => s ^ (k - ((p ^ e : ℕ) : ℤ) * k')), fun a => ?_, ?_⟩
  · have h0 := aux_eq_lem_16611 (p := p) D 0 a
    rw [add_zero, pow_zero, Nat.cast_one] at h0
    simp only
    rw [aux_eq_lem_16611, h0]
    congr 1
    ring
  · rw [Units.val_mul, ← map_inv, AuxNs5727.aux_eq_lem_13575, AuxNs5727.aux_eq_lem_13575, AuxNs5727.aux_sym_262, AuxNs5727.aux_sym_262, ← aux_eq_lem_7004]
    · congr 1
      funext a
      simp only [Pi.mul_apply]
      rw [← Units.val_zpow_eq_zpow_val, ← Units.val_zpow_eq_zpow_val, ← Units.val_mul]
      congr 1
      rw [inv_zpow', ← zpow_natCast, ← zpow_mul, ← zpow_add]
      congr 1
      push_cast
      ring
    · exact (AuxNs3632.aux_lem_555 (measurable_id.mul_const _).floor).map _
    · exact (AuxNs3632.aux_lem_555 (measurable_id.mul_const _).floor).map _

private theorem aux_lem_4682 (D e : ℕ) (w : aux_sym_7019 p m) (t : aux_sym_7932 p) : ∃ u : (aux_sym_340 Ω)ˣ, AuxNs6599 (X.aux_sym_1545 0) p D u ∧
    X.aux_sym_9676 0 w (D + e) (auxDef_13542 (D + e) t) = auxDef_4375 u⁻¹ * X.aux_sym_9676 0 w D (auxDef_13542 D t) * auxDef_4375 u := by
  by_cases ht : auxDef_13542 (D + e) t = 0
  · have ht' : auxDef_13542 D t = 0 := by rw [← aux_lem_17766 D e, ht, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
    refine ⟨1, ⟨fun _ => 1, AuxNs3632.const _, fun _ => rfl, ?_⟩, ?_⟩
    · simp only [Units.val_one]
      exact (aux_eq_lem_3111 (C := (X.aux_sym_1545 0).aux_decl_89)).symm
    · rw [ht, ht', aux_sym_10530, aux_sym_10530, inv_one, map_one, one_mul, one_mul]
  · set s := Units.mk0 _ ht
    have hr : auxDef_13542 D t ≠ 0 := by
      rw [← aux_lem_17766 D e]
      exact pow_ne_zero _ ht
    have hrs : Units.mk0 _ hr = s ^ p ^ e := Units.ext (by simp [s, aux_lem_17766])
    refine ⟨_, aux_lem_23882 X D e s, ?_⟩
    simp only [AuxNs2134.aux_sym_9676, ht, hr, ↓reduceDIte, hrs, map_mul, map_inv]
    group
    rfl

private theorem eq_of_list_lem_136 (D : ℕ) (l : aux_sym_7019 p m × aux_sym_7932 p) (u : List (aux_sym_7019 p m × aux_sym_7932 p)) :
    X.aux_sym_9569 D (listDef_31 D (l :: u)) = X.aux_sym_9676 0 l.1 D (auxDef_13542 D l.2) • X.aux_sym_9569 D (listDef_31 D u) := by
  simp only [aux_sym_9569, aux_sym_10449, listDef_31, List.map_cons, List.prod_cons, mul_smul]

private theorem eventually_filter_exists_of_list_lem (u : List (aux_sym_7019 p m × aux_sym_7932 p)) :
    ∃ c : ℝ, ∀ᶠ D in atTop, (X.aux_sym_1545 0).aux_sym_122 p D c (X.aux_sym_9569 D (listDef_31 D u)) := by
  obtain ⟨c, hc⟩ := X.aux_lem_19074 (u.map fun l => (l.1, fun k : ℕ => auxDef_13542 k l.2))
  refine ⟨c, hc.mono fun D hD => ?_⟩
  have e : X.aux_decl_298 (u.map fun l => (l.1, fun k : ℕ => auxDef_13542 k l.2)) D D = X.aux_sym_9569 D (listDef_31 D u) := by
    simp only [aux_decl_298, AuxNs2790.at, listDef_31, List.map_map]
    rfl
  exact e ▸ hD D

private theorem aux_lem_19188 : eventuallyFilterListDef_2 X := by
  intro u
  induction u with
  | nil =>
    refine ⟨0, Eventually.of_forall fun D D' _ => ?_⟩
    rw [zero_div]
    exact aux_sym_7087.aux_sym_169 _ le_rfl
  | cons l u ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨c₁, h₁⟩ := eventually_filter_exists_of_list_lem X u
    obtain ⟨c₂, h₂⟩ := eventually_filter_exists_of_list_lem X (l :: u)
    refine ⟨c₂ + 3 * (c₁ + 3 * C), ?_⟩
    filter_upwards [hC, h₁, h₂] with D hC h₁ h₂ D' hD'
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hD'
    obtain ⟨v, aux_sym_6589, hg⟩ := aux_lem_4682 X D e l.1 l.2
    rw [eq_of_list_lem_136] at h₂ ⊢
    rw [eq_of_list_lem_136, hg, mul_smul, mul_smul]
    have hxy := hC (D + e) hD'
    have n₁ := (aux_sym_6589.aux_sym_3679 (h₁.aux_sym_3679 hxy)).trans hxy.symm
    have n₃ : aux_sym_7087 (X.aux_sym_9676 0 l.1 D (auxDef_13542 D l.2) • auxDef_4375 v • X.aux_sym_9569 (D + e) (listDef_31 (D + e) u))
        (X.aux_sym_9676 0 l.1 D (auxDef_13542 D l.2) • X.aux_sym_9569 D (listDef_31 D u)) ((c₁ + 3 * C) / (p : ℝ) ^ D) :=
      (n₁.smul _).mono (le_of_eq (by ring))
    have n₄ := aux_sym_6589.aux_decl_130.aux_sym_3679 (h₂.aux_sym_3679 n₃.symm)
    exact (n₃.symm.trans n₄.symm).mono (le_of_eq (by ring))
end aux_sym_8238

theorem aux_lem_9103 : auxDef_5936 := fun _ _ _ _ _ X _ => aux_lem_19188 X

end aux_sym_10207.AuxNs2450.AuxNs4129
