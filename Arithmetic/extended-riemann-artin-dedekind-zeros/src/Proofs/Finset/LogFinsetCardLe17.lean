module

public import Proofs.Finset.FinsetOption4
import Proofs.Finset.FinsetCardSumEq25
import Proofs.Topology.TendstoNhdsFilterLe22
import Proofs.Finset.LogFinsetCardEq10
import Proofs.Finset.LogFinsetCardNeZero2
import Proofs.Convex.ConvexFinsetOptionLe2

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs4664
variable {V X I G : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I]
  [Nonempty I] [Group G] [MulAction G I] [MulAction.IsPretransitive G I]
variable (F : Flat) {T : (V → X) → ℚ} {u : V} {c : X → I} {y : V → AuxNs119} {a p b : AuxNs119}

theorem log_card_le_lem_51 (hG : AuxNs3684 G T u c) (h0 : T ≠ 0) (ha : a ∈ segment ℝ (y u) p)
    (hp : p ∈ segment ℝ (y u) b) (mid : p = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) {R : ℕ}
    (hR : Fintype.card I < 2 ^ R) :
    (F.g (optionDef_142 p y) - F.g (optionDef_142 a y)) * Real.log (Fintype.card I) -
        (F.g (optionDef_142 p y) * Real.log 2 + 2 * F.g (optionDef_142 p y) * Real.log R) ≤
      F.val (aux_sym_2072 (optionDef_22 T u c) (optionDef_142 b y)) -
        F.val (aux_sym_2072 (optionDef_22 T u c) (optionDef_142 p y)) := by
  obtain ⟨m, w, A, h_step_15217, h_step_24723, hA, hinj⟩ := finset_card_le_lem_51 G I
  have hm : 0 < m := by have := Fintype.card_pos (α := I); omega
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have h_step_8070 := (convex_of_option_lem F (aux_decl_96 w T u c) (optionDef_142 p y)).2 (Set.mem_univ a)
    (Set.mem_univ b) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [← mid, smul_eq_mul] at h_step_8070
  have hmid := log_card_le_of_finset_lem_8 F.toAuxStruct18 w u c y p A hinj fun j =>
    log_ne_zero_of_finset_card_lem F.toAuxStruct18 u c hG h0 (hA j) hR (optionDef_142 p y)
  have h1 := log_card_le_lem_7 F.toAuxStruct18 w T u c y a p
  have h2 := log_card_le_lem_113 F.toAuxStruct18 w T u c y b p hG
  have h3 := aux_le_lem_115 T u c F ha
  have h4 := aux_lem_10216 T u c F.toAuxStruct18 y b p
  have h5 := aux_le_lem_115 T u c F hp
  rw [Fintype.card_fin] at h1 h2 hmid
  have l1 : Real.log m ≤ Real.log (Fintype.card I) :=
    Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast h_step_24723)
  have aux_sym_1247 : Real.log (Fintype.card I) ≤ Real.log 2 + Real.log m := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast h_step_15217)
  nlinarith [mul_le_mul_of_nonneg_left l1 (F.aux_sym_342 (optionDef_142 a y)),
    mul_le_mul_of_nonneg_left aux_sym_1247 (F.aux_sym_342 (optionDef_142 p y))]

omit [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I] [Nonempty I]
  [MulAction.IsPretransitive G I] in
theorem AuxNs3684.aux_sym_9569 (hG : AuxNs3684 G T u c) (k : ℕ) :
    AuxNs3684 (Fin k → G) (aux_sym_9569 k T) u fun (x : Fin k → X) n => c (x n) := by
  intro g
  choose r hr hc using fun n => hG (g n)
  exact ⟨fun v x n => r n v (x n), fun x => Fintype.prod_congr _ _ fun n => hr n _,
    fun x => funext fun n => hc n (x n)⟩

omit [Nonempty I] in
theorem of_option_lem_10 (T : (V → X) → ℚ) (u : V) (c : X → I) (y' : Option V → AuxNs119) (k : ℕ) :
    F.val (aux_sym_2072 (optionDef_22 (aux_sym_9569 k T) u fun (x : Fin k → X) n => c (x n)) y') =
      k * F.val (aux_sym_2072 (optionDef_22 T u c) y') := by
  rw [← F.pow]
  refine (F.congr (AuxNs2333.aux_lem_132 (fun _ => Equiv.arrowProdEquivProdArrow _ _ _)
    fun x => ?_) y').symm
  simp [aux_sym_9569, optionDef_22, Finset.prod_ite_zero, funext_iff]

theorem aux_sym_302 (hG : AuxNs3684 G T u c) (h0 : T ≠ 0) (ha : a ∈ segment ℝ (y u) p)
    (hp : p ∈ segment ℝ (y u) b) (mid : p = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) :
    (F.g (optionDef_142 p y) - F.g (optionDef_142 a y)) * Real.log (Fintype.card I) ≤
      F.val (aux_sym_2072 (optionDef_22 T u c) (optionDef_142 b y)) -
        F.val (aux_sym_2072 (optionDef_22 T u c) (optionDef_142 p y)) := by
  have gp := F.aux_sym_342 (optionDef_142 p y)
  suffices h : (F.g (optionDef_142 p y) - F.g (optionDef_142 a y)) * Real.log (Fintype.card I) -
      (F.val (aux_sym_2072 (optionDef_22 T u c) (optionDef_142 b y)) -
        F.val (aux_sym_2072 (optionDef_22 T u c) (optionDef_142 p y))) ≤ 0 by linarith
  refine le_of_log_lem_14 (C := F.g (optionDef_142 p y) * (Real.log 2 + 2 * Real.log (Fintype.card I)))
    (D := 2 * F.g (optionDef_142 p y)) fun k hk => ?_
  have : MulAction.IsPretransitive (Fin k → G) (Fin k → I) :=
    ⟨fun x z => ⟨fun n => (MulAction.exists_smul_eq G (x n) (z n)).choose,
      funext fun n => (MulAction.exists_smul_eq G (x n) (z n)).choose_spec⟩⟩
  have hR : Fintype.card (Fin k → I) < 2 ^ (Fintype.card I * k) := by
    rw [Fintype.card_fun, Fintype.card_fin, pow_mul]
    exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by omega)
  have := log_card_le_lem_51 F (hG.aux_sym_9569 k) (aux_sym_9249 h0 k) ha hp mid hR
  rw [of_option_lem_10, of_option_lem_10, Fintype.card_fun, Fintype.card_fin] at this
  push_cast at this
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity)] at this
  nlinarith

end aux_sym_4249.AuxNs65.AuxNs4664
