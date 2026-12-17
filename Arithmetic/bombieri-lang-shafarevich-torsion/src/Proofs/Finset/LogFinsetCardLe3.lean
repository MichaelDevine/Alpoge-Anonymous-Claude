module

public import Proofs.Finset.FinsetOption2
import Proofs.Finset.FinsetCardSumEq9
import Proofs.Topology.TendstoNhdsFilterLe5
import Proofs.Finset.LogFinsetCardEq4
import Proofs.Finset.LogFinsetCardNeZero
import Proofs.Convex.ConvexFinsetOptionLe

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs4664
variable {V X I G : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I] [Nonempty I]
  [Group G] [MulAction G I] [MulAction.IsPretransitive G I]
variable (F : Flat) {T : (V → X) → ℚ} {u : V} {c : X → I} {y : V → AuxNs119} {a p b : AuxNs119}

theorem log_card_le_lem_51 (hG : AuxNs3684 G T u c) (h0 : T ≠ 0) (ha : a ∈ segment ℝ (y u) p) (hp : p ∈ segment ℝ (y u) b)
    (mid : p = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) {R : ℕ} (hR : Fintype.card I < 2 ^ R) :
    (F.g (optionDef_142 p y) - F.g (optionDef_142 a y)) * Real.log (Fintype.card I) -
        (F.g (optionDef_142 p y) * Real.log 2 + 2 * F.g (optionDef_142 p y) * Real.log R) ≤
      F.val (aux_sym_2072 (optionDef_22 T u c) (optionDef_142 b y)) - F.val (aux_sym_2072 (optionDef_22 T u c) (optionDef_142 p y)) := by
  obtain ⟨m, w, A, hm, hm', hA, hinj⟩ := finset_card_le_lem_51 G I
  have hN : 0 < Fintype.card I := Fintype.card_pos
  have m0 : 0 < m := by omega
  have : Nonempty (Fin m) := ⟨⟨0, m0⟩⟩
  have start := (log_card_le_lem_7 F.toAuxStruct18 w T u c y a p).trans (add_le_add_left (aux_le_lem_115 T u c F ha) _)
  have stop := (log_card_le_lem_113 F.toAuxStruct18 w T u c y b p hG).trans
    (add_le_add_left ((aux_lem_10216 T u c F.toAuxStruct18 y b p).trans (aux_le_lem_115 T u c F hp)) _)
  have middle := log_card_le_of_finset_lem_8 F.toAuxStruct18 w u c y p A hinj fun j => log_ne_zero_of_finset_card_lem F.toAuxStruct18 u c hG h0 (hA j) hR (optionDef_142 p y)
  have conv := (convex_of_option_lem F (aux_decl_96 w T u c) (optionDef_142 p y)).2 (Set.mem_univ a) (Set.mem_univ b)
    one_half_pos.le one_half_pos.le (add_halves 1)
  simp only [← mid, smul_eq_mul] at conv
  rw [Fintype.card_fin] at start stop middle
  have m0' : (0 : ℝ) < m := by exact_mod_cast m0
  have up : Real.log m ≤ Real.log (Fintype.card I) := Real.log_le_log m0' (by exact_mod_cast hm')
  have down : Real.log (Fintype.card I) ≤ Real.log 2 + Real.log m := by
    rw [← Real.log_mul two_ne_zero m0'.ne']
    exact Real.log_le_log (by exact_mod_cast hN) (by exact_mod_cast hm)
  have h₁ := mul_le_mul_of_nonneg_left up (F.aux_sym_342 (optionDef_142 a y))
  have h₂ := mul_le_mul_of_nonneg_left down (F.aux_sym_342 (optionDef_142 p y))
  simp only [optionDef_27] at start stop middle
  linarith

omit [Fintype I] [DecidableEq I] [Nonempty I] in
theorem aux_lem_7491 (k : ℕ) : MulAction.IsPretransitive (Fin k → G) (Fin k → I) := ⟨fun i z => by
  choose g hg using fun n => MulAction.exists_smul_eq G (i n) (z n)
  exact ⟨g, funext hg⟩⟩

omit [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I] [Nonempty I]
  [MulAction.IsPretransitive G I] in
theorem AuxNs3684.aux_sym_9569 (hG : AuxNs3684 G T u c) (k : ℕ) : AuxNs3684 (Fin k → G) (aux_sym_9569 k T) u fun (x : Fin k → X) n => c (x n) := by
  choose r hT hc using hG
  refine fun g => ⟨fun v x n => r (g n) v (x n), fun x => ?_, fun x => funext fun n => hc ..⟩
  exact prod_congr rfl fun n _ => hT (g n) fun v => x v n

omit [Nonempty I] in
theorem of_option_lem_10 (T : (V → X) → ℚ) (u : V) (c : X → I) (y' : Option V → AuxNs119) (k : ℕ) :
    F.val (aux_sym_2072 (optionDef_22 (aux_sym_9569 k T) u fun (x : Fin k → X) n => c (x n)) y') =
      k * F.val (aux_sym_2072 (optionDef_22 T u c) y') := by
  rw [← F.pow]
  refine F.congr (AuxNs2333.aux_lem_132 (fun _ => (Equiv.arrowProdEquivProdArrow ..).symm) fun z => ?_) y'
  simp [optionDef_22, aux_sym_4249.aux_sym_9569, prod_ite_zero, funext_iff]

theorem aux_sym_302 (hG : AuxNs3684 G T u c) (h0 : T ≠ 0) (ha : a ∈ segment ℝ (y u) p) (hp : p ∈ segment ℝ (y u) b)
    (mid : p = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) :
    (F.g (optionDef_142 p y) - F.g (optionDef_142 a y)) * Real.log (Fintype.card I) ≤
      F.val (aux_sym_2072 (optionDef_22 T u c) (optionDef_142 b y)) - F.val (aux_sym_2072 (optionDef_22 T u c) (optionDef_142 p y)) := by
  have hN : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  rw [← sub_nonpos]
  refine le_of_log_lem_14 (C := F.g (optionDef_142 p y) * Real.log 2 + 2 * F.g (optionDef_142 p y) * Real.log (Fintype.card I))
    (D := 2 * F.g (optionDef_142 p y)) fun k hk => ?_
  have hR : Fintype.card (Fin k → I) < 2 ^ (Fintype.card I * k) := by
    rw [Fintype.card_fun, Fintype.card_fin, pow_mul]
    exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by omega)
  have := aux_lem_7491 (G := G) (I := I) k
  have h := log_card_le_lem_51 F (hG.aux_sym_9569 k) (aux_sym_9249 h0 k) ha hp mid hR
  have hk' : (k : ℝ) ≠ 0 := by positivity
  rw [of_option_lem_10, of_option_lem_10, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow,
    Nat.cast_mul, Real.log_mul hN.ne' hk'] at h
  linarith

end aux_sym_4249.AuxNs65.AuxNs4664
