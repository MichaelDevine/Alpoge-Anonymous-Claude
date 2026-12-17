module

public import Proofs.Topology.FilterNormLog
public import Proofs.Finset.ExpFinsetSum
import Proofs.Finset.ExpFinsetCard5
import Proofs.Finset.LogFinsetCard4

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65
variable {V : Type} {aux_sym_10136 Wo h_step_8244 h_step_9348 : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (aux_sym_10136 v)]
  [∀ v, Fintype (Wo v)] [∀ v, Fintype (h_step_8244 v)] [∀ v, Fintype (h_step_9348 v)]

theorem AuxNs3219.aux_decl_757 {S : (∀ v, aux_sym_10136 v × Wo v) → ℚ} {T : (∀ v, h_step_8244 v × h_step_9348 v) → ℚ} {ord : V → ℕ} {h h' : ℝ}
    (hS : AuxNs3219 S ord h) (hT : AuxNs3219 T ord h') : AuxNs3219 (aux_decl_757 S T) ord (h + h') :=
  AuxNs3701.aux_lem_29696 hS hT

theorem AuxNs3219.aux_decl_788 {T : (∀ v, aux_sym_10136 v × Wo v) → ℚ} {ord : V → ℕ} {h : ℝ} (hT : AuxNs3219 T ord h) (n : ℕ) :
    AuxNs3219 (aux_decl_788 n T) ord (n * h) :=
  AuxNs3701.aux_lem_14891 hT n

theorem of_exp_sum_lem {T : (∀ v, aux_sym_10136 v × Wo v) → ℚ} {ord : V → ℕ} (h_step_26621 : Function.Injective ord) (t : V)
    (ht : ∀ v ≠ t, ord t < ord v) [Subsingleton (aux_sym_10136 t)] (hW : ∀ v ≠ t, Subsingleton (Wo v)) {h : ℝ}
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(T x : ℝ)| ≤ Real.exp h) : AuxNs3219 T ord h :=
  AuxNs3701.of_exp_sum_lem h_step_26621 t ht hW hh

variable {T : (∀ v, aux_sym_10136 v × Wo v) → ℚ} {m R ν : ℕ}
  {u : (V → Fin m) → (Fin ν → (∀ v, aux_sym_10136 v) × Fin R) → Fin ν → ∀ v, Wo v}
  {θ : (V → Fin m) → (Fin ν → (∀ v, aux_sym_10136 v) × Fin R) → ℚ}

theorem aux_lem_15708 (hT : Integral T) (hθ : ∀ b z, θ b z = 0 ∨ θ b z = 1) :
    Integral (((prodDef_28 T m R).aux_sym_9569 ν).aux_decl_17 u θ) := fun x => by
  rw [AuxNs3701.aux_lem_29266]
  simpa using AuxNs3701.sum_eq_lem_444 (N := 1) (e := fun _ => 0) (fun q a v i => ((a i).1 v, u q a i v)) hθ
    (fun _ w => by simpa using hT.aux_sym_9569 ν w) x

theorem exp_log_le_lem_94 {ord : V → ℕ} {h : ℝ} (hT : AuxNs3219 T ord h) (hR : 0 < R)
    (hθ : ∀ b z, θ b z = 0 ∨ θ b z = 1) (x) : |((((prodDef_28 T m R).aux_sym_9569 ν).aux_decl_17 u θ x : ℚ) : ℝ)| ≤
      Real.exp (ν * (m + 1) ^ Fintype.card V * (h + Real.log R)) := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  rw [AuxNs3701.aux_lem_24157]
  refine (AuxNs3701.exp_card_le_of_sum_lem (hT.aux_decl_788 ν) (by positivity) _ hθ (fun _ => AuxNs3701.sum_lem_27) _).trans ?_
  have nodes : ((R : ℝ) ^ ν) ^ m ^ Fintype.card V ≤ (R ^ ν) ^ (m + 1) ^ Fintype.card V :=
    pow_le_pow_right₀ (one_le_pow₀ hR') (Nat.pow_le_pow_left m.le_succ _)
  refine (mul_le_mul_of_nonneg_left nodes (by positivity)).trans_eq ?_
  rw [← mul_pow, Real.exp_nat_mul, ← mul_pow, ← pow_mul, ← Real.exp_log (zero_lt_one.trans_le hR'), ← Real.exp_add,
    ← Real.exp_nat_mul, Real.log_exp]
  push_cast
  rfl

set_option linter.unusedVariables false in
theorem exp_log_ne_zero_lem_8 (F : Flat) (y : V → AuxNs119) (hT : Integral T) (h0 : T ≠ 0) {Y : (∀ v, aux_sym_10136 v × Wo v) → ℚ}
    (hY : Integral Y) {N : ℕ} (hN : ∀ x, ∃ n : ℤ, T x - Y x = N * n) {η κ : ℝ} (hη : 0 ≤ η) (hκ : κ ∈ Set.Icc 0 1)
    (hF : Y ≠ 0 → F.val (aux_sym_2072 Y y) ≤ F.val (aux_sym_2072 T y) - η) (m R : ℕ) :
    ∃ H : ℝ, ∀ (ν : ℕ) u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) →
      ∃ a : (∀ s : aux_sym_311 V m, Fin ν → aux_sym_10136 s.1.2 × Wo s.1.2) → ℚ, Integral a ∧ (∀ x, |(a x : ℝ)| ≤ Real.exp (H * ν)) ∧
        (∀ x, ∃ n : ℤ, ((prodDef_28 T m R).aux_sym_9569 ν).aux_decl_17 u θ x - a x =
          N ^ ⌊(1 - κ) * (ν * (m + 1) ^ Fintype.card V)⌋₊ * n) ∧
        (a ≠ 0 → F.val (aux_sym_2072 a fun s => sumDef_135 y s.1) ≤
          ν * (m + 1) ^ Fintype.card V * (F.val (aux_sym_2072 T y) + Flat.aux_sym_9435 y * Real.log 4 - κ * η) +
            (Flat.aux_sym_9435 fun s : aux_sym_311 V m => sumDef_135 y s.1) * ((m + 1) ^ Fintype.card V * Real.log (ν + 1))) := by
  set E := T - Y with hE
  have h_step_42701 : T = Y + E := (add_sub_cancel Y T).symm
  have h_step_685 : Integral E := fun x => let ⟨n, hn⟩ := hN x; ⟨N * n, by simpa [hE] using hn⟩
  let M : ℝ := ∑ x, (|(Y x : ℝ)| + |(E x : ℝ)|)
  have hM (x) : |(Y x : ℝ)| + |(E x : ℝ)| ≤ M :=
    single_le_sum (f := fun x => |(Y x : ℝ)| + |(E x : ℝ)|) (fun _ _ => by positivity) (mem_univ x)
  let C : ℝ := Fintype.card ((∀ v, aux_sym_10136 v) × Fin R)
  let D : ℝ := C ^ m ^ Fintype.card V * (2 * M) ^ (m + 1) ^ Fintype.card V
  refine ⟨Real.log (D + 1), fun ν u θ hθ => ⟨AuxNs3701.aux_sym_9164 Y E (fun q a v i => ((a i).1 v, u q a i v)) θ
    (κ * (ν * (m + 1) ^ Fintype.card V)), AuxNs3701.aux_lem_18193 _ hθ hY h_step_685 _, fun x => ?_, fun x => ?_, fun ha => ?_⟩⟩
  · refine (AuxNs3701.card_le_lem_317 _ hθ hM (by positivity) _ x).trans ?_
    rw [mul_comm _ (ν : ℝ), Real.exp_nat_mul, Real.exp_log (by positivity), Fintype.card_fun, Fintype.card_fin,
      Nat.cast_pow, ← pow_mul, mul_comm ν, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) ν
  · rw [AuxNs3701.aux_lem_29266, show aux_sym_9569 ν T = aux_sym_9569 ν (Y + E) from congrArg _ h_step_42701]
    refine AuxNs3701.of_card_lem_106 _ hθ hY hN ?_ x
    have := Nat.floor_le (a := (1 - κ) * (ν * (m + 1) ^ Fintype.card V))
      (mul_nonneg (sub_nonneg.2 hκ.2) (by positivity))
    linarith
  · have hg : 0 ≤ F.g y * Real.log 2 := mul_nonneg (F.aux_sym_342 y) (Real.log_nonneg one_le_two)
    refine (AuxNs3701.log_card_le_lem_79 _ F y (β := F.val (aux_sym_2072 T y) + F.g y * Real.log 2) hη (fun h => by linarith [hF h])
      (AuxNs3701.log_le_lem_497 F.toAuxStruct18 y fun h => by linarith [hF h]) ha).trans_eq ?_
    rw [AuxNs3701.aux_eq_lem_10962, AuxNs3701.aux_eq_lem_10962, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring

end aux_sym_4249.AuxNs65
