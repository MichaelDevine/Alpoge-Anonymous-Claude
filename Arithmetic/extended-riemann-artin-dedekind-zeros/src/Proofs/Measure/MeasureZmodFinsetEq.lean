module

public import Proofs.ZMod.ZmodLt
import Proofs.Measure.MeasureFinsetCard2
import Proofs.Measure.MeasurableMeasureFinsetLe2

@[expose] public section

noncomputable section
open scoped BigOperators

namespace aux_sym_10207.aux_sym_141.AuxNs5544.Quot

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field aux_sym_10207.aux_sym_141.AuxNs5544

namespace AuxNs339

theorem zmod_eq_lem_180 {P M N : ℕ} [NeZero N] (hP : 0 < P) (hN : N = P * M) {Y q : ℤ} (hY : Y / P = q) :
    ((((Y : ZMod N).val / P : ℕ)) : ZMod M) = (q : ZMod M) := by
  subst hN
  have h_step_8033 : (P : ℤ) ≠ 0 := by exact_mod_cast hP.ne'
  have aux_sym_6589 : (((Y : ZMod (P * M)).val : ℕ) : ℤ) = Y % ((P * M : ℕ) : ℤ) := ZMod.val_intCast Y
  rw [← Int.cast_natCast, Int.natCast_div, aux_sym_6589, ← hY, ZMod.intCast_eq_intCast_iff_dvd_sub]
  have h1 : Y / (P : ℤ) = Y % ((P * M : ℕ) : ℤ) / P + M * (Y / ((P * M : ℕ) : ℤ)) := by
    have e : Y = Y % ((P * M : ℕ) : ℤ) + (P : ℤ) * (M * (Y / ((P * M : ℕ) : ℤ))) := by
      rw [Int.emod_def]
      push_cast
      ring
    conv_lhs => rw [e]
    exact Int.add_mul_ediv_left _ _ h_step_8033
  rw [h1]
  exact ⟨Y / ((P * M : ℕ) : ℤ), by ring⟩

theorem zmod_eq_lem_222 {n : ℕ} [NeZero n] {z : ℤ} (h0 : 0 ≤ z) (h1 : z < n) :
    (((z : ZMod n).val : ℕ) : ℤ) = z := by
  rw [ZMod.val_intCast, Int.emod_eq_of_lt h0 h1]

theorem sum_le_lem_240 {ι : Type} (s : Finset ι) (B : ι → aux_sym_1797 → Prop) :
    aux_sym_297 (fun ω => ∃ i ∈ s, B i ω) ≤ ∑ i ∈ s, aux_sym_297 (B i) := by
  have h : {ω | ∃ i ∈ s, B i ω} = ⋃ i ∈ s, {ω | B i ω} := by
    ext ω
    simp
  unfold aux_sym_297
  rw [h]
  exact MeasureTheory.measureReal_biUnion_finset_le s _

variable {S : AuxNs6424} {D : Type} [Fintype D] [DecidableEq D] (L : AuxNs4832 S D)

theorem aux_le_lem_8861 (j : ℕ) (ω : aux_sym_1797) (c : D) : 0 ≤ L.aux_sym_7132 j ω c := by
  unfold AuxNs4832.aux_sym_7132
  split_ifs <;> positivity

theorem aux_eq_lem_5401 (j : ℕ) (hj : j < S.r) (ω : aux_sym_1797) (c : D) :
    L.aux_sym_7132 (j + 1) ω c = ((L.A ω ⟨j, hj⟩ c).val : ℤ) := by
  rw [AuxNs4832.aux_sym_7132, dif_neg (Nat.succ_ne_zero j), dif_pos (by omega)]
  rfl

theorem aux_eq_lem_5622 (j : ℕ) (ω : aux_sym_1797) (c : D) (h0 : 0 ≤ L.aux_sym_7132 (j + 1) ω c + aux_sym_6061 (j + 1) * L.T (j + 1) ω c)
    (h1 : L.aux_sym_7132 (j + 1) ω c + aux_sym_6061 (j + 1) * L.T (j + 1) ω c < S.N (j + 1)) :
    aux_decl_1007 S.P (S.aux_sym_11007 j) (L.X' j ω) c = L.H j ω c := by
  have hP : (0 : ℤ) < S.P := by exact_mod_cast AuxNs362.aux_lem_3482 S
  obtain ⟨t, ht⟩ : ∃ t, t = aux_sym_102 S.P j (L.aux_sym_7132 j ω c) (L.T j ω c) := ⟨_, rfl⟩
  have hdvd : (S.P : ℤ) ∣ L.T j ω c - t := by
    refine Int.dvd_of_emod_eq_zero ?_
    rw [ht, Int.sub_emod, AuxNs362.aux_eq_lem_2650, sub_self, Int.zero_emod]
  have hT' : L.T (j + 1) ω c = (L.T j ω c - t) / S.P := by
    rw [ht]
    rfl
  have h_step_23726 : L.T j ω c = t + S.P * L.T (j + 1) ω c := by
    rw [hT', Int.mul_ediv_cancel' hdvd]
    ring
  have hsg : aux_sym_6061 (j + 1) = - aux_sym_6061 j := by simp [aux_sym_6061, pow_succ]
  have hcell : (L.aux_sym_7132 j ω c + aux_sym_6061 j * t) / S.P = L.aux_sym_7132 j ω c / S.P := by
    rw [ht]
    exact AuxNs362.aux_eq_lem_4868 S j _ _
  have aux_sym_6589 : (((L.X (j + 1) ω c).val : ℕ) : ℤ) = L.aux_sym_7132 (j + 1) ω c + aux_sym_6061 (j + 1) * L.T (j + 1) ω c :=
    zmod_eq_lem_222 (n := S.N (j + 1)) h0 h1
  have hv' : (((L.X (j + 1) ω c).val : ℕ) : ZMod (S.N j)) =
      ((L.aux_sym_7132 (j + 1) ω c + aux_sym_6061 (j + 1) * L.T (j + 1) ω c : ℤ) : ZMod (S.N j)) := by
    rw [← Int.cast_natCast, aux_sym_6589]
  have hY : L.aux_sym_7132 j ω c + aux_sym_6061 j * L.T j ω c + (S.P : ℤ) * (L.aux_sym_7132 (j + 1) ω c + aux_sym_6061 (j + 1) * L.T (j + 1) ω c) =
      L.aux_sym_7132 j ω c + aux_sym_6061 j * t + S.P * L.aux_sym_7132 (j + 1) ω c := by
    rw [h_step_23726, hsg]
    ring
  have hX' : L.X' j ω c = ((L.aux_sym_7132 j ω c + aux_sym_6061 j * t + S.P * L.aux_sym_7132 (j + 1) ω c : ℤ) : ZMod (S.N j)) := by
    rw [show L.X' j ω c = L.X j ω c + (S.P : ZMod (S.N j)) * (((L.X (j + 1) ω c).val : ℕ) : ZMod (S.N j)) from rfl,
      hv', ← hY]
    show ((L.aux_sym_7132 j ω c + aux_sym_6061 j * L.T j ω c : ℤ) : ZMod (S.N j)) + _ = _
    push_cast
    ring
  have hq : (L.aux_sym_7132 j ω c + aux_sym_6061 j * t + S.P * L.aux_sym_7132 (j + 1) ω c) / S.P = L.aux_sym_7132 j ω c / S.P + L.aux_sym_7132 (j + 1) ω c := by
    rw [Int.add_mul_ediv_left _ _ hP.ne', hcell]
  show ((((L.X' j ω c).val / S.P : ℕ)) : ZMod (S.aux_sym_11007 j)) =
    ((L.aux_sym_7132 j ω c / S.P + L.aux_sym_7132 (j + 1) ω c : ℤ) : ZMod (S.aux_sym_11007 j))
  rw [hX']
  exact zmod_eq_lem_180 (AuxNs362.aux_lem_3482 S) (AuxNs362.aux_eq_lem_5057 S j) hq

theorem aux_lem_25377 (j : ℕ) (hj : j < S.r) (c : D) : AuxNs2909 fun ω => L.A ω ⟨j, hj⟩ c := by
  let f : (aux_sym_8728 D S.Ω × aux_sym_8728 D S.aux_sym_2654 × ((i : Fin S.r) → aux_sym_8728 D (S.N (i + 1))) × (Fin S.r → aux_sym_8728 D S.aux_sym_3030)) →+
      ZMod (S.N (j + 1)) :=
    { toFun := fun x => x.2.2.1 ⟨j, hj⟩ c, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun y =>
    ⟨(0, 0, Pi.single (M := fun i : Fin S.r => aux_sym_8728 D (S.N (i + 1))) ⟨j, hj⟩ (Pi.single c y), 0), by simp [f]⟩
  exact AuxNs2909.comp L.aux_sym_4795 (aux_lem_30302 f hf)

theorem aux_le_lem_9926 (j : ℕ) (hj : j < S.r) (c : D) :
    aux_sym_297 (fun ω => (L.A ω ⟨j, hj⟩ c).val < S.Ω ∨ S.N (j + 1) ≤ (L.A ω ⟨j, hj⟩ c).val + S.Ω) ≤
      2 * (S.Ω : ℝ) / S.N (j + 1) := by
  rw [aux_sym_1069.aux_eq_lem_2616 (aux_lem_25377 L j hj c)
    (fun y : ZMod (S.N (j + 1)) => y.val < S.Ω ∨ S.N (j + 1) ≤ y.val + S.Ω)]
  unfold aux_sym_10343.aux_sym_297
  rw [ZMod.card]
  have hN : (0 : ℝ) < S.N (j + 1) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  rw [div_le_div_iff_of_pos_right hN]
  have hcard : (Finset.univ.filter fun y : ZMod (S.N (j + 1)) => y.val < S.Ω ∨ S.N (j + 1) ≤ y.val + S.Ω).card ≤
      2 * S.Ω := by
    calc _ ≤ (Finset.range S.Ω ∪ Finset.Ico (S.N (j + 1) - S.Ω) (S.N (j + 1))).card := by
          apply Finset.card_le_card_of_injOn ZMod.val
          · intro y hy
            have := ZMod.val_lt y
            simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hy
            simp only [Finset.coe_union, Finset.coe_range, Finset.coe_Ico, Set.mem_union, Set.mem_Iio,
              Set.mem_Ico, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
            omega
          · intro y _ y' _ h
            exact ZMod.val_injective _ h
      _ ≤ (Finset.range S.Ω).card + (Finset.Ico (S.N (j + 1) - S.Ω) (S.N (j + 1))).card := Finset.card_union_le _ _
      _ ≤ 2 * S.Ω := by
          rw [Finset.card_range, Nat.card_Ico]
          omega
  have h_step_31557 : ((Finset.univ.filter fun y : ZMod (S.N (j + 1)) => y.val < S.Ω ∨ S.N (j + 1) ≤ y.val + S.Ω).card : ℝ) ≤
      2 * S.Ω := by exact_mod_cast hcard
  convert h_step_31557

end AuxNs339

open AuxNs339

variable {S : AuxNs6424} {D : Type} [Fintype D] [DecidableEq D] (L : AuxNs4832 S D)

theorem card_le_lem_55 (j : ℕ) (hj : j < S.r) :
    aux_sym_297 (fun ω => aux_decl_1007 S.P (S.aux_sym_11007 j) (L.X' j ω) ≠ L.H j ω) ≤
      2 * (Fintype.card D : ℝ) * S.Ω / S.N (j + 1) := by
  have hsub : ∀ ω, aux_decl_1007 S.P (S.aux_sym_11007 j) (L.X' j ω) ≠ L.H j ω → ∃ c ∈ (Finset.univ : Finset D),
      (L.A ω ⟨j, hj⟩ c).val < S.Ω ∨ S.N (j + 1) ≤ (L.A ω ⟨j, hj⟩ c).val + S.Ω := by
    intro ω aux_sym_8036
    by_contra hno
    simp only [Finset.mem_univ, true_and, not_exists, not_or, not_lt, not_le] at hno
    apply aux_sym_8036
    funext c
    obtain ⟨hA1, hA2⟩ := hno c
    have h_step_50050 : (S.Ω : ℤ) ≤ ((L.A ω ⟨j, hj⟩ c).val : ℤ) := by exact_mod_cast hA1
    have h_step_25448 : ((L.A ω ⟨j, hj⟩ c).val : ℤ) + S.Ω < S.N (j + 1) := by exact_mod_cast hA2
    have hs : |aux_sym_6061 (j + 1) * L.T (j + 1) ω c| ≤ S.Ω := by
      rw [abs_mul, show |aux_sym_6061 (j + 1)| = 1 by simp [aux_sym_6061], one_mul]
      exact AuxNs362.aux_le_lem_9218 L (j + 1) ω c
    obtain ⟨hs1, aux_sym_4074⟩ := abs_le.mp hs
    apply aux_eq_lem_5622 L j ω c <;> rw [aux_eq_lem_5401 L j hj ω c] <;> linarith
  calc aux_sym_297 (fun ω => aux_decl_1007 S.P (S.aux_sym_11007 j) (L.X' j ω) ≠ L.H j ω)
      ≤ aux_sym_297 (fun ω => ∃ c ∈ (Finset.univ : Finset D),
          (L.A ω ⟨j, hj⟩ c).val < S.Ω ∨ S.N (j + 1) ≤ (L.A ω ⟨j, hj⟩ c).val + S.Ω) := AuxNs325.aux_le_lem_3747 hsub
    _ ≤ ∑ c : D, aux_sym_297 (fun ω => (L.A ω ⟨j, hj⟩ c).val < S.Ω ∨ S.N (j + 1) ≤ (L.A ω ⟨j, hj⟩ c).val + S.Ω) :=
        sum_le_lem_240 _ (fun c ω => (L.A ω ⟨j, hj⟩ c).val < S.Ω ∨ S.N (j + 1) ≤ (L.A ω ⟨j, hj⟩ c).val + S.Ω)
    _ ≤ ∑ _c : D, 2 * (S.Ω : ℝ) / S.N (j + 1) := Finset.sum_le_sum fun c _ => aux_le_lem_9926 L j hj c
    _ = 2 * (Fintype.card D : ℝ) * S.Ω / S.N (j + 1) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end aux_sym_10207.aux_sym_141.AuxNs5544.Quot
