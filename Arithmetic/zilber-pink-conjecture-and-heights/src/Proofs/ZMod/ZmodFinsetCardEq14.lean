module
public import Proofs.ZMod.ZmodFinset3
public import Proofs.ZMod.ZmodFinsetCardLe6

@[expose] public section

noncomputable section
open scoped BigOperators
namespace aux_sym_9833.Field.AuxNs6220
open aux_sym_4249 aux_sym_1256 aux_sym_9833.Field

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

namespace ZmodFinsetNs3

theorem sum_eq_lem_450 (b : Module.Basis D ℤ O) {q M : ℕ} (s : ℕ) (y : aux_sym_8728 D q) (z : aux_sym_8728 D M) :
    aux_sym_1850 b y + (s : O) * aux_sym_1850 b z = ∑ c, (((y c).val : ℤ) + s * (z c).val) • b c := by
  simp only [aux_sym_1850, Finset.mul_sum, add_smul, Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [zsmul_eq_mul]
  push_cast
  ring

theorem sum_eq_lem_653 (b : Module.Basis D ℤ O) {N : ℕ} [NeZero N] (n : D → ℤ)
    (h0 : ∀ c, 0 ≤ n c) (hN : ∀ c, n c < N) :
    aux_sym_1850 b (zmodDef_268 b N (∑ c, n c • b c)) = ∑ c, n c • b c := by
  simp only [aux_sym_1850, zmodDef_268, b.repr_sum_self]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [ZMod.val_intCast, Int.emod_eq_of_lt (h0 c) (hN c)]

theorem card_lem_12 {s M N₁ : ℕ} [NeZero M] (h_step_49718 : s ∣ N₁) (hs : 0 < s) {a : ℕ} (ha : a < N₁)
    {_ : DecidablePred fun c : ZMod M => s * M ≤ a + s * c.val} :
    ((Finset.univ.filter fun c : ZMod M => s * M ≤ a + s * c.val).card : ℝ) ≤ (N₁ / s : ℕ) := by
  obtain ⟨k, rfl⟩ := h_step_49718
  rw [Nat.mul_div_cancel_left k hs]
  have hle : (Finset.univ.filter fun c : ZMod M => s * M ≤ a + s * c.val).card ≤
      (Finset.Ico (M - k) M).card := by
    refine Finset.card_le_card_of_injOn (fun c => c.val) ?_ ?_
    · intro c hc
      have hc' : s * M ≤ a + s * c.val := (Finset.mem_filter.1 hc).2
      have hlt : c.val < M := ZMod.val_lt c
      have hMk : M < k + c.val + 1 := by
        by_contra hh
        push_neg at hh
        have h1 : s * (k + c.val + 1) ≤ s * M := Nat.mul_le_mul_left s hh
        nlinarith
      simp only [Finset.coe_Ico, Set.mem_Ico]
      omega
    · intro c _ c' _ h
      exact ZMod.val_injective M h
  rw [Nat.card_Ico] at hle
  exact_mod_cast hle.trans (by omega)

end ZmodFinsetNs3

open ZmodFinsetNs3 aux_sym_9833.Field.ZmodFinsetNs8 in
theorem card_le_lem_427 (b : Module.Basis D ℤ O) {s N N₁ M : ℕ} [NeZero N] [NeZero N₁] [NeZero M]
    (hNM : N = s * M) (h_step_49718 : s ∣ N₁) {X₁ : aux_sym_1797 → aux_sym_8728 D N₁} {T : aux_sym_1797 → O} {Z' : aux_sym_1797 → aux_sym_8728 D M}
    (aux_sym_5944 : AuxNs2909 Z') (hi : Indep Z' fun ω => (X₁ ω, T ω)) :
    aux_sym_297 (fun ω => aux_sym_1850 b (zmodDef_268 b N (aux_sym_1850 b (auxDef_3892 b (X₁ ω) (T ω)) + (s : O) * aux_sym_1850 b (Z' ω))) ≠
      aux_sym_1850 b (auxDef_3892 b (X₁ ω) (T ω)) + (s : O) * aux_sym_1850 b (Z' ω)) ≤ Fintype.card D * (N₁ : ℝ) / N := by
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · exact absurd (by rw [hNM, h, zero_mul]) (NeZero.ne N)
    · exact h
  have h_step_3873 : ∀ j, aux_sym_297 (fun ω => s * M ≤ (auxDef_3892 b (X₁ ω) (T ω) j).val + s * (Z' ω j).val) ≤
      (N₁ : ℝ) / N := by
    intro j
    have hij : Indep (fun ω => Z' ω j) (fun ω => (X₁ ω, T ω)) :=
      hi.mono (fun ω ω' h => by rw [h]) (fun ω ω' h => h)
    refine (AuxNs325.le_of_finset_card_lem_19 (aux_lem_25377 aux_sym_5944 j) hij
      (fun aux_sym_6249 c => s * M ≤ (auxDef_3892 b aux_sym_6249.1 aux_sym_6249.2 j).val + s * c.val) (m := ((N₁ / s : ℕ) : ℝ))
      fun ω => card_lem_12 h_step_49718 hs (ZMod.val_lt (auxDef_3892 b (X₁ ω) (T ω) j))).trans
      (le_of_eq ?_)
    rw [ZMod.card, Nat.cast_div h_step_49718 (by exact_mod_cast hs.ne'), hNM, Nat.cast_mul]
    field_simp
  calc aux_sym_297 _ ≤ aux_sym_297 (fun ω => ∃ j ∈ (Finset.univ : Finset D),
        s * M ≤ (auxDef_3892 b (X₁ ω) (T ω) j).val + s * (Z' ω j).val) := by
        refine AuxNs325.aux_le_lem_3747 fun ω hω => ?_
        by_contra hc
        push_neg at hc
        apply hω
        rw [sum_eq_lem_450]
        refine sum_eq_lem_653 b _ (fun c => by positivity) fun c => ?_
        have := hc c (Finset.mem_univ c)
        rw [hNM]
        exact_mod_cast this
    _ ≤ ∑ j ∈ (Finset.univ : Finset D),
        aux_sym_297 (fun ω => s * M ≤ (auxDef_3892 b (X₁ ω) (T ω) j).val + s * (Z' ω j).val) := sum_le_lem_240 _ _
    _ ≤ ∑ _j ∈ (Finset.univ : Finset D), ((N₁ : ℝ) / N) := Finset.sum_le_sum fun j _ => h_step_3873 j
    _ = Fintype.card D * (N₁ : ℝ) / N := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

end aux_sym_9833.Field.AuxNs6220
