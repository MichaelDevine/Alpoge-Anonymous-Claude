module

public import Proofs.CoreArithmetic.CoreArithmeticNs214CoreArithmeticNs1976Part2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214.CoreArithmeticNs848
open Finset CombinatoricsGraphNs1028 Classical
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
attribute [local instance] Val.witt_subspace_exists_lem_2
variable {J E H : Type} [Fintype J] [Fintype E] [Fintype H]

lemma abs_le_lem_366 (S : J → Prop) (h i : ℕ) :
    h * absDef (fun j => S j ∧ artinGaloisDef_56 S j % h = i) ≤ absDef S + h := by
  have k : absDef (fun j => S j ∧ artinGaloisDef_56 S j % h = i) ≤ absDef S / h + 1 := by
    refine (card_le_card_of_injOn (fun j => artinGaloisDef_56 S j / h) (t := range (absDef S / h + 1))
      (fun j hj => ?_) fun a ha b hb e => ?_).trans_eq (card_range _)
    · simp at hj ⊢
      exact Nat.div_le_div_right (abs_lt_lem_484 (S := S) hj.1).le
    · simp at ha hb
      refine tensor_liouville_lt_lem_4 ha.1 hb.1 ?_
      rw [← Nat.div_add_mod (artinGaloisDef_56 S a) h, ← Nat.div_add_mod (artinGaloisDef_56 S b) h, ha.2, hb.2]
      exact congrArg (h * · + i) e
  nlinarith [Nat.mul_div_le (absDef S) h]

lemma sum_lt_lem_36 (S : J → Prop) (b : J → H) : absDef S = ∑ v, absDef fun j => S j ∧ b j = v := by
  simp only [sum_eq_lem_294]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by by_cases hs : S j <;> simp [hs]

lemma core_arithmetic_le_lem_616 (p : J × Bool → Prop) :
    absDef p = absDef (fun j => p (j, true)) + absDef fun j => p (j, false) := by
  simp only [sum_eq_lem_294, Fintype.sum_prod_type_right, Fintype.sum_bool]

private lemma core_arithmetic_le_lem_4944 (a b : J → H) (u : H) (i : ℕ) :
    card H * absDef (fun j => a j = u ∧ artinGaloisDef_56 (fun i => a i = a j ∧ b i = b j) j % card H = i) ≤
      absDef (a · = u) + card H * card H := by
  rw [sum_lt_lem_36 _ b, sum_lt_lem_36 (a · = u) b, mul_sum]
  calc _ ≤ ∑ v, (absDef (fun j => a j = u ∧ b j = v) + card H) := sum_le_sum fun v _ =>
        (Nat.mul_le_mul_left _ (inj_sum_prod_exists_lem fun j ⟨⟨h1, h2⟩, h3⟩ =>
          ⟨⟨h1, h3⟩, by simpa [h1, h3] using h2⟩)).trans (abs_le_lem_366 (fun j => a j = u ∧ b j = v) _ i)
    _ = _ := by simp [sum_add_distrib]

lemma core_arithmetic_le_lem_5102 [Nonempty H] (p : J × Bool → H) : ∃ c : J → H, ∀ u w,
    card H * absDef (fun e => p e = u ∧ c e.1 = w) ≤ absDef (p · = u) + 2 * (card H * card H) := by
  refine ⟨fun j => (Fintype.equivFin H).symm
    ⟨artinGaloisDef_56 (fun i => p (i, true) = p (j, true) ∧ p (i, false) = p (j, false)) j % card H,
      Nat.mod_lt _ Fintype.card_pos⟩, fun u w => ?_⟩
  have := core_arithmetic_le_lem_4944 (fun j => p (j, true)) (fun j => p (j, false)) u (Fintype.equivFin H w)
  have := core_arithmetic_le_lem_4944 (fun j => p (j, false)) (fun j => p (j, true)) u (Fintype.equivFin H w)
  simp only [and_comm (b := p (_, true) = p (_, true))] at this
  simp only [core_arithmetic_le_lem_616, Equiv.symm_apply_eq, Fin.ext_iff] at *
  nlinarith

lemma core_arithmetic_le_lem_12 [AddCommGroup H] {r β : ℕ} {p c : E → H}
    (h : ∀ u w, absDef (fun e => p e = u ∧ c e = w) ≤ r * β) :
    ∃ s : E → (Fin r × H) × Fin β,
      (fun e => (p e, s e)).Injective ∧ ∀ e, p e + (s e).1.2 = c e := by
  have hσ : ∀ e, artinGaloisDef_56 (fun i => p i = p e ∧ c i = c e) e < r * β := fun e =>
    (abs_lt_lem_484 ⟨rfl, rfl⟩).trans_le (h _ _)
  refine ⟨fun e => let σ := finProdFinEquiv.symm ⟨_, hσ e⟩; ((σ.1, c e - p e), σ.2),
    fun e e' he => ?_, fun e => by simp⟩
  simp only [Prod.mk.injEq] at he
  obtain ⟨hp, ⟨h1, hc⟩, h2⟩ := he
  rw [hp, sub_left_inj] at hc
  have k := congrArg Fin.val (finProdFinEquiv.symm.injective (Prod.ext h1 h2))
  simp only [hp, hc] at k
  exact tensor_liouville_lt_lem_4 ⟨hp, hc⟩ ⟨rfl, rfl⟩ k

lemma sum_le_lem_120 (M : ℕ) {h β : ℕ} (hh : 0 < h) (hβ : 0 < β) :
    ∃ r, M ≤ h * (r * β) ∧ h * (r * β) ≤ M + h * β := by
  have := Nat.lt_mul_div_succ M (Nat.mul_pos hh hβ)
  exact ⟨M / (h * β) + 1, by nlinarith, by nlinarith [Nat.mul_div_le M (h * β)]⟩

lemma core_arithmetic_le_lem_6576 {h r β d ld C M t : ℕ} (hC : ld * d ≤ C * β) (hr : h * (r * β) ≤ M + t) :
    d * (h * (d * (r * h * ld) ^ 2)) ≤ C ^ 2 * (2 * (h * M ^ 2) + 2 * (h * t ^ 2)) := by
  calc _ = h * (r * h) ^ 2 * (ld * d) ^ 2 := by ring
    _ ≤ h * (r * h) ^ 2 * (C * β) ^ 2 := by gcongr
    _ = C ^ 2 * h * (h * (r * β)) ^ 2 := by ring
    _ ≤ C ^ 2 * h * (2 * (M ^ 2 + t ^ 2)) := by
      gcongr; exact (pow_le_pow_left₀ (Nat.zero_le _) hr 2).trans add_sq_le
    _ = _ := by ring

lemma sum_le_lem_274 (a b : J → H) : ∑ u, absDef (fun e : J × Bool => cond e.2 a b e.1 = u) ^ 2 ≤
    2 * (∑ u, absDef (a · = u) ^ 2 + ∑ u, absDef (b · = u) ^ 2) := by
  simp only [core_arithmetic_le_lem_616, cond_true, cond_false]
  rw [← sum_add_distrib, mul_sum]
  exact sum_le_sum fun u _ => add_sq_le

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214.CoreArithmeticNs848
