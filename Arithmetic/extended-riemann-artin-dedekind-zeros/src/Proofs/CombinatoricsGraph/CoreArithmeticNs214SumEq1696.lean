module
public import Proofs.CoreArithmetic.PlaquetteModelsMatrixLinearNs2886Part2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.witt_subspace_exists_lem_2
variable {R N ι B : Type} [Fintype ι] [Fintype B] {M S c c' : ℕ} {ν : (R → F) → N}

lemma CoreArithmeticNs16.sum_eq_lem_1696 (h : CoreArithmeticNs16 M S ν) (r : ι → B → R) (f : ι → N → (B → F) → ℕ) (w : ℕ)
    (hw : ∀ n (b : ι → B → F), ∑ j, f j n (b j) < 2 ^ (w + 1)) :
    CoreArithmeticNs16 (2 ^ (w + 1)) (S + 400 * (card ι + 1) * (2 ^ card B * M) * 2 ^ (w + 1)) fun ω =>
            ∑ j, f j (ν ω) fun b => ω (r j b) := by
  obtain ⟨I, _, μ, dec, hI, hν, hμ⟩ := h
  have hf : ∀ j n β, f j n β < 2 ^ (w + 1) := fun j n β =>
    (Finset.single_le_sum (f := fun j' => f j' n β) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans_lt
      (hw n fun _ => β)
  refine ⟨Fin (w + 1), inferInstance, fun ω => normDef_18 (w + 1) (∑ j, f j (ν ω) fun b => ω (r j b)), matrixDef_726,
    by simp, fun ω => (abs_le_lem_134 (hw _ _)).symm, ?_⟩
  have hμ' : CoreArithmeticNs2252 S fun x : R ⊕ Fin (w + 1) → F => μ fun i => x (.inl i) := by
    have := tensor_liouville_eq_lem_614 hμ (Sum.map (Sum.inl : R → R ⊕ Fin (w + 1)) id)
    exact this
  have : Nonempty (((R ⊕ Fin (w + 1)) ⊕ I) ⊕ ι × Fin (w + 1)) := ⟨.inl (.inl (.inr 0))⟩
  have hj : ∀ j, TensorLiouvilleNs122 (8 * 2 ^ card (B ⊕ I ⊕ Fin (w + 1))) fun z : ((R ⊕ Fin (w + 1)) ⊕ I) ⊕ ι × Fin (w + 1) → F =>
      propIndicator (matrixDef_726 (fun t => z (.inr (j, t))) =
        f j (dec fun i => z (.inl (.inr i))) fun b => z (.inl (.inl (.inl (r j b))))) := fun j =>
    core_arithmetic_prop_lem_2562 (g := fun (z : ((R ⊕ Fin (w + 1)) ⊕ I) ⊕ ι × Fin (w + 1) → F) =>
        Sum.elim (fun b => z (.inl (.inl (.inl (r j b)))))
        (Sum.elim (fun i => z (.inl (.inr i))) fun t => z (.inr (j, t))))
      (by rintro (b | i | t) <;> exact ⟨_, id, fun _ => rfl⟩)
      (fun v => propIndicator (matrixDef_726 (fun t => v (.inr (.inr t))) = f j (dec fun i => v (.inr (.inl i))) fun b => v (.inl b)))
  have hsum := tensor_liouville_eq_lem_780 (card_eq_lem_458 hj) (sum_eq_lem_190 (J := ι) (w := w + 1)
    (a := fun z j t => z (.inr (j, t))) (o := fun z k => z (.inl (.inl (.inr k))))
    (fun _ _ => ⟨_, id, fun _ => rfl⟩) fun _ => ⟨_, id, fun _ => rfl⟩)
  have hq := card_eq_lem_180 hsum
    (q := fun y => matrixDef_726 (fun k => y (.inl (.inr k))) =
      ∑ j, f j (dec fun i => y (.inr i)) fun b => y (.inl (.inl (r j b))))
    (fun y a => normDef_18 (w + 1) (f a.1 (dec fun i => y (.inr i)) fun b => y (.inl (.inl (r a.1 b)))) a.2) (by
      intro y a
      simp only [Sum.elim_inl, Sum.elim_inr]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨funext fun ⟨j, t⟩ => congrFun (core_arithmetic_eq_lem_9354 (h1 j)) t, ?_⟩
        rw [h2]; exact Finset.sum_congr rfl fun j _ => h1 j
      · rintro ⟨rfl, h2⟩
        refine ⟨fun j => by dsimp only; exact abs_le_lem_134 (hf _ _ _), ?_⟩
        rw [h2]; exact Finset.sum_congr rfl fun j _ => by dsimp only; exact (abs_le_lem_134 (hf _ _ _)).symm)
  have core_arithmetic_eq_lem_7230 := CoreArithmeticNs2252.use hμ' hq
  refine tensor_liouville_eq_lem_548 (tensor_liouville_eq_lem_960 core_arithmetic_eq_lem_7230 fun x => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr, ← hν]
    exact congrArg propIndicator (propext ⟨fun h => by rw [h, abs_le_lem_134 (hw _ _)], core_arithmetic_eq_lem_9354⟩)
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have hM1 : 1 ≤ M := Nat.one_le_two_pow.trans hI
    have hP : M ≤ 2 ^ card B * M * 2 ^ (w + 1) := by
      calc M = 1 * M * 1 := by ring
        _ ≤ _ := by gcongr <;> exact Nat.one_le_two_pow
    have hQ : 2 ^ (w + 1) ≤ 2 ^ card B * M * 2 ^ (w + 1) := by
      calc 2 ^ (w + 1) = 1 * 1 * 2 ^ (w + 1) := by ring
        _ ≤ _ := by gcongr; exact Nat.one_le_two_pow
    have h1 : card I ≤ 2 ^ card B * M * 2 ^ (w + 1) := (Nat.lt_two_pow_self).le.trans (hI.trans hP)
    have h2 : w + 2 ≤ 2 ^ card B * M * 2 ^ (w + 1) := (Nat.lt_two_pow_self (n := w + 1)).trans_le hQ
    have h3 : 2 ^ (card B + (card I + (w + 1))) ≤ 2 ^ card B * M * 2 ^ (w + 1) := by
      rw [pow_add, pow_add, ← mul_assoc]; gcongr
    nlinarith

variable {z : ℕ} [hz : Fact (2 ≤ z)] {Γ : CoreArithmeticNs104 (Fin z) z}

lemma CoreArithmeticNs1426.abs_eq_lem_748 (h : CoreArithmeticNs1426 Γ c ν) (r : ι → B → R) (p : ι → N → (B → F) → Prop) (hι : CoreArithmeticNs3798 z c' ι) :
    CoreArithmeticNs1426 Γ (2 * c + 2 * c' + card B + 410) fun ω => #{j | p j (ν ω) fun b => ω (r j b)} := by
  have hz2 : 2 ≤ z := hz.out
  set w := Nat.log 2 (z ^ c') with h_step_hyp_2108
  have deriv_card_coeff_prop_lem : 0 < z ^ c' := by positivity
  have hlt : z ^ c' < 2 ^ (w + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h_le_hyp_3960 : 2 ^ (w + 1) ≤ z ^ (c' + 1) := by
    rw [pow_succ, pow_succ]
    exact Nat.mul_le_mul (Nat.pow_log_le_self 2 deriv_card_coeff_prop_lem.ne') hz2
  have hι' : card ι ≤ z ^ c' := hι
  have h_le_hyp_10096 : card ι + 1 ≤ z ^ (c' + 1) := by omega
  have hw : ∀ n (b : ι → B → F), ∑ j, (if p j n (b j) then 1 else 0) < 2 ^ (w + 1) := by
    intro n b
    rw [← Finset.card_filter]
    exact ((card_filter_le _ _).trans (by simpa using hι')).trans_lt hlt
  have key := CoreArithmeticNs16.sum_eq_lem_1696 h r (fun j n β => if p j n β then 1 else 0) w hw
  simp only [← Finset.card_filter] at key
  refine key.mono (h_le_hyp_3960.trans (Nat.pow_le_pow_right (by omega) (by omega))) ?_
  have hB : 2 ^ card B ≤ z ^ card B := Nat.pow_le_pow_left hz2 _
  have h_eq_hyp_3446 : 400 ≤ z ^ 9 := le_trans (by norm_num) (Nat.pow_le_pow_left hz2 9)
  have hb : 400 * (card ι + 1) * (2 ^ card B * z ^ (c + 2)) * 2 ^ (w + 1) ≤
      Γ.matrix_linear_le_lem_4 (2 * c' + card B + c + 13) := by
    refine le_trans ?_ core_arithmetic_le_lem_266
    calc _ ≤ z ^ 9 * z ^ (c' + 1) * (z ^ card B * z ^ (c + 2)) * z ^ (c' + 1) := by gcongr
      _ = z ^ (2 * c' + card B + c + 13) := by ring
  exact (core_arithmetic_le_lem_1618 le_rfl hb).trans (core_arithmetic_le_lem_6024 (by omega))

lemma CoreArithmeticNs1426.core_arithmetic_eq_lem_9788 (r : B → R) : CoreArithmeticNs1426 Γ (card B * 414 + 412) fun ω b => ω (r b) := by
  exact CoreArithmeticNs1426.coreArithmeticDef_34 fun b => CoreArithmeticNs1426.core_arithmetic_eq_lem_110 (Γ := Γ) (r b)

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
