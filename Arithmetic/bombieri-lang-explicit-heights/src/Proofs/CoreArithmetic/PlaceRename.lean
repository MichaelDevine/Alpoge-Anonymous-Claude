module

public import Proofs.CoreArithmetic.PlaceAbelianHeightsNs112

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.Place
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.witt_subspace_exists_lem_2

variable {J P P' C Kv h_step_hyp_46564 I : Type} [Fintype J] {s b T : ℕ}

section
variable {O G : Type} {Ψ : O → Option (G × P)} (ρ : P ↪ P')

def rename (Ψ : O → Option (G × P)) (o : O) : Option (G × P') := (Ψ o).map (Prod.map id ρ)

lemma abs_iff_lem_2 {o : O} {g : G} {p' : P'} : rename ρ Ψ o = some (g, p') ↔ ∃ p, Ψ o = some (g, p) ∧ ρ p = p' := by
  unfold rename
  rcases Ψ o with _ | ⟨g', p⟩
  · simp
  · simp only [Option.map_some, Prod.map, id, Option.some.injEq, Prod.mk.injEq]; grind

lemma CoreArithmeticNs1640.rename (h : CoreArithmeticNs1640 Ψ) : CoreArithmeticNs1640 (rename ρ Ψ) := by
  rintro a b ⟨g, p⟩ e e'
  obtain ⟨p, e1, rfl⟩ := (abs_iff_lem_2 ρ).1 e
  obtain ⟨p', e2, matrix_linear_eq_lem_9940⟩ := (abs_iff_lem_2 ρ).1 e'
  exact h _ _ _ e1 (ρ.injective matrix_linear_eq_lem_9940 ▸ e2)

variable [Fintype O] (v : O → F) (g : G)
lemma core_arithmetic_exists_lem_862 (p : P) : matrix_linear_eq_lem_120 (rename ρ Ψ) v (g, ρ p) = matrix_linear_eq_lem_120 Ψ v (g, p) := core_arithmetic_eq_lem_18080 fun _ => by simp [abs_iff_lem_2]
lemma core_arithmetic_eq_zero_lem_784 {p' : P'} (h : ¬ ∃ p, ρ p = p') : matrix_linear_eq_lem_120 (rename ρ Ψ) v (g, p') = 0 :=
  core_arithmetic_exists_lem_188 fun _ e => h (((abs_iff_lem_2 ρ).1 e).imp fun _ => And.right)
end

lemma CoreArithmeticNs1694.rename [Fintype P'] [Fintype C] [Fintype Kv] {CoreArithmeticNs3170 : (BitHypercube T × J → C → F) → Prop}
    {Ψ : (BitHypercube T × J → C → F) → BitHypercube T × J → Option (BitHypercube T × P)} (h : CoreArithmeticNs1694 Kv s CoreArithmeticNs3170 Ψ) (ρ : P ↪ P') :
    CoreArithmeticNs1694 Kv (s + card P' * (card C + card Kv)) CoreArithmeticNs3170 fun c => rename ρ (Ψ c) := by
  have h1 := tensor_liouville_eq_lem_668 (f := fun (y : (J ⊕ P') × (C ⊕ Kv) → F) (i : (J ⊕ P) × (C ⊕ Kv)) => y (i.1.map id ρ, i.2))
    h fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _
  have h2 := matrixMatrixDef_14.loc (T := T) (card_eq_lem_458 fun i : P' × (C ⊕ Kv) => tensor_liouville_eq_lem_718 (ι := (J ⊕ P') × (C ⊕ Kv))
    (LinearRecurrenceNs152.polynomialRingsDef_42 (.inr i.1, i.2)) (LinearRecurrenceNs152.polynomialRingsDef_42 (.inr i.1, i.2)) (LinearRecurrenceNs152.polynomialRingsDef_42 (.inr i.1, i.2))
    fun u _ _ => (¬ ∃ p, ρ p = i.1) → u = 0)
  refine tensor_liouville_eq_lem_310 (matrix_eq_lem_692 h1 h2) (by simp) fun x => ?_
  simp only [prod_eq_lem_438, tensor_liouville_eq_zero_lem_10, Sum.map_inl, Sum.map_inr, id, and_assoc, Prod.forall]
  refine core_arithmetic_eq_lem_7614 (and_congr_right' ⟨fun H => ⟨fun g p r => (H ..).trans (core_arithmetic_exists_lem_862 ..), fun g p r n =>
    (H ..).trans (core_arithmetic_eq_zero_lem_784 ρ _ _ n)⟩, fun H g p r => ?_⟩)
  by_cases n : ∃ p₀, ρ p₀ = p
  · obtain ⟨p, rfl⟩ := n
    exact (H.1 ..).trans (core_arithmetic_exists_lem_862 ..).symm
  · exact (H.2 g p r n).trans (core_arithmetic_eq_zero_lem_784 ρ _ _ n).symm

lemma CoreArithmeticNs1694.core_arithmetic_eq_lem_18896 [Fintype P] [Nonempty P] [Fintype I] [Nonempty I] {CoreArithmeticNs3170 : (BitHypercube T × J → Option (Fin b) → F) → Prop}
    {Ψ : (BitHypercube T × J → Option (Fin b) → F) → BitHypercube T × J → Option (BitHypercube T × P)} (h : CoreArithmeticNs1694 Kv s CoreArithmeticNs3170 Ψ)
    (ε : h_step_hyp_46564 ↪ I × Kv) : TensorLiouvilleNs180 (card P * (b + 1) + card I * s) fun x : BitHypercube T → J × Fin b ⊕ (J ⊕ P) × h_step_hyp_46564 → F =>
      propIndicator (CoreArithmeticNs3170 (fun o => arithmeticAction fun t => x o.1 (.inl (o.2, t))) ∧ ∀ g p v, x g (.inr (.inr p, v)) =
        matrix_linear_eq_lem_120 (Ψ fun o => arithmeticAction fun t => x o.1 (.inl (o.2, t))) (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)) := by
  have h1 := fun i : I => tensor_liouville_eq_lem_668 (f := fun (y : (J × Fin b ⊕ (J ⊕ P) × h_step_hyp_46564) ⊕ P × Option (Fin b) → F)
    (j : (J ⊕ P) × (Option (Fin b) ⊕ Kv)) => j.2.elim
      (fun t => j.1.elim (fun a => arithmeticAction (fun t => y (.inl (.inl (a, t)))) t) fun p => y (.inr (p, t)))
      fun v => Function.extend ε (fun v' => y (.inl (.inr (j.1, v')))) 0 (i, v)) h (by
      rintro ⟨j, t | v⟩
      · rcases j with a | p
        exacts [t.rec (LinearRecurrenceNs152.const 1) fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _, LinearRecurrenceNs152.polynomialRingsDef_42 _]
      · exact core_arithmetic_eq_lem_1482 ε (fun v' => Sum.inl (Sum.inr (j, v'))) (i, v))
  refine tensor_liouville_eq_lem_310 (core_arithmetic_eq_lem_25108 (core_arithmetic_eq_lem_20752 h1) (fun x g j => matrix_linear_eq_lem_120 (Ψ fun o => arithmeticAction fun t => x o.1 (.inl (o.2, t)))
    (fun o => arithmeticAction (fun t => x o.1 (.inl (o.2, t))) j.2) (g, j.1)) fun x u => ?_) (by simp) fun _ => rfl
  simp only [Sum.elim_inl, Sum.elim_inr, Sum.forall (α := Option (Fin b))]
  constructor
  · intro H
    have H₀ := H (Classical.arbitrary I)
    refine ⟨funext₂ fun g j => (H₀.2 g j.1).1 j.2, H₀.1, fun g p v => ?_⟩
    have := ((H (ε v).1).2 g p).2 (ε v).2
    simpa only [Prod.mk.eta, ε.injective.extend_apply] using this
  · rintro ⟨rfl, h1, h2⟩ i
    refine ⟨h1, fun g p => ⟨fun _ => rfl, fun v => ?_⟩⟩
    by_cases n : ∃ v', ε v' = (i, v)
    · obtain ⟨v', e⟩ := n
      simp only [← e, ε.injective.extend_apply, h2]
    · simp [Function.extend_apply' _ _ _ n, sum_eq_lem_1126]

lemma core_arithmetic_eq_lem_24890 {J' : Type} [Fintype J'] {R : ℕ} (h : 3 * card J' ≤ R) :
    ∃ ρ : CoreArithmeticNs96 J J' ↪ J ⊕ Fin R, ∀ p s, ρ p = .inl s → p = .inl (.inl (.inl s)) := by
  obtain ⟨r⟩ := Function.Embedding.nonempty_of_card_le (α := (J' ⊕ J') ⊕ J') (β := Fin R) (by simp; omega)
  refine ⟨(((Equiv.sumAssoc ..).sumCongr (.refl _)).trans (Equiv.sumAssoc ..)).toEmbedding.trans
    ((Function.Embedding.refl J).sumMap r), ?_⟩
  rintro (((p | p) | p) | p) s <;> simp

theorem inj_abs_le_lem {c₁ : ℕ} (hM : IsAbsExistsPred166 c₁) : ∃ c, ∀ (T B π q b R : ℕ), 0 < q → 0 < B → B ≤ 2 ^ b → b ≤ T →
    q * B * 2 ^ (T / 2 + 3) ≤ B * π → B * π ≤ 2 ^ T → c * (Nat.log 2 q + 1) * B * (B * π) ≤ q * R → R ≤ B * π →
    ∃ ψ : (BitHypercube T × Fin B × Fin π → Fin b → F) → BitHypercube T × Fin B × Fin π → BitHypercube T × (Fin B × Fin π ⊕ Fin R),
      (∀ k, (∀ γ : Fin B, #{o | matrixDef_726 (k o) = γ} ≤ (π + 1) * 2 ^ T) → (∀ o, matrixDef_726 (k o) < B) →
        (ψ k).Injective ∧ ∀ o g p, ψ k o = (g, .inl p) → matrixDef_726 (k o) = p.1) ∧
      ∀ (Kv : Type) [Fintype Kv],
        ∃ Θ : (BitHypercube T → (Fin B × Fin π) × Fin b ⊕ (Fin B × Fin π ⊕ Fin B × Fin π ⊕ Fin R) × Kv → F) → ConvexMeasureNs1494,
        TensorLiouvilleNs180 (c * q ^ 2 * (B * π) * (card Kv + (T + 1) ^ 4)) Θ ∧ ∀ x, (∀ γ : Fin B,
          #{o : BitHypercube T × Fin B × Fin π | matrixDef_726 (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (π + 1) * 2 ^ T) →
          (∀ o : BitHypercube T × Fin B × Fin π, matrixDef_726 (fun t => x o.1 (.inl (o.2, t))) < B) →
          Θ x = propIndicator (∀ g p v, x g (.inr (.inr p, v)) = IsSumEqZeroPred6 (fun _ => 1) (ψ fun o t => x o.1 (.inl (o.2, t)))
            (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)) := by
  obtain ⟨c, h⟩ := primeCardDef hM
  refine ⟨3 * c + 6, fun T B π q b R hq hB hb hT h1 h2 hR hR' => ?_⟩
  obtain ⟨J', _, CoreArithmeticNs3170, Ψ, a1, a2, a3⟩ := h T B π q b hq hB hb hT h1 h2
  obtain ⟨ρ, hρ⟩ := core_arithmetic_eq_lem_24890 (J := Fin B × Fin π) (J' := J') (R := R) (Nat.le_of_mul_le_mul_left (c := q)
    (by nlinarith [Nat.zero_le ((Nat.log 2 q + 1) * B * (B * π))]) hq)
  let ψ := fun (k : BitHypercube T × Fin B × Fin π → Fin b → F) o =>
    (rename ρ (Ψ fun o => arithmeticAction (k o)) o).getD (o.1, .inl o.2)
  have hψ : ∀ k : BitHypercube T × Fin B × Fin π → Fin b → F, (∀ o, Ψ (fun o => arithmeticAction (k o)) o ≠ none) → ∀ o p,
      ψ k o = p ↔ rename ρ (Ψ fun o => arithmeticAction (k o)) o = some p := fun k hk o p => by
    obtain ⟨p', e⟩ := Option.ne_none_iff_exists'.1 (hk o)
    simp [ψ, rename, e]
  refine ⟨ψ, fun k linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 => ?_, fun Kv _ => ?_⟩
  · obtain ⟨-, i, t, key⟩ := a2 k linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
    refine ⟨fun o o' e => i.rename ρ _ _ _ ((hψ k t _ _).1 e) ((hψ k t _ _).1 rfl), fun o g p e => ?_⟩
    obtain ⟨p', e1, e2⟩ := (abs_iff_lem_2 ρ).1 ((hψ k t _ _).1 e)
    exact key o g p (hρ _ _ e2 ▸ e1)
  have polynomial_rings_lt_lem_158 : T + 1 ≤ (T + 1) ^ 4 := Nat.le_self_pow (by simp) _
  generalize (T + 1) ^ 4 = w at a3 polynomial_rings_lt_lem_158 ⊢
  have hN : 0 < B * π := lt_of_lt_of_le (by positivity) h1
  have : Nonempty (Fin B × Fin π) := Fintype.card_pos_iff.1 (by simpa using hN)
  obtain ⟨ε⟩ := Function.Embedding.nonempty_of_card_le (α := Kv) (β := Fin (card Kv / w + 1) × Fin w) (by
    simpa [mul_comm] using (Nat.lt_mul_div_succ (card Kv) (show 0 < w by omega)).le)
  refine ⟨_, matrixMatrixDef_14.mono ((a3.rename ρ).core_arithmetic_eq_lem_18896 ε) ?_, fun x linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 => ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
    have mvpoly_poly_eq_lem_1986 : (card Kv / w + 1) * w ≤ card Kv + w := by
      rw [add_mul, one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
    have polynomial_rings_eq_lem_4406 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ hq
    generalize card Kv / w + 1 = n at mvpoly_poly_eq_lem_1986 ⊢
    generalize B * π = N, q ^ 2 = Q, card Kv = v at mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 hR' ⊢
    calc (N + R) * (b + 1) + n * (c * Q * N * w + (N + R) * (b + 1 + w))
        ≤ Q * (2 * N) * (v + w) + n * (c * Q * N * w + Q * (2 * N) * (2 * w)) := by
          have : N + R ≤ Q * (2 * N) := le_trans (by omega) (Nat.le_mul_of_pos_left _ polynomial_rings_eq_lem_4406)
          gcongr ?_ * ?_ + n * (_ + ?_ * ?_) <;> omega
      _ = Q * (2 * N) * (v + w) + (c + 4) * Q * N * (n * w) := by ring
      _ ≤ Q * (2 * N) * (v + w) + (c + 4) * Q * N * (v + w) := by gcongr
      _ = (c + 6) * Q * N * (v + w) := by ring
      _ ≤ _ := by gcongr; omega
  · obtain ⟨g, -, t, -⟩ := a2 (fun o t => x o.1 (.inl (o.2, t))) linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
    simp only [g, true_and, matrix_linear_eq_lem_120, IsSumEqZeroPred6, hψ _ t]

end
end PlacedTensorLiouville.PlaquetteModels.Place
