module

public import Proofs.CoreArithmetic.PlaceCoreArithmeticEqPart2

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

variable {J J' O : Type} [Fintype J] {n b B q T : ℕ}

def AbelianHeightsNs112 (B : ℕ) (c : O → Option (Fin b) → F) : Prop := ∀ o, c o none = 1 → matrixDef_726 (fun t => c o (some t)) < B

lemma AbelianHeightsNs112.core_arithmetic_prop_lem_1306 {G P : Type} [Fintype O] {c : O → Option (Fin b) → F} (h : AbelianHeightsNs112 B c) {Ψ : O → Option (G × (J ⊕ P))}
    (hΨ : CoreArithmeticNs1640 Ψ) : AbelianHeightsNs112 B (core_arithmetic_prop_lem_1306 Ψ c) := fun p e => by
  obtain ⟨o, ho⟩ := core_arithmetic_exists_lem_804 e
  rw [core_arithmetic_eq_lem_6834 hΨ c ho] at e ⊢
  exact h o e

lemma sum_eq_lem_312 (σ : J ≃ J) (p : J → Prop) : combinatoricsGraphDef_36 (fun s => p (σ s)) = combinatoricsGraphDef_36 p :=
  card_bij (fun s _ => σ s) (by simp) (by simp) fun s hs => ⟨σ.symm s, by simpa using hs, by simp⟩

lemma sum_eq_lem_2260 {G : Type} [Fintype G] (p : G × J → Prop) : ∑ g, combinatoricsGraphDef_36 (fun a => p (g, a)) = combinatoricsGraphDef_36 p := by
  simp only [combinatoricsGraphDef_36, card_filter, Fintype.sum_prod_type]

def IsCoreArithmeticLePred366 {π : ℕ} (b : ℕ) (s : Fin B × Fin π) : Option (Fin b) → F := arithmeticAction (normDef_18 b s.1)

lemma core_arithmetic_eq_lem_3740 {π : ℕ} {γ : Fin b → F} (h : matrixDef_726 γ < B) :
    π ≤ combinatoricsGraphDef_36 fun s : Fin B × Fin π => IsCoreArithmeticLePred366 b s = arithmeticAction γ := by
  rw [← abs_ne_lem_62]
  refine (card_fin π).ge.trans (card_le_card_of_injOn (fun p => (⟨_, h⟩, p)) (fun p _ => ?_) fun _ _ _ _ e => by
    simpa using e)
  exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, congrArg arithmeticAction (core_arithmetic_eq_lem_9354 rfl).symm⟩)

lemma core_arithmetic_eq_lem_21100 {γ γ' : Fin b → F} (h : arithmeticAction γ = arithmeticAction γ') : γ = γ' := funext (core_arithmetic_iff_lem_634.1 h).2

section
variable {CoreArithmeticNs3170 : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → Prop}
  {φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J')}
  {σ : (J → Option (Fin b) → F) → J ≃ J} {e : J ≃ Fin n}

def convex_measure_prop_lem (φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J'))
    (σ : (J → Option (Fin b) → F) → J ≃ J) (d : J ⊕ J' → BitHypercube T) (c : BitHypercube T × J → Option (Fin b) → F) :
    BitHypercube T × J → Option (BitHypercube T × (J ⊕ J')) :=
  tac_step_26 d fun g => φ (fun s => c (g, σ (fun a => c (g, a)) s)) fun a => c (g, a)

lemma core_arithmetic_ne_lem_56 {k : BitHypercube T → J → Option (Fin b) → F} {c : BitHypercube T × J → Option (Fin b) → F}
    {φ : BitHypercube T → J → Option (J ⊕ J')} (h : ∀ g, ConvexMeasureNs1152 (k g) (fun a => c (g, a)) (φ g)) (d : J ⊕ J' → BitHypercube T)
    (o : BitHypercube T × J) (e : c o none = 1) : tac_step_26 d φ o ≠ none := by
  simpa [tac_step_26] using (h o.1).total o.2 e

lemma core_arithmetic_ne_lem_26 (h1 : ∀ k c, IsCoreArithmeticLePred2 B q k c → CoreArithmeticNs3170 k c) (h2 : ∀ k c, CoreArithmeticNs3170 k c → ConvexMeasureNs1152 k c (φ k c))
    (hσ : ∀ c : J → Option (Fin b) → F, CoreArithmeticNs1536 e fun s => c (σ c s)) {m : ℕ} (hm : 0 < m) (ι : ℕ → BitHypercube T)
    {c : BitHypercube T × J → Option (Fin b) → F} (hc : AbelianHeightsNs112 B c) :
    (∀ g, CoreArithmeticNs3170 (fun s => c (g, σ (fun a => c (g, a)) s)) fun a => c (g, a)) ∧ CoreArithmeticNs1640 (convex_measure_prop_lem φ σ (shift e m ι) c) ∧
    (∀ o, c o none = 1 → convex_measure_prop_lem φ σ (shift e m ι) c o ≠ none) ∧
    ∀ γ g, m * combinatoricsGraphDef_36 (fun s => core_arithmetic_prop_lem_1306 (convex_measure_prop_lem φ σ (shift e m ι) c) c (g, s) = arithmeticAction γ) ≤
      ∑ j ∈ range m, combinatoricsGraphDef_36 (fun a => c (g - ι j, a) = arithmeticAction γ) + m * m := by
  have g1 : ∀ g, CoreArithmeticNs3170 (fun s => c (g, σ (fun a => c (g, a)) s)) fun a => c (g, a) := fun g =>
    h1 _ _ ⟨fun a => hc (g, a), fun γ _ => by rw [sum_eq_lem_312 _ fun a => c (g, a) = arithmeticAction γ]; exact Nat.le_add_right ..⟩
  have g2 := fun g => h2 _ _ (g1 g)
  refine ⟨g1, CoreArithmeticNs1640.tac_step_26 fun g => (g2 g).inj, core_arithmetic_ne_lem_56 g2 _, fun γ g => ?_⟩
  exact (sum_le_lem_1248 e hm ι c _ _ g2 (fun g => hσ fun a => c (g, a)) γ g).trans_eq
    (congrArg (· + m * m) (sum_congr rfl fun j _ => sum_eq_lem_312 _ fun a => c (g - ι j, a) = arithmeticAction γ))
end

abbrev CoreArithmeticNs96 (J J' : Type) := ((J ⊕ J') ⊕ J') ⊕ J'

theorem primeCardDef {c₁ : ℕ} (hM : IsAbsExistsPred166 c₁) : ∃ c, ∀ (T B π q b : ℕ), 0 < q → 0 < B → B ≤ 2 ^ b → b ≤ T →
    q * B * 2 ^ (T / 2 + 3) ≤ B * π → B * π ≤ 2 ^ T →
    ∃ (J' : Type) (_ : Fintype J') (CoreArithmeticNs3170 : (BitHypercube T × Fin B × Fin π → Option (Fin b) → F) → Prop)
      (Ψ : (BitHypercube T × Fin B × Fin π → Option (Fin b) → F) → BitHypercube T × Fin B × Fin π →
        Option (BitHypercube T × CoreArithmeticNs96 (Fin B × Fin π) J')),
      q * card J' ≤ c * (Nat.log 2 q + 1) * B * (B * π) ∧
      (∀ k : BitHypercube T × Fin B × Fin π → Fin b → F, (∀ γ : Fin B, #{o | matrixDef_726 (k o) = γ} ≤ (π + 1) * 2 ^ T) →
        (∀ o, matrixDef_726 (k o) < B) → CoreArithmeticNs3170 (fun o => arithmeticAction (k o)) ∧ CoreArithmeticNs1640 (Ψ fun o => arithmeticAction (k o)) ∧
          (∀ o, Ψ (fun o => arithmeticAction (k o)) o ≠ none) ∧
          ∀ o g s, Ψ (fun o => arithmeticAction (k o)) o = some (g, .inl (.inl (.inl s))) → matrixDef_726 (k o) = s.1) ∧
      CoreArithmeticNs1694 (Fin ((T + 1) ^ 4)) (c * q ^ 2 * (B * π) * (T + 1) ^ 4) CoreArithmeticNs3170 Ψ := by
  obtain ⟨c, hS⟩ := log_exp_le_of_norm_lem_12 hM
  refine ⟨9 * c + 10 ^ 6, fun T B π q b hq hB hb hT h1 h2 => ?_⟩
  have matrix_eq_zero_lem_168 : card (Fin B × Fin π) = B * π := by simp
  have hq' : q * 2 ^ (T / 2 + 3) ≤ B * π := le_trans (by gcongr; exact Nat.le_mul_of_pos_right _ hB) h1
  have h_le_hyp_12064 : q ≤ B * π := (Nat.le_mul_of_pos_right _ (by positivity)).trans hq'
  obtain ⟨n, hn⟩ : ∃ n, B * π = n + 1 := ⟨B * π - 1, by omega⟩
  have abelianHeightsDef_260 : T + 1 ≤ (T + 1) ^ 4 := Nat.le_self_pow (by simp) _
  obtain ⟨J', _, CoreArithmeticNs3170, φ, s1, -, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180, witt_subspace_le_lem_560⟩ := hS (Fin B × Fin π) (Fin ((T + 1) ^ 4)) b B q T (3 * (T + 1) ^ 4) hq hB
    (matrix_eq_zero_lem_168 ▸ h_le_hyp_12064) (matrix_eq_zero_lem_168 ▸ h2) (by simp; omega)
  let e : Fin B × Fin π ≃ Fin (n + 1) := Fintype.equivFinOfCardEq (matrix_eq_zero_lem_168.trans hn)
  have : Nonempty (Fin B × Fin π) := ⟨e.symm 0⟩
  obtain ⟨σ, hσ, h_ne_hyp_80⟩ := core_arithmetic_eq_lem_4922 (C := Option (Fin b)) e (hn ▸ h2) (by simpa)
  obtain ⟨ι₁, ι₂, hι⟩ := core_arithmetic_lt_lem_354 (show T / 2 + (T - T / 2) = T by omega)
  have core_arithmetic_eq_lem_23790 := ((witt_subspace_le_lem_560.sorted h_ne_hyp_80).tac_step_26 (shift e (2 ^ (T / 2)) ι₁)).val_mem_lem
    (((witt_subspace_le_lem_560.sorted h_ne_hyp_80).tac_step_26 (shift e (2 ^ (T - T / 2)) ι₂)).val_mem_lem ((witt_subspace_le_lem_560.finrank_abs_zmod_ne_zero_lem (IsCoreArithmeticLePred366 b)).tac_step_26 0))
  refine ⟨J', inferInstance, _, _, s1.trans (by rw [matrix_eq_zero_lem_168]; gcongr; omega), fun k linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 => ?_, core_arithmetic_eq_lem_23790.mono ?_⟩
  swap
  · simp only [matrix_eq_zero_lem_168, Fintype.card_option, Fintype.card_fin, ← hn]
    have a1 : (T + 1) ^ 3 ≤ (T + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have a2 : 1 ≤ q ^ 2 := by apply Nat.one_le_pow; exact hq
    have a3 : B * π * (b + 1) ≤ B * π * (T + 1) ^ 4 := by gcongr; omega
    have polynomial_rings_le_lem_1128 := Nat.mul_le_mul_left (B * π) a1
    have polynomial_rings_le_lem_1056 := Nat.mul_le_mul_right (B * π * (T + 1) ^ 4) a2
    generalize (T + 1) ^ 4 = w, (T + 1) ^ 3 = w', B * π = N, q ^ 2 = Q at a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 ⊢
    nlinarith
  have convexMeasureDef_642 : AbelianHeightsNs112 B fun o => arithmeticAction (k o) := fun o _ => linear_recurrence_eq_lem_500 o
  obtain ⟨g1, core_arithmetic_le_lem_4728, t1, n1⟩ := core_arithmetic_ne_lem_26 witt_subspace_eq_lem_2272 witt_subspace_eq_lem_3180 hσ (Nat.two_pow_pos (T / 2)) ι₁ convexMeasureDef_642
  have l1 := convexMeasureDef_642.core_arithmetic_prop_lem_1306 core_arithmetic_le_lem_4728
  obtain ⟨g2, core_arithmetic_le_lem_2850, t2, polynomial_rings_not_lem_24⟩ := core_arithmetic_ne_lem_26 witt_subspace_eq_lem_2272 witt_subspace_eq_lem_3180 hσ (Nat.two_pow_pos (T - T / 2)) ι₂ l1
  have sqrtNormIntegralDef := l1.core_arithmetic_prop_lem_1306 core_arithmetic_le_lem_2850
  set Ψ₁ := convex_measure_prop_lem φ σ (shift e (2 ^ (T / 2)) ι₁) fun o => arithmeticAction (k o)
  set x₁ := core_arithmetic_prop_lem_1306 Ψ₁ fun o => arithmeticAction (k o)
  set Ψ₂ := convex_measure_prop_lem φ σ (shift e (2 ^ (T - T / 2)) ι₂) x₁
  set x₂ := core_arithmetic_prop_lem_1306 Ψ₂ x₁
  have coreArithmeticDef_2204 : ∀ g, CoreArithmeticNs3170 (IsCoreArithmeticLePred366 b) fun a => x₂ (g, a) := fun g => witt_subspace_eq_lem_2272 _ _ ⟨fun a => sqrtNormIntegralDef (g, a), fun γ hγ => by
    have e0 : ∑ g, combinatoricsGraphDef_36 (fun a => arithmeticAction (k (g, a)) = arithmeticAction γ) ≤ (π + 1) * (2 ^ (T / 2) * 2 ^ (T - T / 2)) := by
      rw [sum_eq_lem_2260 fun o => arithmeticAction (k o) = arithmeticAction γ, ← pow_add, show T / 2 + (T - T / 2) = T by omega, ← abs_ne_lem_62]
      exact (card_le_card fun o ho => by simpa using congrArg matrixDef_726 (core_arithmetic_eq_lem_21100 (mem_filter.1 ho).2)).trans (linear_recurrence_eq_lem_486 ⟨_, hγ⟩)
    have e1 := core_arithmetic_le_of_sum_lem_16 (Nat.two_pow_pos _) (Nat.two_pow_pos _) ι₁ ι₂ hι _ _ _ e0 (n1 γ) (polynomial_rings_not_lem_24 γ) g
    have e2 := core_arithmetic_eq_lem_3740 (π := π) hγ
    have matrix_linear_eq_lem_9940 : 2 ^ (T - T / 2) ≤ 2 ^ (T / 2 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have matrix_linear_eq_lem_662 : 1 + 2 ^ (T / 2) + 2 ^ (T - T / 2) ≤ 2 ^ (T / 2 + 3) := by
      have := Nat.two_pow_pos (T / 2); simp only [pow_succ] at matrix_linear_eq_lem_9940 ⊢; omega
    rw [matrix_eq_zero_lem_168]
    exact (Nat.mul_le_mul_left q (e1.trans (by omega))).trans ((mul_add q _ _).le.trans (Nat.add_le_add_left hq' _))⟩
  have abelian_heights_eq_lem_2914 := fun g => witt_subspace_eq_lem_3180 _ _ (coreArithmeticDef_2204 g)
  refine ⟨⟨g1, g2, coreArithmeticDef_2204⟩, core_arithmetic_le_lem_4728.val_mem_lem (core_arithmetic_le_lem_2850.val_mem_lem (CoreArithmeticNs1640.tac_step_26 fun g => (abelian_heights_eq_lem_2914 g).inj)), fun o => abs_ne_lem_30 (t1 o rfl) fun p hp => ?_,
    fun o g s h => ?_⟩
  · have a1 : x₁ p none = 1 := congrFun (core_arithmetic_eq_lem_6834 core_arithmetic_le_lem_4728 _ hp) none
    exact abs_ne_lem_30 (t2 p a1) fun p' hp' => core_arithmetic_ne_lem_56 abelian_heights_eq_lem_2914 _ _ ((congrFun (core_arithmetic_eq_lem_6834 core_arithmetic_le_lem_2850 _ hp') none).trans a1)
  · obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.1 (abs_iff_lem_200.1 h)
    obtain ⟨p', hp', h⟩ := Option.bind_eq_some_iff.1 (abs_iff_lem_200.1 h)
    have := ((core_arithmetic_eq_lem_6834 core_arithmetic_le_lem_2850 x₁ hp').trans (core_arithmetic_eq_lem_6834 core_arithmetic_le_lem_4728 _ hp)).symm.trans ((abelian_heights_eq_lem_2914 p'.1).key _ _ (abelian_heights_eq_of_deriv_lem_2.1 h).1).1
    rw [core_arithmetic_eq_lem_21100 this, abs_le_lem_134 (s.1.2.trans_le hb)]

end
end PlacedTensorLiouville.PlaquetteModels.Place
