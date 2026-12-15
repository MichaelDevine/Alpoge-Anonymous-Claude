module
public import Proofs.CoreArithmetic.PlaceCoreArithmeticEqPart3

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
    (hΨ : CoreArithmeticNs1640 Ψ) : AbelianHeightsNs112 B (core_arithmetic_prop_lem_1306 Ψ c) := by
  intro o ho
  obtain ⟨o', e⟩ := core_arithmetic_exists_lem_804 ho
  rw [core_arithmetic_eq_lem_6834 hΨ c e] at ho ⊢
  exact h o' ho

lemma sum_eq_lem_312 (σ : J ≃ J) (p : J → Prop) : combinatoricsGraphDef_36 (fun s => p (σ s)) = combinatoricsGraphDef_36 p := by
  unfold combinatoricsGraphDef_36
  exact Finset.card_equiv σ (by simp)

lemma sum_eq_lem_2260 {G : Type} [Fintype G] (p : G × J → Prop) : ∑ g, combinatoricsGraphDef_36 (fun a => p (g, a)) = combinatoricsGraphDef_36 p := by
  simp only [combinatoricsGraphDef_36, Finset.card_filter, Fintype.sum_prod_type]

def IsCoreArithmeticLePred366 {π : ℕ} (b : ℕ) (s : Fin B × Fin π) : Option (Fin b) → F := arithmeticAction (normDef_18 b s.1)

lemma core_arithmetic_eq_lem_3740 {π : ℕ} {γ : Fin b → F} (h : matrixDef_726 γ < B) :
    π ≤ combinatoricsGraphDef_36 fun s : Fin B × Fin π => IsCoreArithmeticLePred366 b s = arithmeticAction γ := by
  have := Finset.card_le_card_of_injOn (s := (univ : Finset (Fin π)))
    (t := {s : Fin B × Fin π | IsCoreArithmeticLePred366 b s = arithmeticAction γ}) (fun p => ((⟨matrixDef_726 γ, h⟩ : Fin B), p))
    (by
      intro p _
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, congrArg arithmeticAction (core_arithmetic_eq_lem_9354 rfl).symm⟩) (by intro p _ p' _ e; simpa using e)
  simpa [combinatoricsGraphDef_36] using this

lemma core_arithmetic_eq_lem_21100 {γ γ' : Fin b → F} (h : arithmeticAction γ = arithmeticAction γ') : γ = γ' := by
  funext t
  simpa [arithmeticAction] using congrFun h (some t)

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
  have hg : ∀ g, CoreArithmeticNs3170 (fun s => c (g, σ (fun a => c (g, a)) s)) fun a => c (g, a) := fun g =>
    h1 _ _ ⟨fun a => hc (g, a), fun γ _ => by dsimp only; rw [sum_eq_lem_312 (σ fun a => c (g, a)) (fun a => c (g, a) = arithmeticAction γ)]; omega⟩
  have h_cont_hyp_126 := fun g => h2 _ _ (hg g)
  refine ⟨hg, CoreArithmeticNs1640.tac_step_26 fun g => (h_cont_hyp_126 g).inj, fun o => core_arithmetic_ne_lem_56 h_cont_hyp_126 _ o, fun γ g => ?_⟩
  have := sum_le_lem_1248 e hm ι c _ _ h_cont_hyp_126 (fun g => hσ fun a => c (g, a)) γ g
  rwa [Finset.sum_congr rfl fun j _ => sum_eq_lem_312 (σ fun a => c (g - ι j, a)) (fun a => c (g - ι j, a) = arithmeticAction γ)] at this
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
  obtain ⟨c₀, hc₀⟩ := log_exp_le_of_norm_lem_12 hM
  refine ⟨9 * c₀ + 10 ^ 6, fun T B π q b hq hB h_step_hyp_18248 h_step_hyp_6868 h_eq_hyp_190 h_step_hyp_41560 => ?_⟩
  have hp2 : 1 ≤ 2 ^ (T / 2 + 3) := Nat.one_le_two_pow
  have h_le_hyp_12064 : q ≤ B * π := le_trans (by
    calc q = q * 1 * 1 := by ring
      _ ≤ q * B * 2 ^ (T / 2 + 3) := by gcongr; omega) h_eq_hyp_190
  have val_fld_1524 : T + 1 ≤ (T + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
  obtain ⟨J', _, CoreArithmeticNs3170, φ, hJ', -, h1, h2, hst⟩ := hc₀ (Fin B × Fin π) (Fin ((T + 1) ^ 4)) b B q T (3 * (T + 1) ^ 4)
    hq hB (by simpa using h_le_hyp_12064) (by simpa using h_step_hyp_41560) (by simp; omega)
  obtain ⟨n, hn⟩ : ∃ n, B * π = n + 1 := Nat.exists_eq_add_one.mpr (by omega)
  have : Nonempty (Fin B × Fin π) := ⟨(⟨0, hB⟩, ⟨0, by rcases Nat.eq_zero_or_pos π with h | h <;> simp_all⟩)⟩
  let e : Fin B × Fin π ≃ Fin (n + 1) := Fintype.equivFinOfCardEq (by simpa using hn)
  obtain ⟨σ, hσ, h_mvpoly_poly_le_hyp_2⟩ := core_arithmetic_eq_lem_4922 (C := Option (Fin b)) e (T := T) (hn ▸ h_step_hyp_41560) (by simpa using h_step_hyp_6868)
  obtain ⟨ι₁, ι₂, hι⟩ := core_arithmetic_lt_lem_354 (T := T) (T₁ := T / 2) (T₂ := T - T / 2) (by omega)
  have hA := ((hst.sorted h_mvpoly_poly_le_hyp_2).tac_step_26 (shift e (2 ^ (T / 2)) ι₁ : _ ⊕ J' → BitHypercube T))
  have hB' := ((hst.sorted h_mvpoly_poly_le_hyp_2).tac_step_26 (shift e (2 ^ (T - T / 2)) ι₂ : _ ⊕ J' → BitHypercube T))
  have hC := (hst.finrank_abs_zmod_ne_zero_lem (IsCoreArithmeticLePred366 (π := π) b)).tac_step_26 (0 : _ ⊕ J' → BitHypercube T)
  refine ⟨J', inferInstance, _, _,
    le_trans hJ' (by simp only [Fintype.card_prod, Fintype.card_fin]; gcongr; omega), ?_, (hA.val_mem_lem (hB'.val_mem_lem hC)).mono ?_⟩
  · intro k h_step_hyp_51620 hk
    set c0 : BitHypercube T × (Fin B × Fin π) → Option (Fin b) → F := fun o => arithmeticAction (k o) with hc0
    have h_le_hyp_4022 : AbelianHeightsNs112 B c0 := fun o _ => hk o
    obtain ⟨g1, p1, t1, n1⟩ := core_arithmetic_ne_lem_26 h1 h2 hσ (m := 2 ^ (T / 2)) (by positivity) ι₁ h_le_hyp_4022
    have val_fld_5668 := h_le_hyp_4022.core_arithmetic_prop_lem_1306 p1
    obtain ⟨g2, p2, t2, polynomial_rings_not_lem_24⟩ := core_arithmetic_ne_lem_26 h1 h2 hσ (m := 2 ^ (T - T / 2)) (by positivity) ι₂ val_fld_5668
    have hL2 := val_fld_5668.core_arithmetic_prop_lem_1306 p2
    set c1 := core_arithmetic_prop_lem_1306 (convex_measure_prop_lem φ σ (shift e (2 ^ (T / 2)) ι₁) c0) c0 with hc1
    set c2 := core_arithmetic_prop_lem_1306 (convex_measure_prop_lem φ σ (shift e (2 ^ (T - T / 2)) ι₂) c1) c1 with norm_le_lem_26
    have h_dvd_hyp_98 : 1 + 2 ^ (T / 2) + 2 ^ (T - T / 2) ≤ 2 ^ (T / 2 + 3) := by
      have a1 : 2 ^ (T - T / 2) ≤ 2 ^ (T / 2) * 2 :=
        (Nat.pow_le_pow_right (by norm_num) (show T - T / 2 ≤ T / 2 + 1 by omega)).trans_eq (pow_succ _ _)
      have a2 : 2 ^ (T / 2 + 3) = 2 ^ (T / 2) * 8 := by rw [pow_add]; norm_num
      have a3 := Nat.one_le_two_pow (n := T / 2)
      omega
    have coreArithmeticDef_2204 : ∀ g, CoreArithmeticNs3170 (IsCoreArithmeticLePred366 b) fun a => c2 (g, a) := by
      intro g
      refine h1 _ _ ⟨fun a => hL2 (g, a), fun γ hγ => ?_⟩
      have hsum : ∑ g, combinatoricsGraphDef_36 (fun a => c0 (g, a) = arithmeticAction γ) ≤ (π + 1) * (2 ^ (T / 2) * 2 ^ (T - T / 2)) := by
        rw [sum_eq_lem_2260 (fun o => c0 o = arithmeticAction γ), ← pow_add, show T / 2 + (T - T / 2) = T by omega]
        refine le_trans (Finset.card_le_card ?_) (h_step_hyp_51620 ⟨matrixDef_726 γ, hγ⟩)
        intro o
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun h => congrArg matrixDef_726 (core_arithmetic_eq_lem_21100 h)
      have h_eq_hyp_32 := core_arithmetic_le_of_sum_lem_16 (by positivity) (by positivity) ι₁ ι₂ hι (fun g => combinatoricsGraphDef_36 fun a => c0 (g, a) = arithmeticAction γ)
        (fun g => combinatoricsGraphDef_36 fun a => c1 (g, a) = arithmeticAction γ) (fun g => combinatoricsGraphDef_36 fun a => c2 (g, a) = arithmeticAction γ) hsum (fun g => n1 γ g)
        (fun g => polynomial_rings_not_lem_24 γ g) g
      have hP := core_arithmetic_eq_lem_3740 (π := π) hγ
      simp only [Fintype.card_prod, Fintype.card_fin]
      have linear_recurrence_eq_lem_486 := Nat.mul_le_mul_left q h_eq_hyp_32
      have linear_recurrence_eq_lem_500 := Nat.mul_le_mul_left q hP
      have linear_recurrence_eq_lem_320 := Nat.mul_le_mul_left q h_dvd_hyp_98
      have linear_recurrence_eq_lem_844 : q * 2 ^ (T / 2 + 3) ≤ q * B * 2 ^ (T / 2 + 3) := by
        rw [mul_comm q B, mul_assoc]; exact Nat.le_mul_of_pos_left _ hB
      exact (linear_recurrence_eq_lem_486.trans_eq (by ring : q * (π + 1 + 2 ^ (T / 2) + 2 ^ (T - T / 2)) =
        q * π + q * (1 + 2 ^ (T    / 2) + 2 ^ (T - T / 2)))).trans (add_le_add linear_recurrence_eq_lem_500 ((linear_recurrence_eq_lem_320.trans linear_recurrence_eq_lem_844).trans h_eq_hyp_190))
    have hM3 := fun g => h2 _ _ (coreArithmeticDef_2204 g)
    refine ⟨⟨g1, g2, coreArithmeticDef_2204⟩, CoreArithmeticNs1640.val_mem_lem p1 (CoreArithmeticNs1640.val_mem_lem p2 (CoreArithmeticNs1640.tac_step_26 fun g => (hM3 g).inj)), fun o => ?_, fun o g s h => ?_⟩
    · refine abs_ne_lem_30 (t1 o rfl) fun p hp => abs_ne_lem_30 (t2 p ?_) fun p' hp' => core_arithmetic_ne_lem_56 hM3 0 p' ?_
      · rw [hc1, core_arithmetic_eq_lem_6834 p1 c0 hp]; rfl
      · rw [norm_le_lem_26, core_arithmetic_eq_lem_6834 p2 c1 hp', hc1, core_arithmetic_eq_lem_6834 p1 c0 hp]; rfl
    · rw [abs_iff_lem_200, Option.bind_eq_some_iff] at h
      obtain ⟨p, hp, h⟩ := h
      rw [abs_iff_lem_200, Option.bind_eq_some_iff] at h
      obtain ⟨p', hp', h⟩ := h
      rw [abelian_heights_eq_of_deriv_lem_2] at h
      have hk' := ((hM3 p'.1).key p'.2 s h.1).1
      change c2 p' = IsCoreArithmeticLePred366 b s at hk'
      rw [norm_le_lem_26, core_arithmetic_eq_lem_6834 p2 c1 hp', hc1, core_arithmetic_eq_lem_6834 p1 c0 hp] at hk'
      rw [core_arithmetic_eq_lem_21100 hk', abs_le_lem_134 (s.1.isLt.trans_le h_step_hyp_18248)]
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
    rw [← hn]
    have linear_recurrence_eq_lem_486 : B * π * (b + 1) ≤ B * π * (T + 1) ^ 4 := Nat.mul_le_mul_left _ (by omega)
    have linear_recurrence_eq_lem_500 : B * π * (T + 1) ^ 3 ≤ B * π * (T + 1) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by norm_num))
    have linear_recurrence_eq_lem_320 : B * π * (T + 1) ^ 4 ≤ q ^ 2 * (B * π * (T + 1) ^ 4) := Nat.le_mul_of_pos_left _ (by positivity)
    generalize B * π = X at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 ⊢
    generalize (T + 1) ^ 4 = Y at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 ⊢
    generalize (T + 1) ^ 3 = Z at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 ⊢
    generalize q ^ 2 = Q at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 ⊢
    nlinarith [Nat.zero_le (X * Y)]

end
end PlacedTensorLiouville.PlaquetteModels.Place
