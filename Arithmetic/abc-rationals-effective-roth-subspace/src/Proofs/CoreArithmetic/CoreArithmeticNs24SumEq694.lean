module

public import Proofs.CoreArithmetic.PlaquetteModelsConvexMeasure52
public import Proofs.CoreArithmetic.PlaquetteModelsAbsLe2132
public import Proofs.CoreArithmetic.CoreArithmeticNs24CoreArithmeticEqPart2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs24
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152)
open Fintype (card)
noncomputable section

lemma sum_eq_lem_694 {A B : Type} [Fintype A] [Fintype B] (a : A × B → F) : wt a = ∑ i, wt fun j => a (i, j) := by
  simp only [wt, card_filter, Fintype.sum_prod_type]

lemma core_arithmetic_prop_lem_852 [Val] {T : ℕ} {ι : Type} [Fintype ι] {MatrixLinearNs718 : Frame} {h i : ℕ} {p q : CoreArithmeticNs3738} {f : (BitHypercube T → ι → F) → ConvexMeasureNs1494}
    (H : Box MatrixLinearNs718 h i p f) (e : p.tensor_liouville_eq_lem = q.tensor_liouville_eq_lem) (h1 : p.cm ≤ q.cm) (h2 : p.s ≤ q.s) (h3 : p.α ≤ q.α) (h4 : p.S ≤ q.S) :
    Box MatrixLinearNs718 h i q f := by
  obtain ⟨S, _, B, a, b, c, d⟩ := H
  have := Nat.mul_le_mul_right (2 ^ T) h1
  exact ⟨S, _, B, a.trans h4, b.mono h2 h3 fun _ _ => rfl,
    fun x => ⟨(c x).1.trans (pow_le_pow_right₀ one_le_two this), e ▸ (c x).2⟩, fun c' hc => e ▸ d c' (by omega)⟩

lemma sum_le_lem_572 {MatrixLinearNs2282 : Type} [Fintype MatrixLinearNs2282] {b : MatrixLinearNs2282 → ℝ} {act fl : MatrixLinearNs2282 → ℕ} {S : ℝ} {N w x σ PolynomialRingsNs1072 Δ ν : ℕ}
    (hb : ∀ t, b t ≤ 2 * S + 9 * N * w - act t * w / 4 + 2 * (x + 2) * w * fl t) (hact : 64 * PolynomialRingsNs1072 ≤ ∑ t, act t)
    (hfl : ∑ t, fl t ≤ 4 * σ) (hσ : 8 * (x + 2) * σ ≤ PolynomialRingsNs1072) (h_le_hyp_15188 : card MatrixLinearNs2282 * N ≤ PolynomialRingsNs1072) (hΔ : Δ ≤ PolynomialRingsNs1072 * w)
    (hν : ν ≤ PolynomialRingsNs1072 * w) : ∑ t, b t ≤ 2 * (card MatrixLinearNs2282 * S - Δ - ν) := by
  refine (sum_le_sum fun t _ => hb t).trans ?_
  rw [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_div, ← sum_mul, ← mul_sum,
    ← Nat.cast_sum, ← Nat.cast_sum]
  have h1 : 2 * (x + 2) * (∑ t, fl t) * w ≤ PolynomialRingsNs1072 * w :=
    Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ hfl).trans (by linarith))
  have h2 := Nat.mul_le_mul_right w hact
  have h3 := Nat.mul_le_mul_right w h_le_hyp_15188
  rify at h1 h2 h3 hΔ hν
  push_cast
  linarith

variable {T : ℕ} {Q X A₁ A₂ Y : Type}

def coreArithmeticDef_8 (z : X → F) (a : A₁ ⊕ A₂ → F) : (X ⊕ A₁) ⊕ A₂ → F :=
  Sum.elim (Sum.elim z fun j => a (.inl j)) fun j => a (.inr j)
def coreArithmeticDef_1492 (e : Q → X → Y) (q : Q) : (X ⊕ A₁) ⊕ A₂ → Y ⊕ Q × (A₁ ⊕ A₂) :=
  Sum.elim (Sum.elim (fun v => .inl (e q v)) fun j => .inr (q, .inl j)) fun j => .inr (q, .inr j)
lemma core_arithmetic_eq_lem_17062 (e : Q → X → Y) (q : Q) (y : Y → F) (u : Q × (A₁ ⊕ A₂) → F) :
    (fun v => Sum.elim y u (coreArithmeticDef_1492 e q v)) = coreArithmeticDef_8 (fun v => y (e q v)) fun j => u (q, j) :=
  funext fun v => by rcases v with (_ | _) | _ <;> rfl

lemma sum_eq_lem_1626 {A : Type} [Fintype Q] [Fintype A] (f : (BitHypercube T × Q → A → F) → ConvexMeasureNs1494) :
    ∑ u : BitHypercube T → Q × A → F, f (fun t j => u t.1 (t.2, j)) = ∑ y, f y :=
  Fintype.sum_equiv ⟨fun u t j => u t.1 (t.2, j), fun y g p => y (g, p.1) p.2, fun _ => rfl, fun _ => rfl⟩ _ _
    fun _ => rfl

def AbelianHeightsNs314 {MatrixLinearNs2282 A CoreArithmeticNs2402 : Type} [Fintype MatrixLinearNs2282] [Fintype CoreArithmeticNs2402] (fl : Bool × Bool → CoreArithmeticNs2402 → A) (σ : ℕ) (y : MatrixLinearNs2282 → A → F) : Prop :=
  ∀ c, ∑ t, wt (fun j => y t (fl c j)) ≤ σ

lemma core_arithmetic_eq_of_prod_lem_2 [Val] [Fintype Q] {CoreArithmeticNs2402 : Type} [Fintype CoreArithmeticNs2402] {s : ℕ} {PolynomialRingsNs2010 : ((X ⊕ A₁) ⊕ A₂ → F) → ConvexMeasureNs1494} (h : TensorLiouvilleNs122 s PolynomialRingsNs2010)
    (e : Q → X → Y) (fl : Bool × Bool → CoreArithmeticNs2402 → A₁ ⊕ A₂) (σ : ℕ) (hT : card (Q × CoreArithmeticNs2402) ≤ 2 ^ T) :
    IsTensorLiouvilleEqPred28 (4 * (10 ^ 5 * (card (Q × CoreArithmeticNs2402) + (T + 1) ^ 2)) + card Q * s) 0
      fun x : BitHypercube T → Y ⊕ Q × (A₁ ⊕ A₂) → F => propIndicator (AbelianHeightsNs314 fl σ fun (t : BitHypercube T × Q) j => x t.1 (.inr (t.2, j))) *
        ∏ t : BitHypercube T × Q, PolynomialRingsNs2010 fun v => x t.1 (coreArithmeticDef_1492 e t.2 v) := by
  refine ((CoreArithmeticNs1730.sum_prod_mem_of_mvpoly_poly_lem fun c : Bool × Bool => CoreArithmeticNs1730.convexMeasureDef_16 (sum_le_lem_810 (ι := Y ⊕ Q × (A₁ ⊕ A₂))
    (a := fun x (p : Q × CoreArithmeticNs2402) => x (.inr (p.1, fl c p.2))) (fun _ => .polynomialRingsDef_42 _) σ hT)).mul
    (CoreArithmeticNs1730.core_arithmetic_eq_lem_236 (card_prod_eq_lem_10 fun q => tensor_liouville_eq_lem_614 h (coreArithmeticDef_1492 e q)))).mono (by simp) (by simp) fun _ x => ?_
  simp only [prod_eq_lem_438, AbelianHeightsNs314, sum_eq_lem_694, Fintype.sum_prod_type, Fintype.prod_prod_type]

lemma prod_eq_lem_268 [Fintype Q] {J WittSubspaceNs754 Kv S : Type} (z : BitHypercube T → Q × J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kv) → F) (a b : BitHypercube T → Q × S → F) :
    prodDef_10 z * propIndicator (a = b) = ∏ t, CoreArithmeticInjNs2 (fun j => artin_galois_prop_lem_26 (core_arithmetic_eq_lem_224 z a b) t (.inl j)) *
      propIndicator (∀ j, artin_galois_prop_lem_26 (core_arithmetic_eq_lem_224 z a b) t (.inr (false, j)) = artin_galois_prop_lem_26 (core_arithmetic_eq_lem_224 z a b) t (.inr (true, j))) := by
  rw [prod_mul_distrib, prod_eq_lem_438, Fintype.prod_prod_type]
  exact congrArg₂ _ rfl (core_arithmetic_eq_lem_7614 ⟨fun e _ _ => by subst e; rfl, fun e => funext₂ fun g p => e (g, p.1) p.2⟩)

theorem core_arithmetic_exists_lem_400 [Val] {MatrixLinearNs718 : Frame} {h i x w s C E N k τ W σ m : ℕ} {p : TensorLiouvilleNs32} {p' : CoreArithmeticNs3738}
    (HI : PolynomialRingsNs2242 MatrixLinearNs718.D i p x w s C) (hF : MatrixLinearNs718.Flat i (i + 3) h) (Q J WittSubspaceNs754 : Type) [Fintype Q] [Fintype J] [Fintype WittSubspaceNs754]
    (hQ : card Q ≤ W) (matrix_eq_zero_lem_168 : card J ≤ N) (hN : N ≤ 2 ^ k) (hK : card WittSubspaceNs754 ≤ τ) (hk : 2 * k ≤ τ) (hC : C ≤ E)
    (hE : 1 ≤ E) (hw : E * (τ + 1) ≤ w) (hT : W * (E * N) ≤ 2 ^ T) (hp : p.MatrixLinearNs364 h (2 ^ T * W * (E * N)) σ)
    (hσ : 8 * (x + 2) * σ ≤ 2 ^ T * W * N) (hΔ : MatrixLinearNs718.Δ ≤ 2 ^ T * W * N * w)
    (hm : W * (E * N * w + E * N * (s + w) + E * N * (p.m + 2)) ≤ m)
    (injSumDef_2 : ∀ (J' : Type) [Fintype J'], card J' ≤ 100 * (x + 2) ^ 2 * N →
      ∃ CoreArithmeticNs3170 : (BitHypercube T × Q × J' → F) → Prop, (∀ S, wt S ≤ 64 * N * W * 2 ^ T → CoreArithmeticNs3170 S) ∧
        Box MatrixLinearNs718 h (i + 3) p' fun y : BitHypercube T → Q × J' × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w) → F =>
          propIndicator (CoreArithmeticNs3170 fun r => y r.1 (r.2.1, r.2.2, .inl (.inl true))) * prodDef_10 y) :
    Box MatrixLinearNs718 h i (⟨3, m + W * (E * N * w), 4 * (10 ^ 5 * (W * (E * N) + (T + 1) ^ 2)) + W * (E * N * (s + w)) +
      W * (E * N * w), 0, W * (N * (x * w))⟩ + p') (prodDef_10 (T := T) (Q := Q) (J := J) (WittSubspaceNs754 := WittSubspaceNs754) (Kv := CoreArithmeticNs1946 x w)) := by
  obtain ⟨A₁, A₂, J', CoreArithmeticNs2402, MatrixLinearNs1586, _, _, _, _, _, F₁, PolynomialRingsNs2010, r, f₁, f₂, nm, coreArithmeticDef_2748, linearRecurrenceDef_38, cF, cN, hL, h_le_hyp_7124, hr, E₁, E₂, hnm, h_eq_hyp_4572⟩ :=
    HI J WittSubspaceNs754 N k τ matrix_eq_zero_lem_168 hN hK hk ((Nat.mul_le_mul_right _ hC).trans hw)
  obtain ⟨CoreArithmeticNs3170, hG, hB⟩ := injSumDef_2 J' linearRecurrenceDef_38
  choose b hb h_step_hyp_31300 using h_eq_hyp_4572
  have h_det_le_hyp : C * N ≤ E * N := Nat.mul_le_mul_right _ hC
  have h_step_hyp_33688 : card (A₁ ⊕ A₂) ≤ E * N * w := by simpa using coreArithmeticDef_2748.trans (Nat.mul_le_mul_right _ h_det_le_hyp)
  have cs : C * N * (s + w) ≤ E * N * (s + w) := Nat.mul_le_mul_right _ h_det_le_hyp
  have h_step_hyp_10682 : card (BitHypercube T × Q) ≤ 2 ^ T * W := by simpa using hQ
  have h_step_hyp_21190 : card (Q × CoreArithmeticNs2402) ≤ W * (E * N) := by simpa using Nat.mul_le_mul hQ (cF.trans h_det_le_hyp)
  have h_le_hyp_672 : ∀ z, WittSubspaceNs1200 0 (i + 2) (PolynomialRingsNs2010 z * CoreArithmeticInjNs2 (r z)) ∧ norm_integral_eq_of_measurable_lem MatrixLinearNs718.D (PolynomialRingsNs2010 z * CoreArithmeticInjNs2 (r z)) ≤ 2 ^ (E * N * (s + w)) := fun z =>
    ⟨((h_le_hyp_7124 z).1.mono (by omega) le_rfl).mul (TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem, card_le_of_matrix_lem_6.trans ((mul_le_of_le_one_right
      (convex_measure_eq_zero_lem_728 _ _) (convex_measure_le_lem_1518 _)).trans ((h_le_hyp_7124 z).2.trans (pow_le_pow_right₀ one_le_two cs)))⟩
  let fl : Bool × Bool → CoreArithmeticNs2402 → A₁ ⊕ A₂ := fun c j => cond c.1 (.inr (f₂ c.2 j)) (.inl (f₁ c.2 j))
  refine core_arithmetic_prop_lem_852 (Box.core_arithmetic_exists_lem_4 (m := m) (e := 3) _ (fun y p => r (fun v => y (coreArithmeticDef_1492 IsCoreArithmeticEqPred10 p.1 v)) p.2) (fun p => (hr p.2).core_arithmetic_eq_lem_22754 _)
    (core_arithmetic_eq_of_prod_lem_2 hL IsCoreArithmeticEqPred10 fl σ (h_step_hyp_21190.trans hT)) (fun y => ⟨?_, ?_⟩) (fun c hc => ?_) hB) rfl ?_ ?_ le_rfl ?_
  · refine card_le_of_matrix_lem_6.trans ((mul_le_of_le_one_left (convex_measure_eq_zero_lem_728 _ _) (convex_measure_le_lem_1518 _)).trans ?_)
    refine (abs_prod_le_lem_24 _ _).trans ((prod_le_prod₀ (fun _ _ => convex_measure_eq_zero_lem_728 _ _) fun _ _ => (h_le_hyp_7124 _).2).trans ?_)
    rw [prod_const, card_univ, ← pow_mul]
    refine pow_le_pow_right₀ one_le_two ((Nat.mul_le_mul cs h_step_hyp_10682).trans ?_)
    rw [mul_comm (2 ^ T), ← mul_assoc, mul_comm _ W]
    exact Nat.mul_le_mul_right _ (le_trans (Nat.mul_le_mul_left _ (by omega)) hm)
  · exact (TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem.mul (WittSubspaceNs1200.sum_prod_mem_of_mvpoly_poly_lem fun _ _ => (h_le_hyp_7124 _).1.mono (by omega) (by omega))
  · have hc' : c + card (BitHypercube T × Q) * (E * N * w + E * N * (s + w) + E * N * (p.m + 2)) + MatrixLinearNs718.s ≤ h := by
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_left ((Nat.mul_le_mul_right _ h_step_hyp_10682).trans ?_) _) _) hc
      rw [mul_assoc, mul_comm]
      exact Nat.mul_le_mul_right _ hm
    have R₁ := core_arithmetic_prop_lem_3930 (E₁.mono (Nat.le_mul_of_pos_left N hE) ((Nat.mul_le_mul_left _ (by omega)).trans cs))
      (E₂.mono h_det_le_hyp cs) (hF.core_arithmetic_prop_lem_12 le_rfl (by omega) (by omega)) (m' := E * N * w)
      (by rw [card_eq_lem_586, ZMod.card]; exact Nat.pow_le_pow_right two_pos (le_trans (by simp) h_step_hyp_33688)) hc'
      (core_arithmetic_eq_lem_7872 hp (Nat.mul_le_mul_right _ h_step_hyp_10682)) fun z => artin_galois_prop_lem_26 (core_arithmetic_eq_lem_224 z.1 z.2.1 z.2.2)
    have R₂ := core_arithmetic_prop_lem_1654 (T := T) (Q := Q) (c := c) (i := i + 2) (hF.core_arithmetic_prop_lem_12 (by omega) (by omega) le_rfl)
      (fun z a => PolynomialRingsNs2010 (coreArithmeticDef_8 z a) * CoreArithmeticInjNs2 (r (coreArithmeticDef_8 z a))) (fun z a => nm (coreArithmeticDef_8 z a)) b (fun _ _ => h_le_hyp_672 _)
      (m' := E * N * w) (by rw [card_eq_lem_586, ZMod.card]; exact Nat.pow_le_pow_right two_pos h_step_hyp_33688)
      (by rw [mul_add] at hc'; omega) (fun ν c => (hb ν c).congr fun z => sum_eq_lem_2646 _) (fun _ y => AbelianHeightsNs314 fl σ y)
      (fun z y => CoreArithmeticNs3170 fun t => r (coreArithmeticDef_8 (z (t.1, t.2.1)) (y (t.1, t.2.1))) (t.2.2, .inl (.inl true)))
      (fun z y z' y' e => ⟨fun H c => ?_, fun H => ?_⟩) fun z y IsMvpolyPolyCardExistsPred10 matrix_linear_eq_lem_8260 nz => ?_
    · refine (R₁.trans (R₂.congr (fun z a a' => ?_) fun _ _ _ => rfl)).congr (fun z a a' => prod_eq_lem_268 ..)
        fun z a a' => ?_
      · rw [tensor_liouville_eq_of_sum_lem]
        refine sum_congr rfl fun y₁ _ => sum_congr rfl fun y₂ _ => congrArg₂ _ (core_arithmetic_eq_lem_7614 ?_) rfl
        rw [AbelianHeightsNs314, Prod.forall, Bool.forall_bool]
        rfl
      · rw [← sum_eq_lem_1626]
        refine sum_congr rfl fun u _ => ?_
        simp only [prodDef_10, core_arithmetic_eq_lem_17062, prod_mul_distrib, ← tensor_liouville_eq_zero_lem_10, Fintype.prod_prod_type]
        exact mul_mul_mul_comm ..
    · refine le_trans (sum_le_sum fun t _ => le_of_eq (congrArg wt (funext fun j => ?_))) (H c)
      rcases c with ⟨_ | _, c⟩
      exacts [((hnm _ _ (e t)).2 c j).1.symm, ((hnm _ _ (e t)).2 c j).2.symm]
    · simpa only [(hnm _ _ (e _)).1] using H
    · refine (sum_le_lem_572 (Δ := MatrixLinearNs718.Δ) (ν := card (BitHypercube T × Q) * card MatrixLinearNs1586) (fun t => h_step_hyp_31300 _ _ rfl (nz t)) ?_ ?_ hσ
        (Nat.mul_le_mul_right _ h_step_hyp_10682) hΔ ?_).trans_eq ?_
      · have := not_le.1 (mt (hG _) matrix_linear_eq_lem_8260)
        rw [sum_eq_lem_694, show 64 * N * W * 2 ^ T = 64 * (2 ^ T * W * N) by ring] at this
        simpa only [sum_eq_lem_694, Fintype.sum_prod_type] using this.le
      · have := sum_le_card_nsmul univ _ σ fun c _ => IsMvpolyPolyCardExistsPred10 c
        rw [sum_comm, card_univ, Fintype.card_prod, Fintype.card_bool, smul_eq_mul] at this
        refine le_trans (le_of_eq (sum_congr rfl fun t _ => ?_)) this
        rw [Fintype.sum_prod_type, sum_add_distrib, add_comm]
        symm
        rw [Fintype.sum_bool]
        rfl
      · rw [mul_assoc _ N]
        refine Nat.mul_le_mul h_step_hyp_10682 (cN.trans ?_)
        rw [mul_comm C, mul_assoc]
        exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hC).trans hw)
      · simp only [Fintype.card_prod, Fintype.card_fin, card_eq_lem_586, ZMod.card]
        push_cast
        ring
  · exact Nat.add_le_add_right (Nat.add_le_add_left (by simpa using Nat.mul_le_mul hQ h_step_hyp_33688) _) _
  · refine Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add ?_ (Nat.mul_le_mul hQ cs))
      (by simpa using Nat.mul_le_mul hQ h_step_hyp_33688)) _
    omega
  · exact Nat.add_le_add_right (by simpa using Nat.mul_le_mul hQ (Nat.mul_le_mul_right (x * w) matrix_eq_zero_lem_168)) _

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs24
