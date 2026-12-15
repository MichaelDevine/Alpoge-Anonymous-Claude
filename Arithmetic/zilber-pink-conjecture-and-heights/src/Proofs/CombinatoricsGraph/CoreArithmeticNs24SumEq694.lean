module
public import Proofs.CoreArithmetic.PlaquetteModelsConvexMeasure52Part2
public import Proofs.CoreArithmetic.PlaquetteModelsAbsLe2132Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs24CoreArithmeticEqPart2
import Proofs.CombinatoricsGraph.HeightTransferConvexMeasureNs1100

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs24
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152)
open Fintype (card)
noncomputable section

lemma sum_eq_lem_694 {A B : Type} [Fintype A] [Fintype B] (a : A × B → F) : wt a = ∑ i, wt fun j => a (i, j) := by
  simp only [wt, Finset.card_filter]
  exact Fintype.sum_prod_type _

lemma core_arithmetic_prop_lem_852 [Val] {T : ℕ} {ι : Type} [Fintype ι] {MatrixLinearNs718 : Frame} {h i : ℕ} {p q : CoreArithmeticNs3738} {f : (BitHypercube T → ι → F) → ConvexMeasureNs1494}
    (H : Box MatrixLinearNs718 h i p f) (e : p.tensor_liouville_eq_lem = q.tensor_liouville_eq_lem) (h1 : p.cm ≤ q.cm) (h2 : p.s ≤ q.s) (h3 : p.α ≤ q.α) (h4 : p.S ≤ q.S) :
    Box MatrixLinearNs718 h i q f := by
  obtain ⟨S, _, B, hS, hB, hn, hr⟩ := H
  refine ⟨S, inferInstance, B, hS.trans h4, CoreArithmeticNs1730.mono hB h2 h3 fun _ _ => rfl, fun x => ⟨(hn x).1.trans
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ h1)), e ▸ (hn x).2⟩, fun c hc => ?_⟩
  rw [← e]
  exact hr c (by have := Nat.mul_le_mul_right (2 ^ T) h1; omega)

lemma sum_le_lem_572 {MatrixLinearNs2282 : Type} [Fintype MatrixLinearNs2282] {b : MatrixLinearNs2282 → ℝ} {act fl : MatrixLinearNs2282 → ℕ} {S : ℝ} {N w x σ PolynomialRingsNs1072 Δ ν : ℕ}
    (hb : ∀ t, b t ≤ 2 * S + 9 * N * w - act t * w / 4 + 2 * (x + 2) * w * fl t) (hact : 64 * PolynomialRingsNs1072 ≤ ∑ t, act t)
    (hfl : ∑ t, fl t ≤ 4 * σ) (hσ : 8 * (x + 2) * σ ≤ PolynomialRingsNs1072) (h_le_hyp_15188 : card MatrixLinearNs2282 * N ≤ PolynomialRingsNs1072) (hΔ : Δ ≤ PolynomialRingsNs1072 * w)
    (hν : ν ≤ PolynomialRingsNs1072 * w) : ∑ t, b t ≤ 2 * (card MatrixLinearNs2282 * S - Δ - ν) := by
  have h_step_hyp_40870 : (64 * PolynomialRingsNs1072 : ℝ) ≤ ∑ t, (act t : ℝ) := by exact_mod_cast hact
  have h_eq_hyp_7252 : ∑ t, (fl t : ℝ) ≤ 4 * σ := by exact_mod_cast hfl
  have hσ' : (8 * (x + 2) * σ : ℝ) ≤ PolynomialRingsNs1072 := by exact_mod_cast hσ
  have h_le_hyp_3112 : (card MatrixLinearNs2282 * N : ℝ) ≤ PolynomialRingsNs1072 := by exact_mod_cast h_le_hyp_15188
  have h_step_hyp_55418 : (Δ : ℝ) ≤ PolynomialRingsNs1072 * w := by exact_mod_cast hΔ
  have hν' : (ν : ℝ) ≤ PolynomialRingsNs1072 * w := by exact_mod_cast hν
  have hw : (0 : ℝ) ≤ w := by positivity
  have e : ∑ t, (2 * S + 9 * N * w - act t * w / 4 + 2 * (x + 2) * w * fl t : ℝ) =
      card MatrixLinearNs2282 * (2 * S + 9 * N * w) - w / 4 * ∑ t, (act t : ℝ) + 2 * (x + 2) * w * ∑ t, (fl t : ℝ) := by
    rw [Finset.sum_congr rfl fun t _ => show (2 * S + 9 * N * w - act t * w / 4 + 2 * (x + 2) * w * fl t : ℝ) =
      (2 * S + 9 * N * w) - w / 4 * act t + 2 * (x + 2) * w * fl t by ring, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum, ← Finset.mul_sum, Finset.card_univ, nsmul_eq_mul]
  have h1 := (Finset.sum_le_sum fun t _ => hb t).trans e.le
  nlinarith [mul_le_mul_of_nonneg_left h_step_hyp_40870 hw, mul_le_mul_of_nonneg_left h_eq_hyp_7252 (by positivity : (0 : ℝ) ≤ 2 * (x + 2) * w),
    mul_le_mul_of_nonneg_right hσ' hw, mul_le_mul_of_nonneg_right h_le_hyp_3112 hw]

variable {T : ℕ} {Q X A₁ A₂ Y : Type}

def coreArithmeticDef_8 (z : X → F) (a : A₁ ⊕ A₂ → F) : (X ⊕ A₁) ⊕ A₂ → F :=
  Sum.elim (Sum.elim z fun j => a (.inl j)) fun j => a (.inr j)
def coreArithmeticDef_1492 (e : Q → X → Y) (q : Q) : (X ⊕ A₁) ⊕ A₂ → Y ⊕ Q × (A₁ ⊕ A₂) :=
  Sum.elim (Sum.elim (fun v => .inl (e q v)) fun j => .inr (q, .inl j)) fun j => .inr (q, .inr j)
lemma core_arithmetic_eq_lem_17062 (e : Q → X → Y) (q : Q) (y : Y → F) (u : Q × (A₁ ⊕ A₂) → F) :
    (fun v => Sum.elim y u (coreArithmeticDef_1492 e q v)) = coreArithmeticDef_8 (fun v => y (e q v)) fun j => u (q, j) := by
  funext v; rcases v with (v | j) | j <;> rfl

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
  have hb : CoreArithmeticNs1730 (card (Bool × Bool) * (10 ^ 5 * (card (Q × CoreArithmeticNs2402) + (T + 1) ^ 2))) (card (Bool × Bool) * 0)
      fun (_ : Unit) (x : BitHypercube T → Y ⊕ Q × (A₁ ⊕ A₂) → F) =>
        ∏ c : Bool × Bool, propIndicator (∑ g, wt (fun k : Q × CoreArithmeticNs2402 => x g (.inr (k.1, fl c k.2))) ≤ σ) :=
    CoreArithmeticNs1730.sum_prod_mem_of_mvpoly_poly_lem fun c => CoreArithmeticNs1730.convexMeasureDef_16 (sum_le_lem_810 (fun _ => ⟨_, id, fun _ => rfl⟩) σ hT)
  have hl : CoreArithmeticNs1730 (card Q * s) 0 fun (_ : Unit) (x : BitHypercube T → Y ⊕ Q × (A₁ ⊕ A₂) → F) =>
      ∏ g, ∏ q, PolynomialRingsNs2010 fun v => x g (coreArithmeticDef_1492 e q v) := CoreArithmeticNs1730.core_arithmetic_eq_lem_236 (card_prod_eq_lem_10 fun q => tensor_liouville_eq_lem_614 h (coreArithmeticDef_1492 e q))
  refine CoreArithmeticNs1730.mono (hb.mul hl) (by simp) (by simp) fun _ x => ?_
  rw [AbelianHeightsNs314, ← prod_eq_lem_438 (K := ConvexMeasureNs1494)]
  congr 1
  · refine Finset.prod_congr rfl fun c _ => core_arithmetic_eq_lem_7614 (K := ConvexMeasureNs1494) ?_
    simp only [Fintype.sum_prod_type, sum_eq_lem_694]
  · exact (Fintype.prod_prod_type fun t : BitHypercube T × Q => PolynomialRingsNs2010 fun v => x t.1 (coreArithmeticDef_1492 e t.2 v)).symm

lemma prod_eq_lem_268 [Fintype Q] {J WittSubspaceNs754 Kv S : Type} (z : BitHypercube T → Q × J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kv) → F) (a b : BitHypercube T → Q × S → F) :
    prodDef_10 z * propIndicator (a = b) = ∏ t, CoreArithmeticInjNs2 (fun j => artin_galois_prop_lem_26 (core_arithmetic_eq_lem_224 z a b) t (.inl j)) *
      propIndicator (∀ j, artin_galois_prop_lem_26 (core_arithmetic_eq_lem_224 z a b) t (.inr (false, j)) = artin_galois_prop_lem_26 (core_arithmetic_eq_lem_224 z a b) t (.inr (true, j))) := by
  simp only [prodDef_10, artin_galois_prop_lem_26, core_arithmetic_eq_lem_224, IsCoreArithmeticEqPred10, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, Bool.cond_false,
    Bool.cond_true, Finset.prod_mul_distrib, Fintype.prod_prod_type, prod_eq_lem_438]
  congr 1
  exact core_arithmetic_eq_lem_7614 ⟨fun h _ _ => congrFun (congrFun h _) _, fun h => funext fun g => funext fun x => h (g, x.1) x.2⟩

private lemma combinatorics_graph_eq_lem_5110 (P : Prop) {lo hi : ℕ} : WittSubspaceNs1200 lo hi (propIndicator P : ConvexMeasureNs1494) := by
  unfold propIndicator; split_ifs
  · simpa using WittSubspaceNs1200.combinatorics_graph_eq_lem_22 (lo := lo) (hi := hi) 1
  · exact WittSubspaceNs1200.mvpoly_poly_eq_lem_20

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
  obtain ⟨A₁, A₂, J', CoreArithmeticNs2402, MatrixLinearNs1586, _, _, _, _, _, F₁, PolynomialRingsNs2010, r, f₁, f₂, nm, hA, hJ', h_finite_hyp_214, h_eq_hyp_1912, h_step_hyp_33864, hLc, hr, CoreArithmeticNs3744, E2, hnm, h_eq_hyp_4572⟩ :=
    HI J WittSubspaceNs754 N k τ matrix_eq_zero_lem_168 hN hK hk (le_trans (Nat.mul_le_mul_right _ hC) hw)
  obtain ⟨CoreArithmeticNs3170, h_step_hyp_55074, hB⟩ := injSumDef_2 J' hJ'
  choose matrix_det_ne_zero_of_lin_indep_lem_4 h_ne_zero_hyp_1932 hbb' using h_eq_hyp_4572
  have h_lt_hyp_186 : card (BitHypercube T) = 2 ^ T := by simp
  have coreArithmeticDef_2748 : card Q * (card A₁ + card A₂) ≤ W * (E * N * w) :=
    Nat.mul_le_mul hQ (hA.trans (by gcongr))
  have artinGaloisDef_1328 : card Q * (C * N * (s + w)) ≤ W * (E * N * (s + w)) := Nat.mul_le_mul hQ (by gcongr)
  have cF : card Q * card CoreArithmeticNs2402 ≤ W * (E * N) := Nat.mul_le_mul hQ (h_finite_hyp_214.trans (by gcongr))
  have hm' : W * (E * N * (s + w)) ≤ m :=
    (Nat.mul_le_mul_left W (by omega : E * N * (s + w) ≤ E * N * w + E * N * (s + w) + E * N * (p.m + 2))).trans hm
  let fl : Bool × Bool → CoreArithmeticNs2402 → A₁ ⊕ A₂ := fun c j => cond c.1 (.inr (f₂ c.2 j)) (.inl (f₁ c.2 j))
  have CombinatoricsGraphNs332 := core_arithmetic_eq_of_prod_lem_2 (T := T) h_step_hyp_33864 (IsCoreArithmeticEqPred10 (Q := Q) (Λ := J × ((Bool ⊕ WittSubspaceNs754) ⊕ CoreArithmeticNs1946 x w)) (S := J × CoreArithmeticNs1946 x w)) fl σ
    (by rw [Fintype.card_prod]; exact cF.trans hT)
  have hr' : ∀ IsCoreArithmeticLePred110 : Q × J' × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w), Comp.LinearRecurrenceNs152
      fun v : ((Q × J × ((Bool ⊕ WittSubspaceNs754) ⊕ CoreArithmeticNs1946 x w) ⊕ Bool × Q × J × CoreArithmeticNs1946 x w) ⊕ Q × (A₁ ⊕ A₂) → F) =>
        r (fun u => v (coreArithmeticDef_1492 IsCoreArithmeticEqPred10 IsCoreArithmeticLePred110.1 u)) IsCoreArithmeticLePred110.2 := fun IsCoreArithmeticLePred110 => by
    obtain ⟨i₀, φ, hφ⟩ := hr IsCoreArithmeticLePred110.2
    exact ⟨coreArithmeticDef_1492 IsCoreArithmeticEqPred10 IsCoreArithmeticLePred110.1 i₀, φ, fun v => hφ _⟩
  have H := Box.core_arithmetic_exists_lem_4 (f := prodDef_10 (T := T) (Q := Q) (J := J) (WittSubspaceNs754 := WittSubspaceNs754) (Kv := CoreArithmeticNs1946 x w)) (e := 3) (m := m) _ _ hr' CombinatoricsGraphNs332
    ?_ ?_ hB
  · have := Nat.mul_le_mul hQ (Nat.mul_le_mul_right (x * w) matrix_eq_zero_lem_168)
    refine core_arithmetic_prop_lem_852 H rfl ?_ ?_ le_rfl ?_ <;> dsimp only [HAdd.hAdd, Add.add] <;>
      simp only [Nat.add_eq, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] <;> omega
  · intro y
    refine ⟨HeightTransfer.core_arithmetic_le_lem_2902.trans ((HeightTransfer.prod_le_lem_148 fun t => (hLc _).2).trans
      (pow_le_pow_right₀ (by norm_num) ?_)), (combinatorics_graph_eq_lem_5110 _).mul (WittSubspaceNs1200.sum_prod_mem_of_mvpoly_poly_lem fun t _ => (hLc _).1.mono (Nat.zero_le _) (by omega))⟩
    rw [Fintype.card_prod, h_lt_hyp_186, mul_assoc, mul_comm m]
    exact Nat.mul_le_mul_left _ (artinGaloisDef_1328.trans hm')
  · intro c hc
    have norm_le_lem_26 : c + card (BitHypercube T × Q) * (E * N * w + E * N * (s + w) + E * N * (p.m + 2)) + MatrixLinearNs718.s ≤ h := by
      have : card (BitHypercube T × Q) * (E * N * w + E * N * (s + w) + E * N * (p.m + 2)) ≤ m * 2 ^ T := by
        rw [Fintype.card_prod, h_lt_hyp_186, mul_assoc, mul_comm m]
        exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hQ).trans hm)
      omega
    have h_le_hyp_5084 : C * N * w ≤ E * N * w := by gcongr
    have ArtinGaloisNs2232 := core_arithmetic_prop_lem_3930 (Z := BitHypercube T → Q × (J × ((Bool ⊕ WittSubspaceNs754) ⊕ CoreArithmeticNs1946 x w)) → F) (MatrixLinearNs948 := BitHypercube T → Q × (J × CoreArithmeticNs1946 x w) → F)
      (MatrixLinearNs2282 := BitHypercube T × Q) (m' := E * N * w) (σ := σ)
      (CoreArithmeticNs3744.mono (u' := E * N) (m' := E * N * (s + w)) (Nat.le_mul_of_pos_left N hE)
        (Nat.mul_le_mul (Nat.mul_le_mul_right _ hC) (by omega)))
      (E2.mono (u' := E * N) (m' := E * N * (s + w)) (by gcongr) (by gcongr))
      (hF.core_arithmetic_prop_lem_12 le_rfl (by omega) (by omega))
      (by rw [Fintype.card_fun, (by simp : card F = 2)]; exact pow_le_pow_right₀ (by norm_num) (by omega)) norm_le_lem_26
      (core_arithmetic_eq_lem_7872 hp (by rw [Fintype.card_prod, h_lt_hyp_186]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hQ)))
      fun q t => artin_galois_prop_lem_26 (core_arithmetic_eq_lem_224 q.1 q.2.1 q.2.2) t
    have hc3 : c + card (BitHypercube T × Q) * (C * N * w + C * N * (s + w)) ≤ h := by
      have : card (BitHypercube T × Q) * (C * N * w + C * N * (s + w)) ≤ m * 2 ^ T := by
        rw [Fintype.card_prod, h_lt_hyp_186, mul_assoc, mul_comm m]
        exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul hQ (show C * N * w + C * N * (s + w) ≤ E * N * w + E * N * (s + w)
          by gcongr)).trans ((Nat.mul_le_mul_left W (by omega)).trans hm))
      omega
    have key : ∀ φ : (A₁ ⊕ A₂ → F) → ConvexMeasureNs1494, ∑ a, φ a = ∑ a₁, ∑ a₂, φ (Sum.elim a₁ a₂) := fun φ => by
      rw [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ _) _ _ fun a => congrArg φ (funext fun j => by cases j <;> rfl)
    let ArtinGaloisNs636 : (BitHypercube T × Q → convexMeasureDef_52 J WittSubspaceNs754 x w → F) → (BitHypercube T × Q → A₁ ⊕ A₂ → F) → Prop := fun z y =>
      CoreArithmeticNs3170 fun rr => r (coreArithmeticDef_8 (z (rr.1, rr.2.1)) (y (rr.1, rr.2.1))) (rr.2.2, .inl (.inl true))
    have hP : ∀ (z : BitHypercube T × Q → convexMeasureDef_52 J WittSubspaceNs754 x w → F) (a : BitHypercube T × Q → A₁ ⊕ A₂ → F) z' a',
        (∀ t, nm (coreArithmeticDef_8 (z t) (a t)) = nm (coreArithmeticDef_8 (z' t) (a' t))) → (AbelianHeightsNs314 fl σ a → AbelianHeightsNs314 fl σ a') ∧ (ArtinGaloisNs636 z' a' → ArtinGaloisNs636 z a) := by
      intro z a z' a' hn
      have ha : ∀ t c j, a t (fl c j) = a' t (fl c j) := fun t c j => by
        obtain ⟨b, c⟩ := c
        cases b
        exacts [((hnm _ _ (hn t)).2 c j).1, ((hnm _ _ (hn t)).2 c j).2]
      refine ⟨fun hb c => by simpa only [ha] using hb c, fun hg => ?_⟩
      have e : (fun rr : BitHypercube T × Q × J' => r (coreArithmeticDef_8 (z (rr.1, rr.2.1)) (a (rr.1, rr.2.1))) (rr.2.2, .inl (.inl true))) =
          fun rr => r (coreArithmeticDef_8 (z' (rr.1, rr.2.1)) (a' (rr.1, rr.2.1))) (rr.2.2, .inl (.inl true)) :=
        funext fun rr => (hnm _ _ (hn _)).1 _
      show CoreArithmeticNs3170 _
      rw [e]
      exact hg
    refine CoreArithmeticNs1732.trans (k := 2) (k' := 1) (CoreArithmeticNs1732.congr ArtinGaloisNs2232 (fun z a b => ?_) (fun z a b => ?_))
      (CoreArithmeticNs1732.congr (core_arithmetic_prop_lem_1654 (T := T) (Q := Q) (i := i + 2) (m := C * N * (s + w)) (m' := C * N * w)
        (hF.core_arithmetic_prop_lem_12 (by omega) (by omega) le_rfl) (fun z a => PolynomialRingsNs2010 (coreArithmeticDef_8 z a) * CoreArithmeticInjNs2 (r (coreArithmeticDef_8 z a))) (fun z a => nm (coreArithmeticDef_8 z a)) matrix_det_ne_zero_of_lin_indep_lem_4
        (fun z a => ⟨((hLc _).1.mono (Nat.zero_le _) le_rfl).mul (combinatorics_graph_eq_lem_5110 _),
          by rw [mul_comm]; exact HeightTransfer.core_arithmetic_le_lem_2902.trans (hLc _).2⟩)
        (by simpa using pow_le_pow_right₀ (by norm_num : 1 ≤ 2) hA) hc3 (fun ν c => by simp only [key]; exact h_ne_zero_hyp_1932 ν c) (fun _ y => AbelianHeightsNs314 fl σ y) ArtinGaloisNs636 hP ?_)
        (fun z a b => rfl) (fun z a b => ?_))
    · exact prod_eq_lem_268 z a b
    · rw [tensor_liouville_eq_of_sum_lem]
      refine Fintype.sum_congr _ _ fun y₁ => Fintype.sum_congr _ _ fun y₂ => ?_
      congr 1
      refine core_arithmetic_eq_lem_7614 (K := ConvexMeasureNs1494) ?_
      simp only [AbelianHeightsNs314, ArtinGaloisNs1000, fl, Prod.forall, Bool.forall_bool, Bool.cond_false, Bool.cond_true, Sum.elim_inl,
        Sum.elim_inr]
    · intro z a supp_coeff_le_of_mvpoly_poly_lem_80 hg h_ne_zero_hyp_1506
      have h_step_hyp_3972 : C * N * (τ + 1) ≤ N * w := by
        calc C * N * (τ + 1) = N * (C * (τ + 1)) := by ring
          _ ≤ N * w := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hC).trans hw)
      have hS := sum_le_lem_572 (MatrixLinearNs2282 := BitHypercube T × Q) (S := (card J : ℝ) * (x * w)) (N := N) (w := w) (x := x) (σ := σ)
        (PolynomialRingsNs1072 := 2 ^ T * W * N) (Δ := MatrixLinearNs718.Δ) (ν := card (BitHypercube T × Q) * card MatrixLinearNs1586)
        (b := fun t => matrix_det_ne_zero_of_lin_indep_lem_4 (nm (coreArithmeticDef_8 (z t) (a t))) false + matrix_det_ne_zero_of_lin_indep_lem_4 (nm (coreArithmeticDef_8 (z t) (a t))) true)
        (act := fun t => wt fun j => r (coreArithmeticDef_8 (z t) (a t)) (j, .inl (.inl true)))
        (fl := fun t => ∑ c, ((wt fun j => a t (.inl (f₁ c j))) + wt fun j => a t (.inr (f₂ c j))))
        (fun t => hbb' _ _ rfl (h_ne_zero_hyp_1506 t)) ?_ ?_ hσ ?_ hΔ ?_
      · refine hS.trans (le_of_eq ?_)
        simp only [Fintype.card_prod, Fintype.card_fin, h_lt_hyp_186]
        push_cast
        ring
      · have := lt_of_not_ge (mt (h_step_hyp_55074 _) hg)
        simp only [sum_eq_lem_694] at this
        simp only [Fintype.sum_prod_type]
        linarith
      · rw [Finset.sum_comm]
        simp only [Finset.sum_add_distrib, Fintype.sum_bool]
        have h1 := supp_coeff_le_of_mvpoly_poly_lem_80 (false, false)
        have h2 := supp_coeff_le_of_mvpoly_poly_lem_80 (false, true)
        have h3 := supp_coeff_le_of_mvpoly_poly_lem_80 (true, false)
        have h4 := supp_coeff_le_of_mvpoly_poly_lem_80 (true, true)
        simp only [fl, Bool.cond_false, Bool.cond_true] at h1 h2 h3 h4
        omega
      · rw [Fintype.card_prod, h_lt_hyp_186]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hQ)
      · rw [Fintype.card_prod, h_lt_hyp_186, show 2 ^ T * W * N * w = 2 ^ T * W * (N * w) by ring]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hQ) (h_eq_hyp_1912.trans h_step_hyp_3972)
    · rw [← sum_eq_lem_1626]
      refine Fintype.sum_congr _ _ fun u => ?_
      have hi : ∀ t, artin_galois_prop_lem_26 (core_arithmetic_eq_lem_224 z a b) t = fun v => core_arithmetic_eq_lem_224 z a b t.1 (IsCoreArithmeticEqPred10 t.2 v) := fun _ => rfl
      simp only [core_arithmetic_eq_lem_17062, prodDef_10, hi, ArtinGaloisNs636, Sum.elim_inr, Fintype.prod_prod_type, Finset.prod_mul_distrib, ← tensor_liouville_eq_zero_lem_10]
      ring

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs24
