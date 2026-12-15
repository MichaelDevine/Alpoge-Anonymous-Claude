module
public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticNs1872
public import Proofs.CoreArithmetic.PlaquetteModelsAbsLe2132Part2
import Proofs.MatrixLinear.PlaquetteModelsSumEqPred38Part2
import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticEqPart9

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {ι κ κ' : Type} {T : ℕ}

def CoreArithmeticNs228 [Val] (MatrixLinearNs718 : Frame) (i c : ℕ) (p : CoreArithmeticNs3738) [Fintype ι] (f : (BitHypercube T → ι → F) → ConvexMeasureNs1494)
    (g : (BitHypercube T → κ → F) → ConvexMeasureNs1494) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (L : (BitHypercube T → ι ⊕ A → F) → ConvexMeasureNs1494) (r : (ι ⊕ A → F) → κ → F), card A ≤ p.S ∧
    IsTensorLiouvilleEqPred28 p.s p.α L ∧ (∀ x, norm_integral_eq_of_measurable_lem MatrixLinearNs718.D (L x) ≤ 2 ^ (p.cm * 2 ^ T) ∧ WittSubspaceNs1200 0 (i + p.tensor_liouville_eq_lem) (L x)) ∧ (∀ k, LinearRecurrenceNs152 (r · k)) ∧
    ∀ h, CoreArithmeticNs1732 MatrixLinearNs718 h i p.tensor_liouville_eq_lem c (fun z (_ _ : Unit) => f z) fun z _ _ => ∑ u : BitHypercube T → A → F,
      L (fun g => Sum.elim (z g) (u g)) * g fun h => r (Sum.elim (z h) (u h))

private lemma core_arithmetic_eq_lem_23030 {φ : (κ → F) → F} {r : (ι → F) → κ → F} (hφ : LinearRecurrenceNs152 φ) (hr : ∀ k, LinearRecurrenceNs152 (r · k)) :
    LinearRecurrenceNs152 fun x => φ (r x) := by
  obtain ⟨k, ψ, hψ⟩ := hφ
  obtain ⟨i, χ, hχ⟩ := hr k
  exact ⟨i, ψ ∘ χ, fun x => by simp [hψ, hχ]⟩

private lemma sum_le_lem_720 {A : Type} [Fintype A] {D a m : ℕ} (h : card A ≤ a) {w : (BitHypercube T → A → F) → ConvexMeasureNs1494}
    (hw : ∀ u, norm_integral_eq_of_measurable_lem D (w u) ≤ 2 ^ (m * 2 ^ T)) : ∑ u, norm_integral_eq_of_measurable_lem D (w u) ≤ 2 ^ ((a + m) * 2 ^ T) := by
  exact (sum_le_lem_1158 hw).trans (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (by omega)))

private lemma sum_le_lem_402 {m m' : ℕ} (h : m ≤ m') : (2 : ℝ) ^ (m * 2 ^ T) ≤ 2 ^ (m' * 2 ^ T) := by
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ h)

private lemma CoreArithmeticNs1732.sum_eq_lem_2304 {MatrixLinearNs718 : Frame} {h i k c m : ℕ} {Z Z' A : Type} [Fintype Z] [Fintype Z'] [Fintype A]
    {Φ Φ' : Z → ConvexMeasureNs1494} (H : CoreArithmeticNs1732 MatrixLinearNs718 h i k (c + m) (fun z (_ _ : Unit) => Φ z) fun z _ _ => Φ' z) (M : Z' → A → ConvexMeasureNs1494)
    (r : Z' → A → Z) (he : ∀ z y, WittSubspaceNs1200 0 i (M z y)) (hn : ∀ z, ∑ y, norm_integral_eq_of_measurable_lem MatrixLinearNs718.D (M z y) ≤ 2 ^ m) :
    CoreArithmeticNs1732 MatrixLinearNs718 h i k c (fun z (_ _ : Unit) => ∑ y, M z y * Φ (r z y)) fun z _ _ => ∑ y, M z y * Φ' (r z y) := by
  exact ((H.sum_eq_lem_44 (fun z (_ _ : Unit) y => M z y) (fun z _ _ y => r z y) (fun z _ _ y => he z y)
    (fun z _ _ => hn z)).core_arithmetic_eq_lem_242 (Equiv.punitProd Unit).symm).congr (fun _ _ _ => rfl) fun _ _ _ => rfl

private lemma Box.abs_lt_lem_478 [Val] [Fintype ι] {MatrixLinearNs718 : Frame} {h i : ℕ} {p q : CoreArithmeticNs3738} {f : (BitHypercube T → ι → F) → ConvexMeasureNs1494}
    (H : Box MatrixLinearNs718 h i p f) (h0 : p.tensor_liouville_eq_lem = q.tensor_liouville_eq_lem) (e : p.Le q) : Box MatrixLinearNs718 h i q f := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  obtain ⟨e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308⟩ := e
  refine ⟨S, inferInstance, B, hS.trans matrix_linear_eq_lem_8308, CoreArithmeticNs1730.mono hB matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662 fun _ _ => rfl,
    fun x => ⟨(hn x).1.trans (sum_le_lem_402 e2), h0 ▸ (hn x).2⟩, fun c hc => ?_⟩
  rw [← h0]
  exact hR c (le_trans (by have := Nat.mul_le_mul_right (2 ^ T) e2; omega) hc)

section
variable [V : Val] [Fintype ι] [Fintype κ] [Fintype κ'] {MatrixLinearNs718 : Frame} {i c c' s α a : ℕ} {p q : CoreArithmeticNs3738}
  {f : (BitHypercube T → ι → F) → ConvexMeasureNs1494} {g : (BitHypercube T → κ → F) → ConvexMeasureNs1494} {k : (BitHypercube T → κ' → F) → ConvexMeasureNs1494}
lemma CoreArithmeticNs228.mono (H : CoreArithmeticNs228 MatrixLinearNs718 i c p f g) (hc : c' ≤ c) (h0 : p.tensor_liouville_eq_lem = q.tensor_liouville_eq_lem) (h : p.Le q) : CoreArithmeticNs228 MatrixLinearNs718 i c' q f g := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  obtain ⟨e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308⟩ := h
  refine ⟨A, inferInstance, L, r, hA.trans matrix_linear_eq_lem_8308, CoreArithmeticNs1730.mono hL matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662 fun _ _ => rfl,
    fun x => ⟨(hn x).1.trans (sum_le_lem_402 e2), h0 ▸ (hn x).2⟩, hr, fun h => ?_⟩
  rw [← h0]
  exact (hR h).mono hc

lemma CoreArithmeticNs228.convexMeasureDef_16 (H : CoreArithmeticNs3216 s α a f g) : CoreArithmeticNs228 MatrixLinearNs718 i c ⟨0, 0, s, α, a⟩ f g := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  refine ⟨A, inferInstance, L, r, hA, CoreArithmeticNs1730.core_arithmetic_prop_lem_3692 hL, fun x => ⟨by simpa using (hs x).abs_le_lem_2132, (hs x).tensor_liouville_eq_lem⟩, hr,
    fun h => (CoreArithmeticNs1732.core_arithmetic_eq_lem_114 _).congr (fun z _ _ => e z) fun _ _ _ => rfl⟩

lemma CoreArithmeticNs228.trans (H : CoreArithmeticNs228 MatrixLinearNs718 i c p f g) (H' : CoreArithmeticNs228 MatrixLinearNs718 (i + p.tensor_liouville_eq_lem) (c + (p.S + p.cm) * 2 ^ T) q g k) :
    CoreArithmeticNs228 MatrixLinearNs718 i c (p + q) f k := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  obtain ⟨A', _, L', r', hA', hL', hn', hr', hR'⟩ := H'
  let f1 : (ι ⊕ (A ⊕ A') → F) → ι ⊕ A → F := fun y => Sum.elim (fun j => y (.inl j)) fun a => y (.inr (.inl a))
  let f2 : (ι ⊕ (A ⊕ A') → F) → κ ⊕ A' → F := fun y => Sum.elim (r (f1 y)) fun a => y (.inr (.inr a))
  have l1 : ∀ j, LinearRecurrenceNs152 (f1 · j) := by rintro (j | a) <;> exact ⟨_, id, fun _ => rfl⟩
  have sqrtNormIntegralDef : ∀ j, LinearRecurrenceNs152 (f2 · j) := by
    rintro (j | a)
    exacts [core_arithmetic_eq_lem_23030 (hr j) l1, ⟨_, id, fun _ => rfl⟩]
  refine ⟨A ⊕ A', inferInstance, fun x => L (fun g => f1 (x g)) * L' (fun g => f2 (x g)), fun y => r' (f2 y),
    ?_, (hL.comp f1 l1).mul (hL'.comp f2 sqrtNormIntegralDef), fun x => ⟨?_, ?_⟩, fun j => core_arithmetic_eq_lem_23030 (hr' j) sqrtNormIntegralDef, fun h => ?_⟩
  · simp only [Fintype.card_sum]
    exact Nat.add_le_add hA hA'
  · have := matrix_linear_le_lem_518 (hn fun g => f1 (x g)).1 (hn' fun g => f2 (x g)).1
    rwa [← add_mul] at this
  · exact ((hn _).2.mono le_rfl (by change i + p.tensor_liouville_eq_lem ≤ i + (p.tensor_liouville_eq_lem + q.tensor_liouville_eq_lem); omega)).mul
      ((hn' _).2.mono le_rfl (by change i + p.tensor_liouville_eq_lem + q.tensor_liouville_eq_lem ≤ i + (p.tensor_liouville_eq_lem + q.tensor_liouville_eq_lem); omega))
  · have H2 := CoreArithmeticNs1732.sum_eq_lem_2304 (hR' h) (fun (z : BitHypercube T → ι → F) (u : BitHypercube T → A → F) => L fun g => Sum.elim (z g) (u g))
      (fun (z : BitHypercube T → ι → F) (u : BitHypercube T → A → F) g => r (Sum.elim (z g) (u g))) (fun z u => (hn _).2) fun z => sum_le_lem_720 hA fun u => (hn _).1
    refine ((hR h).trans H2).congr (fun _ _ _ => rfl) fun z _ _ => ?_
    rw [tensor_liouville_eq_of_sum_lem]
    simp only [Finset.mul_sum, mul_assoc]
    rfl

lemma CoreArithmeticNs228.both (H : CoreArithmeticNs228 MatrixLinearNs718 i c p f g) (hk : ∀ x, TensorLiouvilleNs178 (k x)) : CoreArithmeticNs228 MatrixLinearNs718 i c p (both k f) (both k g) := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  let f1 : ((κ' ⊕ ι) ⊕ A → F) → ι ⊕ A → F := fun y => Sum.elim (fun j => y (.inl (.inr j))) fun a => y (.inr a)
  have l1 : ∀ j, LinearRecurrenceNs152 (f1 · j) := by rintro (j | a) <;> exact ⟨_, id, fun _ => rfl⟩
  have sqrtNormIntegralDef : ∀ j, LinearRecurrenceNs152 fun y : (κ' ⊕ ι) ⊕ A → F => Sum.elim (fun j => y (.inl (.inl j))) (r (f1 y)) j := by
    rintro (j | j)
    exacts [⟨_, id, fun _ => rfl⟩, core_arithmetic_eq_lem_23030 (hr j) l1]
  refine ⟨A, inferInstance, fun x => L fun g => f1 (x g),
    fun y => Sum.elim (fun j => y (.inl (.inl j))) (r (f1 y)), hA, hL.comp f1 l1, fun x => hn _, sqrtNormIntegralDef, fun h => ?_⟩
  refine (CoreArithmeticNs1732.sum_eq_lem_2304 (m := 0) (hR h) (fun (z : BitHypercube T → κ' ⊕ ι → F) (_ : Unit) => k fun g j => z g (.inl j))
    (fun z _ g j => z g (.inr j)) (fun _ _ => (hk _).tensor_liouville_eq_lem) fun _ => ?_).congr (fun z _ _ => ?_) fun z _ _ => ?_
  · simpa using (hk _).abs_le_lem_2132
  · rw [Fintype.sum_unique]
    rfl
  · simp only [Fintype.sum_unique, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => mul_left_comm _ _ _
end

lemma core_arithmetic_prop_lem_2180 (𝓛 : CoreArithmeticNs1872) (Φ : (BitHypercube 𝓛.T → 𝓛.IsMatrixLinearExistsPred280 × 𝓛.coreArithmeticDef_382 → F) → ConvexMeasureNs1494) :
    CoreArithmeticNs3216 (card 𝓛.IsMatrixLinearExistsPred280 * card 𝓛.PolynomialRingsNs1906 * 2 ^ (𝓛.l + 1)) 0 (card 𝓛.IsMatrixLinearExistsPred280 * card 𝓛.PolynomialRingsNs1906 * 2 ^ (𝓛.l + 1)) (𝓛.abelianHeightsDef_4 Φ)
      (both (coreArithmeticDef_1132 (J := 𝓛.MatrixLinearNs2282) (WittSubspaceNs754 := 𝓛.WittSubspaceNs754) (Kv := BitHypercube (𝓛.l + 1))) Φ) := by
  let _ : Val := Val.witt_subspace_exists_lem_2
  let P : (𝓛.ConvexMeasureNs1758 ⊕ (𝓛.IsMatrixLinearExistsPred280 × 𝓛.PolynomialRingsNs1906) × BitHypercube (𝓛.l + 1) → F) → Prop :=
    fun z => ∀ s j, z (.inl (.inl (.inr (.inl s, .inl true)))) = 0 → z (.inr (s, j)) = 0
  have hP : TensorLiouvilleNs122 (card 𝓛.IsMatrixLinearExistsPred280 * card 𝓛.PolynomialRingsNs1906 * 2 ^ (𝓛.l + 1)) fun z => propIndicator (P z) := by
    refine tensor_liouville_eq_lem_548 (card_eq_lem_458 fun s => card_eq_lem_458 fun j => tensor_liouville_eq_lem_718
      (f := fun z : 𝓛.ConvexMeasureNs1758 ⊕ (𝓛.IsMatrixLinearExistsPred280 × 𝓛.PolynomialRingsNs1906) × BitHypercube (𝓛.l + 1) → F => z (.inl (.inl (.inr (.inl s, .inl true)))))
      (g := fun z : 𝓛.ConvexMeasureNs1758 ⊕ (𝓛.IsMatrixLinearExistsPred280 × 𝓛.PolynomialRingsNs1906) × BitHypercube (𝓛.l + 1) → F => z (.inr (s, j)))
      (k := fun z : 𝓛.ConvexMeasureNs1758 ⊕ (𝓛.IsMatrixLinearExistsPred280 × 𝓛.PolynomialRingsNs1906) × BitHypercube (𝓛.l + 1) → F => z (.inr (s, j))) ⟨_, id, fun _ => rfl⟩ ⟨_, id, fun _ => rfl⟩
      ⟨_, id, fun _ => rfl⟩ fun a b _ => a = 0 → b = 0) (le_of_eq ?_)
    simp [Fintype.card_prod, ZMod.card, mul_assoc]
  let r : (𝓛.ConvexMeasureNs1758 ⊕ (𝓛.IsMatrixLinearExistsPred280 × 𝓛.PolynomialRingsNs1906) × BitHypercube (𝓛.l + 1) → F) →
      (𝓛.MatrixLinearNs2282 × ((Bool ⊕ 𝓛.WittSubspaceNs754) ⊕ BitHypercube (𝓛.l + 1))) ⊕ 𝓛.IsMatrixLinearExistsPred280 × 𝓛.coreArithmeticDef_382 → F := fun y =>
    Sum.elim (fun p => p.2.elim (fun k => y (.inl (.inl (.inr (p.1, k))))) (𝓛.coreArithmeticDef_1004 (fun c => y (.inl c)) (fun a => y (.inr a)) p.1))
      fun p => p.2.elim (fun k => y (.inl (.inl (.inl (p.1, k))))) fun s => y (.inr ((p.1, s.1), s.2))
  have hr : ∀ k, LinearRecurrenceNs152 (r · k) := by
    rintro (⟨i, k | j⟩ | ⟨w, k | s⟩)
    · exact ⟨_, id, fun _ => rfl⟩
    · rcases i with s | p | u <;> exact ⟨_, id, fun _ => rfl⟩
    · exact ⟨_, id, fun _ => rfl⟩
    · exact ⟨_, id, fun _ => rfl⟩
  refine ⟨(𝓛.IsMatrixLinearExistsPred280 × 𝓛.PolynomialRingsNs1906) × BitHypercube (𝓛.l + 1), inferInstance, fun x => ∏ g, propIndicator (P (x g)), r, le_of_eq ?_, CoreArithmeticNs1730.core_arithmetic_eq_lem_236 hP,
    fun x => TensorLiouvilleNs178.sum_prod_mem_of_mvpoly_poly_lem fun _ => TensorLiouvilleNs178.propIndicator _, hr, fun x => ?_⟩
  · simp [Fintype.card_prod, ZMod.card]
  simp only [prod_eq_lem_438]
  exact Finset.sum_congr rfl fun u _ => rfl

def IsCoreArithmeticExistsPred160 [Val] (MatrixLinearNs718 : Frame) (𝓛 : CoreArithmeticNs1872) (E : (𝓛.coreArithmeticDef_382 → F) → ConvexMeasureNs1494) (h i₁ k₁ c m i₂ r : ℕ) (p : CoreArithmeticNs3738) : Prop :=
  ∃ mid : (BitHypercube 𝓛.T → 𝓛.ConvexMeasureNs1758 → F) → ConvexMeasureNs1494,
    CoreArithmeticNs1732 MatrixLinearNs718 h i₁ k₁ c (fun z (_ _ : Unit) => 𝓛.abelianHeightsDef_4 (prodDef_24 E) z) (fun z _ _ => mid z) ∧
    (∀ x, norm_integral_eq_of_measurable_lem MatrixLinearNs718.D (mid x) ≤ 2 ^ (m * 2 ^ 𝓛.T) ∧ WittSubspaceNs1200 0 (i₁ + k₁) (mid x)) ∧
    ∀ i, i₂ ≤ i → i + p.tensor_liouville_eq_lem ≤ r → Box MatrixLinearNs718 h i p mid

theorem core_arithmetic_prop_lem_1264 [Val] {MatrixLinearNs718 : Frame} {𝓛 : CoreArithmeticNs1872} {E : (𝓛.coreArithmeticDef_382 → F) → ConvexMeasureNs1494} [Fintype κ] {g : (BitHypercube 𝓛.T → κ → F) → ConvexMeasureNs1494}
    {h i₁ c i₂ r : ℕ} {p q : CoreArithmeticNs3738} (H : CoreArithmeticNs228 MatrixLinearNs718 i₁ c p (𝓛.abelianHeightsDef_4 (prodDef_24 E)) g) (hg : ∀ x, TensorLiouvilleNs178 (g x))
    (hi : i₁ + p.tensor_liouville_eq_lem ≤ i₂) (B : ∀ i, i₂ ≤ i → i + q.tensor_liouville_eq_lem ≤ r → Box MatrixLinearNs718 h i q g) :
    IsCoreArithmeticExistsPred160 MatrixLinearNs718 𝓛 E h i₁ p.tensor_liouville_eq_lem c (p.S + p.cm) i₂ r (q + ⟨0, p.S + p.cm, p.s + p.S, p.α, 0⟩) := by
  obtain ⟨A, _, L, r', hA, hL, hn, hr, hR⟩ := H
  let mid : (BitHypercube 𝓛.T → 𝓛.ConvexMeasureNs1758 → F) → ConvexMeasureNs1494 :=
    fun z => ∑ u : BitHypercube 𝓛.T → A → F, L (fun g => Sum.elim (z g) (u g)) * g fun h => r' (Sum.elim (z h) (u h))
  refine ⟨mid, hR h, fun x => ⟨?_, WittSubspaceNs1200.core_arithmetic_prop_lem_8 fun u _ => (hn _).2.mul (hg _).tensor_liouville_eq_lem⟩, fun i norm_le_lem_352 hir => ?_⟩
  · calc _ ≤ _ := sum_prod_le_lem_34 _ _
      _ ≤ _ := Finset.sum_le_sum fun u _ => card_le_of_matrix_lem_6.trans (mul_le_of_le_one_right (convex_measure_eq_zero_lem_728 _ _) (hg _).abs_le_lem_2132)
      _ ≤ _ := sum_le_lem_720 hA fun u => (hn _).1
  let f1 : ((𝓛.ConvexMeasureNs1758 ⊕ Bool × Empty) ⊕ A → F) → 𝓛.ConvexMeasureNs1758 ⊕ A → F :=
    fun y => Sum.elim (fun j => y (.inl (.inl j))) fun a => y (.inr a)
  have l1 : ∀ j, LinearRecurrenceNs152 (f1 · j) := by rintro (j | a) <;> exact ⟨_, id, fun _ => rfl⟩
  have := Box.core_arithmetic_exists_lem_4 (f := mid) (S := Empty) (e := 0) (m := p.cm) (fun x => L fun g => f1 (x g)) (fun y => r' (f1 y))
    (fun j => core_arithmetic_eq_lem_23030 (hr j) l1) (hL.comp f1 l1)
    (fun x => ⟨(hn _).1, (hn _).2.mono le_rfl (by omega)⟩) (fun c' _ => (CoreArithmeticNs1732.core_arithmetic_eq_lem_114 _).congr (fun z a b => by
      rw [Subsingleton.elim a b, core_arithmetic_eq_zero_lem_194 rfl, mul_one]; rfl) fun _ _ _ => rfl) (B i norm_le_lem_352 (le_trans (by show i + q.tensor_liouville_eq_lem ≤ i + (q.tensor_liouville_eq_lem + 0); omega) hir))
  refine Box.abs_lt_lem_478 this (by show 0 + q.tensor_liouville_eq_lem = q.tensor_liouville_eq_lem + 0; omega) ?_
  show 0 + q.tensor_liouville_eq_lem ≤ q.tensor_liouville_eq_lem + 0 ∧ p.cm + card A + q.cm ≤ q.cm + (p.S + p.cm) ∧ p.s + card A + q.s ≤ q.s + (p.s + p.S) ∧
    p.α + q.α ≤ q.α + p.α ∧ card Empty + q.S ≤ q.S + 0
  simp only [Fintype.card_empty]
  omega

lemma core_arithmetic_prop_lem_1450 {Q coreArithmeticDef_382 : Type} [Fintype Q] {t : ℕ} (E : (coreArithmeticDef_382 → F) → ConvexMeasureNs1494) :
    CoreArithmeticNs3216 0 0 0 (prodDef_24 (T := T) (J := Q × BitHypercube t) E)
      (prodDef_24 (J := Q) fun x : BitHypercube t × coreArithmeticDef_382 → F => ∏ g, E fun k => x (g, k)) := by
  have hr : ∀ j : Q × BitHypercube t × coreArithmeticDef_382, LinearRecurrenceNs152 fun y : (Q × BitHypercube t) × coreArithmeticDef_382 → F => y ((j.1, j.2.1), j.2.2) :=
    fun j => ⟨_, id, fun _ => rfl⟩
  convert CoreArithmeticNs3216.comp (T := T) (g := prodDef_24 (J := Q) fun x : BitHypercube t × coreArithmeticDef_382 → F => ∏ g, E fun k => x (g, k))
    (fun y j => y ((j.1, j.2.1), j.2.2)) hr using 1
  funext x
  simp only [prodDef_24, Fintype.prod_prod_type]

end
end PlacedTensorLiouville.PlaquetteModels
