module

public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticNs1872
public import Proofs.CoreArithmetic.PlaquetteModelsAbsLe2132
import Proofs.MatrixLinear.PlaquetteModelsSumEqPred38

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
  obtain ⟨k, ψ, e⟩ := hφ
  simpa only [e] using (hr k).map ψ

private lemma core_arithmetic_le_lem_2466 {A : Type} [Fintype A] {a : ℕ} (h : card A ≤ a) :
    card (BitHypercube T → A → F) ≤ 2 ^ (a * 2 ^ T) := by
  have : card (BitHypercube T → A → F) = 2 ^ (card A * 2 ^ T) := by
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_mul]
  rw [this]
  exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ h)

private lemma sum_le_lem_720 {A : Type} [Fintype A] {D a m : ℕ} (h : card A ≤ a) {w : (BitHypercube T → A → F) → ConvexMeasureNs1494}
    (hw : ∀ u, norm_integral_eq_of_measurable_lem D (w u) ≤ 2 ^ (m * 2 ^ T)) : ∑ u, norm_integral_eq_of_measurable_lem D (w u) ≤ 2 ^ ((a + m) * 2 ^ T) := by
  rw [add_mul]
  exact sum_le_lem_386 (core_arithmetic_le_lem_2466 h) hw

private lemma sum_le_lem_402 {m m' : ℕ} (h : m ≤ m') : (2 : ℝ) ^ (m * 2 ^ T) ≤ 2 ^ (m' * 2 ^ T) :=
  pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ h)

private lemma CoreArithmeticNs1732.sum_eq_lem_2304 {MatrixLinearNs718 : Frame} {h i k c m : ℕ} {Z Z' A : Type} [Fintype Z] [Fintype Z'] [Fintype A]
    {Φ Φ' : Z → ConvexMeasureNs1494} (H : CoreArithmeticNs1732 MatrixLinearNs718 h i k (c + m) (fun z (_ _ : Unit) => Φ z) fun z _ _ => Φ' z) (M : Z' → A → ConvexMeasureNs1494)
    (r : Z' → A → Z) (he : ∀ z y, WittSubspaceNs1200 0 i (M z y)) (hn : ∀ z, ∑ y, norm_integral_eq_of_measurable_lem MatrixLinearNs718.D (M z y) ≤ 2 ^ m) :
    CoreArithmeticNs1732 MatrixLinearNs718 h i k c (fun z (_ _ : Unit) => ∑ y, M z y * Φ (r z y)) fun z _ _ => ∑ y, M z y * Φ' (r z y) :=
  (H.sum_eq_lem_44 (T' := Unit) (fun z _ _ => M z) (fun z _ _ => r z) (fun z _ _ => he z) fun z _ _ => hn z).core_arithmetic_eq_lem_242
    (Equiv.punitProd Unit).symm

private lemma Box.abs_lt_lem_478 [Val] [Fintype ι] {MatrixLinearNs718 : Frame} {h i : ℕ} {p q : CoreArithmeticNs3738} {f : (BitHypercube T → ι → F) → ConvexMeasureNs1494}
    (H : Box MatrixLinearNs718 h i p f) (h0 : p.tensor_liouville_eq_lem = q.tensor_liouville_eq_lem) (e : p.Le q) : Box MatrixLinearNs718 h i q f := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  obtain ⟨-, e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662⟩ := e
  refine ⟨S, _, B, hS.trans matrix_linear_eq_lem_662, hB.mono e2 matrix_linear_eq_lem_9940 fun _ _ => rfl,
    fun x => ⟨(hn x).1.trans (sum_le_lem_402 e1), h0 ▸ (hn x).2⟩, fun c hc => h0 ▸ hR c ?_⟩
  have := Nat.mul_le_mul_right (2 ^ T) e1
  omega

section
variable [V : Val] [Fintype ι] [Fintype κ] [Fintype κ'] {MatrixLinearNs718 : Frame} {i c c' s α a : ℕ} {p q : CoreArithmeticNs3738}
  {f : (BitHypercube T → ι → F) → ConvexMeasureNs1494} {g : (BitHypercube T → κ → F) → ConvexMeasureNs1494} {k : (BitHypercube T → κ' → F) → ConvexMeasureNs1494}
lemma CoreArithmeticNs228.mono (H : CoreArithmeticNs228 MatrixLinearNs718 i c p f g) (hc : c' ≤ c) (h0 : p.tensor_liouville_eq_lem = q.tensor_liouville_eq_lem) (h : p.Le q) : CoreArithmeticNs228 MatrixLinearNs718 i c' q f g := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  obtain ⟨-, e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662⟩ := h
  exact ⟨A, _, L, r, hA.trans matrix_linear_eq_lem_662, hL.mono e2 matrix_linear_eq_lem_9940 fun _ _ => rfl,
    fun x => ⟨(hn x).1.trans (sum_le_lem_402 e1), h0 ▸ (hn x).2⟩, hr, fun h => h0 ▸ (hR h).mono hc⟩

lemma CoreArithmeticNs228.convexMeasureDef_16 (H : CoreArithmeticNs3216 s α a f g) : CoreArithmeticNs228 MatrixLinearNs718 i c ⟨0, 0, s, α, a⟩ f g := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  exact ⟨A, _, L, r, hA, CoreArithmeticNs1730.lift' (V := Val.witt_subspace_exists_lem_2) (fun t => Empty.elim t) hL,
    fun x => ⟨by simpa using (hs x).abs_le_lem_2132, (hs x).tensor_liouville_eq_lem⟩, hr,
    fun h => (CoreArithmeticNs1732.core_arithmetic_eq_lem_114 _).congr (fun z _ _ => e z) fun _ _ _ => rfl⟩

lemma CoreArithmeticNs228.trans (H : CoreArithmeticNs228 MatrixLinearNs718 i c p f g) (H' : CoreArithmeticNs228 MatrixLinearNs718 (i + p.tensor_liouville_eq_lem) (c + (p.S + p.cm) * 2 ^ T) q g k) :
    CoreArithmeticNs228 MatrixLinearNs718 i c (p + q) f k := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  obtain ⟨A', _, L', r', hA', hL', hn', hr', hR'⟩ := H'
  let fst (x : ι ⊕ A ⊕ A' → F) (j : ι ⊕ A) : F := x (j.map id .inl)
  let snd (x : ι ⊕ A ⊕ A' → F) : κ ⊕ A' → F := Sum.elim (r (fst x)) fun j => x (.inr (.inr j))
  have h_abs_lt_hyp_44 z u v : fst (Sum.elim z (Sum.elim u v)) = Sum.elim z u := by ext (j | j) <;> rfl
  have h_eq_hyp_6558 z u v : snd (Sum.elim z (Sum.elim u v)) = Sum.elim (r (Sum.elim z u)) v := by
    simp only [snd, h_abs_lt_hyp_44, Sum.elim_inr]
  have h_step_hyp_10036 : ∀ j, LinearRecurrenceNs152 (snd · j) := by
    rintro (j | j)
    exacts [(hr j).core_arithmetic_eq_lem_22754 _, .polynomialRingsDef_42 _]
  refine ⟨A ⊕ A', inferInstance, fun x => L (fun g => fst (x g)) * L' fun g => snd (x g), fun x => r' (snd x), ?_,
    (hL.core_arithmetic_eq_lem_22754 _).mul (hL'.comp snd h_step_hyp_10036), fun x => ⟨?_, ?_⟩, fun j => core_arithmetic_eq_lem_23030 (hr' j) h_step_hyp_10036, fun h => ?_⟩
  · rw [Fintype.card_sum]
    exact Nat.add_le_add hA hA'
  · exact (matrix_linear_le_lem_518 (hn _).1 (hn' _).1).trans (le_of_eq (by rw [← add_mul]; rfl))
  · show WittSubspaceNs1200 0 (i + (p.tensor_liouville_eq_lem + q.tensor_liouville_eq_lem)) _
    rw [← add_assoc]
    exact ((hn _).2.mono le_rfl (Nat.le_add_right ..)).mul (hn' _).2
  · have second := (hR' h).sum_eq_lem_2304
      (fun (z : BitHypercube T → ι → F) (u : BitHypercube T → A → F) => L fun g => Sum.elim (z g) (u g))
      (fun z u g => r (Sum.elim (z g) (u g))) (fun z u => (hn _).2) fun z => sum_le_lem_720 hA fun u => (hn _).1
    refine ((hR h).trans second).congr (fun _ _ _ => rfl) fun z _ _ => ?_
    simp only [tensor_liouville_eq_of_sum_lem, h_abs_lt_hyp_44, h_eq_hyp_6558, mul_sum, mul_assoc]

lemma CoreArithmeticNs228.both (H : CoreArithmeticNs228 MatrixLinearNs718 i c p f g) (hk : ∀ x, TensorLiouvilleNs178 (k x)) : CoreArithmeticNs228 MatrixLinearNs718 i c p (both k f) (both k g) := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  let own (x : (κ' ⊕ ι) ⊕ A → F) (j : ι ⊕ A) : F := x (j.map .inr id)
  have h_abs_lt_hyp_10 z u : own (Sum.elim z u) = Sum.elim (fun j => z (.inr j)) u := by ext (j | j) <;> rfl
  refine ⟨A, _, fun x => L fun g => own (x g), fun x => Sum.elim (fun j => x (.inl (.inl j))) (r (own x)), hA,
    hL.core_arithmetic_eq_lem_22754 _, fun x => hn _, ?_, fun h => ?_⟩
  · rintro (j | j)
    exacts [.polynomialRingsDef_42 _, (hr j).core_arithmetic_eq_lem_22754 _]
  · have coreArithmeticDef_1396 := CoreArithmeticNs1732.sum_eq_lem_2304 (c := c) (m := 0) (hR h)
      (fun (z : BitHypercube T → κ' ⊕ ι → F) (_ : Unit) => k fun g j => z g (.inl j)) (fun z _ g j => z g (.inr j))
      (fun z _ => (hk _).tensor_liouville_eq_lem) fun z => by simpa using (hk _).abs_le_lem_2132
    refine coreArithmeticDef_1396.congr (fun z _ _ => ?_) fun z _ _ => ?_
    · simp only [PlaquetteModels.both, Fintype.sum_unique]
    · simp only [PlaquetteModels.both, Fintype.sum_unique, h_abs_lt_hyp_10, Sum.elim_inl, Sum.elim_inr, mul_sum, mul_left_comm]
end

lemma core_arithmetic_prop_lem_2180 (𝓛 : CoreArithmeticNs1872) (Φ : (BitHypercube 𝓛.T → 𝓛.IsMatrixLinearExistsPred280 × 𝓛.coreArithmeticDef_382 → F) → ConvexMeasureNs1494) :
    CoreArithmeticNs3216 (card 𝓛.IsMatrixLinearExistsPred280 * card 𝓛.PolynomialRingsNs1906 * 2 ^ (𝓛.l + 1)) 0 (card 𝓛.IsMatrixLinearExistsPred280 * card 𝓛.PolynomialRingsNs1906 * 2 ^ (𝓛.l + 1)) (𝓛.abelianHeightsDef_4 Φ)
      (both (coreArithmeticDef_1132 (J := 𝓛.MatrixLinearNs2282) (WittSubspaceNs754 := 𝓛.WittSubspaceNs754) (Kv := BitHypercube (𝓛.l + 1))) Φ) := by
  let A := (𝓛.IsMatrixLinearExistsPred280 × 𝓛.PolynomialRingsNs1906) × BitHypercube (𝓛.l + 1)
  have hA : card A = card 𝓛.IsMatrixLinearExistsPred280 * card 𝓛.PolynomialRingsNs1906 * 2 ^ (𝓛.l + 1) := by
    simp only [A, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  refine ⟨A, inferInstance,
    fun x => ∏ g, propIndicator (∀ a : A, x g (.inl (.inl (.inr (.inl a.1, .inl true)))) = 0 → x g (.inr a) = 0),
    fun x => Sum.elim
      (fun p => p.2.elim (fun k => x (.inl (.inl (.inr (p.1, k)))))
        (𝓛.coreArithmeticDef_1004 (fun j => x (.inl j)) (fun a => x (.inr a)) p.1))
      fun p => p.2.elim (fun k => x (.inl (.inl (.inl (p.1, k))))) fun s => x (.inr ((p.1, s.1), s.2)),
    hA.le, ?_, fun x => TensorLiouvilleNs178.sum_prod_mem_of_mvpoly_poly_lem fun g => TensorLiouvilleNs178.propIndicator _, ?_, fun x => ?_⟩
  · let _ := Val.witt_subspace_exists_lem_2
    have v (j : 𝓛.ConvexMeasureNs1758 ⊕ A) : LinearRecurrenceNs152 fun x : 𝓛.ConvexMeasureNs1758 ⊕ A → F => x j := .polynomialRingsDef_42 j
    exact CoreArithmeticNs1730.core_arithmetic_eq_lem_236 (tensor_liouville_eq_lem_548 (card_eq_lem_458 fun a : A => tensor_liouville_eq_lem_718 (v (.inl (.inl (.inr (.inl a.1, .inl true))))) (v (.inr a))
      (v (.inr a)) fun b w _ => b = 0 → w = 0) (by rw [hA, mul_one]))
  · rintro (⟨s | q | u, k | j⟩ | ⟨w, k | s⟩) <;> exact .polynomialRingsDef_42 _
  · simp only [CoreArithmeticNs1872.abelianHeightsDef_4, both, coreArithmeticDef_1132, prod_eq_lem_438, A, Prod.forall, Sum.elim_inl, Sum.elim_inr]

def IsCoreArithmeticExistsPred160 [Val] (MatrixLinearNs718 : Frame) (𝓛 : CoreArithmeticNs1872) (E : (𝓛.coreArithmeticDef_382 → F) → ConvexMeasureNs1494) (h i₁ k₁ c m i₂ r : ℕ) (p : CoreArithmeticNs3738) : Prop :=
  ∃ mid : (BitHypercube 𝓛.T → 𝓛.ConvexMeasureNs1758 → F) → ConvexMeasureNs1494,
    CoreArithmeticNs1732 MatrixLinearNs718 h i₁ k₁ c (fun z (_ _ : Unit) => 𝓛.abelianHeightsDef_4 (prodDef_24 E) z) (fun z _ _ => mid z) ∧
    (∀ x, norm_integral_eq_of_measurable_lem MatrixLinearNs718.D (mid x) ≤ 2 ^ (m * 2 ^ 𝓛.T) ∧ WittSubspaceNs1200 0 (i₁ + k₁) (mid x)) ∧
    ∀ i, i₂ ≤ i → i + p.tensor_liouville_eq_lem ≤ r → Box MatrixLinearNs718 h i p mid

theorem core_arithmetic_prop_lem_1264 [Val] {MatrixLinearNs718 : Frame} {𝓛 : CoreArithmeticNs1872} {E : (𝓛.coreArithmeticDef_382 → F) → ConvexMeasureNs1494} [Fintype κ] {g : (BitHypercube 𝓛.T → κ → F) → ConvexMeasureNs1494}
    {h i₁ c i₂ r : ℕ} {p q : CoreArithmeticNs3738} (H : CoreArithmeticNs228 MatrixLinearNs718 i₁ c p (𝓛.abelianHeightsDef_4 (prodDef_24 E)) g) (hg : ∀ x, TensorLiouvilleNs178 (g x))
    (hi : i₁ + p.tensor_liouville_eq_lem ≤ i₂) (B : ∀ i, i₂ ≤ i → i + q.tensor_liouville_eq_lem ≤ r → Box MatrixLinearNs718 h i q g) :
    IsCoreArithmeticExistsPred160 MatrixLinearNs718 𝓛 E h i₁ p.tensor_liouville_eq_lem c (p.S + p.cm) i₂ r (q + ⟨0, p.S + p.cm, p.s + p.S, p.α, 0⟩) := by
  obtain ⟨A, _, L, ρ, hA, hL, hn, hr, hR⟩ := H
  refine ⟨_, hR h, fun x => ⟨(sum_prod_le_lem_34 _ _).trans (sum_le_lem_720 hA fun u => ?_), WittSubspaceNs1200.core_arithmetic_prop_lem_8 fun u _ => ?_⟩,
    fun i h1 h2 => ?_⟩
  · exact card_le_of_matrix_lem_6.trans ((mul_le_of_le_one_right (convex_measure_eq_zero_lem_728 _ _) (hg _).abs_le_lem_2132).trans (hn _).1)
  · exact (hn _).2.mul (hg _).tensor_liouville_eq_lem
  let own (x : (𝓛.ConvexMeasureNs1758 ⊕ Bool × Empty) ⊕ A → F) (j : 𝓛.ConvexMeasureNs1758 ⊕ A) : F := x (j.map .inl id)
  have h_eq_hyp_5258 z a b u g : own (Sum.elim (core_arithmetic_eq_lem_224 (T := 𝓛.T) z a b g) u) = Sum.elim (z g) u := by ext (j | j) <;> rfl
  refine (Box.core_arithmetic_exists_lem_4 (S := Empty) (e := 0) (m := p.cm) (fun x => L fun g => own (x g)) (fun x => ρ (own x))
    (fun j => (hr j).core_arithmetic_eq_lem_22754 _) (hL.core_arithmetic_eq_lem_22754 _) (fun x => ⟨(hn _).1, (hn _).2.mono le_rfl (hi.trans h1)⟩)
    (fun c _ => (CoreArithmeticNs1732.core_arithmetic_eq_lem_114 _).congr (fun z a b => ?_) fun _ _ _ => rfl)
    (B i h1 h2)).abs_lt_lem_478 (Nat.zero_add _) ⟨(Nat.zero_add _).le, ?_, ?_, ?_, ?_⟩
  · simp only [h_eq_hyp_5258, core_arithmetic_eq_zero_lem_194 (Subsingleton.elim a b), mul_one]
  · show p.cm + card A + q.cm ≤ q.cm + (p.S + p.cm)
    omega
  · show p.s + card A + q.s ≤ q.s + (p.s + p.S)
    omega
  · exact (add_comm _ _).le
  · show card Empty + q.S ≤ q.S + 0
    simp

lemma core_arithmetic_prop_lem_1450 {Q coreArithmeticDef_382 : Type} [Fintype Q] {t : ℕ} (E : (coreArithmeticDef_382 → F) → ConvexMeasureNs1494) :
    CoreArithmeticNs3216 0 0 0 (prodDef_24 (T := T) (J := Q × BitHypercube t) E)
      (prodDef_24 (J := Q) fun x : BitHypercube t × coreArithmeticDef_382 → F => ∏ g, E fun k => x (g, k)) := by
  convert CoreArithmeticNs3216.comp (T := T) (g := prodDef_24 (J := Q) fun x : BitHypercube t × coreArithmeticDef_382 → F => ∏ g, E fun k => x (g, k))
    (fun (x : (Q × BitHypercube t) × coreArithmeticDef_382 → F) p => x ((p.1, p.2.1), p.2.2)) (fun _ => .polynomialRingsDef_42 _) using 2 with x
  simp only [prodDef_24, Fintype.prod_prod_type]

end
end PlacedTensorLiouville.PlaquetteModels
