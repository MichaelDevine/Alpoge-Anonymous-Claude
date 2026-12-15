module
public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticPred32Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs214SumStruct162Part2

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

open CoreArithmeticNs214

@[reducible] def Val.tensorLiouvilleDef_152 (lo k : ℕ) {a : ℕ} (φ : (Fin a → F) → SignType × ℤ) : Val :=
  ⟨a, Fin k, fun j => lo + j, fun _ => φ⟩
@[reducible] def Val.core_arithmetic_prop_lem_8 (V V' : Val) : Val := ⟨V.a + V'.a, V.IsPolynomialRingsExistsPred124 ⊕ V'.IsPolynomialRingsExistsPred124, Sum.elim V.var V'.var,
  Sum.elim (fun t v => V.φ t fun k => v (k.castAdd _)) fun t v => V'.φ t fun k => v (k.natAdd _)⟩
section
variable {V V' V'' : Val} {D D' lo lo' hi hi' k j a : ℕ} {φ : (Fin a → F) → SignType × ℤ}
lemma Val.abs_le_lem_316 (h1 : lo ≤ j) (h2 : j < lo + k) : (Val.tensorLiouvilleDef_152 lo k φ).ConvexMeasureNs74 j φ := by
  exact ⟨⟨j - lo, by omega⟩, Function.Embedding.refl _, show lo + (j - lo) = j by omega, fun v => rfl⟩
lemma Val.tensor_liouville_eq_of_abs_lem (h : ∀ v, |(φ v).2| ≤ D) (h1 : lo' ≤ lo) (h2 : lo + k ≤ hi) : (Val.tensorLiouvilleDef_152 lo k φ).ConvexMeasureSitesNs2 D lo' hi := by
  intro (t : Fin k)
  exact ⟨show lo' ≤ lo + (t : ℕ) by omega, show lo + (t : ℕ) < hi by omega, h⟩
lemma Val.tensor_liouville_eq_lem_58 : V.Le (V.core_arithmetic_prop_lem_8 V') := by
  intro t
  exact ⟨.inl t, Fin.castAddEmb _, rfl, fun v => rfl⟩
lemma Val.tensor_liouville_eq_lem_388 : V'.Le (V.core_arithmetic_prop_lem_8 V') := by
  intro t
  exact ⟨.inr t, Fin.natAddEmb _, rfl, fun v => rfl⟩
lemma Val.ConvexMeasureNs74.mono {κ : Type} {ψ : (κ → F) → SignType × ℤ} (h : V.ConvexMeasureNs74 j ψ) (h' : V.Le V') : V'.ConvexMeasureNs74 j ψ := by
  obtain ⟨t, e, h1, h2⟩ := h
  obtain ⟨t', e', h_eq_hyp_8490, h2'⟩ := h' t
  exact ⟨t', e.trans e', h_eq_hyp_8490 ▸ h1, fun v => by rw [h2', h2]; rfl⟩
lemma Val.ConvexMeasureSitesNs2.core_arithmetic_prop_lem_8 (h : V.ConvexMeasureSitesNs2 D lo hi) (h' : V'.ConvexMeasureSitesNs2 D lo hi) : (V.core_arithmetic_prop_lem_8 V').ConvexMeasureSitesNs2 D lo hi := by
  rintro (t | t)
  · obtain ⟨a, b, c⟩ := h t
    exact ⟨a, b, fun v => c _⟩
  · obtain ⟨a, b, c⟩ := h' t
    exact ⟨a, b, fun v => c _⟩
lemma Val.ConvexMeasureSitesNs2.mono (h : V.ConvexMeasureSitesNs2 D lo hi) (h0 : D ≤ D') (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : V.ConvexMeasureSitesNs2 D' lo' hi' := by
  intro t
  obtain ⟨a, b, c⟩ := h t
  exact ⟨by omega, by omega, fun v => (c v).trans (by exact_mod_cast h0)⟩
lemma tensor_liouville_eq_lem_798 : card (@CoreArithmeticNs638 V) = 6561 + card V.IsPolynomialRingsExistsPred124 * (4 * 4 ^ V.a) := by
  simp [Fintype.card_sum, Fintype.card_prod]
  rfl
end

def tensorLiouvilleDef_166 (K C C' l : ℕ) : TensorLiouvilleNs32 := ⟨C * 2 ^ l / K, K * C * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * matrixLinearDef_900 (2 ^ l)⟩

def CoreArithmeticNs172 (a e K n₀ : ℕ) : Prop := ∀ (mvpolyPolyDef_780 : Val) (D₁ i₀ l I C C' n M γ coreArithmeticDef_352 : ℕ), mvpolyPolyDef_780.ConvexMeasureSitesNs2 D₁ 0 i₀ → 1 ≤ I →
  mvpolyPolyDef_780.a + 3 ≤ 2 ^ I → 1 ≤ C → K * C ≤ C' → n₀ * (C + C') ^ 3 ≤ n → n ∣ 2 ^ l → K * n ≤ 2 ^ l →
  K * (C + C') * n ≤ D₁ → 1 ≤ γ → γ ≤ 2 ^ I → a * I + 1 ≤ M → card (@CoreArithmeticNs638 mvpolyPolyDef_780) + a * I < 2 ^ coreArithmeticDef_352 →
  ∃ (V : Val) (E : (ArtinGaloisNs144 (a * I + 1) M γ coreArithmeticDef_352 l (mvpolyPolyDef_780.a + a + 1) ⊕ coreArithmeticDef_816 (a * I + 1) M × BitHypercube l → F) → ConvexMeasureNs1494),
    V.ConvexMeasureSitesNs2 D₁ 0 (i₀ + e * I) ∧ V.a = mvpolyPolyDef_780.a + K * n ∧ card V.IsPolynomialRingsExistsPred124 ≤ card mvpolyPolyDef_780.IsPolynomialRingsExistsPred124 + 2 * (e * I) ∧ E 0 = 1 ∧
    (∀ x, norm_integral_eq_of_measurable_lem D₁ (E x) ≤ 2 ^ ((a * I + 2) * 2 ^ M * γ * ((mvpolyPolyDef_780.a + a + 1) * 2 ^ l + 2 * (K * 2 ^ l * matrixLinearDef_900 (2 ^ l)))) ∧
      WittSubspaceNs1200 0 (i₀ + e * I) (E x)) ∧
    (∀ q, 2 ^ (a * I + 1) * γ ≤ 2 ^ l → card (@CoreArithmeticNs638 mvpolyPolyDef_780) + a * I + coreArithmeticDef_352 ≤ q → mvpolyPolyDef_780.a + a + 1000 ≤ q → l ≤ q →
      @TensorLiouvilleNs122 V _ ((a * I + 2) * 2 ^ M * γ * (K * 2 ^ l * matrixLinearDef_900 (2 ^ l) * q ^ 50)) E) ∧
    ∀ (T' T y n₁ σ₁ : ℕ) (ε : BitHypercube T' × BitHypercube l ≃+ BitHypercube T) (Pl : Type) [Fintype Pl] (P : CoreArithmeticStruct58) (convexMeasureDef_660 : Bool → ℕ),
      1 ≤ y → card Pl ≤ y → n₁ = (mvpolyPolyDef_780.a + 3) ^ 2 * y * 2 ^ T' → (mvpolyPolyDef_780.a + 3) ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T' →
      2 ^ (a * I) * σ₁ ≤ n₁ → D₁ ≤ P.MatrixLinearNs718.D → P.i₀ = i₀ → P.MatrixLinearNs718.Flat i₀ (i₀ + e * I) P.h →
      P.c + P.Q * (2 ^ (a * I) * n₁) * (4 * (K * 2 ^ l * matrixLinearDef_900 (2 ^ l)) + 3) + P.MatrixLinearNs718.s ≤ P.h →
      (tensorLiouvilleDef_166 K C C' l).MatrixLinearNs364 P.h (P.Q * (2 ^ (a * I) * n₁)) P.σ →
      2 * (a * (I + 2) * n₁ + γ * (card Pl * 2 ^ T')) ≤ convexMeasureDef_660 false * (2 ^ M * γ) →
      16 * a * 2 ^ (a * I) * n₁ ≤ convexMeasureDef_660 true * 2 ^ M →
      ∀ f : (BitHypercube T → Pl → F) → ConvexMeasureNs1494, @TensorLiouvilleNs180 mvpolyPolyDef_780 _ _ y f →
        CombinatoricsGraphNs2 P (e * I) σ₁ (2 ^ (a * I) * n₁) (a * n₁) (2 ^ I)
          (10 ^ 5 + 4 * 2 ^ (a * I + 1) * γ + coreArithmeticDef_352 + (mvpolyPolyDef_780.a + a + 1) * (l + (a * I + 1))) (2 ^ M) convexMeasureDef_660 E
          fun x : Pl × BitHypercube T' → ArtinGaloisJoinNs l => f fun g q => x (q, (ε.symm g).1) (ε.symm g).2

private lemma tensor_liouville_le_lem_110 (w : ℕ) : 1 ≤ matrixLinearDef_900 w := by
  unfold matrixLinearDef_900; exact Nat.one_le_pow _ _ (Nat.succ_pos _)

private def CoreArithmeticNs3194 {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (fl : G → Equiv.Perm H)
    (β ld K n₀ : ℕ) : Prop :=
  ∀ D l C C' n : ℕ, 1 ≤ C → K * C ≤ C' → n₀ * (C + C') ^ 3 ≤ n → n ∣ 2 ^ l → K * n ≤ 2 ^ l → K * (C + C') * n ≤ D →
    ∃ (a₁ a₂ : ℕ) (φ₁ : (Fin a₁ → F) → SignType × ℤ) (φ₂ : (Fin a₂ → F) → SignType × ℤ), a₁ + a₂ ≤ K * n ∧
      (∀ v, |(φ₁ v).2| ≤ D) ∧ (∀ v, |(φ₂ v).2| ≤ D) ∧ ∀ (V : Val) (j : ℕ), V.ConvexMeasureNs74 j φ₁ → V.ConvexMeasureNs74 j φ₂ →
        @TensorLiouvilleNs132 V D j (tensorLiouvilleDef_166 K C C' l) l (K * 2 ^ l * matrixLinearDef_900 (2 ^ l)) ∧
          @TensorLiouvilleNs142 V D j (tensorLiouvilleDef_166 K C C' l) l (K * 2 ^ l * matrixLinearDef_900 (2 ^ l)) _ _ _ _ _ fl β ld

private lemma tensor_liouville_le_lem_240 {K C C' b n D : ℕ} (hC : 1 ≤ C) (hK : 1 + b ≤ K) (hD : K * (C + C') * n ≤ D) :
    (C + C' + b) * n ≤ D := by
  have : C + C' + b ≤ K * (C + C') := by nlinarith
  exact (Nat.mul_le_mul_right n this).trans hD

private lemma tensor_liouville_le_lem_46 {c K C b : ℕ} (hC : 1 ≤ C) (hK : c * (1 + b) ≤ K) : c * (C + b) ≤ K * C := by
  have h1 : C + b ≤ (1 + b) * C := by nlinarith
  calc c * (C + b) ≤ c * ((1 + b) * C) := Nat.mul_le_mul_left _ h1
    _ = c * (1 + b) * C := by ring
    _ ≤ K * C := Nat.mul_le_mul_right _ hK

private lemma tensor_liouville_prop_lem_36 {matrixLinearDef_710 β K C C' n l D j : ℕ} {φ} (h : IsAbsLePred90 4 matrixLinearDef_710 C C' β n φ) (hC : 1 ≤ C)
    (h1 : 160 * (1 + β) ≤ K) (h2 : 1000 * (matrixLinearDef_710 + 1) ≤ K) (hl : n ∣ 2 ^ l) (hn : K * n ≤ 2 ^ l)
    (hD : K * (C + C') * n ≤ D) (V : Val) (hV : V.ConvexMeasureNs74 j φ) :
    @TensorLiouvilleNs132 V D j (tensorLiouvilleDef_166 K C C' l) l (K * 2 ^ l * matrixLinearDef_900 (2 ^ l)) := by
  have h_step_hyp_9344 : 48 ≤ K := by omega
  have hq := h.2 V D j (2 ^ l) 4 hV (tensor_liouville_le_lem_240 hC (by omega) hD) hl (by nlinarith) le_rfl
  have hlg := tensor_liouville_le_lem_110 (2 ^ l)
  refine TensorLiouvilleNs132.mono (tensor_liouville_prop_lem_6 hq) ?_ ?_ ?_ ?_ ?_
  · have : 1000 * (matrixLinearDef_710 * 2 ^ l * matrixLinearDef_900 (2 ^ l) + 2 ^ l) ≤ 1000 * (matrixLinearDef_710 + 1) * 2 ^ l * matrixLinearDef_900 (2 ^ l) := by
      have : 2 ^ l ≤ 2 ^ l * matrixLinearDef_900 (2 ^ l) := Nat.le_mul_of_pos_right _ hlg
      nlinarith
    exact this.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2))
  · exact Nat.div_le_div_left (by omega) (by norm_num)
  · show (C + β) * 4 * 2 ^ l ≤ K * C * 2 ^ l
    exact Nat.mul_le_mul_right _ (by have := tensor_liouville_le_lem_46 (c := 4) (K := K) (b := β) hC (by omega); linarith)
  · exact Nat.div_le_div_left (by omega) (by norm_num)
  · show matrixLinearDef_710 * 2 ^ l * matrixLinearDef_900 (2 ^ l) ≤ K * 2 ^ l * matrixLinearDef_900 (2 ^ l)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

private lemma tensor_liouville_eq_lem_794 {k d β ld IsMvpolyPolyTotDegEqZeroPred2 b K C C' n l D j : ℕ} {g : Fin d → BitHypercube k} {φ}
    (h : IsAbsExistsPred174 g β ld IsMvpolyPolyTotDegEqZeroPred2 C C' b n φ) (hC : 1 ≤ C) (h0 : 0 < IsMvpolyPolyTotDegEqZeroPred2) (h1 : IsMvpolyPolyTotDegEqZeroPred2 ≤ K) (h2 : 1 + b ≤ K) (hl : n ∣ 2 ^ l)
    (hn : K * n ≤ 2 ^ l) (hD : K * (C + C') * n ≤ D) (V : Val) (hV : V.ConvexMeasureNs74 j φ) :
    @TensorLiouvilleNs142 V D j (tensorLiouvilleDef_166 K C C' l) l (K * 2 ^ l * matrixLinearDef_900 (2 ^ l)) _ _ _ _ _ (fun i => Equiv.addRight (g i)) β ld := by
  have hr := h.2 V D j l hV (tensor_liouville_le_lem_240 hC h2 hD) hl ((Nat.mul_le_mul_right n h1).trans hn)
  refine TensorLiouvilleNs142.mono hr ?_ ?_ ?_ ?_ ?_
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
  · exact Nat.div_le_div_left h1 h0
  · show (C + b) * 2 ^ l ≤ K * C * 2 ^ l
    exact Nat.mul_le_mul_right _ (by simpa using tensor_liouville_le_lem_46 (c := 1) hC (by simpa using h2))
  · exact Nat.div_le_div_left h1 h0
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)

private lemma matrix_le_of_card_lem_2 (h₁ : SubexponentialPlaquetteApprox) {k d β ld norm_sum_eq_lem_28 b IsMvpolyPolyTotDegEqZeroPred2 : ℕ} {g : Fin d → BitHypercube k} (h0 : 0 < IsMvpolyPolyTotDegEqZeroPred2)
    (hr : ∀ C C' n : ℕ, 1 ≤ C → IsMvpolyPolyTotDegEqZeroPred2 * (C + b) ≤ C' → norm_sum_eq_lem_28 * (C + C') ^ 3 ≤ n → ∃ φ, IsAbsExistsPred174 g β ld IsMvpolyPolyTotDegEqZeroPred2 C C' b n φ) :
    ∃ K n₀, 1 ≤ K ∧ CoreArithmeticNs3194 (fun i => Equiv.addRight (g i)) β ld K n₀ := by
  obtain ⟨euclid_norm_eq_lem_8, h_step_hyp_9750, matrixLinearDef_710, h_ideal_prime_le_hyp_2, hq⟩ := matrix_linear_eq_lem_4018 h₁ 4
  obtain ⟨K, hK1, hK2, h_mvpoly_poly_eq_hyp_2, val_fld_1100⟩ : ∃ K, 160 * (1 + h_step_hyp_9750) ≤ K ∧ 1000 * (matrixLinearDef_710 + 1) ≤ K ∧ IsMvpolyPolyTotDegEqZeroPred2 * (1 + b) ≤ K ∧ 16 + IsMvpolyPolyTotDegEqZeroPred2 ≤ K :=
    ⟨160 * (1 + h_step_hyp_9750) + 1000 * (matrixLinearDef_710 + 1) + IsMvpolyPolyTotDegEqZeroPred2 * (1 + b) + (16 + IsMvpolyPolyTotDegEqZeroPred2), by omega, by omega, by omega, by omega⟩
  have hb : 1 + b ≤ K := le_trans (Nat.le_mul_of_pos_left _ h0) h_mvpoly_poly_eq_hyp_2
  refine ⟨K, euclid_norm_eq_lem_8 + norm_sum_eq_lem_28, by omega, ?_⟩
  intro D l C C' n hC h_step_hyp_31332 hn hl h_ideal_norm_ideal_ne_zero_hyp_6 hD
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (by rintro rfl; simp at hl)
  obtain ⟨φ₁, hφ₁⟩ := hq C C' n hC
    (by have := tensor_liouville_le_lem_46 (c := 160) (K := K) (b := h_step_hyp_9750) hC hK1; omega)
    (le_trans (Nat.mul_le_mul_right _ (by omega)) hn)
  obtain ⟨φ₂, hφ₂⟩ := hr C C' n hC (tensor_liouville_le_lem_46 hC h_mvpoly_poly_eq_hyp_2 |>.trans h_step_hyp_31332)
    (le_trans (Nat.mul_le_mul_right _ (by omega)) hn)
  refine ⟨8 * n + 8, IsMvpolyPolyTotDegEqZeroPred2 * n, φ₁, φ₂, ?_, fun v => (hφ₁.1 v).trans (Nat.cast_le.mpr (tensor_liouville_le_lem_240 hC (by omega) hD)),
    fun v => (hφ₂.1 v).trans (Nat.cast_le.mpr (tensor_liouville_le_lem_240 hC hb hD)), fun V j h1 h2 =>
      ⟨tensor_liouville_prop_lem_36 hφ₁ hC hK1 hK2 hl h_ideal_norm_ideal_ne_zero_hyp_6 hD V h1, tensor_liouville_eq_lem_794 hφ₂ hC h0 (by omega) hb hl h_ideal_norm_ideal_ne_zero_hyp_6 hD V h2⟩⟩
  have := Nat.mul_le_mul_right n val_fld_1100
  nlinarith

private lemma tensor_liouville_le_of_abs_lem {mvpolyPolyDef_780 : Val} {D i₀ a₁ a₂ A : ℕ} (m : ℕ) (hV : mvpolyPolyDef_780.ConvexMeasureSitesNs2 D 0 i₀)
    {φ₁ : (Fin a₁ → F) → SignType × ℤ} {φ₂ : (Fin a₂ → F) → SignType × ℤ} (hA : a₁ + a₂ ≤ A)
    (h₁ : ∀ v, |(φ₁ v).2| ≤ D) (h₂ : ∀ v, |(φ₂ v).2| ≤ D) :
    ∃ V : Val, V.ConvexMeasureSitesNs2 D 0 (i₀ + m) ∧ V.a = mvpolyPolyDef_780.a + A ∧ card V.IsPolynomialRingsExistsPred124 ≤ card mvpolyPolyDef_780.IsPolynomialRingsExistsPred124 + 2 * m ∧ mvpolyPolyDef_780.Le V ∧
      ∀ j, i₀ ≤ j → j < i₀ + m → V.ConvexMeasureNs74 j φ₁ ∧ V.ConvexMeasureNs74 j φ₂ := by
  let pad : Val := ⟨A - (a₁ + a₂), Empty, nofun, nofun⟩
  let T := (Val.tensorLiouvilleDef_152 i₀ m φ₁).core_arithmetic_prop_lem_8 (Val.tensorLiouvilleDef_152 i₀ m φ₂)
  refine ⟨mvpolyPolyDef_780.core_arithmetic_prop_lem_8 (T.core_arithmetic_prop_lem_8 pad), ?_, ?_, ?_, Val.tensor_liouville_eq_lem_58, fun j h1 h2 => ⟨?_, ?_⟩⟩
  · exact (hV.mono le_rfl le_rfl (by omega)).core_arithmetic_prop_lem_8
      (((Val.tensor_liouville_eq_of_abs_lem h₁ (Nat.zero_le _) le_rfl).core_arithmetic_prop_lem_8 (Val.tensor_liouville_eq_of_abs_lem h₂ (Nat.zero_le _) le_rfl)).core_arithmetic_prop_lem_8 fun t => t.elim)
  · show mvpolyPolyDef_780.a + (a₁ + a₂ + (A - (a₁ + a₂))) = mvpolyPolyDef_780.a + A
    omega
  · show card (mvpolyPolyDef_780.IsPolynomialRingsExistsPred124 ⊕ ((Fin m ⊕ Fin m) ⊕ Empty)) ≤ _
    simp
    omega
  · exact (((Val.abs_le_lem_316 (k := m) h1 h2).mono (V' := T) Val.tensor_liouville_eq_lem_58).mono (V' := T.core_arithmetic_prop_lem_8 pad)
      Val.tensor_liouville_eq_lem_58).mono Val.tensor_liouville_eq_lem_388
  · exact (((Val.abs_le_lem_316 (k := m) h1 h2).mono (V' := T) Val.tensor_liouville_eq_lem_388).mono (V' := T.core_arithmetic_prop_lem_8 pad)
      Val.tensor_liouville_eq_lem_58).mono Val.tensor_liouville_eq_lem_388

private lemma inj_ne_zero_lem_4 {A : Type} [Fintype A] {coreArithmeticDef_352 : ℕ} (h : card A < 2 ^ coreArithmeticDef_352) :
    ∃ cd : A → Fin coreArithmeticDef_352 → F, cd.Injective ∧ ∀ k, cd k ≠ 0 := by
  obtain ⟨e, he⟩ := core_arithmetic_eq_zero_lem_402 (K := Fin coreArithmeticDef_352) (by simpa using h)
  refine ⟨fun a => e (some a), fun a b hab => Option.some_injective _ (e.injective hab), fun k hk => ?_⟩
  exact Option.some_ne_none k (e.injective (hk.trans he.symm))

private lemma tensor_liouville_prop_lem_152 {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] {fl : G → Equiv.Perm H}
    {β ld a e K n₀ : ℕ} (hK : 1 ≤ K) (hT : CoreArithmeticNs3194 fl β ld K n₀) (hc : Core a e fl β ld) : CoreArithmeticNs172 a e K n₀ := by
  intro mvpolyPolyDef_780 D₁ i₀ l I C C' n M γ coreArithmeticDef_352 h_witt_ne_hyp hI hα hC h_step_hyp_31332 hn hl h_ideal_norm_ideal_ne_zero_hyp_6 hD hγ h_step_hyp_56664 hM abs_eq_lem_1206
  obtain ⟨a₁, a₂, φ₁, φ₂, ha, hb₁, hb₂, hXR⟩ := hT D₁ l C C' n hC h_step_hyp_31332 hn hl h_ideal_norm_ideal_ne_zero_hyp_6 hD
  obtain ⟨V, h_step_hyp_20928, polynomial_rings_le_lem_1622, h_eq_hyp_5874, h_step_hyp_41426, h_mem_hyp_342⟩ := tensor_liouville_le_of_abs_lem (e * I) h_witt_ne_hyp ha hb₁ hb₂
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (by rintro rfl; simp at hl)
  have hlg := tensor_liouville_le_lem_110 (2 ^ l)
  have hs : 2 ^ l ≤ K * 2 ^ l * matrixLinearDef_900 (2 ^ l) := by
    calc 2 ^ l = 1 * 2 ^ l * 1 := by ring
      _ ≤ K * 2 ^ l * matrixLinearDef_900 (2 ^ l) := by gcongr
  have hD0 : 0 < D₁ := lt_of_lt_of_le (by positivity) hD
  obtain ⟨𝓜, h_step_hyp_15468, h_step_hyp_28524, hbase, h_step_hyp_43190⟩ := hc mvpolyPolyDef_780 V D₁ i₀ l (K * 2 ^ l * matrixLinearDef_900 (2 ^ l)) I (tensorLiouvilleDef_166 K C C' l) hD0 h_step_hyp_41426 h_witt_ne_hyp hs hI hα
    fun j h1 h2 => hXR V j (h_mem_hyp_342 j h1 h2).1 (h_mem_hyp_342 j h1 h2).2
  obtain ⟨cd, h_inj_hyp_346, hc0⟩ := inj_ne_zero_lem_4 (A := 𝓜.combinatoricsGraphDef_198) (lt_of_le_of_lt h_step_hyp_15468 abs_eq_lem_1206)
  let emb : ∀ k, 𝓜.ArtinGaloisNs1916 k ↪ Fin (mvpolyPolyDef_780.a + a + 1) := fun k =>
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by have := h_step_hyp_28524 k; omega))
  have hM' : a * I + 1 ≤ M := by omega
  refine ⟨V, IsSumProdLePred2 emb cd (a * I + 1) M γ, h_step_hyp_20928, polynomial_rings_le_lem_1622, h_eq_hyp_5874, core_arithmetic_le_lem_2226 emb cd hc0, fun x => ?_, fun q h1 h2 h3 h4 => ?_,
    fun T' T y n₁ σ₁ ε Pl _ P convexMeasureDef_660 hy hPl hn₁ hT' hσ h_eq_hyp_7458 hi₀ h_finite_hyp_214 hc' h_step_hyp_14164 h_step_hyp_40856 h_step_hyp_48198 f hf => ?_⟩
  · exact core_arithmetic_le_of_inj_lem emb cd h_inj_hyp_346 (fun k x => ⟨(hbase k).abs_le_lem_2132 h_step_hyp_20928 (fun r => x r.1 r.2),
      (hbase k).tensor_liouville_eq_lem h_step_hyp_20928 (fun r => x r.1 r.2)⟩) hM' x
  · have h5 : a * I + 1 ≤ l := by
      have : 2 ^ (a * I + 1) ≤ 2 ^ l := le_trans (Nat.le_mul_of_pos_right _ hγ) h1
      exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this
    exact core_arithmetic_prop_lem_2556 emb cd hbase hM' hγ h1 (by omega) (by omega) h4 h5 hs
  · have hP := h_step_hyp_43190 T' T y n₁ σ₁ ε Pl P hy hPl hn₁ hT' hσ h_eq_hyp_7458 hi₀ h_finite_hyp_214 (le_trans (by
      show _ + _ * (2 ^ l + 2 * (K * 2 ^ l * matrixLinearDef_900 (2 ^ l)) + K * 2 ^ l * matrixLinearDef_900 (2 ^ l) + 3) + _ ≤ _
      gcongr
      omega) hc') h_step_hyp_14164 f hf
    exact core_arithmetic_prop_of_inj_lem_46 emb h_inj_hyp_346 hc0 hP rfl hγ h_step_hyp_56664 hM' convexMeasureDef_660 (by simpa [Fintype.card_prod] using h_step_hyp_40856) h_step_hyp_48198

theorem artinGaloisDef_40 (h₁ : SubexponentialPlaquetteApprox) (h₂ : LinearCapacityExpanderRouting) : ∃ a e K n₀, 1 ≤ a ∧ 1 ≤ e ∧ 1 ≤ K ∧ CoreArithmeticNs172 a e K n₀ := by
  obtain ⟨K₀, hK₀⟩ := tensor_liouville_exists_lem_82 h₂
  obtain ⟨ν, k₀, h_norm_lt_hyp_26⟩ := matrix_linear_prop_of_matrix_lem (combinatorics_graph_le_lem_1572 core_arithmetic_eq_lem_23394) K₀
  obtain ⟨k, hk, d, g, β, ld, hd, h_deg_hyp_16, hβ, h_diff_hyp_84, norm_sum_eq_lem_28, b, IsMvpolyPolyTotDegEqZeroPred2, hKr, hr⟩ := hK₀ ν k₀
  obtain ⟨a, e, ha, he, hC⟩ := h_norm_lt_hyp_26 k hk (Fin d) (fun i => Equiv.addRight (g i)) β ld (by simpa) (by simpa) hβ
    (by simpa using h_diff_hyp_84)
  obtain ⟨K, n₀, hK, hT⟩ := matrix_le_of_card_lem_2 h₁ hKr hr
  exact ⟨a, e, K, n₀, ha, he, hK, tensor_liouville_prop_lem_152 hK hT hC⟩

end
end PlacedTensorLiouville.PlaquetteModels
