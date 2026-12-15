module

public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticPred32
public import Proofs.CoreArithmetic.CoreArithmeticNs214SumStruct162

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
lemma Val.abs_le_lem_316 (h1 : lo ≤ j) (h2 : j < lo + k) : (Val.tensorLiouvilleDef_152 lo k φ).ConvexMeasureNs74 j φ :=
  ⟨⟨j - lo, by omega⟩, .refl _, Nat.add_sub_cancel' h1, fun _ => rfl⟩
lemma Val.tensor_liouville_eq_of_abs_lem (h : ∀ v, |(φ v).2| ≤ D) (h1 : lo' ≤ lo) (h2 : lo + k ≤ hi) : (Val.tensorLiouvilleDef_152 lo k φ).ConvexMeasureSitesNs2 D lo' hi :=
  fun t => ⟨h1.trans (Nat.le_add_right ..), (Nat.add_lt_add_left t.2 lo).trans_le h2, h⟩
lemma Val.tensor_liouville_eq_lem_58 : V.Le (V.core_arithmetic_prop_lem_8 V') := fun t => ⟨.inl t, Fin.castAddEmb _, rfl, fun _ => rfl⟩
lemma Val.tensor_liouville_eq_lem_388 : V'.Le (V.core_arithmetic_prop_lem_8 V') := fun t => ⟨.inr t, Fin.natAddEmb _, rfl, fun _ => rfl⟩
lemma Val.ConvexMeasureNs74.mono {κ : Type} {ψ : (κ → F) → SignType × ℤ} (h : V.ConvexMeasureNs74 j ψ) (h' : V.Le V') : V'.ConvexMeasureNs74 j ψ := by
  obtain ⟨t, e, ht, hφ⟩ := h
  obtain ⟨t', e', ht', hφ'⟩ := h' t
  exact ⟨t', e.trans e', ht'.trans ht, fun v => (hφ' v).trans (hφ _)⟩
lemma Val.ConvexMeasureSitesNs2.core_arithmetic_prop_lem_8 (h : V.ConvexMeasureSitesNs2 D lo hi) (h' : V'.ConvexMeasureSitesNs2 D lo hi) : (V.core_arithmetic_prop_lem_8 V').ConvexMeasureSitesNs2 D lo hi := by
  rintro (t | t)
  · exact ⟨(h t).1, (h t).2.1, fun v => (h t).2.2 _⟩
  · exact ⟨(h' t).1, (h' t).2.1, fun v => (h' t).2.2 _⟩
lemma Val.ConvexMeasureSitesNs2.mono (h : V.ConvexMeasureSitesNs2 D lo hi) (h0 : D ≤ D') (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : V.ConvexMeasureSitesNs2 D' lo' hi' :=
  fun t => ⟨h1.trans (h t).1, (h t).2.1.trans_le h2, fun v => ((h t).2.2 v).trans (Int.ofNat_le.2 h0)⟩
lemma tensor_liouville_eq_lem_798 : card (@CoreArithmeticNs638 V) = 6561 + card V.IsPolynomialRingsExistsPred124 * (4 * 4 ^ V.a) := by
  have core_arithmetic_eq_lem_25058 : card SignType = 3 := rfl
  simp [core_arithmetic_eq_lem_25058]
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

private lemma tensor_liouville_le_lem_110 (w : ℕ) : 1 ≤ matrixLinearDef_900 w := Nat.one_le_pow _ _ (Nat.succ_pos _)

private def CoreArithmeticNs3194 {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (fl : G → Equiv.Perm H)
    (β ld K n₀ : ℕ) : Prop :=
  ∀ D l C C' n : ℕ, 1 ≤ C → K * C ≤ C' → n₀ * (C + C') ^ 3 ≤ n → n ∣ 2 ^ l → K * n ≤ 2 ^ l → K * (C + C') * n ≤ D →
    ∃ (a₁ a₂ : ℕ) (φ₁ : (Fin a₁ → F) → SignType × ℤ) (φ₂ : (Fin a₂ → F) → SignType × ℤ), a₁ + a₂ ≤ K * n ∧
      (∀ v, |(φ₁ v).2| ≤ D) ∧ (∀ v, |(φ₂ v).2| ≤ D) ∧ ∀ (V : Val) (j : ℕ), V.ConvexMeasureNs74 j φ₁ → V.ConvexMeasureNs74 j φ₂ →
        @TensorLiouvilleNs132 V D j (tensorLiouvilleDef_166 K C C' l) l (K * 2 ^ l * matrixLinearDef_900 (2 ^ l)) ∧
          @TensorLiouvilleNs142 V D j (tensorLiouvilleDef_166 K C C' l) l (K * 2 ^ l * matrixLinearDef_900 (2 ^ l)) _ _ _ _ _ fl β ld

private lemma tensor_liouville_le_lem_240 {K C C' b n D : ℕ} (hC : 1 ≤ C) (hK : 1 + b ≤ K) (hD : K * (C + C') * n ≤ D) :
    (C + C' + b) * n ≤ D := by
  refine (Nat.mul_le_mul_right n ?_).trans hD
  calc C + C' + b ≤ (1 + b) * (C + C') := by nlinarith [Nat.zero_le (b * C')]
    _ ≤ K * (C + C') := Nat.mul_le_mul_right _ hK

private lemma tensor_liouville_le_lem_46 {c K C b : ℕ} (hC : 1 ≤ C) (hK : c * (1 + b) ≤ K) : c * (C + b) ≤ K * C :=
  calc c * (C + b) ≤ c * ((1 + b) * C) := Nat.mul_le_mul_left _ (by nlinarith)
    _ ≤ K * C := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hK

private lemma tensor_liouville_prop_lem_36 {matrixLinearDef_710 β K C C' n l D j : ℕ} {φ} (h : IsAbsLePred90 4 matrixLinearDef_710 C C' β n φ) (hC : 1 ≤ C)
    (h1 : 160 * (1 + β) ≤ K) (h2 : 1000 * (matrixLinearDef_710 + 1) ≤ K) (hl : n ∣ 2 ^ l) (hn : K * n ≤ 2 ^ l)
    (hD : K * (C + C') * n ≤ D) (V : Val) (hV : V.ConvexMeasureNs74 j φ) :
    @TensorLiouvilleNs132 V D j (tensorLiouvilleDef_166 K C C' l) l (K * 2 ^ l * matrixLinearDef_900 (2 ^ l)) := by
  have convexMeasureDef_116 := h.2 V D j (2 ^ l) 4 hV (tensor_liouville_le_lem_240 hC (by omega) hD) hl
    ((Nat.mul_le_mul_right n (by omega)).trans hn) le_rfl
  have short : 2 ^ l ≤ 2 ^ l * matrixLinearDef_900 (2 ^ l) := Nat.le_mul_of_pos_right _ (tensor_liouville_le_lem_110 _)
  refine (tensor_liouville_prop_lem_6 convexMeasureDef_116).mono ?_ (Nat.div_le_div_left (by omega) (by omega)) ?_
    (Nat.div_le_div_left (by omega) (by omega)) ?_
  · calc 1000 * (matrixLinearDef_710 * 2 ^ l * matrixLinearDef_900 (2 ^ l) + 2 ^ l) ≤ 1000 * (matrixLinearDef_710 * 2 ^ l * matrixLinearDef_900 (2 ^ l) + 2 ^ l * matrixLinearDef_900 (2 ^ l)) := by omega
      _ = 1000 * (matrixLinearDef_710 + 1) * 2 ^ l * matrixLinearDef_900 (2 ^ l) := by ring
      _ ≤ K * 2 ^ l * matrixLinearDef_900 (2 ^ l) := by gcongr
  · exact Nat.mul_le_mul_right _ ((mul_comm ..).trans_le (tensor_liouville_le_lem_46 hC (by omega)))
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

private lemma tensor_liouville_eq_lem_794 {k d β ld IsMvpolyPolyTotDegEqZeroPred2 b K C C' n l D j : ℕ} {g : Fin d → BitHypercube k} {φ}
    (h : IsAbsExistsPred174 g β ld IsMvpolyPolyTotDegEqZeroPred2 C C' b n φ) (hC : 1 ≤ C) (h0 : 0 < IsMvpolyPolyTotDegEqZeroPred2) (h1 : IsMvpolyPolyTotDegEqZeroPred2 ≤ K) (h2 : 1 + b ≤ K) (hl : n ∣ 2 ^ l)
    (hn : K * n ≤ 2 ^ l) (hD : K * (C + C') * n ≤ D) (V : Val) (hV : V.ConvexMeasureNs74 j φ) :
    @TensorLiouvilleNs142 V D j (tensorLiouvilleDef_166 K C C' l) l (K * 2 ^ l * matrixLinearDef_900 (2 ^ l)) _ _ _ _ _ (fun i => Equiv.addRight (g i)) β ld := by
  have size : IsMvpolyPolyTotDegEqZeroPred2 * 2 ^ l * matrixLinearDef_900 (2 ^ l) ≤ K * 2 ^ l * matrixLinearDef_900 (2 ^ l) := by gcongr
  refine (h.2 V D j l hV (tensor_liouville_le_lem_240 hC h2 hD) hl ((Nat.mul_le_mul_right n h1).trans hn)).mono size
    (Nat.div_le_div_left h1 h0) (Nat.mul_le_mul_right _ ?_) (Nat.div_le_div_left h1 h0) size
  simpa using tensor_liouville_le_lem_46 (c := 1) hC (by omega : 1 * (1 + b) ≤ K)

private lemma matrix_le_of_card_lem_2 (h₁ : SubexponentialPlaquetteApprox) {k d β ld norm_sum_eq_lem_28 b IsMvpolyPolyTotDegEqZeroPred2 : ℕ} {g : Fin d → BitHypercube k} (h0 : 0 < IsMvpolyPolyTotDegEqZeroPred2)
    (hr : ∀ C C' n : ℕ, 1 ≤ C → IsMvpolyPolyTotDegEqZeroPred2 * (C + b) ≤ C' → norm_sum_eq_lem_28 * (C + C') ^ 3 ≤ n → ∃ φ, IsAbsExistsPred174 g β ld IsMvpolyPolyTotDegEqZeroPred2 C C' b n φ) :
    ∃ K n₀, 1 ≤ K ∧ CoreArithmeticNs3194 (fun i => Equiv.addRight (g i)) β ld K n₀ := by
  obtain ⟨euclid_norm_eq_lem_8, h_step_hyp_9750, matrixLinearDef_710, -, hq⟩ := matrix_linear_eq_lem_4018 h₁ 4
  have hb : 1 + b ≤ IsMvpolyPolyTotDegEqZeroPred2 * (1 + b) := Nat.le_mul_of_pos_left _ h0
  obtain ⟨K, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ : ∃ K, 160 * (1 + h_step_hyp_9750) ≤ K ∧ 1000 * (matrixLinearDef_710 + 1) ≤ K ∧ IsMvpolyPolyTotDegEqZeroPred2 * (1 + b) ≤ K ∧ 16 + IsMvpolyPolyTotDegEqZeroPred2 ≤ K :=
    ⟨160 * (1 + h_step_hyp_9750) + 1000 * (matrixLinearDef_710 + 1) + IsMvpolyPolyTotDegEqZeroPred2 * (1 + b) + (16 + IsMvpolyPolyTotDegEqZeroPred2), by omega, by omega, by omega, by omega⟩
  refine ⟨K, euclid_norm_eq_lem_8 + norm_sum_eq_lem_28, by omega, fun D l C C' n hC hC' hn hl hK hD => ?_⟩
  rw [add_mul] at hn
  obtain ⟨φ₁, q⟩ := hq C C' n hC ((tensor_liouville_le_lem_46 hC linear_recurrence_eq_lem_486).trans hC') (by omega)
  obtain ⟨φ₂, r⟩ := hr C C' n hC ((tensor_liouville_le_lem_46 hC linear_recurrence_eq_lem_320).trans hC') (by omega)
  have n1 : 1 ≤ n := Nat.pos_of_dvd_of_pos hl (by positivity)
  refine ⟨_, _, φ₁, φ₂, ?_, fun v => (q.1 v).trans (Int.ofNat_le.2 (tensor_liouville_le_lem_240 hC (by omega) hD)),
    fun v => (r.1 v).trans (Int.ofNat_le.2 (tensor_liouville_le_lem_240 hC (by omega) hD)), fun V j v₁ v₂ =>
    ⟨tensor_liouville_prop_lem_36 q hC linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 hl hK hD V v₁, tensor_liouville_eq_lem_794 r hC h0 (by omega) (by omega) hl hK hD V v₂⟩⟩
  calc 8 * n + 8 + IsMvpolyPolyTotDegEqZeroPred2 * n ≤ (16 + IsMvpolyPolyTotDegEqZeroPred2) * n := by rw [add_mul]; omega
    _ ≤ K * n := Nat.mul_le_mul_right _ linear_recurrence_eq_lem_844

private lemma tensor_liouville_le_of_abs_lem {mvpolyPolyDef_780 : Val} {D i₀ a₁ a₂ A : ℕ} (m : ℕ) (hV : mvpolyPolyDef_780.ConvexMeasureSitesNs2 D 0 i₀)
    {φ₁ : (Fin a₁ → F) → SignType × ℤ} {φ₂ : (Fin a₂ → F) → SignType × ℤ} (hA : a₁ + a₂ ≤ A)
    (h₁ : ∀ v, |(φ₁ v).2| ≤ D) (h₂ : ∀ v, |(φ₂ v).2| ≤ D) :
    ∃ V : Val, V.ConvexMeasureSitesNs2 D 0 (i₀ + m) ∧ V.a = mvpolyPolyDef_780.a + A ∧ card V.IsPolynomialRingsExistsPred124 ≤ card mvpolyPolyDef_780.IsPolynomialRingsExistsPred124 + 2 * m ∧ mvpolyPolyDef_780.Le V ∧
      ∀ j, i₀ ≤ j → j < i₀ + m → V.ConvexMeasureNs74 j φ₁ ∧ V.ConvexMeasureNs74 j φ₂ := by
  let pad : Val := ⟨A - (a₁ + a₂), Empty, nofun, nofun⟩
  let new : Val := ((Val.tensorLiouvilleDef_152 i₀ m φ₁).core_arithmetic_prop_lem_8 (Val.tensorLiouvilleDef_152 i₀ m φ₂)).core_arithmetic_prop_lem_8 pad
  refine ⟨mvpolyPolyDef_780.core_arithmetic_prop_lem_8 new, ?_, ?_, ?_, Val.tensor_liouville_eq_lem_58, fun j l r => ⟨?_, ?_⟩⟩
  · exact (hV.mono le_rfl le_rfl (Nat.le_add_right ..)).core_arithmetic_prop_lem_8
      (((Val.tensor_liouville_eq_of_abs_lem h₁ zero_le le_rfl).core_arithmetic_prop_lem_8 (Val.tensor_liouville_eq_of_abs_lem h₂ zero_le le_rfl)).core_arithmetic_prop_lem_8 fun t => t.elim)
  · show mvpolyPolyDef_780.a + (a₁ + a₂ + (A - (a₁ + a₂))) = mvpolyPolyDef_780.a + A
    omega
  · show card (mvpolyPolyDef_780.IsPolynomialRingsExistsPred124 ⊕ (Fin m ⊕ Fin m) ⊕ Empty) ≤ _
    simp [two_mul]
  · exact (((Val.abs_le_lem_316 l r).mono Val.tensor_liouville_eq_lem_58).mono Val.tensor_liouville_eq_lem_58).mono Val.tensor_liouville_eq_lem_388
  · exact (((Val.abs_le_lem_316 l r).mono Val.tensor_liouville_eq_lem_388).mono Val.tensor_liouville_eq_lem_58).mono Val.tensor_liouville_eq_lem_388

private lemma inj_ne_zero_lem_4 {A : Type} [Fintype A] {coreArithmeticDef_352 : ℕ} (h : card A < 2 ^ coreArithmeticDef_352) :
    ∃ cd : A → Fin coreArithmeticDef_352 → F, cd.Injective ∧ ∀ k, cd k ≠ 0 := by
  obtain ⟨c, hc⟩ := core_arithmetic_eq_zero_lem_402 (A := A) (K := Fin coreArithmeticDef_352) (by simpa using h)
  exact ⟨fun k => c (some k), c.injective.comp (Option.some_injective _),
    fun k e => Option.some_ne_none k (c.injective (e.trans hc.symm))⟩

private lemma tensor_liouville_prop_lem_152 {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] {fl : G → Equiv.Perm H}
    {β ld a e K n₀ : ℕ} (hK : 1 ≤ K) (hT : CoreArithmeticNs3194 fl β ld K n₀) (hc : Core a e fl β ld) : CoreArithmeticNs172 a e K n₀ := by
  intro mvpolyPolyDef_780 D i₀ l I C C' n M γ coreArithmeticDef_352 hV hI hα hC hC' hn hl h_ideal_norm_ideal_ne_zero_hyp_6 hD hγ hγ' hM abs_eq_lem_1206
  obtain ⟨a₁, a₂, φ₁, φ₂, hA, b₁, b₂, h_step_hyp_26610⟩ := hT D l C C' n hC hC' hn hl h_ideal_norm_ideal_ne_zero_hyp_6 hD
  obtain ⟨V, ok, arity, tensor_liouville_prop_lem_72, le, convex_measure_prop_lem_1812⟩ := tensor_liouville_le_of_abs_lem (e * I) hV hA b₁ b₂
  have n1 : 1 ≤ n := Nat.pos_of_dvd_of_pos hl (by positivity)
  have CoreArithmeticNs646 : 0 < D := (Nat.mul_pos (Nat.mul_pos hK (by omega)) n1).trans_le hD
  have hs : 2 ^ l ≤ K * 2 ^ l * matrixLinearDef_900 (2 ^ l) :=
    (Nat.le_mul_of_pos_left _ hK).trans (Nat.le_mul_of_pos_right _ (tensor_liouville_le_lem_110 _))
  obtain ⟨𝓜, kinds, args, h_step_hyp_18432, convexMeasureDef_460⟩ := hc mvpolyPolyDef_780 V D i₀ l _ I (tensorLiouvilleDef_166 K C C' l) CoreArithmeticNs646 le hV hs hI hα
    fun j l r => h_step_hyp_26610 V j (convex_measure_prop_lem_1812 j l r).1 (convex_measure_prop_lem_1812 j l r).2
  obtain ⟨cd, inj, nz⟩ := inj_ne_zero_lem_4 (kinds.trans_lt abs_eq_lem_1206)
  have em : ∀ k, 𝓜.ArtinGaloisNs1916 k ↪ Fin (mvpolyPolyDef_780.a + a + 1) := fun k =>
    (Function.Embedding.nonempty_of_card_le (by simpa using (args k).trans (Nat.le_succ _))).some
  refine ⟨V, IsSumProdLePred2 em cd (a * I + 1) M γ, ok, arity, tensor_liouville_prop_lem_72, core_arithmetic_le_lem_2226 em cd nz, core_arithmetic_le_of_inj_lem em cd inj (fun k x => ?_) hM,
    fun q h1 h2 h3 h4 => core_arithmetic_prop_lem_2556 em cd h_step_hyp_18432 hM hγ h1 (by omega) h3 h4 ?_ hs, ?_⟩
  · exact ⟨TensorLiouvilleNs122.abs_le_lem_2132 (h_step_hyp_18432 k) ok fun p => x p.1 p.2, TensorLiouvilleNs122.tensor_liouville_eq_lem (h_step_hyp_18432 k) ok fun p => x p.1 p.2⟩
  · exact (Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.le_mul_of_pos_right _ hγ).trans h1)
  intro T' T y n₁ σ₁ ε Pl _ P convexMeasureDef_660 core_arithmetic_le_lem_1694 hPl hn₁ hT' hσ h_eq_hyp_7458 hi flat exp_eventually_lem_18 convex_measure_eq_zero_lem_160 h_step_hyp_50670 finrank_le_of_submodule_coeff_lem f hf
  refine core_arithmetic_prop_of_inj_lem_46 em inj nz (convexMeasureDef_460 T' T y n₁ σ₁ ε Pl P core_arithmetic_le_lem_1694 hPl hn₁ hT' hσ h_eq_hyp_7458 hi flat (le_trans ?_ exp_eventually_lem_18) convex_measure_eq_zero_lem_160 f hf)
    rfl hγ hγ' hM convexMeasureDef_660 (by simpa using h_step_hyp_50670) finrank_le_of_submodule_coeff_lem
  have : 2 ^ l + 2 * (K * 2 ^ l * matrixLinearDef_900 (2 ^ l)) + (tensorLiouvilleDef_166 K C C' l).m + 3 ≤ 4 * (K * 2 ^ l * matrixLinearDef_900 (2 ^ l)) + 3 := by
    simp only [tensorLiouvilleDef_166]; omega
  gcongr

theorem artinGaloisDef_40 (h₁ : SubexponentialPlaquetteApprox) (h₂ : LinearCapacityExpanderRouting) : ∃ a e K n₀, 1 ≤ a ∧ 1 ≤ e ∧ 1 ≤ K ∧ CoreArithmeticNs172 a e K n₀ := by
  obtain ⟨K₀, sum_prod_eq_lem_106⟩ := tensor_liouville_exists_lem_82 h₂
  obtain ⟨ν, k₀, h_step_hyp_39464⟩ := matrix_linear_prop_of_matrix_lem (combinatorics_graph_le_lem_1572 core_arithmetic_eq_lem_23394) K₀
  obtain ⟨k, hk, d, g, β, ld, d0, hd, h_ne_zero_hyp_1158, h_diff_hyp_84, norm_sum_eq_lem_28, b, IsMvpolyPolyTotDegEqZeroPred2, h_step_hyp_40742, hr⟩ := sum_prod_eq_lem_106 ν k₀
  obtain ⟨a, e, a1, e1, hc⟩ := h_step_hyp_39464 k hk (Fin d) (fun i => Equiv.addRight (g i)) β ld (by simpa using d0)
    (by simpa using hd) h_ne_zero_hyp_1158 (by simpa using h_diff_hyp_84)
  obtain ⟨K, n₀, K1, hT⟩ := matrix_le_of_card_lem_2 h₁ h_step_hyp_40742 hr
  exact ⟨a, e, K, n₀, a1, e1, K1, tensor_liouville_prop_lem_152 K1 hT hc⟩

end
end PlacedTensorLiouville.PlaquetteModels
