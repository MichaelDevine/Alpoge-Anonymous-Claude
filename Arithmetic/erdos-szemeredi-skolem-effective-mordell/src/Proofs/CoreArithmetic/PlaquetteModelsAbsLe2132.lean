module

public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmetic2562
public import Proofs.TensorLiouville.PlaquetteModelsTensorLiouvilleEq
import Proofs.CoreArithmetic.PlaquetteModelsTensorLiouville2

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
variable [V : Val]
variable {ι κ I : Type} {s s' α α' T D lo hi x : ℕ}

lemma CoreArithmeticNs638.abs_le_lem_2132 (f : CoreArithmeticNs638) (hV : V.ConvexMeasureSitesNs2 D lo hi) (v) : norm_integral_eq_of_measurable_lem D (f.ev v) ≤ 2 := by
  rcases f with f | c
  · exact (TensorLiouvilleNs178.coe _).abs_le_lem_2132.trans one_le_two
  · simp only [CoreArithmeticNs638.ev, Sum.elim_inr]
    split_ifs
    exacts [abs_le_lem_1234 ((hV _).2.2 _), by simp]
lemma CoreArithmeticNs638.tensor_liouville_eq_lem (f : CoreArithmeticNs638) (hV : V.ConvexMeasureSitesNs2 D lo hi) (v) : WittSubspaceNs1200 lo hi (f.ev v) := by
  rcases f with f | c
  · exact (TensorLiouvilleNs178.coe _).tensor_liouville_eq_lem
  · simp only [CoreArithmeticNs638.ev, Sum.elim_inr]
    split_ifs
    exacts [supp_le_lem_18 _ (hV _).1 (hV _).2.1, TensorLiouvilleNs178.mvpoly_poly_eq_lem.tensor_liouville_eq_lem]

lemma TensorLiouvilleNs122.abs_le_lem_2132 {Φ : (ι → F) → ConvexMeasureNs1494} (h : TensorLiouvilleNs122 s Φ) (hV : V.ConvexMeasureSitesNs2 D lo hi) (x) : norm_integral_eq_of_measurable_lem D (Φ x) ≤ 2 ^ (2 * s) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  have term : ∀ a : A → F, norm_integral_eq_of_measurable_lem D (∏ c, (rel c).ev fun t => Sum.elim x a (arg c t)) ≤ 2 ^ s := fun a =>
    calc _ ≤ _ := abs_prod_le_lem_24 ..
      _ ≤ ∏ _c : C, (2 : ℝ) := prod_le_prod₀ (fun _ _ => convex_measure_eq_zero_lem_728 ..) fun c _ => (rel c).abs_le_lem_2132 hV _
      _ ≤ 2 ^ s := by rw [prod_const, card_univ]; exact pow_le_pow_right₀ one_le_two h2
  rw [h3]
  calc _ ≤ _ := sum_prod_le_lem_34 ..
    _ ≤ ∑ _a : A → F, (2 : ℝ) ^ s := sum_le_sum fun a _ => term a
    _ = 2 ^ card A * 2 ^ s := by simp
    _ ≤ 2 ^ s * 2 ^ s := by gcongr; exact one_le_two
    _ = _ := by rw [← pow_add, two_mul]
lemma TensorLiouvilleNs122.tensor_liouville_eq_lem {Φ : (ι → F) → ConvexMeasureNs1494} (h : TensorLiouvilleNs122 s Φ) (hV : V.ConvexMeasureSitesNs2 D lo hi) (x) : WittSubspaceNs1200 lo hi (Φ x) := by
  obtain ⟨A, C, _, _, arg, rel, -, -, h3⟩ := h
  rw [h3]
  exact WittSubspaceNs1200.core_arithmetic_prop_lem_8 fun a _ => WittSubspaceNs1200.sum_prod_mem_of_mvpoly_poly_lem fun c _ => (rel c).tensor_liouville_eq_lem hV _
omit V in
lemma Val.core_arithmetic_eq_lem_2432 : Val.witt_subspace_exists_lem_2.ConvexMeasureSitesNs2 D lo hi := fun t => t.elim

lemma core_arithmetic_eq_lem_22002 [Nonempty ι] {J : Type} [Fintype J] {w : ℕ} {a : (ι → F) → J → F} {o : (ι → F) → Fin w → F}
    (ha : ∀ j, LinearRecurrenceNs152 (a · j)) (ho : ∀ i, LinearRecurrenceNs152 (o · i)) :
    TensorLiouvilleNs122 (1000 * (card J + w + 1)) fun x => propIndicator (matrixDef_726 (o x) = wt (a x)) :=
  tensor_liouville_eq_lem_548 (PolynomialRingsNs10.count_2 ha ho) (by omega)
lemma sum_eq_lem_1834 [Nonempty ι] {J : Type} [Fintype J] {v w : ℕ} {a : (ι → F) → J → Fin v → F}
    {o : (ι → F) → Fin w → F} (ha : ∀ j i, LinearRecurrenceNs152 (a · j i)) (ho : ∀ i, LinearRecurrenceNs152 (o · i)) :
    TensorLiouvilleNs122 (1000 * (card J * (v + 1) + w + 1)) fun x => propIndicator (matrixDef_726 (o x) = ∑ j, matrixDef_726 (a x j)) :=
  tensor_liouville_eq_lem_548 (PolynomialRingsNs10.sum_eq_lem_2498 ha ho) (by omega)
lemma sum_le_lem_810 {J : Type} [Fintype J] {a : (ι → F) → J → F} (ha : ∀ j, LinearRecurrenceNs152 (a · j)) (σ : ℕ)
    (matrix_eq_zero_lem_168 : card J ≤ 2 ^ T) : TensorLiouvilleNs180 (10 ^ 5 * (card J + (T + 1) ^ 2)) fun x : BitHypercube T → ι → F =>
      propIndicator (∑ g, wt (a (x g)) ≤ σ) := matrixMatrixDef_14.mono (PolynomialRingsNs10.sum_le_lem_506 ha σ matrix_eq_zero_lem_168) (by omega)
lemma core_arithmetic_lt_lem_348 [Nonempty ι] {n w : ℕ} {a : (ι → F) → Fin w → F} {o : (ι → F) → Fin n → F} (ha : ∀ i, LinearRecurrenceNs152 (a · i))
    (ho : ∀ i, LinearRecurrenceNs152 (o · i)) : TensorLiouvilleNs122 (1000 * (n + w + 1)) fun x => propIndicator (∀ j, o x j = propIndicator (j.1 < matrixDef_726 (a x))) :=
  tensor_liouville_eq_lem_548 (PolynomialRingsNs10.core_arithmetic_lt_lem_242 ha ho) (by omega)

namespace CoreArithmeticNs1730
variable {Φ Ψ : I → (BitHypercube T → ι → F) → ConvexMeasureNs1494}
lemma convexMeasureDef_16 {Θ : (BitHypercube T → ι → F) → ConvexMeasureNs1494} (h : TensorLiouvilleNs180 s Θ) : CoreArithmeticNs1730 s 0 fun _ : I => Θ :=
  ⟨Empty, inferInstance, _, 0, by simp, matrixMatrixDef_14.comp (f := fun x i => x (.inr i)) h fun _ => .polynomialRingsDef_42 _, fun _ _ => rfl⟩
lemma core_arithmetic_eq_lem_236 {f : (ι → F) → ConvexMeasureNs1494} (h : TensorLiouvilleNs122 s f) : CoreArithmeticNs1730 s 0 fun (_ : I) (x : BitHypercube T → ι → F) => ∏ g, f (x g) := convexMeasureDef_16 (matrixMatrixDef_14.loc h)
lemma mono (h : CoreArithmeticNs1730 s α Φ) (a : s ≤ s') (b : α ≤ α') (e : ∀ i x, Φ i x = Ψ i x) : CoreArithmeticNs1730 s' α' Ψ :=
  let ⟨D, i, Θ, d, p, q, r⟩ := h
  ⟨D, i, Θ, d, p.trans b, matrixMatrixDef_14.mono q a, fun i x => (r i x).trans (e i x)⟩
lemma lin_indep_exists_lem {I' : Type} (h : CoreArithmeticNs1730 s α Φ) (r : I' → I) : CoreArithmeticNs1730 s α fun i => Φ (r i) :=
  let ⟨D, i, Θ, d, p, q, e⟩ := h
  ⟨D, i, Θ, fun i => d (r i), p, q, fun i => e (r i)⟩
lemma comp (h : CoreArithmeticNs1730 s α Φ) (f : (κ → F) → ι → F) (hf : ∀ i, LinearRecurrenceNs152 (f · i)) :
    CoreArithmeticNs1730 s α fun i x => Φ i fun g => f (x g) :=
  let ⟨D, i, _, d, p, q, r⟩ := h
  ⟨D, i, _, d, p, matrixMatrixDef_14.comp (f := fun x => Sum.elim (fun i => x (.inl i)) (f fun i => x (.inr i))) q
    (by rintro (i | i); exacts [.polynomialRingsDef_42 _, (hf i).core_arithmetic_eq_lem_22754 _]), fun _ _ => by exact r _ _⟩
lemma core_arithmetic_eq_lem_22754 (h : CoreArithmeticNs1730 s α Φ) (r : ι → κ) : CoreArithmeticNs1730 s α fun i x => Φ i fun g j => x g (r j) := h.comp _ fun _ => .polynomialRingsDef_42 _
lemma mul (h : CoreArithmeticNs1730 s α Φ) (h' : CoreArithmeticNs1730 s' α' Ψ) : CoreArithmeticNs1730 (s + s') (α + α') fun i x => Φ i x * Ψ i x :=
  let ⟨D, _, _, d, p, q, r⟩ := h
  let ⟨D', _, _, d', p', q', r'⟩ := h'
  ⟨D ⊕ D', inferInstance, _, fun i g => Sum.elim (d i g) (d' i g), by simp; omega, matrixMatrixDef_14.mul
    (matrixMatrixDef_14.comp (f := fun x => Sum.elim (fun i => x (.inl (.inl i))) fun i => x (.inr i)) q
      (by rintro (_ | _) <;> exact .polynomialRingsDef_42 _))
    (matrixMatrixDef_14.comp (f := fun x => Sum.elim (fun i => x (.inl (.inr i))) fun i => x (.inr i)) q'
      (by rintro (_ | _) <;> exact .polynomialRingsDef_42 _)),
    fun i x => by exact congrArg₂ (· * ·) (r i x) (r' i x)⟩
lemma sum_prod_mem_of_mvpoly_poly_lem {J : Type} [Fintype J] {Φ : J → I → (BitHypercube T → ι → F) → ConvexMeasureNs1494} (h : ∀ j, CoreArithmeticNs1730 s α (Φ j)) :
    CoreArithmeticNs1730 (card J * s) (card J * α) fun i x => ∏ j, Φ j i x := by
  have key : ∀ S : Finset J, CoreArithmeticNs1730 (#S * s) (#S * α) fun i x => ∏ j ∈ S, Φ j i x := fun S => by
    induction S using Finset.induction_on with
    | empty => exact (core_arithmetic_eq_lem_236 (s := 0) tensor_liouville_eq_lem_76).mono (by simp) (by simp) fun _ _ => by simp
    | insert j S hj ih =>
      exact ((h j).mul ih).mono (by rw [card_insert_of_notMem hj]; linarith)
        (by rw [card_insert_of_notMem hj]; linarith) fun _ _ => by rw [prod_insert hj]
  exact key univ
lemma core_arithmetic_prop_lem_8 [Fintype κ] {Φ : I → (BitHypercube T → ι ⊕ κ → F) → ConvexMeasureNs1494} (h : CoreArithmeticNs1730 s α Φ) :
    CoreArithmeticNs1730 (card κ + s) α fun i x => ∑ b : BitHypercube T → κ → F, Φ i fun g => Sum.elim (x g) (b g) :=
  let ⟨D, i, _, d, p, q, r⟩ := h
  ⟨D, i, _, d, p, matrixMatrixDef_14.sum (matrixMatrixDef_14.comp (f := fun x => Sum.elim (fun i => x (.inl (.inl i))) (Sum.elim
    (fun i => x (.inl (.inr i))) fun i => x (.inr i))) q (by rintro (_ | _ | _) <;> exact .polynomialRingsDef_42 _)),
    fun _ _ => sum_congr rfl fun _ _ => by exact r _ _⟩
lemma core_arithmetic_eq_lem_13896 [Fintype κ] {Φ : I → (BitHypercube T → ι ⊕ κ → F) → ConvexMeasureNs1494} (h : CoreArithmeticNs1730 s α Φ) (c : I → BitHypercube T → κ → F) :
    CoreArithmeticNs1730 s (α + card κ) fun i x => Φ i fun g => Sum.elim (x g) (c i g) :=
  let ⟨D, _, _, d, p, q, r⟩ := h
  ⟨D ⊕ κ, inferInstance, _, fun i g => Sum.elim (d i g) (c i g), by simpa,
    matrixMatrixDef_14.comp (f := fun x => Sum.elim (fun i => x (.inl (.inl i)))
      (Sum.elim (fun i => x (.inr i)) fun i => x (.inl (.inr i)))) q (by rintro (_ | _ | _) <;> exact .polynomialRingsDef_42 _),
    fun _ _ => by exact r _ _⟩
omit V in
lemma lift' {V V' : Val} (h : V.Le V') (H : @CoreArithmeticNs1730 V _ _ _ s α Φ) : @CoreArithmeticNs1730 V' _ _ _ s α Φ :=
  let ⟨D, i, Θ, d, p, q, r⟩ := H
  ⟨D, i, Θ, d, p, @TensorLiouvilleNs180.lift' V _ _ _ V V' h Θ q, r⟩
lemma polynomialRingsDef_20 [Fintype κ] (MatrixLinearNs2180 : 10 ^ 8 ≤ T) {f : I → (BitHypercube T × κ → F) → ConvexMeasureNs1494} (h : ∀ i, IsTensorLiouvilleEqPred58 (x * 2 ^ T) (f i))
    (h1 : card κ < x) (h2 : x ≤ 2 ^ T) :
    CoreArithmeticNs1730 (x * T ^ 4) (x * T ^ 2) fun i (y : BitHypercube T → κ → F) => f i fun p => y p.1 p.2 := by
  obtain ⟨D, i, Θ, a, b, c⟩ := tensor_liouville_eq_lem_754 κ T x (T + 2)
    (by have := @Nat.lt_two_pow_self T; rw [pow_add]; omega) (by omega)
  choose d hd using fun i => c (f i) (h i)
  refine ⟨D, i, Θ, d, a.trans ?_, matrixMatrixDef_14.mono b ?_, hd⟩
  · calc _ ≤ 100 * (2 * x) * (3 * T) := by gcongr <;> omega
      _ ≤ _ := by linarith [Nat.zero_le (x * T), Nat.mul_le_mul_left (x * T) MatrixLinearNs2180]
  · calc _ ≤ 10 ^ 6 * (2 * x) * (3 * T) ^ 3 := by gcongr <;> omega
      _ ≤ _ := by linarith [Nat.zero_le (x * T ^ 3), Nat.mul_le_mul_left (x * T ^ 3) MatrixLinearNs2180]
lemma polynomial_rings_eq_lem_74 [Fintype κ] (MatrixLinearNs2180 : 10 ^ 8 ≤ T) {μ : Type} [Fintype μ] {Φ : I → (BitHypercube T → ι ⊕ κ → F) → ConvexMeasureNs1494} (H : CoreArithmeticNs1730 s α Φ)
    (r : μ → ι) (G : I → (BitHypercube T × μ → F) → BitHypercube T × κ → F) (h : ∀ i, CoreArithmeticNs2252 (x * 2 ^ T) (G i))
    (h1 : card μ + card κ < x) (h2 : x ≤ 2 ^ T) : CoreArithmeticNs1730 (x + (x * T ^ 4 + s)) (x * T ^ 2 + α)
      fun i y => Φ i fun g => Sum.elim (y g) fun k => G i (fun p => y p.1 (r p.2)) (g, k) :=
  (((polynomialRingsDef_20 MatrixLinearNs2180 (fun i => @tensor_liouville_eq_lem_614 Val.witt_subspace_exists_lem_2 _ _ _ _ (h i) (Equiv.prodSumDistrib _ μ κ).symm) (by simpa) h2).core_arithmetic_eq_lem_22754
    (Sum.map r id)).mul H).core_arithmetic_prop_lem_8.mono (by omega) le_rfl fun i y =>
    (sum_congr rfl fun b _ => congrArg (· * _) (core_arithmetic_eq_lem_7614 (by simp [funext_iff]))).trans
      (sum_exists_lem_338 (fun g k => G i (fun p => y p.1 (r p.2)) (g, k)) _)
end CoreArithmeticNs1730

end
end PlacedTensorLiouville.PlaquetteModels
