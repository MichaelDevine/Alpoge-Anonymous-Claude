module

public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmetic2562Part2
public import Proofs.TensorLiouville.PlaquetteModelsTensorLiouvilleEqPart2
import Proofs.CoreArithmetic.PlaquetteModelsTensorLiouville2Part2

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
  rcases f with f | c <;> simp only [CoreArithmeticNs638.ev, Sum.elim_inl, Sum.elim_inr]
  · exact (TensorLiouvilleNs178.coe _).abs_le_lem_2132.trans one_le_two
  · split_ifs
    exacts [abs_le_lem_1234 ((hV c.1).2.2 _), by norm_num]
lemma CoreArithmeticNs638.tensor_liouville_eq_lem (f : CoreArithmeticNs638) (hV : V.ConvexMeasureSitesNs2 D lo hi) (v) : WittSubspaceNs1200 lo hi (f.ev v) := by
  rcases f with f | c <;> simp only [CoreArithmeticNs638.ev, Sum.elim_inl, Sum.elim_inr]
  · exact (TensorLiouvilleNs178.coe _).tensor_liouville_eq_lem
  · split_ifs
    exacts [supp_le_lem_18 _ (hV c.1).1 (hV c.1).2.1, TensorLiouvilleNs178.mvpoly_poly_eq_lem.tensor_liouville_eq_lem]

lemma TensorLiouvilleNs122.abs_le_lem_2132 {Φ : (ι → F) → ConvexMeasureNs1494} (h : TensorLiouvilleNs122 s Φ) (hV : V.ConvexMeasureSitesNs2 D lo hi) (x) :
    norm_integral_eq_of_measurable_lem D (Φ x) ≤ 2 ^ (2 * s) := by
  obtain ⟨A, C, _, _, arg, rel, hA, hC, e⟩ := h
  rw [e]
  calc _ ≤ ∑ _a : A → F, ∏ _c : C, (2 : ℝ) := (sum_prod_le_lem_34 _ _).trans <| sum_le_sum fun a _ =>
        (abs_prod_le_lem_24 _ _).trans <|
          prod_le_prod₀ (fun c _ => convex_measure_eq_zero_lem_728 _ _) fun c _ => (rel c).abs_le_lem_2132 hV _
    _ = 2 ^ (card A + card C) := by simp [Fintype.card_fun, ZMod.card, pow_add]
    _ ≤ 2 ^ (2 * s) := pow_le_pow_right₀ one_le_two (by omega)
lemma TensorLiouvilleNs122.tensor_liouville_eq_lem {Φ : (ι → F) → ConvexMeasureNs1494} (h : TensorLiouvilleNs122 s Φ) (hV : V.ConvexMeasureSitesNs2 D lo hi) (x) : WittSubspaceNs1200 lo hi (Φ x) := by
  obtain ⟨A, C, _, _, arg, rel, -, -, e⟩ := h
  rw [e]
  exact WittSubspaceNs1200.core_arithmetic_prop_lem_8 fun a _ => WittSubspaceNs1200.sum_prod_mem_of_mvpoly_poly_lem fun c _ => (rel c).tensor_liouville_eq_lem hV _
omit V in
lemma Val.core_arithmetic_eq_lem_2432 : Val.witt_subspace_exists_lem_2.ConvexMeasureSitesNs2 D lo hi :=
  fun t => t.elim

lemma core_arithmetic_eq_lem_22002 [Nonempty ι] {J : Type} [Fintype J] {w : ℕ} {a : (ι → F) → J → F}
    {o : (ι → F) → Fin w → F}
    (ha : ∀ j, LinearRecurrenceNs152 (a · j)) (ho : ∀ i, LinearRecurrenceNs152 (o · i)) :
    TensorLiouvilleNs122 (1000 * (card J + w + 1)) fun x => propIndicator (matrixDef_726 (o x) = wt (a x)) :=
  tensor_liouville_eq_lem_548 (PolynomialRingsNs10.count_2 ha ho) (by omega)
lemma sum_eq_lem_1834 [Nonempty ι] {J : Type} [Fintype J] {v w : ℕ} {a : (ι → F) → J → Fin v → F}
    {o : (ι → F) → Fin w → F} (ha : ∀ j i, LinearRecurrenceNs152 (a · j i)) (ho : ∀ i, LinearRecurrenceNs152 (o · i)) :
    TensorLiouvilleNs122 (1000 * (card J * (v + 1) + w + 1)) fun x => propIndicator (matrixDef_726 (o x) = ∑ j, matrixDef_726 (a x j)) :=
  tensor_liouville_eq_lem_548 (PolynomialRingsNs10.sum_eq_lem_2498 ha ho) (by generalize card J * (v + 1) = m; omega)
lemma sum_le_lem_810 {J : Type} [Fintype J] {a : (ι → F) → J → F} (ha : ∀ j, LinearRecurrenceNs152 (a · j)) (σ : ℕ)
    (matrix_eq_zero_lem_168 : card J ≤ 2 ^ T) : TensorLiouvilleNs180 (10 ^ 5 * (card J + (T + 1) ^ 2)) fun x : BitHypercube T → ι → F =>
      propIndicator (∑ g, wt (a (x g)) ≤ σ) :=
  tensor_liouville_eq_lem_310 (PolynomialRingsNs10.sum_le_lem_506 ha σ matrix_eq_zero_lem_168) (by generalize card J + (T + 1) ^ 2 = m; omega) fun _ => rfl
lemma core_arithmetic_lt_lem_348 [Nonempty ι] {n w : ℕ} {a : (ι → F) → Fin w → F} {o : (ι → F) → Fin n → F}
    (ha : ∀ i, LinearRecurrenceNs152 (a · i)) (ho : ∀ i, LinearRecurrenceNs152 (o · i)) :
    TensorLiouvilleNs122 (1000 * (n + w + 1)) fun x => propIndicator (∀ j, o x j = propIndicator (j.1 < matrixDef_726 (a x))) :=
  tensor_liouville_eq_lem_548 (PolynomialRingsNs10.core_arithmetic_lt_lem_242 ha ho) (by omega)

namespace CoreArithmeticNs1730
variable {Φ Ψ : I → (BitHypercube T → ι → F) → ConvexMeasureNs1494}
lemma convexMeasureDef_16 {Θ : (BitHypercube T → ι → F) → ConvexMeasureNs1494} (h : TensorLiouvilleNs180 s Θ) : CoreArithmeticNs1730 s 0 fun _ : I => Θ :=
  ⟨Empty, inferInstance, _, fun _ _ => Empty.elim, by simp,
    tensor_liouville_eq_lem_668 (f := (· ∘ Sum.inr)) h fun i => LinearRecurrenceNs152.polynomialRingsDef_42 (Sum.inr i), fun _ _ => rfl⟩
lemma core_arithmetic_eq_lem_236 {f : (ι → F) → ConvexMeasureNs1494} (h : TensorLiouvilleNs122 s f) :
    CoreArithmeticNs1730 s 0 fun (_ : I) (x : BitHypercube T → ι → F) => ∏ g, f (x g) :=
  convexMeasureDef_16 (tensor_liouville_eq_lem_310 (prod_eq_lem_326 (tensor_liouville_eq_lem_614 h fun i => ((0 : BitHypercube T), i))) le_rfl fun x => by simp)
lemma mono (h : CoreArithmeticNs1730 s α Φ) (a : s ≤ s') (b : α ≤ α') (e : ∀ i x, Φ i x = Ψ i x) : CoreArithmeticNs1730 s' α' Ψ := by
  obtain ⟨D, _, Θ, d, hD, hΘ, r⟩ := h
  exact ⟨D, _, Θ, d, hD.trans b, tensor_liouville_eq_lem_310 hΘ a fun _ => rfl, fun i x => Eq.trans (r i x) (e i x)⟩
lemma lin_indep_exists_lem {I' : Type} (h : CoreArithmeticNs1730 s α Φ) (r : I' → I) : CoreArithmeticNs1730 s α fun i => Φ (r i) := by
  obtain ⟨D, _, Θ, d, hD, hΘ, e⟩ := h
  exact ⟨D, _, Θ, fun i => d (r i), hD, hΘ, fun i => e (r i)⟩
lemma comp (h : CoreArithmeticNs1730 s α Φ) (f : (κ → F) → ι → F) (hf : ∀ i, LinearRecurrenceNs152 (f · i)) :
    CoreArithmeticNs1730 s α fun i x => Φ i fun g => f (x g) := by
  obtain ⟨D, _, Θ, d, hD, hΘ, r⟩ := h
  refine ⟨D, _, _, d, hD, tensor_liouville_eq_lem_668 (f := fun z => Sum.elim (z ∘ Sum.inl) (f (z ∘ Sum.inr))) hΘ ?_,
    fun i x => r _ _⟩
  rintro (c | i)
  exacts [LinearRecurrenceNs152.polynomialRingsDef_42 (Sum.inl c), (hf i).core_arithmetic_eq_lem_22754 Sum.inr]
lemma core_arithmetic_eq_lem_22754 (h : CoreArithmeticNs1730 s α Φ) (r : ι → κ) : CoreArithmeticNs1730 s α fun i x => Φ i fun g j => x g (r j) :=
  h.comp (fun z j => z (r j)) fun j => LinearRecurrenceNs152.polynomialRingsDef_42 (r j)
lemma mul (h : CoreArithmeticNs1730 s α Φ) (h' : CoreArithmeticNs1730 s' α' Ψ) : CoreArithmeticNs1730 (s + s') (α + α') fun i x => Φ i x * Ψ i x := by
  obtain ⟨D, _, Θ, d, hD, hΘ, r⟩ := h
  obtain ⟨D', _, witt_fld, d', hD', h_ne_zero_hyp_1552, r'⟩ := h'
  refine ⟨D ⊕ D', _, _, fun i g => Sum.elim (d i g) (d' i g), by rw [Fintype.card_sum]; omega,
    matrix_eq_lem_692 (tensor_liouville_eq_lem_668 (f := fun z => Sum.elim (z ∘ Sum.inl ∘ Sum.inl) (z ∘ Sum.inr)) hΘ ?_)
      (tensor_liouville_eq_lem_668 (f := fun z => Sum.elim (z ∘ Sum.inl ∘ Sum.inr) (z ∘ Sum.inr)) h_ne_zero_hyp_1552 ?_),
    fun i x => congrArg₂ (· * ·) (r i x) (r' i x)⟩
  all_goals rintro (c | j) <;> exact LinearRecurrenceNs152.polynomialRingsDef_42 _
lemma sum_prod_mem_of_mvpoly_poly_lem {J : Type} [Fintype J] {Φ : J → I → (BitHypercube T → ι → F) → ConvexMeasureNs1494} (h : ∀ j, CoreArithmeticNs1730 s α (Φ j)) :
    CoreArithmeticNs1730 (card J * s) (card J * α) fun i x => ∏ j, Φ j i x := by
  have key (S : Finset J) : CoreArithmeticNs1730 (#S * s) (#S * α) fun i x => ∏ j ∈ S, Φ j i x := by
    induction S using Finset.induction_on with
    | empty => exact (core_arithmetic_eq_lem_236 (tensor_liouville_eq_lem_76 (s := 0))).mono (by simp) (by simp) fun _ _ => by simp
    | @insert a S ha ih =>
      exact ((h a).mul ih).mono (by simp [ha, add_mul, add_comm]) (by simp [ha, add_mul, add_comm])
        fun i x => (prod_insert (f := (Φ · i x)) ha).symm
  simpa using key univ
lemma core_arithmetic_prop_lem_8 [Fintype κ] {Φ : I → (BitHypercube T → ι ⊕ κ → F) → ConvexMeasureNs1494} (h : CoreArithmeticNs1730 s α Φ) :
    CoreArithmeticNs1730 (card κ + s) α fun i x => ∑ b : BitHypercube T → κ → F, Φ i fun g => Sum.elim (x g) (b g) := by
  obtain ⟨D, _, Θ, d, hD, hΘ, r⟩ := h
  refine ⟨D, _, _, d, hD, tensor_liouville_eq_of_sum_lem_2 (tensor_liouville_eq_lem_668 (f := fun z =>
    Sum.elim (z ∘ Sum.inl ∘ Sum.inl) (Sum.elim (z ∘ Sum.inl ∘ Sum.inr) (z ∘ Sum.inr))) hΘ ?_),
    fun i x => sum_congr rfl fun b _ => r i _⟩
  rintro (c | i | k) <;> exact LinearRecurrenceNs152.polynomialRingsDef_42 _
lemma core_arithmetic_eq_lem_13896 [Fintype κ] {Φ : I → (BitHypercube T → ι ⊕ κ → F) → ConvexMeasureNs1494} (h : CoreArithmeticNs1730 s α Φ) (c : I → BitHypercube T → κ → F) :
    CoreArithmeticNs1730 s (α + card κ) fun i x => Φ i fun g => Sum.elim (x g) (c i g) := by
  obtain ⟨D, _, Θ, d, hD, hΘ, r⟩ := h
  refine ⟨D ⊕ κ, _, _, fun i g => Sum.elim (d i g) (c i g), by rw [Fintype.card_sum]; omega,
    tensor_liouville_eq_lem_668 (f := fun z =>
      Sum.elim (z ∘ Sum.inl ∘ Sum.inl) (Sum.elim (z ∘ Sum.inr) (z ∘ Sum.inl ∘ Sum.inr))) hΘ ?_,
    fun i x => r i _⟩
  rintro (a | i | k) <;> exact LinearRecurrenceNs152.polynomialRingsDef_42 _
omit V in
lemma lift' {V V' : Val} (h : V.Le V') (H : @CoreArithmeticNs1730 V _ _ _ s α Φ) : @CoreArithmeticNs1730 V' _ _ _ s α Φ := by
  obtain ⟨D, _, Θ, d, hD, hΘ, r⟩ := H
  exact ⟨D, _, Θ, d, hD, TensorLiouvilleNs180.lift' h hΘ, r⟩
lemma polynomialRingsDef_20 [Fintype κ] (MatrixLinearNs2180 : 10 ^ 8 ≤ T) {f : I → (BitHypercube T × κ → F) → ConvexMeasureNs1494}
    (h : ∀ i, IsTensorLiouvilleEqPred58 (x * 2 ^ T) (f i))
    (h1 : card κ < x) (h2 : x ≤ 2 ^ T) :
    CoreArithmeticNs1730 (x * T ^ 4) (x * T ^ 2) fun i (y : BitHypercube T → κ → F) => f i fun p => y p.1 p.2 := by
  have T1 : 100000000 ≤ T := by simpa using MatrixLinearNs2180
  have := T.lt_two_pow_self
  obtain ⟨D, _, Θ, hD, hΘ, hU⟩ :=
    tensor_liouville_eq_lem_754 κ T x (T + 2) (by rw [pow_succ, pow_succ]; omega) (by omega)
  choose d hd using fun i => hU (f i) (h i)
  refine ⟨D, _, Θ, d, hD.trans ?_, tensor_liouville_eq_lem_310 hΘ ?_ fun _ => rfl, hd⟩
  · calc _ ≤ 100 * (2 * x) * (3 * T) := by gcongr <;> omega
      _ ≤ x * T ^ 2 := by nlinarith [Nat.mul_le_mul_left (x * T) (show 600 ≤ T by omega)]
  · calc _ ≤ 10 ^ 6 * (2 * x) * (3 * T) ^ 3 := by gcongr <;> omega
      _ ≤ x * T ^ 4 := by nlinarith [Nat.mul_le_mul_left (x * T ^ 3) (show 54000000 ≤ T by omega)]
lemma polynomial_rings_eq_lem_74 [Fintype κ] (MatrixLinearNs2180 : 10 ^ 8 ≤ T) {μ : Type} [Fintype μ]
    {Φ : I → (BitHypercube T → ι ⊕ κ → F) → ConvexMeasureNs1494} (H : CoreArithmeticNs1730 s α Φ)
    (r : μ → ι) (G : I → (BitHypercube T × μ → F) → BitHypercube T × κ → F) (h : ∀ i, CoreArithmeticNs2252 (x * 2 ^ T) (G i))
    (h1 : card μ + card κ < x) (h2 : x ≤ 2 ^ T) : CoreArithmeticNs1730 (x + (x * T ^ 4 + s)) (x * T ^ 2 + α)
      fun i y => Φ i fun g => Sum.elim (y g) fun k => G i (fun p => y p.1 (r p.2)) (g, k) := by
  have hp := polynomialRingsDef_20 (κ := μ ⊕ κ) MatrixLinearNs2180
    (fun i => tensor_liouville_eq_lem_614 (V₀ := Val.witt_subspace_exists_lem_2) (h i) (Equiv.prodSumDistrib _ _ _).symm)
    (by simpa using h1) h2
  refine (((hp.core_arithmetic_eq_lem_22754 (Sum.map r id)).mul H).core_arithmetic_prop_lem_8).mono (Nat.add_le_add_right (by omega) _) le_rfl
    fun i y => (sum_congr rfl fun b _ => ?_).trans (sum_exists_lem_338
      (fun g k => G i (fun p => y p.1 (r p.2)) (g, k)) fun b => Φ i fun g => Sum.elim (y g) (b g))
  try dsimp only
  congr 1
  exact core_arithmetic_eq_lem_7614 ⟨fun e => by ext g k; exact congrFun e (g, k), by rintro rfl; rfl⟩
end CoreArithmeticNs1730

end
end PlacedTensorLiouville.PlaquetteModels
