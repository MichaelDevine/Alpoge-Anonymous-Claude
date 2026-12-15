module

public import Proofs.CoreArithmetic.CoreArithmeticNs214Abs

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

structure CoreArithmeticNs1976 where
  W : Type
  [core_arithmetic_le_lem_4728 : Fintype W] [core_arithmetic_le_lem_2850 : Zero W]
  ArtinGaloisNs1958 : ℕ → ∀ Λ : Type, ((Λ → W) → ConvexMeasureNs1494) → Prop
  core_arithmetic_eq_lem_22754 : ∀ {i Λ Λ' f}, ArtinGaloisNs1958 i Λ f → ∀ r : Λ → Option Λ', ArtinGaloisNs1958 i Λ' fun a => f fun j => (r j).elim 0 a
  eq : ∀ {i Λ} (j k : Λ), ArtinGaloisNs1958 i Λ fun a => propIndicator (a j = a k)
  IsAbelianHeightsLePred24 : ∀ {i Λ} (c : ConvexMeasureNs1494), c = 0 ∨ c = 1 → ArtinGaloisNs1958 i Λ fun _ => c
  mono : ∀ {i i' Λ f}, i ≤ i' → ArtinGaloisNs1958 i Λ f → ArtinGaloisNs1958 i' Λ f
  D : ℕ
  mvpolyPolyDef_182 : ℕ
  lw : ℕ
  tensor_liouville_eq_lem : ∀ {i Λ f}, ArtinGaloisNs1958 i Λ f → ∀ a, WittSubspaceNs1200 0 i (f a)
  norm_integral_eq_of_measurable_lem : ∀ {i Λ f}, ArtinGaloisNs1958 i Λ f → ∀ a, norm_integral_eq_of_measurable_lem D (f a) ≤ 2 ^ mvpolyPolyDef_182
  card : card W ≤ 2 ^ lw
attribute [instance] CoreArithmeticNs1976.core_arithmetic_le_lem_4728 CoreArithmeticNs1976.core_arithmetic_le_lem_2850
abbrev CoreArithmeticNs1976.at (𝓕 : CoreArithmeticNs1976) (i : ℕ) : CoreArithmeticNs2594 := ⟨𝓕.W, 𝓕.ArtinGaloisNs1958 i, 𝓕.core_arithmetic_eq_lem_22754, 𝓕.eq, 𝓕.IsAbelianHeightsLePred24⟩

structure CoreArithmeticNs3622 where
  𝓕 : CoreArithmeticNs1976
  MatrixLinearNs1324 : Type
  [fin : Fintype MatrixLinearNs1324]
  z : ℕ
  [hz : Fact (2 ≤ z)]
  Γ : CoreArithmeticNs104 (Fin z) z
  P : CoreArithmeticStruct58
  p : TensorLiouvilleNs32
  k : ℕ
  km : ℕ
  σ₁ : ℕ
  nb : ℕ
  f : (MatrixLinearNs1324 → 𝓕.W) → ConvexMeasureNs1494
attribute [instance] CoreArithmeticNs3622.hz CoreArithmeticNs3622.fin
abbrev CoreArithmeticNs3622.coreArithmeticDef_174 (𝒜 : CoreArithmeticNs3622) : CoreArithmeticNs2594 := 𝒜.𝓕.at (𝒜.P.i₀ + 𝒜.k)
abbrev CoreArithmeticNs3622.W (𝒜 : CoreArithmeticNs3622) := 𝒜.𝓕.W
abbrev CoreArithmeticNs3622.ArtinGaloisNs1958 (𝒜 : CoreArithmeticNs3622) := 𝒜.𝓕.ArtinGaloisNs1958 (𝒜.P.i₀ + 𝒜.k)
abbrev CoreArithmeticNs3622.up (𝒜 : CoreArithmeticNs3622) (c : ℕ) : CoreArithmeticNs3622 := { 𝒜 with Γ := 𝒜.Γ.up c }
abbrev CoreArithmeticNs3622.next (𝒜 : CoreArithmeticNs3622) (e : ℕ) : CoreArithmeticNs3622 := { 𝒜 with k := 𝒜.k + e }
def CoreArithmeticNs3622.ConvexMeasureSitesNs2 (𝒜 : CoreArithmeticNs3622) : Prop := 𝒜.𝓕.D = 𝒜.P.MatrixLinearNs718.D ∧ 𝒜.P.MatrixLinearNs718.Flat 𝒜.P.i₀ (𝒜.P.i₀ + 𝒜.km) 𝒜.P.h ∧
  𝒜.P.c + 𝒜.P.Q * 𝒜.nb * (𝒜.𝓕.lw + 𝒜.𝓕.mvpolyPolyDef_182 + 𝒜.p.m + 3) + 𝒜.P.MatrixLinearNs718.s ≤ 𝒜.P.h ∧ 𝒜.p.MatrixLinearNs364 𝒜.P.h (𝒜.P.Q * 𝒜.nb) 𝒜.P.σ
def CoreArithmeticNs3170 {R : Type} [Fintype R] (σ₁ : ℕ) (convexMeasureDef_462 : R → Option (ℕ × Bool)) (κ : R → F) : Prop := ∀ j, card_le_of_mvpoly_poly_lem_20 convexMeasureDef_462 κ j ≤ σ₁

variable {𝒜 : CoreArithmeticNs3622} {X X' R R' Λ : Type} [Fintype X] [Fintype X'] [Fintype R] [Fintype R'] [Fintype Λ]
  {c c' N N' : ℕ}

def AbelianHeightsNs16 (𝒜 : CoreArithmeticNs3622) (c N : ℕ) (ArtinGaloisNs636 : (R → F) → Prop) (V : (R → F) → (𝒜.MatrixLinearNs1324 → 𝒜.W) → ConvexMeasureNs1494)
    (PolynomialRingsNs1332 : (R → F) → (X → Λ → 𝒜.W) → ConvexMeasureNs1494) : Prop :=
  ∃ (C : Type) (_ : Fintype C) (st : X → Λ → (R → F) → Option (Option 𝒜.MatrixLinearNs1324))
    (op : X → C → (R → F) → (Λ → 𝒜.W) → ConvexMeasureNs1494), card Λ ≤ 𝒜.Γ.matrix_linear_le_lem_4 c ∧ card C ≤ 𝒜.Γ.matrix_linear_le_lem_4 c ∧
    (∀ v i, CoreArithmeticNs2670 𝒜.Γ c (st v i)) ∧ (∀ v j, CoreArithmeticNs2670 𝒜.Γ c (op v j)) ∧ (∀ v j κ, 𝒜.ArtinGaloisNs1958 _ (op v j κ)) ∧
    (∀ κ, ArtinGaloisNs636 κ → ∑ v, (absDef (st v · κ ≠ none) + absDef (op v · κ ≠ 1)) ≤ N) ∧
    (∀ κ o, ∃! p : X × Λ, st p.1 p.2 κ = some (some o)) ∧
    ∀ κ x, V κ x = ∑ a : X → Λ → 𝒜.W,
      (∏ v, propIndicator (∀ i, IsSaturated x (st v i κ) (a v i)) * ∏ j, op v j κ (a v)) * PolynomialRingsNs1332 κ a

variable {PolynomialRingsNs1332 : (R → F) → (X → Λ → 𝒜.W) → ConvexMeasureNs1494} {ArtinGaloisNs636 : (R → F) → Prop} {V : (R → F) → (𝒜.MatrixLinearNs1324 → 𝒜.W) → ConvexMeasureNs1494}
lemma AbelianHeightsNs16.mono (h : AbelianHeightsNs16 𝒜 c N ArtinGaloisNs636 V PolynomialRingsNs1332) (hc : c ≤ c') (hN : N ≤ N') : AbelianHeightsNs16 𝒜 c' N' ArtinGaloisNs636 V PolynomialRingsNs1332 := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7⟩ := h
  exact ⟨C, _, st, op, h1.trans (core_arithmetic_le_lem_6024 hc), h2.trans (core_arithmetic_le_lem_6024 hc), fun v i => (h3 v i).mono hc,
    fun v i => (h4 v i).mono hc, h5, fun κ hκ => (core_arithmetic_eq_lem_23628 κ hκ).trans hN, h7⟩
lemma AbelianHeightsNs16.up (h : AbelianHeightsNs16 𝒜 c N ArtinGaloisNs636 V PolynomialRingsNs1332) : AbelianHeightsNs16 (𝒜.up c) 0 N ArtinGaloisNs636 V PolynomialRingsNs1332 := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5⟩ := h
  exact ⟨C, _, st, op, h1.trans (by simp [CoreArithmeticNs104.up, CoreArithmeticNs104.matrix_linear_le_lem_4]), h2.trans (by simp [CoreArithmeticNs104.up, CoreArithmeticNs104.matrix_linear_le_lem_4]),
    fun v i => (h3 v i).up, fun v i => (h4 v i).up, h5⟩
lemma AbelianHeightsNs16.congr (h : AbelianHeightsNs16 𝒜 c N ArtinGaloisNs636 V PolynomialRingsNs1332) {h_step_hyp_3466} (e : ∀ ω a, h_step_hyp_3466 ω a = PolynomialRingsNs1332 ω a) : AbelianHeightsNs16 𝒜 c N ArtinGaloisNs636 V h_step_hyp_3466 := by
  rwa [funext₂ e]
lemma core_arithmetic_le_lem_4454 (convexMeasureDef_462 : R → Option (ℕ × Bool)) (IsCombinatoricsGraphLtPred34 : R' → Option (ℕ × Bool)) (ω : R ⊕ R' → F) (j : ℕ × Bool) :
    card_le_of_mvpoly_poly_lem_20 convexMeasureDef_462 (fun r => ω (.inl r)) j ≤ card_le_of_mvpoly_poly_lem_20 (Sum.elim convexMeasureDef_462 IsCombinatoricsGraphLtPred34) ω j :=
  card_le_card_of_injOn Sum.inl (fun r hr => by simpa using hr) Sum.inl_injective.injOn
lemma CoreArithmeticNs3170.convex_measure_eq_lem_22 {σ₁ : ℕ} {convexMeasureDef_462 : R → Option (ℕ × Bool)} {IsCombinatoricsGraphLtPred34 : R' → Option (ℕ × Bool)} {ω : R ⊕ R' → F}
    (h : CoreArithmeticNs3170 σ₁ (Sum.elim convexMeasureDef_462 IsCombinatoricsGraphLtPred34) ω) : CoreArithmeticNs3170 σ₁ convexMeasureDef_462 fun r => ω (.inl r) :=
  fun j => (core_arithmetic_le_lem_4454 convexMeasureDef_462 IsCombinatoricsGraphLtPred34 ω j).trans (h j)
lemma CoreArithmeticNs3170.mvpoly_poly_eq_lem_20 (σ₁ : ℕ) (convexMeasureDef_462 : R → Option (ℕ × Bool)) : CoreArithmeticNs3170 σ₁ convexMeasureDef_462 0 := fun j => by simp [card_le_of_mvpoly_poly_lem_20]

private lemma prod_le_lem_84 {𝓕 : CoreArithmeticNs1976} {i : ℕ} {C : Type} [Fintype C] (t : X → Prop) (q : Prop)
    (op : X → C → (Λ → 𝓕.W) → ConvexMeasureNs1494) (h : ∀ v j, 𝓕.ArtinGaloisNs1958 i _ (op v j)) (a : X → Λ → 𝓕.W) :
    norm_integral_eq_of_measurable_lem 𝓕.D ((∏ v, propIndicator (t v) * ∏ j, op v j (a v)) * propIndicator q) ≤ 2 ^ (card X * card C * 𝓕.mvpolyPolyDef_182) := by
  have node : ∀ v, norm_integral_eq_of_measurable_lem 𝓕.D (propIndicator (t v) * ∏ j, op v j (a v)) ≤ 2 ^ (card C * 𝓕.mvpolyPolyDef_182) := fun v =>
    calc _ ≤ norm_integral_eq_of_measurable_lem 𝓕.D (propIndicator (t v)) * norm_integral_eq_of_measurable_lem 𝓕.D (∏ j, op v j (a v)) := card_le_of_matrix_lem_6
      _ ≤ 1 * ∏ j, norm_integral_eq_of_measurable_lem 𝓕.D (op v j (a v)) :=
        mul_le_mul (convex_measure_le_lem_1518 _) (abs_prod_le_lem_24 ..) (convex_measure_eq_zero_lem_728 ..) zero_le_one
      _ ≤ 1 * ∏ _j : C, (2 : ℝ) ^ 𝓕.mvpolyPolyDef_182 :=
        mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => convex_measure_eq_zero_lem_728 ..) fun j _ => 𝓕.norm_integral_eq_of_measurable_lem (h v j) _) zero_le_one
      _ = _ := by rw [one_mul, prod_const, card_univ, ← pow_mul, mul_comm]
  calc _ ≤ norm_integral_eq_of_measurable_lem 𝓕.D (∏ v, propIndicator (t v) * ∏ j, op v j (a v)) * norm_integral_eq_of_measurable_lem 𝓕.D (propIndicator q) := card_le_of_matrix_lem_6
    _ ≤ (∏ v, norm_integral_eq_of_measurable_lem 𝓕.D (propIndicator (t v) * ∏ j, op v j (a v))) * 1 :=
      mul_le_mul (abs_prod_le_lem_24 ..) (convex_measure_le_lem_1518 _) (convex_measure_eq_zero_lem_728 ..) (prod_nonneg fun _ _ => convex_measure_eq_zero_lem_728 ..)
    _ ≤ (∏ _v : X, (2 : ℝ) ^ (card C * 𝓕.mvpolyPolyDef_182)) * 1 :=
      mul_le_mul_of_nonneg_right (prod_le_prod₀ (fun _ _ => convex_measure_eq_zero_lem_728 ..) fun v _ => node v) zero_le_one
    _ = _ := by rw [mul_one, prod_const, card_univ, ← pow_mul, mul_comm, mul_assoc]

private lemma core_arithmetic_le_lem_268 (𝓕 : CoreArithmeticNs1976) :
    card (R → F) * card (X → Λ → 𝓕.W) ≤ 2 ^ (card R + card X * card Λ * 𝓕.lw) := by
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, ZMod.card, pow_add, ← pow_mul, mul_comm _ 𝓕.lw,
    pow_mul 2 𝓕.lw, mul_comm (card X)]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left 𝓕.card _)

theorem AbelianHeightsNs16.matrix_linear_eq_lem_192 {U B : Type} [Fintype U] [Fintype B] {convexMeasureDef_462 : R → Option (ℕ × Bool)} (ok : 𝒜.ConvexMeasureSitesNs2) (hk : 𝒜.k < 𝒜.km)
    (hR : CoreArithmeticLawsNs 𝒜.P 𝒜.k 𝒜.f convexMeasureDef_462 V) (q : (R → F) → (X → Λ → 𝒜.W) → Prop) (I : (R → F) → (X → Λ → 𝒜.W) → U → Prop)
    (g : (R → F) → (X → Λ → 𝒜.W) → U → tensorLiouvilleDef_140 → ConvexMeasureNs1494) (g' : (R → F) → (X → Λ → 𝒜.W) → U → (Bool ⊕ B → F) → ConvexMeasureNs1494)
    (hg : ∀ κ a u, CoreArithmeticNs1322 𝒜.P.MatrixLinearNs718.D (𝒜.P.i₀ + 𝒜.k) 𝒜.p (I κ a u) (g κ a u))
    (hg' : ∀ κ a u s, g κ a u s = ∑ b : Bool ⊕ B → F, propIndicator (∀ c, b (.inl c) = propIndicator (s = some c)) * g' κ a u b)
    (hz : ∀ κ a u b, b (.inl false) = 1 → b (.inl true) = 1 → g' κ a u b = 0)
    (h1 : card R ≤ 𝒜.nb) (h2 : card X * 𝒜.Γ.matrix_linear_le_lem_4 c ≤ 𝒜.nb) (h3 : card U ≤ 𝒜.nb)
    (h : AbelianHeightsNs16 𝒜 c N (CoreArithmeticNs3170 𝒜.σ₁ convexMeasureDef_462) V fun κ a => propIndicator (q κ a) * ∏ u, propIndicator (I κ a u)) :
    ∃ V', CoreArithmeticLawsNs 𝒜.P (𝒜.k + 1) (R := R ⊕ U × (Bool ⊕ B)) 𝒜.f
        (Sum.elim convexMeasureDef_462 fun r => r.2.elim (fun c => some (𝒜.P.i₀ + 𝒜.k, c)) fun _ => none) V' ∧
      AbelianHeightsNs16 (𝒜.next 1) c N (CoreArithmeticNs3170 𝒜.σ₁ (Sum.elim convexMeasureDef_462 fun r : U × (Bool ⊕ B) =>
        r.2.elim (fun c => some (𝒜.P.i₀ + 𝒜.k, c)) fun _ => none)) V'
        fun ω a => propIndicator (q (fun r => ω (.inl r)) a) * ∏ u, g' (fun r => ω (.inl r)) a u fun b => ω (.inr (u, b)) := by
  obtain ⟨C, _, st, op, hΛ, hC, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, h_le_hyp_8720, hN, h_step_hyp_54050, hV⟩ := h
  obtain ⟨hD, hF, hc, h_eq_hyp_5914⟩ := ok
  let M : (R → F) → (𝒜.MatrixLinearNs1324 → 𝒜.W) → (X → Λ → 𝒜.W) → ConvexMeasureNs1494 := fun κ x a =>
    (∏ v, propIndicator (∀ i, IsSaturated x (st v i κ) (a v i)) * ∏ j, op v j κ (a v)) * propIndicator (q κ a)
  have hep : ∀ κ x a, WittSubspaceNs1200 0 (𝒜.P.i₀ + 𝒜.k) (M κ x a) := fun κ x a =>
    (WittSubspaceNs1200.sum_prod_mem_of_mvpoly_poly_lem fun v _ => (TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem.mul (WittSubspaceNs1200.sum_prod_mem_of_mvpoly_poly_lem fun j _ => 𝒜.𝓕.tensor_liouville_eq_lem (h_le_hyp_8720 v j κ) _)).mul (TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem
  have h_le_hyp_9506 : card X * card Λ ≤ 𝒜.nb := (Nat.mul_le_mul_left _ hΛ).trans h2
  have hXC : card X * card C ≤ 𝒜.nb := (Nat.mul_le_mul_left _ hC).trans h2
  have h_step_hyp_16176 : ∀ x, ∑ κ, ∑ a, norm_integral_eq_of_measurable_lem 𝒜.P.MatrixLinearNs718.D (M κ x a) ≤ 2 ^ (𝒜.nb * (1 + 𝒜.𝓕.lw + 𝒜.𝓕.mvpolyPolyDef_182)) := fun x =>
    calc _ ≤ ∑ _κ : R → F, ∑ _a : X → Λ → 𝒜.W, (2 : ℝ) ^ (card X * card C * 𝒜.𝓕.mvpolyPolyDef_182) :=
          sum_le_sum fun κ _ => sum_le_sum fun a _ => hD ▸ prod_le_lem_84 _ _ (op · · κ) (h_le_hyp_8720 · · κ) a
      _ = (card (R → F) * card (X → Λ → 𝒜.W) : ℕ) * 2 ^ (card X * card C * 𝒜.𝓕.mvpolyPolyDef_182) := by
          simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
      _ ≤ 2 ^ (card R + card X * card Λ * 𝒜.𝓕.lw) * 2 ^ (card X * card C * 𝒜.𝓕.mvpolyPolyDef_182) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast core_arithmetic_le_lem_268 𝒜.𝓕) (by positivity)
      _ ≤ _ := by
          rw [← pow_add, mul_add, mul_add, mul_one]
          exact pow_le_pow_right₀ one_le_two
            (add_le_add (add_le_add h1 (Nat.mul_le_mul_right _ h_le_hyp_9506)) (Nat.mul_le_mul_right _ hXC))
  have hF' : 𝒜.P.MatrixLinearNs718.Flat 𝒜.P.i₀ (𝒜.P.i₀ + 𝒜.k + 1) 𝒜.P.h := hF.core_arithmetic_prop_lem_12 le_rfl (by omega) (by omega)
  refine ⟨_, hR.matrix_linear_eq_lem_192 hF' M (fun κ _ => I κ) (fun κ _ => g κ) (fun κ _ => g' κ)
    (fun κ x => by simp only [hV, M, mul_assoc]) hep h_step_hyp_16176 (fun κ _ => hg κ) (fun κ _ => hg' κ) (fun κ _ => hz κ) h3
    (le_of_eq_of_le (by ring) hc) h_eq_hyp_5914, C, inferInstance, fun v i ω => st v i fun r => ω (.inl r),
    fun v j ω => op v j fun r => ω (.inl r), hΛ, hC, fun v i => CoreArithmeticNs16.comp (matrix_linear_le_lem_2040 v i) Sum.inl,
    fun v j => CoreArithmeticNs16.comp (polynomial_rings_le_lem_1078 v j) Sum.inl, fun v j ω => 𝒜.𝓕.mono (Nat.le_succ _) (h_le_hyp_8720 ..),
    fun ω hω => hN _ hω.convex_measure_eq_lem_22, fun ω => h_step_hyp_54050 _, fun ω x => ?_⟩
  simp only [M, mul_assoc]

lemma sum_eq_lem_1042 {α β : Type} [Fintype α] [Fintype β] (p : α × β → Prop) : absDef p = ∑ a, absDef fun b => p (a, b) := by
  simp only [sum_eq_lem_294, Fintype.sum_prod_type]
lemma core_arithmetic_eq_lem_20748 {α β : Type} [Fintype α] [Fintype β] (p : α ⊕ β → Prop) :
    absDef p = absDef (fun a => p (.inl a)) + absDef fun b => p (.inr b) := by simp only [sum_eq_lem_294, Fintype.sum_sum_type]
lemma inj_sum_prod_exists_lem {α : Type} [Fintype α] {p q : α → Prop} (h : ∀ a, p a → q a) : absDef p ≤ absDef q :=
  core_arithmetic_le_lem_2048 id fun a ha => ⟨a, h a ha, rfl⟩

lemma norm_lt_of_prime_lem {Y S U : Type} [Fintype Y] [Fintype S] [Fintype U] {W : Type} [Fintype W] [Inhabited W] (d : W)
    (pl : Y → X × S) (hi : pl.Injective) (T : Y → (U → W) → ConvexMeasureNs1494) (T' : X × S → (U → W) → ConvexMeasureNs1494)
    (h1 : ∀ y, T' (pl y) = T y) (h2 : ∀ s, (¬ ∃ y, pl y = s) → ∀ w, T' s w = propIndicator (∀ u, w u = d))
    (G : (Y → U → W) → ConvexMeasureNs1494) : ∑ a : Y → U → W, (∏ y, T y (a y)) * G a = ∑ a : X → S × U → W,
      (∏ x, ∏ s, T' (x, s) fun u => a x (s, u)) * G fun y u => a (pl y).1 ((pl y).2, u) := by
  rw [tensor_liouville_eq_of_sum_lem_14, ← sum_exists_of_inj_lem_2 (fun _ => d) _ hi]
  refine sum_congr rfl fun a _ => ?_
  rw [← Fintype.prod_prod_type fun s => T' s (a s), ← mul_assoc, ← prod_eq_lem_438,
    Fintype.prod_of_injective pl hi _ (fun s => if ∃ y, pl y = s then T' s (a s) else 1)
      (fun s hs => ite_eq_right hs) fun y => by rw [ite_eq_left ⟨y, rfl⟩, h1], ← prod_mul_distrib]
  congr 1
  exact prod_congr rfl fun s _ => by split_ifs with h <;> simp [h, h2 s, funext_iff]
lemma sum_le_of_inj_lem_2 {Y S : Type} [Fintype Y] [Fintype S] (pl : Y → X × S) (hi : pl.Injective) (m : Y → ℕ)
    (m' : X → S → ℕ) (h1 : ∀ y, m' (pl y).1 (pl y).2 ≤ m y) (h2 : ∀ x s, (¬ ∃ y, pl y = (x, s)) → m' x s = 0) :
    ∑ x, ∑ s, m' x s ≤ ∑ y, m y := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_of_injective pl hi _ _ (fun s => h2 _ _) fun _ => rfl]
  exact sum_le_sum fun y _ => h1 y

lemma AbelianHeightsNs16.norm_iff_lem {S : Type} [Fintype S] (h : AbelianHeightsNs16 𝒜 c N ArtinGaloisNs636 V PolynomialRingsNs1332) (pl : (R → F) → X → X' × S)
    (cand : X' × S → X) (hc : ∀ ω x, cand (pl ω x) = x) (ho : ∀ y, CoreArithmeticNs1426 𝒜.Γ c' fun ω => pl ω (cand y) = y) :
    AbelianHeightsNs16 𝒜 (card S + c + 2 * c' + 414) N ArtinGaloisNs636 V fun ω (a : X' → S × Λ → 𝒜.W) =>
      PolynomialRingsNs1332 ω fun x l => a (pl ω x).1 ((pl ω x).2, l) := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98⟩ := h
  have hi : ∀ ω, (pl ω).Injective := fun ω => Function.LeftInverse.injective (hc ω)
  have k : ∀ m, m ≤ 𝒜.Γ.matrix_linear_le_lem_4 c → card S * m ≤ 𝒜.Γ.matrix_linear_le_lem_4 (card S + c + 2 * c' + 414) := fun m h =>
    (Nat.mul_le_mul_left _ h).trans ((core_arithmetic_le_lem_602 _).trans (core_arithmetic_le_lem_6024 (by omega)))
  refine ⟨S × C, inferInstance, _, _, by simpa using k _ h1, by simpa using k _ h2,
    fun v i => ((h3 (cand (v, i.1)) i.2).computable_eq_lem_50 (ho (v, i.1)) id none).mono (by omega),
    fun v j => ((h4 (cand (v, j.1)) j.2).computable_eq_lem_50 (ho (v, j.1))
      (fun f (a : S × Λ → _) => f fun l => a (j.1, l)) 1).mono (by omega),
    fun v j κ => ?_, fun κ hκ => le_trans ?_ (core_arithmetic_eq_lem_23628 κ hκ), fun κ o => ?_, fun κ x => ?_⟩
  ·
    split_ifs
    exacts [CoreArithmeticNs2594.comp (𝓦 := 𝒜.coreArithmeticDef_174) (h5 ..) _, 𝒜.𝓕.IsAbelianHeightsLePred24 1 (.inr rfl)]
  ·
    simp only [sum_eq_lem_1042, ← sum_add_distrib]
    refine sum_le_of_inj_lem_2 _ (hi κ) _ _ (fun y => ?_) fun x s h => ?_
    · simp only [Prod.mk.eta, hc, ite_true]
      exact add_le_add le_rfl (inj_sum_prod_exists_lem fun j => mt fun e => by rw [e]; rfl)
    · simp [not_exists.1 h _]
  ·
    obtain ⟨p, a, b⟩ := h7 κ o
    refine ⟨((pl κ p.1).1, (pl κ p.1).2, p.2), by simpa [hc] using a, fun q hq => ?_⟩
    dsimp only at hq
    split_ifs at hq with e
    cases b (_, _) hq
    rw [e]
  ·
    have : Inhabited 𝒜.W := ⟨0⟩
    rw [h_dvd_hyp_98, norm_lt_of_prime_lem 0 _ (hi κ) (fun v w => propIndicator (∀ i, IsSaturated x (st v i κ) (w i)) * ∏ j, op v j κ w) (fun s w => propIndicator (∀ i,
      IsSaturated x (if pl κ (cand s) = s then st (cand s) i κ else none) (w i)) * ∏ j, if pl κ (cand s) = s then
      op (cand s) j κ w else 1) (by simp [hc]) fun s h w => by simp [not_exists.1 h _, IsSaturated]]
    simp only [prod_mul_distrib, prod_eq_lem_438, Fintype.prod_prod_type, Prod.forall, id, ite_apply, Pi.one_apply]

variable {Q IsValIffPred14 IsFinrankSumSubmoduleIffPred P : Type} [Fintype Q] [Fintype IsValIffPred14] [Fintype IsFinrankSumSubmoduleIffPred] [Fintype P] {en : P → Bool → IsFinrankSumSubmoduleIffPred} {c₁ c₂ : ℕ}
def IsCoreArithmeticPropPred22 {𝓦 : CoreArithmeticNs2594} {Λ U C : Type} [Fintype U] [Fintype C] (N : ℕ) (g : (IsFinrankSumSubmoduleIffPred → Λ → 𝓦.W) → ConvexMeasureNs1494)
    (g' : (IsFinrankSumSubmoduleIffPred → Λ ⊕ U → 𝓦.W) → Prop) (lv : IsFinrankSumSubmoduleIffPred → U → Prop) (op : IsFinrankSumSubmoduleIffPred → C → (Λ ⊕ U → 𝓦.W) → ConvexMeasureNs1494) : Prop :=
  (∀ v c, 𝓦.ArtinGaloisNs1958 _ (op v c)) ∧ ∑ v, (absDef (lv v) + absDef (op v · ≠ 1)) ≤ N ∧
    ∀ x, g x = ∑ y : IsFinrankSumSubmoduleIffPred → U → 𝓦.W, (∏ v, propIndicator (∀ u, ¬ lv v u → y v u = 0) *
      ∏ c, op v c (Sum.elim (x v) (y v))) * propIndicator (g' fun v => Sum.elim (x v) (y v))
lemma AbelianHeightsNs16.core_arithmetic_prop_of_inj_lem_12 {U C' : Type} [Fintype U] [Fintype C'] (hU : CoreArithmeticNs3798 𝒜.z c₂ U) (hC : CoreArithmeticNs3798 𝒜.z c₂ C')
    (witt_subspace_prop_lem_328 : Q → IsFinrankSumSubmoduleIffPred → IsValIffPred14 → X) (core_arithmetic_eq_lem_15176 : ∀ q v, (witt_subspace_prop_lem_328 q v).Injective)
    {g : Q → IsValIffPred14 → (R → F) → (IsFinrankSumSubmoduleIffPred → Λ → 𝒜.W) → ConvexMeasureNs1494} {g' : Q → IsValIffPred14 → (R → F) → (IsFinrankSumSubmoduleIffPred → Λ ⊕ U → 𝒜.W) → Prop}
    {m : Q → IsValIffPred14 → (R → F) → ℕ}
    {lv : Q → IsValIffPred14 → (R → F) → IsFinrankSumSubmoduleIffPred → U → Prop} {op' : Q → IsValIffPred14 → (R → F) → IsFinrankSumSubmoduleIffPred → C' → (Λ ⊕ U → 𝒜.W) → ConvexMeasureNs1494}
    (matrix_linear_le_lem_2040 : ∀ q o v u, CoreArithmeticNs1426 𝒜.Γ c₁ (lv q o · v u)) (polynomial_rings_le_lem_1078 : ∀ q o v u, CoreArithmeticNs1426 𝒜.Γ c₁ (op' q o · v u))
    (hg : ∀ q o ω, IsCoreArithmeticPropPred22 (𝓦 := 𝒜.coreArithmeticDef_174) (m q o ω) (g q o ω) (g' q o ω) (lv q o ω) (op' q o ω))
    (hm : ∀ ω, ArtinGaloisNs636 ω → ∑ q, ∑ o, m q o ω ≤ N')
    (h : AbelianHeightsNs16 𝒜 c N ArtinGaloisNs636 V fun ω a => PolynomialRingsNs1332 ω a * ∏ q, ∏ o, g q o ω fun v => a (witt_subspace_prop_lem_328 q v o)) :
    AbelianHeightsNs16 𝒜 (c + card (Q × IsFinrankSumSubmoduleIffPred) + c₁ + c₂ + 2) (N + N') ArtinGaloisNs636 V
      fun ω (a : X → Λ ⊕ (Q × IsFinrankSumSubmoduleIffPred) × U → 𝒜.W) => PolynomialRingsNs1332 ω (fun x l => a x (.inl l)) *
        propIndicator (∀ q o, g' q o ω fun v l => a (witt_subspace_prop_lem_328 q v o) (l.map id ((q, v), ·))) := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98⟩ := h
  let pl : (Q × IsValIffPred14) × IsFinrankSumSubmoduleIffPred → X × Q × IsFinrankSumSubmoduleIffPred := fun s => (witt_subspace_prop_lem_328 s.1.1 s.2 s.1.2, s.1.1, s.2)
  have hi : pl.Injective := by
    rintro ⟨⟨q, o⟩, v⟩ ⟨⟨q', o'⟩, v'⟩ h
    obtain ⟨h, rfl, rfl⟩ : witt_subspace_prop_lem_328 q v o = witt_subspace_prop_lem_328 q' v' o' ∧ q = q' ∧ v = v' := by simpa [pl] using h
    rw [core_arithmetic_eq_lem_15176 _ _ h]
  have k : ∀ (A B : Type) [Fintype A] [Fintype B], card A ≤ 𝒜.Γ.matrix_linear_le_lem_4 c → CoreArithmeticNs3798 𝒜.z c₂ B →
      card (A ⊕ (Q × IsFinrankSumSubmoduleIffPred) × B) ≤ 𝒜.Γ.matrix_linear_le_lem_4 (c + card (Q × IsFinrankSumSubmoduleIffPred) + c₁ + c₂ + 2) := fun A B _ _ a b => by
    rw [Fintype.card_sum]
    exact (core_arithmetic_le_lem_1618 a (le_trans ((CoreArithmeticNs3798.IsAbelianHeightsLePred24 _).sum_prod_mem_of_mvpoly_poly_lem b) core_arithmetic_le_lem_266)).trans (core_arithmetic_le_lem_6024 (by omega))
  obtain ⟨L, L1, L2⟩ : ∃ L : X × Q × IsFinrankSumSubmoduleIffPred → (R → F) → (U → Prop) × (C' → (Λ ⊕ U → 𝒜.W) → ConvexMeasureNs1494),
      (∀ s, L (pl s) = fun ω => (lv s.1.1 s.1.2 ω s.2, op' s.1.1 s.1.2 ω s.2)) ∧
      ∀ y, (¬ ∃ s, pl s = y) → L y = fun _ => (fun _ => False, fun _ => 1) :=
    ⟨Function.extend pl _ _, hi.extend_apply _ _, fun y => Function.extend_apply' _ _ _⟩
  have ArtinGaloisNs1838 : ∀ y, (∀ u, CoreArithmeticNs1426 𝒜.Γ c₁ fun ω => (L y ω).1 u) ∧ (∀ u, CoreArithmeticNs1426 𝒜.Γ c₁ fun ω => (L y ω).2 u) ∧
      ∀ ω u, 𝒜.ArtinGaloisNs1958 _ ((L y ω).2 u) := fun y => by
    by_cases e : ∃ s, pl s = y
    · obtain ⟨s, rfl⟩ := e; rw [L1]; exact ⟨matrix_linear_le_lem_2040 _ _ _, polynomial_rings_le_lem_1078 _ _ _, fun ω => (hg ..).1 _⟩
    · rw [L2 y e]; exact ⟨fun _ => CoreArithmeticNs1426.const _, fun _ => CoreArithmeticNs1426.const _, fun _ _ => 𝒜.𝓕.IsAbelianHeightsLePred24 1 (.inr rfl)⟩
  refine ⟨C ⊕ (Q × IsFinrankSumSubmoduleIffPred) × C', inferInstance, fun v => Sum.elim (st v) fun i ω =>
    if (L (v, i.1) ω).1 i.2 then some none else none, fun v => Sum.elim (fun j ω a => op v j ω fun l => a (.inl l))
    fun j ω a => (L (v, j.1) ω).2 j.2 fun l => a (l.map id (j.1, ·)), k _ _ h1 hU, k _ _ h2 hC, ?_, ?_, ?_,
    fun κ hκ => ?_, fun κ o => ?_, fun ω x => ?_⟩
  ·
    rintro v (i | i)
    exacts [(h3 ..).mono (by omega), (((ArtinGaloisNs1838 _).1 _).map fun p => if p then some none else none).core_arithmetic_eq_lem_3926.mono (by omega)]
  ·
    rintro v (i | i)
    exacts [CoreArithmeticNs2670.mono (CoreArithmeticNs16.map (h4 ..) fun f (a : _ ⊕ _ → _) => f fun l => a (.inl l)) (by omega),
      (((ArtinGaloisNs1838 _).2.1 _).map fun f (a : _ ⊕ _ → _) => f fun l => a (l.map id (i.1, ·))).core_arithmetic_eq_lem_3926.mono (by omega)]
  ·
    rintro v (i | i) κ
    exacts [CoreArithmeticNs2594.comp (𝓦 := 𝒜.coreArithmeticDef_174) (h5 ..) _, CoreArithmeticNs2594.comp (𝓦 := 𝒜.coreArithmeticDef_174) ((ArtinGaloisNs1838 _).2.2 _ _) _]
  ·
    simp only [core_arithmetic_eq_lem_20748, sum_eq_lem_1042 (α := Q × IsFinrankSumSubmoduleIffPred), Sum.elim_inl, Sum.elim_inr]
    rw [sum_congr rfl fun v _ => by rw [add_add_add_comm, ← sum_add_distrib], sum_add_distrib]
    refine add_le_add (le_trans (sum_le_sum fun v _ => add_le_add le_rfl
      (inj_sum_prod_exists_lem fun j => mt fun e => by rw [e]; rfl)) (core_arithmetic_eq_lem_23628 κ hκ)) (le_trans (sum_le_of_inj_lem_2 pl hi (fun s =>
      absDef (lv s.1.1 s.1.2 κ s.2) + absDef (op' s.1.1 s.1.2 κ s.2 · ≠ 1)) _ (fun y => ?_) fun x s h => ?_)
      (le_trans ?_ (hm κ hκ)))
    · simp only [Prod.mk.eta, L1]
      exact add_le_add (inj_sum_prod_exists_lem (by simp)) (inj_sum_prod_exists_lem fun j => mt fun e => by rw [e]; rfl)
    · simp [L2 _ h, funext_iff]
    · simp only [Fintype.sum_prod_type]
      exact sum_le_sum fun q _ => sum_le_sum fun o _ => (hg ..).2.1
  ·
    obtain ⟨p, a, b⟩ := h7 κ o
    refine ⟨(p.1, .inl p.2), a, ?_⟩
    rintro ⟨v, i | i⟩ hq
    · cases b (_, _) hq; rfl
    · simp at hq
  have e1 : ∀ G : (X → Λ ⊕ (Q × IsFinrankSumSubmoduleIffPred) × U → 𝒜.W) → ConvexMeasureNs1494,
      ∑ a, G a = ∑ a : X → Λ → 𝒜.W, ∑ y : X → _ → 𝒜.W, G fun x => Sum.elim (a x) (y x) := fun G => by
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv ⟨fun a => (fun x l => a x (.inl l), fun x l => a x (.inr l)),
      fun p x => Sum.elim (p.1 x) (p.2 x), fun a => by ext x (l | l) <;> rfl, fun _ => rfl⟩ _ _
      fun a => by congr 1; ext x (l | l) <;> rfl
  rw [h_dvd_hyp_98, e1]
  refine sum_congr rfl fun a _ => ?_
  simp only [(hg _ _ _).2.2]
  rw [← Fintype.prod_prod_type' (fun (q : Q) (o : IsValIffPred14) => _), ← sum_prod_eq_lem_138, ← sum_eq_lem_208]
  have : Inhabited 𝒜.W := ⟨0⟩
  have := norm_lt_of_prime_lem 0 pl hi _ (fun s w => propIndicator (∀ u, ¬ (L s ω).1 u → w u = 0) * ∏ j, (L s ω).2 j (Sum.elim (a s.1) w))
    (fun _ => rfl) (fun s h w => by simp [L2 s h])
    fun y => ∏ s : Q × IsValIffPred14, propIndicator (g' s.1 s.2 ω fun v => Sum.elim (a (witt_subspace_prop_lem_328 s.1 v s.2)) (y (s, v)))
  simp only [L1, Fintype.prod_prod_type (α₁ := Q × IsValIffPred14), ← prod_mul_distrib] at this
  rw [this, mul_sum, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have e2 : ∀ v s, (fun l => Sum.elim (a v) (y v) (Sum.map id (s, ·) l)) = Sum.elim (a v) fun u => y v (s, u) :=
    fun v s => by ext (l | l) <;> rfl
  have matrix_linear_eq_lem_9940 : ∀ (p : Prop) w, IsSaturated x (if p then some none else none) w ↔ (¬ p → w = 0) := fun p w => by
    by_cases p <;> simp [*, IsSaturated]
  simp only [Sum.forall, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, e2, matrix_linear_eq_lem_9940, ← tensor_liouville_eq_zero_lem_10, prod_mul_distrib,
    Fintype.prod_prod_type (α₁ := Q × IsFinrankSumSubmoduleIffPred), Prod.forall (α := Q × IsFinrankSumSubmoduleIffPred), ← prod_eq_lem_438 (X := Q × IsFinrankSumSubmoduleIffPred),
    Fintype.prod_prod_type (α₁ := Q) (α₂ := IsValIffPred14), ← prod_eq_lem_438 (X := Q), ← prod_eq_lem_438 (X := IsValIffPred14), pl]
  rw [prod_congr rfl fun q _ => prod_congr rfl fun o _ => congrArg (fun w => propIndicator (g' q o ω w))
    (funext fun v => e2 (witt_subspace_prop_lem_328 q v o) (q, v))]
  ring

lemma AbelianHeightsNs16.core_arithmetic_prop_of_inj_lem_8 {U C' : Type} [Fintype U] [Fintype C'] (hU : CoreArithmeticNs3798 𝒜.z c₂ U) (hC : CoreArithmeticNs3798 𝒜.z c₂ C')
    (witt_subspace_prop_lem_328 : Q → IsFinrankSumSubmoduleIffPred → IsValIffPred14 → X) (core_arithmetic_eq_lem_15176 : ∀ q v, (witt_subspace_prop_lem_328 q v).Injective) (cl : P × Fin 𝒜.z → U)
    {g : Q → IsValIffPred14 → (R → F) → (IsFinrankSumSubmoduleIffPred → Λ → 𝒜.W) → ConvexMeasureNs1494} {ld : Q → IsValIffPred14 → (R → F) → P → ℕ} {m : Q → IsValIffPred14 → (R → F) → ℕ}
    {lv : Q → IsValIffPred14 → (R → F) → IsFinrankSumSubmoduleIffPred → U → Prop} {op' : Q → IsValIffPred14 → (R → F) → IsFinrankSumSubmoduleIffPred → C' → (Λ ⊕ U → 𝒜.W) → ConvexMeasureNs1494}
    (matrix_linear_le_lem_2040 : ∀ q o v u, CoreArithmeticNs1426 𝒜.Γ c₁ (lv q o · v u)) (polynomial_rings_le_lem_1078 : ∀ q o v u, CoreArithmeticNs1426 𝒜.Γ c₁ (op' q o · v u))
    (hg : ∀ q o ω, CoreArithmeticNs1002 (𝓦 := 𝒜.coreArithmeticDef_174) (m q o ω) en (ld q o ω) (g q o ω) cl (lv q o ω) (op' q o ω))
    (hm : ∀ ω, ArtinGaloisNs636 ω → ∑ q, ∑ o, m q o ω ≤ N')
    (h : AbelianHeightsNs16 𝒜 c N ArtinGaloisNs636 V fun ω a => PolynomialRingsNs1332 ω a * ∏ q, ∏ o, g q o ω fun v => a (witt_subspace_prop_lem_328 q v o)) :
    AbelianHeightsNs16 𝒜 (c + card (Q × IsFinrankSumSubmoduleIffPred) + c₁ + c₂ + 2) (N + N') ArtinGaloisNs636 V
      fun ω (a : X → Λ ⊕ (Q × IsFinrankSumSubmoduleIffPred) × U → 𝒜.W) => PolynomialRingsNs1332 ω (fun x l => a x (.inl l)) *
        propIndicator (∀ q o, PolynomialRingsNs712 en (ld q o ω) fun v s => a (witt_subspace_prop_lem_328 q v o) (.inr ((q, v), cl s))) :=
  AbelianHeightsNs16.core_arithmetic_prop_of_inj_lem_12 (g' := fun q o ω w => PolynomialRingsNs712 en (ld q o ω) fun v s => w v (.inr (cl s))) hU hC witt_subspace_prop_lem_328 core_arithmetic_eq_lem_15176 matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 hg hm h

lemma AbelianHeightsNs16.rw {T : Type} (witt_subspace_prop_lem_328 : Q → IsFinrankSumSubmoduleIffPred → IsValIffPred14 → X) (core_arithmetic_eq_lem_15176 : ∀ q v, (witt_subspace_prop_lem_328 q v).Injective)
    {ν : Q → IsValIffPred14 → (R → F) → T} (hν : ∀ q o, CoreArithmeticNs1426 𝒜.Γ c₁ (ν q o))
    (g : Q → T → (IsFinrankSumSubmoduleIffPred → Λ → 𝒜.W) → ConvexMeasureNs1494) (ld : Q → T → P → ℕ) (m : Q → T → ℕ)
    (hg : ∀ q o ω, (∀ p, ld q (ν q o ω) p ≤ 𝒜.z) ∧ m q (ν q o ω) ≤ 𝒜.z ∧
      CoreArithmeticNs3162 (𝓦 := 𝒜.coreArithmeticDef_174) (m q (ν q o ω)) en (ld q (ν q o ω)) (g q (ν q o ω)))
    (hm : ∀ ω, ArtinGaloisNs636 ω → ∑ q, ∑ o, m q (ν q o ω) ≤ N')
    (h : AbelianHeightsNs16 𝒜 c N ArtinGaloisNs636 V fun ω a => PolynomialRingsNs1332 ω a * ∏ q, ∏ o, g q (ν q o ω) fun v => a (witt_subspace_prop_lem_328 q v o)) :
    AbelianHeightsNs16 𝒜 (c + card (Q × IsFinrankSumSubmoduleIffPred) + c₁ + card P + 5) (N + card IsFinrankSumSubmoduleIffPred * N') ArtinGaloisNs636 V
      fun ω (a : X → Λ ⊕ (Q × IsFinrankSumSubmoduleIffPred) × (P × Fin 𝒜.z ⊕ Fin 𝒜.z) → 𝒜.W) => PolynomialRingsNs1332 ω (fun x l => a x (.inl l)) *
        propIndicator (∀ q o, PolynomialRingsNs712 en (ld q (ν q o ω)) fun v s => a (witt_subspace_prop_lem_328 q v o) (.inr ((q, v), .inl s))) := by
  choose lv op H using fun q n => show ∃ lv, ∃ op : IsFinrankSumSubmoduleIffPred → Fin 𝒜.z → _, (∃ o ω, ν q o ω = n) →
      CoreArithmeticNs1002 (𝓦 := 𝒜.coreArithmeticDef_174) (U := P × Fin 𝒜.z ⊕ Fin 𝒜.z) (card IsFinrankSumSubmoduleIffPred * m q n) en (ld q n) (g q n) Sum.inl lv op by
    by_cases hn : ∃ o ω, ν q o ω = n
    · obtain ⟨o, ω, rfl⟩ := hn
      obtain ⟨lv, op, h⟩ := (hg q o ω).2.2.core_arithmetic_eq_zero_lem_8 (hg q o ω).1 (hg q o ω).2.1
      exact ⟨lv, op, fun _ => h⟩
    · exact ⟨default, default, fun h => absurd h hn⟩
  exact AbelianHeightsNs16.core_arithmetic_prop_of_inj_lem_8 (((CoreArithmeticNs3798.IsAbelianHeightsLePred24 P).sum_prod_mem_of_mvpoly_poly_lem CoreArithmeticNs3798.fin).core_arithmetic_prop_lem_8 CoreArithmeticNs3798.fin) (CoreArithmeticNs3798.fin.mono (by omega)) witt_subspace_prop_lem_328 core_arithmetic_eq_lem_15176 _
    (fun q o v u => (hν q o).map (lv q · v u)) (fun q o v u => (hν q o).map (op q · v u))
    (fun q o ω => H _ _ ⟨o, ω, rfl⟩)
    (fun ω hω => by simp only [← mul_sum]; exact Nat.mul_le_mul_left _ (hm ω hω)) h
end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
