module

public import Proofs.CoreArithmetic.CoreArithmeticNs214AbsPart2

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
  𝒜.P.c + 𝒜.P.Q * 𝒜.nb * (𝒜.𝓕.lw + 𝒜.𝓕.mvpolyPolyDef_182 + 𝒜.p.m + 3) + 𝒜.P.MatrixLinearNs718.s ≤ 𝒜.P.h ∧ 𝒜.p.MatrixLinearNs364 𝒜.P.h (𝒜.P.Q *
      𝒜.nb) 𝒜.P.σ
def CoreArithmeticNs3170 {R : Type} [Fintype R] (σ₁ : ℕ) (convexMeasureDef_462 : R → Option (ℕ × Bool)) (κ : R → F) : Prop := ∀ j,
    card_le_of_mvpoly_poly_lem_20 convexMeasureDef_462 κ j ≤ σ₁

variable {𝒜 : CoreArithmeticNs3622} {X X' R R' Λ : Type} [Fintype X] [Fintype X'] [Fintype R] [Fintype R'] [Fintype
    Λ]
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
    fun v j => (h4 v j).mono hc, h5, fun κ hκ => (core_arithmetic_eq_lem_23628 κ hκ).trans hN, h7⟩
lemma AbelianHeightsNs16.up (h : AbelianHeightsNs16 𝒜 c N ArtinGaloisNs636 V PolynomialRingsNs1332) : AbelianHeightsNs16 (𝒜.up c) 0 N ArtinGaloisNs636 V PolynomialRingsNs1332 := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5⟩ := h
  exact ⟨C, _, st, op, h1.trans (by simp [CoreArithmeticNs104.up, CoreArithmeticNs104.matrix_linear_le_lem_4]), h2.trans (by simp [CoreArithmeticNs104.up, CoreArithmeticNs104.matrix_linear_le_lem_4]),
      fun v i => (h3 v i).up, fun v j => (h4 v j).up, h5⟩
lemma AbelianHeightsNs16.congr (h : AbelianHeightsNs16 𝒜 c N ArtinGaloisNs636 V PolynomialRingsNs1332) {h_step_hyp_3466} (e : ∀ ω a, h_step_hyp_3466 ω a = PolynomialRingsNs1332 ω a) : AbelianHeightsNs16 𝒜 c N ArtinGaloisNs636 V h_step_hyp_3466 := by
  exact funext₂ e ▸ h
lemma CoreArithmeticNs3170.convex_measure_eq_lem_22 {σ₁ : ℕ} {convexMeasureDef_462 : R → Option (ℕ × Bool)} {IsCombinatoricsGraphLtPred34 : R' → Option (ℕ × Bool)} {ω : R ⊕ R' →
    F}
    (h : CoreArithmeticNs3170 σ₁ (Sum.elim convexMeasureDef_462 IsCombinatoricsGraphLtPred34) ω) : CoreArithmeticNs3170 σ₁ convexMeasureDef_462 fun r => ω (.inl r) := by
  exact fun j => le_trans (by
    unfold card_le_of_mvpoly_poly_lem_20; exact card_le_card_of_injOn Sum.inl (fun r hr => by simpa using hr)
        Sum.inl_injective.injOn) (h j)
lemma CoreArithmeticNs3170.mvpoly_poly_eq_lem_20 (σ₁ : ℕ) (convexMeasureDef_462 : R → Option (ℕ × Bool)) : CoreArithmeticNs3170 σ₁ convexMeasureDef_462 0 := by
  intro j; simp [card_le_of_mvpoly_poly_lem_20]

private lemma prod_le_lem_84 {𝓕 : CoreArithmeticNs1976} {i : ℕ} {C : Type} [Fintype C] (t : X → Prop) (q : Prop)
    (op : X → C → (Λ → 𝓕.W) → ConvexMeasureNs1494) (h : ∀ v j, 𝓕.ArtinGaloisNs1958 i _ (op v j)) (a : X → Λ → 𝓕.W) :
    norm_integral_eq_of_measurable_lem 𝓕.D ((∏ v, propIndicator (t v) * ∏ j, op v j (a v)) * propIndicator q) ≤ 2 ^ (card X * card C * 𝓕.mvpolyPolyDef_182) := by
  have hp : ∀ {ι : Type} [Fintype ι] (f : ι → ConvexMeasureNs1494) (b : ℝ), (∀ i, norm_integral_eq_of_measurable_lem 𝓕.D (f i) ≤ b) →
      norm_integral_eq_of_measurable_lem 𝓕.D (∏ i, f i) ≤ b ^ card ι := fun f b h =>
    (abs_prod_le_lem_24 _ _).trans ((prod_le_prod₀ (fun i _ => convex_measure_eq_zero_lem_728 _ _) fun i _ => h i).trans_eq
        (by simp))
  rw [pow_mul', pow_mul']
  refine card_le_of_matrix_lem_6.trans ((mul_le_of_le_one_right (convex_measure_eq_zero_lem_728 _ _) (convex_measure_le_lem_1518 q)).trans ?_)
  exact hp _ _ fun v => card_le_of_matrix_lem_6.trans ((mul_le_of_le_one_left (convex_measure_eq_zero_lem_728 _ _) (convex_measure_le_lem_1518
      _)).trans
    (hp _ _ fun j => 𝓕.norm_integral_eq_of_measurable_lem (h v j) (a v)))

private lemma core_arithmetic_le_lem_268 (𝓕 : CoreArithmeticNs1976) :
    card (R → F) * card (X → Λ → 𝓕.W) ≤ 2 ^ (card R + card X * card Λ * 𝓕.lw) := by
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, pow_add]
  refine Nat.mul_le_mul (by simp) ?_
  calc (card 𝓕.W ^ card Λ) ^ card X ≤ ((2 ^ 𝓕.lw) ^ card Λ) ^ card X := by gcongr; exact 𝓕.card
    _ = _ := by rw [← pow_mul, ← pow_mul]; ring

theorem AbelianHeightsNs16.matrix_linear_eq_lem_192 {U B : Type} [Fintype U] [Fintype B] {convexMeasureDef_462 : R → Option (ℕ × Bool)} (ok : 𝒜.ConvexMeasureSitesNs2) (hk
    : 𝒜.k < 𝒜.km)
    (hR : CoreArithmeticLawsNs 𝒜.P 𝒜.k 𝒜.f convexMeasureDef_462 V) (q : (R → F) → (X → Λ → 𝒜.W) → Prop) (I : (R → F) → (X → Λ → 𝒜.W)
        → U → Prop)
    (g : (R → F) → (X → Λ → 𝒜.W) → U → tensorLiouvilleDef_140 → ConvexMeasureNs1494) (g' : (R → F) → (X → Λ → 𝒜.W) → U → (Bool ⊕ B → F)
        → ConvexMeasureNs1494)
    (hg : ∀ κ a u, CoreArithmeticNs1322 𝒜.P.MatrixLinearNs718.D (𝒜.P.i₀ + 𝒜.k) 𝒜.p (I κ a u) (g κ a u))
    (hg' : ∀ κ a u s, g κ a u s = ∑ b : Bool ⊕ B → F, propIndicator (∀ c, b (.inl c) = propIndicator (s = some c)) * g'
        κ a u b)
    (hz : ∀ κ a u b, b (.inl false) = 1 → b (.inl true) = 1 → g' κ a u b = 0)
    (h1 : card R ≤ 𝒜.nb) (h2 : card X * 𝒜.Γ.matrix_linear_le_lem_4 c ≤ 𝒜.nb) (h3 : card U ≤ 𝒜.nb)
    (h : AbelianHeightsNs16 𝒜 c N (CoreArithmeticNs3170 𝒜.σ₁ convexMeasureDef_462) V fun κ a => propIndicator (q κ a) * ∏ u, propIndicator (I κ a u)) :
    ∃ V', CoreArithmeticLawsNs 𝒜.P (𝒜.k + 1) (R := R ⊕ U × (Bool ⊕ B)) 𝒜.f
        (Sum.elim convexMeasureDef_462 fun r => r.2.elim (fun c => some (𝒜.P.i₀ + 𝒜.k, c)) fun _ => none) V' ∧
      AbelianHeightsNs16 (𝒜.next 1) c N (CoreArithmeticNs3170 𝒜.σ₁ (Sum.elim convexMeasureDef_462 fun r : U × (Bool ⊕ B) =>
        r.2.elim (fun c => some (𝒜.P.i₀ + 𝒜.k, c)) fun _ => none)) V'
        fun ω a => propIndicator (q (fun r => ω (.inl r)) a) * ∏ u, g' (fun r => ω (.inl r)) a u fun b => ω
            (.inr (u, b)) := by
  obtain ⟨C, _, st, op, h_eq_hyp_8490, h2', h_eq_hyp_9622, h_eq_hyp_1048, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98⟩ := h
  refine ⟨_, hR.matrix_linear_eq_lem_192 (m := 𝒜.nb * (1 + 𝒜.𝓕.lw + 𝒜.𝓕.mvpolyPolyDef_182)) (ok.2.1.core_arithmetic_prop_lem_12 le_rfl (by omega) (by omega))
    (fun κ x a => (∏ v, propIndicator (∀ i, IsSaturated x (st v i κ) (a v i)) * ∏ j, op v j κ (a v)) * propIndicator (q κ a))
    (fun κ _ => I κ) (fun κ _ => g κ) (fun κ _ => g' κ)
    (fun κ x => by simp only [h_dvd_hyp_98, mul_assoc])
    (fun κ x a => (WittSubspaceNs1200.sum_prod_mem_of_mvpoly_poly_lem fun v _ => (TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem.mul (WittSubspaceNs1200.sum_prod_mem_of_mvpoly_poly_lem fun j _ => 𝒜.𝓕.tensor_liouville_eq_lem (h5 v j κ) (a
        v))).mul
      (TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem) (fun x => ?_) (fun κ _ => hg κ) (fun κ _ => hg' κ) (fun κ _ => hz κ) h3
    (le_of_eq_of_le (by ring) ok.2.2.1) ok.2.2.2, C, _, fun v i ω => st v i fun r => ω (.inl r),
    fun v j ω => op v j fun r => ω (.inl r), h_eq_hyp_8490, h2', fun v i => CoreArithmeticNs16.comp (h_eq_hyp_9622 v i) Sum.inl,
    fun v j => CoreArithmeticNs16.comp (h_eq_hyp_1048 v j) Sum.inl, fun v j κ => 𝒜.𝓕.mono (Nat.le_succ _) (h5 v j _),
    fun κ hκ => core_arithmetic_eq_lem_23628 _ hκ.convex_measure_eq_lem_22, fun κ o => h7 _ o, fun ω x => by simp only [mul_assoc]⟩
  rw [← ok.1]
  refine (sum_le_sum fun κ _ => sum_le_sum fun a _ =>
    prod_le_lem_84 _ _ (fun v j => op v j κ) (fun v j => h5 v j κ) a).trans ?_
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (c := (2 : ℝ) ^ (card R + card X * card Λ * 𝒜.𝓕.lw))
    (by exact_mod_cast core_arithmetic_le_lem_268 𝒜.𝓕) (by positivity)).trans ?_
  rw [← pow_add]
  refine pow_le_pow_right₀ one_le_two ?_
  have := Nat.add_le_add (Nat.add_le_add h1 (Nat.mul_le_mul_right 𝒜.𝓕.lw ((Nat.mul_le_mul_left _
      h_eq_hyp_8490).trans h2)))
    (Nat.mul_le_mul_right 𝒜.𝓕.mvpolyPolyDef_182 ((Nat.mul_le_mul_left _ h2').trans h2))
  linarith

lemma sum_eq_lem_1042 {α β : Type} [Fintype α] [Fintype β] (p : α × β → Prop) : absDef p = ∑ a, absDef fun b => p
    (a, b) := by
  simp only [sum_eq_lem_294, Fintype.sum_prod_type]
lemma core_arithmetic_eq_lem_20748 {α β : Type} [Fintype α] [Fintype β] (p : α ⊕ β → Prop) :
    absDef p = absDef (fun a => p (.inl a)) + absDef fun b => p (.inr b) := by
  simp only [sum_eq_lem_294, Fintype.sum_sum_type]
lemma inj_sum_prod_exists_lem {α : Type} [Fintype α] {p q : α → Prop} (h : ∀ a, p a → q a) : absDef p ≤ absDef q := by
  exact core_arithmetic_le_lem_2048 id fun a ha => ⟨a, h a ha, rfl⟩

lemma norm_lt_of_prime_lem {Y S U : Type} [Fintype Y] [Fintype S] [Fintype U] {W : Type} [Fintype W] [Inhabited W]
    (d : W)
    (pl : Y → X × S) (hi : pl.Injective) (T : Y → (U → W) → ConvexMeasureNs1494) (T' : X × S → (U → W) → ConvexMeasureNs1494)
    (h1 : ∀ y, T' (pl y) = T y) (h2 : ∀ s, (¬ ∃ y, pl y = s) → ∀ w, T' s w = propIndicator (∀ u, w u = d))
    (G : (Y → U → W) → ConvexMeasureNs1494) : ∑ a : Y → U → W, (∏ y, T y (a y)) * G a = ∑ a : X → S × U → W,
      (∏ x, ∏ s, T' (x, s) fun u => a x (s, u)) * G fun y u => a (pl y).1 ((pl y).2, u) := by
  conv_rhs => rw [tensor_liouville_eq_of_sum_lem_14]
  rw [← sum_exists_of_inj_lem_2 (fun _ => d) pl hi]
  refine Fintype.sum_congr _ _ fun b => ?_
  show _ = (∏ x, ∏ s, T' (x, s) (b (x, s))) * G fun y => b (pl y)
  rw [← Fintype.prod_prod_type', Fintype.prod_of_injective pl hi (fun y => T y (b (pl y)))
    (fun p => if ∃ y, pl y = p then T' p (b p) else 1) (fun p hp => if_neg hp)
    fun y => by rw [if_pos ⟨y, rfl⟩, h1], ← prod_eq_lem_438, ← mul_assoc, ← prod_mul_distrib]
  congr 1
  refine Fintype.prod_congr _ _ fun p => ?_
  by_cases hp : ∃ y, pl y = p
  · simp [hp]
  · simp [hp, h2 p hp, funext_iff]
lemma sum_le_of_inj_lem_2 {Y S : Type} [Fintype Y] [Fintype S] (pl : Y → X × S) (hi : pl.Injective) (m : Y → ℕ)
    (m' : X → S → ℕ) (h1 : ∀ y, m' (pl y).1 (pl y).2 ≤ m y) (h2 : ∀ x s, (¬ ∃ y, pl y = (x, s)) →
        m' x s = 0) :
    ∑ x, ∑ s, m' x s ≤ ∑ y, m y := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_of_injective pl hi (fun y => m' (pl y).1 (pl y).2) (fun p => m' p.1 p.2)
    (fun p hp => h2 _ _ fun ⟨y, e⟩ => hp ⟨y, e⟩) fun _ => rfl).symm.trans_le ?_
  exact sum_le_sum fun y _ => h1 y

lemma AbelianHeightsNs16.norm_iff_lem {S : Type} [Fintype S] (h : AbelianHeightsNs16 𝒜 c N ArtinGaloisNs636 V PolynomialRingsNs1332) (pl : (R → F) → X → X' × S)
    (cand : X' × S → X) (hc : ∀ ω x, cand (pl ω x) = x) (ho : ∀ y, CoreArithmeticNs1426 𝒜.Γ c' fun ω => pl ω (cand y)
        = y) :
    AbelianHeightsNs16 𝒜 (card S + c + 2 * c' + 414) N ArtinGaloisNs636 V fun ω (a : X' → S × Λ → 𝒜.W) =>
      PolynomialRingsNs1332 ω fun x l => a (pl ω x).1 ((pl ω x).2, l) := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98⟩ := h
  have hi : ∀ ω, (pl ω).Injective := fun ω a b e => by rw [← hc ω a, e, hc]
  haveI : Inhabited 𝒜.W := ⟨0⟩
  refine ⟨S × C, inferInstance, fun v p ω => @ite _ (pl ω (cand (v, p.1)) = (v, p.1))
      (Classical.propDecidable _)
      (st (cand (v, p.1)) p.2 ω) none,
    fun v p ω => @ite _ (pl ω (cand (v, p.1)) = (v, p.1)) (Classical.propDecidable _)
      (fun b : S × Λ → 𝒜.W => op (cand (v, p.1)) p.2 ω fun l => b (p.1, l)) fun _ => 1, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_⟩
  · exact (Fintype.card_prod _ _).trans_le ((Nat.mul_le_mul_left _ h1).trans ((core_arithmetic_le_lem_602 _).trans (core_arithmetic_le_lem_6024
      (by omega))))
  · exact (Fintype.card_prod _ _).trans_le ((Nat.mul_le_mul_left _ h2).trans ((core_arithmetic_le_lem_602 _).trans (core_arithmetic_le_lem_6024
      (by omega))))
  · exact fun v p => ((h3 (cand (v, p.1)) p.2).computable_eq_lem_50 (ho (v, p.1)) id none).mono (by omega)
  · exact fun v p => ((h4 (cand (v, p.1)) p.2).computable_eq_lem_50 (ho (v, p.1))
      (fun f (b : S × Λ → 𝒜.W) => f fun l => b (p.1, l)) fun _ => 1).mono (by omega)
  · intro v p κ; dsimp only; split_ifs
    exacts [𝒜.𝓕.core_arithmetic_eq_lem_22754 (h5 (cand (v, p.1)) p.2 κ) fun l => some (p.1, l), 𝒜.𝓕.IsAbelianHeightsLePred24 1 (Or.inr rfl)]
  · intro κ hκ
    simp only [sum_eq_lem_1042, ← sum_add_distrib]
    refine (sum_le_of_inj_lem_2 (pl κ) (hi κ) (fun y => absDef (st y · κ ≠ none) + absDef (op y · κ ≠ 1)) _ (fun y =>
        ?_)
      fun x s hn => ?_).trans (core_arithmetic_eq_lem_23628 κ hκ)
    · simp only [Prod.mk.eta, hc, if_true]
      exact Nat.add_le_add le_rfl (inj_sum_prod_exists_lem fun j hj e => hj (by rw [e]; rfl))
    · simp [show ¬ pl κ (cand (x, s)) = (x, s) from fun e => hn ⟨_, e⟩, funext_iff]
  · intro κ o
    obtain ⟨⟨x, l⟩, e, u⟩ := h7 κ o
    refine ⟨((pl κ x).1, (pl κ x).2, l), by simp [hc, e], fun ⟨x', s, l'⟩ e' => ?_⟩
    by_cases hx : pl κ (cand (x', s)) = (x', s)
    · cases u (cand (x', s), l') (by simpa [hx] using e'); rw [hx]
    · simp [hx] at e'
  · intro κ x
    refine (h_dvd_hyp_98 κ x).trans ((norm_lt_of_prime_lem (0 : 𝒜.W) (pl κ) (hi κ)
      (fun v w => propIndicator (∀ i, IsSaturated x (st v i κ) (w i)) * ∏ j, op v j κ w)
      (fun p w => if pl κ (cand p) = p then propIndicator (∀ i, IsSaturated x (st (cand p) i κ) (w i)) * ∏ j, op
          (cand p) j κ w
        else propIndicator (∀ u, w u = 0)) (fun y => by simp [hc]) (fun p hp w => if_neg fun e => hp ⟨_, e⟩)
      (PolynomialRingsNs1332 κ)).trans ?_)
    refine Fintype.sum_congr _ _ fun a => congrArg (· * _) (Fintype.prod_congr _ _ fun v => ?_)
    simp only [Prod.forall, Fintype.prod_prod_type]
    conv_rhs => rw [← prod_eq_lem_438, ← prod_mul_distrib]
    refine Fintype.prod_congr _ _ fun s => ?_
    by_cases hs : pl κ (cand (v, s)) = (v, s) <;> simp [hs, IsSaturated]

variable {Q IsValIffPred14 IsFinrankSumSubmoduleIffPred P : Type} [Fintype Q] [Fintype IsValIffPred14] [Fintype IsFinrankSumSubmoduleIffPred] [Fintype P] {en : P → Bool → IsFinrankSumSubmoduleIffPred}
    {c₁ c₂ : ℕ}
def IsCoreArithmeticPropPred22 {𝓦 : CoreArithmeticNs2594} {Λ U C : Type} [Fintype U] [Fintype C] (N : ℕ) (g : (IsFinrankSumSubmoduleIffPred → Λ → 𝓦.W) → ConvexMeasureNs1494)
    (g' : (IsFinrankSumSubmoduleIffPred → Λ ⊕ U → 𝓦.W) → Prop) (lv : IsFinrankSumSubmoduleIffPred → U → Prop) (op : IsFinrankSumSubmoduleIffPred → C → (Λ ⊕ U → 𝓦.W) → ConvexMeasureNs1494) : Prop
        :=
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
  obtain ⟨pl, hp⟩ : ∃ pl : (Q × IsValIffPred14) × IsFinrankSumSubmoduleIffPred → X × (Q × IsFinrankSumSubmoduleIffPred), ∀ y, pl y = (witt_subspace_prop_lem_328 y.1.1 y.2 y.1.2, y.1.1,
      y.2) :=
    ⟨_, fun _ => rfl⟩
  have hi : pl.Injective := by
    rintro ⟨⟨q, o⟩, v⟩ ⟨⟨q', o'⟩, v'⟩ e
    simp only [hp, Prod.mk.injEq] at e
    obtain ⟨e1, rfl, rfl⟩ := e
    rw [core_arithmetic_eq_lem_15176 q v e1]
  let h_eq_hyp_8334 := Function.extend pl (fun y u ω => lv y.1.1 y.1.2 ω y.2 u) fun _ _ _ => False
  let combinatoricsGraphDef_312 := Function.extend pl (fun y j ω => op' y.1.1 y.1.2 ω y.2 j) fun _ _ _ _ => 1
  have hL : ∀ p, (∀ u, CoreArithmeticNs1426 𝒜.Γ c₁ (h_eq_hyp_8334 p u)) ∧ (∀ j, CoreArithmeticNs1426 𝒜.Γ c₁ (combinatoricsGraphDef_312 p j)) ∧ ∀ j ω, 𝒜.ArtinGaloisNs1958 _ (combinatoricsGraphDef_312 p j
      ω) := by
    intro p; by_cases hp' : ∃ y, pl y = p
    · obtain ⟨y, rfl⟩ := hp'; simp only [h_eq_hyp_8334, combinatoricsGraphDef_312, hi.extend_apply]
      exact ⟨matrix_linear_le_lem_2040 _ _ _, polynomial_rings_le_lem_1078 _ _ _, fun j ω => (hg _ _ ω).1 _ j⟩
    · simp only [h_eq_hyp_8334, combinatoricsGraphDef_312, Function.extend_apply' _ _ _ hp']
      exact ⟨fun _ => CoreArithmeticNs1426.const _, fun _ => CoreArithmeticNs1426.const _, fun _ _ => 𝒜.𝓕.IsAbelianHeightsLePred24 1 (Or.inr rfl)⟩
  have hc1 : ∀ (A B : Type) [Fintype A] [Fintype B], card A ≤ 𝒜.Γ.matrix_linear_le_lem_4 c → CoreArithmeticNs3798 𝒜.z c₂ B →
      card (A ⊕ (Q × IsFinrankSumSubmoduleIffPred) × B) ≤ 𝒜.Γ.matrix_linear_le_lem_4 (c + card (Q × IsFinrankSumSubmoduleIffPred) + c₁ + c₂ + 2) := fun A B _ _ hA hB =>
    Fintype.card_sum.trans_le ((core_arithmetic_le_lem_1618 hA (le_trans ((CoreArithmeticNs3798.IsAbelianHeightsLePred24 (Q × IsFinrankSumSubmoduleIffPred)).sum_prod_mem_of_mvpoly_poly_lem hB) core_arithmetic_le_lem_266)).trans (core_arithmetic_le_lem_6024 (by
        omega)))
  refine ⟨C ⊕ (Q × IsFinrankSumSubmoduleIffPred) × C', inferInstance,
    fun x => Sum.elim (st x) fun p ω => if h_eq_hyp_8334 (x, p.1) p.2 ω then some none else none,
    fun x => Sum.elim (fun j ω b => op x j ω fun l => b (.inl l))
      fun p ω b => combinatoricsGraphDef_312 (x, p.1) p.2 ω fun l => b (l.map id (p.1, ·)),
    hc1 _ _ h1 hU, hc1 _ _ h2 hC, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x (l | p)
    · exact (h3 x l).mono (by omega)
    · exact (((hL _).1 p.2).map fun b => if b then some none else none).core_arithmetic_eq_lem_3926.mono
        (by omega)
  · rintro x (j | p)
    · exact CoreArithmeticNs2670.mono (CoreArithmeticNs16.map (h4 x j) fun f (b : Λ ⊕ (Q × IsFinrankSumSubmoduleIffPred) × U → 𝒜.W) => f fun l => b (.inl l))
        (by omega)
    · exact (((hL _).2.1 p.2).map fun f (b : Λ ⊕ (Q × IsFinrankSumSubmoduleIffPred) × U → 𝒜.W) =>
        f fun l => b (l.map id (p.1, ·))).core_arithmetic_eq_lem_3926.mono (by omega)
  · rintro x (j | p) κ
    · exact 𝒜.𝓕.core_arithmetic_eq_lem_22754 (h5 x j κ) fun l => some (Sum.inl l)
    · exact 𝒜.𝓕.core_arithmetic_eq_lem_22754 ((hL _).2.2 p.2 κ) fun l => some (l.map id (p.1, ·))
  · intro κ hκ
    refine (sum_le_sum fun x _ => (?_ : _ ≤ (absDef (st x · κ ≠ none) + absDef (op x · κ ≠ 1)) +
      ∑ matrix_linear_eq_lem_11738, (absDef (h_eq_hyp_8334 (x, matrix_linear_eq_lem_11738) · κ) + absDef (combinatoricsGraphDef_312 (x, matrix_linear_eq_lem_11738) · κ ≠ 1)))).trans ?_
    · simp only [core_arithmetic_eq_lem_20748, sum_eq_lem_1042, Sum.elim_inl, Sum.elim_inr, ne_eq, ite_eq_right_iff,
        reduceCtorEq, imp_false,
        not_not, sum_add_distrib]
      rw [add_add_add_comm]
      gcongr <;> exact inj_sum_prod_exists_lem fun j hj e => hj (by rw [e]; rfl)
    · refine sum_add_distrib.le.trans (Nat.add_le_add (core_arithmetic_eq_lem_23628 κ hκ) ((sum_le_of_inj_lem_2 pl hi
        (fun y => absDef (lv y.1.1 y.1.2 κ y.2) + absDef (op' y.1.1 y.1.2 κ y.2 · ≠ 1)) _ (fun y => ?_)
        fun x s hs => ?_).trans ?_))
      · simp only [Prod.mk.eta, h_eq_hyp_8334, combinatoricsGraphDef_312, hi.extend_apply, le_refl]
      · simp [h_eq_hyp_8334, combinatoricsGraphDef_312, Function.extend_apply' _ _ _ hs, funext_iff]
      · simp only [Fintype.sum_prod_type]
        exact (sum_le_sum fun q _ => sum_le_sum fun o _ => (hg q o κ).2.1).trans (hm κ hκ)
  · intro κ o
    obtain ⟨⟨x, l⟩, e, u⟩ := h7 κ o
    refine ⟨(x, .inl l), e, ?_⟩
    rintro ⟨x', l' | p⟩ e'
    · cases u (x', l') e'; rfl
    · by_cases hc : h_eq_hyp_8334 (x', p.1) p.2 κ <;> simp [hc] at e'
  · intro κ x
    have hS : ∀ P (w : 𝒜.W), IsSaturated x (if P then some none else none) w = (¬ P → w = 0) := fun P w =>
        by
      by_cases hP : P <;> simp [IsSaturated, hP]
    have hsplit : ∀ CoreArithmeticNs2252 : (X → Λ ⊕ (Q × IsFinrankSumSubmoduleIffPred) × U → 𝒜.W) → ConvexMeasureNs1494, ∑ a', CoreArithmeticNs2252 a' =
        ∑ a : X → _, ∑ b : X → _, CoreArithmeticNs2252 fun x => Sum.elim (a x) (b x) := fun CoreArithmeticNs2252 => by
      rw [← Fintype.sum_prod_type']
      exact (((Equiv.piCongrRight fun _ => Equiv.sumArrowEquivProdArrow _ _ _).trans
        (Equiv.arrowProdEquivProdArrow _ _ _)).symm.sum_comp CoreArithmeticNs2252).symm
    haveI : Inhabited 𝒜.W := ⟨0⟩
    rw [h_dvd_hyp_98 κ x, hsplit]
    refine Fintype.sum_congr _ _ fun a => ?_
    beta_reduce
    rw [← Fintype.prod_prod_type' (f := fun q o => g q o κ fun v => a (witt_subspace_prop_lem_328 q v o))]
    simp only [(hg _ _ κ).2.2]
    rw [← sum_prod_eq_lem_138, ← sum_eq_lem_208 (A := Q × IsValIffPred14) (B := IsFinrankSumSubmoduleIffPred), mul_sum, mul_sum]
    refine (Fintype.sum_congr _ _ fun Z => ?_).trans ((norm_lt_of_prime_lem 0 pl hi
      (fun y w => propIndicator (∀ u, ¬ lv y.1.1 y.1.2 κ y.2 u → w u = 0) *
        ∏ j, op' y.1.1 y.1.2 κ y.2 j (Sum.elim (a (witt_subspace_prop_lem_328 y.1.1 y.2 y.1.2)) w))
      (fun p w => propIndicator (∀ u, ¬ h_eq_hyp_8334 p u κ → w u = 0) * ∏ j, combinatoricsGraphDef_312 p j κ (Sum.elim (a p.1) w))
      (fun y => funext fun w => by simp only [h_eq_hyp_8334, combinatoricsGraphDef_312, hi.extend_apply]; simp only [hp])
      (fun p hp' w => by simp [h_eq_hyp_8334, combinatoricsGraphDef_312, Function.extend_apply' _ _ _ hp'])
      fun Z => (∏ v, propIndicator (∀ i, IsSaturated x (st v i κ) (a v i)) * ∏ j, op v j κ (a v)) * (PolynomialRingsNs1332 κ a *
        ∏ artinGaloisDef_686 : Q × IsValIffPred14, propIndicator (g' artinGaloisDef_686.1 artinGaloisDef_686.2 κ fun v => Sum.elim (a (witt_subspace_prop_lem_328 artinGaloisDef_686.1 v artinGaloisDef_686.2)) (Z (artinGaloisDef_686,
            v))))).trans
      (Fintype.sum_congr _ _ fun b => ?_))
    · simp only [Fintype.prod_prod_type, prod_mul_distrib]; ring
    · simp only [hp, hS, Fintype.prod_sum_type, Fintype.prod_prod_type, Sum.forall, Prod.forall,
        Sum.elim_inl, Sum.elim_inr, Sum.elim_map, Function.comp_def, id_eq, ← tensor_liouville_eq_zero_lem_10, ← prod_eq_lem_438,
        prod_mul_distrib]
      ring

lemma AbelianHeightsNs16.core_arithmetic_prop_of_inj_lem_8 {U C' : Type} [Fintype U] [Fintype C'] (hU : CoreArithmeticNs3798 𝒜.z c₂ U) (hC : CoreArithmeticNs3798 𝒜.z c₂ C')
    (witt_subspace_prop_lem_328 : Q → IsFinrankSumSubmoduleIffPred → IsValIffPred14 → X) (core_arithmetic_eq_lem_15176 : ∀ q v, (witt_subspace_prop_lem_328 q v).Injective) (cl : P × Fin 𝒜.z → U)
    {g : Q → IsValIffPred14 → (R → F) → (IsFinrankSumSubmoduleIffPred → Λ → 𝒜.W) → ConvexMeasureNs1494} {ld : Q → IsValIffPred14 → (R → F) → P → ℕ} {m : Q → IsValIffPred14 → (R →
        F) → ℕ}
    {lv : Q → IsValIffPred14 → (R → F) → IsFinrankSumSubmoduleIffPred → U → Prop} {op' : Q → IsValIffPred14 → (R → F) → IsFinrankSumSubmoduleIffPred → C' → (Λ ⊕ U → 𝒜.W) → ConvexMeasureNs1494}
    (matrix_linear_le_lem_2040 : ∀ q o v u, CoreArithmeticNs1426 𝒜.Γ c₁ (lv q o · v u)) (polynomial_rings_le_lem_1078 : ∀ q o v u, CoreArithmeticNs1426 𝒜.Γ c₁ (op' q o · v u))
    (hg : ∀ q o ω, CoreArithmeticNs1002 (𝓦 := 𝒜.coreArithmeticDef_174) (m q o ω) en (ld q o ω) (g q o ω) cl (lv q o ω) (op' q o ω))
    (hm : ∀ ω, ArtinGaloisNs636 ω → ∑ q, ∑ o, m q o ω ≤ N')
    (h : AbelianHeightsNs16 𝒜 c N ArtinGaloisNs636 V fun ω a => PolynomialRingsNs1332 ω a * ∏ q, ∏ o, g q o ω fun v => a (witt_subspace_prop_lem_328 q v o)) :
    AbelianHeightsNs16 𝒜 (c + card (Q × IsFinrankSumSubmoduleIffPred) + c₁ + c₂ + 2) (N + N') ArtinGaloisNs636 V
      fun ω (a : X → Λ ⊕ (Q × IsFinrankSumSubmoduleIffPred) × U → 𝒜.W) => PolynomialRingsNs1332 ω (fun x l => a x (.inl l)) *
        propIndicator (∀ q o, PolynomialRingsNs712 en (ld q o ω) fun v s => a (witt_subspace_prop_lem_328 q v o) (.inr ((q, v), cl s))) := by
  exact AbelianHeightsNs16.core_arithmetic_prop_of_inj_lem_12 (g' := fun q o ω y => PolynomialRingsNs712 en (ld q o ω) fun v s => y v (.inr (cl s))) hU hC witt_subspace_prop_lem_328 core_arithmetic_eq_lem_15176 matrix_linear_le_lem_2040
      polynomial_rings_le_lem_1078 hg hm h

lemma AbelianHeightsNs16.rw {T : Type} (witt_subspace_prop_lem_328 : Q → IsFinrankSumSubmoduleIffPred → IsValIffPred14 → X) (core_arithmetic_eq_lem_15176 : ∀ q v, (witt_subspace_prop_lem_328 q v).Injective)
    {ν : Q → IsValIffPred14 → (R → F) → T} (hν : ∀ q o, CoreArithmeticNs1426 𝒜.Γ c₁ (ν q o))
    (g : Q → T → (IsFinrankSumSubmoduleIffPred → Λ → 𝒜.W) → ConvexMeasureNs1494) (ld : Q → T → P → ℕ) (m : Q → T → ℕ)
    (hg : ∀ q o ω, (∀ p, ld q (ν q o ω) p ≤ 𝒜.z) ∧ m q (ν q o ω) ≤ 𝒜.z ∧
      CoreArithmeticNs3162 (𝓦 := 𝒜.coreArithmeticDef_174) (m q (ν q o ω)) en (ld q (ν q o ω)) (g q (ν q o ω)))
    (hm : ∀ ω, ArtinGaloisNs636 ω → ∑ q, ∑ o, m q (ν q o ω) ≤ N')
    (h : AbelianHeightsNs16 𝒜 c N ArtinGaloisNs636 V fun ω a => PolynomialRingsNs1332 ω a * ∏ q, ∏ o, g q (ν q o ω) fun v => a (witt_subspace_prop_lem_328 q v o)) :
    AbelianHeightsNs16 𝒜 (c + card (Q × IsFinrankSumSubmoduleIffPred) + c₁ + card P + 5) (N + card IsFinrankSumSubmoduleIffPred * N') ArtinGaloisNs636 V
      fun ω (a : X → Λ ⊕ (Q × IsFinrankSumSubmoduleIffPred) × (P × Fin 𝒜.z ⊕ Fin 𝒜.z) → 𝒜.W) => PolynomialRingsNs1332 ω (fun x l => a x (.inl
          l)) *
        propIndicator (∀ q o, PolynomialRingsNs712 en (ld q (ν q o ω)) fun v s => a (witt_subspace_prop_lem_328 q v o) (.inr ((q, v), .inl s))) := by
  have key : ∀ q t, ∃ lv op, (∃ o ω, ν q o ω = t) → CoreArithmeticNs1002 (𝓦 := 𝒜.coreArithmeticDef_174) (C := Fin 𝒜.z) (card IsFinrankSumSubmoduleIffPred * m q
      t) en
      (ld q t) (g q t) (Sum.inl (β := Fin 𝒜.z)) lv op := fun q t => by
    by_cases hex : ∃ o ω, ν q o ω = t
    · obtain ⟨o, ω, rfl⟩ := hex
      exact (CoreArithmeticNs3162.core_arithmetic_eq_zero_lem_8 (hg q o ω).2.2 (hg q o ω).1 (hg q o ω).2.1).imp fun _ => .imp fun _ h _ => h
    · exact ⟨fun _ _ => False, fun _ _ _ => 1, fun h => (hex h).elim⟩
  choose CanonicalHeights h_le_hyp_5020 h_step_hyp_52242 using key
  refine (AbelianHeightsNs16.core_arithmetic_prop_of_inj_lem_8 (((CoreArithmeticNs3798.IsAbelianHeightsLePred24 P).sum_prod_mem_of_mvpoly_poly_lem CoreArithmeticNs3798.fin).core_arithmetic_prop_lem_8 CoreArithmeticNs3798.fin) (CoreArithmeticNs3798.fin.mono (by omega)) witt_subspace_prop_lem_328 core_arithmetic_eq_lem_15176 Sum.inl
    (fun q o v u => (hν q o).map fun t => CanonicalHeights q t v u) (fun q o v u => (hν q o).map fun t => h_le_hyp_5020 q t
        v u)
    (fun q o ω => h_step_hyp_52242 q _ ⟨o, ω, rfl⟩) (fun ω hω => ?_) h).mono (by omega) le_rfl
  simp only [← mul_sum]; exact Nat.mul_le_mul_left _ (hm ω hω)
end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
