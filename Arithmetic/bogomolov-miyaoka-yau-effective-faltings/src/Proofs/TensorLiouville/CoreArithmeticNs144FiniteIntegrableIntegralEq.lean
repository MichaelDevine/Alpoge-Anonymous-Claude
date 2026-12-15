module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleExt
public import Proofs.CoreArithmetic.CoreArithmeticNs144CoreArithmeticNs190

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville.CoreArithmeticNs144

variable {P Z Ω : Type} [Fintype Ω]

noncomputable def integrable_integral_eq_of_tendsto_lem (F : LogPlacedTensorCost P) (w : Ω → ℝ) (σ : Ω → Z → P) (x : CoreArithmeticNs444 (P ⊕ Z)) : ℝ :=
  ∑ ω, w ω * (F.tensorLiouvilleDef_10 (Sum.elim id (σ ω))).val x

variable (F : LogPlacedTensorCost P) {w : Ω → ℝ} (σ : Ω → Z → P)

theorem tensor_liouville_le_lem_20 (hw : ∀ ω, 0 ≤ w ω) (x : CoreArithmeticNs444 (P ⊕ Z)) : 0 ≤ integrable_integral_eq_of_tendsto_lem F w σ x :=
  sum_nonneg fun ω _ => mul_nonneg (hw ω) (LogPlacedTensorCost.tensor_liouville_le_lem_6 _ x)

section finite
variable [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z]

theorem tensor_liouville_ne_zero_lem_22 (x : CoreArithmeticNs444 (P ⊕ Z)) : integrable_integral_eq_of_tendsto_lem F w σ (core_arithmetic_eq_lem_4396 (push x.y x.T) id) = integrable_integral_eq_of_tendsto_lem F w σ x :=
  sum_congr rfl fun ω _ => congrArg (w ω * ·) ((F.tensorLiouvilleDef_10 (Sum.elim id (σ ω))).push' x.y x.T id)

theorem tensor_liouville_eq_lem_408 {X Y : P ⊕ Z → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) :
    integrable_integral_eq_of_tendsto_lem F w σ (core_arithmetic_eq_lem_4396 (tensorKronecker S T) id) = integrable_integral_eq_of_tendsto_lem F w σ (core_arithmetic_eq_lem_4396 S id) + integrable_integral_eq_of_tendsto_lem F w σ (core_arithmetic_eq_lem_4396 T id) := by
  simp only [integrable_integral_eq_of_tendsto_lem, ← sum_add_distrib, ← mul_add]
  exact sum_congr rfl fun ω _ => congrArg (w ω * ·) (LogPlacedTensorCost.mul _ S T id hS hT)

theorem tensor_liouville_eq_zero_lem_68 : integrable_integral_eq_of_tendsto_lem F w σ (core_arithmetic_eq_lem_4396 (fun _ : P ⊕ Z → Unit => 1) id) = 0 := by
  refine sum_eq_zero fun ω _ => ?_
  have := (F.tensorLiouvilleDef_10 (Sum.elim id (σ ω))).tensor_liouville_prop_lem_2 (A := Unit) (id : P ⊕ Z → P ⊕ Z)
  have e : core_arithmetic_prop_lem_1934 (A := Unit) (univ : Finset (P ⊕ Z)) = fun _ => 1 := funext fun z => by simp [core_arithmetic_prop_lem_1934]
  rw [e, Fintype.card_unit, Nat.cast_one, Real.log_one, mul_zero] at this
  rw [this, mul_zero]

theorem tensor_liouville_le_lem_210 [Inhabited P] {X : Type} [Fintype X] (f : Z → X → ℚ) (W : (P ⊕ Z → X) → ℚ) (s : Z → P) :
    F.val (core_arithmetic_eq_lem_4396 (CoreArithmeticNs226.val_lt_lem_128 f W) id) ≤ F.val (core_arithmetic_eq_lem_4396 W (Sum.elim id s)) := by
  refine le_trans ?_ (F.tensor_liouville_le_lem_2 (S := CoreArithmeticNs226.mvpoly_poly_le_of_submodule_lem Z (CoreArithmeticNs226.val_lt_lem_128 f W)) (prod_eq_lem_318 f W) (Sum.elim id s))
  exact F.tensor_liouville_le_of_prod_lem (Sum.elim id s) (CoreArithmeticNs226.val_lt_lem_128 f W) (CoreArithmeticNs226.mvpoly_poly_le_of_submodule_lem Z (CoreArithmeticNs226.val_lt_lem_128 f W)) (fun _ _ => 1) (fun _ a => a)
    (fun z => by rw [prod_const_one, one_mul]; rfl) id

theorem tensor_liouville_le_of_sum_lem_6 [Inhabited P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) {X : Type} [Fintype X]
    (f : Z → X → ℚ) (W : (P ⊕ Z → X) → ℚ) : F.val (core_arithmetic_eq_lem_4396 (CoreArithmeticNs226.val_lt_lem_128 f W) id) ≤ integrable_integral_eq_of_tendsto_lem F w σ (core_arithmetic_eq_lem_4396 W id) :=
  calc F.val (core_arithmetic_eq_lem_4396 (CoreArithmeticNs226.val_lt_lem_128 f W) id) = ∑ ω, w ω * F.val (core_arithmetic_eq_lem_4396 (CoreArithmeticNs226.val_lt_lem_128 f W) id) := by rw [← sum_mul, hw1, one_mul]
    _ ≤ _ := sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (tensor_liouville_le_lem_210 F f W (σ                               ω)) (hw ω)

def IsExpAbsSumNeZeroPred (w : Ω → ℝ) (G : ℝ) : Set (TensorSpectrum.PlacedSiteTensor ℚ (P ⊕ Z) × ℝ) :=
  {b | 0 < b.2 ∧ (b.1.f ≠ 0 → Real.exp (integrable_integral_eq_of_tendsto_lem F w σ (core_arithmetic_eq_lem_4396 b.1.f id) / G) ≤ b.2)}

theorem tensor_liouville_prop_of_sum_lem [Inhabited P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) {G : ℝ} (hG : 0 < G) :
    CoreArithmeticNs190 (F.expDef_16 id G) (IsExpAbsSumNeZeroPred F σ w G) where
  one := ⟨one_pos, fun _ => by
    show Real.exp (integrable_integral_eq_of_tendsto_lem F w σ (core_arithmetic_eq_lem_4396 (fun _ : P ⊕ Z → Unit => 1) id) / G) ≤ 1
    rw [tensor_liouville_eq_zero_lem_68, zero_div, Real.exp_zero]⟩
  mul b hb b' hb' := ⟨mul_pos hb.1 hb'.1, fun h => by
    have h₁ : b.1.f ≠ 0 := fun e => h (funext fun z => mul_eq_zero_of_left (congrFun e _) _)
    have h₂ : b'.1.f ≠ 0 := fun e => h (funext fun z => mul_eq_zero_of_right _ (congrFun e _))
    show Real.exp (integrable_integral_eq_of_tendsto_lem F w σ (core_arithmetic_eq_lem_4396 (tensorKronecker b.1.f b'.1.f) id) / G) ≤ b.2 * b'.2
    rw [tensor_liouville_eq_lem_408 F σ h₁ h₂, add_div, Real.exp_add]
    exact mul_le_mul (hb.2 h₁) (hb'.2 h₂) (Real.exp_pos _).le hb.1.le⟩
  pos b hb := hb.1
  le b hb f := by
    unfold LogPlacedTensorCost.expDef_16
    split_ifs with h
    · exact hb.1.le
    · have h₁ : b.1.f ≠ 0 := fun e => h (funext fun x => by simp [CoreArithmeticNs226.val_lt_lem_128, e])
      exact (Real.exp_le_exp.2 (div_le_div_of_nonneg_right (tensor_liouville_le_of_sum_lem_6 F σ hw hw1 f _) hG.le)).trans (hb.2 h₁)

omit [Fintype Z] [DecidableEq Z] in
theorem log_eq_lem_12 {G : ℝ} (hG : 0 < G) (x : CoreArithmeticNs444 P) :
    G * Real.log (F.expDef_16 id G (TensorSpectrum.mkPlacedTensor (push x.y x.T))) = F.val x := by
  have hx : F.val (core_arithmetic_eq_lem_4396 (push x.y x.T) id) = F.val x := F.push' x.y x.T id
  unfold LogPlacedTensorCost.expDef_16
  split_ifs with h
  · have h' : push x.y x.T = 0 := h
    rw [← hx, h', F.zero, Real.log_zero, mul_zero]
  · rw [Real.log_exp, mul_div_cancel₀ _ hG.ne', hx]

theorem tensor_liouville_le_of_sum_lem_4 [Inhabited P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) :
    ∃ G : LogPlacedTensorCost (P ⊕ Z), G.tensorLiouvilleDef_10 Sum.inl = F ∧ ∀ x, G.val x ≤ integrable_integral_eq_of_tendsto_lem F w σ x := by
  have hs : 0 < F.g (id : P → P) + 1 := by linarith [F.log_le_lem_16 (id : P → P)]
  obtain ⟨φ, hφ, hu, artin_galois_eq_lem_5610⟩ := (tensor_liouville_prop_of_sum_lem F σ hw hw1 hs).core_arithmetic_eq_lem_21352 (F.tensor_liouville_le_lem_16 id (by linarith) hs)
  obtain ⟨G, hG⟩ := LogPlacedTensorCost.log_eq_lem_30 hφ
  refine ⟨G.tensorLiouvilleDef_6 _ hs.le, LogPlacedTensorCost.ext (funext fun x => ?_), fun x => ?_⟩
  · rw [← log_eq_lem_12 F hs x, ← artin_galois_eq_lem_5610]
    exact congrArg (_ * ·) (hG _)
  · by_cases hT : x.T = 0
    · have : G.val x = 0 := (congrArg (fun T => G.val (core_arithmetic_eq_lem_4396 T x.y)) hT).trans (G.zero _)
      rw [LogPlacedTensorCost.tensor_liouville_le_lem_36, this, mul_zero]
      exact tensor_liouville_le_lem_20 F σ hw x
    · obtain ⟨t, ht⟩ := Function.ne_iff.1 (core_arithmetic_ne_zero_lem_100 hT x.y)
      have hle := hu (TensorSpectrum.mkPlacedTensor (push x.y x.T), Real.exp (integrable_integral_eq_of_tendsto_lem F w σ (core_arithmetic_eq_lem_4396 (push x.y x.T) id) / (F.g id + 1)))
        ⟨Real.exp_pos _, fun _ => le_rfl⟩
      rw [LogPlacedTensorCost.tensor_liouville_le_lem_36, hG, ← le_div_iff₀' hs, ← tensor_liouville_ne_zero_lem_22,
        Real.log_le_iff_le_exp (one_pos.trans_le (hφ.matrix_linear_le_lem_14 _ t ht))]
      exact hle

end finite

structure TensorLiouvilleFiniteNs (w : Ω → ℝ) (𝒞 : ∀ {Q : Type}, LogPlacedTensorCost Q → Prop) : Prop where
  comap : ∀ {Q Q' : Type} {F : LogPlacedTensorCost Q} (f : Q' → Q), 𝒞 F → 𝒞 (F.tensorLiouvilleDef_10 f)
  ext : ∀ {P Z : Type} [Fintype P] [DecidableEq P] [Inhabited P] [Fintype Z] [DecidableEq Z] (F : LogPlacedTensorCost P)
    (σ : Ω → Z → P), 𝒞 F → ∃ G : LogPlacedTensorCost (P ⊕ Z), 𝒞 G ∧ G.tensorLiouvilleDef_10 Sum.inl = F ∧ ∀ x, G.val x ≤ integrable_integral_eq_of_tendsto_lem F w σ x

theorem TensorLiouvilleFiniteNs.poly_tot_deg_mem_of_mvpoly_lem [Nonempty P] {𝒞 : ∀ {Q : Type}, LogPlacedTensorCost Q → Prop} (h𝒞 : TensorLiouvilleFiniteNs w 𝒞) (hF : 𝒞 F)
    (s : Finset (P ⊕ Z)) : ∃ G : LogPlacedTensorCost (P ⊕ Z), 𝒞 G ∧
      (∀ x : CoreArithmeticNs444 P, (∀ v, .inl (x.y v) ∈ s) → (G.tensorLiouvilleDef_10 Sum.inl).val x = F.val x) ∧
      ∀ x : CoreArithmeticNs444 (P ⊕ Z), (∀ v, x.y v ∈ s) → G.val x ≤ integrable_integral_eq_of_tendsto_lem F w σ x := by
  classical
  inhabit P
  let A := Option s.toLeft ⊕ Ω × s.toRight
  let ι : A → P := Sum.elim (fun o => o.elim default Subtype.val) fun q => σ q.1 q.2
  let ρ : P → A := fun p => .inl (if h : p ∈ s.toLeft then some ⟨p, h⟩ else none)
  let τ : P ⊕ Z → A ⊕ s.toRight := Sum.elim (fun p => .inl (ρ p))
    fun z => if h : z ∈ s.toRight then .inr ⟨z, h⟩ else .inl default
  have hρ : ∀ p, .inl p ∈ s → ι (ρ p) = p := fun p hp => by simp [ι, ρ, hp]
  obtain ⟨G, hmem, hG, hle⟩ := h𝒞.ext (F.tensorLiouvilleDef_10 ι) (fun ω (z : s.toRight) => (.inr (ω, z) : A)) (h𝒞.comap ι hF)
  refine ⟨G.tensorLiouvilleDef_10 τ, h𝒞.comap τ hmem, fun x hx => ?_, fun x hx => ?_⟩
  · have e : ι ∘ ρ ∘ x.y = x.y := funext fun v => hρ _ (hx v)
    calc ((G.tensorLiouvilleDef_10 τ).tensorLiouvilleDef_10 Sum.inl).val x = (G.tensorLiouvilleDef_10 Sum.inl).val (core_arithmetic_eq_lem_4396 x.T (ρ ∘ x.y)) := rfl
      _ = F.val (core_arithmetic_eq_lem_4396 x.T (ι ∘ ρ ∘ x.y)) := by rw [hG]; rfl
      _ = F.val x := by rw [e]
  · refine (hle (core_arithmetic_eq_lem_4396 x.T (τ ∘ x.y))).trans (le_of_eq (sum_congr rfl fun ω _ => ?_))
    have e : ι ∘ Sum.elim id (fun z : s.toRight => (.inr (ω, z) : A)) ∘ τ ∘ x.y = Sum.elim id (σ ω) ∘ x.y := by
      funext v
      have core_arithmetic_eq_lem_15176 := hx v
      simp only [Function.comp]
      rcases hy : x.y v with p | z <;> rw [hy] at core_arithmetic_eq_lem_15176
      · exact hρ p core_arithmetic_eq_lem_15176
      · simp [ι, τ, core_arithmetic_eq_lem_15176]
    exact congrArg (fun y => w ω * F.val (core_arithmetic_eq_lem_4396 x.T y)) e

theorem tensor_liouville_exists_lem_20 {Q : Type} (x : CoreArithmeticNs444 Q) : ∀ᶠ s : Finset Q in atTop, ∀ v, x.y v ∈ s := by
  classical
  filter_upwards [eventually_ge_atTop (univ.image x.y)] with s hs v
  exact hs (mem_image_of_mem _ (mem_univ v))

theorem TensorLiouvilleFiniteNs.tensor_liouville_iff_of_ideal_lem [Nonempty P] {𝒞 : ∀ {Q : Type}, LogPlacedTensorCost Q → Prop} (h𝒞 : TensorLiouvilleFiniteNs w 𝒞) (hmem : 𝒞 F) :
    ∃ G : LogPlacedTensorCost (P ⊕ Z), (∀ O, (∀ H : LogPlacedTensorCost (P ⊕ Z), 𝒞 H → H.TensorLiouvilleNs16 O) → G.TensorLiouvilleNs16 O) ∧ G.tensorLiouvilleDef_10 Sum.inl = F ∧
      ∀ x, G.val x ≤ integrable_integral_eq_of_tendsto_lem F w σ x := by
  classical
  choose H hH hF hle using h𝒞.poly_tot_deg_mem_of_mvpoly_lem F σ hmem
  let 𝒰 : Ultrafilter (Finset (P ⊕ Z)) := Ultrafilter.of atTop
  have h𝒰 : (𝒰 : Filter (Finset (P ⊕ Z))) ≤ atTop := Ultrafilter.of_le _
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ x, ∀ᶠ s in (𝒰 : Filter (Finset (P ⊕ Z))), (H s).val x ≤ integrable_integral_eq_of_tendsto_lem F w σ x := fun x =>
    ((tensor_liouville_exists_lem_20 x).filter_mono h𝒰).mono fun s hs => hle s x hs
  obtain ⟨G, hG, absDef_164⟩ := LogPlacedTensorCost.tendsto_eventually_lem_12 𝒰 H fun p q => ⟨_, (matrix_linear_eq_of_mvpoly_poly_lem_12 _).mono fun s hs =>
    div_le_div_of_nonneg_right hs (Real.log_nonneg one_le_two)⟩
  refine ⟨G, fun O h => absDef_164 O (.of_forall fun s => h _ (hH s)), LogPlacedTensorCost.ext (funext fun x => ?_),
    fun x => le_of_tendsto (hG x) (matrix_linear_eq_of_mvpoly_poly_lem_12 x)⟩
  refine tendsto_nhds_unique (hG (core_arithmetic_eq_lem_4396 x.T (Sum.inl ∘ x.y))) (tendsto_const_nhds.congr' ?_)
  exact ((tensor_liouville_exists_lem_20 (core_arithmetic_eq_lem_4396 x.T (Sum.inl ∘ x.y))).filter_mono h𝒰).mono fun s hs => (hF s x hs).symm

theorem tensor_liouville_le_of_sum_lem_8 [Nonempty P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) :
    ∃ G : LogPlacedTensorCost (P ⊕ Z), G.tensorLiouvilleDef_10 Sum.inl = F ∧ ∀ x, G.val x ≤ integrable_integral_eq_of_tendsto_lem F w σ x :=
  have all : TensorLiouvilleFiniteNs w fun _ => True :=
    ⟨fun _ _ => trivial, fun F σ _ => (tensor_liouville_le_of_sum_lem_4 F σ hw hw1).imp fun _ h => ⟨trivial, h⟩⟩
  (all.tensor_liouville_iff_of_ideal_lem F σ trivial).imp fun _ h => h.2

theorem tensor_liouville_le_of_sum_lem_2 [IsEmpty P] (hw1 : ∑ ω, w ω = 1) : ∃ G : LogPlacedTensorCost (P ⊕ Z), (∀ O, F.TensorLiouvilleNs16 O → G.TensorLiouvilleNs16 O) ∧
    G.tensorLiouvilleDef_10 Sum.inl = F ∧ ∀ x, G.val x ≤ integrable_integral_eq_of_tendsto_lem F w σ x := by
  rcases isEmpty_or_nonempty Ω with h_step_hyp_61992 | ⟨⟨h_step_hyp_41136⟩⟩
  · simp at hw1
  refine ⟨F.tensorLiouvilleDef_10 (Sum.elim id (σ h_step_hyp_41136)), fun O h => LogPlacedTensorCost.TensorLiouvilleNs16.tensorLiouvilleDef_10 h _, LogPlacedTensorCost.ext rfl, fun x => le_of_eq ?_⟩
  rw [← one_mul (LogPlacedTensorCost.val _ x), ← hw1, sum_mul]
  exact sum_congr rfl fun ω _ => congrArg (fun y => w ω * F.val (core_arithmetic_eq_lem_4396 x.T y)) (Subsingleton.elim ..)

theorem tensor_liouville_le_of_sum_lem [IsEmpty P] (hw1 : ∑ ω, w ω = 1) :
    ∃ G : LogPlacedTensorCost (P ⊕ Z), G.tensorLiouvilleDef_10 Sum.inl = F ∧ ∀ x, G.val x ≤ integrable_integral_eq_of_tendsto_lem F w σ x :=
  (tensor_liouville_le_of_sum_lem_2 F σ hw1).imp fun _ h => h.2

end PlacedTensorLiouville.CoreArithmeticNs144
