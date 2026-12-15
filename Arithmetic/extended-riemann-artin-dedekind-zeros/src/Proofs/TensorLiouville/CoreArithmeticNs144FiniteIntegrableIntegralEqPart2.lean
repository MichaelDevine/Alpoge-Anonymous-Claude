module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleExtPart2
public import Proofs.CoreArithmetic.CoreArithmeticNs144CoreArithmeticNs190Part2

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

theorem tensor_liouville_ne_zero_lem_22 (x : CoreArithmeticNs444 (P ⊕ Z)) : integrable_integral_eq_of_tendsto_lem F w σ (core_arithmetic_eq_lem_4396 (push x.y x.T) id) = integrable_integral_eq_of_tendsto_lem F w σ x := by
  simp only [integrable_integral_eq_of_tendsto_lem, LogPlacedTensorCost.push']; rfl

theorem tensor_liouville_eq_lem_408 {X Y : P ⊕ Z → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
    {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) :
    integrable_integral_eq_of_tendsto_lem F w σ (core_arithmetic_eq_lem_4396 (tensorKronecker S T) id) = integrable_integral_eq_of_tendsto_lem F w σ (core_arithmetic_eq_lem_4396 S id) + integrable_integral_eq_of_tendsto_lem F w σ (core_arithmetic_eq_lem_4396 T id) := by
  simp only [integrable_integral_eq_of_tendsto_lem, ← sum_add_distrib, ← mul_add]
  exact sum_congr rfl fun ω _ => by rw [LogPlacedTensorCost.mul _ S T id hS hT]

theorem tensor_liouville_eq_zero_lem_68 : integrable_integral_eq_of_tendsto_lem F w σ (core_arithmetic_eq_lem_4396 (fun _ : P ⊕ Z → Unit => 1) id) = 0 := by
  have : (fun _ : P ⊕ Z → Unit => (1 : ℚ)) = core_arithmetic_prop_lem_1934 (A := Unit) univ :=
    funext fun z => by simp [core_arithmetic_prop_lem_1934]
  simp [integrable_integral_eq_of_tendsto_lem, this, LogPlacedTensorCost.tensor_liouville_prop_lem_2]

theorem tensor_liouville_le_lem_210 [Inhabited P] {X : Type} [Fintype X] (f : Z → X → ℚ) (W : (P ⊕ Z → X) → ℚ)
    (s : Z → P) : F.val (core_arithmetic_eq_lem_4396 (CoreArithmeticNs226.val_lt_lem_128 f W) id) ≤ F.val (core_arithmetic_eq_lem_4396 W (Sum.elim id s)) :=
  (F.tensor_liouville_le_of_prod_lem (Sum.elim id s) _ (CoreArithmeticNs226.mvpoly_poly_le_of_submodule_lem Z (CoreArithmeticNs226.val_lt_lem_128 f W)) (fun _ _ => 1) (fun _ x => x)
    (fun z => by simp [CoreArithmeticNs226.mvpoly_poly_le_of_submodule_lem]) id).trans (F.tensor_liouville_le_lem_2 (prod_eq_lem_318 f W) _)

def IsExpAbsSumNeZeroPred (w : Ω → ℝ) (G : ℝ) : Set (TensorSpectrum.PlacedSiteTensor ℚ (P ⊕ Z) × ℝ) :=
  {b | 0 < b.2 ∧ (b.1.f ≠ 0 → Real.exp (integrable_integral_eq_of_tendsto_lem F w σ (core_arithmetic_eq_lem_4396 b.1.f id) / G) ≤ b.2)}

theorem tensor_liouville_prop_of_sum_lem [Inhabited P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) {G : ℝ} (hG : 0 < G) :
    CoreArithmeticNs190 (F.expDef_16 id G) (IsExpAbsSumNeZeroPred F σ w G) where
  one := ⟨one_pos, fun _ => by
    show Real.exp (integrable_integral_eq_of_tendsto_lem F w σ (core_arithmetic_eq_lem_4396 (fun _ : P ⊕ Z → Unit => (1 : ℚ)) id) / G) ≤ 1
    rw [tensor_liouville_eq_zero_lem_68, zero_div, Real.exp_zero]⟩
  mul a ha b hb := by
    refine ⟨mul_pos ha.1 hb.1, fun h => ?_⟩
    change TensorSpectrum.tensorKronecker a.1.f b.1.f ≠ 0 at h
    have h1 : a.1.f ≠ 0 := fun e => h (funext fun z => by simp [TensorSpectrum.tensorKronecker, e])
    have h2 : b.1.f ≠ 0 := fun e => h (funext fun z => by simp [TensorSpectrum.tensorKronecker, e])
    change Real.exp (integrable_integral_eq_of_tendsto_lem F w σ (core_arithmetic_eq_lem_4396 (tensorKronecker a.1.f b.1.f) id) / G) ≤ a.2 * b.2
    rw [tensor_liouville_eq_lem_408 F σ h1 h2, add_div, Real.exp_add]
    exact mul_le_mul (ha.2 h1) (hb.2 h2) (Real.exp_pos _).le ha.1.le
  pos b hb := hb.1
  le b hb f := by
    unfold LogPlacedTensorCost.expDef_16
    split_ifs with h0
    · exact hb.1.le
    have hW : b.1.f ≠ 0 := fun e => h0 (funext fun x => by simp [CoreArithmeticNs226.val_lt_lem_128, e])
    refine le_trans (Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ hG.le)) (hb.2 hW)
    calc F.val (core_arithmetic_eq_lem_4396 (CoreArithmeticNs226.val_lt_lem_128 f b.1.f) id) = ∑ ω, w ω * F.val (core_arithmetic_eq_lem_4396 (CoreArithmeticNs226.val_lt_lem_128 f b.1.f) id) := by
          rw [← sum_mul, hw1, one_mul]
      _ ≤ integrable_integral_eq_of_tendsto_lem F w σ (core_arithmetic_eq_lem_4396 b.1.f id) :=
          sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (tensor_liouville_le_lem_210 F f b.1.f (σ ω)) (hw ω)

omit [Fintype Z] [DecidableEq Z] in
theorem log_eq_lem_12 {G : ℝ} (hG : 0 < G) (x : CoreArithmeticNs444 P) :
    G * Real.log (F.expDef_16 id G (TensorSpectrum.mkPlacedTensor (push x.y x.T))) = F.val x := by
  have e : F.val (core_arithmetic_eq_lem_4396 (push x.y x.T) id) = F.val x := F.push' x.y x.T id
  unfold LogPlacedTensorCost.expDef_16
  split_ifs with h
  · change push x.y x.T = 0 at h
    rw [Real.log_zero, mul_zero, ← e, h, F.zero]
  · rw [Real.log_exp, mul_div_cancel₀ _ hG.ne']; exact e

theorem tensor_liouville_le_of_sum_lem_4 [Inhabited P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) :
    ∃ G : LogPlacedTensorCost (P ⊕ Z), G.tensorLiouvilleDef_10 Sum.inl = F ∧ ∀ x, G.val x ≤ integrable_integral_eq_of_tendsto_lem F w σ x := by
  obtain ⟨s, hg, hs⟩ : ∃ s, F.g (id : P → P) ≤ s ∧ 0 < s :=
    ⟨_, le_add_of_nonneg_right zero_le_one, by linarith [F.log_le_lem_16 (id : P → P)]⟩
  obtain ⟨φ, h', hb, artin_galois_eq_lem_5610⟩ := (tensor_liouville_prop_of_sum_lem F σ hw hw1 hs).core_arithmetic_eq_lem_21352 (F.tensor_liouville_le_lem_16 id hg hs)
  obtain ⟨H, hH⟩ := LogPlacedTensorCost.log_eq_lem_30 h'
  refine ⟨H.tensorLiouvilleDef_6 s hs.le, LogPlacedTensorCost.ext (funext fun x => ?_), fun x => ?_⟩
  · show s * H.val _ = F.val x
    rw [hH]
    exact (congrArg (fun r => s * Real.log r) (artin_galois_eq_lem_5610 (TensorSpectrum.mkPlacedTensor (push x.y x.T)))).trans
      (log_eq_lem_12 F hs x)
  show s * H.val x ≤ _
  rw [hH x]
  by_cases hT : x.T = 0
  · have : push x.y x.T = 0 := funext fun z => by simp [push, hT]
    rw [this, h'.zero, Real.log_zero, mul_zero]
    exact tensor_liouville_le_lem_20 F σ hw x
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (core_arithmetic_ne_zero_lem_100 hT x.y)
  have h1 := h'.matrix_linear_le_lem_14 _ t ht
  have := hb (TensorSpectrum.mkPlacedTensor (push x.y x.T), Real.exp (integrable_integral_eq_of_tendsto_lem F w σ x / s))
    ⟨Real.exp_pos _, fun _ => (congrArg (fun m => Real.exp (m / s)) (tensor_liouville_ne_zero_lem_22 F σ x)).le⟩
  rw [← le_div_iff₀' hs, Real.log_le_iff_le_exp (by linarith)]
  exact this

end finite

structure TensorLiouvilleFiniteNs (w : Ω → ℝ) (𝒞 : ∀ {Q : Type}, LogPlacedTensorCost Q → Prop) : Prop where
  comap : ∀ {Q Q' : Type} {F : LogPlacedTensorCost Q} (f : Q' → Q), 𝒞 F → 𝒞 (F.tensorLiouvilleDef_10 f)
  ext : ∀ {P Z : Type} [Fintype P] [DecidableEq P] [Inhabited P] [Fintype Z] [DecidableEq Z]
    (F : LogPlacedTensorCost P) (σ : Ω → Z → P), 𝒞 F →
      ∃ G : LogPlacedTensorCost (P ⊕ Z), 𝒞 G ∧ G.tensorLiouvilleDef_10 Sum.inl = F ∧ ∀ x, G.val x ≤ integrable_integral_eq_of_tendsto_lem F w σ x

theorem TensorLiouvilleFiniteNs.poly_tot_deg_mem_of_mvpoly_lem [Nonempty P] {𝒞 : ∀ {Q : Type}, LogPlacedTensorCost Q → Prop} (h𝒞 : TensorLiouvilleFiniteNs w 𝒞)
    (hF : 𝒞 F) (s : Finset (P ⊕ Z)) : ∃ G : LogPlacedTensorCost (P ⊕ Z), 𝒞 G ∧
      (∀ x : CoreArithmeticNs444 P, (∀ v, .inl (x.y v) ∈ s) → (G.tensorLiouvilleDef_10 Sum.inl).val x = F.val x) ∧
      ∀ x : CoreArithmeticNs444 (P ⊕ Z), (∀ v, x.y v ∈ s) → G.val x ≤ integrable_integral_eq_of_tendsto_lem F w σ x := by
  classical
  let ρ : P → Option s.toLeft := fun p => if h : .inl p ∈ s then some ⟨p, mem_toLeft.2 h⟩ else none
  let ι : Option s.toLeft ⊕ Ω × s.toRight → P :=
    Sum.elim (fun o => o.elim (Classical.arbitrary P) (·.1)) fun q => σ q.1 q.2.1
  let τ : P ⊕ Z → (Option s.toLeft ⊕ Ω × s.toRight) ⊕ s.toRight :=
    Sum.elim (fun p => .inl (.inl (ρ p)))
    fun z => if h : .inr z ∈ s then .inr ⟨z, mem_toRight.2 h⟩ else .inl (.inl none)
  obtain ⟨G, hG, h1, h2⟩ := h𝒞.ext (F.tensorLiouvilleDef_10 ι) (fun ω z => .inr (ω, z)) (h𝒞.comap ι hF)
  refine ⟨G.tensorLiouvilleDef_10 τ, h𝒞.comap τ hG, fun x hx => ?_, fun x hx => ?_⟩
  · refine (congrArg (fun K : LogPlacedTensorCost _ => K.val {x with y := fun v => .inl (ρ (x.y v))}) h1).trans
      (congrArg (fun y => F.val {x with y := y}) (funext fun v => ?_))
    simp [ι, ρ, hx v]
  refine (h2 _).trans_eq (sum_congr rfl fun ω _ =>
    congrArg (w ω * ·) (congrArg (fun y => F.val {x with y := y}) (funext fun v => ?_)))
  have := hx v
  dsimp only [Function.comp_apply]
  generalize x.y v = u at this ⊢
  cases u <;> simp [ι, ρ, τ, this]

theorem tensor_liouville_exists_lem_20 {Q : Type} (x : CoreArithmeticNs444 Q) : ∀ᶠ s : Finset Q in atTop, ∀ v, x.y v ∈ s := by
  classical
  exact (eventually_ge_atTop (univ.image x.y)).mono fun s hs v =>
    hs (mem_image_of_mem _ (mem_univ v))

theorem TensorLiouvilleFiniteNs.tensor_liouville_iff_of_ideal_lem [Nonempty P] {𝒞 : ∀ {Q : Type}, LogPlacedTensorCost Q → Prop} (h𝒞 : TensorLiouvilleFiniteNs w 𝒞)
    (hmem : 𝒞 F) : ∃ G : LogPlacedTensorCost (P ⊕ Z), (∀ O, (∀ H : LogPlacedTensorCost (P ⊕ Z), 𝒞 H → H.TensorLiouvilleNs16 O) → G.TensorLiouvilleNs16 O) ∧
      G.tensorLiouvilleDef_10 Sum.inl = F ∧ ∀ x, G.val x ≤ integrable_integral_eq_of_tendsto_lem F w σ x := by
  choose PolynomialRingsNs1066 hC hA hB using h𝒞.poly_tot_deg_mem_of_mvpoly_lem F σ hmem
  let 𝒰 := Ultrafilter.of (atTop : Filter (Finset (P ⊕ Z)))
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ x : CoreArithmeticNs444 (P ⊕ Z), ∀ᶠ s in (𝒰 : Filter (Finset (P ⊕ Z))), ∀ v, x.y v ∈ s :=
    fun x => Ultrafilter.of_le _ (tensor_liouville_exists_lem_20 x)
  obtain ⟨G, hG, hMod⟩ := LogPlacedTensorCost.tendsto_eventually_lem_12 𝒰 PolynomialRingsNs1066 fun p q =>
    ⟨_, (matrix_linear_eq_of_mvpoly_poly_lem_12 (core_arithmetic_eq_lem_4396 (core_arithmetic_prop_lem_1934 (A := Bool) (univ : Finset (Fin 2))) ![p, q])).mono fun s hs =>
      div_le_div_of_nonneg_right (hB s _ hs) (Real.log_nonneg one_le_two)⟩
  refine ⟨G, fun O hO => hMod O (.of_forall fun i => hO _ (hC i)), LogPlacedTensorCost.ext (funext fun x => ?_),
    fun x => le_of_tendsto (hG x) ((matrix_linear_eq_of_mvpoly_poly_lem_12 x).mono fun s hs => hB s x hs)⟩
  exact tendsto_nhds_unique (hG _)
    (tendsto_const_nhds.congr' ((matrix_linear_eq_of_mvpoly_poly_lem_12 {x with y := Sum.inl ∘ x.y}).mono fun s hs =>
      (hA s x hs).symm))

theorem tensor_liouville_le_of_sum_lem_8 [Nonempty P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) :
    ∃ G : LogPlacedTensorCost (P ⊕ Z), G.tensorLiouvilleDef_10 Sum.inl = F ∧ ∀ x, G.val x ≤ integrable_integral_eq_of_tendsto_lem F w σ x :=
  let ⟨G, _, h⟩ := TensorLiouvilleFiniteNs.tensor_liouville_iff_of_ideal_lem (𝒞 := fun _ => True) F σ
    ⟨fun _ _ => trivial, fun F σ _ => (tensor_liouville_le_of_sum_lem_4 F σ hw hw1).imp fun _ h => ⟨trivial, h⟩⟩ trivial
  ⟨G, h⟩

theorem tensor_liouville_le_of_sum_lem_2 [IsEmpty P] (hw1 : ∑ ω, w ω = 1) : ∃ G : LogPlacedTensorCost (P ⊕ Z),
    (∀ O, F.TensorLiouvilleNs16 O → G.TensorLiouvilleNs16 O) ∧ G.tensorLiouvilleDef_10 Sum.inl = F ∧ ∀ x, G.val x ≤ integrable_integral_eq_of_tendsto_lem F w σ x := by
  obtain ⟨h_step_hyp_41136, -, -⟩ := exists_ne_zero_of_sum_ne_zero (hw1.trans_ne one_ne_zero)
  have key : ∀ (f g : P ⊕ Z → P) x, (F.tensorLiouvilleDef_10 f).val x = (F.tensorLiouvilleDef_10 g).val x :=
    fun f g x => congrArg (fun y => F.val {x with y := y}) (Subsingleton.elim _ _)
  refine ⟨F.tensorLiouvilleDef_10 (Sum.elim id (σ h_step_hyp_41136)), fun O h => h.tensorLiouvilleDef_10 _,
    LogPlacedTensorCost.ext (funext fun x => congrArg (fun y => F.val {x with y := y}) (Subsingleton.elim _ _)),
    fun x => ?_⟩
  rw [integrable_integral_eq_of_tendsto_lem, ← one_mul ((F.tensorLiouvilleDef_10 _).val x), ← hw1, sum_mul]
  exact (sum_congr rfl fun ω _ => congrArg (w ω * ·) (key _ _ x)).le

theorem tensor_liouville_le_of_sum_lem [IsEmpty P] (hw1 : ∑ ω, w ω = 1) :
    ∃ G : LogPlacedTensorCost (P ⊕ Z), G.tensorLiouvilleDef_10 Sum.inl = F ∧ ∀ x, G.val x ≤ integrable_integral_eq_of_tendsto_lem F w σ x :=
  (tensor_liouville_le_of_sum_lem_2 F σ hw1).imp fun _ h => h.2

end PlacedTensorLiouville.CoreArithmeticNs144
