module

public import Proofs.ConvexMeasure.HeightsConvexMeasureLePart17
public import Proofs.ConvexMeasure.HeightsConvexMeasureExistsPart5
public import Proofs.ConvexMeasure.PlaceConvexMeasureLePart2
public import Proofs.ConvexMeasure.HeightsZmodEq336Part2
public import Proofs.ConvexMeasure.MatrixLinearNs1650CardProdLePart2
public import Proofs.ConvexMeasure.MatrixLinearNs1650CombinatoricsGraphNs34
public import Proofs.ConvexMeasure.HeightsCoprime2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.MatrixLinearNs1650
open Heights Heights.ConvexMeasureNs30 ConvexMeasureNs2062

variable {R : ConvexMeasureNs2052}

def convexMeasureDef_238 (S : ConvexMeasureNs30 R) (hn : 0 < R.n) : ConvexMeasureNs908 R (fun _ => 1) (fun _ => 1) fun _ => 2 :=
  S.coprimeDef_2 hn (fun _ => ⟨one_pos, le_rfl, rfl, Nat.coprime_one_left 1⟩) (ConvexMeasureNs2052.abs_eq_lem_138 _)

structure Data2 (X : WittSubspaceNs304) (R : ConvexMeasureNs2052) (τ : Fin 7 → ℝ≥0) where
  S : CombinatoricsGraphNs34 X R
  hn : 0 < R.n
  hτ : ∀ l, 0 < τ l ∧ τ l < 2
  Z : MatrixLinearNs1586 R.n → convexMeasureDef_416
  val_fld_160 : R.ConvexMeasureNs52 Z (card_prod_le_lem_38 R τ)
  E : ∀ p : ℕ × Nat.Primes, MatrixLinearNs1586 R.n → towerBound → ZMod ((p.2 : ℕ) ^ R.n)
  hat : R.ConvexMeasureNs1482 Z E

namespace Data2
variable {X : WittSubspaceNs304} {τ : Fin 7 → ℝ≥0} (d : Data2 X R τ)

abbrev T : ConvexMeasureNs30 R := d.S.toConvexMeasureNs30
def s : ℝ := √d.T.κ
def IsConvexMeasureExistsPred2 (y : ArtinGaloisNs1088 convexMeasureDef_58) (s t : WittSubspaceNs122 R.n → ℝ≥0) : d.T.X := convexMeasureDef_606 (convexMeasureDef_238 d.T d.hn) d.Z y s t
def convexMeasureDef_8 (y : ArtinGaloisNs1088 convexMeasureDef_58) : d.T.X := d.IsConvexMeasureExistsPred2 y (fun β => τ β.core_arithmetic_mem_lem_6) 0
def val (x : CoreArithmeticModNs (ArtinGaloisNs1088 convexMeasureDef_58) R.n) : d.T.ConvexMeasureStruct42 := (d.T.IsCoreArithmeticEqPred10 (d.IsConvexMeasureExistsPred2 x.y x.s x.t)).step (x.β * d.s)
def CoreArithmeticNs236 (z : ArtinGaloisNs1088 convexMeasureDef_58) : Set d.T.ConvexMeasureStruct42 := {U | ∃ V, d.T.IsSubmoduleIffPred V = U ∧ d.T.CoreArithmeticNs236 (d.convexMeasureDef_8 z) V}
def primeDef_258 (u : ℕ → ℕ) (g : ℝ) (U U' : d.T.ConvexMeasureStruct42) : ℝ :=
    d.T.mvpolyPolySuppDef u (g * d.s) (d.T.core_arithmetic_eq_zero_lem_8 U) (d.T.core_arithmetic_eq_zero_lem_8 U') / d.s
def σ (p : ℕ × Nat.Primes) : ℝ := √(d.T.abs_ne_zero_lem_140 p.1)

theorem sqrt_lt_lem_12 : 0 < d.s :=
  Real.sqrt_pos.2 d.T.val_fld_4552

include d in
theorem convex_measure_eq_lem_5952 : ConvexMeasureNs1540 R τ 0 :=
  convex_measure_eq_lem_3344 fun l => (d.hτ l).1

variable {y z : ArtinGaloisNs1088 convexMeasureDef_58} {u : ℕ → ℕ} {g : ℝ}

theorem top (hy : ConvexMeasureNs1540 R τ y) : d.T.matrixLinearDef_14.Top (P₀ R) (d.convexMeasureDef_8 y) :=
  convex_measure_eq_lem_1272 (W := convexMeasureDef_238 d.T d.hn) d.hn d.hτ d.val_fld_160 hy witt_subspace_eq_lem_2346.1 witt_subspace_eq_lem_2346.2

theorem convex_measure_eq_lem_1436 (hy : ConvexMeasureNs1540 R τ y) {s t : WittSubspaceNs122 R.n → ℝ≥0} (h : ∀ β, s β ≤ t β ∨ y β.core_arithmetic_mem_lem_6 = 0) :
    d.IsConvexMeasureExistsPred2 y s t = d.IsConvexMeasureExistsPred2 0 s t :=
  convex_measure_eq_lem_176 d.hn d.hτ d.val_fld_160 hy h

theorem convex_measure_eq_lem_7214 (hy : ConvexMeasureNs1540 R τ y) (s s' t t' : WittSubspaceNs122 R.n → ℝ≥0) :
    d.IsConvexMeasureExistsPred2 y (s + s') (t + t') = d.IsConvexMeasureExistsPred2 y s t ⊞ d.IsConvexMeasureExistsPred2 y s' t' :=
  convex_measure_eq_lem_5718 d.hn d.hτ d.val_fld_160 hy s s' t t'

theorem convex_measure_eq_lem_1706 (hy : ConvexMeasureNs1540 R τ y) (ξ : ℝ≥0) (s t : WittSubspaceNs122 R.n → ℝ≥0) :
    d.IsConvexMeasureExistsPred2 y (ξ • s) (ξ • t) = ξ • d.IsConvexMeasureExistsPred2 y s t :=
  convex_measure_iff_lem_204 d.hn d.hτ d.val_fld_160 hy ξ s t

theorem convex_measure_eq_lem_2358 (hy : ConvexMeasureNs1540 R τ y) (s t : WittSubspaceNs122 R.n → ℝ≥0) :
    d.T.D (d.IsConvexMeasureExistsPred2 y s t) = tensorLiouvilleDef_126 (d.IsConvexMeasureExistsPred2 y s t) (d.convexMeasureDef_8 y) :=
  convex_measure_eq_zero_lem_448 (W := convexMeasureDef_238 d.T d.hn) d.hn d.hτ d.val_fld_160 hy s t

theorem convex_measure_eq_zero_lem_606 (hy : ConvexMeasureNs1540 R τ y) (s t : WittSubspaceNs122 R.n → ℝ≥0) : tensorLiouvilleDef_126 (d.IsConvexMeasureExistsPred2 y s 0) (d.IsConvexMeasureExistsPred2 y 0 t) = 0 :=
  convex_measure_eq_zero_lem_662 d.hn d.hτ d.val_fld_160 hy s t

theorem convex_measure_eq_lem_4730 (hy : ConvexMeasureNs1540 R τ y) (t : WittSubspaceNs122 R.n → ℝ≥0) :
    d.T.matrixLinearDef_14.ConvexMeasureNs108 (P₀ R) (d.convexMeasureDef_8 y) (d.IsConvexMeasureExistsPred2 y 0 t) :=
  convex_measure_prop_lem_1290 (W := convexMeasureDef_238 d.T d.hn) d.hn d.val_fld_160 hy witt_subspace_eq_lem_2346.1 (witt_subspace_eq_lem_2346.2 ▸ one_pos) _ _ _ _

theorem convex_measure_eq_lem_6546 (hy : ConvexMeasureNs1540 R τ y) (s t : WittSubspaceNs122 R.n → ℝ≥0) :
    d.T.PolynomialRingsNs6 (d.IsConvexMeasureExistsPred2 y s t) fun p => d.T.ζ p (matrix_linear_exists_lem (tensor_liouville_le_lem_2 p.1 ((p.2 : ℕ) ^ R.n) y) (d.E p)) (wt s t) :=
  d.T.convex_measure_eq_lem_6842 (fun α => ⟨_, (convex_measure_eq_lem_1368 d.val_fld_160 hy).core_arithmetic_prop_lem_3572 α⟩) (convex_measure_eq_lem_3522 d.hat) _

theorem cont_eq_lem {x : CoreArithmeticModNs (ArtinGaloisNs1088 convexMeasureDef_58) R.n} (hy : ConvexMeasureNs1540 R τ x.y) (hx : x.MatrixLinearProductsNs) :
    Continuous fun c => PlacedTensorLiouville.val ((d.T.IsCoreArithmeticEqPred10 (d.IsConvexMeasureExistsPred2 x.y x.s x.t)).step c) :=
  (d.convex_measure_eq_lem_6546 hy _ _).cont_eq_lem_388 ((convex_measure_iff_lem_350 d.hn d.hτ d.val_fld_160 hy).not.2 (not_and_or.2 hx)) <|
    (d.S.normal.and (convex_measure_eq_lem_3522 d.hat).1).mono fun _ h => h.1 _ _ h.2

theorem convex_measure_mem_lem_66 (x : CoreArithmeticModNs (ArtinGaloisNs1088 convexMeasureDef_58) R.n) (hy : ConvexMeasureNs1540 R τ x.y) (hx : x.MatrixLinearProductsNs) :
    d.val x ∈ d.CoreArithmeticNs236 x.y := by
  have e : d.T.convexMeasureDef_440 (d.IsConvexMeasureExistsPred2 x.y x.s x.t) (d.convexMeasureDef_8 x.y) = d.T.D _ := (d.top hy _).antisymm <|
    (d.convex_measure_eq_lem_2358 hy _ _).trans_le (d.T.matrixLinearDef_14.core_arithmetic_le_lem_6208 _ _ _ ConvexMeasureNs30.witt_subspace_eq_lem_2346.1)
  obtain ⟨V, hV, h⟩ := d.T.matrix_linear_exists_of_submodule_norm_lem _ (d.cont_eq_lem hy hx).continuousAt (d.top hy) e
  exact ⟨V, hV, h _ (d.top hy) e⟩

theorem convex_measure_eq_lem_7500 (y : ArtinGaloisNs1088 ℤ) : d.CoreArithmeticNs236 (fun l => (y l : convexMeasureDef_58)) = d.CoreArithmeticNs236 0 :=
  Set.ext fun _ => exists_congr fun _ => and_congr_right fun _ => d.T.convex_measure_iff_lem_238 <|
    convex_measure_eq_lem_7344 (W := convexMeasureDef_238 d.T d.hn) d.hn d.hτ d.val_fld_160 (ConvexMeasureNs30.tensorLiouvilleDef_6 _)
      ConvexMeasureNs30.witt_subspace_eq_lem_2346.1 ConvexMeasureNs30.witt_subspace_eq_lem_2346.2 y

theorem IsMatrixCoeffMatrixEqZeroPred (t : WittSubspaceNs122 R.n → ℝ≥0) (U : d.T.ConvexMeasureStruct42) 
    (h : ∀ β, U ≤ d.val ⟨0, 0, Pi.single β 1, 0⟩) :
    U ≤ d.val ⟨0, 0, t, 0⟩ := by
  let P := fun t => U ≤ (d.T.IsCoreArithmeticEqPred10 (d.IsConvexMeasureExistsPred2 0 0 t)).step 0
  have hz : P 0 := by
    have h0 : d.IsConvexMeasureExistsPred2 0 0 0 = 0 := (convex_measure_iff_lem_350 d.hn d.hτ d.val_fld_160 d.convex_measure_eq_lem_5952).2 ⟨rfl, rfl⟩
    show U ≤ _
    rw [h0, d.T.convex_measure_eq_lem_4810.mvpoly_poly_eq_lem_20, FilteredRingGrading.convex_measure_ne_zero_lem_168]; simp
  have e : t = ∑ β, t β • Pi.single β 1 := by ext; simp [Pi.single_apply]
  show U ≤ (d.T.IsCoreArithmeticEqPred10 (d.IsConvexMeasureExistsPred2 0 0 t)).step (0 * d.s)
  rw [zero_mul, e]
  refine Finset.sum_induction _ P (fun a b ha hb => ?_) hz fun β _ => ?_
  · have := d.convex_measure_eq_lem_7214 d.convex_measure_eq_lem_5952 0 0 a b
    rw [add_zero] at this
    show U ≤ _
    rw [this, d.T.convex_measure_eq_lem_4810.box, ← add_zero (0 : ℝ)]
    exact (le_inf ha hb).trans (FilteredRingGrading.convex_measure_le_lem_2156 _ _ _ _)
  rcases eq_or_ne (t β) 0 with h0 | h0
  · rwa [h0, zero_smul]
  have := d.convex_measure_eq_lem_1706 d.convex_measure_eq_lem_5952 (t β) 0 (Pi.single β 1)
  rw [smul_zero] at this
  show U ≤ _
  rw [this, d.T.convex_measure_eq_lem_4810.smul, FilteredRingGrading.convex_measure_eq_lem_7182 h0, zero_div]
  simpa [val] using h β

theorem convex_measure_eq_lem_5740 (hu : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R) (hg : 0 ≤ g) (V V' : d.T.MatrixLinearNs1734) :
    d.primeDef_258 u g (d.T.IsSubmoduleIffPred V) (d.T.IsSubmoduleIffPred V') = d.T.mvpolyPolySuppDef u (g * d.s) V V' / d.s := by
  rw [primeDef_258, d.T.convex_measure_eq_lem_5342 hu (mul_nonneg hg d.sqrt_lt_lem_12.le) (d.T.convex_measure_eq_lem_5514 _) (d.T.convex_measure_eq_lem_5514 _)]

theorem convex_measure_le_lem_498 (U U' : d.T.ConvexMeasureStruct42) (hu : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R) (hg : 0 ≤ g) :
    d.primeDef_258 u g U U' ≤ (CoreArithmeticNs226.fin u).depth R * g * rel U U' := by
  have h := d.T.witt_subspace_le_lem_564 hu (mul_nonneg hg d.sqrt_lt_lem_12.le) (d.T.core_arithmetic_eq_zero_lem_8 U) (d.T.core_arithmetic_eq_zero_lem_8 U')
  rw [d.T.convex_measure_eq_lem_5514, d.T.convex_measure_eq_lem_5514] at h
  rw [primeDef_258, div_le_iff₀ d.sqrt_lt_lem_12]
  exact h.trans_eq (by ring)

theorem convex_measure_le_lem_3112 (U U' h_step_hyp_4496 : d.T.ConvexMeasureStruct42) (hu : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R) (hg : 0 ≤ g) :
    d.primeDef_258 u g U h_step_hyp_4496 ≤ d.primeDef_258 u g U U' + d.primeDef_258 u g U' h_step_hyp_4496 := by
  rw [primeDef_258, primeDef_258, primeDef_258, ← add_div]
  exact div_le_div_of_nonneg_right (d.T.convex_measure_le_lem_3394 hu (mul_nonneg hg d.sqrt_lt_lem_12.le) ..) d.sqrt_lt_lem_12.le

theorem convex_measure_le_lem_1374 (U' : d.T.ConvexMeasureStruct42) (hu : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R) (hg : 0 ≤ g) (hz : ConvexMeasureNs1540 R τ z) :
    ∀ U₁ ∈ d.CoreArithmeticNs236 z, ∀ U₂ ∈ d.CoreArithmeticNs236 z,
      d.primeDef_258 u g (U₁ ⊔ U₂) U' ≤ d.primeDef_258 u g U₁ U' + d.primeDef_258 u g U₂ U' := by
  rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
  rw [← d.T.convex_measure_eq_lem_5514 U', ← d.T.convex_measure_eq_lem_4752, d.convex_measure_eq_lem_5740 hu hg, d.convex_measure_eq_lem_5740 hu hg, d.convex_measure_eq_lem_5740 hu hg, ← add_div]
  refine div_le_div_of_nonneg_right ?_ d.sqrt_lt_lem_12.le
  simpa [(h.convex_measure_eq_zero_lem_4 (d.top hz) h').2.2] using h.1.convex_measure_le_lem_860 h'.1 hu (mul_nonneg hg d.sqrt_lt_lem_12.le) _

theorem convex_measure_le_lem_662 (U' : d.T.ConvexMeasureStruct42) (hu : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R) (hg : 0 ≤ g) (hz : ConvexMeasureNs1540 R τ z) :
    ∀ U₁ ∈ d.CoreArithmeticNs236 z, ∀ U₂ ∈ d.CoreArithmeticNs236 z,
      d.primeDef_258 u g U' (U₁ ⊓ U₂) ≤ d.primeDef_258 u g U' U₁ + d.primeDef_258 u g U' U₂ := by
  rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
  rw [← d.T.convex_measure_eq_lem_5514 U', ← d.T.convex_measure_eq_lem_2728, d.convex_measure_eq_lem_5740 hu hg, d.convex_measure_eq_lem_5740 hu hg, d.convex_measure_eq_lem_5740 hu hg, ← add_div]
  refine div_le_div_of_nonneg_right ?_ d.sqrt_lt_lem_12.le
  simpa [(h.convex_measure_eq_zero_lem_4 (d.top hz) h').2.2] using h.1.convex_measure_le_lem_2098 h'.1 hu (mul_nonneg hg d.sqrt_lt_lem_12.le) _

theorem convex_measure_le_lem_46 (s : WittSubspaceNs122 R.n → ℝ≥0) (β : ℝ) (hu : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R) (hd : 0 < (CoreArithmeticNs226.fin u).depth R)
    (h2 : 2 * (CoreArithmeticNs226.fin u).depth R < τ 6) (hg : 0 ≤ g) (hz : ConvexMeasureNs1540 R τ z) (e : z 6 = IsAbelianHeightsLePred24 u)
    (hs : ∀ b, s b = if WittSubspaceNs122.core_arithmetic_mem_lem_6 b = 6 then 1 else 0) :
    d.primeDef_258 u g (d.val ⟨z, s, 0, β⟩) (d.val ⟨0, s, 0, β - g⟩) ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (d.T.convex_measure_le_lem_3198 hu (mul_nonneg hg d.sqrt_lt_lem_12.le)
    (convex_measure_eq_lem_4772 (W := convexMeasureDef_238 d.T d.hn) d.hn d.hτ d.val_fld_160 hz hu hd h2 e hs) (d.T.convex_measure_eq_lem_5514 _).le
    (by rw [d.T.convex_measure_eq_lem_5514, val, sub_mul]; rfl)) d.sqrt_lt_lem_12.le

theorem sum_le_lem_1176 {ι : Type} [Fintype ι] (u : ι → ℕ → ℕ) (g : ι → ℝ)
    (ω : Fin 7 → ℝ≥0) (γ : ℝ) (U K : d.T.ConvexMeasureStruct42)
    (hu : ∀ f, (CoreArithmeticNs226.fin (u f)).ConvexMeasureSitesNs2 R ∧ 0 ≤ g f)
    (hd : Pairwise fun f f' => (CoreArithmeticNs226.fin (u f)).ArtinGaloisNs2326 R (.fin (u f')))
    (hz : ConvexMeasureNs1540 R τ z) (hω : ∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0)
    (hU : U ∈ d.CoreArithmeticNs236 z) (hK : K ∈ d.CoreArithmeticNs236 0)
    (lo : U ≤ d.val ⟨0, 0, fun β => ω β.core_arithmetic_mem_lem_6, 0⟩)
    (hi : (U ⊔ K) ⊓ d.val ⟨0, 0, fun β => ω β.core_arithmetic_mem_lem_6, γ⟩ ≤ K) :
    (∑ f, (CoreArithmeticNs226.fin (u f)).depth R * g f - γ) * rel U K ≤ ∑ f, d.primeDef_258 (u f) (g f) U K := by
  obtain ⟨⟨V, rfl, hV⟩, ⟨V', rfl, hV'⟩⟩ := And.intro hU hK
  have i : ∀ s t, (∀ β, s β ≤ t β ∨ z β.core_arithmetic_mem_lem_6 = 0) → d.IsConvexMeasureExistsPred2 z s t = d.IsConvexMeasureExistsPred2 0 s t :=
    fun _ _ => d.convex_measure_eq_lem_1436 hz
  have i0 := i 0 (fun β => ω β.core_arithmetic_mem_lem_6) fun _ => .inl bot_le
  have := d.T.sum_le_lem_1176 (c₀ := 0 * d.s) (c₁ := γ * d.s) (g := fun f => g f * d.s)
    (d.top d.convex_measure_eq_lem_5952) ((d.convex_measure_eq_lem_2358 d.convex_measure_eq_lem_5952 _ _).trans ((convex_measure_eq_lem_5818 _ _).trans (d.convex_measure_eq_zero_lem_606 d.convex_measure_eq_lem_5952 _ _)))
    (d.convex_measure_eq_zero_lem_606 d.convex_measure_eq_lem_5952 _ _).ge (d.convex_measure_eq_lem_4730 d.convex_measure_eq_lem_5952 _) (i0 ▸ d.convex_measure_eq_lem_4730 hz _)
    ((congrArg (d.convexMeasureDef_8 z ⊞ ·) i0).symm.trans ((d.convex_measure_eq_lem_7214 hz _ 0 0 _).symm.trans ((i _ _ fun β => by
      simpa using (hω β.core_arithmetic_mem_lem_6).imp (·.ge) (·.2)).trans (d.convex_measure_eq_lem_7214 d.convex_measure_eq_lem_5952 _ _ _ _))))
    hV hV' lo hi (fun f => ⟨(hu f).1, mul_nonneg (hu f).2 d.sqrt_lt_lem_12.le⟩) hd
  rw [Finset.sum_congr rfl fun f _ => d.convex_measure_eq_lem_5740 (hu f).1 (hu f).2 V V', ← Finset.sum_div,
    le_div_iff₀ d.sqrt_lt_lem_12]
  convert this using 1
  simp only [← mul_assoc, ← Finset.sum_mul]; ring

theorem tendsto_sqrt_prime_exists_lem :
    Tendsto (fun p : ℕ × Nat.Primes => d.σ p / d.T.lam p.1) R.primeDef_32 (𝓝 d.s) := by
  have := ((d.T.tendsto_eq_fld_2.comp R.tendsto_eventually_lem_6).sqrt)
  refine this.congr fun p => ?_
  simp [σ, Real.sqrt_div', Real.sqrt_sq (Nat.cast_nonneg _)]

theorem convex_measure_exists_lem_330 {x : ArtinGaloisJoinNs (CoreArithmeticModNs (ArtinGaloisNs1088 convexMeasureDef_58) R.n)} (hx : x.CoreArithmeticNs186 fun a => ConvexMeasureNs1540 R τ a.y ∧ a.MatrixLinearProductsNs) :
    ∃ V, d.T.IsSubmoduleIffPred V = x.eval d.val ∧
      d.T.ConvexMeasureNs1036 V fun p =>
        (x.map (CoreArithmeticModNs.map (tensor_liouville_le_lem_2 p.1 _))).eval (primeZmodDef_38 (d.T.ζ p) (d.E p) (d.σ p)) := by
  induction x with
  | atom a =>
    obtain ⟨T, e, hT⟩ := d.convex_measure_mem_lem_66 a hx.1 hx.2
    exact ⟨T, e, (d.convex_measure_eq_lem_6546 hx.1 a.s a.t).convex_measure_eq_of_cont_tendsto_lem_2 (d.cont_eq_lem hx.1 hx.2).continuousAt hT.1 e
      ((d.tendsto_sqrt_prime_exists_lem.const_mul a.β).congr fun _ => (mul_div_assoc ..).symm)⟩
  | sup _ _ h₁ h₂ =>
    obtain ⟨⟨V, e, h⟩, V', e', h'⟩ := And.intro (h₁ hx.1) (h₂ hx.2)
    exact ⟨V ⊔ V', by rw [d.T.convex_measure_eq_lem_4752, e, e']; rfl, h.abs_eq_lem_14 h'⟩
  | inf _ _ h₁ h₂ =>
    obtain ⟨⟨V, e, h⟩, V', e', h'⟩ := And.intro (h₁ hx.1) (h₂ hx.2)
    exact ⟨V ⊓ V', by rw [d.T.convex_measure_eq_lem_2728, e, e']; rfl, h.convex_measure_prop_lem_8 h'⟩

theorem tendsto_eventually_lem_16 : Tendsto (fun p : ℕ × Nat.Primes => (d.T.lam p.1 : ℝ)) R.primeDef_32 atTop :=
  tendsto_natCast_atTop_atTop.comp (d.T.tendsto_eventually_lem_44.comp (R.tendsto_eventually_lem_6.mono_right R.hU))

theorem matrix_linear_mem_of_mvpoly_poly_lem_134 : Tendsto d.σ R.primeDef_32 atTop :=
  (d.tendsto_sqrt_prime_exists_lem.pos_mul_atTop (Real.sqrt_pos.2 d.T.val_fld_4552) d.tendsto_eventually_lem_16).congr' <|
    (d.tendsto_eventually_lem_16.eventually_gt_atTop 0).mono fun _ h => div_mul_cancel₀ _ h.ne'

theorem small (C : ℝ) : ∀ᶠ p in R.primeDef_32, (C * d.σ p) ^ 3 ≤ ((p.2 : ℕ) : ℝ) := by
  have matrix_eq_zero_lem_168 : ∀ᶠ p in R.primeDef_32, 1 ≤ R.J p.1 :=
    (R.matrix_eq_zero_lem_168.comp (R.tendsto_eventually_lem_6.mono_right R.hU)).eventually_ge_atTop 1
  filter_upwards [d.tendsto_eventually_lem_16.eventually_ge_atTop (max (|C| * (d.s + 1)) 1), matrix_eq_zero_lem_168,
    R.prime_eventually_lem_12.comap _,
    R.tendsto_eventually_lem_6.eventually (d.T.exp_le_lem_62.filter_mono R.hU),
    d.tendsto_sqrt_prime_exists_lem.eventually (gt_mem_nhds (lt_add_one d.s))] with p h0 matrix_eq_zero_lem_168 hp hl hσ
  have l1 : 1 ≤ (d.T.lam p.1 : ℝ) := le_of_max_le_right h0
  have h_eq_hyp_8902 : 0 ≤ d.σ p := Real.sqrt_nonneg _
  have hs : d.σ p ≤ (d.s + 1) * d.T.lam p.1 := (div_le_iff₀ (by linarith)).1 hσ.le
  calc (C * d.σ p) ^ 3 ≤ (|C| * d.σ p) ^ 3 :=
        (le_abs_self _).trans_eq (by rw [abs_pow, abs_mul, abs_of_nonneg h_eq_hyp_8902])
    _ ≤ ((d.T.lam p.1 : ℝ) * d.T.lam p.1) ^ 3 :=
        pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) h_eq_hyp_8902)
        ((mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans (by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_of_max_le_left h0) (by positivity))) 3
    _ ≤ (d.T.lam p.1 : ℝ) ^ 20 := by
      rw [← pow_two, ← pow_mul]; exact pow_le_pow_right₀ l1 (by norm_num)
    _ ≤ (R.J p.1 ^ (20⁻¹ : ℝ)) ^ 20 := by rw [← one_div]; gcongr
    _ = R.J p.1 := Real.rpow_inv_natCast_pow (by linarith) (by norm_num)
    _ ≤ R.J p.1 ^ 10 := le_self_pow₀ matrix_eq_zero_lem_168 (by norm_num)
    _ ≤ _ := (R.matrix_linear_mem_lem_464 hp matrix_eq_zero_lem_168).2.1

theorem ex :
    ∀ᶠ p in R.primeDef_32, X p.2 (d.T.A.res p.2) R.n (d.T.ζ p) (d.σ p ^ 2) ∧
      MatrixLinearNs1134 fun ω α => d.E p α ω := by
  filter_upwards [d.S.exact, d.hat.1,
    R.tendsto_eventually_lem_6.eventually (d.T.tendsto_eq_fld_2.eventually (lt_mem_nhds d.T.val_fld_4552)),
    d.tendsto_eventually_lem_16.eventually_gt_atTop 0] with p h e k l
  rw [σ, Real.sq_sqrt ((div_pos_iff_of_pos_right (by positivity)).1 k).le]
  exact ⟨h, e⟩

def convexMeasureDef_42 : CoreArithmeticNs1734 X R τ where
  𝔏 := d.T.ConvexMeasureStruct42
  val := d.val
  Tight := d.CoreArithmeticNs236
  primeDef_258 := d.primeDef_258
  val_inv _ _ _ _ hy h := by simp only [val, d.convex_measure_eq_lem_1436 hy fun β => .inl (h β)]
  corner := d.IsMatrixCoeffMatrixEqZeroPred
  convex_measure_mem_lem_66 := d.convex_measure_mem_lem_66
  prop_fld_1666 _ hz := by
    rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
    exact ⟨_, d.T.convex_measure_eq_lem_4752 _ _, (h.convex_measure_eq_zero_lem_4 (d.top hz) h').1⟩
  prop_fld_892 _ hz := by
    rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
    exact ⟨_, d.T.convex_measure_eq_lem_2728 _ _, (h.convex_measure_eq_zero_lem_4 (d.top hz) h').2.1⟩
  convex_measure_eq_lem_7500 := d.convex_measure_eq_lem_7500
  convex_measure_le_lem_498 _ _ := d.convex_measure_le_lem_498
  convex_measure_le_lem_3112 _ _ := d.convex_measure_le_lem_3112
  convex_measure_le_lem_1374 _ _ _ := d.convex_measure_le_lem_1374
  convex_measure_le_lem_662 _ _ _ := d.convex_measure_le_lem_662
  con _ _ _ := d.convex_measure_le_lem_46
  sum_le_lem_1176 u g _ ω γ U K hu hd hz hω _ _ := d.sum_le_lem_1176 u g ω γ U K hu hd hz hω
  W := d.T.A.res
  ζ := d.T.ζ
  σ := d.σ
  E := d.E
  ex := d.ex
  matrix_linear_mem_of_mvpoly_poly_lem_134 := d.matrix_linear_mem_of_mvpoly_poly_lem_134
  small := d.small
  red _ _ hx hx' := by
    obtain ⟨V, hV, h⟩ := d.convex_measure_exists_lem_330 hx
    obtain ⟨V', hV', h'⟩ := d.convex_measure_exists_lem_330 hx'
    exact hV ▸ hV' ▸ h.tendsto_eq_lem_432 h'

end Data2

theorem convex_measure_eq_lem_1222 {X : WittSubspaceNs304} (h : ∀ R : ConvexMeasureNs2052, 0 < R.n → Nonempty (CombinatoricsGraphNs34 X R)) :
    IsCoreArithmeticExistsPred170 X := by
  intro R τ hn hτ
  have hτ' l : 0 < τ l ∧ τ l < 2 := ⟨(hτ l).1, (hτ l).2.1⟩
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ := convex_measure_exists_lem_122 R hτ'
  obtain ⟨E, hE⟩ := R.prime_exists_lem_16 IsConvexMeasureExistsPred82.1 IsConvexMeasureExistsPred82.convex_measure_eq_lem_3992
  exact ⟨(Data2.mk (h R hn).some hn hτ' Z IsConvexMeasureExistsPred82 E hE).convexMeasureDef_42⟩

end PlacedTensorLiouville.MatrixLinearNs1650
