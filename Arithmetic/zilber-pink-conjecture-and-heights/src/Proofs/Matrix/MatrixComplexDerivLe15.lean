import Mathlib
import Proofs.MvPolynomial.MvpolyPolyMatrix21

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace aux_sym_9078.aux_sym_5475

private lemma aux_le_lem_10672 {u : ℂ} (hu : u ∈ AuxNs14) : 1 ≤ aux_sym_10288 u := by
  have hy : 0 < u.im := hu
  have h1 : u.im + 1 ≤ ‖u + I‖ := by
    have := Complex.abs_im_le_norm (u + I)
    simp only [add_im, I_im] at this
    linarith [le_abs_self (u.im + 1)]
  have h2 := mul_le_mul h1 h1 (by linarith) (norm_nonneg _)
  unfold aux_sym_10288
  rw [le_div_iff₀ hy]
  nlinarith

private lemma aux_sym_7840 {R n : Type} [CommRing R] [Fintype n] [DecidableEq n] (A : Matrix n n R)
    (hA : Aᵀ = A) (i j : n) :
    (Pi.single i 1 + Pi.single j 1) ⬝ᵥ A *ᵥ (Pi.single i 1 + Pi.single j 1) -
      (Pi.single i 1 - Pi.single j 1) ⬝ᵥ A *ᵥ (Pi.single i 1 - Pi.single j 1) = 4 * A i j := by
  have hji : A j i = A i j := by simpa using congrFun (congrFun hA i) j
  simp only [mulVec_add, mulVec_sub, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub,
    mulVec_single_one, single_one_dotProduct, col_apply]
  rw [hji]
  ring

private lemma aux_eq_lem_15738 {n : Type} [DecidableEq n] (i j : n) :
    ofReal ∘ (Pi.single i 1 + Pi.single j 1 : n → ℝ) = Pi.single i 1 + Pi.single j 1 := by
  ext k
  simp only [Function.comp_apply, Pi.add_apply, Pi.single_apply]
  split_ifs <;> simp

private lemma aux_eq_lem_5218 {n : Type} [DecidableEq n] (i j : n) :
    ofReal ∘ (Pi.single i 1 - Pi.single j 1 : n → ℝ) = Pi.single i 1 - Pi.single j 1 := by
  ext k
  simp only [Function.comp_apply, Pi.sub_apply, Pi.single_apply]
  split_ifs <;> simp

private lemma eq_of_matrix_complex_lem_134 {n : Type} [Fintype n] (τ : Matrix n n ℂ) (w : n → ℝ) :
    ((ofReal ∘ w) ⬝ᵥ τ *ᵥ (ofReal ∘ w)).im = w ⬝ᵥ τ.map im *ᵥ w := by
  simp only [dotProduct, mulVec, Function.comp, im_sum, map_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

private lemma eq_of_matrix_lem_917 {n : Type} [Fintype n] {A : Matrix n n ℝ}
    (hA : A.PosSemidef) : Aᵀ = A := by
  simpa [conjTranspose_eq_transpose_of_trivial] using hA.1.eq

private lemma eq_of_matrix_lem_43 {n R : Type} [Fintype n] [CommSemiring R] (A : Matrix n n R)
    (hA : Aᵀ = A) (y z : n → R) : z ⬝ᵥ A *ᵥ y = y ⬝ᵥ A *ᵥ z := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA, dotProduct_comm]

private lemma le_of_matrix_lem_103 {n : Type} [Fintype n] (A : Matrix n n ℝ) (hA : A.PosSemidef)
    (y z : n → ℝ) : (y ⬝ᵥ A *ᵥ z) ^ 2 ≤ (y ⬝ᵥ A *ᵥ y) * (z ⬝ᵥ A *ᵥ z) := by
  have hs := eq_of_matrix_lem_43 A (eq_of_matrix_lem_917 hA) y z
  have h := discrim_le_zero (a := z ⬝ᵥ A *ᵥ z) (b := 2 * (y ⬝ᵥ A *ᵥ z)) (c := y ⬝ᵥ A *ᵥ y)
    fun t => by
      have := hA.dotProduct_mulVec_nonneg (y + t • z)
      simp only [star_trivial, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, hs] at this
      nlinarith [this]
  rw [discrim] at h
  nlinarith [h]

private lemma le_of_matrix_lem_36 {n : Type} [Fintype n] [DecidableEq n] (Y aux_sym_3415 : Matrix n n ℝ)
    (k : ℝ) (hk : 0 ≤ k) (hY : Y.PosDef) (h_step_33655 : aux_sym_3415.PosDef)
    (hle : ∀ z, z ⬝ᵥ aux_sym_3415 *ᵥ z ≤ k * (z ⬝ᵥ Y *ᵥ z)) (w : n → ℝ) :
    w ⬝ᵥ Y⁻¹ *ᵥ w ≤ k * (w ⬝ᵥ aux_sym_3415⁻¹ *ᵥ w) := by
  have h_step_19807 := eq_of_matrix_lem_917 h_step_33655.posSemidef
  have h_step_35996 : Y *ᵥ (Y⁻¹ *ᵥ w) = w := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hY.isUnit), one_mulVec]
  have h_step_39734 : aux_sym_3415 *ᵥ (aux_sym_3415⁻¹ *ᵥ w) = w := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h_step_33655.isUnit), one_mulVec]
  have aux_sym_2439 : 0 ≤ w ⬝ᵥ Y⁻¹ *ᵥ w := by simpa using hY.inv.posSemidef.dotProduct_mulVec_nonneg w
  set z := Y⁻¹ *ᵥ w
  set y := aux_sym_3415⁻¹ *ᵥ w
  have hqz : z ⬝ᵥ Y *ᵥ z = w ⬝ᵥ z := by rw [h_step_35996, dotProduct_comm]
  have h_step_31961 : y ⬝ᵥ aux_sym_3415 *ᵥ z = w ⬝ᵥ z := by
    rw [← eq_of_matrix_lem_43 aux_sym_3415 h_step_19807 y z, h_step_39734]
    exact dotProduct_comm _ _
  have hpy : y ⬝ᵥ aux_sym_3415 *ᵥ y = w ⬝ᵥ y := by rw [h_step_39734, dotProduct_comm]
  have hp0 : 0 ≤ w ⬝ᵥ y := by
    rw [← hpy]
    simpa using h_step_33655.posSemidef.dotProduct_mulVec_nonneg y
  have hcs := le_of_matrix_lem_103 aux_sym_3415 h_step_33655.posSemidef y z
  rw [h_step_31961, hpy] at hcs
  have hz := hle z
  rw [hqz] at hz
  have h1 : (w ⬝ᵥ z) ^ 2 ≤ (w ⬝ᵥ y) * (k * (w ⬝ᵥ z)) :=
    hcs.trans (mul_le_mul_of_nonneg_left hz hp0)
  nlinarith [mul_nonneg hk hp0]

private lemma complex_deriv_lem_208 {g : ℕ} (β : ℂ → complexDef_360 g) (hβ : AnalyticOnNhd ℂ β AuxNs14)
    (c : Fin g → ℂ) : DifferentiableOn ℂ (fun u => c ⬝ᵥ sym (β u) *ᵥ c) AuxNs14 := by
  have hp := differentiableOn_pi.mp hβ.differentiableOn
  have hc : ∀ i j : Fin g, DifferentiableOn ℂ (fun u => sym (β u) i j) AuxNs14 := by
    intro i j
    by_cases h : i ≤ j
    · simpa [sym, h] using hp ⟨(i, j), h⟩
    · simpa [sym, h] using hp ⟨(j, i), le_of_not_ge h⟩
  simp only [dotProduct, mulVec]
  exact DifferentiableOn.fun_sum fun i _ =>
    (DifferentiableOn.fun_sum fun j _ => (hc i j).mul_const _).const_mul _

private lemma norm_le_of_complex_lem_75 (hS : complexDerivNormDef_19) {g : ℕ} (β : ℂ → complexDef_360 g) (hβ : AnalyticOnNhd ℂ β AuxNs14)
    (aux_sym_5060 : Set.MapsTo β AuxNs14 (aux_sym_7103 g)) (w : Fin g → ℝ) {u : ℂ} (hu : u ∈ AuxNs14) :
    w ⬝ᵥ (sym (β I)).map im *ᵥ w ≤ aux_sym_10288 u * (w ⬝ᵥ (sym (β u)).map im *ᵥ w) ∧
    ‖(ofReal ∘ w) ⬝ᵥ sym (β u) *ᵥ (ofReal ∘ w)‖ ≤
      aux_sym_10288 u * (‖(ofReal ∘ w) ⬝ᵥ sym (β I) *ᵥ (ofReal ∘ w)‖ + w ⬝ᵥ (sym (β I)).map im *ᵥ w) := by
  have hk := aux_le_lem_10672 hu
  rcases eq_or_ne w 0 with rfl | hw
  · have h0 : (ofReal ∘ (0 : Fin g → ℝ)) = 0 := by
      ext
      simp
    simp [h0]
  set f : ℂ → ℂ := fun v => (ofReal ∘ w) ⬝ᵥ sym (β v) *ᵥ (ofReal ∘ w)
  have aux_sym_6739 : ∀ v, (f v).im = w ⬝ᵥ (sym (β v)).map im *ᵥ w := fun v => eq_of_matrix_complex_lem_134 _ _
  have hmaps : Set.MapsTo f AuxNs14 AuxNs14 := fun v aux_sym_6589 => by
    have hv' : (sym (β v)).IsSymm ∧ ((sym (β v)).map im).PosDef := aux_sym_5060 aux_sym_6589
    show 0 < (f v).im
    rw [aux_sym_6739]
    simpa using hv'.2.dotProduct_mulVec_pos hw
  obtain ⟨h1, h2⟩ := hS f (complex_deriv_lem_208 β hβ _) hmaps u hu
  have h_step_17142 : 0 < aux_sym_10288 u := by linarith
  rw [div_le_iff₀ h_step_17142] at h1
  rw [← aux_sym_6739, ← aux_sym_6739]
  refine ⟨by linarith, ?_⟩
  have h3 : ‖f u‖ ≤ ‖f u - (starRingEnd ℂ) (f I)‖ + ‖f I‖ := by
    calc ‖f u‖ = ‖(f u - (starRingEnd ℂ) (f I)) + (starRingEnd ℂ) (f I)‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
      _ = _ := by rw [Complex.norm_conj]
  have h4 : 0 ≤ ‖f I‖ := norm_nonneg _
  nlinarith

private lemma sum_le_lem_136 {n : Type} [Fintype n] (f : n → n → ℝ) (hf : ∀ i j, 0 ≤ f i j) (i j : n) :
    f i j ≤ ∑ i, ∑ j, f i j :=
  (Finset.single_le_sum (fun j _ => hf i j) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, f i j)
      (fun i _ => Finset.sum_nonneg fun j _ => hf i j) (Finset.mem_univ i))

private lemma norm_le_lem_267 (hS : complexDerivNormDef_19) {g : ℕ} (v0 : complexDef_360 g) (aux_sym_10642 : v0 ∈ aux_sym_7103 g) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ β : ℂ → complexDef_360 g, AnalyticOnNhd ℂ β AuxNs14 → Set.MapsTo β AuxNs14 (aux_sym_7103 g) → β I = v0 →
      ∀ u ∈ AuxNs14, ∀ i j, ‖sym (β u) i j‖ ≤ aux_sym_10288 u * K := by
  have h_step_52591 : (sym v0).IsSymm ∧ ((sym v0).map im).PosDef := aux_sym_10642
  let b : (Fin g → ℝ) → ℝ := fun w =>
    ‖(ofReal ∘ w) ⬝ᵥ sym v0 *ᵥ (ofReal ∘ w)‖ + w ⬝ᵥ (sym v0).map im *ᵥ w
  have hb : ∀ w, 0 ≤ b w := fun w => add_nonneg (norm_nonneg _) (by
    simpa using h_step_52591.2.posSemidef.dotProduct_mulVec_nonneg w)
  refine ⟨∑ i, ∑ j, (b (Pi.single i 1 + Pi.single j 1) + b (Pi.single i 1 - Pi.single j 1)),
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => add_nonneg (hb _) (hb _), ?_⟩
  intro β hβ aux_sym_5060 hI u hu i j
  have hq : ∀ w, ‖(ofReal ∘ w) ⬝ᵥ sym (β u) *ᵥ (ofReal ∘ w)‖ ≤ aux_sym_10288 u * b w := fun w => by
    simpa [hI] using (norm_le_of_complex_lem_75 hS β hβ aux_sym_5060 w hu).2
  have hu' : (sym (β u)).IsSymm ∧ ((sym (β u)).map im).PosDef := aux_sym_5060 hu
  have h4 := aux_sym_7840 (sym (β u)) hu'.1 i j
  rw [← aux_eq_lem_15738, ← aux_eq_lem_5218] at h4
  have hk : 0 ≤ aux_sym_10288 u := zero_le_one.trans (aux_le_lem_10672 hu)
  have hsum := sum_le_lem_136 (fun i j => b (Pi.single i 1 + Pi.single j 1) + b (Pi.single i 1 - Pi.single j 1))
    (fun _ _ => add_nonneg (hb _) (hb _)) i j
  have h1 : 4 * ‖sym (β u) i j‖ ≤ aux_sym_10288 u * (b (Pi.single i 1 + Pi.single j 1) +
      b (Pi.single i 1 - Pi.single j 1)) := by
    have e : ‖(4 : ℂ) * sym (β u) i j‖ = 4 * ‖sym (β u) i j‖ := by simp
    rw [← e, ← h4, mul_add]
    exact (norm_sub_le _ _).trans (add_le_add (hq _) (hq _))
  have h2 := mul_le_mul_of_nonneg_left hsum hk
  nlinarith [norm_nonneg (sym (β u) i j)]

private lemma complex_le_lem_3 (hS : complexDerivNormDef_19) {g : ℕ} (v0 : complexDef_360 g) (aux_sym_10642 : v0 ∈ aux_sym_7103 g) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ β : ℂ → complexDef_360 g, AnalyticOnNhd ℂ β AuxNs14 → Set.MapsTo β AuxNs14 (aux_sym_7103 g) → β I = v0 →
      ∀ u ∈ AuxNs14, ∀ i j, |((sym (β u)).map im)⁻¹ i j| ≤ aux_sym_10288 u * K := by
  have h_step_52591 : (sym v0).IsSymm ∧ ((sym v0).map im).PosDef := aux_sym_10642
  let p : (Fin g → ℝ) → ℝ := fun w => w ⬝ᵥ ((sym v0).map im)⁻¹ *ᵥ w
  have hp : ∀ w, 0 ≤ p w := fun w => by
    simpa using h_step_52591.2.inv.posSemidef.dotProduct_mulVec_nonneg w
  refine ⟨∑ i, ∑ j, (p (Pi.single i 1 + Pi.single j 1) + p (Pi.single i 1 - Pi.single j 1)),
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => add_nonneg (hp _) (hp _), ?_⟩
  intro β hβ aux_sym_5060 hI u hu i j
  have hu' : (sym (β u)).IsSymm ∧ ((sym (β u)).map im).PosDef := aux_sym_5060 hu
  have hk : 0 ≤ aux_sym_10288 u := zero_le_one.trans (aux_le_lem_10672 hu)
  have hle : ∀ z, z ⬝ᵥ (sym v0).map im *ᵥ z ≤ aux_sym_10288 u * (z ⬝ᵥ (sym (β u)).map im *ᵥ z) := fun z => by
    simpa [hI] using (norm_le_of_complex_lem_75 hS β hβ aux_sym_5060 z hu).1
  have hinv := le_of_matrix_lem_36 _ _ _ hk hu'.2 h_step_52591.2 hle
  set M := ((sym (β u)).map im)⁻¹
  have hMs : Mᵀ = M := eq_of_matrix_lem_917 hu'.2.inv.posSemidef
  have aux_sym_7333 : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w := fun w => by
    simpa using hu'.2.inv.posSemidef.dotProduct_mulVec_nonneg w
  have h4 := aux_sym_7840 M hMs i j
  have hsum := sum_le_lem_136 (fun i j => p (Pi.single i 1 + Pi.single j 1) + p (Pi.single i 1 - Pi.single j 1))
    (fun _ _ => add_nonneg (hp _) (hp _)) i j
  have ha := hinv (Pi.single i 1 + Pi.single j 1)
  have hb := hinv (Pi.single i 1 - Pi.single j 1)
  have ha0 := aux_sym_7333 (Pi.single i 1 + Pi.single j 1)
  have aux_sym_989 := aux_sym_7333 (Pi.single i 1 - Pi.single j 1)
  have hpa := mul_nonneg hk (hp (Pi.single i 1 + Pi.single j 1))
  have hpb := mul_nonneg hk (hp (Pi.single i 1 - Pi.single j 1))
  have h1 : 4 * |M i j| ≤ aux_sym_10288 u * (p (Pi.single i 1 + Pi.single j 1) +
      p (Pi.single i 1 - Pi.single j 1)) := by
    rw [← abs_of_pos (four_pos : (0 : ℝ) < 4), ← abs_mul, ← h4, abs_le]
    constructor <;> nlinarith
  have h2 := mul_le_mul_of_nonneg_left hsum hk
  nlinarith [abs_nonneg (M i j)]

private lemma le_of_matrix_lem_42 {n : Type} [Fintype n] (A B : Matrix n n ℝ) (a b : ℝ)
    (hA : ∀ i j, |A i j| ≤ a) (hB : ∀ i j, |B i j| ≤ b) (i j : n) :
    |(A * B) i j| ≤ Fintype.card n * (a * b) := by
  rw [mul_apply]
  calc |∑ k, A i k * B k j| ≤ ∑ k, |A i k * B k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : n, a * b := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]
        exact mul_le_mul (hA i k) (hB k j) (abs_nonneg _) ((abs_nonneg _).trans (hA i k))
    _ = _ := by simp

private lemma aux_le_lem_3049 {g : ℕ} (τ : aux_sym_3628 g) (a : ℝ) (ha : 1 ≤ a)
    (hX : ∀ i j, |τ.map re i j| ≤ a) (hY : ∀ i j, |τ.map im i j| ≤ a)
    (hM : ∀ i j, |(τ.map im)⁻¹ i j| ≤ a) (i j : Fin g ⊕ Fin g) :
    |aux_sym_5531 τ i j| ≤ 2 * ((g : ℝ) + 1) ^ 2 * a ^ 3 := by
  have h_step_30511 := le_of_matrix_lem_42 _ _ _ _ hX hM
  have aux_sym_8470 := le_of_matrix_lem_42 _ _ _ _ hM hX
  have h_step_16424 := le_of_matrix_lem_42 _ _ _ _ h_step_30511 hX
  simp only [Fintype.card_fin] at h_step_30511 aux_sym_8470 h_step_16424
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  set t : ℝ := (g : ℝ) + 1
  have aux_sym_799 : 1 ≤ t := by linarith
  have hgt : (g : ℝ) ≤ t := by linarith
  have aux_sym_7163 : 0 ≤ t ^ 2 * a ^ 3 := by positivity
  have aux_sym_2090 : a * a ≤ a ^ 3 := by nlinarith
  have hga : (g : ℝ) * (a * a) ≤ t ^ 2 * a ^ 3 := by
    have h1 : t ≤ t ^ 2 := by nlinarith
    calc (g : ℝ) * (a * a) ≤ t * a ^ 3 := mul_le_mul hgt aux_sym_2090 (by positivity) (by positivity)
      _ ≤ t ^ 2 * a ^ 3 := mul_le_mul_of_nonneg_right h1 (by positivity)
  have aux_sym_4153 : a ≤ t ^ 2 * a ^ 3 := by
    have : a ≤ a ^ 3 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ t ^ 2 by nlinarith) (show 0 ≤ a ^ 3 by positivity)]
  have h_step_8319 : (g : ℝ) * ((g : ℝ) * (a * a) * a) ≤ t ^ 2 * a ^ 3 := by
    have : (g : ℝ) * ((g : ℝ) * (a * a) * a) = ((g : ℝ) * (g : ℝ)) * a ^ 3 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [aux_sym_5531, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.neg_apply, abs_neg, Matrix.add_apply]
  · linarith [h_step_30511 i j]
  · linarith [abs_add_le (τ.map im i j) ((τ.map re * (τ.map im)⁻¹ * τ.map re) i j), hY i j, h_step_16424 i j]
  · linarith [hM i j]
  · linarith [aux_sym_8470 i j]

theorem aux_lem_15911 : aux_decl_1002 := by
  intro hS g v0 aux_sym_10642
  obtain ⟨K1, hK1, h1⟩ := norm_le_lem_267 hS v0 aux_sym_10642
  obtain ⟨K2, hK2, h2⟩ := complex_le_lem_3 hS v0 aux_sym_10642
  refine ⟨2 * ((g : ℝ) + 1) ^ 2 * (1 + K1 + K2) ^ 3, fun β hβ aux_sym_5060 hI u hu i j => ?_⟩
  have hk := aux_le_lem_10672 hu
  have hL : 1 ≤ aux_sym_10288 u * (1 + K1 + K2) := by nlinarith
  have hb : ∀ z : ℂ, ‖z‖ ≤ aux_sym_10288 u * K1 → |z.re| ≤ aux_sym_10288 u * (1 + K1 + K2) ∧
      |z.im| ≤ aux_sym_10288 u * (1 + K1 + K2) := fun z hz =>
    ⟨(abs_re_le_norm z).trans (hz.trans (by nlinarith)),
      (abs_im_le_norm z).trans (hz.trans (by nlinarith))⟩
  have key := aux_le_lem_3049 (sym (β u)) _ hL
    (fun i j => by simpa using (hb _ (h1 β hβ aux_sym_5060 hI u hu i j)).1)
    (fun i j => by simpa using (hb _ (h1 β hβ aux_sym_5060 hI u hu i j)).2)
    (fun i j => (h2 β hβ aux_sym_5060 hI u hu i j).trans (by nlinarith)) i j
  calc |aux_sym_10930 (β u) i j| = |aux_sym_5531 (sym (β u)) i j| := rfl
    _ ≤ _ := key
    _ = _ := by ring

end aux_sym_9078.aux_sym_5475
