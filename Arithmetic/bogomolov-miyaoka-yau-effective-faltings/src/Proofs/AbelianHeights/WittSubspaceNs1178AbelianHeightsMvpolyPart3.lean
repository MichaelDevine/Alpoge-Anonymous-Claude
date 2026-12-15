import Proofs.WittSubspace.TorusFourierNs22MatrixStruct42
import Proofs.AbelianHeights.WittSubspaceNs1178SystemMvpolyPolyCoeff

namespace WittSubspaceNs1178

open WittSubspaceNs424 MvPolynomial NumberField Height Module Function Set

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} {n r : ℕ} {F : Type} [Field F] [NumberField F]
  {Z ι σ : Type} [Fintype Z] [Fintype ι] [Fintype σ] [DecidableEq σ] {f : σ → ι} {R : ι →
    MvPolynomial (Z ⊕ ι) ℤ}
  {z : Z → F}

omit [NumberField F] in
private theorem abelian_heights_prop_of_mvpoly_poly_lem_66 [DecidableEq Z] {A : Finset Z} {G : Z → MvPolynomial Z ℤ}
    (hz : ConvexMeasureNs18 (Subtype.val : A → Z) G z) {G' : MvPolynomial A ℤ}
      (h0 : aeval (z ∘ Subtype.val) G' = 0) {s : A}
    (hs : aeval (z ∘ Subtype.val) (pderiv s G') ≠ 0) :
    ConvexMeasureNs18 (Subtype.val : A.erase s → Z) (update G s (rename Subtype.val G')) z where
  zero l hl := by
    by_cases hls : l = s
    · rw [hls, update_self, aeval_rename, h0]
    · rw [update_of_ne hls]
      exact hz.zero l (by simpa [hls] using hl)
  unique w hw0 hw := by
    have h1 : ∀ t : A, t ≠ s → w t = 0 := fun t ht =>
      hw0 ⟨t, Finset.mem_erase.2 ⟨fun h => ht (Subtype.ext h), t.2⟩⟩
    have h2 := hw s (by simp)
    rw [update_self, witt_subspace_eq_of_mvpoly_poly_lem_86, MatrixLinearNs108, Finset.sum_eq_single s (fun t _ ht => by
      simp [h1 t ht]) (by simp)] at h2
    refine hz.unique w (fun t => ?_) fun l hl => ?_
    · by_cases ht : t = s
      · exact ht ▸ (mul_eq_zero.1 h2).resolve_right hs
      · exact h1 t ht
    · have h_step_hyp_25724 : l ∉ A := by simpa using hl
      rw [← update_of_ne (fun     h : l = s => h_step_hyp_25724 (h ▸ s.2)) (rename Subtype.val G') G]
      exact hw l (by simp [h_step_hyp_25724])

private theorem mvpoly_poly_le_of_log_height_inj_lem_2 (h : PolynomialRingsNs780 e C) (hf : Injective f) {P : Set (ι →
    F)} {η μ : ℝ} (hμ : 0 ≤ μ)
    (hP : ∀ x ∈ P, ConvexMeasureNs18 f (fun b => abs_le_lem_6 z (R b)) x ∧ logHeight x ≤ μ ∧
      ∀ v, LinearRecurrenceNs4 f (fun b => abs_le_lem_6 z (R b)) x v →
        η + Fintype.card σ * logHeight x ≤ logHeight (wittSubspaceDef_430 v))
    {T : ℕ} (hd : ConvexMeasureNs58 r T f P) (t : ℕ) :
    ∀ (n : ℕ) (A : Finset Z) (G : Z → MvPolynomial Z ℤ), A.card < t →
      Fintype.card Z + r * Fintype.card ι ≤ n →
      r ≤ n → (∀ b ∉ range f, ConvexMeasurePermNs Sum.isLeft n (R b)) → (∀ i ∉ A, ConvexMeasurePermNs (fun _ => ()) n (G i)) →
      ConvexMeasureNs18 (Subtype.val : A → Z) G z → (matrix_linear_eq_lem_192 e)^[t] n ≤ T →
      r * η ≤ (Fintype.card Z + 1) * logHeight z + μ +
        (∑ m ∈ Finset.range T, C m (finrank ℚ F) : ℕ) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  induction t with
  | zero => exact fun _ _ _ h0 => absurd h0 (Nat.not_lt_zero _)
  | succ t ih =>
  intro n A G hA hn hr hR hG hz hT
  have hT' : matrix_linear_eq_lem_192 e n ≤ T := (abs_le_lem_1046 e t _).trans hT
  have hs : n ≤ matrix_linear_eq_lem_192 e n := abs_le_lem_1046 e 1 n
  by_cases hc : ∃ H : MvPolynomial (A ⊕ Fin r × σ) ℤ, H ≠ 0 ∧ ConvexMeasurePermNs core_arithmetic_prop_of_matrix_lem (e n) H ∧
    abs_le_lem_6 (z ∘ Subtype.val) H = 0
  · obtain ⟨H, h0, hH, h_step_hyp_21172⟩ := hc
    obtain ⟨G₀, h1, h2, h3⟩ := mvpoly_poly_ne_zero_lem_48 h0
      (by simpa using polynomial_rings_prop_of_mvpoly_poly_lem_816 (β' :=
        fun _ => ()) (fun _ => ()) (fun _ => rfl) injective_id hH) h_step_hyp_21172
    obtain ⟨G', h4, h5, s, core_arithmetic_eq_lem_23628⟩ := mvpoly_poly_deriv_exists_lem_30 h1 h2 h3
    refine ih (matrix_linear_eq_lem_192 e n) _ _ (by
      have := Finset.card_erase_lt_of_mem s.2; omega) (hn.trans hs) (hr.trans hs)
      (fun b hb => core_arithmetic_le_lem_6308 (hR b hb) hs) (fun i hi => ?_) (abelian_heights_prop_of_mvpoly_poly_lem_66 hz h5 core_arithmetic_eq_lem_23628) hT
    by_cases his : i = s
    · rw [his, update_self]
      exact polynomial_rings_prop_of_mvpoly_poly_lem_816 (fun _ => ()) (fun _ => rfl) Subtype.val_injective
        (core_arithmetic_le_lem_6308 h4 ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))
    · rw [update_of_ne his]
      exact core_arithmetic_le_lem_6308 (hG i (by simpa [his] using hi)) hs
  have h_card_le_hyp_46 : Fintype.card A ≤ Fintype.card Z := Fintype.card_subtype_le _
  obtain ⟨S, hS, hmem⟩ := mvpoly_poly_coeff_le_lem_100 (ι := A ⊕ Fin r × σ) (n := n) (by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact (add_le_add h_card_le_hyp_46 (Nat.mul_le_mul_left r (Fintype.card_le_of_injective f hf))).trans hn)
      (e n)
  obtain ⟨x, hx, coeff_ne_zero_of_val_lem⟩ :=
    hd ((S.filter fun H => H ≠ 0 ∧ ConvexMeasurePermNs core_arithmetic_prop_of_matrix_lem (e n) H).image (abs_le_lem_6 (z ∘ Subtype.val)))
    (by
      refine (Finset.sum_le_card_nsmul _ _ (e n) (Finset.forall_mem_image.2 fun H hH =>
        (mvpoly_poly_tot_deg_le_lem_162 _ H).trans (Finset.mem_filter.1 hH).2.2.2.1)).trans (le_trans ?_ hT')
      refine (Nat.mul_le_mul_right _ (Finset.card_image_le.trans
        ((Finset.card_filter_le _ _).trans hS))).trans ?_
      rw [mul_comm]
      exact Nat.le_add_left _ _)
    (Finset.forall_mem_image.2 fun H hH => have := (Finset.mem_filter.1 hH).2
      ⟨fun h0 => hc ⟨H, this.1, this.2, h0⟩, WittSubspaceNs94.abs_le_lem_6 _ this.2.1⟩)
  obtain ⟨H, h0, hH, h_step_hyp_21172⟩ | ⟨v, core_arithmetic_eq_lem_15176, hI⟩ := mvpoly_poly_exists_lem_192 h hf Subtype.val_injective hn
    (fun i hi => hG i (by simpa using hi)) hR hz fun j => (hP _ (hx j)).1
  · exact absurd h_step_hyp_21172 (coeff_ne_zero_of_val_lem _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hmem H hH.2.1 hH.2.2,
      h0, hH⟩)))
  have h1 : r * η + Fintype.card σ * ∑ j, logHeight (x j) ≤ ∑ j, logHeight (wittSubspaceDef_430 (v j)) := by
    simpa [Finset.sum_add_distrib, Finset.mul_sum] using
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => (hP _ (hx j)).2.2 _ (core_arithmetic_eq_lem_15176 j)
  have h2 : ∑ j, logHeight (x j) ≤ r * μ := by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ μ fun j _ => (hP _ (hx j)).2.1
  have h3 : 0 ≤ logHeight z := logHeight_nonneg z
  have h4 : (1 / (n + 1) : ℝ) * (logHeight z + ∑ j, logHeight (x j)) ≤ logHeight z + μ := by
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hr) hμ,
      mul_nonneg h3 (Nat.cast_nonneg (α := ℝ) n)]
  have h5 : 0 ≤ 1 + Real.log |(discr F : ℝ)| :=
    add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F)))
  have core_arithmetic_eq_lem_23628 : C n (finrank ℚ F) ≤ ∑ m ∈ Finset.range T, C m (finrank ℚ F) :=
    Finset.single_le_sum (f := fun m => C m (finrank ℚ F)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (lt_of_lt_of_le (by unfold matrix_linear_eq_lem_192; omega) hT'))
  nlinarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 core_arithmetic_eq_lem_23628) h5,
    mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 h_card_le_hyp_46) h3]

theorem log_height_card_le_of_inj_lem (h : PolynomialRingsNs780 e C) (hf : Injective f)
    (hn : Fintype.card Z + r * Fintype.card ι ≤ n) (hr : r ≤ n)
    (hR : ∀ b ∉ range f, ConvexMeasurePermNs Sum.isLeft n (R b)) {P : Set (ι → F)} {η μ : ℝ} (hμ : 0 ≤ μ)
    (hP : ∀ x ∈ P, ConvexMeasureNs18 f (fun b => abs_le_lem_6 z (R b)) x ∧ logHeight x ≤ μ ∧
      ∀ v, LinearRecurrenceNs4 f (fun b => abs_le_lem_6 z (R b)) x v →
        η + Fintype.card σ * logHeight x ≤ logHeight (wittSubspaceDef_430 v))
    (hd : ConvexMeasureNs58 r (bound e n) f P) :
    r * η ≤ (Fintype.card Z + 1) * logHeight z + μ +
      (∑ m ∈ Finset.range (bound e n), C m (finrank ℚ F) : ℕ) * (1 + Real.log |(discr F : ℝ)|) :=
  mvpoly_poly_le_of_log_height_inj_lem_2 h hf hμ hP hd (n + 1) n Finset.univ 0
    (Nat.lt_succ_of_le (le_self_add.trans hn)) hn hr hR
    (fun i hi => absurd (Finset.mem_univ i) hi) ⟨fun _ _ => map_zero _, fun _ hw _ =>
      funext fun i => hw ⟨i, Finset.mem_univ i⟩⟩ le_rfl

end WittSubspaceNs1178

section

open ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix NumberField

section
variable {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (L : AddSubgroup (WittSubspaceStruct296 (Fin g)))

def MatrixLinearNs1424 (q : ℕ) (F : MatrixStruct42 (Fin g) → ℂ) : Prop :=
  ComplexAnalyticNs112 Ω q F ∧ ∀ l ∈ L, complex_analytic_prop_lem_48 q (wittSubspaceDef_998 l) F = F

noncomputable def wittSubspaceDef_16 (r : ℕ) (t : WittSubspaceStruct296 (Fin g)) (a : MatrixStruct42 (Fin g)) : ℂ :=
  complex_analytic_prop_lem_48 1 (wittSubspaceDef_998 t) (matrixDef_518 Ω) ((r : ℝ) • a)

variable {L}

def ConvexMeasureNs1152 (u : AddMonoid.End (WittSubspaceStruct296 (Fin g) ⧸ L)) (n : ℕ) (a a' : WittSubspaceStruct296 (Fin g)) : Prop :=
  u ((n : ℚ)⁻¹ • a : WittSubspaceStruct296 (Fin g)) = ((n : ℚ)⁻¹ • a' : WittSubspaceStruct296 (Fin g))

def CoreArithmeticNs1308 (σ : RingAut ℂ) (u : AddMonoid.End (WittSubspaceStruct296 (Fin g) ⧸ L))
    (F F' : MatrixStruct42 (Fin g) → ℂ) : Prop :=
  ∀ a, ∃ n ≠ 0, ∀ a', ConvexMeasureNs1152 u n a a' → σ (F (wittSubspaceDef_998 a)) = F' (wittSubspaceDef_998 a')

end

structure PolynomialRingsNs1366 (g k : ℕ) (Γ : Subgroup (RingAut ℂ)) where
  Ω : Matrix (Fin g) (Fin g) ℂ
  lattice : AddSubgroup (WittSubspaceStruct296 (Fin g))
  action : Γ →* AddMonoid.End (WittSubspaceStruct296 (Fin g) ⧸ lattice)
  absDef_314 : ComplexAnalyticNs12 Ω
  ne_zero : k ≠ 0
  le : lattice ≤ submoduleMatrixPrimeDef _
  exponent : ∀ l ∈ submoduleMatrixPrimeDef _, k • l ∈ lattice
  pairing : ∀ (σ : Γ) a b, ∃ n ≠ 0, ∀ a' b', ConvexMeasureNs1152 (action σ) n a a' → ConvexMeasureNs1152 (action σ) n b b' →
    σ.1 (wittSubspaceDef_304 (wittSubspaceDef_194 a b : ℚ)) = wittSubspaceDef_304 (wittSubspaceDef_194 a' b' : ℚ)
  conjugate : ∀ σ : Γ, ∃ r ≠ 0, ∃ F ≠ 0, ∃ F', MatrixLinearNs1424 Ω lattice (r ^ 2) F ∧
    MatrixLinearNs1424 Ω lattice (r ^ 2) F' ∧
    CoreArithmeticNs1308 σ.1 (action σ) F F'

namespace PolynomialRingsNs1366

variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)} (X : PolynomialRingsNs1366 g k Γ)

def finrank_abs_zmod_ne_zero_lem : Set (WittSubspaceStruct296 (Fin g) ⧸ X.lattice) := {y | ∀ σ, X.action σ y = y}

def ArtinGaloisNs3030 (r : ℕ) : Prop := ∀ F, MatrixLinearNs1424 X.Ω X.lattice (r ^ 2) F →
  (∀ a : WittSubspaceStruct296 (Fin g), (a : WittSubspaceStruct296 (Fin g) ⧸ X.lattice) ∈ X.finrank_abs_zmod_ne_zero_lem →
    F (wittSubspaceDef_998 a) = 0) → F = 0

structure MatrixStruct114 (p : WittSubspaceStruct296 (Fin g) →ₗ[ℚ] WittSubspaceStruct296 (Fin g)) (c : ℕ) : Prop where
  linear : ∃ N : Matrix (Fin g) (Fin g) ℂ, ∀ a,
    matrixDef_640 X.Ω (wittSubspaceDef_998 (p a)) = N *ᵥ matrixDef_640 X.Ω (wittSubspaceDef_998 a)
  adjoint : ∀ a b, wittSubspaceDef_194 (p a) b = wittSubspaceDef_194 a (p b)
  idempotent : ∀ a, p (p a) = p a
  proper : p ≠ LinearMap.id
  denominator : ∀ l ∈ X.lattice, c • p l ∈ X.lattice
  schemes_curves_eq_lem_248 : ∀ σ a, ∃ a', X.action σ (p a) = p a'

end PolynomialRingsNs1366

def IsFinrankComputableNcardExistsPred : Prop :=
  ∃ D : ℕ → ℕ, Computable D ∧ ∀ (t : ℕ) (K : schemesCurvesDef_174) [NumberField K] (A : SchemesCurvesStruct128 K),
  schemesCurvesDef_674 A + Module.finrank ℚ K ≤ t → ∃ (Γ : _) (X : PolynomialRingsNs1366 (8 * schemesCurvesDef_674 A) 1 Γ),
    Γ.index ≠ 0 ∧ Γ.index ≤ D t ∧
    {P : SchemesCurvesStruct194 A | IsOfFinAddOrder P ∧ ∀ s : primeDef_36 K,
      s • P = P}.encard ≤ X.finrank_abs_zmod_ne_zero_lem.encard

def IsNcardExistsPred26 : Prop := ∀ g Γ (X : PolynomialRingsNs1366 g 1 Γ), Γ.index ≠ 0 →
  ∃ Y : PolynomialRingsNs1366 (g * Γ.index) 1 ⊤, X.finrank_abs_zmod_ne_zero_lem.encard ≤ Y.finrank_abs_zmod_ne_zero_lem.encard

def IsPrimeSuppAbsExistsPred : Prop :=
  ∃ H : ℕ → ℕ, Computable H ∧ ∀ g k r t Γ (X : PolynomialRingsNs1366 g k Γ), g + k + r ≤ t → r ≠ 0 →
  Even r → ¬ X.ArtinGaloisNs3030 r → ∃ p, X.MatrixStruct114 p (H t).factorial ∧
    ∀ y ∈ X.finrank_abs_zmod_ne_zero_lem, ∃ a, (H t).factorial • y = (p a : WittSubspaceStruct296 (Fin g))

def IsNcardAbsExistsPred18 : Prop := ∀ g k c Γ (X : PolynomialRingsNs1366 g k Γ) p, c ≠ 0 → X.MatrixStruct114 p c →
  ∃ g' < g, ∃ Y : PolynomialRingsNs1366 g' (k * k * c) Γ,
    {y ∈ X.finrank_abs_zmod_ne_zero_lem | ∃ a, y = (p a : WittSubspaceStruct296 (Fin g))}.encard ≤ Y.finrank_abs_zmod_ne_zero_lem.encard

end CoreArithmeticNs2522

end
