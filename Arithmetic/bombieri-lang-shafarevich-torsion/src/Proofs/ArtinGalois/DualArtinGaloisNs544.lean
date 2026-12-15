module
public import Proofs.CoreArithmetic.DualCoreArithmeticEqPart2

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual
open Polynomial KaehlerDifferential
open scoped NNReal

namespace ArtinGaloisNs1052

variable {F : Type} [Field F] [Algebra ArtinGaloisStruct462 F] {g : ℕ} (v : Valuation F ℝ≥0) (T : Fin g → F)

def ArtinGaloisNs544 (ω : Ω[F⁄ArtinGaloisStruct462]) : Prop :=
  ∃ a : Fin g → F, (∀ i, v (a i) ≤ 1) ∧ ω = ∑ i, a i • D ArtinGaloisStruct462 F (T i)

variable {v T}

theorem witt_sum_mem_lem : ArtinGaloisNs544 v T 0 := ⟨0, fun i => by simp, by simp⟩

theorem ArtinGaloisNs544.add {ω ω' : Ω[F⁄ArtinGaloisStruct462]} (h : ArtinGaloisNs544 v T ω) (h' : ArtinGaloisNs544 v T ω') : ArtinGaloisNs544 v T (ω + ω') := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨b, hb, rfl⟩ := h'
  refine ⟨a + b, fun i => v.map_add_le (ha i) (hb i), ?_⟩
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem ArtinGaloisNs544.smul {ω : Ω[F⁄ArtinGaloisStruct462]} (h : ArtinGaloisNs544 v T ω) {c : F} (hc : v c ≤ 1) : ArtinGaloisNs544 v T (c • ω) := by
  obtain ⟨a, ha, rfl⟩ := h
  refine ⟨fun i => c * a i, fun i => ?_, ?_⟩
  · rw [map_mul]
    exact mul_le_one' hc (ha i)
  · simp only [Finset.smul_sum, mul_smul]

theorem ArtinGaloisNs544.mvpoly_poly_eq_lem_14 {ω : Ω[F⁄ArtinGaloisStruct462]} (h : ArtinGaloisNs544 v T ω) : ArtinGaloisNs544 v T (-ω) := by
  simpa using h.smul (c := -1) (by simp)

theorem sum_mem_of_witt_lem_4 {ι : Type} (s : Finset ι) {ω : ι → Ω[F⁄ArtinGaloisStruct462]} (h : ∀ i ∈ s, ArtinGaloisNs544 v T (ω i)) :
    ArtinGaloisNs544 v T (∑ i ∈ s, ω i) :=
  Finset.sum_induction _ _ (fun _ _ => ArtinGaloisNs544.add) witt_sum_mem_lem h

variable (v T) in
def artinGaloisDef_430 : Subring F where
  carrier := {f | v f ≤ 1 ∧ ArtinGaloisNs544 v T (D ArtinGaloisStruct462 F f)}
  zero_mem' := ⟨by simp, by simpa using witt_sum_mem_lem⟩
  one_mem' := ⟨by simp, by simpa using witt_sum_mem_lem⟩
  add_mem' := fun ha hb => ⟨v.map_add_le ha.1 hb.1, by rw [map_add]; exact ha.2.add hb.2⟩
  mul_mem' := fun ha hb => ⟨by rw [map_mul]; exact mul_le_one' ha.1 hb.1, by
    rw [Derivation.leibniz]; exact (hb.2.smul ha.1).add (ha.2.smul hb.1)⟩
  neg_mem' := fun ha => ⟨by rw [Valuation.map_neg]; exact ha.1, by rw [map_neg]; exact ha.2.mvpoly_poly_eq_lem_14⟩

theorem artin_galois_iff_lem_686 {f : F} : f ∈ artinGaloisDef_430 v T ↔ v f ≤ 1 ∧ ArtinGaloisNs544 v T (D ArtinGaloisStruct462 F f) := Iff.rfl

theorem artin_galois_mem_lem_132 {f b : F} (hf : v f ≤ 1) (hb : b ∈ artinGaloisDef_430 v T) (hb1 : v b = 1)
    (hfb : f * b ∈ artinGaloisDef_430 v T) : f ∈ artinGaloisDef_430 v T := by
  refine ⟨hf, ?_⟩
  have polynomial_rings_eq_lem_496 : b ≠ 0 := by
    rintro rfl
    simp at hb1
  have hD : D ArtinGaloisStruct462 F f = b⁻¹ • (D ArtinGaloisStruct462 F (f * b) - f • D ArtinGaloisStruct462 F b) := by
    rw [Derivation.leibniz, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ polynomial_rings_eq_lem_496, one_smul]
  rw [hD, sub_eq_add_neg]
  exact (hfb.2.add (hb.2.smul hf).mvpoly_poly_eq_lem_14).smul (by rw [map_inv₀, hb1, inv_one])

theorem artin_galois_le_lem_2394 {i : Fin g} (h : v (T i) ≤ 1) : T i ∈ artinGaloisDef_430 v T := by
  refine ⟨h, Pi.single i 1, fun j => ?_, ?_⟩
  · by_cases hj : j = i
    · subst hj
      simp
    · simp [Pi.single_apply, hj]
  · simp [Pi.single_apply]

theorem coeff_mem_lem {c : ArtinGaloisStruct462} (h : v (algebraMap ArtinGaloisStruct462 F c) ≤ 1) : algebraMap ArtinGaloisStruct462 F c ∈ artinGaloisDef_430 v T :=
  ⟨h, by rw [Derivation.map_algebraMap]; exact witt_sum_mem_lem⟩

theorem artin_galois_mem_of_mvpoly_poly_lem_90 {E : Type} [Field E] [Algebra E F] {p : E[X]} {y : F} (hy : y ∈ artinGaloisDef_430 v T)
    (hp : ∀ i, algebraMap E F (p.coeff i) ∈ artinGaloisDef_430 v T) : aeval y p ∈ artinGaloisDef_430 v T := by
  rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
  exact Subring.sum_mem _ fun i _ => Subring.mul_mem _ (hp i) (Subring.pow_mem _ hy _)

theorem mvpoly_poly_mem_lem_324 {P : MvPolynomial (Fin g) ArtinGaloisStruct462} (hT : ∀ i, T i ∈ artinGaloisDef_430 v T)
    (hP : ∀ d, algebraMap ArtinGaloisStruct462 F (P.coeff d) ∈ artinGaloisDef_430 v T) : MvPolynomial.aeval T P ∈ artinGaloisDef_430 v T := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  exact Subring.sum_mem _ fun d _ =>
    Subring.mul_mem _ (hP d) (Subring.prod_mem _ fun i _ => Subring.pow_mem _ (hT i) _)

theorem deriv_eq_lem_620 (p : F[X]) (y : F) : D ArtinGaloisStruct462 F (p.eval y) =
    (p.derivative.eval y) • D ArtinGaloisStruct462 F y + p.sum fun i c => y ^ i • D ArtinGaloisStruct462 F c := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval_add, map_add, hp, hq, derivative_add, eval_add, add_smul, Polynomial.sum_add_index]
    · abel
    · intro i
      simp
    · intro i a b
      rw [map_add, smul_add]
  | monomial n c =>
    rw [eval_monomial, derivative_monomial, eval_monomial, Polynomial.sum_monomial_index]
    · rw [Derivation.leibniz, Derivation.leibniz_pow]
      congr 1
      simp only [← Nat.cast_smul_eq_nsmul F, smul_smul, mul_assoc]
    · simp

theorem artin_galois_prop_of_mvpoly_poly_lem_434 {s : ArtinGaloisDefsNs6} (matrix_linear_eq_lem_8968 : CoreArithmeticNs1794 s v)
    (hrep : ∀ x, v x ≤ 1 → ∃ a b : MvPolynomial (Fin g) ArtinGaloisStruct462, (∀ d, s.v (a.coeff d) ≤ 1 ∧ s.v (b.coeff d) ≤ 1) ∧
      v (MvPolynomial.aeval T b) = 1 ∧ x * MvPolynomial.aeval T b = MvPolynomial.aeval T a)
    (htop : IntermediateField.adjoin ArtinGaloisStruct462 (Set.range T) = ⊤) (hG : ArtinGaloisNs1820 s.v v T) : IsFrame v T := by
  have hmem : ∀ i, v (T i) ≤ 1 := fun i => by
    have := hG (MvPolynomial.X i)
    simp only [MvPolynomial.aeval_X, MvPolynomial.support_X, Finset.sup_singleton, MvPolynomial.coeff_X,
      ↓reduceIte, map_one] at this
    exact this.le
  refine ⟨⟨?_, ?_⟩, hmem, fun x hx => ?_⟩
  · rw [algebraicIndependent_iff]
    intro p hp
    by_contra coeff_ne_zero_of_val_lem
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 coeff_ne_zero_of_val_lem
    have h1 := hG p
    rw [hp, map_zero] at h1
    have h2 : s.v (p.coeff d) ≤ p.support.sup fun d => s.v (p.coeff d) :=
      Finset.le_sup (f := fun d => s.v (p.coeff d)) (MvPolynomial.mem_support_iff.2 hd)
    rw [← h1, nonpos_iff_eq_zero, Valuation.zero_iff] at h2
    exact hd h2
  · exact Module.Finite.of_equiv_equiv
      ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv).toRingEquiv.symm (RingEquiv.refl F)
      (by ext y; rfl)
  · have hT : ∀ i, T i ∈ artinGaloisDef_430 v T := fun i => artin_galois_le_lem_2394 (hmem i)
    have hc : ∀ c : ArtinGaloisStruct462, s.v c ≤ 1 → algebraMap ArtinGaloisStruct462 F c ∈ artinGaloisDef_430 v T := fun c hc =>
      coeff_mem_lem (by rw [matrix_linear_eq_lem_8968.const]; exact hc)
    obtain ⟨a, b, hab, hb1, hxb⟩ := hrep x hx
    have hb := mvpoly_poly_mem_lem_324 hT fun d => hc _ (hab d).2
    have ha := mvpoly_poly_mem_lem_324 hT fun d => hc _ (hab d).1
    exact (artin_galois_mem_lem_132 hx hb hb1 (hxb ▸ ha)).2

theorem artin_galois_prop_of_coeff_lem_10 {E : Type} [Field E] [Algebra ArtinGaloisStruct462 E] [Algebra E F] [IsScalarTower ArtinGaloisStruct462 E F]
    {v : Valuation F ℝ≥0} {y : F} {T : Fin g → E}
    (hrep : ∀ x, v x ≤ 1 → ∃ a b : E[X], (∀ i, v (algebraMap E F (a.coeff i)) ≤ 1 ∧
      v (algebraMap E F (b.coeff i)) ≤ 1) ∧ v (aeval y b) = 1 ∧ x * aeval y b = aeval y a)
    (hy : ConvexMeasureNs2102 E v y) (hT : IsFrame (v.comap (algebraMap E F)) T) : IsFrame v (algebraMap E F ∘ T) := by
  obtain ⟨h_step_hyp_7018, h_step_hyp_60118, hcoeff, diff_deriv_eq_lem_12⟩ := hy
  set S := artinGaloisDef_430 v (algebraMap E F ∘ T)
  have h_step_hyp_40776 : ∀ e : E, v (algebraMap E F e) ≤ 1 → algebraMap E F e ∈ S := by
    intro e he
    obtain ⟨a, ha, hD⟩ := hT.span e he
    refine ⟨he, fun i => algebraMap E F (a i), fun i => ha i, ?_⟩
    have := congrArg (KaehlerDifferential.map ArtinGaloisStruct462 ArtinGaloisStruct462 E F) hD
    rw [KaehlerDifferential.map_D, map_sum] at this
    rw [this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.map_smul, KaehlerDifferential.map_D, algebraMap_smul]
    rfl
  have hvy : v y ≤ 1 := by
    by_contra hlt
    push_neg at hlt
    have h_step_hyp_18768 := minpoly.monic h_step_hyp_7018
    have hn := minpoly.natDegree_pos h_step_hyp_7018
    have h0 : aeval y (minpoly E y) = 0 := minpoly.aeval E y
    rw [aeval_eq_sum_range, Finset.sum_range_succ, h_step_hyp_18768.coeff_natDegree, one_smul] at h0
    have h1 := eq_neg_of_add_eq_zero_right h0
    have h2 : v (y ^ (minpoly E y).natDegree) ≤ v y ^ ((minpoly E y).natDegree - 1) := by
      rw [h1, Valuation.map_neg]
      refine v.map_sum_le fun i hi => ?_
      rw [Algebra.smul_def, map_mul, map_pow]
      have hi' : i ≤ (minpoly E y).natDegree - 1 := by
        have := Finset.mem_range.1 hi
        omega
      calc v (algebraMap E F ((minpoly E y).coeff i)) * v y ^ i ≤ 1 * v y ^ ((minpoly E y).natDegree - 1) :=
            mul_le_mul' (hcoeff i) (pow_le_pow_right₀ hlt.le hi')
        _ = _ := one_mul _
    rw [map_pow] at h2
    exact absurd h2 (not_le.2 (pow_lt_pow_right₀ hlt (by omega)))
  have h_step_hyp_13630 : ArtinGaloisNs544 v (algebraMap E F ∘ T) (D ArtinGaloisStruct462 F y) := by
    have h := deriv_eq_lem_620 ((minpoly E y).map (algebraMap E F)) y
    rw [eval_map_algebraMap, minpoly.aeval, map_zero, derivative_map, eval_map_algebraMap] at h
    have hu : aeval y (derivative (minpoly E y)) ≠ 0 := by
      intro h'
      rw [h'] at diff_deriv_eq_lem_12
      simp at diff_deriv_eq_lem_12
    have h' := eq_neg_of_add_eq_zero_left h.symm
    have h_step_hyp_40900 : D ArtinGaloisStruct462 F y = (aeval y (derivative (minpoly E y)))⁻¹ •
        -(((minpoly E y).map (algebraMap E F)).sum fun i c => y ^ i • D ArtinGaloisStruct462 F c) := by
      rw [← h', smul_smul, inv_mul_cancel₀ hu, one_smul]
    rw [h_step_hyp_40900]
    refine ArtinGaloisNs544.smul (ArtinGaloisNs544.mvpoly_poly_eq_lem_14 ?_) (by rw [map_inv₀, diff_deriv_eq_lem_12, inv_one])
    rw [Polynomial.sum_def]
    refine sum_mem_of_witt_lem_4 _ fun i _ => ?_
    rw [coeff_map]
    exact (h_step_hyp_40776 _ (hcoeff i)).2.smul (by rw [map_pow]; exact pow_le_one' hvy _)
  have hyS : y ∈ S := ⟨hvy, h_step_hyp_13630⟩
  refine ⟨⟨hT.basis.1.map' (f := IsScalarTower.toAlgHom ArtinGaloisStruct462 E F) (algebraMap E F).injective, ?_⟩,
    fun i => hT.mem i, fun x hx => ?_⟩
  · haveI : FiniteDimensional E F := by
      have := IntermediateField.adjoin.finiteDimensional h_step_hyp_7018
      rw [h_step_hyp_60118] at this
      exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
    set K := IntermediateField.adjoin ArtinGaloisStruct462 (Set.range T)
    haveI : FiniteDimensional K E := hT.basis.2
    have hK : K.map (IsScalarTower.toAlgHom ArtinGaloisStruct462 E F) =
        IntermediateField.adjoin ArtinGaloisStruct462 (Set.range (algebraMap E F ∘ T)) := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      rfl
    haveI : Module.Finite K F := Module.Finite.trans E F
    rw [← hK]
    exact Module.Finite.of_equiv_equiv (IntermediateField.equivMap K (IsScalarTower.toAlgHom ArtinGaloisStruct462 E F)).toRingEquiv
      (RingEquiv.refl F) (by ext k; rfl)
  · obtain ⟨a, b, hab, hb1, hxb⟩ := hrep x hx
    have hb := artin_galois_mem_of_mvpoly_poly_lem_90 hyS fun i => h_step_hyp_40776 _ (hab i).2
    have ha := artin_galois_mem_of_mvpoly_poly_lem_90 hyS fun i => h_step_hyp_40776 _ (hab i).1
    exact (artin_galois_mem_lem_132 hx hb hb1 (hxb ▸ ha)).2

end ArtinGaloisNs1052

public theorem artin_galois_eq_lem_1142 : IsCoreArithmeticEqPred530 := by
  intro _ h_le_hyp_1434 h_eq_hyp_2758 h_step_hyp_12922
  refine ⟨?_, ?_⟩
  · intro E F _ _ _ _ _ _ s v y g T matrix_linear_eq_lem_8968 hy hT
    exact ArtinGaloisNs1052.artin_galois_prop_of_coeff_lem_10 (h_step_hyp_12922 E F s v y matrix_linear_eq_lem_8968 hy).2 hy hT
  · intro F _ _ s v g T htop hG
    obtain ⟨matrix_linear_eq_lem_8968, hrep⟩ := h_eq_hyp_2758 ArtinGaloisStruct462 F g T s s.v v (h_le_hyp_1434 s).1 htop hG
    exact ArtinGaloisNs1052.artin_galois_prop_of_mvpoly_poly_lem_434 matrix_linear_eq_lem_8968 hrep htop hG

end Arithmetic2.AbelianHeights.Dual
