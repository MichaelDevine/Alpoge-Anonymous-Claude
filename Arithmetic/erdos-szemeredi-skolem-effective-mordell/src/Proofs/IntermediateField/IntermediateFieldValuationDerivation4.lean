module
public import Proofs.General.AuxLemmas259

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual
open Polynomial KaehlerDifferential
open scoped NNReal

namespace AuxNs2402

variable {F : Type} [Field F] [Algebra aux_sym_7787 F] {g : ℕ} (v : Valuation F ℝ≥0) (T : Fin g → F)

def AuxNs1362 (ω : Ω[F⁄aux_sym_7787]) : Prop :=
  ∃ a : Fin g → F, (∀ i, v (a i) ≤ 1) ∧ ω = ∑ i, a i • D aux_sym_7787 F (T i)

variable {v T}

theorem aux_lem_13488 : AuxNs1362 v T 0 := ⟨0, fun i => by simp, by simp⟩

theorem AuxNs1362.add {ω ω' : Ω[F⁄aux_sym_7787]} (h : AuxNs1362 v T ω) (h' : AuxNs1362 v T ω') : AuxNs1362 v T (ω + ω') := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨b, hb, rfl⟩ := h'
  refine ⟨a + b, fun i => v.map_add_le (ha i) (hb i), ?_⟩
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem AuxNs1362.smul {ω : Ω[F⁄aux_sym_7787]} (h : AuxNs1362 v T ω) {c : F} (hc : v c ≤ 1) : AuxNs1362 v T (c • ω) := by
  obtain ⟨a, ha, rfl⟩ := h
  refine ⟨fun i => c * a i, fun i => ?_, ?_⟩
  · rw [map_mul]
    exact mul_le_one' hc (ha i)
  · simp only [Finset.smul_sum, mul_smul]

theorem AuxNs1362.aux_sym_191 {ω : Ω[F⁄aux_sym_7787]} (h : AuxNs1362 v T ω) : AuxNs1362 v T (-ω) := by
  simpa using h.smul (c := -1) (by simp)

theorem sum_mem_of_finset_lem_37 {ι : Type} (s : Finset ι) {ω : ι → Ω[F⁄aux_sym_7787]} (h : ∀ i ∈ s, AuxNs1362 v T (ω i)) :
    AuxNs1362 v T (∑ i ∈ s, ω i) :=
  Finset.sum_induction _ _ (fun _ _ => AuxNs1362.add) aux_lem_13488 h

variable (v T) in
def subringDef_11 : Subring F where
  carrier := {f | v f ≤ 1 ∧ AuxNs1362 v T (D aux_sym_7787 F f)}
  zero_mem' := ⟨by simp, by simpa using aux_lem_13488⟩
  one_mem' := ⟨by simp, by simpa using aux_lem_13488⟩
  add_mem' := fun ha hb => ⟨v.map_add_le ha.1 hb.1, by rw [map_add]; exact ha.2.add hb.2⟩
  mul_mem' := fun ha hb => ⟨by rw [map_mul]; exact mul_le_one' ha.1 hb.1, by
    rw [Derivation.leibniz]; exact (hb.2.smul ha.1).add (ha.2.smul hb.1)⟩
  neg_mem' := fun ha => ⟨by rw [Valuation.map_neg]; exact ha.1, by rw [map_neg]; exact ha.2.aux_sym_191⟩

theorem aux_iff_lem_1691 {f : F} : f ∈ subringDef_11 v T ↔ v f ≤ 1 ∧ AuxNs1362 v T (D aux_sym_7787 F f) := Iff.rfl

theorem aux_mem_lem_247 {f b : F} (hf : v f ≤ 1) (hb : b ∈ subringDef_11 v T) (hb1 : v b = 1)
    (hfb : f * b ∈ subringDef_11 v T) : f ∈ subringDef_11 v T := by
  refine ⟨hf, ?_⟩
  have aux_sym_989 : b ≠ 0 := by
    rintro rfl
    simp at hb1
  have hD : D aux_sym_7787 F f = b⁻¹ • (D aux_sym_7787 F (f * b) - f • D aux_sym_7787 F b) := by
    rw [Derivation.leibniz, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ aux_sym_989, one_smul]
  rw [hD, sub_eq_add_neg]
  exact (hfb.2.add (hb.2.smul hf).aux_sym_191).smul (by rw [map_inv₀, hb1, inv_one])

theorem aux_mem_lem_1731 {i : Fin g} (h : v (T i) ≤ 1) : T i ∈ subringDef_11 v T := by
  refine ⟨h, Pi.single i 1, fun j => ?_, ?_⟩
  · by_cases hj : j = i
    · subst hj
      simp
    · simp [Pi.single_apply, hj]
  · simp [Pi.single_apply]

theorem alg_hom_mem_lem {c : aux_sym_7787} (h : v (algebraMap aux_sym_7787 F c) ≤ 1) : algebraMap aux_sym_7787 F c ∈ subringDef_11 v T :=
  ⟨h, by rw [Derivation.map_algebraMap]; exact aux_lem_13488⟩

theorem aux_sym_8037 {E : Type} [Field E] [Algebra E F] {p : E[X]} {y : F} (hy : y ∈ subringDef_11 v T)
    (hp : ∀ i, algebraMap E F (p.coeff i) ∈ subringDef_11 v T) : aeval y p ∈ subringDef_11 v T := by
  rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
  exact Subring.sum_mem _ fun i _ => Subring.mul_mem _ (hp i) (Subring.pow_mem _ hy _)

theorem mvpoly_aeval_mem_lem_15 {P : MvPolynomial (Fin g) aux_sym_7787} (hT : ∀ i, T i ∈ subringDef_11 v T)
    (hP : ∀ d, algebraMap aux_sym_7787 F (P.coeff d) ∈ subringDef_11 v T) : MvPolynomial.aeval T P ∈ subringDef_11 v T := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  exact Subring.sum_mem _ fun d _ =>
    Subring.mul_mem _ (hP d) (Subring.prod_mem _ fun i _ => Subring.pow_mem _ (hT i) _)

theorem eval_sum_of_poly_lem_2 (p : F[X]) (y : F) : D aux_sym_7787 F (p.eval y) =
    (p.derivative.eval y) • D aux_sym_7787 F y + p.sum fun i c => y ^ i • D aux_sym_7787 F c := by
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

theorem of_intermediate_field_mvpoly_lem_8 {s : aux_sym_3292} (aux_sym_7039 : AuxNs3083 s v)
    (hrep : ∀ x, v x ≤ 1 → ∃ a b : MvPolynomial (Fin g) aux_sym_7787, (∀ d, s.v (a.coeff d) ≤ 1 ∧ s.v (b.coeff d) ≤ 1) ∧
      v (MvPolynomial.aeval T b) = 1 ∧ x * MvPolynomial.aeval T b = MvPolynomial.aeval T a)
    (htop : IntermediateField.adjoin aux_sym_7787 (Set.range T) = ⊤) (hG : AuxNs4021 s.v v T) : AuxNs564 v T := by
  have hmem : ∀ i, v (T i) ≤ 1 := fun i => by
    have := hG (MvPolynomial.X i)
    simp only [MvPolynomial.aeval_X, MvPolynomial.support_X, Finset.sup_singleton, MvPolynomial.coeff_X,
      ↓reduceIte, map_one] at this
    exact this.le
  refine ⟨⟨?_, ?_⟩, hmem, fun x hx => ?_⟩
  · rw [algebraicIndependent_iff]
    intro p hp
    by_contra aux_sym_8036
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 aux_sym_8036
    have h1 := hG p
    rw [hp, map_zero] at h1
    have h2 : s.v (p.coeff d) ≤ p.support.sup fun d => s.v (p.coeff d) :=
      Finset.le_sup (f := fun d => s.v (p.coeff d)) (MvPolynomial.mem_support_iff.2 hd)
    rw [← h1, nonpos_iff_eq_zero, Valuation.zero_iff] at h2
    exact hd h2
  · exact Module.Finite.of_equiv_equiv
      ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv).toRingEquiv.symm (RingEquiv.refl F)
      (by ext y; rfl)
  · have hT : ∀ i, T i ∈ subringDef_11 v T := fun i => aux_mem_lem_1731 (hmem i)
    have hc : ∀ c : aux_sym_7787, s.v c ≤ 1 → algebraMap aux_sym_7787 F c ∈ subringDef_11 v T := fun c hc =>
      alg_hom_mem_lem (by rw [aux_sym_7039.const]; exact hc)
    obtain ⟨a, b, hab, hb1, hxb⟩ := hrep x hx
    have hb := mvpoly_aeval_mem_lem_15 hT fun d => hc _ (hab d).2
    have ha := mvpoly_aeval_mem_lem_15 hT fun d => hc _ (hab d).1
    exact (aux_mem_lem_247 hx hb hb1 (hxb ▸ ha)).2

theorem alg_hom_of_valuation_poly_lem {E : Type} [Field E] [Algebra aux_sym_7787 E] [Algebra E F] [IsScalarTower aux_sym_7787 E F]
    {v : Valuation F ℝ≥0} {y : F} {T : Fin g → E}
    (hrep : ∀ x, v x ≤ 1 → ∃ a b : E[X], (∀ i, v (algebraMap E F (a.coeff i)) ≤ 1 ∧
      v (algebraMap E F (b.coeff i)) ≤ 1) ∧ v (aeval y b) = 1 ∧ x * aeval y b = aeval y a)
    (hy : AuxNs6535 E v y) (hT : AuxNs564 (v.comap (algebraMap E F)) T) : AuxNs564 v (algebraMap E F ∘ T) := by
  obtain ⟨h_step_6147, h_step_53221, hcoeff, aux_sym_2511⟩ := hy
  set S := subringDef_11 v (algebraMap E F ∘ T)
  have h_step_36023 : ∀ e : E, v (algebraMap E F e) ≤ 1 → algebraMap E F e ∈ S := by
    intro e he
    obtain ⟨a, ha, hD⟩ := hT.span e he
    refine ⟨he, fun i => algebraMap E F (a i), fun i => ha i, ?_⟩
    have := congrArg (KaehlerDifferential.map aux_sym_7787 aux_sym_7787 E F) hD
    rw [KaehlerDifferential.map_D, map_sum] at this
    rw [this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.map_smul, KaehlerDifferential.map_D, algebraMap_smul]
    rfl
  have hvy : v y ≤ 1 := by
    by_contra hlt
    push_neg at hlt
    have h_step_16576 := minpoly.monic h_step_6147
    have hn := minpoly.natDegree_pos h_step_6147
    have h0 : aeval y (minpoly E y) = 0 := minpoly.aeval E y
    rw [aeval_eq_sum_range, Finset.sum_range_succ, h_step_16576.coeff_natDegree, one_smul] at h0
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
  have h_step_12033 : AuxNs1362 v (algebraMap E F ∘ T) (D aux_sym_7787 F y) := by
    have h := eval_sum_of_poly_lem_2 ((minpoly E y).map (algebraMap E F)) y
    rw [eval_map_algebraMap, minpoly.aeval, map_zero, derivative_map, eval_map_algebraMap] at h
    have hu : aeval y (derivative (minpoly E y)) ≠ 0 := by
      intro h'
      rw [h'] at aux_sym_2511
      simp at aux_sym_2511
    have h' := eq_neg_of_add_eq_zero_left h.symm
    have h_step_36128 : D aux_sym_7787 F y = (aeval y (derivative (minpoly E y)))⁻¹ •
        -(((minpoly E y).map (algebraMap E F)).sum fun i c => y ^ i • D aux_sym_7787 F c) := by
      rw [← h', smul_smul, inv_mul_cancel₀ hu, one_smul]
    rw [h_step_36128]
    refine AuxNs1362.smul (AuxNs1362.aux_sym_191 ?_) (by rw [map_inv₀, aux_sym_2511, inv_one])
    rw [Polynomial.sum_def]
    refine sum_mem_of_finset_lem_37 _ fun i _ => ?_
    rw [coeff_map]
    exact (h_step_36023 _ (hcoeff i)).2.smul (by rw [map_pow]; exact pow_le_one' hvy _)
  have hyS : y ∈ S := ⟨hvy, h_step_12033⟩
  refine ⟨⟨hT.basis.1.map' (f := IsScalarTower.toAlgHom aux_sym_7787 E F) (algebraMap E F).injective, ?_⟩,
    fun i => hT.mem i, fun x hx => ?_⟩
  · haveI : FiniteDimensional E F := by
      have := IntermediateField.adjoin.finiteDimensional h_step_6147
      rw [h_step_53221] at this
      exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
    set K := IntermediateField.adjoin aux_sym_7787 (Set.range T)
    haveI : FiniteDimensional K E := hT.basis.2
    have hK : K.map (IsScalarTower.toAlgHom aux_sym_7787 E F) =
        IntermediateField.adjoin aux_sym_7787 (Set.range (algebraMap E F ∘ T)) := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      rfl
    haveI : Module.Finite K F := Module.Finite.trans E F
    rw [← hK]
    exact Module.Finite.of_equiv_equiv (IntermediateField.equivMap K (IsScalarTower.toAlgHom aux_sym_7787 E F)).toRingEquiv
      (RingEquiv.refl F) (by ext k; rfl)
  · obtain ⟨a, b, hab, hb1, hxb⟩ := hrep x hx
    have hb := aux_sym_8037 hyS fun i => h_step_36023 _ (hab i).2
    have ha := aux_sym_8037 hyS fun i => h_step_36023 _ (hab i).1
    exact (aux_mem_lem_247 hx hb hb1 (hxb ▸ ha)).2

end AuxNs2402

public theorem aux_lem_3796 : auxDef_2567 := by
  intro _ h_step_5293 h_step_15831 h_step_11403
  refine ⟨?_, ?_⟩
  · intro E F _ _ _ _ _ _ s v y g T aux_sym_7039 hy hT
    exact AuxNs2402.alg_hom_of_valuation_poly_lem (h_step_11403 E F s v y aux_sym_7039 hy).2 hy hT
  · intro F _ _ s v g T htop hG
    obtain ⟨aux_sym_7039, hrep⟩ := h_step_15831 aux_sym_7787 F g T s s.v v (h_step_5293 s).1 htop hG
    exact AuxNs2402.of_intermediate_field_mvpoly_lem_8 aux_sym_7039 hrep htop hG

end aux_sym_5167.aux_sym_6953.Dual
