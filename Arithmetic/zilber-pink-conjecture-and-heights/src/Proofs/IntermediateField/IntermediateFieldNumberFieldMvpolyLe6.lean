module
public import Proofs.NumberField.NumberFieldMvpolyPoly5
public import Proofs.NumberField.NumberFieldPlacePolyEq2
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq13

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs333
open MvPolynomial aux_sym_4157 aux_sym_5167.V.aux_sym_7037
open Fintype (card)

namespace AuxNs6101

theorem aux_le_lem_1393 {e M S L : ℝ} (aux_sym_7333 : 0 ≤ M) (hM : M + 2 ≤ e) (h_step_14704 : 0 ≤ L) (hL : L ≤ e - 1)
    (hS : 0 ≤ S) : (e + 1) * (1 + S + M * L) ≤ e ^ 3 * (1 + S) := by
  have hML : M * L ≤ (e - 2) * (e - 1) := mul_le_mul (by linarith) hL h_step_14704 (by linarith)
  have h_step_32201 : (e + 1) * (1 + M * L) ≤ e ^ 3 := by nlinarith
  have aux_sym_8200 : 0 ≤ (e + 1) * (M * L) * S := mul_nonneg (mul_nonneg (by linarith) (mul_nonneg aux_sym_7333 h_step_14704)) hS
  calc (e + 1) * (1 + S + M * L) ≤ (e + 1) * (1 + M * L) * (1 + S) := by nlinarith
    _ ≤ e ^ 3 * (1 + S) := mul_le_mul_of_nonneg_right h_step_32201 (by linarith)

theorem aux_sym_6339 {E : Type} [Field E] [NumberField E] (x : E) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem aux_sym_2843 {E : Type} [Field E] [NumberField E] {n e : ℕ} (hn : n ≤ e) : ht (n : E) ≤ Real.log e := by
  rw [← map_natCast (algebraMap ℚ E), AuxNs3019.alg_hom_eq_of_number_field_lem_2]
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simpa [ht] using Real.log_natCast_nonneg e
  · have : NeZero n := ⟨hpos.ne'⟩
    rw [ht, Rat.logHeight₁_natCast, Module.finrank_self, Nat.cast_one, div_one]
    exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hn)

theorem aux_le_lem_1959 (M g : ℕ) : M + 2 ≤ aux_sym_5167.AuxNs333.auxDef_6344 M g :=
  (by omega : M + 2 ≤ g + M + 3).trans (Nat.le_self_pow (by positivity) _)

end AuxNs6101

open AuxNs6101 in
theorem aux_lem_1269 : AuxNs6101 := by
  classical
  intro h_step_20283 aux_sym_5102 γ ι κ F _ _ _ _ _ M g Y c hM hY h_step_2799
  obtain ⟨y, n, P, hy, hl⟩ := h_step_20283 γ ι κ F M g Y c hM hY h_step_2799
  have aux_sym_5187 := aux_le_lem_1959 M g
  set e := aux_sym_5167.AuxNs333.auxDef_6344 M g
  have aux_sym_8921 : ∀ l, IsIntegral F (y l) ∧ (minpoly F (y l)).natDegree ≤ e := by
    intro l
    refine ⟨Algebra.IsIntegral.isIntegral _, ?_⟩
    obtain ⟨-, h | ⟨hPdeg, -, aux_sym_8036, aux_sym_398⟩⟩ := hl l
    · rw [h, ← map_natCast (algebraMap F (AlgebraicClosure F)), minpoly.eq_X_sub_C, Polynomial.natDegree_X_sub_C]
      omega
    · exact (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero F (y l) aux_sym_8036 aux_sym_398)).trans
        ((Polynomial.natDegree_map_le).trans hPdeg)
  set K := IntermediateField.adjoin F (Set.range y) with hK
  have hint : ∀ x ∈ Set.range y, IsIntegral F x := by
    rintro _ ⟨l, rfl⟩
    exact (aux_sym_8921 l).1
  have : FiniteDimensional F K := IntermediateField.finiteDimensional_adjoin hint
  have : NumberField K := NumberField.of_module_finite F K
  have hrank : Module.finrank F K ≤ e ^ M := by
    have hs : Set.range y = ((Finset.univ.image y : Finset _) : Set (AlgebraicClosure F)) := by simp
    rw [hK, hs]
    refine (aux_sym_5167.aux_sym_10678.AuxNs3439.IntermediateFieldNumberFieldNs.poly_finrank_le_of_finset_lem _ fun x hx => ?_).trans
      ((Finset.prod_le_pow_card _ _ e fun x hx => ?_).trans
        (Nat.pow_le_pow_right (by omega) (Finset.card_image_le.trans (by rw [Finset.card_univ]; exact hM))))
    · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
      exact (aux_sym_8921 l).1
    · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
      exact (aux_sym_8921 l).2
  let z : ι → K := fun l => ⟨y l, IntermediateField.subset_adjoin F _ ⟨l, rfl⟩⟩
  have hz : ∀ l, algebraMap K (AlgebraicClosure F) (z l) = y l := fun l => rfl
  have aux_sym_1515 : ∀ p : MvPolynomial (γ ⊕ ι) ℤ, algebraMap K (AlgebraicClosure F)
      (aeval (Sum.elim (algebraMap F K ∘ c) z) p) = aeval (Sum.elim (algebraMap F (AlgebraicClosure F) ∘ c) y) p := by
    intro p
    rw [← MvPolynomial.aeval_algebraMap_apply]
    congr 2
    funext j
    rcases j with j | l <;> rfl
  set S := ∑ j, ht (c j)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => aux_sym_6339 _
  have h_step_46413 : 0 ≤ Real.log e := Real.log_natCast_nonneg e
  have h_step_27029 : Real.log e ≤ e - 1 := Real.log_le_sub_one_of_pos (by exact_mod_cast (by omega : 0 < e))
  have hM2 : (M : ℝ) + 2 ≤ e := by exact_mod_cast aux_sym_5187
  have h_step_26588 := aux_le_lem_1393 (Nat.cast_nonneg M) hM2 h_step_46413 h_step_27029 hS0
  refine ⟨K, inferInstance, inferInstance, inferInstance, z, hrank, fun l => ?_, fun i => ?_⟩
  · obtain ⟨hnl, h | ⟨-, hPb, aux_sym_8036, aux_sym_398⟩⟩ := hl l
    · have h_step_8231 : z l = (n l : K) := Subtype.ext (by simpa using h)
      rw [h_step_8231]
      have he1 : (1 : ℝ) ≤ e := by linarith
      calc ht (n l : K) ≤ Real.log e := aux_sym_2843 hnl
        _ ≤ e := by linarith
        _ ≤ e ^ 3 := le_self_pow₀ he1 (by norm_num)
        _ ≤ e ^ 3 * (1 + S) := le_mul_of_one_le_right (by positivity) (by linarith)
    · set c' : γ ⊕ ι → K := Sum.elim (algebraMap F K ∘ c) fun i => (n i : K) with hc'
      have aux_sym_5060 : (P l).map (aeval c').toRingHom =
          ((P l).map (aeval (Sum.elim c fun i => (n i : F))).toRingHom).map (algebraMap F K) := by
        rw [Polynomial.map_map]
        congr 1
        apply RingHom.ext
        intro p
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_comp, Function.comp_apply, AlgHom.coe_toRingHom]
        rw [← MvPolynomial.aeval_algebraMap_apply]
        congr 2
        funext j
        rcases j with j | i <;> simp [hc']
      have hne' := Polynomial.map_ne_zero (f := algebraMap F K) aux_sym_8036
      rw [← aux_sym_5060] at hne'
      have h_step_33668 : Polynomial.eval (z l)
          (((P l).map (aeval (Sum.elim c fun i => (n i : F))).toRingHom).map (algebraMap F K)) = 0 := by
        rw [Polynomial.eval_map_algebraMap]
        apply (algebraMap K (AlgebraicClosure F)).injective
        rw [← Polynomial.aeval_algebraMap_apply, hz, map_zero]
        exact aux_sym_398
      rw [← aux_sym_5060] at h_step_33668
      have hb := aux_sym_5102 (γ ⊕ ι) K e (P l) c' (z l) hPb hne' h_step_33668
      have hsum : ∑ j, ht (c' j) ≤ S + M * Real.log e := by
        rw [Fintype.sum_sum_type]
        simp only [hc', Sum.elim_inl, Sum.elim_inr, Function.comp_apply, AuxNs3019.alg_hom_eq_of_number_field_lem_2]
        have hn : ∑ i, ht (n i : K) ≤ ∑ _i : ι, Real.log e :=
          Finset.sum_le_sum fun i _ => aux_sym_2843 (hl i).1
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hn
        have hcard : (card ι : ℝ) ≤ M := by exact_mod_cast hM
        nlinarith
      calc ht (z l) ≤ (e + 1) * (1 + ∑ j, ht (c' j)) := hb
        _ ≤ (e + 1) * (1 + S + M * Real.log e) := by
          have : (0 : ℝ) ≤ e + 1 := by positivity
          nlinarith
        _ ≤ e ^ 3 * (1 + S) := h_step_26588
  · apply (algebraMap K (AlgebraicClosure F)).injective
    exact ((aux_sym_1515 (Y i)).trans (hy i)).trans (map_zero _).symm

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs333
