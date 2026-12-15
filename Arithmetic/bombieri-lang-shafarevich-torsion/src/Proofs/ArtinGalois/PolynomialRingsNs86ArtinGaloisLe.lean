module
public import Proofs.PolynomialRings.PolynomialRingsNs86AbsPred26
public import Proofs.WittSubspace.CorollariesInfPlaceProd
public import Proofs.CombinatoricsGraph.ExplicitInequalitiesHouseCombinatoricsGraphEq

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.PolynomialRingsNs86
open MvPolynomial AbcStatement Arithmetic2.V.EffectiveForm
open Fintype (card)

namespace ArtinGaloisNs2812

theorem artin_galois_le_lem_460 {e M S L : ℝ} (prop_fld_1538 : 0 ≤ M) (hM : M + 2 ≤ e) (h_le_hyp_4022 : 0 ≤ L) (hL : L ≤ e - 1)
    (hS : 0 ≤ S) : (e + 1) * (1 + S + M * L) ≤ e ^ 3 * (1 + S) := by
  have hML : M * L ≤ (e - 2) * (e - 1) := mul_le_mul (by linarith) hL h_le_hyp_4022 (by linarith)
  have h_step_hyp_36490 : (e + 1) * (1 + M * L) ≤ e ^ 3 := by nlinarith
  have mvpoly_poly_tot_deg_le_lem_206 : 0 ≤ (e + 1) * (M * L) * S := mul_nonneg (mul_nonneg (by linarith) (mul_nonneg prop_fld_1538 h_le_hyp_4022)) hS
  calc (e + 1) * (1 + S + M * L) ≤ (e + 1) * (1 + M * L) * (1 + S) := by nlinarith
    _ ≤ e ^ 3 * (1 + S) := mul_le_mul_of_nonneg_right h_step_hyp_36490 (by linarith)

theorem log_height_le_lem_88 {E : Type} [Field E] [NumberField E] (x : E) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem log_le_lem_392 {E : Type} [Field E] [NumberField E] {n e : ℕ} (hn : n ≤ e) : ht (n : E) ≤ Real.log e := by
  rw [← map_natCast (algebraMap ℚ E), Corollaries.witt_subspace_eq_lem_1570]
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simpa [ht] using Real.log_natCast_nonneg e
  · have : NeZero n := ⟨hpos.ne'⟩
    rw [ht, Rat.logHeight₁_natCast, Module.finrank_self, Nat.cast_one, div_one]
    exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hn)

theorem artin_galois_le_lem_628 (M g : ℕ) : M + 2 ≤ Arithmetic2.PolynomialRingsNs86.matrixLinearDef_702 M g :=
  (by omega : M + 2 ≤ g + M + 3).trans (Nat.le_self_pow (by positivity) _)

end ArtinGaloisNs2812

open ArtinGaloisNs2812 in
theorem artin_galois_eq_lem_336 : ArtinGaloisNs2812 := by
  classical
  intro h_norm_lt_hyp_26 witt_subspace_prop_of_mvpoly_poly_lem_138 γ ι κ F _ _ _ _ _ M g Y c hM hY h_exists_hyp_20
  obtain ⟨y, n, P, hy, hl⟩ := h_norm_lt_hyp_26 γ ι κ F M g Y c hM hY h_exists_hyp_20
  have matrix_linear_eq_lem_6442 := artin_galois_le_lem_628 M g
  set e := Arithmetic2.PolynomialRingsNs86.matrixLinearDef_702 M g
  have IsPolyCoeffNatDegLePred6 : ∀ l, IsIntegral F (y l) ∧ (minpoly F (y l)).natDegree ≤ e := by
    intro l
    refine ⟨Algebra.IsIntegral.isIntegral _, ?_⟩
    obtain ⟨-, h | ⟨hPdeg, -, coeff_ne_zero_of_val_lem, matrix_linear_eq_of_mvpoly_poly_lem_12⟩⟩ := hl l
    · rw [h, ← map_natCast (algebraMap F (AlgebraicClosure F)), minpoly.eq_X_sub_C, Polynomial.natDegree_X_sub_C]
      omega
    · exact (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero F (y l) coeff_ne_zero_of_val_lem matrix_linear_eq_of_mvpoly_poly_lem_12)).trans
        ((Polynomial.natDegree_map_le).trans hPdeg)
  set K := IntermediateField.adjoin F (Set.range y) with hK
  have hint : ∀ x ∈ Set.range y, IsIntegral F x := by
    rintro _ ⟨l, rfl⟩
    exact (IsPolyCoeffNatDegLePred6 l).1
  have : FiniteDimensional F K := IntermediateField.finiteDimensional_adjoin hint
  have : NumberField K := NumberField.of_module_finite F K
  have hrank : Module.finrank F K ≤ e ^ M := by
    have hs : Set.range y = ((Finset.univ.image y : Finset _) : Set (AlgebraicClosure F)) := by simp
    rw [hK, hs]
    refine (Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities.CombinatoricsGraphHouseNs2.finrank_nat_deg_prod_le_lem_2 _ fun x hx => ?_).trans
      ((Finset.prod_le_pow_card _ _ e fun x hx => ?_).trans
        (Nat.pow_le_pow_right (by omega) (Finset.card_image_le.trans (by rw [Finset.card_univ]; exact hM))))
    · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
      exact (IsPolyCoeffNatDegLePred6 l).1
    · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
      exact (IsPolyCoeffNatDegLePred6 l).2
  let z : ι → K := fun l => ⟨y l, IntermediateField.subset_adjoin F _ ⟨l, rfl⟩⟩
  have hz : ∀ l, algebraMap K (AlgebraicClosure F) (z l) = y l := fun l => rfl
  have zmodDef_48 : ∀ p : MvPolynomial (γ ⊕ ι) ℤ, algebraMap K (AlgebraicClosure F)
      (aeval (Sum.elim (algebraMap F K ∘ c) z) p) = aeval (Sum.elim (algebraMap F (AlgebraicClosure F) ∘ c) y) p := by
    intro p
    rw [← MvPolynomial.aeval_algebraMap_apply]
    congr 2
    funext j
    rcases j with j | l <;> rfl
  set S := ∑ j, ht (c j)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => log_height_le_lem_88 _
  have h_log_le_hyp_998 : 0 ≤ Real.log e := Real.log_natCast_nonneg e
  have h_log_le_hyp_534 : Real.log e ≤ e - 1 := Real.log_le_sub_one_of_pos (by exact_mod_cast (by omega : 0 < e))
  have hM2 : (M : ℝ) + 2 ≤ e := by exact_mod_cast matrix_linear_eq_lem_6442
  have h_card_le_hyp_212 := artin_galois_le_lem_460 (Nat.cast_nonneg M) hM2 h_log_le_hyp_998 h_log_le_hyp_534 hS0
  refine ⟨K, inferInstance, inferInstance, inferInstance, z, hrank, fun l => ?_, fun i => ?_⟩
  · obtain ⟨hnl, h | ⟨-, hPb, coeff_ne_zero_of_val_lem, matrix_linear_eq_of_mvpoly_poly_lem_12⟩⟩ := hl l
    · have h_log_height_finrank_le_hyp : z l = (n l : K) := Subtype.ext (by simpa using h)
      rw [h_log_height_finrank_le_hyp]
      have he1 : (1 : ℝ) ≤ e := by linarith
      calc ht (n l : K) ≤ Real.log e := log_le_lem_392 hnl
        _ ≤ e := by linarith
        _ ≤ e ^ 3 := le_self_pow₀ he1 (by norm_num)
        _ ≤ e ^ 3 * (1 + S) := le_mul_of_one_le_right (by positivity) (by linarith)
    · set c' : γ ⊕ ι → K := Sum.elim (algebraMap F K ∘ c) fun i => (n i : K) with hc'
      have mvpoly_poly_coeff_eq_lem_106 : (P l).map (aeval c').toRingHom =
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
      have hne' := Polynomial.map_ne_zero (f := algebraMap F K) coeff_ne_zero_of_val_lem
      rw [← mvpoly_poly_coeff_eq_lem_106] at hne'
      have h_step_hyp_38134 : Polynomial.eval (z l)
          (((P l).map (aeval (Sum.elim c fun i => (n i : F))).toRingHom).map (algebraMap F K)) = 0 := by
        rw [Polynomial.eval_map_algebraMap]
        apply (algebraMap K (AlgebraicClosure F)).injective
        rw [← Polynomial.aeval_algebraMap_apply, hz, map_zero]
        exact matrix_linear_eq_of_mvpoly_poly_lem_12
      rw [← mvpoly_poly_coeff_eq_lem_106] at h_step_hyp_38134
      have hb := witt_subspace_prop_of_mvpoly_poly_lem_138 (γ ⊕ ι) K e (P l) c' (z l) hPb hne' h_step_hyp_38134
      have hsum : ∑ j, ht (c' j) ≤ S + M * Real.log e := by
        rw [Fintype.sum_sum_type]
        simp only [hc', Sum.elim_inl, Sum.elim_inr, Function.comp_apply, Corollaries.witt_subspace_eq_lem_1570]
        have hn : ∑ i, ht (n i : K) ≤ ∑ _i : ι, Real.log e :=
          Finset.sum_le_sum fun i _ => log_le_lem_392 (hl i).1
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hn
        have hcard : (card ι : ℝ) ≤ M := by exact_mod_cast hM
        nlinarith
      calc ht (z l) ≤ (e + 1) * (1 + ∑ j, ht (c' j)) := hb
        _ ≤ (e + 1) * (1 + S + M * Real.log e) := by
          have : (0 : ℝ) ≤ e + 1 := by positivity
          nlinarith
        _ ≤ e ^ 3 * (1 + S) := h_card_le_hyp_212
  · apply (algebraMap K (AlgebraicClosure F)).injective
    exact ((zmodDef_48 (Y i)).trans (hy i)).trans (map_zero _).symm

end Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.PolynomialRingsNs86
