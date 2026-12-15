module
public import Proofs.AbelianHeights.CorollariesPrimeSpectrumPred18

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma matrix_linear_eq_lem_4944 {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ)
    (S : Finset ℂ) (hS : ∀ s ∈ S, IsAlgebraic ℚ s) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra L M) (ιM : M →+* ℂ),
      ιM.comp (algebraMap L M) = ι ∧ ∀ s ∈ S, ∃ x : M, ιM x = s := by
  classical
  set P : Polynomial ℚ := ∏ s ∈ S, minpoly ℚ s with h_step_hyp_50862
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun s hs => minpoly.ne_zero (hS s hs).isIntegral
  set q : Polynomial L := P.map (algebraMap ℚ L) with h_step_hyp_4582
  let : Algebra L ℂ := ι.toAlgebra
  have : NumberField q.SplittingField := NumberField.of_module_finite L q.SplittingField
  have : Algebra.IsAlgebraic L q.SplittingField := Algebra.IsAlgebraic.of_finite _ _
  let f : q.SplittingField →ₐ[L] ℂ := IsAlgClosed.lift
  refine ⟨q.SplittingField, inferInstance, inferInstance, inferInstance, f.toRingHom, ?_,
    fun s hs => ?_⟩
  · ext x
    exact f.commutes x
  · have coeff_ne_zero_of_val_lem : q.map (algebraMap L q.SplittingField) ≠ 0 :=
      Polynomial.map_ne_zero (Polynomial.map_ne_zero hP)
    obtain ⟨x, hx⟩ := (Polynomial.SplittingField.splits q).mem_range_of_isRoot coeff_ne_zero_of_val_lem (i := f.toRingHom)
      (x := s) (by
        have key : (f.toRingHom.comp (algebraMap L q.SplittingField)).comp (algebraMap ℚ L) =
            algebraMap ℚ ℂ := RingHom.ext_rat _ _
        change Polynomial.eval s (Polynomial.map f.toRingHom (Polynomial.map
          (algebraMap L q.SplittingField) (P.map (algebraMap ℚ L)))) = 0
        rw [Polynomial.map_map, Polynomial.map_map, key, Polynomial.eval_map,
          ← Polynomial.aeval_def, h_step_hyp_50862, map_prod]
        exact Finset.prod_eq_zero hs (minpoly.aeval ℚ s))
    exact ⟨x, hx⟩

private lemma prime_zmod_mem_lem_6 (p : ℕ) [Fact p.Prime] : IsAlgebraic ℚ (zmodDef_408 p) := by
  refine IsAlgebraic.of_pow (Fact.out : p.Prime).pos ?_
  rw [zmodDef_408, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
    AddChar.map_zero_eq_one]
  exact isAlgebraic_one

private lemma abelian_heights_le_of_prime_lem_4 (p : ℕ) [Fact p.Prime] :
    ∀ x ∈ matrixZmodPrimeDef p, x ∈ algebraicClosure ℚ ℂ := by
  intro x hx
  have hζ : IsAlgebraic ℚ ((ZMod.stdAddChar (1 : ZMod p) : ℂ)) := prime_zmod_mem_lem_6 p
  have hle : matrixZmodPrimeDef p ≤ (algebraicClosure ℚ ℂ).toSubalgebra.toSubring := by
    rw [matrixZmodPrimeDef, Subring.closure_le, Set.singleton_subset_iff]
    exact mem_algebraicClosure_iff.2 hζ
  exact hle hx

private lemma zmod_eq_lem_206 {p : ℕ} (g h : SL(2, ℤ)) (v : Fin 2 → ZMod p) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec v) =
      ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec v := by
  rw [Matrix.mulVec_mulVec]
  congr 1
  have := (Matrix.map_mul (L := g.1) (M := h.1) (f := Int.castRingHom (ZMod p))).symm
  simpa using this

private lemma zmod_eq_lem_68 {p : ℕ} (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec (((g⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec v) = v := by
  have h : g.1 * (g⁻¹).1 = 1 := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.mul_adjugate, g.2, one_smul]
  rw [zmod_eq_lem_206]
  change ((g.1 * (g⁻¹).1).map ((↑) : ℤ → ZMod p)).mulVec v = v
  rw [h]
  simp

private lemma zmod_eq_lem_664 {p : ℕ} (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) :
    ((g⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) = v := by
  have h : (g⁻¹).1 * g.1 = 1 := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_mul, g.2, one_smul]
  rw [zmod_eq_lem_206]
  change (((g⁻¹).1 * g.1).map ((↑) : ℤ → ZMod p)).mulVec v = v
  rw [h]
  simp

private lemma matrix_linear_prop_of_prime_zmod_lem (hT : AbelianHeightsStruct128) (p : ℕ) [Fact p.Prime] (k : Fin 3)
    (v : Fin 2 → ZMod p) (core_arithmetic_eq_lem_15176 : v ≠ 0) (τ : ℍ) (hj : IsAlgebraic ℚ (discrMatrixDef τ)) :
    IsAlgebraic ℚ ((abelianHeightsDef_274 k p : ℂ) * absZmodDef_24 k p v τ) := by
  classical
  set E := algebraicClosure ℚ ℂ
  let ι' := {w : Fin 2 → ZMod p // w ≠ 0}
  let F : ι' → ℍ → ℂ := fun i σ => (abelianHeightsDef_274 k p : ℂ) * absZmodDef_24 k p i.1 σ
  have matrix_linear_eq_lem_5150 := fun i : ι' => hT.val_fld_4086 k p i.1 i.2
  choose β h_mem_hyp_1822 h_step_hyp_55922 using matrix_linear_eq_lem_5150
  let c : ι' → ℕ → E := fun i n => ⟨β i n, abelian_heights_le_of_prime_lem_4 p _ (h_mem_hyp_1822 i n)⟩
  have hact : ∀ (g : SL(2, ℤ)) (w : Fin 2 → ZMod p), w ≠ 0 →
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec w ≠ 0 := by
    intro g w hw h0
    apply hw
    rw [← zmod_eq_lem_664 g w, h0, Matrix.mulVec_zero]
  have h_step_hyp_4030 : ∀ γ : SL(2, ℤ), ∃ e : Equiv.Perm ι', ∀ i (σ : ℍ), F i (γ • σ) = F (e i) σ := by
    intro γ
    refine ⟨⟨fun i => ⟨((γ⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec i.1, hact _ _ i.2⟩,
      fun i => ⟨(γ.1.map ((↑) : ℤ → ZMod p)).mulVec i.1, hact _ _ i.2⟩, fun i => ?_,
      fun i => ?_⟩, fun i σ => ?_⟩
    · ext1
      exact zmod_eq_lem_68 γ i.1
    · ext1
      exact zmod_eq_lem_664 γ i.1
    · simp only [F, Equiv.coe_fn_mk]
      rw [← hT.val_fld_6510 k p γ (((γ⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec i.1) σ,
        zmod_eq_lem_68]
  have hsum : ∀ i (σ : ℍ), HasSum (fun n => algebraMap E ℂ (c i n) *
      Function.Periodic.qParam p σ ^ n) (Function.Periodic.qParam p σ ^ p * F i σ) :=
    fun i σ => (h_step_hyp_55922 i).2 σ
  have hesymm : ∀ n, (Finset.univ.val.map fun i => F i τ).esymm n ∈ E := by
    intro n
    obtain ⟨P, -, -, hP⟩ := hT.val_fld_5564 E ⊤ ι' F p p c (Fact.out : p.Prime).pos h_step_hyp_4030
      (fun _ _ => Submodule.mem_top) hsum n
    rw [hP τ]
    have h_le_hyp_9772 : discrMatrixDef τ = algebraMap E ℂ ⟨discrMatrixDef τ, mem_algebraicClosure_iff.2 hj⟩ := rfl
    rw [h_le_hyp_9772, Polynomial.aeval_algebraMap_apply]
    exact SetLike.coe_mem _
  set s := Finset.univ.val.map fun i => F i τ
  set Q := (s.map fun t => Polynomial.X - Polynomial.C t).prod
  have h_poly_mem_hyp_2 : Q ∈ Polynomial.lifts (algebraMap E ℂ) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    by_cases hn : n ≤ Multiset.card s
    · rw [Multiset.prod_X_sub_C_coeff s hn]
      exact ⟨⟨(-1) ^ (Multiset.card s - n) * s.esymm (Multiset.card s - n),
        mul_mem (pow_mem (neg_mem (one_mem E)) (Multiset.card s - n)) (hesymm _)⟩, rfl⟩
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by
        rw [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card]; omega)]
      exact ⟨0, map_zero _⟩
  obtain ⟨Q', hQ'⟩ := Polynomial.mem_lifts Q |>.1 h_poly_mem_hyp_2
  have hy : F ⟨v, core_arithmetic_eq_lem_15176⟩ τ ∈ Q.roots := by
    rw [Polynomial.roots_multiset_prod_X_sub_C]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val _)
  obtain ⟨h_ne_zero_hyp_604, witt_subspace_prop_of_mvpoly_poly_lem_138⟩ := Polynomial.mem_roots'.1 hy
  have halg : IsAlgebraic E (F ⟨v, core_arithmetic_eq_lem_15176⟩ τ) := by
    refine ⟨Q', fun h => h_ne_zero_hyp_604 ?_, ?_⟩
    · rw [← hQ', h, Polynomial.map_zero]
    · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hQ']
      exact witt_subspace_prop_of_mvpoly_poly_lem_138
  exact halg.restrictScalars ℚ

private lemma matrix_linear_eq_of_matrix_det_lem_28 {τ₀ : ℍ} {A : Matrix (Fin 2) (Fin 2) ℤ} {l : ℕ}
    (hl : 0 < l) (diff_det_eq_of_matrix_lem_6 : A.det = l) (hA : CoreArithmeticNs3616 A τ₀ τ₀) :
    ∃ x ∈ IsCoreArithmeticLtPred88 l, ∃ g : SL(2, ℤ),
      ((g • τ₀ : ℍ) : ℂ) = (x.1 * τ₀ + x.2.1) / x.2.2 := by
  obtain ⟨-, hfix⟩ := hA
  set a := A 0 0
  set b := A 0 1
  set c := A 1 0
  set d := A 1 1
  have hdet' : a * d - b * c = l := by rw [← diff_det_eq_of_matrix_lem_6, Matrix.det_fin_two]
  set matrixLinearDef_936 : ℤ := (Int.gcd a c : ℤ) with hg0
  have h_ne_zero_hyp_866 : matrixLinearDef_936 ≠ 0 := by
    intro h
    have h' : Int.gcd a c = 0 := by omega
    obtain ⟨ha, hc⟩ := Int.gcd_eq_zero_iff.1 h'
    rw [ha, hc] at hdet'
    simp at hdet'
    omega
  have h_lt_hyp_1974 : 0 < matrixLinearDef_936 := lt_of_le_of_ne (by positivity) (Ne.symm h_ne_zero_hyp_866)
  obtain ⟨α, hα⟩ : matrixLinearDef_936 ∣ a := Int.gcd_dvd_left ..
  obtain ⟨h_cont_hyp_106, hγ⟩ : matrixLinearDef_936 ∣ c := Int.gcd_dvd_right ..
  set s := Int.gcdA a c
  set t' := Int.gcdB a c
  have h_step_hyp_22856 : matrixLinearDef_936 = a * s + c * t' := Int.gcd_eq_gcd_ab a c
  have hunit : α * s + h_cont_hyp_106 * t' = 1 := by
    apply mul_left_cancel₀ h_ne_zero_hyp_866
    linear_combination -h_step_hyp_22856 - s * hα - t' * hγ
  set e := α * d - b * h_cont_hyp_106
  have hle : (l : ℤ) = matrixLinearDef_936 * e := by rw [← hdet', hα, hγ]; ring
  have h_lt_hyp_36 : 0 < e := by
    have : (0 : ℤ) < matrixLinearDef_936 * e := by rw [← hle]; exact_mod_cast hl
    exact pos_of_mul_pos_right this h_lt_hyp_1974.le
  set m := s * b + t' * d
  set t := -(m / e)
  set r := m % e
  have hr : r = m + t * e := by rw [show r = m % e from rfl, Int.emod_def]; ring
  have hr0 : 0 ≤ r := Int.emod_nonneg _ h_lt_hyp_36.ne'
  have core_arithmetic_eq_of_has_deriv_lem_2 : r < e := Int.emod_lt_of_pos _ h_lt_hyp_36
  let g : SL(2, ℤ) := ⟨!![s - t * h_cont_hyp_106, t' + t * α; -h_cont_hyp_106, α], by
    rw [Matrix.det_fin_two_of]; linear_combination hunit⟩
  have heN : ((e.toNat : ℕ) : ℤ) = e := Int.toNat_of_nonneg h_lt_hyp_36.le
  have hrN : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr0
  have hmul : Int.gcd a c * e.toNat = l := by
    have : ((Int.gcd a c * e.toNat : ℕ) : ℤ) = l := by
      push_cast
      rw [heN, hle]
    exact_mod_cast this
  refine ⟨(Int.gcd a c, r.toNat, e.toNat), ?_, g, ?_⟩
  · have h1 : Int.gcd a c ≤ l := Nat.le_of_dvd hl ⟨_, hmul.symm⟩
    have h2 : e.toNat ≤ l := Nat.le_of_dvd hl ⟨_, by rw [mul_comm] at hmul; exact hmul.symm⟩
    have h3 : r.toNat < e.toNat := by omega
    simp only [IsCoreArithmeticLtPred88, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega, by omega⟩, hmul, h3⟩
  · rw [coe_specialLinearGroup_apply]
    have h_step_hyp_32828 : (a : ℂ) = matrixLinearDef_936 * α := by exact_mod_cast hα
    have h_step_hyp_6172 : (c : ℂ) = matrixLinearDef_936 * h_cont_hyp_106 := by exact_mod_cast hγ
    have h_eq_hyp_6012 : (matrixLinearDef_936 : ℂ) = a * s + c * t' := by exact_mod_cast h_step_hyp_22856
    have h_finrank_hyp : (r : ℂ) = (s * b + t' * d : ℤ) + t * (α * d - b * h_cont_hyp_106 : ℤ) := by exact_mod_cast hr
    have h_eq_hyp_4250 : (α : ℂ) * s + h_cont_hyp_106 * t' = 1 := by exact_mod_cast hunit
    have heC : ((e.toNat : ℕ) : ℂ) = (α * d - b * h_cont_hyp_106 : ℤ) := by
      rw [← Int.cast_natCast, heN]
    have h_eq_hyp_1080 : ((r.toNat : ℕ) : ℂ) = (r : ℂ) := by rw [← Int.cast_natCast, hrN]
    have h_poly_hyp_80 : ((Int.gcd a c : ℕ) : ℂ) = (matrixLinearDef_936 : ℂ) := by rw [hg0, Int.cast_natCast]
    have h_eq_hyp_664 : (a : ℂ) * τ₀ + b = (c * τ₀ + d) * τ₀ := hfix
    simp only [g, algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    rw [heC, h_eq_hyp_1080, h_poly_hyp_80, h_finrank_hyp]
    push_cast
    have h_eq_hyp_4624 : ((α : ℂ) * d - b * h_cont_hyp_106) = (c * τ₀ + d) * (-h_cont_hyp_106 * τ₀ + α) := by
      linear_combination (-(h_cont_hyp_106 : ℂ)) * h_eq_hyp_664 + (τ₀ : ℂ) * h_cont_hyp_106 * h_step_hyp_32828 - (τ₀ : ℂ) * α * h_step_hyp_6172
    have h_eq_hyp_4794 : (e : ℂ) = α * d - b * h_cont_hyp_106 := by simp only [e]; push_cast; ring
    have matrix_linear_eq_zero_lem_1192 : (e : ℂ) ≠ 0 := by exact_mod_cast h_lt_hyp_36.ne'
    have hden : (-(h_cont_hyp_106 : ℂ)) * τ₀ + α ≠ 0 := by
      intro h0
      apply matrix_linear_eq_zero_lem_1192
      rw [h_eq_hyp_4794, h_eq_hyp_4624, h0, mul_zero]
    have h_ne_zero_hyp_566 : ((α : ℂ) * d - b * h_cont_hyp_106) ≠ 0 := by rw [← h_eq_hyp_4794]; exact matrix_linear_eq_zero_lem_1192
    rw [div_eq_div_iff hden h_ne_zero_hyp_566]
    have h_step_hyp_26982 : (matrixLinearDef_936 : ℂ) * τ₀ + ((s * b + t' * d) + t * (α * d - b * h_cont_hyp_106)) =
        (c * τ₀ + d) * ((s - t * h_cont_hyp_106) * τ₀ + (t' + t * α)) := by
      linear_combination (s - t * (h_cont_hyp_106 : ℂ)) * h_eq_hyp_664 + (τ₀ : ℂ) * h_eq_hyp_6012 + t * τ₀ * h_cont_hyp_106 * h_step_hyp_32828
        - t * τ₀ * α * h_step_hyp_6172
    linear_combination ((s - t * (h_cont_hyp_106 : ℂ)) * τ₀ + (t' + t * α)) * h_eq_hyp_4624 - (-(h_cont_hyp_106 : ℂ) * τ₀ + α) * h_step_hyp_26982

theorem matrix_linear_eq_of_matrix_det_lem_38 (hT : AbelianHeightsStruct128) {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ)
    (p l : ℕ) [Fact p.Prime] (hl : l.Prime) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra L M) (ιM : M →+* ℂ),
      ιM.comp (algebraMap L M) = ι ∧ (∃ z : M, ιM z = zmodDef_408 p) ∧
      ∀ (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = l →
        CoreArithmeticNs3616 A τ₀ τ₀ → (∃ x : M, ιM x = discrMatrixDef τ₀) ∧ ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 →
          ∃ x : M, ιM x = abelianHeightsDef_274 k p * absZmodDef_24 k p v τ₀ := by
  classical
  obtain ⟨F, -, h_step_hyp_50290, -, h_step_hyp_46674⟩ := hT.val_fld_4716 l hl
  have hF0 : F.map (Int.castRingHom ℂ) ≠ 0 := by
    rw [Polynomial.map_ne_zero_iff (Int.castRingHom ℂ).injective_int]
    intro h
    rw [h, Polynomial.leadingCoeff_zero] at h_step_hyp_50290
    exact absurd h_step_hyp_50290 (by norm_num)
  set MatrixLinearNs718 := (F.map (Int.castRingHom ℂ)).roots.toFinset
  have h_step_hyp_27406 : ∀ z ∈ MatrixLinearNs718, IsAlgebraic ℚ z := by
    intro z hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hF0, Polynomial.IsRoot] at hz
    have IsConvexMeasureExistsPred82 : IsAlgebraic ℤ z := by
      refine ⟨F, fun h => hF0 (by rw [h, Polynomial.map_zero]), ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, algebraMap_int_eq]
      exact hz
    exact IsConvexMeasureExistsPred82.extendScalars (algebraMap ℤ ℚ).injective_int
  have hj : ∀ (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = l → CoreArithmeticNs3616 A τ₀ τ₀ →
      discrMatrixDef τ₀ ∈ MatrixLinearNs718 := by
    intro τ₀ A diff_det_eq_of_matrix_lem_6 hA
    obtain ⟨x₀, hx₀, g, hg⟩ := matrix_linear_eq_of_matrix_det_lem_28 hl.pos diff_det_eq_of_matrix_lem_6 hA
    let pt : ℕ × ℕ × ℕ → ℍ := fun x => ofComplex ((x.1 * τ₀ + x.2.1) / x.2.2)
    have matrix_linear_exists_lem_288 : ∀ x ∈ IsCoreArithmeticLtPred88 l, (pt x : ℂ) = (x.1 * τ₀ + x.2.1) / x.2.2 := by
      intro x hx
      simp only [IsCoreArithmeticLtPred88, Finset.mem_filter] at hx
      have ha : 0 < x.1 := Nat.pos_of_ne_zero fun h => by
        rw [h, zero_mul] at hx; exact hl.ne_zero hx.2.1.symm
      have hd : 0 < x.2.2 := by omega
      have core_arithmetic_eq_of_has_deriv_lem : 0 < ((x.1 * τ₀ + x.2.1) / x.2.2 : ℂ).im := by
        rw [Complex.div_natCast_im]
        simp only [Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
          zero_mul, add_zero, coe_im]
        positivity
      simp only [pt, ofComplex_apply_of_im_pos core_arithmetic_eq_of_has_deriv_lem]
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hF0, Polynomial.IsRoot, h_step_hyp_46674 τ₀ pt matrix_linear_exists_lem_288]
    refine Finset.prod_eq_zero hx₀ ?_
    have : pt x₀ = g • τ₀ := UpperHalfPlane.ext (by rw [matrix_linear_exists_lem_288 x₀ hx₀, hg])
    rw [this, sub_eq_zero]
    exact (hT.card_prod_le_lem_2.2 τ₀ (g • τ₀)).2 ⟨g, rfl⟩
  choose τr h_step_hyp_45300 using hT.card_prod_le_lem_2.1
  set W : Finset ℂ := ((MatrixLinearNs718 ×ˢ (Finset.univ : Finset (Fin 3 × (Fin 2 → ZMod p)))).filter
    (fun t => t.2.2 ≠ 0)).image
      (fun t => (abelianHeightsDef_274 t.2.1 p : ℂ) * absZmodDef_24 t.2.1 p t.2.2 (τr t.1))
  have h_step_hyp_33770 : ∀ z ∈ W, IsAlgebraic ℚ z := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨core_arithmetic_eq_lem_1284, polynomial_rings_eq_lem_2624⟩ := Finset.mem_filter.1 ht
    refine matrix_linear_prop_of_prime_zmod_lem hT p t.2.1 t.2.2 polynomial_rings_eq_lem_2624 _ ?_
    rw [h_step_hyp_45300]
    exact h_step_hyp_27406 _ (Finset.mem_product.1 core_arithmetic_eq_lem_1284).1
  obtain ⟨M, hM, h_le_hyp_8008, h_eq_hyp_9294, ιM, h_step_hyp_62016, hS⟩ := matrix_linear_eq_lem_4944 ι
    (insert (zmodDef_408 p) (MatrixLinearNs718 ∪ W)) (by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact prime_zmod_mem_lem_6 p
    rcases Finset.mem_union.1 hz with hz | hz
    · exact h_step_hyp_27406 z hz
    · exact h_step_hyp_33770 z hz)
  refine ⟨M, hM, h_le_hyp_8008, h_eq_hyp_9294, ιM, h_step_hyp_62016, hS _ (Finset.mem_insert_self _ _),
    fun τ₀ A diff_det_eq_of_matrix_lem_6 hA => ⟨hS _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
    (hj τ₀ A diff_det_eq_of_matrix_lem_6 hA))), fun k v core_arithmetic_eq_lem_15176 => hS _ (Finset.mem_insert_of_mem
    (Finset.mem_union_right _ ?_))⟩⟩
  obtain ⟨g, hg⟩ := (hT.card_prod_le_lem_2.2 (τr (discrMatrixDef τ₀)) τ₀).1 (h_step_hyp_45300 _)
  have coeff_ne_zero_of_val_lem : ((g⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec v ≠ 0 := by
    intro h0
    apply core_arithmetic_eq_lem_15176
    rw [← zmod_eq_lem_68 g v, h0, Matrix.mulVec_zero]
  refine Finset.mem_image.2 ⟨(discrMatrixDef τ₀, k, ((g⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec v),
    Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hj τ₀ A diff_det_eq_of_matrix_lem_6 hA, Finset.mem_univ _⟩, coeff_ne_zero_of_val_lem⟩, ?_⟩
  simp only
  rw [← hT.val_fld_6510 k p g (((g⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec v) (τr (discrMatrixDef τ₀)),
    zmod_eq_lem_68, hg]

end Corollaries
