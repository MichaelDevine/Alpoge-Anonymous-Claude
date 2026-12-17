import Mathlib
import Proofs.NumberField.NumberFieldMvpolyPoly133
import Proofs.IntermediateField.IntermediateFieldMatrixSubmoduleIff4
import Proofs.MvPolynomial.MvpolyPolyMatrixLe29
import Proofs.MvPolynomial.MvpolyPolyMatrix173

set_option autoImplicit false

namespace aux_sym_6671.aux_sym_2639
open Matrix
variable (S : aux_sym_10109)

theorem ring_hom_complex_le_lem_5 {α : ℂ} (h : IsAlgebraic ℚ α) : ∃ C : ℝ, ∀ σ : ℂ ≃+* ℂ, ‖σ α‖ ≤ C := by
  have hp : minpoly ℚ α ≠ 0 := minpoly.ne_zero h.isIntegral
  obtain ⟨C, hC⟩ := ((Polynomial.rootSet_finite (minpoly ℚ α) ℂ).image (fun z : ℂ => ‖z‖)).bddAbove
  refine ⟨C, fun σ => hC ⟨σ α, ?_, rfl⟩⟩
  rw [Polynomial.mem_rootSet]
  refine ⟨hp, ?_⟩
  have e := Polynomial.aeval_algHom_apply (σ : ℂ →+* ℂ).toRatAlgHom α (minpoly ℚ α)
  rw [minpoly.aeval, map_zero] at e
  exact e

theorem complex_ne_zero_lem_45 {z : ℂ} (h : IsAlgebraic ℚ z) : ∃ d : ℤ, d ≠ 0 ∧ IsIntegral ℤ ((d : ℂ) * z) := by
  have h' : IsAlgebraic ℤ z := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h
  have key : ∃ d : ℤ, d ≠ 0 ∧ IsIntegral ℤ (d • z) := by
    first
    | exact h'.exists_integral_multiple
    | exact IsAlgebraic.exists_integral_multiple h'
    | (obtain ⟨d, hd, hi⟩ := h'.exists_integral_multiple; exact ⟨d, hd, hi⟩)
    | (obtain ⟨x, d, hd, hx⟩ := h_step_48264 h'; exact ⟨d, hd, by rw [zsmul_eq_mul, mul_comm]; exact hx ▸ x.2⟩)
  obtain ⟨d, hd, hi⟩ := key
  exact ⟨d, hd, by simpa [zsmul_eq_mul] using hi⟩

theorem intermediate_field_complex_exists_lem (aux_sym_1524 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (aux_sym_1033 : aux_sym_6671.F.auxDef_6035) (aux_sym_9575 : aux_sym_6671.F.AuxNs4347) (D : AuxStruct54) :
    ∃ (y : aux_sym_3583 D.n ℝ) (k : IntermediateField ℚ ℂ) (η : ℝ), (S.C D).AuxStruct101 k y ∧ (S.C D).AuxNs211 k y η := by
  have hy0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have adm : D.aux_sym_7570 ⊤ D.y₀ := ⟨hy0, fun _ _ _ _ => Submodule.mem_top, aux_sym_6671.L.aux_lem_29828⟩
  obtain ⟨y, hy⟩ := closure_nonempty_iff.1 ⟨_, (aux_sym_1033 D).2.2 ⊤ D.y₀ adm⟩
  have cm : D.aux_sym_3590 y := hy.2
  have alg : ∀ i j, IsAlgebraic ℚ ((S.C D).θ 3 y i / (S.C D).θ 3 y j) := fun i j =>
    mem_algebraicClosure_iff.1 (aux_sym_6671.aux_sym_2902.AuxStruct26.aux_lem_6553 aux_sym_1524 aux_sym_1033 aux_sym_9575 (S.C D) (by norm_num) (dvd_refl 3) cm i j)
  have aux_sym_10894 : IsAlgebraic ℚ ((S.C D).ζ 3) := ((S.C D).base 3 (by norm_num) (dvd_refl 3)).2
  set T : Set ℂ := insert ((S.C D).ζ 3)
    (Set.range fun p : Fin ((S.C D).r 3) × Fin ((S.C D).r 3) => (S.C D).θ 3 y p.1 / (S.C D).θ 3 y p.2) with h_step_23456
  have hT : ∀ x ∈ T, IsIntegral ℚ x := by
    rintro x (rfl | ⟨p, rfl⟩)
    · exact aux_sym_10894.isIntegral
    · exact (alg p.1 p.2).isIntegral
  haveI : Finite T := ((Set.finite_range _).insert _).to_subtype
  have fd : FiniteDimensional ℚ (IntermediateField.adjoin ℚ T) := IntermediateField.finiteDimensional_adjoin hT
  have mem : ∀ i j, (S.C D).θ 3 y i / (S.C D).θ 3 y j ∈ IntermediateField.adjoin ℚ T := fun i j =>
    IntermediateField.subset_adjoin ℚ T (Set.mem_insert_of_mem _ ⟨(i, j), rfl⟩)
  have aux_sym_7472 : (S.C D).AuxStruct101 (IntermediateField.adjoin ℚ T) y :=
    ⟨cm.1, fd, IntermediateField.subset_adjoin ℚ T (Set.mem_insert _ _), mem⟩
  refine ⟨y, IntermediateField.adjoin ℚ T, ?_⟩
  by_cases h0 : ∀ i, (S.C D).θ 3 y i = 0
  · refine ⟨0, aux_sym_7472, le_refl _, 1, one_ne_zero, fun i => ?_⟩
    simp only [h0 i, mul_zero, map_zero, norm_zero, Real.exp_zero]
    exact ⟨zero_mem _, isIntegral_zero, fun _ => zero_le_one⟩
  push_neg at h0
  obtain ⟨j, hj⟩ := h0
  choose d hd hi using fun i => complex_ne_zero_lem_45 (alg i j)
  set d0 : ℤ := ∏ i, d i with aux_sym_6653
  have h_step_30719 : d0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hd i
  have aux_sym_1045 : ∀ i, IsIntegral ℤ ((d0 : ℂ) * ((S.C D).θ 3 y i / (S.C D).θ 3 y j)) := by
    intro i
    have e : (d0 : ℂ) = ((∏ i' ∈ Finset.univ.erase i, d i' : ℤ) : ℂ) * (d i : ℂ) := by
      rw [← Int.cast_mul, aux_sym_6653, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    rw [e, mul_assoc]
    exact (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := ∏ i' ∈ Finset.univ.erase i, d i')).mul (hi i)
  choose C hC using fun i => ring_hom_complex_le_lem_5 ((aux_sym_1045 i).tower_top (A := ℚ)).isAlgebraic
  refine ⟨Real.log (1 + ∑ i, |C i|), aux_sym_7472, Real.log_nonneg (by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => abs_nonneg (C i)]),
    (d0 : ℂ) / (S.C D).θ 3 y j, div_ne_zero (Int.cast_ne_zero.2 h_step_30719) hj, fun i => ?_⟩
  have e : (d0 : ℂ) / (S.C D).θ 3 y j * (S.C D).θ 3 y i = (d0 : ℂ) * ((S.C D).θ 3 y i / (S.C D).θ 3 y j) := by ring
  rw [e]
  refine ⟨(IntermediateField.adjoin ℚ T).mul_mem (intCast_mem _ _) (mem i j), aux_sym_1045 i, fun σ => ?_⟩
  rw [Real.exp_log (by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => abs_nonneg (C i)])]
  have h1 : C i ≤ ∑ i, |C i| := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |C i|) (fun i _ => abs_nonneg (C i)) (Finset.mem_univ i))
  linarith [hC i σ]

def auxDef_5841 : Prop := ∀ D : AuxStruct54, aux_sym_10278.AuxNs363 D → ∃ b : ℕ, ∀ (x : aux_sym_3583 D.n ℝ) (δ : aux_sym_5046 D.n ℚ) (N : ℕ), D.Hom D δ → aux_sym_7836.aux_sym_10647 N δ →
  x ∈ D.X → (∀ y ∈ D.X, W.aux_sym_816 δ y = y ↔ y = x) →
    ∃ t : aux_sym_3583 D.n ℤ, E.AuxNs2409 D ⊤ t x ∧ |t ⬝ᵥ aux_sym_9261 D.L ℤ *ᵥ t| ≤ (((N + 2) ^ b : ℕ) : ℤ)

theorem aux_eq_lem_15144 (D : AuxStruct54) : D.aux_sym_5619 ⊥ = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  refine (Submodule.mem_iInf _).2 fun z => (Submodule.mem_iInf _).2 fun hz => ?_
  rw [(Submodule.mem_bot ℚ).1 hz]
  simp [LinearMap.mem_ker, ad]

theorem aux_lem_17632 (aux_sym_1524 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (aux_sym_1033 : aux_sym_6671.F.auxDef_6035) (aux_sym_9575 : aux_sym_6671.F.AuxNs4347) (aux_sym_6069 : auxDef_5841) : auxDef_12492 S := by
  intro aux_sym_3243 D cr
  obtain ⟨c, hc⟩ := aux_sym_3243 D cr
  obtain ⟨b, hb⟩ := aux_sym_6069 D cr
  obtain ⟨y, k, η, aux_sym_7472, hh⟩ := intermediate_field_complex_exists_lem S aux_sym_1524 aux_sym_1033 aux_sym_9575 D
  have hη : 0 ≤ η := hh.1
  have hA : 0 ≤ (Module.finrank ℚ k : ℝ) + η := by positivity
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (Module.finrank ℚ k : ℝ) + η + 3 ≤ 2 ^ m :=
    ⟨⌈(Module.finrank ℚ k : ℝ) + η + 3⌉₊, (Nat.le_ceil _).trans (by exact_mod_cast (Nat.lt_two_pow_self).le)⟩
  refine ⟨(m + b) * c, fun x δ N hδ hN hx hfix => ?_⟩
  obtain ⟨t, hp, ht⟩ := hb x δ N hδ hN hx hfix
  have key := hc y k η ⊥ t x ((N + 2) ^ b) aux_sym_7472 hh ⟨aux_sym_122.aux_lem_18342 aux_sym_7472.1, fun _ _ _ => bot_le⟩
    ⟨by positivity, fun a => ⟨0, (Submodule.mem_bot ℚ).2 (funext fun i => by simp [aux_sym_7755]), fun z hz => by simp [(Submodule.mem_bot ℚ).1 hz]⟩⟩
    ⟨0, Submodule.zero_mem _, fun b' _ => by rw [aux_eq_lem_15144]; exact Submodule.mem_sup_right Submodule.mem_top⟩
    ⟨hx, by rw [aux_eq_lem_15144]; exact aux_sym_6671.L.aux_lem_29828⟩ (by rw [aux_eq_lem_15144]; exact hp) ht
  obtain ⟨k', -, hfin, h_step_715, hh', -⟩ := key
  have hN2 : (1 : ℝ) ≤ (N : ℝ) + 2 := by have := N.cast_nonneg (α := ℝ); linarith
  have h1 : (1 : ℝ) ≤ ((N : ℝ) + 2) ^ b := one_le_pow₀ hN2
  have h2 : (2 : ℝ) ^ m ≤ ((N : ℝ) + 2) ^ m := pow_le_pow_left₀ (by norm_num) (by linarith) m
  have h_step_53387 : (Module.finrank ℚ k : ℝ) + η + (((N + 2) ^ b : ℕ) : ℝ) + 2 ≤ ((N : ℝ) + 2) ^ (m + b) := by
    push_cast
    rw [pow_add]
    nlinarith
  have hX : ((Module.finrank ℚ k : ℝ) + η + (((N + 2) ^ b : ℕ) : ℝ) + 2) ^ c ≤ ((N : ℝ) + 2) ^ ((m + b) * c) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) h_step_53387 c
  refine ⟨k', h_step_715, ?_, ?_⟩
  · have := hfin.trans hX
    exact_mod_cast this
  · obtain ⟨-, s, hs, hs'⟩ := hh'
    refine ⟨by positivity, s, hs, fun i => ⟨(hs' i).1, (hs' i).2.1, fun σ => ((hs' i).2.2 σ).trans (Real.exp_le_exp.2 ?_)⟩⟩
    push_cast at hX ⊢
    exact hX

section aux_sym_6069
variable {D : AuxStruct54}

def linearMapDef_7 (δ : aux_sym_5046 D.n ℚ) : aux_sym_5898 D.n := LinearMap.ker (δ - 1).mulVecLin

theorem aux_iff_lem_1175 {δ : aux_sym_5046 D.n ℚ} {v : aux_sym_3583 D.n ℚ} : v ∈ linearMapDef_7 δ ↔ δ *ᵥ v = v := by
  simp [linearMapDef_7, LinearMap.mem_ker, Matrix.sub_mulVec, sub_eq_zero]

theorem aux_iff_lem_471 {δ : aux_sym_5046 D.n ℚ} {y : aux_sym_3583 D.n ℝ} : y ∈ aux_sym_4713 (linearMapDef_7 δ) ↔ W.aux_sym_816 δ y = y := by
  constructor
  · intro h
    have hle : aux_sym_4713 (linearMapDef_7 δ) ≤ LinearMap.eqLocus (aux_sym_7836.aux_sym_4062 δ).mulVecLin LinearMap.id := aux_sym_6671.L.aux_lem_31391.2 fun v aux_sym_6589 => by
      show aux_sym_7836.aux_sym_4062 δ *ᵥ aux_sym_8218 v = aux_sym_8218 v
      have e : aux_sym_7836.aux_sym_4062 δ *ᵥ aux_sym_8218 v = aux_sym_8218 (δ *ᵥ v) := by
        funext i
        simp [aux_sym_7836.aux_sym_4062, aux_sym_8218, Matrix.mulVec, dotProduct, Matrix.map_apply]
      rw [e, aux_iff_lem_1175.1 aux_sym_6589]
    exact hle h
  · intro h
    refine aux_sym_6671.L.aux_lem_33201.2 fun φ => aux_iff_lem_1175.2 ?_
    rw [← aux_sym_6671.L.eq_of_matrix_linear_map_lem_13]
    exact congrArg (φ ∘ ·) h

theorem aux_eq_zero_lem_405 : aux_sym_8218 (0 : aux_sym_3583 D.n ℚ) = 0 := funext fun i => by simp [aux_sym_8218]

theorem of_mvpoly_eval_lem_12 (δ : aux_sym_5046 D.n ℚ) (x : aux_sym_3583 D.n ℝ) (hxp : x ∈ aux_sym_8060 D.L) (hxV : x ∈ aux_sym_4713 (linearMapDef_7 δ)) (j₀ : ℕ)
    (aux_sym_8976 : ∀ j < j₀, ∀ a ∈ linearMapDef_7 δ, MvPolynomial.eval a (mvpolyCoeffDef_14 D.L j) = 0) (t : aux_sym_3583 D.n ℤ)
    (htV : E.AuxNs2409 D (linearMapDef_7 δ) t x) (hP : MvPolynomial.eval (aux_sym_7755 t) (mvpolyCoeffDef_14 D.L j₀) ≠ 0) : E.AuxNs2409 D ⊤ t x := by
  refine ⟨Submodule.mem_top, fun a _ ha => ?_⟩
  have h_step_43312 : ad D.L ℝ x *ᵥ aux_sym_8218 (aux_sym_7755 t) = 0 := htV.2 _ htV.1 (aux_sym_6671.L.aux_sym_6513 _)
  have htx : ad D.L ℝ (aux_sym_8218 (aux_sym_7755 t)) *ᵥ x = 0 := by rw [aux_sym_6671.L.aux_eq_lem_10312, h_step_43312, neg_zero]
  have h_step_41314 : aux_sym_8218 (aux_sym_7755 t) ∈ aux_sym_4713 (linearMapDef_7 δ) := aux_sym_6671.aux_sym_122.aux_lem_33201 htV.1
  have h_step_36023 : ∀ j : ℕ, (ad D.L ℝ (aux_sym_8218 (aux_sym_7755 t))).charpoly.coeff j = ((ad D.L ℚ (aux_sym_7755 t)).charpoly.coeff j : ℝ) := by
    intro j
    have e : ad D.L ℝ (aux_sym_8218 (aux_sym_7755 t)) = (ad D.L ℚ (aux_sym_7755 t)).map (Rat.castHom ℝ) :=
      (eq_of_ring_hom_lem_272 D.L (Rat.castHom ℝ) (aux_sym_7755 t)).symm
    rw [e, Matrix.charpoly_map, Polynomial.coeff_map]
    rfl
  have hP' : (ad D.L ℚ (aux_sym_7755 t)).charpoly.coeff j₀ ≠ 0 := by
    rw [← mvpoly_coeff_eq_lem_4]
    first
    | exact hP
    | simpa [MvPolynomial.coe_aeval_eq_eval] using hP
    | simpa [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.eval] using hP
  have aux_sym_2099 : ∀ a b : ℝ, (ad D.L ℝ (aux_sym_8218 (aux_sym_7755 t))).charpoly.natTrailingDegree ≤
      (ad D.L ℝ (a • aux_sym_8218 (aux_sym_7755 t) + b • x)).charpoly.natTrailingDegree := by
    intro a b
    have h1 : (ad D.L ℝ (aux_sym_8218 (aux_sym_7755 t))).charpoly.natTrailingDegree ≤ j₀ := by
      apply Polynomial.natTrailingDegree_le_of_ne_zero
      rw [h_step_36023]
      exact_mod_cast hP'
    refine h1.trans (Polynomial.le_natTrailingDegree (Matrix.charpoly_monic _).ne_zero fun j hj => ?_)
    rw [← mvpoly_coeff_eq_lem_4]
    exact mvpoly_aeval_eq_zero_of_submodule_lem_2 _ _ (fun a' ha' => aux_sym_8976 j hj a' ha') _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ h_step_41314) (Submodule.smul_mem _ _ hxV))
  refine aux_eq_zero_lem_1185 D.L (aux_sym_8218 (aux_sym_7755 t)) x htx hxp.1 aux_sym_2099 (aux_sym_8218 a) ?_
  rw [aux_sym_6671.L.aux_eq_lem_10312, aux_sym_6671.aux_sym_122.aux_eq_lem_11692, ← aux_sym_6671.aux_sym_122.eq_of_matrix_lem_167, ha, aux_eq_zero_lem_405, neg_zero]

noncomputable def mvpolyFinsetSumDef_4 (D : AuxStruct54) : ℕ := ∑ j ∈ Finset.range (D.n + 1), (mvpolyCoeffDef_14 D.L j).totalDegree

theorem mvpoly_eval_ne_zero_lem_7 (D : AuxStruct54) (a : aux_sym_3583 D.n ℚ) : MvPolynomial.eval a (mvpolyCoeffDef_14 D.L D.n) ≠ 0 := by
  rw [show MvPolynomial.eval a (mvpolyCoeffDef_14 D.L D.n) = MvPolynomial.aeval a (mvpolyCoeffDef_14 D.L D.n) by
    first
    | rfl
    | simp [MvPolynomial.coe_aeval_eq_eval]]
  rw [mvpoly_coeff_eq_lem_4]
  have hm := Matrix.charpoly_monic (ad D.L ℚ a)
  have hd : (ad D.L ℚ a).charpoly.natDegree = D.n := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have h1 := hm.coeff_natDegree
  rw [hd] at h1
  rw [h1]
  exact one_ne_zero

theorem aux_iff_lem_1125 (D : AuxStruct54) : ∃ c : ℕ, ∀ (x : aux_sym_3583 D.n ℝ) (δ : aux_sym_5046 D.n ℚ) (B : ℕ), D.Hom D δ → x ∈ D.X →
    (∀ y ∈ D.X, W.aux_sym_816 δ y = y ↔ y = x) → aux_sym_2902.AuxNs4273 (linearMapDef_7 δ) B →
      ∃ t : aux_sym_3583 D.n ℤ, E.AuxNs2409 D ⊤ t x ∧ ∀ i, |t i| ≤ (B + mvpolyFinsetSumDef_4 D + 2) ^ c := by
  classical
  obtain ⟨c, hc⟩ := aux_sym_6671.aux_sym_2639.aux_sym_4937.aux_sym_8198 D
  refine ⟨c, fun x δ B hδ hx hfix h_step_16431 => ?_⟩
  have hxV : x ∈ aux_sym_4713 (linearMapDef_7 δ) := aux_iff_lem_471.2 ((hfix x hx).2 rfl)
  have ex : ∃ j, ∃ a ∈ linearMapDef_7 δ, MvPolynomial.eval a (mvpolyCoeffDef_14 D.L j) ≠ 0 :=
    ⟨D.n, 0, Submodule.zero_mem _, mvpoly_eval_ne_zero_lem_7 D 0⟩
  have aux_sym_1391 := Nat.find_spec ex
  have hle : Nat.find ex ≤ D.n := Nat.find_min' ex ⟨0, Submodule.zero_mem _, mvpoly_eval_ne_zero_lem_7 D 0⟩
  have aux_sym_8976 : ∀ j < Nat.find ex, ∀ a ∈ linearMapDef_7 δ, MvPolynomial.eval a (mvpolyCoeffDef_14 D.L j) = 0 := by
    intro j hj a ha
    by_contra aux_sym_8036
    exact Nat.find_min ex hj ⟨a, ha, aux_sym_8036⟩
  have hsub : D.Sub (linearMapDef_7 δ) := fun u hu u' hu' => aux_iff_lem_1175.2 (by
    rw [Matrix.mulVec_mulVec, hδ.1 u, ← Matrix.mulVec_mulVec, aux_iff_lem_1175.1 hu, aux_iff_lem_1175.1 hu'])
  have h_step_28412 : D.aux_sym_5787 (linearMapDef_7 δ) x := by
    refine ⟨hx, hsub, fun u hu => ?_⟩
    have key : ∀ y ∈ aux_sym_4713 (linearMapDef_7 δ), ad D.L ℝ y *ᵥ aux_sym_8218 u ∈ aux_sym_4713 (linearMapDef_7 δ) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨v, aux_sym_6589, rfl⟩ := hy
        rw [aux_sym_6671.aux_sym_122.aux_eq_lem_11692, ← aux_sym_6671.aux_sym_122.eq_of_matrix_lem_167]
        exact aux_sym_6671.aux_sym_122.aux_lem_33201 (hsub v aux_sym_6589 u hu)
      | zero => simp [aux_sym_6671.L.aux_eq_zero_lem_1359]
      | add y z _ _ hy hz =>
        rw [aux_sym_6671.L.aux_sym_5935, Matrix.add_mulVec]
        exact Submodule.add_mem _ hy hz
      | smul r y _ hy =>
        rw [aux_sym_6671.L.aux_sym_8511, Matrix.smul_mulVec]
        exact Submodule.smul_mem _ _ hy
    exact key x hxV
  have hκ : (mvpolyCoeffDef_14 D.L (Nat.find ex)).totalDegree ≤ mvpolyFinsetSumDef_4 D :=
    Finset.single_le_sum (f := fun j => (mvpolyCoeffDef_14 D.L j).totalDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hle))
  obtain ⟨t, x', hx', h_step_47829, h_step_26073, aux_sym_7917⟩ := hc (linearMapDef_7 δ) x B (mvpolyFinsetSumDef_4 D) _ h_step_28412 h_step_16431 hκ aux_sym_1391
  have e : x' = x := by
    refine (hfix x' hx'.1).1 (aux_iff_lem_471.1 ?_)
    have := Submodule.add_mem _ hx'.2 hxV
    rwa [sub_add_cancel] at this
  subst e
  exact ⟨t, of_mvpoly_eval_lem_12 δ x' (connectedComponentIn_subset _ _ hx) hxV _ aux_sym_8976 t h_step_47829 h_step_26073, aux_sym_7917⟩
end aux_sym_6069

end aux_sym_6671.aux_sym_2639
