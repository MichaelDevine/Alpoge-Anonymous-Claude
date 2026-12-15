import Proofs.WittSubspace.WittSubspaceNs696WittMatrix12
import Proofs.WittSubspace.WittSubspaceNs696WittSubspaceStruct178
import Proofs.WittSubspace.WittSubspaceNs1048IdealEq354
import Proofs.WittSubspace.WittSubspaceNs882WittSubspace22
import Foundations.WittJets.WittJetPolynomialsPolynomialRingsEq
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

def wittSubspaceDef_524 (p : ℕ) {ι : Type} {dep : ι → ℕ} (s : ι → ℕ) (a : CombinatoricsGraphNs4 dep) : ℕ :=
  Finsupp.weight (fun v : ConvexMeasureNs106 dep => s v.1.1 * p ^ v.1.2) a

abbrev PolyStruct6 (K : Type) [Field K] (m N : ℕ) : Type := Polynomial (CoreArithmeticNs16 K fun _ : Fin N => m + 1)

abbrev PrimeStruct154 (K : Type) [Field K] (m N : ℕ) : Type := CoreArithmeticNs16 (PolyStruct6 K m N) fun _ : Fin N => m + 1

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

def wittTeichmullerPolyDef (m N : ℕ) (j : Fin N) : ArtinGaloisNs1088 p (Fin N) (PolyStruct6 K m N) := fun l =>
  WittVector.teichmuller p (Polynomial.X : PolyStruct6 K m N) ^ (Pi.single j 1 : Fin N → ℕ) l *
    ArtinGaloisNs1088.map ((Polynomial.CAlgHom : (CoreArithmeticNs16 K fun _ : Fin N => m + 1) →ₐ[K] PolyStruct6 K m N) :
      (CoreArithmeticNs16 K fun _ : Fin N => m + 1) →+* PolyStruct6 K m N) (threeSiteGhzOrWittVar p (fun _ : Fin N => m + 1) K) l

theorem witt_teichmuller_eq_lem_52 {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra
    K B]
    (τ : B) (s : ι → ℕ) (V : ArtinGaloisNs1088 p ι B) (a : CombinatoricsGraphNs4 dep) :
    ev K dep (fun l => WittVector.teichmuller p τ ^ s l * V l) (monomial a 1) =
      τ ^ wittSubspaceDef_524 p s a * ev K dep V (monomial a 1) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [wittSubspaceDef_524]
  | add a b ha hb =>
    have h : (monomial (a + b) 1 : CoreArithmeticNs16 K dep) = monomial a 1 * monomial b 1 := by
        rw [monomial_mul_monomial, one_mul]
    have hw : wittSubspaceDef_524 p s (a + b) = wittSubspaceDef_524 p s a + wittSubspaceDef_524 p s b := map_add _ _ _
    rw [h, map_mul, map_mul, ha, hb, hw, pow_add]
    ring
  | single v k =>
    rw [← X_pow_eq_monomial]
    simp only [map_pow, ideal_eq_lem_354]
    rw [show WittVector.teichmuller p τ ^ s v.1.1 = WittVector.teichmuller p (τ ^ s v.1.1) from
      (map_pow _ _ _).symm, WittJetPolynomials.witt_teichmuller_coeff_eq_lem_30]
    simp only [wittSubspaceDef_524, Finsupp.weight_single, smul_eq_mul]
    ring

omit [Fact p.Prime] in
theorem witt_subspace_eq_lem_452 {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B] (a : CombinatoricsGraphNs4
    dep) :
    ev K dep (threeSiteGhzOrWittVar p dep B) (monomial a 1 : CoreArithmeticNs16 K dep) = monomial a 1 := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    have hK : (monomial (a + b) 1 : CoreArithmeticNs16 K dep) = monomial a 1 * monomial b 1 := by
        rw [monomial_mul_monomial, one_mul]
    have h : (monomial (a + b) 1 : CoreArithmeticNs16 B dep) = monomial a 1 * monomial b 1 := by
        rw [monomial_mul_monomial, one_mul]
    rw [hK, h, map_mul, ha, hb]
  | single v k =>
    rw [← X_pow_eq_monomial, ← X_pow_eq_monomial, map_pow, ideal_eq_lem_354, WittSubspaceNs882.witt_coeff_le_lem_6]

theorem witt_subspace_eq_lem_138 {ι : Type} {m : ℕ} (s : ι → ℕ) (a : CombinatoricsGraphNs4 fun _ : ι => m + 1) :
    (wittSubspaceDef_524 p s a : ℝ) = deg_ne_lem p (fun l => (s l : ℝ)) a * (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [wittSubspaceDef_524, deg_ne_lem]
  | add a b ha hb =>
    have h1 : wittSubspaceDef_524 p s (a + b) = wittSubspaceDef_524 p s a + wittSubspaceDef_524 p s b := map_add _ _ _
    have h2 : deg_ne_lem p (fun l => (s l : ℝ)) (a + b) = deg_ne_lem p (fun l => (s l : ℝ)) a + deg_ne_lem p (fun l =>
        (s l : ℝ)) b :=
      map_add _ _ _
    rw [h1, h2, Nat.cast_add, ha, hb]
    ring
  | single v k =>
    simp only [wittSubspaceDef_524, deg_ne_lem, Finsupp.weight_single, smul_eq_mul, nsmul_eq_mul, val_iff_lem_160]
    push_cast
    field_simp
    ring

theorem witt_subspace_prop_lem_1040 {m N : ℕ} (j : Fin N) (b : CombinatoricsGraphNs4 fun _ : Fin N => m + 1) (r : K) :
    ev K _ (wittTeichmullerPolyDef (p := p) (K := K) m N j) (monomial b r) =
      Polynomial.C (monomial b r) * Polynomial.X ^ wittSubspaceDef_524 p (Pi.single j 1 : Fin N →
          ℕ) b := by
  have h1 : (monomial b r : CoreArithmeticNs16 K fun _ : Fin N => m + 1) = C r * monomial b 1 := by
      rw [C_mul_monomial, mul_one]
  have h2 : ev K _ (wittTeichmullerPolyDef (p := p) (K := K) m N j) (monomial b 1) =
      Polynomial.X ^ wittSubspaceDef_524 p (Pi.single j 1 : Fin N → ℕ) b *
        ev K _ (ArtinGaloisNs1088.map ((Polynomial.CAlgHom : (CoreArithmeticNs16 K fun _ : Fin N => m + 1) →ₐ[K] PolyStruct6 K m N) :
          (CoreArithmeticNs16 K fun _ : Fin N => m + 1) →+* PolyStruct6 K m N) (threeSiteGhzOrWittVar p (fun _ : Fin N => m + 1)
              K)) (monomial b 1) :=
    witt_teichmuller_eq_lem_52 _ _ _ _
  have h3 : ev K _ (wittTeichmullerPolyDef (p := p) (K := K) m N j) (C r) = algebraMap K (PolyStruct6 K m N) r :=
    (ev K (fun _ : Fin N => m + 1) _).commutes r
  rw [h1, map_mul, h2, h3, ← witt_eq_lem_238, witt_subspace_eq_lem_1172, Polynomial.algebraMap_apply,
      MvPolynomial.algebraMap_eq,
    Polynomial.CAlgHom_apply, Polynomial.C_mul]
  ring

theorem poly_coeff_prop_lem_2 {m N : ℕ} (j : Fin N) (R : CoreArithmeticNs16 K fun _ : Fin N => m + 1)
    (a : CombinatoricsGraphNs4 fun _ : Fin N => m + 1) :
    (Polynomial.coeff (ev K _ (wittTeichmullerPolyDef (p := p) (K := K) m N j) R)
      (wittSubspaceDef_524 p (Pi.single j 1 : Fin N → ℕ) a)).coeff a = R.coeff a := by
  conv_lhs => rw [R.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff, coeff_sum]
  simp only [witt_subspace_prop_lem_1040, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single a]
  · simp [coeff_monomial]
  · intro b _ hba
    split_ifs <;> simp [coeff_monomial, hba]
  · intro ha
    simp [notMem_support_iff.1 ha]

end

theorem witt_subspace_lt_lem_172 : IsWittMatrixDetNeZeroPred10 := by
  intro p _ K _ _ N m MatrixLinearNs730 P δ c diff_det_eq_of_matrix_lem_6 hP I hI j
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  have hsj : (fun l => ((Pi.single j 1 : Fin N → ℕ) l : ℝ)) = wittSubspaceDef_564 {j} := by
    funext l
    simp only [wittSubspaceDef_564, Finset.mem_singleton, Pi.single_apply]
    split_ifs <;> simp
  have h1f : (fun _ : Fin N => ((1 : ℕ) : ℝ)) = 1 := by
    funext l
    simp
  set k := ⌈δ * (p : ℝ) ^ m⌉₊ with hk
  set ι₂ : PolyStruct6 K m N →ₐ[K] PrimeStruct154 K m N := IsScalarTower.toAlgHom K _ _ with hι₂
  have h_step_hyp_25410 : ∀ b, ι₂ b = C b := fun b => rfl
  set finrank_submodule_exists_of_card_zmod_lem : PrimeStruct154 K m N := C Polynomial.X with h_mem_hyp_104
  set τ : WittVector p (PrimeStruct154 K m N) := WittVector.teichmuller p finrank_submodule_exists_of_card_zmod_lem with hτ
  set h_step_hyp_17430 : ArtinGaloisNs1088 p (Fin N) (PrimeStruct154 K m N) :=
    ArtinGaloisNs1088.map (ι₂ : PolyStruct6 K m N →+* PrimeStruct154 K m N) (wittTeichmullerPolyDef (p := p) (K := K) m N
        j) with hxE
  set CoreArithmeticNs782 : Matrix (Fin N) (Fin N) (WittVector p (PrimeStruct154 K m N)) :=
    MatrixLinearNs730.map (WittVector.map (algebraMap K (PrimeStruct154 K m N))) with prop_fld_2190
  set ε : ArtinGaloisNs1088 p (Fin N) (PrimeStruct154 K m N) := threeSiteGhzOrWittVar p (fun _ : Fin N => m + 1) (PolyStruct6 K m N) with hε
  set ε' : Fin N → WittVector p (PrimeStruct154 K m N) := Matrix.mulVec CoreArithmeticNs782⁻¹ ε with hε'
  set η : ArtinGaloisNs1088 p (Fin N) (PrimeStruct154 K m N) := fun l => τ * ε l with hη
  set prop_fld_264 : ArtinGaloisNs1088 p (Fin N) (PrimeStruct154 K m N) :=
    ArtinGaloisNs1088.map (ev K (fun _ : Fin N => m + 1) h_step_hyp_17430 : (CoreArithmeticNs16 K fun _ : Fin N => m + 1) →+* PrimeStruct154 K m N)
      (wittMatrixDef_12 p K m N MatrixLinearNs730) with h_abs_hyp_52
  set V : ArtinGaloisNs1088 p (Fin N) (PrimeStruct154 K m N) := fun l =>
    WittVector.map (ι₂ : PolyStruct6 K m N →+* PrimeStruct154 K m N)
        (ArtinGaloisNs1088.map ((Polynomial.CAlgHom : (CoreArithmeticNs16 K fun _ : Fin N => m + 1) →ₐ[K] PolyStruct6 K m N) :
          (CoreArithmeticNs16 K fun _ : Fin N => m + 1) →+* PolyStruct6 K m N) (threeSiteGhzOrWittVar p (fun _ : Fin N => m + 1) K) l) +
      (if l = j then 1 else τ) * ε' l with hV
  set W : ArtinGaloisNs1088 p (Fin N) (PrimeStruct154 K m N) := fun l => τ ^ (Pi.single j 1 : Fin N →
      ℕ) l * V l with hW
  have hWx : ∀ l, W l = h_step_hyp_17430 l + τ * ε' l := by
    intro l
    simp only [hW, hV, hxE, ArtinGaloisNs1088.map, wittTeichmullerPolyDef, map_mul, map_pow, WittVector.map_teichmuller,
      RingHom.coe_coe, h_step_hyp_25410, Pi.single_apply]
    split_ifs <;> ring
  have hunit : IsUnit CoreArithmeticNs782.det := by
    have h : CoreArithmeticNs782.det = WittVector.map (algebraMap K (PrimeStruct154 K m
        N)) MatrixLinearNs730.det := (RingHom.map_det _ MatrixLinearNs730).symm
    rw [h]
    exact (WittVector.isUnit_of_coeff_zero_ne_zero _ diff_det_eq_of_matrix_lem_6).map _
  have hinv : ∀ i, ∑ j', CoreArithmeticNs782 i j' * ε' j' = ε i := by
    intro i
    have h : Matrix.mulVec CoreArithmeticNs782 ε' = ε := by
      rw [hε', Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    exact congrFun h i
  have matrix_linear_exists_lem_288 : ∀ i, WittVector.truncate (m + 1)
      (ArtinGaloisNs1088.map (ev K (fun _ : Fin N => m + 1) W : (CoreArithmeticNs16 K fun _ : Fin N => m + 1) →+* PrimeStruct154 K m N)
        (wittMatrixDef_12 p K m N MatrixLinearNs730) i) = WittVector.truncate (m + 1) ((prop_fld_264 + η) i) := by
    intro i
    rw [Pi.add_apply, map_add, h_abs_hyp_52, witt_sum_eq_of_matrix_lem, witt_sum_eq_of_matrix_lem, ← map_add]
    congr 1
    simp only [hWx, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [hη]
    beta_reduce
    rw [← hinv i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [prop_fld_2190, Matrix.map_apply]
    ring
  have hG : ev K _ W (ev K _ (wittMatrixDef_12 p K m N MatrixLinearNs730) P) = ev K (fun _ : Fin N => m + 1) (prop_fld_264 +
      η) P := by
    rw [witt_eq_lem_238]
    exact DFunLike.congr_fun (combinatorics_graph_eq_of_supp_zmod_lem_2 matrix_linear_exists_lem_288) P
  have h_le_hyp_7042 : ev K _ W (ev K _ (wittMatrixDef_12 p K m N MatrixLinearNs730) P) ∈ Ideal.span {finrank_submodule_exists_of_card_zmod_lem ^ k} := by
    set Q := ev K (fun _ : Fin N => m + 1) (wittMatrixDef_12 p K m N MatrixLinearNs730) P with hQ
    rw [Q.as_sum, map_sum]
    refine Ideal.sum_mem _ fun a ha => ?_
    have hka : k ≤ wittSubspaceDef_524 p (Pi.single j 1 : Fin N → ℕ) a := by
      have h1 : δ ≤ deg_ne_lem p (wittSubspaceDef_564 {j}) a := by
        have h := hP j
        rw [IsSubmoduleAbsLePred4, mem_restrictSupport_iff] at h
        exact h (Finset.mem_coe.2 ha)
      have h2 := witt_subspace_eq_lem_138 (p := p) (Pi.single j 1 : Fin N → ℕ) a
      rw [hsj] at h2
      exact Nat.ceil_le.2 (by rw [h2]; exact mul_le_mul_of_nonneg_right h1 hp.le)
    have h_analytic_hyp_30 : ev K _ W (monomial a 1) = finrank_submodule_exists_of_card_zmod_lem ^ wittSubspaceDef_524 p (Pi.single j 1 : Fin N →
        ℕ) a * ev K _ V (monomial a 1) :=
      witt_teichmuller_eq_lem_52 finrank_submodule_exists_of_card_zmod_lem _ V a
    rw [show (monomial a (Q.coeff a) : CoreArithmeticNs16 K fun _ : Fin N => m + 1) = C (Q.coeff a) * monomial a 1 by
      rw [C_mul_monomial, mul_one], map_mul, h_analytic_hyp_30, ← Nat.add_sub_cancel' hka, pow_add]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _
        (Ideal.mem_span_singleton_self _)))
  have h_abs_hyp_36 : ∀ J, ev K (fun _ : Fin N => m + 1) prop_fld_264 (D p K J P) * ev K _ η (monomial J 1) =
      monomial J (ev K _ (wittTeichmullerPolyDef (p := p) (K := K) m N j) (ev K _ (wittMatrixDef_12 p K m N MatrixLinearNs730) (D p
          K J P)) *
        Polynomial.X ^ wittSubspaceDef_524 p (fun _ : Fin N => 1) J) := by
    intro J
    have h_le_hyp_6070 : ev K _ η (monomial J 1) = finrank_submodule_exists_of_card_zmod_lem ^ wittSubspaceDef_524 p (fun _ : Fin N =>
        1) J * ev K _ ε (monomial J 1) := by
      have h := witt_teichmuller_eq_lem_52 (p := p) (K := K) finrank_submodule_exists_of_card_zmod_lem (fun _ : Fin N => 1) ε J
      simpa only [pow_one] using h
    rw [h_abs_hyp_52, ← witt_eq_lem_238, hxE, ← witt_eq_lem_238, h_le_hyp_6070, hε, witt_subspace_eq_lem_452, h_step_hyp_25410, h_mem_hyp_104, ← C_pow, ← mul_assoc, ←
        C_mul,
      C_mul_monomial, mul_one]
  have h_step_hyp_40776 : (ev K (fun _ : Fin N => m + 1) (prop_fld_264 + η) P).coeff I =
      ev K _ (wittTeichmullerPolyDef (p := p) (K := K) m N j) (ev K _ (wittMatrixDef_12 p K m N MatrixLinearNs730) (D p K I P)) *
        Polynomial.X ^ wittSubspaceDef_524 p (fun _ : Fin N => 1) I := by
    rw [deriv_sum_eq_of_mvpoly_poly_lem_4 prop_fld_264 η P (Finset.subset_insert I _), coeff_sum]
    simp only [h_abs_hyp_36, coeff_monomial, Finset.sum_ite_eq', Finset.mem_insert_self, ite_true]
  obtain ⟨G, h_eq_hyp_7670⟩ := Ideal.mem_span_singleton.1 (hG ▸ h_le_hyp_7042)
  have h_step_hyp_26520 : ev K _ (wittTeichmullerPolyDef (p := p) (K := K) m N j) (ev K _ (wittMatrixDef_12 p K m N MatrixLinearNs730) (D p K
      I P)) *
      Polynomial.X ^ wittSubspaceDef_524 p (fun _ : Fin N => 1) I = Polynomial.X ^ k * G.coeff I := by
    rw [← h_step_hyp_40776, h_eq_hyp_7670, h_mem_hyp_104, ← C_pow, coeff_C_mul]
  rw [IsSubmoduleAbsLePred4, mem_restrictSupport_iff]
  intro a ha
  have ha' : (ev K _ (wittMatrixDef_12 p K m N MatrixLinearNs730) (D p K I P)).coeff a ≠ 0 := mem_support_iff.1
      (Finset.mem_coe.1 ha)
  have core_arithmetic_eq_lem_1694 : k ≤ wittSubspaceDef_524 p (Pi.single j 1 : Fin N → ℕ) a + wittSubspaceDef_524 p (fun _ : Fin N =>
      1) I := by
    by_contra hlt
    have h := congrArg (fun f => Polynomial.coeff f
      (wittSubspaceDef_524 p (Pi.single j 1 : Fin N → ℕ) a + wittSubspaceDef_524 p (fun _ : Fin N => 1) I)) h_step_hyp_26520
    simp only at h
    rw [Polynomial.coeff_mul_X_pow, mul_comm (Polynomial.X ^ k), Polynomial.coeff_mul_X_pow',
      if_neg hlt] at h
    apply ha'
    rw [← poly_coeff_prop_lem_2 (p := p) j, h]
    simp
  have h3 := witt_subspace_eq_lem_138 (p := p) (Pi.single j 1 : Fin N → ℕ) a
  have h4 := witt_subspace_eq_lem_138 (p := p) (fun _ : Fin N => 1) I
  rw [hsj] at h3
  rw [h1f] at h4
  have h5 : δ * (p : ℝ) ^ m ≤ k := Nat.le_ceil _
  have core_arithmetic_eq_lem_23628 : (k : ℝ) ≤ (deg_ne_lem p (wittSubspaceDef_564 {j}) a + deg_ne_lem p 1 I) * (p : ℝ) ^ m := by
    have h := (Nat.cast_le (α := ℝ)).2 core_arithmetic_eq_lem_1694
    rw [Nat.cast_add, h3, h4] at h
    linarith
  have h7 : δ ≤ deg_ne_lem p (wittSubspaceDef_564 {j}) a + deg_ne_lem p 1 I := le_of_mul_le_mul_right (h5.trans core_arithmetic_eq_lem_23628) hp
  change δ - c ≤ deg_ne_lem p (wittSubspaceDef_564 {j}) a
  linarith

end ExplicitBounds.WittSubspaceNs696
