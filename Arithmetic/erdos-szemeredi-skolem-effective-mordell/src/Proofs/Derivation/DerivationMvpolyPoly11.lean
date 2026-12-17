module
public import Proofs.MvPolynomial.MvpolyPolyMatrixEq33
public import Proofs.LinearMap.DetLinearMapComplexLt
public import Proofs.MvPolynomial.MvpolyPolyComplexNeZero
public import Proofs.MvPolynomial.MvpolyPolyComplex12
public import Proofs.Finset.FinsetMod11

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

open aux_sym_5167.AuxStruct51

def AuxNs5899.complexDef_6 {M : ℕ} (N : AuxNs5899 g M) (y : aux_sym_765 g) (w₀ : optionDef_95 g → ℂ) :
    Set ℂ :=
  {v | ∃ x : aux_sym_1936 g, (∀ i, (N.aux_sym_198 i).1 x = w₀ i) ∧ y.1 x = v}

open Classical in
def AuxNs5899.complexDef_328 {M : ℕ} (N : AuxNs5899 g M) (y : aux_sym_765 g) (j : ℕ)
    (w₀ : optionDef_95 g → ℂ) : ℂ :=
  if hf : (N.complexDef_6 y w₀).Finite then hf.toFinset.val.esymm j else 0

private theorem aux_mem_lem_2437 {M : ℕ} (N : AuxNs5899 g M) (i : optionDef_95 g) :
    N.aux_sym_198 i ∈ subalgebraComplexDef_4 g M :=
  Subalgebra.sum_mem _ fun a _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (aux_sym_4061 M a)) _

private theorem mvpoly_aeval_mem_of_complex_lem {M : ℕ} (N : AuxNs5899 g M) (p : MvPolynomial (optionDef_95 g) ℂ) :
    MvPolynomial.aeval N.aux_sym_198 p ∈ subalgebraComplexDef_4 g M :=
  Algebra.adjoin_le (Set.range_subset_iff.2 (aux_mem_lem_2437 N))
    (by rw [Algebra.adjoin_range_eq_range_aeval]; exact AlgHom.mem_range_self _ p)

private theorem eval₂_mem {M : ℕ} (N : AuxNs5899 g M) (P : Polynomial (MvPolynomial (optionDef_95 g) ℂ))
    {F : aux_sym_765 g} (hF : F ∈ subalgebraComplexDef_4 g M) :
    P.eval₂ (MvPolynomial.aeval N.aux_sym_198).toRingHom F ∈ subalgebraComplexDef_4 g M := by
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  exact Subalgebra.sum_mem _ fun n _ => Subalgebra.mul_mem _ (mvpoly_aeval_mem_of_complex_lem N _) (Subalgebra.pow_mem _ hF n)

private theorem mvpoly_aeval_eq_of_complex_lem_16 {M : ℕ} (N : AuxNs5899 g M) (p : MvPolynomial (optionDef_95 g) ℂ)
    (x : aux_sym_1936 g) : (MvPolynomial.aeval N.aux_sym_198 p).1 x = MvPolynomial.eval (fun i => (N.aux_sym_198 i).1 x) p := by
  change AuxNs6910.aux_sym_42 x (MvPolynomial.aeval N.aux_sym_198 p) = _
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  rfl

private theorem mvpoly_aeval_of_poly_lem_4 {M : ℕ} (N : AuxNs5899 g M) (P : Polynomial (MvPolynomial (optionDef_95 g) ℂ))
    (F : aux_sym_765 g) (x : aux_sym_1936 g) :
    (P.eval₂ (MvPolynomial.aeval N.aux_sym_198).toRingHom F).1 x =
      (P.map (MvPolynomial.eval fun i => (N.aux_sym_198 i).1 x)).eval (F.1 x) := by
  have h : (AuxNs6910.aux_sym_42 x).toRingHom.comp (MvPolynomial.aeval N.aux_sym_198).toRingHom =
      MvPolynomial.eval fun i => (N.aux_sym_198 i).1 x := RingHom.ext fun p => mvpoly_aeval_eq_of_complex_lem_16 N p x
  change (AuxNs6910.aux_sym_42 x).toRingHom _ = _
  rw [Polynomial.hom_eval₂, h, Polynomial.eval_map]
  rfl

private theorem exists_eval₂_eq_zero {M : ℕ} (N : AuxNs5899 g M) {F : aux_sym_765 g}
    (hF : IsAlgebraic (Algebra.adjoin ℂ (Set.range N.aux_sym_198)) F) :
    ∃ P : Polynomial (MvPolynomial (optionDef_95 g) ℂ), P ≠ 0 ∧ P.eval₂ (MvPolynomial.aeval N.aux_sym_198).toRingHom F = 0 := by
  obtain ⟨p, hp, h_step_38071⟩ := hF
  have hind : AlgebraicIndependent ℂ N.aux_sym_198 := N.aux_sym_2425
  let e := hind.aevalEquiv
  refine ⟨p.map e.symm.toAlgHom.toRingHom, fun h => hp (Polynomial.map_injective _ e.symm.injective
    (h.trans (Polynomial.map_zero _).symm)), ?_⟩
  have he : (MvPolynomial.aeval N.aux_sym_198).toRingHom.comp e.symm.toAlgHom.toRingHom =
      algebraMap (Algebra.adjoin ℂ (Set.range N.aux_sym_198)) (aux_sym_765 g) := by
    refine RingHom.ext fun a => ?_
    have := hind.algebraMap_aevalEquiv (e.symm a)
    rw [AlgEquiv.apply_symm_apply] at this
    exact this.symm
  rw [Polynomial.eval₂_map, he, ← Polynomial.aeval_def, h_step_38071]

private theorem aux_ne_zero_lem_855 {M : ℕ} (N : AuxNs5899 g M) {F : aux_sym_765 g}
    (hF : IsAlgebraic (Algebra.adjoin ℂ (Set.range N.aux_sym_198)) F) (hF0 : F ≠ 0) :
    ∃ q : MvPolynomial (optionDef_95 g) ℂ, q ≠ 0 ∧
      ∀ x : aux_sym_1936 g, MvPolynomial.eval (fun i => (N.aux_sym_198 i).1 x) q ≠ 0 → F.1 x ≠ 0 := by
  obtain ⟨P, hP, h_step_50015⟩ := exists_eval₂_eq_zero N hF
  obtain ⟨Q, hPQ, hQ⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP 0
  rw [map_zero, sub_zero] at hPQ hQ
  have hQF : Q.eval₂ (MvPolynomial.aeval N.aux_sym_198).toRingHom F = 0 := by
    rw [hPQ, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at h_step_50015
    exact (mul_eq_zero.1 h_step_50015).resolve_left (pow_ne_zero _ hF0)
  refine ⟨Q.coeff 0, fun h => hQ (Polynomial.X_dvd_iff.2 h), fun x hx h_step_36299 => hx ?_⟩
  have h := mvpoly_aeval_of_poly_lem_4 N Q F x
  rw [hQF, h_step_36299, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at h
  exact h.symm

private theorem mvpoly_poly_ne_zero_lem_17 {M : ℕ} (N : AuxNs5899 g M) {F : aux_sym_765 g}
    (hF : IsAlgebraic (Algebra.adjoin ℂ (Set.range N.aux_sym_198)) F) :
    ∃ P : Polynomial (MvPolynomial (optionDef_95 g) ℂ), P ≠ 0 ∧ P.eval₂ (MvPolynomial.aeval N.aux_sym_198).toRingHom F = 0 ∧
      P.derivative.eval₂ (MvPolynomial.aeval N.aux_sym_198).toRingHom F ≠ 0 := by
  classical
  have hex : ∃ n, ∃ P : Polynomial (MvPolynomial (optionDef_95 g) ℂ), P ≠ 0 ∧
      P.eval₂ (MvPolynomial.aeval N.aux_sym_198).toRingHom F = 0 ∧ P.natDegree = n := by
    obtain ⟨P, hP, h_step_50015⟩ := exists_eval₂_eq_zero N hF
    exact ⟨_, P, hP, h_step_50015, rfl⟩
  obtain ⟨P, hP, h_step_50015, h_step_43576⟩ := Nat.find_spec hex
  refine ⟨P, hP, h_step_50015, fun hD => ?_⟩
  by_cases hd : P.natDegree = 0
  · have hinj : Function.Injective (MvPolynomial.aeval N.aux_sym_198) := N.aux_sym_2425
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd, Polynomial.eval₂_C] at h_step_50015
    have h0 : P.coeff 0 = 0 := hinj (h_step_50015.trans (map_zero _).symm)
    exact hP (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd, h0, map_zero])
  · have h1 := Nat.find_min' hex ⟨P.derivative, Polynomial.derivative_ne_zero.2 hd, hD, rfl⟩
    have h2 := Polynomial.natDegree_derivative_lt hd
    omega

private theorem aeval_eq_of_derivation_lem_3 (D : Derivation ℂ (aux_sym_765 g) (aux_sym_765 g)) (f : optionDef_95 g → aux_sym_765 g)
    (P : MvPolynomial (optionDef_95 g) ℂ) :
    D (MvPolynomial.aeval f P) = ∑ s, MvPolynomial.aeval f (MvPolynomial.pderiv s P) * D (f s) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have h2 : ∑ s, MvPolynomial.aeval f (p * MvPolynomial.pderiv s (MvPolynomial.X i)) * D (f s) =
        MvPolynomial.aeval f p * D (f i) := by
      rw [Finset.sum_eq_single i (fun s _ hs => by rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hs)]; simp)
        (by simp)]
      simp
    simp only [MvPolynomial.pderiv_mul, map_add, add_mul, Finset.sum_add_distrib, h2]
    rw [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum,
      add_comm]
    simp only [map_mul, MvPolynomial.aeval_X]
    congr 1
    exact Finset.sum_congr rfl fun s _ => by ring

private theorem mvpoly_aeval_of_derivation_lem_2 {M : ℕ} (N : AuxNs5899 g M) (D : Derivation ℂ (aux_sym_765 g) (aux_sym_765 g))
    (P : Polynomial (MvPolynomial (optionDef_95 g) ℂ)) (z : aux_sym_765 g) :
    D (P.eval₂ (MvPolynomial.aeval N.aux_sym_198).toRingHom z) =
      P.derivative.eval₂ (MvPolynomial.aeval N.aux_sym_198).toRingHom z * D z +
        ∑ i, (P.sum fun n a => z ^ n * MvPolynomial.aeval N.aux_sym_198 (MvPolynomial.pderiv i a)) * D (N.aux_sym_198 i) := by
  have aux_sym_2511 : P.derivative.eval₂ (MvPolynomial.aeval N.aux_sym_198).toRingHom z =
      P.sum fun n a => MvPolynomial.aeval N.aux_sym_198 a * n * z ^ (n - 1) := by
    rw [Polynomial.derivative_apply, Polynomial.eval₂_sum]
    simp [Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
  rw [aux_sym_2511, Polynomial.eval₂_eq_sum]
  simp only [Polynomial.sum_def, map_sum, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Derivation.leibniz,
    Derivation.leibniz_pow, aeval_eq_of_derivation_lem_3, smul_eq_mul, nsmul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ)]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem mvpoly_complex_ne_zero_lem_31 {M : ℕ} (N : AuxNs5899 g M)
    (halg : ∀ F ∈ subalgebraComplexDef_4 g M, IsAlgebraic (Algebra.adjoin ℂ (Set.range N.aux_sym_198)) F) (f : Frame g M)
    (hf : auxDef_10476 M f ≠ 0) : ∃ q : MvPolynomial (optionDef_95 g) ℂ, q ≠ 0 ∧
      ∀ x : aux_sym_1936 g, MvPolynomial.eval (fun i => (N.aux_sym_198 i).1 x) q ≠ 0 → (AuxNs6910.aux_sym_343 N.aux_sym_198).1 x ≠ 0 := by
  have hθ : ∀ s, aux_sym_3115 M (f s) ∈ subalgebraComplexDef_4 g M := fun s => Algebra.subset_adjoin (aux_sym_4061 M _)
  choose P _ hPz h_step_28935 using fun s => mvpoly_poly_ne_zero_lem_17 N (halg _ (hθ s))
  choose q aux_sym_2439 hq using fun s => aux_ne_zero_lem_855 N (halg _ (eval₂_mem N (P s).derivative (hθ s))) (h_step_28935 s)
  obtain ⟨q₀, h_step_36020, hq₀⟩ := aux_ne_zero_lem_855 N (halg _ (Algebra.subset_adjoin (aux_mem_lem_1733 M f))) hf
  refine ⟨q₀ * ∏ s, q s, mul_ne_zero h_step_36020 (Finset.prod_ne_zero_iff.2 fun s _ => aux_sym_2439 s), fun x hx aux_sym_5952 => ?_⟩
  rw [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hx
  let e : optionDef_95 g → aux_sym_765 g := fun s => (P s).derivative.eval₂ (MvPolynomial.aeval N.aux_sym_198).toRingHom (aux_sym_3115 M (f s))
  let c : Matrix (optionDef_95 g) (optionDef_95 g) (aux_sym_765 g) := Matrix.of fun s i =>
    -((P s).sum fun n a => aux_sym_3115 M (f s) ^ n * MvPolynomial.aeval N.aux_sym_198 (MvPolynomial.pderiv i a))
  have h_step_47478 : Matrix.diagonal e * Matrix.of (fun s t => AuxNs6910.derivation_aux_2 (aux_sym_1936 g) (Pi.single t 1) (aux_sym_3115 M (f s))) =
      c * Matrix.of (fun i t => AuxNs6910.derivation_aux_2 (aux_sym_1936 g) (Pi.single t 1) (N.aux_sym_198 i)) := by
    refine Matrix.ext fun s t => ?_
    have h := mvpoly_aeval_of_derivation_lem_2 N (AuxNs6910.derivation_aux_2 (aux_sym_1936 g) (Pi.single t 1)) (P s) (aux_sym_3115 M (f s))
    rw [hPz s, map_zero] at h
    rw [Matrix.diagonal_mul, Matrix.mul_apply]
    simp only [Matrix.of_apply, c, neg_mul, Finset.sum_neg_distrib]
    exact eq_neg_of_add_eq_zero_left h.symm
  have aux_sym_6589 := congrArg (AuxNs6910.aux_sym_42 x) (congrArg Matrix.det h_step_47478)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, map_mul, map_mul, map_prod] at aux_sym_6589
  change _ * (AuxNs6910.aux_sym_343 fun s => aux_sym_3115 M (f s)).1 x = _ * (AuxNs6910.aux_sym_343 N.aux_sym_198).1 x at aux_sym_6589
  rw [aux_sym_5952, mul_zero, mul_eq_zero, Finset.prod_eq_zero_iff] at aux_sym_6589
  rcases aux_sym_6589 with ⟨s, -, hs⟩ | h_step_31109
  · exact hq s x (hx.2 s (Finset.mem_univ s)) hs
  · apply hq₀ x hx.1
    change AuxNs6910.aux_sym_42 x (cardDef_99 fun s => aux_sym_3115 M (f s)) = 0
    rw [cardDef_99, map_smul, map_mul]
    change _ • (_ * (AuxNs6910.aux_sym_343 fun s => aux_sym_3115 M (f s)).1 x) = 0
    rw [h_step_31109, mul_zero, smul_zero]

private theorem aux_ne_zero_lem_176 {M : ℕ} {c : ℝ} (hL : AuxNs805 g c M) :
    ∃ f : Frame g M, auxDef_10476 M f ≠ 0 := by
  obtain ⟨K, -, hK⟩ := matrix_complex_le_lem_22 g hL.aux_lem_7816
  obtain ⟨C, hC, h_step_23322⟩ := hK M hL.aux_sym_233 hL.aux_lem_2385
  obtain ⟨t, ht⟩ := complex_nonempty_lem (g := g)
  obtain ⟨Γ, hΓ⟩ := hL.aux_lem_20195 le_rfl (matrixComplexSumDef_14 t) ht
  have hpos := lt_of_lt_of_le (mul_pos hC (Real.exp_pos _)) (h_step_23322 _ hΓ)
  obtain ⟨f, hf⟩ : ∃ f, auxDef_8630 M (Γ.act (matrixComplexSumDef_14 t)) f ≠ 0 := by
    by_contra! H
    rw [show auxDef_8630 M (Γ.act (matrixComplexSumDef_14 t)) = 0 from funext H, norm_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨x, hx, hκ⟩ := eq_of_matrix_complex_lem_290 hΓ.1 1
  refine ⟨f, fun h0 => hf ?_⟩
  have h1 := aux_eq_lem_10688 M f x
  rw [h0, hκ, hx, one_pow, one_mul] at h1
  exact h1.symm

private theorem aux_ne_zero_lem_522 (h : auxDef_358) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M →
    4 ∣ M → ∃ f : Frame g M, auxDef_10476 M f ≠ 0 := by
  obtain ⟨c, M₀, hL⟩ := aux_le_lem_2818 h g
  exact ⟨M₀, fun M hM aux_sym_7333 h4 => aux_ne_zero_lem_176 (hL M hM aux_sym_7333 h4)⟩

theorem AuxNs5899.mvpoly_complex_ne_zero_lem_18 {M : ℕ} {c : ℝ} (hL : AuxNs805 g c M) :
    ∀ (N : AuxNs5899 g M) (y : aux_sym_765 g), y ∈ subalgebraComplexDef_4 g M →
      ∃ (δ : MvPolynomial (optionDef_95 g) ℂ) (K : ℕ), δ ≠ 0 ∧
        (∀ w₀, MvPolynomial.eval w₀ δ ≠ 0 → ∃ hf : (N.complexDef_6 y w₀).Finite, hf.toFinset.card = K) ∧
        (∀ j, DifferentiableOn ℂ (N.complexDef_328 y j) {w₀ | MvPolynomial.eval w₀ δ ≠ 0}) ∧
        ∀ j, ∃ (C : ℝ) (D : ℕ), ∀ w₀, MvPolynomial.eval w₀ δ ≠ 0 →
          ‖N.complexDef_328 y j w₀‖ ≤ C * (1 + ‖w₀‖) ^ D := by
  intro N y hy
  have halg : ∀ F ∈ subalgebraComplexDef_4 g M, IsAlgebraic (Algebra.adjoin ℂ (Set.range N.aux_sym_198)) F :=
    fun F hF => AuxNs5899.complex_mem_lem_51 hL N F hF
  obtain ⟨δ₀, hδ₀, h_step_1732⟩ := AuxNs5899.mvpoly_complex_ne_zero_lem_7 hL N
  obtain ⟨C, D, hCD⟩ := AuxNs5899.norm_le_lem_227 hL N y hy
  obtain ⟨f, hf⟩ := aux_ne_zero_lem_176 hL
  obtain ⟨aux_sym_7157, h_step_24328, h_step_43330⟩ := mvpoly_complex_ne_zero_lem_31 N halg f hf
  obtain ⟨P, hP0, h_step_33559, h_step_28935⟩ := mvpoly_poly_ne_zero_lem_17 N (halg y hy)
  obtain ⟨aux_sym_10135, hqd0, h_step_8192⟩ := aux_ne_zero_lem_855 N (halg _ (eval₂_mem N P.derivative hy)) h_step_28935
  have hδ : δ₀ * P.leadingCoeff * aux_sym_10135 * aux_sym_7157 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hδ₀ (Polynomial.leadingCoeff_ne_zero.2 hP0)) hqd0) h_step_24328
  have hUf : ∀ w₀ : optionDef_95 g → ℂ, MvPolynomial.eval w₀ (δ₀ * P.leadingCoeff * aux_sym_10135 * aux_sym_7157) ≠ 0 →
      MvPolynomial.eval w₀ δ₀ ≠ 0 ∧ MvPolynomial.eval w₀ P.leadingCoeff ≠ 0 ∧
        MvPolynomial.eval w₀ aux_sym_10135 ≠ 0 ∧ MvPolynomial.eval w₀ aux_sym_7157 ≠ 0 := by
    intro w₀ hw₀
    simp only [map_mul, mul_ne_zero_iff] at hw₀
    exact ⟨hw₀.1.1.1, hw₀.1.1.2, hw₀.1.2, hw₀.2⟩
  have h_step_20369 : ∀ w₀, N.complexDef_6 y w₀ = complexDef_339 (fun x i => (N.aux_sym_198 i).1 x) y.1 w₀ := fun w₀ =>
    Set.ext fun v => by simp only [AuxNs5899.complexDef_6, complexDef_339, Set.mem_ofPred_eq, funext_iff]
  have hU := mvpoly_eval_ne_zero_of_complex_lem_11 hδ
  obtain ⟨K, hK, hdiff⟩ := complex_deriv_eq_of_mvpoly_lem_2 (fun x i => (N.aux_sym_198 i).1 x) y.1
    (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const) hU.isPreconnected hU.nonempty P
    (fun x => by rw [← mvpoly_aeval_of_poly_lem_4 N P y x, h_step_33559]; rfl)
    (fun w₀ hw₀ h0 => (hUf w₀ hw₀).2.1 (by simpa [Polynomial.coeff_map] using congrArg (·.coeff P.natDegree) h0))
    (fun x hx => by rw [Polynomial.derivative_map, ← mvpoly_aeval_of_poly_lem_4 N P.derivative y x]; exact h_step_8192 x (hUf _ hx).2.2.1)
    (fun x hx => by
      obtain ⟨r, ψ, hr, h_step_32322, h_step_43690, hψ⟩ := AuxNs6910.complex_deriv_lt_lem_3 N.aux_sym_198 x (h_step_43330 x (hUf _ hx).2.2.2)
      refine ⟨r, hr, fun v => AuxNs6910.aux_sym_383 y (ψ v), fun v aux_sym_6589 =>
        (AuxNs6910.complex_deriv_lem_153 y (hψ v aux_sym_6589).1).comp_differentiableWithinAt v (h_step_32322 v aux_sym_6589), ?_, ?_⟩
      · change AuxNs6910.aux_sym_383 y (ψ fun i => (N.aux_sym_198 i).1 x) = y.1 x
        rw [h_step_43690]
        exact AuxNs6910.aux_eq_lem_12587 y x
      · intro u hu
        obtain ⟨hu', h_step_23711⟩ := hψ u hu
        exact ⟨⟨ψ u, hu'⟩, funext h_step_23711, (AuxNs6910.aux_eq_lem_12587 y ⟨ψ u, hu'⟩).symm⟩)
    (fun w₀ hw₀ s hs => by
      obtain ⟨x₀, φ, hφ, hF⟩ := h_step_1732 w₀ (hUf w₀ hw₀).1 s hs
      exact ⟨x₀, funext fun i => tendsto_nhds_unique (hF _ (aux_mem_lem_2437 N i))
        ((tendsto_pi_nhds.1 hs i).comp hφ.tendsto_atTop), φ, hφ, hF y hy⟩)
  have hfin : ∀ w₀, (complexDef_339 (fun x i => (N.aux_sym_198 i).1 x) y.1 w₀).Finite → (N.complexDef_6 y w₀).Finite :=
    fun w₀ hf => by rw [h_step_20369]; exact hf
  have htf : ∀ w₀ (h1 : (N.complexDef_6 y w₀).Finite) (hf : (complexDef_339 (fun x i => (N.aux_sym_198 i).1 x) y.1 w₀).Finite),
      h1.toFinset = hf.toFinset := fun w₀ h1 hf => Finset.ext fun v => by
    rw [Set.Finite.mem_toFinset, Set.Finite.mem_toFinset, h_step_20369]
  refine ⟨_, K, hδ, fun w₀ hw₀ => ?_, fun j => hdiff j _ fun w₁ _ hf => ?_, fun j => ?_⟩
  · obtain ⟨hf, hc⟩ := hK w₀ hw₀
    exact ⟨hfin w₀ hf, by rw [htf _ _ hf, hc]⟩
  · rw [AuxNs5899.complexDef_328, dite_eq_left (hfin w₁ hf), htf _ _ hf]
  · refine ⟨K.choose j * max C 0 ^ j, D * j, fun w₀ hw₀ => ?_⟩
    obtain ⟨hf, hc⟩ := hK w₀ hw₀
    rw [AuxNs5899.complexDef_328, dite_eq_left (hfin w₀ hf), htf _ _ hf]
    have hb : ∀ v ∈ hf.toFinset, ‖v‖ ≤ max C 0 * (1 + ‖w₀‖) ^ D := by
      intro v aux_sym_6589
      rw [Set.Finite.mem_toFinset] at aux_sym_6589
      obtain ⟨x, hx, rfl⟩ := aux_sym_6589
      calc ‖y.1 x‖ ≤ C * (1 + ‖fun i => (N.aux_sym_198 i).1 x‖) ^ D := hCD x
        _ ≤ max C 0 * (1 + ‖w₀‖) ^ D := by
          rw [show (fun i => (N.aux_sym_198 i).1 x) = w₀ from hx]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    calc _ ≤ (hf.toFinset.card.choose j : ℝ) * (max C 0 * (1 + ‖w₀‖) ^ D) ^ j := norm_card_le_of_complex_lem_28 _ j hb
      _ = _ := by rw [hc, mul_pow, ← pow_mul, mul_assoc]

theorem AuxNs5899.mvpoly_complex_ne_zero_lem_12 (h : auxDef_358) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M →
    4 ∣ M → ∀ (N : AuxNs5899 g M) (y : aux_sym_765 g), y ∈ subalgebraComplexDef_4 g M →
      ∃ (δ : MvPolynomial (optionDef_95 g) ℂ) (K : ℕ), δ ≠ 0 ∧
        (∀ w₀, MvPolynomial.eval w₀ δ ≠ 0 → ∃ hf : (N.complexDef_6 y w₀).Finite, hf.toFinset.card = K) ∧
        (∀ j, DifferentiableOn ℂ (N.complexDef_328 y j) {w₀ | MvPolynomial.eval w₀ δ ≠ 0}) ∧
        ∀ j, ∃ (C : ℝ) (D : ℕ), ∀ w₀, MvPolynomial.eval w₀ δ ≠ 0 →
          ‖N.complexDef_328 y j w₀‖ ≤ C * (1 + ‖w₀‖) ^ D := by
  obtain ⟨c, M₀, hL⟩ := aux_le_lem_2818 h g
  exact ⟨M₀, fun M hM aux_sym_7333 h4 => AuxNs5899.mvpoly_complex_ne_zero_lem_18 (hL M hM aux_sym_7333 h4)⟩

end aux_sym_5167.aux_sym_6953
