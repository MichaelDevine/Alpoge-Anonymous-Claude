import Proofs.CoreArithmetic.PolynomialRingsNs1682MatrixLinearEq

noncomputable section

namespace Arithmetic2.PolynomialRingsNs1682

open Arithmetic2.ArtinGaloisNs2112

namespace MatrixLinearAnalysisNs

open MvPolynomial Arithmetic2.V.SchemeSetting

section Analysis

variable {N : ℕ}

def matrix_eq_lem_36 (P : MvPolynomial (Fin N) ℂ) (y : Fin N → ℂ) : (Fin N → ℂ) →L[ℂ] ℂ :=
  ∑ l, eval y (pderiv l P) • ContinuousLinearMap.proj l

theorem deriv_sum_eq_of_mvpoly_poly_lem_58 (P : MvPolynomial (Fin N) ℂ) (y v : Fin N → ℂ) :
    matrix_eq_lem_36 P y v = ∑ l, eval y (pderiv l P) * v l := by
  simp [matrix_eq_lem_36]

theorem euclid_deriv_eq_of_mvpoly_poly_lem_8 (P : MvPolynomial (Fin N) ℂ) (y : Fin N → ℂ) :
    HasFDerivAt (fun y => eval y P) (matrix_eq_lem_36 P y) y := by
  induction P using MvPolynomial.induction_on
  next a =>
    have : matrix_eq_lem_36 (C a) y = 0 := ContinuousLinearMap.ext fun v => by simp [deriv_sum_eq_of_mvpoly_poly_lem_58]
    simpa [this] using hasFDerivAt_const a y
  next p q hp hq =>
    have : matrix_eq_lem_36 (p + q) y = matrix_eq_lem_36 p y + matrix_eq_lem_36 q y := ContinuousLinearMap.ext fun v => by
      simp [deriv_sum_eq_of_mvpoly_poly_lem_58, Finset.sum_add_distrib, add_mul]
    rw [this]
    exact (hp.add hq).congr_of_eventuallyEq (.of_forall fun x => by simp)
  next p k hp =>
    have : matrix_eq_lem_36 (p * X k) y = eval y p • ContinuousLinearMap.proj k + y k • matrix_eq_lem_36 p y :=
      ContinuousLinearMap.ext fun v => by
        have e : ∀ l, eval y (pderiv l (p * X k)) =
            (if k = l then eval y p else 0) + y k * eval y (pderiv l p) := by
          intro l
          rw [Derivation.leibniz, pderiv_X, Pi.single_apply]
          split_ifs <;> simp
        simp only [deriv_sum_eq_of_mvpoly_poly_lem_58, e, add_apply, smul_apply,
          ContinuousLinearMap.proj_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, ite_mul,
          zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum, mul_assoc]
    rw [this]
    exact (hp.mul (hasFDerivAt_apply k y)).congr_of_eventuallyEq (.of_forall fun x => by simp)

theorem euclid_eq_of_mvpoly_poly_lem_2 (P : MvPolynomial (Fin N) ℂ) :
    ContDiff ℂ 1 fun y : Fin N → ℂ => eval y P := by
  induction P using MvPolynomial.induction_on
  next a => simpa using contDiff_const
  next p q hp hq => simpa using hp.add hq
  next p k hp => simpa using hp.mul (contDiff_apply ℂ ℂ k)

theorem deriv_eq_of_diff_lem {m : ℕ} {Φ : (Fin N → ℂ) → Fin m → ℂ} {x : Fin N → ℂ}
    (h : DifferentiableAt ℂ Φ x) (v : Fin N → ℂ) (k : Fin m) :
    fderiv ℂ Φ x v k = fderiv ℂ (fun x => Φ x k) x v := by
  have := ((hasFDerivAt_apply k (Φ x)).comp x h.hasFDerivAt).fderiv
  change _ = fderiv ℂ ((fun f : Fin m → ℂ => f k) ∘ Φ) x v
  rw [this]
  rfl

theorem surj_prop_of_lin_indep_lem {m : ℕ} (f : (Fin N → ℂ) →L[ℂ] (Fin m → ℂ))
    (h : LinearIndependent ℂ fun k l => f (Pi.single l 1) k) : Function.Surjective f := by
  let A := LinearMap.toMatrix' (f : (Fin N → ℂ) →ₗ[ℂ] (Fin m → ℂ))
  have hA : A.rank = m := by
    rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card, Fintype.card_fin]
    convert h using 1
    ext k l
    simp [A, LinearMap.toMatrix'_apply]
  have : LinearMap.range (f : (Fin N → ℂ) →ₗ[ℂ] (Fin m → ℂ)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have e : (LinearMap.toMatrix' (f : (Fin N → ℂ) →ₗ[ℂ] (Fin m → ℂ))).mulVecLin =
        (f : (Fin N → ℂ) →ₗ[ℂ] (Fin m → ℂ)) := by
      rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
    have hA' := hA
    simp only [A, Matrix.rank] at hA'
    rw [e] at hA'
    rw [Module.finrank_fin_fun]
    exact hA'
  exact LinearMap.range_eq_top.1 this

end Analysis

section Values

variable {L K : Type} [Field L] [Field K] [Algebra L K]

def artin_galois_eq_lem_56 (X : ArtinGaloisNs80 L K) (b : Fin (X.M + 1)) (l : Fin (X.M + 1)) : K := X.x l / X.x b

theorem matrix_linear_eq_of_mvpoly_poly_lem_186 {m e : ℕ} {P : MvPolynomial (Fin m) L} (hP : P.IsHomogeneous e)
    (c : K) (f : Fin m → K) : aeval (fun l => c * f l) P = c ^ e * aeval f P := by
  rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have he := hP.degree_eq_sum_deg_support hd
  simp only [aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← he]
  ring

theorem deriv_sum_eq_of_mvpoly_poly_lem_2 {m : ℕ} (D : Derivation L K K) (f : Fin m → K) (P : MvPolynomial (Fin m) L) :
    D (aeval f P) = ∑ l, aeval f (pderiv l P) * D (f l) := by
  induction P using MvPolynomial.induction_on
  next a => simp [Derivation.map_algebraMap]
  next p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  next p k hp =>
    have e : ∀ l, aeval f (pderiv l (p * X k)) =
        (if k = l then aeval f p else 0) + f k * aeval f (pderiv l p) := by
      intro l
      rw [Derivation.leibniz, pderiv_X, Pi.single_apply]
      split_ifs <;> simp
    rw [map_mul, aeval_X, Derivation.leibniz, hp]
    simp only [e, smul_eq_mul, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum, mul_assoc]

variable {X : ArtinGaloisNs80 L K} {b : Fin (X.M + 1)} {y : Fin (X.M + 1) → L} {q : PrimeSpectrum (X.artin_galois_eq_lem_7100 b)}
  {ev : core_arithmetic_eq_lem_236 q →ₐ[L] L}

theorem matrix_linear_eq_lem_2912 (c : L) : HasValue X (algebraMap L K c) y c :=
  ⟨C c, 1, 0, isHomogeneous_C _ _, isHomogeneous_one _ _, by simp, by simp, by simp⟩

theorem mvpoly_poly_iff_lem_34 (hb : y b = 1) (l : Fin (X.M + 1)) : HasValue X (artin_galois_eq_lem_56 X b l) y (y l) :=
  ⟨MvPolynomial.X l, MvPolynomial.X b, 1, isHomogeneous_X _ _, isHomogeneous_X _ _, by simp [hb],
    by simp [artin_galois_eq_lem_56], by simp [hb]⟩

section PolynomialRingsNs1928

variable (matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ r v, HasValue X r y v ↔ ∃ h : r ∈ core_arithmetic_eq_lem_236 q, ev ⟨r, h⟩ = v)
include matrix_linear_eq_of_mvpoly_poly_lem_12

theorem matrix_linear_eq_lem_7738 {r : K} {v v' : L} (h1 : HasValue X r y v) (h2 : HasValue X r y v') : v = v' := by
  obtain ⟨_, e1⟩ := (matrix_linear_eq_of_mvpoly_poly_lem_12 r v).1 h1
  obtain ⟨_, e2⟩ := (matrix_linear_eq_of_mvpoly_poly_lem_12 r v').1 h2
  exact e1.symm.trans e2

theorem matrix_linear_prop_lem_538 {r s : K} {a c : L} (h1 : HasValue X r y a) (h2 : HasValue X s y c) :
    HasValue X (r + s) y (a + c) := by
  obtain ⟨m1, e1⟩ := (matrix_linear_eq_of_mvpoly_poly_lem_12 r a).1 h1
  obtain ⟨log_sum_prod_exists_lem, e2⟩ := (matrix_linear_eq_of_mvpoly_poly_lem_12 s c).1 h2
  exact (matrix_linear_eq_of_mvpoly_poly_lem_12 _ _).2 ⟨add_mem m1 log_sum_prod_exists_lem, by rw [← e1, ← e2, ← map_add]; rfl⟩

theorem matrix_linear_prop_lem_876 {r s : K} {a c : L} (h1 : HasValue X r y a) (h2 : HasValue X s y c) :
    HasValue X (r * s) y (a * c) := by
  obtain ⟨m1, e1⟩ := (matrix_linear_eq_of_mvpoly_poly_lem_12 r a).1 h1
  obtain ⟨log_sum_prod_exists_lem, e2⟩ := (matrix_linear_eq_of_mvpoly_poly_lem_12 s c).1 h2
  exact (matrix_linear_eq_of_mvpoly_poly_lem_12 _ _).2 ⟨mul_mem m1 log_sum_prod_exists_lem, by rw [← e1, ← e2, ← map_mul]; rfl⟩

theorem sum_mem_lem_632 {ι : Type} (s : Finset ι) (f : ι → K) (g : ι → L)
    (h : ∀ i ∈ s, HasValue X (f i) y (g i)) : HasValue X (∑ i ∈ s, f i) y (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using matrix_linear_eq_lem_2912 (X := X) (y := y) (0 : L)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact matrix_linear_prop_lem_538 matrix_linear_eq_of_mvpoly_poly_lem_12 (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

theorem matrix_linear_prop_of_mvpoly_poly_lem_498 (hb : y b = 1) (P : MvPolynomial (Fin (X.M + 1)) L) :
    HasValue X (aeval (artin_galois_eq_lem_56 X b) P) y (eval y P) := by
  induction P using MvPolynomial.induction_on
  next a => simpa using matrix_linear_eq_lem_2912 (X := X) (y := y) a
  next p q hp hq => simpa using matrix_linear_prop_lem_538 matrix_linear_eq_of_mvpoly_poly_lem_12 hp hq
  next p k hp => simpa using matrix_linear_prop_lem_876 matrix_linear_eq_of_mvpoly_poly_lem_12 hp (mvpoly_poly_iff_lem_34 hb k)

end PolynomialRingsNs1928

end Values

end MatrixLinearAnalysisNs

theorem MatrixLinearAnalysisNs : IsCoreArithmeticEqPred2824 := by
  intro equations implicit core_arithmetic_eq_lem_6184 val_fld_3032 K _ _ X n b y D z T matrix_linear_mem_lem_1702 h_step_hyp_4128 hy hyb h_sum_hyp_218 hz h_coeff_ne_zero_hyp_14 hT
  obtain ⟨s, r, G, hdim, hhom, h_mem_hyp_2430, hloc⟩ := equations K X n matrix_linear_mem_lem_1702 h_step_hyp_4128
  obtain ⟨μ, hind, h, hh, h_mem_hyp_2074⟩ := hloc y hy
  simp only [HasValue] at hz h_coeff_ne_zero_hyp_14 hT
  choose coeffDef_70 CombinatoricsGraphNs1094 CombinatoricsGraphNs186 complexAnalyticDef_58 h_step_hyp_8710 h_step_hyp_24646 h_step_hyp_28302 hzeq h_step_hyp_30824 using hz
  choose zmodPrimeDef_10 CoreArithmeticNs2920 HD coreArithmeticDef_430 h_le_hyp_5934 h_step_hyp_23864 h_step_hyp_4264 h_step_hyp_25818 h_ideal_eq_hyp_44 using h_coeff_ne_zero_hyp_14
  choose h_mem_hyp_2272 GT ComplexAnalyticNs108 eT h_step_hyp_14776 hHT h_step_hyp_54390 h_step_hyp_61742 h_step_hyp_43026 using hT
  let CoreArithmeticNs2152 : Set (Fin (X.M + 1) → ℂ) := {y' | MvPolynomial.eval y' h ≠ 0 ∧
    (∀ i, MvPolynomial.eval y' (CombinatoricsGraphNs186 i) ≠ 0) ∧ (∀ i l, MvPolynomial.eval y' (HD i l) ≠ 0) ∧
    ∀ t : T, MvPolynomial.eval y' (ComplexAnalyticNs108 t.1 t.2) ≠ 0}
  have h_prod_ne_zero_hyp_6 : IsOpen CoreArithmeticNs2152 := by
    have c := fun P : MvPolynomial (Fin (X.M + 1)) ℂ => MvPolynomial.continuous_eval P
    simp only [CoreArithmeticNs2152, Set.ofPred_and, Set.ofPred_forall]
    exact (isOpen_ne_fun (c h) continuous_const).inter
      ((isOpen_iInter_of_finite fun i => isOpen_ne_fun (c _) continuous_const).inter
      ((isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun l =>
        isOpen_ne_fun (c _) continuous_const).inter
      (isOpen_iInter_of_finite fun t => isOpen_ne_fun (c _) continuous_const)))
  have h_mem_hyp_2174 : y ∈ CoreArithmeticNs2152 := ⟨hh, h_step_hyp_28302, h_step_hyp_4264, fun t => h_step_hyp_54390 t.1 t.2⟩
  let Φ : Fin (r + 1) → (Fin (X.M + 1) → ℂ) → ℂ :=
    Fin.cons (fun y' => y' b - 1) fun a y' => MvPolynomial.eval y' (G (μ a))
  let F : (Fin (X.M + 1) → ℂ) → Fin (r + 1) → ℂ := fun y' k => Φ k y'
  let ζ : (Fin (X.M + 1) → ℂ) → Fin n → ℂ :=
    fun y' j => MvPolynomial.eval y' (CombinatoricsGraphNs1094 j) / MvPolynomial.eval y' (CombinatoricsGraphNs186 j)
  have hΦ : ∀ k y', HasFDerivAt (Φ k) ((Fin.cons (ContinuousLinearMap.proj b)
      (fun a => MatrixLinearAnalysisNs.matrix_eq_lem_36 (G (μ a)) y') :
        Fin (r + 1) → ((Fin (X.M + 1) → ℂ) →L[ℂ] ℂ)) k) y' := by
    intro k y'
    refine Fin.cases ?_ (fun a => ?_) k
    · simpa [Φ] using (hasFDerivAt_apply b y').sub_const 1
    · simpa [Φ] using MatrixLinearAnalysisNs.euclid_deriv_eq_of_mvpoly_poly_lem_8 (G (μ a)) y'
  have h_step_hyp_54124 : ContDiff ℂ 1 F := by
    refine contDiff_pi.2 fun k => ?_
    refine Fin.cases ?_ (fun a => ?_) k
    · simpa [F, Φ] using (contDiff_apply ℂ ℂ b).sub contDiff_const
    · simpa [F, Φ] using MatrixLinearAnalysisNs.euclid_eq_of_mvpoly_poly_lem_2 (G (μ a))
  have h_step_hyp_3044 : ContDiffOn ℂ 1 ζ CoreArithmeticNs2152 := contDiffOn_pi.2 fun j =>
    (MatrixLinearAnalysisNs.euclid_eq_of_mvpoly_poly_lem_2 (CombinatoricsGraphNs1094 j)).contDiffOn.div
      (MatrixLinearAnalysisNs.euclid_eq_of_mvpoly_poly_lem_2 (CombinatoricsGraphNs186 j)).contDiffOn fun y' hy' => hy'.2.1 j
  have hF0 : ∀ y', F y' = 0 ↔ y' b = 1 ∧ ∀ a, MvPolynomial.eval y' (G (μ a)) = 0 := by
    intro y'
    simp [F, Φ, funext_iff, Fin.forall_fin_succ, sub_eq_zero]
  have matrix_linear_exists_lem_288 : ∀ y' ∈ CoreArithmeticNs2152, F y' = 0 → IsArtinGaloisPropPred76 X y' := by
    intro y' hy' hF
    obtain ⟨hb', hG⟩ := (hF0 y').1 hF
    refine (h_mem_hyp_2430 y').2 ⟨fun h0 => by simp [h0] at hb', fun j => ?_⟩
    have hle : Ideal.span (Set.range fun a => G (μ a)) ≤ RingHom.ker (MvPolynomial.eval y') :=
      Ideal.span_le.2 (by rintro _ ⟨a, rfl⟩; exact hG a)
    have := (RingHom.mem_ker).1 (hle (h_mem_hyp_2074 j))
    rw [MvPolynomial.eval_mul] at this
    exact (mul_eq_zero.1 this).resolve_left hy'.1
  have key : ∀ y' ∈ CoreArithmeticNs2152, IsArtinGaloisPropPred76 X y' → y' b = 1 → ∀ i, ∃ v : Fin (X.M + 1) → ℂ,
      fderiv ℂ F y' v = 0 ∧ fderiv ℂ ζ y' v = Pi.single i 1 ∧
        ∀ l, HasValue X (D i (X.x l / X.x b)) y' (v l) := by
    intro y' hy' h_step_hyp_36812 hb' i
    obtain ⟨q, ev, -, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := core_arithmetic_eq_lem_6184 ℂ K X y' b h_step_hyp_36812 (by rw [hb']; exact one_ne_zero)
    have hx : X.x = fun l => X.x b * MatrixLinearAnalysisNs.artin_galois_eq_lem_56 X b l :=
      funext fun l => (mul_div_cancel₀ _ (X.x_ne b)).symm
    have nat_deg_eq_of_mvpoly_poly_lem_12 : ∀ (P : MvPolynomial (Fin (X.M + 1)) ℂ) e, P.IsHomogeneous e →
        MvPolynomial.aeval X.x P =
          X.x b ^ e * MvPolynomial.aeval (MatrixLinearAnalysisNs.artin_galois_eq_lem_56 X b) P := by
      intro P e hP
      conv_lhs => rw [hx]
      exact MatrixLinearAnalysisNs.matrix_linear_eq_of_mvpoly_poly_lem_186 hP _ _
    let v : Fin (X.M + 1) → ℂ := fun l =>
      MvPolynomial.eval y' (CoreArithmeticNs2920 i l) / MvPolynomial.eval y' (HD i l)
    have core_arithmetic_eq_lem_15176 : ∀ l, HasValue X (D i (MatrixLinearAnalysisNs.artin_galois_eq_lem_56 X b l)) y' (v l) := fun l =>
      ⟨CoreArithmeticNs2920 i l, HD i l, coreArithmeticDef_430 i l, h_le_hyp_5934 i l, h_step_hyp_23864 i l, by simpa using hy'.2.2.1 i l, h_step_hyp_25818 i l,
        by simp [v]⟩
    have matrix_linear_eq_of_mvpoly_poly_lem_444 := MatrixLinearAnalysisNs.matrix_linear_prop_of_mvpoly_poly_lem_498 matrix_linear_eq_of_mvpoly_poly_lem_12 hb'
    have hchain : ∀ P, HasValue X (D i (MvPolynomial.aeval (MatrixLinearAnalysisNs.artin_galois_eq_lem_56 X b) P)) y'
        (∑ l, MvPolynomial.eval y' (MvPolynomial.pderiv l P) * v l) := fun P => by
      rw [MatrixLinearAnalysisNs.deriv_sum_eq_of_mvpoly_poly_lem_2]
      exact MatrixLinearAnalysisNs.sum_mem_lem_632 matrix_linear_eq_of_mvpoly_poly_lem_12 _ _ _ fun l _ =>
        MatrixLinearAnalysisNs.matrix_linear_prop_lem_876 matrix_linear_eq_of_mvpoly_poly_lem_12 (matrix_linear_eq_of_mvpoly_poly_lem_444 _) (core_arithmetic_eq_lem_15176 l)
    have witt_subspace_eq_zero_lem_174 : HasValue X (0 : K) y' 0 := by
      simpa using MatrixLinearAnalysisNs.matrix_linear_eq_lem_2912 (X := X) (y := y') (0 : ℂ)
    have ha : ∀ a, ∑ l, MvPolynomial.eval y' (MvPolynomial.pderiv l (G (μ a))) * v l = 0 := by
      intro a
      obtain ⟨e, he⟩ := hhom (μ a)
      have h0 : MvPolynomial.aeval X.x (G (μ a)) = 0 :=
        (val_fld_3032 K X).1 _ e he fun y'' h_step_hyp_26576 => by
        simpa using ((h_mem_hyp_2430 y'').1 h_step_hyp_26576).2 (μ a)
      have h1 : MvPolynomial.aeval (MatrixLinearAnalysisNs.artin_galois_eq_lem_56 X b) (G (μ a)) = 0 := by
        rw [nat_deg_eq_of_mvpoly_poly_lem_12 _ e he] at h0
        exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ (X.x_ne b))
      have := hchain (G (μ a))
      rw [h1, map_zero] at this
      exact MatrixLinearAnalysisNs.matrix_linear_eq_lem_7738 matrix_linear_eq_of_mvpoly_poly_lem_12 this witt_subspace_eq_zero_lem_174
    have hvb : v b = 0 := by
      have : MatrixLinearAnalysisNs.artin_galois_eq_lem_56 X b b = 1 := div_self (X.x_ne b)
      have h2 := core_arithmetic_eq_lem_15176 b
      rw [this, Derivation.map_one_eq_zero] at h2
      exact MatrixLinearAnalysisNs.matrix_linear_eq_lem_7738 matrix_linear_eq_of_mvpoly_poly_lem_12 h2 witt_subspace_eq_zero_lem_174
    have hc : ∀ j, (if i = j then 1 else 0) * MvPolynomial.eval y' (CombinatoricsGraphNs186 j) +
        ζ y' j * ∑ l, MvPolynomial.eval y' (MvPolynomial.pderiv l (CombinatoricsGraphNs186 j)) * v l =
          ∑ l, MvPolynomial.eval y' (MvPolynomial.pderiv l (CombinatoricsGraphNs1094 j)) * v l := by
      intro j
      have witt_subspace_prop_lem_538 : HasValue X (z j) y' (ζ y' j) :=
        ⟨CombinatoricsGraphNs1094 j, CombinatoricsGraphNs186 j, complexAnalyticDef_58 j, h_step_hyp_8710 j, h_step_hyp_24646 j, by simpa using hy'.2.1 j, hzeq j, by simp [ζ]⟩
      have h_step_hyp_39146 : MvPolynomial.aeval (MatrixLinearAnalysisNs.artin_galois_eq_lem_56 X b) (CombinatoricsGraphNs186 j) ≠ 0 := fun h0 =>
        hy'.2.1 j (MatrixLinearAnalysisNs.matrix_linear_eq_lem_7738 matrix_linear_eq_of_mvpoly_poly_lem_12 (matrix_linear_eq_of_mvpoly_poly_lem_444 (CombinatoricsGraphNs186 j)) (h0 ▸ witt_subspace_eq_zero_lem_174))
      have heq : z j * MvPolynomial.aeval (MatrixLinearAnalysisNs.artin_galois_eq_lem_56 X b) (CombinatoricsGraphNs186 j) =
          MvPolynomial.aeval (MatrixLinearAnalysisNs.artin_galois_eq_lem_56 X b) (CombinatoricsGraphNs1094 j) := by
        rw [hzeq j, nat_deg_eq_of_mvpoly_poly_lem_12 _ _ (h_step_hyp_8710 j), nat_deg_eq_of_mvpoly_poly_lem_12 _ _ (h_step_hyp_24646 j),
          mul_div_mul_left _ _ (pow_ne_zero _ (X.x_ne b)), div_mul_cancel₀ _ h_step_hyp_39146]
      have hδ : HasValue X (D i (z j)) y' (if i = j then 1 else 0) := by
        rw [h_sum_hyp_218.1 i j]
        split_ifs
        · simpa using MatrixLinearAnalysisNs.matrix_linear_eq_lem_2912 (X := X) (y := y') (1 : ℂ)
        · exact witt_subspace_eq_zero_lem_174
      have hL := MatrixLinearAnalysisNs.matrix_linear_prop_lem_538 matrix_linear_eq_of_mvpoly_poly_lem_12 (MatrixLinearAnalysisNs.matrix_linear_prop_lem_876 matrix_linear_eq_of_mvpoly_poly_lem_12 witt_subspace_prop_lem_538 (hchain (CombinatoricsGraphNs186 j)))
        (MatrixLinearAnalysisNs.matrix_linear_prop_lem_876 matrix_linear_eq_of_mvpoly_poly_lem_12 (matrix_linear_eq_of_mvpoly_poly_lem_444 (CombinatoricsGraphNs186 j)) hδ)
      have hD := congrArg (D i) heq
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hD
      rw [hD] at hL
      have := MatrixLinearAnalysisNs.matrix_linear_eq_lem_7738 matrix_linear_eq_of_mvpoly_poly_lem_12 hL (hchain (CombinatoricsGraphNs1094 j))
      linear_combination this
    refine ⟨v, ?_, ?_, core_arithmetic_eq_lem_15176⟩
    · have h_step_hyp_9058 : DifferentiableAt ℂ F y' := h_step_hyp_54124.differentiable one_ne_zero y'
      funext k
      rw [MatrixLinearAnalysisNs.deriv_eq_of_diff_lem h_step_hyp_9058]
      refine Fin.cases ?_ (fun a => ?_) k
      · show fderiv ℂ (Φ 0) y' v = 0
        rw [(hΦ 0 y').fderiv]
        simpa using hvb
      · show fderiv ℂ (Φ a.succ) y' v = 0
        rw [(hΦ _ y').fderiv]
        simpa [MatrixLinearAnalysisNs.deriv_sum_eq_of_mvpoly_poly_lem_58] using ha a
    · have h_diff_hyp_8 : DifferentiableAt ℂ ζ y' :=
        (h_step_hyp_3044.differentiableOn one_ne_zero).differentiableAt (h_prod_ne_zero_hyp_6.mem_nhds hy')
      funext j
      rw [MatrixLinearAnalysisNs.deriv_eq_of_diff_lem h_diff_hyp_8]
      have hd : HasFDerivAt (fun x => ζ x j) (fderiv ℂ (fun x => ζ x j) y') y' :=
        (differentiableAt_pi.1 h_diff_hyp_8 j).hasFDerivAt
      have h1 := hd.mul (MatrixLinearAnalysisNs.euclid_deriv_eq_of_mvpoly_poly_lem_8 (CombinatoricsGraphNs186 j) y')
      have h2 : HasFDerivAt (fun x => MvPolynomial.eval x (CombinatoricsGraphNs1094 j))
          (ζ y' j • MatrixLinearAnalysisNs.matrix_eq_lem_36 (CombinatoricsGraphNs186 j) y' +
            MvPolynomial.eval y' (CombinatoricsGraphNs186 j) • fderiv ℂ (fun x => ζ x j) y') y' := by
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [h_prod_ne_zero_hyp_6.mem_nhds hy'] with x hx
        exact (div_mul_cancel₀ _ (hx.2.1 j)).symm
      have h3 := congrArg (· v) (h2.unique (MatrixLinearAnalysisNs.euclid_deriv_eq_of_mvpoly_poly_lem_8 (CombinatoricsGraphNs1094 j) y'))
      simp only [add_apply, smul_apply, smul_eq_mul,
        MatrixLinearAnalysisNs.deriv_sum_eq_of_mvpoly_poly_lem_58] at h3
      have h4 := hc j
      have hH := hy'.2.1 j
      have h5 : MvPolynomial.eval y' (CombinatoricsGraphNs186 j) *
          (fderiv ℂ (fun x => ζ x j) y' v - if i = j then 1 else 0) = 0 := by
        linear_combination h3 - h4
      rcases mul_eq_zero.1 h5 with h0 | h0
      · exact absurd h0 hH
      rw [sub_eq_zero] at h0
      rw [h0, Pi.single_apply]
      simp [eq_comm]
  have hsurj : Function.Surjective (fderiv ℂ F y) := by
    apply MatrixLinearAnalysisNs.surj_prop_of_lin_indep_lem
    have hrows : (fun k l => fderiv ℂ F y (Pi.single l 1) k) =
        Fin.cons (fun l => (Pi.single l (1 : ℂ) : Fin (X.M + 1) → ℂ) b)
          (fun a l => MvPolynomial.eval y (MvPolynomial.pderiv l (G (μ a)))) := by
      funext k l
      rw [MatrixLinearAnalysisNs.deriv_eq_of_diff_lem (h_step_hyp_54124.differentiable one_ne_zero y)]
      refine Fin.cases ?_ (fun a => ?_) k
      · show fderiv ℂ (Φ 0) y _ = _
        rw [(hΦ 0 y).fderiv]
        simp
      · show fderiv ℂ (Φ a.succ) y _ = _
        rw [(hΦ _ y).fderiv]
        simp [MatrixLinearAnalysisNs.deriv_sum_eq_of_mvpoly_poly_lem_58, Pi.single_apply]
    rw [hrows, linearIndependent_finCons]
    refine ⟨hind, fun hmem => ?_⟩
    have hE : ∀ u ∈ Submodule.span ℂ
        (Set.range fun a l => MvPolynomial.eval y (MvPolynomial.pderiv l (G (μ a)))),
        ∑ l, u l * y l = 0 := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨a, rfl⟩ := hu
        obtain ⟨e, he⟩ := hhom (μ a)
        have := congrArg (MvPolynomial.eval y) he.sum_X_mul_pderiv
        simpa [map_sum, mul_comm, ((h_mem_hyp_2430 y).1 hy).2 (μ a)] using this
      | zero => simp
      | add u w _ _ hu hw => simp [add_mul, Finset.sum_add_distrib, hu, hw]
      | smul c u _ hu => simp [mul_assoc, ← Finset.mul_sum, hu]
    have := hE _ hmem
    simp [Pi.single_apply, hyb] at this
  obtain ⟨U, W, ψ, hU, hW, h_step_hyp_4652, h_step_hyp_52146, hψ, h_eq_hyp_158, h_step_hyp_2004⟩ :=
    implicit (X.M + 1) (r + 1) n F ζ y CoreArithmeticNs2152 (by omega) h_prod_ne_zero_hyp_6 h_mem_hyp_2174 h_step_hyp_54124.contDiffOn h_step_hyp_3044 hsurj
      (fun i => let ⟨v, h1, h2, _⟩ := key y h_mem_hyp_2174 hy hyb i; ⟨v, h1, h2⟩)
  have point : ∀ w ∈ U, IsArtinGaloisPropPred76 X (ψ w) ∧ ψ w b = 1 ∧ ψ w ∈ W := fun w hw =>
    ⟨matrix_linear_exists_lem_288 _ (h_step_hyp_52146 (h_step_hyp_2004 w hw).1) (h_step_hyp_2004 w hw).2.1, ((hF0 _).1 (h_step_hyp_2004 w hw).2.1).1, (h_step_hyp_2004 w hw).1⟩
  refine ⟨U, W, ψ, ⟨h_sum_hyp_218, ⟨hU, hW⟩, hψ, point, ?_, ?_, ?_, ?_⟩, h_step_hyp_4652, ?_⟩
  · intro y' h_step_hyp_12232 h_step_hyp_36812 hb'
    exact h_eq_hyp_158 y' h_step_hyp_12232 ((hF0 y').2 ⟨hb', fun a => ((h_mem_hyp_2430 y').1 h_step_hyp_36812).2 _⟩)
  · intro C h_log_le_hyp_870 hC
    have h_closed_hyp_32 : {w ∈ U | ψ w ∈ C} = ζ '' (C ∩ {y' | F y' = 0}) := by
      ext w
      constructor
      · rintro ⟨h_mem_hyp_2694, h_step_hyp_59352⟩
        exact ⟨ψ w, ⟨h_step_hyp_59352, (h_step_hyp_2004 w h_mem_hyp_2694).2.1⟩, (h_step_hyp_2004 w h_mem_hyp_2694).2.2.1⟩
      · rintro ⟨y', ⟨h_mem_hyp_2044, hF⟩, rfl⟩
        obtain ⟨w, hw, rfl⟩ := h_eq_hyp_158 y' (h_log_le_hyp_870 h_mem_hyp_2044) hF
        rw [(h_step_hyp_2004 w hw).2.2.1]
        exact ⟨hw, h_mem_hyp_2044⟩
    rw [h_closed_hyp_32]
    exact (hC.inter_right (isClosed_eq h_step_hyp_54124.continuous continuous_const)).image_of_continuousOn
      (h_step_hyp_3044.continuousOn.mono fun y' hy' => h_step_hyp_52146 (h_log_le_hyp_870 hy'.1))
  · intro w hw i
    have h1 := congrFun (h_step_hyp_2004 w hw).2.2.1 i
    exact ⟨CombinatoricsGraphNs1094 i, CombinatoricsGraphNs186 i, complexAnalyticDef_58 i, h_step_hyp_8710 i, h_step_hyp_24646 i, by simpa using (h_step_hyp_52146 (h_step_hyp_2004 w hw).1).2.1 i, hzeq i,
      by rw [← h1]; simp [ζ]⟩
  · intro w hw i l
    obtain ⟨v, h_step_hyp_38258, h_step_hyp_42392, core_arithmetic_eq_lem_15176⟩ := key (ψ w) (h_step_hyp_52146 (h_step_hyp_2004 w hw).1) (point w hw).1 (point w hw).2.1 i
    rw [(h_step_hyp_2004 w hw).2.2.2 (Pi.single i 1) v h_step_hyp_38258 h_step_hyp_42392]
    exact core_arithmetic_eq_lem_15176 l
  · intro t ht w hw
    exact ⟨_, GT t ht, ComplexAnalyticNs108 t ht, eT t ht, h_step_hyp_14776 t ht, hHT t ht,
      by simpa using (h_step_hyp_52146 (h_step_hyp_2004 w hw).1).2.2.2 ⟨t, ht⟩, h_step_hyp_61742 t ht, rfl⟩

end Arithmetic2.PolynomialRingsNs1682
