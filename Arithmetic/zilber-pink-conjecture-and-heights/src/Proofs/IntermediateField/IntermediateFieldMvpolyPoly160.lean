import Mathlib
import Proofs.MvPolynomial.MvpolyPolyMatrix21

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_3199.aux_sym_7646
open Filter Topology MvPolynomial

variable {n : ℕ} (K : Subfield ℂ) (a : Fin n → ℂ)

abbrev aux_sym_2504 (n : ℕ) (K : Subfield ℂ) := FractionRing (MvPolynomial (Fin n) K)

def aux_sym_2110 (p : MvPolynomial (Fin n) K) (w : Fin n → ℂ) : ℂ := eval₂ K.subtype (fun i => a i + w i) p

def mvpolyRingHomComplexDef_7 (w : Fin n → ℂ) : MvPolynomial (Fin n) K →+* ℂ := eval₂Hom K.subtype (fun i => a i + w i)

theorem eq_of_mvpoly_complex_lem_31 (w : Fin n → ℂ) (p : MvPolynomial (Fin n) K) : mvpolyRingHomComplexDef_7 K a w p = aux_sym_2110 K a p w := rfl

theorem aeval_eq_of_mvpoly_lem_145 (p : MvPolynomial (Fin n) K) : aux_sym_2110 K a p 0 = aeval a p := by
  show eval₂ K.subtype (fun i => a i + 0) p = eval₂ (algebraMap K ℂ) a p
  simp only [add_zero]; rfl

theorem continuous_of_mvpoly_lem_3 (p : MvPolynomial (Fin n) K) : Continuous (aux_sym_2110 K a p) := by
  have e : aux_sym_2110 K a p = (fun v => eval v (map K.subtype p)) ∘ (fun w => a + w) := by
    funext w; simp only [Function.comp, eval_map]; rfl
  rw [e]; exact (continuous_eval _).comp (continuous_const.add continuous_id)

theorem complex_analytic_of_mvpoly_lem_21 (p : MvPolynomial (Fin n) K) (w : Fin n → ℂ) : AnalyticAt ℂ (aux_sym_2110 K a p) w := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have e : aux_sym_2110 K a (C c) = fun _ => (c : ℂ) := funext fun w => by simp [aux_sym_2110]
    rw [e]; exact analyticAt_const
  | add p q hp hq =>
    have e : aux_sym_2110 K a (p + q) = fun w => aux_sym_2110 K a p w + aux_sym_2110 K a q w := funext fun w => by simp [aux_sym_2110]
    rw [e]; exact hp.add hq
  | mul_X p i hp =>
    have e : aux_sym_2110 K a (p * X i) = fun w => aux_sym_2110 K a p w * (a i + w i) := funext fun w => by simp [aux_sym_2110]
    rw [e]
    exact hp.mul (analyticAt_const.add ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt w))

def aux_sym_1812 : MvPolynomial (Fin n) K →+* Germ (𝓝 (0 : Fin n → ℂ)) ℂ :=
  (Germ.coeRingHom _).comp (Pi.ringHom fun w => mvpolyRingHomComplexDef_7 K a w)

theorem complex_nhds_eq_of_mvpoly_lem (p : MvPolynomial (Fin n) K) : aux_sym_1812 K a p = ((aux_sym_2110 K a p : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) := rfl

variable {K a}

theorem ne_zero_of_mvpoly_lem_9 (hind : AlgebraicIndependent K a) {p : MvPolynomial (Fin n) K} (hp : p ≠ 0) : aux_sym_2110 K a p 0 ≠ 0 := by
  rw [aeval_eq_of_mvpoly_lem_145]; intro h; exact hp (hind (by rw [h, map_zero]))

theorem of_mvpoly_lem_271 (hind : AlgebraicIndependent K a) {p : MvPolynomial (Fin n) K} (hp : p ≠ 0) : IsUnit (aux_sym_1812 K a p) := by
  have aux_sym_398 : ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), aux_sym_2110 K a p w ≠ 0 := (continuous_of_mvpoly_lem_3 K a p).continuousAt.eventually_ne (ne_zero_of_mvpoly_lem_9 hind hp)
  refine isUnit_iff_exists_inv.2 ⟨((fun w => (aux_sym_2110 K a p w)⁻¹ : (Fin n → ℂ) → ℂ) : Germ _ ℂ), ?_⟩
  rw [complex_nhds_eq_of_mvpoly_lem, ← Germ.coe_mul, ← Germ.coe_one, Germ.coe_eq]
  filter_upwards [aux_sym_398] with w hw
  simp [hw]

def spec (hind : AlgebraicIndependent K a) : aux_sym_2504 n K →+* Germ (𝓝 (0 : Fin n → ℂ)) ℂ :=
  IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin n) K)) (g := aux_sym_1812 K a)
    fun y => of_mvpoly_lem_271 hind (nonZeroDivisors.ne_zero y.2)

theorem alg_hom_eq_of_mvpoly_lem_8 (hind : AlgebraicIndependent K a) (p : MvPolynomial (Fin n) K) :
    spec hind (algebraMap _ _ p) = aux_sym_1812 K a p := IsLocalization.lift_eq _ _

def aux_sym_18 (hind : AlgebraicIndependent K a) : aux_sym_2504 n K →+* ℂ :=
  (IntermediateField.val _).toRingHom.comp hind.aevalEquivField.toRingEquiv.toRingHom

theorem alg_hom_aeval_eq_of_mvpoly_lem_12 (hind : AlgebraicIndependent K a) (p : MvPolynomial (Fin n) K) :
    aux_sym_18 hind (algebraMap _ _ p) = aeval a p := hind.aevalEquivField_algebraMap_apply_coe p

theorem rep (hind : AlgebraicIndependent K a) (t : aux_sym_2504 n K) :
    ∃ f : (Fin n → ℂ) → ℂ, AnalyticAt ℂ f 0 ∧ f 0 = aux_sym_18 hind t ∧ spec hind t = ↑f := by
  obtain ⟨⟨p, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (MvPolynomial (Fin n) K)) t
  have hs : (s : MvPolynomial (Fin n) K) ≠ 0 := nonZeroDivisors.ne_zero s.2
  have h0 := ne_zero_of_mvpoly_lem_9 hind hs
  have aux_sym_398 := (continuous_of_mvpoly_lem_3 K a s).continuousAt.eventually_ne h0
  have key := IsLocalization.mk'_spec (aux_sym_2504 n K) p s
  refine ⟨fun w => aux_sym_2110 K a p w / aux_sym_2110 K a s w, (complex_analytic_of_mvpoly_lem_21 K a p 0).div (complex_analytic_of_mvpoly_lem_21 K a s 0) h0, ?_, ?_⟩
  · have h1 := congrArg (aux_sym_18 hind) key
    rw [map_mul, alg_hom_aeval_eq_of_mvpoly_lem_12, alg_hom_aeval_eq_of_mvpoly_lem_12] at h1
    show aux_sym_2110 K a p 0 / aux_sym_2110 K a s 0 = _
    rw [aeval_eq_of_mvpoly_lem_145] at h0 ⊢; rw [aeval_eq_of_mvpoly_lem_145]
    exact (eq_div_of_mul_eq h0 h1).symm
  · have h1 := congrArg (spec hind) key
    rw [map_mul, alg_hom_eq_of_mvpoly_lem_8, alg_hom_eq_of_mvpoly_lem_8] at h1
    have h2 : ((fun w => aux_sym_2110 K a p w / aux_sym_2110 K a s w : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) * aux_sym_1812 K a s = aux_sym_1812 K a p := by
      rw [complex_nhds_eq_of_mvpoly_lem, complex_nhds_eq_of_mvpoly_lem, ← Germ.coe_mul, Germ.coe_eq]
      filter_upwards [aux_sym_398] with w hw
      simp [hw]
    exact (of_mvpoly_lem_271 hind hs).mul_left_inj.1 (h1.trans h2.symm)

theorem aux_eq_lem_10155 (hind : AlgebraicIndependent K a) :
    (spec hind).comp (algebraMap (MvPolynomial (Fin n) K) (aux_sym_2504 n K)) = aux_sym_1812 K a := IsLocalization.lift_comp _

variable (K a) in
def aux_sym_6296 (y : (Fin n → ℂ) → ℂ) : Polynomial (MvPolynomial (Fin n) K) →+* Germ (𝓝 (0 : Fin n → ℂ)) ℂ :=
  (Germ.coeRingHom _).comp (Pi.ringHom fun w => (Polynomial.evalRingHom (y w)).comp (Polynomial.mapRingHom (mvpolyRingHomComplexDef_7 K a w)))

theorem poly_ring_hom_eq_lem_3 (y : (Fin n → ℂ) → ℂ) :
    Polynomial.eval₂RingHom (aux_sym_1812 K a) (y : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = aux_sym_6296 K a y := by
  refine Polynomial.ringHom_ext (fun c => ?_) ?_
  · rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    show ((fun w => mvpolyRingHomComplexDef_7 K a w c : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) =
      ((fun w => Polynomial.eval (y w) (Polynomial.map (mvpolyRingHomComplexDef_7 K a w) (Polynomial.C c)) : (Fin n → ℂ) → ℂ) : Germ _ ℂ)
    rw [Germ.coe_eq]
    exact Filter.Eventually.of_forall fun w => by simp
  · rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    show ((y : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) =
      ((fun w => Polynomial.eval (y w) (Polynomial.map (mvpolyRingHomComplexDef_7 K a w) Polynomial.X) : (Fin n → ℂ) → ℂ) : Germ _ ℂ)
    rw [Germ.coe_eq]
    exact Filter.Eventually.of_forall fun w => by simp

theorem mvpoly_complex_eq_zero_of_poly_lem_5 (aux_sym_9176 : aux_sym_9078.aux_sym_5475.AuxNs195) {κ : Type} [Fintype κ] (x : κ → ℂ) (j : Fin n → κ) (ha : ∀ i, x (j i) = a i)
    (hind : AlgebraicIndependent K a)
    (halg : ∀ k, ∃ P : Polynomial (aux_sym_2504 n K), P ≠ 0 ∧ P.eval₂ (aux_sym_18 hind) (x k) = 0) :
    ∃ Y : (Fin n → ℂ) → κ → ℂ, (∀ k, AnalyticAt ℂ (fun w => Y w k) 0) ∧ Y 0 = x ∧
      (∀ i, ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), Y w (j i) = x (j i) + w i) ∧
      ∀ P : MvPolynomial κ K, eval₂ K.subtype x P = 0 →
        ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), eval₂ K.subtype (Y w) P = 0 := by
  classical
  letI : Algebra (aux_sym_2504 n K) ℂ := (aux_sym_18 hind).toAlgebra
  have h_step_51945 : algebraMap (aux_sym_2504 n K) ℂ = aux_sym_18 hind := rfl
  haveI : CharZero (aux_sym_2504 n K) := RingHom.charZero (aux_sym_18 hind)
  have hint : ∀ k, IsIntegral (aux_sym_2504 n K) (x k) := fun k => by
    obtain ⟨P, hP, h⟩ := halg k
    exact IsAlgebraic.isIntegral (show IsAlgebraic (aux_sym_2504 n K) (x k) from ⟨P, hP, by rw [Polynomial.aeval_def]; exact h⟩)
  set E := IntermediateField.adjoin (aux_sym_2504 n K) (Set.range x) with hE
  haveI : FiniteDimensional (aux_sym_2504 n K) E :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨k, rfl⟩; exact hint k)
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (aux_sym_2504 n K) E
  set α' : ℂ := (α : ℂ) with hα'
  have h_step_1497 : IsIntegral (aux_sym_2504 n K) α := IsIntegral.of_finite (aux_sym_2504 n K) α
  have h_step_12877 : IsIntegral (aux_sym_2504 n K) α' := h_step_1497.map (IntermediateField.val E)
  have hR : ∀ k, ∃ aux_sym_9784 : Polynomial (aux_sym_2504 n K), Polynomial.aeval α' aux_sym_9784 = x k := by
    intro k
    have hk : (⟨x k, IntermediateField.subset_adjoin _ _ ⟨k, rfl⟩⟩ : E) ∈
        IntermediateField.adjoin (aux_sym_2504 n K) ({α} : Set E) := by rw [hα]; trivial
    rw [← IntermediateField.mem_toSubalgebra, IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      h_step_1497.isAlgebraic, Algebra.adjoin_singleton_eq_range_aeval] at hk
    obtain ⟨aux_sym_9784, h_step_52766⟩ := hk
    refine ⟨aux_sym_9784, ?_⟩
    have h2 := congrArg (fun z : E => (z : ℂ)) h_step_52766
    simp only at h2
    rw [← h2]
    exact Polynomial.aeval_algHom_apply (IntermediateField.val E) α aux_sym_9784
  choose R hR using hR
  set m := minpoly (aux_sym_2504 n K) α' with hm
  have hsep : m.Separable := (minpoly.irreducible h_step_12877).separable
  have h_step_8534 : Polynomial.aeval α' m = 0 := minpoly.aeval _ _
  have hdm : Polynomial.aeval α' (Polynomial.derivative m) ≠ 0 := hsep.aeval_derivative_ne_zero h_step_8534
  obtain ⟨b, h_step_43635, aux_sym_4348⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors (MvPolynomial (Fin n) K)) m
  set aux_sym_6506 := IsLocalization.integerNormalization (nonZeroDivisors (MvPolynomial (Fin n) K)) m with h_step_53201
  have aux_sym_989 : b ≠ 0 := nonZeroDivisors.ne_zero h_step_43635
  have h_step_30018 : aux_sym_6506.map (algebraMap _ (aux_sym_2504 n K)) = Polynomial.C (algebraMap _ (aux_sym_2504 n K) b) * m := by
    rw [aux_sym_4348, ← algebraMap_smul (aux_sym_2504 n K) b m, Polynomial.smul_eq_C_mul]
  let sh : MvPolynomial (Fin n) K →+* MvPolynomial (Fin n) ℂ :=
    eval₂Hom (MvPolynomial.C.comp K.subtype) fun i => MvPolynomial.C (a i) + MvPolynomial.X i
  have h_step_45126 : ∀ w, (MvPolynomial.eval w).comp sh = mvpolyRingHomComplexDef_7 K a w := by
    intro w
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · simp [sh, mvpolyRingHomComplexDef_7]
    · simp [sh, mvpolyRingHomComplexDef_7]
  set mt := aux_sym_6506.map sh with hmt
  have aux_sym_398 : ∀ w y, aux_sym_9078.aux_sym_5475.aux_sym_7206 mt w y = (aux_sym_6506.map (mvpolyRingHomComplexDef_7 K a w)).eval y := by
    intro w y; simp only [aux_sym_9078.aux_sym_5475.aux_sym_7206, hmt, Polynomial.map_map, h_step_45126]
  have h_step_44196 : mvpolyRingHomComplexDef_7 K a 0 = (aux_sym_18 hind).comp (algebraMap (MvPolynomial (Fin n) K) (aux_sym_2504 n K)) := by
    refine RingHom.ext fun p => ?_
    rw [eq_of_mvpoly_complex_lem_31, aeval_eq_of_mvpoly_lem_145, RingHom.comp_apply, alg_hom_aeval_eq_of_mvpoly_lem_12]
  have h_step_36033 : aux_sym_6506.map (mvpolyRingHomComplexDef_7 K a 0) = Polynomial.C (aux_sym_18 hind (algebraMap _ _ b)) * m.map (aux_sym_18 hind) := by
    rw [h_step_44196, ← Polynomial.map_map, h_step_30018, Polynomial.map_mul, Polynomial.map_C]
  have h_step_13379 : aux_sym_18 hind (algebraMap _ (aux_sym_2504 n K) b) ≠ 0 := by
    rw [alg_hom_aeval_eq_of_mvpoly_lem_12]; intro h; exact aux_sym_989 (hind (by rw [h, map_zero]))
  have h_step_48469 : aux_sym_9078.aux_sym_5475.aux_sym_7206 mt 0 α' = 0 := by
    rw [aux_sym_398, h_step_36033, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map, ← h_step_51945,
      ← Polynomial.aeval_def, h_step_8534, mul_zero]
  have h_step_29369 : aux_sym_9078.aux_sym_5475.aux_sym_7206 (Polynomial.derivative mt) 0 α' ≠ 0 := by
    have e : aux_sym_9078.aux_sym_5475.aux_sym_7206 (Polynomial.derivative mt) 0 α' = (Polynomial.derivative (aux_sym_6506.map (mvpolyRingHomComplexDef_7 K a 0))).eval α' := by
      simp only [aux_sym_9078.aux_sym_5475.aux_sym_7206, hmt, Polynomial.derivative_map, Polynomial.map_map, h_step_45126]
    rw [e, h_step_36033, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.derivative_map, Polynomial.eval_map, ← h_step_51945, ← Polynomial.aeval_def]
    exact mul_ne_zero h_step_13379 hdm
  obtain ⟨y, h_step_47256, hy0, h_step_31420, -⟩ := aux_sym_9176 (Fin n) mt 0 α' h_step_48469 h_step_29369
  set AuxNs2056 := Polynomial.eval₂RingHom (spec hind) ((y : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) with hSP
  have h_step_18271 : AuxNs2056 m = 0 := by
    have h1 : AuxNs2056 (aux_sym_6506.map (algebraMap _ (aux_sym_2504 n K))) = aux_sym_6296 K a y aux_sym_6506 := by
      rw [hSP, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map, aux_eq_lem_10155, ← Polynomial.coe_eval₂RingHom,
        poly_ring_hom_eq_lem_3]
    have h2 : aux_sym_6296 K a y aux_sym_6506 = 0 := by
      show ((fun w => (aux_sym_6506.map (mvpolyRingHomComplexDef_7 K a w)).eval (y w) : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = 0
      rw [← Germ.coe_zero, Germ.coe_eq]
      filter_upwards [h_step_31420] with w hw
      rw [aux_sym_398] at hw; simpa using hw
    have h4 : AuxNs2056 (Polynomial.C (algebraMap _ (aux_sym_2504 n K) b)) * AuxNs2056 m = 0 := by rw [← map_mul, ← h_step_30018, h1, h2]
    rw [hSP, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, alg_hom_eq_of_mvpoly_lem_8, ← Polynomial.coe_eval₂RingHom, ← hSP] at h4
    exact (of_mvpoly_lem_271 hind aux_sym_989).mul_right_eq_zero.1 h4
  have key : ∀ G : Polynomial (aux_sym_2504 n K), Polynomial.aeval α' G = 0 → AuxNs2056 G = 0 := by
    intro G hG
    obtain ⟨H, rfl⟩ := minpoly.dvd (aux_sym_2504 n K) α' hG
    rw [map_mul, h_step_18271, zero_mul]
  choose f h_step_35405 aux_sym_706 aux_sym_6822 using rep hind
  let Y : (Fin n → ℂ) → κ → ℂ := fun w k =>
    ∑ i ∈ Finset.range ((R k).natDegree + 1), f ((R k).coeff i) w * y w ^ i
  have h_step_11579 : ∀ k, AnalyticAt ℂ (fun w => Y w k) 0 := fun k => by
    have h := Finset.analyticAt_sum (Finset.range ((R k).natDegree + 1))
      (fun i _ => (h_step_35405 ((R k).coeff i)).mul (h_step_47256.pow i))
    convert h using 1
    funext w
    simp [Y, Finset.sum_apply]
  have h_step_33655 : Y 0 = x := by
    funext k
    simp only [Y, aux_sym_706, hy0]
    rw [← hR k, Polynomial.aeval_def, h_step_51945, Polynomial.eval₂_eq_sum_range]
  have h_step_16288 : ∀ k, ((fun w => Y w k : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = AuxNs2056 (R k) := by
    intro k
    rw [hSP, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
    have e : (fun w => Y w k) = ∑ i ∈ Finset.range ((R k).natDegree + 1), (f ((R k).coeff i) * y ^ i) := by
      funext w; simp [Y, Finset.sum_apply]
    calc ((fun w => Y w k : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ)
        = Germ.coeRingHom (𝓝 (0 : Fin n → ℂ)) (∑ i ∈ Finset.range ((R k).natDegree + 1), (f ((R k).coeff i) * y ^ i)) := by
          rw [e]; rfl
      _ = ∑ i ∈ Finset.range ((R k).natDegree + 1), Germ.coeRingHom (𝓝 (0 : Fin n → ℂ)) (f ((R k).coeff i)) *
            Germ.coeRingHom (𝓝 (0 : Fin n → ℂ)) y ^ i := by simp only [map_sum, map_mul, map_pow]
      _ = _ := by simp only [aux_sym_6822]; rfl
  have h_step_55675 : ∀ P : MvPolynomial κ K, (fun w => eval₂ K.subtype (Y w) P) =
      eval₂ ((Pi.constRingHom (Fin n → ℂ) ℂ).comp K.subtype) (fun k w => Y w k) P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c => funext w; simp
    | add p q hp hq => rw [eval₂_add, ← hp, ← hq]; funext w; simp [eval₂_add]
    | mul_X p k hp => rw [eval₂_mul, eval₂_X, ← hp]; funext w; simp [eval₂_mul]
  set φ : K →+* Polynomial (aux_sym_2504 n K) :=
    (Polynomial.C).comp ((algebraMap (MvPolynomial (Fin n) K) (aux_sym_2504 n K)).comp MvPolynomial.C) with hφ
  have hrel : ∀ P : MvPolynomial κ K, ((fun w => eval₂ K.subtype (Y w) P : (Fin n → ℂ) → ℂ) :
      Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = AuxNs2056 (eval₂ φ R P) := by
    intro P
    have e1 : (Germ.coeRingHom (𝓝 (0 : Fin n → ℂ))).comp ((Pi.constRingHom (Fin n → ℂ) ℂ).comp K.subtype) =
        AuxNs2056.comp φ := by
      ext1 c
      show ((fun _ => (c : ℂ) : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = AuxNs2056 (φ c)
      rw [hφ, hSP]
      simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, alg_hom_eq_of_mvpoly_lem_8, complex_nhds_eq_of_mvpoly_lem]
      congr 1
      funext w
      simp [aux_sym_2110]
    have e2 : (⇑(Germ.coeRingHom (𝓝 (0 : Fin n → ℂ))) ∘ fun k w => Y w k) = ⇑AuxNs2056 ∘ R := funext h_step_16288
    calc ((fun w => eval₂ K.subtype (Y w) P : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ)
        = Germ.coeRingHom (𝓝 (0 : Fin n → ℂ)) (eval₂ ((Pi.constRingHom (Fin n → ℂ) ℂ).comp K.subtype)
            (fun k w => Y w k) P) := by rw [← h_step_55675]; rfl
      _ = _ := by rw [MvPolynomial.eval₂_comp_left, e1, e2, ← MvPolynomial.eval₂_comp_left]
  refine ⟨Y, h_step_11579, h_step_33655, fun i => ?_, fun P hP => ?_⟩
  · have hG : Polynomial.aeval α' (R (j i) - Polynomial.C (algebraMap (MvPolynomial (Fin n) K) (aux_sym_2504 n K) (MvPolynomial.X i))) = 0 := by
      rw [map_sub, hR, Polynomial.aeval_C, h_step_51945, alg_hom_aeval_eq_of_mvpoly_lem_12, aeval_X, ha, sub_self]
    have h1 := key _ hG
    rw [map_sub, sub_eq_zero, ← h_step_16288, hSP, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, alg_hom_eq_of_mvpoly_lem_8, complex_nhds_eq_of_mvpoly_lem,
      Germ.coe_eq] at h1
    filter_upwards [h1] with w hw
    rw [hw]; simp [aux_sym_2110, ha]
  · have hG : Polynomial.aeval α' (eval₂ φ R P) = 0 := by
      have e := MvPolynomial.eval₂_comp_left (Polynomial.aeval α').toRingHom φ R P
      have e1 : (Polynomial.aeval α').toRingHom.comp φ = K.subtype := by
        ext1 c
        show Polynomial.aeval α' (φ c) = (c : ℂ)
        rw [hφ, RingHom.comp_apply, RingHom.comp_apply, Polynomial.aeval_C, h_step_51945, alg_hom_aeval_eq_of_mvpoly_lem_12, MvPolynomial.aeval_C]
        rfl
      have e2 : (⇑(Polynomial.aeval α').toRingHom ∘ R) = x := funext hR
      rw [e1, e2] at e
      exact e.trans hP
    have h1 := key _ hG
    rw [← hrel, ← Germ.coe_zero, Germ.coe_eq] at h1
    exact h1

end aux_sym_2832.aux_sym_3199.aux_sym_7646
