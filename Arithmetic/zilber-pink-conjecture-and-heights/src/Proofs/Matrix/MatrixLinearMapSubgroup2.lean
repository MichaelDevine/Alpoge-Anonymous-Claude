import Proofs.MvPolynomial.MvpolyMatrixTrace4
import Proofs.Matrix.MatrixDetLinearMapLe6
import Proofs.Matrix.MatrixDetSubmoduleEq30
import Proofs.MvPolynomial.MvpolyMatrixDet251
import Proofs.Matrix.MatrixSubmoduleLinearMapMem4

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2962.K
open Matrix Complex Filter Topology
open aux_sym_6671.L (aux_sym_7426 aux_eq_lem_4990 aux_eq_lem_10532 aux_eq_lem_15563 aux_eq_lem_4667 aux_eq_lem_6556 matrix_subset_lem)
open aux_sym_10665 (aux_sym_4497 auxDef_10560 aux_sym_364)
open aux_sym_10665.P (aux_sym_10006 aux_sym_8271 aux_sym_9876 mem_of_complex_lem_2 aux_eq_lem_13875 aux_sym_4150)
open aux_sym_298 (AuxStruct68)
open aux_sym_298.MvpolyMatrixNs34 (aux_sym_378 analytic_lem aux_decl_946)
variable {D : AuxStruct54} {g : aux_sym_5046 D.n ℝ} {f : aux_sym_6710 D} {y : aux_sym_3583 D.n ℝ} {k M : ℕ} {γ : aux_sym_5527 D.n}

theorem aux_lem_8443 (hc : Lie.aux_sym_8163) (ce : Lie.AuxNs2224) (c : AuxStruct68 D) (h : aux_sym_4497 D g) :
    DifferentiableOn ℂ (fun v => c.cd (g *ᵥ c.pt v)) c.Ω := fun v aux_sym_6589 => by
  obtain ⟨l, e⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
  have e' : ∀ y ∈ D.X, c.cd y = l (D.co D.y₀ y) := fun y hy =>
    (LinearMap.congr_fun e _).symm.trans (congrArg l (c.bij.2 y hy).2.2)
  have a2 : ∀ y ∈ D.X, DifferentiableAt ℝ (fun y => l (D.co D.y₀ y)) y := fun y h =>
    ((aux_sym_378 (l.restrictScalars ℝ) _).comp (analytic_lem hc ce aux_sym_4150 h)).differentiableAt
  have n := c.op.1.mem_nhds aux_sym_6589
  have m := fun x (hx : x ∈ c.Ω) => h.2 _ (c.bij.1 x hx).1
  obtain ⟨m1, aux_sym_1112, -⟩ := c.bij.2 _ (m v aux_sym_6589)
  have d1 : HasFDerivAt (fun v => g *ᵥ c.pt v) _ v :=
    g.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp v (c.aux_sym_5420.1 v aux_sym_6589).differentiableAt.hasFDerivAt
  have d2 : DifferentiableAt ℝ (fun v => c.cd (g *ᵥ c.pt v)) v := (DifferentiableAt.comp (f := fun v => g *ᵥ c.pt v) v
    (a2 _ (m v aux_sym_6589)) d1.differentiableAt).congr_of_eventuallyEq (mem_of_superset n fun x hx => e' _ (m x hx))
  have d3 := (c.aux_sym_5420.1 _ m1).differentiableAt.hasFDerivAt
  have e1 := (HasFDerivAt.comp (g := c.pt) (f := fun v => c.cd (g *ᵥ c.pt v)) v d3 d2.hasFDerivAt).unique
    (d1.congr_of_eventuallyEq (mem_of_superset n fun x hx => (c.bij.2 _ (m x hx)).2.1))
  have e2 := (HasFDerivAt.comp (f := c.pt) _ (a2 _ (c.bij.1 _ m1).1).hasFDerivAt d3).unique
    ((hasFDerivAt_id _).congr_of_eventuallyEq (mem_of_superset (c.op.1.mem_nhds m1) fun x hx =>
      (e' _ (c.bij.1 x hx).1).symm.trans (c.bij.1 x hx).2))
  have aux_sym_7858 : ∀ w, fderiv ℝ c.pt (c.cd (g *ᵥ c.pt v)) (fderiv ℝ (fun v => c.cd (g *ᵥ c.pt v)) v w) =
      g *ᵥ fderiv ℝ c.pt v w := fun w => congrArg (· w) e1
  refine (aux_decl_946 d2 fun w => Function.LeftInverse.injective (f := fderiv ℝ c.pt (c.cd (g *ᵥ c.pt v)))
    (g := fderiv ℝ (fun y => l (D.co D.y₀ y)) (c.pt (c.cd (g *ᵥ c.pt v)))) (fun w => congrArg (· w) e2)
      ?_).differentiableWithinAt
  rw [aux_sym_7858, c.cr v aux_sym_6589, c.cr _ m1, aux_sym_7858, aux_sym_1112, mulVec_neg, mulVec_mulVec, mulVec_mulVec, h.1.2]

theorem aux_mem_lem_987 (hc : Lie.aux_sym_8163) (ce : Lie.AuxNs2224) (c : AuxStruct68 D) (h : aux_sym_4497 D g) (m : f ∈ D.aux_sym_4913) :
    (fun y => f (g *ᵥ y)) ∈ D.aux_sym_4913 := by
  obtain ⟨a, C, k, b⟩ := m
  have mm := fun v (aux_sym_6589 : v ∈ c.Ω) => c.bij.2 _ (h.2 _ (c.bij.1 v aux_sym_6589).1)
  obtain ⟨A, p, e⟩ := g.mulVecLin.toContinuousLinearMap.bound
  refine ⟨(aux_sym_8271 c).2 ((((aux_sym_8271 c).1 a).comp (aux_lem_8443 hc ce c h) fun v aux_sym_6589 => (mm v aux_sym_6589).1).congr
    fun v aux_sym_6589 => congrArg f (mm v aux_sym_6589).2.1.symm), |C| * (1 + A) ^ k, k, fun y hy => (b _ (h.2 _ hy)).trans ?_⟩
  have : ‖g *ᵥ y‖ ≤ A * ‖y‖ := e y
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y]) k) (by positivity)
    (abs_nonneg C)

theorem aux_lem_1969 (c : AuxStruct68 D) (h : ∀ y ∈ D.X, complexEventuallyNhdsDef_25 D f y) : D.aux_sym_8435 f := (aux_sym_8271 c).2 fun v aux_sym_6589 => by
  obtain ⟨φ, a, b⟩ := h _ (c.bij.1 v aux_sym_6589).1
  have e : ∀ v ∈ c.Ω, D.co D.y₀ (c.pt v) = c.B *ᵥ v := fun v aux_sym_6589 => by
    rw [← (c.bij.2 _ (c.bij.1 v aux_sym_6589).1).2.2, (c.bij.1 v aux_sym_6589).2]
  rw [e v aux_sym_6589] at a
  exact (DifferentiableAt.comp (f := c.B.mulVec) v a.differentiableAt
    c.B.mulVecLin.toContinuousLinearMap.differentiableAt).differentiableWithinAt.congr_of_eventuallyEq_of_mem
      (((((c.aux_sym_5420.1.continuousOn v aux_sym_6589).tendsto_nhdsWithin fun x hx => (c.bij.1 x hx).1).eventually b).and
        self_mem_nhdsWithin).mono fun x h => h.1.trans (congrArg φ (e x h.2))) aux_sym_6589

theorem aux_eq_lem_1690 (γ : aux_sym_5527 D.n) : aux_sym_10665.aux_sym_120 D γ k f = aux_sym_120 D (aux_sym_7426 ℝ γ) k f :=
  funext fun y => congrArg (f (aux_sym_47 γ y) / D.aux_sym_9256 · y ^ k) (Matrix.ext fun _ _ => (ofReal_intCast _).symm)

theorem aux_lem_963 {g : aux_sym_5046 D.n ℚ} (h : D.AuxNs199 D g) : aux_sym_4497 D (aux_sym_4062 g) :=
  ⟨⟨(isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1 (matrix_subset_lem h).1.2), aux_eq_lem_6556 h.2.2⟩, h.2.2.2⟩

theorem aux_eq_lem_15113 {g : aux_sym_5046 D.n ℚ} (h : D.AuxNs199 D g) : aux_sym_4062 g * aux_sym_4062 g⁻¹ = 1 :=
  (aux_eq_lem_15563 _ _).symm.trans ((congrArg aux_sym_4062 (mul_nonsing_inv g (Ne.isUnit fun z => (aux_lem_963 h).1.1.ne_zero
    (((Rat.castHom ℝ).map_det g).symm.trans ((congrArg _ z).trans (map_zero _)))))).trans aux_eq_lem_4667)

theorem den {n : ℕ} (A : aux_sym_5046 n ℚ) : (Int.castRingHom ℝ).mapMatrix A.num = (A.den : ℝ) • aux_sym_4062 A := Matrix.ext fun i j => by
  simpa [aux_sym_4062, mul_comm] using
    congrArg (Rat.cast : ℚ → ℝ) ((div_eq_iff (Nat.cast_ne_zero.2 A.den_ne_zero)).1 (A.num_div_den i j))

theorem aux_lem_184 {G : Type} [Group G] {Γ Λ : Subgroup G} (h : Γ.relIndex Λ ≠ 0) :
    ∃ Δ : Set G, Δ.Finite ∧ Δ ⊆ Λ ∧ ∀ γ ∈ Λ, ∃ δ ∈ Δ, γ * δ⁻¹ ∈ Γ := by
  have := Subgroup.index_ne_zero_iff_finite.1 h
  refine ⟨Set.range fun q : Λ ⧸ Γ.subgroupOf Λ => (q.out⁻¹).1, Set.finite_range _,
    Set.range_subset_iff.2 fun q => (q.out⁻¹).2, fun γ a => ⟨_, ⟨QuotientGroup.mk ⟨γ, a⟩⁻¹, rfl⟩, ?_⟩⟩
  simpa [Subgroup.mem_subgroupOf] using
    QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk (s := Γ.subgroupOf Λ) ⟨γ, a⟩⁻¹)).symm

variable (cn : auxDef_10560)
include cn
theorem aux_sym_7843 (h : aux_sym_4497 D g) (hy : y ∈ D.X) : D.aux_sym_9256 (g.map ofReal) y ≠ 0 ∧
    ∀ G, D.aux_sym_9256 (G * g.map ofReal) y = D.aux_sym_9256 G (g *ᵥ y) * D.aux_sym_9256 (g.map ofReal) y :=
  ((cn D).1 _ (aux_sym_10665.G.aux_sym_4497.c h) y hy _ (((cn D).2.1 g h).2 y hy)).imp_right And.left

theorem aux_eq_lem_12420 (g' : aux_sym_5046 D.n ℝ) (h : aux_sym_4497 D g) (hy : y ∈ D.X) : aux_sym_120 D g k (aux_sym_120 D g' k f) y = aux_sym_120 D (g' * g) k f y := by
  unfold aux_sym_120
  rw [mulVec_mulVec, div_div, ← mul_pow, ← (aux_sym_7843 cn h hy).2]
  exact congrArg (_ / D.aux_sym_9256 · y ^ k) (Matrix.map_mul (f := ofRealHom)).symm

theorem aux_lem_31686 (hy : y ∈ D.X) : aux_sym_120 D 1 k f y = f y := by
  unfold aux_sym_120
  rw [one_mulVec, Matrix.map_one _ ofReal_zero ofReal_one, aux_eq_lem_13875 cn hy, one_pow, div_one]

theorem aux_mem_lem_2018 (hc : Lie.aux_sym_8163) (ce : Lie.AuxNs2224) (c : AuxStruct68 D) (h : aux_sym_4497 D g) (m : f ∈ D.aux_sym_4913) : aux_sym_120 D g k f ∈ D.aux_sym_4913 :=
  aux_sym_9876 (aux_mem_lem_987 hc ce c h ((aux_sym_10006 D).mul_mem m ((aux_sym_10006 D).pow_mem (mem_of_complex_lem_2 cn (g⁻¹.map ofReal)) k))) fun y hy => by
    have e := (aux_sym_7843 cn h hy).2 (g⁻¹.map ofReal)
    rw [show g⁻¹.map ofReal * g.map ofReal = 1 from aux_sym_10665.G.aux_sym_7539 (nonsing_inv_mul g h.1.1), aux_eq_lem_13875 cn hy] at e
    unfold aux_sym_120
    rw [div_eq_mul_inv, ← inv_pow, ← eq_inv_of_mul_eq_one_left e.symm]; rfl

theorem aux_lem_27576 (h : γ ∈ D.aux_sym_5807 M) : aux_sym_4497 D (aux_sym_7426 ℝ γ) := (cn D).2.2.1 γ (aux_sym_298.aux_sym_9507.aux_lem_7335 h)

theorem aux_eq_lem_1253 (β : aux_sym_5527 D.n) (h : γ ∈ D.aux_sym_5807 M) (hy : y ∈ D.X) : aux_sym_10665.aux_sym_120 D γ k (aux_sym_10665.aux_sym_120 D β k f) y = aux_sym_10665.aux_sym_120 D (β * γ) k f y := by
  rw [aux_eq_lem_1690, aux_eq_lem_1690, aux_eq_lem_1690, aux_eq_lem_12420 cn _ (aux_lem_27576 cn h) hy, aux_eq_lem_4990]

theorem aux_lem_11536 (h : aux_sym_4497 D (aux_sym_7426 ℝ γ)) : auxDef_4889 D.L D.y₀ γ :=
  have mp : ∀ y : aux_sym_3583 D.n ℤ, (ad D.L ℤ y).map (Int.castRingHom ℝ) = ad D.L ℝ fun i => y i := fun y =>
    Matrix.ext fun _ _ => by simp [ad, Matrix.sum_apply, -zsmul_eq_mul]
  ⟨fun x => Matrix.map_injective (f := Int.castRingHom ℝ) Int.cast_injective (Matrix.map_mul.trans ((congrArg _ (mp x)).trans
    ((h.1.2 _).trans ((congrArg (· * _) ((congrArg (ad D.L ℝ) (funext fun i =>
      ((Int.castRingHom ℝ).map_mulVec γ.1 x i).symm)).trans (mp _).symm)).trans Matrix.map_mul.symm)))),
    (Set.image_subset_iff.2 h.2).antisymm fun y hy => ⟨_, ((cn D).2.1 _ h).1.2 y hy,
      (mulVec_mulVec _ _ _).trans (by rw [mul_nonsing_inv _ h.1.1, one_mulVec])⟩⟩

theorem conj (lv : F.aux_sym_3085) {g : aux_sym_5046 D.n ℚ} (h : D.AuxNs199 D g) : ∃ d, 0 < d ∧ ∀ M, ∀ β ∈ D.aux_sym_5807 (M * d), ∃ β' ∈ D.aux_sym_5807 M,
    aux_sym_7426 ℝ β' * aux_sym_4062 g = aux_sym_4062 g * aux_sym_7426 ℝ β := by
  have u := aux_eq_lem_15113 h
  have u' := mul_eq_one_comm.1 u
  refine ⟨g.den * g⁻¹.den, Nat.pos_of_ne_zero (mul_ne_zero g.den_ne_zero g⁻¹.den_ne_zero), fun M β b => ?_⟩
  have key : ∀ β ∈ D.aux_sym_5807 (M * (g.den * g⁻¹.den)), ∃ T : aux_sym_5046 D.n ℤ, aux_sym_2711 M T 1 ∧
      (Int.castRingHom ℝ).mapMatrix T = aux_sym_4062 g * aux_sym_7426 ℝ β * aux_sym_4062 g⁻¹ := fun β b => by
    choose S hS using (((lv D _).1 β).1 b).2
    refine ⟨1 + M • (g.num * of S * g⁻¹.num), fun i j => ⟨_, by rw [add_sub_cancel_left]; exact nsmul_eq_mul _ _⟩, ?_⟩
    rw [show aux_sym_7426 ℝ β = 1 + ((M : ℝ) * (g.den * g⁻¹.den)) • (Int.castRingHom ℝ).mapMatrix (of S) from Matrix.ext fun i j =>
      (congrArg (Int.cast : ℤ → ℝ) (eq_add_of_sub_eq' (hS i j))).trans (by simp [one_apply]), map_add, map_one, map_nsmul,
      map_mul, map_mul, den, den, mul_add, add_mul, mul_one, u]
    simp only [smul_mul_assoc, mul_smul_comm]
    module
  obtain ⟨T, t1, t2⟩ := key β b
  obtain ⟨T', -, aux_sym_9222⟩ := key _ (inv_mem b)
  have e : T * T' = 1 := Matrix.map_injective (f := Int.castRingHom ℝ) Int.cast_injective
    (show (Int.castRingHom ℝ).mapMatrix _ = (Int.castRingHom ℝ).mapMatrix 1 by
      rw [map_mul, t2, aux_sym_9222, map_one]
      simp only [mul_assoc]
      rw [← mul_assoc (aux_sym_4062 g⁻¹), u', one_mul, ← mul_assoc (aux_sym_7426 ℝ β), (aux_eq_lem_10532 β).1, one_mul, u])
  exact ⟨⟨T, T', e, mul_eq_one_comm.1 e⟩, ((lv D M).1 _).2 ⟨aux_lem_11536 cn ((congrArg (aux_sym_4497 D) t2).mpr (aux_sym_10665.G.aux_sym_4497.mul (aux_sym_10665.G.aux_sym_4497.mul
    (aux_lem_963 h) (aux_lem_27576 cn b)) (inv_eq_right_inv u ▸ ((cn D).2.1 _ (aux_lem_963 h)).1))), t1⟩,
    (congrArg (· * aux_sym_4062 g) t2).trans (by simp only [mul_assoc, u', mul_one])⟩

end aux_sym_6671.aux_sym_2962.K
