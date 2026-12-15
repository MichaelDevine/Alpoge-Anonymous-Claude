import Proofs.TensorLiouville.CoreArithmeticNs3214TensorLiouville126
set_option autoImplicit false
noncomputable section
open MvPolynomial Filter Topology Set
open Matrix hiding vec
open scoped ContDiff ComplexOrder
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214
namespace ProjectiveVarieties.CoreArithmeticNs3214.PolynomialRingsNs2202
theorem polynomial_rings_eq_of_mvpoly_poly_lem_560 {N d : ℕ} {P : MvPolynomial (Fin N) ℂ} (h : P.IsHomogeneous d) (c : ℂ) (x : Fin N → ℂ) :
    eval (c • x) P = c ^ d * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α m => ?_
  have e : ∑ i, α i = d := by
    rw [← Finsupp.degree_eq_sum]
    exact by_contra fun n => mem_support_iff.1 m (h.coeff_eq_zero n)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring

theorem cont_eq_of_mvpoly_poly_lem_28 {B : Type} [TopologicalSpace B] {N d : ℕ} {G : B → MvPolynomial (Fin N) ℂ} {s : B}
    (h : ∀ᶠ t in 𝓝 s, (G t).IsHomogeneous d) (c : ∀ α, ContinuousAt (fun t => (G t).coeff α) s) (x : Fin N → ℂ) :
    ContinuousAt (fun q : B × (Fin N → ℂ) => eval q.2 (G q.1)) (s, x) := by
  have : ContinuousAt (fun q : B × (Fin N → ℂ) => ∑ α ∈ (Finsupp.finite_of_degree_le (σ := Fin N) d).toFinset,
      (G q.1).coeff α * ∏ i, q.2 i ^ α i) (s, x) := tendsto_finsetSum _ fun α _ =>
    ((c α).comp_of_eq continuousAt_fst rfl).mul (Continuous.continuousAt (f := fun q : B × (Fin N → ℂ) => ∏ i, q.2 i ^ α i)
      (by fun_prop))
  refine this.congr ((continuousAt_fst.eventually (p := fun t => (G t).IsHomogeneous d) h).mono fun q k => ?_)
  refine ((eval_eq' _ _).trans (Finset.sum_subset (fun α m => ?_) fun α _ m => ?_)).symm
  · exact (Finite.mem_toFinset _).2 (le_of_eq (by_contra fun n => mem_support_iff.1 m (k.coeff_eq_zero n)))
  · rw [notMem_support_iff.1 m, zero_mul]

variable {n N k d : ℕ} {J : Type} {x x' z : E N}

theorem core_arithmetic_ne_zero_lem_804 (h : x ≠ 0) : tensorLiouvilleDef_126 x x ≠ 0 := fun e => h (dotProduct_star_self_eq_zero.1 e)
theorem polynomial_rings_eq_lem_3854 (c : ℂ) (x y : E N) : tensorLiouvilleDef_126 (c • x) y = star c * tensorLiouvilleDef_126 x y := by rw [tensorLiouvilleDef_126, star_smul, smul_dotProduct]; rfl
theorem polynomial_rings_eq_lem_7046 (c : ℂ) (x y : E N) : tensorLiouvilleDef_126 x (c • y) = c * tensorLiouvilleDef_126 x y := by rw [tensorLiouvilleDef_126, dotProduct_smul]; rfl
theorem polynomial_rings_eq_lem_6858 (x x' y : E N) : tensorLiouvilleDef_126 (x + x') y = tensorLiouvilleDef_126 x y + tensorLiouvilleDef_126 x' y := by rw [tensorLiouvilleDef_126, star_add, add_dotProduct]; rfl
theorem polynomial_rings_eq_lem_7354 (x y y' : E N) : tensorLiouvilleDef_126 x (y + y') = tensorLiouvilleDef_126 x y + tensorLiouvilleDef_126 x y' := by rw [tensorLiouvilleDef_126, dotProduct_add]; rfl
theorem sum_exists_lem_26 (x z : E N) : matrix_linear_iff_of_submodule_lem_24 x *ᵥ z = (tensorLiouvilleDef_126 x z / tensorLiouvilleDef_126 x x) • x := by
  ext i
  show ∑ j, x i * star (x j) / tensorLiouvilleDef_126 x x * z j = (∑ j, star (x j) * z j) / tensorLiouvilleDef_126 x x * x i
  rw [Finset.sum_div, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring
theorem poly_eq_lem_2 (h : x' ≠ 0) (e : matrix_linear_iff_of_submodule_lem_24 x' = matrix_linear_iff_of_submodule_lem_24 x) : ∃ c : ℂ, c ≠ 0 ∧ x' = c • x := by
  have := sum_exists_lem_26 x' x'
  rw [div_self (core_arithmetic_ne_zero_lem_804 h), one_smul, e, sum_exists_lem_26] at this
  exact ⟨_, fun c => h (by rw [← this, c, zero_smul]), this.symm⟩
theorem polynomial_rings_eq_lem_5762 (h : x ≠ 0) {c : ℂ} (hc : c ≠ 0) : matrix_linear_iff_of_submodule_lem_24 (c • x) = matrix_linear_iff_of_submodule_lem_24 x := by
  ext i j
  have := core_arithmetic_ne_zero_lem_804 h
  have : star c ≠ 0 := star_ne_zero.2 hc
  show c * x i * star (c * x j) / tensorLiouvilleDef_126 (c • x) (c • x) = x i * star (x j) / tensorLiouvilleDef_126 x x
  rw [polynomial_rings_eq_lem_3854, polynomial_rings_eq_lem_7046, star_mul']
  field_simp
theorem cont_eq_lem_348 {T : Type} [TopologicalSpace T] {a b : T → E N} {q : T} (ha : ContinuousAt a q) (hb : ContinuousAt b q) :
    ContinuousAt (fun q => tensorLiouvilleDef_126 (a q) (b q)) q :=
  tendsto_finsetSum (f := fun j q => star (a q j) * b q j) Finset.univ fun j _ =>
    (continuousAt_pi.1 ha j).star.mul (continuousAt_pi.1 hb j)
def card_abs_prod_le_lem (x : E N) : Fin N → Fin N → ℂ := matrix_linear_iff_of_submodule_lem_24 x
theorem cont_eq_lem_70 (h : x ≠ 0) : ContinuousAt card_abs_prod_le_lem x :=
  continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ((continuous_apply i).continuousAt.mul
    (continuous_apply j).continuousAt.star).div (cont_eq_lem_348 continuousAt_id continuousAt_id) (core_arithmetic_ne_zero_lem_804 h)
theorem polynomial_rings_eq_lem_7170 {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] {a b : T → E N} {q : T} (ha : ContDiffAt ℝ ∞ a q)
    (hb : ContDiffAt ℝ ∞ b q) : ContDiffAt ℝ ∞ (fun q => tensorLiouvilleDef_126 (a q) (b q)) q :=
  ContDiffAt.sum (f := fun j q => star (a q j) * b q j) (s := Finset.univ) fun j _ =>
    (Complex.conjCLE.contDiff.contDiffAt.comp q (contDiffAt_pi.1 ha j)).mul (contDiffAt_pi.1 hb j)
theorem deriv_eq_zero_lem_14 (x z w w' : E N) (c : ℂ) : tensorLiouvilleDef_162 x z (c • w + w') = star c * tensorLiouvilleDef_162 x z w + tensorLiouvilleDef_162 x z w' := by
  simp only [tensorLiouvilleDef_162, polynomial_rings_eq_lem_6858, polynomial_rings_eq_lem_3854]
  ring
theorem deriv_eq_zero_lem_52 {p : E n → E N} {y : E n} (h : ∀ l, tensorLiouvilleDef_162 x z (derivDef p y l) = 0) (u : E n) : tensorLiouvilleDef_162 x z (fderiv ℂ p y u) = 0 := by
  rw [pi_eq_sum_univ' u, map_sum]
  refine Finset.sum_induction _ (fun w => tensorLiouvilleDef_162 x z w = 0) (fun a b ha hb => ?_) (by simp [tensorLiouvilleDef_162, tensorLiouvilleDef_126]) fun l _ => ?_
  · rw [← one_smul ℂ a, deriv_eq_zero_lem_14, ha, hb, mul_zero, add_zero]
  · have := deriv_eq_zero_lem_14 x z (derivDef p y l) 0 (u l)
    rw [add_zero, h l, mul_zero, zero_add] at this
    rw [map_smul]
    exact this.trans (by simp [tensorLiouvilleDef_162, tensorLiouvilleDef_126])
theorem lam (x : E N) (W : Fin n → E N) : ∃ Λ : E N →L[ℂ] E n, ∀ z, (fun l => tensorLiouvilleDef_162 x z (W l)) = Λ z :=
  ⟨LinearMap.toContinuousLinearMap ⟨⟨fun z l => tensorLiouvilleDef_162 x z (W l), fun a b => funext fun l => by
    simp only [tensorLiouvilleDef_162, polynomial_rings_eq_lem_7354, Pi.add_apply]; ring⟩, fun c a => funext fun l => by
    simp only [tensorLiouvilleDef_162, polynomial_rings_eq_lem_7046, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring⟩, fun _ => rfl⟩

def MatrixLinearNs100 (G : J → MatrixLinearNs2040 N) (a b : Fin N → Fin N → ℂ) : Prop :=
  ∀ x z : E N, x ≠ 0 → z ≠ 0 → matrix_linear_iff_of_submodule_lem_24 x = a → matrix_linear_iff_of_submodule_lem_24 z = b → ∀ w, derivSumDef_2 G x w = 0 → tensorLiouvilleDef_162 x z w = 0
theorem artin_galois_iff_lem_188 {G : J → MatrixLinearNs2040 N} (hom : ∀ j, (G j).IsHomogeneous d) (x0 : x ≠ 0) (z0 : z ≠ 0) :
    MatrixLinearNs100 G (matrix_linear_iff_of_submodule_lem_24 x) (matrix_linear_iff_of_submodule_lem_24 z) ↔ ∀ w, derivSumDef_2 G x w = 0 → tensorLiouvilleDef_162 x z w = 0 := by
  refine ⟨fun h => h x z x0 z0 rfl rfl, fun h x' z' a b e e' w hw => ?_⟩
  obtain ⟨c, c0, rfl⟩ := poly_eq_lem_2 a e
  obtain ⟨c', -, rfl⟩ := poly_eq_lem_2 b e'
  have h1 := h w (funext fun j => by
    have := congrFun hw j
    simp only [derivSumDef_2, polynomial_rings_eq_of_mvpoly_poly_lem_560 (hom j).pderiv, mul_assoc, ← Finset.mul_sum] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ c0))
  have := core_arithmetic_ne_zero_lem_804 x0
  have : star c ≠ 0 := star_ne_zero.2 c0
  rw [← mul_zero (c' / (star c * c)), ← h1]
  simp only [tensorLiouvilleDef_162, polynomial_rings_eq_lem_3854, polynomial_rings_eq_lem_7046]
  field_simp

theorem core_arithmetic_eq_lem_236 (fl : IsDerivSumIffPred2) (matrixLinearDef_900 : IsDiffDerivInjEventuallyPred2) {G : E k → J → MatrixLinearNs2040 N} {Ω D O l L P} (g : MatrixLinearNs506 (n := n) G Ω D O l L P) {s : E k}
    (hom : ∀ j, (G s j).IsHomogeneous d) {y₀ : E n} (hy : y₀ ∈ D) (hs : s ∈ O) (im : IsDerivEqZeroPred8 (fun y => P (y, s)) y₀) :
    ∃ (D₁ : Set (E n × E k)) (D' : Set (E n)) (φ : E n × E k → E n), IsOpen D₁ ∧ D' ∈ 𝓝 y₀ ∧ (y₀, s) ∈ D₁ ∧ φ (y₀, s) = y₀ ∧
      ContDiffOn ℝ ∞ φ D₁ ∧ (∀ q ∈ D₁, DifferentiableAt ℂ (fun t => φ (q.1, t)) q.2 ∧
        0 < (fderiv ℝ (fun y => φ (y, q.2)) q.1).det ∧ φ q ∈ D') ∧
      (∀ q ∈ D₁ ∩ D ×ˢ O, ∀ y' ∈ D' ∩ D, MatrixLinearNs100 (G s) (matrix_linear_iff_of_submodule_lem_24 (P (q.1, s))) (matrix_linear_iff_of_submodule_lem_24 (P (y', q.2))) ↔ y' = φ q) ∧
      InjOn (fun q => (φ q, q.2)) D₁ ∧ 𝓝 (y₀, s) ≤ Filter.map (fun q => (φ q, q.2)) (𝓝 (y₀, s)) := by
  have ne : ∀ y ∈ D, ∀ t ∈ O, P (y, t) ≠ 0 := fun y a t b => (g.mem y a t b).1.1.1
  have polynomialRingsDef_480 := g.val_fld_1310.2.1.mem_nhds hy
  have ap : ∀ y ∈ D, AnalyticAt ℂ (fun y => P (y, s)) y := fun y a =>
    (g.matrix_linear_eq_lem_6810 (y, s) ⟨a, hs⟩).comp (f := fun y => (y, s)) (analyticAt_id.prod analyticAt_const)
  have matrixDef_400 : ∀ x z : E N, x ≠ 0 → tensorLiouvilleDef_162 x z x = 0 ∧ tensorLiouvilleDef_162 x x z = 0 := fun x z h => by
    have := core_arithmetic_ne_zero_lem_804 h
    constructor <;> rw [tensorLiouvilleDef_162] <;> field_simp <;> ring
  obtain ⟨D₁, D', φ, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7⟩ := matrixLinearDef_900 n k
    (fun q l => tensorLiouvilleDef_162 (P (q.1, s)) (P (q.2.2, q.2.1)) (derivDef (fun y => P (y, s)) q.1 l)) y₀ s
    (mem_of_superset (prod_mem_nhds polynomialRingsDef_480 (prod_mem_nhds (g.val_fld_1310.2.2.mem_nhds hs) polynomialRingsDef_480)) fun q hq => by
      have a2 := g.matrix_linear_eq_lem_6810 (q.2.2, q.2.1) ⟨hq.2.2, hq.2.1⟩
      constructor
      · have c1 : ContDiffAt ℝ ∞ (fun q : E n × E k × E n => P (q.1, s)) q :=
          ((ap _ hq.1).contDiffAt.restrict_scalars ℝ).comp q contDiffAt_fst
        have c2 : ContDiffAt ℝ ∞ (fun q : E n × E k × E n => P (q.2.2, q.2.1)) q :=
          (a2.contDiffAt.restrict_scalars ℝ).comp q (f := fun q : E n × E k × E n => (q.2.2, q.2.1)) (by fun_prop)
        refine contDiffAt_pi.2 fun l => ?_
        have matrix_linear_eq_lem_12938 : ContDiffAt ℝ ∞ (fun q : E n × E k × E n => derivDef (fun y => P (y, s)) q.1 l) q :=
          (((ap _ hq.1).fderiv.contDiffAt.clm_apply contDiffAt_const).restrict_scalars ℝ).comp q contDiffAt_fst
        have i0 := core_arithmetic_ne_zero_lem_804 (ne _ hq.1 s hs)
        simp only [tensorLiouvilleDef_162, div_eq_mul_inv]
        exact ((polynomial_rings_eq_lem_7170 matrix_linear_eq_lem_12938 c2).mul ((polynomial_rings_eq_lem_7170 c1 c1).inv i0)).sub
          (((polynomial_rings_eq_lem_7170 c1 c2).mul (polynomial_rings_eq_lem_7170 matrix_linear_eq_lem_12938 c1)).mul (((polynomial_rings_eq_lem_7170 c1 c1).pow 2).inv (pow_ne_zero 2 i0)))
      · obtain ⟨Λ, hΛ⟩ := lam (P (q.1, s)) (derivDef (fun y => P (y, s)) q.1)
        exact (Λ.differentiableAt.comp q.2 (a2.differentiableAt.comp q.2 (f := fun r : E k × E n => (r.2, r.1))
          (by fun_prop))).congr_of_eventuallyEq (Eventually.of_forall fun r => hΛ _))
    (mem_of_superset polynomialRingsDef_480 fun y a => funext fun l => (matrixDef_400 _ _ (ne y a s hs)).2) (by
      obtain ⟨Λ, hΛ⟩ := lam (P (y₀, s)) (derivDef (fun y => P (y, s)) y₀)
      have hd : HasFDerivAt (fun y' l => tensorLiouvilleDef_162 (P (y₀, s)) (P (y', s)) (derivDef (fun y => P (y, s)) y₀ l)) _ y₀ :=
        ((Λ.hasFDerivAt.comp y₀ im.1.differentiableAt.hasFDerivAt).restrictScalars ℝ).congr_of_eventuallyEq
          (Eventually.of_forall fun r => hΛ _)
      rw [hd.fderiv]
      refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
      have t := (fl n N _ (fun _ => 0) y₀ im).2.2.2.2.1
      have t1 := (t (-u)).2 fun v => by
        rw [map_neg, zero_sub, neg_neg]
        exact deriv_eq_zero_lem_52 (congrFun ((hΛ _).trans hu)) v
      exact neg_eq_zero.1 (t1.symm.trans ((t 0).2 fun v => by simp [tensorLiouvilleDef_162, tensorLiouvilleDef_126])))
  refine ⟨D₁, D', φ, h1, h2.mem_nhds (h4 ▸ (core_arithmetic_eq_lem_23628 _ h3).2.2.1), h3, h4, h5, fun q a => ⟨(core_arithmetic_eq_lem_23628 q a).1, (core_arithmetic_eq_lem_23628 q a).2.1, (core_arithmetic_eq_lem_23628 q a).2.2.1⟩,
    fun q a y' b => ?_, h7⟩
  rw [artin_galois_iff_lem_188 hom (ne _ a.2.1 s hs) (ne _ b.2 _ a.2.2), ← (core_arithmetic_eq_lem_23628 q a.1).2.2.2 y' b.1]
  have m := (g.mem _ a.2.1 s hs).2.2.2
  refine ⟨fun h => funext fun l => h _ ((m _).2 ⟨0, Pi.single l 1, by rw [zero_smul, zero_add]; rfl⟩), fun h w hw => ?_⟩
  obtain ⟨c, u, rfl⟩ := (m w).1 hw
  rw [deriv_eq_zero_lem_14, (matrixDef_400 _ _ (ne _ a.2.1 s hs)).1, deriv_eq_zero_lem_52 (congrFun h), mul_zero, add_zero]

theorem ideal_exists_lem_88 {a b : ℕ} [Fintype J] {U : Set (E k)} {G : E k → J → MatrixLinearNs2040 N} (lin_indep_exists_lem : ProjectiveVarieties.ComplexAnalyticStruct8 n d a b U G) {s : E k} (hs : s ∈ U)
    (A : Set (Fin N → Fin N → ℂ)) (hA : IsOpen A) (h : ∀ x ∈ cone_2 (G s), matrix_linear_iff_of_submodule_lem_24 x ∈ A) : ∀ᶠ t in 𝓝 s, ∀ x ∈ cone_2 (G t), matrix_linear_iff_of_submodule_lem_24 x ∈ A := by
  have wittSubspaceDef_592 := lin_indep_exists_lem.isOpen.mem_nhds hs
  filter_upwards [wittSubspaceDef_592, (isCompact_sphere (0 : E N) 1).eventually_forall_of_forall_eventually (x₀ := s)
    (P := fun t x => (∀ j, eval x (G t j) = 0) → matrix_linear_iff_of_submodule_lem_24 x ∈ A) fun x hx => by
      have x0 : x ≠ 0 := Metric.ne_of_mem_sphere hx one_ne_zero
      by_cases c : ∀ j, eval x (G s j) = 0
      · exact (((cont_eq_lem_70 x0).comp_of_eq (continuousAt_snd (p := (s, x))) rfl).eventually (hA.mem_nhds (h x ⟨x0, c⟩))).mono
          fun _ k _ => k
      · obtain ⟨j, c⟩ := not_forall.1 c
        exact ((cont_eq_of_mvpoly_poly_lem_28 (mem_of_superset wittSubspaceDef_592 fun t a => lin_indep_exists_lem.form t a j) (fun α => (lin_indep_exists_lem.holo j α s hs).continuousAt) x).eventually_ne c).mono
          fun _ k m => absurd (m j) k] with t h_mem_hyp_1832 ht x hx
  have n0 := norm_ne_zero_iff.2 hx.1
  rw [← polynomial_rings_eq_lem_5762 hx.1 (inv_ne_zero (Complex.ofReal_ne_zero.2 n0))]
  exact ht _ (by simp [norm_smul, n0]) fun j => by rw [polynomial_rings_eq_of_mvpoly_poly_lem_560 (lin_indep_exists_lem.form t h_mem_hyp_1832 j), hx.2 j, mul_zero]

section
theorem absDef_28 {A B : Type} (ρ : A → B → Prop) (h : ∀ x, ∃! z, ρ x z) (h' : ∀ z, ∃! x, ρ x z) :
    ∃ e : A ≃ B, ∀ x z, ρ x z → e x = z := by
  choose f f1 f2 using h
  choose g g1 g2 using h'
  exact ⟨⟨f, g, fun x => (g2 _ _ (f1 x)).symm, fun z => (f2 _ _ (g1 z)).symm⟩, fun x z k => (f2 x z k).symm⟩

theorem pull {A B X : Type} {ε : A → X} {ε' : B → X} (i : Function.Injective ε') {ρ : X → X → Prop}
    (h : ∀ x ∈ range ε, ∃! z, z ∈ range ε' ∧ ρ x z) (x : A) : ∃! z, ρ (ε x) (ε' z) := by
  obtain ⟨_, ⟨⟨z, rfl⟩, k⟩, u⟩ := h _ ⟨x, rfl⟩
  exact ⟨z, k, fun z' k' => i (u _ ⟨⟨z', rfl⟩, k'⟩)⟩

variable {X B Y : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace Y]
theorem sum_ne_zero_of_abs_lem {M : B → Set X} {R : X → X → Prop} {s : B} {y₀ : Y} {A : Set X} {f : X → Y} {D D' : Set Y} {O : Set B}
    {Q : Y × B → X} {D₁ : Set (Y × B)} {φ : Y × B → Y} (hA : IsOpen A) (hf : ContinuousOn f A) (hD : D ∈ 𝓝 y₀) (hO : O ∈ 𝓝 s)
    (hD' : D' ∈ 𝓝 y₀) (h_le_hyp_11480 : D₁ ∈ 𝓝 (y₀, s)) (hQ : ContinuousAt Q (y₀, s)) (hφ : ContinuousAt φ (y₀, s)) (schemesCurvesDef_408 : φ (y₀, s) = y₀)
    (al : ∀ t ∈ O, ∀ a ∈ M t ∩ A, f a ∈ D ∧ Q (f a, t) = a) (be : ∀ t ∈ O, ∀ y ∈ D, Q (y, t) ∈ M t ∩ A ∧ f (Q (y, t)) = y)
    (rel : ∀ q ∈ D₁ ∩ D ×ˢ O, ∀ y' ∈ D' ∩ D, R (Q (q.1, s)) (Q (y', q.2)) ↔ y' = φ q) (inj : InjOn (fun q => (φ q, q.2)) D₁)
    (val_lt_lem_294 : 𝓝 (y₀, s) ≤ Filter.map (fun q => (φ q, q.2)) (𝓝 (y₀, s))) :
    (∃ A ∈ 𝓝 (Q (y₀, s)), ∀ᶠ t in 𝓝 s, ∀ x ∈ M s ∩ A, ∀ x' ∈ M s ∩ A, ∀ z ∈ M t ∩ A, ∀ z' ∈ M t ∩ A,
      R x z → R x' z' → (x = x' ↔ z = z')) ∧ ∀ A ∈ 𝓝 (Q (y₀, s)), ∃ A' ∈ 𝓝 (Q (y₀, s)), ∀ᶠ t in 𝓝 s,
    (∀ x ∈ M s ∩ A', ∃ z ∈ M t ∩ A, R x z) ∧ ∀ z ∈ M t ∩ A', ∃ x ∈ M s ∩ A, R x z := by
  have schemesCurvesDef_228 := mem_of_mem_nhds hO
  obtain ⟨⟨-, a1⟩, a2⟩ := be s schemesCurvesDef_228 y₀ (mem_of_mem_nhds hD)
  have nb : ∀ V ∈ 𝓝 y₀, A ∩ f ⁻¹' V ∈ 𝓝 (Q (y₀, s)) := fun V hV =>
    inter_mem (hA.mem_nhds a1) ((hf.continuousAt (hA.mem_nhds a1)).preimage_mem_nhds (a2.symm ▸ hV))
  refine ⟨?_, fun A₂ h₂ => ?_⟩
  · obtain ⟨V, hV, W, hW, sub⟩ := mem_nhds_prod_iff.1 h_le_hyp_11480
    refine ⟨_, nb _ (inter_mem hV hD'), mem_of_superset (inter_mem hW hO) fun t ht => ?_⟩
    have k : ∀ x ∈ M s ∩ (A ∩ f ⁻¹' (V ∩ D')), ∀ z ∈ M t ∩ (A ∩ f ⁻¹' (V ∩ D')), R x z → f z = φ (f x, t) := fun x hx z hz r => by
      obtain ⟨x1, core_arithmetic_le_lem_5742⟩ := al s schemesCurvesDef_228 x ⟨hx.1, hx.2.1⟩
      obtain ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := al t ht.2 z ⟨hz.1, hz.2.1⟩
      exact (rel (f x, t) ⟨sub ⟨hx.2.2.1, ht.1⟩, x1, ht.2⟩ _ ⟨hz.2.2.2, matrix_linear_mem_lem_1776⟩).1 (by rwa [core_arithmetic_le_lem_5742, matrix_linear_ne_zero_lem_38])
    intro x hx x' hx' z hz z' hz' r r'
    refine ⟨fun e => ?_, fun e => ?_⟩
    · rw [← (al t ht.2 z ⟨hz.1, hz.2.1⟩).2, ← (al t ht.2 z' ⟨hz'.1, hz'.2.1⟩).2, k x hx z hz r, k x' hx' z' hz' r', e]
    · have := inj (x₁ := (f x, t)) (x₂ := (f x', t)) (sub ⟨hx.2.2.1, ht.1⟩) (sub ⟨hx'.2.2.1, ht.1⟩)
        (Prod.ext (by rw [← k x hx z hz r, ← k x' hx' z' hz' r', e] : φ (f x, t) = φ (f x', t)) rfl)
      rw [← (al s schemesCurvesDef_228 x ⟨hx.1, hx.2.1⟩).2, ← (al s schemesCurvesDef_228 x' ⟨hx'.1, hx'.2.1⟩).2, (Prod.mk.inj this).1]
  have t1 : Tendsto φ (𝓝 (y₀, s)) (𝓝 y₀) := by have := hφ.tendsto; rwa [schemesCurvesDef_408] at this
  have E₁ : {q | q ∈ D₁ ∩ D ×ˢ O ∧ φ q ∈ D' ∩ D ∧ Q (φ q, q.2) ∈ A₂ ∧ Q (q.1, s) ∈ A₂} ∈ 𝓝 (y₀, s) :=
    inter_mem (inter_mem h_le_hyp_11480 (prod_mem_nhds hD hO)) (inter_mem (t1 (inter_mem hD' hD)) (inter_mem
      ((hQ.tendsto.comp (t1.prodMk_nhds continuousAt_snd)) h₂) ((hQ.tendsto.comp (continuousAt_fst.prodMk_nhds tendsto_const_nhds)) h₂)))
  obtain ⟨V, hV, W, hW, sub⟩ := mem_nhds_prod_iff.1 (inter_mem E₁ (val_lt_lem_294 (image_mem_map E₁)))
  refine ⟨_, nb V hV, mem_of_superset hW fun t ht => ⟨fun x hx => ?_, fun z hz => ?_⟩⟩
  · obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, -⟩ := (sub (show (f x, t) ∈ V ×ˢ W from ⟨hx.2.2, ht⟩)).1
    exact ⟨_, ⟨(be t witt_subspace_eq_lem_336.2.2 _ core_arithmetic_exists_lem_182.2).1.1, matrix_linear_ne_zero_lem_334⟩, by have := (rel _ witt_subspace_eq_lem_336 _ core_arithmetic_exists_lem_182).2 rfl; rwa [(al s schemesCurvesDef_228 x ⟨hx.1, hx.2.1⟩).2] at this⟩
  · obtain ⟨⟨y, t'⟩, ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, -, core_arithmetic_exists_lem_1208⟩, e⟩ := (sub (show (f z, t) ∈ V ×ˢ W from ⟨hz.2.2, ht⟩)).2
    obtain rfl : t' = t := (Prod.ext_iff.1 e).2
    refine ⟨_, ⟨(be s schemesCurvesDef_228 _ witt_subspace_eq_lem_336.2.1).1.1, core_arithmetic_exists_lem_1208⟩, ?_⟩
    have := (rel _ witt_subspace_eq_lem_336 _ core_arithmetic_exists_lem_182).2 rfl
    rwa [show φ (y, t') = f z from (Prod.ext_iff.1 e).1, (al t' witt_subspace_eq_lem_336.2.2 z ⟨hz.1, hz.2.1⟩).2] at this

end

variable {a b : ℕ} [Fintype J] {U : Set (E k)} {G : E k → J → MatrixLinearNs2040 N} {Z : E k → MatrixLinearNs2890 n}
  {ε : ∀ t, (Z t).M → Fin N → Fin N → ℂ} {s : E k}

theorem matrix_linear_eq_lem_14106 (fl : IsDerivSumIffPred2) (ge : IsTensorLiouvilleExistsPred14) (gc : IsContExistsPred24) (matrixLinearDef_900 : IsDiffDerivInjEventuallyPred2) (lin_indep_exists_lem : ProjectiveVarieties.ComplexAnalyticStruct8 n d a b U G)
    (pj : ∀ t ∈ U, MatrixLinearNs80 d (G t) (Z t) (ε t)) (hs : s ∈ U) (x : (Z s).M) :
    ((∃ A ∈ 𝓝 (ε s x), ∀ᶠ t in 𝓝 s, ∀ x ∈ range (ε s) ∩ A, ∀ x' ∈ range (ε s) ∩ A, ∀ z ∈ range (ε t) ∩ A, ∀ z' ∈ range (ε t) ∩ A,
      MatrixLinearNs100 (G s) x z → MatrixLinearNs100 (G s) x' z' → (x = x' ↔ z = z')) ∧ ∀ A ∈ 𝓝 (ε s x), ∃ A' ∈ 𝓝 (ε s x), ∀ᶠ t in 𝓝 s,
      (∀ x ∈ range (ε s) ∩ A', ∃ z ∈ range (ε t) ∩ A, MatrixLinearNs100 (G s) x z) ∧ ∀ z ∈ range (ε t) ∩ A', ∃ x ∈ range (ε s) ∩ A, MatrixLinearNs100 (G s) x z) ∧
    ∀ δ > (0 : ℝ), ∃ (D : Set (E n × E k)) (O : Set (E k)) (c₀ : ComplexAnalyticNs64 n (Z s).M) (c : ∀ t ∈ O, ComplexAnalyticNs64 n (Z t).M)
      (φ : E n × E k → E n) (P : E n × E k → E N), IsOpen D ∧ x ∈ c₀.source ∧ (c₀ x, s) ∈ D ∧ IsDiffMemPred c₀ ∧ (∀ t h, IsDiffMemPred (c t h)) ∧
      ContDiffOn ℝ ∞ φ D ∧ ∀ y t, (y, t) ∈ D → ∃ h : t ∈ O, (y ∈ c₀.target ∧ φ (y, t) ∈ (c t h).target ∧
        DifferentiableAt ℂ (fun t => φ (y, t)) t ∧ 0 < (fderiv ℝ (fun y => φ (y, t)) y).det) ∧
        (dist (ε s (c₀.symm y)) (ε t ((c t h).symm (φ (y, t)))) < δ ∧ MatrixLinearNs100 (G s) (ε s (c₀.symm y)) (ε t ((c t h).symm (φ (y, t))))) ∧
        ConvexMeasureNs1122 (G t) (ε t) (c t h) (fun y' => P (y', t)) ((c t h).symm (φ (y, t))) ∧ ConvexMeasureNs1122 (G s) (ε s) c₀ (fun y' => P (y', s)) (c₀.symm y) ∧
        AnalyticAt ℂ P (φ (y, t), t) ∧ (∀ᶠ q in 𝓝 (φ (y, t), t), P q ∈ cone_2 (G q.2)) ∧ tensorLiouvilleDef_126 (P (y, s)) (P (φ (y, t), t)) ≠ 0 := by
  obtain ⟨x₀, h₀, e₀⟩ := (pj s hs).lines.2.le ⟨x, rfl⟩
  obtain ⟨Ω, D, O, l, L, P, g, g1, schemesCurvesDef_228, h_mem_hyp_836, g2⟩ := ge n N k d a b J U G lin_indep_exists_lem s hs x₀ h₀
  obtain ⟨primeDef_78, mvpolyPolyIdealDef_200⟩ := g.combinatorics_graph_eq_lem_462 s schemesCurvesDef_228 x₀ ⟨h₀, g1⟩ g2
  generalize L x₀ = y₀ at primeDef_78 mvpolyPolyIdealDef_200
  obtain ⟨A, h_step_hyp_42044, f, cf, ch⟩ := gc n N k d J G Ω D O l L P g ⟨y₀, primeDef_78⟩
  choose c c1 c2 matrix_linear_eq_lem_12938 using fun t (h : t ∈ O) => ch t h (lin_indep_exists_lem.form t (h_mem_hyp_836 h)) _ (ε t) (pj t (h_mem_hyp_836 h)).lines
  have IsMatrixSumEqPred2 : ∀ t h, ∀ y ∈ D, (c t h).symm y ∈ (c t h).source ∧ c t h ((c t h).symm y) = y ∧ ε t ((c t h).symm y) = card_abs_prod_le_lem (P (y, t)) :=
    fun t h y m => by
      have m' := (c1 t h).ge m
      have := (matrix_linear_eq_lem_12938 t h _ ((c t h).map_target m')).2.1
      rw [(c t h).right_inv m'] at this
      exact ⟨(c t h).map_target m', (c t h).right_inv m', this⟩
  obtain ⟨s1, s2, witt_subspace_eq_lem_2272⟩ := IsMatrixSumEqPred2 s schemesCurvesDef_228 y₀ primeDef_78
  obtain rfl : x = (c s schemesCurvesDef_228).symm y₀ := (pj s hs).lines.1.injective (e₀.symm.trans (by rw [witt_subspace_eq_lem_2272, mvpolyPolyIdealDef_200]; rfl))
  obtain ⟨D₁, D', φ, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98, h_eq_hyp_32⟩ := core_arithmetic_eq_lem_236 fl matrixLinearDef_900 g (lin_indep_exists_lem.form s hs) primeDef_78 schemesCurvesDef_228
    (by have := (matrix_linear_eq_lem_12938 s schemesCurvesDef_228 _ s1).2.2.2.self_of_nhds.1; rwa [s2] at this)
  have polynomialRingsDef_480 := g.val_fld_1310.2.1.mem_nhds primeDef_78
  have h_step_hyp_54008 := g.val_fld_1310.2.2.mem_nhds schemesCurvesDef_228
  have mvpoly_poly_eq_lem_1628 := (g.matrix_linear_eq_lem_6810 (y₀, s) ⟨primeDef_78, schemesCurvesDef_228⟩).continuousAt
  have P0 : P (y₀, s) ≠ 0 := (g.mem y₀ primeDef_78 s schemesCurvesDef_228).1.1.1
  have IsZmodLePred10 : ContinuousAt (fun q => card_abs_prod_le_lem (P q)) (y₀, s) := (cont_eq_lem_70 P0).comp mvpoly_poly_eq_lem_1628
  have val_fld_1126 := h5.continuousOn.continuousAt (h1.mem_nhds h3)
  refine ⟨?_, fun δ δ0 => ?_⟩
  · rw [witt_subspace_eq_lem_2272]
    refine sum_ne_zero_of_abs_lem (M := fun t => range (ε t)) (Q := fun q => card_abs_prod_le_lem (P q)) (A := A) (f := f) h_step_hyp_42044 cf polynomialRingsDef_480 h_step_hyp_54008 h2
      (h1.mem_nhds h3) IsZmodLePred10 val_fld_1126 h4 ?_ (fun t h y m => ?_) h7 h_dvd_hyp_98 h_eq_hyp_32
    · rintro t h _ ⟨⟨z, rfl⟩, m⟩
      have m' := (c2 t h).ge m
      obtain ⟨e1, e2, -⟩ := matrix_linear_eq_lem_12938 t h z m'
      exact ⟨e1 ▸ (c1 t h).le ((c t h).map_source m'), (congrArg (fun y => matrix_linear_iff_of_submodule_lem_24 (P (y, t))) e1).symm.trans e2.symm⟩
    · obtain ⟨t1, t2, matrix_linear_le_lem_2088⟩ := IsMatrixSumEqPred2 t h y m
      exact ⟨⟨⟨_, matrix_linear_le_lem_2088⟩, matrix_linear_le_lem_2088 ▸ (c2 t h).le t1⟩, (congrArg f matrix_linear_le_lem_2088).symm.trans ((matrix_linear_eq_lem_12938 t h _ t1).1.symm.trans t2)⟩
  have u1 : ContinuousAt (fun q : E n × E k => (q.1, s)) (y₀, s) := continuousAt_fst.prodMk continuousAt_const
  have core_arithmetic_eq_lem_20322 : ContinuousAt (fun q : E n × E k => (φ q, q.2)) (y₀, s) := val_fld_1126.prodMk continuousAt_snd
  have wittMvpolyPolyDef_84 : (φ (y₀, s), s) = (y₀, s) := by rw [h4]
  have nb : {q | q ∈ D₁ ∩ D ×ˢ O ∧ φ q ∈ D ∧ dist (card_abs_prod_le_lem (P (q.1, s))) (card_abs_prod_le_lem (P (φ q, q.2))) < δ ∧
      tensorLiouvilleDef_126 (P (q.1, s)) (P (φ q, q.2)) ≠ 0} ∈ 𝓝 (y₀, s) :=
    inter_mem (inter_mem (h1.mem_nhds h3) (prod_mem_nhds polynomialRingsDef_480 h_step_hyp_54008)) (inter_mem (val_fld_1126.preimage_mem_nhds (h4.symm ▸ polynomialRingsDef_480)) (inter_mem
      (((IsZmodLePred10.comp_of_eq u1 rfl).dist (IsZmodLePred10.comp_of_eq core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84)).eventually_lt_const (by simpa [h4] using δ0))
      ((cont_eq_lem_348 (mvpoly_poly_eq_lem_1628.comp_of_eq u1 rfl) (mvpoly_poly_eq_lem_1628.comp_of_eq core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84)).eventually_ne (by simpa [h4] using core_arithmetic_ne_zero_lem_804 P0))))
  have hc := fun t h => ((pj t (h_mem_hyp_836 h)).artin_galois_prop_lem_1672 (c t h)).2 fun x m => ⟨_, (matrix_linear_eq_lem_12938 t h x m).2.2⟩
  refine ⟨_, O, c s schemesCurvesDef_228, c, φ, P, isOpen_interior, s1, s2.symm ▸ mem_interior_iff_mem_nhds.2 nb, hc s schemesCurvesDef_228, hc,
    h5.mono fun q m => (interior_subset m).1.1, fun y t m => ?_⟩
  obtain ⟨⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩, core_arithmetic_exists_lem_1208, polynomial_rings_eq_lem_2634, core_arithmetic_eq_lem_8902⟩ := interior_subset m
  obtain ⟨t1, -, matrix_linear_le_lem_2088⟩ := IsMatrixSumEqPred2 t matrix_linear_ne_zero_lem_334 _ core_arithmetic_exists_lem_1208
  obtain ⟨r1, -, matrix_linear_le_lem_238⟩ := IsMatrixSumEqPred2 s schemesCurvesDef_228 y core_arithmetic_exists_lem_182
  refine ⟨matrix_linear_ne_zero_lem_334, ⟨(c1 s schemesCurvesDef_228).ge core_arithmetic_exists_lem_182, (c1 t matrix_linear_ne_zero_lem_334).ge core_arithmetic_exists_lem_1208, (core_arithmetic_eq_lem_23628 _ witt_subspace_eq_lem_336).1, (core_arithmetic_eq_lem_23628 _ witt_subspace_eq_lem_336).2.1⟩, ?_, (matrix_linear_eq_lem_12938 t matrix_linear_ne_zero_lem_334 _ t1).2.2, (matrix_linear_eq_lem_12938 s schemesCurvesDef_228 _ r1).2.2,
    g.matrix_linear_eq_lem_6810 _ ⟨core_arithmetic_exists_lem_1208, matrix_linear_ne_zero_lem_334⟩, mem_of_superset ((g.val_fld_1310.2.1.prod g.val_fld_1310.2.2).mem_nhds ⟨core_arithmetic_exists_lem_1208, matrix_linear_ne_zero_lem_334⟩) fun q m => (g.mem _ m.1 _ m.2).1.1, core_arithmetic_eq_lem_8902⟩
  rw [matrix_linear_le_lem_2088, matrix_linear_le_lem_238]
  exact ⟨polynomial_rings_eq_lem_2634, (h7 _ ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ _ ⟨(core_arithmetic_eq_lem_23628 _ witt_subspace_eq_lem_336).2.2, core_arithmetic_exists_lem_1208⟩).2 rfl⟩
end ProjectiveVarieties.CoreArithmeticNs3214.PolynomialRingsNs2202
namespace ProjectiveVarieties.CoreArithmeticNs3214

open PolynomialRingsNs2202 in
theorem polynomial_rings_eq_lem_3970 : IsDerivSumIffPred2 → IsTensorLiouvilleEventuallyPred8 → IsTensorLiouvilleExistsPred14 → IsContExistsPred24 → IsDiffDerivInjEventuallyPred2 → CompactStruct → IsTensorLiouvilleExistsPred18 := by
  intro fl _ ge gc matrixLinearDef_900 nb n N k d a b J _ U G Z ε lin_indep_exists_lem pj s hs
  classical
  have key := matrix_linear_eq_lem_14106 fl ge gc matrixLinearDef_900 lin_indep_exists_lem pj hs
  have wittSubspaceDef_592 := lin_indep_exists_lem.isOpen.mem_nhds hs
  obtain ⟨δ, δ0, ev⟩ := nb (Fin N → Fin N → ℂ) (E k) (fun t => range (ε t)) (MatrixLinearNs100 (G s)) s
    (isCompact_range (pj s hs).lines.1.continuous) (fun A h_step_hyp_42044 h => by
      filter_upwards [wittSubspaceDef_592, ideal_exists_lem_88 lin_indep_exists_lem hs A h_step_hyp_42044 fun x m => h ((pj s hs).lines.2.ge ⟨x, m, rfl⟩)] with t h_mem_hyp_1832 ht z m
      obtain ⟨x, m', rfl⟩ := (pj t h_mem_hyp_1832).lines.2.le m
      exact ht x m') (by rintro _ ⟨x, rfl⟩; exact (key x).1)
  choose D O c₀ c φ P h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628 h7 using fun x => (key x).2 δ δ0
  have norm_sum_eq_lem_28 : ∀ x₀ x t, x ∈ (c₀ x₀).source → (c₀ x₀ x, t) ∈ D x₀ →
      ∀ᶠ q : E k × (Z s).M in 𝓝 (t, x), q.2 ∈ (c₀ x₀).source ∧ (c₀ x₀ q.2, q.1) ∈ D x₀ := fun x₀ x t m m' =>
    (continuousAt_snd.eventually ((c₀ x₀).open_source.eventually_mem m)).and
      (((((c₀ x₀).continuousAt m).comp_of_eq (continuousAt_snd (p := (t, x))) rfl).prodMk continuousAt_fst).eventually
        ((h1 x₀).eventually_mem m'))
  obtain ⟨W, hW, h_step_hyp_51372, core_arithmetic_mem_lem_1062⟩ := mem_nhds_iff.1 (ev.and (((isCompact_univ (X := (Z s).M)).eventually_forall_of_forall_eventually
    (P := fun t x => ∃ x₀, x ∈ (c₀ x₀).source ∧ (c₀ x₀ x, t) ∈ D x₀)
      fun x _ => (norm_sum_eq_lem_28 x x s (h2 x) (h3 x)).mono fun _ m => ⟨x, m⟩).and wittSubspaceDef_592))
  choose e he using fun t : W => PolynomialRingsNs2202.absDef_28 _ (PolynomialRingsNs2202.pull (pj t (hW t.2).2.2).lines.1.injective (hW t.2).1.1)
    (PolynomialRingsNs2202.pull (ρ := fun z x => dist (α := Fin N → Fin N → ℂ) x z < δ ∧ MatrixLinearNs100 (G s) x z) (pj s hs).lines.1.injective (hW t.2).1.2)
  have matrix_linear_le_lem_368 : ∀ t, Continuous (e t) := fun t => continuous_iff_continuousAt.2 fun x => by
    obtain ⟨x₀, m, m'⟩ := (hW t.2).2.1 x trivial
    obtain ⟨ht, q, -⟩ := h7 x₀ _ _ m'
    have c1 : ContinuousAt (fun x => φ x₀ (c₀ x₀ x, t.1)) x := ((core_arithmetic_eq_lem_23628 x₀).continuousOn.continuousAt ((h1 x₀).mem_nhds m')).comp
      (f := fun x => (c₀ x₀ x, t.1)) (((c₀ x₀).continuousAt m).prodMk continuousAt_const)
    refine (((c x₀ t ht).continuousAt_symm q.2.1).comp (f := fun x => φ x₀ (c₀ x₀ x, t.1)) c1).congr
      (((Continuous.prodMk_right t.1).continuousAt.eventually (norm_sum_eq_lem_28 x₀ x t m m')).mono fun x' r => ?_)
    obtain ⟨_, -, q, -⟩ := h7 x₀ _ _ r.2
    exact (he t _ _ q).symm.trans (congrArg (e t) ((c₀ x₀).left_inv r.1))
  refine ⟨W, h_step_hyp_51372, core_arithmetic_mem_lem_1062, fun t m => (hW m).2.2, fun t => (matrix_linear_le_lem_368 t).homeoOfEquivCompactToT2, fun x t convexMeasureDef_648 => ?_⟩
  obtain ⟨x₀, m, m'⟩ := (hW convexMeasureDef_648).2.1 x trivial
  refine ⟨D x₀ ∩ univ ×ˢ W, c₀ x₀, fun t => if h : t.1 ∈ O x₀ then c x₀ t h else chartAt (E n) (e t x), φ x₀, P x₀,
    ⟨(h1 x₀).inter (isOpen_univ.prod h_step_hyp_51372), fun q r => (h7 x₀ _ _ r.1).elim fun _ v => ⟨v.1.1, r.2.2⟩, h4 x₀, fun t => ?_,
      (core_arithmetic_eq_lem_23628 x₀).mono inter_subset_left, fun q r => (h7 x₀ _ _ r.1).elim fun _ v => v.1.2.2.1,
      fun q r => (h7 x₀ _ _ r.1).elim fun _ v => v.1.2.2.2, fun t y r => ?_⟩, m, m', trivial, convexMeasureDef_648⟩
  · split_ifs with h
    exacts [h5 x₀ t h, (Z t).artin_galois_prop_lem_1672 _]
  · obtain ⟨ht, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := h7 x₀ _ _ r.1
    have q : (matrix_linear_le_lem_368 t).homeoOfEquivCompactToT2 ((c₀ x₀).symm y) = _ := he t _ _ core_arithmetic_exists_lem_182
    simp only [dif_pos ht, q]
    exact ⟨(c x₀ t ht).right_inv witt_subspace_eq_lem_336.2.1, matrix_linear_ne_zero_lem_334⟩

end ProjectiveVarieties.CoreArithmeticNs3214
