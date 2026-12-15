import Proofs.ConvexMeasure.CoreArithmeticNs3214DiffSumEventually
set_option autoImplicit false
noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder

namespace ProjectiveVarieties.CoreArithmeticNs3214
namespace MatrixLinearNs238
section
variable {B V : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup V] [NormedSpace ℂ V] {n : ℕ} {y : B}
theorem deriv_eq_lem_716 {φ : B → B} (h : ContDiffAt ℝ ∞ φ y) : ContDiffAt ℝ ∞ (fderiv ℝ φ) y := h.fderiv_right (le_of_eq rfl)
theorem artin_galois_eq_lem_8278 {Γ : (B →L[ℝ] B) → V →L[ℂ] V} (hΓ : ContDiff ℝ ∞ Γ) {φ ψ : B → B} {R : B → V →L[ℂ] V} (h1 : ContDiffAt ℝ ∞ φ y) (h2 : ContDiffAt ℝ ∞ ψ (φ y))
    (h3 : ContDiffAt ℝ ∞ R (φ y)) : ContDiffAt ℝ ∞ (fun y => Γ (fderiv ℝ φ y) * R (φ y) * Γ (fderiv ℝ ψ (φ y))) y :=
  ((hΓ.contDiffAt.comp y (deriv_eq_lem_716 h1)).mul (h3.comp y h1)).mul (hΓ.contDiffAt.comp y ((deriv_eq_lem_716 h2).comp y h1))
variable {g : B → Matrix (Fin n) (Fin n) ℂ}
theorem matrix_eq_lem_98 {A : B → (Fin n → ℂ) →L[ℝ] Fin n → ℂ} (hA : ContDiffAt ℝ ∞ A y) (hg : ∀ j k, ContDiffAt ℝ ∞ (fun z => g z j k) y) (j k : Fin n) :
    ContDiffAt ℝ ∞ (fun z => ((Matrix.of fun i j => A z (Pi.single j 1) i)ᵀ * g z * (Matrix.of fun i j => A z (Pi.single j 1) i).map (starRingEnd ℂ)) j k) y := by
  have e : ∀ i j, ContDiffAt ℝ ∞ (fun z => A z (Pi.single j 1) i) y := fun i j => contDiffAt_pi.1 (hA.clm_apply contDiffAt_const) i
  simp only [Matrix.mul_apply, transpose_apply, Matrix.map_apply, of_apply]
  exact ContDiffAt.sum fun l _ => (ContDiffAt.sum fun i _ => (e i j).mul (hg i l)).mul (conjCLE.contDiff.contDiffAt.comp y (e l k))
theorem det_eq_lem_178 (hg : ∀ j k, ContDiffAt ℝ ∞ (fun z => g z j k) y) : ContDiffAt ℝ ∞ (fun z => (g z).det) y := by
  simp only [det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => hg _ _)
theorem sum_prod_eq_lem_114 (hg : ∀ j k, ContDiffAt ℝ ∞ (fun z => g z j k) y) (p : (g y).PosDef) (j k : Fin n) : ContDiffAt ℝ ∞ (fun z => (g z)⁻¹ j k) y := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
  refine ((det_eq_lem_178 hg).inv p.det_pos.ne').mul (det_eq_lem_178 fun a b => ?_)
  simp only [updateRow_apply]
  split_ifs
  · exact contDiffAt_const
  · exact hg a b
theorem sum_eq_lem_2634 (c : ℂ) {X : B → V →L[ℂ] V} (h : ContDiffAt ℝ ∞ X y) : ContDiffAt ℝ ∞ (fun z => c • X z) y := h.const_smul c
theorem sum_eq_lem_1032 {f : B → Fin n → Fin n → ℂ} (hf : ∀ j k, ContDiffAt ℝ ∞ (fun z => f z j k) y) (c : ℂ) (X : Fin n → Fin n → V →L[ℂ] V) :
    ContDiffAt ℝ ∞ (fun z => c • ∑ j, ∑ k, f z j k • X j k) y :=
  sum_eq_lem_2634 c (ContDiffAt.sum fun j _ => ContDiffAt.sum fun k _ => (hf j k).smul contDiffAt_const)
theorem poly_sum_mem_lem_4 {T : B → V →L[ℂ] V} (h : ContDiffAt ℝ ∞ T y) (s : Finset ℕ) (c : ℕ → ℂ) (p : ℕ → Polynomial ℂ) :
    ContDiffAt ℝ ∞ (fun z => ∑ k ∈ s, c k • Polynomial.aeval (T z) (p k)) y := by
  simp only [Polynomial.aeval_eq_sum_range]
  exact ContDiffAt.sum fun k _ => sum_eq_lem_2634 _ (ContDiffAt.sum fun i _ => sum_eq_lem_2634 _ (h.pow i))
theorem card_le_of_mvpoly_poly_lem_20 {σ : Matrix (Fin n) (Fin n) ℂ → V →L[ℂ] V} (h : ∀ y : Fin n → Fin n → ℂ, (∀ j k, ContDiffAt ℝ ∞ (fun z : Fin n → Fin n → ℂ => Matrix.of z j k) y) →
    (Matrix.of y).PosDef → ContDiffAt ℝ ∞ (fun z => σ (Matrix.of z)) y) : ContinuousOn σ {g | g.PosDef} := fun g p =>
  (h g (fun j k => contDiffAt_pi.1 (contDiffAt_pi.1 contDiffAt_id j) k) p).continuousAt.continuousWithinAt
theorem matrix_linear_eventually_lem_132 {M : Type} [TopologicalSpace M] (c c' : OpenPartialHomeomorph M B) {x : M} (h : x ∈ c.source) (h' : x ∈ c'.source) {P : B → Prop}
    (p : ∀ x ∈ c.source ∩ c'.source, P (c x)) : ∀ᶠ y in 𝓝 (c x), P y := by
  filter_upwards [(c.isOpen_inter_preimage_symm c'.open_source).mem_nhds ⟨c.map_source h, by simpa [c.left_inv h] using h'⟩] with y m
  exact c.right_inv m.1 ▸ p _ ⟨c.map_target m.1, m.2⟩
theorem val_exists_lem_92 {R : Type} [Monoid R] {a b X Y : R} (i : a * b = 1) (h : a * X = Y * a) : a * X * b = Y := by rw [h, mul_assoc, i, mul_one]
end

variable {B V : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup V] [NormedSpace ℂ V] {n : ℕ} (G : ConvexMeasureNs1070 n V) {g : B → CoreArithmeticNs1920 n} {y : B}
theorem matrix_linear_eq_lem_4150 (hg : ∀ j k, ContDiffAt ℝ ∞ (fun z => g z j k) y) (p : (g y).PosDef) :
    ContDiffAt ℝ ∞ (fun z => G.L (g z)) y ∧ ContDiffAt ℝ ∞ (fun z => G.Λ (g z)) y ∧ ContDiffAt ℝ ∞ (fun z => G.σ (g z)) y := by
  have h1 : ContDiffAt ℝ ∞ (fun z => G.L (g z)) y := sum_eq_lem_1032 (f := fun z j k => g z j k) hg I fun j k => G.a j * G.b k
  have h2 : ContDiffAt ℝ ∞ (fun z => G.Λ (g z)) y := sum_eq_lem_1032 (f := fun z j k => (g z)⁻¹ k j) (fun j k => sum_prod_eq_lem_114 hg p k j) (-I) fun j k => G.b' k * G.a' j
  have h3 : ContDiffAt ℝ ∞ (fun z => G.T (g z)) y := contDiffAt_const.add (sum_eq_lem_2634 I (h1.sub h2))
  exact ⟨h1, h2, poly_sum_mem_lem_4 h3 (Finset.range (n + 1)) (fun k => (-1) ^ k) fun k => Lagrange.basis (Finset.range (n + 1)) (coreArithmeticDef_22 n) k⟩
end MatrixLinearNs238
open MatrixLinearNs238

theorem matrix_linear_eq_lem_4506 : PolynomialRingsNs260 → IsPolynomialRingsEqPred600 → IsConvexMeasureMemPred10 → IsConvexMeasureExistsPred86 := by
  intro l d1 d3 n V _ _ _ G Z
  obtain ⟨c1, -, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, -⟩ := d1 n Z
  obtain ⟨g1, g2, coreArithmeticDef_2204, -, -, artin_galois_eq_lem_4184⟩ := l.G2 n V G
  obtain ⟨-, -, -, linear_recurrence_eq_lem_844, h_step_hyp_47786, val_fld_1420, -⟩ := l.ArtinGaloisNs2546 n V G
  have core_arithmetic_le_lem_4728 : ∀ c : ComplexAnalyticNs64 n Z.M, IsDetLtPred c → ∀ y ∈ c.target, G.Γ (toP c y) * G.Γ (convexMeasureDef_260 c y) = 1 := fun c s y m => by rw [← g2, (matrix_linear_eq_lem_12938 c s y m).2.1, g1]
  have core_arithmetic_le_lem_2850 : ∀ c : ComplexAnalyticNs64 n Z.M, IsDetLtPred c → ∀ y ∈ c.target, G.Γ (convexMeasureDef_260 c y) * G.Γ (toP c y) = 1 := fun c s y m => by rw [← g2, (matrix_linear_eq_lem_12938 c s y m).1, g1]
  have polynomial_rings_prop_of_matrix_det_lem_6 : ∀ (a : Z.M → V →L[ℂ] V) (c : ComplexAnalyticNs64 n Z.M), IsDetLtPred c → ∀ y ∈ c.target, (∃ c', IsDetLtPred c' ∧ c.symm y ∈ c'.source ∧ ContDiffAt ℝ ∞ (G.convexMeasureDef_672 a c') (c' (c.symm y))) →
      ContDiffAt ℝ ∞ (G.convexMeasureDef_672 a c) y := by
    rintro a c s y m ⟨c', s', m', h⟩
    have h1 := (combinatoricsGraphDef_634 c c' s s' _ ⟨c.map_target m, m'⟩).1
    have e := matrix_linear_eventually_lem_132 c c' (c.map_target m) m' (P := fun y => G.convexMeasureDef_672 a c y =
        G.Γ (fderiv ℝ (c' ∘ c.symm) y) * G.convexMeasureDef_672 a c' ((c' ∘ c.symm) y) * G.Γ (fderiv ℝ (c ∘ c'.symm) ((c' ∘ c.symm) y))) fun x k => by
      simp only [Function.comp_apply, ConvexMeasureNs1070.convexMeasureDef_672, c.left_inv k.1, c'.left_inv k.2, (combinatoricsGraphDef_634 c c' s s' x k).2.2.1, (combinatoricsGraphDef_634 c' c s' s x k.symm).2.2.2.1, g2, mul_assoc, mvpoly_poly_eq_lem_4]
    rw [c.right_inv m] at h1 e
    exact (artin_galois_eq_lem_8278 coreArithmeticDef_2204 h1 (combinatoricsGraphDef_634 c' c s' s _ ⟨m', c.map_target m⟩).1 h).congr_of_eventuallyEq e
  have loc : ∀ a : Z.M → V →L[ℂ] V, (∀ c : ComplexAnalyticNs64 n Z.M, IsDiffMemPred c → ∀ y ∈ c.target, ContDiffAt ℝ ∞ (G.convexMeasureDef_672 a c) y) → IsConvexMeasureEventuallyPred26 (G.convexMeasureDef_672 a) := fun a h x =>
    ⟨_, Z.artin_galois_prop_lem_1672 x, mem_chart_source _ x, eventually_of_mem (chart_target_mem_nhds _ x) (h _ (Z.artin_galois_prop_lem_1672 x))⟩
  have core_arithmetic_mem_lem_1114 : ∀ (a : Z.M → V →L[ℂ] V) (F : ComplexAnalyticNs64 n Z.M → E n → V →L[ℂ] V), (∀ c, IsDiffMemPred c → ∀ y ∈ c.target, G.convexMeasureDef_672 a c y = F c y ∧ ContDiffAt ℝ ∞ (F c) y) →
      IsConvexMeasureEventuallyPred26 (G.convexMeasureDef_672 a) := fun a F h => loc a fun c s y m => (h c s y m).2.congr_of_eventuallyEq (eventually_of_mem (c.open_target.mem_nhds m) fun z k => (h c s z k).1)
  have matrixLinearDef_284 : ∀ c : ComplexAnalyticNs64 n Z.M, IsDetLtPred c → ∀ y ∈ c.target, G.convexMeasureDef_672 (fun _ => G.h) c y = G.h := fun c s y m => val_exists_lem_92 (core_arithmetic_le_lem_4728 c s y m) (by
    rw [val_fld_1420, mul_sub, sub_mul, (linear_recurrence_eq_lem_844 (toP c y) (.id ℝ _) (.id ℝ _) rfl).1, mul_smul_comm, smul_mul_assoc, mul_one, one_mul])
  have matrixLinearDef_1332 : ∀ c : ComplexAnalyticNs64 n Z.M, IsDiffMemPred c → ∀ y ∈ c.target, G.convexMeasureDef_672 (fun _ => G.N) c y = G.N := fun c s y m => val_exists_lem_92 (core_arithmetic_le_lem_4728 c (c1 c s).1 y m) (by
    rw [h_step_hyp_47786, mul_smul_comm, smul_mul_assoc, (linear_recurrence_eq_lem_844 (toP c y) (MatrixLinearNs1444 n) (MatrixLinearNs1444 n) (ContinuousLinearMap.ext fun w => (((c1 c s).2 y m).1 w).symm)).1])
  have polynomial_rings_iff_lem_48 := fun (c : ComplexAnalyticNs64 n Z.M) (s : IsDiffMemPred c) y (m : y ∈ c.target) =>
    (l.ArtinGaloisNs678 n V G _ (Z.pos (c.symm y))).2.2.2.2.2.2.2 (toP c y) ((c1 c s).2 y m).1 (matrix_linear_eq_lem_12938 c (c1 c s).1 y m).2.2.ne'
  have coreArithmeticDef_1832 : ∀ c : ComplexAnalyticNs64 n Z.M, IsDiffMemPred c → ∀ y ∈ c.target, ∀ j k, ContDiffAt ℝ ∞ (fun z => convexMeasureDef_610 Z.g c z j k) y := fun c s y m j k => by
    obtain ⟨c', θ, s', m', p⟩ := Z.tensorLiouvilleDef_76 (c.symm y)
    have h1 := (combinatoricsGraphDef_634 c c' (c1 c s).1 (c1 c' s').1 _ ⟨c.map_target m, m'⟩).1
    have e := matrix_linear_eventually_lem_132 c c' (c.map_target m) m' (P := fun y => convexMeasureDef_610 Z.g c y j k = pull (fderiv ℝ (c' ∘ c.symm) y) (convexMeasureDef_610 Z.g c' ((c' ∘ c.symm) y)) j k) fun x q => by
      rw [Function.comp_apply, c.left_inv q.1, (d3 n Z c c' x s s' q.1 q.2).2.2.2]
      rfl
    rw [c.right_inv m] at h1 e
    have h2 := ((l.E8 n V G).1 _ θ _ p).self_of_nhds.1
    exact (matrix_eq_lem_98 (g := fun z => convexMeasureDef_610 Z.g c' ((c' ∘ c.symm) z)) (deriv_eq_lem_716 h1) (fun a b => ContDiffAt.comp (g := fun z => convexMeasureDef_610 Z.g c' z a b) y (h2 a b) h1) j k).congr_of_eventuallyEq e
  have contDef_18 : ∀ c : ComplexAnalyticNs64 n Z.M, IsDiffMemPred c → ∀ y ∈ c.target, G.convexMeasureDef_672 (fun x => G.L (Z.g x)) c y = G.L (convexMeasureDef_610 Z.g c y) ∧ G.convexMeasureDef_672 (fun x => G.Λ (Z.g x)) c y = G.Λ (convexMeasureDef_610 Z.g c y) ∧
      G.convexMeasureDef_672 (fun x => G.σ (Z.g x)) c y = G.σ (convexMeasureDef_610 Z.g c y) := fun c s y m =>
    ⟨val_exists_lem_92 (core_arithmetic_le_lem_4728 c (c1 c s).1 y m) (polynomial_rings_iff_lem_48 c s y m).2.2.1, val_exists_lem_92 (core_arithmetic_le_lem_4728 c (c1 c s).1 y m) (polynomial_rings_iff_lem_48 c s y m).2.2.2.1, val_exists_lem_92 (core_arithmetic_le_lem_4728 c (c1 c s).1 y m) (polynomial_rings_iff_lem_48 c s y m).2.2.2.2⟩
  have h_step_hyp_38604 := fun (c : ComplexAnalyticNs64 n Z.M) (s : IsDiffMemPred c) y (m : y ∈ c.target) => matrix_linear_eq_lem_4150 G (g := convexMeasureDef_610 Z.g c) (coreArithmeticDef_1832 c s y m) (polynomial_rings_iff_lem_48 c s y m).1
  refine ⟨fun a h => loc a fun c s y m => polynomial_rings_prop_of_matrix_det_lem_6 a c (c1 c s).1 y m (h _), fun c s y m => ⟨fun a => ⟨fun h => polynomial_rings_prop_of_matrix_det_lem_6 a c s y m ?_, fun u => ?_, fun a' => ?_⟩,
    val_exists_lem_92 (core_arithmetic_le_lem_4728 c s y m) ((mul_one _).trans (one_mul _).symm), matrixLinearDef_284 c s y m, fun η => val_exists_lem_92 (core_arithmetic_le_lem_4728 c s y m) (G.prop_fld_206 _ _)⟩, fun c s y m => ?_, ?_, card_le_of_mvpoly_poly_lem_20 fun y h p => (matrix_linear_eq_lem_4150 G h p).2.2⟩
  · obtain ⟨c', s', m', h'⟩ := h (c.symm y)
    exact ⟨c', (c1 c' s').1, m', h'.self_of_nhds⟩
  · have e : G.Γ (convexMeasureDef_260 c y) (G.Γ (toP c y) (u (c.symm y))) = u (c.symm y) := DFunLike.congr_fun (core_arithmetic_le_lem_2850 c s y m) _
    change G.Γ (toP c y) (a (c.symm y) (u (c.symm y))) = G.Γ (toP c y) (a (c.symm y) (G.Γ (convexMeasureDef_260 c y) (G.Γ (toP c y) (u (c.symm y)))))
    rw [e]
  · simp only [ConvexMeasureNs1070.convexMeasureDef_672, Pi.mul_apply, mul_assoc]
    rw [← mul_assoc (G.Γ (convexMeasureDef_260 c y)), core_arithmetic_le_lem_2850 c s y m, one_mul]
  · have i := core_arithmetic_le_lem_4728 c (c1 c s).1 y m
    have lin := ((c1 c s).2 y m).1
    have t := (matrix_linear_eq_lem_12938 c (c1 c s).1 y m).1
    refine ⟨(polynomial_rings_iff_lem_48 c s y m).1, coreArithmeticDef_1832 c s y m, matrixLinearDef_1332 c s y m, (contDef_18 c s y m).1, (contDef_18 c s y m).2.1, (contDef_18 c s y m).2.2, fun μ => ?_, fun w => val_exists_lem_92 i ?_, fun Ω => ?_⟩
    · have := (linear_recurrence_eq_lem_844 (toP c y) (μ (c.symm y)) (convexMeasureDef_224 μ c y) (by rw [convexMeasureDef_224, ← ContinuousLinearMap.comp_assoc, t, ContinuousLinearMap.id_comp])).2 lin
      exact ⟨val_exists_lem_92 i this.1, val_exists_lem_92 i this.2⟩
    · have e : toP c y (convexMeasureDef_910 w c y) = w (c.symm y) := DFunLike.congr_fun t _
      have := (artin_galois_eq_lem_4184 _ lin).2.2.1 (convexMeasureDef_910 w c y)
      rwa [e] at this
    · change G.Γ (toP c y) (Ω (c.symm y) • G.top) = _
      rw [map_smul, (artin_galois_eq_lem_4184 _ lin).1, smul_smul, mul_comm]
      rfl
  · simp only [List.forall_mem_cons]
    exact ⟨core_arithmetic_mem_lem_1114 _ (fun _ _ => G.N) fun c s y m => ⟨matrixLinearDef_1332 c s y m, contDiffAt_const⟩, core_arithmetic_mem_lem_1114 _ (fun _ _ => G.h) fun c s y m => ⟨matrixLinearDef_284 c (c1 c s).1 y m, contDiffAt_const⟩,
      core_arithmetic_mem_lem_1114 _ (fun c y => G.L (convexMeasureDef_610 Z.g c y)) fun c s y m => ⟨(contDef_18 c s y m).1, (h_step_hyp_38604 c s y m).1⟩, core_arithmetic_mem_lem_1114 _ (fun c y => G.Λ (convexMeasureDef_610 Z.g c y)) fun c s y m => ⟨(contDef_18 c s y m).2.1, (h_step_hyp_38604 c s y m).2.1⟩,
      core_arithmetic_mem_lem_1114 _ (fun c y => G.σ (convexMeasureDef_610 Z.g c y)) fun c s y m => ⟨(contDef_18 c s y m).2.2, (h_step_hyp_38604 c s y m).2.2⟩, fun _ h => absurd h List.not_mem_nil⟩
end ProjectiveVarieties.CoreArithmeticNs3214
