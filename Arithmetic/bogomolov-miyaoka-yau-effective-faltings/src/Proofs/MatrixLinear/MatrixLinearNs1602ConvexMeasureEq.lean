import Proofs.MatrixLinear.MilnorWoodAbsEventuallyPred14

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Arithmetic2.MilnorWood.CoreArithmeticNs56.MatrixLinearNs1602
open Hyperbolic (Space2 matrixNormSumDef)

variable {X X' : Type} {n : ℕ}

section ComplexAnalyticNs154
variable [TopologicalSpace X] (W : MatrixLinearNs626 X n)

private lemma convex_measure_eq_lem_2010 (a : ℂ) : W.ComplexAnalyticNs154 fun _ => a := fun _ _ _ => differentiableOn_const a

private lemma matrix_linear_eq_lem_4098 {f g : X → ℂ} (hf : W.ComplexAnalyticNs154 f) (hg : W.ComplexAnalyticNs154 g) : W.ComplexAnalyticNs154 fun x => f x + g x :=
  fun O σ hσ => (hf O σ hσ).add (hg O σ hσ)

private lemma schemes_curves_prop_of_matrix_lem_10 {f g : X → ℂ} (hf : W.ComplexAnalyticNs154 f) (hg : W.ComplexAnalyticNs154 g) : W.ComplexAnalyticNs154 fun x => f x * g x :=
  fun O σ hσ => (hf O σ hσ).mul (hg O σ hσ)

private lemma sum_eq_of_matrix_lem_268 {ι : Type} (s : Finset ι) {f : ι → X → ℂ} (hf : ∀ i ∈ s, W.ComplexAnalyticNs154 (f i)) :
    W.ComplexAnalyticNs154 fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convex_measure_eq_lem_2010 W 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact matrix_linear_eq_lem_4098 W (hf i (Finset.mem_insert_self _ _)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma prod_mem_lem_152 {ι : Type} (s : Finset ι) {f : ι → X → ℂ} (hf : ∀ i ∈ s, W.ComplexAnalyticNs154 (f i)) :
    W.ComplexAnalyticNs154 fun x => ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convex_measure_eq_lem_2010 W 1
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact schemes_curves_prop_of_matrix_lem_10 W (hf i (Finset.mem_insert_self _ _)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma det_eq_of_matrix_lem_218 {e : ℕ} {M : X → Matrix (Fin e) (Fin e) ℂ} (hM : ∀ a b, W.ComplexAnalyticNs154 fun x => M x a b) :
    W.ComplexAnalyticNs154 fun x => (M x).det := by
  simp only [Matrix.det_apply']
  exact sum_eq_of_matrix_lem_268 W _ fun σ _ => schemes_curves_prop_of_matrix_lem_10 W (convex_measure_eq_lem_2010 W _) (prod_mem_lem_152 W _ fun i _ => hM _ _)

private lemma matrix_linear_eq_zero_of_submodule_lem {A : Set (X → ℂ)} (hA : ∀ f ∈ A, W.ComplexAnalyticNs154 f ∧ ∀ x ∉ W.Ω, f x = 0)
    {f : X → ℂ} (hf : f ∈ Submodule.span ℂ A) : W.ComplexAnalyticNs154 f ∧ ∀ x ∉ W.Ω, f x = 0 := by
  induction hf using Submodule.span_induction with
  | mem g hg => exact hA g hg
  | zero => exact ⟨fun O σ _ => differentiableOn_const (0 : ℂ), fun _ _ => rfl⟩
  | add g g' _ _ hg hg' =>
    refine ⟨fun O σ hσ => ?_, fun x hx => by simp [hg.2 x hx, hg'.2 x hx]⟩
    exact (hg.1 O σ hσ).add (hg'.1 O σ hσ)
  | smul c g _ hg =>
    refine ⟨fun O σ hσ => ?_, fun x hx => by simp [hg.2 x hx]⟩
    exact (hg.1 O σ hσ).const_smul c

end ComplexAnalyticNs154

private lemma matrix_linear_nonempty_of_ncard_lem {π : X' → X} {s : Set X} {e : ℕ} (h : ∀ x ∈ s, (π ⁻¹' {x}).encard = e)
    {x : X} (hx : x ∈ s) : Nonempty (Fin e ≃ π ⁻¹' {x}) := by
  have hfin : (π ⁻¹' {x}).Finite := Set.finite_of_encard_eq_coe (h x hx)
  have : Finite (π ⁻¹' {x}) := hfin.to_subtype
  have hcard : Nat.card (π ⁻¹' {x}) = e := by
    rw [Nat.card_coe_set_eq, Set.ncard_def, h x hx]
    rfl
  exact ⟨(Finite.equivFinOfCardEq hcard).symm⟩

private lemma sum_mem_lem_746 {π : X' → X} {x : X} {e : ℕ} (Z : Fin e ≃ π ⁻¹' {x}) (F : X' → ℂ) :
    ∑ᶠ z ∈ π ⁻¹' {x}, F z = ∑ b, F (Z b) := by
  set t : Finset X' := Finset.univ.map ⟨fun b => (Z b : X'), Subtype.val_injective.comp Z.injective⟩ with h_step_hyp_45322
  have ht : (t : Set X') = π ⁻¹' {x} := by
    ext z
    simp only [h_step_hyp_45322, Finset.coe_map, Finset.coe_univ, Set.image_univ, Set.mem_range,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨b, rfl⟩
      exact (Z b).2
    · intro hz
      exact ⟨Z.symm ⟨z, hz⟩, by simp⟩
  have h := finsum_mem_coe_finset F t
  rw [ht] at h
  rw [h, h_step_hyp_45322, Finset.sum_map]
  rfl

private lemma sum_eq_lem_2228 {π : X' → X} {x : X} {e : ℕ} (Z : Fin e ≃ π ⁻¹' {x}) (F : X' → ℝ≥0∞) :
    ∑' z : π ⁻¹' {x}, F z = ∑ b, F (Z b) :=
  (Z.tsum_eq (fun z : π ⁻¹' {x} => F z)).symm.trans (tsum_fintype _)

variable [TopologicalSpace X]

private lemma matrix_linear_subset_lem_70 [TopologicalSpace X'] {π : X' → X} {s D : Set X}
    (hπ : IsCoveringMapOn π s) (hD : s ⊆ closure D) : π ⁻¹' s ⊆ closure (π ⁻¹' D) := by
  intro z hz
  obtain ⟨e, h_step_hyp_40174, rfl⟩ := hπ.isLocalHomeomorphOn z hz
  rw [mem_closure_iff_nhds]
  intro t ht
  obtain ⟨_, ⟨z', h_step_hyp_54856, rfl⟩, h_step_hyp_19936⟩ := mem_closure_iff_nhds.mp (hD hz) _ (e.image_mem_nhds h_step_hyp_40174 ht)
  exact ⟨z', h_step_hyp_54856, h_step_hyp_19936⟩

variable [TopologicalSpace X']

theorem matrix_linear_le_lem_442 (l : CoreArithmeticNs134) (sep : CombinatoricsGraphNs22) (U : MatrixLinearNs626 X n) (π : X' → X) (e : ℕ)
    (hU : U.IsMatrixLinearEqPred1430) (hπ : U.AbelianHeightsNs8 π e) :
    ∃ c : ℕ, ∀ ψ, U.ConvexMeasureAlgebraNs ψ → dim ((U.pull π).matrix_linear_eventually_lem_2 (ψ ∘ π)) ≤ e * dim (U.matrix_linear_eventually_lem_2 (ψ + (c : ℝ) • U.α)) := by
  classical
  have mvpoly_poly_submodule_exists_lem_6 : U.IsMvpolyPolyAbsNeZeroPred2 := hU.1
  have cover := l.cover n X X' U π e mvpoly_poly_submodule_exists_lem_6 hπ
  set P := U.pull π with hP
  have h_eq_hyp_852 := l.deriv_sum_eq_of_analytic_lem n X' P cover.1
  have h_eq_hyp_2728 := l.deriv_sum_eq_of_analytic_lem n X U mvpoly_poly_submodule_exists_lem_6
  obtain ⟨c, hc⟩ := sep n X' P cover.1
  choose! E hE using hc
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  obtain ⟨Z₀⟩ := matrix_linear_nonempty_of_ncard_lem hπ.2 hx₀
  have h_le_hyp_14048 : ∀ a, π (Z₀ a) = x₀ := fun a => (Z₀ a).2
  have h_step_hyp_51362 : ∀ a, (Z₀ a : X') ∈ P.Ω := fun a => show π (Z₀ a) ∈ U.Ω by rw [h_le_hyp_14048 a]; exact hx₀
  set ε : Fin e → X' → ℂ := fun a => E (Z₀ a) with h_step_hyp_16728
  have h_mem_hyp_64 : ∀ a, ε a ∈ P.core_arithmetic_eq_lem_244 ((c : ℝ) • P.α) := fun a => (hE _ (h_step_hyp_51362 a)).1
  have h_step_hyp_21140 : ∀ a, ∀ z ∉ P.Ω, ε a z = 0 := fun a => (h_mem_hyp_64 a).2.1
  have h_step_hyp_39336 : ∀ x ∉ U.Ω, ∀ (F : X' → ℂ) a, ∑ᶠ z ∈ π ⁻¹' {x}, F z * ε a z = 0 := by
    intro x hx F a
    refine finsum_mem_eq_zero_of_forall_eq_zero fun z hz => ?_
    have hz' : z ∉ P.Ω := fun h => hx (by rw [← show π z = x from hz]; exact h)
    rw [h_step_hyp_21140 a z hz', mul_zero]
  let T : (X' → ℂ) →ₗ[ℂ] (Fin e → X → ℂ) :=
    { toFun := fun f a x => ∑ᶠ z ∈ π ⁻¹' {x}, f z * ε a z
      map_add' := fun f g => by
        funext a x
        by_cases hx : x ∈ U.Ω
        · obtain ⟨Z⟩ := matrix_linear_nonempty_of_ncard_lem hπ.2 hx
          simp only [Pi.add_apply, sum_mem_lem_746 Z, add_mul, Finset.sum_add_distrib]
        · simp only [Pi.add_apply, h_step_hyp_39336 x hx, add_zero]
      map_smul' := fun r f => by
        funext a x
        by_cases hx : x ∈ U.Ω
        · obtain ⟨Z⟩ := matrix_linear_nonempty_of_ncard_lem hπ.2 hx
          simp only [Pi.smul_apply, smul_eq_mul, sum_mem_lem_746 Z, RingHom.id_apply, Finset.mul_sum, mul_assoc]
        · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, h_step_hyp_39336 x hx, mul_zero] }
  have hT : ∀ f a x, T f a x = ∑ᶠ z ∈ π ⁻¹' {x}, f z * ε a z := fun _ _ _ => rfl
  set D : X → ℂ := fun x => (Matrix.of fun a b => ∑ᶠ z ∈ π ⁻¹' {x}, ε a z * ε b z).det with h_step_hyp_8568
  have h_step_hyp_51738 : U.ComplexAnalyticNs154 D := det_eq_of_matrix_lem_218 U fun a b =>
    cover.2.2.2.2.2.2.1 (fun z => ε a z * ε b z) (schemes_curves_prop_of_matrix_lem_10 P (h_mem_hyp_64 a).1 (h_mem_hyp_64 b).1)
  have h_le_hyp_2474 : ∀ x ∈ U.Ω, ∀ Z : Fin e ≃ π ⁻¹' {x}, D x = (Matrix.of fun a b => ε a (Z b)).det ^ 2 := by
    intro x _ Z
    have hM : (Matrix.of fun a b => ∑ᶠ z ∈ π ⁻¹' {x}, ε a z * ε b z) =
        (Matrix.of fun a b => ε a (Z b)) * (Matrix.of fun a b => ε a (Z b)).transpose := by
      ext a b
      simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, sum_mem_lem_746 Z]
    show (Matrix.of fun a b => ∑ᶠ z ∈ π ⁻¹' {x}, ε a z * ε b z).det = _
    rw [hM, Matrix.det_mul, Matrix.det_transpose, pow_two]
  have h_eq_hyp_3386 : D x₀ ≠ 0 := by
    rw [h_le_hyp_2474 x₀ hx₀ Z₀]
    have h1 : (Matrix.of fun a b => ε a (Z₀ b)) = 1 := by
      ext a b
      simp only [Matrix.of_apply, Matrix.one_apply]
      split_ifs with hab
      · subst hab
        exact (hE _ (h_step_hyp_51362 a)).2.1
      · refine (hE _ (h_step_hyp_51362 a)).2.2 _ ⟨h_step_hyp_51362 b, ?_⟩ fun h => hab (Z₀.injective (Subtype.val_injective h)).symm
        show U.p (π (Z₀ b)) = U.p (π (Z₀ a))
        rw [h_le_hyp_14048, h_le_hyp_14048]
    rw [h1, Matrix.det_one]
    norm_num
  have det_exists_lem_30 : ∀ f, T f = 0 → ∀ z ∈ P.Ω, D (π z) * f z = 0 := by
    intro f hf z hz
    obtain ⟨Z⟩ := matrix_linear_nonempty_of_ncard_lem (x := π z) hπ.2 hz
    set M := Matrix.of fun a b => ε a (Z b) with h_step_hyp_22732
    set v : Fin e → ℂ := fun b => f (Z b) with h_step_hyp_52626
    have h_step_hyp_61964 : Matrix.mulVec M v = 0 := by
      funext a
      have h : ∑ b, f (Z b) * ε a (Z b) = 0 := by
        have h0 := congrFun (congrFun hf a) (π z)
        rw [hT, sum_mem_lem_746 Z] at h0
        simpa using h0
      simp only [Matrix.mulVec, dotProduct, h_step_hyp_22732, h_step_hyp_52626, Matrix.of_apply, Pi.zero_apply]
      rw [← h]
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    have diff_det_eq_of_matrix_lem_6 : ∀ b, M.det * v b = 0 := by
      have h1 : Matrix.mulVec (M.adjugate * M) v = M.det • v := by
        rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [← Matrix.mulVec_mulVec, h_step_hyp_61964, Matrix.mulVec_zero] at h1
      intro b
      simpa using (congrFun h1 b).symm
    have hzb := diff_det_eq_of_matrix_lem_6 (Z.symm ⟨z, rfl⟩)
    simp only [h_step_hyp_52626, Equiv.apply_symm_apply] at hzb
    rw [h_le_hyp_2474 (π z) hz Z, pow_two, mul_assoc, hzb, mul_zero]
  have h_cont_eq_hyp : P.Ω ⊆ closure (π ⁻¹' {x ∈ U.Ω | D x ≠ 0}) :=
    matrix_linear_subset_lem_70 hπ.1 (h_eq_hyp_2728.2.2.2.2.2.2.1 hU.2.isPreconnected D h_step_hyp_51738 ⟨x₀, hx₀, h_eq_hyp_3386⟩).1
  have h_sum_hyp_258 : ∀ ψ, ∀ f ∈ P.matrix_linear_eventually_lem_2 (ψ ∘ π), ∀ a, T f a ∈ U.matrix_linear_eventually_lem_2 (ψ + (c : ℝ) • U.α) := by
    intro ψ f hf a
    obtain ⟨h_step_hyp_3604, -, h_eq_hyp_316⟩ := hf
    obtain ⟨h_step_hyp_17592, -, C, hC⟩ := h_mem_hyp_64 a
    refine ⟨cover.2.2.2.2.2.2.1 (fun z => f z * ε a z) (schemes_curves_prop_of_matrix_lem_10 P h_step_hyp_3604 h_step_hyp_17592), fun x hx => h_step_hyp_39336 x hx f a, ?_⟩
    set C₀ := max C 0
    have hC₀ : 0 ≤ C₀ := le_max_right _ _
    have key : ∀ x ∈ U.Ω, ‖T f a x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(ψ + (c : ℝ) • U.α) x)) ≤
        ENNReal.ofReal (e * C₀) * ∑' z : π ⁻¹' {x}, ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(ψ ∘ π) z)) := by
      intro x hx
      obtain ⟨Z⟩ := matrix_linear_nonempty_of_ncard_lem hπ.2 hx
      have h_step_hyp_59316 : ∀ b, π (Z b) = x := fun b => (Z b).2
      have h_eq_hyp_3170 : ∀ b, (Z b : X') ∈ P.Ω := fun b => show π (Z b) ∈ U.Ω by rw [h_step_hyp_59316 b]; exact hx
      have h_norm_hyp_96 : ∀ b, ‖ε a (Z b)‖ ^ 2 ≤ C₀ * Real.exp (c * U.α x) := by
        intro b
        have h : ‖ε a (Z b)‖ ^ 2 ≤ C * Real.exp (c * U.α (π (Z b))) := hC _ (h_eq_hyp_3170 b)
        rw [h_step_hyp_59316 b] at h
        exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      rw [hT, sum_mem_lem_746 Z, sum_eq_lem_2228 Z (fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(ψ ∘ π) z)))]
      simp only [Function.comp_apply, h_step_hyp_59316, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => by positivity), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have h1 : ‖∑ b, f (Z b) * ε a (Z b)‖ ^ 2 ≤ e * ∑ b, ‖f (Z b)‖ ^ 2 * (C₀ * Real.exp (c * U.α x)) := by
        calc ‖∑ b, f (Z b) * ε a (Z b)‖ ^ 2 ≤ (∑ b, ‖f (Z b)‖ * ‖ε a (Z b)‖) ^ 2 := by
              gcongr
              exact (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun b _ => norm_mul _ _))
          _ ≤ e * ∑ b, (‖f (Z b)‖ * ‖ε a (Z b)‖) ^ 2 := by
              have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun b => ‖f (Z b)‖ * ‖ε a (Z b)‖)
              simpa using this
          _ ≤ e * ∑ b, ‖f (Z b)‖ ^ 2 * (C₀ * Real.exp (c * U.α x)) := by
              gcongr with b
              rw [mul_pow]
              exact mul_le_mul_of_nonneg_left (h_norm_hyp_96 b) (sq_nonneg _)
      have matrix_linear_eq_lem_5150 : Real.exp (c * U.α x) * Real.exp (-(ψ x + c * U.α x)) = Real.exp (-ψ x) := by
        rw [← Real.exp_add]
        ring_nf
      calc ‖∑ b, f (Z b) * ε a (Z b)‖ ^ 2 * Real.exp (-(ψ x + c * U.α x))
          ≤ (e * ∑ b, ‖f (Z b)‖ ^ 2 * (C₀ * Real.exp (c * U.α x))) * Real.exp (-(ψ x + c * U.α x)) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = e * C₀ * ∑ b, ‖f (Z b)‖ ^ 2 * Real.exp (-ψ x) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [← matrix_linear_eq_lem_5150]
            ring
    calc U.mass_2 (fun x => ‖T f a x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(ψ + (c : ℝ) • U.α) x)))
        ≤ U.mass_2 (fun x => ENNReal.ofReal (e * C₀) *
            ∑' z : π ⁻¹' {x}, ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(ψ ∘ π) z))) :=
          lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => key x x.2.1
      _ = ENNReal.ofReal (e * C₀) * P.mass_2 (fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(ψ ∘ π) z))) := by
          rw [cover.2.2.2.2.2.2.2.1]
          simp only [MatrixLinearNs626.mass_2, ENNReal.tsum_mul_left]
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top h_eq_hyp_316
  refine ⟨c, fun ψ hψ => ?_⟩
  have h_eq_hyp_1204 : U.ConvexMeasureAlgebraNs (ψ + (c : ℝ) • U.α) :=
    Submodule.add_mem _ hψ (Submodule.smul_mem _ _ (Submodule.subset_span (l.matrix_linear_prop_of_norm_lem_16 n X U mvpoly_poly_submodule_exists_lem_6).2.2.2.2.2.2.1))
  set A := U.matrix_linear_eventually_lem_2 (ψ + (c : ℝ) • U.α)
  have : Module.Finite ℂ (Submodule.span ℂ A) := ((l.val_fld_2340 n X U mvpoly_poly_submodule_exists_lem_6).2 _ h_eq_hyp_1204).1
  have hle : Submodule.span ℂ (P.matrix_linear_eventually_lem_2 (ψ ∘ π)) ≤
      (Submodule.pi Set.univ fun _ : Fin e => Submodule.span ℂ A).comap T :=
    Submodule.span_le.mpr fun f hf => by
      simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.mem_pi]
      exact fun a _ => Submodule.subset_span (h_sum_hyp_258 ψ f hf a)
  let Φ : Submodule.span ℂ (P.matrix_linear_eventually_lem_2 (ψ ∘ π)) →ₗ[ℂ] (Fin e → Submodule.span ℂ A) :=
    { toFun := fun g a => ⟨T g a, Submodule.mem_pi.mp (hle g.2) a (Set.mem_univ a)⟩
      map_add' := fun g h => by
        funext a
        ext1
        simp [map_add]
      map_smul' := fun r g => by
        funext a
        ext1
        simp [map_smul] }
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨g, hg⟩ hΦ
    have h_step_hyp_8726 : T g = 0 := by
      funext a x
      exact congrArg (fun w : Fin e → Submodule.span ℂ A => ((w a : Submodule.span ℂ A) : X → ℂ) x) hΦ
    obtain ⟨h_step_hyp_56456, h_step_hyp_33238⟩ := matrix_linear_eq_zero_of_submodule_lem P (fun f hf => ⟨hf.1, hf.2.1⟩) hg
    have hcont := h_eq_hyp_852.2.2.2.2.2.1 g h_step_hyp_56456
    have heq : EqOn g 0 P.Ω := by
      refine EqOn.of_subset_closure (s := π ⁻¹' {x ∈ U.Ω | D x ≠ 0}) ?_ hcont continuousOn_const
        (fun z hz => hz.1) h_cont_eq_hyp
      intro z hz
      have := det_exists_lem_30 g h_step_hyp_8726 z hz.1
      exact (mul_eq_zero.mp this).resolve_left hz.2
    ext1
    funext z
    by_cases hz : z ∈ P.Ω
    · exact heq hz
    · exact h_step_hyp_33238 z hz
  calc dim (P.matrix_linear_eventually_lem_2 (ψ ∘ π)) ≤ Module.finrank ℂ (Fin e → Submodule.span ℂ A) :=
        LinearMap.finrank_le_finrank_of_injective hinj
    _ = e * dim A := by
        rw [Module.finrank_pi_fintype]
        simp [dim]

end Arithmetic2.MilnorWood.CoreArithmeticNs56.MatrixLinearNs1602
