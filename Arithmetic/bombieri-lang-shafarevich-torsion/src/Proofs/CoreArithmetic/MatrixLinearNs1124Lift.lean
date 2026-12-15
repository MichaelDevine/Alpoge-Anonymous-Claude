import Proofs.MatrixLinear.CoreArithmeticNs3214MatrixLinearNs42
set_option autoImplicit false
noncomputable section
namespace SmoothHypersurfaces.CoreArithmeticNs3214.MatrixLinearNs1124
variable {ι V : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem lift {S κ : Type} [AddCommGroup S] [Module ℂ S] (co : S →ₗ[ℂ] κ → V) (inj : Function.Injective co) (L : κ → V → V) (hL : ∀ α, IsLinearMap ℂ (L α)) (s : κ → κ)
    (h : ∀ u, ∃ v, co v = fun α => L α (co u (s α))) : ∃ X : Module.End ℂ S, ∀ u α, co (X u) α = L α (co u (s α)) := by
  choose X hX using h
  exact ⟨⟨⟨X, fun u v => inj (funext fun α => by simp [hX, (hL α).map_add])⟩, fun c u => inj (funext fun α => by simp [hX, (hL α).map_smul])⟩, fun u => congrFun (hX u)⟩

def wt (α : ι → ℕ) : ℝ := 1 + ∑ i, (α i : ℝ)
def submoduleDef_264 (f : (ι → ℕ) → V) : Prop := ∀ j : ℕ, Summable fun α => wt α ^ j * ‖f α‖ ^ 2

theorem core_arithmetic_le_lem_5074 (α : ι → ℕ) (i : ι) : (α i : ℝ) + 1 ≤ wt α ∧ wt (α + Pi.single i 1) = wt α + 1 := by
  refine ⟨(add_comm _ _).trans_le (add_le_add le_rfl (Finset.single_le_sum (f := fun i => (α i : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i))), ?_⟩
  simp only [wt, Pi.add_apply, ← Nat.cast_sum, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, if_true]
  push_cast
  ring

omit [DecidableEq ι] in
theorem sqrt_norm_le_lem_4 (α : ι → ℕ) : 0 ≤ wt α := by unfold wt; positivity

theorem cont_measurable_norm_eq_lem (t : ℝ) (ht : 0 ≤ t) (v : V) : ‖((Real.sqrt t : ℝ) : ℂ) • v‖ ^ 2 = t * ‖v‖ ^ 2 := by
  rw [norm_smul, mul_pow, Complex.norm_of_nonneg (Real.sqrt_nonneg t), Real.sq_sqrt ht]

omit [DecidableEq ι] [InnerProductSpace ℂ V] in
theorem core_arithmetic_eq_lem_244 {f g : (ι → ℕ) → V} (C : ℝ) (hf : submoduleDef_264 f) (h : ∀ α, ‖g α‖ ≤ C * ‖f α‖) : submoduleDef_264 g := fun j =>
  ((hf j).mul_left (C ^ 2)).of_nonneg_of_le (fun α => mul_nonneg (pow_nonneg (sqrt_norm_le_lem_4 α) j) (sq_nonneg _)) fun α => by
    rw [mul_left_comm, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h α) 2) (pow_nonneg (sqrt_norm_le_lem_4 α) j)

theorem ideal_prime_eq_zero_lem {f : (ι → ℕ) → V} (hf : submoduleDef_264 f) (i : ι) : submoduleDef_264 fun α => ((Real.sqrt ((α i : ℝ) + 1) : ℝ) : ℂ) • f (α + Pi.single i 1) := fun j =>
  ((hf (j + 1)).comp_injective (add_left_injective (Pi.single i 1))).of_nonneg_of_le (fun α => mul_nonneg (pow_nonneg (sqrt_norm_le_lem_4 α) j) (sq_nonneg _)) fun α => by
    obtain ⟨h1, h2⟩ := core_arithmetic_le_lem_5074 α i
    have := sqrt_norm_le_lem_4 α
    rw [Function.comp_apply, cont_measurable_norm_eq_lem _ (by positivity), h2, pow_succ _ j, mul_assoc]
    gcongr <;> linarith

theorem up {f : (ι → ℕ) → V} (hf : submoduleDef_264 f) (i : ι) : submoduleDef_264 fun α => ((Real.sqrt (α i : ℝ) : ℝ) : ℂ) • f (α - Pi.single i 1) := fun j => by
  refine ((add_left_injective (Pi.single i 1)).summable_iff fun α h => ?_).1 (((hf (j + 1)).mul_left (2 ^ j)).of_nonneg_of_le
    (fun α => mul_nonneg (pow_nonneg (sqrt_norm_le_lem_4 _) j) (sq_nonneg _)) fun α => ?_)
  · have : α i = 0 := by_contra fun n => h ⟨α - Pi.single i 1, tsub_add_cancel_of_le fun l => by
      rcases eq_or_ne l i with rfl | e
      · rw [Pi.single_eq_same]
        exact Nat.pos_of_ne_zero n
      · simp [e]⟩
    simp [this]
  · obtain ⟨h1, h2⟩ := core_arithmetic_le_lem_5074 α i
    have := sqrt_norm_le_lem_4 α
    have h3 : (0 : ℝ) ≤ α i := Nat.cast_nonneg _
    rw [Function.comp_apply, cont_measurable_norm_eq_lem _ (Nat.cast_nonneg _), h2, add_tsub_cancel_right, Pi.add_apply, Pi.single_eq_same, Nat.cast_succ, pow_succ _ j, mul_assoc, ← mul_assoc (2 ^ j), ← mul_pow]
    gcongr
    linarith

theorem ideal_exists_of_prime_lem {S : Type} [AddCommGroup S] [Module ℂ S] [FiniteDimensional ℂ V] (co : S →ₗ[ℂ] (ι → ℕ) → V) (inj : Function.Injective co) (polynomial_rings_eq_lem_3886 : ∀ f, (∃ u, co u = f) ↔ submoduleDef_264 f) :
    (∀ i, ∃ X : Module.End ℂ S, ∀ u α, co (X u) α = ((Real.sqrt ((α i : ℝ) + 1) : ℝ) : ℂ) • co u (α + Pi.single i 1)) ∧
    (∀ i, ∃ X : Module.End ℂ S, ∀ u α, co (X u) α = ((Real.sqrt (α i : ℝ) : ℝ) : ℂ) • co u (α - Pi.single i 1)) ∧
    (∀ k : ℕ, ∃ X : Module.End ℂ S, ∀ u α, co (X u) α = if ∑ i, α i < k then co u α else 0) ∧ ∀ T : Module.End ℂ V, ∃ X : Module.End ℂ S, ∀ u α, co (X u) α = T (co u α) := by
  have IsMvpolyPolyCoeffEventuallyPred (u) : submoduleDef_264 (co u) := (polynomial_rings_eq_lem_3886 _).1 ⟨u, rfl⟩
  refine ⟨fun i => lift co inj (fun α v => ((Real.sqrt ((α i : ℝ) + 1) : ℝ) : ℂ) • v) (fun _ => IsLinearMap.isLinearMap_smul _) (· + Pi.single i 1) fun u => (polynomial_rings_eq_lem_3886 _).2 (ideal_prime_eq_zero_lem (IsMvpolyPolyCoeffEventuallyPred u) i),
    fun i => lift co inj (fun α v => ((Real.sqrt (α i : ℝ) : ℝ) : ℂ) • v) (fun _ => IsLinearMap.isLinearMap_smul _) (· - Pi.single i 1) fun u => (polynomial_rings_eq_lem_3886 _).2 (up (IsMvpolyPolyCoeffEventuallyPred u) i),
    fun k => lift co inj (fun α v => if ∑ i, α i < k then v else 0) (fun α => ⟨fun _ _ => by split_ifs <;> simp, fun _ _ => by split_ifs <;> simp⟩) (fun α => α) fun u =>
      (polynomial_rings_eq_lem_3886 _).2 (core_arithmetic_eq_lem_244 1 (IsMvpolyPolyCoeffEventuallyPred u) fun α => by split_ifs <;> simp),
    fun T => lift co inj (fun _ => T) (fun _ => T.isLinear) (fun α => α) fun u => (polynomial_rings_eq_lem_3886 _).2 (core_arithmetic_eq_lem_244 _ (IsMvpolyPolyCoeffEventuallyPred u) fun α => (LinearMap.toContinuousLinearMap T).le_opNorm _)⟩
end SmoothHypersurfaces.CoreArithmeticNs3214.MatrixLinearNs1124

namespace SmoothHypersurfaces.CoreArithmeticNs3214

theorem inj_eq_lem_456 : InjStruct68 := by
  intro ι V S _ _ _ _ _ _ _ co h
  have inj : Function.Injective co := (injective_iff_map_eq_zero co).2 fun u e => by
    have := h.inner u u
    simp only [e, Pi.zero_apply, inner_zero_left] at this
    exact inner_self_eq_zero.1 (this.unique hasSum_zero)
  obtain ⟨h1, h2, h3, h4⟩ := MatrixLinearNs1124.ideal_exists_of_prime_lem co inj h.range
  choose c hc using h1
  choose c' hc' using h2
  choose π hπ using h3
  exact ⟨inj, ⟨c, c', π, hc, hc', hπ⟩, h4⟩
end SmoothHypersurfaces.CoreArithmeticNs3214
