module

public import Proofs.ConvexMeasure.MatrixLinearNs1650CellConvexMeasureCellPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticNs3906Part2
import Proofs.ConvexMeasure.ConvexMeasureNs796SumMemPrimePart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 ConvexMeasureNs796
variable {K : Type} [Field K] {M M' : ConvexMeasureNs826.{0} K} {X : Type} [MeasurableSpace X]

def ConvexMeasureNs2114 {β : Type} (p D : ℕ) (f : ℝ → β) : Prop := ∀ a, f (a + 1 / (p : ℝ) ^ D) = f a

def ConvexMeasureCellNs8.WittSubspaceNs26 (N : ConvexMeasureCellNs8 M) (p D : ℕ) (c : ℝ) (y : M.F) : Prop :=
  ∀ f : ℝ → K, ConvexMeasureCellNs f → ConvexMeasureNs2114 p D f → HasHasseSchmidtDerivationKernel (N.polynomial_rings_eq_lem_74 f) y y (c / (p : ℝ) ^ D)

namespace ConvexMeasureCellNs8.WittSubspaceNs26
variable {N N' : ConvexMeasureCellNs8 M} {p D : ℕ} {c c' : ℝ} {y y' : M.F}
theorem convex_measure_le_lem_2492 (h : N.WittSubspacePointsNs4 y) : N.WittSubspaceNs26 p D 0 y := fun f _ _ =>
    by simpa using HasHasseSchmidtDerivationKernel.convex_measure_eq_lem_3702 fun a => ConvexMeasureCellNs8.convex_measure_iff_lem_206 (n := N) (h a) f
theorem mono (h : N.WittSubspaceNs26 p D c y) (hc : c ≤ c') : N.WittSubspaceNs26 p D c' y := fun f hf hp => (h f hf hp).mono
    (div_le_div_of_nonneg_right hc (by positivity))
theorem mvpoly_poly_eq_lem_14 (h : N.WittSubspaceNs26 p D c y) : N.mvpoly_poly_eq_lem_14.WittSubspaceNs26 p D c y := fun f hf hp => by
  rw [ConvexMeasureCellNs8.convex_measure_eq_lem_7636]
  exact h _ (hf.comp measurable_neg) fun a => by simpa using (hp (-(a + 1 / (p : ℝ) ^ D))).symm
theorem box (h : N.WittSubspaceNs26 p D c y) (h' : N.WittSubspaceNs26 p D c' y') : N.WittSubspaceNs26 p D (c + c') (y ⊞₂ y') :=
  fun f hf hp => add_div c c' _ ▸ (h f hf hp).box (h' f hf hp)
theorem sum_ne_zero_of_abs_lem (h : N.WittSubspaceNs26 p D c y) (h' : MatrixLinearExpansionNs y y' (c' / (p : ℝ) ^ D)) : N.WittSubspaceNs26 p D (c + 2 * c') y' :=
  fun f hf hp => by
  convert ((h f hf hp).convex_measure_iff_lem_144 h').convex_measure_eq_lem_3440 h'.symm using 1
  ring
theorem tensor_liouville_prop_lem_2 (h : N.WittSubspaceNs26 p D c y) {u : (TensorLiouvilleTellNs M)ˣ} (hu : N.ConvexMeasureCellNs6 u.1) : N.WittSubspaceNs26 p D c (convexMeasureDef_274 u • y) :=
  fun f hf hp => (h f hf hp).conj (hu f)
theorem convex_measure_iff_lem_4 {Φ : M.toCoreArithmeticNs170.Hom M'.toCoreArithmeticNs170} (h : ConvexMeasureNs826.ConvexMeasureNs748 Φ) : (N.map h).WittSubspaceNs26 p D c (artin_galois_eq_lem_1890 h y) ↔
    N.WittSubspaceNs26 p D c y := by simp only [ConvexMeasureCellNs8.WittSubspaceNs26, ← ConvexMeasureCellNs8.convex_measure_eq_lem_1686, convex_measure_iff_lem_90]
theorem witt_subspace_prop_lem_2 (hy : N'.WittSubspacePointsNs4 y) (h₁ : N'.WittSubspacePointsNs4 N.up) (h₂ : N'.WittSubspacePointsNs4 N.deriv_norm_integral_le_lem_2) 
    (h : N.WittSubspaceNs26 p D c (y ⊞₂ N'.up)) : N.WittSubspaceNs26 p D c y := fun f hf hp =>
  (h f hf hp).witt_subspace_prop_lem_2 N'.matrix_linear_eq_lem_3368 hy hy (ConvexMeasureCellNs8.convex_measure_iff_lem_92.1 (ConvexMeasureCellNs8.convex_measure_eq_lem_7444 (n := N') (m := N) h₁ h₂ f)).2
end ConvexMeasureCellNs8.WittSubspaceNs26

section Cell
variable {C : ConvexMeasureNs992 X (M.Sub Unit)} {h₁ h₂ : X → ℝ} (H₁ : ConvexMeasureCellNs2 C h₁) (H₂ : ConvexMeasureCellNs2 C h₂) {p D : ℕ}
    {c c' : ℝ} {y : M.F}
include H₁ H₂ in
theorem ConvexMeasureCellNs2.add : ConvexMeasureCellNs2 C (h₁ + h₂) := ⟨H₁.measurable_exp_eq_of_cont_lem_2.add H₂.measurable_exp_eq_of_cont_lem_2, H₁.mem.add H₂.mem⟩
include H₁ in
theorem ConvexMeasureCellNs2.mul (a : ℝ) : ConvexMeasureCellNs2 C fun x => a * h₁ x := ⟨H₁.measurable_exp_eq_of_cont_lem_2.const_mul a, H₁.mem.const_mul a⟩
theorem convex_measure_eq_lem_6148 (F₁ : (IsAbsLePred24 H₁).WittSubspaceNs26 p D c y) (F₂ : (IsAbsLePred24 H₂).WittSubspaceNs26 p D c' y) 
    {φ : ℝ × ℝ → K} (hφ : ConvexMeasureCellNs φ) (p₁ : ∀ b, ConvexMeasureNs2114 p D fun a => φ (a, b))
    (p₂ : ∀ a, ConvexMeasureNs2114 p D fun b => φ (a, b)) :
    HasHasseSchmidtDerivationKernel (convexMeasureDef_516 C fun x => φ (h₁ x, h₂ x)) y y ((c + c') / (p : ℝ) ^ D) := by
  have one : ConvexMeasureCellNs (1 : ℝ → K) ∧ ConvexMeasureNs2114 p D (1 : ℝ → K) := ⟨.const 1, fun _ => rfl⟩
  have matrixLinearDef_666 : ∀ T : Set ℝ, MeasurableSet T → ConvexMeasureCellNs (T.indicator (1 : ℝ → K) ∘ zmodZmodDef p D) ∧ ConvexMeasureNs2114 p D
      (T.indicator (1 : ℝ → K) ∘ zmodZmodDef p D) :=
    fun T hT => ⟨(ConvexMeasureCellNs.convex_measure_prop_of_measurable_lem_4 hT).comp (measurable_eq_lem_164 p D), (convex_measure_eq_zero_lem_370 p D).comp _⟩
  rw [show (fun x => φ (h₁ x, h₂ x)) = φ ∘ fun x => (zmodZmodDef p D (h₁ x), zmodZmodDef p D (h₂ x)) from
    funext fun x => (convex_measure_eq_lem_524 (f := fun b => φ (h₁ x, b)) (p₂ _) _).symm.trans
      (convex_measure_eq_lem_524 (f := fun a => φ (a, zmodZmodDef p D (h₂ x))) (p₁ _) _).symm]
  refine convex_measure_prop_of_measurable_lem_38
    (S := {F | ∃ f g : ℝ → K, ConvexMeasureCellNs f ∧ ConvexMeasureNs2114 p D f ∧ ConvexMeasureCellNs g ∧ ConvexMeasureNs2114 p D g ∧ F = f ∘ h₁ * g ∘ h₂})
    ⟨1, 1, one.1, one.2, one.1, one.2, funext fun _ => by simp⟩ ?_ ?_ ?_
    (Measurable.prodMk (measurable_prop_lem_2 fun T hT =>
        ⟨T.indicator 1 ∘ zmodZmodDef p D, 1, (matrixLinearDef_666 T hT).1, (matrixLinearDef_666 T hT).2, one.1, one.2, funext fun x =>
          (Set.indicator_comp_right (g := 1) fun x => zmodZmodDef p D (h₁ x)).trans (mul_one _).symm⟩)
      (measurable_prop_lem_2 fun T hT =>
        ⟨1, T.indicator 1 ∘ zmodZmodDef p D, one.1, one.2, (matrixLinearDef_666 T hT).1, (matrixLinearDef_666 T hT).2, funext fun x =>
          (Set.indicator_comp_right (g := 1) fun x => zmodZmodDef p D (h₂ x)).trans (one_mul _).symm⟩)) hφ
  · rintro _ ⟨f, g, hf, pf, hg, logSuppCoeffDef, rfl⟩ _ ⟨f', g', hf', pf', hg', h_step_hyp_55012, rfl⟩
    exact ⟨f * f', g * g', hf.map₂ hf' (· * ·), fun a => congr_arg₂ (· * ·) (pf a) (pf' a),
      hg.map₂ hg' (· * ·), fun a => congr_arg₂ (· * ·) (logSuppCoeffDef a) (h_step_hyp_55012 a),
      funext fun _ => mul_mul_mul_comm _ _ _ _⟩
  · rintro _ ⟨f, g, hf, -, hg, -, rfl⟩
    exact (hf.comp H₁.measurable_exp_eq_of_cont_lem_2).map₂ (hg.comp H₂.measurable_exp_eq_of_cont_lem_2) (· * ·)
  · rintro _ ⟨f, g, hf, pf, hg, logSuppCoeffDef, rfl⟩
    rw [convex_measure_eq_lem_3192 (hf.comp H₁.measurable_exp_eq_of_cont_lem_2) (hg.comp H₂.measurable_exp_eq_of_cont_lem_2), ← convex_measure_eq_lem_5126 H₁ hf, ← convex_measure_eq_lem_5126 H₂ hg, add_div]
    exact (F₁ f hf pf).mul (F₂ g hg logSuppCoeffDef)
theorem convex_measure_eq_lem_4314 (F₁ : (IsAbsLePred24 H₁).WittSubspaceNs26 p D c y) (F₂ : (IsAbsLePred24 H₂).WittSubspaceNs26 p D c' y) :
    (IsAbsLePred24 (H₁.add H₂)).WittSubspaceNs26 p D (c + c') y := fun f hf hp => by
  rw [convex_measure_eq_lem_5126 _ hf]
  exact convex_measure_eq_lem_6148 H₁ H₂ F₁ F₂ (φ := fun q => f (q.1 + q.2))
    (hf.comp (measurable_fst.add measurable_snd))
    (fun b a => by simpa only [add_right_comm] using hp (a + b))
    fun a b => by simpa only [← add_assoc] using hp (a + b)
theorem convex_measure_prop_lem_1734 (hp : p ≠ 0) (F₁ : (IsAbsLePred24 H₁).WittSubspaceNs26 p D c y) (F₂ : (IsAbsLePred24 H₂).WittSubspaceNs26 p D c' y)
    (t : Kˣ) :
    MatrixLinearExpansionNs (convexMeasureDef_274 ((IsAbsLePred24 (H₁.add H₂)).tor p D t) • y)
      (convexMeasureDef_274 ((IsAbsLePred24 H₁).tor p D t * (IsAbsLePred24 H₂).tor p D t) • y) ((c + c') / (p : ℝ) ^ D) := by
  have hq : (p : ℝ) ^ D ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp)
  let e : ℝ × ℝ → ℤ := fun q => convexMeasureDef_80 p D (q.1 + q.2) - convexMeasureDef_80 p D q.1 - convexMeasureDef_80 p D q.2
  have polynomial_rings_eq_lem_2330 : ConvexMeasureCellNs e := (((convex_measure_ne_zero_lem_20 p D).comp (measurable_fst.add measurable_snd)).map₂
    ((convex_measure_ne_zero_lem_20 p D).comp measurable_fst) (· - ·)).map₂
    ((convex_measure_ne_zero_lem_20 p D).comp measurable_snd) (· - ·)
  have bi : ∀ g : ℤ → K, HasHasseSchmidtDerivationKernel (convexMeasureDef_516 C fun x => g (e (h₁ x, h₂ x))) y y ((c + c') / (p : ℝ) ^ D) :=
    fun g => convex_measure_eq_lem_6148 H₁ H₂ F₁ F₂ (φ := fun q => g (e q)) (polynomial_rings_eq_lem_2330.map g)
      (fun b a => congrArg g (by
        simp only [e]; rw [add_right_comm, convex_measure_eq_lem_1138 hq, convex_measure_eq_lem_1138 hq]; ring))
      fun a b => congrArg g (by
        simp only [e]; rw [← add_assoc, convex_measure_eq_lem_1138 hq, convex_measure_eq_lem_1138 hq]; ring)
  let f : X → Kˣ := fun x => t ^ e (h₁ x, h₂ x)
  have hf : ConvexMeasureCellNs f := (polynomial_rings_eq_lem_2330.comp (H₁.measurable_exp_eq_of_cont_lem_2.prodMk H₂.measurable_exp_eq_of_cont_lem_2)).map (t ^ ·)
  have s : ConvexMeasureCellNs fun a => (t : K) ^ convexMeasureDef_80 p D a := (convex_measure_ne_zero_lem_20 p D).map _
  set T := (IsAbsLePred24 H₁).tor p D t * (IsAbsLePred24 H₂).tor p D t
  set T₀ := (IsAbsLePred24 (H₁.add H₂)).tor p D t
  have s2 : ConvexMeasureCellNs ((fun a => (t : K) ^ convexMeasureDef_80 p D a) ∘ h₁ * (fun a => (t : K) ^ convexMeasureDef_80 p D a) ∘ h₂) :=
    (s.comp H₁.measurable_exp_eq_of_cont_lem_2).map₂ (s.comp H₂.measurable_exp_eq_of_cont_lem_2) (· * ·)
  have key : T₀.1 = T.1 * convexMeasureDef_516 C fun x => (f x : K) := by
    simp only [T, T₀, Units.val_mul, ConvexMeasureCellNs8.convex_measure_eq_lem_6262, convex_measure_eq_lem_5126 _ s]
    rw [← convex_measure_eq_lem_3192 (s.comp H₁.measurable_exp_eq_of_cont_lem_2) (s.comp H₂.measurable_exp_eq_of_cont_lem_2),
      ← convex_measure_eq_lem_3192 s2 (hf.map Units.val)]
    congr 1
    funext x
    simp only [Function.comp, Pi.mul_apply, Pi.add_apply, f, e, Units.val_zpow_eq_zpow_val,
      ← zpow_add₀ t.ne_zero]
    congr 1
    ring
  set u : (TensorLiouvilleTellNs M)ˣ := T⁻¹ * T₀
  have hu : u.1 = convexMeasureDef_516 C fun x => (f x : K) := by rw [Units.val_mul, key, Units.inv_mul_cancel_left]
  rw [show T₀ = T * u from (mul_inv_cancel_left T T₀).symm, map_mul, mul_smul]
  refine (convex_measure_iff_lem_54.2 ⟨?_, ?_⟩).smul (convexMeasureDef_274 T)
  · exact hu ▸ bi fun n => ((t ^ n : Kˣ) : K)
  · exact convex_measure_eq_lem_4002 hf hu ▸ bi fun n => (((t ^ n)⁻¹ : Kˣ) : K)
theorem convex_measure_prop_lem_968 (hp : p ≠ 0) (e : ℕ) (F : (IsAbsLePred24 (H₁.mul ((p : ℝ) ^ e))).WittSubspaceNs26 p D c y) :
    (IsAbsLePred24 H₁).WittSubspaceNs26 p (D + e) (c * (p : ℝ) ^ e) y := fun f hf hper => by
  have hq : (p : ℝ) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp)
  have hs : ConvexMeasureCellNs fun a => f (a / (p : ℝ) ^ e) := hf.comp (measurable_id.div_const _)
  have g := F _ hs fun a => by
    show f ((a + _) / _) = _
    rw [add_div, div_div, ← pow_add]
    exact hper _
  rw [convex_measure_eq_lem_5126 _ hs] at g
  rw [convex_measure_eq_lem_5126 _ hf, pow_add, mul_div_mul_right _ _ hq]
  convert g using 2
  funext x
  simp [hq]
end Cell

theorem convex_measure_prop_of_prime_lem_10 (p : ℕ) [Fact p.Prime] [CharP K p] {N : ConvexMeasureCellNs8 M} {y : M.F}
    (h : ∀ j i : ℕ, HasHasseSchmidtDerivationKernel (N.polynomial_rings_eq_lem_74 fun a => convexMeasureDef_578 K (-1) (-1) i (convexMeasureDef_80 p j a)) y y (i / (p : ℝ) ^ j))
    (D : ℕ) : N.WittSubspaceNs26 p D 1 y := fun f hf hper => by
  have hp := (Fact.out : p.Prime)
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  rw [show f = f ∘ zmodZmodDef p D from funext fun a => (convex_measure_eq_lem_524 hper a).symm]
  refine convex_measure_prop_of_measurable_lem_38 (S := IsAbsExistsPred102 K p D) ⟨0, 1, fun _ => rfl, rfl⟩ (convex_measure_ne_zero_lem_110 hp.ne_zero D)
    ?_ ?_ (measurable_prop_lem_62 hp.one_lt D) hf
  · rintro _ ⟨k, g, -, rfl⟩
    exact (convex_measure_ne_zero_lem_20 _ _).map g
  rintro _ ⟨k, g, hg, rfl⟩
  obtain ⟨co, matrix_linear_eq_lem_10524⟩ := sum_mem_of_prime_lem_52 p k hg
  refine (convex_measure_prop_of_submodule_lem_4
    (S := {F | ∃ i < p ^ k, F = fun a => convexMeasureDef_578 K (-1) (-1) i (convexMeasureDef_80 p (D + k) a)})
    (by rintro _ ⟨i, -, rfl⟩; exact (convex_measure_ne_zero_lem_20 _ _).map _) (by
      rintro _ ⟨i, hi, rfl⟩
      exact (h (D + k) i).mono ((div_le_div_of_nonneg_right
        (by exact_mod_cast hi.le : (i : ℝ) ≤ (p : ℝ) ^ k) (by positivity)).trans_eq
        (by rw [pow_add]; field_simp))) ?_).2
  rw [show g ∘ convexMeasureDef_80 p (D + k) = ∑ i ∈ Finset.range (p ^ k),
    co i • fun a => convexMeasureDef_578 K (-1) (-1) i (convexMeasureDef_80 p (D + k) a) from funext fun a => by simp [matrix_linear_eq_lem_10524]]
  exact Submodule.sum_mem _ fun i hi =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_range.1 hi, rfl⟩)

def ConvexMeasureCellNs4 (N : ConvexMeasureCellNs8 M) (p : ℕ) {ι : Type} (y : ℕ → ι → M.F) : Prop :=
  ∃ c : ℝ, ∀ᶠ D in atTop, ∀ i, N.WittSubspaceNs26 p D c (y D i)
namespace ConvexMeasureCellNs4
variable {N N' : ConvexMeasureCellNs8 M} {p : ℕ} {ι ι' : Type} {y y' : ℕ → ι → M.F}
theorem convex_measure_le_lem_2492 (h : ∀ D i, N.WittSubspacePointsNs4 (y D i)) : ConvexMeasureCellNs4 N p y := ⟨0, .of_forall fun D i =>
    ConvexMeasureCellNs8.WittSubspaceNs26.convex_measure_le_lem_2492 (h D i)⟩
theorem mvpoly_poly_eq_lem_14 (h : ConvexMeasureCellNs4 N p y) : ConvexMeasureCellNs4 N.mvpoly_poly_eq_lem_14 p y := h.imp fun _ hc => hc.mono fun _ hD i => (hD i).mvpoly_poly_eq_lem_14
theorem box (h : ConvexMeasureCellNs4 N p y) (h' : ConvexMeasureCellNs4 N p y') : ConvexMeasureCellNs4 N p fun D i => y D i ⊞₂ y' D i :=
  h.elim fun c hc => h'.elim fun c' hc' =>
  ⟨c + c', (hc.and hc').mono fun D hD i => (hD.1 i).box (hD.2 i)⟩
theorem convex_measure_eq_lem_564 (h : ConvexMeasureCellNs4 N p y) (h' : CoreArithmeticNs1194 p y y') : ConvexMeasureCellNs4 N p y' :=
  h.elim fun c hc => h'.elim fun c' hc' =>
  ⟨c + 2 * c', (hc.and hc').mono fun D hD i => (hD.1 i).sum_ne_zero_of_abs_lem (hD.2 i)⟩
theorem tensor_liouville_prop_lem_2 (h : ConvexMeasureCellNs4 N p y) {u : ℕ → ι → (TensorLiouvilleTellNs M)ˣ} (hu : ∀ D i, N.ConvexMeasureCellNs6 (u D i).1) :
    ConvexMeasureCellNs4 N p fun D i => convexMeasureDef_274 (u D i) • y D i :=
  h.imp fun _ hc => hc.mono fun D hD i => (hD i).tensor_liouville_prop_lem_2 (hu D i)
theorem comp (h : ConvexMeasureCellNs4 N p y) (f : ℕ → ι' → ι) : ConvexMeasureCellNs4 N p fun D i => y D (f D i) :=
  h.imp fun _ hc => hc.mono fun D hD i => hD (f D i)
theorem convex_measure_prop_lem_1706 {J : Type} [Finite J] (f : ι → J) 
    (h : ∀ j, ConvexMeasureCellNs4 N p fun D (i : {i // f i = j}) => y D i) : ConvexMeasureCellNs4 N p y := by
  choose c hc using h
  obtain ⟨C, hC⟩ := (Set.finite_range c).bddAbove
  exact ⟨C, (eventually_all.2 hc).mono fun D hD i => (hD (f i) ⟨i, rfl⟩)
    |>.mono (hC (Set.mem_range_self _))⟩
end ConvexMeasureCellNs4

end PlacedTensorLiouville.MatrixLinearNs1650
