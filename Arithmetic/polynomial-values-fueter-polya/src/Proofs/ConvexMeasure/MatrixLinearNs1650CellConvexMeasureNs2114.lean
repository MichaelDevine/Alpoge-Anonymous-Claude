module

public import Proofs.ConvexMeasure.MatrixLinearNs1650CellConvexMeasureCell
public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticNs3906
import Proofs.ConvexMeasure.ConvexMeasureNs796SumMemPrime

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 ConvexMeasureNs796
variable {K : Type} [Field K] {M M' : ConvexMeasureNs826.{0} K} {X : Type} [MeasurableSpace X]

def ConvexMeasureNs2114 {β : Type} (p D : ℕ) (f : ℝ → β) : Prop := ∀ a, f (a + 1 / (p : ℝ) ^ D) = f a

private theorem ConvexMeasureNs2114.convex_measure_eq_lem_3508 {β : Type} {p D : ℕ} {f : ℝ → β} (hf : ConvexMeasureNs2114 p D f) (a : ℝ) : f (zmodZmodDef p D a) = f a :=
  convex_measure_eq_lem_524 hf a

def ConvexMeasureCellNs8.WittSubspaceNs26 (N : ConvexMeasureCellNs8 M) (p D : ℕ) (c : ℝ) (y : M.F) : Prop :=
  ∀ f : ℝ → K, ConvexMeasureCellNs f → ConvexMeasureNs2114 p D f → HasHasseSchmidtDerivationKernel (N.polynomial_rings_eq_lem_74 f) y y (c / (p : ℝ) ^ D)

namespace ConvexMeasureCellNs8.WittSubspaceNs26
variable {N N' : ConvexMeasureCellNs8 M} {p D : ℕ} {c c' : ℝ} {y y' : M.F}
theorem convex_measure_le_lem_2492 (h : N.WittSubspacePointsNs4 y) : N.WittSubspaceNs26 p D 0 y := fun f _ _ => by
  rw [zero_div]
  exact HasHasseSchmidtDerivationKernel.convex_measure_eq_lem_3702 fun a => convex_measure_iff_lem_206 (h a) f
theorem mono (h : N.WittSubspaceNs26 p D c y) (hc : c ≤ c') : N.WittSubspaceNs26 p D c' y :=
  fun f hf hp => (h f hf hp).mono (div_le_div_of_nonneg_right hc (by positivity))
theorem mvpoly_poly_eq_lem_14 (h : N.WittSubspaceNs26 p D c y) : N.mvpoly_poly_eq_lem_14.WittSubspaceNs26 p D c y := fun f hf hp => by
  rw [convex_measure_eq_lem_7636]
  refine h _ (hf.comp measurable_neg) fun a => ?_
  rw [← hp (-(a + _)), neg_add, neg_add_cancel_right]
theorem box (h : N.WittSubspaceNs26 p D c y) (h' : N.WittSubspaceNs26 p D c' y') : N.WittSubspaceNs26 p D (c + c') (y ⊞₂ y') := fun f hf hp => by
  rw [add_div]
  exact (h f hf hp).box (h' f hf hp)
theorem sum_ne_zero_of_abs_lem (h : N.WittSubspaceNs26 p D c y) (h' : MatrixLinearExpansionNs y y' (c' / (p : ℝ) ^ D)) : N.WittSubspaceNs26 p D (c + 2 * c') y' := fun f hf hp =>
  (((h f hf hp).convex_measure_eq_lem_3440 h'.symm).convex_measure_iff_lem_144 h').mono (le_of_eq (by ring))
theorem tensor_liouville_prop_lem_2 (h : N.WittSubspaceNs26 p D c y) {u : (TensorLiouvilleTellNs M)ˣ} (hu : N.ConvexMeasureCellNs6 u.1) : N.WittSubspaceNs26 p D c (convexMeasureDef_274 u • y) :=
  fun f hf hp => (h f hf hp).conj (hu f)
theorem convex_measure_iff_lem_4 {Φ : M.toCoreArithmeticNs170.Hom M'.toCoreArithmeticNs170} (h : ConvexMeasureNs826.ConvexMeasureNs748 Φ) : (N.map h).WittSubspaceNs26 p D c (artin_galois_eq_lem_1890 h y) ↔ N.WittSubspaceNs26 p D c y := by
  simp only [ConvexMeasureCellNs8.WittSubspaceNs26, ← convex_measure_eq_lem_1686, convex_measure_iff_lem_90]
theorem witt_subspace_prop_lem_2 (hy : N'.WittSubspacePointsNs4 y) (h₁ : N'.WittSubspacePointsNs4 N.up) (h₂ : N'.WittSubspacePointsNs4 N.deriv_norm_integral_le_lem_2) (h : N.WittSubspaceNs26 p D c (y ⊞₂ N'.up)) :
    N.WittSubspaceNs26 p D c y :=
  fun f hf hp => (h f hf hp).witt_subspace_prop_lem_2 N'.matrix_linear_eq_lem_3368 hy hy (convex_measure_iff_lem_92.1 (convex_measure_eq_lem_7444 h₁ h₂ f)).2
end ConvexMeasureCellNs8.WittSubspaceNs26

section Cell
variable {C : ConvexMeasureNs992 X (M.Sub Unit)} {h₁ h₂ : X → ℝ} (H₁ : ConvexMeasureCellNs2 C h₁) (H₂ : ConvexMeasureCellNs2 C h₂) {p D : ℕ} {c c' : ℝ} {y : M.F}
include H₁ H₂ in
theorem ConvexMeasureCellNs2.add : ConvexMeasureCellNs2 C (h₁ + h₂) := ⟨H₁.measurable_exp_eq_of_cont_lem_2.add H₂.measurable_exp_eq_of_cont_lem_2, H₁.mem.add H₂.mem⟩
include H₁ in
theorem ConvexMeasureCellNs2.mul (a : ℝ) : ConvexMeasureCellNs2 C fun x => a * h₁ x := ⟨H₁.measurable_exp_eq_of_cont_lem_2.const_mul a, H₁.mem.const_mul a⟩
theorem convex_measure_eq_lem_6148 (F₁ : (IsAbsLePred24 H₁).WittSubspaceNs26 p D c y) (F₂ : (IsAbsLePred24 H₂).WittSubspaceNs26 p D c' y) {φ : ℝ × ℝ → K} (hφ : ConvexMeasureCellNs φ)
    (p₁ : ∀ b, ConvexMeasureNs2114 p D fun a => φ (a, b)) (p₂ : ∀ a, ConvexMeasureNs2114 p D fun b => φ (a, b)) :
    HasHasseSchmidtDerivationKernel (convexMeasureDef_516 C fun x => φ (h₁ x, h₂ x)) y y ((c + c') / (p : ℝ) ^ D) := by
  let S : Set (X → K) := {u | ∃ f g : ℝ → K, (ConvexMeasureCellNs f ∧ ConvexMeasureNs2114 p D f) ∧ (ConvexMeasureCellNs g ∧ ConvexMeasureNs2114 p D g) ∧ u = f ∘ h₁ * g ∘ h₂}
  have one : ConvexMeasureCellNs (1 : ℝ → K) ∧ ConvexMeasureNs2114 p D (1 : ℝ → K) := ⟨.const 1, fun _ => rfl⟩
  have mul : ∀ {f g : ℝ → K}, ConvexMeasureCellNs f ∧ ConvexMeasureNs2114 p D f → ConvexMeasureCellNs g ∧ ConvexMeasureNs2114 p D g → ConvexMeasureCellNs (f * g) ∧ ConvexMeasureNs2114 p D (f * g) :=
    fun hf hg => ⟨hf.1.map₂ hg.1 (· * ·), fun a => congrArg₂ (· * ·) (hf.2 a) (hg.2 a)⟩
  have ind : ∀ T : Set ℝ, MeasurableSet T →
      ConvexMeasureCellNs (T.indicator (1 : ℝ → K) ∘ zmodZmodDef p D) ∧ ConvexMeasureNs2114 p D (T.indicator (1 : ℝ → K) ∘ zmodZmodDef p D) :=
    fun T hT => ⟨(ConvexMeasureCellNs.convex_measure_prop_of_measurable_lem_4 hT).comp (measurable_eq_lem_164 p D),
      fun a => congrArg (T.indicator 1) (convex_measure_eq_zero_lem_370 p D a)⟩
  have e : (fun x => φ (h₁ x, h₂ x)) = φ ∘ fun x => (zmodZmodDef p D (h₁ x), zmodZmodDef p D (h₂ x)) :=
    funext fun x => (((p₁ _).convex_measure_eq_lem_3508 _).trans ((p₂ _).convex_measure_eq_lem_3508 _)).symm
  rw [e]
  refine convex_measure_prop_of_measurable_lem_38 (S := S) ⟨1, 1, one, one, (mul_one _).symm⟩ ?_ ?_ ?_ ?_ hφ
  · rintro _ ⟨f, g, hf, hg, rfl⟩ _ ⟨f', g', hf', hg', rfl⟩
    exact ⟨f * f', g * g', mul hf hf', mul hg hg', mul_mul_mul_comm _ _ _ _⟩
  · rintro _ ⟨f, g, hf, hg, rfl⟩
    exact (hf.1.comp H₁.measurable_exp_eq_of_cont_lem_2).map₂ (hg.1.comp H₂.measurable_exp_eq_of_cont_lem_2) (· * ·)
  · rintro _ ⟨f, g, hf, hg, rfl⟩
    rw [convex_measure_eq_lem_3192 (hf.1.comp H₁.measurable_exp_eq_of_cont_lem_2) (hg.1.comp H₂.measurable_exp_eq_of_cont_lem_2), ← convex_measure_eq_lem_5126 H₁ hf.1, ← convex_measure_eq_lem_5126 H₂ hg.1, add_div]
    exact (F₁ f hf.1 hf.2).mul (F₂ g hg.1 hg.2)
  · refine Measurable.prodMk (m := .generateFrom (IsSubmoduleAbsMemPred2 S)) (measurable_prop_lem_2 fun T hT => ?_)
      (measurable_prop_lem_2 fun T hT => ?_)
    · exact ⟨_, 1, ind T hT, one, (mul_one _).symm⟩
    · exact ⟨1, _, one, ind T hT, (one_mul _).symm⟩
theorem convex_measure_eq_lem_4314 (F₁ : (IsAbsLePred24 H₁).WittSubspaceNs26 p D c y) (F₂ : (IsAbsLePred24 H₂).WittSubspaceNs26 p D c' y) : (IsAbsLePred24 (H₁.add H₂)).WittSubspaceNs26 p D (c + c') y := by
  intro f hf hp
  rw [convex_measure_eq_lem_5126 _ hf]
  have hφ : ConvexMeasureCellNs fun q : ℝ × ℝ => f (q.1 + q.2) := hf.comp (measurable_fst.add measurable_snd)
  have p₁ : ∀ b, ConvexMeasureNs2114 p D fun a => f (a + b) := fun b a => by
    simp only
    rw [add_right_comm, hp]
  have p₂ : ∀ a, ConvexMeasureNs2114 p D fun b => f (a + b) := fun a b => by
    simp only
    rw [← add_assoc, hp]
  have h := convex_measure_eq_lem_6148 H₁ H₂ F₁ F₂ hφ p₁ p₂
  exact h
theorem convex_measure_prop_lem_1734 (hp : p ≠ 0) (F₁ : (IsAbsLePred24 H₁).WittSubspaceNs26 p D c y) (F₂ : (IsAbsLePred24 H₂).WittSubspaceNs26 p D c' y) (t : Kˣ) :
    MatrixLinearExpansionNs (convexMeasureDef_274 ((IsAbsLePred24 (H₁.add H₂)).tor p D t) • y) (convexMeasureDef_274 ((IsAbsLePred24 H₁).tor p D t * (IsAbsLePred24 H₂).tor p D t) • y)
      ((c + c') / (p : ℝ) ^ D) := by
  have hq : (p : ℝ) ^ D ≠ 0 := pow_ne_zero D (by exact_mod_cast hp)
  let ψ : ℝ × ℝ → Kˣ := fun q => t ^ (convexMeasureDef_80 p D (q.1 + q.2) - convexMeasureDef_80 p D q.1 - convexMeasureDef_80 p D q.2)
  have hψ : ConvexMeasureCellNs ψ := (ConvexMeasureCellNs.measurable_eq_lem_4 ((((measurable_eq_lem_20 p D).comp measurable_add).sub
    ((measurable_eq_lem_20 p D).comp measurable_fst)).sub ((measurable_eq_lem_20 p D).comp measurable_snd))).map (t ^ ·)
  have p₁ : ∀ b, ConvexMeasureNs2114 p D fun a => ψ (a, b) := fun b a => by
    simp only [ψ]
    rw [add_right_comm, convex_measure_eq_lem_1138 hq, convex_measure_eq_lem_1138 hq, add_sub_add_right_eq_sub]
  have p₂ : ∀ a, ConvexMeasureNs2114 p D fun b => ψ (a, b) := fun a b => by
    simp only [ψ]
    rw [← add_assoc, convex_measure_eq_lem_1138 hq, convex_measure_eq_lem_1138 hq, sub_right_comm, add_sub_add_right_eq_sub, sub_right_comm]
  have sh := fun g : Kˣ → K => convex_measure_eq_lem_6148 H₁ H₂ F₁ F₂ (hψ.map g) (fun b a => congrArg g (p₁ b a))
    fun a b => congrArg g (p₂ a b)
  have hψ' : ConvexMeasureCellNs fun x => ψ (h₁ x, h₂ x) := hψ.comp (H₁.measurable_exp_eq_of_cont_lem_2.prodMk H₂.measurable_exp_eq_of_cont_lem_2)
  have tor : ConvexMeasureCellNs fun a => (t : K) ^ convexMeasureDef_80 p D a := (convex_measure_ne_zero_lem_20 p D).map ((t : K) ^ ·)
  set T := (IsAbsLePred24 H₁).tor p D t * (IsAbsLePred24 H₂).tor p D t with hT
  obtain ⟨u, hu⟩ : ∃ u, (IsAbsLePred24 (H₁.add H₂)).tor p D t = T * u := ⟨_, (mul_inv_cancel_left T _).symm⟩
  have hu' : u.1 = convexMeasureDef_516 C fun x => ψ (h₁ x, h₂ x) := by
    rw [← T.mul_right_inj, ← Units.val_mul, ← hu, hT, Units.val_mul]
    simp only [ConvexMeasureCellNs8.convex_measure_eq_lem_6262]
    rw [convex_measure_eq_lem_5126 _ tor, convex_measure_eq_lem_5126 _ tor, convex_measure_eq_lem_5126 _ tor, ← convex_measure_eq_lem_3192 (tor.comp H₁.measurable_exp_eq_of_cont_lem_2) (tor.comp H₂.measurable_exp_eq_of_cont_lem_2),
      ← convex_measure_eq_lem_3192 (by exact (tor.comp H₁.measurable_exp_eq_of_cont_lem_2).map₂ (tor.comp H₂.measurable_exp_eq_of_cont_lem_2) (· * ·)) (hψ'.map Units.val)]
    congr 1
    funext x
    simp only [ψ, Pi.mul_apply, Pi.add_apply, Function.comp_apply, Units.val_zpow_eq_zpow_val,
      ← zpow_add₀ t.ne_zero]
    congr 1
    ring
  rw [hu, map_mul, mul_smul]
  refine MatrixLinearExpansionNs.smul _ (convex_measure_iff_lem_54.2 ?_)
  rw [convex_measure_eq_lem_4002 hψ' hu', hu']
  exact ⟨sh Units.val, sh fun s => ((s⁻¹ : Kˣ) : K)⟩
theorem convex_measure_prop_lem_968 (hp : p ≠ 0) (e : ℕ) (F : (IsAbsLePred24 (H₁.mul ((p : ℝ) ^ e))).WittSubspaceNs26 p D c y) :
    (IsAbsLePred24 H₁).WittSubspaceNs26 p (D + e) (c * (p : ℝ) ^ e) y := by
  intro f hf hper
  have hq : (p : ℝ) ^ e ≠ 0 := pow_ne_zero e (by exact_mod_cast hp)
  have hg : ConvexMeasureCellNs (f ∘ fun b => b / (p : ℝ) ^ e) := hf.comp (measurable_id.div_const _)
  have h := F _ hg fun b => by
    rw [Function.comp_apply, add_div, div_div, ← pow_add]
    exact hper _
  have e₁ : (f ∘ fun b => b / (p : ℝ) ^ e) ∘ (fun x => (p : ℝ) ^ e * h₁ x) = f ∘ h₁ :=
    funext fun x => congrArg f (mul_div_cancel_left₀ _ hq)
  rw [convex_measure_eq_lem_5126 _ hg, e₁] at h
  rw [convex_measure_eq_lem_5126 _ hf, pow_add, mul_div_mul_right _ _ hq]
  exact h
end Cell

theorem convex_measure_prop_of_prime_lem_10 (p : ℕ) [Fact p.Prime] [CharP K p] {N : ConvexMeasureCellNs8 M} {y : M.F}
    (h : ∀ j i : ℕ, HasHasseSchmidtDerivationKernel (N.polynomial_rings_eq_lem_74 fun a => convexMeasureDef_578 K (-1) (-1) i (convexMeasureDef_80 p j a)) y y (i / (p : ℝ) ^ j)) (D : ℕ) :
    N.WittSubspaceNs26 p D 1 y := by
  intro f hf hper
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have simp : ∀ (j : ℕ) (g : ℤ → K), ConvexMeasureCellNs (g ∘ convexMeasureDef_80 p j) := fun j g => (convex_measure_ne_zero_lem_20 p j).map g
  rw [show f = f ∘ zmodZmodDef p D from funext fun a => (hper.convex_measure_eq_lem_3508 a).symm]
  refine convex_measure_prop_of_measurable_lem_38 (S := IsAbsExistsPred102 K p D) ⟨0, 1, fun _ => rfl, rfl⟩ (convex_measure_ne_zero_lem_110 (by omega) D) ?_ ?_
    (measurable_prop_lem_62 hp D) hf
  · rintro _ ⟨k, g, -, rfl⟩
    exact simp _ g
  rintro _ ⟨k, g, hg, rfl⟩
  let S : Set (ℝ → K) := {u | ∃ i < p ^ k, u = convexMeasureDef_578 K (-1) (-1) i ∘ convexMeasureDef_80 p (D + k)}
  refine (convex_measure_prop_of_submodule_lem_4 (S := S) ?_ ?_ ?_).2
  · rintro _ ⟨i, -, rfl⟩
    exact simp _ _
  · rintro _ ⟨i, hi, rfl⟩
    refine (h (D + k) i).mono ?_
    have hi' : (i : ℝ) ≤ (p : ℝ) ^ k := by exact_mod_cast hi.le
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, pow_add, mul_comm]
    gcongr
  · obtain ⟨co, matrix_linear_eq_lem_10524⟩ := sum_mem_of_prime_lem_52 p k hg
    have e : g ∘ convexMeasureDef_80 p (D + k) = ∑ i ∈ Finset.range (p ^ k), co i • convexMeasureDef_578 K (-1) (-1) i ∘ convexMeasureDef_80 p (D + k) :=
      funext fun a => by simp [matrix_linear_eq_lem_10524]
    rw [e]
    exact Submodule.sum_mem _ fun i hi =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_range.1 hi, rfl⟩)

def ConvexMeasureCellNs4 (N : ConvexMeasureCellNs8 M) (p : ℕ) {ι : Type} (y : ℕ → ι → M.F) : Prop := ∃ c : ℝ, ∀ᶠ D in atTop, ∀ i, N.WittSubspaceNs26 p D c (y D i)
namespace ConvexMeasureCellNs4
variable {N N' : ConvexMeasureCellNs8 M} {p : ℕ} {ι ι' : Type} {y y' : ℕ → ι → M.F}
theorem convex_measure_le_lem_2492 (h : ∀ D i, N.WittSubspacePointsNs4 (y D i)) : ConvexMeasureCellNs4 N p y :=
  ⟨0, .of_forall fun D i => .convex_measure_le_lem_2492 (h D i)⟩
theorem mvpoly_poly_eq_lem_14 (h : ConvexMeasureCellNs4 N p y) : ConvexMeasureCellNs4 N.mvpoly_poly_eq_lem_14 p y := h.imp fun _ hc => hc.mono fun _ hD i => (hD i).mvpoly_poly_eq_lem_14
theorem box (h : ConvexMeasureCellNs4 N p y) (h' : ConvexMeasureCellNs4 N p y') : ConvexMeasureCellNs4 N p fun D i => y D i ⊞₂ y' D i := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  exact ⟨c + c', (hc.and hc').mono fun _ hD i => (hD.1 i).box (hD.2 i)⟩
theorem convex_measure_eq_lem_564 (h : ConvexMeasureCellNs4 N p y) (h' : CoreArithmeticNs1194 p y y') : ConvexMeasureCellNs4 N p y' := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  exact ⟨c + 2 * c', (hc.and hc').mono fun _ hD i => (hD.1 i).sum_ne_zero_of_abs_lem (hD.2 i)⟩
theorem tensor_liouville_prop_lem_2 (h : ConvexMeasureCellNs4 N p y) {u : ℕ → ι → (TensorLiouvilleTellNs M)ˣ} (hu : ∀ D i, N.ConvexMeasureCellNs6 (u D i).1) :
    ConvexMeasureCellNs4 N p fun D i => convexMeasureDef_274 (u D i) • y D i :=
  h.imp fun _ hc => hc.mono fun D hD i => (hD i).tensor_liouville_prop_lem_2 (hu D i)
theorem comp (h : ConvexMeasureCellNs4 N p y) (f : ℕ → ι' → ι) : ConvexMeasureCellNs4 N p fun D i => y D (f D i) :=
  h.imp fun _ hc => hc.mono fun D hD i => hD (f D i)
theorem convex_measure_prop_lem_1706 {J : Type} [Finite J] (f : ι → J) (h : ∀ j, ConvexMeasureCellNs4 N p fun D (i : {i // f i = j}) => y D i) :
    ConvexMeasureCellNs4 N p y := by
  choose c hc using h
  obtain ⟨b, hb⟩ := (Set.finite_range c).bddAbove
  exact ⟨b, (eventually_all.2 hc).mono fun D hD i => (hD (f i) ⟨i, rfl⟩).mono (hb ⟨_, rfl⟩)⟩
end ConvexMeasureCellNs4

end PlacedTensorLiouville.MatrixLinearNs1650
