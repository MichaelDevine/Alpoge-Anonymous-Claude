import Proofs.MatrixLinear.PolynomialRingsNs8MatrixLinearExists
import Proofs.ArtinGalois.CoreArithmeticNs1418Abs436
import Proofs.ArtinGalois.OptimalSubvarietiesCoreArithmeticEq

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MixedShimuraBounds.MatrixLinearNs2350
open Matrix PureShimura PureShimura.L MixedShimura MixedShimura.PolynomialRingsNs8 Set Filter MvPolynomial
open OptimalSubvarieties (matrixMatrixDef_14)
open CoreArithmeticNs1418 (PolynomialRingsNs232)
theorem abs_exists_of_mvpoly_poly_lem_6 {ι κ : Type} [Finite κ] (P : ι → MvPolynomial κ ℂ) :
    ∃ T : Finset ι, ∀ x i, eval x (P i) ≠ 0 → ∃ j ∈ T, eval x (P j) ≠ 0 := by
  classical
  obtain ⟨T, t, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 (IsNoetherian.noetherian (Ideal.span (range P)))
  obtain ⟨T, -, rfl⟩ := Finset.subset_set_image_iff.1 (t.trans_eq image_univ.symm)
  exact ⟨T, fun x i n => by_contra fun u => n ((e.le.trans (Ideal.span_le (I := RingHom.ker (eval x)).2 fun f w =>
    let ⟨j, a, b⟩ := Finset.mem_image.1 w; b ▸ not_not.1 fun z => u ⟨j, a, z⟩)) (Ideal.subset_span ⟨i, rfl⟩))⟩
variable {n : ℕ} {D : SchemesCurvesNs262 n} {μ₀ : IsPolynomialRingsEqPred490 n ℂ} {Γ : Subgroup (matrixLinearDef_768 n)} {k c : ℕ} {F : MatrixLinearNs718 D μ₀ → ℂ}
  {H : ℕ → IsPolynomialRingsEqPred490 n ℚ → Prop}
variable (D μ₀ Γ H) in
def coreArithmeticDef_1042 (k c : ℕ) : Submodule ℂ (MatrixLinearNs718 D μ₀ → ℂ) := .span ℂ {F | ∃ χ, H c χ ∧ IsForm D μ₀ Γ k χ F}
variable (D μ₀ Γ H) in
def IsAbsSumIffPred2 (δ : ℕ) : Set (IsPolynomialRingsEqPred490 n ℂ → ℂ) := {F | ∃ k ≤ δ, ∃ (s : Finset (IsPolynomialRingsEqPred490 n ℚ)) (f : IsPolynomialRingsEqPred490 n ℚ → MatrixLinearNs718 D μ₀ → ℂ),
  (∀ χ ∈ s, H δ χ ∧ IsForm D μ₀ Γ k χ (f χ) ∧ ∀ χ' ∈ s, ∀ x ∈ D.u, χ ⬝ᵥ x = χ' ⬝ᵥ x) ∧
    ∀ μ B, IsFrame D μ₀ μ B → (F μ = 0 ↔ ∑ χ ∈ s, f χ B = 0)}
theorem submodule_abs_eventually_lem (ht : ∀ χ, ∀ᶠ c in atTop, H c χ) {χ} (h : F ∈ MatrixLinearNs20 D μ₀ Γ k χ) : ∀ᶠ c in atTop, F ∈ coreArithmeticDef_1042 D μ₀ Γ H k c := by
  induction h using Submodule.span_induction with
  | mem F h => exact h.elim fun χ u => (ht χ).mono fun _ v => Submodule.subset_span ⟨χ, v, u.1⟩
  | zero => exact .of_forall fun _ => zero_mem _
  | add _ _ _ _ h h' => exact (h.and h').mono fun _ u => add_mem u.1 u.2
  | smul z _ _ h => exact h.mono fun _ => Submodule.smul_mem _ z
theorem matrix_linear_iff_lem_1194 (x : CoreArithmeticNs2664 D μ₀) (h : F ∈ coreArithmeticDef_1042 D μ₀ Γ H k c) (l : k ≤ c) :
    ∃ Φ ∈ IsAbsSumIffPred2 D.IsWittSubspaceLePred2 μ₀ Γ H c, ∀ μ B, IsFrame D μ₀ μ B → (Φ μ = 0 ↔ F B = 0) := by
  classical
  obtain ⟨s, f, p, rfl⟩ : ∃ (s : Finset (IsPolynomialRingsEqPred490 n ℚ)) (f : IsPolynomialRingsEqPred490 n ℚ → MatrixLinearNs718 D μ₀ → ℂ), (∀ χ ∈ s, H c χ ∧ IsForm D μ₀ Γ k χ (f χ)) ∧
      F = ∑ χ ∈ s, f χ := by
    induction h using Submodule.span_induction with
    | mem F h => exact h.elim fun χ u => ⟨{χ}, fun _ => F, by simpa using u, by simp⟩
    | zero => exact ⟨∅, 0, by simp, by simp⟩
    | smul z F _ h =>
      obtain ⟨s, f, p, rfl⟩ := h
      exact ⟨s, fun χ => z • f χ, fun χ u => ⟨(p χ u).1, by simpa using matrix_linear_eq_lem_11064 (p χ u).2 (p χ u).2 z 0⟩, Finset.smul_sum⟩
    | add F F' _ _ h h' =>
      obtain ⟨s, f, p, rfl⟩ := h
      obtain ⟨s', f', p', rfl⟩ := h'
      refine ⟨s ∪ s', fun χ => (if χ ∈ s then f χ else 0) + if χ ∈ s' then f' χ else 0, fun χ u => ?_, by simp [Finset.sum_add_distrib]⟩
      by_cases v : χ ∈ s <;> by_cases v' : χ ∈ s' <;> simp only [v, v', if_true, if_false, add_zero, zero_add]
      exacts [⟨(p χ v).1, by simpa using matrix_linear_eq_lem_11064 (p χ v).2 (p' χ v').2 1 1⟩, p χ v, p' χ v', ((Finset.mem_union.1 u).elim v v').elim]
  have q : ∀ μ B, IsFrame D μ₀ μ B → ((if ∀ B, IsFrame D μ₀ μ B → ∑ χ ∈ s, f χ B = 0 then 0 else 1 : ℂ) = 0 ↔ ∑ χ ∈ s, f χ B = 0) :=
    fun μ B u => ⟨fun e => by_contra fun z => by rw [if_neg fun y => z (y B u)] at e; exact one_ne_zero e, fun e => if_pos fun B' u' => by
      obtain ⟨g, d, rfl⟩ := x.two μ B' B u' u
      rw [← Finset.sum_congr rfl fun χ v => (p χ v).2.wt μ B' u' g d, ← Finset.sum_mul]
      exact mul_eq_zero_of_left e _⟩
  exact ⟨_, ⟨k, l, s, f, fun χ o => ⟨(p χ o).1, ⟨(p χ o).2.1, (p χ o).2.2, (p χ o).2.3, (p χ o).2.4, (p χ o).2.5⟩, fun _ _ y v => by
    rw [(Submodule.mem_bot _).1 v, dotProduct_zero, dotProduct_zero]⟩, q⟩, fun μ B u => (q μ B u).trans (by rw [Finset.sum_apply])⟩
variable {κ : Type} [Fintype κ] {G : κ → MatrixLinearNs718 D μ₀ → ℂ}
theorem mvpoly_poly_card_eventually_lem (h : ∀ i, ∃ χ, G i ∈ MatrixLinearNs20 D μ₀ Γ k χ) (i₀) (α : Multiset κ) : ∃ χ, G i₀ * (α.map G).prod ∈ MatrixLinearNs20 D μ₀ Γ (k * (α.card + 1)) χ := by
  induction α using Multiset.induction with
  | empty => simpa using h i₀
  | cons i α ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm, mul_comm (G i), Multiset.card_cons, mul_add_one]
    exact ih.elim fun _ u => (h i).elim fun _ v => ⟨_, submodule_mem_lem_168 u v⟩
theorem mvpoly_poly_mem_lem_10 (ht : ∀ χ, ∀ᶠ c in atTop, H c χ) (h : ∀ i, ∃ χ, G i ∈ MatrixLinearNs20 D μ₀ Γ k χ) (i₀) (d : ℕ) : ∀ᶠ c in atTop, ∀ P : MvPolynomial κ ℂ, P.IsHomogeneous d →
    (fun B => G i₀ B * eval (G · B) P) ∈ coreArithmeticDef_1042 D μ₀ Γ H (k * (d + 1)) c := by
  classical
  refine ((eventually_all_finite (Finsupp.finite_of_degree_eq d)).2 fun α _ => (mvpoly_poly_card_eventually_lem h i₀ α.toMultiset).elim fun _ => submodule_abs_eventually_lem ht).mono
    fun c u P p => ?_
  have d' : ∀ α ∈ P.support, α.degree = d := fun α v => by_contra fun z => mem_support_iff.1 v (p.coeff_eq_zero z)
  convert sum_mem fun α v => Submodule.smul_mem _ (P.coeff α) (show _ ∈ coreArithmeticDef_1042 D μ₀ Γ H (k * (d + 1)) c by
    have := u α (d' α v); rwa [Finsupp.card_toMultiset, show α.sum (fun _ => id) = d from d' α v] at this) using 1
  ext B
  simp [eval_eq, Finset.mul_sum, Finset.prod_multiset_map_count, mul_left_comm]
variable {B₀ : MatrixLinearNs718 D μ₀} {k₀ χ₀ E} (K : SchemesCurvesNs38 B₀ k₀ χ₀ E) (A : SchemesCurvesGaloisNs D μ₀ Γ) {Θ : IsPolynomialRingsEqPred490 n ℂ → κ → ℂ}
  (finrankDef_12 : ∀ i, ∃ χ f, NormMatrixDetStruct D μ₀ 0 χ f ∧ ∀ μ B, IsFrame D μ₀ μ B → f B = Θ μ i) (ne : ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, Θ μ ≠ 0)
  (pa : ∀ γ ∈ Γ, ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, MatrixLinearNs2372.ConvexMeasureNs1122 (Θ μ) (Θ (artinGaloisDef_1108 ℂ γ *ᵥ μ)))
include K A finrankDef_12 ne pa
theorem linear_recurrence_le_lem {μ B} (y : IsFrame D μ₀ μ B) : ∃ (k : ℕ) (i₀ : κ) (G : κ → MatrixLinearNs718 D μ₀ → ℂ), (∀ i, ∃ χ, G i ∈ MatrixLinearNs20 D μ₀ Γ k χ) ∧ G i₀ B ≠ 0 ∧
    ∀ μ B, IsFrame D μ₀ μ B → G i₀ B ≠ 0 → MatrixLinearNs2372.ConvexMeasureNs1122 (Θ μ) (G · B) := by
  choose χ f p q using finrankDef_12
  obtain ⟨i₀, polynomial_rings_eq_lem_4406⟩ := Function.ne_iff.1 (ne μ y.1)
  obtain ⟨c, S⟩ := K.matrix_linear_le_lem_2338 A ((finite_range χ).insert χ₀)
  obtain ⟨μ₁, y₁⟩ := K.fr
  obtain ⟨m, g⟩ := (eventually_all.2 fun i => K.matrix_linear_mem_lem_1870 (Γ := Γ) (𝒳 := insert χ₀ (range χ)) ⟨matrix_linear_eq_lem_4790 (p i), (p i).submodule_mem_lem_284 μ₁ B₀ y₁⟩
    (AddSubmonoid.subset_closure (.inr ⟨i, rfl⟩)) fun _ _ => rfl).exists
  have G := fun i => K.mvpolyPolyDef_420 (c := c) (m := 2 * c + m) (mem_insert _ _) (g i) (by omega) 0
  simp only [zero_add, pow_one] at G
  choose Φ a1 a2 using fun j i => K.sumDef_340 A (S _ K.fr) (K.artin_galois_eq_lem_2814 (K.artin_galois_eq_lem_6384 (K.abs_eventually_lem_26 (G i₀) j) (G i)) (le_add_of_nonneg_left (by positivity)))
  obtain ⟨j, n⟩ : ∃ j, Φ j i₀ B ≠ 0 := by_contra fun c => by
    have := matrix_linear_eq_zero_of_norm_sum_lem (z' := fun i : Empty => i.elim) (by simpa only [pow_zero, one_mul] using (a2 0 i₀ B ⟨μ, y⟩).summable.norm) .of_finite
      (fun j => (a2 j i₀ B ⟨μ, y⟩).tsum_eq.trans ((not_not.1 fun v => c ⟨j, v⟩).trans tsum_empty.symm)) (1 : Γ) fun i => i.elim
    have i := (K.convexMeasureDef_212 (G i₀) K.fr).1.polynomial_rings_eq_lem_48 A ⟨μ, y⟩ 1
    rw [this, Subgroup.coe_one, matrix_eq_lem_1670, matrix_eq_lem_608, submodule_eq_lem_66, Pi.mul_apply, q _ _ _ y] at i
    exact mul_ne_zero polynomial_rings_eq_lem_4406 (pow_ne_zero _ (K.ne B ⟨μ, y⟩)) i.symm
  refine ⟨_, i₀, Φ j, fun i => ⟨_, a1 j i⟩, n, fun μ B y n => ?_⟩
  have e : ∀ i, Φ j i B * Θ μ i₀ = Φ j i₀ B * Θ μ i := fun i => ((a2 j i B ⟨μ, y⟩).mul_right _).unique (by
    convert (a2 j i₀ B ⟨μ, y⟩).mul_right _ using 2 with t
    obtain ⟨μ', v, rfl, -⟩ := matrix_linear_exists_lem_1504 A y t
    obtain ⟨s, -, w⟩ := pa _ t.out.2 _ v.1
    simp only [w, Pi.mul_apply, q _ _ _ v, Pi.smul_apply, smul_eq_mul]
    ring)
  have z : Θ μ i₀ ≠ 0 := fun z => ne μ y.1 (funext fun i => (mul_eq_zero.1 ((e i).symm.trans (mul_eq_zero_of_right _ z))).resolve_left n)
  exact ⟨_, div_ne_zero n z, funext fun i => by rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← e, mul_div_cancel_right₀ _ z]⟩
theorem matrix_eq_lem_724 (ht : ∀ χ, ∀ᶠ c in atTop, H c χ) (matrixDef_896 : ∀ c, ∀ Φ ∈ IsAbsSumIffPred2 D.IsWittSubspaceLePred2 μ₀ Γ H c, ∀ p ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, Φ p ≠ 0 → ∃ P : MvPolynomial κ ℂ, eval (Θ p) P ≠ 0 ∧
    ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, Φ μ = 0 → eval (Θ μ) P = 0) (δ : ℕ) : ∀ᶠ c in atTop, ∀ P, PolynomialRingsNs232 univ δ P → ∀ p ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, eval (Θ p) P ≠ 0 →
      ∃ Φ ∈ IsAbsSumIffPred2 D.IsWittSubspaceLePred2 μ₀ Γ H c, Φ p ≠ 0 ∧ ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, eval (Θ μ) P = 0 → Φ μ = 0 := by
  choose! β y using K.ex
  choose k i₀ G g1 g2 coreArithmeticDef_2204 using fun p : matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ => linear_recurrence_le_lem K A finrankDef_12 ne pa (y p p.2)
  choose Q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 using fun p : matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ => show ∃ P : MvPolynomial κ ℂ, eval (Θ p) P ≠ 0 ∧ ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, G p (i₀ p) (β μ) = 0 →
      eval (Θ μ) P = 0 by
    obtain ⟨c, u, l⟩ := (((g1 p (i₀ p)).elim fun _ => submodule_abs_eventually_lem ht).and (eventually_ge_atTop (k p))).exists
    obtain ⟨Φ, v, w⟩ := matrix_linear_iff_lem_1194 K.toCoreArithmeticNs2664 u l
    exact (matrixDef_896 c Φ v p p.2 (mt (w _ _ (y p p.2)).1 (g2 p))).imp fun P t => ⟨t.1, fun μ m z => t.2 μ m ((w _ _ (y μ m)).2 z)⟩
  obtain ⟨T, t⟩ := abs_exists_of_mvpoly_poly_lem_6 Q
  refine (T.eventually_all.2 fun j _ => (eventually_all_finite (finite_le_nat δ)).2 fun d _ => (mvpoly_poly_mem_lem_10 ht (g1 j) (i₀ j) d).and
    (eventually_ge_atTop (k j * (d + 1)))).mono fun c u P ⟨⟨d, l, h⟩, _⟩ p m z => ?_
  obtain ⟨j, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := t _ ⟨p, m⟩ (witt_subspace_eq_lem_336 _)
  obtain ⟨Φ, v, w⟩ := matrix_linear_iff_lem_1194 K.toCoreArithmeticNs2664 ((u j mvpolyPolyDef_950 d l).1 P h) (u j mvpolyPolyDef_950 d l).2
  have e : ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, Φ μ = 0 ↔ G j (i₀ j) (β μ) ≠ 0 → eval (Θ μ) P = 0 := fun μ m => by
    rw [w _ _ (y μ m), mul_eq_zero, or_iff_not_imp_left]
    refine imp_congr_right fun z => ?_
    obtain ⟨s, s0, e⟩ := coreArithmeticDef_2204 j _ _ (y μ m) z
    rw [e, OptimalSubvarieties.artin_galois_eq_zero_of_mvpoly_poly_lem_26 h, mul_eq_zero_iff_left (pow_ne_zero _ s0)]
  exact ⟨Φ, v, fun w => z ((e p m).1 w (mt (core_arithmetic_exists_lem_182 j p m) core_arithmetic_eq_lem_9840)), fun μ m z => (e μ m).2 fun _ => z⟩
end MixedShimuraBounds.MatrixLinearNs2350
