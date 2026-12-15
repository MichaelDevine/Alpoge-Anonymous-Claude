import Proofs.WittSubspace.MMatrixLinearExists
import Proofs.MatrixLinear.AMatrixLinearEqPart4
import Proofs.MatrixLinear.ZMvpolyPolyEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs880.M
open Matrix PureShimura.MatrixLinearNs806 PureShimura.Z.ConvexMeasureSitesNs Filter Topology
open MvPolynomial (eval X zeroLocus vanishingIdeal eval_X eval_C aeval)
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open MatrixLinearNs2372.F (linear_recurrence_le_lem AlgebraicNumbers ArtinGaloisNs4)

section
variable {ι A : Type} [Fintype ι]
lemma closed_exists_lem {E : Set (ι → ℂ)} (h : ∀ e ∈ E, ∃ h, eval e h ≠ 0 ∧ ∀ z, MatrixLinearNs332 E z → eval z h ≠ 0 → z ∈ E) {z : ι → ℂ} (hz : MatrixLinearNs332 E z) :
    z ∈ closure E := by
  have pr : ∀ y : ι → ℂ, (RingHom.ker (eval y)).IsPrime := fun y => RingHom.ker_isPrime _
  obtain ⟨P, p1, p2⟩ := Ideal.exists_minimalPrimes_le (I := vanishingIdeal ℂ E) (J := RingHom.ker (eval z)) fun p u => hz p u
  obtain ⟨g, g1, g2⟩ := Z.A.ideal_prime_le_lem_20 p1
  obtain ⟨e, e1, e2⟩ : ∃ e ∈ E, eval e g ≠ 0 := by
    by_contra! w
    exact g1 (p1.1.2 w)
  obtain ⟨f, f1, f2⟩ := h e e1
  exact closure_mono (fun y u => f2 y (fun Q q => u.1 Q (p1.1.2 q)) u.2)
    (Z.A.core_arithmetic_eq_of_coprime_norm_lem p1.1.1 (fun w => f1 (g2 _ (pr e) (fun _ u => u e e1) e2 w)) fun _ u => p2 u)
omit [Fintype ι] in
lemma artin_galois_le_lem_2912 {K : Type} [Field K] (ν : AbsoluteValue K ℝ) {l : Filter A} {e : A → ι → K} {z : ι → K}
    (h : ∀ i, Tendsto (fun a => ν (e a i - z i)) l (𝓝 0)) (P : MvPolynomial ι K) :
    Tendsto (fun a => ν (eval (e a) P - eval z P)) l (𝓝 0) := by
  letI := ν.toNormedField
  exact tendsto_iff_norm_sub_tendsto_zero.1 ((P.continuous_eval.tendsto z).comp
    (tendsto_pi_nhds.2 fun i => tendsto_iff_norm_sub_tendsto_zero.2 (h i)))
lemma convexMeasureDef_2 (ν : AbsoluteValue ℂ ℝ) (𝒰 : Ultrafilter A) {e : A → ι → ℂ} (b : ∀ i, ∃ B, ∀ᶠ a in (𝒰 : Filter A), ν (e a i) ≤ B)
    {F : Set (ι → ℂ)} (f : F.Finite) (h : ∀ z, (∀ P, Tendsto (fun a => ν (eval (e a) P)) 𝒰 (𝓝 0) → eval z P = 0) → z ∈ F) :
    ∃ z ∈ F, ∀ i, Tendsto (fun a => ν (e a i - z i)) 𝒰 (𝓝 0) := by
  have IsMvpolyPolyCardExistsPred10 : ∀ P, ∃ B, ∀ᶠ a in (𝒰 : Filter A), ν (eval (e a) P) ≤ B := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c => exact ⟨ν c, .of_forall fun a => by rw [eval_C]⟩
    | add P Q p q =>
      obtain ⟨⟨B, p⟩, B', q⟩ := p, q
      exact ⟨B + B', (p.and q).mono fun a k => by rw [map_add]; exact (ν.add_le _ _).trans (add_le_add k.1 k.2)⟩
    | mul_X P i p =>
      obtain ⟨⟨B, p⟩, B', q⟩ := p, b i
      exact ⟨B * B', (p.and q).mono fun a k => by
        rw [map_mul (eval _), eval_X, map_mul]; exact mul_le_mul k.1 k.2 (ν.nonneg _) ((ν.nonneg _).trans k.1)⟩
  have sq : ∀ P Q (B : ℝ), (∀ᶠ a in (𝒰 : Filter A), ν (eval (e a) P) ≤ B * ν (eval (e a) Q)) →
      Tendsto (fun a => ν (eval (e a) Q)) 𝒰 (𝓝 0) → Tendsto (fun a => ν (eval (e a) P)) 𝒰 (𝓝 0) := fun P Q B k t =>
    squeeze_zero' (.of_forall fun _ => ν.nonneg _) k (mul_zero B ▸ t.const_mul B)
  let J : Ideal (MvPolynomial ι ℂ) := ⟨⟨⟨{P | Tendsto (fun a => ν (eval (e a) P)) 𝒰 (𝓝 0)}, fun p q => squeeze_zero
    (fun _ => ν.nonneg _) (fun _ => by rw [map_add]; exact ν.add_le _ _) (add_zero (0 : ℝ) ▸ Tendsto.add p q)⟩, by simp⟩,
    fun P Q => (IsMvpolyPolyCardExistsPred10 P).elim fun B k => sq _ Q B (k.mono fun a k => by
      rw [smul_eq_mul, map_mul (eval _), map_mul]; exact mul_le_mul_of_nonneg_right k (ν.nonneg _))⟩
  have o : 1 ∉ J := fun k : Tendsto _ _ _ => by simp at k
  have pr : J.IsPrime := ⟨(Ideal.ne_top_iff_one J).2 o, fun {P Q} k => or_iff_not_imp_left.2 fun n => by
    obtain ⟨δ, d, n⟩ : ∃ δ > 0, ¬ ∀ᶠ a in (𝒰 : Filter A), ν (eval (e a) P) < δ := by
      by_contra! w
      exact n (tendsto_order.2 ⟨fun _ c => .of_forall fun _ => c.trans_le (ν.nonneg _), w⟩)
    exact sq Q _ δ⁻¹ ((Ultrafilter.eventually_not.2 n).mono fun a c => by
      rw [map_mul (eval _), map_mul, le_inv_mul_iff₀ d]; exact mul_le_mul_of_nonneg_right (not_lt.1 c) (ν.nonneg _)) k⟩
  obtain ⟨z, m, le⟩ := (pr.inf_le' (s := f.toFinset) (f := fun z => RingHom.ker (eval z))).1 fun P k => Z.A.ideal_exists_of_mvpoly_poly_lem_12 pr o fun y hy _ =>
    Finset.inf_le (f := fun z => RingHom.ker (eval z)) (f.mem_toFinset.2 (h y hy)) k
  refine ⟨z, f.mem_toFinset.1 m, fun i => ?_⟩
  have : Tendsto _ _ _ := le (show X i - MvPolynomial.C (z i) ∈ RingHom.ker (eval z) by simp)
  simpa only [map_sub, eval_X, eval_C] using this
lemma IsAbelianHeightsLePred24 {B : Type} (𝒰 : Ultrafilter A) {f : A → B} {S : Set B} (h : S.Finite) (m : ∀ a, f a ∈ S) :
    ∃ a₀, ∀ᶠ a in (𝒰 : Filter A), f a = f a₀ := by
  obtain ⟨b, -, k⟩ := (𝒰.eventually_exists_mem_iff (P := fun b a => f a = b) h).1 (.of_forall fun a => ⟨_, m a, rfl⟩)
  obtain ⟨a, rfl⟩ := k.exists
  exact ⟨a, k⟩
lemma tensor_liouville_mem_lem_12 {V : ValuationSubring ℂ} (h : ∀ q : ℚ, (q : ℂ) ∈ V) {a : ℂ} (m : IsAlgebraic ℚ a) : a ∈ V :=
  (IsIntegrallyClosed.isIntegral_iff.1 (m.isIntegral.map_of_comp_eq (T := V) ((algebraMap ℚ ℂ).codRestrict V h) (RingHom.id ℂ)
    rfl)).elim fun b e => (show b.1 = a from e) ▸ b.2
lemma artin_galois_eq_lem_7226 {V : ValuationSubring ℂ} {s : V.toSubring →+* ℂ} (f : IsPrimeEqPred80 s) (h : ∀ q : ℚ, (q : ℂ) ∈ V) (ξ : ι → V.toSubring) {P}
    (k : ∀ τ : LinearRecurrenceNs94, (∀ a ∈ AlgebraicNumbers, τ a = a) → eval (fun j => τ (ξ j)) P = 0) : eval (fun j => s (ξ j)) P = 0 := by
  refine Z.mvpoly_poly_eq_zero_lem_256.2 (fun Q q => ?_) P (Z.A.matrix_linear_eq_lem_6230 ι _ P k)
  let φ : AlgebraicNumbers →+* V.toSubring := (algebraMap AlgebraicNumbers ℂ).codRestrict _ fun a => tensor_liouville_mem_lem_12 h (Z.A.ideal_mem_lem_20 a)
  have e := MvPolynomial.eval₂_comp_left s φ ξ Q
  rw [show MvPolynomial.eval₂ φ ξ Q = 0 from Subtype.ext ((MvPolynomial.eval₂_comp_left V.toSubring.subtype φ ξ Q).trans q), map_zero,
    show s.comp φ = algebraMap AlgebraicNumbers ℂ from RingHom.ext fun a => f _ (Z.A.ideal_mem_lem_20 a)] at e
  exact e.symm
end

variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {σ τ : LinearRecurrenceNs94} {x x' y y' : IsPolynomialRingsEqPred490 D.n ℝ} {u w : ℕ → CoreArithmeticNs1920 D.n ℤ} {M : ℕ} {c₀ : Fin (C.r M)} {c₁ : Fin (C.r 3)}
variable (c₀ c₁) in
def CoreArithmeticNs3744 : Set (Fin (C.r M) ⊕ Fin (C.r 3) → ℂ) :=
  {e | ∃ x ∈ D.X, C.θ M x c₀ ≠ 0 ∧ C.θ 3 x c₁ ≠ 0 ∧ e = Sum.elim (linear_recurrence_le_lem (C.θ M) c₀ x) (linear_recurrence_le_lem (C.θ 3) c₁ x)}
section
variable (M0 : 0 < M) (LinearRecurrenceNs110 : 3 ∣ M)
include M0 LinearRecurrenceNs110
lemma statement_type_bridge (m : C.SchemesCurvesNs244 σ y y' u) (c₀ : Fin (C.r M)) : ∃ P : Fin (C.r M) → MvPolynomial (Fin (C.r M) ⊕ Fin (C.r M)) ℂ,
    ∀ τ : LinearRecurrenceNs94, τ (C.ζ M) = σ (C.ζ M) → ∀ x ∈ D.X, C.θ M x c₀ ≠ 0 → ((∀ k, eval (Sum.elim (fun i => τ (linear_recurrence_le_lem (C.θ M) c₀ x i))
      (linear_recurrence_le_lem (C.θ M) c₀ x)) (P k) = 0) ↔ (matrixLinearDef_1564 C).IsMatrixLinearExistsPred124 τ u M x x) := by
  obtain ⟨A, a, h⟩ := C.lin M σ y y' u M0 LinearRecurrenceNs110 m
  obtain ⟨u', -, i⟩ := C.inv _ _ _ _ m
  refine ⟨fun k => ∑ l, MvPolynomial.C (A k l) * X (.inr l) - (∑ l, MvPolynomial.C (A c₀ l) * X (.inr l)) * X (.inl k),
    fun τ z x hx n => ?_⟩
  have ex := C.ex M (τ.trans σ.symm) M0 LinearRecurrenceNs110 (σ.symm_apply_eq.2 z)
  obtain ⟨x₂, t, m₁, t1⟩ := ex.1 x hx
  obtain ⟨-, h₂, s, s0, e₂⟩ := ex.2 _ _ _ m₁ t1
  obtain ⟨x₃, v, m₂, v1⟩ := (h x₂ h₂).1
  obtain ⟨s', s1, e₃⟩ := (h x₂ h₂).2 _ _ m₂ v1
  have m₃ := C.mul _ _ _ _ _ _ _ m₁ m₂
  rw [show (τ.trans σ.symm).trans σ = τ from RingEquiv.ext fun _ => σ.apply_symm_apply _] at m₃
  have c₃ : MatrixLinearNs774 M (v M * t M) (u M) := mul_one (u M) ▸ matrix_dvd_lem_12 v1 t1
  have h₃ := (C.wf _ _ _ _ m₃).2.1
  have n' := (map_ne_zero τ).2 n
  obtain ⟨r, abelianHeightsDef_526, e⟩ : ∃ r : ℂ, r ≠ 0 ∧ A *ᵥ C.θ M x₃ = r • fun i => τ (linear_recurrence_le_lem (C.θ M) c₀ x i) :=
    ⟨s' * σ s * τ (C.θ M x c₀), mul_ne_zero (mul_ne_zero s1 ((map_ne_zero σ).2 s0)) n', e₃.trans (funext fun i => by
      simp only [e₂, Pi.smul_apply, smul_eq_mul, map_mul, RingEquiv.trans_apply, RingEquiv.apply_symm_apply, linear_recurrence_le_lem, map_div₀]
      field_simp)⟩
  simp only [map_sub, map_sum, map_mul, eval_C, eval_X, Sum.elim_inl, Sum.elim_inr, sub_eq_zero]
  refine Iff.trans (b := ConvexMeasureNs1122 (C.θ M x₃) (C.θ M x)) ⟨fun k => ?_, fun ⟨q, _, k⟩ => ?_⟩ (((C.base M M0 LinearRecurrenceNs110).1.sep _ h₃ _ hx).trans
    ⟨fun ⟨β, g, k⟩ => ⟨_, by simpa only [← k] using ((matrix_abs_lt_lem_2 D (matrixLinearDef_1564 C) _ _ _ _ m₃).2.2.1 β (core_arithmetic_le_lem_6248 LinearRecurrenceNs110 g)).1,
      one_mul (u M) ▸ matrix_dvd_lem_12 (core_arithmetic_mem_lem_1012 g) c₃⟩, fun k => ?_⟩)
  · have q : linear_recurrence_le_lem (C.θ M) c₀ x = ((A *ᵥ linear_recurrence_le_lem (C.θ M) c₀ x) c₀ / r) • C.θ M x₃ :=
      mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det A).2 a.isUnit) (by
        rw [mulVec_smul, e, smul_smul, div_mul_cancel₀ _ abelianHeightsDef_526]; exact funext k)
    generalize (A *ᵥ linear_recurrence_le_lem (C.θ M) c₀ x) c₀ / r = b at q
    rw [matrix_linear_eq_lem_7162, inv_smul_eq_iff₀ n, smul_smul] at q
    exact ⟨_, left_ne_zero_of_mul ((congrFun q c₀).symm.trans_ne n), q⟩
  · have q : A *ᵥ linear_recurrence_le_lem (C.θ M) c₀ x = ((C.θ M x c₀)⁻¹ * q * r) • fun i => τ (linear_recurrence_le_lem (C.θ M) c₀ x i) := by
      rw [mul_smul, mul_smul, ← e, ← mulVec_smul, ← k, ← mulVec_smul, matrix_linear_eq_lem_7162]
    exact fun l => (congrFun q l).trans (congrArg (· * _) ((congrFun q c₀).trans (by
      rw [Pi.smul_apply, linear_recurrence_le_lem, div_self n, map_one, smul_eq_mul, mul_one])).symm)
  obtain ⟨β, g, _, rfl, k⟩ := (matrixLinearDef_1564 C).core_arithmetic_mem_lem_432 M0 LinearRecurrenceNs110 (matrix_eq_lem_2002 (i M M0)) ⟨_, m₃, c₃⟩ k ⟨1, one_mem _, x, rfl, (CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_248 x).symm⟩
  exact ⟨β, g, k⟩
lemma val_lt_lem_128 (h : ∀ a ∈ AlgebraicNumbers, τ a = a) (m : x ∈ D.X) :
    ∃ x' t, C.SchemesCurvesNs244 τ x x' t ∧ MatrixLinearNs774 M (t M) 1 ∧ ArtinGaloisNs4 D.X (C.θ M) τ x x' ∧ ArtinGaloisNs4 D.X (C.θ 3) τ x x' := by
  have ex := C.ex M τ M0 LinearRecurrenceNs110 (h _ (artin_galois_iff_lem_346 C M0 LinearRecurrenceNs110))
  obtain ⟨x', t, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := ex.1 x m
  exact ⟨x', t, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, ex.2 _ _ _ linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500,
    (C.ex 3 τ three_pos dvd_rfl (h _ (artin_galois_iff_lem_346 C three_pos dvd_rfl))).2 _ _ _ linear_recurrence_eq_lem_486 (C.wf _ _ _ _ linear_recurrence_eq_lem_486).2.2.1⟩
lemma convex_measure_eq_lem_120 (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) {z} (h : MatrixLinearNs332 (CoreArithmeticNs3744 c₀ c₁) z) (m : y ∈ D.X) (n : C.θ 3 y c₁ ≠ 0) (e : z ∘ .inr = linear_recurrence_le_lem (C.θ 3) c₁ y) :
    ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, C.θ M (arithmeticAction γ y) c₀ ≠ 0 ∧ linear_recurrence_le_lem (C.θ M) c₀ (arithmeticAction γ y) = z ∘ .inl := by
  obtain ⟨c, -⟩ := matrix_linear_le_lem_368 D
  have B := (C.base M M0 LinearRecurrenceNs110).1
  obtain ⟨𝒰, hE, le⟩ := mem_closure_iff_ultrafilter.1 (closed_exists_lem (by
    rintro _ ⟨x, m, n, n', rfl⟩
    obtain ⟨S, s1, s2⟩ := B.model.polynomial_rings_prop_of_mvpoly_poly_lem_412 x m
    refine ⟨(∏ i ∈ S, X (.inl i)) * X (.inr c₁), ?_, fun z hz h => ?_⟩
    · simp only [map_mul, map_prod, eval_X]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i w => div_ne_zero (Finset.prod_ne_zero_iff.1 s2 i w) n) (div_ne_zero n' n')
    simp only [map_mul, map_prod, eval_X] at h
    obtain ⟨y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := artin_galois_exists_of_abs_prod_lem B (hz.map .inl (by rintro _ ⟨x, m, n, -, rfl⟩; exact ⟨x, m, n, rfl⟩)) ⟨_, s1, left_ne_zero_of_mul h⟩
    have IsWittSubspaceLtPred50 := (artin_galois_eq_of_abs_lem_20 cn c core_arithmetic_eq_lem_15778 (fun γ g => ⟨γ, core_arithmetic_le_lem_6248 LinearRecurrenceNs110 g, (one_mul _).trans (mul_one _).symm⟩) C M0 LinearRecurrenceNs110 (a := c₁)
      (hz.map id (by rintro _ ⟨x, m, n, -, rfl⟩; exact ⟨x, m, n, rfl, congrArg (linear_recurrence_le_lem (C.θ 3) c₁) (submodule_eq_lem_66 x).symm⟩)) core_arithmetic_le_lem_1694 y2 h_val_hyp_172).trans
      (congrArg _ (submodule_eq_lem_66 y))
    exact ⟨y, core_arithmetic_le_lem_1694, y2, (div_ne_zero_iff.1 ((congrFun IsWittSubspaceLtPred50 c₁).symm.trans_ne (right_ne_zero_of_mul h))).1, by
      rw [← h_val_hyp_172, ← IsWittSubspaceLtPred50]; exact (Sum.elim_comp_inl_inr z).symm⟩) h)
  obtain ⟨q, hq⟩ := Eventually.choice (l := 𝒰.toFilter) (r := fun e x => x ∈ D.X ∧ C.θ M x c₀ ≠ 0 ∧ C.θ 3 x c₁ ≠ 0 ∧
    e = Sum.elim (linear_recurrence_le_lem (C.θ M) c₀ x) (linear_recurrence_le_lem (C.θ 3) c₁ x)) hE
  have t := tendsto_pi_nhds.1 (tendsto_id'.2 le)
  obtain ⟨T, t1, t2⟩ := (polynomial_rings_eq_lem_3516 C).model.polynomial_rings_prop_of_mvpoly_poly_lem_412 y m
  obtain ⟨g, x, core_arithmetic_le_lem_1694, y2, h_val_hyp_172, IsWittSubspaceLtPred50, h_eventually_hyp_96⟩ := tendsto_eventually_of_prod_lem c (polynomial_rings_eq_lem_3516 C) three_pos 𝒰 (z := q) (u := z ∘ .inr) (hq.mono fun _ a => ⟨a.1, a.2.2.1⟩)
    ((tendsto_pi_nhds.2 fun i => t (.inr i)).congr' (hq.mono fun _ a => congrArg (· ∘ Sum.inr) a.2.2.2)) t1
    (e ▸ Finset.prod_ne_zero_iff.2 fun i w => div_ne_zero (Finset.prod_ne_zero_iff.1 t2 i w) n)
  obtain ⟨δ, d, rfl⟩ := ((polynomial_rings_eq_lem_3516 C).sep _ m _ core_arithmetic_le_lem_1694).1 (matrix_linear_prop_lem_1048 n IsWittSubspaceLtPred50 (congrFun (h_eventually_hyp_96.trans e)))
  obtain ⟨β, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := IsSubmoduleIffPred M0 𝒰 (g := fun e => (g e)⁻¹) (y2.mono fun _ => inv_mem)
  refine ⟨β * δ, mul_mem mvpoly_poly_eq_lem_1986 d, ?_⟩
  rw [CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_24950]
  refine polynomial_rings_ne_zero_of_tendsto_lem c B (polynomial_rings_mem_lem_224 mvpoly_poly_eq_lem_1986 core_arithmetic_le_lem_1694) (tendsto_eq_lem_170 mvpoly_poly_eq_lem_1986 h_val_hyp_172) (x := q) ((hq.and polynomial_rings_eq_lem_4406).mono fun e a => ⟨a.1.2.1, ?_⟩)
    ((tendsto_pi_nhds.2 fun i => t (.inl i)).congr' (hq.mono fun _ a => congrArg (· ∘ Sum.inl) a.2.2.2))
  have := core_arithmetic_prop_lem_226 B a.2 a.1.1
  rwa [inv_inv, CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_24950] at this
lemma witt_subspace_eq_lem_3204 (m : y ∈ D.X) : ((fun γ => linear_recurrence_le_lem (C.θ M) c₀ (arithmeticAction γ y)) '' D.core_arithmetic_eq_of_matrix_lem_476 3).Finite := by
  have := NeZero.mk M0.ne'
  refine (Set.finite_range fun B => linear_recurrence_le_lem (C.θ M) c₀ (arithmeticAction (Classical.epsilon fun γ => γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 ∧ separable_eq_lem_16 M γ.1 = B) y)).subset ?_
  rintro _ ⟨γ, g, rfl⟩
  obtain ⟨b, e⟩ := Classical.epsilon_spec (p := fun β => β ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 ∧ separable_eq_lem_16 M β.1 = separable_eq_lem_16 M γ.1) ⟨γ, g, rfl⟩
  have := mvpoly_poly_iff_lem_150 (c₀ := c₀) (core_arithmetic_prop_lem_226 (C.base M M0 LinearRecurrenceNs110).1 ((core_arithmetic_iff_lem_334 b g).2 (matrix_norm_iff_of_prime_lem.2 e)) (polynomial_rings_mem_lem_224 g m))
  rw [← CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_24950, inv_mul_cancel_right] at this
  exact ⟨_, this⟩
end

lemma tensor_liouville_exists_of_prime_lem {p n : ℕ} [Fact p.Prime] (g : ℕ → Fin n → Fin n → ℤ_[p]) : ∃ G : CoreArithmeticNs1920 n ℤ_[p], ∀ j, ∃ i ≥ j, matrix_linear_exists_lem_470 j (of (g i)) = matrix_linear_exists_lem_470 j G := by
  obtain ⟨G, -, φ, m, t⟩ := isCompact_univ.tendsto_subseq fun i => Set.mem_univ (g i)
  refine ⟨G, fun j => ?_⟩
  obtain ⟨i, a, b⟩ := ((eventually_ge_atTop j).and ((tendsto_iff_norm_sub_tendsto_zero.1 t).eventually_le_const
    (zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) (-j : ℤ)))).exists
  exact ⟨φ i, a.trans (m.id_le i), ideal_matrix_norm_iff_lem.2 fun k k' => ((norm_le_pi_norm _ k').trans (norm_le_pi_norm (g (φ i) - G) k)).trans b⟩

theorem matrixLinearDef_1320 (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) : IsSubmoduleProdEventuallyPred2 := fun D C p _ V s y y' i r f q m m' h => by
  suffices H : ∀ j, ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ (σ σ' : LinearRecurrenceNs94) (a a' : CoreArithmeticNs1920 D.n ℤ_[p]), (∀ z, σ z ∈ V ↔ z ∈ V) →
      (∀ z z' : V.toSubring, σ z = z' → σ' (s z) = s z') → MatrixLinearNs2044 C σ y y a → MatrixLinearNs2044 C σ' y' y' a' → matrix_linear_exists_lem_470 j (a' * deriv_coeff_abs_mem_lem γ.1) = matrix_linear_exists_lem_470 j (deriv_coeff_abs_mem_lem γ.1 * a) by
    choose γ g H using H
    obtain ⟨G, k⟩ := tensor_liouville_exists_of_prime_lem fun j => deriv_coeff_abs_mem_lem (p := p) (γ j).1
    refine ⟨G, fun j => (k j).elim fun i e => ⟨γ i, g i, ideal_matrix_zmod_iff_lem.2 e.2.symm⟩, fun σ σ' a a' a1 a2 a3 polynomial_rings_le_lem_1128 => matrix_eq_lem_2808 fun j => ?_⟩
    obtain ⟨i, l, e⟩ := k j
    rw [map_mul, map_mul, ← e, ← map_mul, ← map_mul]
    exact norm_iff_lem_36 l (H i σ σ' a a' a1 a2 a3 polynomial_rings_le_lem_1128)
  intro j
  have M0 := matrix_linear_mem_of_norm_lem_8 (p := p) (j := j)
  have LinearRecurrenceNs110 := dvd_mul_right 3 (p ^ j)
  have n : C.θ 3 y i ≠ 0 := fun z => (polynomial_rings_eq_lem_3516 C).model.ne y m (funext fun k => by rw [(h k).1, z, mul_zero]; rfl)
  have n' : C.θ 3 y' i ≠ 0 := fun z => (polynomial_rings_eq_lem_3516 C).model.ne y' m' (funext fun k => by rw [(h k).2, z, mul_zero]; rfl)
  obtain ⟨c₀, n0, b⟩ := combinatorics_graph_exists_lem_178 V ((C.base _ M0 LinearRecurrenceNs110).1.model.ne y m)
  obtain ⟨γ, g, n1, e⟩ := convex_measure_eq_lem_120 (c₀ := c₀) M0 LinearRecurrenceNs110 cn matrix_linear_le_lem_368 (z := fun l => s (Sum.elim (fun k => ⟨_, b k⟩) r l)) (fun P k => artin_galois_eq_lem_7226 f q _ fun τ t => by
    obtain ⟨x, _, -, -, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := val_lt_lem_128 (C := C) M0 LinearRecurrenceNs110 t m
    exact k _ ⟨x, mvpolyPolyDef_950.2.1, (artin_galois_eq_zero_lem_948 mvpolyPolyDef_950 _).2 n0, (artin_galois_eq_zero_lem_948 core_arithmetic_eq_lem_9840 _).2 n, funext (Sum.rec (artin_galois_exists_lem_230 mvpolyPolyDef_950 c₀) fun l =>
      (congrArg τ (eq_div_of_mul_eq n (h l).1.symm)).trans (artin_galois_exists_lem_230 core_arithmetic_eq_lem_9840 i l))⟩) m' n' (funext fun l => eq_div_of_mul_eq n' (h l).2.symm)
  refine ⟨γ⁻¹, inv_mem g, fun σ σ' a a' a1 a2 a3 polynomial_rings_le_lem_1128 => ?_⟩
  obtain ⟨u, k, -⟩ := id a3
  obtain ⟨P, hP⟩ := statement_type_bridge M0 LinearRecurrenceNs110 k c₀
  have z0 := (C.base _ M0 LinearRecurrenceNs110).2
  have matrix_linear_mem_lem_1776 : IsAlgebraic ℚ (σ (C.ζ (3 * p ^ j))) := z0.algHom σ.toRingHom.toRatAlgHom
  obtain ⟨v, v1, v2⟩ := (hP σ' ((congrArg σ' (f ⟨_, tensor_liouville_mem_lem_12 q z0⟩ z0).symm).trans ((a2 _ ⟨_, tensor_liouville_mem_lem_12 q matrix_linear_mem_lem_1776⟩ rfl).trans (f _ matrix_linear_mem_lem_1776))) _
    (polynomial_rings_mem_lem_224 g m') n1).1 fun l => by
      refine Eq.trans (congrArg (eval · _) (funext ?_)) (artin_galois_eq_lem_7226 f q (Sum.elim (fun k => ⟨_, (a1 _).2 (b k)⟩) fun k => ⟨_, b k⟩) fun τ t => ?_)
      · exact Sum.rec (fun k => (congrArg σ' (congrFun e k)).trans (a2 _ _ rfl)) (congrFun e)
      obtain ⟨x, w, abelianHeightsDef_260, complexAnalyticDef_38, mvpolyPolyDef_950, -⟩ := val_lt_lem_128 (C := C) M0 LinearRecurrenceNs110 t m
      obtain ⟨w', complexAnalyticDef_128, complexAnalyticDef_66⟩ := C.inv _ _ _ _ abelianHeightsDef_260
      refine Eq.trans (congrArg (eval · _) (funext ?_)) ((hP ((τ.symm.trans σ).trans τ) ((congrArg (fun z => τ (σ z))
        (τ.symm_apply_eq.2 (t _ (artin_galois_iff_lem_346 C M0 LinearRecurrenceNs110)).symm)).trans (t _ (mem_algebraicClosure_iff.2 matrix_linear_mem_lem_1776))) x mvpolyPolyDef_950.2.1 ((artin_galois_eq_zero_lem_948 mvpolyPolyDef_950 _).2 n0)).2
        ⟨_, C.mul _ _ _ _ _ _ _ (C.mul _ _ _ _ _ _ _ complexAnalyticDef_128 k) abelianHeightsDef_260, ?_⟩ l)
      · exact Sum.rec (fun k => congrArg (fun z => τ (σ z)) (τ.symm_apply_eq.2 (artin_galois_exists_lem_230 mvpolyPolyDef_950 c₀ k).symm).symm) (artin_galois_exists_lem_230 mvpolyPolyDef_950 c₀)
      have := core_arithmetic_dvd_lem_168 (matrix_eq_lem_450 (matrix_dvd_lem_12 artin_galois_eq_lem_6518 complexAnalyticDef_38)) (complexAnalyticDef_66 _ M0)
      rw [mul_one] at this
      simpa only [one_mul, mul_one] using matrix_dvd_lem_12 complexAnalyticDef_38 (matrix_dvd_lem_12 (artin_galois_eq_lem_6518 (A := u (3 * p ^ j))) this)
  have polynomial_rings_le_lem_1056 := witt_subspace_eq_lem_2988 g polynomial_rings_le_lem_1128
  rw [map_mul _ _ a, core_arithmetic_eq_lem_17568 a3 k M0 (dvd_mul_left _ _) artin_galois_eq_lem_6518, ← core_arithmetic_eq_lem_17568 polynomial_rings_le_lem_1056 v1 M0 (dvd_mul_left _ _) v2, ← map_mul, ← mul_assoc,
    ← map_mul, γ.inv_mul, map_one, one_mul]

theorem tensor_liouville_eq_lem_352 (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) : IsNormExistsPred6 := fun D C p _ v y i η m n val_fld_3528 => by
  by_contra! H
  choose x x1 core_arithmetic_le_lem_5742 H using fun k : ℕ => H _ (Nat.one_div_pos_of_nat (n := k))
  obtain ⟨j, hj⟩ := norm_lt_lem_110 (p := p) (n := D.n) val_fld_3528
  have M0 := matrix_linear_mem_of_norm_lem_8 (p := p) (j := j)
  have LinearRecurrenceNs110 := dvd_mul_right 3 (p ^ j)
  have d := dvd_mul_left (p ^ j) 3
  generalize 3 * p ^ j = M at M0 LinearRecurrenceNs110 d
  have := NeZero.mk M0.ne'
  have B := C.base M M0 LinearRecurrenceNs110
  have IsMatrixLinearLePred76 : ∀ k, ∃ c, C.θ M (x k) c ≠ 0 ∧ ∀ l, v.ν (linear_recurrence_le_lem (C.θ M) c (x k) l) ≤ 1 := fun k => by
    obtain ⟨c', n'⟩ := Function.ne_iff.1 (B.1.model.ne _ (x1 k))
    have : Nonempty (Fin (C.r M)) := ⟨c'⟩
    obtain ⟨c, h⟩ := Finite.exists_max fun c => v.ν (C.θ M (x k) c)
    exact ⟨c, v.ν.pos_iff.1 ((v.ν.pos n').trans_le (h c')), fun l => (map_div₀ v.ν _ _).trans_le (div_le_one_of_le₀ (h l) (v.ν.nonneg _))⟩
  obtain ⟨c₀, h0⟩ := (hyperfilter ℕ).eventually_exists_iff.1 (.of_forall IsMatrixLinearLePred76)
  have o : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ≤ 1 := fun k => div_le_one_of_le₀ (le_add_of_nonneg_left k.cast_nonneg) (by positivity)
  have n' : ∀ k, C.θ 3 (x k) i ≠ 0 := fun k z => ((core_arithmetic_le_lem_5742 k i).trans_le (o k)).ne (by rw [z, div_self n]; simp)
  obtain ⟨_, ⟨_, ⟨γ, g, rfl⟩, rfl⟩, t⟩ := convexMeasureDef_2 v.ν (hyperfilter ℕ) (e := fun k => Sum.elim (linear_recurrence_le_lem (C.θ M) c₀ (x k)) (linear_recurrence_le_lem (C.θ 3) i (x k)))
    (Sum.rec (fun l => ⟨1, h0.mono fun k a => a.2 l⟩) fun l => ⟨_, .of_forall fun k => sub_le_iff_le_add.1
      ((v.ν.le_sub _ _).trans ((core_arithmetic_le_lem_5742 k l).le.trans (o k)))⟩) ((witt_subspace_eq_lem_3204 (c₀ := c₀) M0 LinearRecurrenceNs110 m).image (Sum.elim · (linear_recurrence_le_lem (C.θ 3) i y))) fun z hz => by
      have e : z ∘ .inr = linear_recurrence_le_lem (C.θ 3) i y := funext fun l => sub_eq_zero.1 (by
        have := hz (X (.inr l) - MvPolynomial.C (linear_recurrence_le_lem (C.θ 3) i y l))
        simp only [map_sub, eval_X, eval_C] at this
        exact this (squeeze_zero (fun _ => v.ν.nonneg _) (fun k => (core_arithmetic_le_lem_5742 k l).le)
          (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop)))
      obtain ⟨γ, g, -, e'⟩ := convex_measure_eq_lem_120 (c₀ := c₀) M0 LinearRecurrenceNs110 cn matrix_linear_le_lem_368 (fun P k => hz P (tendsto_const_nhds.congr' (h0.mono fun l a =>
        (v.ν.eq_zero.2 (k _ ⟨_, x1 l, a.1, n' l, rfl⟩)).symm))) m n e
      exact ⟨_, ⟨γ, g, e'⟩, e ▸ Sum.elim_comp_inl_inr z⟩
  have n1 : C.θ M (arithmeticAction γ y) c₀ ≠ 0 := fun z => one_ne_zero (tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds (t (.inl c₀))
    (h0.mono fun k a => by simp [linear_recurrence_le_lem, z, a.1]))
  choose σ a a' s1 s2 witt_subspace_eq_lem_2272 witt_subspace_eq_lem_3180 using fun k => H k _ (inv_mem g)
  have witt_subspace_le_lem_560 := fun k => witt_subspace_eq_lem_2988 g (s2 k)
  have core_arithmetic_eq_lem_5898 := fun k => witt_subspace_eq_lem_2988 g (witt_subspace_eq_lem_2272 k)
  simp only [← CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_24950, mul_inv_cancel, CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_248] at core_arithmetic_eq_lem_5898
  choose u u1 _ using id witt_subspace_le_lem_560
  choose w abelianHeightsDef_260 _ using id core_arithmetic_eq_lem_5898
  obtain ⟨k₀, hk⟩ := IsAbelianHeightsLePred24 (hyperfilter ℕ) (f := fun k => (σ k (C.ζ M), separable_eq_lem_16 M (u k M), separable_eq_lem_16 M (w k M)))
    (((minpoly ℚ (C.ζ M)).rootSet_finite ℂ).prod Set.finite_univ) fun k => ⟨Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero B.2.isIntegral,
      (Polynomial.aeval_algHom_apply (σ k).toRingHom.toRatAlgHom _ _).trans (by rw [minpoly.aeval, map_zero])⟩, trivial⟩
  simp only [Prod.mk.injEq] at hk
  obtain ⟨P, hP⟩ := statement_type_bridge M0 LinearRecurrenceNs110 (abelianHeightsDef_260 k₀) c₀
  obtain ⟨u', core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := C.inv _ _ _ _ (u1 k₀)
  obtain ⟨v', v1, v2⟩ := (hP (σ k₀) rfl _ (polynomial_rings_mem_lem_224 g m) n1).1 fun l => v.ν.eq_zero.1 (tendsto_nhds_unique_of_eventuallyEq
    tendsto_const_nhds (artin_galois_le_lem_2912 v.ν (l := hyperfilter ℕ) (e := fun k => Sum.elim (fun l => σ k (linear_recurrence_le_lem (C.θ M) c₀ (x k) l)) (linear_recurrence_le_lem (C.θ M) c₀ (x k)))
      (z := Sum.elim (fun l => σ k₀ (linear_recurrence_le_lem (C.θ M) c₀ (arithmeticAction γ y) l)) (linear_recurrence_le_lem (C.θ M) c₀ (arithmeticAction γ y))) (Sum.rec (fun l => (t (.inl l)).congr'
        (hk.mono fun k e => (s1 k _).symm.trans (congrArg v.ν ((map_sub _ _ _).trans (congrArg (_ - ·) ((σ k₀).symm_apply_eq.1
          (artin_galois_exists_lem_230 ((C.ex M ((σ k).trans (σ k₀).symm) M0 LinearRecurrenceNs110 ((σ k₀).symm_apply_eq.2 e.1)).2 _ _ _ (C.mul _ _ _ _ _ _ _ (u1 k) core_arithmetic_eq_lem_20322)
            (core_arithmetic_dvd_lem_168 (matrix_dvd_lem_12 artin_galois_eq_lem_6518 (matrix_norm_iff_of_prime_lem.2 e.2.1)) (wittMvpolyPolyDef_84 M M0))) c₀ l))))))) fun l => t (.inl l)) (P l))
    ((hk.and h0).mono fun k e => by
      simp only [(hP (σ k) e.1.1 _ (x1 k) e.2.1).2 ⟨_, abelianHeightsDef_260 k, matrix_norm_iff_of_prime_lem.2 e.1.2.2⟩ l, zero_sub, v.ν.map_neg]))
  have e := (core_arithmetic_eq_lem_17568 (core_arithmetic_eq_lem_5898 k₀) (abelianHeightsDef_260 k₀) M0 d artin_galois_eq_lem_6518).trans (core_arithmetic_eq_lem_17568 (witt_subspace_le_lem_560 k₀) v1 M0 d v2).symm
  rw [map_mul, map_mul, map_mul, map_mul, ((γ.isUnit.map deriv_coeff_abs_mem_lem).map (matrix_linear_exists_lem_470 j)).mul_right_inj, ((γ⁻¹.isUnit.map deriv_coeff_abs_mem_lem).map (matrix_linear_exists_lem_470 j)).mul_left_inj] at e
  obtain ⟨k, k', l⟩ := witt_subspace_eq_lem_3180 k₀
  exact (hj _ _ e k k').not_ge l

end PureShimura.ArtinGaloisNs880.M
