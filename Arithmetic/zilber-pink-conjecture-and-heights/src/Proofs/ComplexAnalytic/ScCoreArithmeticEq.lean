import Proofs.ComplexAnalytic.MixedShimuraNormMatrixDet
import Proofs.MatrixLinear.LMvpolyPolyCoeff
import Proofs.PolynomialRings.PolynomialRingsNs1144LinearRecurrenceIff

set_option autoImplicit false
noncomputable section
namespace MixedShimura.Sc
section
open Set Filter Topology PureShimura PureShimura.ComplexAnalyticNs6
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {Ω : Set E} (o : IsOpen Ω) (c : IsPreconnected Ω)
include o c
theorem IsCoreArithmeticEqPred2 {f g : E → ℂ} (a : AnalyticOnNhd ℂ f Ω) (b : AnalyticOnNhd ℂ g Ω) (x : ∃ v ∈ Ω, f v ≠ 0) (y : ∃ v ∈ Ω, g v ≠ 0) :
    ∃ v ∈ Ω, f v * g v ≠ 0 := by
  obtain ⟨v, m, x⟩ := x
  obtain ⟨w, m', y⟩ := y
  by_contra n
  exact y (b.eqOn_zero_of_preconnected_of_eventuallyEq_zero c m (((o.eventually_mem m).and
    ((a v m).continuousAt.eventually_ne x)).mono fun u t => by_contra fun z => n ⟨u, t.1, mul_ne_zero t.2 z⟩) m')
theorem ideal_mem_of_mvpoly_poly_lem {ι : Type} (s : Finset ι) {f : ι → E → ℂ} (ne : Ω.Nonempty) (a : ∀ i ∈ s, AnalyticOnNhd ℂ (f i) Ω)
    (x : ∀ i ∈ s, ∃ v ∈ Ω, f i v ≠ 0) : ∃ v ∈ Ω, ∏ i ∈ s, f i v ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ne.imp fun v m => ⟨m, by simp⟩
  | insert i s n ih =>
    rw [Finset.forall_mem_insert] at a x
    simpa only [Finset.prod_insert n] using
      IsCoreArithmeticEqPred2 o c a.1 (fun v m => Finset.analyticAt_fun_prod s fun j t => a.2 j t v m) x.1 (ih a.2 x.2)
end
variable {A : Type} {R : Subalgebra ℂ (A → ℂ)} {O : Set A} {φ : A → ℂ}
theorem matrix_linear_mem_of_coeff_lem {d : Type} {a : A → d → ℂ} (h : ∀ i, (fun u => a u i) ∈ R) (P : MvPolynomial d ℂ) :
    (fun u => MvPolynomial.eval (a u) P) ∈ R := by
  induction P using MvPolynomial.induction_on with
  | C t => simp only [MvPolynomial.eval_C]; exact R.algebraMap_mem t
  | add P Q a b => simp only [map_add]; exact R.add_mem a b
  | mul_X P i a => simp only [map_mul, MvPolynomial.eval_X]; exact R.mul_mem a (h i)
def Q (R : Subalgebra ℂ (A → ℂ)) (O : Set A) : Subalgebra ℂ (A → ℂ) where
  carrier := {φ | ∃ d ∈ R, ∃ F ∈ R, ∀ x ∈ O, d x ≠ 0 ∧ φ x * d x = F x}
  mul_mem' := fun ⟨_, a, _, b, h⟩ ⟨_, a', _, b', h'⟩ => ⟨_, mul_mem a a', _, mul_mem b b', fun x m =>
    ⟨mul_ne_zero (h x m).1 (h' x m).1, by simp only [Pi.mul_apply, ← (h x m).2, ← (h' x m).2]; ring⟩⟩
  add_mem' := fun ⟨_, a, _, b, h⟩ ⟨_, a', _, b', h'⟩ => ⟨_, mul_mem a a', _, add_mem (mul_mem b a') (mul_mem b' a), fun x m =>
    ⟨mul_ne_zero (h x m).1 (h' x m).1, by simp only [Pi.mul_apply, Pi.add_apply, ← (h x m).2, ← (h' x m).2]; ring⟩⟩
  algebraMap_mem' := fun c => ⟨1, one_mem _, _, R.algebraMap_mem c, fun _ _ => ⟨one_ne_zero, mul_one _⟩⟩
theorem complex_analytic_ne_zero_lem_74 (h : φ ∈ R) : φ ∈ Q R O := ⟨1, one_mem _, _, h, fun _ _ => ⟨one_ne_zero, mul_one _⟩⟩
theorem complex_analytic_mem_lem_18 (h : φ ∈ R) (n : ∀ x ∈ O, φ x ≠ 0) : (fun x => (φ x)⁻¹) ∈ Q R O :=
  ⟨_, h, 1, one_mem _, fun x m => ⟨n x m, inv_mul_cancel₀ (n x m)⟩⟩
theorem complex_analytic_mem_lem_136 {φ' : A → ℂ} (h : φ ∈ Q R O) (e : ∀ x ∈ O, φ' x = φ x) : φ' ∈ Q R O :=
  let ⟨d, a, F, b, h⟩ := h; ⟨d, a, F, b, fun x m => e x m ▸ h x m⟩
theorem computable_eq_lem_1162 {t : A → A} (h : φ ∈ Q R O) (r : ∀ F ∈ R, (fun x => F (t x)) ∈ R) (m : MapsTo t O O) : (fun x => φ (t x)) ∈ Q R O :=
  let ⟨d, a, F, b, h⟩ := h; ⟨_, r d a, _, r F b, fun _ u => h _ (m u)⟩

variable (convexMeasureDef_320 : IsMatrixExistsPred116) {G : CoreArithmeticNs1034} {m : Type} [Fintype m] (U : MatrixLinearNs1134 G m) {P : Ideal (MvPolynomial m ℂ)} (z : IsMvpolyPolyPrimeEqPred U P)
  (c : IsPreconnected U.Ω) (ne : U.Ω.Nonempty)
include convexMeasureDef_320 z c ne
theorem mvpoly_poly_eq_of_analytic_lem {φ : complexAnalyticDef_90 G → ℂ} (a : AnalyticOnNhd ℂ φ U.Ω) (t : ArtinGaloisNs2378 U φ) {ι : Type} (s : Finset ι) {f : ι → complexAnalyticDef_90 G → ℂ}
    (b : ∀ i ∈ s, AnalyticOnNhd ℂ (f i) U.Ω) (h : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, ∃ i ∈ s, φ (complexAnalyticDef_36 γ v) = f i v) :
    ∃ P' : Ideal (MvPolynomial (Option m) ℂ), MvPolynomial.zeroLocus ℂ P' = (fun v o => Option.elim o (φ v) (U.x v)) '' U.Ω := by
  have mu : ∀ γ', ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, complexAnalyticDef_36 (γ' * γ) v = complexAnalyticDef_36 γ' (complexAnalyticDef_36 γ v) := fun γ' γ u v m =>
    (((complex_analytic_mem_lem_50 G v).2 γ (U.schemes_curves_eq_lem_3268 γ u v m)).2.2.2 γ').2
  let Λ : Subgroup (IsMultiplicativeSpectrumPoint G) :=
    { carrier := {γ | γ ∈ U.Γ ∧ ∀ v ∈ U.Ω, φ (complexAnalyticDef_36 γ v) = φ v}
      one_mem' := ⟨one_mem _, fun v _ => congrArg φ (complex_analytic_mem_lem_50 G v).1⟩
      mul_mem' := fun x y => ⟨mul_mem x.1 y.1, fun v m => by rw [mu _ _ y.1 v m, x.2 _ (U.schemes_curves_eq_lem_248 _ y.1 v m).1, y.2 v m]⟩
      inv_mem' := fun x => ⟨inv_mem x.1, fun v m => by
        rw [← x.2 _ (U.schemes_curves_eq_lem_248 _ (inv_mem x.1) v m).1, ← mu _ _ (inv_mem x.1) v m, mul_inv_cancel, (complex_analytic_mem_lem_50 G v).1]⟩ }
  have k : ∀ γ : U.Γ, ∃ i : s, ∀ v ∈ U.Ω, φ (complexAnalyticDef_36 γ.1⁻¹ v) = f i v := fun γ => by_contra fun n => by
    obtain ⟨v, m, e⟩ := ideal_mem_of_mvpoly_poly_lem U.isOpen c s (f := fun i v => φ (complexAnalyticDef_36 γ.1⁻¹ v) - f i v) ne (fun i u v m =>
      ((a _ (U.schemes_curves_eq_lem_248 _ (inv_mem γ.2) v m).1).comp ((complex_analytic_mem_lem_50 G v).2 _ (U.schemes_curves_eq_lem_3268 _ (inv_mem γ.2) v m)).1).sub (b i u v m))
      fun i u => by_contra fun y => n ⟨⟨i, u⟩, fun v m => by_contra fun w => y ⟨v, m, sub_ne_zero.2 w⟩⟩
    obtain ⟨i, u, w⟩ := h _ (inv_mem γ.2) v m
    exact Finset.prod_ne_zero_iff.1 e i u (sub_eq_zero.2 w)
  choose k hk using k
  have : Finite (U.Γ ⧸ Λ.subgroupOf U.Γ) := .of_injective (fun q => k q.out) fun q q' (e : k _ = k _) =>
    (QuotientGroup.out_eq' q).symm.trans ((QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 <| show (q.out⁻¹ * q'.out).1 ∈ Λ from ⟨(q.out⁻¹ * q'.out).2, fun v m => by
      have s := (U.schemes_curves_eq_lem_248 _ q'.out.2 v m).1
      refine (congrArg φ (mu q.out.1⁻¹ _ q'.out.2 v m)).trans ?_
      rw [hk _ _ s, e, ← hk _ _ s, ← mu _ _ q'.out.2 v m, inv_mul_cancel, (complex_analytic_mem_lem_50 G v).1]⟩)).trans (QuotientGroup.out_eq' q'))
  obtain ⟨U', -, e1, e2, P', -, matrix_linear_eq_lem_9940⟩ := convexMeasureDef_320 G m U P Λ φ z c (fun _ u => u.1) Subgroup.finiteIndex_of_finite_quotient a (fun _ u => u.2) t
  exact ⟨P', by rw [matrix_linear_eq_lem_9940, e1, e2]⟩
theorem core_arithmetic_prop_lem_2 {ν : complexAnalyticDef_90 G → A} {x : A → m → ℂ} (matrix_linear_eq_lem_6810 : ∀ F ∈ R, AnalyticOnNhd ℂ (fun v => F (ν v)) U.Ω) (no : MapsTo ν U.Ω O)
    (artin_galois_eq_lem_1126 : ∀ v ∈ U.Ω, U.x v = x (ν v)) (tot_deg_exists_of_mvpoly_poly_lem_8 : ∀ i, (fun p => x p i) ∈ Q R O) (matrixMatrixDef_222 : φ ∈ Q R O) (t : ArtinGaloisNs2378 U fun v => φ (ν v))
    {ι : Type} (s : Finset ι) {f : ι → A → ℂ} (b : ∀ i ∈ s, f i ∈ Q R O)
    (h : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, ∃ i ∈ s, φ (ν (complexAnalyticDef_36 γ v)) = f i (ν v)) {q} (hq : q ∈ O)
    (n : ∀ v ∈ U.Ω, x (ν v) = x q → φ (ν v) ≠ φ q) :
    ∃ F ∈ R, F q ≠ 0 ∧ ∀ p ∈ O, ∀ v ∈ U.Ω, x p = x (ν v) → φ p = φ (ν v) → F p = 0 := by
  have artin_galois_le_lem_2152 : ∀ φ ∈ Q R O, AnalyticOnNhd ℂ (fun v => φ (ν v)) U.Ω := fun φ ⟨d, a, F, b, h⟩ v m =>
    ((matrix_linear_eq_lem_6810 F b v m).div (matrix_linear_eq_lem_6810 d a v m) (h _ (no m)).1).congr ((U.isOpen.eventually_mem m).mono fun w u =>
      (div_eq_iff (h _ (no u)).1).2 (h _ (no u)).2.symm)
  obtain ⟨P', e⟩ := mvpoly_poly_eq_of_analytic_lem convexMeasureDef_320 U z c ne (artin_galois_le_lem_2152 φ matrixMatrixDef_222) t s (fun i u => artin_galois_le_lem_2152 _ (b i u)) h
  obtain ⟨T, t1, t2⟩ : ∃ T ∈ P', MvPolynomial.eval (fun o => Option.elim o (φ q) (x q)) T ≠ 0 := by_contra fun y =>
    let ⟨v, m, w⟩ := e.subset (show (fun o => Option.elim o (φ q) (x q)) ∈ _ from fun T u => by_contra fun w => y ⟨T, u, w⟩)
    n v m ((artin_galois_eq_lem_1126 v m).symm.trans (funext fun i => congrFun w (some i))) (congrFun w none)
  obtain ⟨d, -, F, b, k⟩ := matrix_linear_mem_of_coeff_lem (R := Q R O) (a := fun p o => Option.elim o (φ p) (x p)) (Option.rec matrixMatrixDef_222 tot_deg_exists_of_mvpoly_poly_lem_8) T
  refine ⟨F, b, (k q hq).2 ▸ mul_ne_zero t2 (k q hq).1, fun p u v m e1 e2 => (k p u).2 ▸ mul_eq_zero_of_left ?_ _⟩
  simp only [e1, e2, ← artin_galois_eq_lem_1126 v m]
  exact e.ge ⟨v, m, rfl⟩ T t1
end

open Matrix Complex PureShimura PureShimura.L Set
variable {n : ℕ} {D : SchemesCurvesNs262 n} {μ₀ μ μ' : IsPolynomialRingsEqPred490 n ℂ} {Γ Λ : Subgroup (matrixLinearDef_768 n)} {A W : Set (IsPolynomialRingsEqPred490 n ℂ)} {R : Subalgebra ℂ (IsPolynomialRingsEqPred490 n ℂ → ℂ)}
def IsNormAbsLtPred (Γ : Subgroup (matrixLinearDef_768 n)) (A : Set (IsPolynomialRingsEqPred490 n ℂ)) : Set (IsPolynomialRingsEqPred490 n ℂ) := {q | ∃ γ ∈ Γ, ∃ p ∈ A, q = artinGaloisDef_1108 ℂ γ *ᵥ p}
def IsComplexAnalyticMemPred2 (D : SchemesCurvesNs262 n) (W : Set (IsPolynomialRingsEqPred490 n ℂ)) : Prop := ∀ s ∈ OptimalSubvarieties.submoduleDef_192 ℂ (D.u : Set (IsPolynomialRingsEqPred490 n ℚ)), ∀ μ ∈ W, (1 + ad D.L ℂ s) *ᵥ μ ∈ W
theorem complex_analytic_eq_lem_372 (γ δ : matrixLinearDef_768 n) (μ : IsPolynomialRingsEqPred490 n ℂ) : artinGaloisDef_1108 ℂ (γ * δ) *ᵥ μ = artinGaloisDef_1108 ℂ γ *ᵥ artinGaloisDef_1108 ℂ δ *ᵥ μ := by rw [matrix_eq_lem_940, mulVec_mulVec]
theorem matrix_linear_prop_lem_1354 (μ : IsPolynomialRingsEqPred490 n ℂ) : artinGaloisDef_1108 ℂ (1 : matrixLinearDef_768 n) *ᵥ μ = μ := by rw [matrix_eq_lem_1670, one_mulVec]
theorem complex_analytic_subset_lem_8 : W ⊆ IsNormAbsLtPred Γ W := fun p u => ⟨1, one_mem _, p, u, (matrix_linear_prop_lem_1354 p).symm⟩
theorem complex_analytic_eq_lem_380 : IsNormAbsLtPred Γ (IsNormAbsLtPred Γ W) = IsNormAbsLtPred Γ W := Subset.antisymm
  (fun _ ⟨γ, u, _, ⟨δ, v, p, w, e⟩, e'⟩ => ⟨γ * δ, mul_mem u v, p, w, by rw [complex_analytic_eq_lem_372, ← e, e']⟩) complex_analytic_subset_lem_8
theorem complex_analytic_eq_lem_6 (h : IsComplexAnalyticMemPred2 D W) : OptimalSubvarieties.IsAbsExistsPred14 (Eqv D Γ) W = IsNormAbsLtPred Γ W := Subset.antisymm
  (fun _ ⟨p, u, γ, v, s, w, e⟩ => ⟨γ, v, _, h s w p u, e.trans (mulVec_mulVec _ _ _).symm⟩)
  fun _ ⟨γ, v, p, u, e⟩ => ⟨p, u, γ, v, 0, zero_mem _, by rw [sum_eq_zero_lem_176, add_zero, mul_one, e]⟩
theorem submodule_eq_zero_lem_26 : IsComplexAnalyticMemPred2 D.IsWittSubspaceLePred2 W := fun s u μ m => by
  rwa [show s = 0 from (Submodule.span_le (p := ⊥)).2 (forall_mem_image.2 fun x v => by
    rw [show x = 0 from v]; exact funext fun _ => Rat.cast_zero) u, sum_eq_zero_lem_176, add_zero, one_mulVec]
theorem complex_analytic_iff_lem_30 : Eqv D.IsWittSubspaceLePred2 Γ μ μ' ↔ ∃ γ ∈ Γ, μ' = artinGaloisDef_1108 ℂ γ *ᵥ μ := by
  simpa [OptimalSubvarieties.IsAbsExistsPred14, IsNormAbsLtPred] using Set.ext_iff.1 (complex_analytic_eq_lem_6 (Γ := Γ) (submodule_eq_zero_lem_26 (D := D) (W := {μ}))) μ'
theorem matrix_exists_lem_68 (a : SchemesCurvesGaloisNs D μ₀ Γ) {γ} (u : γ ∈ Γ) (m : μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) : artinGaloisDef_1108 ℂ γ *ᵥ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ :=
  (a.1 γ u).2.2.2.le ⟨μ, m, congrArg (· *ᵥ μ) (Matrix.ext fun _ _ => ofReal_intCast _)⟩
theorem abelian_heights_eq_lem_8 (a : SchemesCurvesGaloisNs D μ₀ Γ) (a' : SchemesCurvesGaloisNs D μ₀ Λ) (le : Λ ≤ Γ) :
    ∃ s : Finset (matrixLinearDef_768 n), (∀ t ∈ s, t ∈ Γ) ∧ ∀ γ ∈ Γ, ∃ t ∈ s, t * γ ∈ Λ := by
  obtain ⟨T, f, h⟩ := a'.2
  refine ⟨((f.preimage inv_injective.injOn).inter_of_left Γ).toFinset, fun t u => ((Finite.mem_toFinset _).1 u).2, fun γ u => ?_⟩
  obtain ⟨t, v, w⟩ := h γ (a.1 γ u)
  exact ⟨t⁻¹, (Finite.mem_toFinset _).2 ⟨by simpa using v, (Γ.mul_mem_cancel_right u).1 (le w)⟩, w⟩
def CutOutInWeight (D : SchemesCurvesNs262 n) (μ₀ : IsPolynomialRingsEqPred490 n ℂ) (R : Subalgebra ℂ (IsPolynomialRingsEqPred490 n ℂ → ℂ)) (W : Set (IsPolynomialRingsEqPred490 n ℂ)) : Prop := ∀ q ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, q ∉ W → ∃ F ∈ R, F q ≠ 0 ∧ ∀ p ∈ W, F p = 0
variable (D μ₀ Γ R) in
structure CoreArithmeticNs812 {G : ComplexAnalyticNs6.CoreArithmeticNs1034} (ν : ComplexAnalyticNs6.complexAnalyticDef_90 G → IsPolynomialRingsEqPred490 n ℂ) {m : Type} [Fintype m] (U : ComplexAnalyticNs6.MatrixLinearNs1134 G m) (O : Set (IsPolynomialRingsEqPred490 n ℂ)) (x : IsPolynomialRingsEqPred490 n ℂ → m → ℂ) : Prop where
  op : ∃ h ∈ R, O = {μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ | h μ ≠ 0}
  zc : (U.Ω.Nonempty → ∃ P, ComplexAnalyticNs6.IsMvpolyPolyPrimeEqPred U P) ∧ IsPreconnected U.Ω ∧ U.Ω = G.X ∩ ν ⁻¹' O
  artin_galois_eq_lem_1126 : (∀ v ∈ U.Ω, U.x v = x (ν v)) ∧ ∀ i, (fun p => x p i) ∈ Q R O
  st : ∀ γ ∈ Γ, ∀ μ ∈ O, artinGaloisDef_1108 ℂ γ *ᵥ μ ∈ O ∧ x (artinGaloisDef_1108 ℂ γ *ᵥ μ) = x μ
  sep : ∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v = U.x v' → ∃ γ ∈ Γ, ν v' = artinGaloisDef_1108 ℂ γ *ᵥ ν v
  absDef_232 : ∀ Λ ≤ Γ, ∀ F ∈ forms D.IsWittSubspaceLePred2 μ₀ Λ, ∃ φ ∈ Q R O, (∀ μ ∈ O, φ μ = 0 ↔ F μ = 0) ∧
    (∀ γ ∈ Λ, ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, φ (artinGaloisDef_1108 ℂ γ *ᵥ μ) = φ μ) ∧ ComplexAnalyticNs6.ArtinGaloisNs2378 U fun v => φ (ν v)
variable (D μ₀ Γ A R) in
structure MatrixLinearSpanNs2 {G : ComplexAnalyticNs6.CoreArithmeticNs1034} (ν : ComplexAnalyticNs6.complexAnalyticDef_90 G → IsPolynomialRingsEqPred490 n ℂ) : Prop where
  ar : SchemesCurvesGaloisNs D μ₀ Γ
  im : Convex ℝ G.X ∧ ν '' G.X = A ∧ A ⊆ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀
  matrix_linear_eq_lem_6810 : ∀ F ∈ R, AnalyticOnNhd ℂ (fun v => F (ν v)) G.X
  cl : CutOutInWeight D μ₀ R (IsNormAbsLtPred Γ A)
  ch : ∀ p ∈ A, ∃ (m : Type) (_ : Fintype m) (U : ComplexAnalyticNs6.MatrixLinearNs1134 G m), ∃ O x, p ∈ O ∧ CoreArithmeticNs812 D μ₀ Γ R ν U O x
variable (c : ∀ γ ∈ Γ, ∀ F ∈ R, (fun μ => F (artinGaloisDef_1108 ℂ γ *ᵥ μ)) ∈ R)
include c
theorem up (a : SchemesCurvesGaloisNs D μ₀ Γ) (a' : SchemesCurvesGaloisNs D μ₀ Λ) (le : Λ ≤ Γ) (h : CutOutInWeight D μ₀ R (IsNormAbsLtPred Λ A)) : CutOutInWeight D μ₀ R (IsNormAbsLtPred Γ A) := fun q m y => by
  obtain ⟨s, s1, s2⟩ := abelian_heights_eq_lem_8 a a' le
  choose! F f1 f2 linear_recurrence_eq_lem_228 using fun t (u : t ∈ s) => h _ (matrix_exists_lem_68 a (s1 t u) m) fun ⟨l, v, p, w, e⟩ =>
    y ⟨t⁻¹ * l, mul_mem (inv_mem (s1 t u)) (le v), p, w, by rw [complex_analytic_eq_lem_372, ← e, ← complex_analytic_eq_lem_372, inv_mul_cancel, matrix_linear_prop_lem_1354]⟩
  refine ⟨_, prod_mem fun t u => c t (s1 t u) _ (f1 t u), ?_, fun _ ⟨γ, u, p, w, e⟩ => ?_⟩ <;> rw [Finset.prod_apply]
  · exact Finset.prod_ne_zero_iff.2 f2
  · obtain ⟨t, v, z⟩ := s2 γ u
    exact Finset.prod_eq_zero v (linear_recurrence_eq_lem_228 t v _ ⟨_, z, p, w, by rw [complex_analytic_eq_lem_372, e]⟩)
variable (convexMeasureDef_320 : IsMatrixExistsPred116) (mvpolyPolyIdealDef_138 : IsComplexAnalyticIffPred12) (h₀ : μ₀ ∈ matrix_linear_nonempty_lem_12 D) {G : ComplexAnalyticNs6.CoreArithmeticNs1034} {ν : ComplexAnalyticNs6.complexAnalyticDef_90 G → IsPolynomialRingsEqPred490 n ℂ} (k : MatrixLinearSpanNs2 D μ₀ Γ A R ν)
include convexMeasureDef_320 mvpolyPolyIdealDef_138 h₀ k
theorem ideal_prime_eq_zero_lem (a' : SchemesCurvesGaloisNs D μ₀ Λ) (le : Λ ≤ Γ) : CutOutInWeight D μ₀ R (IsNormAbsLtPred Λ A) := fun q m y => by
  by_cases z : q ∈ IsNormAbsLtPred Γ A
  swap
  · exact (k.cl q m z).imp fun F u => ⟨u.1, u.2.1, fun _ ⟨γ, v, w⟩ => u.2.2 _ ⟨γ, le v, w⟩⟩
  obtain ⟨γ₀, u₀, p, w₀, e₀⟩ := z
  obtain ⟨ι, _, U, O, x, core_arithmetic_eq_lem_16174, ⟨h, h1, matrix_linear_le_lem_604⟩, ⟨z, cn, om⟩, artin_galois_eq_lem_1126, st, sep, absDef_232⟩ := k.ch p w₀
  obtain ⟨s, s1, s2⟩ := abelian_heights_eq_lem_8 k.ar a' le
  replace s2 : ∀ γ ∈ Γ, ∃ t ∈ s, ∃ l ∈ Λ, ∀ μ, artinGaloisDef_1108 ℂ t *ᵥ μ = artinGaloisDef_1108 ℂ l *ᵥ artinGaloisDef_1108 ℂ γ *ᵥ μ := fun γ u =>
    let ⟨t, v, w⟩ := s2 _ (inv_mem u); ⟨t, v, _, w, fun μ => by rw [← complex_analytic_eq_lem_372, inv_mul_cancel_right]⟩
  obtain ⟨F, f1, f2, linear_recurrence_eq_lem_228⟩ := (mvpolyPolyIdealDef_138 n D.IsWittSubspaceLePred2 μ₀ h₀ Λ a').2 q m ((fun t => artinGaloisDef_1108 ℂ t *ᵥ q) '' s ∩ {p | ¬ Eqv D.IsWittSubspaceLePred2 Λ p q})
    (fun _ ⟨⟨t, u, e⟩, _⟩ => e ▸ matrix_exists_lem_68 k.ar (s1 t u) m) ((s.finite_toSet.image _).inter_of_left _) fun ⟨_, u, v⟩ => u.2 v
  obtain ⟨φ, g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩ := absDef_232 Λ le F f1
  have norm_le_lem : ∀ v ∈ U.Ω, ν v ∈ A := fun v u => k.im.2.1.le ⟨v, (om.le u).1, rfl⟩
  have matrix_linear_le_lem_1332 : ∀ p ∈ A, p ∈ O → ∃ v ∈ U.Ω, ν v = p := fun p u o =>
    let ⟨v, a, b⟩ := k.im.2.1.ge u; ⟨v, om.ge ⟨a, b.symm.subst (motive := (· ∈ O)) o⟩, b⟩
  obtain ⟨v₀, m₀, rfl⟩ := matrix_linear_le_lem_1332 p w₀ core_arithmetic_eq_lem_16174
  obtain ⟨P, z⟩ := z ⟨v₀, m₀⟩
  have artinGaloisDef_686 := st _ u₀ _ core_arithmetic_eq_lem_16174
  rw [← e₀] at artinGaloisDef_686
  obtain ⟨T, t1, t2, matrix_linear_le_lem_2088⟩ := core_arithmetic_prop_lem_2 convexMeasureDef_320 U z cn ⟨v₀, m₀⟩ (fun F u => (k.matrix_linear_eq_lem_6810 F u).mono fun _ v => (om.le v).1) (fun _ v => (om.le v).2) artin_galois_eq_lem_1126.1 artin_galois_eq_lem_1126.2 g1 artin_galois_eq_lem_10278
    s (f := fun t μ => φ (artinGaloisDef_1108 ℂ t *ᵥ μ)) (fun t u => computable_eq_lem_1162 g1 (c t (s1 t u)) fun μ o => (st t (s1 t u) μ o).1)
    (fun g u v o => by
      obtain ⟨γ, a, b⟩ := sep v o _ (U.schemes_curves_eq_lem_248 g u v o).1 (U.schemes_curves_eq_lem_248 g u v o).2.symm
      obtain ⟨t, i, l, j, e⟩ := s2 γ a
      exact ⟨t, i, by rw [b, e, coreArithmeticDef_2204 l j _ (matrix_exists_lem_68 k.ar a (k.im.2.2 (norm_le_lem v o)))]⟩) artinGaloisDef_686.1 fun v o e1 e2 => by
      obtain ⟨γ, a, b⟩ := sep v₀ m₀ v o (by rw [artin_galois_eq_lem_1126.1 v o, artin_galois_eq_lem_1126.1 v₀ m₀, e1, artinGaloisDef_686.2])
      obtain ⟨t, i, l, j, e⟩ := s2 _ (mul_mem a (inv_mem u₀))
      replace e : artinGaloisDef_1108 ℂ t *ᵥ q = artinGaloisDef_1108 ℂ l *ᵥ ν v := by rw [e, e₀, ← complex_analytic_eq_lem_372 _ γ₀, inv_mul_cancel_right, b]
      refine f2 ((g2 q artinGaloisDef_686.1).1 ?_)
      rw [← e2, ← coreArithmeticDef_2204 l j _ (k.im.2.2 (norm_le_lem v o)), ← e]
      refine (g2 _ (st t (s1 t i) q artinGaloisDef_686.1).1).2 (linear_recurrence_eq_lem_228 _ ⟨⟨t, i, rfl⟩, fun r => ?_⟩)
      obtain ⟨l', j', e'⟩ := complex_analytic_iff_lem_30.1 r
      exact y ⟨l' * l, mul_mem j' j, _, norm_le_lem v o, by rw [complex_analytic_eq_lem_372, ← e, ← e']⟩
  refine ⟨_, mul_mem t1 h1, mul_ne_zero t2 (matrix_linear_le_lem_604.le artinGaloisDef_686.1).2, fun p' ⟨l, j, p, w, e⟩ => mul_eq_zero.2 (or_iff_not_imp_right.2 fun r => ?_)⟩
  have o' : p' ∈ O := matrix_linear_le_lem_604.ge ⟨e ▸ matrix_exists_lem_68 a' j (k.im.2.2 w), r⟩
  have o := (st _ (le (inv_mem j)) _ o').1
  rw [e, ← complex_analytic_eq_lem_372, inv_mul_cancel, matrix_linear_prop_lem_1354] at o
  obtain ⟨v, m', rfl⟩ := matrix_linear_le_lem_1332 p w o
  exact matrix_linear_le_lem_2088 _ o' v m' (e ▸ (st l (le j) _ o).2) (e ▸ coreArithmeticDef_2204 l j _ (k.im.2.2 w))
end MixedShimura.Sc
