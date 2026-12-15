import Proofs.CoreArithmetic.MatrixLinearNs806CoreArithmeticEqPart2
import Proofs.MatrixLinear.PureShimuraCoreArithmeticEq
import Proofs.MatrixLinear.MatrixLinearNs2372CoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs806.MatrixLinearNs1156
open Matrix Module MvPolynomial PureShimura.PolynomialRingsNs280
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218 IsAbsExistsPred156)
open PureShimura.L (card_abs_eq_lem_4)
open PureShimura.WittSubspaceNs26 (polynomial_rings_mem_lem_546 matrix_linear_mem_lem_1500 closed_eq_lem_28)

section
variable {A : Type} {X W : Set A} {𝓕 : Set (A → ℂ)} {f : A → ℂ}
theorem matrix_linear_exists_lem_464 (h : f ∈ 𝓕) : MatrixLinearNs2372.F.Closed2 X 𝓕 {x ∈ X | f x = 0} := ⟨{f}, Set.singleton_subset_iff.2 h, by simp⟩
theorem artin_galois_subset_lem_16 (h : MatrixLinearNs2372.F.Closed2 X 𝓕 W) : W ⊆ X := let ⟨_, _, e⟩ := h; fun _ a => (e.subset a).1
theorem abs_eq_zero_lem_8 : MatrixLinearNs2372.F.Closed2 X {f | MatrixLinearNs2372.F.Closed2 X 𝓕 {x ∈ X | f x = 0}} = MatrixLinearNs2372.F.Closed2 X 𝓕 := by
  refine funext fun W => propext ⟨?_, fun ⟨T, a, e⟩ => ⟨T, fun f b => matrix_linear_exists_lem_464 (a b), e⟩⟩
  rintro ⟨T, a, rfl⟩
  refine ⟨{g ∈ 𝓕 | ∀ x ∈ X, (∀ f ∈ T, f x = 0) → g x = 0}, fun _ => And.left, Set.ext fun x => and_congr_right fun m =>
    ⟨fun h g b => b.2 x m h, fun h f b => ?_⟩⟩
  obtain ⟨S, c, d⟩ := a b
  exact (d.symm.subset ⟨m, fun g k => h g ⟨c k, fun z p q => (d.subset ⟨p, q f b⟩).2 g k⟩⟩).2
end

section
variable {n : ℕ} {Γ : Subgroup (matrixLinearDef_768 n)} {γ : matrixLinearDef_768 n} {S S' : Set (IsPolynomialRingsEqPred490 n ℝ)}
theorem core_arithmetic_iff_lem_162 (γ : matrixLinearDef_768 n) (x : IsPolynomialRingsEqPred490 n ℝ) : arithmeticAction γ⁻¹ (arithmeticAction γ x) = x := by rw [← WittSubspaceNs26.core_arithmetic_eq_lem_24950, inv_mul_cancel, WittSubspaceNs26.core_arithmetic_eq_lem_248]
theorem polynomial_rings_eq_lem_5726 (h : arithmeticAction γ⁻¹ '' S = S') : arithmeticAction γ '' S' = S := by rw [← h, ← L.core_arithmetic_eq_lem_24950, mul_inv_cancel, L.core_arithmetic_eq_lem_248]
theorem matrix_linear_subset_lem_24 (h : S ⊆ S') : abelian_heights_le_lem_94 Γ S ⊆ abelian_heights_le_lem_94 Γ S' := fun _ ⟨γ, a, x, b, e⟩ => ⟨γ, a, x, h b, e⟩
theorem polynomial_rings_eq_lem_3604 (h : γ ∈ Γ) : abelian_heights_le_lem_94 Γ (arithmeticAction γ '' S) = abelian_heights_le_lem_94 Γ S := Set.ext fun _ =>
  ⟨fun ⟨δ, a, _, ⟨x, b, c⟩, e⟩ => ⟨δ * γ, Γ.mul_mem a h, x, b, by rw [WittSubspaceNs26.core_arithmetic_eq_lem_24950, c, e]⟩,
    fun ⟨δ, a, x, b, e⟩ => ⟨δ * γ⁻¹, Γ.mul_mem a (Γ.inv_mem h), _, ⟨x, b, rfl⟩, by rw [WittSubspaceNs26.core_arithmetic_eq_lem_24950, core_arithmetic_iff_lem_162, e]⟩⟩
theorem artin_galois_eq_lem_5810 (γ : matrixLinearDef_768 n) (U : MatrixLinearNs1520 n) : finrank ℚ (U.map (submoduleDef_162 γ).mulVecLin) = finrank ℚ U :=
  (U.equivMapOfInjective _ (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ (L.matrix_linear_eq_lem_8980 γ).1))).finrank_eq.symm
end

variable {D : PolynomialRingsNs280} {T : MatrixLinearNs1490 D} {σ : ℂ ≃+* ℂ} {x x' y y' : IsPolynomialRingsEqPred490 D.n ℝ} {u v : ℕ → CoreArithmeticNs1920 D.n ℤ} {M N : ℕ} {γ : matrixLinearDef_768 D.n}
  {U V : MatrixLinearNs1520 D.n} {B W : Set (IsPolynomialRingsEqPred490 D.n ℝ)}
theorem polynomial_rings_eq_lem_90 (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) : IsMatrixLinearEqPred634 D.L D.y₀ γ := (((card_abs_eq_lem_4 D M).1 γ).1 h).1
theorem core_arithmetic_le_lem_6248 (d : M ∣ N) : D.core_arithmetic_eq_of_matrix_lem_476 N ≤ D.core_arithmetic_eq_of_matrix_lem_476 M := Subgroup.closure_mono fun _ h => ⟨h.1, core_arithmetic_eq_lem_21510 d h.2⟩
theorem polynomial_rings_eq_lem_3350 (m : T.SchemesCurvesNs244 σ y y' u) (k : T.IsMatrixLinearExistsPred124 σ v N x x') : T.IsMatrixLinearExistsPred124 σ u 3 x x' :=
  let ⟨w, k, _⟩ := k; ⟨w, k, core_arithmetic_dvd_lem_168 (T.wf _ _ _ _ k).2.2.1 (matrix_eq_lem_450 (T.wf _ _ _ _ m).2.2.1)⟩
theorem polynomial_rings_prop_lem_326 (m : T.SchemesCurvesNs244 σ y y' u) (p : 0 < M) (d : N ∣ M) (k : T.IsMatrixLinearExistsPred124 σ u M x x') : T.IsMatrixLinearExistsPred124 σ u N x x' :=
  let ⟨w, k, c⟩ := k
  ⟨w, k, core_arithmetic_dvd_lem_168 ((T.wf _ _ _ _ k).2.2.2.1 N M p d) (core_arithmetic_dvd_lem_168 (core_arithmetic_eq_lem_21510 d c) (matrix_eq_lem_450 ((T.wf _ _ _ _ m).2.2.2.1 N M p d)))⟩
theorem abs_exists_lem_504 (h : AbelianHeightsNs16.IsNcardAbsEqZeroPred D 1 (D.core_arithmetic_eq_of_matrix_lem_476 M)) (S : Set (IsPolynomialRingsEqPred490 D.n ℝ)) :
    {Z | ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, Z = abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) (arithmeticAction γ '' S)}.Finite := by
  have := h.2
  refine (Set.finite_range fun q : D.core_arithmetic_eq_of_matrix_lem_476 1 ⧸ (D.core_arithmetic_eq_of_matrix_lem_476 M).subgroupOf (D.core_arithmetic_eq_of_matrix_lem_476 1) => abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) (arithmeticAction q.out.1⁻¹ '' S)).subset ?_
  rintro _ ⟨γ, a, rfl⟩
  obtain ⟨δ, e⟩ := QuotientGroup.mk_out_eq_mul ((D.core_arithmetic_eq_of_matrix_lem_476 M).subgroupOf (D.core_arithmetic_eq_of_matrix_lem_476 1)) ⟨γ⁻¹, inv_mem (core_arithmetic_le_lem_6248 (one_dvd 3) a)⟩
  refine ⟨_, (congrArg (fun z : D.core_arithmetic_eq_of_matrix_lem_476 1 => abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) (arithmeticAction z.1⁻¹ '' S)) e).trans ?_⟩
  rw [Subgroup.coe_mul, _root_.mul_inv_rev, inv_inv, L.core_arithmetic_eq_lem_24950, polynomial_rings_eq_lem_3604 (inv_mem δ.2)]
theorem SchemesCurvesNs32 (hB : B ⊆ D.X) (ne : x ∈ B) (complex_analytic_eq_zero_of_mvpoly_poly_lem_12 : D.IsMvpolyPolyEqZeroPred22 B) {𝒞 : Set (Set (IsPolynomialRingsEqPred490 D.n ℝ))} (fin : 𝒞.Finite)
    (cl : ∀ Y ∈ 𝒞, MatrixLinearNs2372.F.Closed2 D.X D.IsNormAbsExistsPred8 Y) (polynomial_rings_iff_lem_290 : B ⊆ ⋃₀ 𝒞) : ∃ Y ∈ 𝒞, B ⊆ Y := by
  by_contra! hc
  suffices ∃ f, D.ComplexAnalyticNs154 f ∧ (∀ Y ∈ 𝒞, ∀ x ∈ Y, f x = 0) ∧ ¬ ∀ x ∈ B, f x = 0 from
    let ⟨_, _, a, b⟩ := this; b fun x m => let ⟨Y, c, d⟩ := polynomial_rings_iff_lem_290 m; a Y c x d
  clear polynomial_rings_iff_lem_290
  induction 𝒞, fin using Set.Finite.induction_on with
  | empty => exact ⟨1, ⟨1, differentiableOn_const 1, fun _ _ => rfl⟩, by simp, fun h => one_ne_zero (h _ ne)⟩
  | @insert Y s _ _ ih =>
    rw [Set.forall_mem_insert] at cl hc
    obtain ⟨f, ⟨φ, a, b⟩, linear_recurrence_eq_lem_96, f1⟩ := ih cl.2 hc.2
    obtain ⟨S, c, e⟩ := cl.1
    obtain ⟨g, g1, g2⟩ : ∃ g ∈ S, ¬ ∀ x ∈ B, g x = 0 := by
      by_contra! k
      exact hc.1 fun x m => e.symm.subset ⟨hB m, fun g l => k g l x m⟩
    obtain ⟨ψ, a', b'⟩ := (c g1).1
    exact ⟨f * g, ⟨φ * ψ, a.mul a', fun y m => congrArg₂ (· * ·) (b y m) (b' y m)⟩, Set.forall_mem_insert.2
      ⟨fun x m => mul_eq_zero_of_right _ ((e.subset m).2 g g1), fun Z l x m => mul_eq_zero_of_left (linear_recurrence_eq_lem_96 Z l x m) _⟩,
      fun k => (complex_analytic_eq_zero_of_mvpoly_poly_lem_12 f g ⟨φ, a, b⟩ ⟨ψ, a', b'⟩ k).elim f1 g2⟩

section
variable (m0 : MatrixLinearNs14) (m : T.SchemesCurvesNs244 σ y y' u)
include m0 m
theorem abs_le_of_sum_lem : ∃ u', T.SchemesCurvesNs244 σ.symm y' y u' ∧ ∀ N, 0 < N → flip (T.IsMatrixLinearExistsPred124 σ u N) = T.IsMatrixLinearExistsPred124 σ.symm u' N :=
  let ⟨u', _, a, b⟩ := (m0 D T σ y y' u m).1
  ⟨u', a, fun N p => funext₂ fun x' x => propext (b N p x x')⟩
theorem combinatorics_graph_eq_lem_462 (p : 0 < M) (d : 3 ∣ M) (h : x' ∈ D.X) : ∃ x, T.IsMatrixLinearExistsPred124 σ u M x x' :=
  let ⟨_, a, b⟩ := abs_le_of_sum_lem m0 m
  (T.tot M _ _ _ _ p d a x' h).imp fun x => (congrFun₂ (b M p) x' x).mpr
theorem schemes_curves_iff_of_submodule_lem (p : 0 < M) (d : 3 ∣ M) (w : abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) W = W) (r : T.IsMatrixLinearExistsPred124 σ u M x x') : x ∈ W ↔ x' ∈ IsAbsExistsPred156 (T.IsMatrixLinearExistsPred124 σ u M) W :=
  ⟨fun a => ⟨x, a, r⟩, fun ⟨z, a, b⟩ => w.subset (matrix_linear_subset_lem_24 (Set.singleton_subset_iff.2 a)
    ((((m0 D T σ y y' u m).2.2.2 M z x' p d b).2 x x' r).2 (polynomial_rings_mem_lem_546 _ _ rfl)))⟩
end

open Classical in
theorem mvpoly_poly_tot_deg_le_lem_20 (tr : MatrixLinearNs2372.F.ArtinGaloisNs3102) (polynomial_rings_eq_lem_776 : MvpolyPolyCoeffStruct26) (m0 : MatrixLinearNs14) : IsMatrixLinearIffPred92 := by
  intro D M κ _ θ 𝒯 p d b T σ y y' u co m W w
  have z := polynomial_rings_eq_lem_776 D M κ θ 𝒯 p d b
  have f : ∀ {σ y y' u}, T.SchemesCurvesNs244 σ y y' u → ∀ f : _ → ℂ, MatrixLinearNs2372.F.Closed2 D.X (polynomial_rings_iff_lem_218 θ) {x ∈ D.X | f x = 0} → ∃ f' : _ → ℂ,
      MatrixLinearNs2372.F.Closed2 D.X (polynomial_rings_iff_lem_218 θ) {x ∈ D.X | f' x = 0} ∧ ∀ x x', T.IsMatrixLinearExistsPred124 σ u M x x' → (f x = 0 ↔ f' x' = 0) := fun {σ _ _ u} m f a => by
    have c := (z _).2 (co M _ _ _ _ p d m _ ((z _).1 a))
    have e := fun x x' => schemes_curves_iff_of_submodule_lem m0 m p d ((z _).1 a).2 (x := x) (x' := x')
    generalize IsAbsExistsPred156 (T.IsMatrixLinearExistsPred124 σ u M) _ = Z at c e
    refine ⟨fun x => if x ∈ Z then 0 else 1, ?_, fun x x' r => ((and_iff_right (T.wf _ _ _ _ r.choose_spec.1).1).symm.trans
      (e x x' r)).trans (by simp)⟩
    convert c using 1
    exact Set.ext fun x => by simpa using @artin_galois_subset_lem_16 _ _ _ _ c x
  obtain ⟨u', m', e⟩ := abs_le_of_sum_lem m0 m
  have := (tr _ D.X {f | MatrixLinearNs2372.F.Closed2 D.X (polynomial_rings_iff_lem_218 θ) {x ∈ D.X | f x = 0}} _ ⟨fun _ _ ⟨_, a, _⟩ => (T.wf _ _ _ _ a).imp_right And.left,
    T.tot M _ _ _ _ p d m, fun _ => combinatorics_graph_eq_lem_462 m0 m p d, f m, fun g a => (f m' g a).imp fun _ => And.imp_right fun h x x' r =>
      (h x' x ((congrFun₂ (e M p) x' x).mp r)).symm⟩).2 W
  simp only [MatrixLinearNs2372.F.chains_2, MatrixLinearNs2372.F.Subvariety, abs_eq_zero_lem_8] at this ⊢
  exact ⟨(this w).1, (this w).2.1, (this w).2.2.2⟩

theorem mvpolyPolyDef_18 {κ : Type} [Fintype κ] (σ : ℂ ≃+* ℂ) (A : Matrix κ κ ℂ) {k : ℕ} {P : MvPolynomial κ ℂ} (h : P.IsHomogeneous k) :
    ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous (1 * k) ∧
      ∀ a b : κ → ℂ, MatrixLinearNs2372.ConvexMeasureNs1122 (fun i => σ (a i)) (A *ᵥ b) → (eval a P = 0 ↔ eval b Q = 0) := by
  refine ⟨_, h.eval₂ (C.comp (σ : ℂ →+* ℂ)) (fun i => ∑ j, C (A i j) * MvPolynomial.X j) (fun _ => isHomogeneous_C _ _)
    fun i => IsHomogeneous.sum _ _ 1 fun j _ => (isHomogeneous_X ℂ j).C_mul _, fun a b ⟨s, s0, e⟩ => ?_⟩
  have e₁ : (eval b).comp (C.comp (σ : ℂ →+* ℂ)) = σ := RingHom.ext fun _ => eval_C _
  have e₂ : (fun i => eval b (∑ j, C (A i j) * MvPolynomial.X j)) = fun i => s * (σ ∘ a) i :=
    funext fun i => .trans (by simp [mulVec, dotProduct]) (congrFun e i)
  rw [eval_eval₂, e₁, e₂, MatrixLinearNs2372.PolynomialRingsNs244.artin_galois_le_of_mvpoly_poly_lem_74 h, mul_eq_zero, or_iff_right (pow_ne_zero _ s0), ← σ.map_eq_zero_iff]
  exact Eq.congr_left (eval₂_comp (σ : ℂ →+* ℂ) a P)

theorem coreArithmeticDef_42 (polynomial_rings_eq_lem_776 : MvpolyPolyCoeffStruct26) (m0 : MatrixLinearNs14) : SchemesCurvesNs34 := by
  intro D C M σ y y' u p d m W w
  have z := polynomial_rings_eq_lem_776 D M _ _ _ p d (C.base M p d).1
  obtain ⟨S, a, rfl⟩ := (z W).2 w
  obtain ⟨A, -, h⟩ := C.lin M σ y y' u p d m
  refine (z _).1 ⟨{g ∈ polynomial_rings_iff_lem_218 (C.θ M) | ∃ f ∈ S, ∀ x x', (matrixLinearDef_1564 C).IsMatrixLinearExistsPred124 σ u M x x' → (f x = 0 ↔ g x' = 0)}, fun _ => And.left,
    Set.ext fun x' => ⟨fun ⟨x, b, r⟩ => ⟨(C.wf _ _ _ _ r.choose_spec.1).2.1, fun g ⟨_, f, c, e⟩ => (e x x' r).1 (b.2 f c)⟩,
      fun b => ?_⟩⟩
  obtain ⟨x, r⟩ := combinatorics_graph_eq_lem_462 m0 m p d b.1
  refine ⟨x, ⟨(C.wf _ _ _ _ r.choose_spec.1).1, fun f c => ?_⟩, r⟩
  obtain ⟨k, P, h1, -, rfl⟩ := a c
  obtain ⟨Q, q, e⟩ := mvpolyPolyDef_18 σ A h1
  have e := fun x x' (r : (matrixLinearDef_1564 C).IsMatrixLinearExistsPred124 σ u M x x') => let ⟨v, k, c⟩ := r; e _ _ ((h x (C.wf _ _ _ _ k).1).2 x' v k c)
  exact (e x x' r).2 (b.2 _ ⟨⟨_, Q, q, fun _ => trivial, rfl⟩, _, c, e⟩)

theorem combinatoricsGraphDef_634 (base : IsConvexMeasureEqPred2) (polynomial_rings_eq_lem_776 : MvpolyPolyCoeffStruct26) (alg : ArtinGaloisStruct436) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) (matrix_linear_le_lem_842 : F.IsCompactExistsPred) (idx : AbelianHeightsNs16.IsMatrixLinearLtPred70) (m0 : MatrixLinearNs14) : PolynomialRingsNs1868 := by
  intro D T σ x' x u U y B co m hn hx' hB complex_analytic_eq_zero_of_mvpoly_poly_lem_12 h
  obtain ⟨u', m', fl⟩ := abs_le_of_sum_lem m0 m
  suffices ∀ n, 0 < n → ∃ Y ∈ {Y | ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, Y = arithmeticAction γ '' D.submoduleAbsDef U y ∧ x ∈ Y}, ∀ b ∈ B, ∃ z ∈ Y, T.IsMatrixLinearExistsPred124 σ u n b z by
    obtain ⟨_, ⟨γ, a, rfl, b⟩, c⟩ := MatrixLinearNs2372.PolynomialRingsNs244.norm_abs_exists_of_card_lem (((matrix_linear_le_lem_842 D U y hn).1 {x} (Set.singleton_subset_iff.2 (T.wf _ _ _ _ m).2.1)
      isCompact_singleton).subset (by exact fun Y ⟨γ, a, e, b⟩ => ⟨⟨γ, polynomial_rings_eq_lem_90 a, e⟩, x, b, rfl⟩))
      (fun Y n => ∀ b ∈ B, ∃ z ∈ Y, T.IsMatrixLinearExistsPred124 σ u n b z) (fun Y n n' p d c b k => (c b k).imp fun _ => And.imp_right (polynomial_rings_prop_lem_326 m p d)) this
    exact ⟨γ, a, b, c⟩
  intro n core_arithmetic_le_lem_1142
  have p := Nat.mul_pos three_pos core_arithmetic_le_lem_1142
  have d := dvd_mul_right 3 n
  obtain ⟨_, θ, 𝒯, b⟩ := base D _ p d
  have cl : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ConvexMeasureGenNs D (3 * n) (abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 (3 * n)) (arithmeticAction γ '' D.submoduleAbsDef U y)) := fun γ a =>
    let ⟨c, e, _⟩ := WittSubspaceNs26.mvpoly_poly_eq_lem_4 card_abs_eq_lem_4 complex_analytic_eq_lem_634 (polynomial_rings_eq_lem_90 a) hn
    e ▸ (polynomial_rings_eq_lem_776 D _ _ θ 𝒯 p d b _).1 (alg D _ _ θ 𝒯 p d b _ _ c).1.1
  obtain ⟨_, ⟨_, ⟨γ, a, rfl⟩, rfl⟩, s⟩ := SchemesCurvesNs32 hB hx' complex_analytic_eq_zero_of_mvpoly_poly_lem_12 ((abs_exists_lem_504 ((idx D).1 _ p) (D.submoduleAbsDef U y)).image
    (IsAbsExistsPred156 (T.IsMatrixLinearExistsPred124 σ.symm u' (3 * n)))) (by rintro _ ⟨_, ⟨γ, a, rfl⟩, rfl⟩; exact (co _ _ _ _ _ p d m' _ (cl γ a)).1) fun b k => by
      obtain ⟨_, ⟨γ, a, z, c, rfl⟩, r⟩ := h b k
      obtain ⟨_, r'⟩ := T.tot _ _ _ _ _ p d m b (hB k)
      obtain ⟨δ, a', _, rfl, rfl⟩ := (((m0 D T σ x' x u m).2.2.2 3 _ _ three_pos dvd_rfl r).2 _ _ (polynomial_rings_eq_lem_3350 m r')).1 (polynomial_rings_mem_lem_546 _ _ rfl)
      exact ⟨_, ⟨_, ⟨δ * γ, mul_mem a' a, rfl⟩, rfl⟩, _, polynomial_rings_mem_lem_546 _ _ ⟨z, c, WittSubspaceNs26.core_arithmetic_eq_lem_24950 δ γ z⟩, (congrFun₂ (fl _ p) _ b).mp r'⟩
  obtain ⟨δ, a', z, c, e⟩ := (schemes_curves_iff_of_submodule_lem m0 m' p d (cl γ a).2 ⟨u', m', artin_galois_eq_lem_6518⟩).2 (s hx')
  rw [← polynomial_rings_eq_lem_3604 a', ← L.core_arithmetic_eq_lem_24950, ← fl _ p] at s
  refine ⟨_, ⟨δ * γ, mul_mem (core_arithmetic_le_lem_6248 d a') a, rfl, L.core_arithmetic_eq_lem_24950 δ γ _ ▸ ⟨z, c, e.symm⟩⟩, fun b k => ?_⟩
  obtain ⟨_, ⟨ε, a₂, z, c, rfl⟩, v, k, r⟩ := s k
  exact ⟨z, c, polynomial_rings_prop_lem_326 m p (dvd_mul_left n 3) ⟨_, core_arithmetic_iff_lem_162 ε z ▸ ((m0 D T σ _ _ v k).2.2.1 ε⁻¹ (inv_mem (core_arithmetic_le_lem_6248 d a₂))).1,
    (one_mul (u (3 * n))).subst (matrix_dvd_lem_12 (((card_abs_eq_lem_4 D _).1 _).1 (inv_mem a₂)).2 r)⟩⟩

theorem polynomial_rings_prop_lem_1164 (base : IsConvexMeasureEqPred2) (polynomial_rings_eq_lem_776 : MvpolyPolyCoeffStruct26) (sum_le_lem_864 : WittSubspaceNs26) (alg : ArtinGaloisStruct436) (val_fld_3346 : F.PolynomialRingsNs1912) (polynomial_rings_eq_lem_4466 : F.IsLinearRecurrenceExistsPred8) (hx : AbelianHeightsNs16.IsAnalyticContNormExistsPred) (m0 : MatrixLinearNs14) (tr : IsMatrixLinearIffPred92)
    (combinatoricsGraphDef_634 : PolynomialRingsNs1868) (combinatoricsGraphDef_290 : PolynomialRingsNs2338) : PolynomialRingsNs2174 := by
  intro D T σ y' y u₀ U y₀ co m ht
  obtain ⟨_, θ, 𝒯, b⟩ := base D 3 three_pos dvd_rfl
  obtain ⟨u', m', fl⟩ := abs_le_of_sum_lem m0 m
  replace alg := alg D 3 _ θ 𝒯 three_pos dvd_rfl b
  replace tr := tr D 3 _ θ 𝒯 three_pos dvd_rfl b T
  have MatrixLinearNs2862 := (tr _ _ _ _ co m' _ (alg U y₀ ht.1).1.1).2.2.1 (alg U y₀ ht.1).1
  rw [← fl 3 three_pos] at MatrixLinearNs2862
  obtain ⟨B, h, U', hB, hh, ⟨w, hw, polynomial_rings_lt_lem_158⟩, polynomial_rings_iff_lem_290, complex_analytic_eq_zero_of_mvpoly_poly_lem_12, convexMeasureDef_126, mono⟩ := sum_le_lem_864 D 3 _ θ 𝒯 three_pos dvd_rfl b _ MatrixLinearNs2862
  obtain ⟨c, e, -⟩ := tr _ _ _ _ co m _ (matrix_linear_exists_lem_464 hh)
  obtain ⟨⟨S, s1, s2⟩, witt_subspace_eq_lem_2272⟩ := (polynomial_rings_eq_lem_776 D 3 _ θ 𝒯 three_pos dvd_rfl b _).1 c
  obtain ⟨f, f1, z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ : ∃ f ∈ S, ∃ z ∈ D.submoduleAbsDef U y₀, f z ≠ 0 := by
    by_contra! k
    obtain ⟨t, a, r⟩ := hw
    exact polynomial_rings_lt_lem_158 ((e w t r).2 (witt_subspace_eq_lem_2272.subset (matrix_linear_subset_lem_24 (fun z a => s2.symm.subset ⟨a.1, fun f l => k f l z a⟩) a))).2
  obtain ⟨O, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩ := continuousOn_iff'.1 ((hx D).2.1 f (s1 f1).1).1 {0}ᶜ isOpen_compl_singleton
  obtain ⟨x, x1, hg⟩ := polynomial_rings_eq_lem_4466 D U y₀ O ht.1 matrix_linear_le_lem_2040 ⟨z, (polynomial_rings_le_lem_1078.subset ⟨matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_1776.1⟩).1, matrix_linear_mem_lem_1776⟩
  obtain ⟨x'', r⟩ := combinatorics_graph_eq_lem_462 m0 m three_pos dvd_rfl hg.1.1
  have k : x'' ∈ IsAbsExistsPred156 (flip (T.IsMatrixLinearExistsPred124 σ u₀ 3)) (abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) (D.submoduleAbsDef U y₀)) := ⟨x, polynomial_rings_mem_lem_546 _ _ hg.1, r⟩
  obtain ⟨ε, a, x', hx', rfl⟩ := polynomial_rings_iff_lem_290 x'' k fun h0 => (polynomial_rings_le_lem_1078.symm.subset ⟨x1, hg.1.1⟩).1
    ((s2.subset ⟨x'', ⟨artin_galois_subset_lem_16 MatrixLinearNs2862.1 k, h0⟩, r⟩).2 f f1)
  obtain ⟨v, m₁, -⟩ := r
  have m₂ := ((m0 D T σ _ x v m₁).2.2.1 ε⁻¹ (inv_mem a)).2
  rw [core_arithmetic_iff_lem_162] at m₂
  obtain ⟨δ, a', ⟨t, t1, t2⟩, matrix_linear_mem_lem_2820⟩ := combinatoricsGraphDef_634 D T σ x' x _ U y₀ B co m₂ ht.1 hx' (hB.trans (artin_galois_subset_lem_16 MatrixLinearNs2862.1)) complex_analytic_eq_zero_of_mvpoly_poly_lem_12 fun b k =>
    (hB k).imp fun _ => And.imp_right (polynomial_rings_eq_lem_3350 m₂)
  rw [polynomial_rings_eq_lem_5726 (hg.2 δ⁻¹ (inv_mem a') (by rwa [← t2, core_arithmetic_iff_lem_162])), ← closed_eq_lem_28 hg.1.2] at matrix_linear_mem_lem_2820
  exact ⟨U', x', x, _, (convexMeasureDef_126 x' hx').1, hg, m₂, combinatoricsGraphDef_290 D T σ x' x _ U U' B m₂ (((val_fld_3346 D U y₀).2 ht).1 x hg.1) (closed_eq_lem_28 hg.1.2 ▸ hg :)
    hx' matrix_linear_mem_lem_2820 (convexMeasureDef_126 x' hx').1 mono, (MatrixLinearNs2862.2.2 _ _ (alg U' x' (convexMeasureDef_126 x' hx').1.1).1.1 (matrix_linear_exists_lem_464 hh) fun t a => (em (h t = 0)).elim
      (fun z => .inr ⟨artin_galois_subset_lem_16 MatrixLinearNs2862.1 a, z⟩) fun z => .inl (matrix_linear_subset_lem_24 (convexMeasureDef_126 x' hx').2 (polynomial_rings_iff_lem_290 t a z))).resolve_right fun s => polynomial_rings_lt_lem_158 (s hw).2⟩

end PureShimura.MatrixLinearNs806.MatrixLinearNs1156
