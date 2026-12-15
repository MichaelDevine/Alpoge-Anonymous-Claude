import Proofs.ArtinGalois.PureShimuraBoundsCombinatoricsGraphNs30
import Proofs.MatrixLinear.PolynomialRingsNs1318ComputableAbsExists
import Proofs.MatrixLinear.PolynomialRingsNs1318MatrixLinearNs20
import Proofs.ArtinGalois.ArtinGaloisNs1664ArtinGaloisExists

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.AbelianHeightsNs516.PolynomialRingsNs1318
open Matrix PureShimura MatrixLinearNs642.B MatrixLinearNs642.MatrixLinearNs1136 B.ArtinGaloisNs2082 MvPolynomial
open PureShimura.AbelianHeightsNs16 (polynomial_rings_eq_lem_90 polynomial_rings_mem_lem_578 core_arithmetic_eq_lem_24950 matrix_linear_eq_lem_4446)
variable {D : PolynomialRingsNs280} {Γ N : Subgroup (matrixLinearDef_768 D.n)} {M R k w r r' : ℕ} {θ : Fin r → MatrixLinearNs718 D.L D.y₀ → ℂ} {Θ : Fin r' → MatrixLinearNs718 D.L D.y₀ → ℂ} {ζ : ℂ}
  (lv : F.CanonicalHeights) (fr : AbelianHeightsNs16.IsMatrixLinearExistsPred404) (polynomial_rings_iff_lem_218 : AbelianHeightsNs16.MvpolyPolyCoeffStruct60) (deriv_norm_integral_le_lem : B.CombinatoricsGraphNs734) {Q : Type} [Fintype Q] {o : Q → matrixLinearDef_768 D.n} (matrix_linear_le_lem_2040 : ∀ q, o q ∈ D.core_arithmetic_eq_of_matrix_lem_476 M)
  (polynomial_rings_le_lem_1078 : ∀ μ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, (∃ q, o q * μ ∈ Γ) ∧ ∃ π : Q ≃ Q, ∀ q, o (π q) * μ * (o q)⁻¹ ∈ Γ)
include lv fr polynomial_rings_iff_lem_218 deriv_norm_integral_le_lem matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 in
theorem linear_recurrence_le_lem (m : ArtinGaloisNs80 D.L D.y₀ θ M R ζ) (a : SchemesCurvesGaloisNs D.L D.y₀ (D.core_arithmetic_eq_of_matrix_lem_476 M)) (h : ∀ i, IsForm D.L D.y₀ (D.core_arithmetic_eq_of_matrix_lem_476 M) k (θ i))
    (ch : ∀ j f, IsForm D.L D.y₀ (D.core_arithmetic_eq_of_matrix_lem_476 M) (k * j) f → ∀ x ∈ cone_2 D.L D.y₀ θ D.X, ∃ (e : ℕ) (P T : MvPolynomial (Fin r) ℂ),
      P.IsHomogeneous (e + j) ∧ T.IsHomogeneous e ∧ eval x T ≠ 0 ∧ ∀ J B, IsFrame D.L D.y₀ J B → f B * eval (θ · B) T = eval (θ · B) P)
    (h' : ∀ i, IsForm D.L D.y₀ Γ (k * w) (Θ i)) (ne : ∀ J B, IsFrame D.L D.y₀ J B → (Θ · B) ≠ 0) :
    ∃ S : Set ℂ, S.Finite ∧ ζ ∈ S ∧ ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ S, σ z = z) → ∀ J ∈ D.X, ∃ J' ∈ D.X,
      (σ ∘ ·) '' cone_2 D.L D.y₀ θ {J} = cone_2 D.L D.y₀ θ {J'} ∧ (σ ∘ ·) '' cone_2 D.L D.y₀ Θ {J} = cone_2 D.L D.y₀ Θ {J'} := by
  obtain ⟨g, hg⟩ : ∃ g : (Fin r' → Fin (Fintype.card Q + 1)) → MatrixLinearNs718 D.L D.y₀ → ℂ, ∀ x B, g x B = ∏ q, ∑ i, ((x i).1 : ℂ) * Θ i (matrix_linear_eq_lem_120 (o q) B) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, ∑ _ : Q, k * w = k * j := ⟨_, (Finset.mul_sum _ _ _).symm⟩
  have fg : ∀ x, IsForm D.L D.y₀ (D.core_arithmetic_eq_of_matrix_lem_476 M) (k * j) (g x) := fun x => by
    have := sum_prod_mem_lem_116 (Γ := ⊥) Finset.univ (k := fun _ => k * w) (f := fun q => ∑ i, ((x i).1 : ℂ) • (Θ i ∘ matrix_linear_eq_lem_120 (o q))) fun q =>
      (MatrixLinearNs20 ⊥ (k * w)).sum_mem fun i _ => (MatrixLinearNs20 ⊥ _).smul_mem _ (matrix_det_eq_lem_308 (polynomial_rings_eq_lem_90 lv (matrix_linear_le_lem_2040 q)) (h' i) fun β u => by
        rw [Subgroup.mem_bot.1 u, mul_one, mul_inv_cancel]; exact one_mem _)
    rw [hj, show (∏ q, ∑ i, ((x i).1 : ℂ) • (Θ i ∘ matrix_linear_eq_lem_120 (o q))) = g x from funext fun B => by simp [hg]] at this
    refine ⟨this.1, this.2, fun μ u J B v => ?_, this.4⟩
    obtain ⟨π, p⟩ := (polynomial_rings_le_lem_1078 μ u).2
    show g x (matrix_linear_eq_lem_120 μ B) = g x B
    rw [hg, hg, ← π.prod_comp]
    refine Finset.prod_congr rfl fun q _ => Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (Eq.trans (congrArg (Θ i) ?_)
      ((h' i).inv _ (p q) _ _ (matrix_linear_prop_lem_1724 (polynomial_rings_eq_lem_90 lv (matrix_linear_le_lem_2040 q)) v)))
    show matrix_linear_eq_lem_120 _ (matrix_linear_eq_lem_120 μ B) = matrix_linear_eq_lem_120 _ (matrix_linear_eq_lem_120 (o q) B)
    rw [← submodule_eq_lem_418, ← submodule_eq_lem_418, inv_mul_cancel_right]
  choose s s1 s2 using fun x => fin lv polynomial_rings_iff_lem_218 deriv_norm_integral_le_lem a (fun (c : {c : ℕ × MvPolynomial (Fin r) ℂ × MvPolynomial (Fin r) ℂ //
    c.2.1.IsHomogeneous (c.1 + j) ∧ c.2.2.IsHomogeneous c.1 ∧ ∀ J B, IsFrame D.L D.y₀ J B → g x B * eval (θ · B) c.2.2 = eval (θ · B) c.2.1})
      B => eval (θ · B) c.1.2.2) fun c => ⟨_, polynomial_rings_eq_of_mvpoly_poly_lem_298 h c.2.2.1⟩
  refine ⟨insert ζ (⋃ x, ⋃ c ∈ s x, c.1.2.1.coeff '' c.1.2.1.support ∪ c.1.2.2.coeff '' c.1.2.2.support), (Set.finite_iUnion fun x =>
    (s1 x).biUnion fun c _ => ((Finset.finite_toSet _).image _).union ((Finset.finite_toSet _).image _)).insert ζ, .inl rfl, fun σ t J u => ?_⟩
  obtain ⟨B, b, b'⟩ := tor fr u
  have mvpoly_poly_eq_lem_1986 : (θ · B) ∈ cone_2 D.L D.y₀ θ D.X := ⟨J, u, B, b, 1, one_ne_zero, funext fun _ => (one_mul _).symm⟩
  obtain ⟨𝓔, 𝓧, -, e⟩ := m.eqn
  have ae := matrix_linear_eq_of_mvpoly_poly_lem_360 σ (t ζ (.inl rfl)) (θ · B)
  obtain ⟨J₁, u₁, B₁, b₁, c, c0, e₁⟩ : σ ∘ (θ · B) ∈ cone_2 D.L D.y₀ θ D.X := e.ge ⟨fun P p => (ae P).trans
    ((congrArg σ ((e.le mvpoly_poly_eq_lem_1986).1 P p)).trans (map_zero σ)), (e.le mvpoly_poly_eq_lem_1986).2.imp fun P p => ⟨p.1, (ae P).trans_ne ((map_ne_zero σ).2 p.2)⟩⟩
  replace e₁ : ∀ i, σ (θ i B) = c * θ i B₁ := congrFun e₁
  obtain ⟨q₀, p₀⟩ := (polynomial_rings_le_lem_1078 1 (one_mem _)).1
  rw [mul_one] at p₀
  obtain ⟨q, c', c1, c2⟩ := computable_abs_exists_lem (u := fun q i => σ (Θ i (matrix_linear_eq_lem_120 (o q) B))) (v := fun q i => Θ i (matrix_linear_eq_lem_120 (o q) B₁)) (pow_ne_zero j c0)
    (fun q => ne _ _ (matrix_linear_prop_lem_1724 (polynomial_rings_eq_lem_90 lv (matrix_linear_le_lem_2040 q)) b₁)) (fun x => by
      obtain ⟨d, y, z⟩ : ∃ d ∈ s x, eval (θ · B) d.1.2.2 ≠ 0 := by_contra fun n =>
        let ⟨e, P, T, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := ch j _ (fg x) _ mvpoly_poly_eq_lem_1986
        core_arithmetic_ne_zero_lem_70 (s2 x J u (fun d y => b' _ _ _ (polynomial_rings_eq_of_mvpoly_poly_lem_298 h d.2.2.1) (by_contra fun z => n ⟨d, y, z⟩)) ⟨(e, P, T), p1, p2, matrix_linear_le_lem_512⟩ B b)
      have linear_recurrence_eq_lem_486 := matrix_linear_eq_of_mvpoly_poly_lem_432 σ d.2.1 (fun μ v => t _ (.inr (Set.mem_iUnion.2 ⟨x, Set.mem_biUnion y (.inl ⟨μ, v, rfl⟩)⟩))) e₁
      have linear_recurrence_eq_lem_500 := matrix_linear_eq_of_mvpoly_poly_lem_432 σ d.2.2.1 (fun μ v => t _ (.inr (Set.mem_iUnion.2 ⟨x, Set.mem_biUnion y (.inr ⟨μ, v, rfl⟩)⟩))) e₁
      rw [← d.2.2.2 J B b, ← d.2.2.2 J₁ B₁ b₁, map_mul] at linear_recurrence_eq_lem_486
      have : σ (g x B) = c ^ j * g x B₁ := mul_right_cancel₀ ((map_ne_zero σ).2 z) (by rw [linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500]; ring)
      simpa only [hg, map_prod, map_sum, map_mul, map_natCast] using this) q₀
  have b₂ := matrix_linear_prop_lem_1724 (polynomial_rings_eq_lem_90 lv (matrix_linear_le_lem_2040 q)) b₁
  exact ⟨_, b₂.1, convex_measure_lt_of_zmod_lem_2 fr h σ b b₂ c0 fun i => (e₁ i).trans (congrArg (c * ·) ((h i).inv _ (matrix_linear_le_lem_2040 q) _ _ b₁).symm),
    convex_measure_lt_of_zmod_lem_2 fr h' σ b b₂ c1 fun i => (congrArg σ ((h' i).inv _ p₀ _ _ b)).symm.trans (c2 i)⟩
include lv polynomial_rings_iff_lem_218 deriv_norm_integral_le_lem matrix_linear_le_lem_2040 in
theorem artin_galois_exists_lem_364 (a : SchemesCurvesGaloisNs D.L D.y₀ Γ) (a' : SchemesCurvesGaloisNs D.L D.y₀ N) (l : N ≤ Γ) (n : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, ∀ β ∈ N, γ * β * γ⁻¹ ∈ Γ) :
    ∃ S : Set {p : ℕ × (MatrixLinearNs718 D.L D.y₀ → ℂ) // IsForm D.L D.y₀ Γ p.1 p.2}, S.Finite ∧ ∀ q, ∀ J ∈ D.X, (∀ p ∈ S, ∀ B, IsFrame D.L D.y₀ J B →
      p.1.2 (matrix_linear_eq_lem_120 (o q) B) ^ (k + 1) = p.1.2 B ^ (k + 1)) → ∃ γ ∈ Γ, arithmeticAction (o q) J = arithmeticAction γ J := by
  choose s s1 s2 using fun q => fin lv polynomial_rings_iff_lem_218 deriv_norm_integral_le_lem a' (fun p : {p : ℕ × (MatrixLinearNs718 D.L D.y₀ → ℂ) // IsForm D.L D.y₀ Γ p.1 p.2} =>
    (p.1.2 ∘ matrix_linear_eq_lem_120 (o q)) ^ (k + 1) - p.1.2 ^ (k + 1)) fun p => ⟨_, (MatrixLinearNs20 N _).sub_mem (abs_sum_prod_mem_lem_16 (matrix_det_eq_lem_308 (polynomial_rings_eq_lem_90 lv (matrix_linear_le_lem_2040 q)) p.2 (n _ (matrix_linear_le_lem_2040 q))) _)
      (abs_sum_prod_mem_lem_16 (val_le_lem_24 l p.2) _)⟩
  refine ⟨_, Set.finite_iUnion s1, fun q J u h => ?_⟩
  obtain ⟨T, t, e⟩ := ((deriv_norm_integral_le_lem D Γ a).2.1 J u).1
  refine e.ge ⟨polynomial_rings_mem_lem_578 lv (matrix_linear_le_lem_2040 q) u, fun f v => (combinatorics_graph_iff_lem_232 lv (AbelianHeightsNs16.matrix_linear_iff_lem_886 lv (polynomial_rings_eq_lem_90 lv (matrix_linear_le_lem_2040 q)))).1 fun B b => ?_⟩
  obtain ⟨j, x⟩ := t f v
  have : f (matrix_linear_eq_lem_120 (o q) B) ^ (k + 1) - f B ^ (k + 1) = 0 :=
    s2 q J u (fun p y B b => sub_eq_zero.2 (h p (Set.mem_iUnion.2 ⟨q, y⟩) B b)) ⟨(j, f), x⟩ B b
  simpa [(e.le ⟨1, one_mem _, (AbelianHeightsNs16.core_arithmetic_eq_lem_248 J).symm⟩).2 f v B b] using this
include lv fr polynomial_rings_iff_lem_218 deriv_norm_integral_le_lem
theorem sum_eq_lem_2390 (primeDef_258 : AbelianHeightsNs16.IsMatrixLinearLtPred70) (M0 : 0 < M) (m : ArtinGaloisNs80 D.L D.y₀ θ M R ζ) (a : SchemesCurvesGaloisNs D.L D.y₀ Γ) {V} (cl : Closed2 D.L D.y₀ Γ V) :
    ∃ (s r' : ℕ) (Θ : Fin r' → MatrixLinearNs718 D.L D.y₀ → ℂ) (δ d : ℕ) (K : IntermediateField ℚ ℂ),
      FinitelyGeneratedOfDegree d K ∧ ζ ∈ K ∧ CombinatoricsGraphNs30 D.L D.y₀ θ (Γ ⊓ D.core_arithmetic_eq_of_matrix_lem_476 M) Θ K s ∧ IsMvpolyPolyCoeffExistsPred22 D.L D.y₀ Θ K δ V := by
  obtain ⟨T, t, rfl⟩ := cl
  obtain ⟨g1, Λ, le, f1, -, nm⟩ := (primeDef_258 D).2 Γ a
  have f2 := (primeDef_258 D).1 M M0
  have linear_recurrence_eq_lem_228 : ((Λ ⊓ D.core_arithmetic_eq_of_matrix_lem_476 M).subgroupOf (D.core_arithmetic_eq_of_matrix_lem_476 1)).FiniteIndex := by
    have := f1.2
    have := f2.2
    exact inferInstanceAs (Λ.subgroupOf (D.core_arithmetic_eq_of_matrix_lem_476 1) ⊓ (D.core_arithmetic_eq_of_matrix_lem_476 M).subgroupOf (D.core_arithmetic_eq_of_matrix_lem_476 1)).FiniteIndex
  have convexMeasureDef_642 := inf_le_inf_right (D.core_arithmetic_eq_of_matrix_lem_476 M) le
  have a0 := coreArithmeticDef_72 lv convexMeasureDef_642 (inf_le_right.trans f2.1) linear_recurrence_eq_lem_228
  obtain ⟨T₀, t1, t2⟩ := a0.2
  obtain ⟨Q, _, o, -, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩ := abelian_heights_eq_lem_8 (Λ := D.core_arithmetic_eq_of_matrix_lem_476 M) (T := t1.toFinset) fun γ u => (t2 γ (polynomial_rings_eq_lem_90 lv u)).imp fun _ v => ⟨t1.mem_toFinset.2 v.1, v.2⟩
  obtain ⟨k, linear_recurrence_eq_lem_476, -, h, ch⟩ := m.form
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero linear_recurrence_eq_lem_476.ne'
  replace h : ∀ i, IsForm D.L D.y₀ (D.core_arithmetic_eq_of_matrix_lem_476 M) (k + 1) (θ i) := h
  obtain ⟨S, s1, s2⟩ := artin_galois_exists_lem_364 (k := k) lv polynomial_rings_iff_lem_218 deriv_norm_integral_le_lem matrix_linear_le_lem_2040 a0 (coreArithmeticDef_72 lv le_rfl (inf_le_right.trans f2.1) linear_recurrence_eq_lem_228) convexMeasureDef_642 fun γ u β v =>
    ⟨le (nm γ (f2.1 u) β v.1), (D.core_arithmetic_eq_of_matrix_lem_476 M).mul_mem ((D.core_arithmetic_eq_of_matrix_lem_476 M).mul_mem u v.2) ((D.core_arithmetic_eq_of_matrix_lem_476 M).inv_mem u)⟩
  obtain ⟨S', witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180⟩ := fin lv polynomial_rings_iff_lem_218 deriv_norm_integral_le_lem a (fun f : T => f.1) fun f => t f f.2
  choose w hw using fun f : T => t f f.2
  have := s1.fintype
  have := witt_subspace_eq_lem_2272.fintype
  obtain ⟨φ, c, p0, p1, p2, core_arithmetic_ne_zero_lem_70⟩ : ∃ (φ : Fin r ⊕ S ⊕ S' → MatrixLinearNs718 D.L D.y₀ → ℂ) (c : _ → ℕ), (∀ a, IsForm D.L D.y₀ (Γ ⊓ D.core_arithmetic_eq_of_matrix_lem_476 M) ((k + 1) * c a) (φ a)) ∧
      (∀ i, φ (.inl i) = θ i ∧ c (.inl i) = 1) ∧ (∀ p B, φ (.inr (.inl p)) B = p.1.1.2 B ^ (k + 1)) ∧
        ∀ f B, φ (.inr (.inr f)) B = f.1.1 B ^ (k + 1) :=
    ⟨Sum.elim θ (Sum.elim (fun p => p.1.1.2 ^ (k + 1)) fun f => f.1.1 ^ (k + 1)), Sum.elim 1 (Sum.elim (fun p => p.1.1.1) fun f => w f.1),
      fun a => by
        rw [mul_comm]
        rcases a with i | p | f
        exacts [(congrArg (IsForm _ _ _ · (θ i)) (one_mul _)).mpr (val_le_lem_24 inf_le_right (h i)), abs_sum_prod_mem_lem_16 p.1.2 _, abs_sum_prod_mem_lem_16 (val_le_lem_24 inf_le_left (hw f.1)) _],
      fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, ∀ a, c a ≤ W := ⟨_, fun a => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)⟩
  have e := Fintype.equivFin ((Fin r ⊕ S ⊕ S') × Fin r)
  obtain ⟨Θ, h', witt_subspace_eq_lem_336⟩ : ∃ Θ : Fin _ → MatrixLinearNs718 D.L D.y₀ → ℂ, (∀ i, IsForm D.L D.y₀ (Γ ⊓ D.core_arithmetic_eq_of_matrix_lem_476 M) ((k + 1) * W) (Θ i)) ∧
      ∀ a j B, Θ (e (a, j)) B = φ a B * θ j B ^ (W - c a) :=
    ⟨fun i => φ (e.symm i).1 * θ (e.symm i).2 ^ (W - c (e.symm i).1), fun i => by
      have := combinatorics_graph_eq_lem_1122 (p0 (e.symm i).1) (abs_sum_prod_mem_lem_16 (val_le_lem_24 inf_le_right (h (e.symm i).2)) (W - c (e.symm i).1))
      rwa [← mul_add, Nat.add_sub_cancel' (hW _)] at this, fun a j B => by simp⟩
  have nz : ∀ J B, IsFrame D.L D.y₀ J B → ∃ j, θ j B ≠ 0 := fun J B b => by_contra fun z =>
    m.ne ⟨J, b.1, B, b, 1, one_ne_zero, funext fun j => ((one_mul _).trans (by_contra fun y => z ⟨j, y⟩)).symm⟩
  obtain ⟨Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := linear_recurrence_le_lem lv fr polynomial_rings_iff_lem_218 deriv_norm_integral_le_lem matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 m (coreArithmeticDef_72 lv le_rfl f2.1 f2.2) h ch h' fun J B b z => (nz J B b).elim fun j y =>
    mul_ne_zero ((congrFun (p1 j).1 B).trans_ne y) (pow_ne_zero _ y) ((witt_subspace_eq_lem_336 (.inl j) j B).symm.trans (congrFun z _))
  obtain ⟨d, K, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := TensorLiouvilleNs194.ArtinGaloisNs1664.artin_galois_exists_lem_134 matrix_linear_mem_lem_1776.toFinset
  refine ⟨_, _, Θ, 1, d, K, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500 ζ (matrix_linear_mem_lem_1776.mem_toFinset.2 matrix_linear_ne_zero_lem_38), ⟨⟨_, le_rfl, h'⟩, fun J u J' u' v => ?_, fun σ x =>
    matrix_linear_mem_lem_616 σ fun z y => x z (linear_recurrence_eq_lem_500 z (matrix_linear_mem_lem_1776.mem_toFinset.2 y))⟩, Set.range fun p : S' × Fin r => X (e (.inr (.inr p.1), p.2)),
      Set.forall_mem_range.2 fun p => ⟨by simp, fun μ => by rw [MvPolynomial.X, coeff_monomial]; split_ifs; exacts [one_mem K, zero_mem K]⟩,
        Set.ext fun J => and_congr_right fun u => ⟨fun x => Set.forall_mem_range.2 fun p => ?_, fun x f y => witt_subspace_eq_lem_3180 J u (fun f y B b => ?_) ⟨f, y⟩⟩⟩
  · have pa : ∀ B B', IsFrame D.L D.y₀ J B → IsFrame D.L D.y₀ J' B' → ∃ s : ℂ, s ≠ 0 ∧
        ∀ a j, φ a B' * θ j B' ^ (W - c a) = s * (φ a B * θ j B ^ (W - c a)) := fun B B' b b' =>
      ((matrix_linear_ne_zero_lem_838 fr h' b).1 (v.ge ((matrix_linear_ne_zero_lem_838 fr h' b').2 ⟨1, one_ne_zero, rfl⟩))).imp fun s x => ⟨x.1, fun a j => by
        simpa only [witt_subspace_eq_lem_336, one_mul] using congrFun x.2 (e (a, j))⟩
    obtain ⟨B, b, -⟩ := tor fr u
    obtain ⟨B', b', -⟩ := tor fr u'
    obtain ⟨s, s0, x⟩ := pa B B' b b'
    obtain ⟨j, y⟩ := nz J' B' b'
    replace x : ∀ i, θ i B' = s * θ j B ^ (W - 1) / θ j B' ^ (W - 1) * θ i B := fun i => by
      have := x (.inl i) j
      rw [(p1 i).1, (p1 i).2] at this
      rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ y), this]; ring
    obtain ⟨γ, g, rfl⟩ := m.sep J u J' u' ((convex_measure_lt_of_zmod_lem_2 fr h (.refl ℂ) b' b (left_ne_zero_of_mul ((x j).symm.trans_ne y)) x).symm.trans
      (Set.image_id _))
    replace g : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M := g
    obtain ⟨q, i⟩ := (polynomial_rings_le_lem_1078 _ (inv_mem g)).1
    obtain ⟨β, i', z⟩ := s2 q J u fun p y B b => by
      have b' := matrix_linear_prop_lem_1724 (polynomial_rings_eq_lem_90 lv g) b
      obtain ⟨s, -, x⟩ := pa B (matrix_linear_eq_lem_120 γ B) b b'
      obtain ⟨j, y'⟩ := nz J B b
      have core_arithmetic_iff_lem_206 : θ j (matrix_linear_eq_lem_120 γ B) = θ j B := (h j).inv γ g _ _ b
      have x1 := x (.inl j) j
      have core_arithmetic_le_lem_5742 := x (.inr (.inl ⟨p, y⟩)) j
      rw [(p1 j).1, core_arithmetic_iff_lem_206, right_eq_mul₀ (mul_ne_zero y' (pow_ne_zero _ y'))] at x1
      rw [x1, core_arithmetic_iff_lem_206, one_mul, mul_left_inj' (pow_ne_zero _ y'), p2, p2] at core_arithmetic_le_lem_5742
      refine Eq.trans ?_ core_arithmetic_le_lem_5742
      rw [← inv_mul_cancel_right (o q) γ, submodule_eq_lem_418]
      exact congrArg (· ^ (k + 1)) (p.2.inv _ i _ _ b')
    exact ⟨_, mul_mem (inv_mem i) i', by rw [core_arithmetic_eq_lem_24950, ← z, ← core_arithmetic_eq_lem_24950, _root_.mul_inv_rev, inv_inv, inv_mul_cancel_right]⟩
  · rintro _ ⟨_, rfl, B, b, s, -, rfl⟩
    rw [eval_X, witt_subspace_eq_lem_336, core_arithmetic_ne_zero_lem_70, x _ p.1.1.2 B b, zero_pow k.succ_ne_zero, zero_mul, mul_zero]
  · obtain ⟨j, y'⟩ := nz J B b
    simpa [witt_subspace_eq_lem_336, core_arithmetic_ne_zero_lem_70, y'] using x _ ⟨(⟨f, y⟩, j), rfl⟩ _ ⟨J, rfl, B, b, 1, one_ne_zero, rfl⟩
theorem schemes_curves_exists_of_scheme_lem (primeDef_258 : AbelianHeightsNs16.IsMatrixLinearLtPred70) : CoreArithmeticNs150 := fun n L J₀ _ _ h₀ _ M0 _ _ _ _ _ m _ a _ cl =>
  sum_eq_lem_2390 (D := ⟨n, L, J₀, h₀⟩) lv fr polynomial_rings_iff_lem_218 deriv_norm_integral_le_lem primeDef_258 M0 m a cl
end PureShimuraBounds.AbelianHeightsNs516.PolynomialRingsNs1318
