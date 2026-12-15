import Proofs.MatrixLinear.QMatrixLinearNs1998
import Proofs.MatrixLinear.ArtinGaloisNs2390ArtinGaloisExists
import Proofs.MatrixLinear.MatrixLinearNs394AbelianHeightsLe
import Proofs.MatrixLinear.MixedShimuraBoundsMatrixLinearExists

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.Q
open Matrix PureShimura MixedShimura MixedShimura.CoreArithmeticNs3622 Set MvPolynomial MixedShimuraBounds.ArtinGaloisNs2390
open OptimalSubvarieties.PolynomialRingsNs58 (computable_eq_lem_108 witt_subspace_mem_lem_272 combinatorics_graph_eq_lem_5790 core_arithmetic_eq_lem_5108 polynomial_rings_exists_lem_650)
open PureShimuraBounds.B.PolynomialRingsNs632 (polynomialRingsDef_2 prime_spectrum_ideal_norm_ideal_le_lem_2)
open PureShimuraBounds (ContainsSpecialLinear A PolynomialRingsNs712 IsArtinGaloisEqPred1512)
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218)
open CoreArithmeticNs1418 (E)
theorem matrix_linear_le_lem_576 (k R : ℕ) : R ≤ A k R := core_arithmetic_le_lem_4240 (m := 0) k.zero_le R
attribute [local irreducible] CoreArithmeticNs1418.E PureShimuraBounds.A
section
variable {n R R' : ℕ} {D : SchemesCurvesNs262 n} {μ₀ : IsPolynomialRingsEqPred490 n ℂ} {Γ : Subgroup (matrixLinearDef_768 n)} {P κ : Type} [Fintype κ] {X Z : Set P} {Θ : P → κ → ℂ}
  {𝒯 : Finset (Finset κ)} {PolynomialRingsNs272 : Set P → Prop} {σ : IsPolynomialRingsEqPred490 n ℂ → P}
theorem matrix_linear_exists_lem_722 (fx : CoreArithmeticNs1418.SchemesCurvesNs450) (mvpolyPolyIdealDef_138 : IsComplexAnalyticIffPred12) (p : μ₀ ∈ MixedShimura.matrix_linear_nonempty_lem_12 D) (a : MixedShimura.SchemesCurvesGaloisNs D μ₀ Γ) (finrankDef_12 : MatrixLinearNs2372.F.ArtinGaloisNs80 X Θ 𝒯) (s0 : MatrixLinearNs2372.F.IsAbsExistsPred300 X (polynomial_rings_iff_lem_218 Θ) PolynomialRingsNs272)
    (mp : MatrixLinearNs898 D μ₀ Γ X Θ PolynomialRingsNs272 σ) {c} (deriv_norm_integral_le_lem_2 : CoreArithmeticNs3878 D μ₀ Γ X Θ σ c) (up : CoreArithmeticNs3786 D μ₀ Γ X Θ σ c) :
    ∀ V, MatrixLinearNs2372.F.Closed2 (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D.IsWittSubspaceLePred2 μ₀) (MixedShimura.forms D.IsWittSubspaceLePred2 μ₀ Γ) V → MatrixLinearNs2372.F.Closed2 X (polynomial_rings_iff_lem_218 Θ) (IsAbsExistsPred10 X Θ σ V) ∧
      polynomialRingsDef_2 (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D.IsWittSubspaceLePred2 μ₀) σ (IsAbsExistsPred10 X Θ σ V) = V ∧ ∀ W, OptimalWithin D.IsWittSubspaceLePred2 μ₀ Γ V W →
        ∃ W', MatrixLinearNs2372.F.Optimal X (polynomial_rings_iff_lem_218 Θ) PolynomialRingsNs272 (IsAbsExistsPred10 X Θ σ V) W' ∧ polynomialRingsDef_2 (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D.IsWittSubspaceLePred2 μ₀) σ W' = W := by
  have no := (fx.val_fld_4112 _ _ _ _ _ finrankDef_12).1
  have hl := fun W h => (((mvpolyPolyIdealDef_138 _ D.IsWittSubspaceLePred2 μ₀ p Γ a).1 W).1 h).2
  have key : ∀ W ⊆ MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D.IsWittSubspaceLePred2 μ₀, OptimalSubvarieties.IsAbsExistsPred14 (Eqv D.IsWittSubspaceLePred2 Γ) W ⊆ W → polynomialRingsDef_2 (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D.IsWittSubspaceLePred2 μ₀) σ (IsAbsExistsPred10 X Θ σ W) = W := fun W s h =>
    Subset.antisymm (fun x ⟨u, _, y, v, q⟩ => h ⟨y, v, complex_analytic_iff_lem_30.2 ((mp.sep y (s v) x u).1 q)⟩)
      fun x u => ⟨s u, mp.mem (s u), x, u, combinatorics_graph_eq_lem_5790 _⟩
  have matrix_linear_eventually_of_submodule_lem_4 := fun W h => key W (computable_eq_lem_108 h) (hl W h).le
  have mvpoly_poly_coeff_le_lem_128 : CutOutInWeight D.IsWittSubspaceLePred2 μ₀ Γ 0 (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D.IsWittSubspaceLePred2 μ₀) := ⟨∅, empty_subset _, by simp⟩
  have sp : ∀ S, MixedShimura.WittSubspaceNs904 D.IsWittSubspaceLePred2 μ₀ Γ S → S ⊆ MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D.IsWittSubspaceLePred2 μ₀ ∧ polynomialRingsDef_2 (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D.IsWittSubspaceLePred2 μ₀) σ (IsAbsExistsPred10 X Θ σ S) = S := by
    rintro _ ⟨U, -, -, -, rfl⟩
    have s : OptimalSubvarieties.IsAbsExistsPred14 (Eqv D.IsWittSubspaceLePred2 Γ) (MixedShimura.IsAbsExistsPred6 D.IsWittSubspaceLePred2 μ₀ U) ⊆ MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D.IsWittSubspaceLePred2 μ₀ := fun x ⟨y, v, q⟩ => (hl _ (polynomial_rings_eq_lem_5104 mvpoly_poly_coeff_le_lem_128)).le ⟨y, v.1, q⟩
    refine ⟨s, key _ s fun x ⟨y, ⟨z, v, q⟩, q'⟩ => ⟨z, v, ?_⟩⟩
    obtain ⟨γ, u, rfl⟩ := complex_analytic_iff_lem_30.1 q
    obtain ⟨γ', u', rfl⟩ := complex_analytic_iff_lem_30.1 q'
    exact complex_analytic_iff_lem_30.2 ⟨γ' * γ, mul_mem u' u, (MixedShimura.AbelianHeightsNs16.matrix_linear_eq_lem_6616 _ _ _).symm⟩
  have sc : ∀ Y, MatrixLinearNs2372.F.Closed2 (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D.IsWittSubspaceLePred2 μ₀) (MixedShimura.forms D.IsWittSubspaceLePred2 μ₀ Γ) Y → MatrixLinearNs2372.F.Closed2 X (polynomial_rings_iff_lem_218 Θ) (IsAbsExistsPred10 X Θ σ Y) := fun Y y =>
    core_arithmetic_eq_lem_5108 (fun _ h => h.1) fun q u n => by
      by_cases s : q ∈ IsAbsExistsPred10 X Θ σ (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D.IsWittSubspaceLePred2 μ₀)
      · obtain ⟨-, x, v, w⟩ := s
        obtain ⟨F, f, f1, f2⟩ := polynomial_rings_exists_lem_650 y v fun h => n ⟨u, x, h, w⟩
        obtain ⟨δ, f'⟩ := artin_galois_exists_lem_86 f
        have k : CutOutInWeight D.IsWittSubspaceLePred2 μ₀ Γ δ _ := ⟨{F}, singleton_subset_iff.2 f', rfl⟩
        have c := artin_galois_exists_lem_690 (deriv_norm_integral_le_lem_2 _ _ k)
        have o : Y ⊆ {p ∈ MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D.IsWittSubspaceLePred2 μ₀ | ∀ f ∈ ({F} : Set _), f p = 0} := fun z i => ⟨computable_eq_lem_108 y i, by rintro _ rfl; exact f1 z i⟩
        exact (polynomial_rings_exists_lem_650 c u fun h => f2 (((matrix_linear_eventually_of_submodule_lem_4 _ (polynomial_rings_eq_lem_5104 k)).le ⟨v, (witt_subspace_mem_lem_272 c (mp.mem v) u w).1 h⟩).2 F rfl)).imp fun G g =>
          ⟨g.1, fun t h => g.2.1 t (matrix_linear_le_lem_562 o h), g.2.2⟩
      · exact (polynomial_rings_exists_lem_650 (artin_galois_exists_lem_690 (deriv_norm_integral_le_lem_2 _ _ mvpoly_poly_coeff_le_lem_128)) u s).imp fun G g => ⟨g.1, fun t h => g.2.1 t (matrix_linear_le_lem_562 (computable_eq_lem_108 y) h), g.2.2⟩
  have abs_lt_lem_58 : ∀ Z, MatrixLinearNs2372.F.Closed2 X (polynomial_rings_iff_lem_218 Θ) Z → ∃ δ, CutOutInWeight D.IsWittSubspaceLePred2 μ₀ Γ δ (polynomialRingsDef_2 (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D.IsWittSubspaceLePred2 μ₀) σ Z) := fun Z z =>
    (matrix_linear_exists_lem_152 no z).elim fun _ k => ⟨_, up _ _ k⟩
  intro V v
  have i := prime_spectrum_ideal_norm_ideal_le_lem_2 (X := MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D.IsWittSubspaceLePred2 μ₀) (τ := σ) (ConvexMeasureGenNs := MatrixLinearNs2372.F.Closed2 (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D.IsWittSubspaceLePred2 μ₀) (MixedShimura.forms D.IsWittSubspaceLePred2 μ₀ Γ))
    (IsMultiplicativeSpectrumPoint := MixedShimura.WittSubspaceNs904 D.IsWittSubspaceLePred2 μ₀ Γ) (h_step_hyp_24814 := MatrixLinearNs2372.F.Closed2 X (polynomial_rings_iff_lem_218 Θ)) (h_step_hyp_682 := PolynomialRingsNs272) (S := IsAbsExistsPred10 X Θ σ (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D.IsWittSubspaceLePred2 μ₀))
    (fun Z z => (abs_lt_lem_58 Z z).elim fun _ => polynomial_rings_eq_lem_5104) (fun Y y => ⟨_, sc Y y, matrix_linear_le_lem_562 (computable_eq_lem_108 y), matrix_linear_eventually_of_submodule_lem_4 Y y⟩)
    (fun Z Z' z z' s h q u => let ⟨t, x, v, w⟩ := s u
      (witt_subspace_mem_lem_272 z' (mp.mem v) t w).2 (h ⟨v, (witt_subspace_mem_lem_272 z (mp.mem v) t w).1 u⟩).2) no.empty no.union
    (fun Y => ⟨fun y => ⟨_, mp.polynomial_rings_eq_lem_4332.1 Y y, matrix_linear_le_lem_562 (sp Y y).1, (sp Y y).2.symm⟩, fun ⟨T, t1, t2, e⟩ => by
      obtain ⟨S, s, rfl⟩ := mp.polynomial_rings_eq_lem_4332.2 T t2 t1
      rwa [e, (sp S s).2]⟩)
    (mp.polynomial_rings_eq_lem_4332.1 _ ⟨⊤, fun _ _ _ _ => trivial, le_top, ⟨μ₀, submoduleDef_184.ge (mem_connectedComponentIn p)⟩, by rw [submoduleDef_184, hl _ (polynomial_rings_eq_lem_5104 mvpoly_poly_coeff_le_lem_128)]⟩)
    (fun T t => (s0.1 T t).1) s0.2 (fx.val_fld_2810 _ _ _ no).2.2.2.1 (sc V v) (matrix_linear_le_lem_562 (computable_eq_lem_108 v))
  rw [matrix_linear_eventually_of_submodule_lem_4 V v] at i
  exact ⟨sc V v, matrix_linear_eventually_of_submodule_lem_4 V v, fun W w => i w⟩
theorem mvpoly_poly_le_lem_122 {S : (κ → ℂ) → Prop} (h : IsArtinGaloisEqPred1512 R S) (l : R ≤ R') : IsArtinGaloisEqPred1512 R' S := fun w x w' x' e => h w x w' x' fun P Q u v =>
  e P Q ⟨u.1.trans l, fun m => artin_galois_le_lem_3056 (u.2 m) l⟩ ⟨v.1.trans l, fun m => artin_galois_le_lem_3056 (v.2 m) l⟩
omit [Fintype κ] in
theorem MatrixLinearNs466.up {f : MvPolynomial κ ℤ} (h : MatrixLinearNs466 R f) (l : R ≤ R') : MatrixLinearNs466 R' f := ⟨h.1.trans l, fun m => (h.2 m).trans (Int.ofNat_le.2 l)⟩
theorem WittSubspaceNs1056.up {η : ℂ} (h : WittSubspaceNs1056 R η) (l : R ≤ R') : WittSubspaceNs1056 R' η := h.imp fun _ u => ⟨u.1, u.2.1.up l, u.2.2⟩
omit [Fintype κ] in
theorem combinatorics_graph_eq_lem_34 {x y z : κ → ℂ} (h : ConvexMeasureNs1122 x y) (h' : ConvexMeasureNs1122 y z) : ConvexMeasureNs1122 x z := by
  obtain ⟨s, s0, rfl⟩ := h
  obtain ⟨t, t0, rfl⟩ := h'
  exact ⟨t * s, mul_ne_zero t0 s0, smul_smul _ _ _⟩
omit [Fintype κ] in
theorem matrix_linear_mem_of_mvpoly_poly_lem_116 (z : MatrixLinearNs2372.F.Closed2 X (polynomial_rings_iff_lem_218 Θ) Z) {p x} (m : p ∈ X) (e : ConvexMeasureNs1122 (Θ p) x)
    (h : ∀ f : MvPolynomial κ ℂ, (∀ y, (∃ q ∈ Z, ConvexMeasureNs1122 (Θ q) y) → eval y f = 0) → eval x f = 0) : p ∈ Z := by_contra fun u => by
  obtain ⟨_, ⟨k, f, hk, -, rfl⟩, f1, f2⟩ := polynomial_rings_exists_lem_650 z m u
  exact f2 ((ArtinGaloisNs298.P.artin_galois_iff_of_mvpoly_poly_lem_26 hk e).1 (h f fun y ⟨q, v, w⟩ => (ArtinGaloisNs298.P.artin_galois_iff_of_mvpoly_poly_lem_26 hk w).2 (f1 q v)))
theorem core_arithmetic_eq_zero_lem_8 (submoduleDef_248 : IsDiffExistsPred4) (b : ContainsSpecialLinear R) (k : Fintype.card κ ≤ R) (m : MapsTo σ (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) X) (z : MatrixLinearNs2372.F.Closed2 X (polynomial_rings_iff_lem_218 Θ) Z) (d : MatrixLinearNs1998 Θ R Z)
    (l : A 20 R ≤ R') : IsMvpolyPolyAbsExistsPred52 D μ₀ (fun μ => Θ (σ μ)) R' (polynomialRingsDef_2 (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) σ Z) := by
  obtain ⟨η, a, 𝓔, e1, e2⟩ := (submoduleDef_248 κ R b k).2 _ d
  refine ⟨η, a.up l, 𝓔, fun f u => (e1 f u).up l, Set.ext fun μ => and_congr_right fun u => ⟨?_, fun h => ?_⟩⟩
  · rintro h f v x ⟨_, rfl, w⟩
    exact (e2 x).2 (fun f t => t x ⟨_, h, w⟩) f v
  · exact matrix_linear_mem_of_mvpoly_poly_lem_116 z (m u) (combinatorics_graph_eq_lem_5790 _) ((e2 _).1 fun f v => h f v _ ⟨μ, rfl, combinatorics_graph_eq_lem_5790 _⟩)
theorem sum_eq_lem_2258 (submoduleDef_248 : IsDiffExistsPred4) (b : ContainsSpecialLinear R) (k : Fintype.card κ ≤ R) (d : MatrixLinearNs1998 Θ R (IsAbsExistsPred10 X Θ σ (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀))) {V}
    (v : IsMvpolyPolyAbsExistsPred52 D μ₀ (fun μ => Θ (σ μ)) R' V) (l : R' ≤ R) : MatrixLinearNs1998 Θ (A 9 R) (IsAbsExistsPred10 X Θ σ V) := by
  obtain ⟨η, a, 𝓔, e1, rfl⟩ := v
  rintro w x w' x' e ⟨p, ⟨m, μ, u, q⟩, t⟩
  obtain ⟨p', ⟨m', ν, u', q'⟩, t'⟩ := mvpoly_poly_le_lem_122 d (matrix_linear_le_lem_576 9 R) w x w' x' e ⟨p, ⟨m, μ, u.1, q⟩, t⟩
  have := (submoduleDef_248 κ R b k).1 η 𝓔 (a.up l) (fun f u => (e1 f u).up l) w x w' x' e fun f i s s0 =>
    u.2 f i _ ⟨μ, rfl, combinatorics_graph_eq_lem_34 (combinatorics_graph_eq_lem_34 q t) ⟨s, s0, rfl⟩⟩
  refine ⟨p', ⟨m', ν, ⟨u', ?_⟩, q'⟩, t'⟩
  rintro f i _ ⟨_, rfl, s, s0, rfl⟩
  obtain ⟨s', s1, rfl⟩ := combinatorics_graph_eq_lem_34 q' t'
  have := this f i (s * s'⁻¹) (mul_ne_zero s0 (inv_ne_zero s1))
  rwa [mul_smul, inv_smul_smul₀ s1] at this
theorem coeff_tot_deg_le_of_abs_lem (submoduleDef_248 : IsDiffExistsPred4) (b : ContainsSpecialLinear R) (k : Fintype.card κ + 1 ≤ R) (m : MapsTo σ (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) X) (finrankDef_12 : MatrixLinearNs2372.F.ArtinGaloisNs80 X Θ 𝒯)
    (z : MatrixLinearNs2372.F.Closed2 X (polynomial_rings_iff_lem_218 Θ) (IsAbsExistsPred10 X Θ σ (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀))) (d : MatrixLinearNs1998 Θ R (IsAbsExistsPred10 X Θ σ (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀))) (l : A 20 R ≤ R') :
    ∃ ζ, WittSubspaceNs1056 R' ζ ∧ ∃ 𝓔 𝓧 : Set (MvPolynomial (Option κ) ℤ), (∀ P ∈ 𝓔 ∪ 𝓧, MatrixLinearNs466 R' P) ∧ cone_2 (fun μ => Θ (σ μ)) (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) =
      {x | (∀ P ∈ 𝓔, aeval (fun o => o.elim ζ x) P = 0) ∧ ∃ P ∈ 𝓧, aeval (fun o => o.elim ζ x) P ≠ 0} := by
  classical
  obtain ⟨η, a, 𝓔, e1, e2⟩ := (submoduleDef_248 κ R b (by omega)).2 _ d
  have ev : ∀ (x : κ → ℂ) i (T : Finset κ), aeval (fun o : Option κ => o.elim η x)
      (MvPolynomial.X (some i) * ∏ j ∈ T, MvPolynomial.X (some j) : MvPolynomial (Option κ) ℤ) = x i * ∏ j ∈ T, x j := fun x i T => by simp
  refine ⟨η, a.up l, 𝓔, {f | ∃ i, ∃ T ∈ 𝒯, f = MvPolynomial.X (some i) * ∏ j ∈ T, MvPolynomial.X (some j)}, ?_, Set.ext fun x => ⟨?_, ?_⟩⟩
  · rintro f (u | ⟨i, T, -, rfl⟩)
    · exact (e1 f u).up l
    refine MatrixLinearNs466.up (R := Fintype.card κ + 1) ⟨(totalDegree_mul _ _).trans ?_, fun m => ?_⟩ (k.trans ((matrix_linear_le_lem_576 20 R).trans l))
    · have := totalDegree_finset_prod (R := ℤ) T fun j => MvPolynomial.X (some j)
      simp only [totalDegree_X, Finset.sum_const, smul_eq_mul, mul_one] at this ⊢
      have := T.card_le_univ
      omega
    · simp only [MvPolynomial.X]
      rw [← monomial_sum_one, monomial_mul, coeff_monomial]
      split_ifs <;> simp <;> positivity
  · rintro ⟨μ, u, s, s0, rfl⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (finrankDef_12.ne _ (m u))
    obtain ⟨T, t1, t2⟩ := finrankDef_12.polynomial_rings_prop_of_mvpoly_poly_lem_412 _ (m u)
    refine ⟨(e2 _).2 fun f t => t _ ⟨_, ⟨m u, μ, u, combinatorics_graph_eq_lem_5790 _⟩, s, s0, rfl⟩, _, ⟨i, T, t1, rfl⟩, ?_⟩
    rw [ev]
    exact mul_ne_zero (mul_ne_zero s0 hi) (Finset.prod_ne_zero_iff.2 fun j v => mul_ne_zero s0 (Finset.prod_ne_zero_iff.1 t2 j v))
  · rintro ⟨h, _, ⟨i, T, t, rfl⟩, u⟩
    rw [ev, mul_ne_zero_iff] at u
    obtain ⟨p, v, w⟩ := finrankDef_12.image x (Function.ne_iff.2 ⟨i, u.1⟩) ⟨T, t, u.2⟩ fun k f hk o =>
      (e2 x).1 h f fun y ⟨q, v, w⟩ => (ArtinGaloisNs298.P.artin_galois_iff_of_mvpoly_poly_lem_26 hk w).2 (o q v.1)
    obtain ⟨-, μ, m', q⟩ := matrix_linear_mem_of_mvpoly_poly_lem_116 z v w ((e2 x).1 h)
    exact ⟨μ, m', combinatorics_graph_eq_lem_34 q w⟩
end
theorem core_arithmetic_le_lem_2380 {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) (hF : ∀ R, ContainsSpecialLinear R → F R ≤ ack 23 R) {s Q : ℕ} (h : Q ≤ F^[12] (s + 65536)) (δ : ℕ) :
    F^[9] (δ + Q) ≤ ackermannBound (δ + s) := by
  have t : δ + s + 65536 + (9 + 13) ≤ ack 26 (δ + s) := by
    refine le_trans ?_ (MatrixLinearNs394.abelian_heights_le_lem_112 3 (δ + s) 23)
    have := Nat.lt_two_pow_self (n := δ + s)
    rw [ack_three, add_assoc (δ + s) 23 3, pow_add]
    omega
  refine le_trans ?_ (((MatrixLinearNs394.fin g hF (Nat.le_add_left _ (δ + s)) (9 + 13)).trans (ack_le_ack (by norm_num) t)).trans (ack_succ_succ 25 _).ge)
  rw [Function.iterate_add_apply]
  exact g.mono.iterate 9 (MatrixLinearNs394.L.ad g (x := δ + s + 65536) (i := 0) (j := 12) (show δ ≤ δ + s + 65536 by omega)
    (h.trans (g.mono.iterate 12 (by omega))))

def IsMatrixLinearExistsPred556 (F : ℕ → ℕ) : Prop := ComplexAnalyticNs36 fun _ D μ₀ => ∀ R N, ContainsSpecialLinear R → ConvexMeasurePermNs D R → 0 < N → N ≤ R → ∃ (g r : ℕ) (B : CoreArithmeticNs3622 g) (𝔲 : OptimalSubvarieties.Sub r)
  (e : CoreArithmeticNs40 D μ₀ r B 𝔲), IsMatrixExistsPred86 e (F R) ∧ ∀ M Λ, ArtinGaloisNs298.ConvexMeasureSitesNs 9 g M → (F R).factorial ∣ M → e.IsComplexAnalyticIffPred M Λ → ∀ γ ∈ Λ, ∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j
theorem matrix_linear_prop_lem_2032 (fx : CoreArithmeticNs1418.SchemesCurvesNs450) (mvpolyPolyIdealDef_138 : IsComplexAnalyticIffPred12) (l1 : IsFinrankIffPred4) (h_step_hyp_23984 : MatrixLinearNs1186) (submoduleDef_248 : IsDiffExistsPred4) (opt : IsMvpolyPolyIdealLePred22) (lm : IsPolynomialRingsEqPred1482) (matrix_deriv_eq_lem_10 : IsComplexAnalyticMemPred4) {F : ℕ → ℕ} {S : WittSubspaceNs1120} (matrixLinearDef_1292 : PolynomialRingsNs712 F)
    (hF : ∀ R, ContainsSpecialLinear R → F R ≤ ack 23 R) (nm : PureShimuraBounds.ExplicitInequalities F S) (emb : IsMatrixLinearExistsPred556 F) (grp : IsPolynomialRingsExistsPred502 F) (convex_measure_eq_lem_2560 : IsPolynomialRingsLePred144 F S) (hx : MatrixLinearNs1970 F S) (rat : MvpolyPolyAnalyticStruct4 F S)
    (matrix_linear_prop_lem_1622 : IsSubmoduleAbsLePred2 F) : Heights := fun n D μ₀ N s h₀ h₁ MatrixLinearNs996 PolynomialRingsNs1864 => by
  have lt := core_arithmetic_le_lem_4074 matrixLinearDef_1292
  obtain ⟨g, r, B, 𝔲, e, s1, core_arithmetic_eq_of_matrix_lem_476⟩ := emb n D μ₀ h₀ (s + 65536) N (Nat.le_add_left _ _) (MatrixLinearNs394.ExpStruct28 h₁ (Nat.le_add_right _ _)) MatrixLinearNs996 (by omega)
  have abelianHeightsDef_526 := (lt (s + 65536)).le
  generalize hR : F (s + 65536) = R at s1 abelianHeightsDef_526 core_arithmetic_eq_of_matrix_lem_476
  obtain ⟨M, hM⟩ : ∃ M, M = N * (E 9 (g + 65536) + F R).factorial := ⟨_, rfl⟩
  have m0 : 0 < M := (Nat.mul_pos MatrixLinearNs996 (Nat.factorial_pos _)).trans_eq hM.symm
  have lv : ∀ k ≤ 9, ArtinGaloisNs298.ConvexMeasureSitesNs k g M := fun k l => ⟨m0,
    ((Nat.factorial_dvd_factorial ((CoreArithmeticNs1418.core_arithmetic_le_lem_5820 l _).trans (Nat.le_add_right _ _))).mul_left N).trans hM.symm.dvd⟩
  have val_fld_3436 := lv 9 le_rfl
  have abelian_heights_eq_lem_2914 : 3 ∣ M := val_fld_3436.core_arithmetic_le_lem_20 (by norm_num) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 9 (by omega))
  have val_iff_lem_160 : N * (F R).factorial ∣ M := (mul_dvd_mul_left N (Nat.factorial_dvd_factorial (Nat.le_add_left _ _))).trans hM.symm.dvd
  obtain ⟨Λ, gp, core_arithmetic_le_lem_4728⟩ := grp n D μ₀ h₀ g r B 𝔲 e R s1 M m0 ((dvd_mul_left _ N).trans val_iff_lem_160)
  have core_arithmetic_le_lem_5014 := CoreArithmeticNs1418.core_arithmetic_le_lem_4468 95 M
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Fintype.card (OptimalSubvarieties.tensorLiouvilleDef_74 g r M × Fin ((S.C B.D).r M)) + 1 + (E 95 M + R) := ⟨_, rfl⟩
  have artinGaloisDef_656 : Q ≤ F^[12] (s + 65536) := by
    have h_step_hyp_50778 := s1.2.1
    have c0 : ∀ {y}, y ≤ s + 65536 → MatrixLinearNs394.L F (s + 65536) 0 y := id
    have c1 : ∀ {y}, y ≤ R → MatrixLinearNs394.L F (s + 65536) 1 y := fun h => h.trans hR.ge
    have AlgClosureLoc2 : MatrixLinearNs394.L F (s + 65536) 6 M := hM ▸ (c0 (by omega)).core_arithmetic_le_lem_90 matrixLinearDef_1292 (MatrixLinearNs394.L.linear_recurrence_eq_zero_of_submodule_matrix_lem_2 matrixLinearDef_1292 (MatrixLinearNs394.L.ad matrixLinearDef_1292 (i := 3)
      (core_arithmetic_le_lem_354 matrixLinearDef_1292 (Nat.le_add_left _ g) ((c1 (show g ≤ R by omega)).ad matrixLinearDef_1292 (c0 (Nat.le_add_left _ _)))) ((c1 le_rfl).up matrixLinearDef_1292)))
    have a2 : MatrixLinearNs394.L F (s + 65536) 8 (E 95 M + R) := MatrixLinearNs394.L.ad matrixLinearDef_1292 (i := 7) (core_arithmetic_le_lem_354 matrixLinearDef_1292 val_fld_3436.absProdDef_2 AlgClosureLoc2) (c1 le_rfl)
    have ar := c1 (show r ≤ R by omega)
    have complex_analytic_eq_lem_432 := c1 (show g ≤ R by omega)
    have o := c0 (show 1 ≤ s + 65536 by omega)
    refine le_trans ?_ ((((((ar.core_arithmetic_le_lem_90 matrixLinearDef_1292 ar).ad matrixLinearDef_1292 o).core_arithmetic_le_lem_90 matrixLinearDef_1292 (AlgClosureLoc2.core_arithmetic_eq_lem_16174 matrixLinearDef_1292 (complex_analytic_eq_lem_432.ad matrixLinearDef_1292 complex_analytic_eq_lem_432))).core_arithmetic_le_lem_90 matrixLinearDef_1292 (a2.up matrixLinearDef_1292)).ad matrixLinearDef_1292 o).ad matrixLinearDef_1292 a2)
    rw [hQ, Fintype.card_prod, Fintype.card_fin]
    exact Nat.add_le_add_right (Nat.succ_le_succ (Nat.mul_le_mul (MatrixLinearNs394.mvpoly_poly_card_exists_lem_20 _ _ _)
      (nm.nm _ M _ (matrix_linear_le_lem_2262 s1.2.2.1.1 (Nat.le_add_left _ _)) ⟨m0, abelian_heights_eq_lem_2914, by omega⟩).r)) _
  have artin_galois_mem_lem_526 := fun δ {i} (l : i ≤ 9) => (core_arithmetic_le_lem_5572 matrixLinearDef_1292 l (δ + Q)).trans (core_arithmetic_le_lem_2380 matrixLinearDef_1292 hF artinGaloisDef_656 δ)
  have sq := fun y (l : Q ≤ y) => MatrixLinearNs394.polynomial_rings_eq_lem_2330 s1 (show R ≤ y by omega)
  replace hx := fun y (l : Q ≤ y) => hx g r M y B val_fld_3436 ⟨by omega, (sq y l).2.1⟩ (sq y l).2.2.1
  have abs_lt_lem_418 := fun y (l : Q ≤ y) => show ContainsSpecialLinear y from (sq y l).2.2.1.1.1
  have L := lm g M (lv 7 (by norm_num)) r B _ _ _ ((S.C B.D).base M m0 abelian_heights_eq_lem_2914).1
  obtain ⟨matrix_linear_le_lem_1054, mp, du⟩ := matrix_deriv_eq_lem_10 n D μ₀ h₀ g r B 𝔲 e M _ _ Λ L gp
  obtain ⟨deriv_norm_integral_le_lem_2, up⟩ := du _ (convex_measure_eq_lem_2560 n D μ₀ h₀ g r B 𝔲 e Q M Λ (sq Q le_rfl) val_fld_3436 (by omega) gp)
  replace rat := rat n D μ₀ h₀ g r B 𝔲 e Q M Λ (sq Q le_rfl) val_fld_3436 (by omega) gp
  obtain ⟨𝒯, finrankDef_12⟩ := L.mod
  have sep := L.sep
  have alg := L.alg
  dsimp only at hx
  generalize artin_galois_exists_lem_240 (OptimalSubvarieties.co M) ((S.C B.D).θ M) = Θ at *
  have op := matrix_linear_exists_lem_722 fx mvpolyPolyIdealDef_138 h₀ gp.1 finrankDef_12 matrix_linear_le_lem_1054 mp deriv_norm_integral_le_lem_2 up
  have no := (fx.val_fld_4112 _ _ _ _ _ finrankDef_12).1
  have le : ∀ y i, y ≤ F^[i] y := fun y i => core_arithmetic_le_lem_5572 (m := 0) (n := i) matrixLinearDef_1292 (Nat.zero_le _) y
  have a3 : ∀ y i, A 20 (F^[i] y) ≤ F^[3 + i] y := fun y i =>
    ((core_arithmetic_le_lem_4240 (by norm_num) _).trans (artin_galois_le_lem_1066 matrixLinearDef_1292 3 _)).trans (Function.iterate_add_apply F 3 i y).ge
  have hU : ∀ y ≥ Q, ∀ U : MatrixLinearNs1520 n, (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) → U ≤ Submodule.span ℚ {x ∈ U | AbelianHeightsNs252 y x} →
      MatrixLinearNs2372.F.Closed2 (B.X r) (polynomial_rings_iff_lem_218 Θ) (IsAbsExistsPred10 (B.X r) Θ e.σ (IsAbsExistsPred6 D μ₀ U)) ∧ MatrixLinearNs1998 Θ (F^[2] y) (IsAbsExistsPred10 (B.X r) Θ e.σ (IsAbsExistsPred6 D μ₀ U)) := fun y l U u v => by
    rcases (IsAbsExistsPred6 D μ₀ U).eq_empty_or_nonempty with z | ⟨μ, m⟩
    · rw [show IsAbsExistsPred10 (B.X r) Θ e.σ (IsAbsExistsPred6 D μ₀ U) = ∅ from eq_empty_of_forall_notMem fun _ ⟨_, _, t, _⟩ => z.le t]
      exact ⟨no.empty, fun _ _ _ _ _ ⟨_, t, _⟩ => t.elim⟩
    obtain ⟨ad, -, primeSpectrumIdealPrimeSpectrumDef_10⟩ := (h_step_hyp_23984 n D μ₀ h₀ g r B 𝔲 e).2.2.1 U u μ m
    have c := (alg _ _ (((l1 g r B).2 _ _).1 ad).1).1.1
    rw [show IsAbsExistsPred10 (B.X r) Θ e.σ (IsAbsExistsPred6 D μ₀ U) = abelian_heights_le_lem_94 M (submoduleAbsDef (e.IsSubmoduleAbsExistsPred58 U) (e.σ μ)) from Subset.antisymm
      (fun p ⟨a, ν, b, q⟩ => matrix_linear_subset_lem_24 (singleton_subset_iff.2 (primeSpectrumIdealPrimeSpectrumDef_10.ge ⟨ν, b, rfl⟩)) ((sep _ (mp.mem b.1) _ a).1 q)) fun p a => by
        have mvpolyPolyIdealDef_20 := computable_eq_lem_108 c a
        obtain ⟨γ, c1, δ, c2, p₀, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634⟩ := a
        obtain ⟨ν, b, rfl⟩ := primeSpectrumIdealPrimeSpectrumDef_10.le matrix_linear_eq_lem_12938
        exact ⟨mvpolyPolyIdealDef_20, ν, b, (sep _ (mp.mem b.1) _ mvpolyPolyIdealDef_20).2 ⟨γ, c1, δ, c2, _, rfl, combinatoricsGraphDef_634⟩⟩]
    exact ⟨c, (hx (F y) (l.trans (lt y).le)).1 _ _ ad (matrix_linear_prop_lem_1622 n D μ₀ h₀ g r B 𝔲 e y U (sq y l) u v ⟨μ, m⟩)⟩
  have hT := fun y (l : Q ≤ y) => hU y l ⊤ (fun _ _ _ _ => trivial) fun x _ => by
    rw [pi_eq_sum_univ' x]
    refine sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨trivial, fun j => ?_⟩)
    rw [Pi.single_apply]
    split_ifs <;> simp <;> omega
  simp only [submoduleDef_184] at hT
  have linear_recurrence_eq_lem_96 := fun {i} (l : i ≤ 9) => artin_galois_mem_lem_526 0 l
  simp only [zero_add] at linear_recurrence_eq_lem_96
  have f1 : F Q ≤ ackermannBound s := linear_recurrence_eq_lem_96 (i := 1) (by norm_num)
  refine ⟨Λ, _, inferInstance, fun μ => Θ (e.σ μ), MatrixLinearNs394.IsArtinGaloisLtPred2 core_arithmetic_le_lem_4728 ((matrixLinearDef_1292.mono (by omega)).trans f1), 
    core_arithmetic_eq_of_matrix_lem_476 M Λ val_fld_3436 ((Nat.factorial_dvd_factorial (lt R).le).trans ((dvd_mul_left _ N).trans val_iff_lem_160)) gp,
    ⟨le_trans (by omega) ((lt Q).le.trans f1), fun μ₁ m => ?_, ?_, fun μ m μ' m' h => ?_, fun V v => ?_,
      coeff_tot_deg_le_of_abs_lem submoduleDef_248 (abs_lt_lem_418 _ (le Q 2)) (le_trans (by omega) (le Q 2)) mp.mem finrankDef_12 (hT Q le_rfl).1 (hT Q le_rfl).2 ((a3 Q 2).trans (linear_recurrence_eq_lem_96 (by norm_num)))⟩,
    fun ω U u v => ?_, fun Γ l a V b v c => ?_⟩
  · obtain ⟨k, linear_recurrence_eq_lem_486, χ, f, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := rat μ₁ m
    exact ⟨k, linear_recurrence_eq_lem_486.trans f1, χ, f, fun i => ⟨MatrixLinearNs394.ht (linear_recurrence_eq_lem_500 i).1 f1, (linear_recurrence_eq_lem_500 i).2⟩, linear_recurrence_eq_lem_320⟩
  · rintro ⟨μ, m, t, t0, z⟩
    exact finrankDef_12.ne _ (mp.mem m) ((smul_eq_zero_iff_right t0).1 z.symm)
  · obtain ⟨_, rfl, q⟩ := h.ge ⟨μ', rfl, combinatorics_graph_eq_lem_5790 _⟩
    exact (mp.sep _ m _ m').1 q
  · obtain ⟨c1, c2, -⟩ := op V (opt n D μ₀ h₀ Λ Λ V le_rfl gp.1 gp.1 v).1
    refine ⟨{f | ∀ y, (∃ q ∈ IsAbsExistsPred10 (B.X r) Θ e.σ V, ConvexMeasureNs1122 (Θ q) y) → eval y f = 0}, c2.symm.trans (Set.ext fun μ => and_congr_right fun u =>
      ⟨?_, fun h => matrix_linear_mem_of_mvpoly_poly_lem_116 c1 (mp.mem u) (combinatorics_graph_eq_lem_5790 _) fun f t => h f t _ ⟨μ, rfl, combinatorics_graph_eq_lem_5790 _⟩⟩)⟩
    rintro h f t x ⟨_, rfl, w⟩
    exact t x ⟨_, h, w⟩
  · have q := (Nat.le_add_left Q ω).trans (le _ 2)
    obtain ⟨c1, c2⟩ := hU (ω + Q) (Nat.le_add_left _ _) U u (v.trans (Submodule.span_mono fun _ t => ⟨t.1, MatrixLinearNs394.ht t.2 (Nat.le_add_right _ _)⟩))
    convert core_arithmetic_eq_zero_lem_8 submoduleDef_248 (abs_lt_lem_418 _ q) (by omega) mp.mem c1 c2 ((a3 _ 2).trans (artin_galois_mem_lem_526 ω (by norm_num))) using 1
    refine Set.ext fun μ => ⟨?_, fun ⟨m, _, ν, t, w⟩ => let ⟨γ, i, z⟩ := (mp.sep _ t.1 _ m).1 w; ⟨γ, i, ν, t, z⟩⟩
    rintro ⟨γ, i, ν, t, rfl⟩
    have m := MixedShimura.AbelianHeightsNs16.LinearRecurrenceNs94.convex_measure_mem_lem_12 (γ := γ) (gp.1.1 γ i) t.1
    exact ⟨m, mp.mem m, ν, t, (mp.sep _ t.1 _ m).2 ⟨γ, i, rfl⟩⟩
  · obtain ⟨v', o⟩ := opt n D μ₀ h₀ Λ Γ V l gp.1 a v
    obtain ⟨c1, -, matrix_linear_eq_lem_12938⟩ := op V v'
    have q := fun i => (Nat.le_add_left Q b).trans (le _ i)
    have core_arithmetic_exists_lem_182 := q 2
    have core_arithmetic_exists_lem_1208 := q 4
    obtain ⟨d1, d2, d3⟩ := (hx _ (q 3)).2 _ c1 (mvpoly_poly_le_lem_122 (sum_eq_lem_2258 submoduleDef_248 (abs_lt_lem_418 _ core_arithmetic_exists_lem_182) (by omega) (hT _ (Nat.le_add_left Q b)).2 c
      ((Nat.le_add_right b Q).trans (le _ 2))) ((matrixLinearDef_1292.le _).trans (core_arithmetic_le_lem_6324 matrixLinearDef_1292 le_rfl)))
    have u4 : F (F^[3] (b + Q)) ≤ F^[4] (b + Q) := core_arithmetic_le_lem_6324 matrixLinearDef_1292 le_rfl
    have i : {W | OptimalWithin D μ₀ Γ V W} ⊆ (fun 𝒮 => polynomialRingsDef_2 (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) e.σ (Set.sUnion 𝒮)) ''
        𝒫 {W | MatrixLinearNs2372.F.Optimal (B.X r) (polynomial_rings_iff_lem_218 Θ) (PolynomialRingsNs272 M ⊥) (IsAbsExistsPred10 (B.X r) Θ e.σ V) W} := fun W w => by
      obtain ⟨𝒲, abelianHeightsDef_260, rfl⟩ := o W w
      refine ⟨{W' | MatrixLinearNs2372.F.Optimal (B.X r) (polynomial_rings_iff_lem_218 Θ) (PolynomialRingsNs272 M ⊥) (IsAbsExistsPred10 (B.X r) Θ e.σ V) W' ∧ polynomialRingsDef_2 (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) e.σ W' ∈ 𝒲}, fun _ t => t.1,
        Subset.antisymm (fun μ ⟨m, W', t, z⟩ => ⟨_, t.2, m, z⟩) fun μ ⟨W₀, t, z⟩ => ?_⟩
      obtain ⟨W', t1, rfl⟩ := matrix_linear_eq_lem_12938 W₀ (abelianHeightsDef_260 W₀ t)
      exact ⟨z.1, W', ⟨t1, t⟩, z.2⟩
    refine ⟨(d1.powerset.image _).subset i, (ncard_le_ncard i (d1.powerset.image _)).trans ((ncard_image_le d1.powerset).trans ?_), fun W w => ?_⟩
    · rw [ncard_powerset _ d1]
      exact le_trans (MatrixLinearNs394.L.core_arithmetic_eq_lem_16174 matrixLinearDef_1292 (x := b + Q) (i := 0) (j := 4) (show 2 ≤ b + Q by omega) (d2.trans u4)) (artin_galois_mem_lem_526 b (by norm_num))
    obtain ⟨𝒮, t, rfl⟩ := i w
    refine core_arithmetic_eq_zero_lem_8 submoduleDef_248 (abs_lt_lem_418 _ core_arithmetic_exists_lem_1208) (by omega) mp.mem ?_ (fun w x w' x' z ⟨p, ⟨W', t1, t2⟩, matrix_linear_le_lem_2088⟩ =>
      let ⟨p', matrix_linear_lt_lem_352, matrix_linear_eq_lem_12402⟩ := mvpoly_poly_le_lem_122 (d3 W' (t t1)) u4 w x w' x' z ⟨p, t2, matrix_linear_le_lem_2088⟩; ⟨p', ⟨W', t1, matrix_linear_lt_lem_352⟩, matrix_linear_eq_lem_12402⟩) ((a3 _ 4).trans (artin_galois_mem_lem_526 b (by norm_num)))
    have f := d1.subset t
    clear w
    induction 𝒮, f using Set.Finite.induction_on with
    | empty => rw [sUnion_empty]; exact no.empty
    | insert _ _ ih => rw [sUnion_insert]; exact no.union _ _ (t (mem_insert _ _)).1.1 (ih fun _ u => t (mem_insert_of_mem _ u))
end MixedShimuraBounds.Q
