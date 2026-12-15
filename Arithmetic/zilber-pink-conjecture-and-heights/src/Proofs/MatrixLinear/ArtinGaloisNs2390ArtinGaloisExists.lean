import Proofs.CoreArithmetic.MixedShimuraBoundsAbsExistsPred10
import Proofs.CoreArithmetic.MixedShimuraBoundsAbsLe1170
import Proofs.CoreArithmetic.PolynomialRingsNs632SumExists4
import Proofs.ArtinGalois.ATensorLiouville6
import Proofs.MatrixLinear.AbelianHeightsNs16MatrixSumEq
import Proofs.PolynomialRings.PolynomialRingsNs58ConvexMeasureEq

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.ArtinGaloisNs2390
open Matrix PureShimura MixedShimura Set MvPolynomial
open OptimalSubvarieties.PolynomialRingsNs58 (computable_eq_lem_108 witt_subspace_mem_lem_272 combinatorics_graph_eq_lem_5790 core_arithmetic_eq_lem_5108 polynomial_rings_exists_lem_650)
open PureShimuraBounds.B.PolynomialRingsNs632 (polynomialRingsDef_2 prime_spectrum_ideal_norm_ideal_le_lem_2)
open CoreArithmeticNs1418 (PolynomialRingsNs2300 PolynomialRingsNs232 Le matrix_linear_prop_of_surj_lem_4)
open ArtinGaloisNs298.A (tensor_liouville_le_lem_94 artin_galois_prop_lem_2422 card_prop_lem_8 IsCoreArithmeticLePred110)
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218)

section
variable {P κ : Type} {X Y : Set P} {θ : P → κ → ℂ} {b : ℕ}
theorem artin_galois_exists_lem_690 (h : PolynomialRingsNs2300 X θ univ b Y) : MatrixLinearNs2372.F.Closed2 X (polynomial_rings_iff_lem_218 θ) Y := by
  obtain ⟨𝒢, a, rfl⟩ := h
  exact ⟨(fun P τ => eval (θ τ) P) '' 𝒢, image_subset_iff.2 fun P m => let ⟨⟨k, _, u⟩, v⟩ := a P m; ⟨k, P, u, v, rfl⟩,
    Set.ext fun σ => and_congr_right fun _ => by rw [forall_mem_image]⟩
theorem matrix_linear_exists_lem_152 (no : MatrixLinearNs2372.F.ArtinGaloisStruct628 X (polynomial_rings_iff_lem_218 θ)) (h : MatrixLinearNs2372.F.Closed2 X (polynomial_rings_iff_lem_218 θ) Y) : ∃ b, PolynomialRingsNs2300 X θ univ b Y := by
  obtain ⟨Z, ⟨⟨b, c⟩, l⟩, m⟩ := no.wf {Z | (∃ b, PolynomialRingsNs2300 X θ univ b Z) ∧ Y ⊆ Z} ⟨X, ⟨0, ∅, by simp, by simp⟩, computable_eq_lem_108 h⟩
    fun Z z => z.1.elim fun _ => artin_galois_exists_lem_690
  refine ⟨b, (l.antisymm fun σ u => by_contra fun n => ?_) ▸ c⟩
  obtain ⟨_, ⟨e, Q, p, q, rfl⟩, w, v⟩ := polynomial_rings_exists_lem_650 h (computable_eq_lem_108 (artin_galois_exists_lem_690 c) u) n
  have k : PolynomialRingsNs2300 X θ univ (max b e) {τ ∈ X | ∀ P ∈ ({Q} : Set _), eval (θ τ) P = 0} :=
    ⟨{Q}, by rintro _ rfl; exact ⟨⟨e, le_max_right b e, p⟩, q⟩, rfl⟩
  exact v ((m ⟨⟨_, artin_galois_prop_lem_2422 (tensor_liouville_le_lem_94 c (le_max_left b e)) k⟩, fun x y => ⟨l y, computable_eq_lem_108 h y, by rintro _ rfl; exact w x y⟩⟩
    inter_subset_left u).2.2 Q rfl)
end

variable {n δ : ℕ} {D : SchemesCurvesNs262 n} {μ₀ μ μ' : IsPolynomialRingsEqPred490 n ℂ} {Γ : Subgroup (matrixLinearDef_768 n)} {V : Set (IsPolynomialRingsEqPred490 n ℂ)}
theorem complex_analytic_iff_lem_30 : Eqv D.IsWittSubspaceLePred2 Γ μ μ' ↔ ∃ γ ∈ Γ, μ' = γ.1.map Int.cast *ᵥ μ :=
  ⟨fun ⟨γ, u, s, v, e⟩ => ⟨γ, u, by
    rwa [show s = 0 from (Submodule.span_le (p := ⊥)).2 (forall_mem_image.2 fun x v => by
      rw [show x = 0 from v]; exact funext fun _ => Rat.cast_zero) v, PureShimura.L.sum_eq_zero_lem_176, add_zero, mul_one] at e⟩,
    fun ⟨_, u, e⟩ => e ▸ MixedShimura.AbelianHeightsNs16.sum_eq_lem_4 u μ⟩
theorem artin_galois_exists_lem_86 {F} (h : F ∈ MixedShimura.forms D μ₀ Γ) : ∃ δ, F ∈ formsLe D μ₀ Γ δ :=
  let ⟨k, s, f, a, b⟩ := h
  ⟨k + ∑ χ ∈ s, ∑ i, ((χ i).num.natAbs + (χ i).den), k, Nat.le_add_right _ _, s, f, fun χ u => ⟨fun i => by
    have := (Finset.single_le_sum (f := fun i => (χ i).num.natAbs + (χ i).den) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun χ : IsPolynomialRingsEqPred490 n ℚ => ∑ i, ((χ i).num.natAbs + (χ i).den)) (fun _ _ => Nat.zero_le _) u)
    exact ⟨le_add_left (le_of_add_le_left this), le_add_left (le_of_add_le_right this)⟩, a χ u⟩, b⟩
theorem polynomial_rings_eq_lem_5104 (h : CutOutInWeight D μ₀ Γ δ V) : MatrixLinearNs2372.F.Closed2 (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (MixedShimura.forms D μ₀ Γ) V := h.imp fun _ u =>
  ⟨fun _ v => let ⟨k, _, s, f, a, b⟩ := u.1 v; ⟨k, s, f, fun χ u => (a χ u).2, b⟩, u.2⟩
theorem submoduleDef_184 : MixedShimura.IsAbsExistsPred6 D μ₀ ⊤ = MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ := sep_eq_self_iff_mem_true.2 fun _ _ => PureShimura.L.matrix_linear_mem_of_submodule_lem_112.2 fun _ => trivial
theorem matrix_linear_le_lem_562 {P κ : Type} {X : Set P} {Θ : P → κ → ℂ} {σ : IsPolynomialRingsEqPred490 n ℂ → P} {W W'} (s : W ⊆ W') : IsAbsExistsPred10 X Θ σ W ⊆ IsAbsExistsPred10 X Θ σ W' :=
  fun _ ⟨t, x, u, q⟩ => ⟨t, x, s u, q⟩

theorem core_arithmetic_eq_lem_21204 (fx : CoreArithmeticNs1418.SchemesCurvesNs450) (mvpolyPolyIdealDef_138 : IsComplexAnalyticIffPred12) : IsMonoCardLePred := by
  intro n D μ₀ p Γ P κ _ X Θ 𝒯 PolynomialRingsNs272 σ b c c' a finrankDef_12 s0 mp matrix_det_ne_zero_of_lin_indep_lem_4 coreArithmeticDef_352 _ le deriv_norm_integral_le_lem_2 up abs_sum_le_of_matrix_det_lem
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
  refine fun V v => ⟨matrix_linear_eventually_of_submodule_lem_4 V v ▸ abs_lt_lem_58 _ (sc V v), fun δ k => ?_⟩
  obtain ⟨f1, f2, linear_recurrence_eq_lem_228⟩ := abs_sum_le_of_matrix_det_lem _ _ (deriv_norm_integral_le_lem_2 _ _ k)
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
  have artin_galois_eq_lem_2998 : 65536 ≤ c' (c δ) + b := le_add_left matrix_det_ne_zero_of_lin_indep_lem_4
  have h : Fintype.card κ ≤ c' (c δ) + b := le_add_left coreArithmeticDef_352
  have nb : (c' (c δ) + b + 2) ^ IsCoreArithmeticLePred110 (Fintype.card κ) ≤ PureShimuraBounds.A 1 (c' (c δ) + b) := (matrix_linear_prop_of_surj_lem_4 artin_galois_eq_lem_2998 (Le.pow (Le.add (Le.coreArithmeticDef_56 le_rfl) Le.abelian_heights_le_lem_14)
    (Le.mul (Le.pow Le.abelian_heights_le_lem_14 (Le.mul (Le.add (Le.coreArithmeticDef_56 h) Le.abelian_heights_le_lem_14) (Le.add (Le.coreArithmeticDef_56 h) Le.abelian_heights_le_lem_14))) (Le.pow (Le.add (Le.coreArithmeticDef_56 h) Le.abelian_heights_le_lem_14)
      Le.abelian_heights_le_lem_14)))).trans (core_arithmetic_le_lem_6708 (by omega) (by omega))
  refine ⟨(f1.image _).subset i, (ncard_le_ncard i (f1.image _)).trans ((ncard_image_le f1).trans (f2.trans
    (((Nat.le_add_right _ b).trans (lt_ack_right 6 _).le).trans (le _)))), fun Y y => ?_⟩
  obtain ⟨W, u, rfl⟩ := i y
  exact ⟨_, up _ W (tensor_liouville_le_lem_94 (card_prop_lem_8 fx finrankDef_12 u.1 (by omega) (ArtinGaloisNs298.A.ArtinGaloisNs3186.mono (linear_recurrence_eq_lem_228 W u) (by omega))) nb), ⟨y.1, subset_rfl⟩, fun _ v _ => v.2⟩
end MixedShimuraBounds.ArtinGaloisNs2390
