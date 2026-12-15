import Proofs.ArtinGalois.TensorLiouvilleNs194ArtinGaloisNs2926
import Proofs.ArtinGalois.FArtinGaloisLePart2
import Proofs.ArtinGalois.MatrixLinearNs1644MvpolyPolySupp

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.TensorLiouvilleNs194.ArtinGaloisNs1664
open PureShimura PureShimura.PolynomialRingsNs280 MvPolynomial PureShimuraBounds.MatrixLinearNs1644
open CoreArithmeticNs1418 (PolynomialRingsNs2300 PolynomialRingsNs232)

open IntermediateField in
theorem artin_galois_exists_lem_980 {d b : ℕ} {K : IntermediateField ℚ ℂ} (h : FinitelyGeneratedOfDegree d K) {ζ : ℂ} (a : PolynomialRingsNs410 b ζ) :
    0 < d ∧ ∃ K', FinitelyGeneratedOfDegree (d * b) K' ∧ ζ ∈ K' ∧ K ≤ K' ∧ K.relrank K' ≤ b := by
  obtain ⟨m, t, L, a1, a2, a3, rfl⟩ := h
  obtain ⟨P, p0, p1, -, p2⟩ := a
  have q0 := (Polynomial.map_ne_zero_iff (algebraMap ℤ L).injective_int).2 p0
  have core_arithmetic_exists_lem_182 := (Polynomial.aeval_map_algebraMap L ζ P).trans p2
  have i : IsIntegral L ζ := IsAlgebraic.isIntegral ⟨_, q0, core_arithmetic_exists_lem_182⟩
  have := adjoin.finiteDimensional i
  have := Module.Free.of_divisionRing L L⟮ζ⟯
  have := Module.Free.of_divisionRing (adjoin ℚ (Set.range t)) L
  have f : Module.finrank L L⟮ζ⟯ ≤ b := (adjoin.finrank i).trans_le
    ((Polynomial.natDegree_le_of_dvd (minpoly.dvd _ ζ core_arithmetic_exists_lem_182) q0).trans (Polynomial.natDegree_map_le.trans p1))
  have le : L.restrictScalars ℚ ≤ (L⟮ζ⟯.restrictScalars (adjoin ℚ (Set.range t))).restrictScalars ℚ :=
    fun z m => L⟮ζ⟯.algebraMap_mem ⟨z, m⟩
  have fd : FiniteDimensional (adjoin ℚ (Set.range t)) L⟮ζ⟯ := Module.Finite.trans L L⟮ζ⟯
  refine ⟨Module.finrank_pos.trans_le a3, _, ⟨m, t, L⟮ζ⟯.restrictScalars _, a1, fd,
    (Module.finrank_mul_finrank (adjoin ℚ (Set.range t)) L L⟮ζ⟯).ge.trans (Nat.mul_le_mul a3 f), rfl⟩, mem_adjoin_simple_self L ζ, le, ?_⟩
  rw [relrank_eq_rank_of_le le]
  exact (Module.finrank_eq_rank L L⟮ζ⟯).ge.trans (Nat.cast_le.2 f)
theorem artin_galois_exists_lem_134 (s : Finset ℂ) : ∃ d K, FinitelyGeneratedOfDegree d K ∧ ∀ z ∈ s, z ∈ K := by
  obtain ⟨r, e, b, hb, H⟩ := CoreArithmeticNs1418.MatrixLinearNs20.finrank_subset_lem s
  obtain ⟨a1, a2⟩ := H 1 ⊥ inferInstance IntermediateField.finrank_bot.le _ fun x hx =>
    IntermediateField.mem_bot.2 ⟨⟨x, Subfield.subset_closure hx⟩, rfl⟩
  exact ⟨_, _, ⟨r, b, _, hb, a1, a2, rfl⟩, fun z m => IntermediateField.subset_adjoin (IntermediateField.adjoin ℚ (Set.range b)) _ m⟩
theorem mvpolyPolyMvpolyDef_392 (b : ℕ) : absDef_436 2 b * b ≤ absDef_436 3 b := by
  have h := Nat.lt_two_pow_self (n := b)
  have := Nat.mul_le_pow (a := 2) (by decide) (2 ^ b)
  exact (Nat.mul_le_mul_left _ h.le).trans ((pow_add 2 (2 ^ b) b).ge.trans
    (Nat.pow_le_pow_right two_pos (show _ ≤ 2 ^ 2 ^ b by omega)))
theorem abelian_heights_le_lem_14 {ω c c' d b e : ℕ} (d0 : 0 < d) (matrix_linear_eq_lem_4104 : 0 < b) (e0 : 0 < e) (o : (ω : ℝ) ≤ c * ((d * b : ℕ) : ℝ) ^ (1 / ((b * e : ℕ) : ℝ)))
    (l : absDef_436 3 b * (c + 1) ^ b ≤ c') : ((absDef_436 2 b * (ω + 1) ^ b : ℕ) : ℝ) ≤ c' * (d : ℝ) ^ (1 / (e : ℝ)) := by
  have x1 : 1 ≤ ((d * b : ℕ) : ℝ) ^ (1 / ((b * e : ℕ) : ℝ)) := Real.one_le_rpow (Nat.one_le_cast.2 (Nat.mul_pos d0 matrix_linear_eq_lem_4104)) (by positivity)
  have core_arithmetic_le_lem_5742 := pow_le_pow_left₀ (by positivity) ((add_le_add o x1).trans_eq (add_one_mul _ _).symm) (b * e)
  rw [mul_pow, one_div, Real.rpow_inv_natCast_pow (by positivity) (Nat.mul_pos matrix_linear_eq_lem_4104 e0).ne'] at core_arithmetic_le_lem_5742
  have core_arithmetic_le_lem_5916 : (ω + 1) ^ (b * e) ≤ (c + 1) ^ (b * e) * (d * b) := by exact_mod_cast core_arithmetic_le_lem_5742
  refine CoreArithmeticNs1418.CoreArithmeticNs2614.core_arithmetic_le_lem_5948 e0 (le_trans ?_ (Nat.mul_le_mul_right d (Nat.pow_le_pow_left ((Nat.mul_le_mul_right _ (mvpolyPolyMvpolyDef_392 b)).trans l) e)))
  rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  refine (Nat.mul_le_mul_left _ (core_arithmetic_le_lem_5916.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left d (Nat.le_self_pow e0.ne' b))))).trans_eq ?_
  ring

section
variable {D : PolynomialRingsNs280} {κ : Type} {r k l n δ : ℕ} {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} {θ' : Fin r → MatrixLinearNs718 D.L D.y₀ → ℂ} {Θ : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ}
  {a : Fin r × Fin r → MvPolynomial κ ℂ} (h : ComplexAnalyticNs30 D θ θ' Θ k l a) {y : IsPolynomialRingsEqPred490 D.n ℝ} {V : Set (IsPolynomialRingsEqPred490 D.n ℝ)} {K K' : IntermediateField ℚ ℂ}
include h
theorem coreArithmeticDef_42 (u : y ∈ D.X) (P : MvPolynomial (Fin r) ℂ) :
    (∀ x ∈ cone_2 D.L D.y₀ θ' {y}, eval x P = 0) ↔ ∀ s : ℂ, s ≠ 0 → eval (s • Θ y) P = 0 := by
  rw [h.cone y u]
  refine ⟨fun w s z => w _ ⟨y, rfl, s, z, rfl⟩, ?_⟩
  rintro w _ ⟨_, rfl, s, z, rfl⟩
  exact w s z
theorem matrix_linear_eq_lem_12938 (u : y ∈ D.X) {ι : Type} (c : ι → Fin r) {P : MvPolynomial ι ℂ} (v : P.IsHomogeneous n) :
    (∀ j, eval (MatrixLinearNs98 (fun i => a (c i, j)) (θ y)) P = 0) ↔ eval (Θ y ∘ c) P = 0 := by
  obtain ⟨s, s0, e⟩ := h.par y u
  have t : ∀ j, MatrixLinearNs98 (fun i => a (c i, j)) (θ y) = (s * Θ y j ^ l) • (Θ y ∘ c) := fun j => funext fun i =>
    (congrFun e (c i, j)).trans (by simp only [Pi.smul_apply, smul_eq_mul, Function.comp]; ring)
  obtain ⟨j, z⟩ := Function.ne_iff.1 (h.inv y u).1
  simp only [t, OptimalSubvarieties.artin_galois_eq_zero_of_mvpoly_poly_lem_26 v]
  exact ⟨fun w => (mul_eq_zero.1 (w j)).resolve_left (pow_ne_zero _ (mul_ne_zero s0 (pow_ne_zero _ z))),
    fun w j => mul_eq_zero_of_right _ w⟩
theorem artin_galois_eq_lem_4810 {ω : ℝ} (c : PolynomialRingsNs2300 D.X Θ K δ V) (o : δ ≤ ω) : IsMvpolyPolyCoeffExistsPred22 D.L D.y₀ θ' K ω V := by
  obtain ⟨𝒢, g, rfl⟩ := c
  refine ⟨𝒢, fun P m => ⟨(g P m).1.elim fun n v => (Nat.cast_le.2 (v.2.totalDegree_le.trans v.1)).trans o, (g P m).2⟩,
    Set.ext fun y => and_congr_right fun u => forall₂_congr fun P m => (g P m).1.elim fun n v => .trans ?_ (coreArithmeticDef_42 h u P).symm⟩
  exact ⟨fun w s _ => (OptimalSubvarieties.artin_galois_eq_zero_of_mvpoly_poly_lem_26 v.2 s _).trans (mul_eq_zero_of_right _ w), fun w => one_smul ℂ (Θ y) ▸ w 1 one_ne_zero⟩
theorem mvpoly_poly_tot_deg_iff_lem (le : K ≤ K') (matrix_linear_eventually_lem_124 : ∀ m, a m ∈ ArtinGaloisNs2824 κ K') (c : IsMvpolyPolyCoeffExistsPred22 D.L D.y₀ θ' K δ V) : PolynomialRingsNs2300 D.X θ K' (k * δ) V := by
  obtain ⟨𝒮, g, rfl⟩ := c
  refine ⟨{Q | ∃ P ∈ 𝒮, ∃ n ≤ P.totalDegree, ∃ j, Q = bind₁ (fun i => a (i, j)) (homogeneousComponent n P)}, ?_,
    Set.ext fun y => and_congr_right fun u => ⟨fun w => ?_, fun w P m => (coreArithmeticDef_42 h u P).2 ((poly_eq_lem_2 P _).2 fun n o =>
      (matrix_linear_eq_lem_12938 h u id (homogeneousComponent_isHomogeneous n P)).1 fun j => (OptimalSubvarieties.matrix_linear_eq_lem_13820 _ _ _).symm.trans (w _ ⟨P, m, n, o, j, rfl⟩))⟩⟩ <;>
    rintro _ ⟨P, m, n, o, j, rfl⟩
  · exact ⟨⟨_, Nat.mul_le_mul_left _ (o.trans (Nat.cast_le.1 (g P m).1)), (homogeneousComponent_isHomogeneous n P).aeval _
      fun i => h.hom.2 _⟩, coeff_iff_lem_32.1 (artin_galois_prop_of_mvpoly_poly_lem_28 (coeff_mem_lem_120 n (coeff_iff_lem_32.2 fun i => le ((g P m).2 i))) fun i => matrix_linear_eventually_lem_124 _)⟩
  · exact (OptimalSubvarieties.matrix_linear_eq_lem_13820 _ _ _).trans ((matrix_linear_eq_lem_12938 h u id (homogeneousComponent_isHomogeneous n P)).2 ((poly_eq_lem_2 P _).1 ((coreArithmeticDef_42 h u P).1 (w P m)) n o) j)
theorem matrix_linear_le_of_tot_deg_lem (c : PolynomialRingsNs2300 D.X θ Set.univ δ V) : ∃ δ' d K, FinitelyGeneratedOfDegree d K ∧ PolynomialRingsNs2300 D.X Θ K δ' V := by
  classical
  obtain ⟨𝒢, g1, g2⟩ := complex_analytic_eq_lem_98 (θ := Θ) (Y := V) (L := Set.univ) fun _ _ v w => Submodule.subset_span ⟨v, fun _ => trivial, w⟩
  obtain ⟨𝒮, g, rfl⟩ := c
  choose! j mvpolyPolyDef_950 using fun G m => (g1 G m).1
  obtain ⟨d, K, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := artin_galois_exists_lem_134 (𝒢.biUnion coeffs)
  refine ⟨𝒢.sup j, d, K, linear_recurrence_eq_lem_486, 𝒢, fun G m => ⟨⟨j G, Finset.le_sup (f := j) m, mvpolyPolyDef_950 G m⟩, fun ν => ?_⟩, Set.ext fun y =>
    ⟨fun w => ⟨w.1, fun G m => (g1 G m).2.2 y w⟩, fun w => ⟨w.1, fun G m => ?_⟩⟩⟩
  · by_cases z : G.coeff ν = 0
    · exact z ▸ K.zero_mem
    · exact linear_recurrence_eq_lem_500 _ (Finset.mem_biUnion.2 ⟨G, m, coeff_mem_coeffs ν z⟩)
  obtain ⟨-, t, e, P, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := h.inv y w.1
  obtain ⟨⟨n, -, v⟩, -⟩ := g G m
  have key : ∀ x ∈ D.X, eval (Θ x) (P t) ≠ 0 → (eval (Θ x) (bind₁ P G) = 0 ↔ eval (θ x) G = 0) := fun x u z => by
    have z' := (core_arithmetic_ne_zero_lem_70 x u).2 z
    rw [OptimalSubvarieties.matrix_linear_eq_lem_13820, show (fun i => eval (Θ x) (P i)) = (eval (Θ x) (P t) / θ x t) • θ x from funext fun i => by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff z', mul_comm, ← (core_arithmetic_ne_zero_lem_70 x u).1 i, mul_comm], OptimalSubvarieties.artin_galois_eq_zero_of_mvpoly_poly_lem_26 v]
    exact mul_eq_zero_iff_left (pow_ne_zero _ (div_ne_zero z z'))
  have := g2 _ w.2 _ _ ((v.aeval P p1).mul (p1 t)) fun x u => (map_mul _ _ _).trans
    (mul_eq_zero.2 (or_iff_not_imp_right.2 fun z => (key x u.1 z).2 (u.2 G m)))
  exact (key y w.1 p2).1 ((mul_eq_zero.1 ((map_mul _ _ _).symm.trans this)).resolve_right p2)
end

theorem artin_galois_eq_lem_6736 (artin_galois_eq_lem_4524 : IsMvpolyPolyLinIndepExistsPred) (dim : IsCardExistsPred108) : PolynomialRingsStruct412 := fun D M κ _ r θ θ' Θ k l a ζ ζ' b C C' inf_place_fld_8 ch mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 polynomial_rings_exists_lem_690 al norm_abs_le_lem_50 co h le Γ u g V hV => by
  obtain ⟨⟨δ, c⟩, h⟩ := h Γ u g V hV
  refine ⟨?_, fun δ d e K e0 f z c => ?_⟩
  · obtain ⟨δ', d, K, f, 𝒢, g1, g2⟩ := matrix_linear_le_of_tot_deg_lem ch c
    obtain ⟨d', K', f', z, o⟩ := F.artin_galois_eq_lem_8952 f norm_abs_le_lem_50
    exact ⟨δ', d', K', f', z, artin_galois_eq_lem_4810 ch ⟨𝒢, fun P m => ⟨(g1 P m).1, fun ν => o ((g1 P m).2 ν)⟩, g2⟩ le_rfl⟩
  obtain ⟨d0, K', f', z', IsCoreArithmeticLePred110, rk⟩ := artin_galois_exists_lem_980 f al
  have matrix_linear_eventually_lem_124 : ∀ m, a m ∈ ArtinGaloisNs2824 κ K' := fun m => coeff_iff_lem_32.2 fun i => IntermediateField.adjoin_simple_le_iff.2 z' (co m i)
  have matrix_linear_eq_lem_4104 : 0 < b := by omega
  obtain ⟨artin_galois_mem_lem_526, ω, o, n, h⟩ := h _ _ (b * e) K' (Nat.mul_pos matrix_linear_eq_lem_4104 e0) f' z' (mvpoly_poly_tot_deg_iff_lem ch IsCoreArithmeticLePred110 matrix_linear_eventually_lem_124 c)
  have o' := abelian_heights_le_lem_14 d0 matrix_linear_eq_lem_4104 e0 o ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) b)).trans (le δ e))
  refine ⟨artin_galois_mem_lem_526, (Nat.cast_le.2 (n.trans ((ω.le_succ.trans (Nat.le_self_pow matrix_linear_eq_lem_4104.ne' _)).trans
    (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))))).trans o', fun W m => ?_⟩
  obtain ⟨⟨w, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128, complexAnalyticDef_66⟩, S, s, A, s1, s2⟩ := h W m
  choose P p0 p1 p2 using fun c : Fin (w + 2) → Fin r => artin_galois_eq_lem_4524 _ κ (Fin r) θ K K' w ω k b W (fun j i => a (c i, j)) IsCoreArithmeticLePred110 rk polynomial_rings_eq_lem_4406
    ((Fintype.card_fin r).trans_le polynomial_rings_eq_lem_3516) (abelianHeightsDef_260.trans polynomial_rings_eq_lem_4406) polynomial_rings_exists_lem_690 mvpoly_poly_eq_lem_1986 complexAnalyticDef_128 fun j i => ⟨ch.hom.2 _, coeff_iff_lem_32.1 (matrix_linear_eventually_lem_124 _)⟩
  refine ⟨⟨_, artin_galois_eq_lem_4810 ch ⟨Set.range fun c => rename c (P c), Set.forall_mem_range.2 fun c => F.artin_galois_eq_of_mvpoly_poly_lem_328 (K := K.toSubfield) (p1 c) c, rfl⟩ o',
    complexAnalyticDef_66 _ (fun y m => ⟨complexAnalyticDef_38 m, Set.forall_mem_range.2 fun c => (eval_rename _ _ _).trans
      ((p1 c).1.elim fun n v => (matrix_linear_eq_lem_12938 ch (complexAnalyticDef_38 m) c v.2).1 (p2 c y m))⟩) fun Y core_arithmetic_le_lem_1694 y2 => dim D κ r θ θ' Θ k l a ch Y w _ y2 fun c =>
        ⟨P c, p0 c, ⟨(p1 c).1, fun _ => trivial⟩, fun y m => (eval_rename _ _ _).symm.trans ((core_arithmetic_le_lem_1694 m).2 _ ⟨c, rfl⟩)⟩⟩,
    S, s, A, fun x m i => (s1 x m i).trans ?_, s2⟩
  have : C (k * δ) 1 * (d * b) ≤ C' δ 1 * d := by
    rw [mul_comm d, ← mul_assoc, mul_comm _ b]
    exact Nat.mul_le_mul_right d ((Nat.mul_le_mul ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans (mvpolyPolyMvpolyDef_392 b))
      (le_trans (by omega) (Nat.le_self_pow matrix_linear_eq_lem_4104.ne' _))).trans (le δ 1))
  exact_mod_cast Nat.pow_le_pow_left this inf_place_fld_8
end PureShimuraBounds.TensorLiouvilleNs194.ArtinGaloisNs1664
