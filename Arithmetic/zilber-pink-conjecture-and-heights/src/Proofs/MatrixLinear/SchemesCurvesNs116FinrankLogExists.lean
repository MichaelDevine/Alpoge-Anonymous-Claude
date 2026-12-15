import Proofs.MatrixLinear.SchemesCurvesNs116Snd
import Proofs.ArtinGalois.BArtinGaloisLt
import Proofs.MatrixLinear.AAbsPred2

set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomial.SchemesCurvesNs116
open Matrix Module PureShimura.L PureShimura.LT.A.K PureShimura.ArtinGaloisNs896.B Filter
open Algebra (adjoin)
open PolynomialRingsNs1684 (ArtinGaloisNs2550 matrixMatrixDef_106 CoreArithmeticNs3878)
open E (AlgClosureLoc10 core_arithmetic_eq_lem_218 PolynomialRingsMapsNs)
open PolynomialRingsNs606 (poly_exists_lem_4 ArtinGaloisNs2372 matrixDef_514 IsMvpolyPolyMatrixIffPred2 Ext)
open CoreArithmeticNs2568 (MatrixLinearNs2280 polynomialRingsDef_1212)
open ArtinGaloisNs896 (ArtinGaloisNs2828 IsPolynomialRingsEqPred380 FinrankSubmoduleStruct2 IsDiscrFinrankEqPred MvpolyPolyMatrixStruct6 IsAbelianHeightsExistsPred2 IsPrimeExistsPred94 IsSeparableExistsPred12 IsSubmoduleSumIffPred4 IsPrimeEqPred10)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)

theorem finrank_log_exists_lem (mvpoly_poly_deriv_eq_lem_24 : FinrankSubmoduleStruct2) (h_step_hyp_24102 : IsDiscrFinrankEqPred) : ∃ c : ℕ, ∀ (k : AlgClosureLoc10) [FiniteDimensional ℚ k] (A : Subgroup (IsPolynomialRingsEqPred380 k)) (τ : IsPolynomialRingsEqPred380 k) (r p₀ : ℕ),
    (∀ x ∈ A, τ * x * τ⁻¹ ∈ A) → 0 < r → CoreArithmeticNs112 A → ArtinGaloisNs896.ArtinGaloisNs1938 r (IsPolynomialRingsEqPred380 k) → SchemesCurvesNs752 r A → ∃ (p : ℕ) (v : ArtinGaloisNs2550 p), ∃ g ∈ A, ArtinGaloisNs1064.LinearRecurrenceNatNs8 v ∧ ¬ p ∣ r ∧ p ≠ p₀ ∧
      v.σ = (τ * g).1 ∧ (p : ℝ) ≤ (A.index * finrank ℚ k + Real.log r + 1 + 2) ^ c := mvpoly_poly_deriv_eq_lem_24.imp fun c h k _ A τ r p₀ n abelianHeightsDef_526 ⟨k', _, o⟩ u u' => by
  have := sum_exists_of_lin_indep_lem k
  obtain ⟨p, v, a, b, b', ⟨g, d, e⟩, f⟩ := h (A.map (IsPolynomialRingsEqPred380 k).subtype) τ r {p₀} ⟨k ⊔ k', inferInstance, fun σ m =>
    ⟨⟨σ, linear_recurrence_le_lem_58 le_sup_left m⟩, o _ (linear_recurrence_le_lem_58 le_sup_right m), rfl⟩⟩ (by rintro _ ⟨x, m, rfl⟩; exact ⟨_, n x m, rfl⟩) abelianHeightsDef_526
    fun q O σ p n v i => ⟨⟨σ, u q O σ p n v i⟩, u' q O _ p n v i, rfl⟩
  exact ⟨p, v, g, d, a, b, Finset.notMem_singleton.1 b', (eq_inv_mul_iff_mul_eq.1 e).symm, by
    simpa [Subgroup.index_map_subtype, (h_step_hyp_24102 k).1] using f⟩
section
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {k : AlgClosureLoc10} {y : IsPolynomialRingsEqPred490 D.n ℝ} {R : ArtinGaloisNs2828 C k y} {σ : IsPolynomialRingsEqPred380 k} {l : ℕ} [Fact l.Prime] (i : ℚ_[l] →+* ℂ)
variable (R) in
def ev (σ : IsPolynomialRingsEqPred380 k) : ℕ := poly_exists_lem_4 ((R.ϱ l σ).map i)
theorem artin_galois_prop_lem_222 (mvpoly_poly_eq_lem_1152 : IsAbelianHeightsExistsPred2) (h : σ ∈ K R (l ^ 2)) {m : ℕ} (o : 0 < m) : ev R i (σ ^ m) = ev R i σ := by
  rw [ev, map_pow, Matrix.map_pow]
  have := linear_recurrence_eq_lem_270 (g := (R.ϱ l σ).map i) (mul_one 1) (.one_left _) ((matrixLinearDef_800 R l σ).1.1.map i.mapMatrix) ((mvpoly_poly_eq_lem_1152 _).1 l i _ (prime_norm_iff_lem_2 h)) o
  rwa [one_mul, one_mul, sub_self, add_zero, add_zero] at this
theorem core_arithmetic_eq_lem_10570 {W : CoreArithmeticNs1920 D.n ℚ_[l]} {δ : CoreArithmeticNs1920 D.n ℚ} {c e : ℕ} (p : W * core_arithmetic_eq_lem_218 δ ^ e = R.ϱ l σ ^ c * W) (j : ℕ) :
    SemiconjBy (W.map i) (polynomial_rings_eq_of_matrix_lem_166 δ ^ (e * j)) ((R.ϱ l (σ ^ (c * j))).map i) := by
  rw [← matrix_le_of_prime_lem i, ← Matrix.map_pow, map_pow, pow_mul, pow_mul]; exact (SemiconjBy.pow_right p j).map i.mapMatrix
theorem core_arithmetic_eq_lem_12858 {W : CoreArithmeticNs1920 D.n ℚ_[l]} {δ : CoreArithmeticNs1920 D.n ℚ} {c e : ℕ} (u : matrixDef_514 D.L W) (p : W * core_arithmetic_eq_lem_218 δ ^ e = R.ϱ l σ ^ c * W) (j : ℕ) :
    ev R i (σ ^ (c * j)) = poly_exists_lem_4 (polynomial_rings_eq_of_matrix_lem_166 δ ^ (e * j)) := by
  have := linear_recurrence_eq_lem_522 (W := W.map i) (u.1.1.map i.mapMatrix) (.one_left _) (core_arithmetic_eq_lem_10570 i p j).eq
  rwa [one_mul, one_mul, sub_self, add_zero, add_zero] at this
theorem matrixLinearDef_216 (j : ℕ) : ‖(l : ℚ_[l])‖ ^ j = ((l : ℝ) ^ j)⁻¹ := by rw [Padic.norm_p, inv_pow]
theorem artin_galois_eq_lem_8862 {u} (h : C.SchemesCurvesNs244 σ.1 y y u) : MatrixLinearNs2860 u (R.ϱ l σ) := fun j a b => by
  simpa [core_arithmetic_eq_lem_218, matrixMatrixDef_106] using (R.lim σ u h l).2 (l ^ j) (pow_pos (Fact.out : l.Prime).pos j) a b
variable (matrixLinearDef_900 : IsPolynomialRingsEqPred1598) (P : CoreArithmeticNs226 l)
include matrixLinearDef_900
theorem submodule_le_lem_182 {m} (h : ∀ τ ∈ K R (l ^ 2), ev R P.j τ ≤ m) : ∀ b ∈ tensorLiouvilleDef_12 C k y P, poly_exists_lem_4 (ad D.L ℂ b) ≤ m := fun b p => by
  refine (matrixLinearDef_900 l _ P.j).2.2 ((K R (l ^ 2)).toSubmonoid.map (R.ϱ l)) m (by rintro _ ⟨τ, q, rfl⟩; exact h τ q) (matrixDef_478 D.L ℂ b)
    (Submodule.mem_comap.1 (Submodule.span_le.2 ?_ p))
  rintro _ ⟨u, g, x, ⟨τ, t, mk⟩, a, b, rfl⟩
  obtain rfl : g = R.ϱ l ⟨τ, linear_recurrence_iff_lem_16.2 t⟩ := Matrix.ext fun r s => eq_of_norm_sub_le_zero (ge_of_tendsto'
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one (p := l))) fun j => by
      rw [← sub_add_sub_cancel _ (u (l ^ j) r s : ℚ_[l]), matrixLinearDef_216]
      exact (Padic.nonarchimedean _ _).trans (max_le (a j r s) ((norm_sub_rev _ _).trans_le (artin_galois_eq_lem_8862 (σ := ⟨τ, _⟩) mk j r s))))
  refine Submodule.subset_span ⟨_, ⟨_, fun q _ => ?_, rfl⟩, _, b, (CoreArithmeticNs2568.CombinatoricsGraphNs184.matrix_sum_eq_lem_132 P.j x).symm⟩
  rw [map_one]
  obtain rfl | o := eq_or_ne q l
  · rw [Nat.cast_pow, norm_pow, matrixLinearDef_216]; exact b.1
  · rw [Padic.norm_natCast_eq_one_iff.2 (((Nat.coprime_primes Fact.out Fact.out).2 o).pow_right 2), sub_eq_add_neg]
    exact MatrixLinearNs2280.add (v := polynomialRingsDef_1212 q) (matrixLinearDef_800 R q _).2.1 (CoreArithmeticNs2568.CombinatoricsGraphNs184.matrix_eq_lem_1926 CoreArithmeticNs2568.mvpoly_poly_matrix_le_lem_16)
theorem matrix_linear_exists_lem_930 (log : PolynomialRingsNs606.IsPolynomialRingsEqPred1598) (h : σ ∈ K R (l ^ 2)) : ∃ m, 0 < m ∧ ∃ a ∈ tensorLiouvilleDef_12 C k y P, ad D.L ℂ a ∈ adjoin ℂ {(R.ϱ l (σ ^ m)).map P.j} ∧
    (R.ϱ l (σ ^ m)).map P.j ∈ adjoin ℂ {ad D.L ℂ a} := by
  obtain ⟨a, m, o, t⟩ := (log _ _ l _ ⟨_, D.mem⟩ (matrixLinearDef_800 R l σ)).1
  obtain ⟨g1, g2, -⟩ := matrixLinearDef_900 l (Fin D.n) P.j
  obtain ⟨A, q⟩ := g1 _ (matrixLinearDef_216 (l := l) 2 ▸ prime_norm_iff_lem_2 h)
  replace q := (g2 _ _ q).2.1 m
  simp only [pow_mul] at t
  rw [tendsto_nhds_unique (g2 _ _ q).2.2 t, ← map_pow] at q
  obtain ⟨u, mk⟩ := R.ex (σ ^ m)
  refine ⟨m, o, _, Submodule.subset_span ⟨u, _, a, ⟨_, linear_recurrence_iff_lem_16.1 (σ ^ m).2, mk⟩, artin_galois_eq_lem_8862 mk, q, rfl⟩, ?_⟩
  rw [← CoreArithmeticNs2568.CombinatoricsGraphNs184.matrix_sum_eq_lem_132]
  exact ⟨artin_galois_mem_lem_616 _ ((g2 _ _ q).1.ge (Algebra.self_mem_adjoin_singleton _ _)), artin_galois_mem_lem_616 _ ((g2 _ _ q).1.le (Algebra.self_mem_adjoin_singleton _ _))⟩
end
theorem small (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) {n p N N' j : ℕ} {θ : CoreArithmeticNs1920 n ℚ} {Q : CoreArithmeticNs1920 n ℝ} (hp : p.Prime) (q : Q.PosDef) (i : (submoduleMatrixMatrixDef_2 θ)ᵀ * Q * submoduleMatrixMatrixDef_2 θ = Q)
    (sep : (minpoly ℚ θ).Separable) (d : CoreArithmeticNs3878 (N * p ^ j) θ) (o : 0 < N') (z : IsIntegral ℤ ((N' : ℚ) • θ)) : ∃ (b : ℕ) (s : Set ℂ), 0 < b ∧
      (b : ℝ) ≤ (2 * (N * N')) ^ n ^ 2 ∧ (∀ a ∈ s, IsAlgebraic ℚ a ∧ ArtinGaloisNs1938 b a) ∧ ∀ (l : ℕ) [Fact l.Prime] (P : CoreArithmeticNs226 l) (W : CoreArithmeticNs1920 n ℚ_[l]), l ≠ p →
        IsUnit W → ArtinGaloisNs2372 1 W → ArtinGaloisNs2372 1 W⁻¹ → ∃ (T : CoreArithmeticNs1920 n ℂ) (e : Fin n → CoreArithmeticNs1920 n ℂ), PolynomialRingsNs64 T ∧ CompleteOrthogonalIdempotents e ∧ (∀ χ, IsMatrixMemPred10 P.O ((b : ℂ) • e χ)) ∧
          (∀ χ i j, e χ i j ∈ Subfield.closure (Set.range P.j ∪ s)) ∧ (∀ M ∈ adjoin ℂ {T}, M ∈ Submodule.span ℂ (Set.range e)) ∧
          ∀ A ∈ adjoin ℂ {polynomial_rings_eq_of_matrix_lem_166 θ}, ∀ B, SemiconjBy (W.map P.j) A B → B ∈ adjoin ℂ {T} := by
  have MatrixLinearNs996 : 0 < N * N' := mul_pos (Nat.pos_of_mul_pos_right d.1) o
  have c0 : ((N * N' : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 MatrixLinearNs996.ne'
  obtain ⟨s, s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180⟩ := spec (A := ((N * N' : ℕ) : ℚ) • θ) (by rw [Nat.cast_mul, mul_smul, Nat.cast_smul_eq_nsmul]; exact z.nsmul N)
  have t0 : (((N * N' : ℕ) : ℚ) • θ).map (Rat.castHom ℂ) = ((N * N' : ℕ) : ℂ) • polynomial_rings_eq_of_matrix_lem_166 θ := Matrix.ext fun _ _ => by simp [polynomial_rings_eq_of_matrix_lem_166]
  rw [t0] at s2
  have dg : PolynomialRingsNs64 (((N * N' : ℕ) : ℂ) • polynomial_rings_eq_of_matrix_lem_166 θ) := (linear_recurrence_exists_of_separable_lem ((sep.map (f := Rat.castHom ℂ)).of_dvd (minpoly.dvd ℂ (polynomial_rings_eq_of_matrix_lem_166 θ)
    ((poly_eq_lem_54 (Rat.castHom ℂ) θ _).symm.trans (by rw [minpoly.aeval]; simp))))).convexMeasureDef_16 (Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton _ _) _)
  obtain ⟨b, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := matrix_linear_eq_lem_10600 (Q := N * N') (fun _ => LT.A.artin_galois_eq_lem_2448 a2) witt_subspace_eq_lem_2272 (by exact_mod_cast MatrixLinearNs996) (fun a m => ⟨witt_subspace_eq_lem_3180 a m, by
    obtain ⟨v, o, e⟩ := combinatorics_graph_iff_lem_154.1 ((s2 a).1 m)
    have := prime_spectrum_ideal_norm_ideal_le_lem_2 q i (μ := ((N * N' : ℕ) : ℂ)⁻¹ * a) o (by
      rw [mul_smul, ← e, smul_mulVec, inv_smul_smul₀ c0]
      exact congrArg (· *ᵥ v) (Matrix.ext fun _ _ => Complex.ofReal_ratCast _))
    rw [norm_mul, norm_inv, inv_mul_eq_one₀ (norm_ne_zero_iff.2 c0)] at this
    simp [← this]⟩) s1
  refine ⟨b, s, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, fun a m => ⟨(witt_subspace_eq_lem_3180 a m).tower_top.isAlgebraic, fun r O σ r1 r2 matrix_linear_le_lem_238 matrix_linear_le_lem_1950 => (polynomial_rings_eq_lem_4406 a m).elim fun c h =>
    polynomial_rings_eq_zero_of_inj_lem_4 witt_subspace_eq_lem_3180 m (witt_subspace_eq_lem_2272 σ a m) h.1 h.2 O r1 r2 matrix_linear_le_lem_238 (matrix_linear_le_lem_1950 a (poly_eq_zero_lem_8 O (witt_subspace_eq_lem_3180 a m)) (witt_subspace_eq_lem_3180 a m).tower_top.isAlgebraic)⟩, fun l _ P W lp u w w' => ?_⟩
  have sc : SemiconjBy (W.map P.j) (((N * N' : ℕ) : ℂ) • polynomial_rings_eq_of_matrix_lem_166 θ) ((W * core_arithmetic_eq_lem_218 (((N * N' : ℕ) : ℚ) • θ) * W⁻¹).map P.j) := by
    rw [← t0, SemiconjBy, ← Matrix.map_mul, nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 u), Matrix.map_mul, matrix_le_of_prime_lem]
    rfl
  have norm_iff_lem_82 : ArtinGaloisNs2372 1 (W * core_arithmetic_eq_lem_218 (((N * N' : ℕ) : ℚ) • θ) * W⁻¹) := by
    obtain ⟨A, -, e, -⟩ := d.2.2
    have p0 : (p : ℚ) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero)
    have : ((N * N' : ℕ) : ℚ) • θ = ((N' : ℚ) / p ^ j) • matrixMatrixDef_106 A := by
      rw [e, smul_smul]; congr 1; push_cast; field_simp
    rw [this]
    exact CoreArithmeticNs2568.CombinatoricsGraphNs184.matrix_eq_lem_2668 ((MatrixLinearNs2280.mul (v := polynomialRingsDef_1212 l) w (CoreArithmeticNs2568.CombinatoricsGraphNs184.matrix_eq_lem_2668 (CoreArithmeticNs2568.CombinatoricsGraphNs184.core_arithmetic_eq_of_matrix_lem_736 (l := l) ((N' : ℚ) / p ^ j) A) (s := 1) (by
      push_cast
      rw [norm_div, norm_pow, Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes Fact.out hp).2 lp), one_pow, div_one]
      exact IsUltrametricDist.norm_natCast_le_one _ _)) one_pos.le one_pos.le).mul w' (by positivity) one_pos.le) (by simp)
  generalize W * core_arithmetic_eq_lem_218 (((N * N' : ℕ) : ℚ) • θ) * W⁻¹ = T at sc norm_iff_lem_82
  replace u : IsUnit (W.map P.j) := u.map P.j.mapMatrix
  have cr : ∀ f : Polynomial ℂ, (∀ a ∈ s, f.eval a = 0) → Polynomial.aeval (T.map P.j) f = 0 := fun f h => u.mul_left_eq_zero.1 (by
    rw [← (poly_matrix_ncard_le_lem sc f).eq, dg.ext (M := Polynomial.aeval _ f) (N := 0) fun μ v e => ?_, mul_zero]
    obtain rfl | o := eq_or_ne v 0
    · rw [mulVec_zero, mulVec_zero]
    · exact (mvpoly_poly_supp_le_lem_98 _ f μ v e).trans (by simp [h μ ((s2 μ).2 (combinatorics_graph_iff_lem_154.2 ⟨v, o, e⟩))]))
  obtain ⟨e, e1, e2, matrix_linear_eq_lem_9940⟩ := proj _ cr s1
  refine ⟨_, e, linear_recurrence_exists_of_separable_lem (separable_prop_of_matrix_inj_lem (t := s) Function.injective_id (cr _ fun a m => by
    rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero m (by simp))), e1, matrix_linear_eq_lem_9940 P.O.toSubring b (fun a m => ⟨poly_eq_zero_lem_8 _ (witt_subspace_eq_lem_3180 a m),
      (polynomial_rings_eq_lem_4406 a m).imp fun _ h => ⟨poly_eq_zero_lem_8 _ h.1, h.2⟩⟩) fun r t => (P.int _).2 (norm_iff_lem_82 r t), fun χ => one_smul ℂ (e χ) ▸ matrix_linear_eq_lem_9940 (Subfield.closure _).toSubring 1
      (fun a m => ⟨Subfield.subset_closure (.inr m), _, Subfield.inv_mem _ (prod_mem fun x k => sub_mem (Subfield.subset_closure (.inr m))
        (Subfield.subset_closure (.inr (Finset.mem_of_mem_erase k)))), (inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun x k =>
          sub_ne_zero.2 (Finset.ne_of_mem_erase k).symm)).symm⟩) (fun r t => Subfield.subset_closure (.inl ⟨_, rfl⟩)) χ, e2, fun A m B h => ?_⟩
  replace m := linear_recurrence_exists_lem_72 (inv_smul_smul₀ c0 (polynomial_rings_eq_of_matrix_lem_166 θ) ▸ Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton ℂ (((N * N' : ℕ) : ℂ) • polynomial_rings_eq_of_matrix_lem_166 θ)) _) m
  rw [Algebra.adjoin_singleton_eq_range_aeval] at m ⊢
  obtain ⟨f, rfl⟩ := m
  exact ⟨f, u.mul_right_cancel ((poly_matrix_ncard_le_lem sc f).eq.symm.trans h.eq)⟩
variable {S : WittSubspaceNs1120} (val_iff_lem_160 : MvpolyPolyMatrixStruct6) (ne : IsMvpolyPolyMatrixIffPred2) (mvpoly_poly_eq_lem_1152 : IsAbelianHeightsExistsPred2)
include val_iff_lem_160 ne mvpoly_poly_eq_lem_1152
theorem core_arithmetic_prop_lem_2390 (D : PolynomialRingsNs280) (l : ℕ) [Fact l.Prime] : ∃ c : ℕ, ∀ {C : D.LinearRecurrenceNs6} {k y} (R : ArtinGaloisNs2828 C k y) (i : ℚ_[l] →+* ℂ) (G : Subgroup (IsPolynomialRingsEqPred380 k)),
    G ≤ K R (l ^ 2) → G.index ≠ 0 → ∃ g₁ ∈ G, ∃ N ≤ G, ∃ j, (∀ x ∈ N, g₁ * x * g₁⁻¹ ∈ N) ∧ N.index ≤ c * G.index ∧ G ⊓ K R (l ^ j) ≤ N ∧
      ∀ g ∈ N, ∀ τ ∈ K R (l ^ 2), ev R i τ ≤ ev R i (g₁ * g) := by
  obtain ⟨d, q⟩ := linear_recurrence_ne_zero_of_mvpoly_poly_lem (n := D.n) ne 1
  simp only [one_mul, sub_self, add_zero] at q
  refine (val_iff_lem_160 (Fin D.n) l d 1).imp fun c h C k y R i G p primeDef_258 => ?_
  obtain ⟨τ, u, v⟩ := linear_recurrence_exists_lem_104 (S := K R (l ^ 2)) (ev R i) (fun _ => poly_card_ncard_le_lem _) ⟨1, one_mem _⟩
  obtain ⟨m, o, -, w⟩ := Subgroup.exists_pow_mem_of_index_ne_zero primeDef_258 τ
  obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := q ((R.ϱ l (τ ^ m)).map i)
  obtain ⟨g₁, -, N, e, a2, -, -, polynomial_rings_le_lem_1056, e0, polynomial_rings_exists_lem_148, a7⟩ := h G ((R.ϱ l).comp G.subtype) i (fun _ => Q) ⊤ 1 (fun g => prime_norm_iff_lem_2 (p g.2)) inferInstance
    (by simp) fun _ => ⟨witt_subspace_eq_lem_336, ⟨_, w⟩, core_arithmetic_exists_lem_182⟩
  obtain ⟨j, z⟩ := exists_pow_lt_of_lt_one e0 (Padic.norm_p_lt_one (p := l))
  refine ⟨g₁, g₁.2, N.map G.subtype, Subgroup.map_subtype_le N, j, ?_, ?_,
    fun x b => ⟨⟨x, b.1⟩, polynomial_rings_exists_lem_148 _ trivial fun u v => (prime_norm_iff_lem_2 b.2 u v).trans_lt z, rfl⟩, ?_⟩
  · rintro _ ⟨x, b, rfl⟩; exact ⟨_, a2.1 x b g₁, rfl⟩
  · rw [Subgroup.index_map_subtype]
    exact Nat.mul_le_mul_right _ (Subgroup.relIndex_top_right N ▸ polynomial_rings_le_lem_1056)
  · rintro _ ⟨x, b, rfl⟩ τ' t
    exact ((v τ' t).trans (artin_galois_prop_lem_222 i mvpoly_poly_eq_lem_1152 u o).ge).trans (matrix_linear_ne_zero_lem_334 ((R.ϱ l (g₁ * x)).map i) (one_mul g₁ ▸ a7 x b 0))
variable (mvpoly_poly_deriv_eq_lem_24 : PolynomialRingsMapsNs → FinrankSubmoduleStruct2) (h_step_hyp_24102 : IsDiscrFinrankEqPred) (core_arithmetic_le_lem_4662 : IsPrimeExistsPred94) (x : Ext S)
include mvpoly_poly_deriv_eq_lem_24 h_step_hyp_24102 core_arithmetic_le_lem_4662 x
theorem matrix_linear_le_of_prime_lem_20 {D U₀ y k η m} (s : Top.ArtinGaloisNs1640 D U₀) (hy : y ∈ matrixLinearDef_666 U₀) (R : ArtinGaloisNs2828 (S.C D) k y) (i : ℚ_[3] →+* ℂ) (hi : (S.C D).ArtinGaloisNs846 k y)
    (hh : (S.C D).PolynomialRingsNs56 k y η) (top : ∀ τ ∈ K R (3 ^ 2), ev R i τ ≤ m) (l : ℕ) [Fact l.Prime] (κ : ℚ_[l] →+* ℂ) :
    ∀ τ ∈ K R (l ^ 2), ev R κ τ ≤ m := fun τ hτ => by
  obtain ⟨r₀, _, r2, matrix_linear_mem_of_mvpoly_poly_lem_134⟩ := x.abs_exists_lem_148.1 D U₀ s
  obtain ⟨c, c', ζ, c0, az, abs_exists_lem_148⟩ := x.abs_exists_lem_148.2.1 D (artin_galois_lt_lem_848 s) r₀ r2
  obtain ⟨_, tac_step_4⟩ := x.ar.2.2.2.1 D
  obtain ⟨r, abelianHeightsDef_526, -, tac_step_4⟩ := tac_step_4 y k η hi hh
  obtain ⟨_, st⟩ := core_arithmetic_prop_lem_2390 val_iff_lem_160 ne mvpoly_poly_eq_lem_1152 D l
  obtain ⟨_, pl⟩ := norm_iff_lem (mvpoly_poly_deriv_eq_lem_24 x.ar.2.1) h_step_hyp_24102
  have := hi.2.1
  have convexMeasureDef_642 := (Fact.out : l.Prime).pos
  have o : CoreArithmeticNs112 (K R (l ^ 2 * (3 ^ 2 * r₀)) ⊓ (IsPolynomialRingsEqPred380 (IntermediateField.adjoin ℚ {ζ})).subgroupOf (IsPolynomialRingsEqPred380 k)) := (linear_recurrence_eq_lem_664 R (by positivity)).convex_measure_prop_lem_8
    ⟨_, IntermediateField.adjoin.finiteDimensional az.isIntegral, fun _ a => a⟩
  obtain ⟨g₁, a1, N, a2, j, a3, -, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := st R κ _ (inf_le_left.trans (core_arithmetic_ne_lem_180 (dvd_mul_right _ _))) (o.IsArtinGaloisLtPred2 h_step_hyp_24102)
  obtain ⟨k', _, o'⟩ := (o.convex_measure_prop_lem_8 (linear_recurrence_eq_lem_664 R (pow_pos convexMeasureDef_642 j))).mono polynomial_rings_le_lem_1128
  obtain ⟨r', r1, u⟩ := linear_recurrence_exists_lem_24 h_step_hyp_24102 (k ⊔ k')
  replace u := linear_recurrence_exists_lem_56 u (dvd_mul_right r' (r * (c' + l + 3).factorial))
  obtain ⟨p, w, g, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, -⟩ := pl k N g₁ _ a3 (by positivity) ⟨k', inferInstance, o'⟩
    (fun q O σ a b c d => linear_recurrence_le_lem_58 le_sup_left (u q O σ a b c d)) fun q O σ a b c d => o' σ (linear_recurrence_le_lem_58 le_sup_right (u q O σ a b c d))
  have core_arithmetic_ne_zero_lem_70 := artin_galois_lt_lem_104 w polynomial_rings_eq_lem_3516 ((dvd_mul_left _ _).mul_left _)
  obtain ⟨m1, log_sum_prod_exists_lem⟩ := mul_mem a1 (a2 mvpoly_poly_eq_lem_1986)
  obtain ⟨γ, mk⟩ := R.ex (g₁ * g)
  obtain ⟨E, f, z, ω, 𝔱, δ₀, δ, abs_exists_lem_148, -⟩ := abs_exists_lem_148 p w y γ polynomial_rings_eq_lem_4406 (matrix_linear_mem_of_mvpoly_poly_lem_134 y hi.1 hy) ((prime_iff_lem_24 (by omega) mk).1 (core_arithmetic_ne_lem_180 ((dvd_mul_left _ _).mul_left _) m1))
    (by omega) (polynomial_rings_exists_lem_690 ▸ linear_recurrence_iff_lem_16.1 log_sum_prod_exists_lem _ (IntermediateField.mem_adjoin_simple_self ℚ ζ))
    (tac_step_4 p w (mt (fun d => (d.mul_right _).mul_left _) polynomial_rings_eq_lem_3516) (polynomial_rings_exists_lem_690 ▸ linear_recurrence_iff_lem_16.1 (g₁ * g).2)) (polynomial_rings_exists_lem_690 ▸ mk)
  have t := core_arithmetic_le_lem_4662 D _ k y R _ p w r₀ γ c E f z ω 𝔱 δ₀ δ (by omega) mk abs_exists_lem_148
  obtain ⟨W, -, abelianHeightsDef_260, -, complexAnalyticDef_128, -⟩ := t l (by omega)
  obtain ⟨W', -, complexAnalyticDef_66, -, mvpolyPolyDef_388, -⟩ := t 3 (by omega)
  refine (polynomial_rings_le_lem_1056 g mvpoly_poly_eq_lem_1986 τ hτ).trans ?_
  rw [← artin_galois_prop_lem_222 κ mvpoly_poly_eq_lem_1152 (core_arithmetic_ne_lem_180 (dvd_mul_right _ _) m1) (mul_pos (mul_pos c0 abs_exists_lem_148.frob.1) one_pos), core_arithmetic_eq_lem_12858 _ abelianHeightsDef_260 complexAnalyticDef_128, ← core_arithmetic_eq_lem_12858 i complexAnalyticDef_66 mvpolyPolyDef_388]
  exact top _ (pow_mem (core_arithmetic_ne_lem_180 (R := R) ((dvd_mul_right _ _).mul_left _) m1) _)
omit val_iff_lem_160 ne mvpoly_poly_eq_lem_1152 mvpoly_poly_deriv_eq_lem_24 h_step_hyp_24102 core_arithmetic_le_lem_4662 x in
theorem polynomial_rings_le_lem_468 (I K a b b' c c' n : ℕ) : ∃ e : ℕ, ∀ X J d s t t' u p N N' B : ℝ, 2 ≤ X → 0 ≤ J → 0 ≤ d → 0 ≤ s + (t + (t' + u)) → 0 ≤ p →
    0 ≤ N → 0 ≤ N' → 0 ≤ B → J ≤ I → d ≤ X ^ 1 → s ≤ X ^ a → t ≤ X ^ b → t' ≤ X ^ b' → u ≤ K → p ≤ (J * d + (s + (t + (t' + u))) + 1 + 2) ^ c →
    N ≤ p ^ c' → N' ≤ p ^ c' → B ≤ (2 * (N * N')) ^ n → p * B ≤ X ^ e :=
  ⟨_, fun X _ _ _ _ _ _ _ _ _ _ x _ _ _ _ _ _ _ J d s t t' u p N N' B =>
    have x' := x.trans_eq (pow_one X).symm
    have p := p.trans (card_ne_zero_lem_44 (abs_le_lem_986 x (abs_le_lem_986 x (abs_le_lem_986 x (linear_recurrence_le_lem_46 x (J.trans (linear_recurrence_le_lem_88 x I)) d) (abs_le_lem_986 x s (abs_le_lem_986 x t (abs_le_lem_986 x t' (u.trans (linear_recurrence_le_lem_88 x K))))))
      (one_le_two.trans x')) x') c)
    linear_recurrence_le_lem_46 x p (B.trans (card_ne_zero_lem_44 (linear_recurrence_le_lem_46 x x' (linear_recurrence_le_lem_46 x (N.trans (card_ne_zero_lem_44 p c')) (N'.trans (card_ne_zero_lem_44 p c')))) n))⟩
theorem tor (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) (log : PolynomialRingsNs606.IsPolynomialRingsEqPred1598) (h_step_hyp_59162 : IsSubmoduleSumIffPred4) (ideal_mem_of_mvpoly_poly_lem_26 : IsSeparableExistsPred12) (mk : IsPrimeEqPred10) (matrixLinearDef_900 : IsPolynomialRingsEqPred1598) (norm_lt_of_prime_lem : IsValIffPred16) (mvpoly_poly_ideal_mem_lem_34 : IsCompactCardNormExistsPred) (matrix_linear_prop_lem_1268 : IsMatrixLinearLePred12 S)
    (gen : PolynomialRingsNs1888 S) : IsFinrankNcardAbsLePred8 S := fun D U₀ s => by
  obtain ⟨r₀, _, r2, matrix_linear_mem_of_mvpoly_poly_lem_134⟩ := x.abs_exists_lem_148.1 D U₀ s
  obtain ⟨c, c', ζ, c0, az, abs_exists_lem_148⟩ := x.abs_exists_lem_148.2.1 D (artin_galois_lt_lem_848 s) r₀ r2
  obtain ⟨c₀, polynomial_rings_eq_lem⟩ := x.ar.2.2.1 D
  obtain ⟨c₁, tac_step_4⟩ := x.ar.2.2.2.1 D
  obtain ⟨_, id⟩ := ideal_mem_of_mvpoly_poly_lem_26 D
  obtain ⟨_, mvpoly_poly_ideal_mem_lem_34⟩ := mvpoly_poly_ideal_mem_lem_34 D
  obtain ⟨a, st⟩ := core_arithmetic_prop_lem_2390 val_iff_lem_160 ne mvpoly_poly_eq_lem_1152 D 3
  obtain ⟨b, core_arithmetic_eq_lem_13686⟩ := matrix_linear_ne_zero_lem_412 x.abs_exists_lem_148.2.2.2.2.2 (artin_galois_lt_lem_848 s)
  obtain ⟨cp, pl⟩ := finrank_log_exists_lem (mvpoly_poly_deriv_eq_lem_24 x.ar.2.1) h_step_hyp_24102
  obtain ⟨i⟩ := (norm_lt_of_prime_lem 3).1
  have matrixMatrixDef_208 := IntermediateField.mem_adjoin_simple_self ℚ ζ
  have := IntermediateField.adjoin.finiteDimensional az.isIntegral
  generalize IntermediateField.adjoin ℚ {ζ} = F at *
  have := sum_exists_of_lin_indep_lem F
  obtain ⟨r', r1, u'⟩ := linear_recurrence_exists_lem_24 h_step_hyp_24102 F
  have M0 : 0 < 3 ^ 2 * r₀ := by positivity
  refine (polynomial_rings_le_lem_468 (a * ((3 ^ 2 * r₀) ^ D.n ^ 2 * finrank ℚ F)) (r' * (c' + 3).factorial) c₀ (3 ^ 2 * r₀ * b) (3 ^ 2 * r₀ * c₁) cp c'
    (D.n ^ 2)).imp fun e h y hy k η hi' hh' p₀ => ?_
  obtain ⟨k₀, _, IsCoreArithmeticLePred110, hi, hh, IsHasSumEqPred⟩ := polynomial_rings_eq_lem y k η hi' hh'
  obtain ⟨R⟩ := mk D _ k₀ y hi
  have := hi'.2.1
  have val_fld_3528 := hh'.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := by positivity
  have d1 : (finrank ℚ k₀ : ℝ) ≤ finrank ℚ k := by exact_mod_cast Submodule.finrank_mono (s := k₀.toSubmodule) (t := k.toSubmodule) IsCoreArithmeticLePred110
  generalize hX : finrank ℚ k + η + 2 = X at IsHasSumEqPred ⊢
  have core_arithmetic_le_lem_5742 : 2 ≤ X := by linarith
  have core_arithmetic_le_lem_5916 : finrank ℚ k₀ + finrank ℚ k * η + 2 ≤ X ^ (3 ^ 2 * r₀) :=
    le_trans (by rw [← hX]; nlinarith [mul_nonneg d0 val_fld_3528]) (pow_le_pow_right₀ (by linarith) (by omega : 2 ≤ _))
  obtain ⟨t, t0, t1, t2⟩ := core_arithmetic_eq_lem_13686 R _ _ hi hh M0 core_arithmetic_le_lem_5916 ((linear_recurrence_le_lem_88 core_arithmetic_le_lem_5742 _).trans (le_self_pow₀ (one_le_pow₀ (by linarith)) four_ne_zero))
  obtain ⟨r, abelianHeightsDef_526, matrix_linear_le_lem_238, tac_step_4⟩ := tac_step_4 y k₀ _ hi hh
  have o : CoreArithmeticNs112 (K R (3 ^ 2 * r₀) ⊓ (IsPolynomialRingsEqPred380 F).subgroupOf (IsPolynomialRingsEqPred380 k₀)) := (linear_recurrence_eq_lem_664 R M0).convex_measure_prop_lem_8 ⟨F, inferInstance, fun _ a => a⟩
  obtain ⟨g₁, a1, N, a2', j, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148⟩ := st R i.j _ (inf_le_left.trans (core_arithmetic_ne_lem_180 (dvd_mul_right _ _))) (o.IsArtinGaloisLtPred2 h_step_hyp_24102)
  have linear_recurrence_eq_lem_476 := Int.natAbs_pos.2 (NumberField.discr_ne_zero k₀)
  obtain ⟨p, w, g, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, core_arithmetic_le_lem_4402, polynomial_rings_exists_lem_690, val_fld_2500⟩ := pl k₀ N g₁ ((NumberField.discr k₀).natAbs * (t * (r * (r' * (c' + 3).factorial)))) p₀ a3
    (by positivity) ((o.convex_measure_prop_lem_8 (linear_recurrence_eq_lem_664 R (pow_pos three_pos j))).mono polynomial_rings_le_lem_1056) (linear_recurrence_exists_lem_56 (h_step_hyp_24102 k₀).2 (dvd_mul_right _ _)) fun q O σ a b c d =>
      have := t2 (j + 1) q O σ a (mt (fun f => (f.mul_right _).mul_left _) b) c d
      polynomial_rings_le_lem_1056 ⟨⟨core_arithmetic_ne_lem_180 (dvd_pow_self _ j.succ_ne_zero) this, u' q O σ a (mt (fun f => (((f.mul_right _).mul_left _).mul_left _).mul_left _) b) c d⟩,
        core_arithmetic_ne_lem_180 (pow_dvd_pow_of_dvd_of_le ((dvd_pow_self 3 two_ne_zero).mul_right r₀) j.le_succ) this⟩
  have core_arithmetic_ne_zero_lem_70 := artin_galois_lt_lem_104 w polynomial_rings_eq_lem_3516 ((((dvd_mul_left _ _).mul_left _).mul_left _).mul_left _)
  obtain ⟨m1, log_sum_prod_exists_lem⟩ := mul_mem a1 (a2' mvpoly_poly_eq_lem_1986)
  replace polynomial_rings_exists_lem_148 := polynomial_rings_exists_lem_148 g mvpoly_poly_eq_lem_1986
  generalize g₁ * g = σ at *
  obtain ⟨γ, mk⟩ := R.ex σ
  obtain ⟨E, f, z, ω, 𝔱, δ₀, δ, abs_exists_lem_148, -, ce, -⟩ := abs_exists_lem_148 p w y γ polynomial_rings_eq_lem_4406 (matrix_linear_mem_of_mvpoly_poly_lem_134 y hi.1 hy) ((prime_iff_lem_24 (by omega) mk).1 (core_arithmetic_ne_lem_180 (dvd_mul_left _ _) m1))
    (by omega) (polynomial_rings_exists_lem_690 ▸ linear_recurrence_iff_lem_16.1 log_sum_prod_exists_lem _ matrixMatrixDef_208) (tac_step_4 p w (mt (fun d => ((d.mul_right _).mul_left _).mul_left _) polynomial_rings_eq_lem_3516) (polynomial_rings_exists_lem_690 ▸ linear_recurrence_iff_lem_16.1 σ.2)) (polynomial_rings_exists_lem_690 ▸ mk)
  obtain ⟨θ, e1, e2, matrix_linear_eq_lem_9940, ⟨n, n1, j', polynomial_rings_not_lem_24⟩, n', convexMeasureDef_106, polynomial_rings_le_lem_1608, polynomial_rings_le_lem_1756⟩ := ce x.ar.1
  obtain ⟨linear_recurrence_eq_lem_96, -, g1, g2, ⟨_, -, coreArithmeticDef_2204⟩, -⟩ := abs_exists_lem_148.frob
  have abelianHeightsDef_16 : submoduleMatrixMatrixDef_2 δ *ᵥ z = z := submodule_iff_lem_198 (W := (submoduleMatrixMatrixDef_2 δ).mulVecLin.eqLocus .id).2 (fun a h => (matrix_eq_lem_1592 δ a).trans (congrArg matrix_linear_prop_of_prime_lem_26 (g2 a h))) abs_exists_lem_148.tor.1.2.2
  have cm : Commute (ad D.L ℝ z) (submoduleMatrixMatrixDef_2 θ) := Algebra.commute_of_mem_adjoin_singleton_of_commute
    (artin_galois_mem_lem_616 (Rat.castHom ℝ) e1) ((CoreArithmeticNs2568.CombinatoricsGraphNs184.artin_galois_eq_lem_9362 (Rat.castHom ℝ) g1.1 z).trans (congrArg (ad D.L ℝ · * _) abelianHeightsDef_16)).symm
  obtain ⟨sep, -⟩ := id z abs_exists_lem_148.tor.1.1 θ n n' (p ^ j') matrix_linear_eq_lem_9940.1 cm.eq.symm
    (fun ω h => (Algebra.commute_of_mem_adjoin_singleton_of_commute e1 ((h_step_hyp_59162 D).1 𝔱 δ (Submodule.ext fun b =>
      matrix_linear_iff_lem_1120.trans (abs_exists_lem_148.tor.2.1 b).symm) ⟨(isUnit_iff_isUnit_det _).2 coreArithmeticDef_2204.2.1.isUnit, g1.1⟩ g2 ω h).symm).eq.symm) polynomial_rings_not_lem_24 polynomial_rings_le_lem_1608 polynomial_rings_le_lem_1756
  obtain ⟨β, 𝒮, h_ne_zero_hyp_1158, h_le_hyp_11092, h_le_hyp_1686, h_card_le_hyp_254⟩ := small a2 w.hp.1 (matrix_linear_mem_lem_2604 abs_exists_lem_148.tor.1.1).2 (by
    rw [mul_neg, neg_mul, ← mul_assoc, mul_assoc _ _ (submoduleMatrixMatrixDef_2 θ), ((Commute.one_left _).add_left ((cm.pow_left 2).smul_left 2)).eq, ← mul_assoc]
    exact congrArg (-(· * _)) ((CoreArithmeticNs2568.CombinatoricsGraphNs184.artin_galois_eq_lem_9362 (Rat.castHom ℝ) matrix_linear_eq_lem_9940.1).matrix_linear_mem_lem_2370 (mul_nonsing_inv _
      ((Rat.castHom ℝ).map_det θ ▸ polynomial_rings_not_lem_24.2.1.isUnit.map _)))) sep polynomial_rings_not_lem_24 polynomial_rings_le_lem_1608 polynomial_rings_le_lem_1756
  refine ⟨p, β, 𝒮, w.hp.1, core_arithmetic_le_lem_4402, h_ne_zero_hyp_1158, ?_, h_le_hyp_1686, fun l _ P lp => ?_⟩
  · rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at val_fld_2500
    refine h X _ _ _ _ _ _ _ _ _ _ core_arithmetic_le_lem_5742 (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) ?_ (by linarith) (by rwa [Nat.cast_natAbs, Int.cast_abs]) (pow_mul X _ b ▸ t1) (matrix_linear_le_lem_238.trans (card_ne_zero_lem_44 core_arithmetic_le_lem_5916 c₁))
      (Real.log_le_self (by positivity)) val_fld_2500 (by exact_mod_cast n1) (by exact_mod_cast convexMeasureDef_106) h_le_hyp_11092
    exact_mod_cast polynomial_rings_le_lem_1128.trans (Nat.mul_le_mul_left _ (Subgroup.index_inf_le.trans (Nat.mul_le_mul (linear_recurrence_ne_zero_lem_38 R M0).2 (by
      have := (Subgroup.relIndex_top_right _).trans (h_step_hyp_24102 F).1
      exact this ▸ Subgroup.relIndex_le_of_le_right le_top (this ▸ finrank_pos.ne')))))
  have t := core_arithmetic_le_lem_4662 D _ k₀ y R _ p w r₀ γ c E f z ω 𝔱 δ₀ δ (by omega) mk abs_exists_lem_148
  obtain ⟨W, -, abelianHeightsDef_260, -, complexAnalyticDef_128, -⟩ := t l lp
  obtain ⟨W', -, complexAnalyticDef_66, -, mvpolyPolyDef_388, -⟩ := t 3 (by omega)
  obtain ⟨T, ε, v1, v2, v3, matrix_linear_le_lem_1238, primeSpectrumIdealPrimeDef_4, v6⟩ := h_card_le_hyp_254 l P W lp abelianHeightsDef_260.1.1 abelianHeightsDef_260.2.1 abelianHeightsDef_260.2.2
  obtain ⟨m, o, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (linear_recurrence_ne_zero_lem_38 R (pow_pos (Fact.out : l.Prime).pos 2)).1 (σ ^ (c * f))
  obtain ⟨m', o', A, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := matrix_linear_exists_lem_930 matrixLinearDef_900 P log h
  rw [← pow_mul, ← pow_mul] at core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334
  replace core_arithmetic_exists_lem_182 := linear_recurrence_exists_lem_72 (v6 _ (pow_mem (artin_galois_mem_lem_616 (Rat.castHom ℂ) e2) _) _ (core_arithmetic_eq_lem_10570 P.j complexAnalyticDef_128 (m * m'))) core_arithmetic_exists_lem_182
  have IsMatrixLinearLePred76 := submodule_le_lem_182 matrixLinearDef_900 P (matrix_linear_le_of_prime_lem_20 val_iff_lem_160 ne mvpoly_poly_eq_lem_1152 mvpoly_poly_deriv_eq_lem_24 h_step_hyp_24102 core_arithmetic_le_lem_4662 x s hy R i.j hi hh polynomial_rings_exists_lem_148 l P.j)
  rw [← artin_galois_prop_lem_222 i.j mvpoly_poly_eq_lem_1152 (core_arithmetic_ne_lem_180 (dvd_mul_right _ _) m1) (mul_pos (mul_pos c0 linear_recurrence_eq_lem_96) (mul_pos o o')), core_arithmetic_eq_lem_12858 _ complexAnalyticDef_66 mvpolyPolyDef_388, ← core_arithmetic_eq_lem_12858 P.j abelianHeightsDef_260 complexAnalyticDef_128] at IsMatrixLinearLePred76
  rw [← (matrix_linear_prop_lem_1268 D y k₀ l P hi).2.2 k IsCoreArithmeticLePred110 inferInstance] at witt_subspace_eq_lem_336 IsMatrixLinearLePred76
  obtain ⟨⟨𝔢, U, de⟩, s1, s2, -⟩ := mvpoly_poly_ideal_mem_lem_34 y hi.1
  obtain ⟨hu, artin_galois_le_lem_2234, -⟩ := matrix_linear_prop_lem_1268 D y k l P hi'
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, -⟩ := gen D y k l P hi' U 𝔢 de
  obtain ⟨val_fld_846, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := matrix_linear_exists_of_submodule_ncard_lem hu artin_galois_le_lem_2234 rfl linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 s1 s2 witt_subspace_eq_lem_336 (v1.convexMeasureDef_16 core_arithmetic_exists_lem_182) fun b q => (IsMatrixLinearLePred76 b q).trans (ncard_le_of_matrix_lem_2 matrix_linear_ne_zero_lem_334)
  exact ⟨ε, ⟨v2, v3, val_fld_846, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, fun s q => primeSpectrumIdealPrimeDef_4 _ (linear_recurrence_exists_lem_72 core_arithmetic_exists_lem_182 (matrix_linear_mem_lem_616 s q))⟩, matrix_linear_le_lem_1238⟩
theorem matrix_linear_prop_lem_536 (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) (log : PolynomialRingsNs606.IsPolynomialRingsEqPred1598) (h_step_hyp_59162 : IsSubmoduleSumIffPred4) (ideal_mem_of_mvpoly_poly_lem_26 : IsSeparableExistsPred12) (mk : IsPrimeEqPred10) (w : IsSubmoduleEqPred) (r : IsSubmoduleDerivAbsExistsPred) (fx : FinrankStruct108) (matrixLinearDef_900 : IsPolynomialRingsEqPred1598) (pr : IsDiffCardNormEqZeroPred)
    (lc : TensorLiouvilleNs18) (pl : IsValIffPred16) (mvpoly_poly_ideal_mem_lem_34 : IsCompactCardNormExistsPred) (re : MatrixLinearNs986) (sp : IsSubmoduleAbsProdEventuallyPred) (polynomial_rings_eq_lem_3886 : IsZetaLseriesExistsPred) (core_arithmetic_eq_lem_19620 : MatrixLinearNs806.IsMatrixLinearEqPred1416) (val_lt_lem_128 : IsFinrankExistsPred106) (matrixLinearDef_580 : IsZetaLseriesExistsPred2) (t1 : IsMatrixLinearEqPred1402) (en : Top.IsArtinGaloisExistsPred26)
    (s0 : MatrixLinearNs806.IsMatrixLinearExistsPred538) (abelianHeightsDef_526 : IsMatrixLinearEqPred140 S) (rk : PolynomialRingsNs606.IsPrimeMemPred6 S) (sum_eq_lem_1098 : E.artinGaloisDef_1054 S) (a : IsMatrixLinearEqPred1776 S) (b : IsMatrixLinearEqPred54 S) (g : IsCoreArithmeticEqPred112 S) (f : IsMatrixLinearEqPred438 S) (c : IsLinearRecurrenceEqPred48 S)
    (l : IsCoreArithmeticEqPred1776 S) (e : IsArtinGaloisEqPred1950 S) : Top.IsArtinGaloisEqPred986 S :=
  have a := a w pr polynomial_rings_eq_lem_3886 core_arithmetic_eq_lem_19620
  have b := b matrixLinearDef_900 val_lt_lem_128 matrixLinearDef_580 t1 core_arithmetic_eq_lem_19620 en abelianHeightsDef_526
  have g := g w r fx matrixLinearDef_900 pl mvpoly_poly_ideal_mem_lem_34 re sp polynomial_rings_eq_lem_3886 s0 x.abs_exists_lem_148.2.2.2.1 rk a b
  have t := tor val_iff_lem_160 ne mvpoly_poly_eq_lem_1152 mvpoly_poly_deriv_eq_lem_24 h_step_hyp_24102 core_arithmetic_le_lem_4662 x a2 log h_step_hyp_59162 ideal_mem_of_mvpoly_poly_lem_26 mk matrixLinearDef_900 pl mvpoly_poly_ideal_mem_lem_34 b g
  e mvpoly_poly_ideal_mem_lem_34 sum_eq_lem_1098 (c pl mvpoly_poly_ideal_mem_lem_34 t) (l pl mvpoly_poly_ideal_mem_lem_34 re sp lc core_arithmetic_eq_lem_19620 sum_eq_lem_1098 a g t (f w pl g t))

end PureShimura.BinaryPolynomial.SchemesCurvesNs116
