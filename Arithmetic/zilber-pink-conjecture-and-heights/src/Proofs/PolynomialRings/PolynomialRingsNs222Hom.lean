import Proofs.PolynomialRings.PolynomialRingsNs222CoreArithmeticNs1118
import Proofs.PolynomialRings.MPolynomialRingsEqPart3
import Proofs.PolynomialRings.MMatrixLinearNs814
import Proofs.ArtinGalois.PolynomialRingsNs842ArtinGaloisEq
import Proofs.CombinatoricsGraph.PureShimuraBoundsPolynomialRingsEq
import Proofs.MatrixLinear.CoreArithmeticNs966MatrixLinearMatrix

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimuraBounds.M.PolynomialRingsNs222
open PureShimura PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.ArtinGaloisNs1350.constantZero PureShimura.PolynomialRingsNs2190 PureShimura.SchemesCurvesNs MvPolynomial Set Function Matrix PolynomialRingsNs274
open Algebra (adjoin subset_adjoin adjoin_le)
open Fintype (card)
variable {T : CombinatoricsGraphNs618} (m : T.MatrixLinearNs1644) {V : ValuationSubring ℂ} {K : IntermediateField ℚ ℂ} {B b : ℕ}

theorem hom (t : Finset (m.κ →₀ ℕ)) (c : (m.κ →₀ ℕ) → AlgebraicNumbers) (n : ℕ) (h : ∑ d ∈ t, c d • d.prod (fun i n => m.z i ^ n) = 0) :
    ∑ d ∈ t with d.degree = n, c d • d.prod (fun i n => m.z i ^ n) = 0 := by
  have g : ∀ d : m.κ →₀ ℕ, T.PolynomialRingsNs64 d.degree (d.prod fun i n => m.z i ^ n) := fun d s x => by
    have : ∀ i, T.ev (s • x) (m.z i) = s.1 ^ 1 * T.ev x (m.z i) := fun i => m.matrix_linear_mem_lem_1776 i s x
    simp only [Finsupp.prod, map_prod, map_pow, this, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, pow_one]
    rfl
  have := congrArg (fun f => (T.artinGaloisDef_1432 f).coeff n) h
  simp only [map_sum, map_smul, fun d => artin_galois_eq_lem_9866 (g d), Polynomial.finsetSum_coeff, Polynomial.coeff_smul,
    Polynomial.coeff_monomial, map_zero, Polynomial.coeff_zero, smul_ite, smul_zero] at this
  rwa [Finset.sum_filter]
theorem polynomialRingsDef_528 : IsField (CoreArithmeticNs2670 ⊤ K) := ⟨exists_pair_ne _, mul_comm, fun {b} n => ⟨⟨b.1⁻¹, trivial, K.inv_mem b.2.2⟩,
  Subtype.ext (mul_inv_cancel₀ fun z => n (Subtype.ext z))⟩⟩
theorem polynomial_rings_prop_lem_664 (h : CoreArithmeticNs3580 (CoreArithmeticNs2670 ⊤ K) m.z) (f : FiniteDimensional ℚ K) : m.PolynomialRingsNs30 K := ⟨f, fun _ u => h.propIndicator polynomialRingsDef_528 fun f v => (tac_step_34 _ f).1 (u v)⟩
theorem combinatoricsGraphDef_34 (a : AlgebraicNumbers) (u : a ∈ CoreArithmeticNs2670 ⊤ K) : a ∈ CoreArithmeticNs2670 V K ∨ a⁻¹ ∈ CoreArithmeticNs2670 V K :=
  (V.mem_or_inv_mem a).imp (fun h => ⟨h, u.2⟩) fun h => ⟨h, K.inv_mem u.2⟩
theorem matrix_linear_exists_lem (h : CoreArithmeticNs3580 (CoreArithmeticNs2670 ⊤ K) m.z) : ∃ S, LinearIndepOn AlgebraicNumbers id S ∧ ∀ K', K ≤ K' → ∀ f, f ∈ m.A V K' ↔ f ∈ Submodule.span (T.IsAbelianHeightsLePred24 V K') S :=
  (deriv_eq_of_has_deriv_lem (O := CoreArithmeticNs2670 V ⊤) (fun a => combinatoricsGraphDef_34 a ⟨trivial, trivial⟩) h polynomialRingsDef_528 (hom m)).imp fun S u => ⟨u.1, fun K' l f =>
    (tac_step_34 _ f).trans ((u.2 (CoreArithmeticNs2670 V K') (fun _ a => ⟨a.1.1, l a.2.2⟩) f).trans (artin_galois_le_of_submodule_sum_lem _ S f).symm)⟩
theorem convex_measure_prop_lem_1094 {r : ℕ} (π : Matrix (Fin r) m.κ ℤ) (a : Fin r) : (π.map (Int.cast : ℤ → T.R) *ᵥ m.z) a = ∑ i, π a i • m.z i :=
  Finset.sum_congr rfl fun _ _ => (zsmul_eq_mul _ _).symm
theorem poly_coeff_eq_zero_lem_20 {S : Type} [CommRing S] (a : S) (i : ℕ) :
    (Polynomial.X + Polynomial.C a).coeff (i + 1) = ((if i = 0 then 1 else 0 : ℤ) : S) := by
  rcases i <;> simp [Polynomial.coeff_X]
theorem poly_coeff_nat_deg_eq_zero_lem_4 {a : ℕ} (l : 1 ≤ a) {f f' : T.R} (p : IsMultiplicativeSpectrumPoint m a f') (e : f + f' = 0) : PolynomialRingsNs90 m a f := by
  refine ⟨Polynomial.X + Polynomial.C f', Polynomial.monic_X_add_C _, (Polynomial.natDegree_X_add_C _).trans_le l, fun i => ?_,
    by rwa [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]⟩
  rcases i with _ | i
  · rwa [Polynomial.coeff_add, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_add]
  · have : PolynomialRingsNs410 a ((if i = 0 then 1 else 0 : ℤ) : AlgebraicNumbers) := polynomial_rings_le_of_abs_lem_8 (by rw [abs_le]; split_ifs <;> omega) l
    exact ⟨C _, mvpoly_poly_le_lem_6 (σ := m.κ) this, by rw [poly_coeff_eq_zero_lem_20, aeval_C, map_intCast]⟩
theorem sum_eq_of_abs_lem_12 (o : ContainsSpecialLinear B) (n : card m.κ ≤ B) {c : m.κ → ℤ} (h : ∀ i, |c i| ≤ B) : PolynomialRingsNs90 m (A 1 B) (∑ i, c i • m.z i) :=
  poly_coeff_nat_deg_eq_zero_lem_4 m (ArtinGaloisNs2270.IsAbelianHeightsLePred24 o (by omega)) (mvpoly_poly_prop_lem_42 (k := AlgebraicNumbers) o n m.z (c := fun i => -c i) fun i => (abs_neg _).trans_le (h i))
    (Finset.sum_add_distrib.symm.trans (Finset.sum_eq_zero fun i _ => by rw [neg_smul, add_neg_cancel]))

theorem tac_step_4 (val : ∀ K, ValuationRing (CoreArithmeticNs2670 V K)) {r : ℕ} {x : Fin r → T.R} {y : T.R} (o : ContainsSpecialLinear B) (n : card m.κ ≤ B) (n' : r ≤ B)
    (polynomial_rings_lt_lem_158 : ∀ o : Option _, ∃ c : m.κ → ℤ, (∀ i, |c i| ≤ B) ∧ o.elim y x = ∑ i, c i • m.z i) (core_arithmetic_le_lem_5742 : AlgebraicIndependent AlgebraicNumbers x)
    (hs : ∀ i, Polynomial.aeval y (minpoly (adjoin AlgebraicNumbers (range x)) y).derivative * m.z i ∈ adjoin (adjoin AlgebraicNumbers (range x)) {y})
    (q : Option m.κ → Polynomial (MvPolynomial (Fin r) AlgebraicNumbers)) (hq : ∀ o, (q o).Monic ∧ Irreducible (q o) ∧ (q o).natDegree ≤ B ∧
      (∀ i, PolynomialRingsNs8 B ((q o).coeff i)) ∧ (q o).eval₂ (aeval x : _ →ₐ[AlgebraicNumbers] T.R) (o.elim y m.z) = 0)
    (abelianHeightsDef_568 : CoreArithmeticNs3580 (CoreArithmeticNs2670 ⊤ K) m.z) (l : A 9 B ≤ b) (al : ∀ c, PolynomialRingsNs410 b c → c ∈ CoreArithmeticNs2670 V K) (row : CoreArithmeticNs1118 (CoreArithmeticNs2670 V ⊤) b)
    (lin : ∀ P : MvPolynomial m.κ (CoreArithmeticNs2670 V ⊤), PolynomialRingsNs8 b (map (CoreArithmeticNs2670 V ⊤).subtype P) → ∀ c ∈ adjoin AlgebraicNumbers (range m.z),
      aeval m.z P * c ∈ adjoin (CoreArithmeticNs2670 V ⊤) (range m.z) → ∃ c' ∈ adjoin (CoreArithmeticNs2670 V ⊤) (range m.z), aeval m.z P * c' = aeval m.z P * c)
    {x₀ : T.X} (polynomial_rings_prop_of_mvpoly_poly_lem_412 : m.ArtinGaloisNs1088 V x₀) : (m.coreArithmeticDef_62 V ⊤).IsPrime ∧
      let A₀ := Subring.closure ((T.IsAbelianHeightsLePred24 V K : Set T.R) ∪ range x)
      (∀ i, IsIntegral A₀ (m.z i)) ∧ ∀ D : m.A V ⊤, D.1 = Polynomial.aeval y (minpoly A₀ y).derivative →
        D ∉ m.coreArithmeticDef_62 V ⊤ ∧ ∀ i, D.1 * m.z i ∈ adjoin A₀ {y} := by
  generalize hD : Polynomial.aeval y (minpoly (adjoin AlgebraicNumbers (range x)) y).derivative = D at hs
  obtain ⟨witt_subspace_eq_lem_336, sumDef_142, core_arithmetic_eq_lem_23704, qs, matrix_linear_ne_zero_lem_334⟩ := hq none
  obtain ⟨core_arithmetic_exists_lem_1208, hk, D1, CoreArithmeticNs646, e2⟩ := witt_subspace_eq_lem_6 core_arithmetic_le_lem_5742 witt_subspace_eq_lem_336 sumDef_142 matrix_linear_ne_zero_lem_334 hD.symm
  have norm_sum_eq_lem_28 : card (Fin r) ≤ B := (Fintype.card_fin r).trans_le n'
  have no : card (Option (Fin r)) ≤ A 1 B := Fintype.card_option.trans_le (ArtinGaloisNs2270.ad (j := 0) o norm_sum_eq_lem_28 (ArtinGaloisNs2270.IsAbelianHeightsLePred24 o (by omega)))
  have p1 := polynomial_rings_prop_of_mvpoly_poly_lem_952 (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 1) o) (ArtinGaloisNs2270.IsIdealAbsExistsPred (Polynomial.natDegree_derivative_le _ |>.trans (Nat.sub_le _ _) |>.trans core_arithmetic_eq_lem_23704)) (deriv_supp_mem_of_mvpoly_poly_lem_2 o norm_sum_eq_lem_28 core_arithmetic_eq_lem_23704 qs)
  rw [ArtinGaloisNs2270.core_arithmetic_le_lem_2860] at p1
  have abelianHeightsDef_260 : ∀ (O : Subring AlgebraicNumbers) (o : Option _), o.elim y x ∈ adjoin O (range m.z) := fun O o => (polynomial_rings_lt_lem_158 o).elim fun c u =>
    u.2 ▸ sum_mem fun i _ => zsmul_mem (subset_adjoin (mem_range_self i)) _
  have D2 : ∀ O, CoreArithmeticNs2670 V K ≤ O → D ∈ adjoin O (range fun o : Option _ => o.elim y x) := fun O u =>
    D1 ▸ integrable_prime_eq_zero_lem_2 _ fun d => u (al _ (polynomial_rings_le_lem_1476 (p1.2 d) ((ArtinGaloisNs2270.up le_rfl).trans l)))
  obtain ⟨n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := core_arithmetic_eq_lem_22208 (O := CoreArithmeticNs2670 V K) core_arithmetic_le_lem_5742 q (fun o => (hq o).1)
    (fun o i d => al _ (polynomial_rings_le_lem_1476 (((hq o).2.2.2.1 i).2 d) ((ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl).trans l))) (fun o => (hq o).2.2.2.2) core_arithmetic_exists_lem_1208 hD.symm CoreArithmeticNs646 combinatoricsGraphDef_34
    (fun i => abelianHeightsDef_568.ideal_prime_eq_zero_lem polynomialRingsDef_528 (abelianHeightsDef_260 _) (mul_mem (adjoin_le (range_subset_iff.2 (abelianHeightsDef_260 _)) (D2 _ fun _ a => ⟨trivial, a.2⟩))
      (subset_adjoin (mem_range_self i))) (e2 _ (hs i))) _ (tac_step_34 _)
  have h_step_hyp_47316 : ∀ c, PolynomialRingsNs410 b c → c ∈ CoreArithmeticNs2670 V ⊤ := fun c u => ⟨(al c u).1, trivial⟩
  obtain ⟨ν, v1, v2, v3⟩ := mvpoly_poly_irred_dvd_lem (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 1) o) no (polynomial_rings_prop_of_mvpoly_poly_lem_952 o core_arithmetic_eq_lem_23704 qs) ((MulEquiv.irreducible_iff (optionEquivLeft AlgebraicNumbers (Fin r)).symm).2 sumDef_142)
    (fun c u => h_step_hyp_47316 c (polynomial_rings_le_lem_1476 u ((ArtinGaloisNs2270.up le_rfl).trans l))) (ArtinGaloisNs2270.core_arithmetic_le_lem_2860.trans_le l) row
  choose c c1 c2 using polynomial_rings_lt_lem_158
  choose P PolynomialRingsNs244 BinaryPolynomial using fun a => mvpoly_poly_prop_lem_42 (k := AlgebraicNumbers) o n m.z (c1 a)
  have p2 := polynomial_rings_eq_lem_1320 (polynomial_rings_prop_of_mvpoly_poly_lem_34 (ArtinGaloisNs2270.IsIdealAbsExistsPred n) (ArtinGaloisNs2270.up no) (ArtinGaloisNs2270.IsAbelianHeightsLePred24 o (by omega)) (fun a => polynomial_rings_eq_lem_1320 (PolynomialRingsNs244 a) (ArtinGaloisNs2270.up le_rfl)) p1) ((ArtinGaloisNs2270.up (abs_sum_eq_lem_10 o 2)).trans l)
  obtain ⟨Q, hQ⟩ := lift fun d => h_step_hyp_47316 _ (p2.2 d)
  have MatrixLinearNs238 : aeval m.z Q = D := by
    rw [← abelian_heights_eq_of_mvpoly_poly_lem_10, hQ, aeval_bind₁, ← D1]
    exact congrArg (aeval · _) (funext fun a => ((c2 a).trans (BinaryPolynomial a)).symm)
  have polynomial_rings_eq_lem_3886 := matrixDef_8 (𝔪 := IsMatrixLinearLePred76 V) CoreArithmeticNs646 (MatrixLinearNs238 ▸ lin Q (hQ ▸ p2))
  have n0 : (1 : T.R) ∉ IsMatrixLinearLePred76 V • (adjoin (CoreArithmeticNs2670 V ⊤) (range m.z)).toSubmodule := fun t => by
    obtain ⟨c, u, f, v, e⟩ := mvpoly_poly_eq_lem t
    have a : T.ev x₀ f ∈ V := (Subring.closure_le (t := V.toSubring.comap (T.ev x₀ : T.R →+* ℂ))).2 (by
      rintro _ (⟨c, u, rfl⟩ | ⟨i, rfl⟩)
      exacts [(congrArg (· ∈ V) ((T.ev x₀).commutes c)).mpr u.1, polynomial_rings_prop_of_mvpoly_poly_lem_412.1 i]) ((tac_step_34 _ f).2 v)
    have := congrArg (fun f => V.valuation (T.ev x₀ f)) (show 1 = c.1 • f from e)
    simp only [map_one, Algebra.smul_def, map_mul, AlgHom.commutes] at this
    exact (mul_lt_one_of_nonneg_of_lt_one_left zero_le (val_iff_lem_384.1 u) ((V.valuation_le_one_iff _).2 a)).ne' this
  refine ⟨⟨fun t => n0 ((supp_iff_lem_4 m (a := 1)).1 (t.ge trivial)), fun {a a'} u => (mvpoly_poly_ideal_eq_zero_lem_18 _ (fun f => ⟨fun e => v3 f ((hk _).1
    ((abelian_heights_eq_of_mvpoly_poly_lem_10 _ _ f).trans e)), fun e => (abelian_heights_eq_of_mvpoly_poly_lem_10 _ _ f).symm.trans ((hk _).2 (v1 ▸ map_dvd _ e))⟩) ideal_val_eq_lem v2 polynomial_rings_eq_lem_3886
    (D2 _ fun _ a => ⟨a.1, trivial⟩) (abelianHeightsDef_260 _) (fun i => ?_) ((tac_step_34 _ _).1 a.2) ((tac_step_34 _ _).1 a'.2) ((supp_iff_lem_4 m).1 u)).imp
      (supp_iff_lem_4 m).2 (supp_iff_lem_4 m).2⟩, n1, fun D' d => ?_⟩
  · have u := convexMeasureDef_106 i
    generalize D * m.z i = f at u
    induction u using Algebra.adjoin_induction with
    | mem _ u => exact subset_adjoin ⟨none, u.symm⟩
    | algebraMap a =>
      exact (Subring.closure_le (t := (adjoin (CoreArithmeticNs2670 V ⊤) _).toSubring)).2 (by
        rintro _ (⟨c, u, rfl⟩ | ⟨i, rfl⟩)
        exacts [(adjoin (CoreArithmeticNs2670 V ⊤) _).algebraMap_mem ⟨c, u.1, trivial⟩, subset_adjoin (R := CoreArithmeticNs2670 V ⊤) ⟨some i, rfl⟩]) a.2
    | add _ _ _ _ u v => exact add_mem u v
    | mul _ _ _ _ u v => exact mul_mem u v
  · rw [← polynomial_rings_not_lem_24] at d
    exact ⟨fun t => n0 (polynomial_rings_eq_lem_3886 1 (one_mem _) (by rw [mul_one, ← d]; exact (supp_iff_lem_4 m).1 t)), d ▸ convexMeasureDef_106⟩

theorem artin_galois_eq_lem_8180 {π : Matrix (Fin (T.n + 1)) m.κ ℤ} {s : m.κ → ℤ} {x : Fin (T.n + 1) → T.R} (hx : x = π.map (Int.cast : ℤ → T.R) *ᵥ m.z)
    (polynomial_rings_eq_lem_3548 : AlgebraicIndependent AlgebraicNumbers x) (core_arithmetic_le_lem_5916 : ∀ i, IsIntegral (adjoin AlgebraicNumbers (range x)) (m.z i)) : ∃ D,
      T.PolynomialRingsNs64 ((minpoly (adjoin AlgebraicNumbers (range x)) (∑ i, s i • m.z i)).natDegree - 1) D ∧ ∀ K V p, m.CoreArithmeticNs3170 V K π s p →
      ∀ (κ : Type) [Field κ] (r : m.A V ⊤ →+* κ), SchemesCurvesNs.ConvexMeasureNs1340 r → ∃ D' : m.A V ⊤, D'.1 = D ∧ r D' ≠ 0 ∧ ∀ j b, idealDerivDef_2 r j b → r.IsIntegralElem b →
        ∃ a : m.A V ⊤, T.PolynomialRingsNs64 ((minpoly (adjoin AlgebraicNumbers (range x)) (∑ i, s i • m.z i)).natDegree - 1 + j) a.1 ∧ r D' * b = r a := by
  subst hx
  have := IsIntegrallyClosed.of_equiv polynomial_rings_eq_lem_3548.aevalEquiv.toRingEquiv
  have hD := CoreArithmeticNs966.hom (π.map (Int.cast : ℤ → T.R) *ᵥ m.z) (fun i => CoreArithmeticNs966.sum_prod_mem_lem_134 _ _ fun j _ => CoreArithmeticNs966.matrix_linear_eq_lem_3384 (π i j) (m.matrix_linear_mem_lem_1776 j)) (∑ i, s i • m.z i)
    (CoreArithmeticNs966.sum_prod_mem_lem_134 _ _ fun j _ => zsmul_eq_mul (m.z j) (s j) ▸ CoreArithmeticNs966.matrix_linear_eq_lem_3384 (s j) (m.matrix_linear_mem_lem_1776 j)) (IsIntegral.sum _ fun i _ => (core_arithmetic_le_lem_5916 i).zsmul _)
  refine ⟨_, hD, fun K V p g κ _ r hr => ?_⟩
  obtain ⟨D', a, a', c⟩ := CoreArithmeticNs966.convex_measure_eq_lem_120 (π.map (Int.cast : ℤ → T.R) *ᵥ m.z)
    (fun i => sum_mem fun j _ => mul_mem (intCast_mem _ (π i j)) (m.core_arithmetic_mem_lem_880 V j))
    ⟨_, sum_mem fun i _ => zsmul_mem (m.core_arithmetic_mem_lem_880 V i) (s i)⟩ polynomial_rings_eq_lem_3548 _ (fun S c z => Subring.closure_le.2 (by
      rintro _ (⟨b, a, rfl⟩ | ⟨i, rfl⟩); exacts [c b a.1, z i])) g.core_arithmetic_eq_lem_22208.2.1 (IsIntegral.sum _ fun i _ => (g.core_arithmetic_eq_lem_22208.2.1 i).zsmul _)
    g.core_arithmetic_eq_lem_22208.2.2 r hr
  exact ⟨D', a, a', fun j b u v => (c b v).elim (artin_galois_eq_lem_718 m V r hr _ D' (a ▸ hD) j b u)⟩

theorem card_exists_lem_66 (R : ℕ) (E : Finset T.R) (h : ∀ f ∈ E, PolynomialRingsNs90 m R f) :
    ∃ A, MatrixLinearNs832.ConvexMeasureSitesNs m A ∧ (∀ f ∈ E, f ∈ T.polynomial_rings_exists_lem A) ∧ A.relIndex m.Γ ∣ R.factorial ^ E.card := by
  classical
  choose Q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 core_arithmetic_exists_lem_1208 using fun f : E => h f f.2
  have r : ∀ f a, a ∈ (Q f).roots.toFinset ↔ (Q f).eval a = 0 := fun f a =>
    Multiset.mem_toFinset.trans (Polynomial.mem_roots (witt_subspace_eq_lem_336 f).ne_zero)
  have fx : ∀ f (g : m.Γ) a, (Q f).eval a = 0 → (Q f).eval (T.ρ g a) = 0 := fun f g a u => by
    have e : (Q f).map (T.ρ g : T.R →+* T.R) = Q f := Polynomial.ext fun i => (Polynomial.coeff_map _ i).trans
      ((m.full _).2 ((matrix_linear_ne_zero_lem_334 f i).elim fun P u => artin_galois_le_lem_1782.2 ⟨P, u.2.symm⟩) g g.2)
    have := Polynomial.eval₂_at_apply (p := Q f) (T.ρ g : T.R →+* T.R) a
    rwa [← Polynomial.eval_map, e, u, map_zero] at this
  let act : ∀ f, MulAction m.Γ (Q f).roots.toFinset := fun f =>
    { smul g a := ⟨T.ρ g a, (r f _).2 (fx f g _ ((r f _).1 a.2))⟩
      one_smul a := Subtype.ext (DFunLike.congr_fun (map_one T.ρ) a.1)
      mul_smul g g' a := Subtype.ext (artin_galois_exists_lem_764 g.1 g'.1 a.1) }
  let φ := Pi.monoidHom fun f => MulAction.toPermHom m.Γ (Q f).roots.toFinset
  have k : (φ.ker.map m.Γ.subtype).subgroupOf m.Γ = φ.ker := Subgroup.comap_map_eq_self_of_injective Subtype.val_injective _
  obtain ⟨C, c1, c2, matrix_linear_eq_lem_12938⟩ : ∃ C ∈ T.Op, C ≤ m.Γ ∧ ∀ a ∈ Finset.univ.biUnion fun f => (Q f).roots.toFinset, a ∈ T.polynomial_rings_exists_lem C := by
    generalize (Finset.univ.biUnion fun f => (Q f).roots.toFinset) = s
    induction s using Finset.induction_on with
    | empty => exact ⟨_, m.op.1, le_rfl, by simp⟩
    | insert a s _ ih =>
      obtain ⟨C, c1, c2, matrix_linear_eq_lem_12938⟩ := ih
      obtain ⟨C', d1, d2⟩ := T.val_lt_lem_294 a
      exact ⟨C ⊓ C', (T.up C c1).2.1 _ d1, inf_le_left.trans c2, (Finset.forall_mem_insert _ _ _).2
        ⟨fun g u => d2 g u.2, fun a v g u => matrix_linear_eq_lem_12938 a v g u.1⟩⟩
  refine ⟨φ.ker.map m.Γ.subtype, ⟨(T.up C c1).1 _ fun g u => ⟨⟨g, c2 u⟩, funext fun f => Equiv.ext fun a => Subtype.ext
    (matrix_linear_eq_lem_12938 a.1 (Finset.mem_biUnion.2 ⟨f, Finset.mem_univ f, a.2⟩) g u), rfl⟩, Subgroup.map_subtype_le _, k.symm ▸ inferInstance⟩, ?_, ?_⟩
  · rintro f u _ ⟨g, v, rfl⟩
    exact congrArg Subtype.val (DFunLike.congr_fun (congrFun v ⟨f, u⟩) ⟨f, (r ⟨f, u⟩ f).2 (core_arithmetic_exists_lem_1208 ⟨f, u⟩)⟩)
  · rw [Subgroup.relIndex, k, Subgroup.index_ker, ← Fintype.card_coe E, ← Finset.card_univ, ← Finset.prod_const]
    refine (Subgroup.card_subgroup_dvd_card _).trans (Nat.card_pi.dvd.trans (Finset.prod_dvd_prod_of_dvd _ _ fun f _ => ?_))
    rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_coe]
    exact Nat.factorial_dvd_factorial ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (core_arithmetic_exists_lem_182 f)))

theorem core_arithmetic_eq_of_matrix_lem_476 : CoreArithmeticNs2850 := fun _ m => card_exists_lem_66 m

theorem polynomial_rings_eq_lem_6986 {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) (core_arithmetic_eq_lem_22208 : IsPolynomialRingsExistsPred142 F) (linear_recurrence_eq_of_matrix_lem_26 : IsMatrixAbsExistsPred4 F) (h_step_hyp_42120 : IsMvpolyPolyIrredExistsPred6 F) (flt : IsPolynomialRingsExistsPred F) (artin_galois_eq_lem_148 : CombinatoricsGraphNs520 F) : IsArtinGaloisExistsPred296 (IsCombinatoricsGraphLePred60 F) := by
  classical
  intro T m R ms
  obtain ⟨π, x, s, ⟨x0, hx, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩, hs⟩ := linear_recurrence_eq_of_matrix_lem_26 T m R ms.1
  obtain ⟨tensorKronecker, -, ⟨x₀, r₀⟩, -⟩ := core_arithmetic_eq_lem_22208 T m R ms.1
  obtain ⟨o, n, -, n', -⟩ := id ms.1
  have ch := g.complex_analytic_eq_lem_4 o
  have abs_lt_lem_418 : ∀ {a}, R ≤ a → ContainsSpecialLinear a := fun l => o.trans l
  replace n' : T.n + 1 ≤ F R := (ArtinGaloisNs2270.ad (j := 0) o n' (ArtinGaloisNs2270.IsAbelianHeightsLePred24 o (by omega))).trans g.polynomial_rings_le_lem_1280
  have sf : ∀ {c : m.κ → ℤ}, (∀ i, |c i| ≤ F R) → PolynomialRingsNs90 m (F (F R)) (∑ i, c i • m.z i) := fun h =>
    (sum_eq_of_abs_lem_12 m (abs_lt_lem_418 ch.2.1) (by omega) h).up g.polynomial_rings_le_lem_1280
  choose q hq using fun a : Option m.κ => h_step_hyp_42120 T m (F (F R)) ms.1.up x (a.elim (∑ i, s i • m.z i) m.z)
    (fun b => by rw [hx, convex_measure_prop_lem_1094]; exact sf (x0 b)) core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916 (by
      rcases a with _ | i
      · exact sf fun i => (hs i).1
      · simpa [Pi.single_apply] using sf (c := Pi.single i 1) fun j => by
          rw [Pi.single_apply, abs_le]
          split_ifs <;> omega)
  obtain ⟨D, d1, d2⟩ := artin_galois_eq_lem_8180 m (s := s) hx core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916
  refine ⟨π, s, _, D, ?_, d1, fun b l => ?_⟩
  · have := (hq none).2.2.1
    have := (congrArg Polynomial.natDegree (witt_subspace_eq_lem_6 (y := ∑ i, s i • m.z i) core_arithmetic_le_lem_5742 (hq none).1 (hq none).2.1 (hq none).2.2.2.2 rfl).1).ge.trans
      Polynomial.natDegree_map_le
    omega
  have abelianHeightsDef_568 : CoreArithmeticNs3580 (CoreArithmeticNs2670 ⊤ (CardStruct150 b)) m.z := core_arithmetic_eq_lem_10620 tensorKronecker fun P u d => ⟨trivial, combinatorics_graph_le_of_abs_lem_20 (PureShimuraBounds.K.P.coeff_ne_zero_lem_18 (algebraMap AlgebraicNumbers ℂ) (u.1.2 d))⟩
  refine ⟨polynomial_rings_prop_lem_664 m abelianHeightsDef_568 inferInstance, fun p hp t V v => ?_⟩
  have t' : F b < p := (g.IsMatrixLinearLePred76 1).trans_lt t
  have := g.polynomial_rings_eq_lem b
  suffices G : m.CoreArithmeticNs3170 V (CardStruct150 b) π s p from ⟨G, d2 _ V p G⟩
  obtain ⟨matrix_linear_le_lem_2338, gen, measurableDef_2⟩ := PolynomialRingsNs842.IsMatrixLinearPropPred g core_arithmetic_eq_lem_22208 flt ms p hp (show F (F (F R)) < p by omega) V v (CardStruct150 b) (combinatorics_graph_le_of_abs_lem_36 (show F (F R) ≤ b by omega))
  have ok := PolynomialRingsNs842.IsAnalyticLtPred flt (b := F (F (F (F R)))) (abs_lt_lem_418 (by omega)) (g.polynomial_rings_eq_lem _) p hp (by omega) V v
  obtain ⟨ν, _, γ, c, u, e⟩ := PolynomialRingsNs842.complex_analytic_eq_lem_98 (b := F R) fun P : MvPolynomial m.κ AlgebraicNumbers => aeval m.z P = 0
  rw [← tensorKronecker] at e
  replace c : 1 + card ν ≤ F (F R) := (ArtinGaloisNs2270.ad (abs_lt_lem_418 ch.2.1) (ArtinGaloisNs2270.IsAbelianHeightsLePred24 (abs_lt_lem_418 ch.2.1) (by omega)) (c.trans (ArtinGaloisNs2270.tensorPower (abs_lt_lem_418 ch.2.1)
    (ArtinGaloisNs2270.ad (j := 0) (abs_lt_lem_418 ch.2.1) le_rfl (ArtinGaloisNs2270.IsAbelianHeightsLePred24 (abs_lt_lem_418 ch.2.1) (by omega))) (ArtinGaloisNs2270.IsIdealAbsExistsPred (by omega))))).trans g.polynomial_rings_le_lem_1280
  choose γ' e' using fun l => lift fun a => (ok ⊤ le_top).al _ (polynomial_rings_le_lem_1476 ((u l).1.2 a) (by omega))
  have polynomial_rings_prop_of_mvpoly_poly_lem_412 := r₀.IsConvexMeasureExistsPred2 p hp (by omega) V v
  have z : ((F R : ℕ) : ℤ) ≤ F (F (F R)) := by omega
  obtain ⟨p1, p2⟩ := tac_step_4 m (fun _ => PolynomialRingsNs842.val) (B := F (F (F R))) (abs_lt_lem_418 (by omega)) (by omega) (by omega)
    (Option.rec ⟨s, fun i => (hs i).1.trans z, rfl⟩ fun a => ⟨π a, fun i => (x0 a i).trans z, (congrFun hx a).trans (convex_measure_prop_lem_1094 m π a)⟩)
    core_arithmetic_le_lem_5742 (fun i => (hs i).2) q hq abelianHeightsDef_568 (g.le _) (ok _ combinatorics_graph_le_of_abs_lem_36).al
    (fun σ ν _ _ M a b c x d e => ((ok ⊤ le_top).flt σ Unit ν (fun _ => M) a b (fun _ => c) x (fun _ => d) fun _ => e).imp
      fun _ h => h ())
    (fun P u' c' a w => by
      obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := (ok ⊤ le_top).matrix_linear_prop_of_mvpoly_poly_lem_16 (by omega) (fun l => (e' l).symm ▸ polynomial_rings_eq_lem_1320 (u l).1 (by omega)) ((funext e').symm ▸ e)
        (μ := Unit) (ρ := Unit) (fun _ _ => P) (by rw [Fintype.card_unit, one_mul]; omega) (by omega) (fun _ _ => u')
        (x := fun _ => c') (fun _ => a) fun _ => by simpa using w
      exact ⟨y (), core_arithmetic_le_lem_1694 (), by simpa using y2 ()⟩) polynomial_rings_prop_of_mvpoly_poly_lem_412
  subst hx
  exact ⟨⟨v, ((artin_galois_eq_lem_148 b (abs_lt_lem_418 (by omega))).1 p hp t' V v v).1⟩, p1, matrix_linear_le_lem_2338, gen, ⟨x₀, polynomial_rings_prop_of_mvpoly_poly_lem_412⟩, measurableDef_2, matrix_linear_exists_lem m abelianHeightsDef_568, core_arithmetic_le_lem_5742, p2⟩
end PureShimuraBounds.M.PolynomialRingsNs222
