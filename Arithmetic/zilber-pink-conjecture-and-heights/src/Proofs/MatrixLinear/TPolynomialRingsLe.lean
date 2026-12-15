import Proofs.PolynomialRings.MixedShimuraBoundsPolynomialRingsPred48
import Proofs.CoreArithmetic.MixedShimuraBoundsAbsLe1170
import Proofs.MatrixLinear.TMatrixLinearEqPart5
import Proofs.CoreArithmetic.MatrixLinearNs1876ArtinGaloisExists
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearEq
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLe

set_option autoImplicit false
noncomputable section
namespace MixedShimura.T
open Matrix PureShimura PureShimura.L PureShimura.MatrixLinearNs806 PureShimura.MatrixLinearNs806.MatrixLinearNs1610 PureShimura.MatrixLinearNs806.MatrixLinearNs812 OptimalSubvarieties.LT.CoreArithmeticNs2556 CoreArithmeticNs3622
open MatrixLinearNs2372 (AbelianHeightsNs14 artinGaloisDef_1040)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local irreducible] PureShimuraBounds.A

open Polynomial in
theorem polynomial_rings_le_of_abs_lem_8 {R : ℕ} {c : ℤ} (h : PureShimuraBounds.PolynomialRingsNs410 R (c : ℚ)) : |c| ≤ R := by
  obtain ⟨P, p0, -, b, e⟩ := h
  rcases eq_or_ne c 0 with rfl | c0
  · simp
  obtain ⟨Q, q, n⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P p0 0
  generalize rootMultiplicity 0 P = k at q
  rw [map_zero, sub_zero] at q n
  replace e : P.eval c = 0 := Int.cast_injective (α := ℚ) ((aeval_algebraMap_apply_eq_algebraMap_eval c P).symm.trans (e.trans Int.cast_zero.symm))
  rw [q, eval_mul, eval_pow, eval_X, mul_eq_zero_iff_left (pow_ne_zero k c0)] at e
  have := b (0 + k)
  rw [q, coeff_X_pow_mul] at this
  exact (Int.le_of_dvd (abs_pos.2 (mt X_dvd_iff.2 n)) ((abs_dvd _ _).2 ((dvd_abs _ _).2 (IsRoot.dvd_coeff_zero e)))).trans this
theorem artin_galois_eq_lem_6500 {μ : Type} [Fintype μ] {n X : ℕ} {M : Matrix μ (Fin n) ℤ} (inj : ∀ s, M *ᵥ s = 0 → s = 0) {s : Fin n → ℤ}
    (hM : ∀ i j, |M i j| ≤ X) (ht : ∀ i, |(M *ᵥ s) i| ≤ X) (j) : |s j| ≤ (n.factorial * (Fintype.card μ * (X * X)) ^ n : ℕ) := by
  have d : (Mᵀ * M).det ≠ 0 := fun z => by
    obtain ⟨v, v0, e⟩ := exists_mulVec_eq_zero_iff.2 z
    refine v0 (inj v (dotProduct_self_eq_zero.1 ?_))
    have := congrArg (v ⬝ᵥ ·) e
    simp only [dotProduct_zero] at this
    rwa [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at this
  have b (f t : μ → ℤ) (p : ∀ i, |f i| ≤ X) (q : ∀ i, |t i| ≤ X) : |∑ i, f i * t i| ≤ (Fintype.card μ * (X * X) : ℕ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((X : ℤ) * X) fun i _ => (abs_mul _ _).trans_le
      (mul_le_mul (p i) (q i) (abs_nonneg _) (Int.natCast_nonneg _))).trans_eq (by simp))
  have a := det_le (A := (Mᵀ * M).updateCol j ((Mᵀ * M) *ᵥ s)) (abv := AbsoluteValue.abs)
    (x := ((Fintype.card μ * (X * X) : ℕ) : ℤ)) fun i k => by
      rw [updateCol_apply, ← mulVec_mulVec]
      split_ifs
      exacts [b _ _ (hM · i) ht, b _ _ (hM · i) (hM · k)]
  rw [← cramer_apply, cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Fintype.card_fin,
    AbsoluteValue.abs_apply, Pi.smul_apply, smul_eq_mul, abs_mul, nsmul_eq_mul] at a
  exact (le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs d)).trans (a.trans_eq (by push_cast; rfl))
theorem core_arithmetic_prop_lem_2150 {α : Type} {n n' m : ℕ} {e : Fin n ⊕ Fin n' ≃ Fin m} {x : Fin n → α} {x' : Fin n' → α} (P : α → Prop) :
    (∀ i, P (tendstoDef_18 e x x' i)) ↔ (∀ i, P (x i)) ∧ ∀ i, P (x' i) :=
  ⟨fun h => ⟨fun i => by simpa [tendstoDef_18] using h (e (.inl i)), fun i => by simpa [tendstoDef_18] using h (e (.inr i))⟩, fun h i => by
    obtain ⟨i | i, rfl⟩ := e.surjective i
    exacts [by simpa [tendstoDef_18] using h.1 i, by simpa [tendstoDef_18] using h.2 i]⟩
theorem matrix_abs_sum_le_lem {g n : ℕ} (b : Fin n → AbelianHeightsNs14 g ℤ) (a : IsPolynomialRingsEqPred490 n ℤ) (p q) : core_arithmetic_le_lem_14 ℤ b a p q = ∑ i, a i * b i p q := by
  rw [witt_subspace_eq_lem_3044, Matrix.sum_apply]; rfl
theorem abs_le_lem_802 {g R : ℕ} {B : CoreArithmeticNs3622 g} {b : Fin B.CoreArithmeticNs3580.n → AbelianHeightsNs14 g ℤ} (s : MixedShimuraBounds.MatrixLinearNs2200 B R) (ρ : B.ρ = core_arithmetic_le_lem_14 ℚ b) (i p q) : |b i p q| ≤ R := by
  have := s.2.2.2 i p q
  rw [ρ, matrix_linear_eq_lem_12418] at this
  exact polynomial_rings_le_of_abs_lem_8 this

variable {g : ℕ} {B B' : CoreArithmeticNs3622 g} {B₂ : CoreArithmeticNs3622 (g + g)} {E₂ : PolynomialRingsNs280} {e : Fin B.D.n ⊕ Fin B'.D.n ≃ Fin B₂.D.n}
  {e₂ : Fin B.E.n ⊕ Fin B'.E.n ≃ Fin E₂.n} {b : Fin B.CoreArithmeticNs3580.n → AbelianHeightsNs14 g ℤ} {b' : Fin B'.CoreArithmeticNs3580.n → AbelianHeightsNs14 g ℤ} {b₂ : Fin B₂.CoreArithmeticNs3580.n → AbelianHeightsNs14 (g + g) ℤ}
  {Λ : Matrix (Fin B₂.E.n) (Fin E₂.n) ℤ} (h : MatrixLinearNs2280 e e₂ b b' b₂ Λ)
include h
theorem MatrixLinearNs2280.matrix_linear_le_lem_4 {R : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear R) (hg : g ≤ R) (n1 : B.CoreArithmeticNs3580.n ≤ R) (polynomial_rings_not_lem_24 : B'.CoreArithmeticNs3580.n ≤ R) (convexMeasureDef_106 : B₂.CoreArithmeticNs3580.n ≤ R) (s1 : ∀ i p q, |b i p q| ≤ R)
    (s2 : ∀ i p q, |b' i p q| ≤ R) (witt_subspace_eq_lem_2272 : ∀ i p q, |b₂ i p q| ≤ R) (i k) : |Λ i k| ≤ PureShimuraBounds.A 9 R := by
  obtain ⟨a, d, a', d', w⟩ := combinatorics_graph_eq_lem_462 (e₂ := e₂) (Pi.single k (1 : ℤ))
  have o : ∀ j, |(Pi.single k 1 : IsPolynomialRingsEqPred490 E₂.n ℤ) j| ≤ (1 : ℕ) := fun j => by rw [Pi.single_apply]; split_ifs <;> simp
  obtain ⟨s, u, v⟩ := h.ex ℤ a d a' d'
  rw [← w] at u
  rw [w, core_arithmetic_prop_lem_2150 (|·| ≤ ((1 : ℕ) : ℤ)), core_arithmetic_prop_lem_2150 (|·| ≤ ((1 : ℕ) : ℤ)), core_arithmetic_prop_lem_2150 (|·| ≤ ((1 : ℕ) : ℤ))] at o
  have : R ≤ R := le_rfl
  have r1 : ((1 : ℕ) : ℤ) ≤ PureShimuraBounds.A 9 R := Int.ofNat_le.2 (PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide))
  have m (t : IsPolynomialRingsEqPred490 B₂.CoreArithmeticNs3580.n ℤ) (p : artinGaloisDef_1040 (g + g) × artinGaloisDef_1040 (g + g)) : (of (fun (p : artinGaloisDef_1040 (g + g) × artinGaloisDef_1040 (g + g)) j => b₂ j p.1 p.2) *ᵥ t) p =
      core_arithmetic_le_lem_14 ℤ b₂ t p.1 p.2 := (Finset.sum_congr rfl fun j _ => mul_comm (b₂ j p.1 p.2) (t j)).trans (matrix_abs_sum_le_lem b₂ t p.1 p.2).symm
  rw [show Λ i k = tendstoDef_18 B₂.e s (tendstoDef_18 e d d') i by rw [← u]; simp]
  refine (core_arithmetic_prop_lem_2150 (|·| ≤ (PureShimuraBounds.A 9 R : ℤ))).2 ⟨fun j => (artin_galois_eq_lem_6500 (X := R * (1 * R))
    (M := of fun (p : artinGaloisDef_1040 (g + g) × artinGaloisDef_1040 (g + g)) j => b₂ j p.1 p.2) (fun t z => h.m₂.inj ((Matrix.ext fun p q =>
      (m t (p, q)).symm.trans (congrFun z _)).trans (map_zero _).symm)) (fun p j => (witt_subspace_eq_lem_2272 ..).trans (Int.ofNat_le.2 ?_))
      (fun p => ?_) j).trans (Int.ofNat_le.2 ?_),
    (core_arithmetic_prop_lem_2150 (|·| ≤ (PureShimuraBounds.A 9 R : ℤ))).2 ⟨fun j => (o.1.2 j).trans r1, fun j => (o.2.2 j).trans r1⟩⟩ i
  · rw [one_mul]; exact Nat.le_mul_self R
  · rw [m, v, matrix_linear_eq_lem_5402, reindex_apply, submatrix_apply]
    rcases (OptimalSubvarieties.matrix_linear_eq_lem_9940 g g).symm p.1 with x | x <;> rcases (OptimalSubvarieties.matrix_linear_eq_lem_9940 g g).symm p.2 with y | y
    · exact (congrArg abs (matrix_abs_sum_le_lem b a x y)).trans_le ((MatrixLinearNs1450.IsMvpolyPolyCardExistsPred10 o.1.1 (s1 · x y)).trans (Int.ofNat_le.2 (Nat.mul_le_mul_right _ n1)))
    · exact Int.natCast_nonneg _
    · exact Int.natCast_nonneg _
    · exact (congrArg abs (matrix_abs_sum_le_lem b' a' x y)).trans_le ((MatrixLinearNs1450.IsMvpolyPolyCardExistsPred10 o.2.1 (s2 · x y)).trans (Int.ofNat_le.2 (Nat.mul_le_mul_right _ polynomial_rings_not_lem_24)))
  · simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    exact by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418
open Polynomial (C eval_add eval_mul eval_pow eval_C eval_X eval_ofNat) in
theorem MatrixLinearNs2280.matrix_linear_exists_of_abs_lem_4 (l : OptimalSubvarieties.coreArithmeticDef_1042) (G : OptimalSubvarieties.PolynomialRingsStruct232) (x : CoreArithmeticStruct38) (matrix_linear_le_lem_2338 : PureShimuraBounds.MatrixLinearNs1876.IsCoreArithmeticExistsPred210) {R₀ R : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear R) (sz : PureShimuraBounds.ArtinGaloisNs2270.MatrixLinearNs466 B₂.E R) (n₂ : E₂.n ≤ R)
    (hA : ∀ i k, |Λ i k| ≤ R) (re : PureShimuraBounds.IsArtinGaloisExistsPred506 E₂ R₀) (artin_galois_le_lem_820 : PureShimuraBounds.MatrixLinearNs1524 E₂ R₀ R) : ∃ c ≤ PureShimuraBounds.A 36 R, ∀ U N y, E₂.ArtinGaloisNs1668 U y → E₂.SchemesCurvesNs30 U N →
    ∃ N' ≤ (N + 2) ^ c, B₂.E.SchemesCurvesNs30 (U.map (Λ.map Int.cast).mulVecLin) N' := by
  obtain ⟨a, _, ha⟩ := matrix_linear_le_lem_2338 B₂.E R abs_lt_lem_418 sz
  obtain ⟨k, coreArithmeticDef_352, hk⟩ := PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_5628 ((C E₂.n * (C R * (C R * .X ^ 2)) + 2) ^ a)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at hk coreArithmeticDef_352
  have : R ≤ R := le_rfl
  refine ⟨k, coreArithmeticDef_352.trans (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418), fun U N y o d => ?_⟩
  obtain ⟨γ, hγ, q⟩ := re y o.1
  have t := (((x.lv E₂ 3).1 γ).1 hγ).1
  have o' := (WittSubspaceNs26.mvpoly_poly_eq_lem_4 x.lv x.complex_analytic_eq_lem_634 t o).1
  obtain ⟨v, coreArithmeticDef_584⟩ := ((x.core_arithmetic_le_lem_6338 E₂ _ _ o').2.1 N).1 (WittSubspaceNs26.matrix_linear_eq_lem_7278 t d)
  have s : MatrixLinearNs1724 (U.map (submoduleDef_162 γ).mulVecLin) (R * N ^ 2) := MatrixLinearNs160.computable_le_lem_16 coreArithmeticDef_584 o' fun i => Submodule.subset_span ⟨(coreArithmeticDef_584.2 _).1, _, rfl, fun j => by
    rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
    exact_mod_cast artin_galois_le_lem_820 _ _ N v q o' coreArithmeticDef_584 j i⟩
  obtain ⟨N', nb, deriv_norm_integral_le_lem_2⟩ := (ha _ (E₂.n * (R * (R * N ^ 2))) (Submodule.map_le_iff_le_comap.2 (MatrixLinearNs1450.propIndicator s fun w u v =>
    Submodule.subset_span ⟨⟨_, u, rfl⟩, Λ *ᵥ w, (WittSubspaceNs26.matrix_linear_eq_of_matrix_lem_974 _ _).symm, fun i => MatrixLinearNs1450.IsMvpolyPolyCardExistsPred10 (hA i) v⟩))).1 _
    (h.artin_galois_le_lem_2990.matrix_linear_prop_lem_2132 (fun w => by rw [matrix_iff_lem_74, h.matrix_linear_le_of_matrix_lem_2]) (h.matrix_linear_mem_lem_2454 l o'.1) o')
  obtain ⟨η, i, j⟩ := h.polynomial_rings_eq_lem_90 G.f.val_fld_574 G.f.val_fld_4024 x.lv (inv_mem hγ)
  refine ⟨N', nb.trans (hk _), ?_⟩
  convert WittSubspaceNs26.matrix_linear_eq_lem_7278 i deriv_norm_integral_le_lem_2 using 1
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  refine congrArg (Submodule.map · _) (LinearMap.ext fun w => ?_)
  simp only [LinearMap.comp_apply, mulVecLin_apply, j]
  rw [mulVec_mulVec w (submoduleDef_162 γ⁻¹), show submoduleDef_162 γ⁻¹ * submoduleDef_162 γ = 1 from (matrix_linear_eq_lem_8980 γ).2, one_mulVec]
omit h

theorem artin_galois_exists_lem_492 (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (matrix_linear_le_lem_2338 : PureShimuraBounds.MatrixLinearNs1876.IsCoreArithmeticExistsPred210) {F : ℕ → ℕ} (matrixLinearDef_1292 : PureShimuraBounds.PolynomialRingsNs712 F) (re : PureShimuraBounds.IsArtinGaloisExistsPred504 F) : MixedShimuraBounds.IsExpNcardExistsPred2 F^[6] := by
  intro g r B B' B₂ e E₂ e₂ R p p₂ hg s s' s₂ sd
  obtain ⟨b, ρ, m⟩ := matrix_linear_exists_lem_520 B.sum_prod_eq_lem_184
  obtain ⟨b', ρ', m'⟩ := matrix_linear_exists_lem_520 B'.sum_prod_eq_lem_184
  obtain ⟨b₂, ρ₂, m₂⟩ := matrix_linear_exists_lem_520 B₂.sum_prod_eq_lem_184
  obtain ⟨Λ, h⟩ := matrix_linear_exists_lem_1076 p p₂ m m' m₂
  have u (R) := (MixedShimuraBounds.core_arithmetic_le_lem_4074 matrixLinearDef_1292 R).le
  have core_arithmetic_eq_lem_20322 := (u R).trans (u _)
  have h_step_hyp_1342 : PureShimuraBounds.ArtinGaloisNs818 E₂ (F R) := ⟨sd.1.trans (u R), ⟨sd.2.1.1.trans (u R), fun i j k => (sd.2.1.2 i j k).trans (Int.ofNat_le.2 (u R))⟩, fun j =>
    let ⟨P, a, b, c, d⟩ := sd.2.2 j; ⟨P, a, b.trans (u R), fun i => (c i).trans (Int.ofNat_le.2 (u R)), d⟩⟩
  obtain ⟨c, IsCoreArithmeticLtPred24, hc⟩ := h.matrix_linear_exists_of_abs_lem_4 a.l a.G x matrix_linear_le_lem_2338 (R := F (F R)) (sd.1.trans core_arithmetic_eq_lem_20322) ⟨s₂.2.2.1.2.1.1.trans core_arithmetic_eq_lem_20322, fun i k m =>
    (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (s₂.2.2.1.2.1.2 i k m))).trans core_arithmetic_eq_lem_20322⟩ (sd.2.1.1.trans core_arithmetic_eq_lem_20322)
    (fun i k => (h.matrix_linear_le_lem_4 sd.1 hg s.2.1.2.1.1 s'.2.1.2.1.1 s₂.2.1.2.1.1 (abs_le_lem_802 s ρ) (abs_le_lem_802 s' ρ') (abs_le_lem_802 s₂ ρ₂) i k).trans
      (Int.ofNat_le.2 ((matrixLinearDef_1292.le R).trans (u _)))) (re E₂ R sd).1 (re E₂ _ h_step_hyp_1342).2.1
  refine fun G => ⟨_, fun N y o d => (hc G N y o d).imp fun _ q => ⟨q.1.trans (Nat.pow_le_pow_right (by omega)
    (IsCoreArithmeticLtPred24.trans (MixedShimuraBounds.artin_galois_le_lem_1066 matrixLinearDef_1292 4 _))), q.2⟩, fun 𝔥 z z' => and_congr_right fun u => ?_⟩
  obtain ⟨m1, log_sum_prod_exists_lem⟩ := (matrix_linear_iff_lem_672 _ _).1 u.1
  refine and_congr ((matrix_linear_mem_lem_328 B₂ u.1).trans ((p.2.1 _ _).trans ((p₂.2.1 _ _).trans (and_congr (matrix_linear_mem_lem_328 B m1) (matrix_linear_mem_lem_328 B' log_sum_prod_exists_lem))).symm))
    (and_congr h.artin_galois_le_lem_2990.core_arithmetic_prop_lem_12 ?_)
  rw [h.IsMatrixLinearLePred a.l m1 log_sum_prod_exists_lem, ← matrix_iff_lem_74]
  exact h.artin_galois_le_lem_2990.convex_measure_mem_lem_12
theorem matrix_linear_eq_lem_2376 {F G : ℕ → ℕ} (h : MixedShimuraBounds.IsExpNcardExistsPred2 F) (l : ∀ R, F R ≤ G R) : MixedShimuraBounds.IsExpNcardExistsPred2 G := fun g r B B' B₂ e E₂ e₂ R p p₂ hg s s' s₂ sd U =>
  (h g r B B' B₂ e E₂ e₂ R p p₂ hg s s' s₂ sd U).imp fun _ q => ⟨fun N y o d => (q.1 N y o d).imp fun _ q =>
    ⟨q.1.trans (Nat.pow_le_pow_right (by omega) (l R)), q.2⟩, q.2⟩
theorem matrix_linear_prop_lem_744 (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (matrix_linear_le_lem_2338 : PureShimuraBounds.MatrixLinearNs1876.IsCoreArithmeticExistsPred210) : MixedShimuraBounds.IsComplexAnalyticEqPred66 := fun _ _ p =>
  matrix_linear_eq_lem_2376 (artin_galois_exists_lem_492 a x matrix_linear_le_lem_2338 p.matrixLinearDef_1292.toPolynomialRingsNs712 p.red) (MixedShimuraBounds.core_arithmetic_le_lem_5572 p.matrixLinearDef_1292.toPolynomialRingsNs712 (by norm_num))
end MixedShimura.T
