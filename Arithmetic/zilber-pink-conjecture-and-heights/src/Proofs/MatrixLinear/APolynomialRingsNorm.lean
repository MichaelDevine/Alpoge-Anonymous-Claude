import Proofs.MatrixLinear.AMatrixLinearNs100

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs896.A
open Matrix Filter Topology IsUltrametricDist PureShimura.L PureShimura.E.MatrixLinearNs1720 Module
open NormedSpace (exp)
open E (core_arithmetic_eq_lem_218 CoreArithmeticNs1252 ArtinGaloisNs2082)
open PolynomialRingsNs606 (CoreArithmeticNs2466 IsSubmodulePrimeCoprimeExistsPred)
open E.MatrixLinearNs1604 (mvpolyPolySumDef matrix_linear_eq_lem_7152 MatrixLinearNs898)
open PolynomialRingsNs1684 (matrixMatrixDef_106)
variable {n l : ℕ} [Fact l.Prime] {L : MatrixMatrixSumStruct n}

theorem polynomial_rings_prop_of_norm_abs_lem (mk : PolynomialRingsNs526 n) {Q : CoreArithmeticNs1920 n ℤ} (hQ : (IsAbsPropPred2 ℝ Q).PosDef) {s s' : CoreArithmeticNs1920 n ℚ_[l]} (i : s' * s = 1)
    (q : sᵀ * IsAbsPropPred2 ℚ_[l] Q * s = IsAbsPropPred2 ℚ_[l] Q) {ι : Type} [Finite ι] (F : ∀ (R : Type) [CommRing R], CoreArithmeticNs1920 n R → CoreArithmeticNs1920 n R → ι → R)
    (f1 : ∀ (R : Type) [CommRing R] (S : Subring R) e e', ArtinGaloisNs846 S e → ArtinGaloisNs846 S e' → ∀ p, F R e e' p ∈ S)
    (f2 : ∀ (R R' : Type) [CommRing R] [CommRing R'] (f : R →+* R') e e' p, f (F R e e' p) = F R' (f.mapMatrix e) (f.mapMatrix e') p)
    (linear_recurrence_eq_lem_228 : ∀ (k : ℕ) u u', F ℚ_[l] (s ^ k * u) (u' * s' ^ k) = F ℚ_[l] u u') {ε : ℝ} (h : 0 < ε) :
    ∃ (e e' g g' : CoreArithmeticNs1920 n ℚ) (k j : ℕ), 0 < j ∧ e * e' = 1 ∧ g * g' = 1 ∧ ArtinGaloisNs846 (PolynomialRingsNs1146 l) (g * e') ∧ ArtinGaloisNs846 (PolynomialRingsNs1146 l) (e * g') ∧
      F ℚ e e' = F ℚ g g' ∧ ‖s' ^ (k + j) * coeff_deg_sum_mem_lem ℚ_[l] (g * e') * s ^ k - 1‖ < ε := by
  obtain ⟨C, H⟩ := zmodZmodDef (l := l) mk hQ
  have integrable_deriv_eq_of_cont_lem : ∀ k : ℕ, s' ^ k * s ^ k = 1 := fun k => pow_mul_pow_eq_one k i
  choose e e' G b using fun k : ℕ => H _ _ (integrable_deriv_eq_of_cont_lem k) (inv_pow' q k)
  obtain ⟨X, -, φ, mvpolyPolyDef_182, tt⟩ := (isCompact_closedBall (0 : CoreArithmeticNs1920 n ℚ_[l]) 1).tendsto_subseq
    (x := fun k : ℕ => s' ^ k * coeff_deg_sum_mem_lem ℚ_[l] (e k)) fun k => mem_closedBall_zero_iff.2 (G k).b
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 tt.cauchySeq ε h
  choose B hB using f1 _ ComplexAnalyticNs18 (of fun i j k => e k i j) (of fun i j k => e' k i j)
    (fun i j => ⟨C, fun k => (b k i j).1⟩) fun i j => ⟨C, fun k => (b k i j).2⟩
  have mem : ∀ k p, F ℚ (e k) (e' k) p ∈ (Int.cast : ℤ → ℚ) '' Set.Icc (-⌈B p⌉) ⌈B p⌉ := fun k p => by
    obtain ⟨z, hz⟩ := matrix_linear_eq_of_norm_lem_16 (f1 _ _ _ _ (G k).s (G k).s' p) (by
      have m := f1 _ _ _ _ (norm_iff_lem_80.1 (G k).b) (norm_iff_lem_80.1 (G k).b') p
      rw [← linear_recurrence_eq_lem_228 k, ← mul_assoc, mul_assoc _ (s ^ k), mul_eq_one_comm.1 (integrable_deriv_eq_of_cont_lem k), one_mul, mul_one, ← f2] at m
      exact m)
    have v := hB p k
    rw [show F (ℕ → ℚ) (of fun i j k => e k i j) (of fun i j k => e' k i j) p k = F ℚ (e k) (e' k) p from
      f2 _ _ (Pi.evalRingHom (fun _ : ℕ => ℚ) k) _ _ p, hz, Rat.cast_intCast] at v
    refine ⟨z, abs_le.1 ?_, hz.symm⟩
    exact_mod_cast v.trans (Int.le_ceil _)
  obtain ⟨x, y, lt, eq⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun k : ℕ => F ℚ (e (φ (N + k))) (e' (φ (N + k))))
    (t := {f | ∀ p, f p ∈ (Int.cast : ℤ → ℚ) '' Set.Icc (-⌈B p⌉) ⌈B p⌉}) (fun k => mem _)
    (Set.Finite.pi' fun p => (Set.finite_Icc _ _).image _)
  have d := hN (N + y) le_self_add (N + x) le_self_add
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt (mvpolyPolyDef_182 (Nat.add_lt_add_left lt N))
  simp only [Function.comp, dist_eq_norm] at d
  generalize φ (N + x) = k at hj eq d
  generalize φ (N + y) = k' at hj eq d
  refine ⟨e k, e' k, e k', e' k', k, j + 1, j.succ_pos, (G k).inv, (G k').inv, (G k').s.mul (G k).s', (G k).s.mul (G k').s', eq,
    lt_of_eq_of_lt ?_ ((norm_sum_eq_lem_28 (G k).b' _).trans_lt d)⟩
  rw [sub_mul, mul_assoc (s' ^ k), ← mul_assoc (coeff_deg_sum_mem_lem _ (e k)), ← map_mul, (G k).inv, map_one, one_mul, integrable_deriv_eq_of_cont_lem, ← add_assoc, ← hj, map_mul]
  simp only [mul_assoc]

theorem schemes_curves_exists_of_ideal_lem_8 (𝒩 : Submodule ℚ_[l] (CoreArithmeticNs1920 n ℚ_[l])) {t : ℕ → ℚ_[l]} {a : ℕ → CoreArithmeticNs1920 n ℚ_[l]} {X} (h : ∀ i, t i ≠ 0 ∧ 1 + t i • a i - 1 ∈ 𝒩)
    (ha : Tendsto a atTop (𝓝 X)) : X ∈ 𝒩 := 𝒩.closed_of_finiteDimensional.mem_of_tendsto ha (.of_forall fun i =>
  (𝒩.smul_mem_iff (h i).1).1 (add_sub_cancel_left 1 (t i • a i) ▸ (h i).2))

theorem finrank_exists_lem_26 {J : IsPolynomialRingsEqPred490 n ℝ} (matrix_eq_zero_lem_168 : J ∈ matrix_linear_nonempty_lem_12 L) {w : CoreArithmeticNs1920 n ℚ_[l]} (a : MatrixLinearNs2814 L w) (d : ‖w - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) :
    ∃ y, (∀ 𝒩 : Submodule ℚ_[l] (CoreArithmeticNs1920 n ℚ_[l]), (∀ m : ℕ, w ^ m - 1 ∈ 𝒩) → ad L ℚ_[l] y ∈ 𝒩) ∧
      (∀ G : Submonoid (CoreArithmeticNs1920 n ℚ_[l]), w ∈ G → MatrixLinearNs1736 l G (ad L ℚ_[l] y)) ∧ (∀ z, ad L ℚ_[l] y *ᵥ z = 0 → w *ᵥ z = z) ∧
      ∀ s, MatrixLinearNs2814 L s → s *ᵥ y = y → w * s = s * w := by
  obtain ⟨b, X, a1, a2, a3⟩ := matrixLinearDef_900 (l := l) d
  obtain ⟨y, rfl⟩ := E.MatrixLinearNs1604.deriv_sum_eq_of_coeff_lem matrix_eq_zero_lem_168 X _ b (fun k => ⟨pow_ne_zero k convexMeasureDef_642, by rw [a1]; exact abs_eq_lem_54 a _⟩) core_arithmetic_ne_zero_lem_778 a2
  refine ⟨y, fun 𝒩 h => schemes_curves_exists_of_ideal_lem_8 𝒩 (fun k => ⟨pow_ne_zero k convexMeasureDef_642, by rw [a1]; exact h _⟩) a2,
    fun G m => MatrixLinearNs1736.matrix_linear_eq_of_tendsto_lem_18 (fun k => by rw [a1]; exact pow_mem m _) a2, fun z hz => ?_, fun s hs e => log_le_lem_130 d a1 a2 (by rw [hs y, e])⟩
  have e1 := a3 (of fun i _ => z i) (Matrix.ext fun i _ => congrFun hz i)
  have e2 : (w - 1) *ᵥ z = 0 := funext fun i => congrFun (congrFun e1 i) i
  rwa [sub_mulVec, one_mulVec, sub_eq_zero] at e2

theorem prime_exists_of_computable_lem {V : CoreArithmeticNs2466 n ℚ_[l]} {A : CoreArithmeticNs1920 n ℚ_[l]} (s : ∀ x ∈ V, A *ᵥ x ∈ V) (h : ∀ x ∈ V, A *ᵥ A *ᵥ x = 0 → A *ᵥ x = 0) :
    ∃ b : ℝ, 1 ≤ b ∧ ∀ x ∈ V, ∃ z ∈ V, ‖z‖ ≤ b * ‖x‖ ∧ A *ᵥ (x - A *ᵥ z) = 0 := by
  have le : V.map A.mulVecLin ≤ V := by rintro _ ⟨x, m, rfl⟩; exact s x m
  have inj : ∀ x ∈ V.map A.mulVecLin, A *ᵥ x = 0 → x = 0 := by rintro _ ⟨x, m, rfl⟩; exact h x m
  have e := Submodule.eq_of_le_of_finrank_eq (Submodule.map_mono (f := A.mulVecLin) le) (finrank_eq_lem_206 inj)
  obtain ⟨C, -, hC⟩ := ((A * A).mulVecLin.domRestrict (V.map A.mulVecLin)).exists_antilipschitzWith
    (eq_bot_iff.2 fun x m => Subtype.ext (inj _ x.2 (h _ (le x.2) ((mulVec_mulVec _ _ _).trans m))))
  refine ⟨max 1 (C * ‖A‖), le_max_left _ _, fun x m => ?_⟩
  obtain ⟨y, my, mvpolyPolyMvpolyDef_202⟩ := e.ge ⟨x, m, rfl⟩
  obtain ⟨z, witt_subspace_eq_lem_2366, rfl⟩ := e.ge my
  replace mvpolyPolyMvpolyDef_202 : A *ᵥ A *ᵥ z = A *ᵥ x := mvpolyPolyMvpolyDef_202
  have d : dist z 0 ≤ C * dist ((A * A) *ᵥ z) ((A * A) *ᵥ 0) := hC.le_mul_dist ⟨z, witt_subspace_eq_lem_2366⟩ 0
  rw [mulVec_zero, dist_zero_right, dist_zero_right, ← mulVec_mulVec, mvpolyPolyMvpolyDef_202] at d
  exact ⟨z, le witt_subspace_eq_lem_2366, d.trans ((mul_le_mul_of_nonneg_left (norm_sum_le_lem_100 A x) C.2).trans ((mul_assoc _ _ _).symm.trans_le
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))), by rw [mulVec_sub, mvpolyPolyMvpolyDef_202, sub_self]⟩

section
variable {π π' : CoreArithmeticNs1920 n ℚ_[l]}
theorem matrix_linear_eq_lem_7918 {W : CoreArithmeticNs2466 n ℚ_[l]} {v : CoreArithmeticNs1920 n ℚ_[l]} (h : IsPolynomialRingsExistsPred208 L W v) (k : ∀ x ∈ W, ad L ℚ_[l] x ∈ PolynomialRingsNs1822 π π') : OptimalSubvarieties L π π' v :=
  matrix_linear_iff_lem_1034.2 ⟨h.1, NonUnitalAlgebra.adjoin_le (S := PolynomialRingsNs1822 π π') (by rintro _ ⟨x, m, rfl⟩; exact k x m) h.2.2⟩
variable (L π π') in
def MatrixLinearNs332 (ζ : CoreArithmeticNs1920 n ℚ_[l]) : Prop := OptimalSubvarieties L π π' ζ ∧ ‖ζ - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2 ∧ ∀ g, OptimalSubvarieties L π π' g → g * ζ = ζ * g
theorem MatrixLinearNs332.core_arithmetic_eq_lem_90 {ζ : CoreArithmeticNs1920 n ℚ_[l]} (h : MatrixLinearNs332 L π π' ζ) : ‖ζ‖ ≤ 1 ∧ ∃ ζ', MatrixLinearNs332 L π π' ζ' ∧ ζ * ζ' = 1 := by
  obtain ⟨ζ', i, b, b'⟩ := core_arithmetic_prop_lem_1014 (h.2.1.trans_lt (pow_lt_one₀ abelianHeightsDef_526.le matrixDef_4 two_ne_zero))
  refine ⟨b, ζ', ⟨h.1.core_arithmetic_eq_lem_90 i, ?_, fun g a => ?_⟩, i⟩
  · rw [norm_sub_rev, show 1 - ζ' = (ζ - 1) * ζ' by rw [sub_mul, i, one_mul]]
    exact (norm_sum_eq_lem_28 b' _).trans h.2.1
  · rw [← mul_one (ζ' * g), ← i, ← mul_assoc, mul_assoc ζ', h.2.2 g a, ← mul_assoc, mul_eq_one_comm.1 i, one_mul]
theorem MatrixLinearNs332.mvpoly_poly_eq_lem : MatrixLinearNs332 L π π' 1 := ⟨OptimalSubvarieties.mvpoly_poly_eq_lem, by simp, by simp⟩
variable (L π π') in
def witt_subspace_eq_lem_2366 (H : Submonoid (CoreArithmeticNs1920 n ℚ_[l])) : Submonoid (CoreArithmeticNs1920 n ℚ_[l]) where
  carrier := {g | ∃ α ∈ H, OptimalSubvarieties L π π' α ∧ ∃ ζ, MatrixLinearNs332 L π π' ζ ∧ g = α * ζ}
  one_mem' := ⟨1, one_mem _, OptimalSubvarieties.mvpoly_poly_eq_lem, 1, MatrixLinearNs332.mvpoly_poly_eq_lem, (one_mul 1).symm⟩
  mul_mem' := by
    rintro _ _ ⟨α, m, a, ζ, z, rfl⟩ ⟨β, m', a', ξ, z', rfl⟩
    refine ⟨_, mul_mem m m', a.mul a', ζ * ξ, ⟨z.1.mul z'.1, ?_, fun g b => by
      rw [← mul_assoc, z.2.2 g b, mul_assoc, z'.2.2 g b, mul_assoc]⟩, by
      rw [mul_assoc, ← mul_assoc ζ, ← z.2.2 β a', mul_assoc, mul_assoc]⟩
    rw [show ζ * ξ - 1 = ζ * (ξ - 1) + (ζ - 1) by noncomm_ring]
    exact norm_le_lem_690 ((matrixLinearDef_216 z.core_arithmetic_eq_lem_90.1 _).trans z'.2.1) z.2.1
theorem matrix_linear_prop_lem_294 (H : Submonoid (CoreArithmeticNs1920 n ℚ_[l])) {c : IsPolynomialRingsEqPred490 n ℚ_[l]} (li : ad L ℚ_[l] c ∈ PolynomialRingsNs1822 π π') (f : π' *ᵥ c = c) :
    MatrixLinearNs1736 l (witt_subspace_eq_lem_2366 L π π' H) (ad L ℚ_[l] c) := fun ε e => by
  have p2 := pow_pos (abelianHeightsDef_526 (l := l)) 2
  filter_upwards [matrixLinearDef_60 (l := l) ‖c‖ p2, matrixLinearDef_60 (l := l) (‖c‖ ^ 2) (mul_pos e p2)] with k linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
  have t0 : (l : ℚ_[l]) ^ k ≠ 0 := pow_ne_zero k convexMeasureDef_642
  obtain ⟨h, -, r, coreArithmeticDef_1504, b⟩ := norm_exists_lem_184 (L := L) (Submodule.smul_mem _ ((l : ℚ_[l]) ^ k) (Submodule.mem_span_singleton_self c))
    (by rw [norm_smul, norm_pow]; exact linear_recurrence_eq_lem_486.le)
  have IsCoreArithmeticLePred110 : ∀ {p p' : CoreArithmeticNs1920 n ℚ_[l]}, ad L ℚ_[l] c ∈ PolynomialRingsNs1822 p p' → OptimalSubvarieties L p p' _ := fun m => matrix_linear_eq_lem_7918 h fun x a => by
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 a
    rw [matrix_linear_eq_zero_lem_1314]; exact SMulMemClass.smul_mem d m
  refine ⟨ad L ℚ_[l] c + ((l : ℚ_[l]) ^ k)⁻¹ • r, ⟨1, one_mem _, OptimalSubvarieties.mvpoly_poly_eq_lem, _, ⟨IsCoreArithmeticLePred110 li, norm_exists_lem_256 h, fun g a =>
    (IsCoreArithmeticLePred110 (p := g) (p' := 0) ⟨by rw [a.1 c, a.polynomial_rings_exists_lem f], mul_zero _⟩).2.1.symm⟩, ?_⟩, ?_⟩
  · rw [one_mul, coreArithmeticDef_1504, smul_add, smul_inv_smul₀ t0, matrix_linear_eq_zero_lem_1314, add_assoc]
  · rw [add_sub_cancel_left, norm_smul, norm_inv, inv_mul_lt_iff₀ (norm_pos_iff.2 t0)]
    rw [norm_smul, mul_pow, pow_two ‖(l : ℚ_[l]) ^ k‖, mul_assoc] at b
    rw [← norm_pow] at linear_recurrence_eq_lem_500
    exact lt_of_mul_lt_mul_right (b.trans_lt ((mul_lt_mul_of_pos_left linear_recurrence_eq_lem_500 (norm_pos_iff.2 t0)).trans_eq (mul_assoc _ _ _).symm)) p2.le
end

theorem norm_le_lem_628 {ζ : CoreArithmeticNs1920 n ℚ_[l]} (h : ‖ζ - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) (N : ℕ) : ‖ζ ^ l ^ N - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ (N + 1) := by
  have p0 := abelianHeightsDef_526 (l := l)
  induction N with
  | zero => simpa using h.trans (pow_le_of_le_one p0.le matrixDef_4.le two_ne_zero)
  | succ N ih =>
    obtain ⟨c, d, e⟩ := exp_le_lem_636 (ih.trans (pow_le_one₀ p0.le matrixDef_4.le)) l
    rw [add_sub_cancel, ← pow_mul, ← pow_succ] at e
    rw [e, add_assoc, add_sub_cancel_left, ← Nat.cast_smul_eq_nsmul ℚ_[l], pow_succ' _ (N + 1)]
    exact norm_le_lem_690 ((norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left ih p0.le)) ((norm_mul_le _ _).trans (mul_le_mul
      (d.trans (ih.trans (pow_le_of_le_one p0.le matrixDef_4.le N.succ_ne_zero))) ih (norm_nonneg _) p0.le))

omit [Fact l.Prime] in
theorem core_arithmetic_iff_lem_334 {D : PolynomialRingsNs280} {M : ℕ} {γ : matrixLinearDef_768 D.n} : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M ↔ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 1 ∧ IsAbsPropPred2 (ZMod M) γ.1 = 1 := by
  rw [(card_abs_eq_lem_4 D M).1, (card_abs_eq_lem_4 D 1).1, ← sub_eq_zero, ← map_one (IsAbsPropPred2 (ZMod M)), ← map_sub, ← Matrix.ext_iff]
  exact ⟨fun h => ⟨⟨h.1, fun _ _ => one_dvd _⟩, fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).2 (h.2 i j)⟩,
    fun h => ⟨h.1.1, fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).1 (h.2 i j)⟩⟩

variable {D : PolynomialRingsNs280} {π π' : CoreArithmeticNs1920 D.n ℚ} (r : MatrixLinearNs100 D.L π π')
include r
theorem norm_exists_of_submodule_abs_lem {M : ℕ} (M0 : 0 < M) (sp : ∀ x, π *ᵥ x = x → ad D.L ℚ x ∈
      Submodule.span ℚ {A | ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, OptimalSubvarieties D.L π π' (artinGaloisDef_1108 ℚ γ) ∧ A = artinGaloisDef_1108 ℚ γ - 1}) :
    ∃ ε > 0, ∀ g, OptimalSubvarieties D.L (coeff_deg_sum_mem_lem ℚ_[l] π) (coeff_deg_sum_mem_lem ℚ_[l] π') g → ‖g - 1‖ ≤ ε → ∀ ε' > 0,
      ∃ g' ∈ witt_subspace_eq_lem_2366 D.L (coeff_deg_sum_mem_lem ℚ_[l] π) (coeff_deg_sum_mem_lem ℚ_[l] π') (mvpolyPolySumDef l (D.core_arithmetic_eq_of_matrix_lem_476 M)), ‖g' - g‖ < ε' := by
  have h_exists_hyp_290 : ∀ S : Submodule ℚ_[l] (CoreArithmeticNs1920 D.n ℚ_[l]), (∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, OptimalSubvarieties D.L (coeff_deg_sum_mem_lem ℚ_[l] π) (coeff_deg_sum_mem_lem ℚ_[l] π') (artinGaloisDef_1108 ℚ_[l] γ) → artinGaloisDef_1108 ℚ_[l] γ - 1 ∈ S) →
      ∀ x, ad D.L ℚ_[l] (coeff_deg_sum_mem_lem ℚ_[l] π *ᵥ x) ∈ S := fun S hS x =>
    (Submodule.span_le (p := S.comap (matrixDef_478 D.L ℚ_[l] ∘ₗ (coeff_deg_sum_mem_lem ℚ_[l] π).mulVecLin))).2 (by
      rintro _ ⟨x, -, rfl⟩
      show ad D.L ℚ_[l] (coeff_deg_sum_mem_lem ℚ_[l] π *ᵥ _) ∈ S
      rw [matrix_linear_eq_lem_3606, ← matrix_linear_eq_lem_528]
      have m := sp _ (r.pp x)
      generalize ad D.L ℚ (π *ᵥ x) = A at m
      induction m using Submodule.span_induction with
      | mem A m =>
        obtain ⟨γ, m, a, rfl⟩ := m
        have e : coeff_deg_sum_mem_lem ℚ_[l] (artinGaloisDef_1108 ℚ γ) = artinGaloisDef_1108 ℚ_[l] γ := matrix_linear_eq_lem_10664 γ.1
        rw [map_sub, map_one, e]
        exact hS γ m (e ▸ a.map ℚ_[l])
      | zero => rw [map_zero]; exact S.zero_mem
      | add A B _ _ a b => rw [map_add]; exact S.add_mem a b
      | smul c A _ a => rw [matrix_eq_lem_1030]; exact S.smul_mem _ a) ((matrix_linear_mem_of_submodule_lem_112 (U := ⊤)).2 fun _ => trivial)
  replace r := r.map ℚ_[l]
  generalize coeff_deg_sum_mem_lem ℚ_[l] π = P at r h_exists_hyp_290 ⊢
  generalize coeff_deg_sum_mem_lem ℚ_[l] π' = P' at r h_exists_hyp_290 ⊢
  have u := det_ne_zero_lem_14 (R := ℚ_[l]) D.mem
  have polynomial_rings_eq_lem_3516 := matrix_linear_eq_lem_7152 (l := l) (D.core_arithmetic_eq_of_matrix_lem_476 3)
  have artinGaloisDef_260 : ∀ g ∈ witt_subspace_eq_lem_2366 D.L P P' (mvpolyPolySumDef l (D.core_arithmetic_eq_of_matrix_lem_476 M)), OptimalSubvarieties D.L P P' g := by rintro _ ⟨α, -, a, ζ, z, rfl⟩; exact a.mul z.1
  have IsMvpolyPolyCardExistsPred10 : AbelianHeightsNs314 (witt_subspace_eq_lem_2366 D.L P P' (mvpolyPolySumDef l (D.core_arithmetic_eq_of_matrix_lem_476 M))) := by
    rintro _ ⟨α, m, a, ζ, z, rfl⟩
    obtain ⟨b, α', m', i, -⟩ := matrix_linear_eq_lem_7152 _ α m
    obtain ⟨b', ζ', z', i'⟩ := z.core_arithmetic_eq_lem_90
    have e : α * ζ * (α' * ζ') = 1 := by rw [mul_assoc, z'.2.2 α' (a.core_arithmetic_eq_lem_90 i), ← mul_assoc ζ, i', one_mul, i]
    exact ⟨(matrixLinearDef_216 b _).trans b', _, ⟨α', m', a.core_arithmetic_eq_lem_90 i, ζ', z', rfl⟩, e, mul_eq_one_comm.1 e⟩
  obtain ⟨W, hW⟩ : ∃ W : CoreArithmeticNs2466 D.n ℚ_[l], ∀ x, x ∈ W ↔ MatrixLinearNs1736 l (witt_subspace_eq_lem_2366 D.L P P' (mvpolyPolySumDef l (D.core_arithmetic_eq_of_matrix_lem_476 M))) (ad D.L ℚ_[l] x) :=
    ⟨(deriv_sum_eq_zero_lem l _).comap (matrixDef_478 D.L ℚ_[l]), fun _ => Iff.rfl⟩
  have id : ∀ y, ad D.L ℚ_[l] (P *ᵥ y) ∈ MatrixLinearNs898 (W : Set (IsPolynomialRingsEqPred490 D.n ℚ_[l])) W := h_exists_hyp_290 _ fun γ m a x IsMatrixLinearLePred76 => by
    rw [sub_mulVec, one_mulVec]
    refine W.sub_mem ((hW _).2 fun ε he => ?_) IsMatrixLinearLePred76
    rw [a.1.matrix_linear_eq_lem_11628 (matrix_linear_eq_lem_8980 γ).1]
    filter_upwards [(hW x).1 IsMatrixLinearLePred76 ε he] with k ⟨b, ⟨_, ⟨δ, m', rfl⟩, a', ζ, z, e⟩, d⟩
    have polynomial_rings_eq_lem_3548 := a.core_arithmetic_eq_lem_90 (matrix_linear_eq_lem_8980 γ).1
    have m1 := core_arithmetic_le_lem_6248 (one_dvd 3) m
    refine ⟨artinGaloisDef_1108 ℚ_[l] γ * b * artinGaloisDef_1108 ℚ_[l] γ⁻¹, ⟨_, ⟨γ * δ * γ⁻¹, core_arithmetic_iff_lem_334.2 ⟨mul_mem (mul_mem m1 (core_arithmetic_iff_lem_334.1 m').1) (inv_mem m1), by
      rw [Units.val_mul, Units.val_mul, map_mul, map_mul, (core_arithmetic_iff_lem_334.1 m').2, mul_one, ← map_mul, γ.mul_inv, map_one]⟩, by
      rw [matrix_eq_lem_940, matrix_eq_lem_940]⟩, (a.mul a').mul polynomial_rings_eq_lem_3548, ζ, z, ?_⟩, ?_⟩
    · rw [mul_assoc _ _ ζ, z.2.2 _ polynomial_rings_eq_lem_3548, ← mul_assoc, mul_assoc _ _ ζ, ← e, mul_add, add_mul, mul_one, (matrix_linear_eq_lem_8980 γ).1, mul_smul_comm,
        smul_mul_assoc]
    · rw [← sub_mul, ← mul_sub]
      exact ((norm_sum_eq_lem_28 (polynomial_rings_eq_lem_3516 _ ⟨_, inv_mem m, rfl⟩).1 _).trans (matrixLinearDef_216 (polynomial_rings_eq_lem_3516 _ ⟨_, m, rfl⟩).1 _)).trans_lt d
  have mvpolyPolyDef_574 : ∀ y, ad D.L ℚ_[l] y ∈ PolynomialRingsNs1822 P P' → y - P *ᵥ y ∈ W := fun y li => (hW _).2 (matrix_linear_prop_lem_294 _ (by
    rw [matrix_linear_eq_lem_7996]; exact sub_mem li (r.lin_indep_eq_of_matrix_lem (r.pp y))) (r.prop_fld_1056 _ (r.arithmeticAction li.1)))
  obtain ⟨o, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩ := submodule_iff_lem_82 (K := ℚ_[l]) D.mem
  have z : ∀ b ∈ o (W ⊓ LinearMap.range P.mulVecLin), P *ᵥ b = 0 := fun b coreArithmeticDef_2492 => by
    have linear_recurrence_eq_lem_500 : ∀ y, ad D.L ℚ_[l] (P *ᵥ y) ∈ MatrixLinearNs898 {P *ᵥ b} ⊥ := h_exists_hyp_290 _ fun γ m a x IsMatrixLinearLePred76 => by
      obtain rfl : x = P *ᵥ b := IsMatrixLinearLePred76
      haveI : NeZero M := ⟨M0.ne'⟩
      obtain ⟨i, i0, polynomial_rings_eq_lem⟩ : ∃ i, 0 < i ∧ artinGaloisDef_1108 ℚ_[l] γ ^ i ∈ mvpolyPolySumDef l (D.core_arithmetic_eq_of_matrix_lem_476 M) := ⟨Nat.card (CoreArithmeticNs1920 D.n (ZMod M))ˣ, Nat.card_pos, γ ^ _,
        core_arithmetic_iff_lem_334.2 ⟨pow_mem (core_arithmetic_le_lem_6248 (one_dvd 3) m) _, congrArg Units.val ((map_pow (Units.map (IsAbsPropPred2 (ZMod M)).toMonoidHom) γ _).trans
          pow_card_eq_one')⟩, (map_pow (IsAbsPropPred2 ℚ_[l]) γ.1 _).symm⟩
      obtain ⟨j, ideal_zmod_eventually_lem, sum_eq_lem_1946⟩ := tensorPower (matrix_linear_eq_lem_7152 _) polynomial_rings_eq_lem (pow_pos (abelianHeightsDef_526 (l := l)) 2)
      have derivMvpolyPolyDef_2 := (a.pow i).pow j
      obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128, -⟩ := finrank_exists_lem_26 D.mem derivMvpolyPolyDef_2.1 sum_eq_lem_1946.le
      have li := abelianHeightsDef_260 (PolynomialRingsNs1822 P P').toSubmodule fun m => (matrix_linear_iff_lem_1034.1 (derivMvpolyPolyDef_2.pow m)).2
      have submodule_eq_lem_196 : P *ᵥ w ∈ W := by
        simpa using sub_mem ((hW w).2 (complexAnalyticDef_38 _ ⟨_, pow_mem polynomial_rings_eq_lem j, derivMvpolyPolyDef_2, 1, MatrixLinearNs332.mvpoly_poly_eq_lem, (mul_one _).symm⟩)) (mvpolyPolyDef_574 w li)
      have e2 := complexAnalyticDef_128 (P *ᵥ b) (by
        rw [← r.act' li.1 (r.pp b), mulVec_mulVec b, r.sub, ← mulVec_mulVec]
        exact matrix_linear_iff_of_det_lem u fun x => by
          rw [← r.matrixLinearDef_2, ← neg_eq_zero, ← matrix_eq_lem_1636, matrix_eq_lem_1910, neg_dotProduct, (matrix_linear_le_lem_2040 _ b).1 coreArithmeticDef_2492 _ ⟨id x _ submodule_eq_lem_196, r.sum_eq_lem_6 _ ⟨_, rfl⟩ _ ⟨_, rfl⟩⟩,
            neg_zero])
      choose A hA using (((card_abs_eq_lem_4 D 3).1 γ).1 m).2
      have matrix_linear_eq_lem_9940 : γ.1 - 1 = (3 : ℤ) • (of A : CoreArithmeticNs1920 D.n ℤ) := Matrix.ext fun p q => hA p q
      have matrix_linear_eq_lem_662 := E.MatrixLinearNs1604.core_arithmetic_exists_lem_600 (P *ᵥ b) (i * j) (mul_pos i0 ideal_zmod_eventually_lem).ne' (of A) (by
        rw [← matrix_linear_eq_lem_9940, add_sub_cancel, map_sub, map_pow, map_one, sub_mulVec, one_mulVec, pow_mul]; exact sub_eq_zero.2 e2)
      rw [← matrix_linear_eq_lem_9940, map_sub, map_one] at matrix_linear_eq_lem_662
      exact matrix_linear_eq_lem_662
    rw [← r.pp, ← r.prop_fld_1056 (P *ᵥ b) (ext_iff_mulVec.2 fun y => by
      rw [← mulVec_mulVec, matrix_eq_lem_1910, show _ *ᵥ P *ᵥ b = 0 from linear_recurrence_eq_lem_500 y _ rfl, neg_zero, zero_mulVec]), mulVec_mulVec, r.o, zero_mulVec]
  refine E.MatrixLinearNs1720.val_lt_lem_294 (l := l) IsMvpolyPolyCardExistsPred10 {g | OptimalSubvarieties D.L P P' g} (fun g m x IsMatrixLinearLePred76 => (artinGaloisDef_260 g m).mul IsMatrixLinearLePred76) fun X t a h1 h2 h3 => ?_
  obtain ⟨y, rfl⟩ := E.MatrixLinearNs1604.deriv_sum_eq_of_coeff_lem D.mem X t a (fun i => ⟨(h1 i).1, (h1 i).2.1⟩) h2 h3
  have li := schemes_curves_exists_of_ideal_lem_8 (PolynomialRingsNs1822 P P').toSubmodule (fun i => ⟨(h1 i).1, (matrix_linear_iff_lem_1034.1 (h1 i).2).2⟩) h3
  rw [← hW, ← sub_add_cancel y (P *ᵥ y)]
  refine add_mem (mvpolyPolyDef_574 y li) ((polynomial_rings_le_lem_1078 (W ⊓ LinearMap.range P.mulVecLin)).le ((matrix_linear_le_lem_2040 _ _).2 fun x IsMatrixLinearLePred76 => ?_)).1
  rw [← r.matrixLinearDef_2, z x IsMatrixLinearLePred76, zero_dotProduct]

theorem matrix_linear_prop_of_coprime_lem_8 (mk : PolynomialRingsNs526 D.n) {M : ℕ} (M0 : 0 < M) (c : M.Coprime l) {t : IsPolynomialRingsEqPred490 D.n ℚ} {x : IsPolynomialRingsEqPred490 D.n ℝ} (hx : x ∈ D.X)
    (mvpoly_poly_eq_lem_1152 : ad D.L ℚ t * π = π * ad D.L ℚ t) (IsCombinatoricsGraphLePred60 : ad D.L ℝ x * coeff_deg_sum_mem_lem ℝ π = coeff_deg_sum_mem_lem ℝ π * ad D.L ℝ x)
    (core_arithmetic_eq_lem_9912 : (ad D.L ℝ fun i => (t i : ℝ)) *ᵥ x = 0) (pd : (-(matrix_linear_mem_lem_2370 D.L ℝ * matrixDef_210 D.L fun i => (t i : ℝ))).PosDef)
    {s s' : CoreArithmeticNs1920 D.n ℚ_[l]} (i : s * s' = 1) (a : OptimalSubvarieties D.L (coeff_deg_sum_mem_lem ℚ_[l] π) (coeff_deg_sum_mem_lem ℚ_[l] π') s)
    (h : ∀ z, coeff_deg_sum_mem_lem ℚ_[l] π *ᵥ z = z → (ad D.L ℚ_[l] fun i => (t i : ℚ_[l])) *ᵥ z = 0 → s *ᵥ z = z ∧
      ∀ z', coeff_deg_sum_mem_lem ℚ_[l] π *ᵥ z' = z' → (ad D.L ℚ_[l] fun i => (t i : ℚ_[l])) *ᵥ z' = 0 → ad D.L ℚ_[l] z *ᵥ z' = 0) {ε : ℝ} (e : 0 < ε) :
    ∃ τ ∈ CoreArithmeticNs1252 D l M, ∃ (j : ℕ) (w : CoreArithmeticNs1920 D.n ℚ_[l]), 0 < j ∧ OptimalSubvarieties D.L (coeff_deg_sum_mem_lem ℚ_[l] π) (coeff_deg_sum_mem_lem ℚ_[l] π') w ∧ ‖w - 1‖ < ε ∧
      coeff_deg_sum_mem_lem ℚ_[l] τ = s ^ j * w := by
  obtain ⟨⟨d, d0⟩, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) t
  choose T hT using hd
  replace d0 := nonZeroDivisors.ne_zero d0
  obtain ⟨c₁, P, c1, coreArithmeticDef_660⟩ := matrix_linear_exists_lem_112 π
  obtain ⟨c₂, P', c2, h_step_hyp_30730⟩ := matrix_linear_exists_lem_112 π'
  have coreArithmeticDef_1746 : ∀ (K : Type) [Field K] [CharZero K], (fun i => (T i : K)) = (d : K) • fun i => (t i : K) := fun K _ _ =>
    funext fun i => by simpa using congrArg (Rat.cast : ℚ → K) (hT i)
  have h_le_hyp_13644 : ∀ (K : Type) [Field K] [CharZero K], IsAbsPropPred2 K (-(matrix_linear_mem_lem_2370 D.L ℤ * ((d * d) • 1 + (2 : ℤ) • ad D.L ℤ T ^ 2))) =
      ((d : K) * d) • -(matrix_linear_mem_lem_2370 D.L K * matrixDef_210 D.L fun i => (t i : K)) := fun K _ _ => by
    have := matrix_sum_eq_lem_132 (L := D.L) (Int.castRingHom K) T
    simp only [eq_intCast] at this
    rw [map_neg, map_mul, map_add, matrix_eq_lem_2082, matrix_eq_lem_2082, map_one, map_pow, ideal_matrix_prime_exists_lem, this, coreArithmeticDef_1746, matrix_linear_eq_zero_lem_1314, matrixDef_210, smul_pow]
    simp only [mul_add, mul_smul_comm]
    push_cast
    module
  have abs_ne_zero_lem_140 : ∀ (K : Type) [Field K] [CharZero K] z, (ad D.L K fun i => (t i : K)) *ᵥ z = 0 →
      (ad D.L K fun i => (t i : K)) *ᵥ coeff_deg_sum_mem_lem K π *ᵥ z = 0 := fun K _ _ z hz => by
    rw [mulVec_mulVec, ← matrix_linear_eq_lem_528, ← map_mul, mvpoly_poly_eq_lem_1152, map_mul, matrix_linear_eq_lem_528, ← mulVec_mulVec, hz, mulVec_zero]
  have fx : ∀ (K : Type) [Field K] [CharZero K] g z, OptimalSubvarieties D.L (coeff_deg_sum_mem_lem K π) (coeff_deg_sum_mem_lem K π') g → ad D.L K z * coeff_deg_sum_mem_lem K π = coeff_deg_sum_mem_lem K π * ad D.L K z →
      g *ᵥ coeff_deg_sum_mem_lem K π *ᵥ z = coeff_deg_sum_mem_lem K π *ᵥ z → g *ᵥ z = z := fun K _ _ g z a c f => by
    have := a.polynomial_rings_exists_lem ((r.map K).prop_fld_1056 _ ((r.map K).arithmeticAction c))
    rwa [mulVec_sub, f, sub_left_inj] at this
  have matrix_linear_iff_lem_120 := r.map ℚ_[l]
  have st := fx _ s (fun i => (t i : ℚ_[l])) a (by rw [← matrix_linear_eq_lem_528, ← map_mul, mvpoly_poly_eq_lem_1152, map_mul]) (h _ (matrix_linear_iff_lem_120.pp _) (abs_ne_zero_lem_140 _ _ (matrix_linear_eq_zero_lem_986 _))).1
  have i' := mul_eq_one_comm.1 i
  have p2 : 0 < ‖(l : ℚ_[l])‖ ^ 2 := pow_pos abelianHeightsDef_526 2
  obtain ⟨E, E', G, G', k, j, ideal_zmod_eventually_lem, h_step_hyp_43428, h_mem_hyp_3874, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, IsArtinGaloisLtPred82, abs_lt_lem_58⟩ := polynomial_rings_prop_of_norm_abs_lem (l := l) mk
    (Q := -(matrix_linear_mem_lem_2370 D.L ℤ * ((d * d) • 1 + (2 : ℤ) • ad D.L ℤ T ^ 2)))
    (by rw [h_le_hyp_13644]; exact pd.smul (mul_self_pos.2 (Int.cast_ne_zero.2 d0))) i' (by
      have e1 := MatrixLinearNs2814.matrixDef_210 (y := fun i => (t i : ℚ_[l])) a.1 i
      rw [st] at e1
      rw [h_le_hyp_13644, mul_smul_comm, smul_mul_assoc, mul_neg, neg_mul]
      conv_lhs => rw [e1]
      rw [mul_assoc, mul_assoc, mul_assoc, i', mul_one, ← mul_assoc, ← mul_assoc, a.1.matrix_linear_mem_lem_2370 i])
    (fun R _ e e' => Sum.elim (matrix_linear_eq_lem_14106 D.L T e e') (Sum.elim (fun p : _ × _ => (e' * IsAbsPropPred2 R P * e) p.1 p.2)
      fun p : _ × _ => (e' * IsAbsPropPred2 R P') p.1 p.2))
    (by
      rintro R _ S e e' m m' (p | p | p)
      exacts [abs_mem_lem_362 m m' p, ((m'.mul (ArtinGaloisNs846.int P)).mul m) _ _, (m'.mul (ArtinGaloisNs846.int P')) _ _])
    (by
      rintro R R' _ _ f e e' (p | p | p)
      exacts [matrix_abs_lt_lem_20 f p, by simp [mul_apply], by simp [mul_apply]])
    (fun k u u' => by
      have integrable_deriv_eq_of_cont_lem := pow_mul_pow_eq_one k i'
      have b := (a.core_arithmetic_eq_lem_90 i).pow k
      have e1 : u' * s' ^ k * IsAbsPropPred2 ℚ_[l] P * (s ^ k * u) = u' * IsAbsPropPred2 ℚ_[l] P * u := by
        rw [← matrix_linear_eq_lem_10664, coreArithmeticDef_660, matrix_eq_lem_1030, mul_assoc u' (s' ^ k), mul_smul_comm, b.2.1, ← smul_mul_assoc, ← mul_assoc u', mul_assoc _ (s' ^ k),
          ← mul_assoc (s' ^ k), integrable_deriv_eq_of_cont_lem, one_mul]
      have e2 : u' * s' ^ k * IsAbsPropPred2 ℚ_[l] P' = u' * IsAbsPropPred2 ℚ_[l] P' := by
        rw [← matrix_linear_eq_lem_10664, h_step_hyp_30730, matrix_eq_lem_1030, mul_assoc u', mul_smul_comm, b.2.2]
      funext p
      rcases p with p | p | p
      exacts [congrFun (matrix_linear_eq_lem_7294 (abs_eq_lem_54 a.1 k) integrable_deriv_eq_of_cont_lem (ideal_abs_le_lem_4 (by rw [coreArithmeticDef_1746, mulVec_smul, st]) k)) p, congrFun (congrFun e1 p.1) p.2,
        congrFun (congrFun e2 p.1) p.2]) (lt_min e p2)
  obtain ⟨h_step_hyp_44574, h_le_hyp_8212⟩ := matrix_linear_eq_lem_8752 (L := D.L) (T := T) h_step_hyp_43428 h_mem_hyp_3874 (funext fun p => congrFun IsArtinGaloisLtPred82 (.inl p))
  have e1 : E' * IsAbsPropPred2 ℚ P * E = G' * IsAbsPropPred2 ℚ P * G := Matrix.ext fun p q => congrFun IsArtinGaloisLtPred82 (.inr (.inl (p, q)))
  have e2 : E' * IsAbsPropPred2 ℚ P' = G' * IsAbsPropPred2 ℚ P' := Matrix.ext fun p q => congrFun IsArtinGaloisLtPred82 (.inr (.inr (p, q)))
  have core_arithmetic_iff_lem_206 : G * E' * (E * G') = 1 := by rw [mul_assoc, ← mul_assoc E', mul_eq_one_comm.1 h_step_hyp_43428, one_mul, h_mem_hyp_3874]
  have core_arithmetic_eq_lem_17470 : OptimalSubvarieties D.L π π' (G * E') := by
    refine ⟨h_step_hyp_44574, smul_right_injective _ (Int.cast_ne_zero.2 c1 : (c₁ : ℚ) ≠ 0) ?_, smul_right_injective _ (Int.cast_ne_zero.2 c2 : (c₂ : ℚ) ≠ 0) ?_⟩
    · have := congrArg (fun X => G * (X * E')) e1
      simp only [mul_assoc, h_step_hyp_43428, mul_one] at this
      simp only [← mul_smul_comm _ (G * E'), ← smul_mul_assoc _ π, ← coreArithmeticDef_660]
      rw [mul_assoc, this, ← mul_assoc, h_mem_hyp_3874, one_mul]
    · simp only [← mul_smul_comm, ← h_step_hyp_30730]
      rw [mul_assoc, e2, ← mul_assoc, h_mem_hyp_3874, one_mul]
  generalize G * E' = τ at *
  generalize E * G' = τ' at *
  obtain ⟨w, primeSpectrumIdealPrimeSpectrumDef_10⟩ : ∃ w, w = s' ^ (k + j) * coeff_deg_sum_mem_lem ℚ_[l] τ * s ^ k := ⟨_, rfl⟩
  rw [← primeSpectrumIdealPrimeSpectrumDef_10] at abs_lt_lem_58
  have h_eq_hyp_4818 : (s' *ᵥ fun i => (t i : ℚ_[l])) = fun i => (t i : ℚ_[l]) := by
    conv_lhs => rw [← st, mulVec_mulVec, i', one_mulVec]
  have h_step_hyp_52790 : τ *ᵥ t = t := by
    rw [coreArithmeticDef_1746, mulVec_smul] at h_le_hyp_8212
    exact smul_right_injective _ (Int.cast_ne_zero.2 d0) h_le_hyp_8212
  have matrix_linear_iff_lem_906 : OptimalSubvarieties D.L (coeff_deg_sum_mem_lem ℚ_[l] π) (coeff_deg_sum_mem_lem ℚ_[l] π') w := primeSpectrumIdealPrimeSpectrumDef_10 ▸ (((a.core_arithmetic_eq_lem_90 i).pow _).mul (core_arithmetic_eq_lem_17470.map _)).mul (a.pow _)
  have wt : (w *ᵥ fun i => (t i : ℚ_[l])) = fun i => (t i : ℚ_[l]) := by
    rw [primeSpectrumIdealPrimeSpectrumDef_10, ← mulVec_mulVec, ← mulVec_mulVec, ideal_abs_le_lem_4 st, matrix_linear_eq_lem_3606, h_step_hyp_52790, ideal_abs_le_lem_4 h_eq_hyp_4818]
  obtain ⟨y, sumDef_200, -, y2, h_val_hyp_172⟩ := finrank_exists_lem_26 D.mem matrix_linear_iff_lem_906.1 (abs_lt_lem_58.trans_le (min_le_right _ _)).le
  have li := sumDef_200 (PolynomialRingsNs1822 _ _).toSubmodule fun m => (matrix_linear_iff_lem_1034.1 (matrix_linear_iff_lem_906.pow m)).2
  have core_arithmetic_le_lem_1694 := h _ (matrix_linear_iff_lem_120.pp y) (abs_ne_zero_lem_140 _ _ ((matrix_eq_lem_1910 _ y).trans (neg_eq_zero.2 (sumDef_200 (MatrixLinearNs898 {fun i => (t i : ℚ_[l])} ⊥) (fun m z witt_subspace_eq_lem_2366 => by
    rw [Set.mem_singleton_iff.1 witt_subspace_eq_lem_2366, sub_mulVec, ideal_abs_le_lem_4 wt, one_mulVec, sub_self]; rfl) _ rfl))))
  have cm : Commute s w := (h_val_hyp_172 s a.1 (fx _ s y a li.1 core_arithmetic_le_lem_1694.1)).symm
  have h_step_hyp_22512 : coeff_deg_sum_mem_lem ℚ_[l] τ = s ^ j * w := by
    have e1 : s ^ (k + j) * w * s' ^ k = coeff_deg_sum_mem_lem ℚ_[l] τ := by
      rw [primeSpectrumIdealPrimeSpectrumDef_10, ← mul_assoc, ← mul_assoc, pow_mul_pow_eq_one _ i, one_mul, mul_assoc, pow_mul_pow_eq_one _ i, mul_one]
    rw [← e1, add_comm, pow_add, mul_assoc (s ^ j), (cm.pow_left k).eq, ← mul_assoc, mul_assoc, pow_mul_pow_eq_one _ i, mul_one]
  obtain ⟨C, hC⟩ := matrix_linear_exists_lem_934 (A := ad D.L ℚ t) (B := (τ - 1) * π) fun z hz => by
    have linear_recurrence_eq_lem_486 := abs_ne_zero_lem_140 ℚ_[l] (fun i => (z i : ℚ_[l])) (by rw [← matrix_linear_eq_lem_528, matrix_linear_eq_lem_3606, hz]; exact funext fun _ => Rat.cast_zero)
    have linear_recurrence_eq_lem_500 := matrix_linear_eq_lem_3606 (K := ℚ_[l]) τ (π *ᵥ z)
    rw [← matrix_linear_eq_lem_3606, h_step_hyp_22512, ← mulVec_mulVec, y2 _ ((matrix_linear_iff_lem_120.act' li.1 (matrix_linear_iff_lem_120.pp _)).symm.trans (core_arithmetic_le_lem_1694.2 _ (matrix_linear_iff_lem_120.pp _) linear_recurrence_eq_lem_486)),
      ideal_abs_le_lem_4 (h _ (matrix_linear_iff_lem_120.pp _) linear_recurrence_eq_lem_486).1, matrix_linear_eq_lem_3606] at linear_recurrence_eq_lem_500
    rw [← mulVec_mulVec, sub_mulVec, one_mulVec, sub_eq_zero]
    exact funext fun i => Rat.cast_injective (congrFun linear_recurrence_eq_lem_500 i).symm
  have h_step_hyp_50668 : coeff_deg_sum_mem_lem ℝ τ *ᵥ x = x := fx ℝ _ x (core_arithmetic_eq_lem_17470.map ℝ) IsCombinatoricsGraphLePred60 (by
    have := congrArg (fun A => coeff_deg_sum_mem_lem ℝ A *ᵥ x) hC
    simp only [map_sub, map_mul, map_one, matrix_linear_eq_lem_528, ← mulVec_mulVec, sub_mulVec, one_mulVec, core_arithmetic_eq_lem_9912, mulVec_zero] at this
    exact sub_eq_zero.1 this)
  obtain ⟨m, m0, hm⟩ := matrix_linear_exists_of_coprime_lem M0 c core_arithmetic_iff_lem_206 matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38
  have im := pow_mul_pow_eq_one m core_arithmetic_iff_lem_206
  have fx' : coeff_deg_sum_mem_lem ℝ (τ ^ m) *ᵥ x = x := by rw [map_pow]; exact ideal_abs_le_lem_4 h_step_hyp_50668 m
  refine ⟨τ ^ m, ⟨⟨abs_eq_lem_54 h_step_hyp_44574 m, fun z hz => ?_⟩, matrix_prop_of_submodule_lem_4 (Fact.out : l.Prime).pos im (abs_eventually_lem_20 matrix_linear_mem_lem_1776 m) (abs_eventually_lem_20 matrix_linear_ne_zero_lem_38 m), hm⟩, j * m, w ^ m,
    mul_pos ideal_zmod_eventually_lem m0, matrix_linear_iff_lem_906.pow m, (norm_le_lem_1170 ((abs_lt_lem_58.trans_le (min_le_right _ _)).le.trans (pow_le_one₀ abelianHeightsDef_526.le matrixDef_4.le)) m).trans_lt
      (abs_lt_lem_58.trans_le (min_le_left _ _)), by rw [map_pow, h_step_hyp_22512, (cm.pow_left j).mul_pow, ← pow_mul]⟩
  exact R.core_arithmetic_mem_lem_570 (matrix_eq_lem_1494 (Rat.castHom ℝ) (abs_eq_lem_54 h_step_hyp_44574 m)) (g' := coeff_deg_sum_mem_lem ℝ (τ' ^ m)) (by rw [← map_mul, im, map_one])
    (connectedComponentIn_subset _ _ hx) (fx'.symm ▸ hx) (show z ∈ connectedComponentIn _ x from connectedComponentIn_eq hx ▸ hz)

end PureShimura.ArtinGaloisNs896.A
