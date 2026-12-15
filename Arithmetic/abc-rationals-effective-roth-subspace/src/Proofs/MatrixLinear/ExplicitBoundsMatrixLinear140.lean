import Mathlib
import Proofs.CoreArithmetic.ExplicitBoundsCoreArithmeticNs1364

noncomputable section

namespace ExplicitBounds

open Polynomial

section
variable {R : Type} [CommRing R]

def matrixLinearDef_140 (a N : ℕ) : ℕ := (N - 1 + 1) * (a * N + 1) + (2 * N + 1) * (2 * a * N + 1)

def matrixDef_850 (a N : ℕ) : ℕ := (N - 1 + 1) * (a * N + 1) + (N - 1 + 1) * (a * N + 1)

def matrixDef_782 (a N : ℕ) (G : R[X][X]) :
    Matrix (Fin ((3 * N + 1) * (3 * a * N + 1))) (Fin (matrixLinearDef_140 a N)) R := fun o c =>
  polynomialRingsDef_182
    (Fin.addCases (motive := fun _ => R[X][X])
      (fun matrix_linear_eq_lem_2250 => derivDef_120 G (polynomial_rings_prop_lem_984 (IsMatrixLinearLePred90 (N - 1) (a * N) matrix_linear_eq_lem_2250)))
      (fun mvpolyPolyDef_574 => -(G * polynomial_rings_prop_lem_984 (IsMatrixLinearLePred90 (2 * N) (2 * a * N) mvpolyPolyDef_574))) c)
    (IsMatrixLinearLePred90 (3 * N) (3 * a * N) o)

def matrixDef_50 (a N : ℕ) (G : R[X][X]) :
    Matrix (Fin ((2 * N + 1) * (2 * a * N + 1))) (Fin (matrixDef_850 a N)) R := fun o c =>
  polynomialRingsDef_182
    (Fin.addCases (motive := fun _ => R[X][X])
      (fun artinGaloisDef_132 => polynomial_rings_prop_lem_984 (IsMatrixLinearLePred90 (N - 1) (a * N) artinGaloisDef_132) * G)
      (fun ideal_norm_ideal_iff_lem => polynomial_rings_prop_lem_984 (IsMatrixLinearLePred90 (N - 1) (a * N) ideal_norm_ideal_iff_lem) * derivative G) c)
    (IsMatrixLinearLePred90 (2 * N) (2 * a * N) o)

theorem matrix_linear_prop_lem_160 {S : Type} [CommRing S] (ψ : R[X] →+* S[X]) {m n : ℕ} (f₁ : Fin m → R[X][X])
    (f₂ : Fin n → R[X][X]) (c : Fin (m + n)) :
    (Fin.addCases (motive := fun _ => R[X][X]) f₁ f₂ c).map ψ =
      Fin.addCases (motive := fun _ => S[X][X]) (fun i => (f₁ i).map ψ) (fun i => (f₂ i).map ψ)
        c := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) c <;> simp

theorem matrix_linear_eq_lem_10780 {K : Type} [CommRing K] (φ : R →+* K) (a N : ℕ) (G : R[X][X]) :
    (matrixDef_782 a N G).map φ = matrixDef_782 a N (G.map (mapRingHom φ)) := by
  ext o c
  simp only [Matrix.map_apply, matrixDef_782]
  rw [← matrix_linear_eq_lem_9868]
  erw [matrix_linear_prop_lem_160]
  simp only [matrix_linear_eq_lem_12978, artin_galois_eq_lem_3842, Polynomial.map_neg, Polynomial.map_mul]

theorem matrix_linear_eq_lem_472 {K : Type} [CommRing K] (φ : R →+* K) (a N : ℕ)
    (G : R[X][X]) :
    (matrixDef_50 a N G).map φ =
      matrixDef_50 a N (G.map (mapRingHom φ)) := by
  ext o c
  simp only [Matrix.map_apply, matrixDef_50]
  rw [← matrix_linear_eq_lem_9868]
  erw [matrix_linear_prop_lem_160]
  simp only [artin_galois_eq_lem_3842, Polynomial.map_mul, derivative_map]

theorem matrix_linear_eq_lem_5608 (a N : ℕ) (G : R[X][X]) (v : Fin (matrixLinearDef_140 a N) → R)
    (o : Fin ((3 * N + 1) * (3 * a * N + 1))) :
    (matrixDef_782 a N G).mulVec v o =
      polynomialRingsDef_182 (derivDef_120 G (coreArithmeticDef_906 (N - 1) (a * N) (2 * N) (2 * a * N) v) -
          G * coreArithmeticDef_1452 (N - 1) (a * N) (2 * N) (2 * a * N) v)
        (IsMatrixLinearLePred90 (3 * N) (3 * a * N) o) := by
  change ∑ c : Fin ((N - 1 + 1) * (a * N + 1) + (2 * N + 1) * (2 * a * N + 1)),
    matrixDef_782 a N G o c * v c = _
  rw [Fin.sum_univ_add]
  simp only [matrixDef_782, Fin.addCases_left, Fin.addCases_right, coreArithmeticDef_906, coreArithmeticDef_1452,
    sumDef_420, sum_mem_lem_1392, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib,
    matrix_linear_eq_lem_4354, sum_mem_lem_796, matrix_linear_eq_zero_lem_834, mul_left_comm G, coeff_eq_lem_410]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => by ring

theorem deriv_eq_lem_364 (a N : ℕ) (G : R[X][X])
    (v : Fin (matrixDef_850 a N) → R) (o : Fin ((2 * N + 1) * (2 * a * N + 1))) :
    (matrixDef_50 a N G).mulVec v o =
      polynomialRingsDef_182 (coreArithmeticDef_906 (N - 1) (a * N) (N - 1) (a * N) v * G +
          coreArithmeticDef_1452 (N - 1) (a * N) (N - 1) (a * N) v * derivative G)
        (IsMatrixLinearLePred90 (2 * N) (2 * a * N) o) := by
  change ∑ c : Fin ((N - 1 + 1) * (a * N + 1) + (N - 1 + 1) * (a * N + 1)),
    matrixDef_50 a N G o c * v c = _
  rw [Fin.sum_univ_add]
  simp only [matrixDef_50, Fin.addCases_left, Fin.addCases_right, coreArithmeticDef_906,
    coreArithmeticDef_1452, sumDef_420, Finset.sum_mul, mul_assoc, matrix_linear_eq_lem_4354, sum_mem_lem_796]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_ <;> rw [coeff_eq_lem_410, mul_comm]

end

private theorem deriv_prop_lem_18 {R : Type} [CommRing R] {A T : ℕ} {u : R[X][X]}
    (h : CoreArithmeticNs1364 A T u) : CoreArithmeticNs1364 (A - 1) T (derivative u) :=
  ⟨(natDegree_derivative_le u).trans (Nat.sub_le_sub_right h.1 1), h.mvpoly_poly_deriv_mem_lem.2⟩

section
variable {K : Type} [Field K]
variable {a N : ℕ} {G : K[X][X]}

theorem matrix_linear_prop_lem_1498 (hG : CoreArithmeticNs1364 N (a * N) G) {u w : K[X][X]}
    (hu : CoreArithmeticNs1364 (N - 1) (a * N) u) (hw : CoreArithmeticNs1364 (2 * N) (2 * a * N) w) :
    CoreArithmeticNs1364 (3 * N) (3 * a * N) (derivDef_120 G u - G * w) := by
  have hg := hG.mvpoly_poly_deriv_mem_lem
  have hu' : CoreArithmeticNs1364 (2 * N) (2 * a * N) (mvpolyPolyDetDef_2 G u) :=
    ((hg.mul hu.derivSuppCoeffDef).mono (by omega) (by ring_nf; rfl)).core_arithmetic_prop_lem_12
      ((hG.derivSuppCoeffDef.mul hu.mvpoly_poly_deriv_mem_lem).mono (by omega) (by ring_nf; rfl))
  have hg' : CoreArithmeticNs1364 (2 * N) (2 * a * N) (mvpolyPolyDetDef_2 G (derivative G)) :=
    ((hg.mul hg.derivSuppCoeffDef).mono (by omega) (by ring_nf; rfl)).core_arithmetic_prop_lem_12
      ((hG.derivSuppCoeffDef.mul hg.mvpoly_poly_deriv_mem_lem).mono (by omega) (by ring_nf; rfl))
  exact (((hg.mul hu').mono (by omega) (by ring_nf; rfl)).core_arithmetic_prop_lem_12
    ((hu.mul hg').mono (by omega) (by ring_nf; rfl))).core_arithmetic_prop_lem_12
      ((hG.mul hw).mono (by omega) (by ring_nf; rfl))

theorem deriv_prop_lem_6 (hG : CoreArithmeticNs1364 N (a * N) G) {x y : K[X][X]}
    (hx : CoreArithmeticNs1364 (N - 1) (a * N) x) (hy : CoreArithmeticNs1364 (N - 1) (a * N) y) :
    CoreArithmeticNs1364 (2 * N) (2 * a * N) (x * G + y * derivative G) :=
  ((hx.mul hG).mono (by omega) (by ring_nf; rfl)).add
    ((hy.mul hG.mvpoly_poly_deriv_mem_lem).mono (by omega) (by ring_nf; rfl))

theorem matrix_linear_iff_lem_1202 (hG : CoreArithmeticNs1364 N (a * N) G)
    (v : Fin (matrixLinearDef_140 a N) → K) :
    (matrixDef_782 a N G).mulVec v = 0 ↔
      IsDerivCoeffEqPred G (coreArithmeticDef_906 (N - 1) (a * N) (2 * N) (2 * a * N) v)
        (coreArithmeticDef_1452 (N - 1) (a * N) (2 * N) (2 * a * N) v) := by
  refine ⟨fun h => sub_eq_zero.mp ?_, fun h => funext fun o => ?_⟩
  · refine core_arithmetic_eq_zero_lem_532 (matrix_linear_prop_lem_1498 hG (core_arithmetic_prop_lem_1350 v)
      (core_arithmetic_prop_lem_3630 v)) fun o => ?_
    rw [← matrix_linear_eq_lem_5608, h, Pi.zero_apply]
  · rw [matrix_linear_eq_lem_5608, sub_eq_zero.mpr h, sum_eq_zero_lem_220, Pi.zero_apply]

theorem deriv_iff_lem_24 (hG : CoreArithmeticNs1364 N (a * N) G)
    (v : Fin (matrixDef_850 a N) → K) :
    (matrixDef_50 a N G).mulVec v = 0 ↔
      coreArithmeticDef_906 (N - 1) (a * N) (N - 1) (a * N) v * G +
        coreArithmeticDef_1452 (N - 1) (a * N) (N - 1) (a * N) v * derivative G = 0 := by
  refine ⟨fun h => ?_, fun h => funext fun o => ?_⟩
  · refine core_arithmetic_eq_zero_lem_532 (deriv_prop_lem_6 hG (core_arithmetic_prop_lem_1350 v)
      (core_arithmetic_prop_lem_3630 v)) fun o => ?_
    rw [← deriv_eq_lem_364, h, Pi.zero_apply]
  · rw [deriv_eq_lem_364, h, sum_eq_zero_lem_220, Pi.zero_apply]

theorem finrank_eq_of_matrix_lem_10 {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) :
    M.rank + Module.finrank K (LinearMap.ker M.mulVecLin) = n := by
  rw [Matrix.rank, LinearMap.finrank_range_add_finrank_ker, Module.finrank_fin_fun]

theorem finrank_le_of_lin_indep_submodule_lem {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (p : Submodule K V) {x y : V} (hx : x ∈ p) (hy : y ∈ p) (hli : LinearIndependent K ![x, y]) :
    2 ≤ Module.finrank K p := by
  have h := Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr
    (Fin.forall_fin_two.mpr ⟨hx, hy⟩)) : Submodule.span K (Set.range ![x, y]) ≤ p)
  rwa [finrank_span_eq_card hli, Fintype.card_fin] at h

theorem finrank_le_of_submodule_lem_2 {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (p : Submodule K V) {x : V} (hx : x ∈ p) (h0 : x ≠ 0) : 1 ≤ Module.finrank K p := by
  have h := Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
  rwa [finrank_span_singleton h0] at h

end

theorem deriv_exists_lem_12 :
    ∀ (a N : ℕ) (R : Type) [CommRing R] (G : R[X][X]) (K : Type) [Field K] (φ : R →+* K), 1 ≤ N →
      CoreArithmeticNs1364 N (a * N) (G.map (mapRingHom φ)) →
      ((∀ u w : K[X][X], CoreArithmeticNs1364 (N - 1) (a * N) u → CoreArithmeticNs1364 (2 * N) (2 * a * N) w →
        IsDerivCoeffEqPred (G.map (mapRingHom φ)) u w →
          w = 0 ∧ ∃ c : K, u = C (C c) * derivative (G.map (mapRingHom φ))) →
        matrixLinearDef_140 a N ≤ ((matrixDef_782 a N G).map φ).rank + 1) ∧
      (derivative (G.map (mapRingHom φ)) ≠ 0 → ∀ u w : K[X][X], CoreArithmeticNs1364 (N - 1) (a * N) u →
        CoreArithmeticNs1364 (2 * N) (2 * a * N) w →
        IsDerivCoeffEqPred (G.map (mapRingHom φ)) u w → (w ≠ 0 ∨ ∀ c : K, u ≠ C (C c) * derivative
          (G.map (mapRingHom φ))) →
        ((matrixDef_782 a N G).map φ).rank + 2 ≤ matrixLinearDef_140 a N) ∧
      ((∀ x y : K[X][X], CoreArithmeticNs1364 (N - 1) (a * N) x → CoreArithmeticNs1364 (N - 1) (a * N) y →
          x * G.map (mapRingHom φ) + y * derivative (G.map (mapRingHom φ)) = 0 → x = 0 ∧ y = 0) →
        matrixDef_850 a N ≤ ((matrixDef_50 a N G).map φ).rank) ∧
      (∀ x y : K[X][X], CoreArithmeticNs1364 (N - 1) (a * N) x → CoreArithmeticNs1364 (N - 1) (a * N) y →
        x * G.map (mapRingHom φ) + y * derivative (G.map (mapRingHom φ)) = 0 → (x ≠ 0 ∨ y ≠ 0) →
        ((matrixDef_50 a N G).map φ).rank < matrixDef_850 a N) := by
  intro a N R _ G K _ φ _ hG
  rw [matrix_linear_eq_lem_10780, matrix_linear_eq_lem_472]
  set H := G.map (mapRingHom φ)
  have h_step_hyp_58972 := finrank_eq_of_matrix_lem_10 (matrixDef_782 a N H)
  have h_step_hyp_44050 := finrank_eq_of_matrix_lem_10 (matrixDef_50 a N H)
  have matrix_iff_lem_44 : ∀ v, v ∈ LinearMap.ker (matrixDef_782 a N H).mulVecLin ↔
      IsDerivCoeffEqPred H (coreArithmeticDef_906 (N - 1) (a * N) (2 * N) (2 * a * N) v)
        (coreArithmeticDef_1452 (N - 1) (a * N) (2 * N) (2 * a * N) v) := fun v => by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, matrix_linear_iff_lem_1202 hG]
  have matrix_linear_exists_of_matrix_inj_lem_2 : ∀ v, v ∈ LinearMap.ker (matrixDef_50 a N H).mulVecLin ↔
      coreArithmeticDef_906 (N - 1) (a * N) (N - 1) (a * N) v * H +
        coreArithmeticDef_1452 (N - 1) (a * N) (N - 1) (a * N) v * derivative H = 0 := fun v => by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, deriv_iff_lem_24 hG]
  have hg := deriv_prop_lem_18 hG
  set g : Fin (matrixLinearDef_140 a N) → K :=
    matrixDef_766 (N - 1) (a * N) (2 * N) (2 * a * N) (derivative H) 0
  have h_mem_hyp_2438 : g ∈ LinearMap.ker (matrixDef_782 a N H).mulVecLin := by
    refine (matrix_iff_lem_44 g).mpr ?_
    rw [core_arithmetic_eq_lem_18312 _ hg, core_arithmetic_eq_lem_3252 _ core_arithmetic_eq_lem_12120, IsDerivCoeffEqPred,
      deriv_eq_zero_lem_126, mul_zero]
  refine ⟨fun h => ?_, fun hd u w hu hw hR coeff_ne_zero_of_val_lem => ?_, fun h => ?_, fun x y hx hy hxy coeff_ne_zero_of_val_lem => ?_⟩
  · have hle : LinearMap.ker (matrixDef_782 a N H).mulVecLin ≤ K ∙ g := fun v core_arithmetic_eq_lem_15176 => by
      obtain ⟨hw0, c, hc⟩ := h _ _ (core_arithmetic_prop_lem_1350 v) (core_arithmetic_prop_lem_3630 v) ((matrix_iff_lem_44 v).mp core_arithmetic_eq_lem_15176)
      have e := core_arithmetic_eq_lem_10814 (A := N - 1) (T := a * N) (A' := 2 * N)
        (T' := 2 * a * N) v
      rw [hc, hw0, ← mul_zero (C (C c)), ← core_arithmetic_eq_lem_7238] at e
      exact Submodule.mem_span_singleton.mpr ⟨c, e⟩
    have := (Submodule.finrank_mono hle).trans (finrank_span_le_card ({g} : Set _))
    simp only [Set.toFinset_singleton, Finset.card_singleton] at this
    omega
  · set p : Fin (matrixLinearDef_140 a N) → K := matrixDef_766 (N - 1) (a * N) (2 * N) (2 * a * N) u w
    have core_arithmetic_eq_lem_15176 : p ∈ LinearMap.ker (matrixDef_782 a N H).mulVecLin :=
      (matrix_iff_lem_44 p).mpr (by rwa [core_arithmetic_eq_lem_18312 _ hu, core_arithmetic_eq_lem_3252 _ hw])
    have hli : LinearIndependent K ![p, g] := by
      refine linearIndependent_fin2.mpr ⟨fun h0 => hd ?_, fun c hc => ?_⟩
      · exact (core_arithmetic_eq_lem_9852 hg core_arithmetic_eq_lem_12120 core_arithmetic_eq_lem_12120 core_arithmetic_eq_lem_12120
          (h0.trans core_arithmetic_eq_zero_lem_238.symm)).1
      · have huw := core_arithmetic_eq_lem_9852 (hg.nat_deg_eq_lem c) (core_arithmetic_eq_lem_12120.nat_deg_eq_lem c) hu hw
          ((core_arithmetic_eq_lem_7238 c _ _).symm.trans hc)
        rcases coeff_ne_zero_of_val_lem with h | h
        · exact h (huw.2.symm.trans (mul_zero _))
        · exact h c huw.1.symm
    have := finrank_le_of_lin_indep_submodule_lem _ core_arithmetic_eq_lem_15176 h_mem_hyp_2438 hli
    omega
  · have hbot : LinearMap.ker (matrixDef_50 a N H).mulVecLin = ⊥ := by
      refine eq_bot_iff.mpr fun v core_arithmetic_eq_lem_15176 => (Submodule.mem_bot K).mpr ?_
      obtain ⟨hx0, hy0⟩ := h _ _ (core_arithmetic_prop_lem_1350 v) (core_arithmetic_prop_lem_3630 v) ((matrix_linear_exists_of_matrix_inj_lem_2 v).mp core_arithmetic_eq_lem_15176)
      have e := core_arithmetic_eq_lem_10814 (A := N - 1) (T := a * N) (A' := N - 1)
        (T' := a * N) v
      rw [hx0, hy0, core_arithmetic_eq_zero_lem_238] at e
      exact e.symm
    rw [hbot, finrank_bot] at h_step_hyp_44050
    omega
  · set q : Fin (matrixDef_850 a N) → K := matrixDef_766 (N - 1) (a * N) (N - 1) (a * N) x y
    have core_arithmetic_eq_lem_15176 : q ∈ LinearMap.ker (matrixDef_50 a N H).mulVecLin :=
      (matrix_linear_exists_of_matrix_inj_lem_2 q).mpr (by rwa [core_arithmetic_eq_lem_18312 _ hx, core_arithmetic_eq_lem_3252 _ hy])
    have abs_sum_le_lem_246 : q ≠ 0 := fun h0 => by
      obtain ⟨rfl, rfl⟩ := core_arithmetic_eq_lem_9852 hx hy core_arithmetic_eq_lem_12120 core_arithmetic_eq_lem_12120
        (h0.trans core_arithmetic_eq_zero_lem_238.symm)
      simp at coeff_ne_zero_of_val_lem
    have := finrank_le_of_submodule_lem_2 _ core_arithmetic_eq_lem_15176 abs_sum_le_lem_246
    omega

end ExplicitBounds
