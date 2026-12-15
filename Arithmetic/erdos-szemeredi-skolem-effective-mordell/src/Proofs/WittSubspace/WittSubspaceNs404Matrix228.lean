module
public import Proofs.WittSubspace.WittSubspaceNs1048Prime54
public import Proofs.WittSubspace.WittSubspaceNs404MvpolyPolyEq

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs404
open MvPolynomial
open scoped Polynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

def matrixDef_228 (A : Type) [CommRing A] : Fin 3 → Matrix (Fin 2) (Fin 2) A :=
  ![1, !![0, 1; 1, 0], !![1, -1; 0, 1]]

def matrixDef_10 (A : Type) [CommRing A] : Fin 3 → Matrix (Fin 2) (Fin 2) A :=
  ![1, !![0, 1; 1, 0], !![1, 1; 0, 1]]

theorem witt_lt_lem (A : Type) [CommRing A] (v : Fin 3) : matrixDef_228 A v * matrixDef_10 A v = 1 := by
  fin_cases v
  · simp [matrixDef_228, matrixDef_10]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [matrixDef_228, matrixDef_10]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [matrixDef_228, matrixDef_10]

theorem witt_eq_lem_52 {S : Type} [CommRing S] [Algebra K S] (v : Fin 3) (a b : WittVector p S) :
    WittJetPolynomials.arithmeticAction (matrixDef_228 (WittVector p K) v) ![a, b] = ![![a, b, a - b] v, ![b, a, b] v] := by
  funext i
  fin_cases v <;> fin_cases i <;>
    simp [matrixDef_228, WittJetPolynomials.arithmeticAction, Matrix.mulVec, dotProduct, Matrix.one_apply, sub_eq_add_neg]

theorem witt_eq_lem_192 {S : Type} [CommRing S] [Algebra K S] (φ : CoreArithmeticNs16 K (primeDef_54 3 (m + 1)) →+* S) (v : Fin 3) (e : ℕ) :
    ArtinGaloisNs1088.map φ (wittSubspaceDef_382 p K m v e) = WittJetPolynomials.arithmeticAction (matrixDef_228 (WittVector p K) v)
      ![ArtinGaloisNs1088.map φ (threeSiteGhzOrWittVar p _ K) 1 ^ e * ArtinGaloisNs1088.map φ (threeSiteGhzOrWittVar p _ K) 2, ArtinGaloisNs1088.map φ (threeSiteGhzOrWittVar p _ K) 0] := by
  rw [witt_eq_lem_52]
  funext i
  fin_cases v <;> fin_cases i <;> simp [wittSubspaceDef_382, sig, ArtinGaloisNs1088.map]

variable (K m) in
def sum_exists_lem_6 : CoreArithmeticNs16 K (primeDef_54 3 (m + 1)) →ₐ[K] (CoreArithmeticNs16 K (primeDef_54 3 (m + 1)))[X] :=
  aeval fun v => if v = submoduleDef_8 m then Polynomial.X else Polynomial.C (X v)

theorem mvpoly_poly_abs_dvd_lem (Q : CoreArithmeticNs16 K (primeDef_54 3 (m + 1))) : (sum_exists_lem_6 K m Q).eval (X (submoduleDef_8 m)) = Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [sum_exists_lem_6]
  | add Q R hQ hR => rw [map_add, Polynomial.eval_add, hQ, hR]
  | mul_X Q v hQ =>
    rw [map_mul, Polynomial.eval_mul, hQ, sum_exists_lem_6, aeval_X]
    split_ifs with h
    · rw [h, Polynomial.eval_X]
    · rw [Polynomial.eval_C]

theorem witt_subspace_le_of_poly_supp_lem_6 {Q : CoreArithmeticNs16 K (primeDef_54 3 (m + 1))} {M : ℕ} (h : Polynomial.X ^ M ∣ sum_exists_lem_6 K m Q)
    {a : CombinatoricsGraphNs4 (primeDef_54 3 (m + 1))} (ha : a ∈ Q.support) : M ≤ a (submoduleDef_8 m) := by
  obtain ⟨R, hR⟩ := h
  have hQ : Q = X (submoduleDef_8 m) ^ M * R.eval (X (submoduleDef_8 m)) := by
    rw [← mvpoly_poly_abs_dvd_lem Q, hR, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  rw [mem_support_iff, hQ, X_pow_eq_monomial, coeff_monomial_mul'] at ha
  have hle : Finsupp.single (submoduleDef_8 m) M ≤ a := by
    by_contra hn
    exact ha (ite_eq_right hn)
  exact Finsupp.single_le_iff.1 hle

variable (K m) in
abbrev ConvexMeasureNs1122 : Type := FractionRing (CoreArithmeticNs16 K (primeDef_54 3 (m + 1)))

variable (K m) in
def polyDef_50 : CoreArithmeticNs16 K (primeDef_54 3 (m + 1)) →ₐ[K] (ConvexMeasureNs1122 K m)[X] :=
  (Polynomial.mapAlgHom (IsScalarTower.toAlgHom K (CoreArithmeticNs16 K (primeDef_54 3 (m + 1))) (ConvexMeasureNs1122 K m))).comp (sum_exists_lem_6 K m)

theorem poly_supp_le_lem (Q : CoreArithmeticNs16 K (primeDef_54 3 (m + 1))) : polyDef_50 K m Q = (sum_exists_lem_6 K m Q).map (algebraMap _ (ConvexMeasureNs1122 K m)) := rfl

theorem witt_subspace_le_of_poly_supp_lem {Q : CoreArithmeticNs16 K (primeDef_54 3 (m + 1))} {M : ℕ} (h : Polynomial.X ^ M ∣ polyDef_50 K m Q)
    {a : CombinatoricsGraphNs4 (primeDef_54 3 (m + 1))} (ha : a ∈ Q.support) : M ≤ a (submoduleDef_8 m) := by
  refine witt_subspace_le_of_poly_supp_lem_6 ?_ ha
  rw [← Polynomial.map_dvd_map (algebraMap _ (ConvexMeasureNs1122 K m)) (IsFractionRing.injective _ _) (Polynomial.monic_X_pow M),
    Polynomial.map_pow, Polynomial.map_X]
  exact h

theorem coeff_eq_lem_390 {S : Type} [CommRing S] (φ : CoreArithmeticNs16 K (primeDef_54 3 (m + 1)) →+* S) (l : Fin 3) :
    (ArtinGaloisNs1088.map φ (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K) l).coeff 0 = φ (X ⟨(l, 0), Nat.succ_pos m⟩) := by
  rw [ArtinGaloisNs1088.map, WittVector.map_coeff, threeSiteGhzOrWittVar, WittVector.coeff_mk, dite_eq_left (Nat.succ_pos m)]

theorem poly_ne_zero_lem_6 : polyDef_50 K m (X (submoduleDef_8 m)) = Polynomial.X := by
  rw [poly_supp_le_lem, sum_exists_lem_6, aeval_X, ite_eq_left rfl, Polynomial.map_X]

theorem witt_poly_ne_zero_lem {v : ConvexMeasureNs106 (primeDef_54 3 (m + 1))} (core_arithmetic_eq_lem_15176 : v ≠ submoduleDef_8 m) : (polyDef_50 K m (X v)).eval 0 ≠ 0 := by
  rw [poly_supp_le_lem, sum_exists_lem_6, aeval_X, ite_eq_right core_arithmetic_eq_lem_15176, Polynomial.map_C, Polynomial.eval_C]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero v)

theorem witt_subspace_le_of_witt_supp_lem [CharP K p] [Infinite K] {μ₁ μ₂ T : ℕ} {Q : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))}
    (hP : WittJetPolynomials.IsValidWittAuxiliaryPolynomial (matrixDef_228 (WittVector p K)) m μ₁ μ₂ T (rename (fun v : ConvexMeasureNs106 (primeDef_54 2 (m + 1)) => v.1) Q))
    (v : Fin 3) {e : ℕ} (he : ¬ p ∣ e) (I : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) {a : CombinatoricsGraphNs4 (primeDef_54 3 (m + 1))}
    (ha : a ∈ (ev K _ (wittSubspaceDef_382 p K m v e) (D p K I Q)).support) :
    μ₁ * e - (μ₂ + 2 * T * e) - (e + m + 1) * wt p I ≤ a (submoduleDef_8 m) := by
  have : Infinite (ConvexMeasureNs1122 K m) := Infinite.of_injective _ (algebraMap K (ConvexMeasureNs1122 K m)).injective
  refine witt_subspace_le_of_poly_supp_lem ?_ ha
  have coeff_ne_zero_of_val_lem : ∀ l : Fin 3, l ≠ 1 → (⟨(l, 0), Nat.succ_pos m⟩ : ConvexMeasureNs106 (primeDef_54 3 (m + 1))) ≠ submoduleDef_8 m :=
    fun l hl h => hl (congrArg (fun w : ConvexMeasureNs106 (primeDef_54 3 (m + 1)) => w.1.1) h)
  rw [witt_eq_lem_238, witt_eq_lem_192]
  refine poly_prop_of_witt_lem hP v (witt_lt_lem _ v) he ?_ ?_ ?_ I
  · rw [coeff_eq_lem_390]; exact poly_ne_zero_lem_6
  · rw [coeff_eq_lem_390]; exact witt_poly_ne_zero_lem (coeff_ne_zero_of_val_lem 2 (by decide))
  · rw [coeff_eq_lem_390]; exact witt_poly_ne_zero_lem (coeff_ne_zero_of_val_lem 0 (by decide))

theorem witt_subspace_eq_lem_3048 {d : ℕ} (I : CombinatoricsGraphNs4 (primeDef_54 d (m + 1))) : deg_ne_lem p 1 I = (wt p I : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [deg_ne_lem, wt, val_iff_lem_160, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [smul_eq_mul, nsmul_eq_mul, Pi.one_apply, Nat.cast_mul, Nat.cast_pow, pow_succ]
  field_simp

theorem witt_subspace_eq_lem_2946 {d : ℕ} (i : Fin d) (a : CombinatoricsGraphNs4 (primeDef_54 d (m + 1))) :
    deg_ne_lem p (wittSubspaceDef_564 {i}) a =
      (Finsupp.weight (WittJetPolynomials.wittSubspaceDef_654 p i) (a.mapDomain fun v : ConvexMeasureNs106 (primeDef_54 d (m + 1)) => v.1) : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  simp only [deg_ne_lem, val_iff_lem_160, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : v.1.1 = i
  · simp only [wittSubspaceDef_564, WittJetPolynomials.wittSubspaceDef_654, h, Finset.mem_singleton, ite_true, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul,
      Nat.cast_pow, pow_succ]
    field_simp
  · simp [wittSubspaceDef_564, WittJetPolynomials.wittSubspaceDef_654, h]

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs404
