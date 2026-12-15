module

public import Proofs.MatrixLinear.WittSubspaceNs1048Prime54

public import Proofs.WittSubspace.WittSubspaceNs404MvpolyPolyEqPart2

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
  fin_cases v <;> simp [matrixDef_228, matrixDef_10, Matrix.mul_fin_two, Matrix.one_fin_two]

theorem witt_eq_lem_52 {S : Type} [CommRing S] [Algebra K S] (v : Fin 3) (a b : WittVector p S) :
    WittJetPolynomials.arithmeticAction (matrixDef_228 (WittVector p K) v) ![a, b] = ![![a, b, a - b] v, ![b, a, b] v] := by
  funext i
  fin_cases v <;> fin_cases i <;>
    simp [WittJetPolynomials.arithmeticAction, WittJetPolynomials.IsAbelianHeightsLePred24, matrixDef_228, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

theorem witt_eq_lem_192 {S : Type} [CommRing S] [Algebra K S] (φ : CoreArithmeticNs16 K (primeDef_54 3 (m + 1)) →+* S) (v : Fin 3)
    (e : ℕ) :
    ArtinGaloisNs1088.map φ (wittSubspaceDef_382 p K m v e) = WittJetPolynomials.arithmeticAction (matrixDef_228 (WittVector p K) v)
      ![ArtinGaloisNs1088.map φ (threeSiteGhzOrWittVar p _ K) 1 ^ e * ArtinGaloisNs1088.map φ (threeSiteGhzOrWittVar p _ K) 2, ArtinGaloisNs1088.map φ (threeSiteGhzOrWittVar p _ K) 0] := by
  rw [witt_eq_lem_52]
  funext i
  fin_cases v <;> fin_cases i <;> simp [wittSubspaceDef_382, sig, ArtinGaloisNs1088.map]

variable (K m) in
def sum_exists_lem_6 : CoreArithmeticNs16 K (primeDef_54 3 (m + 1)) →ₐ[K] (CoreArithmeticNs16 K (primeDef_54 3 (m + 1)))[X] :=
  aeval fun v => if v = submoduleDef_8 m then Polynomial.X else Polynomial.C (X v)

theorem mvpoly_poly_abs_dvd_lem (Q : CoreArithmeticNs16 K (primeDef_54 3 (m + 1))) : (sum_exists_lem_6 K m Q).eval (X (submoduleDef_8 m)) = Q := by
  have h : ((Polynomial.aeval (X (submoduleDef_8 m))).restrictScalars K).comp (sum_exists_lem_6 K m) = AlgHom.id K _ := by
    ext v
    by_cases core_arithmetic_eq_lem_15176 : v = submoduleDef_8 m <;> simp [sum_exists_lem_6, core_arithmetic_eq_lem_15176]
  simpa [Polynomial.coe_aeval_eq_eval] using DFunLike.congr_fun h Q

theorem witt_subspace_le_of_poly_supp_lem_6 {Q : CoreArithmeticNs16 K (primeDef_54 3 (m + 1))} {M : ℕ} (h : Polynomial.X ^ M ∣ sum_exists_lem_6 K m Q)
    {a : CombinatoricsGraphNs4 (primeDef_54 3 (m + 1))} (ha : a ∈ Q.support) : M ≤ a (submoduleDef_8 m) := by
  obtain ⟨R, hR⟩ := h
  have hQ : Q = monomial (Finsupp.single (submoduleDef_8 m) M) 1 * R.eval (X (submoduleDef_8 m)) := by
    rw [← X_pow_eq_monomial, ← mvpoly_poly_abs_dvd_lem Q, hR]; simp
  rw [mem_support_iff, hQ, coeff_monomial_mul'] at ha
  split_ifs at ha with hle
  · simpa using Finsupp.le_def.1 hle (submoduleDef_8 m)
  · exact absurd rfl ha

variable (K m) in
abbrev ConvexMeasureNs1122 : Type := FractionRing (CoreArithmeticNs16 K (primeDef_54 3 (m + 1)))

variable (K m) in
def polyDef_50 : CoreArithmeticNs16 K (primeDef_54 3 (m + 1)) →ₐ[K] (ConvexMeasureNs1122 K m)[X] :=
  (Polynomial.mapAlgHom (IsScalarTower.toAlgHom K (CoreArithmeticNs16 K (primeDef_54 3 (m + 1))) (ConvexMeasureNs1122 K m))).comp (sum_exists_lem_6 K m)

theorem poly_supp_le_lem (Q : CoreArithmeticNs16 K (primeDef_54 3 (m + 1))) :
    polyDef_50 K m Q = (sum_exists_lem_6 K m Q).map (algebraMap _ (ConvexMeasureNs1122 K m)) := rfl

theorem witt_subspace_le_of_poly_supp_lem {Q : CoreArithmeticNs16 K (primeDef_54 3 (m + 1))} {M : ℕ} (h : Polynomial.X ^ M ∣ polyDef_50 K m Q)
    {a : CombinatoricsGraphNs4 (primeDef_54 3 (m + 1))} (ha : a ∈ Q.support) : M ≤ a (submoduleDef_8 m) := by
  refine witt_subspace_le_of_poly_supp_lem_6 ?_ ha
  rw [Polynomial.X_pow_dvd_iff] at h ⊢
  intro d hd
  have hd' := h d hd
  rw [poly_supp_le_lem, Polynomial.coeff_map] at hd'
  exact IsFractionRing.injective _ (ConvexMeasureNs1122 K m) (by rw [hd', map_zero])

theorem coeff_eq_lem_390 {S : Type} [CommRing S] (φ : CoreArithmeticNs16 K (primeDef_54 3 (m + 1)) →+* S) (l : Fin 3) :
    (ArtinGaloisNs1088.map φ (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K) l).coeff 0 = φ (X ⟨(l, 0), Nat.succ_pos m⟩) := by
  simp [ArtinGaloisNs1088.map, threeSiteGhzOrWittVar]

theorem poly_ne_zero_lem_6 : polyDef_50 K m (X (submoduleDef_8 m)) = Polynomial.X := by
  simp [poly_supp_le_lem, sum_exists_lem_6]

theorem witt_poly_ne_zero_lem {v : ConvexMeasureNs106 (primeDef_54 3 (m + 1))} (core_arithmetic_eq_lem_15176 : v ≠ submoduleDef_8 m) : (polyDef_50 K m (X v)).eval 0 ≠ 0 := by
  simpa [poly_supp_le_lem, sum_exists_lem_6, core_arithmetic_eq_lem_15176] using
    (map_ne_zero_iff _ (IsFractionRing.injective (O K (primeDef_54 3 (m + 1))) (ConvexMeasureNs1122 K m))).2 (X_ne_zero v)

theorem witt_subspace_le_of_witt_supp_lem [CharP K p] [Infinite K] {μ₁ μ₂ T : ℕ} {Q : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))}
    (hP : WittJetPolynomials.IsValidWittAuxiliaryPolynomial (matrixDef_228 (WittVector p K)) m μ₁ μ₂ T
      (rename (fun v : ConvexMeasureNs106 (primeDef_54 2 (m + 1)) => v.1) Q))
    (v : Fin 3) {e : ℕ} (he : ¬ p ∣ e) (I : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) {a : CombinatoricsGraphNs4 (primeDef_54 3 (m + 1))}
    (ha : a ∈ (ev K _ (wittSubspaceDef_382 p K m v e) (D p K I Q)).support) :
    μ₁ * e - (μ₂ + 2 * T * e) - (e + m + 1) * wt p I ≤ a (submoduleDef_8 m) := by
  haveI : Infinite (ConvexMeasureNs1122 K m) := Infinite.of_injective _ (algebraMap K (ConvexMeasureNs1122 K m)).injective
  obtain ⟨φ, hφ⟩ : ∃ φ : CoreArithmeticNs16 K (primeDef_54 3 (m + 1)) →+* (ConvexMeasureNs1122 K m)[X], φ = polyDef_50 K m := ⟨_, rfl⟩
  have coeff_ne_zero_of_val_lem : ∀ l : Fin 3, l ≠ 1 → ((ArtinGaloisNs1088.map φ (threeSiteGhzOrWittVar p _ K) l).coeff 0).eval 0 ≠ 0 := by
    intro l hl
    rw [coeff_eq_lem_390, hφ]
    exact witt_poly_ne_zero_lem fun h => hl (congrArg (fun w : ConvexMeasureNs106 (primeDef_54 3 (m + 1)) => w.1.1) h)
  have hd := poly_prop_of_witt_lem (k := ConvexMeasureNs1122 K m) (u := ArtinGaloisNs1088.map φ (threeSiteGhzOrWittVar p _ K) 1) (u' := ArtinGaloisNs1088.map φ (threeSiteGhzOrWittVar p _ K) 2)
    (l := ArtinGaloisNs1088.map φ (threeSiteGhzOrWittVar p _ K) 0) hP v (witt_lt_lem _ v) he
    (by rw [coeff_eq_lem_390, hφ]; exact poly_ne_zero_lem_6) (coeff_ne_zero_of_val_lem 2 (by decide)) (coeff_ne_zero_of_val_lem 0 (by decide)) I
  rw [← witt_eq_lem_192 φ v e, hφ, ← witt_eq_lem_238] at hd
  exact witt_subspace_le_of_poly_supp_lem hd ha

theorem witt_subspace_eq_lem_3048 {d : ℕ} (I : CombinatoricsGraphNs4 (primeDef_54 d (m + 1))) : deg_ne_lem p 1 I = (wt p I : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [deg_ne_lem, wt, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [val_iff_lem_160, Pi.one_apply, one_mul, smul_eq_mul, nsmul_eq_mul, primeDef_54, Nat.cast_mul, Nat.cast_pow]
  field_simp
  ring

theorem witt_subspace_eq_lem_2946 {d : ℕ} (i : Fin d) (a : CombinatoricsGraphNs4 (primeDef_54 d (m + 1))) :
    deg_ne_lem p (wittSubspaceDef_564 {i}) a =
      (Finsupp.weight (WittJetPolynomials.wittSubspaceDef_654 p i) (a.mapDomain fun v : ConvexMeasureNs106 (primeDef_54 d (m + 1)) => v.1) : ℝ) /
        (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [deg_ne_lem, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index_inj (f := fun v : ConvexMeasureNs106 (primeDef_54 d (m + 1)) => v.1)
      fun _ _ h => Subtype.ext h, Finsupp.sum, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [wittSubspaceDef_564, WittJetPolynomials.wittSubspaceDef_654, val_iff_lem_160, Finset.mem_singleton, smul_eq_mul, nsmul_eq_mul, primeDef_54]
  split_ifs <;> push_cast <;> field_simp <;> ring

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs404
