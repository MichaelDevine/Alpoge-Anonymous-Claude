import Proofs.MatrixLinear.PolynomialRingsNs1370MatrixLinearEq
import Proofs.PolynomialRings.WCoreArithmeticEq
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs2890.ArtinGaloisNs2390
open MvPolynomial IntermediateField PolynomialRingsNs Matrix ArtinGaloisNs2890.PolynomialRingsNs1370 ArtinGaloisNs2890.W
open ArtinGaloisNs3042 (linear_recurrence_le_lem mvpoly_poly_eq_lem_4 polyIdealPrimeDef)
open ArtinGaloisNs2890.ArtinGaloisNs2840 (ArtinGaloisNs846 ArtinGaloisNs1262 IsPolynomialRingsExistsPred112 Lift PolynomialRingsNs1702 IsMvpolyPolyMemPred14 IsPolyDiffExistsPred)
noncomputable section
variable {κ Ω W : Type} [Field κ] [Field Ω] [Field W] {N : ℕ}

theorem matrix_linear_eq_of_matrix_lem_4 {u v : Fin 2 → Ω} (hu : u ≠ 0) (h : v 0 * u 1 - v 1 * u 0 = 0) : ∃ ν : Ω, v = ν • u := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hu
  refine ⟨v k / u k, _root_.funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hk]
  clear hk
  revert k i
  exact Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨rfl, (sub_eq_zero.1 h).symm⟩, Fin.forall_fin_two.2 ⟨sub_eq_zero.1 h, rfl⟩⟩

theorem witt_subspace_eq_lem_746 {σ : Type} (e : Ω →+* W) (y : σ → Ω) (A : MvPolynomial σ Ω) : eval (e ∘ y) (map e A) = e (eval y A) :=
  (map_eval e y A).symm

def matrix_linear_prop_of_mvpoly_poly_lem_16 (M : Matrix (Fin 2) (Fin 2) Ω) (h : M.det ≠ 0) : ArtinGaloisNs82 Ω 1 where
  F i := ∑ j, C (M i j) * X j
  d := 1
  d_pos := one_pos
  hom _ := .sum _ _ _ fun j _ => (isHomogeneous_X _ j).C_mul _
  prop_fld_1726 y e := eq_zero_of_mulVec_eq_zero h (_root_.funext fun i => by simpa [mulVec, dotProduct] using e i)
theorem mvpoly_poly_exists_of_det_lem [Algebra Ω W] {M : Matrix (Fin 2) (Fin 2) Ω} (h : M.det ≠ 0) (t : Fin 2 → W) :
    (matrix_linear_prop_of_mvpoly_poly_lem_16 M h).matrix_linear_exists_lem_20 t = M.map (algebraMap Ω W) *ᵥ t := _root_.funext fun i => by simp [matrix_linear_prop_of_mvpoly_poly_lem_16, ArtinGaloisNs82.matrix_linear_exists_lem_20, mulVec, dotProduct]
theorem matrix_linear_eq_of_matrix_det_lem_134 {M : Matrix (Fin 2) (Fin 2) Ω} (h : M.det ≠ 0) (t : Fin 2 → Ω) : (matrix_linear_prop_of_mvpoly_poly_lem_16 M h).matrix_linear_exists_lem_20 t = M *ᵥ t := mvpoly_poly_exists_of_det_lem h t
theorem combinatorics_graph_eq_of_zmod_lem_60 (f : ArtinGaloisNs82 Ω N) (y : Fin (N + 1) → Ω) (A : MatrixLinearNs2040 Ω N) : eval y (f.pull A) = eval (f.matrix_linear_exists_lem_20 y) A := f.matrix_linear_eq_lem_7390 y A

def val_iff_lem_8 {R : Type} [CommRing R] (a b c : Fin 2 → R) : Matrix (Fin 2) (Fin 2) R :=
  !![b 1 * (a 0 * c 1 - a 1 * c 0), -b 0 * (a 0 * c 1 - a 1 * c 0);
    -a 1 * (c 0 * b 1 - c 1 * b 0), a 0 * (c 0 * b 1 - c 1 * b 0)]
theorem matrix_det_exists_lem_12 (e : Ω →+* W) (a b c : Fin 2 → Ω) : (val_iff_lem_8 a b c).map e = val_iff_lem_8 (e ∘ a) (e ∘ b) (e ∘ c) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [val_iff_lem_8]
theorem matrix_linear_eq_of_matrix_det_lem_32 {M : Matrix (Fin 2) (Fin 2) W} (hM : M.det ≠ 0) {a b c : Fin 2 → W} {α β γ : W}
    (h1 : M *ᵥ ![1, 0] = α • a) (h2 : M *ᵥ ![0, 1] = β • b) (h3 : M *ᵥ ![1, 1] = γ • c) : ∃ ν : W, ν • (val_iff_lem_8 a b c * M) = 1 := by
  have a0 : M 0 0 = α * a 0 := by simpa [mulVec, dotProduct] using congrFun h1 0
  have a1 : M 1 0 = α * a 1 := by simpa [mulVec, dotProduct] using congrFun h1 1
  have matrix_linear_eq_lem_4104 : M 0 1 = β * b 0 := by simpa [mulVec, dotProduct] using congrFun h2 0
  have mvpoly_poly_eq_lem_1986 : M 1 1 = β * b 1 := by simpa [mulVec, dotProduct] using congrFun h2 1
  have c0 : M 0 0 + M 0 1 = γ * c 0 := by simpa [mulVec, dotProduct] using congrFun h3 0
  have c1 : M 1 0 + M 1 1 = γ * c 1 := by simpa [mulVec, dotProduct] using congrFun h3 1
  have D : M.det = α * β * (a 0 * b 1 - a 1 * b 0) := by rw [det_fin_two, a0, a1, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986]; ring
  have k : γ • (val_iff_lem_8 a b c * M) = (M.det * (a 0 * b 1 - a 1 * b 0)) • (1 : Matrix (Fin 2) (Fin 2) W) := by
    rw [a0, matrix_linear_eq_lem_4104] at c0
    rw [a1, mvpoly_poly_eq_lem_1986] at c1
    rw [D, eta_fin_two M, a0, a1, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, val_iff_lem_8, mul_fin_two, one_fin_two]
    refine Matrix.ext (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩) <;>
      simp only [Matrix.smul_apply, smul_eq_mul, of_apply, cons_val_zero, cons_val_one, cons_val_fin_one]
    · linear_combination α * (a 0 * b 1 - a 1 * b 0) * (a 1 * c0 - a 0 * c1)
    · ring
    · ring
    · linear_combination β * (a 0 * b 1 - a 1 * b 0) * (b 0 * c1 - b 1 * c0)
  exact ⟨_, by rw [mul_smul, k, inv_smul_smul₀ (mul_ne_zero hM (right_ne_zero_of_mul (D ▸ hM)))]⟩

variable [IsAlgClosed Ω]

def complexAnalyticDef_6 (e : Ω →+* W) (f : ArtinGaloisNs82 Ω N) : ArtinGaloisNs82 W N := letI := e.toAlgebra; complexAnalyticDef_134 W f
theorem matrix_linear_eq_lem_5950 (e : Ω →+* W) (f : ArtinGaloisNs82 Ω N) (i) : (complexAnalyticDef_6 e f).F i = map e (f.F i) := rfl
theorem matrix_linear_eq_lem_4430 [Algebra Ω W] (f : ArtinGaloisNs82 Ω N) (y : Fin (N + 1) → W) : (complexAnalyticDef_6 (algebraMap Ω W) f).matrix_linear_exists_lem_20 y = f.matrix_linear_exists_lem_20 y :=
  _root_.funext fun i => aeval_map_algebraMap W y (f.F i)
theorem matrix_det_deriv_eq_lem_28 (e : Ω →+* W) (f : ArtinGaloisNs82 Ω N) : (complexAnalyticDef_6 e f).matrix_linear_eq_lem_128 = map e f.matrix_linear_eq_lem_128 := by
  rw [ArtinGaloisNs82.matrix_linear_eq_lem_128, ArtinGaloisNs82.matrix_linear_eq_lem_128, RingHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j => pderiv_map (f := f.F i))
theorem abs_eq_lem_1140 (e : Ω →+* W) (f g : ArtinGaloisNs82 Ω N) : complexAnalyticDef_6 e (f.matrixLinearDef_6 g) = (complexAnalyticDef_6 e f).matrixLinearDef_6 (complexAnalyticDef_6 e g) :=
  ArtinGaloisNs82.matrix_linear_eq_lem_12448 (_root_.funext fun _ => map_bind₁ _ _ _) rfl
theorem matrix_linear_prop_of_abs_lem_32 (e : Ω →+* W) (φ : ℕ → ArtinGaloisNs82 Ω 1) : ∀ n, comp (fun j => complexAnalyticDef_6 e (φ j)) n = complexAnalyticDef_6 e (comp φ n)
  | 0 => ArtinGaloisNs82.matrix_linear_eq_lem_12448 (_root_.funext fun _ => (map_X _ _).symm) rfl
  | n + 1 => (congrArg (ArtinGaloisNs82.matrixLinearDef_6 · _) (matrix_linear_prop_of_abs_lem_32 e φ n)).trans (abs_eq_lem_1140 e _ _).symm
theorem matrix_linear_prop_lem_1100 [Algebra Ω W] (f : ArtinGaloisNs82 Ω N) {w : Fin (N + 1) → W} (h : AlgebraicIndependent Ω w) :
    AlgebraicIndependent Ω (f.matrix_linear_exists_lem_20 w) := algebraicIndependent_iff.2 fun A e =>
  (map_eq_zero_iff _ f.inj_eq_lem_200).1 (h.eq_zero_of_aeval_eq_zero _ ((f.matrix_linear_eq_lem_7390 w A).trans e))
theorem matrix_linear_exists_lem_1410 (f : ArtinGaloisNs82 Ω N) (i) : f.F i ≠ 0 := f.matrix_linear_eq_lem_1394 i ▸ (map_ne_zero_iff _ f.inj_eq_lem_200).2 (X_ne_zero i)

theorem polynomial_rings_eq_lem_86 (Θ : ArtinGaloisNs82 Ω 1) {G : Fin 2 → MatrixLinearNs2040 Ω 1} (hG : (G 0).IsHomogeneous Θ.d) (h : G 0 * Θ.F 1 = G 1 * Θ.F 0) :
    ∃ c, ∀ i, G i = C c * Θ.F i := by
  have core_arithmetic_eq_of_prime_lem_4 := prime_prop_of_inj_lem Θ.pull.toRingHom Θ.inj_eq_lem_200 Θ.matrix_linear_eq_lem_13818
    ((X_prime (i := (0 : Fin 2)) (R := Ω)).irreducible.isRelPrime_iff_not_dvd.2 (mt X_dvd_X.1 zero_ne_one))
  obtain ⟨g, e⟩ : Θ.F 0 ∣ G 0 := (show IsRelPrime (Θ.F 0) (Θ.F 1) from Θ.matrix_linear_eq_lem_1394 0 ▸ Θ.matrix_linear_eq_lem_1394 1 ▸ core_arithmetic_eq_of_prime_lem_4
    ).dvd_of_dvd_mul_right (h ▸ dvd_mul_left _ _)
  obtain ⟨c, rfl⟩ : ∃ c, g = C c := ⟨_, totalDegree_eq_zero_iff_eq_C.1 (by
    by_cases z : g = 0
    · rw [z, totalDegree_zero]
    have := hG.totalDegree_le
    rw [e, totalDegree_mul_of_isDomain (matrix_linear_exists_lem_1410 Θ 0) z, (Θ.hom 0).totalDegree (matrix_linear_exists_lem_1410 Θ 0)] at this
    omega)⟩
  refine ⟨c, Fin.forall_fin_two.2 ⟨e.trans (mul_comm _ _), mul_right_cancel₀ (matrix_linear_exists_lem_1410 Θ 0) ?_⟩⟩
  rw [← h, e]; ring

theorem InjMvpolyPolyStruct (g : Ω →+* W) {J : MatrixLinearNs2040 Ω 1} {e : ℕ} (h : J.IsHomogeneous e) (h0 : J ≠ 0) : ∃ Z : Set (Fin 2 → Ω), Z.Finite ∧
    ∀ s : Fin 2 → W, eval s (map g J) = 0 → ∃ z ∈ Z, ∃ a : W, s = a • g ∘ z := by
  letI := g.toAlgebra
  have p : ArtinGaloisNs3042.MatrixLinearNs126.artinGaloisDef (![0, 1] : Fin 2 → Ω) ![1, 0] J ≠ 0 := fun e => h0 (matrix_linear_eq_zero_lem_1426 h (by simp) e)
  refine ⟨_, ((Polynomial.finite_setOf_isRoot p).image fun r => ![r, 1]).insert ![1, 0], fun s hs => ?_⟩
  replace hs : aeval s J = 0 := (eval_map g s J).symm.trans hs
  by_cases z : s 1 = 0
  · exact ⟨_, .inl rfl, s 0, _root_.funext (Fin.forall_fin_two.2 ⟨by simp, by simp [z]⟩)⟩
  obtain ⟨r, hr⟩ := minpoly.mem_range_of_degree_eq_one Ω _ (IsAlgClosed.degree_eq_one_of_irreducible Ω
    (minpoly.irreducible (not_not.1 fun n => matrix_linear_ne_zero_lem_834 h h0 n hs : IsAlgebraic Ω (s 0 / s 1)).isIntegral))
  have e : s = s 1 • g ∘ ![r, 1] := _root_.funext (Fin.forall_fin_two.2
    ⟨(mul_div_cancel₀ _ z).symm.trans (congrArg (s 1 * ·) hr.symm), by simp⟩)
  refine ⟨_, .inr ⟨r, ?_, rfl⟩, _, e⟩
  rw [e, matrix_linear_eq_lem_5798 h] at hs
  refine (ArtinGaloisNs3042.MatrixLinearNs126.poly_eq_of_mvpoly_lem_36 _ _ r J).trans (Eq.trans (congrArg (eval · J) (_root_.funext ?_)) ((map_eq_zero g).1
    (((witt_subspace_eq_lem_746 g ![r, 1] J).symm.trans (eval_map _ _ _)).trans ((mul_eq_zero.1 hs).resolve_left (pow_ne_zero _ z)))))
  exact Fin.forall_fin_two.2 ⟨by simp, by simp⟩

theorem norm (g : Ω →+* W) {J : MatrixLinearNs2040 Ω 1} {e : ℕ} (h : J.IsHomogeneous e) (h0 : J ≠ 0) :
    ∃ 𝓝 : Set (Matrix (Fin 2) (Fin 2) Ω), 𝓝.Finite ∧ ∀ M : Matrix (Fin 2) (Fin 2) W, M.det ≠ 0 →
      (∀ v ∈ ({![1, 0], ![0, 1], ![1, 1]} : Set (Fin 2 → W)), eval (M *ᵥ v) (map g J) = 0) →
      ∃ L ∈ 𝓝, L.det ≠ 0 ∧ ∃ ν : W, ν • (L.map g * M) = 1 := by
  obtain ⟨Z, f, IsConvexMeasureExistsPred82⟩ := InjMvpolyPolyStruct g h h0
  refine ⟨_, (f.prod (f.prod f)).image fun p => val_iff_lem_8 p.1 p.2.1 p.2.2, fun M hM r => ?_⟩
  obtain ⟨a, a1, α, a2⟩ := IsConvexMeasureExistsPred82 _ (r _ (.inl rfl))
  obtain ⟨b, mvpoly_poly_eq_lem_1986, β, polynomial_rings_eq_lem_4406⟩ := IsConvexMeasureExistsPred82 _ (r _ (.inr (.inl rfl)))
  obtain ⟨c, c1, γ, c2⟩ := IsConvexMeasureExistsPred82 _ (r _ (.inr (.inr rfl)))
  obtain ⟨ν, hν⟩ := matrix_linear_eq_of_matrix_det_lem_32 hM a2 polynomial_rings_eq_lem_4406 c2
  rw [← matrix_det_exists_lem_12] at hν
  refine ⟨val_iff_lem_8 a b c, ⟨(a, b, c), ⟨a1, mvpoly_poly_eq_lem_1986, c1⟩, rfl⟩, fun z => ?_, ν, hν⟩
  have := congrArg det hν
  rw [det_smul, det_mul, ← g.mapMatrix_apply, ← g.map_det, z, map_zero, zero_mul, mul_zero, det_one] at this
  exact zero_ne_one this

variable {m m' : ℕ} {ι ι' : Fin 3 → MatrixLinearNs2040 Ω 1} {q q' r : MatrixLinearNs2040 Ω 2}

omit [IsAlgClosed Ω] in
theorem matrix_linear_eq_lem_11338 [Algebra Ω W] (t : Fin 2 → W) (r : MatrixLinearNs2040 Ω 2) : aeval t (bind₁ ι r) = aeval (IsConvexMeasureExistsPred2 ι t) r := aeval_bind₁ _ _ _
omit [IsAlgClosed Ω] in
theorem convex_measure_eq_lem_1706 [Algebra Ω W] (h : CoreArithmeticInjNs2 m ι q) (c : W) (t : Fin 2 → W) : IsConvexMeasureExistsPred2 ι (c • t) = c ^ m • IsConvexMeasureExistsPred2 ι t :=
  _root_.funext fun i => matrix_linear_eq_lem_5798 (h.hom.1 i) c t
omit [IsAlgClosed Ω] in
theorem sum_eq_lem_32 (h : CoreArithmeticInjNs2 m ι q) : PolynomialRingsNs232 q ∧ q.totalDegree = m := PolynomialRingsNs232.tot_deg_eq_lem_24 h.hom.2 h.prime.ne_zero
omit [IsAlgClosed Ω] in
theorem on (h : CoreArithmeticInjNs2 m ι q) (d : q ∣ r) (t : Fin 2 → Ω) : eval (IsConvexMeasureExistsPred2 ι t) r = 0 :=
  d.elim fun c e => (matrix_linear_eq_lem_11338 t r).symm.trans (by rw [e, map_mul, h.on, zero_mul, map_zero])

theorem prime_exists_lem_40 (h : CoreArithmeticInjNs2 m ι q) (e : bind₁ ι r = 0) : q ∣ r := by
  rw [← sum_homogeneousComponent r]
  refine Finset.dvd_sum fun k hk => (h.discr_finrank_dvd_lem (homogeneousComponent_isHomogeneous k r)).1 ?_
  have g : ∀ k, bind₁ ι (homogeneousComponent k r) ∈ homogeneousSubmodule _ Ω (m * k) := fun k =>
    (homogeneousComponent_isHomogeneous k r).aeval ι h.hom.1
  have := congrArg (homogeneousComponent (m * k)) ((congrArg (bind₁ ι) (sum_homogeneousComponent r)).trans e)
  rwa [map_sum, map_sum, map_zero, Finset.sum_eq_single_of_mem k hk fun j _ n => (homogeneousComponent_of_mem (g j)).trans
    (if_neg fun c => n (Nat.eq_of_mul_eq_mul_left h.nat_deg_exists_lem_2 c).symm), homogeneousComponent_of_mem (g k), if_pos rfl] at this

theorem inj (h : CoreArithmeticInjNs2 m ι q) : ∃ D : MatrixLinearNs2040 Ω 1, D ≠ 0 ∧ ∀ (W : Type) [Field W] [Algebra Ω W] (s s' : Fin 2 → W) (a : W),
    a ≠ 0 → IsConvexMeasureExistsPred2 ι s' = a • IsConvexMeasureExistsPred2 ι s → aeval s D * (s' 0 * s 1 - s' 1 * s 0) = 0 := by
  obtain ⟨A, B, n, hA, hB, h1, h2⟩ := h.core_arithmetic_eq_lem_90
  refine ⟨_, mt (h.discr_finrank_dvd_lem hA).1 h1, fun W _ _ s s' a a0 e => mul_left_cancel₀ (pow_ne_zero n a0) ?_⟩
  have k := congrArg (aeval s) h2
  have k' := congrArg (aeval s') h2
  simp only [map_mul, aeval_X, matrix_linear_eq_lem_11338] at k k' ⊢
  rw [e, matrix_linear_eq_lem_5798 hA, matrix_linear_eq_lem_5798 hB] at k'
  linear_combination s 1 * k' - a ^ n * s' 1 * k

variable [CharZero Ω]

theorem matrix_linear_ne_zero_of_matrix_det_lem_14 {M : Matrix (Fin 2) (Fin 2) Ω} (h : M.det ≠ 0) (t : Fin 2 → Ω) : eval t (matrix_linear_prop_of_mvpoly_poly_lem_16 M h).matrix_linear_eq_lem_128 ≠ 0 := by
  have e := totalDegree_eq_zero_iff_eq_C.1 ((matrix_linear_prop_of_mvpoly_poly_lem_16 M h).matrix_det_deriv_eq_lem_26.totalDegree (matrix_linear_prop_of_mvpoly_poly_lem_16 M h).matrix_linear_ne_zero_lem_274)
  rw [e, eval_C]
  exact fun z => (matrix_linear_prop_of_mvpoly_poly_lem_16 M h).matrix_linear_ne_zero_lem_274 (e.trans (by rw [z, map_zero]))

theorem statement_type_bridge (artin_galois_prop_of_mvpoly_poly_lem_186 : IsPolynomialRingsNeZeroPred12) (h : CoreArithmeticInjNs2 m ι q) (h' : CoreArithmeticInjNs2 m' ι' q') (d : q ∣ q') :
    m = m' ∧ ∃ M : Matrix (Fin 2) (Fin 2) Ω, M.det ≠ 0 ∧ ∀ t : Fin 2 → Ω, IsConvexMeasureExistsPred2 ι' t = IsConvexMeasureExistsPred2 ι (M *ᵥ t) := by
  have d' := (h.prime.associated_of_dvd h'.prime d).symm.dvd
  obtain rfl : m = m' := by
    rw [← (sum_eq_lem_32 h).2, ← (sum_eq_lem_32 h').2]
    exact (totalDegree_le_of_dvd_of_isDomain d h'.prime.ne_zero).antisymm (totalDegree_le_of_dvd_of_isDomain d' h.prime.ne_zero)
  exact ⟨rfl, (artin_galois_prop_of_mvpoly_poly_lem_186 Ω m ι q h).2.2.1 ι' ⟨⟨h'.hom.1, h.hom.2⟩, h'.nz, h.prime, (h'.discr_finrank_dvd_lem h.hom.2).2 d'⟩⟩

theorem matrix_linear_eq_lem_12088 (artin_galois_prop_of_mvpoly_poly_lem_186 : IsPolynomialRingsNeZeroPred12) [IsAlgClosed W] (e : Ω →+* W) (h : CoreArithmeticInjNs2 m ι q) : CoreArithmeticInjNs2 m (fun i => map e (ι i)) (map e q) :=
  letI := e.toAlgebra; (artin_galois_prop_of_mvpoly_poly_lem_186 Ω m ι q h).2.2.2.1 W

end
end ArtinGaloisNs2890.ArtinGaloisNs2390
