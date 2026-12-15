import Proofs.ArtinGalois.PolynomialRingsNs526CoreArithmeticNs2402
import Proofs.CoreArithmetic.PolynomialRingsNs526MatrixEq1324

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs526
open Matrix MvPolynomial NumberField PureShimura.CoreArithmeticNs3762 Subring

section
variable {F : Type} [Field F] {S S' : Subring F} {a h : F}
theorem schemes_curves_prop_lem_280 {F' : Type} [CommRing F'] {T : Subring F'} (e : F →+* F') (l : ∀ s ∈ S, IsIntegral T (e s)) (i : IsIntegral S a) :
    IsIntegral T (e a) :=
  isIntegral_trans (A := integralClosure T F') _
    (i.map_of_comp_eq ((e.comp S.subtype).codRestrict (integralClosure T F') fun s => l _ s.2) e rfl)
theorem artin_galois_mem_lem_808 (m : a ∈ S) : IsIntegral S a := isIntegral_algebraMap (x := (⟨a, m⟩ : S))
theorem matrix_linear_prop_lem_234 (l : S ≤ S') (i : IsIntegral S a) : IsIntegral S' a := schemes_curves_prop_lem_280 (.id F) (fun _ m => artin_galois_mem_lem_808 (l m)) i
def matrix_linear_iff_lem_906 (S : Subring F) (h : F) (m : h ∈ S) : Subring F where
  carrier := {a | ∃ n : ℕ, h ^ n * a ∈ S}
  mul_mem' := fun ⟨n, u⟩ ⟨k, w⟩ => ⟨n + k, by convert mul_mem u w using 1; ring⟩
  one_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨n, u⟩ ⟨k, w⟩ => ⟨n + k, by convert add_mem (mul_mem (pow_mem m k) u) (mul_mem (pow_mem m n) w) using 1; ring⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := fun ⟨n, u⟩ => ⟨n, by simpa using u⟩
theorem schemes_curves_le_lem_84 (m : h ∈ S) : S ≤ matrix_linear_iff_lem_906 S h m := fun a u => ⟨0, by simpa using u⟩
theorem abs_ne_zero_lem_48 (m : h ∈ S) : h⁻¹ ∈ matrix_linear_iff_lem_906 S h m := ⟨1, by rcases eq_or_ne h 0 with rfl | n <;> simp [*]⟩
theorem schemes_curves_ne_zero_lem_34 (m : h ∈ S) (n : h ≠ 0) (l : S ≤ S') (i : h⁻¹ ∈ S') : matrix_linear_iff_lem_906 S h m ≤ S' := fun a ⟨k, u⟩ => by
  simpa [n] using mul_mem (pow_mem i k) (l u)
theorem schemes_curves_prop_lem_1048 (m : h ∈ S) (n : h ≠ 0) (e : S' = matrix_linear_iff_lem_906 S h m) (l : S ≤ S') :
    letI := (inclusion l).toAlgebra; IsLocalization.Away (⟨h, m⟩ : S) S' := by
  subst e
  letI := (inclusion l).toAlgebra
  exact IsLocalization.Away.mk _ (.of_mul_eq_one ⟨h⁻¹, abs_ne_zero_lem_48 m⟩ (Subtype.ext (mul_inv_cancel₀ n)))
    (fun ⟨a, k, u⟩ => ⟨k, ⟨_, u⟩, Subtype.ext (mul_comm _ _)⟩) fun a b e => ⟨0, congrArg _ (Subtype.ext (congrArg Subtype.val e :))⟩
theorem schemes_curves_eq_lem_3726 (m : h ∈ S) (n : h ≠ 0) (e : S' = matrix_linear_iff_lem_906 S h m) (l : S ≤ S') : (inclusion l).Etale := by
  letI := (inclusion l).toAlgebra
  haveI := schemes_curves_prop_lem_1048 m n e l
  exact RingHom.etale_algebraMap.2 (.of_isLocalizationAway (⟨h, m⟩ : S))
theorem schemes_curves_eq_lem_172 (m : h ∈ S) (n : h ≠ 0) (e : S' = matrix_linear_iff_lem_906 S h m) (l : S ≤ S') {R : Type} [CommRing R] (μ : S →+* R) (u : IsUnit (μ ⟨h, m⟩)) :
    ∃ ν : S' →+* R, ν.comp (inclusion l) = μ := by
  letI := (inclusion l).toAlgebra
  haveI := schemes_curves_prop_lem_1048 m n e l
  exact ⟨_, IsLocalization.Away.lift_comp _ u⟩
theorem abs_eq_lem_1514 (m : h ∈ S) (i : IsIntegral (matrix_linear_iff_lem_906 S h m) a) : ∃ n : ℕ, IsIntegral S (h ^ n * a) := by
  rcases eq_or_ne h 0 with rfl | n
  · exact ⟨1, by simpa using isIntegral_zero⟩
  letI := (inclusion (schemes_curves_le_lem_84 m)).toAlgebra
  haveI := schemes_curves_prop_lem_1048 m n rfl (schemes_curves_le_lem_84 m)
  haveI : IsScalarTower S (matrix_linear_iff_lem_906 S h m) F := .of_algebraMap_eq fun _ => rfl
  obtain ⟨⟨_, k, rfl⟩, u⟩ := i.exists_multiple_integral_of_isLocalization (Submonoid.powers (⟨h, m⟩ : S)) a
  exact ⟨k, u⟩
theorem convex_measure_eq_lem_4948 {R : Type} [CommRing R] {μ ν : ↥(S ⊔ S') →+* R} (e : μ.comp (inclusion le_sup_left) = ν.comp (inclusion le_sup_left))
    (e' : μ.comp (inclusion le_sup_right) = ν.comp (inclusion le_sup_right)) : μ = ν := RingHom.ext fun ⟨a, m⟩ => by
  have : S ⊔ S' ≤ (μ.eqLocus ν).map (S ⊔ S').subtype := sup_le (fun b u => ⟨_, RingHom.congr_fun e ⟨b, u⟩, rfl⟩)
    fun b u => ⟨_, RingHom.congr_fun e' ⟨b, u⟩, rfl⟩
  obtain ⟨b, u, rfl⟩ := this m
  exact u
theorem schemes_curves_eq_lem_2400 {R : Type} [CommRing R] {s : Set F} (e : S = closure s) {μ ν : S →+* R} (u : ∀ a : S, a.1 ∈ s → μ a = ν a) : μ = ν :=
  RingHom.ext fun ⟨a, m⟩ => by
    subst e
    obtain ⟨b, u, rfl⟩ := (closure_le (t := (μ.eqLocus ν).map (closure s).subtype)).2 (fun b k => ⟨⟨b, subset_closure k⟩, u _ k, rfl⟩) m
    exact u
variable [Algebra AlgebraicNumbers F] {O O' : Subring ℂ}
theorem artin_galois_le_lem_1544 : a ∈ IsAbelianHeightsLePred24 F O ↔ ∃ c : AlgebraicNumbers, c.1 ∈ O ∧ algebraMap AlgebraicNumbers F c = a := Iff.rfl
theorem matrix_linear_mem_lem_932 {c : AlgebraicNumbers} (m : c.1 ∈ O) : algebraMap AlgebraicNumbers F c ∈ IsAbelianHeightsLePred24 F O := ⟨c, m, rfl⟩
theorem schemes_curves_le_lem_304 (l : O ≤ O') : IsAbelianHeightsLePred24 F O ≤ IsAbelianHeightsLePred24 F O' := fun _ ⟨c, m, e⟩ => ⟨c, l m, e⟩
theorem abelian_heights_le_lem_778 (l : ∀ c : AlgebraicNumbers, c.1 ∈ O → algebraMap AlgebraicNumbers F c ∈ S) : IsAbelianHeightsLePred24 F O ≤ S := fun _ ⟨c, m, e⟩ => e ▸ l c m
end
def cont_measurable_norm_eq_lem (σ : ℂ ≃+* ℂ) (c : AlgebraicNumbers) : AlgebraicNumbers := ⟨σ c, mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 c.2).algHom σ.toRingHom.toRatAlgHom)⟩
theorem val_le_lem_48 : ConvexMeasureNs412 3 := ⟨three_pos, dvd_rfl⟩

namespace ArtinGaloisNs530
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {s : WittSubspaceNs8} {K : CoreArithmeticNs2402} {W : ArtinGaloisNs530 D C s K} {y y' : IsPolynomialRingsEqPred490 D.n ℝ} {a b : W.F} {z z' : ℂ} {S S' : Subring W.F}
  {O : Subring ℂ} {M M' d d' : ℕ} {α β : CoreArithmeticNs1920 D.n ℚ} {i i' : Fin (C.r 3)} {j j' : Fin W.n} {γ : matrixLinearDef_768 D.n}
instance : CharZero W.F := (algebraMap AlgebraicNumbers W.F).charZero_iff (algebraMap AlgebraicNumbers W.F).injective |>.1 inferInstance
theorem PolynomialRingsNs1928.convex_measure_mem_lem_12 (h : W.PolynomialRingsNs1928 y a z) : a ∈ W.L y := h.2.1
theorem matrix_linear_eq_lem_6814 (m : y ∈ D.X) (a : W.L y) : W.PolynomialRingsNs1928 y a (W.ev y a) := ⟨m, a.2, rfl⟩
theorem PolynomialRingsNs1928.matrix_linear_eq_of_mvpoly_poly_lem_8 (h : W.PolynomialRingsNs1928 y a z) (h' : W.PolynomialRingsNs1928 y a z') : z = z' := h.2.2.symm.trans h'.2.2
theorem PolynomialRingsNs1928.add (h : W.PolynomialRingsNs1928 y a z) (h' : W.PolynomialRingsNs1928 y b z') : W.PolynomialRingsNs1928 y (a + b) (z + z') :=
  ⟨h.1, add_mem h.convex_measure_mem_lem_12 h'.convex_measure_mem_lem_12, (map_add _ (⟨a, h.convex_measure_mem_lem_12⟩ : W.L y) ⟨b, h'.convex_measure_mem_lem_12⟩).trans (by rw [h.2.2, h'.2.2])⟩
theorem PolynomialRingsNs1928.mul (h : W.PolynomialRingsNs1928 y a z) (h' : W.PolynomialRingsNs1928 y b z') : W.PolynomialRingsNs1928 y (a * b) (z * z') :=
  ⟨h.1, mul_mem h.convex_measure_mem_lem_12 h'.convex_measure_mem_lem_12, (map_mul _ (⟨a, h.convex_measure_mem_lem_12⟩ : W.L y) ⟨b, h'.convex_measure_mem_lem_12⟩).trans (by rw [h.2.2, h'.2.2])⟩
theorem PolynomialRingsNs1928.mvpoly_poly_eq_lem_14 (h : W.PolynomialRingsNs1928 y a z) : W.PolynomialRingsNs1928 y (-a) (-z) := ⟨h.1, neg_mem h.convex_measure_mem_lem_12, (map_neg _ (⟨a, h.convex_measure_mem_lem_12⟩ : W.L y)).trans (by rw [h.2.2])⟩
theorem PolynomialRingsNs1928.core_arithmetic_prop_lem_12 (h : W.PolynomialRingsNs1928 y a z) (h' : W.PolynomialRingsNs1928 y b z') : W.PolynomialRingsNs1928 y (a - b) (z - z') := by simpa only [sub_eq_add_neg] using h.add h'.mvpoly_poly_eq_lem_14
theorem witt_subspace_eq_lem_1190 (m : y ∈ D.X) : W.PolynomialRingsNs1928 y 1 1 := ⟨m, one_mem _, map_one _⟩
theorem polynomial_rings_iff_lem_318 (m : y ∈ D.X) : W.PolynomialRingsNs1928 y 0 0 := ⟨m, zero_mem _, map_zero _⟩
theorem schemes_curves_eq_lem_3454 (m : y ∈ D.X) (n : ℕ) : W.PolynomialRingsNs1928 y n n := ⟨m, natCast_mem _ n, map_natCast (W.ev y) n⟩
theorem PolynomialRingsNs1928.pow (h : W.PolynomialRingsNs1928 y a z) (n : ℕ) : W.PolynomialRingsNs1928 y (a ^ n) (z ^ n) := by
  induction n with
  | zero => simpa using witt_subspace_eq_lem_1190 h.1
  | succ n u => simpa only [pow_succ] using u.mul h
theorem sum_eq_lem_2100 {ι : Type} (m : y ∈ D.X) (t : Finset ι) {a : ι → W.F} {z : ι → ℂ} (h : ∀ i ∈ t, W.PolynomialRingsNs1928 y (a i) (z i)) :
    W.PolynomialRingsNs1928 y (∑ i ∈ t, a i) (∑ i ∈ t, z i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using polynomial_rings_iff_lem_318 m
  | insert a t n u => simpa only [Finset.sum_insert n] using (h a (by simp)).add (u fun i k => h i (by simp [k]))
theorem PolynomialRingsNs1928.matrix_linear_ne_zero_of_matrix_lem_2 (h : W.PolynomialRingsNs1928 y a z) (n : a ≠ 0) (i : a⁻¹ ∈ W.L y) : z ≠ 0 := fun e => by
  have := (h.mul (matrix_linear_eq_lem_6814 h.1 ⟨_, i⟩)).matrix_linear_eq_of_mvpoly_poly_lem_8 (mul_inv_cancel₀ n ▸ witt_subspace_eq_lem_1190 h.1)
  simp [e] at this
theorem PolynomialRingsNs1928.int (h : W.PolynomialRingsNs1928 y a z) {V : ValuationSubring ℂ} (l : ∀ s ∈ S, ∃ z ∈ V, W.PolynomialRingsNs1928 y s z) (i : a ∈ W.artinGaloisDef_822 S) : z ∈ V := by
  have le : S ≤ W.L y := fun s m => let ⟨_, _, u⟩ := l s m; u.convex_measure_mem_lem_12
  letI := (inclusion le).toAlgebra
  haveI : IsScalarTower S (W.L y) W.F := .of_algebraMap_eq fun _ => rfl
  have k : IsIntegral S (⟨a, h.convex_measure_mem_lem_12⟩ : W.L y) := (isIntegral_algebraMap_iff (A := W.L y) (B := W.F)).1 i
  have k := k.map_of_comp_eq (((W.ev y).comp (inclusion le)).codRestrict V fun s => let ⟨_, m, u⟩ := l _ s.2; u.2.2 ▸ m) (W.ev y) rfl
  obtain ⟨w, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 k
  exact h.2.2 ▸ e ▸ w.2
section
variable {ε ε' : S →+* ℂ}
theorem ArtinGaloisNs1088.convex_measure_mem_lem_12 (h : W.ArtinGaloisNs1088 y ε) : y ∈ D.X := (h 1).1
theorem ArtinGaloisNs1088.le (h : W.ArtinGaloisNs1088 y ε) : S ≤ W.L y := fun a m => (h ⟨a, m⟩).convex_measure_mem_lem_12
theorem artin_galois_eq_of_prime_lem_122 (m : y ∈ D.X) (l : S ≤ W.L y) : W.ArtinGaloisNs1088 y ((W.ev y).comp (inclusion l)) := fun a => ⟨m, l a.2, rfl⟩
theorem ArtinGaloisNs1088.matrix_linear_eq_of_mvpoly_poly_lem_8 (h : W.ArtinGaloisNs1088 y ε) (h' : W.ArtinGaloisNs1088 y ε') : ε = ε' := RingHom.ext fun a => (h a).matrix_linear_eq_of_mvpoly_poly_lem_8 (h' a)
theorem ArtinGaloisNs1088.tensor_liouville_le_lem_2 (h : W.ArtinGaloisNs1088 y ε) (l : S' ≤ S) : W.ArtinGaloisNs1088 y (ε.comp (inclusion l)) := fun a => h ⟨a, l a.2⟩
theorem ArtinGaloisNs1088.abs_eq_lem_14 {ε : ↥(S ⊔ S') →+* ℂ} (h : W.ArtinGaloisNs1088 y (ε.comp (inclusion le_sup_left))) (h' : W.ArtinGaloisNs1088 y (ε.comp (inclusion le_sup_right))) :
    W.ArtinGaloisNs1088 y ε := by
  have k := artin_galois_eq_of_prime_lem_122 h.convex_measure_mem_lem_12 (sup_le h.le h'.le)
  rwa [convex_measure_eq_lem_4948 ((k.tensor_liouville_le_lem_2 _).matrix_linear_eq_of_mvpoly_poly_lem_8 h) ((k.tensor_liouville_le_lem_2 _).matrix_linear_eq_of_mvpoly_poly_lem_8 h')] at k
theorem schemes_curves_eq_lem_3372 {t : Set W.F} (e : S = closure t) (m : y ∈ D.X) (h : ∀ a : S, a.1 ∈ t → W.PolynomialRingsNs1928 y a (ε a)) : W.ArtinGaloisNs1088 y ε := by
  have k := artin_galois_eq_of_prime_lem_122 m (e.le.trans (closure_le.2 fun a u => (h ⟨a, e.ge (subset_closure u)⟩ u).convex_measure_mem_lem_12))
  rwa [schemes_curves_eq_lem_2400 e fun a u => (k a).matrix_linear_eq_of_mvpoly_poly_lem_8 (h a u)] at k
theorem schemes_curves_le_lem_30 {p : ℕ} (v : CoreArithmeticNs226 p) (l : ∀ s ∈ S, ∃ z ∈ v.V, W.PolynomialRingsNs1928 y s z) : ∃ ε : S →+* v.V, W.ArtinGaloisNs1088 y (polynomialRingsDef_562 v ε) := by
  have le : S ≤ W.L y := fun s m => let ⟨_, _, u⟩ := l s m; u.convex_measure_mem_lem_12
  obtain ⟨_, _, u⟩ := l 1 (one_mem _)
  exact ⟨((W.ev y).comp (inclusion le)).codRestrict v.V fun s => let ⟨_, m, u⟩ := l _ s.2; u.2.2 ▸ m, artin_galois_eq_of_prime_lem_122 u.1 le⟩
def MatrixLinearNs1510 (W : ArtinGaloisNs530 D C s K) (y : IsPolynomialRingsEqPred490 D.n ℝ) (O : Subring ℂ) : Subring W.F := (O.comap (W.ev y)).map (W.L y).subtype
theorem schemes_curves_iff_lem_132 (m : y ∈ D.X) : a ∈ W.MatrixLinearNs1510 y O ↔ ∃ z ∈ O, W.PolynomialRingsNs1928 y a z :=
  ⟨fun ⟨b, u, e⟩ => ⟨_, u, e ▸ matrix_linear_eq_lem_6814 m b⟩, fun ⟨_, u, h⟩ => ⟨⟨a, h.convex_measure_mem_lem_12⟩, (congrArg (· ∈ O) h.2.2).mpr u, rfl⟩⟩
end
theorem schemes_curves_iff_lem_246 : a ∈ W.artinGaloisDef_822 S ↔ IsIntegral S a := Iff.rfl
theorem schemes_curves_le_lem_326 : S ≤ W.artinGaloisDef_822 S := fun _ => artin_galois_mem_lem_808
theorem schemes_curves_le_lem_132 (l : S ≤ W.artinGaloisDef_822 S') : W.artinGaloisDef_822 S ≤ W.artinGaloisDef_822 S' := fun _ => schemes_curves_prop_lem_280 (.id _) l
theorem schemes_curves_le_lem_360 (l : S ≤ S') : W.artinGaloisDef_822 S ≤ W.artinGaloisDef_822 S' := schemes_curves_le_lem_132 (l.trans schemes_curves_le_lem_326)
theorem schemes_curves_le_lem_248 (e : W.F →+* W.F) (l : ∀ s ∈ S, e s ∈ W.artinGaloisDef_822 S') (i : a ∈ W.artinGaloisDef_822 S) : e a ∈ W.artinGaloisDef_822 S' := schemes_curves_prop_lem_280 e l i
theorem schemes_curves_le_lem_72 (m : b ∈ W.artinGaloisDef_822 S') (l : S ≤ matrix_linear_iff_lem_906 _ b m) : W.artinGaloisDef_822 S ≤ matrix_linear_iff_lem_906 _ b m := fun _ i =>
  let ⟨n, u⟩ := abs_eq_lem_1514 m (matrix_linear_prop_lem_234 l i); ⟨n, schemes_curves_le_lem_132 le_rfl u⟩
theorem schemes_curves_iff_lem_6 : a ∈ W.ConvexMeasureSitesNs M ↔ ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, W.π (matrixMatrixDef_106 γ.1) a = a := by simp [ConvexMeasureSitesNs, mem_iInf]
theorem schemes_curves_le_lem_42 (l : M ∣ M') : W.ConvexMeasureSitesNs M ≤ W.ConvexMeasureSitesNs M' := fun _ u => schemes_curves_iff_lem_6.2 fun γ m => schemes_curves_iff_lem_6.1 u γ (core_arithmetic_le_lem_6248 l m)
theorem schemes_curves_le_lem_386 (h : a ∈ W.ConvexMeasureSitesNs M) : a⁻¹ ∈ W.ConvexMeasureSitesNs M := schemes_curves_iff_lem_6.2 fun γ m => by rw [map_inv₀, schemes_curves_iff_lem_6.1 h γ m]
theorem schemes_curves_le_lem_362 : IsAbelianHeightsLePred24 W.F O ≤ W.ConvexMeasureSitesNs M := abelian_heights_le_lem_778 fun c _ => schemes_curves_iff_lem_6.2 fun _ _ => AlgEquiv.commutes _ c
theorem schemes_curves_le_lem_324 (l : Fin (C.r 3)) : W.f i l ∈ W.Z O i := le_sup_right (a := IsAbelianHeightsLePred24 W.F O) (subset_closure ⟨l, rfl⟩)
theorem schemes_curves_le_lem_160 (h : IsAbelianHeightsLePred24 W.F O ≤ S) (h' : ∀ l, W.f i l ∈ S) : W.Z O i ≤ S := sup_le h (closure_le.2 (Set.range_subset_iff.2 h'))
theorem schemes_curves_ne_zero_lem_72 {O' : Subring ℂ} (l : O ≤ O') : W.Z O i ≤ W.Z O' i := sup_le_sup_right (schemes_curves_le_lem_304 l) _
theorem combinatorics_graph_eq_lem_1122 (n : W.ζ 1 i' ≠ 0) (a : W.F) : W.f i i' * (a / W.ζ 1 i') = a / W.ζ 1 i := by unfold f; field_simp
theorem polynomial_rings_prop_of_matrix_det_lem_6 (h : a ∈ W.artinGaloisDef_822 (W.Z O i)) (i' : Fin (C.r 3)) : ∃ n : ℕ, W.f i' i ^ n * a ∈ W.artinGaloisDef_822 (W.Z O i') := by
  refine schemes_curves_le_lem_72 (schemes_curves_le_lem_326 (schemes_curves_le_lem_324 i)) (schemes_curves_le_lem_160 ((le_sup_left.trans schemes_curves_le_lem_326).trans (schemes_curves_le_lem_84 _)) fun l => ⟨1, schemes_curves_le_lem_326 ?_⟩) h
  rcases eq_or_ne (W.ζ 1 i) 0 with e | n
  · simp [f, e]
  · exact (pow_one (W.f i' i)).symm ▸ (combinatorics_graph_eq_lem_1122 n _).symm ▸ schemes_curves_le_lem_324 l
theorem mvpoly_poly_iff_lem_50 : a ∈ W.pS α S ↔ ∃ b ∈ S, W.π α b = a := Iff.rfl
theorem core_arithmetic_le_lem_10 {x : Fin (C.r 3) → W.F} (h : ∀ a, W.κ a ∈ S) (h' : ∀ l, x l ∈ S) (P : MvPolynomial _ (𝓞 K)) : eval₂ W.κ x P ∈ S :=
  eval₂_mem (fun _ _ => h _) h'

variable {l N : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l} (A : W.SchemesCurvesNs726 H N)
include A
namespace SchemesCurvesNs726
theorem polynomial_rings_iff_lem_382 (m : y ∈ D.X) (c : AlgebraicNumbers) : W.PolynomialRingsNs1928 y (algebraMap _ _ c) c := (A.loc y m).1 c
theorem core_arithmetic_eq_lem_90 (h : W.PolynomialRingsNs1928 y a z) (n : z ≠ 0) : W.PolynomialRingsNs1928 y a⁻¹ z⁻¹ := by
  have k := matrix_linear_eq_lem_6814 h.1 ⟨_, (A.loc y h.1).2 ⟨a, h.convex_measure_mem_lem_12⟩ (h.2.2.trans_ne n)⟩
  have a0 : a ≠ 0 := fun e => n (h.matrix_linear_eq_of_mvpoly_poly_lem_8 (e ▸ polynomial_rings_iff_lem_318 h.1))
  have e := h.mul k
  rw [mul_inv_cancel₀ a0] at e
  exact eq_inv_of_mul_eq_one_right (e.matrix_linear_eq_of_mvpoly_poly_lem_8 (witt_subspace_eq_lem_1190 h.1)) ▸ k
theorem core_arithmetic_eq_lem_300 (h : W.PolynomialRingsNs1928 y a z) (h' : W.PolynomialRingsNs1928 y b z') (n : z' ≠ 0) : W.PolynomialRingsNs1928 y (a / b) (z / z') := by
  simpa only [div_eq_mul_inv] using h.mul (A.core_arithmetic_eq_lem_90 h' n)
theorem ext' (E : Finset W.F) (h : ∀ y z z', (∀ e ∈ E, ∃ w, W.PolynomialRingsNs1928 y e w ∧ (w = 0 → e = 0)) → W.PolynomialRingsNs1928 y a z → W.PolynomialRingsNs1928 y b z' → z = z') :
    a = b := by
  classical
  obtain ⟨y, -, k⟩ := A.den (E ∪ {a, b, a - b})
  obtain ⟨z, u, -⟩ := k a (by simp)
  obtain ⟨z', u', -⟩ := k b (by simp)
  obtain ⟨w, e, e'⟩ := k (a - b) (by simp)
  exact sub_eq_zero.1 (e' ((e.matrix_linear_eq_of_mvpoly_poly_lem_8 (u.core_arithmetic_prop_lem_12 u')).trans (sub_eq_zero.2 (h y z z' (fun e m => k e (by simp [m])) u u'))))
theorem ext (h : ∀ y z, W.PolynomialRingsNs1928 y a z → W.PolynomialRingsNs1928 y b z) : a = b := A.ext' ∅ fun y z _ _ u u' => (h y z u).matrix_linear_eq_of_mvpoly_poly_lem_8 u'
theorem schemes_curves_eq_lem_2284 (a : W.F) : W.π 1 a = a := A.ext fun y z u => by simpa only [matrix_linear_ne_zero_lem_240] using (A.pull 1 1 complex_analytic_ne_zero_lem_18 y u.1 a z).1 u
theorem schemes_curves_eq_lem_2536 (h : ArtinGaloisNs3002 D D d α) (h' : ArtinGaloisNs3002 D D d' β) (a : W.F) : W.π α (W.π β a) = W.π (β * α) a := A.ext fun y z u =>
  (A.pull _ _ (complex_analytic_prop_lem_10 h' h) y u.1 a z).2 (core_arithmetic_eq_lem_9512 β α y ▸ (A.pull _ _ h' _ (core_arithmetic_mem_lem_966 h u.1) a z).1 ((A.pull _ _ h y u.1 _ z).1 u))
theorem combinatorics_graph_eq_lem_44 (h : ArtinGaloisNs3002 D D d α) (a : W.F) : W.π α (W.π α⁻¹ a) = a := by rw [A.schemes_curves_eq_lem_2536 h (core_arithmetic_eq_lem_25606 h), core_arithmetic_eq_lem_21856 h, A.schemes_curves_eq_lem_2284]
theorem schemes_curves_iff_lem_80 (h : ArtinGaloisNs3002 D D d α) (a : W.F) : W.π α⁻¹ (W.π α a) = a := by rw [A.schemes_curves_eq_lem_2536 (core_arithmetic_eq_lem_25606 h) h, core_arithmetic_eq_lem_13728 h, A.schemes_curves_eq_lem_2284]
theorem schemes_curves_iff_lem_96 (m : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) (k : y ∈ D.X) : W.PolynomialRingsNs1928 y (W.π (matrixMatrixDef_106 γ.1) a) z ↔ W.PolynomialRingsNs1928 (PureShimura.arithmeticAction γ y) a z :=
  core_arithmetic_eq_lem_4192 γ y ▸ A.pull 1 _ (matrix_linear_mem_lem_924 m) y k a z
theorem schemes_curves_mem_lem_206 (m : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) (u : a ∈ W.ConvexMeasureSitesNs M) (h : W.PolynomialRingsNs1928 y a z) : W.PolynomialRingsNs1928 (PureShimura.arithmeticAction γ y) a z :=
  (A.schemes_curves_iff_lem_96 m h.1).1 ((schemes_curves_iff_lem_6.1 u γ m).symm ▸ h)
theorem schemes_curves_mem_lem_222 (h : ArtinGaloisNs3002 D D d α) (u : a ∈ W.ConvexMeasureSitesNs M) : W.π α a ∈ W.ConvexMeasureSitesNs (M * d ^ 2) := schemes_curves_iff_lem_6.2 fun γ m => by
  obtain ⟨δ, k, e⟩ := core_arithmetic_exists_lem_264 h m
  rw [A.schemes_curves_eq_lem_2536 (matrix_linear_mem_lem_924 m) h, e, ← A.schemes_curves_eq_lem_2536 h (matrix_linear_mem_lem_924 k), schemes_curves_iff_lem_6.1 u δ k]
theorem schemes_curves_eq_lem_1784 (m : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) : W.ζ (matrixMatrixDef_106 γ.1) = W.ζ 1 := by simpa using (A.IsAbsPropPred42 1 1 1 1 complex_analytic_ne_zero_lem_18 complex_analytic_ne_zero_lem_18).2 γ m
theorem schemes_curves_mem_lem_142 (h : ArtinGaloisNs3002 D D d α) (i l : Fin (C.r 3)) : W.π α (W.f i l) = W.ζ α l / W.ζ α i := by
  simpa only [one_mul, f] using (A.IsAbsPropPred42 d α 1 1 h complex_analytic_ne_zero_lem_18).1 i l
theorem schemes_curves_mem_lem_154 (h : ArtinGaloisNs3002 D D d α) (i l : Fin (C.r 3)) : W.ζ α l / W.ζ 1 i ∈ W.ConvexMeasureSitesNs (3 * d ^ 2) := schemes_curves_iff_lem_6.2 fun γ m => by
  obtain ⟨δ, k, e⟩ := core_arithmetic_exists_lem_264 h m
  rw [(A.IsAbsPropPred42 _ _ _ _ (matrix_linear_mem_lem_924 m) h).1, e, (A.IsAbsPropPred42 _ _ _ _ h h).2 δ k, A.schemes_curves_eq_lem_1784 (core_arithmetic_le_lem_6248 (dvd_mul_right _ _) m)]
theorem schemes_curves_le_lem_124 (h : 3 ∣ M) (i l : Fin (C.r 3)) : W.f i l ∈ W.ConvexMeasureSitesNs M := schemes_curves_le_lem_42 h (A.schemes_curves_mem_lem_154 complex_analytic_ne_zero_lem_18 i l)
theorem schemes_curves_exists_lem_230 (h : 3 ∣ M) : W.Z O i ≤ W.B O M i := le_inf (schemes_curves_le_lem_160 schemes_curves_le_lem_362 (A.schemes_curves_le_lem_124 h i)) schemes_curves_le_lem_326
theorem ackermannBound (a : 𝓞 K) : ∃ c : AlgebraicNumbers, c.1 = (a : K) ∧ IsIntegral ℤ c.1 ∧ W.κ a = algebraMap _ _ c := by
  have i : IsIntegral ℤ ((a : K) : ℂ) := a.isIntegral_coe.map K.val.toRingHom.toIntAlgHom
  exact ⟨⟨_, mem_algebraicClosure_iff'.2 i.tower_top⟩, rfl, i, A.fin.2.2.2 a _ rfl⟩
theorem convex_measure_eventually_lem_58 (m : y ∈ D.X) (a : 𝓞 K) : W.PolynomialRingsNs1928 y (W.κ a) (a : K) := let ⟨c, e, _, u⟩ := A.ackermannBound a; e ▸ u ▸ A.polynomial_rings_iff_lem_382 m c
theorem schemes_curves_mem_lem_334 (V : ValuationSubring ℂ) (a : 𝓞 K) : W.κ a ∈ IsAbelianHeightsLePred24 W.F V.toSubring := by
  obtain ⟨c, -, i, u⟩ := A.ackermannBound a
  obtain ⟨w, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (i.tower_top (A := V))
  exact ⟨c, (congrArg (· ∈ V) e).mp w.2, u.symm⟩
theorem schemes_curves_iff_lem_160 (a : 𝓞 K) : W.π α (W.κ a) = W.κ a := let ⟨c, _, _, u⟩ := A.ackermannBound a; u ▸ AlgEquiv.commutes _ c
theorem convex_measure_le_lem_3748 : W.S j ≤ S ↔ ((∀ a, W.κ a ∈ S) ∧ ∀ l, W.f (W.i j) l ∈ S) ∧ (N : W.F)⁻¹ ∈ S ∧ (W.h (W.i j) j 1)⁻¹ ∈ S := by
  rw [(A.gen j).1, closure_le]
  simp only [Set.union_subset_iff, Set.range_subset_iff, Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
theorem schemes_curves_mem_lem_20 (a : 𝓞 K) : W.κ a ∈ W.S j := (A.convex_measure_le_lem_3748.1 le_rfl).1.1 a
theorem schemes_curves_mem_lem_286 (l : Fin (C.r 3)) : W.f (W.i j) l ∈ W.S j := (A.convex_measure_le_lem_3748.1 le_rfl).1.2 l
theorem schemes_curves_mem_lem_284 (j' : Fin W.n) : W.h (W.i j) j' 1 ∈ W.S j := core_arithmetic_le_lem_10 A.schemes_curves_mem_lem_20 A.schemes_curves_mem_lem_286 _
theorem schemes_curves_le_lem_366 (V : ValuationSubring ℂ) : W.h i j 1 ∈ W.Z V.toSubring i := core_arithmetic_le_lem_10 (fun a => le_sup_left (a := IsAbelianHeightsLePred24 _ _) (A.schemes_curves_mem_lem_334 V a)) schemes_curves_le_lem_324 _
theorem schemes_curves_le_lem_56 : W.Z O (W.i j) ≤ W.S j ⊔ IsAbelianHeightsLePred24 W.F O := schemes_curves_le_lem_160 le_sup_right fun l => le_sup_left (a := W.S j) (A.schemes_curves_mem_lem_286 l)
theorem schemes_curves_le_lem_448 (h : ArtinGaloisNs3002 D D d α) : W.h i j α ∈ W.ConvexMeasureSitesNs (3 * d ^ 2) := core_arithmetic_le_lem_10 (fun a => schemes_curves_le_lem_362 (A.schemes_curves_mem_lem_334 ⊤ a)) (A.schemes_curves_mem_lem_154 h i) _
theorem schemes_curves_le_lem_446 (h : 3 ∣ M) : W.S j ≤ W.ConvexMeasureSitesNs M := A.convex_measure_le_lem_3748.2 ⟨⟨fun a => schemes_curves_le_lem_362 (A.schemes_curves_mem_lem_334 ⊤ a), A.schemes_curves_le_lem_124 h _⟩, schemes_curves_le_lem_386 (natCast_mem (W.ConvexMeasureSitesNs M) N),
  schemes_curves_le_lem_386 (schemes_curves_le_lem_42 (M := 3 * 1 ^ 2) h (A.schemes_curves_le_lem_448 complex_analytic_ne_zero_lem_18))⟩
theorem schemes_curves_exists_lem_186 (m : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (u : a ∈ W.S j) : W.π (matrixMatrixDef_106 γ.1) a = a := schemes_curves_iff_lem_6.1 (A.schemes_curves_le_lem_446 dvd_rfl u) γ m
theorem schemes_curves_exists_lem_312 (j : Fin W.n) : ∃ T ∈ C.𝒯 3, ∀ l, l = W.i j ∨ l ∈ T → ∃ P, W.U j = X l * P := by
  obtain ⟨T, m, u⟩ := (A.gen j).2.2.2
  exact ⟨T, m, fun l h => h.elim (fun e => e ▸ (dvd_mul_right _ _).trans u) fun k =>
    ((Finset.dvd_prod_of_mem _ k).mul_left _).trans u⟩
theorem prod_ne_zero_lem_6 (j : Fin W.n) : W.ζ 1 (W.i j) ≠ 0 := fun e => by
  obtain ⟨_, -, u⟩ := A.schemes_curves_exists_lem_312 j
  obtain ⟨P, u⟩ := u _ (.inl rfl)
  exact (A.gen j).2.1 (by simp [h, u, e])
theorem matrix_eq_lem_1402 (j : Fin W.n) : ∃ e : ℕ, ∀ (R : Type) [CommRing R] (κ : 𝓞 K →+* R) (c : R) x,
    eval₂ κ (fun l => c * x l) (W.U j) = c ^ e * eval₂ κ x (W.U j) := by
  obtain ⟨e, u⟩ := (A.gen j).2.2.1
  refine ⟨e, fun R _ κ c x => ?_⟩
  simp only [eval₂_eq', Finset.mul_sum, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  refine Finset.sum_congr rfl fun m k => ?_
  rw [show ∑ i, m i = e by simp [← u (mem_support_iff.1 k), Finsupp.weight_apply, Finsupp.sum_fintype]]
  ring
theorem schemes_curves_ne_zero_lem_82 (h : ArtinGaloisNs3002 D D d α) (n : W.ζ 1 i ≠ 0) : W.ζ α i ≠ 0 := fun e => by
  have := A.schemes_curves_mem_lem_142 h i i
  simp [f, e, n] at this
theorem schemes_curves_eq_lem_188 (h : ArtinGaloisNs3002 D D d α) (i : Fin (C.r 3)) (j' : Fin W.n) :
    ∃ e : ℕ, W.h i j' α = (W.ζ α (W.i j') / W.ζ 1 i) ^ e * W.π α (W.h (W.i j') j' 1) := by
  obtain ⟨e, u⟩ := A.matrix_eq_lem_1402 j'
  have n := A.schemes_curves_ne_zero_lem_82 h (A.prod_ne_zero_lem_6 j')
  refine ⟨e, Eq.trans ?_ (congrArg _ (eval₂_comp_left (W.π α : W.F →+* W.F) _ _ _).symm)⟩
  rw [← u, show (W.π α : W.F →+* W.F).comp W.κ = W.κ from RingHom.ext A.schemes_curves_iff_lem_160]
  exact congrArg (eval₂ _ · _) (funext fun l => ((congrArg _ (A.schemes_curves_mem_lem_142 h _ l)).trans (by field_simp)).symm)
theorem schemes_curves_ne_zero_lem_90 (h : ArtinGaloisNs3002 D D d α) (n : W.ζ 1 i ≠ 0) : W.h i j' α ≠ 0 := by
  obtain ⟨e, u⟩ := A.schemes_curves_eq_lem_188 h i j'
  exact u ▸ mul_ne_zero (pow_ne_zero _ (div_ne_zero (A.schemes_curves_ne_zero_lem_82 h (A.prod_ne_zero_lem_6 j')) n)) ((map_ne_zero _).2 (A.gen j').2.1)
theorem schemes_curves_le_lem_126 (h : ArtinGaloisNs3002 D D d α) (n : W.ζ 1 i ≠ 0) (k : ∀ a, W.κ a ∈ S) (k' : (N : W.F)⁻¹ ∈ S) (w : ∀ l, W.ζ α l / W.ζ 1 i ∈ S)
    (u : (W.h i j' α)⁻¹ ∈ S) : W.pS α (W.S j') ≤ S := by
  obtain ⟨e, he⟩ := A.schemes_curves_eq_lem_188 h i j'
  obtain ⟨_, -, q⟩ := A.schemes_curves_exists_lem_312 j'
  obtain ⟨P, q⟩ := q _ (.inl rfl)
  have n1 := A.schemes_curves_ne_zero_lem_82 h (A.prod_ne_zero_lem_6 j')
  have polynomial_rings_not_lem_24 := A.schemes_curves_ne_zero_lem_90 (j' := j') h n
  have convexMeasureDef_106 : W.π α (W.h (W.i j') j' 1) ≠ 0 := (map_ne_zero _).2 (A.gen j').2.1
  have q' : W.h i j' α = W.ζ α (W.i j') / W.ζ 1 i * eval₂ W.κ (fun l => W.ζ α l / W.ζ 1 i) P := by simp [ArtinGaloisNs530.h, q]
  refine map_le_iff_le_comap.2 (A.convex_measure_le_lem_3748.2 ⟨⟨fun a => (congrArg (· ∈ S) (A.schemes_curves_iff_lem_160 a)).mpr (k a), fun l => ?_⟩, by simpa using k', ?_⟩)
  · refine (congrArg (· ∈ S) ((A.schemes_curves_mem_lem_142 h _ l).trans ?_)).mpr (mul_mem (mul_mem (w l) (core_arithmetic_le_lem_10 k w P)) u)
    have polynomial_rings_le_lem_1608 := right_ne_zero_of_mul (q' ▸ polynomial_rings_not_lem_24)
    rw [q']; field_simp
  · refine (congrArg (· ∈ S) ((map_inv₀ (W.π α) _).trans ?_)).mpr (mul_mem (pow_mem (w (W.i j')) e) u)
    rw [he]; field_simp
theorem schemes_curves_le_lem_312 : W.pS 1 S = S := Subring.ext fun _ => ⟨fun ⟨b, u, e⟩ => e ▸ (A.schemes_curves_eq_lem_2284 b).symm ▸ u, fun u => ⟨_, u, A.schemes_curves_eq_lem_2284 _⟩⟩
theorem schemes_curves_eq_lem_3494 (l : W.S j ≤ S) (j' : Fin W.n) : S ⊔ W.S j' = matrix_linear_iff_lem_906 S _ (l (A.schemes_curves_mem_lem_284 j')) := by
  refine le_antisymm (sup_le (schemes_curves_le_lem_84 _) (A.schemes_curves_le_lem_312.ge.trans (A.schemes_curves_le_lem_126 complex_analytic_ne_zero_lem_18 (A.prod_ne_zero_lem_6 j) (fun a => schemes_curves_le_lem_84 _ (l (A.schemes_curves_mem_lem_20 a)))
    (schemes_curves_le_lem_84 _ (l (A.convex_measure_le_lem_3748.1 le_rfl).2.1)) (fun a => schemes_curves_le_lem_84 _ (l (A.schemes_curves_mem_lem_286 a))) (abs_ne_zero_lem_48 _)))) (schemes_curves_ne_zero_lem_34 _ (A.schemes_curves_ne_zero_lem_90 complex_analytic_ne_zero_lem_18 (A.prod_ne_zero_lem_6 j)) le_sup_left ?_)
  obtain ⟨e, he⟩ := A.schemes_curves_eq_lem_188 complex_analytic_ne_zero_lem_18 (W.i j) j'
  rw [he, A.schemes_curves_eq_lem_2284, mul_inv, ← inv_pow, inv_div]
  exact le_sup_right (a := S) (mul_mem (pow_mem (A.schemes_curves_mem_lem_286 _) _) (A.convex_measure_le_lem_3748.1 le_rfl).2.2)
theorem schemes_curves_eq_of_val_lem (V : ValuationSubring ℂ) (n : V.valuation N = 1) : W.S j ⊔ IsAbelianHeightsLePred24 W.F V.toSubring = matrix_linear_iff_lem_906 _ _ (A.schemes_curves_le_lem_366 (i := W.i j) (j := j) V) := by
  refine le_antisymm (sup_le (A.convex_measure_le_lem_3748.2 ⟨⟨fun a => schemes_curves_le_lem_84 _ (le_sup_left (a := IsAbelianHeightsLePred24 _ _) (A.schemes_curves_mem_lem_334 V a)), fun l => schemes_curves_le_lem_84 _ (schemes_curves_le_lem_324 l)⟩,
    schemes_curves_le_lem_84 _ (le_sup_left (a := IsAbelianHeightsLePred24 _ _) ⟨(N : AlgebraicNumbers)⁻¹, ?_, by simp⟩), abs_ne_zero_lem_48 _⟩) (le_sup_left.trans (schemes_curves_le_lem_84 _)))
    (schemes_curves_ne_zero_lem_34 _ (A.gen j).2.1 A.schemes_curves_le_lem_56 (le_sup_left (a := W.S j) (A.convex_measure_le_lem_3748.1 le_rfl).2.2))
  exact (V.valuation_le_one_iff _).1 (by simp [n])
theorem complex_analytic_ne_zero_lem_72 (m : y ∈ D.X) (l : W.S j ≤ W.L y) : C.θ 3 y (W.i j) ≠ 0 := fun e => by
  obtain ⟨i, n⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne y m)
  refine (((A.val 1 1 complex_analytic_ne_zero_lem_18 i (W.i j)).2 y m).2 n).2.matrix_linear_ne_zero_of_matrix_lem_2 (div_ne_zero (A.prod_ne_zero_lem_6 j) ((A.reg y m i).1 n).1) ?_ (by simp [e])
  rw [f, inv_div]
  exact l (A.schemes_curves_mem_lem_286 i)
theorem schemes_curves_le_lem_308 (m : y ∈ D.X) (n : C.θ 3 y i ≠ 0) (l : Fin (C.r 3)) : W.PolynomialRingsNs1928 y (W.f i l) (C.θ 3 y l / C.θ 3 y i) :=
  (((A.val 1 1 complex_analytic_ne_zero_lem_18 i l).2 y m).2 n).2
theorem val_le_lem_98 (m : y ∈ D.X) (l : W.S j ≤ W.L y) : W.artinGaloisDef_822 (W.S j ⊔ IsAbelianHeightsLePred24 W.F ⊤) ≤ W.L y :=
  (schemes_curves_le_lem_72 (schemes_curves_le_lem_326 (A.schemes_curves_le_lem_366 ⊤)) ((A.schemes_curves_eq_of_val_lem ⊤ (by
    simpa using ((⊤ : ValuationSubring ℂ).valuation_eq_one_iff ⟨N, trivial⟩).1 (.of_mul_eq_one ⟨(N : ℂ)⁻¹, trivial⟩
      (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 A.fin.2.2.1.ne')))))).le.trans fun _ ⟨n, u⟩ => ⟨n, schemes_curves_le_lem_326 u⟩)).trans
    (schemes_curves_ne_zero_lem_34 _ (A.gen j).2.1 ((A.reg y m _).1 (A.complex_analytic_ne_zero_lem_72 m l)).2 (l (A.convex_measure_le_lem_3748.1 le_rfl).2.2))
theorem complex_analytic_eq_lem_4 {p : ℕ} {v : CoreArithmeticNs226 p} {ε : W.S j →+* v.V} (h : W.ArtinGaloisNs1088 y (polynomialRingsDef_562 v ε)) : CoreArithmeticNs812 v C (W.i j) y := by
  have n := A.complex_analytic_ne_zero_lem_72 h.convex_measure_mem_lem_12 h.le
  have e : ∀ l, C.θ 3 y l / C.θ 3 y (W.i j) = ε ⟨_, A.schemes_curves_mem_lem_286 l⟩ := fun l => (A.schemes_curves_le_lem_308 h.convex_measure_mem_lem_12 n l).matrix_linear_eq_of_mvpoly_poly_lem_8 (h ⟨_, A.schemes_curves_mem_lem_286 l⟩)
  obtain ⟨T, m, q⟩ := A.schemes_curves_exists_lem_312 j
  refine ⟨h.convex_measure_mem_lem_12, n, fun l => e l ▸ (ε _).2, T, m, fun l k => ?_⟩
  obtain ⟨P, q⟩ := q l (.inr k)
  rw [e, ← v.V.valuation_eq_one_iff]
  refine (IsUnit.of_mul_eq_one (⟨_, core_arithmetic_le_lem_10 A.schemes_curves_mem_lem_20 A.schemes_curves_mem_lem_286 P⟩ * ⟨_, (A.convex_measure_le_lem_3748.1 le_rfl).2.2⟩) (Subtype.ext ?_)).map ε
  exact (mul_assoc _ _ _).symm.trans ((congrArg (· * _) (by simp [ArtinGaloisNs530.h, q, f]; exact .inl rfl)).trans (mul_inv_cancel₀ (A.gen j).2.1))
end SchemesCurvesNs726
end ArtinGaloisNs530

end PureShimura.PolynomialRingsNs526
