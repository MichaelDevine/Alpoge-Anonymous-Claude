import Proofs.CombinatoricsGraph.PureShimuraBoundsPolynomialRingsEq
import Proofs.MatrixLinear.TensorLiouvilleNs134LogCardSum
import Proofs.MatrixLinear.MatrixLinearNs744MatrixLinearEventually
import Proofs.MatrixLinear.MatrixLinearNs2616MatrixLinearMem

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.M.TensorLiouvilleNs134
open Matrix PureShimura PureShimura.L PureShimura.MatrixLinearNs832 PureShimura.MatrixLinearNs2616.ArtinGaloisNs2926 MvPolynomial PolynomialRingsNs274 Pointwise
open CoreArithmeticNs3762 (CoreArithmeticNs226 ArtinGaloisNs3002 matrixMatrixDef_106 coeff_deg_sum_mem_lem mvpoly_poly_eq_lem_4)
variable {D : PolynomialRingsNs280} {F : ℕ → ℕ} {b d : ℕ} {g a : CoreArithmeticNs1920 D.n ℚ} {x : IsPolynomialRingsEqPred490 D.n ℝ}

open PureShimura.ComplexAnalyticNs6 PureShimura.H PureShimura.H.MatrixLinearNs744 in
theorem matrix_linear_eq_zero_lem_450 (bs : IsConvexMeasureEqPred2) (val_fld_3436 : PureShimura.F.MatrixLinearNs2856) (al : ArtinGaloisStruct436) (matrix_linear_le_lem_842 : PureShimura.F.IsCompactExistsPred) (sum_le_lem_864 : IsMatrixLinearEventuallyPred28) (hx : x ∈ D.X) (f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ)
    (hF : ∀ 𝓡 : Subalgebra ℂ (IsPolynomialRingsEqPred490 D.n ℝ → ℂ), N.CoreArithmeticNs322.MatrixLinearNs2564 𝓡 mvpoly_poly_eq_lem_10 → f ∈ 𝓡) (z : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, f (arithmeticAction γ x) = 0) : ∀ y' ∈ D.X, f y' = 0 := by
  intro y' hy'
  obtain ⟨r, θ, 𝒯, hB⟩ := bs D 3 three_pos dvd_rfl
  have a1 : ∀ x : IsPolynomialRingsEqPred490 D.n ℝ, arithmeticAction 1 x = x := fun x => (congrArg (· *ᵥ x) matrix_eq_lem_1670).trans (one_mulVec x)
  have n0 : D.ArtinGaloisNs1668 ⊤ D.y₀ := ⟨WittSubspaceNs1056.matrix_linear_mem_lem_1022, fun _ _ _ _ => trivial, fun _ _ => matrix_linear_mem_lem_2534⟩
  have hW := (al D 3 _ θ 𝒯 three_pos dvd_rfl hB _ _ n0).1
  obtain ⟨B, h, U, -, h1, ⟨y₁, m1, n1⟩, h2, -, h3, Γ, le, 𝓡, -, coreArithmeticDef_584, k⟩ := sum_le_lem_864 D 3 _ θ 𝒯 three_pos dvd_rfl hB _ hW
  obtain ⟨-, -, y, hy, -⟩ := h2 _ m1 n1
  obtain ⟨t, sub, -⟩ := h3 y hy
  have h5 := (hW.2.2 _ {x ∈ D.X | ∀ f ∈ ({h} : Set _), f x = 0} (al D 3 _ θ 𝒯 three_pos dvd_rfl hB _ _ t.1).1.1
    ⟨_, Set.singleton_subset_iff.2 h1, rfl⟩ fun x m => (ne_or_eq (h x) 0).imp
      (fun k => (h2 x m k).imp fun _ k => ⟨k.1, k.2.imp fun _ k => ⟨sub k.1, k.2⟩⟩)
      fun k => ⟨hW.1.elim fun _ e => (e.2.le m).1, fun f e => e ▸ k⟩).resolve_right fun k => n1 ((k m1).2 h rfl)
  obtain ⟨γ, hγ, core_arithmetic_eq_lem_23628⟩ := (matrix_linear_le_lem_842 D U y t.1).2 3 _ _ n0 fun x m => h5 ⟨1, one_mem _, x, m, (a1 x).symm⟩
  have h7 : D.X ⊆ D.submoduleAbsDef U y := by
    have := Set.image_mono (f := arithmeticAction γ⁻¹) (show D.X ⊆ _ from fun x m => core_arithmetic_eq_lem_23628 ⟨m, matrix_linear_mem_lem_2534⟩)
    rwa [(WittSubspaceNs1056.combinatorics_graph_le_lem_676 (inv_mem hγ)).2, ← core_arithmetic_eq_lem_24950, inv_mul_cancel, core_arithmetic_eq_lem_248] at this
  obtain ⟨z₁, core_arithmetic_le_lem_4728, e1⟩ := matrix_linear_exists_lem_372 val_fld_3436 t.1 (h7 hx)
  obtain ⟨z₂, core_arithmetic_le_lem_2850, e2⟩ := matrix_linear_exists_lem_372 val_fld_3436 t.1 (h7 hy')
  have := k f (hF 𝓡 coreArithmeticDef_584) _ (k f (hF 𝓡 coreArithmeticDef_584) x (fun γ m => z γ (le m)) y hy _ (neg_mem core_arithmetic_le_lem_4728)) y hy _ core_arithmetic_le_lem_2850 1 (one_mem _)
  rwa [a1, e1, mulVec_neg, matrix_linear_eq_lem_11984, mulVec_mulVec y, mul_eq_one_comm.1 (matrix_exp_eq_lem _), one_mulVec, ← e2] at this
theorem abs_le_lem_1230 {n : ℕ} (h : 1 ≤ b) : MatrixLinearNs1282 b (1 : matrixLinearDef_768 n) := fun i j => by
  simp only [inv_one, Units.val_one, one_apply, and_self]; split_ifs <;> simp [h]
theorem abs_le_lem_502 {n : ℕ} {A B : CoreArithmeticNs1920 n ℤ} (h : ∀ i j, |A i j| ≤ b) (k : ∀ i j, |B i j| ≤ d) (i j) : |(A * B) i j| ≤ (n * (b * d) : ℕ) := by
  rw [mul_apply]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul Finset.univ _ ((b : ℤ) * d) fun l _ => (abs_mul _ _).trans_le
    (mul_le_mul (h i l) (k l j) (abs_nonneg _) (Nat.cast_nonneg b))).trans_eq (by simp))
theorem abs_le_lem_830 (j : ℕ) : ∀ γ ∈ {γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 | MatrixLinearNs1282 b γ} ^ j, γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 ∧ MatrixLinearNs1282 ((D.n * b + 1) ^ j) γ := by
  induction j with
  | zero => rintro _ rfl; exact ⟨one_mem _, abs_le_lem_1230 le_rfl⟩
  | succ j ih =>
    rw [pow_succ']
    rintro _ ⟨γ, u, β, v, rfl⟩
    have e : D.n * (b * (D.n * b + 1) ^ j) ≤ (D.n * b + 1) ^ (j + 1) := by
      rw [pow_succ', ← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    refine ⟨mul_mem u.1 (ih β v).1, fun i l => ⟨(abs_le_lem_502 (fun i l => (u.2 i l).1) (fun i l => ((ih β v).2 i l).1) i l).trans (Nat.cast_le.2 e), ?_⟩⟩
    exact (abs_le_lem_502 (fun i l => ((ih β v).2 i l).2) (fun i l => (u.2 i l).2) i l).trans (Nat.cast_le.2 (mul_comm b _ ▸ e))
theorem matrix_eq_lem_1512 (γ : matrixLinearDef_768 D.n) (y) : mvpoly_poly_eq_lem_10 (arithmeticAction γ y) = coeff_deg_sum_mem_lem (matrixMatrixDef_106 γ.1) *ᵥ mvpoly_poly_eq_lem_10 y := by rw [← matrix_eq_lem_2728, matrix_prime_coprime_eq_lem]
theorem sum_eq_of_card_lem_4 (pd : ∀ f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ, (∀ 𝓡 : Subalgebra ℂ (IsPolynomialRingsEqPred490 D.n ℝ → ℂ), N.CoreArithmeticNs322.MatrixLinearNs2564 𝓡 mvpoly_poly_eq_lem_10 → f ∈ 𝓡) → (∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, f (arithmeticAction γ x) = 0) →
    ∀ y' ∈ D.X, f y' = 0) (h : IsAbsExistsPred132 D 3 b) (o : 1 ≤ b) (k : ℕ) : ∃ (J : Type) (_ : Fintype J) (γ : J → matrixLinearDef_768 D.n),
    Fintype.card J ≤ (D.n + 1) ^ k ∧ (∀ j, γ j ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 ∧ MatrixLinearNs1282 ((D.n * b + 1) ^ ((D.n + 1) ^ k + 1)) (γ j)) ∧
      ∀ y ∈ D.X, ∃ t : J → ℂ, ∑ j, t j • ν k (mvpoly_poly_eq_lem_10 (arithmeticAction (γ j) x)) = ν k (mvpoly_poly_eq_lem_10 y) := by
  classical
  have ch := log_card_sum_le_lem (fun γ : matrixLinearDef_768 D.n => ν k (mvpoly_poly_eq_lem_10 (arithmeticAction γ x))) (fun γ => (matrix_linear_eq_of_matrix_lem_954 (coeff_deg_sum_mem_lem (matrixMatrixDef_106 γ.1))).imp fun ρ e β => by
    rw [← e, ← matrix_eq_lem_1512, Q.core_arithmetic_eq_lem_24950]) (S := {γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 | MatrixLinearNs1282 b γ}) ⟨one_mem _, abs_le_lem_1230 o⟩ fun γ u => ⟨inv_mem u.1, fun i j => (u.2 i j).symm⟩
  have fr : Module.finrank ℂ ((Fin k → Option (Fin D.n)) → ℂ) = (D.n + 1) ^ k := by simp
  rw [fr] at ch
  obtain ⟨s, s1, s2, witt_subspace_eq_lem_2272⟩ := exists_linearIndependent ℂ ((fun γ : matrixLinearDef_768 D.n => ν k (mvpoly_poly_eq_lem_10 (arithmeticAction γ x))) '' ({γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 | MatrixLinearNs1282 b γ} ^ ((D.n + 1) ^ k + 1)))
  have := witt_subspace_eq_lem_2272.finite
  have := Fintype.ofFinite s
  choose γ g1 g2 using fun j : s => s1 j.2
  refine ⟨s, this, γ, witt_subspace_eq_lem_2272.fintype_card_le_finrank.trans_eq fr, fun j => abs_le_lem_830 _ _ (g1 j), fun y m =>
    (Submodule.mem_span_range_iff_exists_fun ℂ).1 (by_contra fun n => ?_)⟩
  rw [funext g2, Subtype.range_coe, s2] at n
  obtain ⟨φ, u, v⟩ := Submodule.exists_dual_map_eq_bot_of_notMem n inferInstance
  refine u (pd (fun y => φ (ν k (mvpoly_poly_eq_lem_10 y))) (fun 𝓡 r => ?_) (fun β t => v.le ⟨_, ch β (h.1 t), rfl⟩) y m)
  convert sum_mem (t := Finset.univ) fun (f : Fin k → Option (Fin D.n)) _ => 𝓡.smul_mem (prod_mem (t := Finset.univ) fun i _ =>
    show (fun y => (f i).elim 1 (mvpoly_poly_eq_lem_10 y)) ∈ 𝓡 by cases f i; exacts [one_mem _, r _]) (φ (Pi.single f 1)) using 1
  funext y
  rw [pi_eq_sum_univ' (ν k (mvpoly_poly_eq_lem_10 y))]
  simp [ν, mul_comm]
def MatrixLinearNs16 {n : ℕ} (L : MatrixMatrixSumStruct n) {A : Type} [CommRing A] (t i : A) (ξ : IsPolynomialRingsEqPred490 n A) : CoreArithmeticNs1920 n A := t • (i • ad L A ξ - ad L A ξ ^ 2)
def abelianHeightsDef_396 {n : ℕ} {A : Type} [CommRing A] (P P' : CoreArithmeticNs1920 n A) : A := (P * P' + (1 - P) * (1 - P')).det
theorem mvpoly_poly_matrix_exists_lem_6 {ι : Type} {ξ : IsPolynomialRingsEqPred490 D.n (MvPolynomial ι ℂ)} (h : ∀ i, ξ i ∈ coefficientNorm ι ^ 1) : MatrixLinearNs898 1 (ad D.L _ ξ) := fun i j => by
  rw [PureShimura.ad, Matrix.sum_apply]
  exact sum_mem fun k _ => show ξ k * ((D.L.c k i j : ℤ) : MvPolynomial ι ℂ) ∈ _ by
    rw [mul_comm, ← zsmul_eq_mul]; exact zsmul_mem (h k) _
theorem mvpoly_poly_exists_lem_248 (P : CoreArithmeticNs1920 D.n ℂ) : ∃ Q ∈ coefficientNorm (Fin D.n) ^ (2 * D.n), ∀ y, eval (mvpoly_poly_eq_lem_10 y) Q = abelianHeightsDef_396 P (D.pm y) := by
  have u : MatrixLinearNs898 1 (ad D.L (MvPolynomial (Fin D.n) ℂ) X) := mvpoly_poly_matrix_exists_lem_6 mvpoly_poly_mem_lem_184
  have v : MatrixLinearNs898 2 (MatrixLinearNs16 D.L (C 2⁻¹) (C Complex.I) X) := (((u.matrix_linear_le_lem_2338 _).up (by decide)).core_arithmetic_prop_lem_12 (by rw [pow_two]; exact u.mul u)).matrix_linear_le_lem_2338 _
  refine ⟨abelianHeightsDef_396 (P.map C) (MatrixLinearNs16 D.L (C 2⁻¹) (C Complex.I) X), by
    simpa only [zero_add, Fintype.card_fin, abelianHeightsDef_396] using (((MatrixLinearNs898.c (k := 0) P).mul v).add ((MatrixLinearNs898.mvpoly_poly_eq_lem.core_arithmetic_prop_lem_12 (MatrixLinearNs898.c (k := 0) P)).mul (MatrixLinearNs898.mvpoly_poly_eq_lem.core_arithmetic_prop_lem_12 v))).det,
    fun y => ?_⟩
  have e : ∀ (t : MvPolynomial (Fin D.n) ℂ) (Y : CoreArithmeticNs1920 D.n (MvPolynomial (Fin D.n) ℂ)), (eval (mvpoly_poly_eq_lem_10 y)).mapMatrix (t • Y) = eval (mvpoly_poly_eq_lem_10 y) t • (eval (mvpoly_poly_eq_lem_10 y)).mapMatrix Y :=
    fun t Y => Matrix.ext fun i j => map_mul (eval (mvpoly_poly_eq_lem_10 y)) t (Y i j)
  simp only [abelianHeightsDef_396, MatrixLinearNs16, (eval (mvpoly_poly_eq_lem_10 y)).map_det, map_add, map_mul, map_sub, map_one, e, map_pow, eval_C]
  simp only [RingHom.mapMatrix_apply, MatrixLinearNs2616.ArtinGaloisNs2926.matrix_sum_eq_lem_132, show (P.map C).map (eval (mvpoly_poly_eq_lem_10 y)) = P from Matrix.ext fun _ _ => eval_C _,
    show eval (mvpoly_poly_eq_lem_10 y) ∘ X = mvpoly_poly_eq_lem_10 y from funext eval_X]
  rfl
theorem matrix_linear_eq_lem_13580 (h : ArtinGaloisNs3002 D D d g) (y) : coeff_deg_sum_mem_lem g * D.pm y = D.pm (mvpoly_poly_eq_lem_4 g y) * coeff_deg_sum_mem_lem g := by
  have := combinatorics_graph_eq_lem_2026 h (mvpoly_poly_eq_lem_10 y)
  rw [PolynomialRingsNs280.pm, PolynomialRingsNs280.pm, PolynomialRingsNs280.artinGaloisDef_152, PolynomialRingsNs280.artinGaloisDef_152, matrix_prime_coprime_eq_lem, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, pow_two, pow_two,
    ← mul_assoc, this, mul_assoc, this, mul_assoc]
theorem matrix_eq_lem_1230 (h : ArtinGaloisNs3002 D D d g) (k : ArtinGaloisNs3002 D D b a) (y) : (coeff_deg_sum_mem_lem g).det * (D.pm y * coeff_deg_sum_mem_lem g⁻¹ * coeff_deg_sum_mem_lem a * D.pm y +
    (1 - D.pm y) * coeff_deg_sum_mem_lem g⁻¹ * coeff_deg_sum_mem_lem a * (1 - D.pm y)).det = abelianHeightsDef_396 (D.pm (mvpoly_poly_eq_lem_4 g y)) (D.pm (mvpoly_poly_eq_lem_4 a y)) * (coeff_deg_sum_mem_lem a).det := by
  rw [abelianHeightsDef_396, ← det_mul, ← det_mul]
  congr 1
  have u : coeff_deg_sum_mem_lem g * D.pm y * coeff_deg_sum_mem_lem g⁻¹ = D.pm (mvpoly_poly_eq_lem_4 g y) := by rw [matrix_linear_eq_lem_13580 h, mul_assoc, matrix_linear_eq_lem_3484 h, mul_one]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, u, matrix_linear_eq_lem_3484 h, matrix_linear_eq_lem_13580 k]
  simp only [mul_assoc, matrix_linear_eq_lem_13580 k]
theorem matrix_linear_eq_lem_12488 {S : Subring ℂ} (t : 2⁻¹ ∈ S) (i : Complex.I ∈ S) (h : mvpolyPolyDef_780 S (mvpoly_poly_eq_lem_10 x)) : MatrixLinearNs36 S (D.pm x) :=
  (((MatrixLinearNs36.ad h).smul i).core_arithmetic_prop_lem_12 (pow_two (D.artinGaloisDef_152 x) ▸ (MatrixLinearNs36.ad h).mul (MatrixLinearNs36.ad h))).smul t
theorem matrix_linear_eq_lem_8478 {R : ℕ} (h : IsArtinGaloisEqPred1018 ℝ R x) (i) : PolynomialRingsNs410 R (mvpoly_poly_eq_lem_10 x i) := K.P.coeff_ne_zero_lem_18 Complex.ofRealHom (h (i, ()))
theorem abelianHeightsDef_4 (bs : IsConvexMeasureEqPred2) (val_fld_3436 : PureShimura.F.MatrixLinearNs2856) (al : ArtinGaloisStruct436) (matrix_linear_le_lem_842 : PureShimura.F.IsCompactExistsPred) (sum_le_lem_864 : H.MatrixLinearNs744.IsMatrixLinearEventuallyPred28) (fl : K.MvpolyPolyMatrixStruct24) (matrixLinearDef_1292 : PolynomialRingsNs712 F) (matrix_linear_exists_lem_470 : IsArtinGaloisExistsPred504 F) : IsComplexAnalyticLePred6 (IsCombinatoricsGraphLePred60 F) := by
  classical
  intro D c 𝔱 R h
  have m : c ∈ D.X := h.2.1.1.1
  have B : ContainsSpecialLinear (F R) := h.1.1.trans (matrixLinearDef_1292.polynomial_rings_eq_lem R)
  have n : D.n ≤ F R := h.1.2.1.1.trans (matrixLinearDef_1292.polynomial_rings_eq_lem R)
  obtain ⟨J, _, γ, cd, s, sp⟩ := sum_eq_of_card_lem_4 (matrix_linear_eq_zero_lem_450 bs val_fld_3436 al matrix_linear_le_lem_842 sum_le_lem_864 m) ((matrix_linear_exists_lem_470 D R h.1).2.2 3 three_pos (K.P.IsCoreArithmeticEqPred2 h.1.1)) (K.P.IsCoreArithmeticEqPred2 B) (2 * D.n)
  have polynomial_rings_not_lem_24 : 2 * D.n ≤ A 1 (F R) := ArtinGaloisNs2270.core_arithmetic_le_lem_90 (j := 0) B (K.P.IsCoreArithmeticEqPred2 B) n
  have convexMeasureDef_106 : (D.n + 1) ^ (2 * D.n) ≤ A 2 (F R) := ArtinGaloisNs2270.tensorPower B (ArtinGaloisNs2270.ad (j := 0) B n (K.P.IsCoreArithmeticEqPred2 B)) polynomial_rings_not_lem_24
  have polynomial_rings_le_lem_1608 : (D.n * F R + 1) ^ ((D.n + 1) ^ (2 * D.n) + 1) ≤ A 4 (F R) :=
    ArtinGaloisNs2270.tensorPower B (ArtinGaloisNs2270.up (ArtinGaloisNs2270.ad B (ArtinGaloisNs2270.core_arithmetic_le_lem_90 (j := 0) B n le_rfl) (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide)))) (ArtinGaloisNs2270.ad B convexMeasureDef_106 (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide)))
  have q : ∀ j, MatrixLinearNs1734 (A 4 (F R)) (matrixMatrixDef_106 (γ j).1) := fun j i l => polynomial_rings_le_of_abs_lem_8 (((s j).2 i l).1.trans (Nat.cast_le.2 polynomial_rings_le_lem_1608)) (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide))
  have st : ∀ j {z : ℂ}, PolynomialRingsNs410 (tensorPower^[4] (A j (F R))) z → PolynomialRingsNs410 (A (1 + j) (F R)) z := fun j z t => polynomial_rings_le_lem_1476 t ((mvpoly_poly_le_lem_174 (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 B)).trans ArtinGaloisNs2270.core_arithmetic_le_lem_2860.le)
  have h_eq_hyp_5448 : ∀ j i, PolynomialRingsNs410 (A 6 (F R)) (mvpoly_poly_eq_lem_10 (arithmeticAction (γ j) c) i) := fun j i => by
    rw [matrix_eq_lem_1512]
    exact st 5 (card_sum_prod_le_lem_10 (s := Finset.univ) (f := fun l => coeff_deg_sum_mem_lem (matrixMatrixDef_106 (γ j).1) i l * mvpoly_poly_eq_lem_10 c l) (by simpa using ArtinGaloisNs2270.IsIdealAbsExistsPred n) fun l _ =>
    st 4 (card_sum_le_lem_134 (poly_coeff_nat_deg_eq_lem (q j i l)) (polynomial_rings_le_lem_1476 (matrix_linear_eq_lem_8478 h.2.2.1 l) (ArtinGaloisNs2270.IsIdealAbsExistsPred (matrixLinearDef_1292.polynomial_rings_eq_lem R))) (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide))))
  have := fl Empty _ J (A 7 (F R)) (of fun f j => C (ν (2 * D.n) (mvpoly_poly_eq_lem_10 (arithmeticAction (γ j) c)) f)) (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 B) (by simp) (ArtinGaloisNs2270.up (cd.trans convexMeasureDef_106))
    fun f j => mvpoly_poly_le_lem_318 (st 6 (prod_le_of_card_lem_2 (by simpa using ArtinGaloisNs2270.up polynomial_rings_not_lem_24) fun i _ => by
      cases f i; exacts [by simpa using M.matrix_det_le_of_abs_lem (K := ℂ) (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 B) (c := 1) le_rfl, h_eq_hyp_5448 j _]))
  rw [ArtinGaloisNs2270.core_arithmetic_le_lem_2860] at this
  have le := (matrixLinearDef_1292.polynomial_rings_eq_lem R).trans (ArtinGaloisNs2270.core_arithmetic_le_lem_4370 (j := 0) matrixLinearDef_1292 (by decide))
  refine ⟨Finset.univ.image fun j => matrixMatrixDef_106 (γ j).1, Finset.card_image_le.trans ((cd.trans convexMeasureDef_106).trans (ArtinGaloisNs2270.core_arithmetic_le_lem_4370 matrixLinearDef_1292 (by decide))), fun a u => ?_,
    fun p hp l V w w' d g o k => by_contra fun z => ?_⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 u
    exact ⟨combinatorics_graph_le_lem_3198 (q j) (ArtinGaloisNs2270.core_arithmetic_le_lem_4370 matrixLinearDef_1292 (by decide)), 1, MatrixLinearNs2616.schemes_curves_mem_lem_272 (s j).1⟩
  have idealDef_208 := fun {z : ℂ} (t : PolynomialRingsNs410 R z) => matrix_linear_mem_lem_436 t p hp (le.trans_lt l) V w
  have core_arithmetic_le_lem_4728 := fun {d g} (o : Nat.Coprime d p) (k : ArtinGaloisNs3002 D D d g) => (combinatorics_graph_eq_of_prime_coprime_lem (v := ⟨V, w⟩) hp o k).le prime_val_exists_lem_2
  have core_arithmetic_le_lem_2850 : ∀ {d g}, Nat.Coprime d p → ArtinGaloisNs3002 D D d g → mvpolyPolyDef_780 V.toSubring (mvpoly_poly_eq_lem_10 (mvpoly_poly_eq_lem_4 g c)) := fun o k =>
    (matrix_prime_coprime_eq_lem _ c).symm ▸ (core_arithmetic_le_lem_4728 o k).suppCoeffDef fun i => idealDef_208 (matrix_linear_eq_lem_8478 h.2.2.1 i)
  have core_arithmetic_le_lem_3670 := fun {x : IsPolynomialRingsEqPred490 D.n ℝ} => matrix_linear_eq_lem_12488 (x := x) (S := V.toSubring) (idealDef_208 (K.P.poly_coeff_eq_zero_lem_24 h.1.1 16 le_rfl (by norm_num)))
    (idealDef_208 (K.P.poly_coeff_eq_zero_lem_24 h.1.1 1 (by decide) (by simp)))
  have core_arithmetic_le_lem_3792 := core_arithmetic_le_lem_3670 fun i => idealDef_208 (matrix_linear_eq_lem_8478 h.2.2.1 i)
  have y : mvpoly_poly_eq_lem_4 g c ∈ D.X := k.2.1.2 c m
  obtain ⟨t, e⟩ := sp _ y
  have IsNormLePred22 : ∀ (t : J → MvPolynomial Empty ℂ) f, constantCoeff ((of (fun f j => C (ν (2 * D.n) (mvpoly_poly_eq_lem_10 (arithmeticAction (γ j) c)) f)) *ᵥ t) f) =
      ∑ j, ν (2 * D.n) (mvpoly_poly_eq_lem_10 (arithmeticAction (γ j) c)) f * constantCoeff (t j) := fun t f => by simp [mulVec, dotProduct]
  have e' : ∀ f, ∑ j, ν (2 * D.n) (mvpoly_poly_eq_lem_10 (arithmeticAction (γ j) c)) f * constantCoeff (C (t j) : MvPolynomial Empty ℂ) = ν (2 * D.n) (mvpoly_poly_eq_lem_10 (mvpoly_poly_eq_lem_4 g c)) f :=
    fun f => by simpa [mul_comm] using congrFun e f
  obtain ⟨t', e1, e2⟩ := this p hp ((ArtinGaloisNs2270.core_arithmetic_le_lem_4370 matrixLinearDef_1292 (by decide)).trans_lt l) V w (fun j => C (t j)) fun f μ => by
    rw [Subsingleton.elim μ 0]
    exact ((IsNormLePred22 _ f).trans (e' f)).symm.subst (motive := (· ∈ V)) (prod_mem fun i _ => by cases f i; exacts [one_mem _, core_arithmetic_le_lem_2850 o k _])
  obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := mvpoly_poly_exists_lem_248 (D.pm (mvpoly_poly_eq_lem_4 g c))
  have u := sum_eq_of_mvpoly_poly_lem_102 witt_subspace_eq_lem_336 fun f => (e' f).symm.trans ((IsNormLePred22 _ f).symm.trans ((congrArg (fun x => constantCoeff (x f)) e1.symm).trans (IsNormLePred22 t' f)))
  simp only [core_arithmetic_exists_lem_182] at u
  rw [abelianHeightsDef_396, show D.pm (mvpoly_poly_eq_lem_4 g c) * D.pm (mvpoly_poly_eq_lem_4 g c) + (1 - D.pm (mvpoly_poly_eq_lem_4 g c)) * (1 - D.pm (mvpoly_poly_eq_lem_4 g c)) = 1 by
    linear_combination (norm := noncomm_ring) 2 * (complex_analytic_iff_lem_64 y).1, det_one] at u
  refine (V.valuation.map_sum_lt one_ne_zero fun j _ => SchemesCurvesNs.P.small ?_ (e2 j 0)).ne ((congrArg _ u.symm).trans (map_one _))
  have r : ArtinGaloisNs3002 D D 1 (matrixMatrixDef_106 (γ j).1) := MatrixLinearNs2616.schemes_curves_mem_lem_272 (s j).1
  have r1 := core_arithmetic_le_lem_4728 p.coprime_one_left r
  have r2 := (MatrixLinearNs2616.schemes_curves_eq_lem_1120 r1.det (core_arithmetic_le_lem_4728 p.coprime_one_left (core_arithmetic_eq_lem_25606 r)).det (by rw [← det_mul, matrix_linear_eq_lem_3484 r, det_one, map_one])).1
  rw [← MatrixLinearNs2616.val_mem_lem_64 r2, mul_comm, ← matrix_eq_lem_2728, ← matrix_eq_lem_1230 k r]
  exact MatrixLinearNs2616.artin_galois_le_of_matrix_prime_lem (core_arithmetic_le_lem_4728 o k).det (SchemesCurvesNs.P.mvpoly_poly_val_lt_lem_4 ((((core_arithmetic_le_lem_3792.mul (core_arithmetic_le_lem_4728 o (core_arithmetic_eq_lem_25606 k))).mul r1).mul core_arithmetic_le_lem_3792).add ((((MatrixLinearNs36.mvpoly_poly_eq_lem.core_arithmetic_prop_lem_12 core_arithmetic_le_lem_3792).mul (core_arithmetic_le_lem_4728 o (core_arithmetic_eq_lem_25606 k))).mul r1).mul
    (MatrixLinearNs36.mvpoly_poly_eq_lem.core_arithmetic_prop_lem_12 core_arithmetic_le_lem_3792))).det fun t => z ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ j), t⟩)

end PureShimuraBounds.M.TensorLiouvilleNs134
