import Proofs.CoreArithmetic.KArtinGaloisIff
import Proofs.MatrixLinear.CoreArithmeticNs2402PolynomialRingsExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.X
open Matrix PolynomialRingsNs280 K CoreArithmeticNs2402 IsLocalRing
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem ComplexAnalyticNs64 Over IsArtinGaloisExistsPred334)
open PolynomialRingsNs1684 (matrixMatrixDef_106)

abbrev MatrixLinearNs776 := ∀ {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime], ConvexMeasureNs1330 D C p → Prop
abbrev PolynomialRingsNs1928 (P : MatrixLinearNs776) : Prop := IsPrimePrimeExistsPred fun e _ => P e
theorem PolynomialRingsNs1928.core_arithmetic_eq_lem_264 {P Q : MatrixLinearNs776} (a : PolynomialRingsNs1928 P) (b : PolynomialRingsNs1928 Q) : PolynomialRingsNs1928 fun e => P e ∧ Q e := fun D C g s =>
  let ⟨c, h, u⟩ := a D C g s; let ⟨c', _, v⟩ := b D C g s
  ⟨c + c', by omega, fun p _ e t l => ⟨u p e t (by omega), v p e t (by omega)⟩⟩
theorem PolynomialRingsNs1928.mono {P Q : MatrixLinearNs776} (a : PolynomialRingsNs1928 P) (h : ∀ {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] (e : ConvexMeasureNs1330 D C p), P e → Q e) : PolynomialRingsNs1928 Q :=
  fun D C g s => let ⟨c, h0, u⟩ := a D C g s; ⟨c, h0, fun p _ e t l => h e (u p e t l)⟩
theorem ideal_lt_lem_4 : PolynomialRingsNs1928 fun {_ _ p _} _ => 3 < p := fun _ _ _ _ => ⟨3, three_pos, fun _ _ _ _ l => l⟩
section
variable {R R' A B : Type} [CommRing R] [CommRing R'] [CommRing A] [CommRing B] {I J : Ideal A} {x y z : R →+* A}
theorem witt_subspace_eq_lem_886 : TensorLiouvilleNs16 I x x := fun f => (sub_self (x f)).symm ▸ I.zero_mem
theorem witt_subspace_eq_lem_3536 (h : TensorLiouvilleNs16 I x y) : TensorLiouvilleNs16 I y x := fun f => neg_sub (y f) (x f) ▸ I.neg_mem (h f)
theorem matrixDerivCoeffDef_2 (h : TensorLiouvilleNs16 I x y) (k : TensorLiouvilleNs16 I y z) : TensorLiouvilleNs16 I x z := fun f => sub_add_sub_cancel (z f) (y f) (x f) ▸ I.add_mem (k f) (h f)
theorem ideal_le_lem_84 (h : TensorLiouvilleNs16 I x y) (η : R' →+* R) : TensorLiouvilleNs16 I (x.comp η) (y.comp η) := fun f => h (η f)
theorem matrix_det_deriv_eq_lem_10 (h : TensorLiouvilleNs16 I x y) (β : A →+* B) {J : Ideal B} (l : I ≤ J.comap β) : TensorLiouvilleNs16 J (β.comp x) (β.comp y) := fun f =>
  map_sub β (y f) (x f) ▸ l (h f)
theorem ideal_le_lem_20 {a : A} (β : A →+* B) {J : Ideal B} (h : β a ∈ J) : Ideal.span {a} ≤ J.comap β := (Ideal.span_singleton_le_iff_mem _).2 h
theorem ideal_iff_lem_100 {p : ℕ} (β : A →+* B) : Ideal.span {(p : A)} ≤ (Ideal.span {(p : B)}).comap β :=
  ideal_le_lem_20 β (map_natCast β p ▸ Ideal.mem_span_singleton_self _)
end
variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} {p : ℕ}
theorem IsMatrixLinearLePred76 (e : Loc p) (a : e.w.V) : a ∈ maximalIdeal e.w.V ↔ e.v.ν a.1 < 1 := by
  rw [mem_maximalIdeal, mem_nonunits_iff, ← not_le, not_iff_not]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨u, h⟩ := h.exists_right_inv
    have := congrArg (fun z : e.w.V => e.v.ν z.1) h
    simp only [MulMemClass.coe_mul, map_mul, OneMemClass.coe_one, map_one] at this
    exact this ▸ mul_le_of_le_one_right (e.v.ν.nonneg _) ((e.matrixDetDef_36 _).1 u.2)
  · exact .of_mul_eq_one ⟨a.1⁻¹, (e.matrixDetDef_36 _).2 (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h)⟩
      (Subtype.ext (mul_inv_cancel₀ (e.v.ν.pos_iff.1 (one_pos.trans_le h))))
theorem polynomial_rings_le_lem_1686 (s : PolynomialRingsNs1658) (i) : |s.H.wt i ⬝ᵥ s.μ| ≤ 1 := by
  have := s.hH.2.2 i; have := (s.s.w i).2; rw [abs_le]; omega
theorem matrix_linear_iff_lem_1058 (s : PolynomialRingsNs1658) {A : Type} [CommRing A] {g : CoreArithmeticNs1920 s.s.N A} : CoreArithmeticNs3762.CoreArithmeticNs3732 g ↔ CoreArithmeticNs3732 s.H s.μ g := forall₂_congr fun i j =>
  imp_congr_left (by have := s.hH.2.2 i; have := s.hH.2.2 j; rw [Fin.lt_def]; omega)
theorem inj_eq_lem_352 (e : Loc p) : Function.Injective e.ι := fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun v : e.w.V => v.1) h))
theorem mvpoly_poly_coeff_le_lem_92 (e : Loc p) (k : CoreArithmeticNs1920 e.s.N e.W) : e.C (k.map e.W.subtype) = (k.map e.ι).map e.w.V.subtype := rfl
theorem nat_deg_eq_lem (e : Loc p) (g h : CoreArithmeticNs1920 e.s.N e.K) : e.C (g * h) = e.C g * e.C h := Matrix.map_mul
theorem matrix_linear_eq_lem_250 (e : Loc p) (k : CoreArithmeticNs1920 e.s.N e.W) : (k.map e.artinGaloisDef_1360).map e.W.subtype = (k.map e.W.subtype).map e.σ := rfl
variable {L L' M d d' : ℕ} {α β : CoreArithmeticNs1920 D.n ℚ} {y y' : IsPolynomialRingsEqPred490 D.n ℝ} {γ : matrixLinearDef_768 D.n}
theorem matrix_linear_eq_lem_13062 {v : CoreArithmeticNs3762.CoreArithmeticNs226 p} {j} (h : IsArtinGaloisExistsPred334 v 𝒞 y) : CoreArithmeticNs3762.IsMultiplicativeSpectrumPoint v 𝒞 M j y y := let ⟨i, c⟩ := h; ⟨i, c, c, fun _ _ _ => by simp⟩
theorem matrix_linear_eq_lem_13726 {v : CoreArithmeticNs3762.CoreArithmeticNs226 p} {j} (h : CoreArithmeticNs3762.IsMultiplicativeSpectrumPoint v 𝒞 M j y y') : CoreArithmeticNs3762.IsMultiplicativeSpectrumPoint v 𝒞 M j y' y :=
  let ⟨i, a, b, c⟩ := h; ⟨i, b, a, fun f u w => (Valuation.map_sub_swap _ _ _).trans_lt (c f u w)⟩
theorem artin_galois_eq_zero_lem_558 {s : CoreArithmeticNs3762.WittSubspaceNs8} {E} (h : CoreArithmeticNs3762.Frame s y E) : ∃ S : Matrix (Fin D.n) (Fin s.N) ℂ, E * S = 1 := by
  obtain ⟨g, k⟩ := E.mulVecLin.exists_rightInverse_of_surjective (Submodule.eq_top_of_finrank_eq (h.1.trans (by simp)))
  exact ⟨LinearMap.toMatrix' g, toLin'.injective (by rw [toLin'_mul, toLin'_toMatrix', toLin'_one]; exact k)⟩
theorem matrix_linear_eq_lem_3484 (h : ArtinGaloisNs3002 D D d α) : coeff_deg_sum_mem_lem α * coeff_deg_sum_mem_lem α⁻¹ = 1 := by rw [← matrix_eq_lem_2252, core_arithmetic_eq_lem_13728 h, matrix_mem_lem_142]
theorem matrix_eq_lem_1966 (h : ArtinGaloisNs3002 D D d α) : coeff_deg_sum_mem_lem α⁻¹ * coeff_deg_sum_mem_lem α = 1 := mul_eq_one_comm.1 (matrix_linear_eq_lem_3484 h)
theorem matrix_eq_lem_1650 {m : ℕ} {E E' : Matrix (Fin m) (Fin D.n) ℂ} (h : ArtinGaloisNs3002 D D d α) (k : E * coeff_deg_sum_mem_lem α = E' * coeff_deg_sum_mem_lem α) : E = E' := by
  simpa only [Matrix.mul_assoc, matrix_linear_eq_lem_3484 h, Matrix.mul_one] using congrArg (fun M : Matrix (Fin m) (Fin D.n) ℂ => M * coeff_deg_sum_mem_lem α⁻¹) k
theorem matrix_linear_lt_lem_48 (h : ArtinGaloisNs3002 D D d α) : mvpoly_poly_eq_lem_4 α⁻¹ (mvpoly_poly_eq_lem_4 α y) = y := by rw [← core_arithmetic_eq_lem_9512, core_arithmetic_eq_lem_21856 h, matrix_linear_ne_zero_lem_240]
theorem matrix_linear_eq_lem_7518 (h : ArtinGaloisNs3002 D D d α) (k : 0 < d') : ArtinGaloisNs3002 D D (d * d') α := mul_one α ▸ complex_analytic_prop_lem_10 h (matrix_iff_lem_14 k)
theorem matrix_linear_eq_lem_12070 (h : D.Hom D α) : coeff_deg_sum_mem_lem α * D.artinGaloisDef_152 y = D.artinGaloisDef_152 (mvpoly_poly_eq_lem_4 α y) * coeff_deg_sum_mem_lem α := by
  have k : ∀ v, coeff_deg_sum_mem_lem α * ad D.L ℂ v = ad D.L ℂ (coeff_deg_sum_mem_lem α *ᵥ v) * coeff_deg_sum_mem_lem α := fun v => by
    have a : ∀ x : IsPolynomialRingsEqPred490 D.n ℚ, coeff_deg_sum_mem_lem (ad D.L ℚ x) = ad D.L ℂ fun i => x i := fun x => by ext; simp [ad, Matrix.sum_apply]
    conv_lhs => rw [pi_eq_sum_univ' v]
    conv_rhs => rw [pi_eq_sum_univ' v]
    simp only [mulVec_sum, L.sum_mem_lem_2116, mulVec_smul, L.matrix_linear_eq_zero_lem_1314, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    have := congrArg coeff_deg_sum_mem_lem (h.1 (Pi.single i 1))
    rw [matrix_eq_lem_2252, matrix_eq_lem_2252, a, a] at this
    convert this using 3 <;> ext j <;> simp [Pi.single_apply, apply_ite]
  rw [PolynomialRingsNs280.artinGaloisDef_152, k]
  congr 2; ext i; simp [mvpoly_poly_eq_lem_10, mvpoly_poly_eq_lem_4, mulVec, dotProduct]
theorem matrix_linear_prop_lem_2470 (s : PolynomialRingsNs1658) {E E'} {Γ : CoreArithmeticNs1920 s.s.N ℂ} {c : ℂ} (f : CoreArithmeticNs3762.Frame s.s y E) (f' : CoreArithmeticNs3762.Frame s.s (mvpoly_poly_eq_lem_4 α y) E') (h : D.Hom D α)
    (k : c • (E' * coeff_deg_sum_mem_lem α) = Γ * E) : CoreArithmeticNs3762.CoreArithmeticNs3732 Γ := by
  obtain ⟨S, hS⟩ := artin_galois_eq_zero_lem_558 f
  obtain ⟨S', hS'⟩ := artin_galois_eq_zero_lem_558 f'
  let Q : CoreArithmeticNs1920 s.s.N ℂ → CoreArithmeticNs1920 s.s.N ℂ := fun J => (2 : ℂ)⁻¹ • (Complex.I • J - J ^ 2)
  have absDef_436 : ∀ {m : ℕ} (W : Matrix (Fin s.s.N) (Fin m) ℂ) (A : CoreArithmeticNs1920 m ℂ) B, W * A = B * W →
      W * ((2 : ℂ)⁻¹ • (Complex.I • A - A ^ 2)) = Q B * W := fun W A B t => by
    simp only [Q, pow_two, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, t]
    rw [Matrix.mul_assoc B W, t, Matrix.mul_assoc]
  have row : ∀ {y E}, CoreArithmeticNs3762.Frame s.s y E → ∀ a b, (s.s.w a ≠ 2 → Q (-ad s.s.L ℂ (E *ᵥ mvpoly_poly_eq_lem_10 y)) a b = 0) ∧
      (s.s.w a = 0 → (1 - Q (ad s.s.L ℂ (E *ᵥ mvpoly_poly_eq_lem_10 y))) a b = 0) := fun {y E} f a b => by
    obtain ⟨S, hS⟩ := artin_galois_eq_zero_lem_558 f
    have z : ∀ X : CoreArithmeticNs1920 s.s.N ℂ, (X * E) a = 0 → X a b = 0 := fun X t => by
      rw [← mul_one X, ← hS, ← Matrix.mul_assoc, mul_apply, t]; simp
    refine ⟨fun t => z _ ?_, fun t => z _ ?_⟩
    · rw [← absDef_436 E (-D.artinGaloisDef_152 y) _ (by rw [Matrix.mul_neg, Matrix.neg_mul]; exact congrArg _ (f.2.1 _))]
      refine (congrArg (E a ᵥ* ·) ?_).trans ((f.2.2.2.2 a).1 t)
      simp only [mvpoly_poly_coeff_ne_zero_lem, smul_neg, neg_sq, ← neg_add']
    · rw [Matrix.sub_mul, ← absDef_436 E (D.artinGaloisDef_152 y) _ (f.2.1 _), Matrix.one_mul]
      exact sub_eq_zero.2 ((f.2.2.2.2 a).2 t).symm
  set J := ad s.s.L ℂ (E *ᵥ mvpoly_poly_eq_lem_10 y)
  set J' := ad s.s.L ℂ (E' *ᵥ mvpoly_poly_eq_lem_10 (mvpoly_poly_eq_lem_4 α y))
  have i : Γ * J = J' * Γ := by
    rw [← mul_one (Γ * J), ← mul_one (J' * Γ), ← hS, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc Γ, ← f.2.1,
      Matrix.mul_assoc J', ← Matrix.mul_assoc Γ, ← k, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc E', ← Matrix.mul_assoc J',
      ← f'.2.1, Matrix.mul_assoc E']
    exact congrArg (fun X => (c • (E' * X)) * S) (matrix_linear_eq_lem_12070 h)
  have u : IsUnit (matrix_linear_mem_lem_2370 s.s.L ℂ).det := by
    have t : ∀ (S : Type) [CommRing S], (matrix_linear_mem_lem_2370 s.s.L S).det = ((matrix_linear_mem_lem_2370 s.s.L ℤ).det : ℤ) := fun S _ => (Int.cast_det (matrix_linear_mem_lem_2370 s.s.L ℤ)).symm
    have := s.hH.1.matrix_linear_mem_lem_2370
    rw [s.hH.2.1, t] at this
    exact t ℂ ▸ Ne.isUnit (by exact_mod_cast this)
  have g : ∀ a b, (s.s.w a : ℕ) + s.s.w b ≠ 2 → matrix_linear_mem_lem_2370 s.s.L ℂ a b = 0 := fun a b t => Int.cast_eq_zero.2
    (Finset.sum_eq_zero fun i _ => Matrix.mul_apply.trans <| Finset.sum_eq_zero fun j _ => by_contra fun z => by
      have := s.s.matrixLinearDef_1292 _ _ _ (left_ne_zero_of_mul z); have := s.s.matrixLinearDef_1292 _ _ _ (right_ne_zero_of_mul z); omega)
  have du : ∀ x, matrix_linear_mem_lem_2370 s.s.L ℂ * Q (ad s.s.L ℂ x) = (Q (-ad s.s.L ℂ x))ᵀ * matrix_linear_mem_lem_2370 s.s.L ℂ := fun x => by
    rw [absDef_436 _ _ (-ad s.s.L ℂ x)ᵀ (by rw [transpose_neg, neg_mul, L.matrix_linear_eq_lem_290, neg_neg])]
    simp [Q, transpose_pow]
  have col : ∀ (X Y : CoreArithmeticNs1920 s.s.N ℂ) b, matrix_linear_mem_lem_2370 s.s.L ℂ * X = Yᵀ * matrix_linear_mem_lem_2370 s.s.L ℂ → (∀ a u, (s.s.w a : ℕ) + s.s.w b = 2 → Y a u = 0) →
      ∀ a, (Γ * X) a b = 0 := fun X Y b t z a => by
    rw [← nonsing_inv_mul_cancel_left _ X u, t, ← Matrix.mul_assoc, mul_apply]
    exact Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _ (Matrix.mul_apply.trans <| Finset.sum_eq_zero fun a _ => (em _).elim
      (fun t => mul_eq_zero_of_left (z a u t) _) fun t => mul_eq_zero_of_right _ (g a b t))
  have core_arithmetic_prop_of_inj_lem_8 : ∀ (X : CoreArithmeticNs1920 s.s.N ℂ) a b, (∀ u, X a u = 0) → (X * Γ) a b = 0 := fun X a b t => by simp [mul_apply, t]
  intro a b t
  rw [Fin.lt_def] at t
  have := (s.s.w b).2
  by_cases z : s.s.w a = 0
  · have h1 := col _ _ b (du _) (fun a u t => (row f a u).1 fun z => by rw [z] at t; omega) a
    have h2 := core_arithmetic_prop_of_inj_lem_8 _ a b fun u => (row f' a u).2 z
    rwa [sub_mul, one_mul, ← absDef_436 Γ J J' i, Matrix.sub_apply, h1, sub_zero] at h2
  · have z' : (s.s.w a : ℕ) ≠ 0 := fun t => z (Fin.ext t)
    have h1 := col (1 - Q (-J)) (1 - Q J) b (by
      have := du (-(E *ᵥ mvpoly_poly_eq_lem_10 y)); rw [L.matrix_linear_eq_lem_11984, neg_neg] at this
      rw [mul_sub, this, transpose_sub, sub_mul, mul_one, transpose_one, one_mul])
      (fun a u t => (row f a u).2 (Fin.ext (by show _ = 0; omega))) a
    have h2 := core_arithmetic_prop_of_inj_lem_8 _ a b fun u => (row f' a u).1 fun z => by rw [z] at t; omega
    rwa [mul_sub, mul_one, absDef_436 Γ (-J) (-J') (by rw [mul_neg, neg_mul, i]), Matrix.sub_apply, h2, sub_zero] at h1
variable [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p} {a : ComplexAnalyticNs64 e.w 𝒞 e.s L} {b : ComplexAnalyticNs64 e.w 𝒞 e.s L'} {x x' : a.R →+* e.w.V} {E E' : ArtinGaloisNs1316 e}
  {η : b.R →+* a.R} {g : GL (Fin e.s.N) a.R} {P Q T : ArtinGaloisNs1088 e}
theorem artin_galois_eq_lem_4242 (h : M.Coprime p) : 0 < M := Nat.pos_of_ne_zero fun z => (combinatorics_graph_prop_lem_2 (p := p)).ne_one (by simpa [z] using h)
theorem polynomial_rings_exists_of_coprime_lem {j : ℕ} (h : ArtinGaloisNs3002 D D (d * p ^ j) α) (c : d.Coprime p) (u : ∀ q, CoreArithmeticNs816 q 1 (matrix_linear_prop_lem_860 p α)) (u' : ∀ q, CoreArithmeticNs816 q 1 (matrix_linear_prop_lem_860 p α⁻¹)) :
    ArtinGaloisNs3002 D D (p ^ j) α := by
  have k : ∀ α : CoreArithmeticNs1920 D.n ℚ, (∃ A, matrixMatrixDef_106 A = ((d * p ^ j : ℕ) : ℚ) • α) → (∀ q, CoreArithmeticNs816 q 1 (matrix_linear_prop_lem_860 p α)) → ∃ A, matrixMatrixDef_106 A = ((p ^ j : ℕ) : ℚ) • α :=
    fun α ⟨A, e⟩ i => artin_galois_iff_lem_806.1 fun a b => Nat.eq_one_iff_not_exists_prime_dvd.2 fun l pl ld => by
    by_cases z : l = p
    · have e' : (p ^ j : ℕ) * α a b = Rat.divInt (A a b) d := by
        rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast (artin_galois_eq_lem_4242 c).ne'), mul_comm, ← mul_assoc]
        exact_mod_cast (congrFun₂ e a b).symm
      exact pl.ne_one (Nat.eq_one_of_dvd_coprimes c (ld.trans (Int.natCast_dvd_natCast.1 (e' ▸ Rat.den_dvd _ _))) (z ▸ dvd_rfl))
    · refine norm_lt_lem_68 (q := ⟨⟨l, pl⟩, z⟩) ?_ ld
      rw [Rat.cast_mul, norm_mul, Rat.cast_natCast]
      exact mul_le_one₀ (norm_le_lem_1184 _ _) (norm_nonneg _) (i _ a b)
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := complex_analytic_iff_lem_66.1 h
  exact complex_analytic_iff_lem_66.2 ⟨pow_pos combinatorics_graph_prop_lem_2.pos j, h1, h2, h3, k _ h4 u, k _ h5 u'⟩
theorem matrix_linear_mem_lem_2758 {k} (h : k ∈ matrix_linear_exists_lem_1216 D p L) (l : M ∣ L) : k ∈ matrix_linear_exists_lem_1216 D p M :=
  ⟨h.1, norm_le_lem_270.2 fun q => (norm_le_lem_270.1 h.2.1 q).mono (ideal_dvd_lem_2 q l), h.2.2⟩
theorem matrix_linear_mem_lem_112 (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) : matrix_linear_prop_lem_860 p (submoduleDef_162 γ) ∈ matrix_linear_exists_lem_1216 D p M :=
  ⟨prime_mem_lem_40 (matrix_linear_mem_lem_924 h), matrix_eq_of_prime_lem_30 h combinatorics_graph_prop_lem_2, core_arithmetic_iff_lem_468.2 fun _ => by rw [norm_lt_lem_98 (matrix_linear_mem_lem_924 h), core_arithmetic_eq_lem_376]; exact core_arithmetic_mem_lem_976 _⟩
theorem polynomial_rings_eq_of_inj_lem_26 (h : a.ArtinGaloisNs2186 x y E) : IsArtinGaloisExistsPred334 e.w 𝒞 y := (a.fr _ _ _ h).1
theorem matrix_linear_mem_lem_128 (h : a.ArtinGaloisNs2186 x y E) : y ∈ D.X := (polynomial_rings_eq_of_inj_lem_26 h).elim fun _ c => c.1
theorem matrix_linear_eq_of_ideal_lem (h : a.ArtinGaloisNs2186 x y E) {A B : CoreArithmeticNs1920 e.s.N ℂ} (k : A * E = B * E) : A = B := by
  obtain ⟨S, t⟩ := artin_galois_eq_zero_lem_558 (a.fr _ _ _ h).2.1
  simpa only [Matrix.mul_assoc, t, Matrix.mul_one] using congrArg (fun M : ArtinGaloisNs1316 e => M * S) k
theorem ideal_iff_lem_104 (h : a.ArtinGaloisNs2186 x y E) : a.ArtinGaloisNs2186 x y' E' ↔ ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 L, y' = mvpoly_poly_eq_lem_4 (submoduleDef_162 γ) y ∧ E' * coeff_deg_sum_mem_lem (submoduleDef_162 γ) = E := by
  simp only [core_arithmetic_eq_lem_4192, matrix_eq_lem_2290]; exact (a.fr _ _ _ h).2.2 y' E'
theorem ideal_matrix_val_iff_lem (u : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 L) (h : a.ArtinGaloisNs2186 x (mvpoly_poly_eq_lem_4 (submoduleDef_162 γ) y) E) : a.ArtinGaloisNs2186 x y (E * coeff_deg_sum_mem_lem (submoduleDef_162 γ)) := (ideal_iff_lem_104 h).2 ⟨γ⁻¹, inv_mem u, by
  rw [← core_arithmetic_eq_lem_376, matrix_linear_lt_lem_48 (matrix_linear_mem_lem_924 u)], by rw [← core_arithmetic_eq_lem_376, Matrix.mul_assoc, matrix_linear_eq_lem_3484 (matrix_linear_mem_lem_924 u), Matrix.mul_one]⟩
theorem ideal_val_iff_lem_4 : (∀ f, e.w.V.valuation (x f - x' f : ℂ) < 1) ↔ TensorLiouvilleNs16 (maximalIdeal _) x' x :=
  forall_congr' fun f => (e.w.V.valuation_lt_one_iff (x f - x' f)).symm
theorem matrix_linear_eq_lem_10600 (h : a.ArtinGaloisNs2186 x y E) (s : CoreArithmeticNs3762.IsMultiplicativeSpectrumPoint e.w 𝒞 L 0 y y') : ∃! x', (∃ E', a.ArtinGaloisNs2186 x' y' E') ∧ TensorLiouvilleNs16 (maximalIdeal _) x' x := by
  simpa only [ideal_val_iff_lem_4] using (a.matrix_linear_eq_lem_10600 _ _ _ h y').1 s
theorem statement_type_bridge (h : a.ArtinGaloisNs2186 x y E) (h' : a.ArtinGaloisNs2186 x' y E') (m : TensorLiouvilleNs16 (maximalIdeal _) x x') : x = x' :=
  (matrix_linear_eq_lem_10600 h' (matrix_linear_eq_lem_13062 (polynomial_rings_eq_of_inj_lem_26 h))).unique ⟨⟨_, h⟩, m⟩ ⟨⟨_, h'⟩, witt_subspace_eq_lem_886⟩
theorem coprime_exists_of_ideal_lem (h : a.ArtinGaloisNs2186 x y E) (h' : a.ArtinGaloisNs2186 x' y' E') (m : TensorLiouvilleNs16 (maximalIdeal _) x x') : CoreArithmeticNs3762.IsMultiplicativeSpectrumPoint e.w 𝒞 L 0 y y' :=
  (a.matrix_linear_eq_lem_10600 _ _ _ h y').2 ⟨x', ⟨⟨_, h'⟩, ideal_val_iff_lem_4.2 (witt_subspace_eq_lem_3536 m)⟩, fun _ ⟨⟨_, t⟩, u⟩ => statement_type_bridge t h' (matrixDerivCoeffDef_2 (ideal_val_iff_lem_4.1 u) m)⟩
theorem matrix_linear_exists_of_coprime_lem_4 {b : ComplexAnalyticNs64 e.w 𝒞 e.s (3 * M)} (hb : b ∈ e.𝒜 _) {z} (l : L = 3 * M * d ^ 2) (c : M.Coprime p) (c' : d.Coprime p)
    (h : ArtinGaloisNs3002 D D d α) (m : y ∈ D.X) (o : b.ArtinGaloisNs2186 z (mvpoly_poly_eq_lem_4 α y) E) : ∃ a ∈ e.𝒜 L, ∃ x η g E, a.ArtinGaloisNs2186 x y E ∧ x.comp η = z ∧ Over a b η g α := by
  subst l
  obtain ⟨a, u, x, η, g, ⟨E, h1⟩, h2⟩ := e.val_fld_2590.matrix_linear_exists_of_coprime_lem_4 M d α y b hb z E c c' h m o
  exact ⟨a, u, x, η, g, E, h1, h2⟩
theorem artin_galois_eq_lem_88 (i) : (∑ j, a.d i (a.t j) • fun c => a.A j c) = a.A i := by simp [a.dt]
theorem matrix_linear_eq_zero_lem_552 : Over a a (.id _) 1 1 := ⟨fun i => by
  have : (1 : CoreArithmeticNs1920 e.s.N a.R).map (a.d i) = 0 := by ext j k; by_cases c : j = k <;> simp [c]
  simp only [RingHom.id_apply, artin_galois_eq_lem_88, Units.val_one, this, zero_add, one_mul, mul_one],
  fun _ _ h => one_apply_ne fun z => h.ne (z ▸ rfl), fun _ => by simp, fun x y E h => ⟨E, E, h, (matrix_linear_ne_zero_lem_240 y).symm ▸ h, by
    rw [matrix_mem_lem_142, Units.val_one, Matrix.map_one _ (by simp) (by simp)]; simp⟩⟩
theorem matrix_linear_eq_lem_2590 (o : Over a b η g α) : IsArtinGaloisNeZeroPred6 e.H ⊤ g.1 :=
  ⟨⟨g.isUnit, fun v => e.hH.2.1 ▸ (one_smul _ _).symm.trans (o.2.2.1 v)⟩, fun _ _ _ => trivial⟩
theorem matrix_linear_eq_lem_9084 (o : Over a b η g α) : CoreArithmeticNs3732 e.H e.μ g.1 := (matrix_linear_iff_lem_1058 e.toPolynomialRingsNs1658).1 o.2.1
theorem matrix_linear_eq_lem_12010 (o : Over a b η g α) (φ φ' i) : IsSumEqPred30 e.H (e.complex_analytic_eq_lem_4 a φ) (e.complex_analytic_eq_lem_4 b φ') (a.d i) (.id _) η g.1 := by
  have := o.1 i
  rwa [← e.hH.2.1, ← artin_galois_eq_lem_88 (a := a) i] at this
theorem matrix_eq_lem_1006 {A : Type} [CommRing A] (x : a.R →+* A) : g.1.map x * g⁻¹.1.map x = 1 := by
  rw [← Matrix.map_mul, g.mul_inv, Matrix.map_one _ (map_zero x) (map_one x)]
theorem matrix_linear_eq_lem_2140 {A : Type} [CommRing A] (x : a.R →+* A) : g⁻¹.1.map x * g.1.map x = 1 := mul_eq_one_comm.1 (matrix_eq_lem_1006 x)
def matrix_linear_eq_lem_120 (α : CoreArithmeticNs1920 D.n ℚ) (P : ArtinGaloisNs1088 e) : ArtinGaloisNs1088 e := ⟨mvpoly_poly_eq_lem_4 α P.y, matrix_linear_prop_lem_860 p α * P.a, P.E * coeff_deg_sum_mem_lem α⁻¹⟩
theorem matrix_coprime_eq_lem_2 (h : ArtinGaloisNs3002 D D d α) : (matrix_linear_eq_lem_120 α P).E * coeff_deg_sum_mem_lem α = P.E := by rw [matrix_linear_eq_lem_120, Matrix.mul_assoc, matrix_eq_lem_1966 h, Matrix.mul_one]
theorem core_arithmetic_iff_lem_804 (h : ArtinGaloisNs3002 D D d α) (c : d.Coprime p) : Eq P (matrix_linear_eq_lem_120 α P) := ⟨d, c, α, h, rfl, rfl, matrix_coprime_eq_lem_2 h⟩
theorem matrix_linear_eq_lem_358 (u : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) (h : Q.y = mvpoly_poly_eq_lem_4 (submoduleDef_162 γ) P.y ∧ Q.a = matrix_linear_prop_lem_860 p (submoduleDef_162 γ) * P.a ∧ Q.E * coeff_deg_sum_mem_lem (submoduleDef_162 γ) = P.E) : Eq P Q :=
  ⟨1, Nat.coprime_one_left p, _, matrix_linear_mem_lem_924 u, h⟩
theorem eq_refl : Eq P P := ⟨1, Nat.coprime_one_left p, 1, complex_analytic_ne_zero_lem_18, (matrix_linear_ne_zero_lem_240 _).symm, by rw [convex_measure_eq_lem_3208, one_mul], by rw [matrix_mem_lem_142, Matrix.mul_one]⟩
theorem schemes_curves_eq_lem_1018 (h : Eq P Q) : Eq Q P := let ⟨d, c, _, k, h1, h2, h3⟩ := h; ⟨d, c, _, core_arithmetic_eq_lem_25606 k, by rw [h1, matrix_linear_lt_lem_48 k],
  by rw [h2, ← mul_assoc, core_arithmetic_eq_lem_19636 k, one_mul], by rw [← h3, Matrix.mul_assoc, matrix_linear_eq_lem_3484 k, Matrix.mul_one]⟩
theorem schemes_curves_eq_lem_24 (h : Eq P Q) (h' : Eq Q T) : Eq P T := let ⟨_, c, _, k, h1, h2, h3⟩ := h; let ⟨_, c', _, k', g1, g2, coreArithmeticDef_2204⟩ := h'
  ⟨_, c'.mul_left c, _, complex_analytic_prop_lem_10 k' k, by rw [g1, h1, core_arithmetic_eq_lem_9512], by rw [g2, h2, matrix_eq_lem_1392, mul_assoc], by
    rw [matrix_eq_lem_2252, ← Matrix.mul_assoc, coreArithmeticDef_2204, h3]⟩
theorem schemes_curves_eq_lem_1472 (h : Eq P Q) (θ) : Eq (P.core_arithmetic_eq_lem_134 θ) (Q.core_arithmetic_eq_lem_134 θ) := let ⟨d, c, α, k, h1, h2, h3⟩ := h
  ⟨d, c, α, k, h1, (congrArg (· * θ) h2).trans (mul_assoc _ _ _), h3⟩
theorem schemes_curves_eq_lem_3746 (h : Eq P Q) (g) : Eq (P.matrix_linear_exists_lem g) (Q.matrix_linear_exists_lem g) := let ⟨d, c, α, k, h1, h2, h3⟩ := h
  ⟨d, c, α, k, h1, h2, (Matrix.mul_assoc _ _ _).trans (congrArg _ h3)⟩
theorem core_arithmetic_iff_lem_1066 (h : Eq P Q) (o : P.ConvexMeasureSitesNs2) : Q.ConvexMeasureSitesNs2 := let ⟨d, _, α, k, h1, h2, _⟩ := h
  ⟨h1 ▸ e.IsMvpolyPolyCardExistsPred10 d α _ k o.1, h2 ▸ core_arithmetic_mem_lem_1212 (prime_mem_lem_40 k) o.2⟩
theorem matrix_linear_iff_lem_538 {c z h} (t : Eq P Q) (u : ArtinGaloisNs1958 P c z h) : ArtinGaloisNs1958 Q c z h :=
  let ⟨u1, core_arithmetic_eq_lem_20322, T, wittMvpolyPolyDef_84, u4⟩ := u; ⟨u1, core_arithmetic_iff_lem_1066 t core_arithmetic_eq_lem_20322, T, schemes_curves_eq_lem_24 (schemes_curves_eq_lem_1018 t) wittMvpolyPolyDef_84, u4⟩
theorem tensor_liouville_iff_lem_72 {h b} (t : Eq P Q) (u : MatrixLinearNs2044 P h b) : MatrixLinearNs2044 Q h b := let ⟨u1, c, z, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := u; ⟨u1, c, z, matrix_linear_iff_lem_538 t core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩
variable (h3 : 3 < p)
include h3
theorem ncard_supp_eq_zero_of_lin_indep_lem (i : IsArtinGaloisExistsPred334 e.w 𝒞 y) (u : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (f : y = mvpoly_poly_eq_lem_4 (submoduleDef_162 γ) y) : submoduleDef_162 γ = 1 := core_arithmetic_eq_lem_23236 ((matrix_eq_of_prime_lem_26 combinatorics_graph_prop_lem_2 h3 fun M l => matrix_eq_of_prime_lem_30
  (core_arithmetic_le_lem_6248 (dvd_mul_left M 3) (((e.prod_mem_of_submodule_lem_12.tower M 0 l.2.2).1 y y (matrix_linear_eq_lem_13062 i)).2 γ u (by
    rw [← core_arithmetic_eq_lem_4192, ← f]; exact matrix_linear_eq_lem_13062 i)).1) combinatorics_graph_prop_lem_2).trans convex_measure_eq_lem_3208.symm)
theorem matrix_linear_eq_lem_12972 (l : 3 ∣ L) (h : a.ArtinGaloisNs2186 x y E) (h' : a.ArtinGaloisNs2186 x y E') : E' = E := by
  obtain ⟨γ, u, t, rfl⟩ := (ideal_iff_lem_104 h).1 h'
  rw [ncard_supp_eq_zero_of_lin_indep_lem h3 (polynomial_rings_eq_of_inj_lem_26 h) (core_arithmetic_le_lem_6248 l u) t, matrix_mem_lem_142, Matrix.mul_one]
theorem matrix_linear_exists_lem_206 (l : 3 ∣ L) (o : Over a b η g α) (h : a.ArtinGaloisNs2186 x y E) :
    ∃ E', b.ArtinGaloisNs2186 (x.comp η) (mvpoly_poly_eq_lem_4 α y) E' ∧ E' * coeff_deg_sum_mem_lem α = (g.1.map x).map e.w.V.subtype * E := by
  obtain ⟨E₁, E', h1, h2, t⟩ := o.2.2.2 x y E h
  rw [Nat.cast_one, one_smul, matrix_linear_eq_lem_12972 h3 l h h1] at t
  exact ⟨E', h2, t⟩
theorem matrix_linear_eq_lem_6796 (l : 3 ∣ L) (o : Over a b η g 1) (h : a.ArtinGaloisNs2186 x y E) : b.ArtinGaloisNs2186 (x.comp η) y ((g.1.map x).map e.w.V.subtype * E) := by
  obtain ⟨E', t, u⟩ := matrix_linear_exists_lem_206 h3 l o h
  rwa [← u, matrix_mem_lem_142, Matrix.mul_one, ← matrix_linear_ne_zero_lem_240 y]
theorem schemes_curves_prop_lem_1308 (h : Eq P Q) (u : P.a ∈ matrix_linear_exists_lem_1216 D p 3) (v : Q.a ∈ matrix_linear_exists_lem_1216 D p 3) :
    ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, Q.y = mvpoly_poly_eq_lem_4 (submoduleDef_162 γ) P.y ∧ Q.a = matrix_linear_prop_lem_860 p (submoduleDef_162 γ) * P.a ∧ Q.E * coeff_deg_sum_mem_lem (submoduleDef_162 γ) = P.E := by
  obtain ⟨d, c, α, k, t⟩ := h
  obtain ⟨γ, w, rfl⟩ := artin_galois_le_lem_2804 k c three_pos (matrix_linear_eq_lem_12938 h3) (by
    have := matrix_mem_lem_130 v (coprime_exists_lem_14 h3 u); rwa [t.2.1, mul_assoc, core_arithmetic_mem_lem_406 h3 u.1, mul_one] at this)
  exact ⟨γ, w, t⟩
theorem matrix_linear_exists_lem_968 {c z h} (t : ArtinGaloisNs1958 P c z h) (u : P.a ∈ matrix_linear_exists_lem_1216 D p 3) : ∃ E, c.ArtinGaloisNs2186 z P.y E ∧ P.E = h * E := by
  obtain ⟨-, -, Q, t, v, E, o, w⟩ := t
  obtain ⟨γ, m, h1, -, h2⟩ := schemes_curves_prop_lem_1308 h3 t u v
  exact ⟨_, ideal_matrix_val_iff_lem m (h1 ▸ o), by rw [← h2, w, Matrix.mul_assoc]⟩
theorem matrix_linear_iff_lem_722 {k k'} (h : k ∈ matrix_linear_exists_lem_1216 D p 3) (h' : k' ∈ matrix_linear_exists_lem_1216 D p 3) : IsNormLePred52 M k k' ↔ k'⁻¹ * k ∈ matrix_linear_exists_lem_1216 D p M :=
  have i := coprime_exists_lem_14 h3 h'
  ⟨fun t => ⟨(matrix_mem_lem_130 i h).1, norm_le_lem_270.2 fun q => core_arithmetic_mem_lem_1310 h3 h'.1 ▸ (core_arithmetic_le_lem_1774 (norm_nonneg _)).matrix_det_eq_zero_lem_2 (norm_le_lem_270.1 t q) (norm_nonneg _)
    (core_arithmetic_mem_lem_518 i) (core_arithmetic_mem_lem_518 h'), (matrix_mem_lem_130 i h).2.2⟩, fun t => norm_le_lem_270.2 fun q => by
      have := (core_arithmetic_le_lem_1774 (a := k') (norm_nonneg _)).matrix_det_eq_zero_lem_2 (norm_le_lem_270.1 t.2.1 q) (norm_nonneg _) (core_arithmetic_mem_lem_518 h') matrix_linear_mem_lem_1998
      rwa [← mul_assoc, core_arithmetic_mem_lem_406 h3 h'.1, one_mul, mul_one] at this⟩

end PureShimura.CoreArithmeticNs1734.X
