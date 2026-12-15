import Proofs.ArtinGalois.MatrixLinearNs1292ArtinGaloisLe
import Proofs.CoreArithmetic.MatrixLinearNs1292MatrixCardExists
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLe
import Proofs.MatrixLinear.SMatrixEq2202

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs1292.MatrixLinearNs1834
open PureShimura Matrix Finset MvPolynomial PureShimuraBounds.PolynomialRingsNs274
open PureShimura.Top (CoreArithmeticNs2402)
open PureShimura.CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
open PureShimura.LT.M (ArtinGaloisNs206 Q matrix_mem_lem_226 mvpoly_poly_supp_le_lem_98)
variable {F G : Sc} {R m n : ℕ} {σ τ υ ι A A' : Type} [CommRing A] [CommRing A']
theorem supp_coeff_iff_of_mvpoly_poly_lem_6 (f : A →+* A') {P : MvPolynomial σ A} (h : PolynomialRingsNs8 R P) : PolynomialRingsNs8 R (map f P) :=
  ⟨(sup_mono (support_map_subset f P)).trans h.1, fun w => coeff_map f P w ▸ coeff_ne_zero_lem_18 f (h.2 w)⟩
theorem mvpoly_poly_card_ne_zero_lem_12 (f : A →+* A') (i : Function.Injective f) {P : MvPolynomial σ A} (h : PolynomialRingsNs8 R (map f P)) : PolynomialRingsNs8 R P :=
  ⟨(sup_mono (support_map_of_injective P i).ge).trans h.1, fun w => polynomial_rings_eq_of_coeff_lem_18 f i (coeff_map f P w ▸ h.2 w)⟩
def MatrixLinearNs16 (R : ℕ) (M : Matrix τ υ (MvPolynomial σ A)) : Prop := ∀ i j, PolynomialRingsNs8 R (M i j)
theorem matrix_linear_eq_lem_1756 (s : LinearRecurrenceNs94) {M : Matrix τ υ ℂ} (h : CoreArithmeticNs3798 R M) : CoreArithmeticNs3798 R (M.map s) := fun i j => coeff_ne_zero_lem_18 s.toRingHom (h i j)
theorem artin_galois_eq_lem_7556 [DecidableEq ι] (b : ContainsSpecialLinear R) {v : ι → A} (h : LinearRecurrenceNs128 R v) : CoreArithmeticNs3798 R (diagonal v) := fun i j => by
  rw [diagonal_apply]; split_ifs; exacts [h i, polynomial_rings_le_lem_102 (polynomial_rings_eq_lem_4406 b)]
theorem nat_deg_le_lem_164 (b : ContainsSpecialLinear R) : PolynomialRingsNs410 R Complex.I := ⟨Polynomial.X ^ 2 + Polynomial.C 1, Polynomial.X_pow_add_C_ne_zero two_pos 1,
  Polynomial.natDegree_X_pow_add_C.trans_le (polynomial_rings_eq_lem_4406 b), fun i => le_trans (by
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C]; split_ifs <;> norm_num) (Int.ofNat_le.2 (polynomial_rings_eq_lem_4406 b (k := 2))), by simp⟩
theorem artin_galois_le_lem_3490 {A B : Prop} (f : B → A) (b : B) : A ∧ B := ⟨f b, b⟩
variable (g₀ : PolynomialRingsNs712 F) (b₀ : ContainsSpecialLinear R)
include g₀ b₀
theorem mvpoly_poly_matrix_eq_zero_lem_2 {a c : ℕ} (p : a ≤ R) (q : c ≤ R) : a * c ≤ F R := (ArtinGaloisNs2270.core_arithmetic_le_lem_90 b₀ (j := 0) p q).trans (artin_galois_le_lem_1810 g₀ R)
theorem artin_galois_prop_of_mvpoly_poly_lem_414 [Fintype σ] [Fintype ι] (c : Fintype.card ι ≤ R) (d : Fintype.card σ ≤ R) {M : Matrix τ ι (MvPolynomial σ A)}
    {N : Matrix ι υ (MvPolynomial σ A)} (u : MatrixLinearNs16 R M) (v : MatrixLinearNs16 R N) : MatrixLinearNs16 (F R) (M * N) := fun i j =>
  polynomial_rings_eq_lem_1320 (mvpoly_poly_card_le_lem_42 (c.trans (polynomial_rings_le_lem_384 8 R)) fun k _ => polynomial_rings_eq_lem_1784 d (u i k) (v k j) (polynomial_rings_eq_lem_4406 b₀)) (artin_galois_le_lem_2222 g₀ b₀ (k := 12))
theorem val_iff_lem_398 {M N : Matrix τ υ A} (u : CoreArithmeticNs3798 R M) (v : CoreArithmeticNs3798 R N) : CoreArithmeticNs3798 (F R) (M - N) := fun i j => artin_galois_eq_lem_6822 g₀ b₀ (u i j) (v i j)
theorem artin_galois_eq_of_abs_lem {x : ℂ} (h : PolynomialRingsNs410 R x) {k : ℤ} (l : |k| ≤ R) : PolynomialRingsNs410 (F R) (x ^ k) := by
  have p : PolynomialRingsNs410 (F R) (x ^ k.natAbs) := by
    simpa using sum_prod_le_lem_38 g₀ b₀ (s := range k.natAbs) (f := fun _ => x) ((card_range _).trans_le (by rw [Int.abs_eq_natAbs] at l; exact_mod_cast l)) fun _ _ => h
  rcases k.natAbs_eq with e | e
  · rwa [e, zpow_natCast]
  · rw [e, _root_.zpow_neg, zpow_natCast]; exact poly_coeff_nat_deg_ne_zero_lem p
variable (ln : SumStruct4 F)
include ln
theorem cont_eq_zero_lem [Fintype σ] (c : Fintype.card σ ≤ R) {M : Matrix τ σ ℂ} {x : σ → ℂ} (s : CoreArithmeticNs3798 R M) (v : LinearRecurrenceNs128 R (M *ᵥ x))
    (i : ∀ y, M *ᵥ y = 0 → y = 0) : LinearRecurrenceNs128 (F R) x := by
  obtain ⟨y, e, t, -⟩ := ((ln R σ τ M _ ⊤ b₀ c s v).1 fun _ => ⟨IntermediateField.mem_top, fun _ => IntermediateField.mem_top⟩).2 x rfl
  rwa [← sub_eq_zero.1 (i (y - x) (by rw [mulVec_sub, e, sub_self]))]
theorem artin_galois_prop_of_matrix_card_lem [Fintype σ] [DecidableEq σ] (c : Fintype.card σ ≤ R) {x : σ → ℂ} (i : ∀ y, (∀ T : (σ → ℂ) →ₗ[ℂ] Matrix τ υ ℂ,
    (∀ j, CoreArithmeticNs3798 R (T (Pi.single j 1))) → CoreArithmeticNs3798 R (T x) → T y = 0) → y = 0) : LinearRecurrenceNs128 (F R) x := by
  have e : ∀ y l, ((of fun (l : {l : (σ → ℂ) →ₗ[ℂ] ℂ // (∀ j, PolynomialRingsNs410 R (l (Pi.single j 1))) ∧ PolynomialRingsNs410 R (l x)}) j => l.1 (Pi.single j 1)) *ᵥ y) l =
      l.1 y := fun y l => by
    conv_rhs => rw [pi_eq_sum_univ' y]
    simp only [map_sum, map_smul, mulVec, dotProduct, of_apply, smul_eq_mul, mul_comm (y _)]
  exact cont_eq_zero_lem g₀ b₀ ln c (fun l => l.2.1) (fun l => (e x l).symm ▸ l.2.2) fun y h => i y fun T u v => Matrix.ext fun p q =>
    (e y ⟨entryLinearMap ℂ ℂ p q ∘ₗ T, fun j => u j p q, v p q⟩).symm.trans (congrFun h _)
variable [Fintype ι] [DecidableEq ι] (ci : Fintype.card ι ≤ R)
include ci
omit b₀ in
theorem rho {L : MatrixMatrixSumStruct n} (s : PolynomialRingsNs1906 R L) {ρ : IsPolynomialRingsEqPred490 n ℂ →ₗ[ℂ] Matrix ι ι ℂ} (lie : ∀ x y, ρ (ad L ℂ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x)
    (gen : ∀ W : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ), (∀ u, LinearRecurrenceNs128 R u → CoreArithmeticNs3798 R (ρ u) → u ∈ W ∧ ∀ x ∈ W, ad L ℂ u *ᵥ x ∈ W) → ∀ x, x ∈ W) (k : Fin n) :
    CoreArithmeticNs3798 (F^[5] R) (ρ (Pi.single k 1)) := by
  have b := s.1
  obtain ⟨r, hr⟩ : ∃ r : (Fin n × ι × ι → ℂ) →ₗ[ℂ] IsPolynomialRingsEqPred490 n ℂ →ₗ[ℂ] Matrix ι ι ℂ, ∀ y v p q, r y v p q = ∑ k, v k * y (k, p, q) :=
    ⟨LinearMap.mk₂ ℂ (fun y v => of fun p q => ∑ k, v k * y (k, p, q)) (fun _ _ _ => Matrix.ext fun _ _ => by simp [mul_add, sum_add_distrib])
      (fun _ _ _ => Matrix.ext fun _ _ => by simp [mul_sum, mul_left_comm]) (fun _ _ _ => Matrix.ext fun _ _ => by simp [add_mul, sum_add_distrib])
      fun _ _ _ => Matrix.ext fun _ _ => by simp [mul_sum, mul_assoc], fun _ _ _ _ => rfl⟩
  have r1 : ∀ y k p q, r y (Pi.single k 1) p q = y (k, p, q) := fun y k p q => (hr _ _ _ _).trans (single_one_dotProduct k fun k => y (k, p, q))
  have convexMeasureDef_866 : r (fun i => ρ (Pi.single i.1 1) i.2.1 i.2.2) = ρ := (Pi.basisFun ℂ _).ext fun k => Matrix.ext fun p q => by
    rw [Pi.basisFun_apply, r1]
  have matrixLinearDef_666 : ∀ a j v, LinearRecurrenceNs128 (F^[a] R) v → CoreArithmeticNs3798 (F (F^[a] R)) (r (Pi.single j 1) v) := fun a j v h p q => (hr _ _ _ _).symm ▸
    sum_mem_lem_512 g₀ (artin_galois_le_lem_900 g₀ b a) ((card_fin n).trans_le (s.2.1.trans (up g₀ R 0 a a.zero_le))) h fun _ => matrix_eq_lem_1094 (artin_galois_le_lem_900 g₀ b a) j _
  refine fun p q => artin_galois_prop_of_matrix_card_lem g₀ (artin_galois_le_lem_900 g₀ b 4) ln (τ := ι) (υ := ι) (x := fun i : Fin n × ι × ι => ρ (Pi.single i.1 1) i.2.1 i.2.2) (by
    simpa using (mvpoly_poly_matrix_eq_zero_lem_2 g₀ (abs_lt_lem_418 g₀ b) (s.2.1.trans (witt_subspace_le_of_fin_place_ideal_lem_2 g₀ R)) (mvpoly_poly_matrix_eq_zero_lem_2 g₀ b ci ci)).trans (up g₀ R 2 4)) (fun y h => funext fun i => ?_) (k, p, q)
  refine (r1 y i.1 i.2.1 i.2.2).symm.trans (congrFun₂ (show r y _ = 0 from gen (LinearMap.ker (r y)) (fun u u1 core_arithmetic_eq_lem_20322 => ⟨h (r.flip u)
    (fun j => (matrixLinearDef_666 0 j u u1).mono (up g₀ R 1 4)) (show CoreArithmeticNs3798 _ (r _ u) from convexMeasureDef_866.symm ▸ core_arithmetic_eq_lem_20322.mono (up g₀ R 0 4)), fun x (z : r y x = 0) => ?_⟩) _) _ _)
  have e : r y ∘ₗ (ad L ℂ u).mulVecLin = (LinearMap.mulLeft ℂ (ρ u) - LinearMap.mulRight ℂ (ρ u)) ∘ₗ r y := (Pi.basisFun ℂ _).ext fun k => by
    have c := ci.trans (witt_subspace_le_of_fin_place_ideal_lem_2 g₀ R)
    have v := fun j => matrixLinearDef_666 0 j _ (matrix_eq_lem_1094 b k)
    rw [Pi.basisFun_apply]
    exact sub_eq_zero.1 (h (r.flip (ad L ℂ u *ᵥ Pi.single k 1) - (LinearMap.mulLeft ℂ (ρ u) - LinearMap.mulRight ℂ (ρ u)) ∘ₗ
      r.flip (Pi.single k 1)) (fun j => val_iff_lem_398 g₀ (artin_galois_le_lem_900 g₀ b 3) (matrixLinearDef_666 2 j _ (card_eq_lem_36 g₀ s u1 (matrix_eq_lem_1094 b k))) (val_iff_lem_398 g₀ (artin_galois_le_lem_900 g₀ b 2)
        (coeff_exists_lem_14 g₀ (abs_lt_lem_418 g₀ b) c (core_arithmetic_eq_lem_20322.mono (witt_subspace_le_of_fin_place_ideal_lem_2 g₀ R)) (v j)) (coeff_exists_lem_14 g₀ (abs_lt_lem_418 g₀ b) c (v j) (core_arithmetic_eq_lem_20322.mono (witt_subspace_le_of_fin_place_ideal_lem_2 g₀ R))))) (by
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.flip_apply, convexMeasureDef_866, lie, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply, sub_self]
      exact fun _ _ => polynomial_rings_le_lem_102 (polynomial_rings_eq_lem_4406 (artin_galois_le_lem_900 g₀ b 4))))
  exact (LinearMap.congr_fun e x).trans (by rw [LinearMap.comp_apply, z, map_zero])
variable {E : CoreArithmeticNs2402} {K : ArtinGaloisNs206 E} {β : Matrix ι (Fin m) ℂ} {γ : Matrix (Fin m) ι ℂ} (f : LT.M.MatrixLinearNs718 β γ K) (cm : m ≤ R) (sβ : CoreArithmeticNs3798 R β)
include f cm sβ
omit ci in
theorem mvpoly_poly_iff_of_prime_lem {c : Matrix (Fin m) υ ℂ} (h : ∀ t, CoreArithmeticNs3798 R (β.map (K.s t) * c)) : CoreArithmeticNs3798 (F R) c := fun i q =>
  cont_eq_zero_lem g₀ b₀ ln ((Fintype.card_fin m).trans_le cm) (M := of fun (p : Fin K.d × ι) j => K.s p.1 (β p.2 j)) (x := fun j => c j q)
    (fun p j => matrix_linear_eq_lem_1756 _ sβ p.2 j) (fun p => h p.1 p.2 q) (fun y z => by
      rw [← one_mulVec y, ← f.gb, sum_mulVec]
      exact sum_eq_zero fun t _ => by
        rw [Matrix.map_mul, ← mulVec_mulVec, show β.map (K.s t) *ᵥ y = 0 from funext fun p => congrFun z (t, p), mulVec_zero]) i
theorem matrixMatrixDef_222 {X : LinearRecurrenceNs94 → Matrix ι ι ℂ} {c : CoreArithmeticNs1920 m ℂ} (q : Q β X c) (s : ∀ σ, CoreArithmeticNs3798 R (X σ)) : CoreArithmeticNs3798 (F (F R)) c :=
  mvpoly_poly_iff_of_prime_lem g₀ (abs_lt_lem_418 g₀ b₀) ln f (cm.trans (witt_subspace_le_of_fin_place_ideal_lem_2 g₀ R)) (sβ.mono (witt_subspace_le_of_fin_place_ideal_lem_2 g₀ R)) fun t => (q (K.s t)).symm ▸ coeff_exists_lem_14 g₀ b₀ ci (s _) (matrix_linear_eq_lem_1756 _ sβ)
theorem matrix_linear_prop_of_card_lem {X : Matrix ι ι ℂ} {c : CoreArithmeticNs1920 m ℚ} (s : CoreArithmeticNs3798 R X) (e : β * polynomial_rings_eq_of_matrix_lem_166 c = X * β) : MatrixLinearNs1734 (F (F R)) c := fun i j =>
  polynomial_rings_eq_of_coeff_lem_18 (Rat.castHom ℂ) Rat.cast_injective (matrixMatrixDef_222 g₀ b₀ ln ci f cm sβ (Q.linear_recurrence_le_lem e) (fun σ => matrix_linear_eq_lem_1756 σ s) i j)
omit ci in
theorem artinGaloisDef_1432 : CoreArithmeticNs3798 (F R) γ := fun i j => (K.polynomial_rings_iff_lem_290 (.refl ℂ)).elim fun u _ => polynomial_rings_eq_of_coeff_lem_18 (K.s u).toRingHom (K.s u).injective
  (mvpoly_poly_iff_of_prime_lem g₀ b₀ ln f cm sβ (c := γ.map (K.s u)) (fun t => by
    rw [f.abs_lt_lem_418]; split_ifs; exacts [artin_galois_eq_lem_7556 b₀ fun _ => mvpoly_poly_iff_lem_86 b₀, fun _ _ => polynomial_rings_le_lem_102 (polynomial_rings_eq_lem_4406 b₀)]) i j)
omit ln
omit g₀ b₀ ci cm sβ in
theorem det_norm_le_of_matrix_card_lem [Nonempty ι] : K.d ≤ m := by
  have := congrArg trace f.gb
  simp only [trace_sum, Matrix.map_mul, trace_mul_comm (γ.map _), f.mvpoly_poly_eq_lem, trace_one, sum_const, card_fin, Fintype.card_fin, nsmul_eq_mul] at this
  exact (Nat.le_mul_of_pos_right _ (Fintype.card_pos (α := ι))).trans_eq (by exact_mod_cast this)
theorem mvpoly_poly_eq_lem_1570 (h_eq_hyp_4692 : CoreArithmeticNs3798 R γ) (cd : K.d ≤ R) {h_eq_hyp_2736 : Matrix ι ι (MvPolynomial (ι × ι) ℤ)} (h_eq_hyp_6174 : ∀ p q, MatrixLinearNs466 R (h_eq_hyp_2736 p q)) :
    ∃ Ψ : CoreArithmeticNs1920 m (MvPolynomial (Fin m × Fin m) ℚ), MatrixLinearNs16 (F^[7] R) Ψ ∧ ∀ g X, Q β X g →
    Q β (fun σ => h_eq_hyp_2736.map (MvPolynomial.aeval fun i => X σ i.1 i.2)) (Ψ.map (MvPolynomial.aeval fun i => g i.1 i.2)) := by
  let b : Matrix ι (Fin m) (MvPolynomial (Fin m × Fin m) E) := of fun p q => .C ⟨_, f.coreArithmeticDef_2492 p q⟩
  let c : Matrix (Fin m) ι (MvPolynomial (Fin m × Fin m) E) := of fun p q => .C ⟨_, f.coreArithmeticDef_2634 p q⟩
  let x : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m × Fin m) E) := of fun p q => .X (p, q)
  choose Ψ h using fun p q => K.mvpoly_poly_sum_eq_lem_50 ((c * h_eq_hyp_2736.map (MvPolynomial.aeval fun i => (b * x * c) i.1 i.2) * b) p q)
  refine ⟨of Ψ, fun p q => ?_, fun g X k => ?_⟩
  · have n := mvpoly_poly_matrix_eq_zero_lem_2 g₀ b₀ cm cm
    have z : ∀ {y : E}, PolynomialRingsNs410 R (y : ℂ) → PolynomialRingsNs8 (F R) (C y : MvPolynomial (Fin m × Fin m) E) := fun a =>
      mvpoly_poly_le_lem_318 (polynomial_rings_le_lem_1476 (polynomial_rings_eq_of_coeff_lem_18 (algebraMap E ℂ) Subtype.val_injective a) (witt_subspace_le_of_fin_place_ideal_lem_2 g₀ R))
    have l := fun j => up g₀ R 0 j j.zero_le
    have l1 := fun j (e : 1 ≤ j) => up g₀ R 1 j e
    have s1 : MatrixLinearNs16 (F^[3] R) (b * x * c) := artin_galois_prop_of_mvpoly_poly_lem_414 g₀ (artin_galois_le_lem_900 g₀ b₀ 2) ((Fintype.card_fin m).trans_le (cm.trans (l 2)))
      (by simpa using n.trans (l1 2 one_le_two)) (artin_galois_prop_of_mvpoly_poly_lem_414 g₀ (abs_lt_lem_418 g₀ b₀) ((Fintype.card_fin m).trans_le (cm.trans (l 1))) (by simpa using n)
        (fun _ _ => z (sβ _ _)) fun _ _ => mvpoly_poly_eq_lem_2430 (polynomial_rings_eq_lem_4406 (abs_lt_lem_418 g₀ b₀)) _) fun _ _ => polynomial_rings_eq_lem_1320 (z (h_eq_hyp_4692 _ _)) (l1 2 one_le_two)
    have s2 : MatrixLinearNs16 (F^[4] R) (h_eq_hyp_2736.map (aeval fun i => (b * x * c) i.1 i.2)) := fun u v => by
      rw [map_apply, ← aeval_map_algebraMap E]
      exact polynomial_rings_eq_lem_1320 (polynomial_rings_prop_of_mvpoly_poly_lem_34 (by simpa using n.trans (l1 3 (by omega))) ((Fintype.card_prod ι ι).trans_le ((mvpoly_poly_matrix_eq_zero_lem_2 g₀ b₀ ci ci).trans
        (l1 3 (by omega)))) (polynomial_rings_eq_lem_4406 (artin_galois_le_lem_900 g₀ b₀ 3)) (fun i => s1 i.1 i.2) (polynomial_rings_eq_lem_1320 (supp_coeff_iff_of_mvpoly_poly_lem_6 _ ⟨(h_eq_hyp_6174 u v).1, fun w =>
          polynomial_rings_le_of_abs_lem_8 (K := ℤ) ((h_eq_hyp_6174 u v).2 w) (polynomial_rings_eq_lem_4406 b₀)⟩) (l 3))) (artin_galois_le_lem_2222 g₀ (artin_galois_le_lem_900 g₀ b₀ 3))
    have witt_subspace_eq_lem_2272 : MatrixLinearNs16 (F^[6] R) (c * h_eq_hyp_2736.map (aeval fun i => (b * x * c) i.1 i.2) * b) := artin_galois_prop_of_mvpoly_poly_lem_414 g₀ (artin_galois_le_lem_900 g₀ b₀ 5) (ci.trans (l 5))
      (by simpa using n.trans (l1 5 (by omega))) (artin_galois_prop_of_mvpoly_poly_lem_414 g₀ (artin_galois_le_lem_900 g₀ b₀ 4) (ci.trans (l 4)) (by simpa using n.trans (l1 4 (by omega)))
        (fun _ _ => polynomial_rings_eq_lem_1320 (z (h_eq_hyp_4692 _ _)) (l1 4 (by omega))) s2) fun _ _ => polynomial_rings_eq_lem_1320 (z (sβ _ _)) (l1 5 (by omega))
    refine mvpoly_poly_card_ne_zero_lem_12 (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective ?_
    rw [show map (algebraMap ℚ ℂ) (of Ψ p q) = ∑ t, map ((K.s t).toRingHom.comp (algebraMap E ℂ))
      ((c * h_eq_hyp_2736.map (aeval fun i => (b * x * c) i.1 i.2) * b) p q) from MvPolynomial.funext fun v => by
        simp only [map_sum, eval_map]; exact h p q v]
    exact polynomial_rings_eq_lem_1320 (mvpoly_poly_card_le_lem_42 ((card_fin _).trans_le (cd.trans (l 6))) fun t _ => supp_coeff_iff_of_mvpoly_poly_lem_6 _ (witt_subspace_eq_lem_2272 p q)) (artin_galois_le_lem_2222 g₀ (artin_galois_le_lem_900 g₀ b₀ 6))
  convert f.ex (X := fun σ => h_eq_hyp_2736.map (MvPolynomial.aeval fun i => X σ i.1 i.2)) fun σ τ e => by
    rw [f.core_arithmetic_eq_lem_17920 k σ, f.core_arithmetic_eq_lem_17920 k τ, matrix_mem_lem_226 f.coreArithmeticDef_2492 e, matrix_mem_lem_226 f.coreArithmeticDef_2634 e]
  refine Matrix.ext fun p q => (h p q _).trans ?_
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  generalize e : MvPolynomial.eval₂Hom ((K.s t).toRingHom.comp (algebraMap E ℂ)) (fun i : Fin m × Fin m => g i.1 i.2) = θ
  have u : b.map θ = β.map (K.s t) ∧ c.map θ = γ.map (K.s t) ∧ x.map θ = g := by
    refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [← e, b, c, x]
  have v : (b * x * c).map θ = X (K.s t) := by rw [Matrix.map_mul, Matrix.map_mul, u.1, u.2.1, u.2.2, ← f.core_arithmetic_eq_lem_17920 k]
  rw [← map_apply (f := θ), Matrix.map_mul, Matrix.map_mul, u.1, u.2.1, ← v]
  generalize b * x * c = y
  rw [show (h_eq_hyp_2736.map (MvPolynomial.aeval fun i => y i.1 i.2)).map θ = h_eq_hyp_2736.map (MvPolynomial.aeval fun i => y.map θ i.1 i.2) from
    Matrix.ext fun p q => mvpoly_poly_supp_le_lem_98 θ _ (h_eq_hyp_2736 p q)]
omit g₀ b₀ ci f cm sβ
theorem coreArithmeticDef_224 (h : ArtinGaloisNs3068 F G) (ln : SumStruct4 F) : SubmoduleMatrixStruct G := by
  have g := h.1
  refine ⟨fun D J E ι _ _ _ _ _ ρ z R U t ⟨⟨b, s, _⟩, _, _, ci, h_eq_hyp_4360⟩ a i k => ?_, fun _ _ _ ι _ _ _ _ _ _ m β _ _ _ _ _ M R X c b ci cm sβ s e => ?_⟩
  · have h_step_hyp_38604 : CoreArithmeticNs3798 R (MatrixLinearNs1342.absMeasurableDef U) := artin_galois_eq_lem_7556 b fun p => by
      split_ifs
      exacts [by simpa using polynomial_rings_le_of_abs_lem_8 (K := ℂ) (c := -1) (by simpa using polynomial_rings_eq_lem_4406 b (k := 1)) (polynomial_rings_eq_lem_4406 b), mvpoly_poly_iff_lem_86 b]
    have tt : MatrixLinearNs1342.absMeasurableDef U * MatrixLinearNs1342.absMeasurableDef U = 1 := (diagonal_mul_diagonal _ _).trans (congrArg diagonal (funext fun p => by split_ifs <;> simp))
    have e : ∀ y p, ((of fun (p : ι × ι) j => ρ (Pi.single j 1) p.1 p.2) *ᵥ y) p = ρ y p.1 p.2 := fun y p => by
      conv_rhs => rw [pi_eq_sum_univ' y]
      simp only [map_sum, map_smul, mulVec, dotProduct, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_comm (y _)]
    obtain ⟨y, u, v⟩ := (ln _ _ _ (of fun (p : ι × ι) j => ρ (Pi.single j 1) p.1 p.2) _ ⊤ (artin_galois_le_lem_900 g b 2)
      ((Fintype.card_fin _).trans_le (s.1.trans (up g R 0 2))) (fun p j => polynomial_rings_le_lem_1476 (h_eq_hyp_4360 j p.1 p.2) (up g R 0 2)) (fun p => by
        rw [e, show (fun j => (t j k : ℂ)) = polynomial_rings_eq_of_matrix_lem_166 t *ᵥ Pi.single k 1 from (mulVec_single_one (polynomial_rings_eq_of_matrix_lem_166 t) k).symm, ← mul_one (ρ _), ← tt,
          ← mul_assoc, a]
        exact coeff_exists_lem_14 g (abs_lt_lem_418 g b) (ci.trans (witt_subspace_le_of_fin_place_ideal_lem_2 g R)) (coeff_exists_lem_14 g b ci h_step_hyp_38604 (h_eq_hyp_4360 k)) (h_step_hyp_38604.mono (witt_subspace_le_of_fin_place_ideal_lem_2 g R)) p.1 p.2)).2 (fun j => t j k) rfl
    have := congrFun (z.inj ((fun j => (y j : ℂ)) - fun j => (t j k : ℂ)) fun σ => by
      rw [show σ ∘ _ = (fun j => (y j : ℂ)) - fun j => (t j k : ℂ) from funext fun j => by simp]
      exact Matrix.ext fun p q => (e _ (p, q)).symm.trans (by rw [mulVec_sub, u, sub_self]; rfl)) i
    exact Rat.cast_injective (α := ℂ) (sub_eq_zero.1 this) ▸ polynomial_rings_le_lem_1476 (v i) (h.mvpoly_poly_tot_deg_ne_zero_lem R 3)
  obtain ⟨K, γ, _, _, k⟩ := MatrixLinearNs1342.S.mvpolyPolyDef_32 M
  exact CoreArithmeticNs3798.mono (h.mvpoly_poly_tot_deg_ne_zero_lem R 2) (matrix_linear_prop_of_card_lem g b ln ci k.f cm sβ s e)

end PureShimuraBounds.MatrixLinearNs1292.MatrixLinearNs1834
