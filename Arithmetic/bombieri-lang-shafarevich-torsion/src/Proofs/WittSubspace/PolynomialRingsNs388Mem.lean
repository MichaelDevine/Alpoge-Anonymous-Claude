import Proofs.WittSubspace.MatrixLinearNs2554ComplexAnalyticNs58
import Proofs.CombinatoricsGraph.PolynomialRingsNs388CoreArithmeticEq
import Proofs.ArtinGalois.CoreArithmeticNs2084BinaryPolynomial
set_option autoImplicit false

namespace MatrixLinearNs2554.PolynomialRingsNs388
open Matrix NumberField MvPolynomial ArtinGaloisNs3042 PolynomialRingsNs PolynomialRingsNs1172 Height Sum Arithmetic2 Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs612
open Fintype (card)
open Module (finrank)
open ArtinGaloisNs2890 (logHeightFinrankDef_2 log_height_eq_lem_22 log_height_eq_lem_48 finrank_le_lem_6)
noncomputable section
variable {F : Type} [Field F] [NumberField F]

theorem val_mem_lem {ι κ : Type} [Fintype ι] [Fintype κ] {a : ι → F} {b : κ → F} (ha : a ≠ 0) (hb : b ≠ 0) {N : ℕ} (hN : 0 < N)
    (hi : ∀ (v : InfinitePlace F) i, ∃ k, v (a i) ≤ N * v (b k)) (hf : ∀ (w : FinitePlace F) i, ∃ k, w (a i) ≤ w (b k)) :
    logHeightFinrankDef_2 a ≤ logHeightFinrankDef_2 b + 2 * Real.log N := by
  have f : ∀ w : FinitePlace F, ⨆ i, w (a i) ≤ w ((1 : F) ^ 0) * ⨆ i, w (b i) := fun w => by
    rw [pow_zero, map_one, one_mul]
    exact Real.iSup_le (fun i => (hf w i).elim fun k h => h.trans (le_ciSup (f := fun k => w (b k)) (Finite.bddAbove_range _) k))
      (Real.iSup_nonneg fun _ => apply_nonneg _ _)
  have := witt_subspace_prop_of_inf_place_fin_place_lem_18 (B := Unit) (κ := Empty) ha hb (fun _ => 1) (fun _ => Empty.elim) (fun _ => ⟨one_ne_zero, (·.elim)⟩) 0
    (fun _ _ => by simp [artin_galois_lt_of_sum_lem]) 0 0 N hN (fun v => ⟨(), by
      rw [pow_zero, map_one, one_mul]
      exact Real.iSup_le (fun i => (hi v i).elim fun k h => h.trans (mul_le_mul_of_nonneg_left
        (le_ciSup (f := fun k => v (b k)) (Finite.bddAbove_range _) k) N.cast_nonneg))
        (mul_nonneg N.cast_nonneg (Real.iSup_nonneg fun _ => apply_nonneg _ _))⟩)
    (fun w => ⟨(), (mul_le_of_le_one_left (Real.iSup_nonneg fun _ => apply_nonneg _ _) (fin_place_abs_eventually_lem w N)).trans (f w)⟩) ∅ ∅
    (fun _ h => absurd h (Finset.notMem_empty _)) fun w _ => ⟨(), (·.elim), f w⟩
  rw [logHeightFinrankDef_2, logHeightFinrankDef_2, div_add' _ _ _ (finrank_le_lem_6 F).ne']
  refine div_le_div_of_nonneg_right ?_ (finrank_le_lem_6 F).le
  simp only [Nat.cast_zero, zero_mul, add_zero] at this
  linarith
theorem sum_prod_eq_lem_104 {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] {x : α → ι → F} (h : ∀ a, x a ≠ 0) :
    logHeightFinrankDef_2 (fun I : α → ι => ∏ a, x a (I a)) = ∑ a, logHeightFinrankDef_2 (x a) := by
  simp only [logHeightFinrankDef_2]
  rw [← Finset.sum_div, logHeight_fun_prod_eq (ι := fun _ => ι) h]
theorem schemes_curves_eq_zero_of_diff_on_diff_lem {R : Type} [CommRing R] {r m : ℕ} (C : Matrix (Fin m → Fin r) (Fin m → Fin r) R) (w : Fin m → Fin 2 × Fin r → Fin r → R) :
    (C.det ^ 2 ^ m) ^ (2 * r) * (∏ l, ∏ h : Fin 2, (of fun i => w l (h, i)).det) ^ (2 * r) ^ m =
      (∏ H : Fin m → Fin 2, (of fun I : Fin m → Fin r => C *ᵥ fun J => ∏ l, w l (H l, I l) (J l)).det) ^ (2 * r) := by
  have e : (∏ l, ∏ h : Fin 2, (of fun i => w l (h, i)).det) ^ (2 * r) ^ m =
      (∏ H : Fin m → Fin 2, (of fun I J : Fin m → Fin r => ∏ l, w l (H l, I l) (J l)).det) ^ (2 * r) := by
    rw [mul_pow, pow_mul, ← MatrixLinearNs2160.CoreArithmeticNs3032.prod_eq_lem_306, pow_right_comm, pow_mul', ← Finset.prod_pow, ← Finset.prod_pow _ r]
    exact congrArg (· ^ 2) (Finset.prod_congr rfl fun H _ => (MatrixLinearNs2160.CoreArithmeticNs3032.prod_eq_of_matrix_det_lem m fun l => of fun i => w l (H l, i)).symm)
  rw [e, ← mul_pow, show C.det ^ 2 ^ m = ∏ _H : Fin m → Fin 2, C.det by simp, ← Finset.prod_mul_distrib]
  refine congrArg (· ^ _) (Finset.prod_congr rfl fun H _ => ?_)
  rw [mul_comm, ← det_transpose C, ← det_mul]
  exact congrArg det (Matrix.ext fun I K => by simp [mul_apply, mulVec, dotProduct, mul_comm])
theorem matrix_det_ne_zero_of_sum_lem_6 {r m : ℕ} (hr : 0 < r) (C : Matrix (Fin m → Fin r) (Fin m → Fin r) F) (w : Fin m → Fin 2 × Fin r → Fin r → F)
    (π : Fin m → Equiv.Perm (Fin 2 × Fin r)) (Θ : ℝ) (hC : C.det ≠ 0) (hw : ∀ l h, (of fun i => w l (h, i)).det ≠ 0)
    (hΘ : ∀ i : Fin m → Fin 2 × Fin r, logHeightFinrankDef_2 (C *ᵥ fun J => ∏ l, w l (i l) (J l)) ≤ Θ) :
    ∑ l, logHeightFinrankDef_2 ![∏ h : Fin 2, (of fun i => w l (h, i)).det, ∏ h : Fin 2, (of fun i => w l (π l (h, i))).det] ≤ 2 * r * (Θ + m * r) := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have h0 : ∀ l p, ∃ j, w l p j ≠ 0 := fun l p => not_forall.1 fun e => hw l p.1 (det_eq_zero_of_row_eq_zero p.2 e)
  choose j hj using h0
  obtain ⟨ρ, abelianHeightsDef_526, r1⟩ : ∃ ρ : Fin m → Fin 2 → Equiv.Perm (Fin 2 × Fin r), (∀ l, ρ l 0 = 1) ∧ ∀ l, ρ l 1 = π l :=
    ⟨fun l => ![1, π l], fun _ => rfl, fun _ => rfl⟩
  let d : Fin m → Fin 2 → F := fun l a => ∏ h : Fin 2, (of fun i => w l (ρ l a (h, i))).det
  have d0 : ∀ l, d l 0 ≠ 0 := fun l => Finset.prod_ne_zero_iff.2 fun h _ => by rw [abelianHeightsDef_526]; exact hw l h
  let b : (Fin m → Fin 2 × Fin r) → (Fin m → Fin r) → F := fun i => C *ᵥ fun J => ∏ l, w l (i l) (J l)
  have matrix_linear_eq_lem_4104 : ∀ i, b i ≠ 0 := fun i e => Finset.prod_ne_zero_iff.2 (fun l _ => hj l (i l))
    (congrFun (eq_zero_of_mulVec_eq_zero hC e) fun l => j l (i l))
  choose k hk using fun i => Function.ne_iff.1 (matrix_linear_eq_lem_4104 i)
  let e : (Fin m → Fin 2) → (Fin m → Fin 2) × (Fin m → Fin r) ≃ (Fin m → Fin 2 × Fin r) := fun A =>
    (Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => Fin 2) fun _ => Fin r).symm.trans (Equiv.piCongrRight fun l => ρ l (A l))
  let z : (Fin m → Fin 2) → F := fun A => ∏ H, (of fun I => b (e A (H, I))).det
  have matrixLinearDef_936 := pow_ne_zero (2 * r) (pow_ne_zero (2 ^ m) hC)
  have h3 : (C.det ^ 2 ^ m) ^ (2 * r) • (fun A : Fin m → Fin 2 => ∏ l, d l (A l)) ^ (2 * r) ^ m = z ^ (2 * r) :=
    _root_.funext fun A => schemes_curves_eq_zero_of_diff_on_diff_lem C fun l p => w l (ρ l (A l) p)
  have h4 := congrArg logHeightFinrankDef_2 h3
  rw [log_height_eq_lem_22 _ matrixLinearDef_936, log_height_eq_lem_48, log_height_eq_lem_48, sum_prod_eq_lem_104 fun l e => d0 l (congrFun e 0)] at h4
  have h5 := val_mem_lem (a := z) (b := fun J : _ → _ => ∏ i, b i (J i)) (N := (card (Fin m → Fin r) ^ card (Fin m → Fin r)) ^ card (Fin m → Fin 2))
    (fun q => mul_ne_zero matrixLinearDef_936 (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun l _ => d0 l))
      ((congrFun h3 0).trans (by rw [q]; exact zero_pow (by omega))))
    (fun q => Finset.prod_ne_zero_iff.2 (fun i _ => hk i) (congrFun q k)) (pow_pos (pow_pos Fintype.card_pos _) _)
    (fun v A => by rw [Nat.cast_pow]; exact core_arithmetic_eq_lem_236 v.1 (sum_le_lem_430 v.1) b (e A))
    fun v A => (core_arithmetic_eq_lem_236 v.1 (sum_le_of_fin_place_lem_28 v) b (e A)).imp fun J h => h.trans_eq (by rw [one_pow, one_mul]; rfl)
  have core_arithmetic_eq_lem_23628 := Finset.sum_le_card_nsmul .univ (fun i => logHeightFinrankDef_2 (b i)) Θ fun i _ => hΘ i
  rw [sum_prod_eq_lem_104 matrix_linear_eq_lem_4104] at h5
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_mul,
    Nat.cast_ofNat, Real.log_pow, mul_pow] at h4 h5 core_arithmetic_eq_lem_23628
  have r' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have h7 := mul_le_mul_of_nonneg_left (matrixLinearDef_900 r') (by positivity : (0 : ℝ) ≤ 2 ^ m * r ^ m * m)
  refine le_of_eq_of_le (Finset.sum_congr rfl fun l _ => congrArg logHeightFinrankDef_2 (_root_.funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)))
    (le_of_mul_le_mul_left (h4.trans_le ?_) (by positivity))
  · simp only [d, abelianHeightsDef_526]; rfl
  · simp only [d, r1]; rfl
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
theorem det : IsFinrankEqPred8 := fun r m C w π Θ hC hw _ hΘ => by
  rcases r.eq_zero_or_pos with rfl | hr
  · refine (Finset.sum_eq_zero fun l _ => ?_).trans_le (by simp)
    rw [← log_height_abs_eq_zero_lem_2 (ι := Fin 2) 1]
    exact congrArg affineHeight (_root_.funext fun h => by fin_cases h <;> simp)
  obtain ⟨K, C, w, rfl, rfl⟩ : ∃ (K : WittSubspaceNs70) (C' : Matrix _ _ K.F) (w' : Fin m → Fin 2 × Fin r → Fin r → K.F),
      C = C'.map (algebraMap K.F ArtinGaloisStruct462) ∧ w = fun l p i => algebraMap K.F ArtinGaloisStruct462 (w' l p i) :=
    let x := Sum.elim (fun p : (Fin m → Fin r) × (Fin m → Fin r) => C p.1 p.2) fun p : Fin m × (Fin 2 × Fin r) × Fin r => w p.1 p.2.1 p.2.2
    ⟨.gen x, of fun I J => ⟨_, WittSubspaceNs70.witt_subspace_mem_lem_370 x (inl (I, J))⟩, fun l p i => ⟨_, WittSubspaceNs70.witt_subspace_mem_lem_370 x (inr (l, p, i))⟩, rfl, rfl⟩
  have e : ∀ {ι : Type} [Fintype ι] (x : ι → K.F) y, (∀ i, y i = algebraMap K.F ArtinGaloisStruct462 (x i)) → affineHeight y = logHeightFinrankDef_2 x := fun x y h =>
    (congrArg affineHeight (_root_.funext h)).trans (matrix_linear_exists_lem_724 K x)
  have d : ∀ l (f : Fin r → Fin 2 × Fin r), (of fun i j => algebraMap K.F ArtinGaloisStruct462 (w l (f i) j)).det =
      algebraMap K.F ArtinGaloisStruct462 (of fun i => w l (f i)).det := fun l f => ((algebraMap K.F ArtinGaloisStruct462).map_det (of fun i => w l (f i))).symm
  refine (Finset.sum_congr rfl fun l _ => e _ _ (Fin.forall_fin_two.2 ⟨?_, ?_⟩)).trans_le (matrix_det_ne_zero_of_sum_lem_6 hr C w π Θ
    (fun z => hC (((algebraMap K.F ArtinGaloisStruct462).map_det C).symm.trans ((congrArg _ z).trans (map_zero _))))
    (fun l h z => (hw l h).1 ((d l _).trans ((congrArg _ z).trans (map_zero _)))) fun i => (e _ _ fun I => ?_).ge.trans (hΘ i))
  · exact (Finset.prod_congr rfl fun (h : Fin 2) _ => d l fun i => (h, i)).trans (map_prod _ _ .univ).symm
  · exact (Finset.prod_congr rfl fun (h : Fin 2) _ => d l fun i => π l (h, i)).trans (map_prod _ _ .univ).symm
  rw [RingHom.map_mulVec]
  exact congrArg (fun v => (_ *ᵥ v) I) (_root_.funext fun J => (map_prod _ _ _).symm)

section
variable {σ : Type} {g k : ℕ} {P Q : MvPolynomial σ ℤ}
theorem mvpoly_poly_le_lem_86 (h : Bounded2 g P) (l : g ≤ k) : Bounded2 k P := (matrixLinearDef_486 σ σ g k P P).1 l h
theorem coreArithmeticDef_2754 {m : ℤ} (h : m.natAbs ≤ 2 ^ g) : Bounded2 g (C m : MvPolynomial σ ℤ) := (matrixLinearDef_486 σ σ g g 0 0).2.2.2.1 m h
theorem artin_galois_eq_lem_2998 (h : Bounded2 g P) (h' : Bounded2 k Q) : Bounded2 (g + k) (P * Q) := (matrixLinearDef_486 σ σ g k P Q).2.2.2.2.2.2.1 h h'
theorem artinGaloisDef_4 (h : Bounded2 g P) : ∀ i, Bounded2 (g * i) (P ^ i)
  | 0 => (pow_zero P).symm ▸ coreArithmeticDef_2754 (m := 1) le_rfl
  | i + 1 => (pow_succ P i).symm ▸ artin_galois_eq_lem_2998 (artinGaloisDef_4 h i) h
theorem IsIdealAbsExistsPred {f : ℕ → MvPolynomial σ ℤ} : ∀ n, (∀ i < n, Bounded2 g (f i)) → Bounded2 (g + n) (∑ i ∈ .range n, f i)
  | 0, _ => (matrixLinearDef_486 σ σ g 0 0 0).2.1
  | n + 1, h => (Finset.sum_range_succ f n).symm ▸ (matrixLinearDef_486 σ σ (g + n) 0 _ _).2.2.2.2.2.1 (IsIdealAbsExistsPred n fun i l => h i (by omega))
    (mvpoly_poly_le_lem_86 (h n (by omega)) (by omega))
theorem poly_prop_of_coeff_lem_4 {p : Polynomial ℤ} {n : ℕ} (h : Bounded2 g P) (d : p.natDegree ≤ n) (c : ∀ i, (p.coeff i).natAbs ≤ 2 ^ k) :
    Bounded2 (k + g * n + (n + 1)) (Polynomial.aeval P p) := by
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le d)]
  exact IsIdealAbsExistsPred _ fun i l => (smul_eq_C_mul (P ^ i) (p.coeff i)).symm ▸ artin_galois_eq_lem_2998 (coreArithmeticDef_2754 (c i)) (mvpoly_poly_le_lem_86 (artinGaloisDef_4 h i) (Nat.mul_le_mul_left _ (by omega)))
end
theorem artin_galois_le_lem_2990 (g : ℕ) : ∃ E : ℕ → ℕ, E (T 4 g) ≤ T 18 g ∧ PointBounds.MatrixLinearQuotientsNs E := by
  refine ⟨_, ?_, coreArithmeticDef_68⟩
  refine tensorLiouvilleDef_134 14 4 ?_
  generalize T 4 g = R
  have a : Le 6 R (((R + 1) ^ 3 + 1) ^ 5) := ((((Le.coreArithmeticDef_56 (j := 0) le_rfl).add Le.abelian_heights_le_lem_14).pow Le.abelian_heights_le_lem_14).add Le.abelian_heights_le_lem_14).pow Le.abelian_heights_le_lem_14
  have b : Le 6 R (10 ^ 15) := Le.pow (j := 4) Le.abelian_heights_le_lem_14 Le.abelian_heights_le_lem_14
  have c := b.mul a
  generalize 10 ^ 15 * ((R + 1) ^ 3 + 1) ^ 5 = Z at c ⊢
  exact (Le.pow Le.abelian_heights_le_lem_14 (Le.pow Le.abelian_heights_le_lem_14 (Le.pow Le.abelian_heights_le_lem_14 c))).add Le.abelian_heights_le_lem_14
attribute [local irreducible] T in
theorem absZmodZmodDef_6 : MvpolyPolyInfPlaceStruct := fun E Λ B _ _ _ _ n g mu y u H c ⟨d, dl, N, MatrixLinearNs996, IsValLePred12, hm⟩ bu H0 hy ne v j core_arithmetic_eq_lem_15176 hj α β => by
  classical
  have n0 : (N : E) ≠ 0 := Nat.cast_ne_zero.2 MatrixLinearNs996.ne'
  have n1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 MatrixLinearNs996
  have finrank_log_ne_zero_of_inf_place_lem : ∀ p : InfinitePlace E, p N = N := fun p => by rw [← p.norm_embedding_eq]; simp
  have polynomial_rings_eq_lem_7108 : ∀ l (p : InfinitePlace E), p (N * mu l) ≤ (N * N : ℕ) := fun l p => by
    rw [map_mul, finrank_log_ne_zero_of_inf_place_lem, Nat.cast_mul]; exact mul_le_mul_of_nonneg_left ((hm l).2 p) N.cast_nonneg
  choose P p1 p2 core_arithmetic_ne_zero_lem_70 matrix_linear_le_lem_512 using fun l => poly_deriv_ne_zero_of_inf_place_finrank_lem d (mul_pos MatrixLinearNs996 MatrixLinearNs996) (hm l).1 (polynomial_rings_eq_lem_7108 l)
  obtain ⟨𝓔, hE, matrixMatrixDef_250⟩ := artin_galois_le_lem_2990 g
  obtain ⟨x, hx⟩ : ∃ x, x = Sum.elim y mu := ⟨_, rfl⟩
  have G : ∀ {a} j, a ≤ g → Le j (T 0 g) a := fun _ h => .coreArithmeticDef_56 (core_arithmetic_le_lem_5026 0 h)
  obtain ⟨ρ, abelianHeightsDef_526, r1, t, r2, matrix_linear_le_lem_238⟩ : ∃ ρ : Λ → MvPolynomial (Fin n ⊕ Λ) ℤ, (∀ l, Bounded2 (T 4 g) (ρ l)) ∧ (∀ l, aeval x (ρ l) = 0) ∧
      ∃ t : Λ → E, (∀ l, t l ≠ 0) ∧ ∀ l o, aeval x (pderiv o (ρ l)) = if inr l = o then t l else 0 := by
    have q : ∀ l, aeval x (C (N : ℤ) * X (inr l) : MvPolynomial (Fin n ⊕ Λ) ℤ) = N * mu l := fun l => by simp [hx]
    refine ⟨fun l => Polynomial.aeval (C (N : ℤ) * X (inr l)) (P l), fun l => mvpoly_poly_le_lem_86 (poly_prop_of_coeff_lem_4 (artin_galois_eq_lem_2998 (coreArithmeticDef_2754 (g := g) (IsValLePred12.trans Nat.lt_two_pow_self.le))
      ((matrixLinearDef_486 _ Λ 0 0 0 0).2.2.1 _)) (p1 l) fun i => (p2 l i).trans (Nat.pow_le_pow_right two_pos (?_ : _ ≤ (N * N + 1) * g))) (le_trans ?_
        (tensorLiouvilleDef_134 4 0 ((((G 0 IsValLePred12).mul (G 0 IsValLePred12)).add ((G 0 le_rfl).add (.abelian_heights_le_lem_14 (a := 4)))).mul (.mono ((G 0 le_rfl).add (.abelian_heights_le_lem_14 (a := 1))))).mono)),
      fun l => (Polynomial.aeval_algHom_apply _ _ _).symm.trans ((q l).symm ▸ core_arithmetic_ne_zero_lem_70 l), _, fun l => mul_ne_zero (matrix_linear_le_lem_512 l) n0, fun l o => ?_⟩
    · exact (add_one_mul _ _).ge
    · nlinarith [Nat.zero_le (N * N)]
    rw [deriv_sum_eq_of_coeff_lem, q, pderiv_C_mul, pderiv_X, Pi.single_apply]
    split_ifs <;> simp
  rw [← hx] at core_arithmetic_eq_lem_15176 hj
  obtain rfl : (fun b => matrixDetDef_4 (fun k : B × Fin n => v k.1 k.2) (fun s k => aeval x (pderiv (inl s) (u k.1 k.2))) fun i => (b, i)) = j :=
    _root_.funext fun b => (hj b).2.symm
  have cs : card (Fin n ⊕ Λ) ≤ g := by rw [Fintype.card_sum, Fintype.card_fin]; omega
  refine ((matrixMatrixDef_250 (T 4 g) _ Λ (B × Fin n) ρ (fun k => u k.1 k.2) (fun _ => 1) (by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact tensorLiouvilleDef_134 2 0 ((G 1 cs).add ((G 0 (by omega)).mul (G 0 (by omega)))))
    (fun i => mvpoly_poly_le_lem_86 (abelianHeightsDef_526 i) (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le))
    (fun k => ⟨mvpoly_poly_le_lem_86 (bu _ _) (core_arithmetic_le_lem_3080 4 g), coreArithmeticDef_2754 (m := 1) Nat.one_le_two_pow⟩) E x
    (fun s => Sum.elim (fun t => if s = t then 1 else 0) 0) (fun k => v k.1 k.2) (fun s k => aeval x (pderiv (inl s) (u k.1 k.2))) ⟨r1, by
      rw [show (Matrix.of fun i j => aeval x (pderiv (inr j) (ρ i))) = .diagonal t from
        Matrix.ext fun i j => by simp [matrix_linear_le_lem_238, diagonal_apply], det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun i _ => r2 i, fun _ _ => rfl, fun s i => by simp [Fintype.sum_sum_type, matrix_linear_le_lem_238]⟩
    (fun k => by simp [core_arithmetic_eq_lem_15176]) fun s k => by simp [Fintype.sum_sum_type]).resolve_left
      (fun ⟨Q, q0, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ => ne ⟨Q, q0, mvpoly_poly_le_lem_86 witt_subspace_eq_lem_336 (core_arithmetic_le_lem_1264 hE), by rwa [hx] at core_arithmetic_exists_lem_182⟩) (fun w i => (α w, i)) (fun w i => (β w, i))
      (fun _ => (hj _).1) fun _ => (hj _).1).trans ?_
  have d0 := finrank_le_lem_6 E
  have h1 := Finset.sum_le_card_nsmul .univ (fun l => logHeight₁ (x l)) (finrank ℚ E * (H + (N * N : ℕ))) fun l _ => by
    rw [logHeight₁_eq_logHeight, logHeight_swap, hx]
    refine (div_le_iff₀' d0).1 ?_
    rcases l with i | l
    · exact (hy i).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
    have := val_mem_lem (a := (N : E) • ![1, mu l]) (b := (1 : Unit → E)) (fun z => n0 ((mul_one _).symm.trans (congrFun z 0))) one_ne_zero
      (mul_pos MatrixLinearNs996 MatrixLinearNs996) (fun p => Fin.forall_fin_two.2 ⟨⟨(), by simp [finrank_log_ne_zero_of_inf_place_lem, MatrixLinearNs996, n1]⟩, (), by simpa using polynomial_rings_eq_lem_7108 l p⟩)
      fun p => Fin.forall_fin_two.2 ⟨⟨(), by simpa using fin_place_abs_eventually_lem p N⟩, (), by simpa using combinatorics_graph_le_of_fin_place_lem_2 p (hm l).1⟩
    rw [log_height_eq_lem_22 _ n0, logHeightFinrankDef_2.eq_1 1, logHeight_one, zero_div] at this
    exact this.trans (add_le_add H0 (matrixLinearDef_900 (Nat.cast_pos.2 (mul_pos MatrixLinearNs996 MatrixLinearNs996))))
  have h2 : N * N + 𝓔 (T 4 g) * (𝓔 (T 4 g)).factorial * 3 * (g + g) ≤ T 30 g :=
    have a : ∀ {a} j, a ≤ g → Le j (T 18 g) a := fun _ h => .coreArithmeticDef_56 (core_arithmetic_le_lem_5026 18 h)
    tensorLiouvilleDef_134 6 18 (((a 4 IsValLePred12).mul (a 4 IsValLePred12)).add ((((Le.coreArithmeticDef_56 hE).mul (Le.coreArithmeticDef_56 hE).core_arithmetic_eq_lem_178).mul .abelian_heights_le_lem_14).mul ((a 3 le_rfl).add (a 3 le_rfl))))
  refine le_trans (add_le_add ?_ (mul_le_mul_of_nonneg_left ((PolynomialRingsNs1172.B.CoreArithmeticNs2084.monoAbsDef _).trans (mul_le_mul_of_nonneg_left
    (add_le_add (Nat.cast_le.2 d) dl) (Nat.cast_nonneg _))) d0.le)) ((mul_add _ (H + (N * N : ℕ)) _).ge.trans
      (mul_le_mul_of_nonneg_left ((add_assoc _ _ _).trans_le (add_le_add le_rfl (by exact_mod_cast h2))) d0.le))
  rw [one_div_mul_eq_div, div_le_iff₀' (by positivity), ← Nat.cast_succ, ← nsmul_eq_mul]
  exact h1.trans (nsmul_le_nsmul_left (by positivity) ((core_arithmetic_le_lem_5026 4 cs).trans (Nat.le_succ _)))

end
end MatrixLinearNs2554.PolynomialRingsNs388
