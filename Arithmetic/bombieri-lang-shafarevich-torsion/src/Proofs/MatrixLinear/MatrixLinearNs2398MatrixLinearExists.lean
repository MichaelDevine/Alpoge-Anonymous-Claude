import Proofs.MatrixLinear.CCoreArithmeticLe
import Proofs.MatrixLinear.MatrixLinearNs2398CoreArithmeticEq
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs1172.C.MatrixLinearNs2398
open MvPolynomial hiding funext
open Module ArtinGaloisNs2890.PolynomialRingsNs1370
open Matrix hiding map
open PolynomialRingsNs (ArtinGaloisStruct462 MatrixLinearNs2040 PolynomialRingsNs232)
open ArtinGaloisNs3042 (affineHeight)
noncomputable section

theorem matrix_linear_exists_lem_724 {L ι : Type} [Field L] [NumberField L] [Fintype ι] (j : L →+* ArtinGaloisStruct462) (x : ι → L) : affineHeight (j ∘ x) = ArtinGaloisNs2890.logHeightFinrankDef_2 x :=
  ArtinGaloisNs2890.X.log_height_finrank_le_lem_64 j x
theorem log_height_finrank_eq_lem_72 {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → ArtinGaloisStruct462} {y : κ → ArtinGaloisStruct462}
    (a : ∀ a, y a = 0 ∨ ∃ b, y a = x b ∨ y a = -x b) : affineHeight y ≤ affineHeight x := by
  obtain ⟨L, _, _, j, x, y, rfl, rfl⟩ := ArtinGaloisNs2890.X.ArtinGaloisStruct398 x y
  rw [matrix_linear_exists_lem_724, matrix_linear_exists_lem_724]
  exact ArtinGaloisNs2890.abelian_heights_exists_lem_170 fun b => (a b).imp (map_eq_zero j).1 fun ⟨c, u⟩ =>
    ⟨c, u.imp (fun v => j.injective v) fun v => j.injective (v.trans (map_neg j _).symm)⟩
theorem coeff_eq_lem_496 {L : Type} [Field L] {m : ℕ} {P : Fin 3 → ArtinGaloisNs2890.MatrixLinearNs70 L 1} (b : ∀ i, (P i).IsHomogeneous m) :
    ArtinGaloisNs2890.T.matrix_linear_eq_lem_10438 (fun p : ArtinGaloisNs2890.T.MatrixLinearNs1568 m => (P p.1).coeff (Finsupp.equivFunOnFinite.symm fun i => p.2 i)) = P := funext fun i => by
  unfold ArtinGaloisNs2890.T.matrix_linear_eq_lem_10438 ArtinGaloisNs2890.mvpolyPolySumDef_62
  exact sum_exists_lem_8 (σ := Fin (1 + 1)) (b i)
theorem ht : AbelianHeightsNs252 (k := ArtinGaloisStruct462) @affineHeight where
  sub := log_height_finrank_eq_lem_72
  mul := ArtinGaloisNs2890.X.artin_galois_le_lem_2690
  lin := fun {ι κ _ _} A x => by
    obtain ⟨L, _, _, j, A, x, rfl, rfl⟩ := ArtinGaloisNs2890.X.ArtinGaloisStruct398 A x
    rw [show (fun l => ∑ i, (j ∘ A) (l, i) * (j ∘ x) i) = j ∘ fun l => ∑ i, A (l, i) * x i from funext fun l => by simp,
      matrix_linear_exists_lem_724, matrix_linear_exists_lem_724, matrix_linear_exists_lem_724]
    cases isEmpty_or_nonempty κ
    · exact (ArtinGaloisNs2890.abelian_heights_exists_lem_170 fun _ => .inl (Fintype.sum_empty _)).trans
        (le_add_of_nonneg_left (add_nonneg (Nat.cast_nonneg _) (ArtinGaloisNs2890.log_height_ne_zero_lem_4 _)))
    · exact ArtinGaloisNs2890.card_sum_le_lem_100 A x
  smul := fun x _ => ArtinGaloisNs3042.witt_subspace_eq_lem_554 x
  one := ArtinGaloisNs3042.log_height_abs_eq_zero_lem_2 1
  mono := ArtinGaloisNs2890.X.artin_galois_le_of_deg_lem
  small := fun {ρ κ _} R J ConvexMeasureNs1902 a v v0 z => by
    obtain ⟨β, s, -, e, i⟩ := exists_linearIndependent' ArtinGaloisStruct462 R
    have := i.finite_of_isNoetherian
    have := Fintype.ofFinite β
    obtain ⟨L, _, _, j, A, v, u, rfl⟩ := ArtinGaloisNs2890.X.ArtinGaloisStruct398 (fun p : β × κ => R (s p.1) p.2) v
    have r : ∀ b, R (s b) = j ∘ fun c => A (b, c) := fun b => funext fun c => congrFun u (b, c)
    have d : ∀ b w, R (s b) ⬝ᵥ j ∘ w = j ((fun c => A (b, c)) ⬝ᵥ w) := fun b w => by rw [r, j.map_dotProduct]
    obtain ⟨w, polynomial_rings_lt_lem_158, abelianHeightsDef_260, complexAnalyticDef_38⟩ := ArtinGaloisNs2890.small (fun b c => A (b, c)) ConvexMeasureNs1902 (fun b => (matrix_linear_exists_lem_724 j _).ge.trans (r b ▸ a (s b))) LinearMap.id
      ⟨v, fun x => v0 (funext fun c => (map_eq_zero j).2 (congrFun x c)), fun b => (map_eq_zero j).1 ((d b v).symm.trans (z _))⟩
    refine ⟨j ∘ w, fun x => polynomial_rings_lt_lem_158 (funext fun c => (map_eq_zero j).1 (congrFun x c)), fun l => ?_, (matrix_linear_exists_lem_724 j w).trans_le complexAnalyticDef_38⟩
    have : R l ∈ Submodule.span ArtinGaloisStruct462 (Set.range (R ∘ s)) := e ▸ Submodule.subset_span ⟨l, rfl⟩
    generalize R l = y at this
    induction this using Submodule.span_induction with
    | mem x h => obtain ⟨b, rfl⟩ := h; exact (d b w).trans ((map_eq_zero j).2 (abelianHeightsDef_260 b))
    | zero => exact zero_dotProduct _
    | add x y _ _ p q => rw [add_dotProduct, p, q, add_zero]
    | smul c x _ p => rw [smul_dotProduct, p, smul_zero]
  root := fun {q P e m} a b n t z => by
    have u := coeff_eq_lem_496 b
    refine (ArtinGaloisNs2890.T.supp_coeff_le_lem_4 a _ (u.symm ▸ n) (u.symm ▸ z)).trans (add_le_add_right (add_le_add_right
      (mul_le_mul_of_nonneg_left (log_height_finrank_eq_lem_72 fun p => or_iff_not_imp_left.2 fun w => ?_) e.cast_nonneg) _) _)
    exact ⟨⟨p.1, _, mem_support_iff.2 w⟩, .inl rfl⟩
variable {ι : Type} [Fintype ι] {N e m D : ℕ} {S : ℝ}
omit [Fintype ι] in
theorem artin_galois_exists_lem_382 {P : ι → CombinatoricsGraphNs8 N} (n : ∀ y, (∀ i, eval y (P i) = 0) → y = 0) : P ≠ 0 := fun z => one_ne_zero (n 1 fun i => by simp [z])
theorem matrix_linear_prop_lem_1924 {P : ι → CombinatoricsGraphNs8 N} (g : ∀ i, (P i).IsHomogeneous e) (n : ∀ y, (∀ i, eval y (P i) = 0) → y = 0) : IsMvpolyPolyDerivExistsPred14 e P := fun G h c => by
  obtain ⟨r, q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := PolynomialRingsNs.mvpoly_poly_sum_exists_lem P e g n
  have a : ∀ i j, X i ^ (r + e) * G j = (∑ l, q i l * G l) * P j := fun i j => by
    rw [← core_arithmetic_exists_lem_182, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by rw [mul_assoc, c]; ring
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (artin_galois_exists_lem_382 n)
  obtain ⟨t, u⟩ := (ArtinGaloisNs2890.ArtinGaloisNs82.tensorPower ArtinGaloisStruct462 N (r + e)).polynomial_rings_eq_lem_86 (G := fun i => ∑ l, q i l * G l)
    (fun i => IsHomogeneous.sum _ _ _ fun l _ => (witt_subspace_eq_lem_336 i l).mul (h l)) fun i l => mul_right_cancel₀ hj (by
      rw [mul_assoc, mul_assoc, ← a, ← a]; exact mul_left_comm _ _ _)
  exact ⟨t, fun i => mul_left_cancel₀ (pow_ne_zero (r + e) (X_ne_zero 0)) (by rw [a, u, ← mul_assoc, mul_comm _ (C t)]; rfl)⟩
theorem matrix_linear_le_of_card_lem_6 {P : ι → CombinatoricsGraphNs8 1} (c : Fintype.card ι ≤ 3) (m0 : 0 < m) (d : m ≤ D) (g : ∀ i, (P i).IsHomogeneous m)
    (n : ∀ y, (∀ i, eval y (P i) = 0) → y = 0) {Y : Set (MatrixLinearStruct196 1)} (mvpolyPolySuppDef_90 : ArtinGaloisNs2890.GeneralPosition (2 * D) Y) (s : 1 ≤ S)
    (b : ∀ x ∈ Y, affineHeight x + affineHeight (fun i => eval x (P i)) ≤ S) :
    core_arithmetic_eq_lem_15176 @affineHeight P ≤ (156 * D ^ 4 : ℕ) * S ∧ ∀ t, MatrixLinearNs2538 P t → affineHeight t ≤ (352 * D ^ 4 : ℕ) * S := by
  have d1 : (1 : ℝ) ≤ D := Nat.one_le_cast.2 (m0.trans_le d)
  have d2 : (m : ℝ) ≤ D := Nat.cast_le.2 d
  have a := ht.artin_galois_eq_lem_6500 g (artin_galois_exists_lem_382 n) (matrix_linear_prop_lem_1924 g n) (fun G u => ArtinGaloisNs2890.prime_iff_lem_2.1 mvpolyPolySuppDef_90 G _ u (by omega)) (J := D * S) (by positivity) (fun x y => by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (b x y) D.cast_nonneg)
    rw [mul_add, add_comm]
    exact add_le_add (mul_le_mul_of_nonneg_right d2 (ArtinGaloisNs3042.witt_subspace_le_lem_930 _)) (le_mul_of_one_le_left (ArtinGaloisNs3042.witt_subspace_le_lem_930 _) d1))
    (c := 12 * D ^ 2) (by
      rw [Fintype.card_fin]
      exact (Nat.mul_le_mul c (Nat.pow_le_pow_left (show m + 1 ≤ 2 * D by omega) _)).trans_eq (by ring))
  have r := matrix_linear_le_lem_1950 (a := 12) (j := 1) d1 s
  push_cast at a r ⊢
  refine ⟨by linarith, fun t u => ?_⟩
  have := ht.matrix_linear_le_of_mvpoly_poly_lem_2 m0 g (matrix_linear_prop_lem_1924 g n) (not_forall.1 fun z => one_ne_zero (congrFun (n _ z) 0)) u
  have : (m : ℝ) ^ 2 ≤ D ^ 4 * S := ((pow_le_pow_left₀ m.cast_nonneg d2 2).trans (pow_le_pow_right₀ d1 (by norm_num))).trans
    (le_mul_of_one_le_right (by positivity) s)
  linarith
theorem abs_exists_lem_538 (φ : ℕ → CoreArithmeticNs2062 1) (k : ℕ) {t} (u : MatrixLinearNs2538 (comp φ k).F t) : ∃ i < k, MatrixLinearNs2538 (φ i).F ((comp φ i).matrix_linear_exists_lem_20 t) := by
  induction k with
  | zero => exact (matrix_linear_eq_lem_10070 u).elim
  | succ k ih => exact (MatrixLinearNs2538.comp u).elim (fun v => let ⟨i, a, b⟩ := ih v; ⟨i, by omega, b⟩) fun v => ⟨k, by omega, v⟩

structure ConvexMeasureNs860 (f : CoreArithmeticNs2062 2) (J : ℕ) extends CoreArithmeticNs812 f (3 * J) where
  (D C₀ : ℕ)
  (U τ : ℝ)
  X : ℕ → Set (MatrixLinearStruct196 1)
  two : 2 ≤ f.d
  one : 1 ≤ τ ∧ 1 ≤ U
  le : ∀ j ≤ 3 * J, m j ≤ D
  gen : ∀ j ≤ 3 * J, ArtinGaloisNs2890.GeneralPosition (2 * (f.d ^ 2 * D ^ 2)) (X j)
  low : ∀ j ≤ 3 * J, ∀ t ∈ X j, affineHeight t ≤ τ ∧ affineHeight (IsConvexMeasureExistsPred2 (ι j) t) ≤ U
  IsAbsExistsPred156 : ∀ j < 3 * J, ∀ t ∈ X j, affineHeight ((φ j).matrix_linear_exists_lem_20 t) ≤ τ
  ge : ∀ j < 3 * J, ∀ z, (φ j).d * affineHeight z ≤ affineHeight ((φ j).matrix_linear_exists_lem_20 z) + C₀ * (τ + 1)
namespace ConvexMeasureNs860
variable {f : CoreArithmeticNs2062 2} {J j k : ℕ} (c : ConvexMeasureNs860 f J) {t : MatrixLinearStruct196 1}
def W : ℝ := c.τ + c.U / f.d ^ J
def Φ (j k : ℕ) : CoreArithmeticNs2062 1 := comp (fun i => c.φ (j + i)) k
def θ (u : ℕ) : ℝ := ((2 * c.C₀ + (u + 704 * f.d ^ 8)) * c.D ^ 7 : ℕ) * c.W
theorem MatrixLinearNs96 : 1 ≤ c.D := (c.pr 0).nat_deg_exists_lem_2.trans_le (c.le 0 (Nat.zero_le _))
theorem CoreArithmeticNs1616 : c.τ ≤ c.W := le_add_of_nonneg_right (div_nonneg (zero_le_one.trans c.one.2) (by positivity))
theorem ArtinGaloisNs46 : 1 ≤ c.τ + c.U := by linarith [c.one.1, c.one.2]
theorem PolynomialRingsNs514 : c.τ + c.U ≤ f.d ^ J * c.W := matrix_linear_le_lem_238 (one_le_pow₀ (Nat.one_le_cast.2 f.d_pos)) (zero_le_one.trans c.one.1)
theorem abs_le_of_sum_lem (a : j + k ≤ 3 * J) {B n u : ℕ} (b : affineHeight ((c.Φ j k).matrix_linear_exists_lem_20 t) ≤ B * (f.d ^ k * c.W)) (n1 : 1 ≤ n)
    (e : B ≤ n * ((u + 704 * f.d ^ 8) * c.D ^ 6)) : affineHeight t ≤ n * c.θ u := by
  have h_le_hyp_8912 := c.one.1
  have : ∀ k, j + k ≤ 3 * J → (f.d : ℝ) ^ k * (c.m j * affineHeight t - c.D * (c.C₀ * (c.τ + 1))) ≤
      c.m (j + k) * affineHeight ((c.Φ j k).matrix_linear_exists_lem_20 t) - c.D * (c.C₀ * (c.τ + 1)) := fun k => by
    induction k with
    | zero => exact fun _ => by rw [pow_zero, one_mul, show (c.Φ j 0).matrix_linear_exists_lem_20 t = t from funext fun i => aeval_X _ _]; rfl
    | succ k ih =>
      intro a
      rw [pow_succ, show (c.Φ j (k + 1)).matrix_linear_exists_lem_20 t = (c.φ (j + k)).matrix_linear_exists_lem_20 ((c.Φ j k).matrix_linear_exists_lem_20 t) from PolynomialRingsNs.ArtinGaloisNs82.matrix_linear_eq_lem_10810 _ _ _]
      exact matrixDef_4 (ih (by omega)) (by exact_mod_cast (c.step (j + k) a).1) (c.ge _ a _) (Nat.cast_nonneg _)
        (Nat.cast_le.2 (c.le _ a)) (by exact_mod_cast c.two) (by positivity)
  refine (matrix_linear_eq_lem_20 (this k a) (pow_pos (Nat.cast_pos.2 f.d_pos) _) (Nat.one_le_cast.2 (c.pr j).nat_deg_exists_lem_2) (Nat.cast_le.2 (c.le _ a))
    (Nat.cast_nonneg _) (ArtinGaloisNs3042.witt_subspace_le_lem_930 _) (ArtinGaloisNs3042.witt_subspace_le_lem_930 _) (Nat.cast_nonneg _) b h_le_hyp_8912 c.CoreArithmeticNs1616).trans ?_
  rw [θ, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast MatrixLinearNs2398.polynomial_rings_le_lem_8 c.MatrixLinearNs96 n1 e) (zero_le_one.trans (h_le_hyp_8912.trans c.CoreArithmeticNs1616))
theorem matrix_linear_le_lem_18 (a : j ≤ 3 * J) : core_arithmetic_eq_lem_15176 @affineHeight (c.ι j) ≤ (156 * c.D ^ 4 : ℕ) * (c.τ + c.U) ∧
    ∀ t, MatrixLinearNs2538 (c.ι j) t → affineHeight t ≤ (352 * c.D ^ 4 : ℕ) * (c.τ + c.U) :=
  matrix_linear_le_of_card_lem_6 (Fintype.card_fin 3).le (c.pr j).nat_deg_exists_lem_2 (c.le j a) (c.pr j).hom.1 (c.pr j).nz ((c.gen j a).mono (Nat.mul_le_mul_left _
    ((Nat.le_self_pow two_ne_zero _).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos f.d_pos)))) subset_rfl) c.ArtinGaloisNs46
    fun x y => add_le_add (c.low j a x y).1 (c.low j a x y).2
theorem pull (a : j + k ≤ 3 * J) {V : CombinatoricsGraphNs8 2} (v : V.IsHomogeneous e) : ∃ x : ArtinGaloisStruct462, x ≠ 0 ∧
    (c.Φ j k).pull (bind₁ (c.ι (j + k)) V) = C x * bind₁ (c.ι j) ((f.pow k).pull V) :=
  let ⟨x, x0, w⟩ := (val_mem_lem f _ c.toCoreArithmeticNs812 j k a).2
  ⟨x ^ e, pow_ne_zero _ x0, (bind₁_bind₁ _ _ _).trans (((congrArg (bind₁ · V) (funext w)).trans (PolynomialRingsNs.matrix_linear_eq_lem_5798 v (C x) _)).trans
    (congrArg₂ _ (map_pow C x e).symm (bind₁_bind₁ _ _ _).symm))⟩
theorem polynomial_rings_eq_lem_776 (a : j ≤ 2 * J) {V : CombinatoricsGraphNs8 2} (v : V.IsHomogeneous e) (mvpolyPolyDef_862 : e ≤ k) {H n u : ℕ} (h : IsPolyCoeffNatDegNeZeroPred V ≤ H * (c.τ + c.U))
    (q : ¬ c.q (j + J) ∣ V) (z : eval (IsConvexMeasureExistsPred2 (c.ι j) t) ((f.pow J).pull V) = 0) (n1 : 1 ≤ n)
    (l : (k + 2) ^ 3 * c.D ^ 2 + (H + k * (156 * c.D ^ 4)) ≤ n * ((u + 704 * f.d ^ 8) * c.D ^ 6)) : affineHeight t ≤ n * c.θ u := by
  have b : j + J ≤ 3 * J := by omega
  obtain ⟨x, -, w⟩ := c.pull b v
  refine c.abs_le_of_sum_lem b ((ht.root v (c.pr _).hom.1 (mt (polynomial_rings_iff_of_mvpoly_poly_lem_2 (c.pr _) v).1 q) _ (((c.Φ j J).matrix_linear_eq_lem_7390 t _).symm.trans (by
    rw [w, map_mul]; exact mul_eq_zero_of_right _ ((matrix_linear_eq_lem_11338 _ _ _).symm.trans z)))).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left c.PolynomialRingsNs514 (Nat.cast_nonneg _)))) n1 l
  conv_rhs => rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul k, add_mul, add_mul, mul_assoc]
  exact add_le_add ((Nat.cast_le.2 (polynomial_rings_ne_zero_lem_12 c.MatrixLinearNs96 (c.le _ b) mvpolyPolyDef_862)).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) c.ArtinGaloisNs46))
    (add_le_add h (mul_le_mul (Nat.cast_le.2 mvpolyPolyDef_862) (c.matrix_linear_le_lem_18 b).1 (ArtinGaloisNs3042.witt_subspace_le_lem_930 _) (Nat.cast_nonneg _)))
theorem lin_indep_iff_of_mvpoly_poly_lem (a : j ≤ 2 * J) {V : CombinatoricsGraphNs8 2} (v : ArtinGaloisNs220 k V) {u : ℕ} (h : IsPolyCoeffNatDegNeZeroPred V ≤ k * (u * c.U)) (q : ¬ c.q (j + J) ∣ V)
    (z : eval (IsConvexMeasureExistsPred2 (c.ι j) t) ((f.pow J).pull V) = 0) : affineHeight t ≤ (k + 2) ^ 3 * c.θ u := by
  exact_mod_cast c.polynomial_rings_eq_lem_776 a v.1.2 v.2 (H := k * u) (h.trans (by
    rw [← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (zero_le_one.trans c.one.1)) (Nat.cast_nonneg _))) q z
    (Nat.pow_pos (Nat.succ_pos _)) (polynomial_rings_not_lem_24 c.MatrixLinearNs96 (Nat.pow_pos f.d_pos))
theorem matrix_linear_iff_of_mvpoly_poly_lem_2 {i : ℕ} (a : i ≤ 2 * J) (b : j ≤ 2 * J) (n : i ≠ j) (u : ℕ) (z : eval (IsConvexMeasureExistsPred2 (c.ι j) t) (c.q i) = 0) : affineHeight t ≤ c.θ u := by
  have l : i + J ≤ 3 * J := by omega
  have p := c.pr (i + J)
  have d := c.le _ l
  have d1 := c.MatrixLinearNs96
  have s := c.ArtinGaloisNs46
  obtain ⟨G, MatrixLinearNs1222, CoreArithmeticNs3954, G2, ArtinGaloisNs2546⟩ := ht.sum_ne_zero_of_tot_deg_lem (P := fun _ : Unit => c.q (i + J)) (fun _ => p.hom.2)
    (fun x => p.prime.ne_zero (congrFun x ())) (fun (_ : c.X (i + J)) _ => 1) (fun x => IsConvexMeasureExistsPred2 (c.ι (i + J)) x.1)
    (J := c.D * (c.τ + c.U)) (by positivity) (fun x => by
      rw [ArtinGaloisNs3042.log_height_abs_eq_zero_lem_2, zero_add]
      exact mul_le_mul (Nat.cast_le.2 d) ((c.low _ l _ x.2).2.trans (le_add_of_nonneg_left (zero_le_one.trans c.one.1)))
        (ArtinGaloisNs3042.witt_subspace_le_lem_930 _) (Nat.cast_nonneg _)) (fun x => by simp [matrix_linear_eq_lem_11338, p.on]) (c := 8 * c.D ^ 3) (by
      rw [Fintype.card_fin, Fintype.card_unit, one_mul]
      exact (Nat.pow_le_pow_left (show c.m (i + J) + 1 ≤ 2 * c.D by omega) _).trans_eq (by ring))
  have g : bind₁ (c.ι (i + J)) (G ()) = 0 := ArtinGaloisNs2890.prime_iff_lem_2.1 (c.gen _ l) _ _ ((CoreArithmeticNs3954 ()).aeval _ p.hom.1)
    (((Nat.mul_le_mul d d).trans_eq (sq _).symm).trans ((Nat.le_mul_of_pos_left _ (Nat.pow_pos f.d_pos)).trans
      (Nat.le_mul_of_pos_left _ two_pos))) fun x y => by simpa [matrix_linear_eq_lem_11338] using G2 ⟨x, y⟩
  obtain ⟨x, x0, w⟩ := c.pull l (CoreArithmeticNs3954 ())
  rw [g, map_zero, eq_comm, mul_eq_zero_iff_left (C_ne_zero.2 x0), polynomial_rings_iff_of_mvpoly_poly_lem_2 (c.pr i) ((f.pow J).matrix_linear_eq_lem_4342 (CoreArithmeticNs3954 ()))] at w
  have r := matrix_linear_le_lem_1950 (a := 8) (j := 2) (Nat.one_le_cast.2 d1) s
  simpa using c.polynomial_rings_eq_lem_776 b (CoreArithmeticNs3954 ()) d (H := 72 * c.D ^ 6) ((ht.matrix_linear_le_of_coeff_lem_4 (P := G) (y := fun α : (G ()).support => (G ()).coeff α) fun α => .inr ⟨(), α.1, .inl rfl⟩).trans (by
    push_cast at ArtinGaloisNs2546 r ⊢; linarith)) (fun v => by
      have := (c.log_card_sum_le_lem_2 (S := {i + J, j + J}) (fun y => MatrixLinearNs1222 (funext fun _ => y)) (by
        simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
        exact ⟨⟨l, (polynomial_rings_iff_of_mvpoly_poly_lem_2 p (CoreArithmeticNs3954 ())).1 g⟩, by omega, v⟩)).trans (CoreArithmeticNs3954 ()).totalDegree_le
      rw [Finset.sum_pair (by omega)] at this
      have := (c.pr (j + J)).nat_deg_exists_lem_2
      omega) (zero_dvd_iff.1 (z ▸ map_dvd (eval _) w)) le_rfl (convexMeasureDef_106 (u := u) d1 (Nat.pow_pos f.d_pos))
theorem matrix_linear_le_lem_2088 (a : j ≤ 2 * J) (b : k ≤ J) (u : ℕ) (z : MatrixLinearNs1498 (fun i => bind₁ (c.ι j) ((f.pow k).F i)) t) : affineHeight t ≤ c.θ u := by
  have l : j + J ≤ 3 * J := by omega
  have d1 := c.MatrixLinearNs96
  have d2 : 0 < f.d ^ 8 := Nat.pow_pos f.d_pos
  have h_le_hyp_8912 := c.one.1
  obtain ⟨x, -, w⟩ := (val_mem_lem f _ c.toCoreArithmeticNs812 j J l).2
  have y := (MatrixLinearNs2538.post z (f.pow (J - k)).F).smul x
  rw [show (fun i => C x * bind₁ (fun i => bind₁ (c.ι j) ((f.pow k).F i)) ((f.pow (J - k)).F i)) =
    fun i => bind₁ (c.Φ j J).F (c.ι (j + J) i) from funext fun i => ((w i).trans (by
      rw [show f.pow J = _ from (congrArg _ (Nat.add_sub_cancel' b).symm).trans (f.abs_eq_lem_24 k (J - k))]
      exact congrArg _ (bind₁_bind₁ _ _ _))).symm] at y
  refine le_of_le_of_eq ?_ (show (1 : ℕ) * c.θ u = _ by rw [Nat.cast_one, one_mul])
  rcases y.comp with y | y
  · obtain ⟨i, core_arithmetic_le_lem_4728, y⟩ := abs_exists_lem_538 _ _ y
    have s : j + i < 3 * J := by omega
    refine c.abs_le_of_sum_lem s.le (((matrix_linear_le_of_card_lem_6 (by simp) (c.φ _).d_pos (c.step _ s).2.1 (c.φ _).hom (c.φ _).prop_fld_1726 ((c.gen _ s.le).mono
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos d1))) subset_rfl) (by linarith)
      fun x y => add_le_add (c.low _ s.le x y).1 (c.IsAbsExistsPred156 _ s x y)).2 _ y).trans ?_) le_rfl (B := 704 * f.d ^ 8)
      (((Nat.le_add_left _ u).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos d1))).trans_eq (one_mul _).symm)
    refine le_of_eq_of_le (by push_cast; ring) (mul_le_mul_of_nonneg_left (c.CoreArithmeticNs1616.trans (le_mul_of_one_le_left
      (zero_le_one.trans (h_le_hyp_8912.trans c.CoreArithmeticNs1616)) (one_le_pow₀ (Nat.one_le_cast.2 f.d_pos)))) (Nat.cast_nonneg _))
  · exact c.abs_le_of_sum_lem l (((c.matrix_linear_le_lem_18 l).2 _ y).trans (mul_le_mul_of_nonneg_left c.PolynomialRingsNs514 (Nat.cast_nonneg _))) le_rfl
      ((Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right d1 (by norm_num))).trans_eq (one_mul _).symm)
end ConvexMeasureNs860

end
end PolynomialRingsNs1172.C.MatrixLinearNs2398
