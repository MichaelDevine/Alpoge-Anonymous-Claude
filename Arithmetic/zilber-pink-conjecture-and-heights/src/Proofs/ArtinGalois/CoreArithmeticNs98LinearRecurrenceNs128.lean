import Proofs.MatrixLinear.KCoreArithmeticNs2824
import Proofs.MatrixLinear.PolynomialRingsNs274MatrixLinearLe
import Proofs.PolynomialRings.PolynomialRingsNs1080Lift
import Proofs.CoreArithmetic.PolynomialRingsNs1080CoreArithmeticEq
import Proofs.CoreArithmetic.MatrixLinearNs2644PolyCoeffNat
import Proofs.PolynomialRings.MatrixLinearNs2644MvpolyPolyCoeff
import Proofs.ArtinGalois.ArtinGaloisNs2210ProdMemSubmodule

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs1292.CoreArithmeticNs98
open Matrix Finset MvPolynomial PureShimuraBounds.PolynomialRingsNs274
open PureShimuraBounds.K (coreArithmeticDef_2880 CoreArithmeticNs1070 LinearRecurrenceNs138 polynomial_rings_mem_lem_620)
variable {F : ℕ → ℕ} {R R' k : ℕ} {σ τ : Type} {E : IntermediateField ℚ ℂ}
def LinearRecurrenceNs128 (R : ℕ) {σ K : Type} [CommRing K] (x : σ → K) : Prop := ∀ i, PolynomialRingsNs410 R (x i)
def CoreArithmeticNs3798 (R : ℕ) {σ τ K : Type} [CommRing K] (M : Matrix σ τ K) : Prop := ∀ i j, PolynomialRingsNs410 R (M i j)
theorem polynomial_rings_eq_lem_4406 (b : ContainsSpecialLinear R) (h : k ≤ 65536 := by omega) : k ≤ R := h.trans b
theorem core_arithmetic_eq_lem_10570 (h : k ≤ R) : k + 1 ≤ tensorPower R := by nlinarith [sqrt_norm_sum_le_lem R]
theorem LinearRecurrenceNs128.mono {x : σ → ℂ} (l : R ≤ R') (h : LinearRecurrenceNs128 R x) : LinearRecurrenceNs128 R' x := fun i => polynomial_rings_le_lem_1476 (h i) l
theorem matrix_linear_iff_lem_164 [Fintype σ] {x : σ → ℂ} : IsArtinGaloisEqPred1018 ℂ R x ↔ LinearRecurrenceNs128 R x := ⟨fun h i => h (i, ()), fun h j => h j.1⟩
theorem matrix_eq_lem_1094 {K : Type} [CommRing K] [DecidableEq σ] (b : ContainsSpecialLinear R) (i : σ) : LinearRecurrenceNs128 R (Pi.single i 1 : σ → K) := fun j => by
  rw [Pi.single_apply]
  split_ifs
  exacts [Int.cast_one (R := K) ▸ polynomial_rings_le_of_abs_lem_8 (Int.ofNat_le.2 (polynomial_rings_eq_lem_4406 b (k := 1))) (polynomial_rings_eq_lem_4406 b), polynomial_rings_le_lem_102 (polynomial_rings_eq_lem_4406 b)]
theorem card_le_of_mvpoly_poly_lem_20 {β : Type} [MatrixLinearNs44 ℂ β] {S : β → Prop} (b : ContainsSpecialLinear R) (c : diff_deriv_eq_lem ℂ β ≤ R) (d : IsArtinGaloisEqPred1512 R S) (h : {x | S x}.Countable) {x : β} (s : S x) :
    IsArtinGaloisEqPred1018 ℂ (A 3 R) x :=
  PureShimuraBounds.K.MatrixLinearNs2644.artin_galois_ne_zero_of_mvpoly_poly_lem_36.1 Unit β (A 2 R) (b.trans (matrix_linear_le_lem_576 2 R)) (Nat.zero_le _) (c.trans (matrix_linear_le_lem_576 2 R)) () x (·.elim)
    ((PureShimuraBounds.PolynomialRingsNs1080.polynomial_rings_eq_lem_1386 Unit β R b (Nat.zero_le _) c (fun _ p => S p.2) (fun _ _ _ _ e => d _ _ _ _ (matrix_linear_prop_lem_2128 e)) () () x s).2 h).1
variable [Fintype σ]
theorem ideal_prime_card_le_lem (c : Fintype.card σ ≤ R) : diff_deriv_eq_lem ℂ (σ → ℂ) ≤ R := ((Fintype.card_prod σ Unit).trans (mul_one _)).trans_le c
theorem artin_galois_prop_of_mvpoly_poly_lem_436 (b : ContainsSpecialLinear R) (c : Fintype.card σ ≤ R) {𝓔 : Set (MvPolynomial σ ℂ)} {x : σ → ℂ} (p : ∀ P ∈ 𝓔, PolynomialRingsNs8 R P)
    (h : {y | ∀ P ∈ 𝓔, eval y P = 0}.Countable) (s : ∀ P ∈ 𝓔, eval x P = 0) : LinearRecurrenceNs128 (A 3 R) x :=
  matrix_linear_iff_lem_164.1 (card_le_of_mvpoly_poly_lem_20 (S := fun y => ∀ P ∈ 𝓔, eval y P = 0) b (ideal_prime_card_le_lem c) (fun _ y _ y' e u P m => by
    have k : ∀ y : σ → ℂ, ev (K := ℂ) y (rename (fun i => (i, ())) P) = eval y P := fun y =>
      eval_rename (fun i => (i, ())) (fun p : σ × Unit => y p.1) P
    have z : ∀ y : σ → ℂ, ev (K := ℂ) y (C 0) = 0 := fun y => eval_C 0
    have := e _ _ (artin_galois_prop_of_mvpoly_poly_lem_46 (f := fun i => (i, ())) (fun _ _ => congrArg Prod.fst) (p P m)) (mvpoly_poly_le_lem_318 (polynomial_rings_le_lem_102 (polynomial_rings_eq_lem_4406 b)))
    rw [k, k, z, z] at this
    exact this.1 (u P m)) h s)
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem norm_le_of_matrix_abs_lem_2 [DecidableEq σ] (b : ContainsSpecialLinear R) (c : Fintype.card σ ≤ R) {M : Matrix σ σ ℂ} {l : ℂ} {x : σ → ℂ} (m : CoreArithmeticNs3798 R M) (x0 : x ≠ 0) (e : M *ᵥ x = l • x) :
    PolynomialRingsNs410 (A 43 R) l := by
  have := PureShimuraBounds.K.MatrixLinearNs502.coreArithmeticDef_2880 PureShimuraBounds.PolynomialRingsNs1080.core_arithmetic_eq_lem_8224 b
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) (Fintype.card σ) 0 := ⟨c⟩
  have : LinearRecurrenceNs138 ℂ (coreArithmeticDef_2880 b) M 0 := ⟨fun y => m y.1 y.2.1⟩
  have d : IsArtinGaloisEqPred1512 (A 40 R) fun l : ℂ => ∃ x : σ → ℂ, ¬ x = 0 ∧ M *ᵥ x = l • x := polynomial_rings_mem_lem_620 (coreArithmeticDef_2880 b) 40
  exact core_arithmetic_le_lem_2860 3 40 R ▸ card_le_of_mvpoly_poly_lem_20 (β := ℂ) (S := fun l => ∃ x : σ → ℂ, ¬ x = 0 ∧ M *ᵥ x = l • x) (b.trans (matrix_linear_le_lem_576 40 R)) ((polynomial_rings_eq_lem_4406 b (k := 1)).trans (matrix_linear_le_lem_576 40 R)) d ((Module.End.finite_hasEigenvalue M.mulVecLin).countable.mono
    fun l ⟨x, a, e⟩ => Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 e, a⟩) ⟨x, x0, e⟩ ()
theorem IsSubmoduleMatrixMatrixIffPred (g : ContainsSpecialLinear R) (c : Fintype.card σ ≤ R) {M : Matrix τ σ ℂ} {b : τ → ℂ} (m : CoreArithmeticNs3798 R M) (v : LinearRecurrenceNs128 R b) (e : ∀ i, b i ∈ E ∧ ∀ j, M i j ∈ E)
    {x : σ → ℂ} (h : M *ᵥ x = b) : ∃ y, M *ᵥ y = b ∧ LinearRecurrenceNs128 (A 4 R) y ∧ (∀ j, y j ∈ E) ∧ ∀ j, x j = 0 → y j = 0 := by
  obtain ⟨y, ⟨core_arithmetic_le_lem_1694, y2⟩, mvpolyPolySumDef_62⟩ := (InvImage.wf Function.support (wellFounded_lt (α := Set σ))).has_min
    {y : σ → ℂ | M *ᵥ y = b ∧ ∀ j, x j = 0 → y j = 0} ⟨x, h, fun _ => id⟩
  have u : ∀ z, M *ᵥ z = b → (∀ j, y j = 0 → z j = 0) → z = y := fun z p q => funext fun i => by_contra fun n => by
    have w : ∀ j, y j = 0 → (y - (y i / (z i - y i)) • (z - y)) j = 0 := fun j a => by simp [a, q j a]
    refine mvpolyPolySumDef_62 _ ⟨by rw [mulVec_sub, mulVec_smul, mulVec_sub, p, core_arithmetic_le_lem_1694, sub_self, smul_zero, sub_zero], fun j a => w j (y2 j a)⟩
      ⟨fun j a z => a (w j z), fun s => s (fun a => n ((q i a).trans a.symm) : y i ≠ 0) ?_⟩
    simp [div_mul_cancel₀ _ (sub_ne_zero.2 n)]
  obtain ⟨φ, f⟩ := Module.Projective.exists_dual_eq_one E (one_ne_zero' ℂ)
  have k : ∀ a ∈ E, ∀ z, (φ (a * z) : ℂ) = a * φ z := fun a m z => congrArg Subtype.val (φ.map_smul ⟨a, m⟩ z)
  refine ⟨y, core_arithmetic_le_lem_1694, artin_galois_prop_of_mvpoly_poly_lem_436 (g.trans (matrix_linear_le_lem_576 1 R)) (c.trans (matrix_linear_le_lem_576 1 R)) (𝓔 := Set.range (fun i => ∑ o : Option σ, o.elim (C (-1) * C (b i)) fun j => C (M i j) * X j) ∪
    X '' {j | y j = 0}) ?_ ((Set.countable_singleton y).mono fun z a => u z (funext fun i => ?_) fun j p => ?_) ?_, fun j => ?_, y2⟩
  · rintro _ (⟨i, rfl⟩ | ⟨j, -, rfl⟩)
    · refine polynomial_rings_eq_lem_1320 (mvpoly_poly_card_le_lem_42 (R := tensorPower^[8] R) ?_ fun o _ => ?_) (mvpoly_poly_le_lem_174 g (k := 12))
      · rw [card_univ, Fintype.card_option]
        exact (core_arithmetic_eq_lem_10570 c).trans (polynomial_rings_le_lem_1484 (k := 1) (by omega) R)
      · cases o
        · exact polynomial_rings_eq_lem_1784 c (mvpoly_poly_le_lem_318 (by simpa using polynomial_rings_le_of_abs_lem_8 (K := ℂ) (c := -1) (by simpa using polynomial_rings_eq_lem_4406 g (k := 1)) (polynomial_rings_eq_lem_4406 g))) (mvpoly_poly_le_lem_318 (v i)) (polynomial_rings_eq_lem_4406 g)
        · exact polynomial_rings_eq_lem_1784 c (mvpoly_poly_le_lem_318 (m i _)) (mvpoly_poly_eq_lem_2430 (polynomial_rings_eq_lem_4406 g) _) (polynomial_rings_eq_lem_4406 g)
    · exact mvpoly_poly_eq_lem_2430 ((polynomial_rings_eq_lem_4406 g).trans (matrix_linear_le_lem_576 1 R)) j
  · exact Eq.symm (by simpa [neg_add_eq_zero, mulVec, dotProduct] using a _ (.inl ⟨i, rfl⟩))
  · simpa using a _ (.inr ⟨j, p, rfl⟩)
  · rintro _ (⟨i, rfl⟩ | ⟨j, p, rfl⟩)
    · simp [← core_arithmetic_le_lem_1694, mulVec, dotProduct]
    · simpa using p
  · rw [← u (fun j => φ (y j)) (funext fun i => ?_) fun j a => by simp [a]]
    · exact (φ _).2
    have := k _ (e i).1 1
    rw [mul_one, f, OneMemClass.coe_one, mul_one] at this
    rw [← this, ← core_arithmetic_le_lem_1694]
    simp only [mulVec, dotProduct, map_sum, AddSubmonoidClass.coe_finset_sum, k _ ((e i).2 _)]
theorem mvpoly_poly_abs_eq_lem_20 (h : ∀ R, A 9 R ≤ F R) {M : Matrix τ σ ℂ} {b : τ → ℂ} (g : ContainsSpecialLinear R) (c : Fintype.card σ ≤ R) (m : CoreArithmeticNs3798 R M) (v : LinearRecurrenceNs128 R b) :
    ((∀ i, b i ∈ E ∧ ∀ j, M i j ∈ E) → (∀ x, M *ᵥ x = 0 → x ∈ Submodule.span ℂ {y | M *ᵥ y = 0 ∧ LinearRecurrenceNs128 (F R) y ∧ ∀ j, y j ∈ E}) ∧
      ∀ x, M *ᵥ x = b → ∃ y, M *ᵥ y = b ∧ LinearRecurrenceNs128 (F R) y ∧ ∀ j, y j ∈ E) ∧
    ∀ x : σ → ℚ, M *ᵥ (fun j => (x j : ℂ)) = b → ∃ y : σ → ℚ, M *ᵥ (fun j => (y j : ℂ)) = b ∧ LinearRecurrenceNs128 (F R) y := by
  classical
  have l : A 4 R ≤ F R := (mono_eq_lem_126 (by omega) R).trans (h R)
  refine ⟨fun e => ⟨fun x => ?_, fun x a => (IsSubmoduleMatrixMatrixIffPred g c m v e a).imp fun y p => ⟨p.1, p.2.1.mono l, p.2.2.1⟩⟩, fun x a => ?_⟩
  · refine (InvImage.wf (fun x : σ → ℂ => Function.support x) (wellFounded_lt (α := Set σ))).induction (C := fun x => M *ᵥ x = 0 → x ∈ _) x
      fun x ih a => ?_
    rcases eq_or_ne x 0 with rfl | n
    · exact zero_mem _
    obtain ⟨i, n⟩ := Function.ne_iff.1 n
    obtain ⟨y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172, IsWittSubspaceLtPred50⟩ := IsSubmoduleMatrixMatrixIffPred (E := E) (M := of fun o : Option τ => o.elim (Pi.single i 1) M) (b := Pi.single none 1) (x := (x i)⁻¹ • x) g c
      (fun o => o.rec (matrix_eq_lem_1094 g i) m) (matrix_eq_lem_1094 g _) (fun o => ⟨by rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _],
        o.rec (fun j => by change (Pi.single i 1 : σ → ℂ) j ∈ E; rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]) fun k => (e k).2⟩)
      (funext fun o => o.rec ((single_one_dotProduct i _).trans (inv_mul_cancel₀ n)) fun k =>
        (congrFun (mulVec_smul M _ x) k).trans (by simp [a]))
    have sumDef_200 : M *ᵥ y = 0 := funext fun k => (congrFun core_arithmetic_le_lem_1694 (some k)).trans (by simp)
    have yi : y i = 1 := (single_one_dotProduct i y).symm.trans (congrFun core_arithmetic_le_lem_1694 none)
    rw [← sub_add_cancel x (x i • y)]
    exact add_mem (ih _ ⟨fun j p z => p (by simp [z, IsWittSubspaceLtPred50 j (by simp [z])]), fun s => s n (by simp [yi])⟩ (by
      rw [mulVec_sub, mulVec_smul, a, sumDef_200, smul_zero, sub_zero])) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨sumDef_200, y2.mono l, h_val_hyp_172⟩))
  · have g1 := g.trans (matrix_linear_exists_lem_1464 R)
    obtain ⟨z, ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩, matrix_linear_mem_lem_616⟩ := (PureShimuraBounds.K.ArtinGaloisNs2210.artin_galois_le_lem_2286 PureShimuraBounds.K.MatrixLinearNs2644.norm_le_lem_130 (Option σ) (tensorPower R) (Set.range fun i o => o.elim (b i) (M i)) g1 (Fintype.card_option.trans_le (core_arithmetic_eq_lem_10570 c)) (by
        rintro _ ⟨i, rfl⟩; exact matrix_linear_iff_lem_164.2 fun o => polynomial_rings_le_lem_1476 (o.rec (v i) (m i)) (matrix_linear_exists_lem_1464 R))).2 (X none) (by simpa using polynomial_rings_eq_lem_4406 g1)
      ⟨fun o => o.elim (-1) x, by rintro _ ⟨i, rfl⟩; simp [dotProduct, ← a, mulVec], by simp⟩
    rw [eval_X] at matrix_linear_mem_lem_616
    have g2 := g1.trans (matrix_linear_le_lem_576 1 _)
    have s : ∀ o (ε : ℤ), |ε| = 1 → PolynomialRingsNs410 (A 1 (tensorPower R)) (ε * z o) := fun o ε e => by
      rw [← Rat.coe_int_num_of_den_eq_one (matrix_linear_ne_zero_lem_38 o).1, ← Int.cast_mul]
      refine polynomial_rings_le_of_abs_lem_8 ?_ (polynomial_rings_eq_lem_4406 g2)
      have := (matrix_linear_ne_zero_lem_38 o).2
      rw [← Rat.coe_int_num_of_den_eq_one (matrix_linear_ne_zero_lem_38 o).1] at this
      rw [abs_mul, e, one_mul]
      exact_mod_cast this
    refine ⟨fun j => (-1 : ℤ) * z (some j) * ((1 : ℤ) * z none)⁻¹, funext fun i => ?_, fun j => polynomial_rings_le_lem_1476 (card_sum_le_lem_134 (s _ _ rfl) (poly_coeff_nat_deg_ne_zero_lem (s _ _ rfl)) (polynomial_rings_eq_lem_4406 g2))
      ((mvpoly_poly_le_lem_174 g2).trans (le_trans ((ack_mono_right 6).iterate 2 (mvpoly_poly_le_lem_174 g (k := 1))) ((mono_eq_lem_126 (k := 3) (by omega) R).trans (h R))))⟩
    have := matrix_linear_mem_lem_1776 _ ⟨i, rfl⟩
    simp only [dotProduct, Fintype.sum_option, Option.elim, add_eq_zero_iff_eq_neg] at this
    simp only [mulVec, dotProduct]
    push_cast
    simp only [← mul_assoc, ← sum_mul, one_mul, mul_neg, mul_one, neg_mul, sum_neg_distrib]
    rw [← neg_mul, ← this, mul_inv_cancel_right₀ matrix_linear_mem_lem_616]
end PureShimuraBounds.MatrixLinearNs1292.CoreArithmeticNs98
