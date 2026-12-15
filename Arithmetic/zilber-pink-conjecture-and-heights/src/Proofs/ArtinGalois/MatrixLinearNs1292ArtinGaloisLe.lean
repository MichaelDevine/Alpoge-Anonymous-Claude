import Proofs.MatrixLinear.MatrixLinearNs1292ArtinGaloisNs3068
import Proofs.CoreArithmetic.CoreArithmeticNs186CoreArithmeticLe
import Proofs.MatrixLinear.PolynomialRingsNs274MatrixLinearLe

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs1292
open PureShimura Matrix Finset MvPolynomial PureShimuraBounds.PolynomialRingsNs274
open PureShimura.Top (CoreArithmeticNs2402)
open PureShimuraBounds.K.CoreArithmeticNs186 (norm_le_lem_130 artin_galois_ne_zero_of_mvpoly_poly_lem_36 polynomial_rings_eq_lem_1386 core_arithmetic_eq_lem_8224 core_arithmetic_eq_lem_4304)
variable {F G : Sc} {R R' k n : ℕ} {σ τ υ ι K K' : Type} {L : MatrixMatrixSumStruct n} {D : PolynomialRingsNs280} {E : CoreArithmeticNs2402}

theorem artin_galois_le_lem_1810 (g : PolynomialRingsNs712 F) (R : ℕ) (h : k ≤ 9 := by omega) : A k R ≤ F R := (mono_eq_lem_126 h R).trans (g.le R)
theorem witt_subspace_le_of_fin_place_ideal_lem_2 (g : PolynomialRingsNs712 F) (R : ℕ) : R ≤ F R := artin_galois_le_lem_1810 g R (k := 0)
theorem abs_lt_lem_418 (g : PolynomialRingsNs712 F) (b : ContainsSpecialLinear R) : ContainsSpecialLinear (F R) := b.trans (witt_subspace_le_of_fin_place_ideal_lem_2 g R)
theorem artin_galois_le_lem_2222 (g : PolynomialRingsNs712 F) (b : ContainsSpecialLinear R) (h : k ≤ 16384 := by omega) : tensorPower^[k] R ≤ F R := (mvpoly_poly_le_lem_174 b h).trans (artin_galois_le_lem_1810 g R)
theorem up (g : PolynomialRingsNs712 F) (R j k : ℕ) (h : j ≤ k := by omega) : F^[j] R ≤ F^[k] R := Function.monotone_iterate_of_id_le (witt_subspace_le_of_fin_place_ideal_lem_2 g) h R
theorem artin_galois_le_lem_900 (g : PolynomialRingsNs712 F) (b : ContainsSpecialLinear R) (k : ℕ) : ContainsSpecialLinear (F^[k] R) := b.trans (up g R 0 k)
theorem ArtinGaloisNs3068.mvpoly_poly_tot_deg_ne_zero_lem (h : ArtinGaloisNs3068 F G) (R k : ℕ) (l : k ≤ 99 := by omega) : F^[k] R ≤ G R := (up h.1 R k 99).trans (h.2 R)
theorem ArtinGaloisNs3068.artin_galois_le_lem_2288 (h : ArtinGaloisNs3068 F G) (R : ℕ) : A 9 R ≤ G R := (h.1.le R).trans (h.mvpoly_poly_tot_deg_ne_zero_lem R 1)
theorem polynomial_rings_eq_lem_4406 (b : ContainsSpecialLinear R) (h : k ≤ 65536 := by omega) : k ≤ R := h.trans b

section
variable (l : R ≤ R')
include l
theorem LinearRecurrenceNs128.mono [CommRing K] {x : σ → K} (h : LinearRecurrenceNs128 R x) : LinearRecurrenceNs128 R' x := fun i => polynomial_rings_le_lem_1476 (h i) l
theorem CoreArithmeticNs3798.mono [CommRing K] {M : Matrix σ τ K} (h : CoreArithmeticNs3798 R M) : CoreArithmeticNs3798 R' M := fun i j => polynomial_rings_le_lem_1476 (h i j) l
theorem PolynomialRingsNs1906.mono (h : PolynomialRingsNs1906 R L) : PolynomialRingsNs1906 R' L := ⟨h.1.trans l, h.2.1.trans l, fun i j k => (h.2.2 i j k).trans (Int.ofNat_le.2 l)⟩
theorem artin_galois_eq_lem_10188 (h : ArtinGaloisNs818 D R) : ArtinGaloisNs818 D R' := ⟨h.1.trans l, (PolynomialRingsNs1906.mono l ⟨h.1, h.2.1⟩).2, fun j => polynomial_rings_le_lem_1476 (h.2.2 j) l⟩
theorem WittSubspaceNs628.mono {U : MatrixLinearNs1520 n} (h : WittSubspaceNs628 R U) : WittSubspaceNs628 R' U := le_trans h (Submodule.span_mono fun _ a => ⟨a.1, a.2.mono l⟩)
theorem PolynomialRingsNs90.mono (h : PolynomialRingsNs90 R E) : PolynomialRingsNs90 R' E := le_trans h (IntermediateField.adjoin.mono _ _ _ fun _ a => ⟨a.1, polynomial_rings_le_lem_1476 a.2 l⟩)
theorem IsMultiplicativeSpectrumPoint.mono {J r U} {A : MatrixLinearNs942 r} {P : Lie.MatrixLinearNs946 L J E A U} (h : IsMultiplicativeSpectrumPoint R P) : IsMultiplicativeSpectrumPoint R' P := ⟨h.1.mono l, fun i => (h.2 i).imp (.mono l) (.mono l)⟩
theorem ArtinGaloisNs708.mono {P} (h : ArtinGaloisNs708 R D E P) : ArtinGaloisNs708 R' D E P := ⟨artin_galois_eq_lem_10188 l h.1, h.2.1.mono l, h.2.2.imp fun _ a => ⟨a.1, fun j => (a.2 j).mono l⟩⟩
theorem ArtinGaloisNs1640.mono {U} (h : ArtinGaloisNs1640 R D U) : ArtinGaloisNs1640 R' D U :=
  ⟨h.1.mono l, h.2.1, h.2.2.imp fun _ a => ⟨a.1.mono l, a.2.imp fun _ c => ⟨c.1.trans l, c.2⟩⟩⟩
theorem ArtinGaloisNs1596.mono (h : ArtinGaloisNs1596 R D) : ArtinGaloisNs1596 R' D :=
  let ⟨s, J, j, E, r, A, P, a, b, c, d, e⟩ := h; ⟨artin_galois_eq_lem_10188 l s, J, j, E, r, A, P, a, b, c, d, e.mono l⟩
theorem ArtinGaloisNs1806.mono {c 𝔱} (h : ArtinGaloisNs1806 R D c 𝔱) : ArtinGaloisNs1806 R' D c 𝔱 := ⟨artin_galois_eq_lem_10188 l h.1, h.2.1, h.2.2.1.mono l, h.2.2.2.mono l⟩
theorem ArtinGaloisNs3176.mono {y t} (h : ArtinGaloisNs3176 R D y t) : ArtinGaloisNs3176 R' D y t := ⟨h.1, h.2.1.mono l, h.2.2.1.mono l, fun i => CoreArithmeticNs3798.mono l (h.2.2.2 i)⟩
theorem ArtinGaloisNs1778.mono {t H φ c} (h : ArtinGaloisNs1778 R D t H φ c) : ArtinGaloisNs1778 R' D t H φ c := ⟨h.1, artin_galois_eq_lem_10188 l h.2.1, CoreArithmeticNs3798.mono l h.2.2.1, h.2.2.2.mono l⟩
variable {m : ℕ} {ρ : Fin D.n → CoreArithmeticNs1920 m ℚ} {ψ a : CoreArithmeticNs1920 m ℚ} {y : IsPolynomialRingsEqPred490 D.n ℝ}
theorem ArtinGaloisNs2990.mono {φ : Matrix (Fin D.n) (Fin k) ℚ} {e} (h : ArtinGaloisNs2990 R ρ ψ a y φ e) : ArtinGaloisNs2990 R' ρ ψ a y φ e :=
  ⟨h.1, CoreArithmeticNs3798.mono l h.2.1, h.2.2.imp fun _ a => ⟨fun i j => polynomial_rings_eq_lem_1320 (a.1 i j) l, a.2⟩⟩
theorem ArtinGaloisNs1400.mono {z t e} (h : ArtinGaloisNs1400 R ρ ψ a y z t e) : ArtinGaloisNs1400 R' ρ ψ a y z t e :=
  let ⟨s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180, witt_subspace_le_lem_560, core_arithmetic_eq_lem_5898⟩ := h.sz
  ⟨⟨h.matrix_linear_eq_lem_14106.1, h.matrix_linear_eq_lem_14106.2.mono l⟩, ⟨s1.trans l, fun i => CoreArithmeticNs3798.mono l (s2 i), CoreArithmeticNs3798.mono l witt_subspace_eq_lem_2272, CoreArithmeticNs3798.mono l witt_subspace_eq_lem_3180, witt_subspace_le_lem_560.mono l, fun i => CoreArithmeticNs3798.mono l (core_arithmetic_eq_lem_5898 i)⟩, fun i =>
    let ⟨H, φ, c, y', t', p, q, u⟩ := h.sub i
    ⟨H, φ, c, y', t', p.mono l, q.mono l, fun j => let ⟨H', φ', c', e', p, q, v, w⟩ := u j; ⟨H', φ', c', e', p.mono l, q, v, w.mono l⟩⟩⟩
theorem ArtinGaloisNs842.mono {t} (h : ArtinGaloisNs842 R D y t) : ArtinGaloisNs842 R' D y t := let ⟨m, ρ, ψ, a, z, e, d⟩ := h; ⟨m, ρ, ψ, a, z, e, d.mono l⟩
theorem ArtinGaloisNs72.mono (h : ArtinGaloisNs72 R D) : ArtinGaloisNs72 R' D := let ⟨y, t, c⟩ := h; ⟨y, t, c.mono l⟩
theorem PolynomialRingsNs1156.mono [Fintype ι] {J} {ρ : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] MatrixLinearNs1342.CombinatoricsGraphNs978 ι} (h : PolynomialRingsNs1156 R E D J ρ) : PolynomialRingsNs1156 R' E D J ρ :=
  ⟨artin_galois_eq_lem_10188 l h.1, h.2.1.mono l, h.2.2.1.mono l, h.2.2.2.1.trans l, fun k => (h.2.2.2.2 k).mono l⟩
end
theorem artin_galois_iff_lem_370 : ArtinGaloisNs818 D R ↔ PolynomialRingsNs1906 R D.L ∧ LinearRecurrenceNs128 R D.y₀ := ⟨fun h => ⟨⟨h.1, h.2.1⟩, matrix_linear_iff_lem_164.1 h.2.2⟩, fun h => ⟨h.1.1, h.1.2, matrix_linear_iff_lem_164.2 h.2⟩⟩
theorem ArtinGaloisNs1640.core_arithmetic_eq_lem_15082 {U} (h : ArtinGaloisNs1640 R D U) : Top.ArtinGaloisNs1640 D U := let ⟨_, f, E, ⟨_, _, p, a, _⟩, r, _, c⟩ := h; ⟨f, E, p, a, r, c⟩
theorem ArtinGaloisNs1596.core_arithmetic_eq_lem_15082 (h : ArtinGaloisNs1596 R D) : CoreArithmeticNs3740.ArtinGaloisNs1596 D := let ⟨_, J, j, E, r, A, P, a, b, c, d, _⟩ := h; ⟨J, j, E, r, A, P, a, b, c, d⟩
theorem ArtinGaloisNs842.core_arithmetic_eq_lem_15082 {y t} (h : ArtinGaloisNs842 R D y t) : CoreArithmeticNs3740.ArtinGaloisNs842 D y t := let ⟨m, ρ, ψ, a, z, e, d⟩ := h; ⟨m, ρ, ψ, a, z, e, d.matrix_linear_eq_lem_14106.1⟩
theorem ArtinGaloisNs72.core_arithmetic_eq_lem_15082 (h : ArtinGaloisNs72 R D) : CoreArithmeticNs3740.ArtinGaloisNs72 D := let ⟨y, t, c⟩ := h; ⟨y, t, c.core_arithmetic_eq_lem_15082⟩

section
variable [CommRing K] [CommRing K'] {x y : K}
theorem coeff_ne_zero_lem_18 (f : K →+* K') (h : PolynomialRingsNs410 R x) : PolynomialRingsNs410 R (f x) := h.imp fun P p => ⟨p.1, p.2.1, p.2.2.1,
  (Polynomial.aeval_algHom_apply f.toIntAlgHom x P).trans ((congrArg _ p.2.2.2).trans (map_zero _))⟩
theorem polynomial_rings_eq_of_coeff_lem_18 (f : K →+* K') (i : Function.Injective f) (h : PolynomialRingsNs410 R (f x)) : PolynomialRingsNs410 R x := h.imp fun P p => ⟨p.1, p.2.1, p.2.2.1,
  i (((Polynomial.aeval_algHom_apply f.toIntAlgHom x P).symm.trans p.2.2.2).trans (map_zero f).symm)⟩
theorem mvpoly_poly_iff_lem_86 (b : ContainsSpecialLinear R) : PolynomialRingsNs410 R (1 : K) := Int.cast_one (R := K) ▸ polynomial_rings_le_of_abs_lem_8 (Int.ofNat_le.2 (polynomial_rings_eq_lem_4406 b (k := 1))) (polynomial_rings_eq_lem_4406 b)
theorem abs_le_lem_750 {c : ℤ} (h : PolynomialRingsNs410 R c) : |c| ≤ R := by
  simpa using ((norm_le_lem_130 R c (coeff_ne_zero_lem_18 (Int.castRingHom ℂ) h)).2.2.2.2.2.2 c (by simp)).2
theorem matrix_eq_lem_1094 [DecidableEq σ] (b : ContainsSpecialLinear R) (i : σ) : LinearRecurrenceNs128 R (Pi.single i 1 : σ → K) := fun j => by
  rw [Pi.single_apply]; split_ifs; exacts [mvpoly_poly_iff_lem_86 b, polynomial_rings_le_lem_102 (polynomial_rings_eq_lem_4406 b)]
theorem CoreArithmeticNs3798.map (f : K →+* K') {M : Matrix σ τ K} (h : CoreArithmeticNs3798 R M) : CoreArithmeticNs3798 R (M.map f) := fun i j => coeff_ne_zero_lem_18 f (h i j)
variable (g : PolynomialRingsNs712 F) (b : ContainsSpecialLinear R)
include g b
theorem artin_galois_eq_lem_3438 (h : PolynomialRingsNs410 R x) (h' : PolynomialRingsNs410 R y) : PolynomialRingsNs410 (F R) (x + y) := polynomial_rings_le_lem_1476 (polynomial_rings_le_lem_932 h h' (polynomial_rings_eq_lem_4406 b)) (artin_galois_le_lem_2222 g b)
theorem artin_galois_eq_lem_796 (h : PolynomialRingsNs410 R x) (h' : PolynomialRingsNs410 R y) : PolynomialRingsNs410 (F R) (x * y) := polynomial_rings_le_lem_1476 (card_sum_le_lem_134 h h' (polynomial_rings_eq_lem_4406 b)) (artin_galois_le_lem_2222 g b)
theorem artin_galois_eq_lem_6822 (h : PolynomialRingsNs410 R x) (h' : PolynomialRingsNs410 R y) : PolynomialRingsNs410 (F R) (x - y) := by
  have := polynomial_rings_le_lem_932 (polynomial_rings_le_lem_1476 h (polynomial_rings_le_lem_384 4 R)) (card_sum_le_lem_134 (polynomial_rings_le_of_abs_lem_8 (c := -1) (by simpa using polynomial_rings_eq_lem_4406 b (k := 1)) (polynomial_rings_eq_lem_4406 b)) h' (polynomial_rings_eq_lem_4406 b)) ((polynomial_rings_eq_lem_4406 b).trans (polynomial_rings_le_lem_384 4 R))
  rw [Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg] at this
  exact polynomial_rings_le_lem_1476 this (artin_galois_le_lem_2222 g b (k := 8))
theorem sum_le_lem_114 (h : PolynomialRingsNs410 R x) : PolynomialRingsNs410 (F R) (-x) := zero_sub x ▸ artin_galois_eq_lem_6822 g b (polynomial_rings_le_lem_102 (polynomial_rings_eq_lem_4406 b)) h
theorem sum_prod_le_lem_16 {s : Finset ι} {f : ι → K} (c : #s ≤ R) (h : ∀ a ∈ s, PolynomialRingsNs410 R (f a)) : PolynomialRingsNs410 (F R) (∑ a ∈ s, f a) := polynomial_rings_le_lem_1476 (card_sum_prod_le_lem_10 c h) (artin_galois_le_lem_2222 g b)
theorem sum_prod_le_lem_38 {s : Finset ι} {f : ι → K} (c : #s ≤ R) (h : ∀ a ∈ s, PolynomialRingsNs410 R (f a)) : PolynomialRingsNs410 (F R) (∏ a ∈ s, f a) := polynomial_rings_le_lem_1476 (prod_le_of_card_lem_2 c h) (artin_galois_le_lem_2222 g b)
theorem sum_mem_lem_512 {s : Finset ι} {u v : ι → K} (c : #s ≤ R) (h : LinearRecurrenceNs128 R u) (h' : LinearRecurrenceNs128 R v) : PolynomialRingsNs410 (F R) (∑ a ∈ s, u a * v a) :=
  polynomial_rings_le_lem_1476 (card_sum_prod_le_lem_10 (c.trans (polynomial_rings_le_lem_384 4 R)) fun a _ => card_sum_le_lem_134 (h a) (h' a) (polynomial_rings_eq_lem_4406 b)) (artin_galois_le_lem_2222 g b (k := 8))
theorem matrix_sum_le_lem_4 {s : Finset ι} {f : ι → σ → K} (c : #s ≤ R) (h : ∀ a ∈ s, LinearRecurrenceNs128 R (f a)) : LinearRecurrenceNs128 (F R) (∑ a ∈ s, f a) := fun i =>
  (Finset.sum_apply i s f).symm ▸ sum_prod_le_lem_16 g b c fun a m => h a m i
theorem matrix_card_sum_le_lem {s : Finset ι} {f : ι → Matrix σ τ K} (c : #s ≤ R) (h : ∀ a ∈ s, CoreArithmeticNs3798 R (f a)) : CoreArithmeticNs3798 (F R) (∑ a ∈ s, f a) := fun i j =>
  (Matrix.sum_apply i j s f).symm ▸ sum_prod_le_lem_16 g b c fun a m => h a m i j
theorem matrix_card_le_lem_38 [Fintype τ] (c : Fintype.card τ ≤ R) {M : Matrix σ τ K} {v : τ → K} (h : CoreArithmeticNs3798 R M) (h' : LinearRecurrenceNs128 R v) : LinearRecurrenceNs128 (F R) (M *ᵥ v) :=
  fun i => sum_mem_lem_512 g b c (h i) h'
theorem coeff_exists_lem_14 [Fintype τ] (c : Fintype.card τ ≤ R) {M : Matrix σ τ K} {N : Matrix τ υ K} (h : CoreArithmeticNs3798 R M) (h' : CoreArithmeticNs3798 R N) : CoreArithmeticNs3798 (F R) (M * N) :=
  fun i j => sum_mem_lem_512 g b c (h i) (h' · j)
theorem det_eq_lem_136 [Fintype τ] [DecidableEq τ] (c : Fintype.card τ ≤ R) {M : Matrix τ τ K} (h : CoreArithmeticNs3798 R M) : PolynomialRingsNs410 (F R) M.det := by
  rw [det_apply']
  refine polynomial_rings_le_lem_1476 (card_sum_prod_le_lem_10 (R := tensorPower^[8] R) ?_ fun p _ => card_sum_le_lem_134 (polynomial_rings_le_of_abs_lem_8 ?_ ((polynomial_rings_eq_lem_4406 b).trans (polynomial_rings_le_lem_384 4 R))) (prod_le_of_card_lem_2 c fun i _ => h _ i)
    ((polynomial_rings_eq_lem_4406 b).trans (polynomial_rings_le_lem_384 4 R))) (artin_galois_le_lem_2222 g b (k := 12))
  · rw [card_univ, Fintype.card_perm]
    exact ((Nat.factorial_le c).trans (polynomial_rings_le_lem_838 R)).trans (polynomial_rings_le_lem_1484 (k := 1) (by omega) R)
  · rw [Int.isUnit_iff_abs_eq.1 (Units.isUnit _)]
    exact Int.ofNat_le.2 ((polynomial_rings_eq_lem_4406 b (k := 1)).trans (polynomial_rings_le_lem_384 4 R))
theorem artin_galois_le_lem_140 (h : k ≤ R) : 3 ^ k ≤ F R := (artin_galois_le_of_nat_deg_lem ((polynomial_rings_eq_lem_4406 b).trans (Nat.le_add_right _ _)) (h.trans (Nat.le_add_right _ _))).trans (artin_galois_le_lem_2222 g b (k := 1))
theorem card_abs_eq_zero_lem_10 (h : k ≤ R) (h' : n ≤ R) : k + n ≤ F R := le_trans (show _ ≤ tensorPower R by nlinarith [sqrt_norm_sum_le_lem R]) (artin_galois_le_lem_2222 g b (k := 1))
omit b
theorem matrix_eq_lem_2300 (s : PolynomialRingsNs1906 R L) {v : IsPolynomialRingsEqPred490 n K} (h : LinearRecurrenceNs128 R v) : CoreArithmeticNs3798 (F R) (ad L K v) := fun i j => by
  rw [ad, Matrix.sum_apply]
  exact sum_mem_lem_512 g s.1 ((card_fin n).trans_le s.2.1) h fun a => polynomial_rings_le_of_abs_lem_8 (s.2.2 a i j) (polynomial_rings_eq_lem_4406 s.1)
theorem card_eq_lem_36 (s : PolynomialRingsNs1906 R L) {v w : IsPolynomialRingsEqPred490 n K} (h : LinearRecurrenceNs128 R v) (h' : LinearRecurrenceNs128 R w) : LinearRecurrenceNs128 (F (F R)) (ad L K v *ᵥ w) :=
  matrix_card_le_lem_38 g (abs_lt_lem_418 g s.1) (((Fintype.card_fin n).trans_le s.2.1).trans (witt_subspace_le_of_fin_place_ideal_lem_2 g R)) (matrix_eq_lem_2300 g s h) (h'.mono (witt_subspace_le_of_fin_place_ideal_lem_2 g R))
theorem artin_galois_eq_lem_1396 (s : PolynomialRingsNs1906 R L) : CoreArithmeticNs3798 (F^[3] R) (matrix_linear_mem_lem_2370 L K) := fun i j => by
  have c := fun k => ((Fintype.card_fin n).trans_le s.2.1).trans (up g R 0 k)
  have := PureShimura.L.matrix_linear_eq_lem_12614 (L := L) (R := K) (Pi.single i 1) (Pi.single j 1)
  rw [single_one_dotProduct, mulVec_single_one] at this
  exact (show matrix_linear_mem_lem_2370 L K i j = _ from this) ▸ sum_prod_le_lem_16 g (artin_galois_le_lem_900 g s.1 2) (c 2) fun a _ =>
    coeff_exists_lem_14 g (abs_lt_lem_418 g s.1) (c 1) (matrix_eq_lem_2300 g s (matrix_eq_lem_1094 s.1 i)) (matrix_eq_lem_2300 g s (matrix_eq_lem_1094 s.1 j)) a a
end
theorem submodule_eq_of_matrix_lem_16 {m : ℕ} {φ : Matrix (Fin n) (Fin m) ℚ} (h : MatrixLinearNs1734 R φ) : WittSubspaceNs628 R (LinearMap.range φ.mulVecLin) :=
  (range_mulVecLin φ).le.trans (Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨⟨Pi.single j 1, mulVec_single_one φ j⟩, (h · j)⟩))

end PureShimuraBounds.MatrixLinearNs1292
