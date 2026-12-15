import Proofs.CoreArithmetic.CoreArithmeticNs50CoreArithmeticStruct452

namespace Arithmetic2.CoreArithmeticNs50.MatrixLinearNs706
open ArtinGaloisNs1868.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem artin_galois_le_lem_1586 {R : Subring K} {φ x : L} (h : x ∈ gen R {φ}) : x ∈ tendsto_eq_lem_112 R φ :=
  isIntegral_algebraMap (R := gen R {φ}) (x := ⟨x, h⟩)

theorem core_arithmetic_mem_lem_386 {R : Subring K} {φ : L} {a : K} (h : a ∈ R) : algebraMap K L a ∈ tendsto_eq_lem_112 R φ :=
  artin_galois_le_lem_1586 (core_arithmetic_iff_lem_466 h)

theorem val_exists_lem_14 {R R' : Subring K} (h : R ≤ R') {φ : L} : tendsto_eq_lem_112 R φ ≤ tendsto_eq_lem_112 R' φ := fun _ hx =>
  core_arithmetic_iff_lem_894.2 <| IsIntegral.map_of_comp_eq (T := gen R' {φ}) (Subring.inclusion (matrix_linear_eq_lem_1564 h subset_rfl))
    (RingHom.id L) rfl (core_arithmetic_iff_lem_894.1 hx)

theorem artin_galois_le_lem_1992 {W : ValuationSubring K} {U : ValuationSubring L} (h : WittSubspaceWeightNs2 W U) {φ x : L} (hφ : φ ∈ U)
    (hx : x ∈ tendsto_eq_lem_112 W.toSubring φ) : x ∈ U := by
  have le : gen W.toSubring {φ} ≤ U.toSubring := ideal_eventually_lem.2 ⟨fun a ha => (h a).2 ha, Set.singleton_subset_iff.2 hφ⟩
  have : IsIntegral U x := IsIntegral.map_of_comp_eq (T := U) (Subring.inclusion le) (RingHom.id L) rfl (core_arithmetic_iff_lem_894.1 hx)
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := U) (K := L)).1 this
  exact y.2

theorem artin_galois_mem_of_mvpoly_poly_lem_90 {R : Subring K} {C : Subring L} (h : ∀ a ∈ R, algebraMap K L a ∈ C) {φ : L} (hφ : φ ∈ C) {p : K[X]}
    (hp : ∀ n, p.coeff n ∈ R) : aeval φ p ∈ C := by
  rw [aeval_eq_sum_range]
  exact sum_mem fun n _ => by rw [Algebra.smul_def]; exact mul_mem (h _ (hp n)) (pow_mem hφ n)

theorem artin_galois_mem_lem_720 {R : Subring K} {C : Subring L} (h : ∀ a ∈ R, algebraMap K L a ∈ C) {φ z : L} (hφ : φ ∈ C) (hz : z ∈ C)
    {p : K[X][Y]} (hp : ∀ i j, (p.coeff i).coeff j ∈ R) : aevalAeval φ z p ∈ C := by
  rw [p.as_sum_range_C_mul_X_pow, map_sum]
  refine sum_mem fun n _ => ?_
  rw [map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
  exact mul_mem (artin_galois_mem_of_mvpoly_poly_lem_90 h hφ (hp n)) (pow_mem hz n)

theorem poly_deriv_supp_eq_lem_6 (G : K[X][Y]) (n : ℕ) : (mvpoly_poly_tot_deg_le_lem G).coeff n = derivative (G.coeff n) := by
  rw [mvpoly_poly_tot_deg_le_lem, sum_def, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.1 h, map_zero]

theorem deriv_coeff_mem_lem {R : Subring K} {p : K[X][Y]} (hp : ∀ i j, (p.coeff i).coeff j ∈ R) (i j : ℕ) :
    ((mvpoly_poly_tot_deg_le_lem p).coeff i).coeff j ∈ R := by
  rw [poly_deriv_supp_eq_lem_6, coeff_derivative]
  exact mul_mem (hp _ _) (add_mem (natCast_mem _ _) (one_mem _))

theorem deriv_mem_lem_50 {R : Subring K} {p : K[X][Y]} (hp : ∀ i j, (p.coeff i).coeff j ∈ R) (i j : ℕ) :
    ((derivative p).coeff i).coeff j ∈ R := by
  rw [coeff_derivative, ← Nat.cast_succ, coeff_mul_natCast]
  exact mul_mem (hp _ _) (natCast_mem _ _)

theorem deriv_coeff_eq_lem_50 (G : K[X][Y]) : derivative (mvpoly_poly_tot_deg_le_lem G) = mvpoly_poly_tot_deg_le_lem (derivative G) := by
  ext1 n
  rw [coeff_derivative, poly_deriv_supp_eq_lem_6, poly_deriv_supp_eq_lem_6, coeff_derivative, derivative_mul]
  simp

theorem log_card_sum_le_lem (d : Derivation K L L) (φ z : L) (G : K[X][Y]) :
    d (aevalAeval φ z G) = aevalAeval φ z (mvpoly_poly_tot_deg_le_lem G) * d φ + aevalAeval φ z (derivative G) * d z := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq =>
    have : mvpoly_poly_tot_deg_le_lem (p + q) = mvpoly_poly_tot_deg_le_lem p + mvpoly_poly_tot_deg_le_lem q := by ext1 n; simp [poly_deriv_supp_eq_lem_6]
    simp only [this, map_add, hp, hq]; ring
  | monomial n a =>
    have : mvpoly_poly_tot_deg_le_lem (monomial n a) = monomial n (derivative a) := by
      ext1 i; rw [poly_deriv_supp_eq_lem_6, coeff_monomial, coeff_monomial]; split_ifs <;> simp
    rw [this, derivative_monomial]
    simp only [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y, map_natCast,
      Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_aeval, smul_eq_mul, nsmul_eq_mul]
    ring

theorem artin_galois_mem_lem_1074 (U : ValuationSubring L) {A B a b c s t μ : L} (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (hs : s ∈ U)
    (ht : t ∈ U) (h0 : a * c - b ^ 2 ≠ 0) (hH : (a * c - b ^ 2)⁻¹ ∈ U) (hB : B ≠ 0)
    (h1 : μ * (a * B - b * A) = s * A) (h2 : μ * (b * B - c * A) = t * B) : μ ∈ U := by
  by_cases h : A / B ∈ U
  · have : μ = (a * c - b ^ 2)⁻¹ * (c * s * (A / B) - b * t) := by
      field_simp
      linear_combination c * h1 - b * h2
    exact this ▸ mul_mem hH (sub_mem (mul_mem (mul_mem hc hs) h) (mul_mem hb ht))
  · have h' := (U.mem_or_inv_mem _).resolve_left h
    have hA : A ≠ 0 := fun e => h (by rw [e, zero_div]; exact zero_mem _)
    have : μ = (a * c - b ^ 2)⁻¹ * (b * s - a * t * (A / B)⁻¹) := by
      field_simp
      linear_combination b * h1 - a * h2
    exact this ▸ mul_mem hH (sub_mem (mul_mem hb hs) (mul_mem (mul_mem ha ht) h'))

theorem artin_galois_eq_lem_8588 {φ y : L} (h : Transcendental K φ) {p q : K[X]} (hp : IsMatrixLinearEqPred782 φ y p) (hq : IsMatrixLinearEqPred782 φ y q) :
    p = q := transcendental_iff_injective.1 h (hp.symm.trans hq)

theorem det_mem_of_matrix_lem_32 {A ι : Type} [CommRing A] [Fintype ι] [DecidableEq ι] (C : Subring A) (M : Matrix ι ι A)
    (v : ι → A) (hM : ∀ i j, M i j ∈ C) (core_arithmetic_eq_lem_15176 : ∀ i, M.mulVec v i ∈ C) (i : ι) : M.det * v i ∈ C := by
  let N : Matrix ι ι C := fun i j => ⟨M i j, hM i j⟩
  have e : M = C.subtype.mapMatrix N := rfl
  have : M.det * v i = M.adjugate.mulVec (M.mulVec v) i := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]; rfl
  rw [this]
  refine sum_mem fun j _ => mul_mem ?_ (core_arithmetic_eq_lem_15176 j)
  rw [e, ← RingHom.map_adjugate]
  exact (N.adjugate i j).2

theorem det_card_mem_of_submodule_matrix_lem {A ι : Type} [CommRing A] [Fintype ι] [DecidableEq ι] (C : Subring A) (M : Matrix ι ι A)
    (hM : ∀ i j, M i j ∈ C) : M.det ∈ C := by
  let N : Matrix ι ι C := fun i j => ⟨M i j, hM i j⟩
  have e : M = C.subtype.mapMatrix N := rfl
  rw [e, ← RingHom.map_det]
  exact N.det.2

theorem discr_mem_lem {φ : L} (h : Transcendental K φ) [FiniteDimensional K⟮φ⟯ L] (C : Subring L)
    (β : Fin (finrank K⟮φ⟯ L) → L) (p : Matrix _ _ K[X]) (hβ : ∀ a, β a ∈ C)
    (hp : ∀ a a', IsMatrixLinearEqPred782 φ (β a * β a') (p a a')) (h0 : p.det ≠ 0) (hC : ∀ a a', aeval φ (p a a') ∈ C) (y : L)
    (hy : ∀ a, (Algebra.trace K⟮φ⟯ L (y * β a) : L) ∈ C) : aeval φ p.det * y ∈ C := by
  have e : (algebraMap K⟮φ⟯ L).mapMatrix (Algebra.traceMatrix K⟮φ⟯ β) = (aeval φ : K[X] →ₐ[K] L).mapMatrix p := by
    ext a a'; exact hp a a'
  have e' : algebraMap K⟮φ⟯ L (Algebra.traceMatrix K⟮φ⟯ β).det = aeval φ p.det := by
    rw [RingHom.map_det, AlgHom.map_det, e]
  have li : LinearIndependent K⟮φ⟯ β := by
    by_contra c
    have := Algebra.discr_zero_of_not_linearIndependent K⟮φ⟯ c
    rw [Algebra.discr_def] at this
    apply h0 (transcendental_iff_injective.1 h _)
    rw [← e', map_zero]
    convert map_zero (algebraMap K⟮φ⟯ L)
  have : Nonempty (Fin (finrank K⟮φ⟯ L)) := ⟨⟨0, finrank_pos⟩⟩
  let b := basisOfLinearIndependentOfCardEqFinrank li (Fintype.card_fin _)
  have hb : (b : _ → L) = β := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have t := Algebra.traceMatrix_of_basis_mulVec b y
  rw [hb] at t
  rw [← b.sum_equivFun y, Finset.mul_sum, hb]
  refine sum_mem fun a _ => ?_
  rw [Algebra.smul_def, ← mul_assoc, ← e', ← map_mul]
  refine mul_mem ?_ (hβ a)
  have := det_mem_of_matrix_lem_32 (C.comap (algebraMap K⟮φ⟯ L)) (Algebra.traceMatrix K⟮φ⟯ β) (b.equivFun y)
    (fun i j => by have := hC i j; rwa [← hp i j] at this) (fun i => by rw [t]; exact hy i) a
  convert Subring.mem_comap.1 this

theorem mvpoly_poly_exists_lem_294 (W : ValuationSubring K) {s : Set L} {y : L} (h : y ∈ gen (⊤ : Subring K) s) :
    ∃ a ∈ W, a ≠ 0 ∧ algebraMap K L a * y ∈ gen W.toSubring s := by
  induction h using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, -, rfl⟩ | hx
    · by_cases h : a ∈ W
      · exact ⟨1, one_mem _, one_ne_zero, by simpa using core_arithmetic_iff_lem_466 h⟩
      · have a0 : a ≠ 0 := fun e => h (e ▸ zero_mem _)
        exact ⟨a⁻¹, (W.mem_or_inv_mem a).resolve_left h, inv_ne_zero a0, by
          rw [← map_mul, inv_mul_cancel₀ a0, map_one]; exact one_mem _⟩
    · exact ⟨1, one_mem _, one_ne_zero, by simpa using witt_subspace_mem_lem_370 hx⟩
  | zero => exact ⟨1, one_mem _, one_ne_zero, by simp⟩
  | one => exact ⟨1, one_mem _, one_ne_zero, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, a0, hx⟩ := hx
    obtain ⟨b, hb, matrix_linear_eq_lem_4104, hy⟩ := hy
    refine ⟨a * b, mul_mem ha hb, mul_ne_zero a0 matrix_linear_eq_lem_4104, ?_⟩
    convert add_mem (mul_mem (core_arithmetic_iff_lem_466 (R := W.toSubring) hb) hx) (mul_mem (core_arithmetic_iff_lem_466 ha) hy) using 1
    rw [map_mul]; ring
  | neg x _ hx =>
    obtain ⟨a, ha, a0, hx⟩ := hx
    exact ⟨a, ha, a0, by rw [mul_neg]; exact neg_mem hx⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, a0, hx⟩ := hx
    obtain ⟨b, hb, matrix_linear_eq_lem_4104, hy⟩ := hy
    refine ⟨a * b, mul_mem ha hb, mul_ne_zero a0 matrix_linear_eq_lem_4104, ?_⟩
    convert mul_mem hx hy using 1
    rw [map_mul]; ring

theorem artin_galois_mem_of_sum_lem_8 {ι : Type} (C : Subring L) (s : Finset ι) (β h : ι → L) (hβ : ∀ i, β i ∈ C)
    (hh : ∀ i ∈ s, h i ∈ C) (e : ∑ i ∈ s, β i * h i = 1) {y : L} (hy : ∀ i ∈ s, ∃ n : ℕ, h i ^ n * y ∈ C) : y ∈ C := by
  let I : Ideal C :=
    { carrier := {r | r * y ∈ C}
      add_mem' := fun {a b} ha hb => by
        have := add_mem (show _ ∈ C from ha) (show _ ∈ C from hb)
        rwa [← add_mul] at this
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        have := mul_mem c.2 (show _ ∈ C from hx)
        rwa [← mul_assoc] at this }
  have e' : ∑ i : s, (⟨β i, hβ i⟩ : C) * ⟨h i, hh i i.2⟩ = 1 := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum, OneMemClass.coe_one, ← e, ← Finset.sum_coe_sort s]
    rfl
  have : (1 : C) ∈ I.radical := e' ▸ sum_mem fun i _ => Ideal.mul_mem_left _ _ (hy i i.2)
  obtain ⟨n, hn⟩ := this
  have : ((1 ^ n : C) : L) * y ∈ C := hn
  simpa using this

end Arithmetic2.CoreArithmeticNs50.MatrixLinearNs706
