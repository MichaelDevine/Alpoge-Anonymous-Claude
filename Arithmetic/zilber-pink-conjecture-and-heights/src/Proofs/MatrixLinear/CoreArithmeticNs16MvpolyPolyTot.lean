import Proofs.MatrixLinear.ArtinGaloisNs1516MatrixInjEq
import Proofs.PolynomialRings.PureShimuraBoundsArtinGaloisNs818
import Proofs.PolynomialRings.KArtinGaloisNs2186
import Proofs.PolynomialRings.PolynomialRingsNs274PolynomialRingsLe
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLe
import Proofs.MatrixLinear.ArtinGaloisNs1354ContEq10
import Proofs.MatrixLinear.MatrixLinearNs2072MatrixLinearMem

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.W.CoreArithmeticNs16
open Matrix PureShimura PureShimura.L PureShimura.MatrixLinearNs1676.ArtinGaloisNs1516 PolynomialRingsNs274 Submodule
open PureShimura.W (IsMvpolyPolyExistsPred54 IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4 IsMatrixMatrixExistsPred24)

variable {R N k l : ℕ} {a b c : Type} {M M' : Matrix a b ℚ} {q : ℚ}
theorem mvpoly_poly_tot_deg_ne_zero_lem (i k R : ℕ) : tensorPower^[k + i] R = tensorPower^[i] (tensorPower^[k] R) := by rw [add_comm, Function.iterate_add_apply]
theorem polynomial_rings_eq_lem_2086 (h : PolynomialRingsNs410 N q) : PolynomialRingsNs410 N (q : ℂ) := h.imp fun P k => ⟨k.1, k.2.1, k.2.2.1,
  (Polynomial.aeval_algHom_apply (Rat.castHom ℂ).toIntAlgHom q P).trans (by rw [k.2.2.2, map_zero])⟩
def Q (R k : ℕ) (M : Matrix a b ℚ) : Prop := MatrixLinearNs1734 (tensorPower^[k] R) M
theorem Q.mono (h : Q R k M) (e : k ≤ l := by omega) : Q R l M := fun i j => polynomial_rings_le_lem_1476 (h i j) (polynomial_rings_le_lem_1484 e R)
theorem Q.mvpoly_poly_eq_lem_4 (h : Q R k M) : Q R k Mᵀ := fun i j => h j i
section
variable (norm_le_lem_130 : K.IsNormAbsNeZeroPred)
include norm_le_lem_130
theorem primePrimeDef_2 (h : PolynomialRingsNs410 N q) : ⌈q⌉₊ ≤ N := Nat.ceil_le.2 (by
  have : (q.num : ℚ) ≤ N := by exact_mod_cast (le_abs_self _).trans ((norm_le_lem_130 N _ (polynomial_rings_eq_lem_2086 h)).2.2.2.2.2.2 q rfl).2
  rw [← q.num_div_den, div_le_iff₀ (Nat.cast_pos.2 q.den_pos)]
  exact this.trans (le_mul_of_one_le_right N.cast_nonneg (Nat.one_le_cast.2 q.den_pos)))
theorem den {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℚ} (h : MatrixLinearNs1734 N M) : IsMatrixMatrixExistsPred24 N.factorial M :=
  ⟨_, N.factorial_pos, le_rfl, fun i j => Nat.dvd_factorial (M i j).den_pos ((norm_le_lem_130 N _ (polynomial_rings_eq_lem_2086 (h i j))).2.2.2.2.2.2 _ rfl).1⟩
end
variable (g : ContainsSpecialLinear R)
include g
theorem IsCoreArithmeticEqPred2 (k : ℕ) : 2 ≤ tensorPower^[k] R := le_trans (le_trans (by norm_num) g) (polynomial_rings_le_lem_384 k R)
theorem sumDef_8 {z : ℤ} (h : |z| ≤ 1) : PolynomialRingsNs410 (tensorPower^[k] R) (z : ℚ) := have := IsCoreArithmeticEqPred2 g k; polynomial_rings_le_of_abs_lem_8 (by omega) (by omega)
theorem Q.core_arithmetic_eq_zero_lem_8 (h : Q R k M) (e : k ≤ 16384 := by omega) : MatrixLinearNs1734 (A 1 R) M := fun i j => polynomial_rings_le_lem_1476 (h i j) (mvpoly_poly_le_lem_174 g e)
theorem Q.add (h : Q R k M) (h' : Q R k M') : Q R (k + 4) (M + M') := fun i j => mvpoly_poly_tot_deg_ne_zero_lem 4 k R ▸ polynomial_rings_le_lem_932 (h i j) (h' i j) (IsCoreArithmeticEqPred2 g k)
theorem Q.smul (p : PolynomialRingsNs410 (tensorPower^[k] R) q) (h : Q R k M) : Q R (k + 4) (q • M) := fun i j => mvpoly_poly_tot_deg_ne_zero_lem 4 k R ▸ card_sum_le_lem_134 p (h i j) (IsCoreArithmeticEqPred2 g k)
theorem Q.mvpoly_poly_eq_lem [DecidableEq a] (z : ℤ) (h : |z| ≤ 1) : Q R k (z • 1 : Matrix a a ℚ) := fun i j => by
  rw [Matrix.smul_apply, one_apply]
  split_ifs
  exacts [by simpa using sumDef_8 g h, by simpa using sumDef_8 g (z := 0) (by simp)]
theorem matrix_linear_le_lem_2338 [Fintype b] (n : Fintype.card b ≤ R) {u v : b → ℚ} (p : ∀ i, PolynomialRingsNs410 (tensorPower^[k] R) (u i)) (r : ∀ i, PolynomialRingsNs410 (tensorPower^[k] R) (v i)) :
    PolynomialRingsNs410 (tensorPower^[k + 8] R) (∑ i, u i * v i) :=
  mvpoly_poly_tot_deg_ne_zero_lem 4 (k + 4) R ▸ card_sum_prod_le_lem_10 (n.trans (polynomial_rings_le_lem_384 _ R)) fun i _ => mvpoly_poly_tot_deg_ne_zero_lem 4 k R ▸ card_sum_le_lem_134 (p i) (r i) (IsCoreArithmeticEqPred2 g k)
theorem Q.mul [Fintype b] (n : Fintype.card b ≤ R) {C : Matrix b c ℚ} (h : Q R k M) (h' : Q R k C) : Q R (k + 8) (M * C) :=
  fun i j => matrix_linear_le_lem_2338 g n (h i) (h' · j)
section
variable [Fintype a] [DecidableEq a] (n : Fintype.card a ≤ R) {M : Matrix a a ℚ} (h : Q R k M)
include n h
theorem Q.det : PolynomialRingsNs410 (tensorPower^[k + 12] R) M.det := by
  rw [det_apply', mvpoly_poly_tot_deg_ne_zero_lem 4 (k + 8)]
  refine card_sum_prod_le_lem_10 ?_ fun σ _ => ?_
  · rw [Finset.card_univ, Fintype.card_perm]
    exact (Nat.factorial_le (n.trans (Nat.le_add_right R 2))).trans ((Nat.factorial_le_pow _).trans (polynomial_rings_le_lem_1484 (by omega : 1 ≤ k + 8) R))
  · rw [mvpoly_poly_tot_deg_ne_zero_lem 4 (k + 4)]
    exact card_sum_le_lem_134 (sumDef_8 g (by rw [Int.abs_eq_natAbs, Int.units_natAbs]; rfl)) (mvpoly_poly_tot_deg_ne_zero_lem 4 k R ▸ prod_le_of_card_lem_2 (n.trans (polynomial_rings_le_lem_384 k R)) fun i _ => h _ i) (IsCoreArithmeticEqPred2 g _)
theorem Q.core_arithmetic_eq_lem_90 : Q R (k + 16) M⁻¹ := by
  rw [inv_def, Ring.inverse_eq_inv']
  refine Q.smul g (poly_coeff_nat_deg_ne_zero_lem (h.det g n)) fun x y => adjugate_apply M x y ▸ Q.det g n fun u v => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [by simpa using sumDef_8 g (z := 1) le_rfl, by simpa using sumDef_8 g (z := 0) (by simp), h u v]
end
section
variable {n : ℕ} {L : MatrixMatrixSumStruct n} (s : ConvexMeasurePermNs L R)
include s
theorem matrix_linear_eq_lem_5814 (i j l) : PolynomialRingsNs410 (tensorPower^[k] R) (L.c i j l : ℚ) :=
  polynomial_rings_le_of_abs_lem_8 ((s.2 i j l).trans (Nat.cast_le.2 (polynomial_rings_le_lem_384 k R))) (one_le_two.trans (IsCoreArithmeticEqPred2 g k))
theorem ideal_eq_zero_lem_16 {v : IsPolynomialRingsEqPred490 n ℚ} (h : ∀ i, PolynomialRingsNs410 (tensorPower^[k] R) (v i)) : Q R (k + 8) (ad L ℚ v) := fun x y => by
  simpa [ad, Matrix.sum_apply] using matrix_linear_le_lem_2338 g ((Fintype.card_fin n).trans_le s.1) h fun i => matrix_linear_eq_lem_5814 g s i x y
theorem matrix_linear_eq_lem_808 : Q R 12 (matrix_linear_mem_lem_2370 L ℚ) := fun i j => by
  have c := (Fintype.card_fin n).trans_le s.1
  have := card_sum_prod_le_lem_10 (s := Finset.univ) (c.trans (polynomial_rings_le_lem_384 _ R)) fun x _ => matrix_linear_le_lem_2338 (k := 0) g c (matrix_linear_eq_lem_5814 g s i x) (matrix_linear_eq_lem_5814 g s j · x)
  rw [← mvpoly_poly_tot_deg_ne_zero_lem] at this
  simpa [matrix_linear_mem_lem_2370, trace, mul_apply] using this
end
variable {D H : PolynomialRingsNs280} {t : CoreArithmeticNs1920 D.n ℚ} {φ ψ} {z : IsPolynomialRingsEqPred490 D.n ℝ}
omit g in
theorem matrix_linear_eq_zero_lem_346 (tt : t * t = 1) {x : IsPolynomialRingsEqPred490 D.n ℚ} : matrix_linear_prop_of_prime_lem_26 x ∈ MatrixLinearNs332 D t ↔ ∀ i : Option (Fin D.n),
    (i.elim (t + (-1 : ℤ) • 1) fun i => ad D.L ℚ (((1 : ℤ) • 1 + t)ᵀ i)) *ᵥ x = 0 := by
  have o : matrix_linear_prop_of_prime_lem_26 (0 : IsPolynomialRingsEqPred490 D.n ℚ) = 0 := funext fun _ => Rat.cast_zero
  have e : ∀ u : IsPolynomialRingsEqPred490 D.n ℝ, submoduleMatrixMatrixDef_2 (1 + t) *ᵥ u = ∑ i, u i • matrix_linear_prop_of_prime_lem_26 ((1 + t)ᵀ i) := fun u => funext fun j => by
    simp [mulVec, dotProduct, submoduleMatrixMatrixDef_2, matrix_linear_prop_of_prime_lem_26, mul_comm, -transpose_add]
  rw [Option.forall, one_smul, neg_one_zsmul]
  refine and_congr (by rw [matrix_eq_lem_1592, matrix_inj_eq_lem_8.eq_iff, Option.elim, add_mulVec, neg_mulVec, one_mulVec, add_neg_eq_zero])
    ⟨fun h i => matrix_inj_eq_lem_8 ((matrix_linear_eq_lem_6016 _ _).symm.trans ((h _ ?_).trans o.symm)), fun h u p => ?_⟩
  · simpa [e, Pi.single_apply, -transpose_add] using matrix_linear_eq_lem_5578 tt (Pi.single i 1)
  · have : ad D.L ℝ (submoduleMatrixMatrixDef_2 (1 + t) *ᵥ u) *ᵥ matrix_linear_prop_of_prime_lem_26 x = 0 := by
      rw [e, sum_mem_lem_2116, sum_mulVec]
      exact Finset.sum_eq_zero fun i _ => by
        rw [matrix_linear_eq_zero_lem_1314, smul_mulVec]; exact smul_eq_zero_of_right _ ((matrix_linear_eq_lem_6016 _ _).trans ((congrArg matrix_linear_prop_of_prime_lem_26 (h i)).trans o))
    rwa [matrix_eq_lem_938, matrix_eq_lem_870, add_mulVec, one_mulVec, p, ← two_smul ℝ u, matrix_linear_eq_zero_lem_1314, smul_mulVec, smul_eq_zero_iff_right two_ne_zero] at this
theorem IsSchemesCurvesNeZeroPred10 (norm_le_lem_130 : K.IsNormAbsNeZeroPred) (mvpolyPolyDef_976 : K.CardStruct10) (tt : t * t = 1) (s : ConvexMeasurePermNs D.L R) (h : MatrixLinearNs1734 R t) (W : ℕ) : span ℝ (PolynomialRingsNs988 D t W) ≤ span ℝ (PolynomialRingsNs988 D t (A 7 R)) := by
  have h0 : Q R 0 t := h
  obtain ⟨M, m1, log_sum_prod_exists_lem⟩ : ∃ M : Option (Fin D.n) → CoreArithmeticNs1920 D.n ℚ, (∀ i, MatrixLinearNs1734 (A 1 R) (M i)) ∧ ∀ x, matrix_linear_prop_of_prime_lem_26 x ∈ MatrixLinearNs332 D t ↔ ∀ i, M i *ᵥ x = 0 :=
    ⟨_, Option.forall.2 ⟨(h0.add g (Q.mvpoly_poly_eq_lem g _ le_rfl)).core_arithmetic_eq_zero_lem_8 g, fun i => (ideal_eq_zero_lem_16 g s (((Q.mvpoly_poly_eq_lem g _ le_rfl).add g h0).mvpoly_poly_eq_lem_4 i)).core_arithmetic_eq_zero_lem_8 g⟩, fun _ => matrix_linear_eq_zero_lem_346 tt⟩
  have u : ∀ x : IsPolynomialRingsEqPred490 D.n ℚ, (∀ l ∈ Set.range fun (p : _ × _) j => (M p.1 p.2 j : ℂ), l ⬝ᵥ (fun i => (x i : ℂ)) = 0) ↔ matrix_linear_prop_of_prime_lem_26 x ∈ MatrixLinearNs332 D t := fun x => by
    simp only [log_sum_prod_exists_lem, Set.forall_mem_range, Prod.forall, funext_iff, mulVec, dotProduct, Pi.zero_apply, ← Rat.cast_mul, ← Rat.cast_sum,
      Rat.cast_eq_zero]
  refine span_le.2 ?_
  rintro _ ⟨⟨v, rfl⟩, p, -⟩
  have := (mvpolyPolyDef_976 _ (A 1 R) _ (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 g) (ArtinGaloisNs2270.IsIdealAbsExistsPred ((Fintype.card_fin _).trans_le s.1)) (Set.forall_mem_range.2 fun p j => polynomial_rings_eq_lem_2086 (m1 p.1 p.2 j.1))).1
    (submoduleDef_248 v) ((u _).2 p) fun i => Rat.den_intCast _
  refine (AddSubgroup.closure_le ((span ℝ (PolynomialRingsNs988 D t (A 7 R))).toAddSubgroup.comap ((Rat.castHom ℝ).toAddMonoidHom.compLeft _))).2
    ?_ this
  rintro x ⟨x1, core_arithmetic_le_lem_5742⟩
  refine subset_span ⟨⟨fun i => (x i).num, funext fun i => congrArg Rat.cast (Rat.coe_int_num_of_den_eq_one (core_arithmetic_le_lem_5742 i).1)⟩, (u x).1 x1, ?_⟩
  have a : ∀ i, |matrix_linear_prop_of_prime_lem_26 x i| ≤ A 2 R := fun i => show |(x i : ℝ)| ≤ _ by exact_mod_cast (core_arithmetic_le_lem_5742 i).2
  have b : ∀ i j, |matrix_linear_mem_lem_2370 D.L ℝ i j| ≤ (A 1 R + 1 : ℕ) := fun i j => by
    have := (norm_le_lem_130 _ _ (polynomial_rings_eq_lem_2086 ((matrix_linear_eq_lem_808 g s).core_arithmetic_eq_zero_lem_8 g (by omega) i j))).1
    rw [Complex.norm_ratCast, ← Nat.cast_succ] at this
    rwa [← matrix_ne_zero_lem_12]
  refine (neg_le_abs _).trans ((B.ArtinGaloisNs1354.artin_galois_le_lem_2234 s.1 a fun i => B.ArtinGaloisNs1354.artin_galois_le_lem_2234 s.1 (b i) a).trans ?_)
  exact_mod_cast ArtinGaloisNs2270.up (ArtinGaloisNs2270.core_arithmetic_le_lem_90 g (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl) (ArtinGaloisNs2270.core_arithmetic_le_lem_90 g (ArtinGaloisNs2270.up le_rfl) (ArtinGaloisNs2270.core_arithmetic_le_lem_90 g (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl) (ArtinGaloisNs2270.core_arithmetic_le_lem_90 (j := 2) g
    (ArtinGaloisNs2270.ad g le_rfl (ArtinGaloisNs2270.IsAbelianHeightsLePred24 g (by decide))) le_rfl))))
theorem core_arithmetic_mem_lem_2 (norm_le_lem_130 : K.IsNormAbsNeZeroPred) (mvpolyPolyDef_976 : K.CardStruct10) (Y : MatrixLinearNs2718 D H t φ ψ z q) (tt : t * t = 1) (s : ConvexMeasurePermNs D.L R) (s' : ConvexMeasurePermNs H.L R) (h : MatrixLinearNs1734 R t) (p : MatrixLinearNs1734 R φ) :
    (PolynomialRingsNs410 (A 1 R) q ∧ q.num.natAbs ≤ A 1 R ∧ q.den ≤ A 1 R ∧ ⌈q⌉₊ ≤ A 1 R ∧ ⌈q⁻¹⌉₊ ≤ A 1 R) ∧ MatrixLinearNs1734 (A 1 R) ψ ∧
      (IsMatrixMatrixExistsPred24 (A 2 R) t ∧ IsMatrixMatrixExistsPred24 (A 2 R) φ ∧ IsMatrixMatrixExistsPred24 (A 2 R) (φ * ψ)) ∧ z ∈ span ℝ (PolynomialRingsNs988 D t (A 7 R)) := by
  have p0 : Q R 0 φ := p
  have c := (Fintype.card_fin _).trans_le s.1
  have c' := (Fintype.card_fin _).trans_le s'.1
  have d := det_ne_zero_lem_14 (R := ℚ) H.mem
  have linear_recurrence_eq_lem_486 := p0.mvpoly_poly_eq_lem_4.mono.mul g c (matrix_linear_eq_lem_808 g s)
  have linear_recurrence_eq_lem_500 := Y.k ▸ linear_recurrence_eq_lem_486.mul g c p0.mono
  have e : ψ = (q • matrix_linear_mem_lem_2370 H.L ℚ)⁻¹ * (φᵀ * matrix_linear_mem_lem_2370 D.L ℚ) := by
    rw [← Y.p, nonsing_inv_mul_cancel_left _ _ (by rw [det_smul]; exact (mul_ne_zero (pow_ne_zero _ Y.q0.ne') d).isUnit)]
  have linear_recurrence_eq_lem_320 := e ▸ (linear_recurrence_eq_lem_500.core_arithmetic_eq_lem_90 g c').mul g c' linear_recurrence_eq_lem_486.mono
  have linear_recurrence_eq_lem_844 := ((linear_recurrence_eq_lem_500.mul g c' ((matrix_linear_eq_lem_808 g s').core_arithmetic_eq_lem_90 g c')).core_arithmetic_eq_zero_lem_8 g) ⟨0, MatrixLinearNs1676.MatrixLinearNs2072.polynomial_rings_exists_of_coeff_lem_6 Y.S.hom.1⟩ ⟨0, MatrixLinearNs1676.MatrixLinearNs2072.polynomial_rings_exists_of_coeff_lem_6 Y.S.hom.1⟩
  rw [smul_mul_assoc, mul_nonsing_inv _ d.isUnit, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at linear_recurrence_eq_lem_844
  have linear_recurrence_eq_lem_372 := (norm_le_lem_130 _ _ (polynomial_rings_eq_lem_2086 linear_recurrence_eq_lem_844)).2.2.2.2.2.2 q rfl
  have f := fun {m n} {M : Matrix (Fin m) (Fin n) ℚ} (h : MatrixLinearNs1734 (A 1 R) M) => MatrixLinearNs1676.MatrixLinearNs2072.matrix_linear_eq_lem_4126 (den norm_le_lem_130 h) (ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 g le_rfl)
  exact ⟨⟨linear_recurrence_eq_lem_844, by have := linear_recurrence_eq_lem_372.2; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this, linear_recurrence_eq_lem_372.1, primePrimeDef_2 norm_le_lem_130 linear_recurrence_eq_lem_844, primePrimeDef_2 norm_le_lem_130 (poly_coeff_nat_deg_ne_zero_lem linear_recurrence_eq_lem_844)⟩, linear_recurrence_eq_lem_320.core_arithmetic_eq_zero_lem_8 g,
    ⟨f (Q.core_arithmetic_eq_zero_lem_8 (k := 0) g h), f (p0.core_arithmetic_eq_zero_lem_8 g), f ((p0.mono.mul g c' linear_recurrence_eq_lem_320).core_arithmetic_eq_zero_lem_8 g)⟩, Y.IsSchemesCurvesNeZeroPred10.elim fun W => (IsSchemesCurvesNeZeroPred10 g norm_le_lem_130 mvpolyPolyDef_976 tt s h W ·)⟩
theorem polynomial_rings_eq_lem_4610 (s₀ : IsPolynomialRingsNeZeroPred D) (s : ConvexMeasurePermNs D.L R) (c : ∀ ω ∈ IsMvpolyPolyExistsPred54 D, ω * t = t * ω) (d : IsMatrixMatrixExistsPred24 (A 2 R) t) : ∃ c ≤ A 12 R, ∀ D' ι N X, IsMatrixPrimeNormExistsPred4 D D' ι N X →
    ∃ t', t' * ι = ι * t ∧ (∀ ω ∈ IsMvpolyPolyExistsPred54 D', ω * t' = t' * ω) ∧ IsMatrixMatrixExistsPred24 ((N + 2) ^ c) t' :=
  (W.ext s₀ c s.2 d).imp fun _ h => ⟨h.1.trans (by
    have := s.1
    have := le_refl R
    have := le_refl (A 2 R)
    unfold IsFinrankHasSumSumExistsPred
    repeat' first | exact ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact ArtinGaloisNs2270.up ‹_› | exact ArtinGaloisNs2270.IsAbelianHeightsLePred24 g (by decide) | with_reducible first | apply ArtinGaloisNs2270.ad g | apply ArtinGaloisNs2270.core_arithmetic_le_lem_90 g | apply ArtinGaloisNs2270.tensorPower g | apply ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 g), h.2⟩

end PureShimuraBounds.W.CoreArithmeticNs16
