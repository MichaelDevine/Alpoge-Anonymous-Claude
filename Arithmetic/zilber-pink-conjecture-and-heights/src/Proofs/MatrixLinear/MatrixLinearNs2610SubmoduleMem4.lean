import Proofs.ArtinGalois.CoreArithmeticNs3352SubmoduleExistsPred66
import Proofs.CoreArithmetic.CoreArithmeticNs186CoreArithmeticLe
import Proofs.MatrixLinear.KCoreArithmeticNs2824
import Proofs.MatrixLinear.MatrixLinearNs1452WittSubspaceNs628
import Proofs.CoreArithmetic.MatrixLinearNs1452CoreArithmeticNs458

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CoreArithmeticNs3352.MatrixLinearNs2610
open Matrix PureShimura PureShimura.CoreArithmeticNs1734 PolynomialRingsNs274 PureShimuraBounds.K
variable {R n l : ℕ} {ι : Type} {v : ι → IsPolynomialRingsEqPred490 n ℂ}

theorem submodule_mem_lem_4 {x : IsPolynomialRingsEqPred490 n ℂ} : x ∈ Submodule.span ℂ (Set.range v) ↔ ∀ φ : IsPolynomialRingsEqPred490 n ℂ, (∀ t, φ ⬝ᵥ v t = 0) → φ ⬝ᵥ x = 0 := by
  refine ⟨fun h φ a => Submodule.span_induction (p := fun x _ => φ ⬝ᵥ x = 0) (by rintro _ ⟨t, rfl⟩; exact a t) (dotProduct_zero _)
    (fun _ _ _ _ p q => by rw [dotProduct_add, p, q, add_zero]) (fun c _ _ p => by rw [dotProduct_smul, p, smul_zero]) h,
    fun h => (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ x).1 fun f hf => ?_⟩
  obtain ⟨φ, rfl⟩ := (dotProductEquiv ℂ (Fin n)).surjective f
  exact h φ fun t => (Submodule.mem_dualAnnihilator _).1 hf _ (Submodule.subset_span ⟨t, rfl⟩)
theorem mvpoly_poly_coeff_lt_lem_20 {k : Type} [Field k] (f : k →+* ℂ) {S : Set (IsPolynomialRingsEqPred490 n k)} {W : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ)} (h : ∀ x ∈ S, f ∘ x ∈ W) {x}
    (hx : x ∈ Submodule.span k S) : f ∘ x ∈ W := Submodule.span_induction (p := fun x _ => f ∘ x ∈ W) h
  ((show f ∘ (0 : IsPolynomialRingsEqPred490 n k) = 0 from funext fun _ => map_zero f) ▸ W.zero_mem)
  (fun x y _ _ p q => (show f ∘ (x + y) = f ∘ x + f ∘ y from funext fun _ => map_add f _ _) ▸ W.add_mem p q)
  (fun c x _ p => (show f ∘ (c • x) = f c • f ∘ x from funext fun _ => map_mul f _ _) ▸ W.smul_mem _ p) hx
theorem abs_mem_of_submodule_matrix_lem {U : MatrixLinearNs1520 n} (h : MatrixLinearNs1292.WittSubspaceNs628 R U) : Submodule.span ℂ (mvpoly_poly_eq_lem_10 '' (matrixLinearDef_666 U : Set (IsPolynomialRingsEqPred490 n ℝ))) =
    Submodule.span ℂ (Set.range fun t : {x // x ∈ U ∧ MatrixLinearNs1292.LinearRecurrenceNs128 R x} => mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 t.1)) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨y, hy, rfl⟩
    refine mvpoly_poly_coeff_lt_lem_20 Complex.ofRealHom ?_ hy
    rintro _ ⟨x, hx, rfl⟩
    exact mvpoly_poly_coeff_lt_lem_20 (Complex.ofRealHom.comp (Rat.castHom ℝ)) (fun x a => Submodule.subset_span
      (Set.mem_range_self (f := fun t : {x // x ∈ U ∧ MatrixLinearNs1292.LinearRecurrenceNs128 R x} => mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 t.1)) ⟨x, a⟩)) (h hx)
  · rintro _ ⟨t, rfl⟩
    exact ⟨_, Submodule.subset_span ⟨_, t.2.1, rfl⟩, rfl⟩
theorem abs_exists_lem_80 {β : Type} [MatrixLinearNs44 ℂ β] {S : Unit × β → Prop} (b : ContainsSpecialLinear R) (c : diff_deriv_eq_lem ℂ β ≤ R) (h : IsArtinGaloisEqPred1512 R S) {x} (hx : S ((), x)) :
    ∃ y, S ((), y) ∧ IsArtinGaloisEqPred1018 ℂ (A 3 R) y :=
  have z : ∀ R, diff_deriv_eq_lem ℂ Unit ≤ R := fun _ => Fintype.card_empty.trans_le (Nat.zero_le _)
  let ⟨y, p, q⟩ := (CoreArithmeticNs186.polynomial_rings_eq_lem_1386 Unit β R b (z _) c _ h () () x hx).1
  ⟨y, p, fun j => polynomial_rings_le_lem_1476 (CoreArithmeticNs186.artin_galois_ne_zero_of_mvpoly_poly_lem_36.1 Unit β _ (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 b) (z _) (ArtinGaloisNs2270.IsIdealAbsExistsPred c) () y (fun j => j.elim) q j) ArtinGaloisNs2270.core_arithmetic_le_lem_2860.le⟩
set_option synthInstance.maxSize 99999 in
set_option synthInstance.maxHeartbeats 300000 in
theorem matrix_linear_eq_zero_of_det_lem_2 (b : ContainsSpecialLinear R) (H : PolynomialRingsNs1684.ArtinGaloisNs1828 n l) (L : MatrixMatrixSumStruct n) (h1 : ConvexMeasurePermNs H.L R) (h2 : ConvexMeasurePermNs L R) (core_arithmetic_eq_lem_15176 : ∀ t, MatrixLinearNs1292.LinearRecurrenceNs128 R (v t)) :
    diff_deriv_eq_lem ℂ (CoreArithmeticNs1920 n ℂ) ≤ A 30 R ∧ IsArtinGaloisEqPred1512 (A 30 R) fun p : Unit × CoreArithmeticNs1920 n ℂ => p.2.det ≠ 0 ∧
      (∀ x, p.2 * ad H.L ℂ x = ad L ℂ (p.2 *ᵥ x) * p.2) ∧
      ∀ x : IsPolynomialRingsEqPred490 n ℂ, (∀ i, H.wt i ≠ 0 → x i = 0) → ∀ φ : IsPolynomialRingsEqPred490 n ℂ, (∀ t, φ ⬝ᵥ v t = 0) → φ ⬝ᵥ p.2 *ᵥ x = 0 := by
  have := CoreArithmeticNs186.core_arithmetic_eq_lem_8224.coreArithmeticDef_2880 b
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) n 0 := ⟨h1.1⟩
  have z : ∀ {L : MatrixMatrixSumStruct n}, ConvexMeasurePermNs L R → ∀ k, LinearRecurrenceNs138 ℂ (coreArithmeticDef_2880 b) ((L.c k).map (Int.cast : ℤ → ℂ)) 0 := fun h k =>
    ⟨fun y => polynomial_rings_le_of_abs_lem_8 (h.2 k y.1 y.2.1) (P.IsCoreArithmeticEqPred2 b)⟩
  have := z h1
  have := z h2
  have : ∀ t, LinearRecurrenceNs138 ℂ (coreArithmeticDef_2880 b) (v t) 0 := fun t => ⟨fun y => core_arithmetic_eq_lem_15176 t y.1⟩
  clear z
  unfold ad
  exact ⟨absDef (coreArithmeticDef_2880 b) _ 30, polynomial_rings_mem_lem_620 (coreArithmeticDef_2880 b) 30⟩
theorem matrix_linear_eq_lem_1560 (artin_galois_exists_lem_806 : CoreArithmeticNs1734.IsArtinGaloisExistsPred554) : IsSubmoduleExistsPred66 (A 34) := fun D 𝔱 R IsCoreArithmeticExistsPred526 b => by
  obtain ⟨-, l, H, P, m1, log_sum_prod_exists_lem, -, abelian_heights_eq_lem_2914, val_fld_1812⟩ := artin_galois_exists_lem_806 D 𝔱 IsCoreArithmeticExistsPred526 b.2.1
  have B := b.1.1
  obtain ⟨H', e, σ, s, β, u, sh, m⟩ := MatrixLinearNs1452.mvpoly_poly_deriv_eq_lem_24 m1 b.1.2.1.1 (MatrixLinearNs1452.core_arithmetic_le_lem_5504 B)
  have s' : ConvexMeasurePermNs H'.L (A 1 R) := core_arithmetic_le_lem_6308 s (MatrixLinearNs1452.core_arithmetic_le_lem_4780 B (by have := MatrixLinearNs1452.core_arithmetic_le_lem_5504 B; omega))
  rw [abs_mem_of_submodule_matrix_lem b.2.2.1] at val_fld_1812 ⊢
  obtain ⟨c, d⟩ := matrix_linear_eq_zero_of_det_lem_2 (v := fun t : {x // x ∈ 𝔱 ∧ MatrixLinearNs1292.LinearRecurrenceNs128 R x} => mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 t.1)) (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 B) H' D.L s' (core_arithmetic_le_lem_6308 b.1.2.1 (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl))
    fun t i => polynomial_rings_le_lem_1476 ((congrArg (PolynomialRingsNs410 R) (Complex.ofReal_ratCast _)).mpr (matrix_linear_eq_lem_8478 (t.2.2 i))) (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl)
  obtain ⟨P', ⟨p1, p2, core_arithmetic_ne_zero_lem_70⟩, a⟩ := abs_exists_lem_80 (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 B)) c d (x := P * β) ⟨((isUnit_iff_isUnit_det _).1 (log_sum_prod_exists_lem.mul u)).ne_zero,
    fun x => by rw [mul_assoc, m, ← mul_assoc, abelian_heights_eq_lem_2914, mulVec_mulVec, mul_assoc], fun x hx => submodule_mem_lem_4.1 (mulVec_mulVec x P β ▸
      val_fld_1812 _ fun i hi => show ∑ j, β i j * x j = 0 from Finset.sum_eq_zero fun j _ => (eq_or_ne (H.wt j) 0).elim
        (fun z => mul_eq_zero_of_left (sh i j (by rwa [z, sub_zero])) _) fun z => mul_eq_zero_of_right _ (hx j (e ▸ z)))⟩
  exact ⟨l, H', P', core_arithmetic_le_lem_6308 s' (ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (by omega)), fun i j => polynomial_rings_le_lem_1476 (a (i, j, ())) (by rw [ArtinGaloisNs2270.core_arithmetic_le_lem_2860, ArtinGaloisNs2270.core_arithmetic_le_lem_2860]), σ,
    (isUnit_iff_isUnit_det _).2 p1.isUnit, p2, fun x hx => submodule_mem_lem_4.2 (core_arithmetic_ne_zero_lem_70 x hx)⟩
theorem linearRecurrenceDef_4 {F : ℕ → ℕ} {S : WittSubspaceNs1120} (coeff_nat_deg_sum_iff_lem : CoreArithmeticNs1734.IsNcardAbsExistsPred22) (artin_galois_exists_lem_806 : CoreArithmeticNs1734.IsArtinGaloisExistsPred554) (g : PolynomialRingsNs712 F) (nm : ExplicitInequalities F S) (sl : MatrixLinearNs1292.IsValExistsPred30 F)
    (mod : M.ArtinGaloisStruct8 F S fun R 𝒢 => ∀ a ∈ 𝒢, PureShimuraBounds.C.CoreArithmeticNs1386 R a) (all : M.IsPrimeExistsPred136 F S) : IsPrimeExistsPred6 (IsCombinatoricsGraphLePred60 F) S :=
  artin_galois_prop_lem_816 g CoreArithmeticNs186.norm_le_lem_130 CoreArithmeticNs186.polynomialRingsDef_528 coeff_nat_deg_sum_iff_lem (fun D R s => (nm.nm D 3 R s ⟨by omega, dvd_rfl, P.IsCoreArithmeticEqPred2 s.1⟩).r) sl (matrix_linear_eq_lem_1560 artin_galois_exists_lem_806) (core_arithmetic_le_lem_2526 g (by omega)) mod all

end PureShimuraBounds.CoreArithmeticNs3352.MatrixLinearNs2610
