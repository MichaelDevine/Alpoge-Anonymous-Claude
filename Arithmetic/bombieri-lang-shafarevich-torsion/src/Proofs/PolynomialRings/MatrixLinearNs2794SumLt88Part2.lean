import Proofs.PolynomialRings.CoreArithmeticNs1970PolynomialRingsExists
import Proofs.PolynomialRings.MWittSubspaceNs304Part2
import Proofs.ArtinGalois.TensorLiouvilleTellNsPolynomialRings664
set_option autoImplicit false

namespace MatrixLinearNs2554.M.MatrixLinearNs2794
end MatrixLinearNs2554.M.MatrixLinearNs2794
namespace CoreArithmeticNs1970.M.MatrixLinearNs2794
open MatrixLinearNs2554 MatrixLinearNs2554.M.MatrixLinearNs2794
variable [MatrixLinearNs16]
open MvPolynomial ArtinGaloisNs3042 PolynomialRingsNs MatrixLinearNs2160 PolynomialRingsNs1172
open PolynomialRingsNs1172.C (matrixLinearDef_1116)
variable {M κ : ℕ} {K : Type} [Field K] (e : Fin (κ + 1) ↪ Fin (M + 1)) (n : Fin (M + 1) → K)
theorem sum_lt_lem_88 {P : ArtinGaloisNs1316 (κ + 1) K} {m : ℕ} (h : P.IsHomogeneous m) : (idealSumDef e n P).IsHomogeneous m :=
  one_mul m ▸ h.aeval _ fun i => by
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) i <;> simp only [Fin.cons_zero, Fin.cons_succ]
    exacts [isHomogeneous_X _ _, .sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ i, isHomogeneous_X _ _]
theorem sum_eq_lem_302 (x : Fin (M + 1) → K) (P : ArtinGaloisNs1316 (κ + 1) K) :
    eval x (idealSumDef e n P) = eval (Fin.cons (x (e 0)) (Fin.cons (∑ i, n i * x i) fun j => x (e j.succ))) P :=
  (aeval_bind₁ x _ P).trans (congrArg (aeval · P) (_root_.funext (Fin.cases (by simp) (Fin.cases (by simp) fun _ => by simp))))
theorem ideal_eq_zero_lem_10 (w : Fin (κ + 1) → K) (P : ArtinGaloisNs1316 (κ + 1) K) : eval w (polynomialRingsDef_188 P) = eval (Fin.cons 1 w) P :=
  (aeval_bind₁ w _ P).trans (congrArg (aeval · P) (_root_.funext (Fin.cases (by simp) fun _ => by simp)))
theorem polynomial_rings_eq_of_ideal_lem {I : Ideal (ArtinGaloisNs1316 M K)} (h : ∀ P : ArtinGaloisNs1316 κ K, rename e P ∈ I → P = 0) : X (e 0) ∉ I := fun m =>
  X_ne_zero 0 (h (X 0) (by rwa [rename_X]))
theorem polynomial_rings_eq_lem_3176 (fr : MvpolyPolyCoeffStruct60) : IsPolynomialRingsNeZeroPred44 := fun M κ δ D σ b ⟨one, p, a, a0, sp⟩ => by
  obtain ⟨L, _, _, x, hx⟩ := TensorLiouvilleTellNs.gen D.prime
  have hf := fun N d u => ((fr ArtinGaloisStruct462 N d).1 u).1
  have h0 := polynomial_rings_eq_of_ideal_lem _ p.ind
  have hA := fun i => sum_lt_lem_88 σ.e (b ∘ σ.n) (hf _ _ (b ∘ σ.a i))
  have hE := fun i => ((hA i).mul (isHomogeneous_X _ (σ.e 0))).sub ((hA (σ.e 0)).mul (isHomogeneous_X _ i))
  have hH := (p.key _ _ (hf _ _ _)).2 dvd_rfl
  have x1 : x (σ.e 0) ≠ 0 := fun z => h0 ((hx _).1 ((aeval_X _ _).trans z))
  have mem : ∀ {P m}, P.IsHomogeneous m → (σ.IsSumExistsPred2 b P ↔ P ∈ D.I) := fun {P m} h => by
    rw [PolynomialRingsNs1658.IsSumExistsPred2, show bind₁ (fun i => polynomialRingsDef_188 (σ.A b i)) P = polynomialRingsDef_188 (aeval (σ.A b) P) from (comp_aeval_apply _ polynomialRingsDef_188 P).symm,
      ← p.key _ _ (h.aeval _ fun _ => hf _ _ _), ← hx, ← hx, comp_aeval_apply, comp_aeval_apply,
      show (fun i => aeval x (idealSumDef σ.e (b ∘ σ.n) (σ.A b i))) = (aeval x (σ.π b (σ.A b (σ.e 0))) / x (σ.e 0)) • x from _root_.funext fun i => by
        have := (hx _).2 (p.eq i)
        rw [map_sub, map_mul, map_mul, aeval_X, aeval_X, sub_eq_zero] at this
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← this, mul_div_cancel_right₀ _ x1],
      TensorLiouvilleTellNs.supp_deg_mem_lem h, mul_eq_zero_iff_left (pow_ne_zero _ (div_ne_zero (mt (hx _).1 p.off) x1))]
  have mF : ∀ {P m}, P.IsHomogeneous m → (σ.IsSumExistsPred2 b (bind₁ (σ.F b) P) ↔ P ∈ D.I) := fun {P m} h => by
    refine (mem (h.aeval _ fun _ => hf _ _ _)).trans (Iff.trans ?_ ⟨TensorLiouvilleTellNs.matrix_linear_prop_of_mvpoly_poly_lem_2 D.prime D.hom D.artin_galois_eq_lem_1890 (two_pos.trans_le D.two).ne' D.maps D.nd,
      D.maps P⟩)
    rw [← hx, ← hx, comp_aeval_apply, aeval_bind₁, show (fun i => aeval x (σ.F b i)) = algebraMap ArtinGaloisStruct462 L a • fun i => aeval x (D.F i) from
      _root_.funext fun i => by simpa [sub_eq_zero] using (hx _).2 (sp i).1, TensorLiouvilleTellNs.supp_deg_mem_lem h,
      mul_eq_zero_iff_left (pow_ne_zero _ ((map_ne_zero _).2 a0))]
  refine ⟨⟨one, p.complex_analytic_eq_zero_of_mvpoly_poly_lem_12, mt (mem (isHomogeneous_X _ _)).1 h0, fun j => ?_, (mF (sum_lt_lem_88 _ _ (hf _ _ _))).2 hH, fun i => (mF (hE i)).2 (p.eq i),
    fun m => (D.prime.mem_or_mem ((mF ((isHomogeneous_X _ _).mul (hA _))).1 m)).elim h0 p.off, fun i => (mem ((isHomogeneous_X_pow _ _).sub
      (.sum _ _ _ fun l _ => (hf _ _ _).mul (hf _ _ _)))).2 (sp i).2⟩, hA _, fun z m matrix_linear_mem_lem_1776 z0 => ?_⟩
  · simpa [polynomialRingsDef_188] using (p.key (σ.A b (σ.e j.succ) * X 0 - σ.A b (σ.e 0) * X j.succ.succ) _ (((hf _ _ _).mul (isHomogeneous_X _ _)).sub
      ((hf _ _ _).mul (isHomogeneous_X _ _)))).1 (by simpa [idealSumDef] using p.eq (σ.e j.succ))
  have v : ∀ R, eval (Fin.cons (∑ i, (b ∘ σ.n) i * z i) fun j => z (σ.e j.succ)) (polynomialRingsDef_188 R) = eval z (σ.π b R) := fun R => by
    rw [ideal_eq_zero_lem_10, sum_eq_lem_302, matrix_linear_mem_lem_1776]
  refine ⟨_, (v _).trans (TensorLiouvilleTellNs.ArtinGaloisNs2186.ev m hH), (v _).trans_ne z0, fun i => ?_⟩
  have := TensorLiouvilleTellNs.ArtinGaloisNs2186.ev m (p.eq i)
  rwa [map_sub, map_mul, map_mul, eval_X, eval_X, matrix_linear_mem_lem_1776, mul_one, sub_eq_zero, ← v, ← v] at this
end CoreArithmeticNs1970.M.MatrixLinearNs2794
