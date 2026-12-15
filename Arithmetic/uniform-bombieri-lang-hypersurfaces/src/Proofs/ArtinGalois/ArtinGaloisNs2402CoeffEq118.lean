module
public import Proofs.WittSubspace.ArtinGaloisNs2402WittMvpoly6

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.WittSubspaceNs612.ArtinGaloisNs2402
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.V.WittSubspaceNs60

namespace ArtinGaloisNs2256

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι : Type}

omit [Fact p.Prime] in
theorem coeff_eq_lem_118 (hn : 0 < n) (x : ArtinGaloisNs1088 p ι K) (l : ι) :
    ev K (fun _ : ι => n) x ((threeSiteGhzOrWittVar p (fun _ : ι => n) K l).coeff 0) = (x l).coeff 0 := by
  rw [threeSiteGhzOrWittVar, WittVector.coeff_mk]
  simp only [hn, ↓reduceDIte]
  exact aeval_X _ _

omit [Fact p.Prime] in
theorem coeff_eq_of_mvpoly_poly_lem_286 (hn : 0 < n) (x : ArtinGaloisNs1088 p ι K) (f : MvPolynomial ι K) :
    ev K (fun _ : ι => n) x (IsPolynomialRingsExistsPred102 p (fun _ : ι => n) K f) = aeval (fun l => (x l).coeff 0 ^ p ^ (n - 1)) f := by
  have hc : (ev K (fun _ : ι => n) x).comp (IsPolynomialRingsExistsPred102 p (fun _ : ι => n) K) =
      aeval (fun l => (x l).coeff 0 ^ p ^ (n - 1)) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, IsPolynomialRingsExistsPred102, aeval_X, map_pow, aeval_X, coeff_eq_lem_118 hn]
  exact DFunLike.congr_fun hc f

theorem witt_coeff_eq_of_mvpoly_lem_12 (hn : 0 < n) (x : ArtinGaloisNs1088 p ι K) {α : Type} (g : α → ι) (P : MvPolynomial α (WittVector p K)) :
    ev K (fun _ : ι => n) x ((eval₂ (WittVector.map C) (fun l => threeSiteGhzOrWittVar p (fun _ : ι => n) K (g l)) P).coeff 0) =
      (eval (fun l => x (g l)) P).coeff 0 := by
  have hl := eval₂_comp_left ((ev K (fun _ : ι => n) x : CoreArithmeticNs16 K (fun _ : ι => n) →+* K).comp WittVector.constantCoeff)
    (WittVector.map C) (fun l => threeSiteGhzOrWittVar p (fun _ : ι => n) K (g l)) P
  have hr := eval₂_comp_left (WittVector.constantCoeff (p := p) (R := K)) (RingHom.id _) (fun l => x (g l)) P
  simp only [RingHom.comp_apply, WittVector.constantCoeff_apply] at hl hr
  refine hl.trans (Eq.trans ?_ hr.symm)
  congr 1
  · ext a
    simp [WittVector.map_coeff, ev]
  · funext l
    exact coeff_eq_lem_118 hn x (g l)

theorem coeff_ne_zero_of_mvpoly_poly_lem_2 {σ μ : Type} {mon : μ → σ →₀ ℕ} {κ : ℕ}
    (hsurj : ∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) {f : MvPolynomial σ K} (hf : f ≠ 0)
    (hh : f.IsHomogeneous κ) : (fun j => f.coeff (mon j)) ≠ 0 := by
  obtain ⟨s, hs⟩ := ne_zero_iff.1 hf
  have hd : Finsupp.degree s = κ := by
    by_contra coeff_ne_zero_of_val_lem
    exact hs (hh.coeff_eq_zero coeff_ne_zero_of_val_lem)
  obtain ⟨j, rfl⟩ := hsurj s hd
  exact fun hc => hs (congrFun hc j)

theorem sum_exists_of_matrix_det_lem_2 [CharP K p] {μ : Type} [Fintype μ] [DecidableEq μ] (m : ℕ) (Y : Matrix μ μ K)
    (hY : Y.det ≠ 0) {c : μ → K} (hc : c ≠ 0) : ∃ b, ∑ j, c j * Y b j ^ p ^ m ≠ 0 := by
  have : ExpChar K p := ExpChar.prime (Fact.out)
  set h_matrix_eq_hyp_14 := (iterateFrobenius K p m).mapMatrix Y
  have diff_det_eq_of_matrix_lem_6 : h_matrix_eq_hyp_14.det ≠ 0 := by
    rw [← RingHom.map_det, iterateFrobenius_def]
    exact pow_ne_zero _ hY
  by_contra core_arithmetic_eq_lem_7230
  push Not at core_arithmetic_eq_lem_7230
  refine diff_det_eq_of_matrix_lem_6 (Matrix.exists_mulVec_eq_zero_iff.1 ⟨c, hc, funext fun b => ?_⟩)
  rw [Matrix.mulVec, dotProduct, Pi.zero_apply, ← core_arithmetic_eq_lem_7230 b]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]
  simp [h_matrix_eq_hyp_14, iterateFrobenius_def]

end ArtinGaloisNs2256

open ArtinGaloisNs2256 in
theorem coeff_eq_lem_764 : ArtinGaloisNs2256 := by
  intro p _ K α β σ μ _ _ _ _ n d κ a' E den mon h G x hn h_step_hyp_18768 hsurj hh hx
  have h_step_hyp_40868 : ∀ f, ev K _ x (IsPolynomialRingsExistsPred102 p (fun _ : MvpolyPolyAbsStruct α β μ × Fin d => n) K f) =
      aeval (fun l => (x l).coeff 0 ^ p ^ (n - 1)) f := coeff_eq_of_mvpoly_poly_lem_286 hn x
  have hx' : ∀ i, (x (.inr (.inl 1), i)).coeff 0 ≠ 0 ∧ (eval (fun l => x (.inl (.inl l), i)) (den i)).coeff 0 ≠ 0 ∧
      (x (.inr (.inl 3), i)).coeff 0 ≠ 0 ∧
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0).det ≠ 0 := by
    intro i
    have hi := hx i
    rw [← WittVector.constantCoeff_apply, map_mul, map_mul, map_mul, RingHom.map_det] at hi
    simp only [mul_ne_zero_iff, WittVector.constantCoeff_apply] at hi
    refine ⟨hi.1.1.1, hi.1.1.2, hi.1.2, ?_⟩
    convert hi.2 using 2
    ext b j
    rfl
  have artin_galois_le_lem_3434 : ∀ i, ∃ b, ∑ j, (h i).coeff (mon j) * (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0 ^ p ^ (n - 1) ≠ 0 :=
    fun i => sum_exists_of_matrix_det_lem_2 (n - 1) _ (hx' i).2.2.2 (coeff_ne_zero_of_mvpoly_poly_lem_2 hsurj (hh i).1 (hh i).2)
  choose b hb using artin_galois_le_lem_3434
  refine ⟨b, ?_⟩
  simp only [wittMvpolyDef_32, prodWittMvpolyDef, wittMvpolyPolyDef_44, wittMvpolyPolyDef_86, mvpolyPolyDef_712, map_mul, map_prod, map_pow, map_sum, map_smul,
    h_step_hyp_40868, aeval_X, smul_eq_mul, witt_coeff_eq_of_mvpoly_lem_12 hn x]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (mul_ne_zero ?_ ?_))
    (Finset.prod_ne_zero_iff.2 fun i _ => mul_ne_zero (pow_ne_zero _ (hb i))
      (Finset.prod_ne_zero_iff.2 fun i' _ => pow_ne_zero _ (pow_ne_zero _ (hx' i').2.2.1)))
  · exact pow_ne_zero _ (hx' i).1
  · exact pow_ne_zero _ (hx' i).2.1

end Arithmetic2.Variants.WittSubspaceNs612.ArtinGaloisNs2402
