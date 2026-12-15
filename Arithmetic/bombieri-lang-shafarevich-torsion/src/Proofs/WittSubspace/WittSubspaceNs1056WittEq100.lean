import Proofs.WittSubspace.WittSubspaceNs1056WittSubspaceNs170

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.AllDegreesForm
open Arithmetic2.WittSubspaceNs82 (coreArithmeticDef_2142 wittSubmoduleWittDef)

namespace WittSubspaceNs170

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem witt_eq_lem_100 (θ : WittVector p K) (e : ℕ) (y : CoreArithmeticNs2806 r) (L U : WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m)))
    (Q : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) :
    ev K (primeDef_54 3 (m + 1)) ![L, threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K y, U] (ev K (primeDef_54 2 (m + 1)) (coreArithmeticDef_2142 p K m θ e) Q) =
      ev K (primeDef_54 2 (m + 1)) ![L, WittVector.map C θ * L + threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K y ^ e * U] Q := by
  set φ := ev K (primeDef_54 3 (m + 1)) ![L, threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K y, U]
  have h : ∀ l, WittVector.truncate (m + 1) (WittVector.map (φ : CoreArithmeticNs16 K (primeDef_54 3 (m + 1)) →+* CoreArithmeticNs16 K (matrixLinearDef_134 r m))
      (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K l)) = WittVector.truncate (m + 1) (![L, threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K y, U] l) :=
    fun l => witt_eq_lem_228 (dep := primeDef_54 3 (m + 1)) _ l
  have hC : WittVector.map (φ : CoreArithmeticNs16 K (primeDef_54 3 (m + 1)) →+* CoreArithmeticNs16 K (matrixLinearDef_134 r m)) (WittVector.map C θ) =
      WittVector.map C θ := by
    ext j
    simp [WittVector.map_coeff, φ, ev]
  rw [witt_eq_lem_238]
  refine DFunLike.congr_fun (combinatorics_graph_eq_of_supp_zmod_lem_2 fun l => ?_) Q
  fin_cases l
  · simpa [coreArithmeticDef_2142, ArtinGaloisNs1088.map] using h 0
  · have h0 : WittVector.truncate (m + 1) (WittVector.map (φ : CoreArithmeticNs16 K (primeDef_54 3 (m + 1)) →+* CoreArithmeticNs16 K (matrixLinearDef_134 r m))
        (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 0)) = WittVector.truncate (m + 1) L := h 0
    have h1 : WittVector.truncate (m + 1) (WittVector.map (φ : CoreArithmeticNs16 K (primeDef_54 3 (m + 1)) →+* CoreArithmeticNs16 K (matrixLinearDef_134 r m))
        (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 1)) = WittVector.truncate (m + 1) (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K y) := h 1
    have h2 : WittVector.truncate (m + 1) (WittVector.map (φ : CoreArithmeticNs16 K (primeDef_54 3 (m + 1)) →+* CoreArithmeticNs16 K (matrixLinearDef_134 r m))
        (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 2)) = WittVector.truncate (m + 1) U := h 2
    show WittVector.truncate (m + 1) (WittVector.map (φ : CoreArithmeticNs16 K (primeDef_54 3 (m + 1)) →+* CoreArithmeticNs16 K (matrixLinearDef_134 r m))
        (WittVector.map C θ * threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 0 +
          threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 1 ^ e * threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 2)) =
      WittVector.truncate (m + 1) (WittVector.map C θ * L + threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K y ^ e * U)
    simp only [map_add, map_mul, map_pow, hC, h0, h1, h2]

theorem witt_subspace_dvd_of_witt_lem_2 (y : CoreArithmeticNs2806 r) (L U : WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m))) {N : ℕ} {s : ℝ}
    {Q : CoreArithmeticNs16 K (primeDef_54 3 (m + 1))} (hQ : Q ∈ IsSubmoduleAbsLePred14 p K m s) (hs : (N : ℝ) ≤ s) :
    mvpolyPolyDef_868 p K r m y ^ N ∣ ev K (primeDef_54 3 (m + 1)) ![L, threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K y, U] Q := by
  have hb : mvpolyPolyDef_868 p K r m y ^ N = (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K y).coeff 0 ^ (p ^ m * N) := by
    rw [mvpolyPolyDef_868, IsPolynomialRingsExistsPred102, aeval_X, pow_mul]
    rfl
  rw [hb, ← Q.support_sum_monomial_coeff, map_sum]
  refine Finset.dvd_sum fun a ha => ?_
  have hN : p ^ m * N ≤ a (submoduleDef_8 m) := by
    have h : s ≤ (a (submoduleDef_8 m) : ℝ) / (p : ℝ) ^ m := (mem_restrictSupport_iff K).1 hQ ha
    have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    have h' : (N : ℝ) * (p : ℝ) ^ m ≤ a (submoduleDef_8 m) := (le_div_iff₀ hp).1 (hs.trans h)
    rw [mul_comm]
    exact_mod_cast h'
  rw [ev, aeval_monomial]
  refine Dvd.dvd.mul_left ((pow_dvd_pow _ hN).trans ?_) _
  by_cases h0 : a (submoduleDef_8 m) = 0
  · simp [h0]
  · exact Finset.dvd_prod_of_mem (fun v => ((![L, threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K y, U] v.1.1).coeff v.1.2) ^ a v)
      (Finsupp.mem_support_iff.2 h0)

end WittSubspaceNs170

theorem witt_subspace_mem_lem_634 : WittSubspaceNs170 := by
  intro p _ K _ r m θ e g P I y L U N hP hN _
  have hQ : ev K _ (coreArithmeticDef_2142 p K m θ e) (D p K I P) ∈ IsSubmoduleAbsLePred14 p K m (g - (e + m + 1) * deg_ne_lem p 1 I) :=
    (Submodule.mem_iInf _).1 hP I
  obtain ⟨R, hR⟩ := WittSubspaceNs170.witt_subspace_dvd_of_witt_lem_2 y L U hQ hN
  exact ⟨R, by rw [← WittSubspaceNs170.witt_eq_lem_100, hR]⟩

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056
