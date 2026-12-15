import Proofs.ArtinGalois.SharpFormLogPrimeEq
import Proofs.MatrixLinear.SharpFormPointPolynomialRingsLe

noncomputable section
namespace Arithmetic2.V.SharpForm
open NumberField Arithmetic2.CompleteVarieties

namespace CoreArithmeticNs1180

private theorem abelian_heights_prop_lem_288 {F : Type} [Field F] (𝒢 : Germ F) {a X L k L' k' : ℕ}
    (h : 𝒢.SchemesCurvesNs180 a X L k) (hL : L ≤ L') (hc : L' + sumDef_256 a k' ≤ L + sumDef_256 a k) :
    𝒢.SchemesCurvesNs180 a X L' k' :=
  ⟨h.1, h.2.1.trans hL, h.2.2.1, fun H hH hs =>
    h.2.2.2 H hH (core_arithmetic_le_lem_6308 (by have := h.2.2.1; omega) le_rfl (polynomial_rings_le_lem_1326 hc) hs)⟩

private theorem abs_ne_zero_lem {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) {y : K} (hy : y ∈ z.A)
    (hy' : y⁻¹ ∈ z.A) (h₀ : y ≠ 0) : z.val y⁻¹ = (z.val y)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  have h : (⟨y⁻¹, hy'⟩ : z.A) * ⟨y, hy⟩ = 1 := Subtype.ext (inv_mul_cancel₀ h₀)
  simp only [CoreArithmeticNs62.val, hy, hy', dite_true]
  rw [← map_mul, h, map_one]

private theorem core_arithmetic_le_lem_714 (hL : WittSubspaceNs188) {F : Type} [Field F] [NumberField F]
    (w : Place F) {N M : ℕ+} (h : (N : ℕ) ∣ (M : ℕ)) : w.bound N ≤ w.bound M := by
  obtain ⟨c, hc⟩ := h
  have hc₀ : 0 < c := Nat.pos_of_ne_zero fun h₀ => M.ne_zero (by rw [hc, h₀, mul_zero])
  have hM : M = N * ⟨c, hc₀⟩ := PNat.eq hc
  obtain ⟨h₁, h₂, -⟩ := (hL F).2.1 w N ⟨c, hc₀⟩
  obtain ⟨h₃, -⟩ := (hL F).2.1 w ⟨c, hc₀⟩ 1
  rw [hM, h₂]
  exact le_mul_of_one_le_right (zero_le_one.trans h₁) h₃

private theorem core_arithmetic_dvd_lem_88 {S S' : ℕ} (h : S ≤ S') : ((IsLogPrimeEqPred 1 S : ℕ+) : ℕ) ∣ (IsLogPrimeEqPred 1 S' : ℕ) := by
  change (1 * (2 ^ S).factorial) ^ S ∣ (1 * (2 ^ S').factorial) ^ S'
  rw [one_mul, one_mul]
  exact (pow_dvd_pow_of_dvd (Nat.factorial_dvd_factorial
    (Nat.pow_le_pow_right (n := 2) two_pos h)) S).trans (pow_dvd_pow _ h)

private theorem core_arithmetic_le_lem_4252 (a L : ℕ) : L + 1 + sumDef_256 a 4 ≤ L + sumDef_256 a 5 := by
  have hc : 1000 ≤ 1000 * (a + 1) := by omega
  have h₁ : 1 ≤ (1000 * (a + 1)) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have h₂ : (1000 * (a + 1)) ^ 4 * 2 ≤ (1000 * (a + 1)) ^ 5 := by
    rw [pow_succ]; exact Nat.mul_le_mul_left _ (by omega)
  simp only [sumDef_256]
  omega

end CoreArithmeticNs1180

open CoreArithmeticNs1180 in
theorem core_arithmetic_eq_lem_10016 : CoreArithmeticNs1180 := by
  intro hL hR hT F _ _ 𝒢 a L q s t h_le_hyp_4028 hq ht hO w
  obtain ⟨i₁, -⟩ := hO ⊤ fun c => ValuationSubring.mem_top _
  rcases isEmpty_or_nonempty (Fin s) with hs | hs
  · exact ⟨i₁, fun j => isEmptyElim j⟩
  choose φ hφ using fun i => Finite.exists_max fun j => w.norm (𝒢.z.val (t i j))
  have h₀ : 𝒢.SchemesCurvesNs180 a 2 L 0 :=
    abelian_heights_prop_lem_288 𝒢 h_le_hyp_4028 le_rfl (by simp only [sumDef_256, pow_zero, pow_one]; omega)
  have h₁ : 𝒢.SchemesCurvesNs180 a 2 (L + 1) 0 :=
    abelian_heights_prop_lem_288 𝒢 h_le_hyp_4028 (by omega) (by simp only [sumDef_256, pow_zero, pow_one]; omega)
  have h_step_hyp_28838 := fun i => (hR F 𝒢 a 2 L).2.2.2.2.1 (t i (φ i)) h₀ (ht i (φ i)).2
  obtain ⟨i₀, -, hi₀⟩ := hT F Empty (Fin q) 𝒢 a (L + 1) Empty.elim (fun i => (t i (φ i))⁻¹) h₁
    (by simpa using hq) (fun l => l.elim) (fun i => (h_step_hyp_28838 i).2)
    (fun O h_eq_hyp_4800 => by
      obtain ⟨i, hi⟩ := hO O h_eq_hyp_4800.1
      refine ⟨i, ?_⟩
      have hle : O.valuation (t i (φ i)) ≤ 1 := (O.valuation_le_one_iff _).2 (hi.2 _)
      calc (1 : _) = O.valuation (t i (φ i) * (t i (φ i))⁻¹) := by
            rw [mul_inv_cancel₀ (ht i (φ i)).1, map_one]
        _ = O.valuation (t i (φ i)) * O.valuation (t i (φ i))⁻¹ := map_mul _ _ _
        _ ≤ 1 * O.valuation (t i (φ i))⁻¹ := by gcongr
        _ = _ := one_mul _)
    w 1 (fun l => l.elim)
  have coeff_ne_zero_of_val_lem : 𝒢.z.val (t i₀ (φ i₀)) ≠ 0 := (h_step_hyp_28838 i₀).1 (ht i₀ (φ i₀)).1
  have zmodDef_48 : 𝒢.z.val (t i₀ (φ i₀))⁻¹ = (𝒢.z.val (t i₀ (φ i₀)))⁻¹ :=
    abs_ne_zero_lem 𝒢.z (ht i₀ (φ i₀)).2.1 (h_step_hyp_28838 i₀).2.1 (ht i₀ (φ i₀)).1
  obtain ⟨-, h_norm_hyp_80, sum_le_lem_332, witt_subspace_eq_zero_lem_174, -⟩ := (hL F).1 w (𝒢.z.val (t i₀ (φ i₀))) 0
  have hpos : 0 < w.norm (𝒢.z.val (t i₀ (φ i₀))) :=
    lt_of_le_of_ne sum_le_lem_332 fun h => coeff_ne_zero_of_val_lem (witt_subspace_eq_zero_lem_174.1 h.symm)
  rw [zmodDef_48, h_norm_hyp_80, ← div_eq_mul_inv, one_le_div hpos] at hi₀
  refine ⟨i₀, fun j => (hφ i₀ j).trans (hi₀.trans ?_)⟩
  exact core_arithmetic_le_lem_714 hL w (core_arithmetic_dvd_lem_88 (polynomial_rings_le_lem_1326 (core_arithmetic_le_lem_4252 a L)))

end Arithmetic2.V.SharpForm
