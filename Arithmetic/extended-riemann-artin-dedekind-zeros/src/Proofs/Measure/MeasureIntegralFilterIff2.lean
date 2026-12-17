module

public import Proofs.Measure.MeasureIntegralMatrix9
public import Proofs.Measure.MeasureMatrixDetEq11
public import Proofs.Finset.FinsetSum29
import Proofs.Measure.MeasureIntegralFilterEq8
import Proofs.Measure.MeasureMatrixFilter16
import Proofs.General.AuxModule21

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355

theorem aux_iff_lem_984 {K : Type} [Field K] {M : aux_sym_3844.{0} K} {y : M.F} {R : ℕ} :
    AuxNs3783 y 1 R ↔ aux_sym_10033.AuxNs2652 y R := by
  simp only [AuxNs3783, aux_sym_10033.AuxNs2652, div_one, one_mul]
  refine and_congr_right fun h => and_congr_right fun _ =>
    ⟨fun h' => h' _ (by linarith), fun h' a ha => ?_⟩
  have h1 : (R : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  rw [h a, eq_bot_iff, ← h']
  exact y.anti (by exact_mod_cast h1)
theorem AuxNs3783.box {L : Type} [aux_sym_7861 L] {y z : aux_sym_6440 L} {δ R R' : ℝ} (hδ : 0 < δ) (hy : AuxNs3783 y δ R)
    (hz : AuxNs3783 z δ R') : AuxNs3783 (y ⊞₂ z) δ (R + R') := by
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · simp only [AuxNs3783.aux_lem_3057 hδ hy hz, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  · rw [eq_top_iff, aux_sym_6440.aux_lem_27740]
    refine le_iInf₂ fun c hc => le_iSup_of_le (-R) ?_
    simp only [hy.2.1, top_inf_eq]
    exact hz.2.1.symm.trans_le (z.anti (by linarith [Set.mem_Iio.1 hc]))
  · obtain ⟨c, hc, hca⟩ := exists_between ha
    rw [aux_sym_6440.aux_lem_27740, eq_bot_iff]
    refine (iInf₂_le c hca).trans (iSup_le fun b => ?_)
    rcases lt_or_ge R b with h | h
    · simp [hy.2.2 b h]
    · simp [hz.2.2 (c - b) (by linarith)]
theorem AuxNs3783.aux_lem_27740 {L : Type} [aux_sym_7861 L] {y z : aux_sym_6440 L} {δ R : ℝ} (hδ : 0 < δ) (hy : AuxNs3783 y δ R)
    (hz : AuxNs3783 z δ R)
    (i : ℤ) : (y ⊞₂ z).step (i * δ) =
      (Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j => y.step (j * δ) ⊓ z.step ((i - j : ℤ) *
          δ) := by
  rw [AuxNs3783.aux_lem_3057 hδ hy hz, mul_div_cancel_right₀ _ hδ.ne', Int.ceil_intCast]; rfl
theorem AuxNs3783.integral_lem_8 {L : Type} [aux_sym_7861 L] {y : aux_sym_6440 L} {δ R : ℝ} (hδ : 0 < δ) (hy : AuxNs3783 y δ
    R) (χ : L → ℝ)
    (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) {r : ℕ} (hr : R ≤ r * δ) :
    ∫ a, χ (y.step a) = δ * ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, χ (y.step (i * δ)) := by
  refine (congrArg _ (funext fun a => congrArg χ (hy.aux_lem_115 a))).trans
    (integral_sum_eq_of_finset_lem_2 hδ (fun i : ℤ => χ (y.step (i * δ))) _ fun i hi => ?_)
  rw [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hi
  rcases hi with hi | hi
  · have : (i : ℝ) ≤ -r := by exact_mod_cast hi
    rw [eq_top_iff.2 (hy.2.1.symm.trans_le (y.anti (by nlinarith))), h₁]
  · have : (r : ℝ) < i := by exact_mod_cast hi
    rw [hy.2.2 _ (by nlinarith), h₀]

namespace aux_sym_279
variable {A : aux_sym_279} (ℓ : Nat.Primes) {y z : A.M.F} {δ R : ℝ}
theorem aux_le_lem_7000 (y z : A.M.F) : 0 ≤ A.aux_sym_139 ℓ y z :=
  integral_nonneg fun _ => ENNReal.toReal_nonneg

private def ennrealNnrealFinsetDef (y z : A.M.F) (c : ℝ) : ℝ≥0∞ :=
  ⨅ s : Finset ℝ, (A.pl ℓ).T.rel (A.aux_sym_2528 ℓ ((y ⊞₂ z).step c)) (s.sup fun a => A.aux_sym_2528 ℓ (y.step a ⊓
      z.step (c - a)))

private theorem aux_lem_28346 (y z : A.M.F) : A.aux_sym_139 ℓ y z = ∫ c, (ennrealNnrealFinsetDef ℓ y z c).toReal := rfl

private theorem aux_eq_lem_9046 {y' z' : A.M.F} {φ ψ : ℝ → ℝ} (θ : ℝ ≃o ℝ) (hφ : Function.Surjective φ)
    (hy : ∀ a, y'.step a = y.step (φ a)) (hz : ∀ b, z'.step b = z.step (ψ b))
    (h : ∀ c a, ψ (c - a) = θ c - φ a) (c : ℝ) : ennrealNnrealFinsetDef ℓ y' z' c = ennrealNnrealFinsetDef ℓ y z (θ c) := by
  simp only [ennrealNnrealFinsetDef, hy, hz, h, aux_sym_6440.aux_eq_lem_3363 θ hφ hy hz h]
  exact finset_i_inf_eq_lem (fun S => (A.pl ℓ).T.rel _ S)
    (fun b => A.aux_sym_2528 ℓ (y.step b ⊓ z.step (θ c - b))) hφ

private theorem finset_sum_eq_lem_101 (hδ : 0 < δ) (hy : AuxNs3783 y δ R) (hz : AuxNs3783 z δ R) :
    A.aux_sym_139 ℓ y z = δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊),
      ((auxDef_12078 ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).aux_sym_294 ℓ).toReal := by
  have hY := hy.aux_eq_lem_10484 hδ le_rfl
  have aux_sym_5944 := hz.aux_eq_lem_10484 hδ le_rfl
  refine (congrArg _ (funext fun c => congrArg ENNReal.toReal ?_)).trans
    (integral_sum_eq_of_finset_lem_2 hδ (fun i => ((auxDef_12078 ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step
        (j * δ)) i).aux_sym_294 ℓ).toReal) _ fun i hi => ?_)
  · rw [AuxNs3783.aux_lem_3057 hδ hy hz, AuxNs6153.aux_sym_294, aux_eq_lem_1751]
    refine le_antisymm (iInf_le_of_le ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).image fun j : ℤ =>
        (j : ℝ) * δ)
      (le_of_eq ?_)) (le_iInf fun s => (A.pl ℓ).T.aux_le_lem_9646 _ (Finset.sup_le fun a _ => ?_))
    · rw [Finset.sup_image, finset_eq_lem_117]; simp only [Function.comp_def, hz.aux_eq_lem_13257 hδ c]
    · refine ((A.aux_sym_2528 ℓ).mono (AuxNs3783.aux_le_lem_3455 hδ hy c a)).trans ?_
      rw [hz.aux_eq_lem_13257 hδ c, aux_eq_lem_9675]
      exact (AuxNs278.aux_le_lem_2601 (aux_lem_4001 hY.1) (aux_lem_4001 aux_sym_5944.1).anti ⌈c / δ⌉ ⌈a / δ⌉).2 ℓ
  rw [Finset.mem_Ioc, not_and_or] at hi
  rw [AuxNs6153.aux_sym_294, aux_eq_lem_1751, (A.pl ℓ).T.aux_sym_7315, ENNReal.toReal_zero]
  rcases hi with hi | hi
  · have hz' : z.step ((i - -(⌊R / δ⌋₊ : ℤ) : ℤ) * δ) = ⊤ :=
      eq_top_iff.2 (aux_sym_5944.2.symm.trans_le (aux_sym_5944.1.anti (by omega)))
    rw [finset_eq_lem_117]
    refine ((A.aux_sym_2528 ℓ).mono le_top).trans (le_of_eq_of_le ?_ (Finset.le_sup (Finset.mem_Icc.2
        ⟨le_rfl, by omega⟩)))
    simp only [hY.2, hz', inf_idem]
  · rw [AuxNs278.aux_eq_lem_10877 aux_sym_5944.1 (by omega), aux_eq_lem_7196]
    exact bot_le

private theorem finset_lem_67 (hδ : 0 < δ) (hy : AuxNs3783 y δ R) (hz : AuxNs3783 z δ R) (i : ℤ) :
    (auxDef_12078 ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).aux_sym_294 ℓ = (A.pl
        ℓ).T.rel (A.aux_sym_2528 ℓ ((y ⊞₂ z).step (i * δ)))
      ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j => A.aux_sym_2528 ℓ (y.step (j * δ) ⊓ z.step ((i -
          j : ℤ) * δ))) := by
  rw [AuxNs6153.aux_sym_294, aux_eq_lem_1751, finset_eq_lem_117, AuxNs3783.aux_lem_27740 hδ hy hz] <;> rfl

theorem aux_eq_lem_3577 (y z : A.M.F) (c c' : ℝ) : A.aux_sym_139 ℓ (y.aux_sym_366 c) (z.aux_sym_366 c') = A.aux_sym_139 ℓ y
    z := by
  simp_rw [aux_lem_28346, aux_eq_lem_9046 ℓ (OrderIso.subRight (c + c')) (OrderIso.subRight c).surjective
      (aux_sym_6440.aux_sym_3903 y c)
    (aux_sym_6440.aux_sym_3903 z c') fun x a => show x - a - c' = x - (c + c') - (a - c) by ring]
  exact integral_sub_right_eq_self (fun x => (ennrealNnrealFinsetDef ℓ y z x).toReal) (c + c')

theorem eq_of_nnreal_lem_59 (ξ : ℝ≥0) (y z : A.M.F) : A.aux_sym_139 ℓ (ξ • y) (ξ • z) = ξ * A.aux_sym_139 ℓ y z := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [aux_sym_6440.aux_eq_lem_22, aux_sym_6440.aux_eq_lem_4879, ← aux_sym_6440.aux_eq_lem_274, finset_sum_eq_lem_101 ℓ one_pos AuxNs3783.aux_sym_256
      AuxNs3783.aux_sym_256]
  have h_step_26704 : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
  simp_rw [aux_lem_28346, aux_eq_lem_9046 ℓ (OrderIso.divRight₀ (ξ : ℝ) h_step_26704) (OrderIso.divRight₀ (ξ : ℝ)
      h_step_26704).surjective
    (aux_sym_6440.aux_sym_10291 hξ y) (aux_sym_6440.aux_sym_10291 hξ z) fun x a => sub_div x a (ξ : ℝ)]
  refine (Measure.integral_comp_div (fun x => (ennrealNnrealFinsetDef ℓ y z x).toReal) ξ).trans ?_
  rw [abs_of_pos h_step_26704, smul_eq_mul]

theorem finset_sum_eq_lem_149 (hδ : 0 < δ) (hy : AuxNs3783 y δ R) (hz : AuxNs3783 z δ R) :
    A.aux_sym_139 ℓ y z = δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊),
      ((A.pl ℓ).T.rel (A.aux_sym_2528 ℓ ((y ⊞₂ z).step (i * δ)))
        ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j =>
          A.aux_sym_2528 ℓ (y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ)))).toReal := by
  simp only [finset_sum_eq_lem_101 ℓ hδ hy hz, finset_lem_67 ℓ hδ hy hz]
end aux_sym_279

namespace AuxNs273
variable {A : aux_sym_279} (d : AuxNs273 A) {y z : A.M.F} {δ R : ℝ}
include d
open aux_sym_279

private theorem aux_lem_17652 (δ R : ℝ) (aux_sym_10730 : A.AuxNs1526 y) (aux_sym_403 : A.AuxNs1526 z) (i : ℤ) :
    (auxDef_12078 ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).aux_sym_8606 :=
  aux_lem_14852 d (fun j => ⟨aux_sym_10730.2 _, aux_sym_403.2 _⟩) i

private theorem finset_sum_mem_of_log_lem (hδ : 0 < δ) (aux_sym_10730 : A.AuxNs1526 y) (aux_sym_403 : A.AuxNs1526 z) (hy : AuxNs3783 y δ R) (hz :
    AuxNs3783 z δ R)
    {w : Nat.Primes → ℝ} {c : ℝ} (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    HasSum (fun ℓ => w ℓ * A.aux_sym_139 ℓ y z) (δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊),
      ∑' ℓ, w ℓ * ((auxDef_12078 ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).aux_sym_294
          ℓ).toReal) := by
  convert (hasSum_sum (s := Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊)) fun i _ =>
    ((aux_lem_17652 d δ R aux_sym_10730 aux_sym_403 i).fin.of_log_lem hw).hasSum).mul_left δ using 1
  funext ℓ
  simp only [finset_sum_eq_lem_101 ℓ hδ hy hz, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem finset_ne_lem_4 (hδ : 0 < δ) (aux_sym_10730 : A.AuxNs1526 y) (aux_sym_403 : A.AuxNs1526 z) (hy : AuxNs3783 y δ R) 
    (hz : AuxNs3783 z δ R) (ℓ : Nat.Primes) (i : ℤ) : (A.pl ℓ).T.rel (A.aux_sym_2528 ℓ ((y ⊞₂ z).step (i * δ)))
      ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j =>
        A.aux_sym_2528 ℓ (y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ))) ≠ ∞ := by
  rw [← finset_lem_67 ℓ hδ hy hz]
  exact (aux_lem_17652 d _ _ aux_sym_10730 aux_sym_403 i).fin.aux_lem_149 ℓ

theorem log_lem_53 (hδ : 0 < δ) (aux_sym_10730 : A.AuxNs1526 y) (aux_sym_403 : A.AuxNs1526 z) (hy : AuxNs3783 y δ R) 
    (hz : AuxNs3783 z δ R) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.aux_sym_139 ℓ y z := by
  exact (finset_sum_mem_of_log_lem d hδ aux_sym_10730 aux_sym_403 hy hz (c := 1) fun ℓ => by
    rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]).summable

theorem aux_decl_418 (hδ : 0 < δ) (hR : δ ≤ R) (aux_sym_10730 : A.AuxNs1526 y) (aux_sym_403 : A.AuxNs1526 z) (hy : AuxNs3783 y δ R) (hz :
    AuxNs3783 z δ R)
    (χ : A.M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (w : Nat.Primes → ℝ) (c : ℝ) (hw : ∀ ℓ, |w ℓ| ≤ c *
        Real.log ℓ)
    (e : ℝ) (he : 0 ≤ e) (hχ : ∀ S S', A.AuxNs457 S → A.AuxNs457 S' →
      χ S + χ S' + ∑' ℓ, w ℓ * A.auxDef_9267 ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) :
    δ * ∑ i ∈ Finset.Ioc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊, (χ (y.step (i * δ)) + χ (z.step (i * δ))) +
        ∑' ℓ, w ℓ * A.aux_sym_139 ℓ y z - 24 * R * Real.log (2 * R / δ) * e ≤
      δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊), χ ((y ⊞₂ z).step (i * δ)) := by
  obtain ⟨q, hq, hq'⟩ := log_le_lem_560 ((one_le_div hδ).2 hR)
  have hY := hy.aux_eq_lem_10484 hδ le_rfl
  have aux_sym_5944 := hz.aux_eq_lem_10484 hδ le_rfl
  have key := finset_sum_le_of_log_lem d hY.1 aux_sym_5944.1 hq (hY.2.trans aux_sym_5944.2.symm) (fun j => ⟨aux_sym_10730.2 _, aux_sym_403.2 _⟩)
      χ h₀ hw hχ
  have h2 : 24 * (R / δ) * Real.log (2 * (R / δ)) * (δ * e) = 24 * R * Real.log (2 * R / δ) * e :=
      by
    rw [← mul_div_assoc]; field_simp
  simp only [AuxNs278.conv] at key
  simp only [AuxNs3783.aux_lem_27740 hδ hy hz, (finset_sum_mem_of_log_lem d hδ aux_sym_10730 aux_sym_403 hy hz hw).tsum_eq]
  linarith [mul_le_mul_of_nonneg_left key hδ.le, mul_le_mul_of_nonneg_right hq' (mul_nonneg hδ.le
      he)]

end AuxNs273
end aux_sym_4249
