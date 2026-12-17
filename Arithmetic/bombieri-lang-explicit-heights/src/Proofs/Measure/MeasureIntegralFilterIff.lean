module

public import Proofs.Measure.MeasureIntegralMatrix9
public import Proofs.Measure.MeasureMatrixDetEq3
public import Proofs.Finset.FinsetSum5
import Proofs.Measure.MeasureIntegralFilterEq2
import Proofs.Measure.MeasureMatrixFilter5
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
  refine and_congr_right fun h => and_congr_right fun _ => ⟨fun h' => h' _ (lt_add_one _), fun h' a ha => ?_⟩
  have : (R : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  exact le_bot_iff.1 ((h a).le.trans ((y.anti (by exact_mod_cast this)).trans h'.le))
theorem AuxNs3783.box {L : Type} [aux_sym_7861 L] {y z : aux_sym_6440 L} {δ R R' : ℝ} (hδ : 0 < δ) (hy : AuxNs3783 y δ R) (hz : AuxNs3783 z δ R') :
    AuxNs3783 (y ⊞₂ z) δ (R + R') := by
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [hy.aux_lem_3057 hδ hz, hy.aux_lem_3057 hδ hz, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  · rw [aux_sym_6440.aux_lem_27740]
    refine top_le_iff.1 (le_iInf₂ fun c hc => le_iSup_of_le (-R) (le_inf hy.2.1.ge (hz.2.1.ge.trans (z.anti ?_))))
    linarith [Set.mem_Iio.1 hc]
  · obtain ⟨c, h₁, h₂⟩ := exists_between ha
    rw [aux_sym_6440.aux_lem_27740]
    refine le_bot_iff.1 (iInf₂_le_of_le c h₂ (iSup_le fun b => ?_))
    rcases lt_or_ge R b with h | h
    · exact inf_le_of_left_le (hy.2.2 b h).le
    · exact inf_le_of_right_le (hz.2.2 _ (by linarith)).le
theorem AuxNs3783.aux_lem_27740 {L : Type} [aux_sym_7861 L] {y z : aux_sym_6440 L} {δ R : ℝ} (hδ : 0 < δ) (hy : AuxNs3783 y δ R) (hz : AuxNs3783 z δ R)
    (i : ℤ) : (y ⊞₂ z).step (i * δ) =
      (Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j => y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ) := by
  rw [hy.aux_lem_3057 hδ hz, mul_div_cancel_right₀ _ hδ.ne', Int.ceil_intCast, AuxNs278.conv]
theorem AuxNs3783.integral_lem_8 {L : Type} [aux_sym_7861 L] {y : aux_sym_6440 L} {δ R : ℝ} (hδ : 0 < δ) (hy : AuxNs3783 y δ R) (χ : L → ℝ)
    (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) {r : ℕ} (hr : R ≤ r * δ) :
    ∫ a, χ (y.step a) = δ * ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, χ (y.step (i * δ)) := by
  obtain ⟨hY, htop⟩ := hy.aux_eq_lem_10484 hδ (Nat.floor_le_of_le ((div_le_iff₀ hδ).2 hr))
  rw [← integral_sum_eq_of_finset_lem_2 hδ (fun i => χ (y.step (i * δ))) _ fun i hi => ?_]
  · simp only [← hy.aux_lem_115]
  · rcases not_and_or.1 (mt Finset.mem_Ioc.2 hi) with h | h
    · rw [top_le_iff.1 (htop.ge.trans (hY.anti (not_lt.1 h))), h₁]
    · rw [hY.bot i (not_le.1 h), h₀]

namespace aux_sym_279
variable {A : aux_sym_279} (ℓ : Nat.Primes) {y z : A.M.F} {δ R : ℝ}
theorem aux_le_lem_7000 (y z : A.M.F) : 0 ≤ A.aux_sym_139 ℓ y z := integral_nonneg fun _ => ENNReal.toReal_nonneg

private def ennrealNnrealFinsetDef (y z : A.M.F) (c : ℝ) : ℝ≥0∞ :=
  ⨅ s : Finset ℝ, (A.pl ℓ).T.rel (A.aux_sym_2528 ℓ ((y ⊞₂ z).step c)) (s.sup fun a => A.aux_sym_2528 ℓ (y.step a ⊓ z.step (c - a)))

private theorem aux_lem_28346 (y z : A.M.F) : A.aux_sym_139 ℓ y z = ∫ c, (ennrealNnrealFinsetDef ℓ y z c).toReal := rfl

private theorem aux_eq_lem_9046 {y' z' : A.M.F} {φ ψ : ℝ → ℝ} (θ : ℝ ≃o ℝ) (hφ : Function.Surjective φ)
    (hy : ∀ a, y'.step a = y.step (φ a)) (hz : ∀ b, z'.step b = z.step (ψ b))
    (h : ∀ c a, ψ (c - a) = θ c - φ a) (c : ℝ) : ennrealNnrealFinsetDef ℓ y' z' c = ennrealNnrealFinsetDef ℓ y z (θ c) := by
  simp only [ennrealNnrealFinsetDef, aux_sym_6440.aux_eq_lem_3363 θ hφ hy hz h, hy, hz, h]
  exact finset_i_inf_eq_lem _ (fun a => A.aux_sym_2528 ℓ (y.step a ⊓ z.step (θ c - a))) hφ

private theorem aux_lem_17667 (hδ : 0 < δ) (hy : AuxNs3783 y δ R) (hz : AuxNs3783 z δ R) (c : ℝ) : ennrealNnrealFinsetDef ℓ y z c =
    (auxDef_12078 ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) ⌈c / δ⌉).aux_sym_294 ℓ := by
  classical
  rw [ennrealNnrealFinsetDef, AuxNs6153.aux_sym_294, aux_eq_lem_1751, ← hy.aux_lem_3057 hδ hz]
  refine le_antisymm (iInf_le_of_le ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).image fun j : ℤ => j * δ) ?_)
    (le_iInf fun s => (A.pl ℓ).T.aux_le_lem_9646 _ (Finset.sup_le fun a _ => ?_))
  · simp only [finset_eq_lem_117, Finset.sup_image, Function.comp_def, hz.aux_eq_lem_13257 hδ, le_refl]
  · refine ((A.aux_sym_2528 ℓ).mono (hy.aux_le_lem_3455 hδ c a)).trans ?_
    rw [hz.aux_eq_lem_13257 hδ, aux_eq_lem_9675]
    exact (AuxNs278.aux_le_lem_2601 (aux_lem_4001 (hy.aux_eq_lem_10484 hδ le_rfl).1) (aux_lem_4001 (hz.aux_eq_lem_10484 hδ le_rfl).1).anti _ _).2 ℓ

private theorem finset_sum_eq_lem_101 (hδ : 0 < δ) (hy : AuxNs3783 y δ R) (hz : AuxNs3783 z δ R) :
    A.aux_sym_139 ℓ y z = δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊),
      ((auxDef_12078 ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).aux_sym_294 ℓ).toReal := by
  obtain ⟨hY, hy'⟩ := hy.aux_eq_lem_10484 hδ le_rfl
  obtain ⟨aux_sym_5944, hz'⟩ := hz.aux_eq_lem_10484 hδ le_rfl
  simp only [aux_lem_28346, aux_lem_17667 ℓ hδ hy hz]
  refine integral_sum_eq_of_finset_lem_2 hδ (fun i => ((auxDef_12078 _ _ _ i).aux_sym_294 ℓ).toReal) _ fun i hi => ?_
  refine (congrArg _ ((A.pl ℓ).T.aux_sym_7315 ?_)).trans ENNReal.toReal_zero
  rcases not_and_or.1 (mt Finset.mem_Ioc.2 hi) with h | h
  · refine le_trans ?_ ((AuxNs278.aux_le_lem_2601 (aux_lem_4001 hY) (aux_lem_4001 aux_sym_5944).anti i (-⌊R / δ⌋₊)).2 ℓ)
    exact le_inf ((A.aux_sym_2528 ℓ).mono (le_top.trans hy'.ge))
      ((A.aux_sym_2528 ℓ).mono (le_top.trans (hz'.ge.trans (aux_sym_5944.anti (by omega)))))
  · rw [aux_eq_lem_1751, AuxNs278.aux_eq_lem_10877 aux_sym_5944 (not_le.1 h), aux_eq_lem_7196]
    exact bot_le

private theorem finset_lem_67 (hδ : 0 < δ) (hy : AuxNs3783 y δ R) (hz : AuxNs3783 z δ R) (i : ℤ) :
    (auxDef_12078 ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).aux_sym_294 ℓ =
      (A.pl ℓ).T.rel (A.aux_sym_2528 ℓ ((y ⊞₂ z).step (i * δ))) ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j =>
        A.aux_sym_2528 ℓ (y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ))) := by
  rw [AuxNs6153.aux_sym_294, aux_eq_lem_1751, finset_eq_lem_117, hy.aux_lem_27740 hδ hz, AuxNs278.conv]

theorem aux_eq_lem_3577 (y z : A.M.F) (c c' : ℝ) : A.aux_sym_139 ℓ (y.aux_sym_366 c) (z.aux_sym_366 c') = A.aux_sym_139 ℓ y z := by
  have h := aux_eq_lem_9046 ℓ (y := y) (z := z) (OrderIso.subRight (c + c')) (Equiv.subRight c).surjective
    (y.aux_sym_3903 c) (z.aux_sym_3903 c') fun a b => by simp; ring
  simp only [aux_lem_28346, h]
  exact integral_sub_right_eq_self (fun a => (ennrealNnrealFinsetDef ℓ y z a).toReal) (c + c')

theorem eq_of_nnreal_lem_59 (ξ : ℝ≥0) (y z : A.M.F) : A.aux_sym_139 ℓ (ξ • y) (ξ • z) = ξ * A.aux_sym_139 ℓ y z := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [aux_sym_10020.zero_smul', aux_sym_10020.zero_smul', finset_sum_eq_lem_101 ℓ one_pos AuxNs3783.aux_sym_256 AuxNs3783.aux_sym_256]
    simp
  have hpos : (0 : ℝ) < ξ := NNReal.coe_pos.2 hξ.pos
  have h := aux_eq_lem_9046 ℓ (y := y) (z := z) (OrderIso.divRight₀ (ξ : ℝ) hpos)
    (OrderIso.divRight₀ (ξ : ℝ) hpos).surjective (aux_sym_6440.aux_sym_10291 hξ y) (aux_sym_6440.aux_sym_10291 hξ z) fun a b => sub_div a b _
  simp only [aux_lem_28346, h]
  exact (Measure.integral_comp_div (fun a => (ennrealNnrealFinsetDef ℓ y z a).toReal) ξ).trans (by rw [abs_of_pos hpos, smul_eq_mul])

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

private theorem aux_lem_17652 (aux_sym_10730 : A.AuxNs1526 y) (aux_sym_403 : A.AuxNs1526 z) (i : ℤ) :
    (auxDef_12078 ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).aux_sym_8606 :=
  aux_lem_14852 d (fun _ => ⟨aux_sym_10730.2 _, aux_sym_403.2 _⟩) i

private theorem finset_sum_mem_of_log_lem (hδ : 0 < δ) (aux_sym_10730 : A.AuxNs1526 y) (aux_sym_403 : A.AuxNs1526 z) (hy : AuxNs3783 y δ R) (hz : AuxNs3783 z δ R)
    {w : Nat.Primes → ℝ} {c : ℝ} (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    HasSum (fun ℓ => w ℓ * A.aux_sym_139 ℓ y z) (δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊), ∑' ℓ, w ℓ *
      ((auxDef_12078 ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).aux_sym_294 ℓ).toReal) := by
  refine ((hasSum_sum fun i _ => ((d.aux_lem_17652 aux_sym_10730 aux_sym_403 i).fin.of_log_lem hw).hasSum).mul_left δ).congr_fun
    fun ℓ => ?_
  rw [finset_sum_eq_lem_101 ℓ hδ hy hz, mul_left_comm, Finset.mul_sum _ _ (w ℓ)]

theorem finset_ne_lem_4 (hδ : 0 < δ) (aux_sym_10730 : A.AuxNs1526 y) (aux_sym_403 : A.AuxNs1526 z) (hy : AuxNs3783 y δ R) (hz : AuxNs3783 z δ R)
    (ℓ : Nat.Primes) (i : ℤ) : (A.pl ℓ).T.rel (A.aux_sym_2528 ℓ ((y ⊞₂ z).step (i * δ)))
      ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j =>
        A.aux_sym_2528 ℓ (y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ))) ≠ ∞ :=
  finset_lem_67 ℓ hδ hy hz i ▸ (d.aux_lem_17652 aux_sym_10730 aux_sym_403 i).fin.aux_lem_149 ℓ
theorem log_lem_53 (hδ : 0 < δ) (aux_sym_10730 : A.AuxNs1526 y) (aux_sym_403 : A.AuxNs1526 z) (hy : AuxNs3783 y δ R) (hz : AuxNs3783 z δ R) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.aux_sym_139 ℓ y z :=
  (d.finset_sum_mem_of_log_lem hδ aux_sym_10730 aux_sym_403 hy hz (c := 1) fun ℓ => by
    rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]).summable

theorem aux_decl_418 (hδ : 0 < δ) (hR : δ ≤ R) (aux_sym_10730 : A.AuxNs1526 y) (aux_sym_403 : A.AuxNs1526 z) (hy : AuxNs3783 y δ R) (hz : AuxNs3783 z δ R)
    (χ : A.M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (w : Nat.Primes → ℝ) (c : ℝ) (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ)
    (e : ℝ) (he : 0 ≤ e) (hχ : ∀ S S', A.AuxNs457 S → A.AuxNs457 S' →
      χ S + χ S' + ∑' ℓ, w ℓ * A.auxDef_9267 ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) :
    δ * ∑ i ∈ Finset.Ioc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊, (χ (y.step (i * δ)) + χ (z.step (i * δ))) +
        ∑' ℓ, w ℓ * A.aux_sym_139 ℓ y z - 24 * R * Real.log (2 * R / δ) * e ≤
      δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊), χ ((y ⊞₂ z).step (i * δ)) := by
  obtain ⟨hY, hy'⟩ := hy.aux_eq_lem_10484 hδ le_rfl
  obtain ⟨aux_sym_5944, hz'⟩ := hz.aux_eq_lem_10484 hδ le_rfl
  obtain ⟨q, hq, h_step_40890⟩ := log_le_lem_560 ((one_le_div hδ).2 hR)
  have h_step_18200 := finset_sum_le_of_log_lem d hY aux_sym_5944 hq (hy'.trans hz'.symm) (fun _ => ⟨aux_sym_10730.2 _, aux_sym_403.2 _⟩) χ h₀ hw hχ
  have aux_sym_6613 : δ * (2 ^ q * (q + 1) * e) ≤ 24 * R * Real.log (2 * R / δ) * e := by
    calc δ * (2 ^ q * (q + 1) * e) ≤ δ * (24 * (R / δ) * Real.log (2 * (R / δ)) * e) := by gcongr
      _ = _ := by rw [mul_div_assoc 2]; field_simp
  have := mul_le_mul_of_nonneg_left h_step_18200 hδ.le
  simp only [(d.finset_sum_mem_of_log_lem hδ aux_sym_10730 aux_sym_403 hy hz hw).tsum_eq, hy.aux_lem_27740 hδ hz]
  simp only [AuxNs278.conv, mul_sub, mul_add] at this
  linarith

end AuxNs273
end aux_sym_4249
