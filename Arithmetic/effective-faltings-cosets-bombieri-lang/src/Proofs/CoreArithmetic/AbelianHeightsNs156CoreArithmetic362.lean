module
public import Proofs.AbelianHeights.AbelianHeightsNs156CoreArithmeticNs3112

@[expose] public section

namespace Corollaries.AbelianHeightsNs156

open Arithmetic2.V.EffectiveForm

variable {G : ℕ → ℕ} {g i : ℕ} {x y : ℚ}

private theorem core_arithmetic_prop_lem_362 (hG : CoreArithmeticNs3170 G) (hx : AbelianHeightsFieldNs6 (G^[i] g) x) {j : ℕ} (hij : i ≤ j) :
    AbelianHeightsFieldNs6 (G^[j] g) x :=
  hx.mono (hG.core_arithmetic_le_lem_2330 hij le_rfl)

private theorem core_arithmetic_prop_lem_3876 (hG : CoreArithmeticNs3170 G) (hx : AbelianHeightsFieldNs6 (G^[i] g) x)
    (hy : AbelianHeightsFieldNs6 (G^[i] g) y) : AbelianHeightsFieldNs6 (G^[i + 1] g) (x * y) :=
  (hx.mul hy).mono (hG.tensor_liouville_le_lem_8 le_rfl le_rfl)

private theorem core_arithmetic_prop_lem_720 (hG : CoreArithmeticNs3170 G) (hx : AbelianHeightsFieldNs6 (G^[i] g) x) :
    AbelianHeightsFieldNs6 (G^[i + 1] g) (x ^ 2) := by
  rw [sq]
  exact core_arithmetic_prop_lem_3876 hG hx hx

private theorem core_arithmetic_prop_lem_954 (hG : CoreArithmeticNs3170 G) (hx : AbelianHeightsFieldNs6 (G^[i] g) x)
    (hy : AbelianHeightsFieldNs6 (G^[i] g) y) : AbelianHeightsFieldNs6 (G^[i + 1] g) (x / y) :=
  (hx.core_arithmetic_eq_lem_300 hy).mono (hG.tensor_liouville_le_lem_8 le_rfl le_rfl)

private theorem core_arithmetic_prop_lem_2694 (hG : CoreArithmeticNs3170 G) (hx : AbelianHeightsFieldNs6 (G^[i] g) x)
    (hy : AbelianHeightsFieldNs6 (G^[i] g) y) : AbelianHeightsFieldNs6 (G^[i + 2] g) (x + y) := by
  refine (hx.add hy).mono ?_
  have h := hG.log_le_lem_14 (hG.tensor_liouville_le_lem_8 (i := i) (b := g) (x := G^[i] g) (y := G^[i] g) le_rfl le_rfl)
    (hG.tensor_liouville_le_lem_8 (i := i) (b := g) (x := G^[i] g) (y := G^[i] g) le_rfl le_rfl)
  rw [mul_assoc, two_mul]
  exact h

private theorem core_arithmetic_prop_lem_168 (hG : CoreArithmeticNs3170 G) (hx : AbelianHeightsFieldNs6 (G^[i] g) x)
    (hy : AbelianHeightsFieldNs6 (G^[i] g) y) : AbelianHeightsFieldNs6 (G^[i + 2] g) (x - y) := by
  rw [sub_eq_add_neg]
  exact core_arithmetic_prop_lem_2694 hG hx hy.mvpoly_poly_eq_lem_14

private theorem core_arithmetic_prop_lem_2466 (hG : CoreArithmeticNs3170 G) {n : ℕ} (hn : n ≤ 999) :
    AbelianHeightsFieldNs6 (G^[2] g) n :=
  (AbelianHeightsFieldNs6.natCast n).mono ((by omega : n + 1 ≤ 1000).trans (hG.core_arithmetic_le_lem_2840 g))

private theorem abs_le_lem_16 (p q : ℂ) : dist p q ^ 2 = (p.re - q.re) ^ 2 + (p.im - q.im) ^ 2 := by
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

private theorem core_arithmetic_eq_lem_8132 (u₀ u₁ z o : ℂ) :
    (2 * dist u₀ u₁ ^ 2 * (dist z u₀ ^ 2 + dist o u₀ ^ 2 - dist z o ^ 2) -
        (dist z u₀ ^ 2 + dist u₀ u₁ ^ 2 - dist z u₁ ^ 2) *
          (dist o u₀ ^ 2 + dist u₀ u₁ ^ 2 - dist o u₁ ^ 2)) ^ 2 =
      (4 * dist z u₀ ^ 2 * dist u₀ u₁ ^ 2 - (dist z u₀ ^ 2 + dist u₀ u₁ ^ 2 - dist z u₁ ^ 2) ^ 2) *
        (4 * dist o u₀ ^ 2 * dist u₀ u₁ ^ 2 -
          (dist o u₀ ^ 2 + dist u₀ u₁ ^ 2 - dist o u₁ ^ 2) ^ 2) := by
  simp only [abs_le_lem_16]
  ring

theorem core_arithmetic_eq_lem_22724 : IsAbelianHeightsEqPred226 := by
  rintro G G' hGG' g u₀ u₁ z o coeff_ne_zero_of_val_lem ⟨e, he, hde⟩ ⟨a, ha, hda⟩ ⟨c, hc, hdc⟩ ⟨b, hb, hdb⟩
    ⟨d, hd, h_diff_on_diff_hyp_6⟩ ⟨t, hdt⟩
  have hG := hGG'.1
  have he0 : e ≠ 0 := by
    rintro rfl
    exact coeff_ne_zero_of_val_lem (dist_eq_zero.1 (by exact_mod_cast hde))
  set A := a ^ 2 + e ^ 2 - c ^ 2 with hA
  set B := b ^ 2 + e ^ 2 - d ^ 2 with hB
  set P := (4 * a ^ 2 * e ^ 2 - A ^ 2) * (4 * b ^ 2 * e ^ 2 - B ^ 2) with hP
  set Q := 2 * e ^ 2 * (a ^ 2 + b ^ 2 - t ^ 2) - A * B with hQ
  have hQP : Q ^ 2 = P := by
    have h := core_arithmetic_eq_lem_8132 u₀ u₁ z o
    rw [hde, hda, hdc, hdb, h_diff_on_diff_hyp_6, hdt] at h
    exact_mod_cast h
  have ht : t ^ 2 = a ^ 2 + b ^ 2 - (A * B + Q) / (2 * e ^ 2) := by
    rw [hQ]
    field_simp
    ring
  have hsq {x : ℚ} (hx : AbelianHeightsFieldNs6 g x) : AbelianHeightsFieldNs6 (G^[1] g) (x ^ 2) :=
    core_arithmetic_prop_lem_720 (i := 0) hG hx
  have val_fld_918 : AbelianHeightsFieldNs6 (G^[5] g) A :=
    core_arithmetic_prop_lem_168 hG (core_arithmetic_prop_lem_2694 hG (hsq ha) (hsq he))
      (core_arithmetic_prop_lem_362 hG (hsq hc) (by norm_num))
  have val_fld_2448 : AbelianHeightsFieldNs6 (G^[5] g) B :=
    core_arithmetic_prop_lem_168 hG (core_arithmetic_prop_lem_2694 hG (hsq hb) (hsq he))
      (core_arithmetic_prop_lem_362 hG (hsq hd) (by norm_num))
  have h4 : AbelianHeightsFieldNs6 (G^[5] g) 4 :=
    core_arithmetic_prop_lem_362 hG (core_arithmetic_prop_lem_2466 (n := 4) hG (by norm_num)) (by norm_num)
  have hfac {x X : ℚ} (hx : AbelianHeightsFieldNs6 g x) (hX : AbelianHeightsFieldNs6 (G^[5] g) X) :
      AbelianHeightsFieldNs6 (G^[8] g) (4 * x ^ 2 * e ^ 2 - X ^ 2) := by
    rw [mul_assoc]
    exact core_arithmetic_prop_lem_168 hG (core_arithmetic_prop_lem_3876 hG h4
      (core_arithmetic_prop_lem_362 hG (core_arithmetic_prop_lem_3876 hG (hsq hx) (hsq he)) (by norm_num))) (core_arithmetic_prop_lem_720 hG hX)
  have h_step_hyp_62746 : AbelianHeightsFieldNs6 (G^[9] g) Q := by
    refine AbelianHeightsFieldNs6.abelian_heights_eq_lem_2888 ?_
    rw [hQP, hP]
    exact core_arithmetic_prop_lem_3876 hG (hfac ha val_fld_918) (hfac hb val_fld_2448)
  have hnum : AbelianHeightsFieldNs6 (G^[11] g) (A * B + Q) :=
    core_arithmetic_prop_lem_2694 hG (core_arithmetic_prop_lem_362 hG (core_arithmetic_prop_lem_3876 hG val_fld_918 val_fld_2448) (by norm_num)) h_step_hyp_62746
  have hden : AbelianHeightsFieldNs6 (G^[11] g) (2 * e ^ 2) := by
    refine core_arithmetic_prop_lem_362 hG (core_arithmetic_prop_lem_3876 hG (core_arithmetic_prop_lem_2466 (n := 2) hG (by norm_num))
      (core_arithmetic_prop_lem_362 hG (hsq he) (by norm_num))) (by norm_num)
  have h_le_hyp_13384 : AbelianHeightsFieldNs6 (G^[14] g) t := by
    refine AbelianHeightsFieldNs6.abelian_heights_eq_lem_2888 ?_
    rw [ht]
    exact core_arithmetic_prop_lem_168 hG (core_arithmetic_prop_lem_362 hG (core_arithmetic_prop_lem_2694 hG (hsq ha) (hsq hb)) (by norm_num))
      (core_arithmetic_prop_lem_954 hG hnum hden)
  exact ⟨t, h_le_hyp_13384.mono (hGG'.le le_rfl (by norm_num)), hdt⟩

end Corollaries.AbelianHeightsNs156
