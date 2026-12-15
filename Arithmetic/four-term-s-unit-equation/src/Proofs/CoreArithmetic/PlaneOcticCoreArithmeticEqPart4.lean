import Proofs.WittSubspace.FieldWittSubspace646
import Proofs.AbelianHeights.PlaneOcticCoreArithmeticNs2126

noncomputable section

namespace Arithmetic2.PlaneOctic

open NumberField IsDedekindDomain Height Module Arithmetic2.LevelSeven Arithmetic2.LevelSeven.Field Arithmetic2.ArtinGaloisNs304 Arithmetic2.ArtinGaloisNs780

namespace CoreArithmeticNs2058

open Polynomial

theorem core_arithmetic_eq_zero_lem_614 {L : Type} [Field L] [CharZero L] (δ β γ A B C E : L) (hδ : δ ^ 2 = -2)
    (hβ : β ^ 8 = 4) (hγ : γ ^ 8 = 4) (e1 : δ * A ^ 2 - γ ^ 2 * B ^ 2 = δ * β * (C * E))
    (e2 : δ * C ^ 2 + β ^ 2 * E ^ 2 = δ * γ * (A * B)) :
    A ^ 8 + B ^ 8 + C ^ 8 + E ^ 8 = 0 := by
  have f1 : A ^ 2 + δ * γ ^ 2 / 2 * B ^ 2 - β * C * E = 0 := by
    linear_combination (-δ / 2) * e1 + (A ^ 2 - β * C * E) / 2 * hδ
  have f2 : C ^ 2 - δ * β ^ 2 / 2 * E ^ 2 - γ * A * B = 0 := by
    linear_combination (-δ / 2) * e2 + (C ^ 2 - γ * A * B) / 2 * hδ
  have g1 : A ^ 4 + δ * γ ^ 2 * A ^ 2 * B ^ 2 - γ ^ 4 / 2 * B ^ 4
      - β ^ 2 * C ^ 2 * E ^ 2 = 0 := by
    linear_combination (A ^ 2 + δ * γ ^ 2 / 2 * B ^ 2 + β * C * E) * f1
      - B ^ 4 * γ ^ 4 / 4 * hδ
  have g2 : C ^ 4 - δ * β ^ 2 * C ^ 2 * E ^ 2 - β ^ 4 / 2 * E ^ 4
      - γ ^ 2 * A ^ 2 * B ^ 2 = 0 := by
    linear_combination (C ^ 2 - δ * β ^ 2 / 2 * E ^ 2 + γ * A * B) * f2
      - E ^ 4 * β ^ 4 / 4 * hδ
  linear_combination
    (A ^ 4 - γ ^ 4 / 2 * B ^ 4 + β ^ 2 * C ^ 2 * E ^ 2 - δ * γ ^ 2 * A ^ 2 * B ^ 2) * g1
    + (C ^ 4 - β ^ 4 / 2 * E ^ 4 + γ ^ 2 * A ^ 2 * B ^ 2 + δ * β ^ 2 * C ^ 2 * E ^ 2) * g2
    + A ^ 4 * B ^ 4 * γ ^ 4 * hδ - B ^ 8 / 4 * hγ
    + C ^ 4 * E ^ 4 * β ^ 4 * hδ - E ^ 8 / 4 * hβ

theorem core_arithmetic_prop_lem_228 {L : Type} [Field L] [CharZero L] (δ β γ s κ r a b p y : L) (v : Fin 4 → L)
    (hδ : δ ^ 2 = -2) (hβ : β ^ 8 = 4) (hγ : γ ^ 8 = 4)
    (hs : s ^ 2 * δ = γ ^ 2) (hκ : 4 * s * κ = δ * γ) (hr : r ^ 2 * β ^ 2 = δ * κ)
    (ha : a ^ 2 * δ = -(κ * β ^ 2)) (hb : b ^ 2 * κ = β ^ 2)
    (hy : y ^ 2 = (p - a) * (p + a) * (p - b) * (p + b))
    (h0 : v 0 = s * β * (p * (r * y) + (β ^ 2 - κ * p ^ 2)))
    (h1 : v 1 = β * (p * (r * y) - (β ^ 2 - κ * p ^ 2)))
    (h2 : v 2 = 2 * s * (β ^ 2 - κ * p ^ 2) * p) (h3 : v 3 = 2 * s * β * (r * y)) :
    (δ * v 0 ^ 2 - γ ^ 2 * v 1 ^ 2 = δ * β * (v 2 * v 3) ∧
      δ * v 2 ^ 2 + β ^ 2 * v 3 ^ 2 = δ * γ * (v 0 * v 1)) ∧
      v 0 ^ 8 + v 1 ^ 8 + v 2 ^ 8 + v 3 ^ 8 = 0 := by
  have e1 : δ * v 0 ^ 2 - γ ^ 2 * v 1 ^ 2 = δ * β * (v 2 * v 3) := by
    rw [h0, h1, h2, h3]
    linear_combination β ^ 2 * (p * (r * y) - (β ^ 2 - κ * p ^ 2)) ^ 2 * hs
  have e2 : δ * v 2 ^ 2 + β ^ 2 * v 3 ^ 2 = δ * γ * (v 0 * v 1) := by
    rw [h0, h1, h2, h3]
    linear_combination β ^ 2 * r ^ 2 * s * (4 * β ^ 2 * s - δ * γ * p ^ 2) * hy
      - s * ((p - a) * (p + a) * (p - b) * (p + b)) * (δ * γ * p ^ 2 - 4 * β ^ 2 * s) * hr
      + κ * s * ((p - b) * (p + b)) * (δ * γ * p ^ 2 - 4 * β ^ 2 * s) * ha
      + s * (β ^ 2 * κ + δ * p ^ 2) * (δ * γ * p ^ 2 - 4 * β ^ 2 * s) * hb
      + s * (κ * p ^ 2 - β ^ 2) * (β ^ 4 + δ * p ^ 4) * hκ
  exact ⟨⟨e1, e2⟩, core_arithmetic_eq_zero_lem_614 δ β γ _ _ _ _ hδ hβ hγ e1 e2⟩

theorem core_arithmetic_ne_zero_lem_810 {k L : Type} [Field k] [Field L] [Algebra k L] {p : L}
    (hp : Transcendental k p) (Q : k[X]) (hQ : Q.eval 0 ≠ 0) : aeval p Q ≠ 0 :=
  fun h => hQ (by rw [transcendental_iff.1 hp Q h]; simp)

end CoreArithmeticNs2058

theorem CoreArithmeticNs2058 : IsAbelianHeightsEqPred940 := by
  intro h_eq_hyp_4846 h_step_hyp_42626 k _ _ _ δ β γ hδ hβ hγ
  have h_ne_zero_hyp_1696 : β ≠ 0 := by rintro rfl; norm_num at hβ
  have h_le_hyp_8336 : γ ≠ 0 := by rintro rfl; norm_num at hγ
  have prop_fld_1244 : δ ≠ 0 := by rintro rfl; norm_num at hδ
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (γ ^ 2 / δ) two_pos
  have hs' : s ^ 2 * δ = γ ^ 2 := by rw [hs]; field_simp
  have hs0 : s ≠ 0 := by
    rintro rfl
    apply h_le_hyp_8336
    have h : γ ^ 2 = 0 := by rw [← hs']; ring
    simpa using h
  obtain ⟨κ, hκ⟩ : ∃ κ : k, 4 * s * κ = δ * γ := ⟨δ * γ / (4 * s), by field_simp⟩
  have h_le_hyp_5262 : κ ≠ 0 := by
    rintro rfl
    apply mul_ne_zero prop_fld_1244 h_le_hyp_8336
    rw [← hκ]; ring
  have h_step_hyp_44066 : κ ^ 2 = -δ / 8 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 h_le_hyp_8336)
    linear_combination (-κ ^ 2) * hs' + δ / 16 * (4 * s * κ + δ * γ) * hκ
      + γ ^ 2 * δ / 16 * hδ
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (-(κ * β ^ 2) / δ) two_pos
  have ha' : a ^ 2 * δ = -(κ * β ^ 2) := by rw [ha]; field_simp
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (β ^ 2 / κ) two_pos
  have hb' : b ^ 2 * κ = β ^ 2 := by rw [hb]; field_simp
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (δ * κ / β ^ 2) two_pos
  have hr' : r ^ 2 * β ^ 2 = δ * κ := by rw [hr]; field_simp
  have ha0 : a ≠ 0 := by
    rintro rfl
    apply mul_ne_zero h_le_hyp_5262 (pow_ne_zero 2 h_ne_zero_hyp_1696)
    linear_combination ha'
  have polynomial_rings_eq_lem_496 : b ≠ 0 := by
    rintro rfl
    apply pow_ne_zero 2 h_ne_zero_hyp_1696
    linear_combination -hb'
  have hab : a ^ 2 ≠ b ^ 2 := by
    intro h
    have h7 : β ^ 2 * δ * 7 / 8 = 0 := by
      linear_combination κ * ha' - δ * hb' - δ * κ * h - β ^ 2 * h_step_hyp_44066
    simp [h_ne_zero_hyp_1696, prop_fld_1244] at h7
  have hinj : Function.Injective ![a, -a, b, -b] := by
    have h1 : a ≠ -a := fun h => ha0 (by linear_combination h / 2)
    have h2 : b ≠ -b := fun h => polynomial_rings_eq_lem_496 (by linear_combination h / 2)
    have h3 : a ≠ b := fun h => hab (by rw [h])
    have h4 : a ≠ -b := fun h => hab (by rw [h]; ring)
    have h5 : -a ≠ b := fun h => hab (by rw [← h]; ring)
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | (exfalso; simp [h1, h2, h1.symm, h2.symm, h3, h3.symm, h4, h4.symm, h5, h5.symm] at hij)
  set f : Polynomial k := ∏ i : Fin 4, (Polynomial.X - Polynomial.C (![a, -a, b, -b] i)) with hf
  have hsq : Squarefree f := (Polynomial.separable_prod_X_sub_C_iff.2 hinj).squarefree
  have IsPolyCoeffNatDegLePred6 : f.natDegree = 4 := by
    rw [hf, Polynomial.natDegree_finsetProd_X_sub_C_eq_card]; simp
  obtain ⟨L, _, _, p, y, h_mem_hyp_2010, h_step_hyp_4156⟩ := h_step_hyp_42626 k f hsq (by omega)
  have hgen : genus k L = 1 := by
    rw [h_eq_hyp_4846 k L f p y hsq (by omega) h_step_hyp_4156, IsPolyCoeffNatDegLePred6]
  have hy : y ^ 2 = (p - algebraMap k L a) * (p + algebraMap k L a) * (p - algebraMap k L b)
      * (p + algebraMap k L b) := by
    rw [h_step_hyp_4156.2.2.1, hf, map_prod]
    simp [Fin.prod_univ_four, sub_neg_eq_add]
  have hp : Transcendental k p := h_step_hyp_4156.1
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have mδ : algebraMap k L δ ^ 2 = -2 := by rw [← map_pow, hδ, map_neg, map_ofNat]
  have coreArithmeticDef_504 : algebraMap k L β ^ 8 = 4 := by rw [← map_pow, hβ, map_ofNat]
  have mγ : algebraMap k L γ ^ 8 = 4 := by rw [← map_pow, hγ, map_ofNat]
  have ms := congrArg (algebraMap k L) hs'
  have h_eq_hyp_7416 := congrArg (algebraMap k L) hκ
  have artin_galois_iff_lem_86 := congrArg (algebraMap k L) hr'
  have matrix_eq_lem_2602 := congrArg (algebraMap k L) ha'
  have coreArithmeticDef_2492 := congrArg (algebraMap k L) hb'
  simp only [map_mul, map_pow, map_neg, map_ofNat] at ms h_eq_hyp_7416 artin_galois_iff_lem_86 matrix_eq_lem_2602 coreArithmeticDef_2492
  obtain ⟨v, abs_sum_le_lem_246, hv1, matrix_linear_eq_lem_4296, h_log_le_hyp_782⟩ : ∃ v : Fin 4 → L,
      v 0 = algebraMap k L s * algebraMap k L β * (p * (algebraMap k L r * y)
        + (algebraMap k L β ^ 2 - algebraMap k L κ * p ^ 2)) ∧
      v 1 = algebraMap k L β * (p * (algebraMap k L r * y)
        - (algebraMap k L β ^ 2 - algebraMap k L κ * p ^ 2)) ∧
      v 2 = 2 * algebraMap k L s * (algebraMap k L β ^ 2 - algebraMap k L κ * p ^ 2) * p ∧
      v 3 = 2 * algebraMap k L s * algebraMap k L β * (algebraMap k L r * y) :=
    ⟨![_, _, _, _], rfl, rfl, rfl, rfl⟩
  obtain ⟨⟨e1, e2⟩, hsum⟩ :=
    CoreArithmeticNs2058.core_arithmetic_prop_lem_228 _ _ _ _ _ _ _ _ p y v mδ coreArithmeticDef_504 mγ
    ms h_eq_hyp_7416 artin_galois_iff_lem_86 matrix_eq_lem_2602 coreArithmeticDef_2492 hy abs_sum_le_lem_246 hv1 matrix_linear_eq_lem_4296 h_log_le_hyp_782
  refine ⟨L, inferInstance, inferInstance, v, h_mem_hyp_2010, hgen, ?_, ?_, ?_⟩
  · refine ⟨3, 2, fun halg => ?_⟩
    obtain ⟨c, hc⟩ := h_mem_hyp_2010.2 _ halg
    have hp0 : p ≠ 0 := hp.ne_zero
    have hD : algebraMap k L β ^ 2 - algebraMap k L κ * p ^ 2 ≠ 0 := by
      have := CoreArithmeticNs2058.core_arithmetic_ne_zero_lem_810 hp
        (Polynomial.C (β ^ 2) - Polynomial.C κ * Polynomial.X ^ 2) (by simp [h_ne_zero_hyp_1696])
      simpa using this
    have h2s : 2 * algebraMap k L s ≠ 0 := by simp [hs0]
    have h_submodule_mem_hyp_16 : v 2 ≠ 0 := by rw [matrix_linear_eq_lem_4296]; exact mul_ne_zero (mul_ne_zero h2s hD) hp0
    rw [eq_div_iff h_submodule_mem_hyp_16, matrix_linear_eq_lem_4296, h_log_le_hyp_782] at hc
    have heq : algebraMap k L β * (algebraMap k L r * y)
        = algebraMap k L c * ((algebraMap k L β ^ 2 - algebraMap k L κ * p ^ 2) * p) := by
      apply mul_left_cancel₀ h2s
      linear_combination -hc
    set P : Polynomial k := Polynomial.C (δ * κ) * ((Polynomial.X - Polynomial.C a)
        * (Polynomial.X + Polynomial.C a) * (Polynomial.X - Polynomial.C b)
        * (Polynomial.X + Polynomial.C b)) - Polynomial.C (c ^ 2)
        * (Polynomial.C (β ^ 2) - Polynomial.C κ * Polynomial.X ^ 2) ^ 2 * Polynomial.X ^ 2
      with hP
    apply CoreArithmeticNs2058.core_arithmetic_ne_zero_lem_810 hp P (by simp [hP, ha0, polynomial_rings_eq_lem_496, prop_fld_1244, h_le_hyp_5262])
    simp only [hP, map_sub, map_mul, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    linear_combination (-y ^ 2) * artin_galois_iff_lem_86 - algebraMap k L δ * algebraMap k L κ * hy
      + (algebraMap k L β * (algebraMap k L r * y)
        + algebraMap k L c * ((algebraMap k L β ^ 2 - algebraMap k L κ * p ^ 2) * p)) * heq
  · simp only [IsAbelianHeightsEqPred604, Algebra.smul_def, map_mul, map_pow]
    exact ⟨e1, e2⟩
  · rw [Fin.sum_univ_four]; exact hsum

end Arithmetic2.PlaneOctic
