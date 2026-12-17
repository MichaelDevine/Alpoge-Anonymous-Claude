import Proofs.MvPolynomial.MvpolyMatrixAlgHom13
import Proofs.MvPolynomial.MvpolyPolyFinset26

section

noncomputable section
namespace aux_sym_4781.AuxNs6450
open aux_sym_5167 aux_sym_5167.AuxNs191 MvPolynomial

private theorem ne_zero_of_mvpoly_lem_27 {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : AuxNs477 d F) : F
    ≠ 0 := by
  rintro rfl
  have h := hF.2
  rw [map_zero] at h
  exact not_squarefree_zero h

private theorem le_of_mvpoly_lem_34 (Φ : MvPolynomial (Fin 2) ℤ) : 0 ≤ aux_sym_9593 Φ :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem le_of_mvpoly_lem_94 {Φ : MvPolynomial (Fin 2) ℤ} (hΦ : Φ ≠ 0) : 1 ≤ aux_sym_9593 Φ := by
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hΦ)
  have h0 : Φ.coeff m ≠ 0 := MvPolynomial.mem_support_iff.1 hm
  have h1 : (1 : ℝ) ≤ |(Φ.coeff m : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs h0
  exact h1.trans (Finset.single_le_sum (f := fun m => |(Φ.coeff m : ℝ)|) (fun _ _ => abs_nonneg _)
      hm)

private theorem aux_eq_lem_15519 (x : ℤ) : ∃ s : ℤ, |s| = 1 ∧ s * |x| = x := by
  rcases le_total 0 x with h | h
  · exact ⟨1, by simp, by rw [abs_of_nonneg h, one_mul]⟩
  · exact ⟨-1, by simp, by rw [abs_of_nonpos h]; ring⟩

theorem mvpoly_le_lem_298 {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : AuxNs477 d F) {x y : ℤ}
    (hxy : IsCoprime x y) :
    ∃ (G : MvPolynomial (Fin 2) ℤ) (u v : ℤ), AuxNs477 d G ∧ aux_sym_9593 G ≤ aux_sym_9593 F ∧ 0 ≤ u ∧ u ≤ v ∧
      v = max |x| |y| ∧ IsCoprime u v ∧ aux_sym_2598 G u v = aux_sym_2598 F x y := by
  obtain ⟨s, hs, hsx⟩ := aux_eq_lem_15519 x
  obtain ⟨r, hr, h_step_52497⟩ := aux_eq_lem_15519 y
  have aux_sym_6395 : s * r = 1 ∨ s * r = -1 := by
    have h : |s * r| = 1 := by rw [abs_mul, hs, hr, one_mul]
    exact (abs_eq zero_le_one).mp h
  obtain ⟨a, b, hab⟩ := hxy
  rcases le_total |x| |y| with h | h
  · refine ⟨mvpolyDef_183 s 0 0 r F, |x|, |y|, of_mvpoly_lem_177 ?_ hF, ?_, abs_nonneg x, h,
      (max_eq_right h).symm, ⟨a * s, b * r, by linear_combination hab + a * hsx + b * h_step_52497⟩, ?_⟩
    · rcases aux_sym_6395 with h1 | h1
      · left; linear_combination h1
      · right; linear_combination h1
    · simpa [hs, hr] using le_of_mvpoly_lem_45 s 0 0 r hF.1
    · rw [eq_of_mvpoly_lem_96]
      simp only [zero_mul, add_zero, zero_add, hsx, h_step_52497]
  · refine ⟨mvpolyDef_183 0 s r 0 F, |y|, |x|, of_mvpoly_lem_177 ?_ hF, ?_, abs_nonneg y, h,
      (max_eq_left h).symm, ⟨b * r, a * s, by linear_combination hab + a * hsx + b * h_step_52497⟩, ?_⟩
    · rcases aux_sym_6395 with h1 | h1
      · right; linear_combination -h1
      · left; linear_combination -h1
    · simpa [hs, hr] using le_of_mvpoly_lem_45 0 s r 0 hF.1
    · rw [eq_of_mvpoly_lem_96]
      simp only [zero_mul, add_zero, zero_add, hsx, h_step_52497]

theorem log_le_lem_231 {d C : ℕ} {L L' H : ℝ} (hL : 1 ≤ L) (hL' : 0 < L') (hle : L' ≤ ((d : ℝ) +
    2) ^ d * L)
    (hH : ((C : ℝ) + 1) * ((d : ℝ) + 2) ^ 2 * (1 + Real.log L) ≤ H) : (C : ℝ) * (1 + Real.log L') ≤
        H := by
  have aux_sym_5417 : Real.log L' ≤ d * Real.log ((d : ℝ) + 2) + Real.log L := by
    have h := Real.log_le_log hL' hle
    rwa [Real.log_mul (by positivity) (by linarith : (0 : ℝ) < L).ne', Real.log_pow] at h
  have hlg : Real.log ((d : ℝ) + 2) ≤ (d : ℝ) + 1 := by
    have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (d : ℝ) + 2)
    linarith
  have hℓ : 0 ≤ Real.log L := Real.log_nonneg hL
  have aux_sym_6653 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hdl : (d : ℝ) * Real.log ((d : ℝ) + 2) ≤ d * ((d : ℝ) + 1) := mul_le_mul_of_nonneg_left hlg
      aux_sym_6653
  have hq : 0 ≤ (((d : ℝ) + 2) ^ 2 - 1) * Real.log L := mul_nonneg (by nlinarith) hℓ
  have hX : 1 + Real.log L' ≤ ((d : ℝ) + 2) ^ 2 * (1 + Real.log L) := by nlinarith
  have h_step_54353 : 0 ≤ ((d : ℝ) + 2) ^ 2 * (1 + Real.log L) := by positivity
  have aux_sym_9176 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  calc (C : ℝ) * (1 + Real.log L') ≤ (C : ℝ) * (((d : ℝ) + 2) ^ 2 * (1 + Real.log L)) :=
        mul_le_mul_of_nonneg_left hX aux_sym_9176
    _ ≤ ((C : ℝ) + 1) * ((d : ℝ) + 2) ^ 2 * (1 + Real.log L) := by nlinarith
    _ ≤ H := hH

theorem aux_lem_31936 : mvpolyDef_91 := by
  intro d C κ _ hPos F hF
  unfold auxDef_2045
  intro x y hxy aux_sym_8036 h_step_16030
  obtain ⟨G, u, v, hG, h_step_22934, hu, huv, aux_sym_6589, hcop, aux_sym_398⟩ := mvpoly_le_lem_298 hF hxy
  obtain ⟨j, hj1, h_step_4516, hj⟩ := ne_zero_of_mvpoly_lem_2 hG
  have hF' : AuxNs477 d (mvpolyDef_183 (-(j : ℤ)) 1 1 0 G) := of_mvpoly_lem_177 (Or.inr (by ring)) hG
  have h_step_42554 : aux_sym_2598 (mvpolyDef_183 (-(j : ℤ)) 1 1 0 G) 1 0 ≠ 0 := by
    rw [eq_of_mvpoly_lem_96]
    simpa using hj
  have hxv : |x| ≤ v := aux_sym_6589 ▸ le_max_left _ _
  have hyv : |y| ≤ v := aux_sym_6589 ▸ le_max_right _ _
  have aux_sym_10642 : 0 < v := by
    rcases lt_or_ge 0 v with h0 | h0
    · exact h0
    exfalso
    have hx0 : x = 0 := abs_nonpos_iff.mp (hxv.trans h0)
    have hy0 : y = 0 := abs_nonpos_iff.mp (hyv.trans h0)
    subst hx0 hy0
    exact not_isCoprime_zero_zero hxy
  have h_step_32404 : (1 : ℤ) ≤ j := by exact_mod_cast hj1
  have h_step_53974 : (j : ℤ) ≤ d + 1 := by exact_mod_cast h_step_4516
  have aux_sym_6653 : (0 : ℤ) ≤ d := Nat.cast_nonneg d
  have hw : v ≤ u + j * v := by nlinarith
  have hw' : u + j * v ≤ (d + 2) * v := by nlinarith
  have h_step_35309 : IsCoprime v (u + j * v) := by
    obtain ⟨a, b, hab⟩ := hcop
    exact ⟨b - a * j, a, by linear_combination hab⟩
  have aux_sym_1515 : aux_sym_2598 (mvpolyDef_183 (-(j : ℤ)) 1 1 0 G) v (u + j * v) = aux_sym_2598 F x y := by
    rw [eq_of_mvpoly_lem_96, ← aux_sym_398]
    congr 1 <;> ring
  have h_step_51169 : 1 ≤ aux_sym_9593 F := le_of_mvpoly_lem_94 (ne_zero_of_mvpoly_lem_27 hF)
  have h_step_18805 : 0 < aux_sym_9593 (mvpolyDef_183 (-(j : ℤ)) 1 1 0 G) :=
    lt_of_lt_of_le one_pos (le_of_mvpoly_lem_94 (ne_zero_of_mvpoly_lem_27 hF'))
  have h_step_36174 : aux_sym_9593 (mvpolyDef_183 (-(j : ℤ)) 1 1 0 G) ≤ ((d : ℝ) + 2) ^ d * aux_sym_9593 F := by
    have hmax : max (|-(j : ℤ)| + |1|) (|1| + |0|) ≤ (d : ℤ) + 2 := by
      apply max_le <;> simp <;> omega
    have h_step_41221 : (0 : ℤ) ≤ max (|-(j : ℤ)| + |1|) (|1| + |0|) := le_max_of_le_right (by positivity)
    have h2 : ((max (|-(j : ℤ)| + |1|) (|1| + |0|) : ℤ) : ℝ) ≤ (d : ℝ) + 2 := by exact_mod_cast hmax
    have h3 : (0 : ℝ) ≤ ((max (|-(j : ℤ)| + |1|) (|1| + |0|) : ℤ) : ℝ) := by exact_mod_cast h_step_41221
    calc aux_sym_9593 (mvpolyDef_183 (-(j : ℤ)) 1 1 0 G)
        ≤ ((max (|-(j : ℤ)| + |1|) (|1| + |0|) : ℤ) : ℝ) ^ d * aux_sym_9593 G := le_of_mvpoly_lem_45 _ _ _ _ hG.1
      _ ≤ ((d : ℝ) + 2) ^ d * aux_sym_9593 F :=
        mul_le_mul (pow_le_pow_left₀ h3 h2 d) h_step_22934 (le_of_mvpoly_lem_34 G) (by positivity)
  have h_step_9562 : auxDef_10087 x y = (v : ℝ) := by
    simp only [auxDef_10087, aux_sym_6589, Int.cast_max, Int.cast_abs]
  have h_step_45126 : ((auxDef_12041 C d : ℕ) : ℝ) = ((C : ℝ) + 1) * ((d : ℝ) + 2) ^ 2 := by
    unfold auxDef_12041
    push_cast
    ring
  rw [h_step_45126, h_step_9562] at h_step_16030
  have h_step_25227 : (v : ℝ) ≤ ((u + (j : ℤ) * v : ℤ) : ℝ) := by exact_mod_cast hw
  have aux_sym_2099 : min (v : ℝ) ((u + (j : ℤ) * v : ℤ) : ℝ) = v := min_eq_left h_step_25227
  have hC : (C : ℝ) * (1 + Real.log (aux_sym_9593 (mvpolyDef_183 (-(j : ℤ)) 1 1 0 G))) ≤
      Real.log (min (v : ℝ) ((u + (j : ℤ) * v : ℤ) : ℝ)) := by
    rw [aux_sym_2099]
    exact log_le_lem_231 h_step_51169 h_step_18805 h_step_36174 h_step_16030
  have hpos := hPos (mvpolyDef_183 (-(j : ℤ)) 1 1 0 G) hF' h_step_42554
  unfold auxDef_6770 at hpos
  have key := hpos v (u + j * v) aux_sym_10642 (by linarith) h_step_35309 (by nlinarith) hw' (by rw [aux_sym_1515]; exact
      aux_sym_8036)
    hC
  simp only [aux_sym_2099, aux_sym_1515] at key
  rw [sub_zero, h_step_9562]
  exact key

end aux_sym_4781.AuxNs6450
