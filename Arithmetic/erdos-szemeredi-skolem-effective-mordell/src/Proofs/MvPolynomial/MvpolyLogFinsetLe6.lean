module
public import Proofs.MvPolynomial.MvpolyPrimeLog6
public import Proofs.MvPolynomial.MvpolyLogFinsetNeZero2

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191
open MvPolynomial

theorem le_of_mvpoly_lem_79 {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : AuxNs477 d F) : 1 ≤ aux_sym_9593 F := by
  have hF0 : F ≠ 0 := by
    rintro rfl
    have h := hF.2
    rw [map_zero] at h
    exact not_squarefree_zero h
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hF0)
  have h0 : F.coeff m ≠ 0 := MvPolynomial.mem_support_iff.1 hm
  have h1 : (1 : ℝ) ≤ |(F.coeff m : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs h0
  exact h1.trans (Finset.single_le_sum (f := fun m => |(F.coeff m : ℝ)|) (fun _ _ => abs_nonneg _) hm)

theorem aux_lem_10089 : mvpolyDef_211 := by
  intro n d C κ β _ hPos F hF x y hxy aux_sym_8036 h_step_16030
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
  have h_step_51169 : 1 ≤ aux_sym_9593 F := le_of_mvpoly_lem_79 hF
  have h_step_18805 : 0 < aux_sym_9593 (mvpolyDef_183 (-(j : ℤ)) 1 1 0 G) :=
    lt_of_lt_of_le one_pos (le_of_mvpoly_lem_79 hF')
  have h_step_30352 : 0 ≤ aux_sym_9593 G := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h_step_36174 : aux_sym_9593 (mvpolyDef_183 (-(j : ℤ)) 1 1 0 G) ≤ ((d : ℝ) + 2) ^ d * aux_sym_9593 F := by
    have hmax : max (|-(j : ℤ)| + |1|) (|1| + |0|) ≤ (d : ℤ) + 2 := by
      apply max_le <;> simp <;> omega
    have h_step_41221 : (0 : ℤ) ≤ max (|-(j : ℤ)| + |1|) (|1| + |0|) := le_max_of_le_right (by positivity)
    have h2 : ((max (|-(j : ℤ)| + |1|) (|1| + |0|) : ℤ) : ℝ) ≤ (d : ℝ) + 2 := by exact_mod_cast hmax
    have h3 : (0 : ℝ) ≤ ((max (|-(j : ℤ)| + |1|) (|1| + |0|) : ℤ) : ℝ) := by exact_mod_cast h_step_41221
    calc aux_sym_9593 (mvpolyDef_183 (-(j : ℤ)) 1 1 0 G)
        ≤ ((max (|-(j : ℤ)| + |1|) (|1| + |0|) : ℤ) : ℝ) ^ d * aux_sym_9593 G := le_of_mvpoly_lem_45 _ _ _ _ hG.1
      _ ≤ ((d : ℝ) + 2) ^ d * aux_sym_9593 F :=
        mul_le_mul (pow_le_pow_left₀ h3 h2 d) h_step_22934 h_step_30352 (by positivity)
  have h_step_9562 : auxDef_10087 x y = (v : ℝ) := by
    simp only [auxDef_10087, aux_sym_6589, Int.cast_max, Int.cast_abs]
  have h_step_45126 : ((auxDef_12041 C d : ℕ) : ℝ) = ((C : ℝ) + 1) * ((d : ℝ) + 2) ^ 2 := by
    unfold auxDef_12041
    push_cast
    ring
  rw [h_step_45126, h_step_9562] at h_step_16030
  rw [h_step_9562]
  have h_step_25227 : (v : ℝ) ≤ ((u + (j : ℤ) * v : ℤ) : ℝ) := by exact_mod_cast hw
  have aux_sym_2099 : min (v : ℝ) ((u + (j : ℤ) * v : ℤ) : ℝ) = v := min_eq_left h_step_25227
  have hC : (C : ℝ) * (1 + Real.log (aux_sym_9593 (mvpolyDef_183 (-(j : ℤ)) 1 1 0 G))) ≤
      Real.log (min (v : ℝ) ((u + (j : ℤ) * v : ℤ) : ℝ)) := by
    rw [aux_sym_2099]
    exact log_le_lem_231 h_step_51169 h_step_18805 h_step_36174 h_step_16030
  have key := hPos (mvpolyDef_183 (-(j : ℤ)) 1 1 0 G) hF' h_step_42554 v (u + j * v) aux_sym_10642 (by linarith) h_step_35309
    (by nlinarith) hw' (by rw [aux_sym_1515]; exact aux_sym_8036) hC
  rw [aux_sym_2099, aux_sym_1515] at key
  exact key

end aux_sym_5167.AuxNs191
