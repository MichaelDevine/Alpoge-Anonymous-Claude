module
public import Proofs.AbelianHeights.ConvexMeasureNs20MvpolyPolyNat

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28.ConvexMeasureNs20
open MvPolynomial Arithmetic2.V.EffectiveForm Corollaries.CoreArithmeticNs1128 Arithmetic2.TorusFourierNs28.Frames2 Height

namespace AbelianHeightsNs68

theorem log_height_finrank_log_le_lem_4 {n : ℤ} {B : ℝ} (hB : 1 ≤ B) (h : |(n : ℝ)| ≤ B) :
    logHeight₁ (n : ℚ) ≤ Real.log B := by
  rw [Rat.logHeight₁_eq_log_max, Rat.num_intCast, Rat.den_intCast]
  refine Real.log_le_log (by positivity) ?_
  push_cast
  exact max_le (by simpa [Nat.cast_natAbs, Int.cast_abs] using h) hB

theorem tot_deg_le_of_mvpoly_poly_lem_124 {σ ι R A : Type} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (f : σ → MvPolynomial ι A) (hf : ∀ i, (f i).totalDegree ≤ 1) (p : MvPolynomial σ R) :
    (aeval f p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [aeval_monomial, MvPolynomial.algebraMap_apply]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans (le_trans ?_ (le_totalDegree hm))
  refine Finset.sum_le_sum fun i _ => ?_
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (hf i))

theorem mvpoly_poly_eq_lem_1934 {Z ι : Type} (z : Z → ℚ) (w : ι → ℚ) (P : MvPolynomial (Z ⊕ ι) ℤ) :
    aeval w (aeval (Sum.elim (fun j => C (z j)) X) P) = aeval (Sum.elim z w) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp]; cases i <;> simp

end AbelianHeightsNs68

open AbelianHeightsNs68 in
theorem abelian_heights_eq_lem_1694 : AbelianHeightsNs68 := by
  intro h_step_hyp_56674 G V hG hV g r s Z _ ρ z B T hcard hρ hB hsize h_step_hyp_23160 hframe h_mem_hyp_2010
  choose! v core_arithmetic_eq_lem_15176 using h_step_hyp_23160
  let T' : Set ((Fin r ⊕ Fin s → ℚ) × (Fin r → Fin r ⊕ Fin s → ℚ)) :=
    (fun x => ((fun l => (x l : ℚ)), v x)) '' (T : Set (Fin r ⊕ Fin s → ℤ))
  have hnd : ¬ Corollaries.CoreArithmeticNs1128.ConvexMeasureNs58 (G g) T' := by
    intro hD
    obtain ⟨p, hpT, hp⟩ := hG g Z (Fin r) (Fin s) ρ hcard hρ ℚ trivial z T'
      (by rintro _ ⟨x, hx, rfl⟩; exact core_arithmetic_eq_lem_15176 x hx) hD
    obtain ⟨x, hx, rfl⟩ := hpT
    obtain ⟨I, b, hI, hb, hlt⟩ := hframe x hx (v x) (core_arithmetic_eq_lem_15176 x hx)
    have hle := ((h_step_hyp_56674 Z (Fin r) (Fin s) z (fun l => (x l : ℚ)) (v x) _).1 hp) I b hI hb
    have hsum : ∑ l, logHeight₁ ((x l : ℤ) : ℚ) ≤ ((r + s : ℕ) : ℝ) * Real.log B := by
      calc _ ≤ ∑ _l : Fin r ⊕ Fin s, Real.log B :=
            Finset.sum_le_sum fun l _ => log_height_finrank_log_le_lem_4 hB (hsize x hx l)
        _ = _ := by simp [Fintype.card_sum]
    have hE : (1 / (g + 1) : ℝ) * (∑ j, logHeight₁ (z j) + ∑ l, logHeight₁ ((x l : ℤ) : ℚ)) +
        G (g + Module.finrank ℚ ℚ) * (1 + Real.log |((NumberField.discr ℚ : ℤ) : ℝ)|) ≤
          polynomialRingsDef_674 G g z (r + s) B := by
      rw [Module.finrank_self, NumberField.discr_rat]
      simp only [Int.cast_one, abs_one, Real.log_one, add_zero, mul_one]
      unfold polynomialRingsDef_674
      gcongr
    exact absurd (hle.trans hE) (not_le.2 hlt)
  obtain ⟨H, h_ne_zero_hyp_280, h_tot_deg_hyp_2, hHT⟩ : ∃ H : MvPolynomial (Fin r) ℚ, H ≠ 0 ∧ H.totalDegree ≤ G g ∧
      ∀ x ∈ T, eval (fun a => (x (.inl a) : ℚ)) H = 0 := by
    by_contra coeff_ne_zero_of_val_lem
    refine hnd fun H h0 hd => ?_
    by_contra core_arithmetic_eq_lem_7230
    refine coeff_ne_zero_of_val_lem ⟨H, h0, hd, fun x hx => ?_⟩
    by_contra hx0
    exact core_arithmetic_eq_lem_7230 ⟨((fun l => (x l : ℚ)), v x), ⟨x, hx, rfl⟩, hx0⟩
  obtain ⟨hK, hno⟩ := h_mem_hyp_2010 H h_ne_zero_hyp_280 h_tot_deg_hyp_2
  let e : (Fin r ⊕ Fin s → ℤ) → (Fin (r + s) → ℤ) := fun x m => x (finSumFinEquiv.symm m)
  have he : Function.Injective e := by
    intro x y h
    funext l
    simpa [e] using congrFun h (finSumFinEquiv l)
  have hrs : r + s ≤ G g + g := by
    have := hcard
    simp only [Fintype.card_sum, Fintype.card_fin] at this
    omega
  have IsPolyCoeffNatDegLePred6 : ∀ F ∈ mvpolyPolyIdealDef_128 ρ z H, F.totalDegree ≤ G g + g := by
    intro F hF
    rcases hF with rfl | ⟨i, rfl⟩
    · exact (totalDegree_rename_le _ _).trans (h_tot_deg_hyp_2.trans (Nat.le_add_right _ _))
    · refine (totalDegree_rename_le _ _).trans ((tot_deg_le_of_mvpoly_poly_lem_124 _ ?_ _).trans
        ((hρ i).1.trans (Nat.le_add_left _ _)))
      rintro (j | l) <;> simp [totalDegree_C, totalDegree_X]
  have h_mem_hyp_2430 : ∀ y ∈ T.image e, (∀ i, |(y i : ℝ)| ≤ B) ∧
      (∀ F ∈ mvpolyPolyIdealDef_128 ρ z H, aeval (fun i => (y i : ℚ)) F = 0) ∧ ¬ IsMvpolyPolyNatDegExistsPred8 (mvpolyPolyIdealDef_128 ρ z H) y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    refine ⟨fun m => hsize x hx _, fun F hF => ?_, hno x hx (hHT x hx)⟩
    rcases hF with rfl | ⟨i, rfl⟩
    · rw [aeval_rename]
      simpa [e, Function.comp_def, coe_aeval_eq_eval] using hHT x hx
    · rw [aeval_rename, mvpoly_poly_eq_lem_1934]
      have hcomp : (fun m => ((e x m : ℤ) : ℚ)) ∘ finSumFinEquiv = fun l => (x l : ℚ) := by
        funext l
        simp [e]
      rw [hcomp]
      exact (core_arithmetic_eq_lem_15176 x hx).1 i
  have key := hV (G g + g) (r + s) hrs B hB (mvpolyPolyIdealDef_128 ρ z H) (T.image e) IsPolyCoeffNatDegLePred6 hK h_mem_hyp_2430
  rw [Finset.card_image_of_injective _ he] at key
  have hcast : ((G g + g : ℕ) : ℝ) + 1 = (G g : ℝ) + g + 1 := by push_cast; ring
  rwa [hcast] at key

end Arithmetic2.TorusFourierNs28.ConvexMeasureNs20
