import Proofs.PolynomialRings.ArtinGaloisNs1422MvpolyPolyIdeal

noncomputable section

namespace Arithmetic2.AbelianHeightsStateNs.ArtinGaloisNs1422

open MvPolynomial

namespace PolynomialRingsNs990

variable {L : Type} [Field L] {ι : Type} [Fintype ι]

def mvpolyPolyDef_320 (w : ι → L) : MvPolynomial ι L := ∑ a, C (w a) * X a

theorem polynomial_rings_eq_lem_5934 (w x : ι → L) : eval x (mvpolyPolyDef_320 w) = ∑ a, w a * x a := by
  simp [mvpolyPolyDef_320]

theorem polynomial_rings_ne_zero_lem_260 {w : ι → L} (hw : w ≠ 0) : mvpolyPolyDef_320 w ≠ 0 := by
  classical
  intro h
  obtain ⟨b, hb⟩ := Function.ne_iff.mp hw
  apply hb
  have := congrArg (eval (Pi.single b 1)) h
  simpa [polynomial_rings_eq_lem_5934, Pi.single_apply] using this

theorem deg_le_lem_46 (w : ι → L) (i : ι) : (mvpolyPolyDef_320 w).degreeOf i ≤ 1 := by
  classical
  refine (degreeOf_sum_le i _ _).trans (Finset.sup_le fun b _ => ?_)
  refine (degreeOf_C_mul_le _ _ _).trans ?_
  rw [degreeOf_X]
  split_ifs <;> omega

end PolynomialRingsNs990

open PolynomialRingsNs990 in
theorem polynomial_rings_eq_lem_3772 : PolynomialRingsNs990 := by
  classical
  intro K L _ _ _ ι _ m s c hc h0
  let e : K ↪ L := ⟨algebraMap K L, (algebraMap K L).injective⟩
  let P : MvPolynomial ι L := ∏ w ∈ c, mvpolyPolyDef_320 w
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun w hw =>
    polynomial_rings_ne_zero_lem_260 fun h => h0 (h ▸ hw)
  have IsPolyCoeffNatDegLePred6 : ∀ i, P.degreeOf i < (Finset.univ.map (s.trans e)).card := fun i => by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
    refine Nat.lt_succ_of_le ((degreeOf_prod_le i c _).trans ?_)
    exact (Finset.sum_le_card_nsmul c _ 1 fun w _ => deg_le_lem_46 w i).trans (by simpa using hc)
  by_contra coeff_ne_zero_of_val_lem
  push Not at coeff_ne_zero_of_val_lem
  refine hP (eq_zero_of_eval_zero_at_prod_finset P (fun _ => Finset.univ.map (s.trans e)) IsPolyCoeffNatDegLePred6 fun x hx => ?_)
  choose u hu using fun a => Finset.mem_map.mp (hx a)
  obtain ⟨w, hw, witt_subspace_eq_zero_lem_174⟩ := coeff_ne_zero_of_val_lem u
  rw [map_prod]
  refine Finset.prod_eq_zero hw ?_
  rw [polynomial_rings_eq_lem_5934]
  rw [← witt_subspace_eq_zero_lem_174]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_comm, ← (hu a).2]
  rfl

end Arithmetic2.AbelianHeightsStateNs.ArtinGaloisNs1422
