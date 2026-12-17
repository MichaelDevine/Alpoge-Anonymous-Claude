import Proofs.MvPolynomial.MvpolyPolyMatrix120

noncomputable section

namespace aux_sym_5167.AuxNs409.AuxNs3220

open MvPolynomial

namespace AuxNs2983

variable {L : Type} [Field L] {ι : Type} [Fintype ι]

def aux_sym_2463 (w : ι → L) : MvPolynomial ι L := ∑ a, C (w a) * X a

theorem eval_eq_lem_110 (w x : ι → L) : eval x (aux_sym_2463 w) = ∑ a, w a * x a := by
  simp [aux_sym_2463]

theorem aux_ne_zero_lem_666 {w : ι → L} (hw : w ≠ 0) : aux_sym_2463 w ≠ 0 := by
  classical
  intro h
  obtain ⟨b, hb⟩ := Function.ne_iff.mp hw
  apply hb
  have := congrArg (eval (Pi.single b 1)) h
  simpa [eval_eq_lem_110, Pi.single_apply] using this

theorem aux_le_lem_6807 (w : ι → L) (i : ι) : (aux_sym_2463 w).degreeOf i ≤ 1 := by
  classical
  refine (degreeOf_sum_le i _ _).trans (Finset.sup_le fun b _ => ?_)
  refine (degreeOf_C_mul_le _ _ _).trans ?_
  rw [degreeOf_X]
  split_ifs <;> omega

end AuxNs2983

open AuxNs2983 in
theorem aux_sym_5775 : AuxNs2983 := by
  classical
  intro K L _ _ _ ι _ m s c hc h0
  let e : K ↪ L := ⟨algebraMap K L, (algebraMap K L).injective⟩
  let P : MvPolynomial ι L := ∏ w ∈ c, aux_sym_2463 w
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun w hw =>
    aux_ne_zero_lem_666 fun h => h0 (h ▸ hw)
  have aux_sym_8921 : ∀ i, P.degreeOf i < (Finset.univ.map (s.trans e)).card := fun i => by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
    refine Nat.lt_succ_of_le ((degreeOf_prod_le i c _).trans ?_)
    exact (Finset.sum_le_card_nsmul c _ 1 fun w _ => aux_le_lem_6807 w i).trans (by simpa using hc)
  by_contra aux_sym_8036
  push Not at aux_sym_8036
  refine hP (eq_zero_of_eval_zero_at_prod_finset P (fun _ => Finset.univ.map (s.trans e)) aux_sym_8921 fun x hx => ?_)
  choose u hu using fun a => Finset.mem_map.mp (hx a)
  obtain ⟨w, hw, aux_sym_6647⟩ := aux_sym_8036 u
  rw [map_prod]
  refine Finset.prod_eq_zero hw ?_
  rw [eval_eq_lem_110]
  rw [← aux_sym_6647]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_comm, ← (hu a).2]
  rfl

end aux_sym_5167.AuxNs409.AuxNs3220
