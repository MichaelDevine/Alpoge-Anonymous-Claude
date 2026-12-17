module
public import Proofs.General.AuxModule81
public import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq14
public import Proofs.MvPolynomial.MvpolyPolyMatrix130

@[expose] public section

noncomputable section
namespace AuxNs3019.aux_sym_2892
open MvPolynomial aux_sym_5167.V.aux_sym_7037

namespace AuxNs6205

theorem mvpoly_of_list_lem_3 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (l : List σ) :
    aux_sym_388 (2 ^ l.length * g) (l.foldr (fun i Q => pderiv i Q) P) := by
  induction l with
  | nil => simpa using hP
  | cons i l ih =>
    have h := AuxNs3435.mvpoly_lem_307 ih i
    rw [List.length_cons, pow_succ, mul_comm (2 ^ l.length) 2, mul_assoc]
    exact h

end AuxNs6205

open AuxNs6205 in
theorem aux_lem_16161 : AuxNs6205 := by
  intro g Z F _ _ _ _ U H z hH hE hX
  obtain ⟨P, hP0, hPb, hPz⟩ := hX
  have hinj : Function.Injective (map (algebraMap ℤ F) : MvPolynomial U ℤ → MvPolynomial U F) :=
    map_injective _ (algebraMap ℤ F).injective_int
  obtain ⟨l, j, hl, h_step_42058⟩ := aux_sym_5167.V.aux_sym_7037.AuxNs279.aux_sym_23 Z ℤ F U H z P hE
    (fun h0 => hP0 (hinj (by rw [h0, map_zero]))) hPz
  have hg : g ≤ 2 ^ g * g := Nat.le_mul_of_pos_left g (Nat.two_pow_pos g)
  refine ⟨j, j.2, _, fun i => ?_, h_step_42058⟩
  by_cases hi : i = j
  · subst hi
    rw [Function.update_self]
    refine AuxNs3435.aux_sym_10023 (AuxNs3435.aux_sym_6714 ?_ (mvpoly_of_list_lem_3 hPb l)) _
    exact Nat.mul_le_mul_right g (Nat.pow_le_pow_right two_pos (hl.trans hPb.1))
  · rw [Function.update_of_ne hi]
    exact AuxNs3435.aux_sym_6714 hg (hH i)

end AuxNs3019.aux_sym_2892
