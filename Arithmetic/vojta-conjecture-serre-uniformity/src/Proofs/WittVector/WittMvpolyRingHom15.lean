import Proofs.WittVector.WittMvpolyPrime8

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxStruct12.AuxNs4269
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

namespace AuxNs240

variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K]

theorem witt_ring_hom_of_mvpoly_lem_9 {d n : ℕ} (z : Fin d → WittVector p K) (P : MvPolynomial (Fin d) (WittVector p K)) :
    WittVector.map (ev K (fun _ : Fin d => n) z : AuxStruct4 K (fun _ : Fin d => n) →+* K)
        (eval₂ (WittVector.map C) (aux_sym_3790 p (fun _ : Fin d => n) K) P) =
      eval (fun i => WittVector.map (ev K (fun _ : Fin d => n) z : AuxStruct4 K (fun _ : Fin d => n) →+* K)
        (aux_sym_3790 p (fun _ : Fin d => n) K i)) P := by
  rw [MvPolynomial.hom_eval₂]
  congr 1
  refine RingHom.ext fun a => WittVector.ext fun j => ?_
  simp [WittVector.map_coeff]

theorem witt_eval_eq_of_mvpoly_lem_3 {d n : ℕ} {x y : Fin d → WittVector p K} (h : ∀ i, WittVector.truncate n (x i) =
    WittVector.truncate n (y i)) (P : MvPolynomial (Fin d) (WittVector p K)) :
    WittVector.truncate n (eval x P) = WittVector.truncate n (eval y P) := by
  rw [eval, eval, coe_eval₂Hom, coe_eval₂Hom, MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]
  congr 1
  funext i
  exact h i

end AuxNs240

open AuxNs240 in
theorem aux_lem_21277 : wittMvpolyPrimeDef_11 := by
  intro p _ K _ _ ι dep d n Ξ z R hn
  rw [aux_eq_lem_16167]
  refine DFunLike.congr_fun (aux_eq_lem_8218 fun l => TruncatedWittVector.ext fun j => ?_) R
  have key : WittVector.truncate n (WittVector.map (ev K (fun _ : Fin d => n) z : _ →+* K)
      (eval₂ (WittVector.map C) (aux_sym_3790 p (fun _ : Fin d => n) K) (Ξ l))) = WittVector.truncate n (eval z (Ξ l)) := by
    rw [witt_ring_hom_of_mvpoly_lem_9]
    exact witt_eval_eq_of_mvpoly_lem_3 (fun i => witt_lem_63 (K := K) (dep := fun _ : Fin d => n) z i) _
  have hj := congrArg (TruncatedWittVector.coeff ⟨j, j.2.trans_le (hn l)⟩) key
  simp only [WittVector.coeff_truncate, WittVector.map_coeff] at hj
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, aux_sym_3628.aux_decl_111, WittVector.iterate_frobenius_coeff, aux_sym_3628.map,
    WittVector.map_coeff, wittMvpolyPrimeDef_19, aux_sym_3628.aux_decl_111, WittVector.iterate_frobenius_coeff, map_pow, hj]

end aux_sym_5167.aux_sym_10058.AuxStruct12.AuxNs4269
