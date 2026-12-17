import Proofs.MvPolynomial.MvpolyComputableFinset4

noncomputable section

namespace aux_sym_5167.AuxNs5782

open MvPolynomial V.aux_sym_956 AuxNs6314

theorem aux_lem_6279 : AuxNs6314 := by
  intro hC hE
  exact {
    comp := fun {_ _ _ _ _ f} ⟨c, hc, aux_sym_6589⟩ hf => ⟨fun a => c (f a), hc.comp hf, fun a => aux_sym_6589 (f a)⟩
    var := fun {_ _ f} hf => ⟨fun a => [(false, [f a])], by fun_prop, fun a => by simp [AuxNs44.val]⟩
    int := fun {_ _ f} hf => ⟨fun a => List.replicate (f a).toNat (false, []) ++ List.replicate (-f a).toNat (true, []),
      by fun_prop, fun a => by
        rw [aux_eq_lem_14841]
        obtain ⟨n, h | h⟩ := Int.eq_nat_or_neg (f a) <;> simp [AuxNs44.val, List.sum_replicate, h]⟩
    add := fun ⟨c, hc, h_step_8070⟩ ⟨d, hd, h_step_37899⟩ => ⟨fun a => c a ++ d a, by fun_prop, fun a => by
      rw [mvpoly_eq_lem_55 hC, h_step_8070, h_step_37899]⟩
    sub := fun ⟨c, hc, h_step_8070⟩ ⟨d, hd, h_step_37899⟩ => ⟨fun a => AuxNs44.aux_sym_60 (c a) (d a), by fun_prop, fun a => by
      rw [aux_lem_20678 hC, h_step_8070, h_step_37899]⟩
    mul := fun ⟨c, hc, h_step_8070⟩ ⟨d, hd, h_step_37899⟩ => ⟨fun a => AuxNs44.mul (c a) (d a), by fun_prop, fun a => by
      rw [aux_sym_3137 hC, h_step_8070, h_step_37899]⟩
    ite := fun {_ _ _ _ b _} hb ⟨c, hc, h_step_8070⟩ ⟨d, hd, h_step_37899⟩ => ⟨fun a => if b a then c a else d a,
      aux_sym_9224.aux_sym_7783.aux_lem_591 hb hc hd, fun a => by dsimp only; split_ifs <;> simp [h_step_8070, h_step_37899]⟩
    sum := fun {_ _ n _} hn ⟨c, hc, h_step_8070⟩ => ⟨fun a => (List.range (n a)).flatMap fun i => c (a, i), by fun_prop,
      fun a => by rw [sum_eq_of_list_lem_13, finset_list_eq_lem_2]; simp only [h_step_8070]⟩
    prod := fun {_ _ n _} hn ⟨c, hc, h_step_8070⟩ => ⟨fun a => listDef_60 (List.range (n a)) fun i => c (a, i), by fun_prop,
      fun a => by rw [mvpoly_prod_eq_of_list_lem hC, finset_list_eq_lem_3]; simp only [h_step_8070]⟩
    subst := fun ⟨c, hc, h_step_8070⟩ ⟨d, hd, h_step_37899⟩ => ⟨fun a => auxDef_5850 (c a) fun i => d (a, i), by fun_prop,
      fun a => by rw [mvpoly_eq_lem_198 hC]; simp only [h_step_37899]; rw [aeval_eq_lem_120 hC, h_step_8070]; rfl⟩
    det := fun {_ _ n _} hn ⟨c, hc, h_step_8070⟩ => ⟨fun a => auxDef_5850 (auxDef_9327 (n a))
      (fun k => c (a, (Nat.unpair k).1, (Nat.unpair k).2)), by fun_prop, fun a => by
        rw [mvpoly_eq_lem_198 hC]
        simp only [h_step_8070]
        rw [aeval_eq_lem_120 hC, mvpoly_det_eq_lem_2 hC, aux_sym_7162, AlgHom.map_det]
        congr 1
        ext i j
        simp [Nat.unpair_pair]⟩
    isZero := fun ⟨c, hc, h_step_8070⟩ => ComputablePred.computable_iff.2 ⟨fun a => AuxNs44.auxDef_130 (c a),
      computable_lem_854.comp hc, funext fun a => propext (by rw [aux_iff_lem_2060 hC, h_step_8070])⟩
    deriv := computable_lem_682
    size := by
      show Computable fun c : AuxNs44 => (c.map fun m => m.2.length + 1).sum
      fun_prop
    bounded := fun c v aux_sym_6589 => of_mvpoly_lem_317 c v aux_sym_6589
    enumerate := mvpoly_computable_le_lem hC hE }

end aux_sym_5167.AuxNs5782
