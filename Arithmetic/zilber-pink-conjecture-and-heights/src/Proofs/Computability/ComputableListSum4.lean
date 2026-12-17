import Proofs.NumberField.NumberFieldMvpolyMatrix42
import Proofs.Computability.PrimeComputableFinset2

namespace AuxNs4304

theorem aux_lem_6172 {k : ℕ → ℕ → ℕ} (hk : Computable₂ k) (bound : computableDef_57) (kernel : mvpolyMatrixComplexDef_36)
    (aux_sym_1762 : numberFieldDef_16) (dense : AuxNs2320) (equations : AuxNs1574 k) (aux_sym_7831 : AuxNs279) : auxDef_255 := by
  intro e C aux_sym_3533
  obtain ⟨N, c, hN, hc, h⟩ := bound
  obtain ⟨m, r, hm, hd⟩ := aux_sym_7831 e k
  have main : auxDef_7746 (fun g => N g * (m g (N g) + 1)) fun g d =>
      r g (N g) * (c g (N g * (m g (N g) + 1)) + 1) * d + ((List.range (r g (N g))).map fun n => C n d).sum := fun g =>
    have ⟨a, b, i, t⟩ := h g
    have z := mul_ne_zero a (m g (N g)).succ_ne_zero
    ⟨z, b.mul_right _, hd C aux_sym_3533 kernel aux_sym_1762 dense equations g _ _ a
      (even_iff_two_dvd.2 ((by norm_num : 2 ∣ 8).trans b)) i (t _ z (dvd_mul_right _ _))⟩
  refine ⟨⟨_, _, main, fun hC g => ?_⟩, fun he hC => ?_⟩
  · exact aux_sym_9224.aux_sym_7783.add (by fun_prop) (aux_sym_9224.aux_sym_7783.computable_sum_of_list_lem_4 (aux_sym_9224.aux_sym_7783.map (by fun_prop) (hC.comp .snd .fst)))
  · obtain ⟨cm, cr⟩ := hm he hk
    have aux_sym_3979 : Computable fun g => N g * (m g (N g) + 1) := aux_sym_9224.aux_sym_7783.mul hN (aux_sym_9224.aux_sym_7783.add (cm.comp .id hN) (.const 1))
    have aux_sym_2847 : Computable fun x : ℕ × ℕ => r x.1 (N x.1) := (cr.comp .id hN).comp .fst
    refine ⟨_, _, aux_sym_3979, ?_, main⟩
    exact aux_sym_9224.aux_sym_7783.add (aux_sym_9224.aux_sym_7783.mul (aux_sym_9224.aux_sym_7783.mul aux_sym_2847 (aux_sym_9224.aux_sym_7783.add ((hc.comp .id aux_sym_3979).comp .fst) (.const 1))) .snd)
      (aux_sym_9224.aux_sym_7783.computable_sum_of_list_lem_4 (aux_sym_9224.aux_sym_7783.map (aux_sym_9224.aux_sym_7783.aux_lem_230 aux_sym_2847) (h := fun x n => C n x.2) (hC.comp .snd (Computable.snd.comp .fst))))

end AuxNs4304
