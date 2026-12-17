import Proofs.General.AuxDefs8
import Proofs.NumberField.NumberFieldPlaceFinrankLe28
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyLe7
set_option autoImplicit false

open aux_sym_5167 aux_sym_7646.B MvPolynomial
namespace aux_sym_7646.D
open IntermediateFieldNumberFieldNs30
theorem aux_lem_27687 : AuxStruct3 → AuxNs5216.intermediateFieldMvpolyPolyDef_5 → AuxNs5216.mvpolyLocalizationAlgHomDef_2 → intermediateFieldNumberFieldFinrankDef := by
  intro _ aux_sym_6979 aux_sym_1009 K _ _ fg
  obtain ⟨q, t, θ, P, W, Q, h, j, tb, top, aux_sym_8069, h_step_20903, aux_sym_9791, mQ, aux_sym_10281, h0, aux_sym_1602, ja, ex⟩ := aux_decl_166 K fg
  choose co hc using ex
  refine ⟨P.natDegree.factorial, q, t, tb, fun κ _ C => ?_⟩
  obtain ⟨e, he⟩ := aux_sym_4440 aux_sym_4033.aux_lem_23137 P.natDegree mQ C
  refine ((aux_sym_1009 q (κ × Fin P.natDegree) h e h0).image fun c i => ∑ k, j (c (i, k)) * θ ^ k.1).subset fun σ hσ => ⟨fun z => co (σ z.1) z.2, fun a b t₀ aux_sym_1303 n z => ?_, funext fun i => (hc (σ i)).symm⟩
  rw [map_mul, mul_ne_zero_iff] at n
  have s := aux_decl_321 aux_sym_1602 _ n.1
  refine he t₀ _ s (aux_sym_8069.natDegree_map _) ((Polynomial.map_dvd _ aux_sym_10281).trans (dvd_of_eq ?_)) (fun k => eval _ (a (z.1, k)) / eval _ b) (fun M _ _ η l r => ?_) z.2
  · rw [Polynomial.map_map, Polynomial.map_map]
    exact congrArg (Q.map ·) (ringHom_ext (fun _ => by simp) fun _ => by simp)
  obtain ⟨π, pl, m, rfl, ht⟩ := aux_sym_6979 K M q t θ P _ η tb.1 top aux_sym_8069 h_step_20903 aux_sym_9791 r (s.aeval_derivative_ne_zero r)
  have ev : ∀ u : π.A, π.val u = π.φ u := fun u => dif_pos u.2
  have w := fun i => val (a := fun k => a (i, k)) (c := fun k => j (co (σ i) k)) ev pl ht m n.2 (fun k => by rw [← ja, ← ja, ← map_mul]; exact congrArg j (aux_sym_1303 (i, k))) (hc (σ i))
  have := hσ M { π.A with algebraMap_mem' := aux_sym_138 ev pl } π.val l ⟨π.φ, ev⟩ (fun _ g _ => pl g) (fun i => (ht i).1) (fun i => (w i).1) z.1
  simpa only [fun i => (w i).2, fun i => (ht i).2, Rat.cast_intCast] using this
end aux_sym_7646.D
