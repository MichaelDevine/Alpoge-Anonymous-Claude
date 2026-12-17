module

public import Proofs.Measure.MeasureIntegralMatrix4
import Proofs.Measure.MeasurableMeasureIntegrableLe14

@[expose] public section

open MeasureTheory ProbabilityTheory
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs2201
universe u

variable {N : Type} [AuxClass N] [DecidableEq N] {I : Finset N} {x : aux_sym_1917 N}

private theorem le_of_finset_lem_73 (I : Finset N) (Y : aux_sym_384 N) : 0 ≤ aux_sym_6188 I Y :=
  Finset.expect_nonneg fun _ _ => neg_nonneg.2 (Real.log_nonpos (by positivity) (by exact_mod_cast Finset.dens_le_one))

private theorem aux_sym_4642 (I : Finset N) (x : aux_sym_1917 N) : 0 ≤ aux_sym_1917.aux_sym_4755 I x x :=
  intervalIntegral.integral_nonneg (le_of_finset_lem_73 _ _) fun _ _ => mul_self_nonneg _

omit [DecidableEq N] in
private theorem aux_lem_15274 (h : x.AuxNs6217 I) : aux_sym_1917.AuxNs6159 I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun e => sup_le_sup_right (h.mono e) _) fun e => sup_le_sup_right (h.mono e) _⟩

theorem aux_eq_zero_lem_505 {K : Type} [Field K] {M : aux_sym_3844.{u} K} {Q : aux_sym_1917 N → Prop} {F : aux_sym_1917 N → M.F}
    (h : AuxNs1559 Q F) (hx : Q x) (hI : x.AuxNs6217 I) : (F x).aux_sym_181 = 0 := by
  set p := √(aux_sym_1917.aux_sym_4755 I x x)
  have sq : p ^ 2 = aux_sym_1917.aux_sym_4755 I x x := Real.sq_sqrt (aux_sym_4642 I x)
  have law : (F x).aux_decl_3 = (gaussianReal 0 1).map fun z => p * z := aux_sym_6440.aux_eq_lem_9475 _ fun a => by
    have corner := h I x x hx hx (aux_lem_15274 hI) p p 0 sq (by rw [← sq, pow_two]) (by simp [sq]) a a
    have aux_sym_1413 : {z : ℝ × ℝ | a ≤ p * z.1 ∧ a ≤ p * z.1 + 0 * z.2} = {z | a ≤ p * z} ×ˢ Set.univ := by
      ext
      simp
    rw [inf_idem, prodDef_43, aux_sym_1413, measureReal_prod_prod, probReal_univ, mul_one] at corner
    rw [map_measureReal_apply (by fun_prop) measurableSet_Ici, aux_sym_3844.aux_eq_lem_4150, corner]
    rfl
  rw [aux_sym_6440.aux_sym_181, law, integral_map (by fun_prop) (by fun_prop), integral_const_mul, integral_id_gaussianReal, mul_zero]

end aux_sym_4249.AuxNs65.AuxNs2201
