module

public import Proofs.Measure.MeasureIntegralMatrix4
import Proofs.Measure.MeasurableMeasureIntegrableLe66

@[expose] public section

open MeasureTheory ProbabilityTheory
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs2201
universe u

variable {N : Type} [AuxClass N] [DecidableEq N] {I : Finset N} {x : aux_sym_1917 N}

private theorem le_of_finset_lem_73 (I : Finset N) (Y : aux_sym_384 N) : 0 ≤ aux_sym_6188 I Y := by
  unfold aux_sym_6188
  refine Finset.expect_nonneg fun _ _ => neg_nonneg.2 (Real.log_nonpos (by positivity) ?_)
  exact_mod_cast Finset.dens_le_one

private theorem aux_sym_4642 (I : Finset N) (x : aux_sym_1917 N) :
    0 ≤ aux_sym_1917.aux_sym_4755 I x x :=
  intervalIntegral.integral_nonneg (le_of_finset_lem_73 I _) fun _ _ => mul_self_nonneg _

omit [DecidableEq N] in
private theorem aux_lem_15274 (h : x.AuxNs6217 I) : aux_sym_1917.AuxNs6159 I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun st => sup_le_sup_right (h.mono st) _)
    fun aux_sym_7758 => sup_le_sup_right (h.mono aux_sym_7758) _⟩

theorem aux_eq_zero_lem_505 {K : Type} [Field K] {M : aux_sym_3844.{u} K} {Q : aux_sym_1917 N → Prop}
    {F : aux_sym_1917 N → M.F}
    (h : AuxNs1559 Q F) (hx : Q x) (hI : x.AuxNs6217 I) : (F x).aux_sym_181 = 0 := by
  set p := √(aux_sym_1917.aux_sym_4755 I x x)
  have hp : p ^ 2 = aux_sym_1917.aux_sym_4755 I x x := Real.sq_sqrt (aux_sym_4642 I x)
  have hc := h I x x hx hx (aux_lem_15274 hI) p p 0 hp (by rw [← sq, hp]) (by simpa using hp)
  have h_step_25479 : (F x).aux_decl_3 = (gaussianReal 0 1).map (p * ·) := by
    refine aux_sym_6440.aux_eq_lem_9475 _ fun a => ?_
    have e := hc a a
    rw [inf_idem] at e
    have hs : {z : ℝ × ℝ | a ≤ p * z.1 ∧ a ≤ p * z.1 + 0 * z.2} =
        ((p * ·) ⁻¹' Set.Ici a) ×ˢ Set.univ := by
      ext; simp
    rw [aux_sym_3844.aux_eq_lem_4150, e, prodDef_43, hs, measureReal_prod_prod,
      map_measureReal_apply (measurable_const_mul p) measurableSet_Ici]
    simp
  rw [aux_sym_6440.aux_sym_181, h_step_25479, gaussianReal_map_const_mul, integral_id_gaussianReal, mul_zero]

end aux_sym_4249.AuxNs65.AuxNs2201
