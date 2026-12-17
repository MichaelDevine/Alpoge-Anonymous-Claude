import Proofs.Measure.MeasurableMeasureIntegral20
import Proofs.Measure.MeasurableMeasureIntegrable35

set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory
open scoped ContDiff ComplexOrder

namespace aux_sym_7646.aux_sym_8701
namespace AuxNs2750
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : AuxNs3443 n V) {f g : E n → V} {y : E n}
theorem eq_of_deriv_lem_5 (h : DifferentiableAt ℝ f y) (h' : DifferentiableAt ℝ g y) : G.aux_sym_6275 (f + g) y = G.aux_sym_6275 f y + G.aux_sym_6275 g y := by
  have a : ∀ j, aux_sym_874 j (f + g) y = aux_sym_874 j f y + aux_sym_874 j g y ∧ aux_decl_11 j (f + g) y = aux_decl_11 j f y + aux_decl_11 j g y := fun j => by
    simp only [aux_sym_874, aux_decl_11, fderiv_add h h', ContinuousLinearMap.add_apply]
    constructor <;> module
  simp only [AuxNs3443.aux_sym_6275, AuxNs3443.sumDef_89, AuxNs3443.auxDef_4781, (a _).1, (a _).2, map_add, Finset.sum_add_distrib]
  abel
theorem eq_of_complex_deriv_lem_2 (c : ℂ) (h : DifferentiableAt ℝ f y) : G.aux_sym_6275 (c • f) y = c • G.aux_sym_6275 f y := by
  have a : ∀ j, aux_sym_874 j (c • f) y = c • aux_sym_874 j f y ∧ aux_decl_11 j (c • f) y = c • aux_decl_11 j f y := fun j => by
    simp only [aux_sym_874, aux_decl_11, fderiv_const_smul h c, ContinuousLinearMap.smul_apply]
    constructor <;> module
  simp only [AuxNs3443.aux_sym_6275, AuxNs3443.sumDef_89, AuxNs3443.auxDef_4781, (a _).1, (a _).2, map_smul, smul_add, Finset.smul_sum]
end AuxNs2750

theorem aux_lem_19546 : AuxStruct12 → auxDef_970 → auxDef_520 := by
  intro K aux_sym_10069 n V _ _ _ G Z
  obtain ⟨μ, hμ⟩ := aux_sym_10069 n Z
  have := hμ.1
  have := hμ.2.1
  obtain ⟨-, r2, aux_sym_1252, -⟩ := K.D2 n V G Z
  obtain ⟨-, t2, -, aux_sym_8421, -⟩ := K.aux_sym_753 n V G Z
  have sc : ∀ x : Z.M, detDef_3 (chartAt (E n) x) := fun x => ((K.D1 n Z).1 _ (Z.aux_sym_5811 x)).1
  have aux_sym_10448 : ∀ u : Z.M → V, eventuallyNhdsNormDef (G.rep u) ↔ ∀ x, ContDiffAt ℝ ∞ (G.rep u (chartAt (E n) x)) (chartAt (E n) x x) := fun u =>
    ⟨fun h x => ((aux_sym_1252 u h).2 _ (sc x) _ (mem_chart_target _ x)).1, fun h => r2 u fun x => ⟨_, sc x, mem_chart_source _ x, h x⟩⟩
  have aux_sym_5026 : ∀ (u v : Z.M → V) c, G.rep (u + v) c = G.rep u c + G.rep v c := fun u v c => funext fun y => map_add (G.Γ (toP c y)) _ _
  have aux_sym_4713 : ∀ (a : ℂ) (u : Z.M → V) c, G.rep (a • u) c = a • G.rep u c := fun a u c => funext fun y => map_smul (G.Γ (toP c y)) _ _
  let W : Submodule ℂ (Z.M → V) :=
    { carrier := {u | eventuallyNhdsNormDef (G.rep u)}
      add_mem' := fun {u v} p q => (aux_sym_10448 _).2 fun x => by rw [aux_sym_5026]; exact ((aux_sym_10448 u).1 p x).add ((aux_sym_10448 v).1 q x)
      zero_mem' := (aux_sym_10448 _).2 fun x => contDiffAt_const.congr_of_eventuallyEq (.of_forall fun y => map_zero (G.Γ (toP _ y)))
      smul_mem' := fun a u p => (aux_sym_10448 _).2 fun x => by rw [aux_sym_4713]; exact ((aux_sym_10448 u).1 p x).const_smul a }
  have aux_sym_3724 : ∀ (u : W) x, DifferentiableAt ℝ (G.rep u.1 (chartAt (E n) x)) (chartAt (E n) x x) := fun u x =>
    ((aux_sym_10448 _).1 u.2 x).differentiableAt (by simp)
  let d : W →ₗ[ℂ] W :=
    { toFun := fun u => ⟨G.aux_sym_1133 u.1, (aux_sym_1252 _ u.2).1⟩
      map_add' := fun u v => Subtype.ext (funext fun x => (congrArg (G.aux_sym_6275 · _) (aux_sym_5026 u.1 v.1 _)).trans (AuxNs2750.eq_of_deriv_lem_5 G (aux_sym_3724 u x) (aux_sym_3724 v x)))
      map_smul' := fun a u => Subtype.ext (funext fun x => (congrArg (G.aux_sym_6275 · _) (aux_sym_4713 a u.1 _)).trans (AuxNs2750.eq_of_complex_deriv_lem_2 G a (aux_sym_3724 u x))) }
  have sg : ∀ u : Z.M → V, eventuallyNhdsNormDef (G.rep u) → eventuallyNhdsNormDef (G.rep fun x => G.σ (Z.g x) (u x)) := fun u p => (aux_sym_10448 _).2 fun x =>
    (AuxNs2750.aux_sym_387 (((t2 _ (sc x) _ (mem_chart_target _ x)).1 _).1 (aux_sym_8421 (fun x => G.σ (Z.g x)) (by simp))) ((aux_sym_10448 u).1 p x)).congr_of_eventuallyEq
      (eventually_of_mem (chart_target_mem_nhds _ x) fun y m => ((t2 _ (sc x) y m).1 fun x => G.σ (Z.g x)).2.1 u)
  have dt : ∀ x, ∃ r : ℝ, 0 < r ∧ (Z.g x).det = r := fun x =>
    ⟨_, (Complex.pos_iff.1 (Z.pos x).det_pos).1, Complex.ext rfl (Complex.pos_iff.1 (Z.pos x).det_pos).2.symm⟩
  obtain ⟨S, _, _, e, he⟩ := AuxNs2750.ex μ W (fun x u v => G.q u (G.σ (Z.g x) v) / (Z.g x).det) (fun x u u' v => by simp [add_div])
    (fun x c u v => by simp [mul_div_assoc]) (fun x u v => by
      obtain ⟨r, -, q⟩ := dt x
      rw [map_div₀, G.complex_fld_2, (K.aux_sym_6404 n V G _ (Z.pos x)).2.1, q, Complex.conj_ofReal]) (fun x u u0 => by
      obtain ⟨r, aux_sym_6612, q⟩ := dt x
      rw [q, Complex.div_ofReal_re]
      exact div_pos ((K.aux_sym_6404 n V G _ (Z.pos x)).2.2.1 u u0) aux_sym_6612) fun s p s' p' => ((K.aux_sym_8836 n V G Z).1 s _ p (sg s' p')).1
  exact ⟨{ μ := μ, aux_sym_10069 := hμ, S := S, ι := W.subtype ∘ₗ e.toLinearMap, inj := Subtype.val_injective.comp e.injective
           range := fun u => ⟨fun ⟨s, q⟩ => q ▸ (e s).2, fun p => ⟨e.symm ⟨u, p⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩⟩
           inner := he, d := e.symm.toLinearMap ∘ₗ d ∘ₗ e.toLinearMap
           d_eq := fun s => congrArg Subtype.val (e.apply_symm_apply (d (e s))) }⟩

end aux_sym_7646.aux_sym_8701
