module

public import Proofs.Measure.MeasureZmodPrime63
public import Proofs.Measure.MeasureLinearMapPrimeDefs2
import Proofs.Measure.MeasureLinearMapPrimeEq2
import Proofs.Measure.MeasureMatrixSubgroup9

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {a₂ : AuxStruct247 (AuxNs6406 p) N}
open AuxNs112

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem aux_exists_lem_227 (O : AuxNs12 K (AuxNs6406 p)) {ι : Type} (𝒢 : ι → AuxNs112 O.a)
    (h : ∀ i k, AuxNs415 (𝒢 i) (𝒢 k)) :
    ∃ (O₁ h_step_47882 : AuxNs12 K (AuxNs6406 p)) (d : AuxNs1852 O.a O₁.a) (j : AuxNs651 h_step_47882.a O₁.a) (h_step_48657 : ι → AuxNs112 h_step_47882.a),
      AuxNs37 h_step_47882.a ∧ ∀ i, d.aux_sym_9908 (𝒢 i) ((h_step_48657 i).aux_decl_668 j) := by
  obtain ⟨O₁, d, hd, aux_sym_2099⟩ := aux_eq_lem_5256 O (fun i => (𝒢 i).f 0) (fun i => (𝒢 i).h 0)
    fun i => (𝒢 i).aux_sym_2786
  let h_step_4515 := fun i => (𝒢 i).map d (hd i)
  obtain ⟨h_step_47882, j, h_step_48657, heqv, aux_sym_446, hgen⟩ := aux_eq_lem_4769 O₁ h_step_4515
  refine ⟨O₁, h_step_47882, d, j, h_step_48657, fun u hu => ?_, heqv⟩
  have hc k i : AuxNs415 (h_step_4515 k) (h_step_4515 i) := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h k i
    exact ⟨(aux_eq_lem_854 _ (hd i) h₁).1, (aux_eq_lem_854 _ (hd i) h₂).1, (aux_eq_lem_854 _ (hd i) h₃).1,
      (aux_eq_lem_854 _ (hd i) h₄).1⟩
  have hV : ∀ g, O₁.a.aux_sym_4638 g (j.aux_sym_4638 u) = j.aux_sym_4638 u := fun g => by rw [← j.aux_eq_lem_14431, hu]
  obtain ⟨O', c, V', aux_sym_8854, -⟩ := aux_eq_lem_10699 O₁ (j.aux_sym_4638 u) hV
  have h_step_48220 := aux_sym_2099 O' c fun i => (aux_lem_29265 aux_sym_8854 (hd i) fun t => aux_lem_24730
    (fun k => hc k i) (aux_sym_446 (u.step t)) fun g => congrArg (aux_sym_6440.step · t) (hV g)).1
  obtain ⟨φ, hφ⟩ := eq_of_matrix_lem_254 (j.aux_sym_10573.trans c).toAuxStruct334
    (𝒰 := {S | ∃ B, d.aux_sym_8744 Unit B = j.hom.app Unit S}) ⟨⊤, by rw [d.aux_sym_6579, AuxStruct26.Hom.aux_eq_lem_15408]⟩
    (fun κ _ => Set.eq_univ_of_univ_subset ((hgen κ).ge.trans (aux_sym_3844.aux_lem_29683
      (by rintro S ⟨i, t, ⟨v, -, e⟩ | ⟨φ, -, e⟩⟩ <;> exact ⟨_, e.symm⟩))))
    fun m n t A hA => by
      choose B hB using hA
      have e : aux_sym_3844.aux_sym_6360 (auxDef_2765 t fun i => c.aux_sym_8744 Unit (d.aux_sym_8744 Unit (B i))) =
        aux_sym_3844.aux_sym_6360 (auxDef_2765 t fun i => d.aux_sym_8744 Unit (B i)) := congrFun h_step_48220 ⟨m, n, t, B⟩
      simp only [hB] at e
      refine e.trans ?_
      rw [← j.aux_sym_6360, auxDef_2765, aux_sym_3844.AuxNs2400.i_sup_eq_lem_71 j.aux_sym_6360]
      simp only [AuxStruct26.Hom.aux_eq_lem_5192]
  have hl : aux_sym_3844.AuxNs2400 φ := fun ι _ A => by rw [hφ]; exact (j.aux_sym_10573.trans c).aux_sym_6370 ι A
  have e x : aux_sym_3844.aux_decl_926 φ (hl Unit) x = c.aux_sym_4638 (j.aux_sym_4638 x) := aux_sym_6440.ext (funext fun _ => hφ Unit _)
  refine ⟨O'.M, φ, hl, V', ?_, fun x => ?_⟩ <;> simp only [e]
  exacts [aux_sym_8854.aux_sym_2786, aux_sym_8854.aux_sym_10934 _]

set_option linter.unusedVariables false in
theorem AuxNs473.aux_le_lem_4747 (hM : M.aux_sym_127 = 1) (hc : AuxNs37 a) {X : AuxNs112 a} {ε ε' : ℝ} (Φ : AuxNs473 X ε)
    (hΦ : Φ.AuxNs99 ε) (Ψ : AuxNs473 X.aux_decl_343 ε') :
    aux_sym_6129 Φ.aux_sym_3452 (a.aux_sym_4638 (primeDef_163 p 0 1) Ψ.aux_sym_3452) ≤ ε * aux_sym_2804 Ψ.aux_sym_3452 := by
  have hw := Ψ.aux_eq_lem_15124
  calc aux_sym_6129 Φ.aux_sym_3452 (a.aux_sym_4638 (primeDef_163 p 0 1) Ψ.aux_sym_3452)
      ≤ aux_sym_6129 Φ.aux_sym_3452 (aux_decl_19 fun n => a.aux_sym_4638 (primeDef_163 p 0 n) Ψ.aux_sym_3452) := aux_le_lem_10370 hw Φ.aux_eq_lem_13446
    _ ≤ ε * aux_sym_2804 (aux_decl_19 fun n => a.aux_sym_4638 (primeDef_163 p 0 n) Ψ.aux_sym_3452) :=
        Φ.aux_le_lem_6330 hc hΦ (aux_eq_lem_1646 hw)
    _ ≤ ε * aux_sym_2804 Ψ.aux_sym_3452 :=
        mul_le_mul_of_nonneg_left ((aux_lem_11200 hw).aux_le_lem_4744.trans (aux_eq_lem_7493 _ _ _).le)
          ((abs_nonneg _).trans Φ.norm)

end aux_sym_4249.aux_sym_1256
