module

public import Proofs.Measure.MeasureZmodPrime5
public import Proofs.Measure.MeasureLinearMapPrimeDefs
import Proofs.Measure.MeasurePrimeEventuallyEq
import Proofs.Measure.MeasureMatrixSubgroup3

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {a₂ : AuxStruct247 (AuxNs6406 p) N}
open AuxNs112
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem aux_exists_lem_227 (O : AuxNs12 K (AuxNs6406 p)) {ι : Type} (𝒢 : ι → AuxNs112 O.a)
    (h : ∀ i k, AuxNs415 (𝒢 i) (𝒢 k)) :
    ∃ (O₁ h_step_47882 : AuxNs12 K (AuxNs6406 p)) (d : AuxNs1852 O.a O₁.a) (j : AuxNs651 h_step_47882.a O₁.a) (h_step_48657 : ι → AuxNs112 h_step_47882.a),
      AuxNs37 h_step_47882.a ∧ ∀ i, d.aux_sym_9908 (𝒢 i) ((h_step_48657 i).aux_decl_668 j) := by
  obtain ⟨O₁, d, aux_sym_10934, min⟩ := aux_eq_lem_5256 O (fun i => (𝒢 i).f 0) (fun i => (𝒢 i).h 0) fun i => (𝒢 i).aux_sym_2786
  let h_step_4515 : ι → AuxNs112 O₁.a := fun i => (𝒢 i).map d (aux_sym_10934 i)
  have h₁ : ∀ i k, AuxNs415 (h_step_4515 i) (h_step_4515 k) := fun i k =>
    ((aux_lem_25474 d (aux_sym_10934 i)).aux_sym_258 (aux_lem_25474 d (aux_sym_10934 k)) (h i k)).1
  obtain ⟨h_step_47882, j, h_step_48657, eqv, cl, gen⟩ := aux_eq_lem_4769 O₁ h_step_4515
  refine ⟨O₁, h_step_47882, d, j, h_step_48657, fun u hu => ?_, eqv⟩
  have fix : ∀ g, O₁.a.aux_sym_4638 g (j.aux_sym_4638 u) = j.aux_sym_4638 u := fun g => by rw [← j.aux_eq_lem_14431, hu]
  obtain ⟨O₂, c, V', aux_sym_8744, -⟩ := aux_eq_lem_10699 O₁ (j.aux_sym_4638 u) fix
  have aux_sym_1626 := min O₂ c fun i => (aux_lem_29265 aux_sym_8744 (aux_sym_10934 i) fun t =>
    aux_lem_24730 (fun k => h₁ k i) (cl (u.step t)) fun g => congrArg (aux_sym_6440.step · t) (fix g)).1
  let 𝒰 : Set (h_step_47882.M.Sub Unit) := {S | j.hom.app Unit S ∈ Set.range (d.aux_sym_8744 Unit)}
  have top : ⊤ ∈ 𝒰 := ⟨⊤, (d.aux_sym_6579 Unit).trans j.hom.aux_eq_lem_15408.symm⟩
  have aux_sym_10436 : ∀ κ [Fintype κ], h_step_47882.M.aux_sym_995 𝒰 κ = Set.univ := fun κ _ => by
    refine Set.eq_univ_of_univ_subset ((gen κ).ge.trans (aux_sym_3844.aux_lem_29683 ?_))
    rintro S ⟨i, t, ⟨v, -, e⟩ | ⟨φ, -, e⟩⟩
    exacts [⟨_, e.symm⟩, ⟨_, e.symm⟩]
  obtain ⟨φ, hφ⟩ := eq_of_matrix_lem_254 (j.aux_sym_10573.trans c).toAuxStruct334 top aux_sym_10436 fun m n t A hA => by
    choose B hB using hA
    have e := congrFun aux_sym_1626 ⟨m, n, t, B⟩
    simp only [auxDef_13204, AuxNs1852.trans, OrderHom.comp_coe, Function.comp_apply, hB] at e
    rw [← j.aux_sym_6360, aux_sym_3844.i_sup_eq_lem_26]
    simp only [AuxStruct26.Hom.aux_eq_lem_5192]
    exact e
  have aux_sym_6360 : ∀ κ [Fintype κ] (A : h_step_47882.M.Sub κ), aux_sym_3844.aux_sym_6360 (M := O₂.M) (φ.app κ A) = aux_sym_3844.aux_sym_6360 A :=
    fun κ _ A => by rw [hφ, aux_sym_3844.AuxStruct334.aux_sym_6370]
  have aux_sym_4638 : ∀ x, aux_sym_3844.aux_decl_926 φ (aux_sym_6360 Unit) x = c.aux_sym_4638 (j.aux_sym_4638 x) := fun x => aux_sym_6440.ext (funext fun t => hφ Unit _)
  exact ⟨O₂.M, φ, aux_sym_6360, V', aux_sym_4638 u ▸ aux_sym_8744.aux_sym_2786, fun x => aux_sym_4638 u ▸ aux_sym_4638 x ▸ aux_sym_8744.aux_sym_10934 _⟩
set_option linter.unusedVariables false in
theorem AuxNs473.aux_le_lem_4747 (hM : M.aux_sym_127 = 1) (hc : AuxNs37 a) {X : AuxNs112 a} {ε ε' : ℝ} (Φ : AuxNs473 X ε) (hΦ : Φ.AuxNs99 ε)
    (Ψ : AuxNs473 X.aux_decl_343 ε') : aux_sym_6129 Φ.aux_sym_3452 (a.aux_sym_4638 (primeDef_163 p 0 1) Ψ.aux_sym_3452) ≤ ε * aux_sym_2804 Ψ.aux_sym_3452 := by
  have hw := Ψ.aux_eq_lem_15124
  refine (aux_le_lem_10370 hw Φ.aux_eq_lem_13446).trans ((Φ.aux_le_lem_6330 hc hΦ (aux_eq_lem_1646 hw)).trans ?_)
  exact mul_le_mul_of_nonneg_left ((aux_lem_11200 hw).aux_le_lem_4744.trans_eq (aux_eq_lem_7493 _ _ _))
    ((abs_nonneg _).trans Φ.norm)

end aux_sym_4249.aux_sym_1256
