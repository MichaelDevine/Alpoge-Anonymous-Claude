module

public import Proofs.Measure.MeasureZmodPrimeEq19
public import Proofs.Measure.MeasurePrimeFilterLe5
public import Proofs.Measure.MeasureZmodPrimeEq20
import Proofs.Measure.MeasureZmodPrimeDefs8
import Proofs.Measure.MeasureZmodPrimeLe
import Proofs.Measure.MeasureZmodPrime12

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {b : AuxStruct247 (AuxNs6406 p) N}
open AuxNs112 AuxNs5423 AuxNs5822 AuxNs2635
variable [IsAlgClosed K]
theorem aux_le_lem_3686 (hM : M.aux_sym_127 = 1) {ι : Type} [Fintype ι] (𝒢 : ι → AuxNs112 a)
    (h : ∀ i k, AuxNs415 (𝒢 i) (𝒢 k)) (i₀ : ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : AuxNs473 (𝒢 i₀) ε) (Ψ : AuxNs473 (𝒢 i₀).aux_decl_343 ε), Φ.AuxNs99 ε ∧ (∀ i, Φ.AuxNs5286 (𝒢 i) ε) ∧
      aux_sym_6129 Ψ.sig Ψ.aux_sym_3452 - ε ≤ aux_sym_6129 Φ.sig (a.aux_sym_4638 (primeDef_163 p 0 1) Ψ.aux_sym_3452) := by
  set X := 𝒢 i₀
  have hc : ∀ i, AuxNs415 X (𝒢 i) := h i₀
  obtain ⟨η, hη, aux_sym_9663⟩ := aux_le_lem_8238 hM hc h hε Finset.univ hε
  obtain ⟨j₁, h_step_47620, fibre⟩ := aux_eq_lem_10906 hM X hη
  obtain ⟨j₂, h_step_6913, h_step_7032⟩ := aux_eq_lem_10906 hM X.aux_decl_343 hε
  set B := aux_sym_2804 X.aux_decl_343.auxDef_10489 + ε + (p + 1) / 2 * aux_sym_2804 (X.aux_decl_343.f 0)
  have hB : 0 < B := add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (aux_sym_6881 _) hε)
    (mul_nonneg (by positivity) (aux_sym_6881 _))
  obtain ⟨ϱ, h_step_2350, j, hj, j', hj', θ', h_step_23956, aux_sym_3679⟩ := dist_le_of_finset_lem_7 (p := p) hM (zmodFinsetDef_31 p K) (zmodDef_95 p X.aux_sym_9018) (aux_lem_19545 X)
    (aux_lem_22008 X 1).symm (aux_mem_lem_1245 fun s => by rw [eq_of_zmod_lem_214]; exact (X.aux_sym_9629.aux_lem_11901 s).1)
    (div_pos hε hB) (max j₁ j₂) (max h_step_47620 h_step_6913)
  obtain ⟨Φ₀, H₀, pos, -, aux_sym_940⟩ := fibre j' (le_of_max_le_left hj') ϱ (le_of_max_le_left h_step_2350) 0 ⟨le_rfl, one_pos⟩
  obtain ⟨Ψ, h_step_35837, pos', -, -⟩ := h_step_7032 j (le_of_max_le_right hj) ϱ (le_of_max_le_right h_step_2350) θ' h_step_23956
  rw [← aux_eq_lem_15136, ← nnreal_lem_51 hM, ← nnreal_lem_13 hM, ← H₀, ← h_step_35837, ← AuxNs473.sig, ← AuxNs473.sig] at aux_sym_3679
  obtain ⟨Φ, D, cut, small⟩ := aux_sym_9663 Φ₀
  refine ⟨Φ, Ψ, aux_lem_8667 (cut.aux_sym_940 0 aux_sym_940) hε.le, fun i n hn => ?_, ?_⟩
  · have V := (cut.aux_le_lem_2147 fun k => aux_lem_10453 (h i k)).trans (aux_le_lem_6922 pos (hc i))
    have two := (cut.aux_le_lem_2147 fun k => aux_lem_16674 (h i k) 2).trans (aux_le_lem_6201 pos (hc i))
    have zero := small i (Finset.mem_univ i)
    interval_cases n
    · exact zero
    · linarith [aux_le_lem_8835 (𝒢 i) Φ.H₀]
    · exact two.trans hε.le
  · set u := a.aux_sym_4638 (primeDef_163 p 0 1) Ψ.aux_sym_3452
    have aux_sym_4773 : ∀ i, (𝒢 i).auxDef_9106 0 u := fun i => aux_lem_28005 pos' (hc i)
    have aux_sym_5571 := aux_le_lem_8565 _ (aux_lem_16353 (p := p) X.aux_sym_2786 j' 0 ϱ (aux_sym_4773 i₀)) (a.aux_sym_4638 (primeDef_163 p 0 1) Ψ.sig)
    have aux_sym_10973 := dist_le_lem_5 u ((auxDef_3599 p X.aux_sym_2786 j' 0 ϱ).aux_sym_10573.aux_sym_4638 (a.aux_sym_4638 (primeDef_163 p 0 1) Ψ.sig)) Φ₀.sig
    have err : aux_sym_2804 u * dist ((auxDef_3599 p X.aux_sym_2786 j' 0 ϱ).aux_sym_10573.aux_sym_4638 (a.aux_sym_4638 (primeDef_163 p 0 1) Ψ.sig)) Φ₀.sig ≤ ε := by
      rw [dist_comm, aux_eq_lem_12625]
      exact (mul_le_mul (aux_le_lem_8628 Ψ) aux_sym_3679 dist_nonneg hB.le).trans_eq (mul_div_cancel₀ ε hB.ne')
    rw [aux_sym_876 u, aux_sym_876 u] at aux_sym_10973
    rw [cut.sig hc (aux_le_lem_6922 pos X.aux_sym_9629), ← aux_eq_lem_15209 a (primeDef_163 p 0 1)]
    linarith [cut.aux_le_lem_6218 aux_sym_4773 Φ₀.sig]
theorem aux_le_lem_6761 (hM : M.aux_sym_127 = 1) (d : AuxNs1852 a b) {X : AuxNs112 a} {X' : AuxNs112 b} (hX : d.aux_sym_9908 X X')
    (z : N.F) (hz : aux_sym_6440.AuxNs5301 X'.V X'.V' z) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : AuxNs473 X ε) (Ψ : AuxNs473 X.aux_decl_343 ε), (∀ Z, Φ.AuxNs11 ε Z) ∧ (∀ Y, Φ.aux_sym_384 ε Y) ∧ (∀ Z, Ψ.AuxNs11 ε Z) ∧
      (∀ Y, Ψ.aux_sym_384 ε Y) ∧ aux_sym_6129 (d.aux_sym_4638 (a.aux_sym_4638 (primeDef_163 p 0 1) Ψ.sig)) z - ε ≤ aux_sym_6129 (d.aux_sym_4638 Φ.sig) z := by
  obtain ⟨hV, hV'⟩ := aux_eq_lem_12868 hX
  obtain ⟨h_step_8403, h_step_36654⟩ := aux_le_lem_4437 hM (aux_lem_19545 X) (aux_lem_22008 X 1).symm (zmodFinsetDef_13 X.aux_sym_9018) (aux_lem_5823 X) (0 : K)
    d.toAuxStruct334 (hV ▸ hV' ▸ X'.aux_lem_27520 :) z (hV ▸ hV' ▸ hz :) hε
  obtain ⟨j₁, h_step_47620, fibre⟩ := aux_eq_lem_10906 hM X hε
  obtain ⟨j₂, h_step_6913, h_step_7032⟩ := aux_eq_lem_10906 hM X.aux_decl_343 hε
  obtain ⟨θ, hθ, θ', h_step_23956, le⟩ := h_step_36654 (max h_step_8403 (max h_step_47620 h_step_6913)) (le_max_left _ _) (max j₁ j₂)
  obtain ⟨Φ, h_step_12005, pos, var, -⟩ := fibre _ (le_max_left j₁ j₂) _ (le_max_of_le_right (le_max_left h_step_47620 h_step_6913)) θ hθ
  obtain ⟨Ψ, h_step_35837, pos', var', -⟩ := h_step_7032 _ (le_max_right j₁ j₂) _ (le_max_of_le_right (le_max_right h_step_47620 h_step_6913)) θ' h_step_23956
  rw [← nnreal_lem_51 hM, ← nnreal_lem_13 hM, ← h_step_12005, ← h_step_35837] at le
  exact ⟨Φ, Ψ, fun Z => aux_lem_423 (pos Z) hε.le, var, fun Z => aux_lem_423 (pos' Z) hε.le, var', le⟩

end aux_sym_4249.aux_sym_1256
