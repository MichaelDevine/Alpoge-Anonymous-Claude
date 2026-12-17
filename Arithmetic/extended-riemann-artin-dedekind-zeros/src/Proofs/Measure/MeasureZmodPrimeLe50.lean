module

public import Proofs.Measure.MeasureZmodPrimeEq62
public import Proofs.Measure.MeasurePrimeFilterLe13
public import Proofs.Measure.MeasureZmodPrimeEq65
import Proofs.Measure.MeasureZmodPrimeDefs21
import Proofs.Measure.MeasureZmodPrimeLe32
import Proofs.Measure.MeasureLinIndepZmod

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {b : AuxStruct247 (AuxNs6406 p) N}
open AuxNs112 AuxNs5423 AuxNs5822 AuxNs2635
variable [IsAlgClosed K]
theorem aux_le_lem_3686 (hM : M.aux_sym_127 = 1) {ι : Type} [Fintype ι] (𝒢 : ι → AuxNs112 a)
    (h : ∀ i k, AuxNs415 (𝒢 i) (𝒢 k)) (i₀ : ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : AuxNs473 (𝒢 i₀) ε) (Ψ : AuxNs473 (𝒢 i₀).aux_decl_343 ε), Φ.AuxNs99 ε ∧ (∀ i, Φ.AuxNs5286 (𝒢 i) ε) ∧
      aux_sym_6129 Ψ.sig Ψ.aux_sym_3452 - ε ≤ aux_sym_6129 Φ.sig (a.aux_sym_4638 (primeDef_163 p 0 1) Ψ.aux_sym_3452) := by
  set X := 𝒢 i₀
  have hc : ∀ i, AuxNs415 X (𝒢 i) := h i₀
  have hβ : aux_sym_6440.aux_sym_9799 (X.h 1) (X.f 1) := (aux_lem_22008 X 1).symm
  obtain ⟨η, hη, aux_sym_9663⟩ := aux_le_lem_8238 hM hc h hε Finset.univ hε
  obtain ⟨j₁, h_step_47620, aux_sym_4056⟩ := aux_eq_lem_10906 hM X hη
  obtain ⟨j₂, h_step_6913, aux_sym_2722⟩ := aux_eq_lem_10906 hM X.aux_decl_343 hε
  obtain ⟨B, hB, h_step_16121⟩ : ∃ B > 0, aux_sym_2804 X.aux_decl_343.auxDef_10489 + ε + (p + 1) / 2 * aux_sym_2804 (X.aux_decl_343.f 0) ≤ B :=
    ⟨max 1 _, lt_max_of_lt_left one_pos, le_max_right _ _⟩
  obtain ⟨ϱ, h_step_2350, j, hj, j', hj', θ', h_step_23956, aux_sym_3679⟩ := dist_le_of_finset_lem_7 hM (zmodFinsetDef_31 p K) (zmodDef_95 p X.aux_sym_9018) (aux_lem_19545 X)
    hβ (aux_mem_lem_1245 fun s => by rw [eq_of_zmod_lem_214]; exact (X.aux_sym_9629.aux_lem_11901 s).1)
    (div_pos hε hB) (max j₁ j₂) (max h_step_47620 h_step_6913)
  obtain ⟨Φ₀, h_step_53276, h_step_47278, -, h_step_7971⟩ := aux_sym_4056 j' (le_of_max_le_left hj') ϱ (le_of_max_le_left h_step_2350) 0
    ⟨le_rfl, one_pos⟩
  obtain ⟨Ψ, hΨ, h_step_46892, -⟩ := aux_sym_2722 j (le_of_max_le_right hj) ϱ (le_of_max_le_right h_step_2350) θ' h_step_23956
  obtain ⟨Φ, D, cut, small⟩ := aux_sym_9663 Φ₀
  refine ⟨Φ, Ψ, aux_lem_8667 (cut.aux_sym_940 0 h_step_7971) hε.le, fun i n hn => ?_, ?_⟩
  · interval_cases n
    · exact small i (Finset.mem_univ i)
    · linarith [aux_le_lem_8835 (𝒢 i) Φ.H₀, small i (Finset.mem_univ i),
        cut.aux_le_lem_2147 fun k => aux_lem_10453 (h i k), aux_le_lem_6922 h_step_47278 (hc i)]
    · linarith [cut.aux_le_lem_2147 fun k => aux_lem_16674 (h i k) 2, aux_le_lem_6201 h_step_47278 (hc i)]
  have hd : dist ((auxDef_3599 p X.aux_sym_2786 j' 0 ϱ).aux_sym_10573.aux_sym_4638 (a.aux_sym_4638 (primeDef_163 p 0 1) Ψ.sig)) Φ₀.sig ≤ ε / B := by
    rw [dist_comm, AuxNs473.sig, AuxNs473.H₀, h_step_53276, nnreal_lem_51 hM X, AuxNs473.sig, AuxNs473.H₀, hΨ, nnreal_lem_13 hM X hβ]
    exact aux_sym_3679
  set c := auxDef_3599 p X.aux_sym_2786 j' 0 ϱ
  set u := a.aux_sym_4638 (primeDef_163 p 0 1) Ψ.aux_sym_3452
  set w := a.aux_sym_4638 (primeDef_163 p 0 1) Ψ.sig
  have hn : aux_sym_2804 u * (ε / B) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ hB, mul_comm ε]
    exact mul_le_mul_of_nonneg_right (by linarith [aux_eq_lem_12625 a (primeDef_163 p 0 1) Ψ.aux_sym_3452, aux_le_lem_8628 Ψ]) hε.le
  rw [← aux_eq_lem_15209 a (primeDef_163 p 0 1), cut.sig hc (aux_le_lem_6922 h_step_47278 X.aux_sym_9629)]
  linarith [aux_le_lem_8565 c (aux_lem_16353 X.aux_sym_2786 j' 0 ϱ (aux_lem_28005 h_step_46892 (hc i₀))) w, aux_sym_876 u Φ₀.sig,
    dist_le_lem_5 u (c.aux_sym_10573.aux_sym_4638 w) Φ₀.sig, aux_sym_876 u (c.aux_sym_10573.aux_sym_4638 w), mul_le_mul_of_nonneg_left hd
    (aux_sym_6881 u), cut.aux_le_lem_6218 (fun i => aux_lem_28005 h_step_46892 (hc i)) Φ₀.sig]

theorem aux_le_lem_6761 (hM : M.aux_sym_127 = 1) (d : AuxNs1852 a b) {X : AuxNs112 a} {X' : AuxNs112 b}
    (hX : d.aux_sym_9908 X X') (z : N.F) (hz : aux_sym_6440.AuxNs5301 X'.V X'.V' z) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : AuxNs473 X ε) (Ψ : AuxNs473 X.aux_decl_343 ε), (∀ Z, Φ.AuxNs11 ε Z) ∧ (∀ Y, Φ.aux_sym_384 ε Y) ∧ (∀ Z, Ψ.AuxNs11 ε Z) ∧
      (∀ Y, Ψ.aux_sym_384 ε Y) ∧ aux_sym_6129 (d.aux_sym_4638 (a.aux_sym_4638 (primeDef_163 p 0 1) Ψ.sig)) z - ε ≤ aux_sym_6129 (d.aux_sym_4638 Φ.sig) z := by
  obtain ⟨h₁, h₂⟩ := aux_eq_lem_12868 hX
  have ho := X'.aux_lem_27520
  rw [← h₁, ← h₂] at hz ho
  obtain ⟨h_step_8403, off⟩ := aux_le_lem_4437 hM (aux_lem_19545 X) (aux_lem_22008 X 1).symm _ (aux_lem_5823 X) (0 : K)
    d.toAuxStruct334 ho z hz hε
  obtain ⟨j₁, h_step_47620, aux_sym_4056⟩ := aux_eq_lem_10906 hM X hε
  obtain ⟨j₂, h_step_6913, aux_sym_2722⟩ := aux_eq_lem_10906 hM X.aux_decl_343 hε
  obtain ⟨θ, hθ, θ', h_step_23956, hle⟩ := off (max h_step_8403 (max h_step_47620 h_step_6913)) (le_max_left ..) (max j₁ j₂)
  obtain ⟨Φ, hΦ, pos, var, -⟩ := aux_sym_4056 _ (le_max_left ..) _ (le_max_of_le_right (le_max_left ..)) θ
    hθ
  obtain ⟨Ψ, hΨ, h_step_46892, h_step_33426, -⟩ := aux_sym_2722 _ (le_max_right ..) _ (le_max_of_le_right (le_max_right ..))
    θ' h_step_23956
  refine ⟨Φ, Ψ, fun Z => aux_lem_423 (pos Z) hε.le, var, fun Z => aux_lem_423 (h_step_46892 Z) hε.le, h_step_33426, ?_⟩
  rw [AuxNs473.sig, AuxNs473.sig, AuxNs473.H₀, AuxNs473.H₀, hΦ, hΨ, nnreal_lem_51 hM X, nnreal_lem_13 hM X (aux_lem_22008 X 1).symm]
  exact hle

end aux_sym_4249.aux_sym_1256
