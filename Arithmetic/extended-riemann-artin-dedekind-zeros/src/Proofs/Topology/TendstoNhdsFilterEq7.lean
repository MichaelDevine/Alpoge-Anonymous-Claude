module
public import Proofs.Topology.FilterEnnrealEq

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace aux_sym_9833.Field
open aux_sym_4249

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

namespace AuxNs1813
variable {T : aux_sym_223} {ω : Module.Basis D ℤ O} {f : ℕ} {h_step_21536 : AuxNs5775 T ω f} {B : AuxNs3670 T ω f}

theorem i_sup_eq_lem_33 (hf : 0 < f) {ι : Type} [Fintype ι] : ∀ S ∈ aux_sym_2308 h_step_21536 B ι, ∀ S' ∈ aux_sym_2308 h_step_21536 B ι,
    h_step_21536.Q.rel S S' = ⨆ φ : ℕ, h_step_21536.Q.rel (S ⊔ S' ⊔ aux_sym_1940 h_step_21536 (φ : ℝ) ((h_step_21536.aux_sym_7042 B).pow ι))
      (S' ⊔ aux_sym_1940 h_step_21536 (φ : ℝ) ((h_step_21536.aux_sym_7042 B).pow ι)) := by
  intro S hS S' hS'
  have key : ∀ φ : ℕ, T.rel (h_step_21536.J ι S ⊔ h_step_21536.J ι S' ⊔ T.aux_sym_9569 (φ : ℝ) (T.o.pow (ι × D)))
      (h_step_21536.J ι S' ⊔ T.aux_sym_9569 (φ : ℝ) (T.o.pow (ι × D))) =
      T.rel (h_step_21536.J ι (S ⊔ S' ⊔ aux_sym_1940 h_step_21536 (φ : ℝ) ((h_step_21536.aux_sym_7042 B).pow ι)))
        (h_step_21536.J ι (S' ⊔ aux_sym_1940 h_step_21536 (φ : ℝ) ((h_step_21536.aux_sym_7042 B).pow ι))) := by
    intro φ
    have hu : B.AuxStruct101 (T.aux_sym_9569 (φ : ℝ) (B.u ι)) := AuxNs3670.AuxStruct101.aux_sym_9569 B B.aux_lem_7351 (AuxNs3670.aux_lem_20516 B) _
    rw [h_step_21536.aux_eq_lem_515, h_step_21536.aux_eq_lem_515, h_step_21536.aux_eq_lem_515, aux_eq_lem_14047, B.aux_eq_lem_2090]
    simp only [← sup_assoc]
    exact B.aux_eq_lem_11163 (AuxNs3670.AuxStruct101.aux_decl_213 B (AuxNs3670.AuxStruct101.aux_decl_213 B hS.2 hS'.2) hu)
      (AuxNs3670.AuxStruct101.aux_decl_213 B hS'.2 hu) _
  rw [h_step_21536.aux_lem_343 hf S S', T.aux_sym_3789 (h_step_21536.J ι S) hS.1 (h_step_21536.J ι S') hS'.1, ENNReal.mul_iSup]
  refine iSup_congr fun φ => ?_
  rw [h_step_21536.aux_lem_343 hf, key φ]

theorem tendsto_nhds_mem_lem_6 (hf : 0 < f) {ι : Type} [Fintype ι] : ∀ A ∈ aux_sym_2153 h_step_21536 B ι, Tendsto (fun φ : ℝ =>
    h_step_21536.Q.rel A (aux_sym_1940 h_step_21536 (-φ) ((h_step_21536.aux_sym_7042 B).pow ι)) + h_step_21536.Q.rel (aux_sym_1940 h_step_21536 φ ((h_step_21536.aux_sym_7042 B).pow ι)) A) atTop (𝓝 0) := by
  intro A hA
  have hXC : h_step_21536.J ι A ∈ T.C (ι × D) := hA.1.1
  have hXI : B.AuxStruct101 (h_step_21536.J ι A) := hA.1.2
  have hZC : h_step_21536.J ι A ⊔ B.u' ι ∈ T.C (ι × D) := (T.C _).sup_mem hXC B.aux_mem_lem_1104
  have h_step_30074 : h_step_21536.J ι A ⊔ B.u' ι ∈ T.L (ι × D) := by
    rw [aux_sym_223.aux_iff_lem_990 hZC, ← B.sup ι]
    refine ne_top_of_le_ne_top ?_ (aux_le_lem_3682 _ _ _)
    rw [T.aux_sym_7315 (le_sup_right : B.u' ι ≤ h_step_21536.J ι A ⊔ B.u' ι), add_zero]
    exact ne_top_of_le_ne_top hA.2 (aux_le_lem_3213 _ le_sup_left)
  have h2 : Tendsto (fun φ : ℝ => T.rel (T.aux_sym_9569 φ (B.u ι)) (h_step_21536.J ι A)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails _ h_step_30074)
      (fun _ => zero_le) (fun φ => ?_)
    show T.rel (T.aux_sym_9569 φ (B.u ι)) (h_step_21536.J ι A) ≤ _
    calc T.rel (T.aux_sym_9569 φ (B.u ι)) (h_step_21536.J ι A)
        = T.rel (T.aux_sym_9569 φ (B.u ι) ⊔ T.aux_sym_9569 0 (B.u' ι)) (h_step_21536.J ι A ⊔ T.aux_sym_9569 0 (B.u' ι)) :=
          (B.aux_eq_lem_11163 (AuxNs3670.AuxStruct101.aux_sym_9569 B B.aux_lem_7351 (AuxNs3670.aux_lem_20516 B) φ) hXI 0).symm
      _ = T.rel (T.aux_sym_9569 φ (B.u ι)) (h_step_21536.J ι A ⊔ B.u' ι) := by
          rw [aux_sym_223.aux_eq_lem_845 B.aux_mem_lem_1104, aux_eq_lem_12186 _ le_sup_right]
      _ ≤ T.rel (T.aux_sym_9569 φ (T.o.pow (ι × D))) (h_step_21536.J ι A ⊔ B.u' ι) := by
          apply aux_le_lem_6658
          rw [B.aux_eq_lem_2090]
          exact le_sup_left
      _ ≤ _ := le_add_self
  have h1 : Tendsto (fun φ : ℝ => T.rel (h_step_21536.J ι A) (T.aux_sym_9569 (-φ) (B.u ι))) atTop (𝓝 0) := hXI
  have e1 := h_step_21536.tendsto_nhds_lem_214 hf (fun _ : ℝ => A) (fun φ : ℝ => aux_sym_1940 h_step_21536 (-φ) ((h_step_21536.aux_sym_7042 B).pow ι))
    (by simpa only [aux_eq_lem_14047] using h1)
  have e2 := h_step_21536.tendsto_nhds_lem_214 hf (fun φ : ℝ => aux_sym_1940 h_step_21536 φ ((h_step_21536.aux_sym_7042 B).pow ι)) (fun _ : ℝ => A)
    (by simpa only [aux_eq_lem_14047] using h2)
  simpa only [add_zero] using e1.add e2

end AuxNs1813

end aux_sym_9833.Field
