import Proofs.General.AuxLemmas772

noncomputable section

open Set Filter Topology

namespace aux_sym_5167.aux_sym_7962.Order
open AuxNs5459 (AuxStruct22 aux_sym_1914)

private theorem aux_lem_13611 {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G]
    [MulAction G Z] {π : Z → X} (h : AuxNs186 G π univ) (Ω : Set X) : AuxNs186 G π Ω where
  covering := h.covering.mono (subset_univ Ω)
  cont := h.cont
  inv := h.inv
  surj x _ := h.surj x (mem_univ x)
  trans z z' _ hz := h.trans z z' (mem_univ _) hz

private theorem aux_lem_15667 {X : Type} [TopologicalSpace X] {d : ℕ} (C : aux_sym_2191 X 1) (y : X → AuxStruct22 (d + 2))
    (hy : C.continuousDef_25 y) : C.AuxNs670 (aux_sym_18 y) := by
  refine ⟨d + 2, fun i x => y x i, hy.2.2, fun x _ => ⟨?_, rfl⟩⟩
  show 0 < ∑ i, ‖y x i‖ ^ 2
  have h1 : ‖y x 1‖ ^ 2 = 1 := by rw [(hy.2.1 x).2.2]; simp
  calc (0 : ℝ) < ‖y x 1‖ ^ 2 := by rw [h1]; exact one_pos
    _ ≤ ∑ i, ‖y x i‖ ^ 2 :=
      Finset.single_le_sum (f := fun i => ‖y x i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ 1)

theorem aux_lem_7551 : auxDef_5396 := by
  intro aux_sym_8186 aux_sym_8852 aux_sym_7423 shrink aux_sym_2760 d A X Z _ _ _ C y π ι s L hC hy aux_sym_3375 hL hs h_step_18833
  have h_step_16802 : ∀ Ω, AuxNs186 A.G π Ω := aux_lem_13611 aux_sym_3375.1
  have hB : {t | ¬complexDef_156 C π s (aux_sym_283 t)}.Finite := aux_sym_7423 X Z A.G C π s L hC (h_step_16802 _) hL hs h_step_18833
  obtain ⟨Δ', aux_sym_2720, aux_sym_3024, h_step_6903⟩ := shrink X C _ hC hB
  set C' : aux_sym_2191 X 1 := ⟨{x ∈ C.Ω | C.p x 0 ∉ {t | ¬complexDef_156 C π s (aux_sym_283 t)}}, C.p, Δ'⟩
  have hsub : C'.Ω ⊆ C.Ω := fun x hx => hx.1
  have h_step_40548 : C.AuxNs627 (aux_sym_18 y) := Submodule.subset_span (aux_lem_15667 C y hy)
  obtain ⟨hL', h_step_13698⟩ := h_step_6903 L hL
  obtain ⟨h_step_55441, h_step_39297⟩ := h_step_6903 _ h_step_40548
  have hcont : ∀ φ, C'.AuxNs627 φ → ContinuousOn φ C'.Ω := fun φ hφ =>
    ((aux_sym_8186.aux_sym_11016 1 X C' aux_sym_2720).2.2.2.2.2.2.2.2 φ hφ).1
  have h_step_15124 : aux_decl_860 A.G C' π A.c s L := by
    refine ⟨aux_sym_2720, h_step_16802 _, A.fld_912, A.aux_sym_5559, ?_, hcont L hL', ?_⟩
    · exact ⟨fun O σ hσ => hs.1 O σ ⟨hσ.1, hσ.2.1, fun ξ hξ => ⟨hsub (hσ.2.2 ξ hξ).1, (hσ.2.2 ξ hξ).2⟩⟩,
        hs.2.imp fun K hK x hx => hK x (hsub hx)⟩
    · intro ξ x hx
      have hA : complexDef_156 C π s (aux_sym_283 (C.p x 0)) := by
        by_contra h
        exact hx.1.2 h
      have aux_sym_2202 : C.p x = aux_sym_283 (C.p x 0) := funext fun i => by rw [Subsingleton.elim i 0]; rfl
      exact hA x ⟨hx.1.1, aux_sym_2202⟩
  obtain ⟨k, β, e, σ, r₀, h_step_13132⟩ := aux_sym_8186.aux_sym_1207 X C' aux_sym_2720
  have hE := aux_sym_8186.fld_1389 X C' k β e σ r₀ aux_sym_2720 h_step_13132
  choose a ha using fun i => hE.2.2.2.1 (aux_sym_18 y) i h_step_55441
  have h_step_47203 : ∀ i, complexEventuallyNhdsDef_12 A.G π A.c (σ i) (-a i) := by
    intro i
    have h_step_52181 : ∀ j, MeromorphicAt (fun t => (y ∘ σ i) t j) 0 := fun j =>
      (hE.2.1 _ (aux_sym_3024 _ (hy.2.2 j)).1).mp (aux_sym_3024 _ (hy.2.2 j)) i
    have key := aux_sym_8852 d A (y ∘ σ i) (a i) h_step_52181
      (Filter.Eventually.of_forall fun t => ⟨(hy.2.1 _).1, (hy.2.1 _).2.1⟩) (ha i)
    unfold complexEventuallyNhdsDef_12 at key ⊢
    filter_upwards [key] with r hr γ hγ h_step_356 g hg
    refine hr (ι ∘ γ) (aux_sym_3375.2.1.comp_continuousOn hγ) (fun θ hθ => ?_) g ?_
    · simp only [Function.comp]
      rw [aux_sym_3375.2.2.2, h_step_356 θ hθ]
    · simp only [Function.comp]
      rw [hg, aux_sym_3375.2.2.1]
  have : Nonempty A.T := ⟨A.t₀⟩
  have h_step_45619 : C'.auxDef_8461 L (C'.aux_sym_327 L) := ((aux_sym_8186.degree X C' aux_sym_2720).2.2.2.2 L hL').1
  have hbound := aux_sym_2760 X Z A.G A.T C' π A.c s L (C'.aux_sym_327 L) k β e σ r₀ (fun i => -a i) h_step_15124 h_step_45619
    h_step_13132 h_step_47203
  have h_step_32279 : C'.aux_sym_327 (aux_sym_18 y) = -∑ i, a i :=
    (aux_sym_8186.degree X C' aux_sym_2720).1 _ _ (hE.2.2.2.2.1 (aux_sym_18 y) a (hcont _ h_step_55441) ha)
  rw [← h_step_39297, ← h_step_13698, h_step_32279]
  have hle := le_abs_self (∑ i, -a i)
  rw [Finset.sum_neg_distrib] at hle hbound
  linarith

end aux_sym_5167.aux_sym_7962.Order
