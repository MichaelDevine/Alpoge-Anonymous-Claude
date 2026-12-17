import Proofs.General.AuxLemmas772

noncomputable section

open Set Filter Topology

namespace aux_sym_5167.aux_sym_7962.Order
open AuxNs5459 (AuxStruct22 aux_sym_1914)

private theorem aux_lem_13611 {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G]
    [MulAction G Z] {π : Z → X} {Ω : Set X} (h : AuxNs186 G π univ) : AuxNs186 G π Ω where
  covering := fun x _ => h.covering x (mem_univ x)
  cont := h.cont
  inv := h.inv
  surj := fun x _ => h.surj x (mem_univ x)
  trans := fun z z' _ hz' => h.trans z z' (mem_univ _) hz'

private theorem aux_lem_23556 {X : Type} [TopologicalSpace X] {n : ℕ} {U : aux_sym_2191 X n} {φ : X → ℝ}
    (h : U.AuxNs179 φ) : U.AuxNs627 φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private theorem mvpoly_eval_eq_of_complex_lem_14 {X : Type} {n : ℕ} (U : aux_sym_2191 X (n + 1)) (L : AuxStruct22 (n + 1) × AuxStruct22 (n + 1))
    (s : ℂ) : MvPolynomial.eval (aux_sym_283 s) (U.aux_sym_215 L).Δ = MvPolynomial.eval (L.1 + s • L.2) U.Δ := by
  simp only [aux_sym_2191.aux_sym_215, MvPolynomial.aeval_eq_bind₁]
  rw [MvPolynomial.eval, MvPolynomial.eval₂Hom_bind₁]
  congr 1
  show _ = MvPolynomial.eval₂Hom (RingHom.id ℂ) _
  congr 1
  funext i
  simp [aux_sym_283, mul_comm]

private theorem mem_of_complex_lem_146 {X : Type} {n : ℕ} {U : aux_sym_2191 X (n + 1)}
    {L : AuxStruct22 (n + 1) × AuxStruct22 (n + 1)} {s : ℂ} {x : X} (hx : x ∈ (U.aux_sym_215 L).aux_sym_124 (aux_sym_283 s)) :
    x ∈ U.aux_sym_124 (L.1 + s • L.2) := by
  obtain ⟨⟨h_step_30220, hxL⟩, hxs⟩ := hx
  have hs : U.p x (Fin.last n) = s := congrFun hxs 0
  refine ⟨h_step_30220, ?_⟩
  show U.p x = L.1 + s • L.2
  rw [← hs]
  exact hxL

private theorem of_complex_lem_902 {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
    (frame : convexMvpolyEventuallyDef) {n : ℕ} (U : aux_sym_2191 X (n + 1)) (π : Z → X) (L : AuxStruct22 (n + 1) × AuxStruct22 (n + 1))
    (hU : U.mvpolyEvalDef_9) (hπ : AuxNs186 G π U.Ω) {f : Z → ℂ} (hf : (U.pull π).aux_sym_8435 f) :
    ((U.aux_sym_215 L).pull π).aux_sym_8435 f := by
  have hfr := frame (n + 1) X Z G U π hU hπ
  intro O' σ hσ ξ hξ
  obtain ⟨h_step_27837, h_step_34771, h_step_42434⟩ := hσ
  obtain ⟨⟨h_step_54887, h_step_39849⟩, hp⟩ := h_step_42434 ξ hξ
  obtain ⟨O, τ, hτ, hO, h_step_25136⟩ := hfr.2.2.1 (σ ξ) h_step_54887
  have hloc := (hfr.2.1 O τ hτ).2.2 _ hO
  rw [h_step_25136] at hloc
  have h_step_12211 : U.p (π (σ ξ)) (Fin.last n) = ξ 0 := congrFun hp 0
  have hA : L.1 + ξ 0 • L.2 = U.p (π (σ ξ)) := by rw [← h_step_12211]; exact h_step_39849.symm
  have aux_sym_1012 : Differentiable ℂ fun ζ : AuxStruct22 1 => L.1 + ζ 0 • L.2 := by fun_prop
  have ht : Tendsto σ (𝓝 ξ) (𝓝[π ⁻¹' U.Ω] (σ ξ)) :=
    tendsto_nhdsWithin_iff.2 ⟨h_step_34771.continuousAt (h_step_27837.mem_nhds hξ),
      Filter.mem_of_superset (h_step_27837.mem_nhds hξ) fun ζ hζ => (h_step_42434 ζ hζ).1.1⟩
  have heq : (f ∘ σ) =ᶠ[𝓝 ξ] (f ∘ τ) ∘ fun ζ : AuxStruct22 1 => L.1 + ζ 0 • L.2 := by
    filter_upwards [ht.eventually hloc, h_step_27837.mem_nhds hξ] with ζ h1 h2
    obtain ⟨⟨-, h_step_35215⟩, h_step_34710⟩ := h_step_42434 ζ h2
    have aux_sym_4691 : U.p (π (σ ζ)) (Fin.last n) = ζ 0 := congrFun h_step_34710 0
    have h_step_39185 : L.1 + ζ 0 • L.2 = U.p (π (σ ζ)) := by rw [← aux_sym_4691]; exact h_step_35215.symm
    simp only [Function.comp_apply, h_step_39185]
    exact congrArg f h1.symm
  have hd : DifferentiableAt ℂ ((f ∘ τ) ∘ fun ζ : AuxStruct22 1 => L.1 + ζ 0 • L.2) ξ :=
    ((hf O τ hτ).differentiableAt (hτ.1.mem_nhds (hA ▸ hO))).comp ξ (aux_sym_1012 ξ)
  exact (hd.congr_of_eventuallyEq heq).differentiableWithinAt

theorem aux_lem_29320 : auxDef_8350 := by
  intro aux_sym_8186 pull frame aux_sym_4787 aux_sym_7162 aux_sym_5632 d A n X _ U y L c hU h_step_36678 hL hc h_step_25427
  have hinj : ∀ x, Function.Injective (y x) := fun x => (h_step_36678.2.1 x).1
  obtain ⟨Z, _, _, π, ι, hP⟩ := (pull (d + 2) X y h_step_36678.1 hinj).2 A
  have hπ : AuxNs186 A.G π U.Ω := aux_lem_13611 hP.1
  obtain ⟨f, hf, z₀, hz₀, hfz₀⟩ := aux_sym_4787 (n + 1) (d + 2) A X Z U y π ι L c hU h_step_36678.1 hinj hP hL hc h_step_25427
  obtain ⟨O, hOo, h_step_17529, hO⟩ := aux_sym_7162 (n + 1) X Z A.G U π f hU hπ hf.1 ⟨z₀, hz₀, hfz₀⟩
  have h_step_39849 := aux_sym_8186.line n
  refine ((h_step_39849.2.2.1 O hOo h_step_17529).and_eventually (h_step_39849.2.2.2.2.2 X U hU.1)).mono ?_
  rintro l ⟨⟨s, hs⟩, aux_sym_2720, -, -, aux_sym_3024, -, h_step_6903, -, -⟩
  have hsum : complexNormExpDef_24 (U.aux_sym_215 l) π f L := by
    refine ⟨of_complex_lem_902 frame U π l hU.1 hπ hf.1, ?_⟩
    obtain ⟨C, hC⟩ := hf.2
    exact ⟨C, fun x hx => hC x hx.1⟩
  refine aux_sym_5632 d A X Z (U.aux_sym_215 l) y π ι f L aux_sym_2720 ⟨h_step_36678.1, h_step_36678.2.1, fun i => aux_sym_3024 _ (h_step_36678.2.2 i)⟩ hP
    (h_step_6903 L (aux_lem_23556 hL)) hsum ⟨s, ?_, fun x hx => (hO _ hs).2 x (mem_of_complex_lem_146 hx)⟩
  show MvPolynomial.eval (aux_sym_283 s) (U.aux_sym_215 l).Δ ≠ 0
  rw [mvpoly_eval_eq_of_complex_lem_14]
  exact (hO _ hs).1

end aux_sym_5167.aux_sym_7962.Order
