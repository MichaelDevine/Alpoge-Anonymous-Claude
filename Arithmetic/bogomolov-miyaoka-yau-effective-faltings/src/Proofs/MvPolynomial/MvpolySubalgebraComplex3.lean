import Proofs.General.AuxLemmas941

open Set Topology Filter Metric

namespace aux_sym_5167.aux_sym_7962.aux_sym_279
open AuxNs5459 (AuxStruct22)

private lemma aux_lem_26000 {X : Type} [TopologicalSpace X] {n : ℕ} {Ω Ω' : Set X} {p : X → AuxStruct22 n}
    {Δ : MvPolynomial (Fin n) ℂ} (h : Ω ⊆ Ω') {O : Set (AuxStruct22 n)} {σ : AuxStruct22 n → X}
    (hs : aux_sym_2191.auxDef_2664 ⟨Ω, p, Δ⟩ O σ) : aux_sym_2191.auxDef_2664 ⟨Ω', p, Δ⟩ O σ :=
  ⟨hs.1, hs.2.1, fun ζ hζ => ⟨h (hs.2.2 ζ hζ).1, (hs.2.2 ζ hζ).2⟩⟩

private lemma of_complex_lem_862 {X : Type} [TopologicalSpace X] {n : ℕ} {Ω Ω' : Set X} {p : X → AuxStruct22 n}
    {Δ : MvPolynomial (Fin n) ℂ} (h : Ω ⊆ Ω') {f : X → ℂ} (hf : aux_sym_2191.AuxNs3221 ⟨Ω', p, Δ⟩ f) :
    aux_sym_2191.AuxNs3221 ⟨Ω, p, Δ⟩ f := by
  obtain ⟨aux_sym_5811, a, C, hC⟩ := hf
  exact ⟨fun O σ hs => aux_sym_5811 O σ (aux_lem_26000 h hs), a, C, fun x hx => hC x (h hx)⟩

private lemma of_mvpoly_complex_lem_6 (aux_sym_8886 : mvpolyComplexDerivDef_4) {X : Type} [TopologicalSpace X] {n : ℕ}
    (p : X → AuxStruct22 n) (Δ : MvPolynomial (Fin n) ℂ) (hU : aux_sym_2191.mvpolyEvalDef_9 ⟨univ, p, Δ⟩) (x : X) :
    IsOpen (connectedComponent x) := by
  have hL := aux_sym_8886 n X ⟨univ, p, Δ⟩ hU
  have hp : Continuous p := continuousOn_univ.mp hL.1
  rw [isOpen_iff_mem_nhds]
  intro y hy
  rw [connectedComponent_eq hy]
  have hΔ : MvPolynomial.eval (p y) Δ ≠ 0 := hU.2.1 y (mem_univ y)
  have hopen : IsOpen {ζ : AuxStruct22 n | MvPolynomial.eval ζ Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval Δ) continuous_const
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen (p y) hΔ
  obtain ⟨σ, hσ, hbij⟩ := hL.2.2.1 (ball (p y) r) isOpen_ball (convex_ball _ _) hball
  obtain ⟨i, -, hi⟩ := (hbij (p y) (mem_ball_self hr)).surjOn ⟨mem_univ y, rfl⟩
  have hconn : IsPreconnected (σ i '' ball (p y) r) :=
    (convex_ball _ r).isPreconnected.image _ (hσ i).2.1
  have hsub : σ i '' ball (p y) r ⊆ connectedComponent y :=
    hconn.subset_connectedComponent ⟨p y, mem_ball_self hr, hi⟩
  have h_step_42453 := hL.2.2.2.1 (ball (p y) r) (σ i) (hσ i) (p y) (mem_ball_self hr)
  simp only [hi, nhdsWithin_univ] at h_step_42453
  filter_upwards [h_step_42453, hp.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hr))]
    with z hz hzb
  exact hsub ⟨p z, hzb, hz⟩

theorem aux_lem_16223 : auxDef_1423 := by
  intro aux_sym_8186 aux_sym_646 h_step_12084 h_step_23874 aux_sym_7482 aux_sym_4901 h_step_790 k K ι _ _ _ _ _ n ξ D u hM hξ hD
  obtain ⟨t, Δ, Z, aux_sym_5944, hu⟩ := aux_sym_646 k K ι n ξ u hM hξ
  obtain ⟨-, -, hΔ, aux_sym_1515, -⟩ := h_step_12084 k K n ξ t Δ Z aux_sym_5944
  obtain ⟨h_step_37212, ⟨x⟩, aux_sym_3024⟩ := h_step_23874 k K n ξ t Δ Z aux_sym_5944
  have aux_sym_2511 := aux_sym_7482 k K n ξ t Δ Z aux_sym_5944 D hD
  have aux_sym_7917 := aux_sym_4901 k K n ξ t Δ Z aux_sym_5944
  have h_step_14705 := h_step_790 k K n ξ t Δ Z aux_sym_5944
  have hL := aux_sym_8186.aux_sym_8886 n _ _ h_step_37212
  have hclosed := isClosed_connectedComponent (x := x)
  have hopen := of_mvpoly_complex_lem_6 aux_sym_8186.aux_sym_8886 _ _ h_step_37212 x
  have hsub : connectedComponentIn univ x ⊆ univ := subset_univ _
  refine ⟨mvpolySubalgebraAevalDef_3 ξ t Δ, mvpolyAlgHomComplexDef_9 ξ t Δ (connectedComponentIn univ x), ⟨?_, hL.2.2.2.2.2.2.2 x (mem_univ x), ?_,
    rfl, fun s hs => of_complex_lem_862 hsub (aux_sym_3024 s hs), fun s hs j => ⟨(aux_sym_2511 s hs j).1, fun O τ hτ =>
      (aux_sym_2511 s hs j).2 O τ (aux_lem_26000 hsub hτ)⟩, aux_sym_7917, h_step_14705 _ ?_⟩, fun i => ?_⟩
  · exact Subalgebra.fg_def.mpr ⟨_, ((finite_range ξ).insert _).insert _, rfl⟩
  · rw [connectedComponentIn_univ]
    exact ⟨hclosed, hopen⟩
  · rw [connectedComponentIn_univ]
    exact ⟨hclosed, hopen⟩
  · obtain ⟨S, hS⟩ := hu i
    have hinv : (MvPolynomial.aeval ξ Δ)⁻¹ ∈ mvpolySubalgebraAevalDef_3 ξ t Δ :=
      Algebra.subset_adjoin (mem_insert_of_mem _ (mem_insert _ _))
    have hmem := mul_mem hinv (aux_sym_1515 S).1
    rwa [hS, inv_mul_cancel_left₀ hΔ] at hmem

end aux_sym_5167.aux_sym_7962.aux_sym_279
