import Proofs.General.AuxDefs27

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs289

open AuxNs5459 (matrixComplexAnalyticDef_2 AuxNs2591 integralComplexNormDef measureIntegralComplexDef_2)

namespace AuxNs4739

open MeasureTheory Set Filter Topology AuxNs5459
open scoped ENNReal

variable {n : ℕ} {X : Type} [TopologicalSpace X] (U : aux_sym_2191 X n)

open Classical in
def auxDef_2034 (z : U.Ω) (σ : AuxStruct22 n → X) (ξ : AuxStruct22 n) : U.Ω :=
  if h : σ ξ ∈ U.Ω then ⟨σ ξ, h⟩ else z

omit [TopologicalSpace X] in
theorem aux_eq_lem_8231 {z : U.Ω} {σ : AuxStruct22 n → X} {ξ : AuxStruct22 n} (h : σ ξ ∈ U.Ω) :
    (auxDef_2034 U z σ ξ : X) = σ ξ := by
  simp [auxDef_2034, h]

theorem aux_lem_12942 [MeasurableSpace U.Ω] (hU : U.mvpolyEvalDef_9) (C : AuxNs2555 U.Ω n)
    (hp : ∀ x, C.p x = U.p x) (hb : C.base = {ξ | MvPolynomial.eval ξ U.Δ ≠ 0}) (z : U.Ω)
    {O : Set (AuxStruct22 n)} {σ : AuxStruct22 n → X} (h : U.auxDef_2664 O σ) : C.auxDef_2664 O (auxDef_2034 U z σ) := by
  obtain ⟨hO, hc, hσ⟩ := h
  refine ⟨hO, fun ξ hξ => ?_, ?_, fun ξ hξ => ?_⟩
  · rw [hb]
    have := hU.2.1 _ (hσ ξ hξ).1
    rwa [(hσ ξ hξ).2] at this
  · rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact hc.congr fun ξ hξ => aux_eq_lem_8231 U (hσ ξ hξ).1
  · rw [hp, aux_eq_lem_8231 U (hσ ξ hξ).1, (hσ ξ hξ).2]

theorem aux_decl_441 (h_step_42453 : ∀ O σ, U.auxDef_2664 O σ → ∀ ξ ∈ O, ∀ᶠ x in 𝓝[U.Ω] (σ ξ), σ (U.p x) = x)
    {O O' : Set (AuxStruct22 n)} {σ τ : AuxStruct22 n → X} (hσ : U.auxDef_2664 O σ) (hτ : U.auxDef_2664 O' τ)
    {ξ : AuxStruct22 n} (hξ : ξ ∈ O) (h_step_26704 : ξ ∈ O') (he : σ ξ = τ ξ) : σ =ᶠ[𝓝 ξ] τ := by
  have hO : O ∈ 𝓝 ξ := hσ.1.mem_nhds hξ
  have ht : Tendsto σ (𝓝 ξ) (𝓝[U.Ω] (τ ξ)) := by
    rw [← he, tendsto_nhdsWithin_iff]
    exact ⟨(hσ.2.1.continuousAt hO).tendsto,
      Filter.mem_of_superset hO fun η h => (hσ.2.2 η h).1⟩
  filter_upwards [ht.eventually (h_step_42453 O' τ hτ ξ h_step_26704), hO] with η h1 h2
  rw [(hσ.2.2 η h2).2] at h1
  exact h1.symm

end AuxNs4739

open AuxNs4739 MeasureTheory Set Filter Topology AuxNs5459 in
open scoped ENNReal in
open Classical in
theorem AuxNs4739 : auxDef_9354 := by
  intro h_step_21535 aux_sym_4492 aux_sym_7687 n X _ U _ _ hU
  obtain ⟨hpc, -, hsplit, h_step_42453, h_step_52819, -, -, -⟩ := aux_sym_4492 n X U hU
  obtain ⟨⟨aux_sym_4050, aux_sym_9897, -, hμ⟩, -⟩ := aux_sym_7687 n X U hU
  obtain ⟨μ, -, -, h_step_42243⟩ := hμ
  have hbase : ∀ x ∈ U.Ω, MvPolynomial.eval (U.p x) U.Δ ≠ 0 := hU.2.1
  have hex : ∀ x : U.Ω, ∃ (O : Set (AuxStruct22 n)) (σ : AuxStruct22 n → X),
      U.auxDef_2664 O σ ∧ U.p x ∈ O ∧ σ (U.p x) = x := by
    intro x
    have h0 : U.aux_sym_8435 0 := fun O σ _ => (differentiableOn_const (0 : ℂ)).congr fun _ _ => rfl
    obtain ⟨O, σ, hs, hO, hx, -⟩ := (h_step_52819 0).1 h0 x x.2
    exact ⟨O, σ, hs, hO, hx⟩
  choose O σ hs hO hx using hex
  let C : AuxNs2555 U.Ω n :=
    ⟨fun x => U.p x, fun x => auxDef_2034 U x (σ x), {ξ | MvPolynomial.eval ξ U.Δ ≠ 0}, μ⟩
  have h_step_45126 : ∀ (z : U.Ω) {O' : Set (AuxStruct22 n)} {τ : AuxStruct22 n → X}, U.auxDef_2664 O' τ →
      C.auxDef_2664 O' (auxDef_2034 U z τ) := fun z _ _ h => aux_lem_12942 U hU C (fun _ => rfl) rfl z h
  refine ⟨C, ⟨aux_sym_4050, aux_sym_9897, inferInstance, ?_, ?_, ?_, ?_, ?_⟩, fun _ => rfl, rfl, ?_, ?_⟩
  · exact isOpen_ne_fun (MvPolynomial.continuous_eval U.Δ) continuous_const
  · exact continuousOn_iff_continuous_domRestrict.mp hpc
  · intro x _
    refine ⟨⟨O x, h_step_45126 x (hs x), hO x⟩, ?_⟩
    have hT : Tendsto (fun y : U.Ω => (y : X)) (𝓝 x) (𝓝[U.Ω] (x : X)) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt,
        Filter.Eventually.of_forall fun y => y.2⟩
    have h1 := h_step_42453 _ _ (hs x) _ (hO x)
    rw [hx x] at h1
    filter_upwards [hT.eventually h1] with y hy
    apply Subtype.ext
    change ((auxDef_2034 U x (σ x) (U.p y) : U.Ω) : X) = y
    rw [aux_eq_lem_8231 U (by rw [hy]; exact y.2), hy]
  · intro O' h_step_27837 hc hsub
    rcases isEmpty_or_nonempty U.Ω with hE | hN
    · exact ⟨0, Fin.elim0, fun i => i.elim0, fun ξ _ =>
        ⟨fun i _ => i.elim0, fun i _ => i.elim0, fun y _ => isEmptyElim y⟩⟩
    obtain ⟨z⟩ := hN
    obtain ⟨τ, hτ, hbij⟩ := hsplit O' h_step_27837 hc fun ξ h => hsub h
    refine ⟨U.aux_sym_377, fun i => auxDef_2034 U z (τ i), ⟨fun i => h_step_45126 z (hτ i), fun ξ hξ => ?_⟩⟩
    have hb := hbij ξ hξ
    have hm : ∀ i, τ i ξ ∈ U.aux_sym_124 ξ := fun i => hb.mapsTo (mem_univ i)
    refine ⟨fun i _ => ?_, fun i _ j _ hij => ?_, fun y hy => ?_⟩
    · change U.p (auxDef_2034 U z (τ i) ξ : X) = ξ
      rw [aux_eq_lem_8231 U (hm i).1]
      exact (hm i).2
    · apply hb.injOn (mem_univ i) (mem_univ j)
      have := congrArg Subtype.val hij
      simp only at this
      rwa [aux_eq_lem_8231 U (hm i).1, aux_eq_lem_8231 U (hm j).1] at this
    · obtain ⟨i, -, hi⟩ := hb.surjOn (show (y : X) ∈ U.aux_sym_124 ξ from ⟨y.2, hy⟩)
      refine ⟨i, mem_univ i, Subtype.ext ?_⟩
      simp only at hi ⊢
      rw [aux_eq_lem_8231 U (hm i).1, hi]
  · intro g hg
    let g' : X → ℝ≥0∞ := fun y => if h : y ∈ U.Ω then g ⟨y, h⟩ else 0
    have hr : U.Ω.domRestrict g' = g := funext fun x => by simp [Set.domRestrict, g', x.2]
    obtain ⟨-, hm⟩ := h_step_42243 g' (by rw [hr]; exact hg)
    have hg' : ∀ x : U.Ω, g' x = g x := fun x => by simp [g', x.2]
    calc ∫⁻ x, g x ∂C.μ = ∫⁻ x, g' x ∂μ := lintegral_congr fun x => (hg' x).symm
      _ = ∫⁻ ξ, ∑' x : U.aux_sym_124 ξ, g' x := hm.symm
      _ = ∫⁻ ξ in C.base, ∑' x : U.aux_sym_124 ξ, g' x := by
        refine (setLIntegral_eq_of_support_subset fun ξ hξ => ?_).symm
        by_contra hn
        apply hξ
        have : IsEmpty (U.aux_sym_124 ξ) :=
          ⟨fun y => hn ((show U.p y = ξ from y.2.2) ▸ hbase y y.2.1)⟩
        exact tsum_empty
      _ = ∫⁻ ξ in C.base, ∑' x : C.p ⁻¹' {ξ}, g x := by
        refine lintegral_congr fun ξ => ?_
        let e : (C.p ⁻¹' {ξ}) ≃ U.aux_sym_124 ξ :=
          { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩, invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩,
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        exact (e.tsum_eq fun y => g' y).symm.trans (tsum_congr fun x => hg' x.1)
  · intro f
    constructor
    · intro hf x _
      have hN : O x ∈ 𝓝 (U.p x) := (hs x).1.mem_nhds (hO x)
      refine ((hf _ _ (hs x)).differentiableAt hN).congr_of_eventuallyEq ?_
      filter_upwards [hN] with η hη
      change f (auxDef_2034 U x (σ x) η : X) = f (σ x η)
      rw [aux_eq_lem_8231 U ((hs x).2.2 η hη).1]
    · intro hf O' τ hτ ξ hξ
      let x : U.Ω := ⟨τ ξ, (hτ.2.2 ξ hξ).1⟩
      have hpx : U.p x = ξ := (hτ.2.2 ξ hξ).2
      have hd := hf x (hbase x x.2)
      have h_step_14987 : ξ ∈ O x := hpx ▸ hO x
      have he : τ ξ = σ x ξ := by
        have := hx x
        rw [hpx] at this
        exact this.symm
      have hg := aux_decl_441 U h_step_42453 hτ (hs x) hξ h_step_14987 he
      have hN : O x ∈ 𝓝 ξ := (hs x).1.mem_nhds h_step_14987
      rw [show C.p x = ξ from hpx] at hd
      refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [hg, hN] with η h1 h2
      change f (τ η) = f (auxDef_2034 U x (σ x) η : X)
      rw [aux_eq_lem_8231 U ((hs x).2.2 η h2).1, h1]
  · exact fun g hg => (h_step_42243 g hg).2

end aux_sym_5167.aux_sym_7962.AuxNs289
