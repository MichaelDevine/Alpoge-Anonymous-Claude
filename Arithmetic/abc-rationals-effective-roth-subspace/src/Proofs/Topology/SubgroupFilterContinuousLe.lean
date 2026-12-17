module

public import Proofs.Finset.SubgroupNnrealFinset

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs6234
open aux_sym_10020 AuxNs355

section Cone
variable {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {𝒦 : Set X}

theorem aux_le_lem_3648 (h : AuxNs5943 𝒦) (hc : IsClosed 𝒦) {z z' : X} (e : ∀ u ∈ 𝒦, aux_sym_6129 z u ≤ aux_sym_6129 z' u) :
    aux_sym_2804 (proj 𝒦 z) ≤ aux_sym_2804 (proj 𝒦 z') := by
  obtain ⟨mem, sq, -⟩ := dist_le_lem_121 h hc z
  have h₁ := (dist_le_lem_121 h hc z').2.2.1 _ mem
  have h₂ := (le_abs_self _).trans (aux_le_lem_2748 (proj 𝒦 z') (proj 𝒦 z))
  have h₃ := e _ mem
  refine le_of_not_gt fun lt => ?_
  nlinarith [aux_sym_6881 (proj 𝒦 z')]

theorem aux_eq_lem_5884 (h : AuxNs5943 𝒦) (hc : IsClosed 𝒦) {z u : X} (hu : u ∈ 𝒦) (e : ∀ v ∈ 𝒦, aux_sym_6129 z v ≤ aux_sym_6129 u v)
    (e' : aux_sym_2804 u ^ 2 ≤ aux_sym_6129 z u) : proj 𝒦 z = u := by
  have short := aux_le_lem_3648 h hc e
  rw [aux_eq_lem_16652 (h.aux_sym_571 hc) hu] at short
  have aux_sym_3679 := (dist_le_lem_121 h hc z).2.2.2.2 u hu
  have sq := pow_le_pow_left₀ (aux_sym_6881 _) short 2
  exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))).symm

theorem dist_eq_lem_30 (h : AuxNs5943 𝒦) (hc : IsClosed 𝒦) (z : X) :
    aux_sym_2804 z ^ 2 = aux_sym_2804 (proj 𝒦 z) ^ 2 + dist z (proj 𝒦 z) ^ 2 := by
  rw [dist_lem, (dist_le_lem_121 h hc z).2.1]
  ring
end Cone

section Hull
variable {X : Type} [MulAction auxDef_4947 X] [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] [IsIsometricSMul auxDef_4947 X]
  [SMulCommClass auxDef_4947 ℝ≥0 X] {Δ : Type}

def subgroupFinsetDef_8 (Z : aux_sym_1797 → Δ) (J : Finset aux_sym_247) : Subgroup auxDef_4947 :=
  aux_sym_472 (Setoid.ker Z) ⊓ (subgroupFinsetDef_3 J).subgroupOf (aux_sym_4202 aux_sym_247)

theorem iff_of_finset_lem_37 {Z : aux_sym_1797 → Δ} {J : Finset aux_sym_247} {g : auxDef_4947} : g ∈ subgroupFinsetDef_8 Z J ↔ aux_decl_574 g Z = Z ∧ Renaming g.1 J :=
  and_congr aux_iff_lem_827.symm Iff.rfl

theorem of_finset_lem_45 (Z : aux_sym_1797 → Δ) (J : Finset aux_sym_247) : Finite (subgroupFinsetDef_8 Z J) :=
  haveI := of_finset_lem_343 J
  Finite.of_injective (fun g : subgroupFinsetDef_8 Z J => (⟨g.1.1, g.2.2⟩ : subgroupFinsetDef_3 J)) fun _ _ e =>
    Subtype.ext (Subtype.ext (congrArg (fun s : subgroupFinsetDef_3 J => s.1) e))

theorem mem_of_finset_lem_66 {I I₀ : Finset aux_sym_247} (hd : Disjoint I I₀) {Z : aux_sym_1797 → Δ} (aux_sym_5944 : DependsOn Z (I : Set aux_sym_247))
    {y : X} (hy : AuxNs6681 I y) {A : Set X} (hA : AuxNs2133 A)
    (h : ∀ (g : auxDef_4947) (J : Finset aux_sym_247), aux_decl_574 g Z = Z → Renaming g.1 J → Disjoint J I₀ → g • y ∈ A) :
    aux_decl_921 Z y ∈ A := by
  let F : Finset aux_sym_247 → Set X := fun J => {v | ∀ g ∈ subgroupFinsetDef_8 Z (J \ I₀), g • v = v}
  have cc : ∀ J, AuxNs2133 (F J) := fun J => (aux_eq_lem_13789 _).1.aux_sym_571 (aux_eq_lem_13789 _).2
  have anti : Antitone F := fun J J' aux_sym_5952 v aux_sym_6589 g hg =>
    aux_sym_6589 g (iff_of_finset_lem_37.2 ((iff_of_finset_lem_37.1 hg).imp_right fun r => r.mono (Finset.sdiff_subset_sdiff aux_sym_5952 le_rfl)))
  have inter : ⋂ J, F J = {v : X | ∀ (g : auxDef_4947) (J : Finset aux_sym_247), aux_decl_574 g Z = Z → Renaming g.1 J →
      Disjoint J I₀ → g • v = v} := by
    refine Set.ext fun v => ⟨fun aux_sym_6589 g J hg r aux_sym_5952 => Set.mem_iInter.1 aux_sym_6589 J g (iff_of_finset_lem_37.2 ⟨hg, ?_⟩),
      fun aux_sym_6589 => Set.mem_iInter.2 fun J g hg =>
        aux_sym_6589 g _ (iff_of_finset_lem_37.1 hg).1 (iff_of_finset_lem_37.1 hg).2 Finset.sdiff_disjoint⟩
    rwa [Finset.sdiff_eq_self_of_disjoint aux_sym_5952]
  have lim := tendsto_nhds_lem_21 cc anti ⟨0, Set.mem_iInter.2 fun J g _ => aux_sym_9332 g⟩ y
  rw [inter, finset_eq_lem_124 hd aux_sym_5944 hy] at lim
  refine hA.closed.mem_of_tendsto lim (.of_forall fun J => ?_)
  have := of_finset_lem_45 Z (J \ I₀)
  let _ := Fintype.ofFinite (subgroupFinsetDef_8 Z (J \ I₀))
  have : IsIsometricSMul (subgroupFinsetDef_8 Z (J \ I₀)) X := ⟨fun g => isometry_smul X g.1⟩
  have fixed : F J = MulAction.fixedPoints (subgroupFinsetDef_8 Z (J \ I₀)) X :=
    Set.ext fun v => ⟨fun aux_sym_6589 g => aux_sym_6589 g.1 g.2, fun aux_sym_6589 g hg => aux_sym_6589 ⟨g, hg⟩⟩
  rw [fixed, ← finset_card_lem_3]
  refine aux_mem_lem_805 _ _ _ (fun _ _ => by positivity) (by simp) hA fun g _ => ?_
  exact h g.1 _ (iff_of_finset_lem_37.1 g.2).1 (iff_of_finset_lem_37.1 g.2).2 Finset.sdiff_disjoint
end Hull

variable {K : Type} [Field K] {W : AuxStruct53 K} [W.IsDense] {Γ Δ : Type} {I I' : Finset aux_sym_247}

theorem dist_eq_lem_24 {x y y' : W.M.F} (hN : AuxNs3846 x) (hx : AuxNs6681 I x) (hy : AuxNs1285 W I y)
    (hy' : AuxNs1285 W I y') : dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' := by
  have one : ∀ v : W.M.F, (aux_sym_788.aux_decl_51 I).g⁻¹ • v = v := fun v => by rw [aux_sym_788.aux_decl_51, inv_one, one_smul]
  exact (dist_eq_lem_138 (B := aux_sym_788.aux_decl_51 I) hN ((one x).symm ▸ hx :) ((one y).symm ▸ hy :) ((one y').symm ▸ hy' :)).1

theorem aux_le_lem_4896 {x y : W.M.F} (hN : AuxNs3846 x) (hx : AuxNs6681 I x) (hy : AuxNs1285 W I y) (u : W.M.F) :
    AuxNs2133 {w | AuxNs1285 W I w ∧ aux_sym_6129 (x ⊞₂ y) u ≤ aux_sym_6129 (x ⊞₂ w) u} := by
  obtain ⟨cone, closed⟩ := of_finset_lem_292 (W := W) I
  have cont : Continuous fun w : W.M.F => aux_sym_6129 (x ⊞₂ w) u :=
    continuous_lem_125.comp ((continuous_lem_69.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const)
  refine ⟨closed.inter (isClosed_le continuous_const cont), ?_, y, hy, le_rfl⟩
  intro w hw w' hw' t ht
  have mem := (cone.aux_sym_571 closed).convex w hw.1 w' hw'.1 t ht
  have aux_sym_3431 : x ⊞₂ aux_sym_3431 w w' t = aux_sym_3431 (x ⊞₂ w) (x ⊞₂ w') t := by
    refine eq_of_dist_lem_12 ht ?_ ?_
    · rw [dist_eq_lem_24 hN hx hw.1 mem, dist_eq_lem_24 hN hx hw.1 hw'.1, dist_eq_lem_81 w w' ht]
    · rw [dist_eq_lem_24 hN hx mem hw'.1, dist_eq_lem_24 hN hx hw.1 hw'.1, dist_eq_lem_7 w w' ht]
  have aux_sym_1205 := aux_lem_5031 u (x ⊞₂ w) (x ⊞₂ w') t ht
  refine ⟨mem, ?_⟩
  rw [aux_sym_3431, aux_sym_876 _ u, aux_sym_876 _ u]
  have h₁ := hw.2
  have h₂ := hw'.2
  rw [aux_sym_876 _ u, aux_sym_876 _ u] at h₁ h₂
  nlinarith [ht.1, ht.2]

theorem le_of_finset_lem_148 (hd : Disjoint I I') {Z' : aux_sym_1797 → Δ} (hZ' : DependsOn Z' (I' : Set aux_sym_247)) {x y u : W.M.F}
    (hN : AuxNs3846 x) (hx : AuxNs6681 I x) (hy : AuxNs6681 I' y)
    (hu : ∀ (g : auxDef_4947) (J : Finset aux_sym_247), aux_decl_574 g Z' = Z' → Renaming g.1 J → Disjoint J I → g • u = u) :
    aux_sym_6129 (x ⊞₂ y) u ≤ aux_sym_6129 (x ⊞₂ aux_decl_921 Z' y) u := by
  refine (mem_of_finset_lem_66 hd.symm hZ' hy (aux_le_lem_4896 hN hx (hy.aux_sym_90 hd) u) fun g J hg r aux_sym_5952 => ?_).2
  refine ⟨(hy.aux_sym_90 hd).g r aux_sym_5952.symm, le_of_eq ?_⟩
  rw [← aux_sym_5245 g, aux_sym_5795, hx g J r aux_sym_5952.symm, hu g J hg r aux_sym_5952]

theorem aux_eq_lem_12863 (hd : Disjoint I I') {x y : W.M.F} (hN : AuxNs3846 x) (hx : AuxNs6681 I x) (hy : AuxNs6681 I' y) :
    finsetDef_238 I (x ⊞₂ y) = x ⊞₂ aux_sym_10645 y := by
  obtain ⟨cone, closed⟩ := of_finset_lem_31 (X := W.M.F) I
  obtain ⟨inv, sq, -⟩ := dist_le_lem_121 aux_lem_2902.1 aux_lem_2902.2 y
  have aux_sym_8686 : aux_sym_6129 x (aux_sym_10645 y) = 0 := hN.aux_sym_6021 ⟨I, hx⟩ inv
  refine aux_eq_lem_5884 cone closed (cone.box _ hx _ fun g _ _ _ => inv g) (fun v aux_sym_6589 => ?_) ?_
  · rw [← aux_eq_lem_8332 ()]
    exact le_of_finset_lem_148 hd (fun _ _ _ => rfl) hN hx hy fun g J _ r aux_sym_5952 => aux_sym_6589 g J r aux_sym_5952.symm
  · have h₁ := aux_lem_27896 (x ⊞₂ y) x (aux_sym_10645 y)
    have h₂ := aux_lem_27896 x x y
    have h₃ := aux_lem_27896 (aux_sym_10645 y) x y
    rw [aux_sym_2604, eq_zero_of_finset_lem_24 hd hN hx hy, aux_sym_876] at h₂
    rw [aux_sym_876 _ x, aux_sym_8686, aux_sym_876 _ y, aux_sym_876 (aux_sym_10645 y)] at h₃
    rw [aux_eq_lem_15214, aux_sym_8686]
    change aux_sym_6129 y (aux_sym_10645 y) = aux_sym_2804 (aux_sym_10645 y) ^ 2 at sq
    linarith

end aux_sym_4249.aux_sym_1256.AuxNs6234
