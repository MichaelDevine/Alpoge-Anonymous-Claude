module

public import Proofs.Finset.NnrealFinset20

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
  obtain ⟨hp, h₁, -⟩ := dist_le_lem_121 h hc z
  obtain ⟨-, -, h₂', -⟩ := dist_le_lem_121 h hc z'
  nlinarith [e _ hp, h₂' _ hp, aux_sym_6881 (proj 𝒦 z'),
    (le_abs_self _).trans (aux_le_lem_2748 (proj 𝒦 z') (proj 𝒦 z))]

theorem aux_eq_lem_5884 (h : AuxNs5943 𝒦) (hc : IsClosed 𝒦) {z u : X} (hu : u ∈ 𝒦)
    (e : ∀ v ∈ 𝒦, aux_sym_6129 z v ≤ aux_sym_6129 u v) (e' : aux_sym_2804 u ^ 2 ≤ aux_sym_6129 z u) : proj 𝒦 z = u := by
  obtain ⟨hp, h₁, h₂, -⟩ := dist_le_lem_121 h hc z
  have hsq : dist (proj 𝒦 z) u ^ 2 ≤ 0 := by
    rw [dist_lem]; linarith [e _ hp, h₂ u hu, aux_sym_876 (proj 𝒦 z) u]
  exact dist_eq_zero.mp (by nlinarith [dist_nonneg (x := proj 𝒦 z) (y := u)])

theorem dist_eq_lem_30 (h : AuxNs5943 𝒦) (hc : IsClosed 𝒦) (z : X) :
    aux_sym_2804 z ^ 2 = aux_sym_2804 (proj 𝒦 z) ^ 2 + dist z (proj 𝒦 z) ^ 2 := by
  rw [dist_lem]; linarith [(dist_le_lem_121 h hc z).2.1]

end Cone

section Hull

variable {X : Type} [MulAction auxDef_4947 X] [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] [IsIsometricSMul auxDef_4947 X]
  [SMulCommClass auxDef_4947 ℝ≥0 X] {Δ : Type}

def subgroupFinsetDef_8 (Z : aux_sym_1797 → Δ) (J : Finset aux_sym_247) : Subgroup auxDef_4947 :=
  aux_sym_472 (Setoid.ker Z) ⊓ (subgroupFinsetDef_3 J).subgroupOf (aux_sym_4202 aux_sym_247)

theorem iff_of_finset_lem_37 {Z : aux_sym_1797 → Δ} {J : Finset aux_sym_247} {g : auxDef_4947} :
    g ∈ subgroupFinsetDef_8 Z J ↔ aux_decl_574 g Z = Z ∧ Renaming g.1 J := by
  rw [subgroupFinsetDef_8, Subgroup.mem_inf, Subgroup.mem_subgroupOf, ← aux_iff_lem_827]; rfl

theorem of_finset_lem_45 (Z : aux_sym_1797 → Δ) (J : Finset aux_sym_247) : Finite (subgroupFinsetDef_8 Z J) := by
  have := of_finset_lem_343 J
  exact Finite.of_injective (fun g : subgroupFinsetDef_8 Z J => (⟨g.1.1, (iff_of_finset_lem_37.1 g.2).2⟩ : subgroupFinsetDef_3 J))
    fun a b e => Subtype.ext (Subtype.ext (congrArg Subtype.val e :))

private def subgroupFinsetDef_7 (Z : aux_sym_1797 → Δ) (I₀ : Finset aux_sym_247) : Subgroup auxDef_4947 where
  carrier := {g | ∃ J : Finset aux_sym_247, aux_decl_574 g Z = Z ∧ Renaming g.1 J ∧ Disjoint J I₀}
  mul_mem' := fun {g h} ⟨J, h_step_25692, h_step_31856, hgd⟩ ⟨J', h_step_53240, h_step_20671, h_step_3438⟩ =>
    ⟨J ∪ J', show aux_decl_574 g (aux_decl_574 h Z) = Z by rw [h_step_53240, h_step_25692],
      (h_step_31856.mono Finset.subset_union_left).mul (h_step_20671.mono Finset.subset_union_right),
      Finset.disjoint_union_left.2 ⟨hgd, h_step_3438⟩⟩
  one_mem' := ⟨∅, rfl, Renaming.aux_sym_62 ∅, Finset.disjoint_empty_left _⟩
  inv_mem' := fun {g} ⟨J, h_step_25692, h_step_31856, hgd⟩ => ⟨J,
    (congrArg (aux_decl_574 g⁻¹) h_step_25692).symm.trans (congrArg (aux_decl_574 · Z) (inv_mul_cancel g)), h_step_31856.aux_decl_130, hgd⟩

private theorem eq_of_subgroup_lem (H : Subgroup auxDef_4947) {C : Set X} (hC : AuxNs2133 C) {u : X}
    (hu : ∀ h ∈ H, h • u ∈ C) : proj {y : X | ∀ h ∈ H, h • y = y} u ∈ C := by
  set F := {y : X | ∀ h ∈ H, h • y = y}
  set D := {z : X | ∀ h ∈ H, h • z ∈ C}
  have hF : AuxNs2133 F := (aux_eq_lem_13789 (H : Set auxDef_4947)).1.aux_sym_571 (aux_eq_lem_13789 (H : Set auxDef_4947)).2
  have hD : AuxNs2133 D := by
    refine ⟨?_, fun x hx y hy t ht h hH => ?_, ⟨u, hu⟩⟩
    · simp only [D, Set.ofPred_forall]; exact isClosed_iInter fun h => isClosed_iInter fun _ =>
        hC.closed.preimage (isometry_smul X h).continuous
    · rw [aux_eq_lem_12994 h x y ht]; exact hC.convex _ (hx h hH) _ (hy h hH) t ht
  have hfix : proj D (proj F u) ∈ F := fun h hH => by
    rw [aux_eq_lem_3332 (isometry_smul X h) hD, show (fun z => h • z) '' D = D from Set.ext fun z =>
      ⟨fun ⟨w, hw, e⟩ k hk => e ▸ (smul_smul k h w).symm ▸ hw _ (H.mul_mem hk hH),
        fun hz => ⟨h⁻¹ • z, fun k hk => (smul_smul k h⁻¹ z) ▸ hz _ (H.mul_mem hk (H.inv_mem hH)),
          smul_inv_smul h z⟩⟩, (aux_sym_5184 hF u) h hH]
  rw [← eq_of_dist_lem hF hfix
    (by simpa [aux_eq_lem_16652 hD hu] using (aux_lem_19695 hD).dist_le_mul u (proj F u))]
  simpa using aux_sym_5184 hD (proj F u) 1 H.one_mem

theorem mem_of_finset_lem_66 {I I₀ : Finset aux_sym_247} (hd : Disjoint I I₀) {Z : aux_sym_1797 → Δ}
    (aux_sym_5944 : DependsOn Z (I : Set aux_sym_247)) {y : X} (hy : AuxNs6681 I y) {A : Set X} (hA : AuxNs2133 A)
    (h : ∀ (g : auxDef_4947) (J : Finset aux_sym_247), aux_decl_574 g Z = Z → Renaming g.1 J → Disjoint J I₀ → g • y ∈ A) :
    aux_decl_921 Z y ∈ A := by
  rw [← finset_eq_lem_124 hd aux_sym_5944 hy]
  convert eq_of_subgroup_lem (subgroupFinsetDef_7 Z I₀) hA fun g ⟨J, h_step_25692, h_step_31856, hgd⟩ => h g J h_step_25692 h_step_31856 hgd using 2
  exact Set.ext fun z => ⟨fun hz g ⟨J, h_step_25692, h_step_31856, hgd⟩ => hz g J h_step_25692 h_step_31856 hgd,
    fun hz g J h_step_25692 h_step_31856 hgd => hz g ⟨J, h_step_25692, h_step_31856, hgd⟩⟩

end Hull

variable {K : Type} [Field K] {W : AuxStruct53 K} [W.IsDense] {Γ Δ : Type} {I I' : Finset aux_sym_247}

theorem dist_eq_lem_24 {x y y' : W.M.F} (hN : AuxNs3846 x) (hx : AuxNs6681 I x) (hy : AuxNs1285 W I y)
    (hy' : AuxNs1285 W I y') : dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' :=
  (dist_eq_lem_138 (B := ⟨1, I⟩) hN (by simpa [aux_sym_788.aux_sym_7508] using hx) (by simpa [aux_sym_788.aux_sym_10349] using hy)
    (by simpa [aux_sym_788.aux_sym_10349] using hy')).1

theorem aux_le_lem_4896 {x y : W.M.F} (hN : AuxNs3846 x) (hx : AuxNs6681 I x) (hy : AuxNs1285 W I y)
    (u : W.M.F) : AuxNs2133 {w | AuxNs1285 W I w ∧ aux_sym_6129 (x ⊞₂ y) u ≤ aux_sym_6129 (x ⊞₂ w) u} := by
  have hK := (of_finset_lem_292 (W := W) I).1.aux_sym_571 (of_finset_lem_292 I).2
  refine ⟨(of_finset_lem_292 I).2.inter (isClosed_le continuous_const (continuous_lem_125.comp
    ((continuous_lem_69.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const))),
    fun w hw w' hw' t ht => ?_, ⟨y, hy, le_rfl⟩⟩
  have hg := hK.convex w hw.1 w' hw'.1 t ht
  refine ⟨hg, ?_⟩
  have e : x ⊞₂ aux_sym_3431 w w' t = aux_sym_3431 (x ⊞₂ w) (x ⊞₂ w') t := eq_of_dist_lem_12 ht
    (by rw [dist_eq_lem_24 hN hx hw.1 hg, dist_eq_lem_24 hN hx hw.1 hw'.1, dist_eq_lem_81 w w' ht])
    (by rw [dist_eq_lem_24 hN hx hg hw'.1, dist_eq_lem_24 hN hx hw.1 hw'.1, dist_eq_lem_7 w w' ht])
  have := aux_lem_5031 u (x ⊞₂ w) (x ⊞₂ w') t ht
  rw [aux_sym_876 u (x ⊞₂ w), aux_sym_876 u (x ⊞₂ w'), aux_sym_876 u] at this; rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hw.2 (sub_nonneg.2 ht.2),
    mul_le_mul_of_nonneg_left hw'.2 ht.1]

theorem le_of_finset_lem_148 (hd : Disjoint I I') {Z' : aux_sym_1797 → Δ} (hZ' : DependsOn Z' (I' : Set aux_sym_247))
    {x y u : W.M.F} (hN : AuxNs3846 x) (hx : AuxNs6681 I x) (hy : AuxNs6681 I' y)
    (hu : ∀ (g : auxDef_4947) (J : Finset aux_sym_247), aux_decl_574 g Z' = Z' → Renaming g.1 J → Disjoint J I →
      g • u = u) :
    aux_sym_6129 (x ⊞₂ y) u ≤ aux_sym_6129 (x ⊞₂ aux_decl_921 Z' y) u := by
  have hy' : AuxNs1285 W I y := hy.aux_sym_90 hd
  refine (mem_of_finset_lem_66 hd.symm hZ' hy (aux_le_lem_4896 hN hx hy' u) fun g J hg aux_sym_5952 hJI =>
    ⟨hy'.g aux_sym_5952 hJI.symm, le_of_eq ?_⟩).2
  conv_rhs => rw [← hx g J aux_sym_5952 hJI.symm, ← hu g J hg aux_sym_5952 hJI, ← aux_sym_5795, aux_sym_5245]

theorem aux_eq_lem_12863 (hd : Disjoint I I') {x y : W.M.F} (hN : AuxNs3846 x) (hx : AuxNs6681 I x)
    (hy : AuxNs6681 I' y) : finsetDef_238 I (x ⊞₂ y) = x ⊞₂ aux_sym_10645 y := by
  obtain ⟨hp, hyp, -⟩ := dist_le_lem_121 (aux_lem_2902 (X := W.M.F)).1 aux_lem_2902.2 y
  have hp' : AuxNs6681 ∅ (aux_sym_10645 y) := fun g _ _ _ => hp g
  have h0 := eq_zero_of_finset_lem_24 (Finset.disjoint_empty_right I) hN hx hp'
  refine aux_eq_lem_5884 (of_finset_lem_31 I).1 (of_finset_lem_31 I).2
    ((of_finset_lem_31 I).1.box _ hx _ fun g J aux_sym_5952 _ => hp g) (fun v aux_sym_6589 => ?_) ?_
  · simpa [aux_eq_lem_8332] using le_of_finset_lem_148 (Z' := fun _ : aux_sym_1797 => ()) hd (fun _ _ _ => rfl) hN hx hy
      fun g J _ aux_sym_5952 hJI => aux_sym_6589 g J aux_sym_5952 hJI.symm
  · have := aux_lem_27896 (x ⊞₂ aux_sym_10645 y) x y; have := aux_lem_27896 x x (aux_sym_10645 y); have := aux_lem_27896 y x (aux_sym_10645 y)
    rw [aux_eq_lem_15214, h0, aux_sym_876 (x ⊞₂ aux_sym_10645 y) x, aux_sym_876 (x ⊞₂ aux_sym_10645 y) y,
      aux_sym_876 (x ⊞₂ y)] at *
    rw [aux_sym_2604, h0] at *
    linarith [eq_zero_of_finset_lem_24 hd hN hx hy, aux_sym_876 y x, show aux_sym_6129 y (aux_sym_10645 y) = aux_sym_2804 (aux_sym_10645 y) ^ 2 from hyp]

end aux_sym_4249.aux_sym_1256.AuxNs6234
