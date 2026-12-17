module

public import Proofs.Measure.MeasureFilterDist28
import Proofs.Finset.NnrealFinset20
import Proofs.Metric.DistNnrealFinsetEq10

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_1256

open aux_sym_10020 AuxNs355

variable {K : Type} [Field K] (W : AuxStruct53 K) {Γ Δ Θ : Type}

open Classical in
def aux_sym_23 (θ : ℝ≥0) (u : W.M.F) : W.M.F :=
  if h : AuxNs3134 u then aux_decl_921 (aux_sym_9859 h.choose) (u ⊞₂ θ • finsetDef_215 W h.choose) else u

open Classical in
def aux_decl_243 [Fintype Γ] [AddCommGroup Γ] (l : ℝ≥0) (y : (aux_sym_1797 → Γ) → W.M.F) (E : aux_sym_1797 → Γ) : W.M.F :=
  if h : ∃ E' : aux_sym_1797 → Γ, AuxNs2909 (aux_sym_352 E E') then
    aux_decl_921 E (y h.choose ⊞₂ l • aux_sym_9505 W fun ω => E ω + h.choose ω) else 0

variable {W}

private theorem aux_iff_lem_125 {Γ' Δ' : Type} {Z : aux_sym_1797 → Γ'} {Z' : aux_sym_1797 → Δ'}
    (h : Setoid.ker Z = Setoid.ker Z') {y : W.M.F} : aux_sym_34 Z y ↔ aux_sym_34 Z' y :=
  ⟨fun hy => aux_sym_34.mono hy fun _ _ e => Setoid.ker_def.1 (h.ge (Setoid.ker_def.2 e)),
    fun hy => aux_sym_34.mono hy fun _ _ e => Setoid.ker_def.1 (h.le (Setoid.ker_def.2 e))⟩

private theorem aux_eq_lem_9772 {Γ' Δ' : Type} {Z : aux_sym_1797 → Γ'} {Z' : aux_sym_1797 → Δ'}
    (h : Setoid.ker Z = Setoid.ker Z') (v : W.M.F) : aux_decl_921 Z v = aux_decl_921 Z' v :=
  congrArg (AuxNs355.proj · v) (Set.ext fun _ => aux_iff_lem_125 h)

private theorem aux_eq_lem_13085 (g : auxDef_4947) (x : W.M.F) : aux_sym_2804 (g • x) = aux_sym_2804 x := by
  have h0 := nnreal_eq_lem_4 W g 0 (0 : W.M.F)
  simp only [aux_sym_10020.zero_smul'] at h0
  simpa [aux_sym_2804, h0] using _root_.dist_smul g x (0 : W.M.F)

private theorem of_finset_lem_332 {I J : Finset aux_sym_247} {x y : W.M.F} (hx : aux_sym_34 (aux_sym_9859 I) x)
    (hy : aux_sym_34 (aux_sym_9859 J) y) : aux_sym_34 (aux_sym_9859 (I ∪ J)) (x ⊞₂ y) := fun g hg => by
  rw [aux_sym_5795, aux_sym_34.mono hx (DistNnrealNs3.aux_lem_31701 Finset.subset_union_left) g hg,
    aux_sym_34.mono hy (DistNnrealNs3.aux_lem_31701 Finset.subset_union_right) g hg]

private theorem of_finset_lem_152 {I : Finset aux_sym_247} {x : W.M.F} (hx : aux_sym_34 (aux_sym_9859 I) x) : AuxNs6681 I x :=
  aux_sym_34.aux_sym_7447 hx (DistNnrealNs3.of_finset_lem_354 I)

private theorem aux_lem_29839 {Γ' : Type} (Z : aux_sym_1797 → Γ') : AuxNs2133 {y : W.M.F | aux_sym_34 Z y} :=
  AuxNs5943.aux_sym_571 (aux_lem_5172 (X := W.M.F) Z).1 (aux_lem_5172 (X := W.M.F) Z).2

private theorem of_nnreal_lem_99 {Z : aux_sym_1797 → Δ} {x : W.M.F} (hx : aux_sym_34 Z x) (c : ℝ≥0) : aux_sym_34 Z (c • x) :=
  fun g hg => by rw [smul_comm, hx g hg]

private theorem aux_lem_7012 [Fintype Γ] {T₁ : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} (hT : AuxNs2909 T₁)
    (h : Indep T₁ Z) : ∃ (g : auxDef_4947) (I J : Finset aux_sym_247), Disjoint I J ∧
      aux_sym_9505 W T₁ = g • aux_sym_9505 W (aux_sym_9859 I) ∧ (∀ u : W.M.F, aux_sym_34 T₁ u → aux_sym_34 (aux_sym_9859 I) (g⁻¹ • u)) ∧
      ∀ u : W.M.F, aux_sym_34 Z u → aux_sym_34 (aux_sym_9859 J) (g⁻¹ • u) := by
  obtain ⟨B, hB, aux_sym_5944⟩ := AuxNs2909.aux_lem_17258 hT h
  have hZ' : (aux_sym_788.aux_decl_51 B.I).auxDef_7216 (aux_decl_574 B.g⁻¹ Z) := by
    rw [← aux_sym_1069.aux_eq_lem_16123 B]
    exact aux_sym_1069.aux_lem_32473 aux_sym_5944 _
  obtain ⟨J, aux_sym_5952⟩ := hZ'.1
  refine ⟨B.g, B.I, J \ B.I, Finset.disjoint_sdiff, by rw [← aux_sym_788.Is.top hB, aux_sym_788.aux_sym_155],
    fun u hu => aux_sym_34.mono (aux_sym_34.smul hu _)
      (DistNnrealNs3.aux_lem_4118 (aux_sym_1069.aux_sym_10659 ?_)),
    fun u hu => aux_sym_34.mono (aux_sym_34.smul hu _) (DistNnrealNs3.aux_lem_4118 (iff_of_finset_lem_54.2 ?_))⟩
  · rw [← aux_sym_1069.aux_eq_lem_16123 B]
    exact aux_sym_1069.aux_lem_25213 hB _
  · show aux_sym_3124 (J \ B.I) ≤ _
    rw [eq_of_finset_lem_90]
    exact sup_le (iff_of_finset_lem_54.1 aux_sym_5952) hZ'.2

private theorem of_nnreal_lem_430 [Fintype Γ] [AddCommGroup Γ] {y : (aux_sym_1797 → Γ) → W.M.F} (hy : Eqv y)
    (l : ℝ≥0) {E E' : aux_sym_1797 → Γ} (h : AuxNs2909 (aux_sym_352 E E')) (g : auxDef_4947) :
    g • aux_decl_921 E (y E' ⊞₂ l • aux_sym_9505 W fun ω => E ω + E' ω) =
      aux_decl_921 (aux_decl_574 g E) (y (aux_decl_574 g E') ⊞₂ l • aux_sym_9505 W fun ω => aux_decl_574 g E ω + aux_decl_574 g E' ω) := by
  have hloc : Loc (fun ω => E ω + E' ω) := Loc.comp h.1 fun p : Γ × Γ => p.1 + p.2
  rw [aux_eq_lem_10587, aux_sym_5795, hy g E' (aux_sym_3104.1 h).2.1, smul_comm g l, aux_sym_7913 g hloc]
  rfl

private theorem aux_lem_11388 {Δ' Γ' Γ'' : Type} {D : aux_sym_1797 → Δ'} {f : aux_sym_1797 → Γ'} {f' : aux_sym_1797 → Γ''}
    (h : ∀ ω ω', D ω = D ω' → (f ω = f ω' ↔ f' ω = f' ω')) :
    auxDef_10189 (aux_sym_352 D f) (aux_sym_352 D f') ∧ auxDef_10189 (aux_sym_352 D f') (aux_sym_352 D f) := by
  constructor <;> intro ω ω' he <;> simp only [aux_sym_352, Prod.mk.injEq] at he ⊢ <;>
    exact ⟨he.1, by simpa [h ω ω' he.1] using he.2⟩

variable [W.IsDense]

private theorem eq_of_nnreal_finset_lem_8 {I : Finset aux_sym_247} {u : W.M.F} (hu : aux_sym_34 (aux_sym_9859 I) u) (θ : ℝ≥0) :
    aux_sym_23 W θ u = aux_decl_921 (aux_sym_9859 I) (u ⊞₂ θ • finsetDef_215 W I) := by
  have h : AuxNs3134 u := ⟨I, hu⟩
  simpa only [aux_sym_23, h, ↓reduceDIte] using
    DistNnrealNs3.eq_of_nnreal_lem_251 (of_finset_lem_152 h.choose_spec) (of_finset_lem_152 hu) θ

theorem eq_of_nnreal_lem_503 (g : auxDef_4947) {u : W.M.F} (hu : AuxNs3134 u) (θ : ℝ≥0) :
    g • aux_sym_23 W θ u = aux_sym_23 W θ (g • u) := by
  obtain ⟨I₀, h₀⟩ := hu
  obtain ⟨I₁, -, hg⟩ := aux_sym_1069.aux_lem_6477 (aux_sym_1069.of_finset_lem_390 I₀) g
  have h_step_31856 : Renaming (g : Equiv.Perm aux_sym_1797) (I₀ ∪ I₁) := hg.mono Finset.subset_union_right
  have h_step_31377 : aux_sym_34 (aux_sym_9859 (I₀ ∪ I₁)) u := aux_sym_34.mono h₀ (DistNnrealNs3.aux_lem_31701 Finset.subset_union_left)
  have aux_sym_5181 : Setoid.ker (aux_decl_574 g (aux_sym_9859 (I₀ ∪ I₁))) = Setoid.ker (aux_sym_9859 (I₀ ∪ I₁)) :=
    (Renaming.eq_of_finset_lem_403 h_step_31856).1
  rw [eq_of_nnreal_finset_lem_8 h_step_31377, eq_of_nnreal_finset_lem_8 ((aux_iff_lem_125 aux_sym_5181).1 (aux_sym_34.smul h_step_31377 g)),
    aux_eq_lem_10587, aux_sym_5795, smul_comm g θ, DistNnrealNs3.aux_eq_lem_5839 h_step_31856, aux_eq_lem_9772 aux_sym_5181]

theorem aux_eq_lem_11924 {B : aux_sym_788} {T : aux_sym_1797 → Γ} (hB : B.Is T) {u : W.M.F} (hu : aux_sym_34 T u) (θ : ℝ≥0) :
    aux_sym_23 W θ u = aux_decl_921 T (u ⊞₂ θ • B.aux_sym_191 W) := by
  have aux_sym_5181 : Setoid.ker (aux_decl_574 B.g (aux_sym_9859 B.I)) = Setoid.ker T := hB.symm
  have aux_sym_6589 : aux_sym_34 (aux_sym_9859 B.I) (B.g⁻¹ • u) := by
    simpa [aux_decl_574, Equiv.Perm.inv_def, Function.comp_assoc] using
      aux_sym_34.smul ((aux_iff_lem_125 aux_sym_5181).2 hu) B.g⁻¹
  rw [← smul_inv_smul B.g u, ← eq_of_nnreal_lem_503 B.g ⟨B.I, aux_sym_6589⟩ θ, eq_of_nnreal_finset_lem_8 aux_sym_6589, aux_eq_lem_10587, aux_sym_5795,
    smul_comm B.g θ, aux_eq_lem_9772 aux_sym_5181]
  rfl

theorem dist_le_of_nnreal_lem_42 {u u' : W.M.F} (hu : AuxNs3134 u) (hu' : AuxNs3134 u') (θ : ℝ≥0) :
    dist (aux_sym_23 W θ u) (aux_sym_23 W θ u') ≤ dist u u' := by
  obtain ⟨⟨I, hI⟩, ⟨I', hI'⟩⟩ := And.intro hu hu'
  rw [eq_of_nnreal_finset_lem_8 (I := I ∪ I') (aux_sym_34.mono hI (DistNnrealNs3.aux_lem_31701 Finset.subset_union_left)),
    eq_of_nnreal_finset_lem_8 (I := I ∪ I') (aux_sym_34.mono hI' (DistNnrealNs3.aux_lem_31701 Finset.subset_union_right))]
  refine ((aux_lem_19695 (aux_lem_29839 (aux_sym_9859 (I ∪ I')))).dist_le_mul _ _).trans ?_
  simpa using dist_lem_19 u (θ • finsetDef_215 W (I ∪ I')) u' (θ • finsetDef_215 W (I ∪ I'))

theorem of_nnreal_lem_120 {Z : aux_sym_1797 → Γ} (aux_sym_5944 : Loc Z) {u : W.M.F} (hu : aux_sym_34 Z u) (θ : ℝ≥0) :
    aux_sym_34 Z (aux_sym_23 W θ u) := by
  intro g hg
  rw [eq_of_nnreal_lem_503 g (aux_sym_34.aux_lem_32935 hu aux_sym_5944) θ, hu g hg]

theorem dist_le_of_nnreal_lem_48 [Fintype Γ] {T₁ : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} (hT : AuxNs2909 T₁) (h : Indep T₁ Z)
    {u₁ aux_sym_2424 : W.M.F} (h₁ : aux_sym_34 T₁ u₁) (h₂ : aux_sym_34 Z aux_sym_2424) (θ : ℝ≥0) (n₁ : AuxNs3846 u₁)
    (n₁' : AuxNs3846 (aux_sym_23 W θ u₁)) : dist (aux_sym_23 W θ (u₁ ⊞₂ aux_sym_2424)) (aux_sym_23 W θ u₁ ⊞₂ aux_sym_23 W θ aux_sym_2424) ^ 2 ≤
      2 * (aux_sym_2804 u₁ + θ * √(H T₁)) * aux_sym_2804 (aux_sym_10645 (aux_sym_23 W θ aux_sym_2424)) := by
  obtain ⟨g, I, J, hd, hF, hI, aux_sym_5952⟩ := aux_lem_7012 (W := W) hT h
  obtain ⟨v₁, rfl⟩ := MulAction.surjective g u₁
  obtain ⟨v₂, rfl⟩ := MulAction.surjective g aux_sym_2424
  have t₁ : aux_sym_34 (aux_sym_9859 I) v₁ := by simpa only [inv_smul_smul] using hI _ h₁
  have t₂ : aux_sym_34 (aux_sym_9859 J) v₂ := by simpa only [inv_smul_smul] using aux_sym_5952 _ h₂
  have hu' : AuxNs3846 v₁ := by simpa only [inv_smul_smul] using AuxNs3846.g n₁ g⁻¹
  have hc' : AuxNs3846 (aux_sym_23 W θ v₁) := by
    simpa only [← eq_of_nnreal_lem_503 g ⟨_, t₁⟩ θ, inv_smul_smul] using AuxNs3846.g n₁' g⁻¹
  rw [← aux_sym_5795, ← eq_of_nnreal_lem_503 g ⟨_, of_finset_lem_332 t₁ t₂⟩ θ, ← eq_of_nnreal_lem_503 g ⟨_, t₁⟩ θ, ← eq_of_nnreal_lem_503 g ⟨_, t₂⟩ θ,
    ← aux_sym_5795, _root_.dist_smul, (aux_eq_lem_6955 _ _).1, aux_eq_lem_13085, eq_of_nnreal_finset_lem_8 (of_finset_lem_332 t₁ t₂),
    eq_of_nnreal_finset_lem_8 t₁, eq_of_nnreal_finset_lem_8 t₂]
  rw [eq_of_nnreal_finset_lem_8 t₁] at hc'
  have hn : aux_sym_2804 (finsetDef_215 W I) = √(H T₁) := by
    rw [(dist_eq_lem_16 (of_finset_lem_244 I)).1, ← aux_eq_lem_13085 g, ← hF, ← aux_eq_lem_12804 (W := W) hT.1,
      Real.sqrt_sq (show 0 ≤ aux_sym_2804 (aux_sym_9505 W T₁) from dist_nonneg)]
  have hx : dist (v₁ ⊞₂ θ • finsetDef_215 W I) (aux_decl_921 (aux_sym_9859 I) (v₁ ⊞₂ θ • finsetDef_215 W I)) ≤
      aux_sym_2804 v₁ + θ * √(H T₁) := by
    refine (dist_le_lem_261 (aux_lem_29839 (aux_sym_9859 I)) _ t₁).trans ?_
    rw [dist_comm, dist_eq_lem_127, aux_eq_lem_14871, hn]
    linarith [show 0 ≤ aux_sym_2804 v₁ from dist_nonneg]
  refine (DistNnrealNs3.dist_le_of_nnreal_lem_39 hd (of_finset_lem_152 t₁) (of_finset_lem_152 t₂) θ hu' hc').trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx two_pos.le) dist_nonneg

theorem eq_of_nnreal_lem_38 [Fintype Γ] {T₁ : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} (hT : AuxNs2909 T₁) (h : Indep T₁ Z)
    {aux_sym_2424 : W.M.F} (h₂ : aux_sym_34 Z aux_sym_2424) {θ ϱ : ℝ≥0} (hθ : θ ≤ ϱ) :
    aux_sym_23 W θ (ϱ • aux_sym_9505 W T₁ ⊞₂ aux_sym_2424) = (ϱ - θ) • aux_sym_9505 W T₁ ⊞₂ aux_sym_23 W θ aux_sym_2424 := by
  obtain ⟨g, I, J, hd, hF, -, aux_sym_5952⟩ := aux_lem_7012 (W := W) hT h
  obtain ⟨v₂, rfl⟩ := MulAction.surjective g aux_sym_2424
  obtain ⟨d, rfl⟩ : ∃ d, ϱ = d + θ := ⟨ϱ - θ, (tsub_add_cancel_of_le hθ).symm⟩
  have hloc := aux_sym_1069.of_finset_lem_390 I
  have hfix : ∀ c : ℝ≥0, aux_sym_34 (aux_sym_9859 I) (c • aux_sym_9505 W (aux_sym_9859 I)) := fun c g hg => by
    rw [nnreal_eq_lem_4, aux_sym_9660 hloc g hg]
  have aux_sym_7472 : ∀ c : ℝ≥0, AuxNs3846 (c • aux_sym_9505 W (aux_sym_9859 I)) := AuxNs3846.smul (aux_lem_13361 hloc)
  have t₂ : aux_sym_34 (aux_sym_9859 J) v₂ := by simpa only [inv_smul_smul] using aux_sym_5952 _ h₂
  have t := of_finset_lem_332 (hfix (d + θ)) t₂
  have hw : (d + θ) • aux_sym_9505 W (aux_sym_9859 I) ⊞₂ θ • finsetDef_215 W I = d • aux_sym_9505 W (aux_sym_9859 I) := by
    have e := (aux_sym_5591.eq_of_nnreal_lem_505 (of_finset_lem_244 I)
      (show aux_sym_5591 (aux_sym_9505 W (aux_sym_9859 I)) (finsetDef_215 W I) 0 by simp [aux_sym_10020.aux_sym_5591]) d θ).2
    simpa only [aux_sym_7494 (0 : W.M.F), aux_sym_4274] using e
  have hw' : aux_decl_921 (aux_sym_9859 I) ((d + θ) • aux_sym_9505 W (aux_sym_9859 I) ⊞₂ θ • finsetDef_215 W I) = d • aux_sym_9505 W (aux_sym_9859 I) := by
    rw [hw]; exact aux_eq_lem_16652 (aux_lem_29839 (aux_sym_9859 I)) (hfix d)
  have key := DistNnrealNs3.dist_le_of_nnreal_lem_39 hd (of_finset_lem_152 (hfix (d + θ))) (of_finset_lem_152 t₂) θ (aux_sym_7472 _)
    (by rw [hw']; exact aux_sym_7472 d)
  rw [hw', hw, dist_self, mul_zero, zero_mul] at key
  have e := eq_of_dist_eq_zero ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm key (sq_nonneg _)))
  have e₁ : ∀ c : ℝ≥0, c • aux_sym_9505 W T₁ = g • (c • aux_sym_9505 W (aux_sym_9859 I)) := fun c => by rw [hF, nnreal_eq_lem_4]
  rw [add_tsub_cancel_right, e₁, e₁, ← aux_sym_5795, ← eq_of_nnreal_lem_503 g ⟨_, t⟩ θ, ← eq_of_nnreal_lem_503 g ⟨_, t₂⟩ θ, ← aux_sym_5795,
    eq_of_nnreal_finset_lem_8 t, eq_of_nnreal_finset_lem_8 t₂, e]

variable [Fintype Γ] [AddCommGroup Γ]

omit [W.IsDense] in
theorem eq_of_nnreal_lem_159 {y : (aux_sym_1797 → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) {E E' : aux_sym_1797 → Γ}
    (h : AuxNs2909 (aux_sym_352 E E')) : aux_decl_243 W l y E = aux_decl_921 E (y E' ⊞₂ l • aux_sym_9505 W fun ω => E ω + E' ω) := by
  have hex : ∃ E', AuxNs2909 (aux_sym_352 E E') := ⟨E', h⟩
  rw [aux_decl_243, dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨-, h_step_42058, hI⟩ := aux_sym_3104.1 h
  obtain ⟨-, h_step_35869, hI₀⟩ := aux_sym_3104.1 hex.choose_spec
  obtain ⟨g, hg, h_step_5022⟩ := AuxNs6234.aux_lem_28708 h_step_35869 h_step_42058 (Indep.symm hI₀) (Indep.symm hI)
  have key := of_nnreal_lem_430 hy l hex.choose_spec g
  obtain ⟨hc, aux_sym_446⟩ := aux_eq_lem_13789 (X := W.M.F) {g | aux_decl_574 g E = E}
  have hfix : aux_sym_34 E (aux_decl_921 E (y hex.choose ⊞₂ l • aux_sym_9505 W fun ω => E ω + hex.choose ω)) :=
    (dist_le_lem_121 hc aux_sym_446 _).1
  rw [hg, h_step_5022] at key
  rw [← key, hfix g h_step_5022]

omit [W.IsDense] in
theorem of_nnreal_lem_163 {y : (aux_sym_1797 → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) : Eqv (aux_decl_243 W l y) := by
  intro g E hE
  obtain ⟨E', h_step_42058, hI⟩ := aux_lem_9289 Γ hE.1
  have h : AuxNs2909 (aux_sym_352 E E') := aux_sym_3104.2 ⟨hE, h_step_42058, Indep.symm hI⟩
  have hg : AuxNs2909 (aux_sym_352 (aux_decl_574 g E) (aux_decl_574 g E')) := AuxNs2909.aux_decl_574 h g
  rw [eq_of_nnreal_lem_159 hy l h, eq_of_nnreal_lem_159 hy l hg, of_nnreal_lem_430 hy l h g]

private theorem of_nnreal_lem_170 {y : (aux_sym_1797 → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) {C D E'' : aux_sym_1797 → Γ}
    (hC : AuxNs2909 C) (hD : AuxNs2909 D) (hE : AuxNs2909 E'') (h₁ : Indep E'' (aux_sym_352 D C)) (h₂ : Indep D C) :
    (l • aux_sym_9505 W D) ⊞₂ aux_decl_243 W l y C =
      aux_decl_921 (aux_sym_352 D C) (y E'' ⊞₂ l • aux_sym_9505 W (aux_sym_352 D fun ω => C ω + E'' ω)) := by
  have h_step_42047 : Indep D (aux_sym_352 C E'') := Indep.mono (Indep.aux_lem_58 h₁ h₂).2
    (fun _ _ h => h) (fun _ _ h => by simp_all [aux_sym_352])
  have hp : AuxNs2909 (aux_sym_352 C E'') := aux_sym_3104.2 ⟨hC, hE, Indep.symm
    (Indep.mono h₁ (fun _ _ h => h) (fun _ _ h => by simp_all [aux_sym_352]))⟩
  have hS : auxDef_10189 (fun ω => C ω + E'' ω) (aux_sym_352 C E'') := fun _ _ h => by simp_all [aux_sym_352]
  have hxD : AuxNs3846 (l • aux_sym_9505 W D) := fun p hp => by
    rw [aux_sym_1725]; exact mul_nonpos_of_nonneg_of_nonpos l.2 (aux_lem_13361 hD.1 p hp)
  have h_step_9062 := of_nnreal_lem_99 (aux_sym_9660 (W := W) hD.1) l
  have h_step_47080 : aux_sym_34 (aux_sym_352 C E'') (y E'') :=
    aux_sym_34.mono (fun g hg => by rw [hy g E'' hE, hg]) (fun _ _ h => by simp_all [aux_sym_352])
  have h_step_20863 : aux_sym_34 (aux_sym_352 C E'') (l • aux_sym_9505 W fun ω => C ω + E'' ω) :=
    aux_sym_34.mono (of_nnreal_lem_99 (aux_sym_9660 (Loc.comp hp.1 fun q : Γ × Γ => q.1 + q.2)) l) hS
  rw [eq_of_nnreal_lem_159 hy l hp, ← (aux_eq_lem_11515 h_step_42047 (fun _ _ h => by simp_all [aux_sym_352]) hxD
    h_step_9062 fun g hg => by rw [aux_sym_5795, h_step_47080 g hg, h_step_20863 g hg]), aux_sym_7494 (y E''),
    (dist_eq_lem_62 h_step_42047 hxD h_step_9062 h_step_20863 h_step_47080).2, aux_sym_7494,
    ← aux_sym_10020.aux_sym_7451, (aux_sym_9780 (Indep.mono h_step_42047 (fun _ _ h => h) hS)).1]

theorem aux_lem_2224 {y : (aux_sym_1797 → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) :
    Le (aux_decl_243 W l y) fun E => l • aux_sym_9505 W E := by
  intro A D h
  obtain ⟨hA, hD, hAD⟩ := aux_sym_3104.1 h
  obtain ⟨E'', hE, hI⟩ := aux_lem_9289 Γ h.1
  obtain ⟨hB, hBD⟩ : AuxNs2909 (fun ω => A ω + D ω) ∧ Indep (fun ω => A ω + D ω) D :=
    Indep.aux_sym_4519 hA hAD (fun d => Equiv.addRight d)
  show (aux_decl_243 W l y fun ω => A ω + D ω) ⊞₂ l • aux_sym_9505 W D = aux_decl_243 W l y A ⊞₂ l • aux_sym_9505 W D
  rw [aux_sym_7494 _ (l • aux_sym_9505 W D), aux_sym_7494 (aux_decl_243 W l y A), of_nnreal_lem_170 hy l hA hD hE
      (Indep.mono hI (fun _ _ h => h) (fun _ _ h => by simp_all [aux_sym_352])) (Indep.symm hAD),
    of_nnreal_lem_170 hy l hB hD hE (Indep.mono hI (fun _ _ h => h) (fun _ _ h => by simp_all [aux_sym_352]))
      (Indep.symm hBD),
    aux_eq_lem_9214 (aux_lem_11388 fun ω ω' hd => by rw [hd, add_left_inj]).1
      (aux_lem_11388 fun ω ω' hd => by rw [hd, add_left_inj]).2,
    aux_eq_lem_12077 (aux_lem_11388 fun ω ω' hd => by
        rw [hd, add_right_comm (A ω), add_right_comm (A ω'), add_left_inj]).1
      (aux_lem_11388 fun ω ω' hd => by
        rw [hd, add_right_comm (A ω), add_right_comm (A ω'), add_left_inj]).2]

end aux_sym_4249.aux_sym_1256
