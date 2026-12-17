module

public import Proofs.Measure.MeasureFilterDist10
import Proofs.Finset.SubgroupNnrealFinset
import Proofs.Metric.DistNormNnrealEq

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
  if h : ∃ E' : aux_sym_1797 → Γ, AuxNs2909 (aux_sym_352 E E') then aux_decl_921 E (y h.choose ⊞₂ l • aux_sym_9505 W fun ω => E ω + h.choose ω) else 0

variable {W} [W.IsDense]
private theorem eq_of_nnreal_finset_lem_5 {I : Finset aux_sym_247} {u : W.M.F} (hu : AuxNs3134 u) (hI : AuxNs6681 I u) (θ : ℝ≥0) :
    aux_sym_23 W θ u = aux_decl_921 (aux_sym_9859 I) (u ⊞₂ θ • finsetDef_215 W I) := by
  rw [aux_sym_23, dite_eq_left hu]
  exact DistNnrealNs3.eq_of_nnreal_lem_251 (hu.choose_spec.aux_sym_7447 (DistNnrealNs3.of_finset_lem_354 _)) hI θ
omit [W.IsDense] in
private theorem AuxNs3134.g {u : W.M.F} (hu : AuxNs3134 u) (g : auxDef_4947) : AuxNs3134 (g • u) :=
  let ⟨I, hI⟩ := hu
  (hI.smul g).aux_lem_32935 ((of_finset_lem_335 I).1.aux_decl_574 g)
omit [W.IsDense] in
private theorem aux_lem_31593 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Setoid.ker Z = Setoid.ker Z') :
    auxDef_10189 Z Z' ∧ auxDef_10189 Z' Z := ⟨fun _ _ e => h.ge e, fun _ _ e => h.le e⟩

theorem eq_of_nnreal_lem_503 (g : auxDef_4947) {u : W.M.F} (hu : AuxNs3134 u) (θ : ℝ≥0) : g • aux_sym_23 W θ u = aux_sym_23 W θ (g • u) := by
  obtain ⟨J, aux_sym_5952⟩ := g.2
  obtain ⟨I, hI⟩ := id hu
  have hg := aux_sym_5952.mono (Finset.subset_union_right (s₁ := I))
  have on := (hI.aux_sym_7447 (DistNnrealNs3.of_finset_lem_354 I)).mono (Finset.subset_union_left (s₂ := J))
  have aux_sym_1626 := aux_lem_31593 ((aux_eq_lem_11065 g (aux_sym_9859 (I ∪ J))).trans (hg.eq_of_finset_lem_403.1.trans (eq_of_finset_lem_348 _).symm))
  rw [eq_of_nnreal_finset_lem_5 hu on, eq_of_nnreal_finset_lem_5 (hu.g g) (on.renaming hg), aux_eq_lem_10587, aux_sym_5795, smul_comm, DistNnrealNs3.aux_eq_lem_5839 hg,
    aux_eq_lem_9214 aux_sym_1626.1 aux_sym_1626.2]
theorem aux_eq_lem_11924 {B : aux_sym_788} {T : aux_sym_1797 → Γ} (hB : B.Is T) {u : W.M.F} (hu : aux_sym_34 T u) (θ : ℝ≥0) :
    aux_sym_23 W θ u = aux_decl_921 T (u ⊞₂ θ • B.aux_sym_191 W) := by
  have plus := (hu.aux_lem_32935 hB.aux_decl_367).g B.g⁻¹
  have aux_sym_1626 := aux_lem_31593 ((aux_eq_lem_11065 B.g (aux_sym_9859 B.I)).trans hB.symm)
  rw [← smul_inv_smul B.g (aux_sym_23 W θ u), eq_of_nnreal_lem_503 _ (hu.aux_lem_32935 hB.aux_decl_367), eq_of_nnreal_finset_lem_5 plus (hu.on hB.ge), aux_eq_lem_10587, aux_sym_5795,
    smul_inv_smul, smul_comm, aux_eq_lem_9214 aux_sym_1626.1 aux_sym_1626.2, aux_sym_788.aux_sym_191]
theorem dist_le_of_nnreal_lem_42 {u u' : W.M.F} (hu : AuxNs3134 u) (hu' : AuxNs3134 u') (θ : ℝ≥0) :
    dist (aux_sym_23 W θ u) (aux_sym_23 W θ u') ≤ dist u u' := by
  obtain ⟨I, hI⟩ := id hu
  obtain ⟨J, aux_sym_5952⟩ := id hu'
  rw [eq_of_nnreal_finset_lem_5 hu ((hI.aux_sym_7447 (DistNnrealNs3.of_finset_lem_354 I)).mono (Finset.subset_union_left (s₂ := J))),
    eq_of_nnreal_finset_lem_5 hu' ((aux_sym_5952.aux_sym_7447 (DistNnrealNs3.of_finset_lem_354 J)).mono (Finset.subset_union_right (s₁ := I)))]
  refine ((aux_lem_19695 ((aux_lem_5172 _).1.aux_sym_571 (aux_lem_5172 _).2)).dist_le_mul _ _).trans ?_
  simpa using dist_lem_19 u (θ • finsetDef_215 W (I ∪ J)) u' (θ • finsetDef_215 W (I ∪ J))
theorem of_nnreal_lem_120 {Z : aux_sym_1797 → Γ} (aux_sym_5944 : Loc Z) {u : W.M.F} (hu : aux_sym_34 Z u) (θ : ℝ≥0) : aux_sym_34 Z (aux_sym_23 W θ u) :=
  fun g hg => by rw [eq_of_nnreal_lem_503 g (hu.aux_lem_32935 aux_sym_5944), hu g hg]

private theorem dist_le_of_nnreal_lem_71 {B : aux_sym_788} {T₁ : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} (hB : B.Is T₁) (aux_sym_5944 : B.auxDef_7216 Z) {u₁ aux_sym_2424 : W.M.F}
    (h₁ : aux_sym_34 T₁ u₁) (h₂ : aux_sym_34 Z aux_sym_2424) (θ : ℝ≥0) (n₁ : AuxNs3846 u₁) (n₁' : AuxNs3846 (aux_sym_23 W θ u₁)) :
    dist (aux_sym_23 W θ (u₁ ⊞₂ aux_sym_2424)) (aux_sym_23 W θ u₁ ⊞₂ aux_sym_23 W θ aux_sym_2424) ^ 2 ≤
      2 * dist (u₁ ⊞₂ θ • B.aux_sym_191 W) (aux_sym_23 W θ u₁) * aux_sym_2804 (aux_sym_10645 (aux_sym_23 W θ aux_sym_2424)) := by
  obtain ⟨A, hA⟩ := (aux_sym_5944.1.aux_decl_574 B.g⁻¹).aux_lem_3492
  have aux_sym_5928 : aux_sym_90 B.I ≤ Setoid.ker (aux_decl_574 B.g⁻¹ Z) := by
    rw [← aux_sym_384.aux_iff_lem_1183 B.g.1, aux_eq_lem_11065, ← aux_sym_384.move_mul, ← Subgroup.coe_mul, mul_inv_cancel]
    exact aux_sym_5944.2
  have h_step_6862 : AuxNs6681 B.I (B.g⁻¹ • u₁) := h₁.on hB.ge
  have h_step_24966 : AuxNs6681 (A \ B.I) (B.g⁻¹ • aux_sym_2424) :=
    (h₂.smul B.g⁻¹).aux_sym_7447 (iff_of_finset_lem_54.2 ((eq_of_finset_lem_90 A B.I).le.trans (sup_le hA aux_sym_5928)))
  have p₁ := h₁.aux_lem_32935 hB.aux_decl_367
  have p₂ := h₂.aux_lem_32935 aux_sym_5944.1
  have p : AuxNs3134 (u₁ ⊞₂ aux_sym_2424) := aux_sym_34.aux_lem_32935 ((aux_lem_5172 _).1.box _ (h₁.mono (AuxNs6234.aux_sym_10186 T₁ Z)) _
    (h₂.mono (AuxNs6234.aux_sym_2975 T₁ Z))) (hB.aux_decl_367.aux_sym_352 aux_sym_5944.1)
  have on : AuxNs6681 (B.I ∪ A \ B.I) (B.g⁻¹ • u₁ ⊞₂ B.g⁻¹ • aux_sym_2424) := (of_finset_lem_31 _).1.box
    _ (h_step_6862.mono Finset.subset_union_left) _ (h_step_24966.mono Finset.subset_union_right)
  have key := DistNnrealNs3.dist_le_of_nnreal_lem_39 Finset.disjoint_sdiff h_step_6862 h_step_24966 θ (n₁.g _)
    (by rw [← eq_of_nnreal_finset_lem_5 (p₁.g _) h_step_6862, ← eq_of_nnreal_lem_503 _ p₁]; exact n₁'.g _)
  have neg : θ • finsetDef_215 W B.I = B.g⁻¹ • θ • B.aux_sym_191 W := by rw [smul_comm, aux_sym_788.aux_sym_191, inv_smul_smul]
  rwa [← eq_of_nnreal_finset_lem_5 (aux_sym_5795 B.g⁻¹ u₁ aux_sym_2424 ▸ p.g B.g⁻¹) on, ← eq_of_nnreal_finset_lem_5 (p₁.g _) h_step_6862, ← eq_of_nnreal_finset_lem_5 (p₂.g _) h_step_24966, ← aux_sym_5795,
    ← eq_of_nnreal_lem_503 _ p, ← eq_of_nnreal_lem_503 _ p₁, ← eq_of_nnreal_lem_503 _ p₂, neg, ← aux_sym_5795, ← aux_sym_5795, _root_.dist_smul, _root_.dist_smul,
    (aux_eq_lem_6955 _ _).1] at key
theorem dist_le_of_nnreal_lem_48 [Fintype Γ] {T₁ : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} (hT : AuxNs2909 T₁) (h : Indep T₁ Z) {u₁ aux_sym_2424 : W.M.F}
    (h₁ : aux_sym_34 T₁ u₁) (h₂ : aux_sym_34 Z aux_sym_2424) (θ : ℝ≥0) (n₁ : AuxNs3846 u₁) (n₁' : AuxNs3846 (aux_sym_23 W θ u₁)) :
    dist (aux_sym_23 W θ (u₁ ⊞₂ aux_sym_2424)) (aux_sym_23 W θ u₁ ⊞₂ aux_sym_23 W θ aux_sym_2424) ^ 2 ≤
      2 * (aux_sym_2804 u₁ + θ * √(H T₁)) * aux_sym_2804 (aux_sym_10645 (aux_sym_23 W θ aux_sym_2424)) := by
  obtain ⟨B, hB, aux_sym_5944⟩ := hT.aux_lem_17258 h
  refine (dist_le_of_nnreal_lem_71 hB aux_sym_5944 h₁ h₂ θ n₁ n₁').trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le_two) (aux_sym_6881 _))
  have neg : aux_sym_2804 (B.aux_sym_191 W) = √(H T₁) := by
    rw [(dist_eq_lem_16 B.aux_sym_2786).1, hB.top, ← aux_eq_lem_12804 (W := W) hT.1, Real.sqrt_sq (aux_sym_6881 _)]
  have aux_sym_9805 := dist_triangle_left (u₁ ⊞₂ θ • B.aux_sym_191 W) 0 u₁
  rw [dist_eq_lem_127, aux_eq_lem_14871, neg, add_comm] at aux_sym_9805
  rw [aux_eq_lem_11924 hB h₁]
  exact (dist_le_lem_261 ((aux_lem_5172 T₁).1.aux_sym_571 (aux_lem_5172 T₁).2) _ (aux_lem_5172 T₁).1.zero).trans aux_sym_9805
theorem eq_of_nnreal_lem_38 [Fintype Γ] {T₁ : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} (hT : AuxNs2909 T₁) (h : Indep T₁ Z) {aux_sym_2424 : W.M.F} (h₂ : aux_sym_34 Z aux_sym_2424)
    {θ ϱ : ℝ≥0} (hθ : θ ≤ ϱ) : aux_sym_23 W θ (ϱ • aux_sym_9505 W T₁ ⊞₂ aux_sym_2424) = (ϱ - θ) • aux_sym_9505 W T₁ ⊞₂ aux_sym_23 W θ aux_sym_2424 := by
  obtain ⟨B, hB, aux_sym_5944⟩ := hT.aux_lem_17258 h
  have fix : ∀ c : ℝ≥0, aux_sym_34 T₁ (c • aux_sym_9505 W T₁) := fun c => (aux_lem_5172 T₁).1.smul c _ (aux_sym_9660 hT.1)
  have level : ϱ • aux_sym_9505 W T₁ ⊞₂ θ • B.aux_sym_191 W = (ϱ - θ) • aux_sym_9505 W T₁ := by
    have := ((aux_lem_28813 _ _).eq_of_nnreal_lem_505 (B.aux_sym_2786 (W := W)) (ϱ - θ) θ).2
    rwa [tsub_add_cancel_of_le hθ, aux_sym_3680, aux_sym_3680, hB.top] at this
  have aux_sym_1960 : aux_sym_23 W θ (ϱ • aux_sym_9505 W T₁) = (ϱ - θ) • aux_sym_9505 W T₁ := by
    rw [aux_eq_lem_11924 hB (fix ϱ), level]
    exact aux_eq_lem_16652 ((aux_lem_5172 T₁).1.aux_sym_571 (aux_lem_5172 T₁).2) (fix _)
  have key := dist_le_of_nnreal_lem_71 hB aux_sym_5944 (fix ϱ) h₂ θ ((aux_lem_13361 hT.1).smul ϱ) (aux_sym_1960 ▸ (aux_lem_13361 hT.1).smul _)
  rw [level, aux_sym_1960, dist_self, mul_zero, zero_mul] at key
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm key (sq_nonneg _)))

variable [Fintype Γ] [AddCommGroup Γ]
omit [W.IsDense] in
private theorem of_nnreal_lem_363 {y : (aux_sym_1797 → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) {E E' : aux_sym_1797 → Γ} (h : AuxNs2909 (aux_sym_352 E E'))
    (g : auxDef_4947) : g • aux_decl_921 E (y E' ⊞₂ l • aux_sym_9505 W fun ω => E ω + E' ω) =
      aux_decl_921 (aux_decl_574 g E) (y (aux_decl_574 g E') ⊞₂ l • aux_sym_9505 W fun ω => aux_decl_574 g E ω + aux_decl_574 g E' ω) := by
  rw [aux_eq_lem_10587, aux_sym_5795, hy g E' (aux_sym_3104.1 h).2.1, smul_comm,
    aux_sym_7913 g (show Loc fun ω => E ω + E' ω from h.1.comp fun p => p.1 + p.2)]
  rfl
omit [W.IsDense] in
theorem eq_of_nnreal_lem_159 {y : (aux_sym_1797 → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) {E E' : aux_sym_1797 → Γ} (h : AuxNs2909 (aux_sym_352 E E')) :
    aux_decl_243 W l y E = aux_decl_921 E (y E' ⊞₂ l • aux_sym_9505 W fun ω => E ω + E' ω) := by
  have ex : ∃ E' : aux_sym_1797 → Γ, AuxNs2909 (aux_sym_352 E E') := ⟨E', h⟩
  obtain ⟨-, u₀, i₀⟩ := aux_sym_3104.1 ex.choose_spec
  obtain ⟨-, u, i⟩ := aux_sym_3104.1 h
  obtain ⟨g, move, keep⟩ := AuxNs6234.aux_lem_28708 u₀ u i₀.symm i.symm
  have := of_nnreal_lem_363 hy l ex.choose_spec g
  rw [move, keep] at this
  rw [aux_decl_243, dite_eq_left ex, ← this]
  exact ((dist_le_lem_121 (aux_lem_5172 E).1 (aux_lem_5172 E).2 _).1 g keep).symm
omit [W.IsDense] in
theorem of_nnreal_lem_163 {y : (aux_sym_1797 → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) : Eqv (aux_decl_243 W l y) := fun g E hE => by
  obtain ⟨E', h_step_42058, ind⟩ := aux_lem_9289 Γ hE.1
  have h := aux_sym_3104.2 ⟨hE, h_step_42058, ind.symm⟩
  rw [eq_of_nnreal_lem_159 hy l h, of_nnreal_lem_363 hy l h, eq_of_nnreal_lem_159 hy l (E := aux_decl_574 g E) (E' := aux_decl_574 g E') (h.aux_decl_574 g)]

private theorem of_nnreal_lem_170 {y : (aux_sym_1797 → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) {A D E' : aux_sym_1797 → Γ} (t : AuxNs6234.aux_sym_311 A D E')
    (h_step_42058 : AuxNs2909 E') : l • aux_sym_9505 W D ⊞₂ aux_decl_243 W l y A =
      aux_decl_921 (aux_sym_352 D A) (y E' ⊞₂ l • aux_sym_9505 W (aux_sym_352 D fun ω => A ω + E' ω)) := by
  have sum : auxDef_10189 (fun ω => A ω + E' ω) (aux_sym_352 A E') := AuxNs6234.aux_lem_24822 (fun p : Γ × Γ => p.1 + p.2) (aux_sym_352 A E')
  have n := (aux_lem_13361 (W := W) t.fld_2846.1).smul l
  have aux_sym_9992 : aux_sym_34 D (l • aux_sym_9505 W D) := (aux_lem_5172 D).1.smul l _ (aux_sym_9660 t.fld_2846.1)
  have aux_sym_10730 : aux_sym_34 (aux_sym_352 A E') (y E') := (hy.aux_sym_35 h_step_42058).mono (AuxNs6234.aux_sym_2975 A E')
  have aux_sym_5389 : aux_sym_34 (aux_sym_352 A E') (l • aux_sym_9505 W fun ω => A ω + E' ω) :=
    (aux_lem_5172 _).1.smul l _ ((aux_sym_9660 (t.aux_lem_21756.2.1.aux_decl_1006 sum)).mono sum)
  rw [eq_of_nnreal_lem_159 hy l (aux_sym_3104.2 ⟨t.fld_1142, h_step_42058, t.aux_lem_14897⟩),
    ← aux_eq_lem_11515 t.aux_lem_21756 (AuxNs6234.aux_sym_10186 A E') n aux_sym_9992 ((aux_lem_5172 _).1.box _ aux_sym_10730 _ aux_sym_5389), aux_sym_7494 (y E'),
    (dist_eq_lem_62 t.aux_lem_21756 n aux_sym_9992 aux_sym_5389 aux_sym_10730).2, ← aux_sym_7451, ← (aux_sym_9780 (t.aux_lem_21756.mono (AuxNs6234.aux_lem_22342 D) sum)).1, aux_sym_7494]
theorem aux_lem_2224 {y : (aux_sym_1797 → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) : Le (aux_decl_243 W l y) fun E => l • aux_sym_9505 W E := by
  intro E D h
  obtain ⟨hE, hD, ind⟩ := aux_sym_3104.1 h
  obtain ⟨E', h_step_42058, aux_sym_6283⟩ := aux_lem_9289 Γ h.1
  have t : AuxNs6234.aux_sym_311 E D E' := ⟨hE, hD, (aux_sym_6283.aux_lem_58 ind).2.mono (AuxNs6234.aux_lem_22342 E)
    (AuxNs6234.aux_lem_24822 Prod.swap (aux_sym_352 E' D)), (AuxNs6234.aux_lem_2828 aux_sym_6283).symm⟩
  have aux_sym_4519 : ∀ A : aux_sym_1797 → Γ, auxDef_10189 (aux_sym_352 D fun ω => A ω + D ω) (aux_sym_352 D A) ∧
      auxDef_10189 (aux_sym_352 D A) (aux_sym_352 D fun ω => A ω + D ω) := fun A =>
    ⟨AuxNs6234.aux_lem_24822 (fun p : Γ × Γ => (p.1, p.2 + p.1)) (aux_sym_352 D A), fun ω ω' e => by
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      exact Prod.ext e₁ (add_right_cancel (e₂.trans (congrArg _ e₁.symm)))⟩
  have sum : (fun ω => E ω + D ω + E' ω) = fun ω => E ω + E' ω + D ω := funext fun _ => add_right_comm _ _ _
  rw [aux_sym_7494, aux_sym_7494 (aux_decl_243 W l y E), of_nnreal_lem_170 hy l t h_step_42058, of_nnreal_lem_170 hy l (t.left Prod.fst) h_step_42058, sum,
    aux_eq_lem_9214 (aux_sym_4519 E).1 (aux_sym_4519 E).2, aux_eq_lem_12077 (aux_sym_4519 fun ω => E ω + E' ω).1 (aux_sym_4519 _).2]

end aux_sym_4249.aux_sym_1256
