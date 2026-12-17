module

public import Proofs.Measure.MeasureSubgroupFilter4
public import Proofs.Measure.MeasureMatrixTendsto5
import Proofs.Measure.MeasurableMeasureIntegrableEq9

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
variable {K : Type} [Field K] {W : AuxStruct53 K} {Γ Δ Θ : Type}

theorem AuxNs3846.aux_sym_181 {x : W.M.F} (h : AuxNs3846 x) : x.aux_sym_181 = 0 := aux_eq_zero_lem_1856 h
theorem aux_lem_3602 {x : aux_sym_1917 aux_sym_247} (h : x.AuxNs392) : AuxNs3846 (W.F x) := aux_lem_18069 h
theorem aux_lem_13361 {Z : aux_sym_1797 → Γ} (h : Loc Z) : AuxNs3846 (aux_sym_9505 W Z) := aux_lem_3602 (aux_lem_15041 h)
theorem aux_sym_788.aux_sym_3123 (B : aux_sym_788) : AuxNs3846 (B.top W) ∧ AuxNs3846 (B.aux_sym_191 W) := by
  refine ⟨aux_lem_3602 ?_, (aux_lem_3602 ⟨B.I, aux_sym_1917.aux_lem_19386 le_top⟩).g B.g⟩
  rw [aux_sym_788.aux_sym_353, ← aux_sym_1917.aux_eq_lem_14042]
  exact aux_sym_1917.AuxNs392.move ⟨B.I, aux_sym_1917.aux_lem_28911 le_rfl⟩ B.g.2
set_option linter.unusedVariables false in
theorem aux_lem_1820 {x x' : W.M.F} (h : AuxNs3846 x) (h' : AuxNs3846 x') (h'' : AuxNs3846 (x ⊞₂ x'))
    (h0 : ∀ p : W.M.F, aux_sym_6945 p → aux_sym_6129 x p = 0 ∧ aux_sym_6129 x' p = 0) (a b : ℝ≥0) : AuxNs3846 (a • x ⊞₂ b • x') := fun p hp => by
  have := h'' p hp
  rw [aux_sym_876] at this ⊢
  exact (eq_zero_of_nnreal_lem_41 ((aux_sym_876 _ _).trans (h0 p hp).1) ((aux_sym_876 _ _).trans (h0 p hp).2) this a b).le

private theorem aux_lem_2137 {a a' x : W.M.F} (h : aux_sym_6440.aux_sym_9799 a a') (hx : aux_sym_6440.AuxNs5301 a a' x) : aux_sym_5591 a a' x :=
  (h.aux_sym_6701 x).1 hx
private theorem eq_of_nnreal_lem_204 {a a' x p : W.M.F} (h : aux_sym_6440.aux_sym_9799 a a') (hx : aux_sym_5591 a a' x) (hp : aux_sym_5591 a a' p) (c : ℝ≥0) :
    aux_sym_6129 (x ⊞₂ c • a) p = aux_sym_6129 x p + c * aux_sym_6129 a p := by
  rw [aux_sym_876, aux_sym_5591.aux_lem_27896 (aux_lem_20007 h c) (hx.aux_lem_238 c) (hp.aux_lem_238 c), eq_of_nnreal_lem_359, aux_sym_876 p, aux_sym_876 p]
theorem aux_sym_7087.aux_sym_3123 {Ξ h_step_14826 x y : W.M.F} (h_step_53136 : aux_sym_6440.aux_sym_9799 Ξ h_step_14826) (hy : aux_sym_6440.AuxNs5301 Ξ h_step_14826 y) (h : aux_sym_7087 Ξ x y) (hN : AuxNs3846 y)
    (hk : ∀ p : W.M.F, aux_sym_6945 p → aux_sym_6440.AuxNs5301 Ξ h_step_14826 p ∧ aux_sym_6129 Ξ p = 0) (t : ℝ≥0) : AuxNs3846 (x ⊞₂ t • Ξ) := fun p hp => by
  have aux_sym_10818 := aux_lem_2137 h_step_53136 hy
  have aux_sym_4773 : aux_sym_6440.AuxNs5301 Ξ h_step_14826 (y ⊞₂ t • Ξ) := (h_step_53136.aux_sym_6701 _).2 (aux_sym_5591.box h_step_53136 aux_sym_10818 ((aux_lem_7677 h_step_53136).smul t))
  have aux_sym_3679 : distNnrealIInfDef Ξ (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ) = 0 := by
    have lim := (tendsto_nhds_lem_101 Ξ x y).comp (tendsto_atTop_mono (fun s => le_add_self (a := s) (b := t)) tendsto_id)
    rw [h] at lim
    refine tendsto_nhds_unique (tendsto_nhds_lem_101 Ξ _ _) ?_
    simpa only [eq_of_nnreal_lem_262, Function.comp_def] using lim
  have := aux_le_lem_7215 (x := x ⊞₂ t • Ξ) h_step_53136 aux_sym_4773 (hk p hp).1
  rw [aux_sym_3679, zero_mul, add_zero, eq_of_nnreal_lem_204 h_step_53136 aux_sym_10818 (aux_lem_2137 h_step_53136 (hk p hp).1), (hk p hp).2, mul_zero,
    add_zero] at this
  exact this.trans (hN p hp)

variable [W.IsDense]
theorem aux_sym_294 {I : Finset aux_sym_247} {U : W.M.Sub Unit} (hU : U ∈ finsetDef_67 aux_sym_1917.AuxNs392 W.F I) {ι : Type} [Fintype ι]
    {S : W.M.Sub ι} (hS : AuxNs5562 W I S) :
    aux_sym_3844.aux_sym_6360 (M := W.M) (S ⊓ AuxStruct26.Sub.pow ι U) = aux_sym_3844.aux_sym_6360 S * aux_sym_3844.aux_sym_6360 U := eq_of_finset_lem_389 hU hS
theorem aux_sym_9868 {B : aux_sym_788} {x y : W.M.F} (hN : AuxNs3846 x) (hx : B.aux_sym_7508 x) (hy : B.aux_sym_10349 W y) : aux_sym_6129 x y = 0 := by
  rw [← aux_sym_5245 B.g⁻¹, eq_zero_of_finset_lem_32 (hN.g _) hx hy]
theorem eq_zero_of_finset_lem_24 {I I' : Finset aux_sym_247} (hd : Disjoint I I') {x y : W.M.F} (hN : AuxNs3846 x) (hx : AuxNs6681 I x)
    (hy : AuxNs6681 I' y) : aux_sym_6129 x y = 0 := eq_zero_of_finset_lem_32 hN hx (hy.aux_sym_90 hd)
theorem aux_eq_zero_lem_338 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Indep Z Z') {x y : W.M.F} (hN : AuxNs3846 x) (hx : aux_sym_34 Z x)
    (hy : aux_sym_34 Z' y) : aux_sym_6129 x y = 0 :=
  let ⟨_, hB, hB'⟩ := h.aux_lem_17258
  aux_sym_9868 hN (hx.on hB) (hy.aux_sym_90 hB')
omit [W.IsDense] in
private theorem aux_sym_6945.aux_sym_7447 {p : W.M.F} (hp : aux_sym_6945 p) : AuxNs6681 ∅ p := fun g _ _ _ => hp g
private theorem aux_sym_6945.aux_sym_90 {p : W.M.F} (hp : aux_sym_6945 p) (B : aux_sym_788) : B.aux_sym_10349 W p := by
  rw [aux_sym_788.aux_sym_10349, hp]
  exact hp.aux_sym_7447.aux_sym_90 (Finset.disjoint_empty_right _)
theorem AuxNs3846.aux_sym_6021 {x p : W.M.F} (hN : AuxNs3846 x) (hx : auxDef_10762 x) (hp : aux_sym_6945 p) : aux_sym_6129 x p = 0 :=
  let ⟨I, hI⟩ := hx
  eq_zero_of_finset_lem_24 (Finset.disjoint_empty_right I) hN hI hp.aux_sym_7447
omit [W.IsDense] in
private theorem nnreal_lem_27 (x : W.M.F) : AuxNs5943 (Set.range fun c : ℝ≥0 => c • x) where
  zero := ⟨0, aux_sym_10020.nnreal_eq_zero_lem_2 x⟩
  smul := by rintro c _ ⟨a, rfl⟩; exact ⟨c * a, mul_smul c a x⟩
  box := by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a + b, (aux_sym_2792 a b x).symm⟩
private theorem eq_of_nnreal_lem_205 {B : aux_sym_788} {x y y' : W.M.F} (hN : AuxNs3846 x) (hx : B.aux_sym_7508 x) (hy : B.aux_sym_10349 W y) (hy' : B.aux_sym_10349 W y')
    (a b : ℝ≥0) : dist (a • x ⊞₂ y) (b • x ⊞₂ y') ^ 2 = dist (a • x) (b • x) ^ 2 + dist y y' ^ 2 ∧
    aux_sym_6129 (a • x ⊞₂ y) (b • x ⊞₂ y') = aux_sym_6129 (a • x) (b • x) + aux_sym_6129 y y' ∧
    (a • x ⊞₂ y) ⊞₂ (b • x ⊞₂ y') = (a • x ⊞₂ b • x) ⊞₂ (y ⊞₂ y') :=
  dist_eq_lem_35 (nnreal_lem_27 x) B.aux_lem_32861.1
    (by rintro _ ⟨c, rfl⟩ z hz; rw [aux_sym_1725, aux_sym_9868 hN hx hz, mul_zero]) ⟨a, rfl⟩ ⟨b, rfl⟩ hy hy'
private theorem aux_eq_lem_12232 {B : aux_sym_788} {x y u : W.M.F} (hN : AuxNs3846 x) (hx : B.aux_sym_7508 x) (hy : B.aux_sym_10349 W y) (hu : B.aux_sym_10349 W u) :
    aux_sym_6129 (x ⊞₂ y) u = aux_sym_6129 y u := by simpa using (eq_of_nnreal_lem_205 hN hx hy hu 1 0).2.1
theorem dist_eq_lem_138 {B : aux_sym_788} {x y y' : W.M.F} (hN : AuxNs3846 x) (hx : B.aux_sym_7508 x) (hy : B.aux_sym_10349 W y) (hy' : B.aux_sym_10349 W y') :
    dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' ∧ x ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ y' :=
  ⟨(sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by simpa using (eq_of_nnreal_lem_205 hN hx hy hy' 1 1).1),
    by simpa using (eq_of_nnreal_lem_205 hN hx hy hy' 1 0).2.2.symm⟩
theorem dist_eq_lem_62 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Indep Z Z') {x y y' : W.M.F} (hN : AuxNs3846 x) (hx : aux_sym_34 Z x)
    (hy : aux_sym_34 Z' y) (hy' : aux_sym_34 Z' y') :
    dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' ∧ x ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ y' :=
  let ⟨_, hB, hB'⟩ := h.aux_lem_17258
  dist_eq_lem_138 hN (hx.on hB) (hy.aux_sym_90 hB') (hy'.aux_sym_90 hB')
theorem aux_lem_11512 {B : aux_sym_788} {x y : W.M.F} (hN : AuxNs3846 x) (hx : B.aux_sym_7508 x) (hy : B.aux_sym_10349 W y) (hN' : AuxNs3846 y) :
    AuxNs3846 (x ⊞₂ y) := fun p hp => (aux_eq_lem_12232 hN hx hy (hp.aux_sym_90 B)).trans_le (hN' p hp)
theorem aux_eq_lem_716 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Indep Z Z') {x y : W.M.F} (hN : AuxNs3846 x) (hx : aux_sym_34 Z x)
    (hy : aux_sym_34 Z' y) : aux_sym_10645 (x ⊞₂ y) = aux_sym_10645 y ∧ (AuxNs3846 y → AuxNs3846 (x ⊞₂ y)) :=
  let ⟨B, hB, hB'⟩ := h.aux_lem_17258
  ⟨aux_eq_lem_6754 aux_lem_2902.1 aux_lem_2902.2 fun _ hp => aux_eq_lem_12232 hN (hx.on hB) (hy.aux_sym_90 hB') (aux_sym_6945.aux_sym_90 hp B),
    aux_lem_11512 hN (hx.on hB) (hy.aux_sym_90 hB')⟩
theorem dist_eq_lem_41 {B : aux_sym_788} {𝒦 : Set W.M.F} (h_step_11735 : AuxNs5943 𝒦) (hN : ∀ x ∈ 𝒦, AuxNs3846 x ∧ B.aux_sym_7508 x) {x x' y y' : W.M.F}
    (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : B.aux_sym_10349 W y) (hy' : B.aux_sym_10349 W y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
    aux_sym_6129 (x ⊞₂ y) (x' ⊞₂ y') = aux_sym_6129 x x' + aux_sym_6129 y y' ∧ (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') :=
  dist_eq_lem_35 h_step_11735 B.aux_lem_32861.1 (fun x hx _ hy => aux_sym_9868 (hN x hx).1 (hN x hx).2 hy) hx hx' hy hy'
theorem dist_eq_lem_155 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Indep Z Z') {x x' y y' : W.M.F} (hN : AuxNs3846 x) (hN' : AuxNs3846 x')
    (h_step_48616 : AuxNs3846 (x ⊞₂ x')) (hx : aux_sym_34 Z x) (hx' : aux_sym_34 Z x') (hy : aux_sym_34 Z' y) (hy' : aux_sym_34 Z' y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
    aux_sym_6129 (x ⊞₂ y) (x' ⊞₂ y') = aux_sym_6129 x x' + aux_sym_6129 y y' ∧ (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  obtain ⟨B, hB, hB'⟩ := h.aux_lem_17258
  have flat := nnreal_eq_lem_69 x x'
  refine dist_eq_lem_41 (B := B) ⟨flat.zero, flat.smul, flat.box⟩ ?_ ⟨1, 0, by simp⟩ ⟨0, 1, by simp⟩ (hy.aux_sym_90 hB')
    (hy'.aux_sym_90 hB')
  rintro _ ⟨a, b, rfl⟩
  exact ⟨aux_lem_1820 hN hN' h_step_48616 (fun p hp => ⟨hN.aux_sym_6021 (hx.aux_sym_6757 h.1) hp, hN'.aux_sym_6021 (hx'.aux_sym_6757 h.1) hp⟩) a b,
    (aux_sym_6925 B).1.box _ ((aux_sym_6925 B).1.smul a _ (hx.on hB)) _ ((aux_sym_6925 B).1.smul b _ (hx'.on hB))⟩

omit [W.IsDense] in
private theorem aux_ne_lem_193 {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, aux_sym_1797 → Γ α} (h : AuxNs2970 Z) :
    ∃ B : σ → aux_sym_788, ∀ α, (∀ x : W.M.F, aux_sym_34 (Z α) x → (B α).aux_sym_7508 x) ∧
      ∀ β ≠ α, ∀ x : W.M.F, aux_sym_34 (Z β) x → ∃ J, Disjoint (B α).I J ∧ AuxNs6681 J ((B α).g⁻¹ • x) := by
  obtain ⟨g, I, hI, dep⟩ := h.aux_lem_24768
  have on : ∀ α (x : W.M.F), aux_sym_34 (Z α) x → AuxNs6681 (I α) (g⁻¹⁻¹ • x) := fun α x hx => by
    rw [inv_inv]; exact (hx.smul g).aux_sym_7447 (dep α)
  exact ⟨fun α => ⟨g⁻¹, I α⟩, fun α => ⟨on α, fun β hβ x hx => ⟨I β, hI hβ.symm, on β x hx⟩⟩⟩

private def listDef_49 {σ : Type} (l : List σ) (u : σ → W.M.F) : W.M.F := (l.map u).foldr (· ⊞₂ ·) 0

omit [W.IsDense] in
private theorem eq_of_nnreal_list_lem {σ : Type} (l : List σ) (u : σ → W.M.F) (c : ℝ≥0) :
    c • listDef_49 l u = listDef_49 l fun α => c • u α := by
  induction l with
  | nil => exact aux_sym_10020.eq_zero_of_nnreal_lem c
  | cons a l ih => exact (aux_sym_7451 c (u a) (listDef_49 l u)).trans (congrArg _ ih)

omit [W.IsDense] in
private theorem mem_of_list_lem_21 {σ : Type} {𝒦 : Set W.M.F} (h : AuxNs5943 𝒦) {l : List σ} {u : σ → W.M.F}
    (hu : ∀ α ∈ l, u α ∈ 𝒦) : listDef_49 l u ∈ 𝒦 := by
  induction l with
  | nil => exact h.zero
  | cons a l ih => exact h.box _ (hu a List.mem_cons_self) _ (ih fun α hα => hu α (List.mem_cons_of_mem a hα))

omit [W.IsDense] in
private theorem eq_zero_of_list_lem_7 {σ : Type} {l : List σ} (hl : l.Nodup) {u : σ → W.M.F} {a : σ}
    (hu : ∀ β ≠ a, u β = 0) : (a ∈ l → listDef_49 l u = u a) ∧ (a ∉ l → listDef_49 l u = 0) := by
  induction l with
  | nil => exact ⟨by simp, fun _ => rfl⟩
  | cons b l ih =>
    obtain ⟨hb, hl⟩ := List.nodup_cons.1 hl
    have e : listDef_49 (b :: l) u = u b ⊞₂ listDef_49 l u := rfl
    rcases eq_or_ne b a with rfl | aux_sym_8036
    · exact ⟨fun _ => by rw [e, (ih hl).2 hb, aux_sym_4274], by simp⟩
    · simpa [e, hu b aux_sym_8036, aux_sym_8036.symm] using ih hl

private theorem dist_sum_eq_lem {σ : Type} {B : σ → aux_sym_788} {𝒦 : σ → Set W.M.F} (h_step_11735 : ∀ α, AuxNs5943 (𝒦 α))
    (hN : ∀ α, ∀ x ∈ 𝒦 α, AuxNs3846 x ∧ (B α).aux_sym_7508 x) (off : ∀ α β, β ≠ α → ∀ x ∈ 𝒦 β, (B α).aux_sym_10349 W x)
    {x x' : σ → W.M.F} (hx : ∀ α, x α ∈ 𝒦 α) (hx' : ∀ α, x' α ∈ 𝒦 α) {l : List σ} (hl : l.Nodup) :
    AuxNs3846 (listDef_49 l x) ∧ dist (listDef_49 l x) (listDef_49 l x') ^ 2 = (l.map fun α => dist (x α) (x' α) ^ 2).sum ∧
      aux_sym_6129 (listDef_49 l x) (listDef_49 l x') = (l.map fun α => aux_sym_6129 (x α) (x' α)).sum ∧
      listDef_49 l x ⊞₂ listDef_49 l x' = listDef_49 l fun α => x α ⊞₂ x' α := by
  induction l with
  | nil => exact ⟨fun p _ => (aux_eq_zero_lem_1076 p).le, by simp [listDef_49], aux_eq_zero_lem_1076 _, aux_sym_4274 _⟩
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.1 hl
    obtain ⟨i₁, i₂, i₃, i₄⟩ := ih hl
    have aux_sym_5108 : ∀ u : σ → W.M.F, (∀ α, u α ∈ 𝒦 α) → (B a).aux_sym_10349 W (listDef_49 l u) := fun u hu =>
      mem_of_list_lem_21 (B a).aux_lem_32861.1 fun β hβ => off a β (fun e => ha (e ▸ hβ)) _ (hu β)
    obtain ⟨p₁, p₂, p₃⟩ := dist_eq_lem_41 (h_step_11735 a) (hN a) (hx a) (hx' a) (aux_sym_5108 x hx) (aux_sym_5108 x' hx')
    rw [i₂] at p₁
    rw [i₃] at p₂
    rw [i₄] at p₃
    exact ⟨aux_lem_11512 (hN a _ (hx a)).1 (hN a _ (hx a)).2 (aux_sym_5108 x hx) i₁, p₁, p₂, p₃⟩

private theorem dist_finset_eq_lem {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, aux_sym_1797 → Γ α} (h : AuxNs2970 Z)
    {𝒦 : σ → Set W.M.F} (h_step_11735 : ∀ α, AuxNs5943 (𝒦 α)) (hN : ∀ α, ∀ x ∈ 𝒦 α, AuxNs3846 x ∧ aux_sym_34 (Z α) x)
    {x x' : σ → W.M.F} (hx : ∀ α, x α ∈ 𝒦 α) (hx' : ∀ α, x' α ∈ 𝒦 α) :
    AuxNs3846 (aux_sym_4518 Finset.univ x) ∧ dist (aux_sym_4518 Finset.univ x) (aux_sym_4518 Finset.univ x') ^ 2 = ∑ α, dist (x α) (x' α) ^ 2 ∧
      aux_sym_6129 (aux_sym_4518 Finset.univ x) (aux_sym_4518 Finset.univ x') = ∑ α, aux_sym_6129 (x α) (x' α) ∧
      aux_sym_4518 Finset.univ x ⊞₂ aux_sym_4518 Finset.univ x' = aux_sym_4518 Finset.univ fun α => x α ⊞₂ x' α := by
  obtain ⟨B, hB⟩ := aux_ne_lem_193 (W := W) h
  simp only [← Finset.sum_map_toList]
  exact dist_sum_eq_lem h_step_11735 (fun α y hy => ⟨(hN α y hy).1, (hB α).1 y (hN α y hy).2⟩)
    (fun α β hβ y hy => let ⟨_, hd, aux_sym_5952⟩ := (hB α).2 β hβ y (hN β y hy).2; aux_sym_5952.aux_sym_90 hd) hx hx'
    (Finset.nodup_toList _)

private theorem finset_eq_lem_68 {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, aux_sym_1797 → Γ α} (h : AuxNs2970 Z)
    {𝒦 : σ → Set W.M.F} (h_step_11735 : ∀ α, AuxNs5943 (𝒦 α)) (hN : ∀ α, ∀ x ∈ 𝒦 α, AuxNs3846 x ∧ aux_sym_34 (Z α) x) :
    AuxNs5943 {y | ∃ x : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) ∧ y = aux_sym_4518 Finset.univ x} := by
  have smul : ∀ (c : ℝ≥0) (x : σ → W.M.F), c • aux_sym_4518 Finset.univ x = aux_sym_4518 Finset.univ fun α => c • x α :=
    fun c x => eq_of_nnreal_list_lem _ x c
  refine ⟨⟨fun _ => 0, fun α => (h_step_11735 α).zero, by simpa using smul 0 fun _ => 0⟩, ?_, ?_⟩
  · rintro c _ ⟨x, hx, rfl⟩
    exact ⟨_, fun α => (h_step_11735 α).smul c _ (hx α), smul c x⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    exact ⟨_, fun α => (h_step_11735 α).box _ (hx α) _ (hx' α), (dist_finset_eq_lem h h_step_11735 hN hx hx').2.2.2⟩

theorem dist_finset_eq_lem_9 {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, aux_sym_1797 → Γ α} {Z' : aux_sym_1797 → Δ} (h : AuxNs2970 Z)
    (h' : Indep (fun ω α => Z α ω) Z') {𝒦 : σ → Set W.M.F} (h_step_11735 : ∀ α, AuxNs5943 (𝒦 α))
    (hN : ∀ α, ∀ x ∈ 𝒦 α, AuxNs3846 x ∧ aux_sym_34 (Z α) x) {x x' : σ → W.M.F} (hx : ∀ α, x α ∈ 𝒦 α) (hx' : ∀ α, x' α ∈ 𝒦 α)
    {y y' : W.M.F} (hy : aux_sym_34 Z' y) (hy' : aux_sym_34 Z' y') :
    AuxNs3846 (aux_sym_4518 Finset.univ x) ∧
    dist (aux_sym_4518 Finset.univ x ⊞₂ y) (aux_sym_4518 Finset.univ x' ⊞₂ y') ^ 2 = ∑ α, dist (x α) (x' α) ^ 2 + dist y y' ^ 2 ∧
    aux_sym_6129 (aux_sym_4518 Finset.univ x ⊞₂ y) (aux_sym_4518 Finset.univ x' ⊞₂ y') = ∑ α, aux_sym_6129 (x α) (x' α) + aux_sym_6129 y y' ∧
    aux_sym_4518 Finset.univ x ⊞₂ aux_sym_4518 Finset.univ x' = aux_sym_4518 Finset.univ fun α => x α ⊞₂ x' α := by
  obtain ⟨B, hB, hB'⟩ := h'.aux_lem_17258
  obtain ⟨i₁, i₂, i₃, i₄⟩ := dist_finset_eq_lem h h_step_11735 hN hx hx'
  have on : ∀ z ∈ {y | ∃ x : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) ∧ y = aux_sym_4518 Finset.univ x}, AuxNs3846 z ∧ B.aux_sym_7508 z := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨(dist_finset_eq_lem h h_step_11735 hN hu hu).1, (aux_sym_6925 B).1.aux_sym_4518 fun α _ =>
      ((hN α _ (hu α)).2.mono (Z' := fun ω α => Z α ω) fun _ _ e => congrFun e α).on hB⟩
  obtain ⟨p₁, p₂, -⟩ := dist_eq_lem_41 (finset_eq_lem_68 h h_step_11735 hN) on ⟨x, hx, rfl⟩ ⟨x', hx', rfl⟩ (hy.aux_sym_90 hB') (hy'.aux_sym_90 hB')
  exact ⟨i₁, i₂ ▸ p₁, i₃ ▸ p₂, i₄⟩
theorem aux_mem_lem_1470 {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, aux_sym_1797 → Γ α} (h : AuxNs2970 Z) {x : σ → W.M.F}
    (hx : ∀ α, AuxNs3846 (x α) ∧ aux_sym_34 (Z α) (x α)) : ∃ 𝒦 : Set W.M.F, AuxNs938 𝒦 ∧ (∀ α, x α ∈ 𝒦) ∧ ∀ y ∈ 𝒦, AuxNs3846 y := by
  classical
  have hN : ∀ α, ∀ y ∈ Set.range fun c : ℝ≥0 => c • x α, AuxNs3846 y ∧ aux_sym_34 (Z α) y := by
    rintro α _ ⟨c, rfl⟩
    exact ⟨(hx α).1.smul c, (aux_lem_5172 (Z α)).1.smul c _ (hx α).2⟩
  have aux_sym_7026 := fun α => nnreal_lem_27 (x α)
  have cone := finset_eq_lem_68 h aux_sym_7026 hN
  refine ⟨_, ⟨cone.zero, cone.smul, cone.box, ?_⟩, fun α => ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, aux_sym_6589, rfl⟩ _ ⟨w, hw, rfl⟩
    rw [(dist_finset_eq_lem h aux_sym_7026 hN hu aux_sym_6589).2.2.2, (dist_finset_eq_lem h aux_sym_7026 hN hw fun α => (aux_sym_7026 α).box _ (hu α) _ (aux_sym_6589 α)).2.2.1,
      (dist_finset_eq_lem h aux_sym_7026 hN hw hu).2.2.1, (dist_finset_eq_lem h aux_sym_7026 hN hw aux_sym_6589).2.2.1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    obtain ⟨a, ha⟩ := hu α
    obtain ⟨b, hb⟩ := aux_sym_6589 α
    rw [← ha, ← hb, aux_sym_2792, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, NNReal.coe_add, add_mul]
  · refine ⟨fun β => if β = α then x β else 0, fun β => ?_, ?_⟩
    · beta_reduce
      split_ifs
      exacts [⟨1, one_smul _ _⟩, (aux_sym_7026 β).zero]
    · exact (((eq_zero_of_list_lem_7 (Finset.nodup_toList _) fun β hβ => ite_eq_right hβ).1 (by simp)).trans
        (ite_eq_left rfl)).symm
  · rintro _ ⟨u, hu, rfl⟩
    exact (dist_finset_eq_lem h aux_sym_7026 hN hu hu).1
theorem aux_eq_zero_lem_1848 {B : aux_sym_788} {a a' y : W.M.F} (h : aux_sym_6440.aux_sym_9799 a a') (ha : AuxNs3846 a ∧ B.aux_sym_7508 a) (ha' : AuxNs3846 a' ∧ B.aux_sym_7508 a')
    (hy : B.aux_sym_10349 W y) : aux_sym_6440.AuxNs5301 a a' y ∧ aux_sym_6129 a y = 0 ∧ aux_sym_6129 a' y = 0 := by
  have e := aux_sym_9868 ha.1 ha.2 hy
  have e' := aux_sym_9868 ha'.1 ha'.2 hy
  exact ⟨(h.aux_sym_6701 y).2 (by rw [aux_sym_876 y, aux_sym_876 y, e, e', add_zero]), e, e'⟩
theorem aux_eq_zero_lem_277 {a a' p : W.M.F} (h : aux_sym_6440.aux_sym_9799 a a') (ha : AuxNs3846 a ∧ auxDef_10762 a) (ha' : AuxNs3846 a' ∧ auxDef_10762 a')
    (hp : aux_sym_6945 p) : aux_sym_6440.AuxNs5301 a a' p ∧ aux_sym_6129 a p = 0 ∧ aux_sym_6129 a' p = 0 := by
  have e := ha.1.aux_sym_6021 ha.2 hp
  have e' := ha'.1.aux_sym_6021 ha'.2 hp
  exact ⟨(h.aux_sym_6701 p).2 (by rw [aux_sym_876 p, aux_sym_876 p, e, e', add_zero]), e, e'⟩
theorem of_nnreal_lem_262 {a a' x : W.M.F} (h : aux_sym_6440.aux_sym_9799 a a') (ha : AuxNs3846 a ∧ auxDef_10762 a) (ha' : AuxNs3846 a' ∧ auxDef_10762 a')
    (hx : AuxNs3846 x) (hk : aux_sym_6440.AuxNs5301 a a' x) (c : ℝ≥0) : AuxNs3846 (x ⊞₂ c • a) ∧ AuxNs3846 (x ⊞₂ c • a') := by
  have h' : aux_sym_6440.aux_sym_9799 a' a := (aux_sym_7494 a' a).trans h
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩ <;> obtain ⟨k, e, e'⟩ := aux_eq_zero_lem_277 h ha ha' hp
  · rw [eq_of_nnreal_lem_204 h (aux_lem_2137 h hk) (aux_lem_2137 h k), e, mul_zero, add_zero]
    exact hx p hp
  · rw [eq_of_nnreal_lem_204 h' (aux_lem_2137 h hk).symm (aux_lem_2137 h k).symm, e', mul_zero, add_zero]
    exact hx p hp
theorem aux_sym_158 {B : aux_sym_788} {x aux_sym_10735 : W.M.F} (hx : AuxNs3846 x ∧ B.aux_sym_7508 x) (hxc : AuxNs3846 aux_sym_10735 ∧ B.aux_sym_7508 aux_sym_10735) (h : x ⊞₂ aux_sym_10735 = B.top W) :
    aux_sym_6440.aux_sym_9799 x (aux_sym_10735 ⊞₂ B.aux_sym_191 W) ∧ AuxNs3846 (aux_sym_10735 ⊞₂ B.aux_sym_191 W) ∧ B.aux_sym_7508 (aux_sym_10735 ⊞₂ B.aux_sym_191 W) ∧
    ∀ u, B.aux_sym_7508 u → (aux_sym_6440.AuxNs5301 x (aux_sym_10735 ⊞₂ B.aux_sym_191 W) u ↔ aux_sym_6129 u (B.top W) ≤ aux_sym_6129 u x + aux_sym_6129 u aux_sym_10735) := by
  have aux_sym_2786 : B.aux_sym_191 W ⊞₂ B.top W = 0 := (aux_sym_7494 _ _).trans B.aux_sym_2786
  have par : ∀ u : W.M.F, B.aux_sym_7508 u → aux_sym_5591 (B.aux_sym_191 W) (B.top W) u := fun u hu =>
    (aux_lem_2137 B.aux_sym_2786 (aux_sym_788.aux_lem_21342 hu)).symm
  have aux_sym_1109 : aux_sym_6440.aux_sym_9799 x (aux_sym_10735 ⊞₂ B.aux_sym_191 W) := by
    rw [aux_sym_6440.aux_sym_9799, ← aux_sym_5591.aux_lem_58 aux_sym_2786 (par x hx.2) (par aux_sym_10735 hxc.2), h]
    exact B.aux_sym_2786
  refine ⟨aux_sym_1109, ?_, (aux_sym_6925 B).1.box _ hxc.2 _ B.aux_lem_7423.2, fun u hu => ?_⟩
  · simpa using (of_nnreal_lem_262 B.aux_sym_2786 ⟨B.aux_sym_3123.1, B.aux_lem_7423.1.aux_sym_6757⟩ ⟨B.aux_sym_3123.2, B.aux_lem_7423.2.aux_sym_6757⟩ hxc.1
      (aux_sym_788.aux_lem_21342 hxc.2) 1).2
  · have h₁ := aux_lem_27896 u x aux_sym_10735
    have h₂ : aux_sym_6129 u (B.aux_sym_191 W) + aux_sym_6129 u (B.top W) = 0 := par u hu
    rw [h] at h₁
    rw [aux_sym_1109.aux_sym_6701, aux_sym_5591.aux_lem_27896 aux_sym_2786 (par aux_sym_10735 hxc.2) (par u hu)]
    constructor <;> intro <;> linarith

theorem aux_lem_25551 (h : AuxNs2568 aux_sym_1917.AuxNs392 W.F) {x : W.M.F} (hx : x.aux_sym_181 = 0) : AuxNs3846 x := fun p hp => by
  have dense : ∀ S : W.M.Sub Unit, S ∈ W.M.aux_sym_995 W.aux_decl_72 Unit := fun S =>
    AuxStruct53.IsDense.dense (W := W) Unit ▸ Set.mem_univ S
  have e : p = p.aux_sym_2728.aux_sym_366 p.aux_sym_181 := by rw [aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_eq_lem_752, neg_add_cancel, aux_sym_6440.aux_eq_lem_6083]
  rw [e, W.aux_eq_zero_lem_467 h dense p hp, aux_sym_6440.aux_eq_lem_12527, hx, aux_eq_zero_lem_235, mul_zero, add_zero]

end aux_sym_4249.aux_sym_1256
