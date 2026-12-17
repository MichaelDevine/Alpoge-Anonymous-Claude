module

public import Proofs.Measure.MeasureFilterDistEq14

public import Proofs.Measure.MeasureMatrixTendsto13

import Proofs.Measure.MeasurableMeasureIntegrableEq40

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_1256

open aux_sym_10020 AuxNs355

variable {K : Type} [Field K] {W : AuxStruct53 K} {Γ Δ Θ : Type}

theorem AuxNs3846.aux_sym_181 {x : W.M.F} (h : AuxNs3846 x) : x.aux_sym_181 = 0 := aux_eq_zero_lem_1856 h

theorem aux_lem_3602 {x : aux_sym_1917 aux_sym_247} (h : x.AuxNs392) : AuxNs3846 (W.F x) := aux_lem_18069 h

theorem aux_lem_13361 {Z : aux_sym_1797 → Γ} (h : Loc Z) : AuxNs3846 (aux_sym_9505 W Z) := aux_lem_18069 (aux_lem_15041 h)

theorem aux_sym_788.aux_sym_3123 (B : aux_sym_788) : AuxNs3846 (B.top W) ∧ AuxNs3846 (B.aux_sym_191 W) := by
  have hloc := aux_sym_1069.of_finset_lem_390 B.I
  have h_step_13645 : (aux_sym_1917.aux_sym_8411 ⊤ B.I).AuxNs392 := ⟨B.I, aux_sym_1917.aux_lem_19386 le_top⟩
  refine ⟨?_, show AuxNs3846 (B.g • finsetDef_215 _ B.I) from ?_⟩
  · rw [aux_sym_788.aux_sym_155, aux_sym_7913 _ hloc]; exact aux_lem_13361 (Loc.aux_decl_574 hloc _)
  · rw [finsetDef_215, aux_eq_lem_8788 _ h_step_13645]
    exact aux_lem_3602 (aux_sym_10855.move h_step_13645 B.g.property)


set_option linter.unusedVariables false in
theorem aux_lem_1820 {x x' : W.M.F} (h : AuxNs3846 x) (h' : AuxNs3846 x') (h'' : AuxNs3846 (x ⊞₂ x'))
    (h0 : ∀ p : W.M.F, aux_sym_6945 p → aux_sym_6129 x p = 0 ∧ aux_sym_6129 x' p = 0) (a b : ℝ≥0) :
    AuxNs3846 (a • x ⊞₂ b • x') := fun p hp => by
  rw [aux_sym_10020.aux_sym_876]
  refine (eq_zero_of_nnreal_lem_41 ?_ ?_ ?_ a b).le <;> rw [aux_sym_10020.aux_sym_876]
  exacts [(h0 p hp).1, (h0 p hp).2, h'' p hp]

private theorem eq_of_nnreal_lem_398 {n n' x z : W.M.F} (h : aux_sym_6440.aux_sym_9799 n n') (hx : aux_sym_6440.AuxNs5301 n n' x)
    (hz : aux_sym_6440.AuxNs5301 n n' z)
    (t : ℝ≥0) : aux_sym_6129 z (x ⊞₂ t • n) = aux_sym_6129 z x + t * aux_sym_6129 z n := by
  have ht : aux_sym_6440.aux_sym_9799 (t • n) (t • n') := by
    show t • n ⊞₂ t • n' = 0
    rw [← aux_sym_10020.aux_sym_7451, show n ⊞₂ n' = 0 from h, aux_sym_10020.eq_zero_of_nnreal_lem]
  have k : ∀ y, aux_sym_6440.AuxNs5301 n n' y → aux_sym_6440.AuxNs5301 (t • n) (t • n') y := fun y hy => by
    rw [aux_sym_6440.aux_sym_9799.aux_sym_6701 ht, aux_sym_10020.eq_of_nnreal_lem_359, aux_sym_10020.eq_of_nnreal_lem_359, ← mul_add,
      (aux_sym_6440.aux_sym_9799.aux_sym_6701 h y).1 hy, mul_zero]
  rw [aux_sym_6440.aux_sym_9799.aux_lem_27896 ht (k x hx) (k z hz), aux_sym_10020.eq_of_nnreal_lem_359]

theorem aux_sym_7087.aux_sym_3123 {Ξ h_step_14826 x y : W.M.F} (h_step_53136 : aux_sym_6440.aux_sym_9799 Ξ h_step_14826) (hy : aux_sym_6440.AuxNs5301 Ξ h_step_14826 y) (h : aux_sym_7087 Ξ x y)
    (hN : AuxNs3846 y) (hk : ∀ p : W.M.F, aux_sym_6945 p → aux_sym_6440.AuxNs5301 Ξ h_step_14826 p ∧ aux_sym_6129 Ξ p = 0) (t : ℝ≥0) :
    AuxNs3846 (x ⊞₂ t • Ξ) := fun p hp => by
  have hlim := tendsto_nhds_lem_101 Ξ (aux_sym_10020.box x (t • Ξ)) (aux_sym_10020.box y (t • Ξ))
  simp only [eq_of_nnreal_lem_262] at hlim
  have hle := aux_le_lem_7215 h_step_53136 (x := aux_sym_10020.box x (t • Ξ))
    ((aux_sym_6440.aux_sym_9799.aux_lem_29127 h_step_53136) hy ((aux_sym_6440.aux_sym_9799.aux_sym_5039 h_step_53136) (aux_sym_6440.aux_sym_9799.aux_sym_5519 h_step_53136) t)) (hk p hp).1
  rw [tendsto_nhds_unique hlim (h ▸ (tendsto_nhds_lem_101 Ξ x y).comp
      (Filter.tendsto_atTop_mono (fun _ => le_add_self) Filter.tendsto_id)), zero_mul, add_zero,
    aux_sym_10020.aux_sym_876 (aux_sym_10020.box y _), eq_of_nnreal_lem_398 h_step_53136 hy (hk p hp).1 t, aux_sym_10020.aux_sym_876 p Ξ,
    (hk p hp).2, mul_zero, add_zero] at hle
  linarith [hN p hp, aux_sym_10020.aux_sym_876 p y]


variable [W.IsDense]

theorem aux_sym_294 {I : Finset aux_sym_247} {U : W.M.Sub Unit} (hU : U ∈ finsetDef_67 aux_sym_1917.AuxNs392 W.F I) {ι : Type}
    [Fintype ι] {S : W.M.Sub ι} (hS : AuxNs5562 W I S) :
    aux_sym_3844.aux_sym_6360 (M := W.M) (S ⊓ AuxStruct26.Sub.pow ι U) = aux_sym_3844.aux_sym_6360 S * aux_sym_3844.aux_sym_6360 U :=
  eq_of_finset_lem_389 hU hS

theorem aux_sym_9868 {B : aux_sym_788} {x y : W.M.F} (hN : AuxNs3846 x) (hx : B.aux_sym_7508 x) (hy : B.aux_sym_10349 W y) : aux_sym_6129 x y = 0 :=
  aux_sym_5245 B.g⁻¹ x y ▸ eq_zero_of_finset_lem_32 (AuxNs3846.g hN _) hx hy

theorem eq_zero_of_finset_lem_24 {I I' : Finset aux_sym_247} (hd : Disjoint I I') {x y : W.M.F} (hN : AuxNs3846 x)
    (hx : AuxNs6681 I x) (hy : AuxNs6681 I' y) : aux_sym_6129 x y = 0 :=
  eq_zero_of_finset_lem_32 hN hx (AuxNs6681.aux_sym_90 hy hd)

private theorem aux_lem_21434 {Γ : Type} {Z : aux_sym_1797 → Γ} {x : W.M.F} (hx : aux_sym_34 Z x) {B : aux_sym_788}
    (hB : B.auxDef_12924 Z) : B.aux_sym_7508 x := by
  have h_step_18435 := aux_sym_1069.aux_lem_12206 hB B.g⁻¹
  rw [aux_sym_1069.aux_eq_lem_16123] at h_step_18435
  have h_step_32633 : DependsOn (aux_decl_574 B.g⁻¹ Z) ↑B.I := iff_of_finset_lem_54.2 (by
    simpa [aux_sym_788.auxDef_12924, aux_sym_788.aux_sym_353, aux_sym_788.aux_decl_51, aux_sym_384.aux_eq_lem_3549, aux_sym_384.aux_sym_7508] using h_step_18435)
  have hc := aux_eq_lem_13789 (X := W.M.F) {g | aux_decl_574 g (aux_decl_574 B.g⁻¹ Z) = aux_decl_574 B.g⁻¹ Z}
  have h : aux_decl_921 (aux_decl_574 B.g⁻¹ Z) (B.g⁻¹ • x) = B.g⁻¹ • x := AuxNs355.aux_eq_lem_16652
    (AuxNs5943.aux_sym_571 hc.1 hc.2) (fun g hg => aux_sym_34.smul hx B.g⁻¹ g hg)
  exact (h ▸ of_finset_lem_159 h_step_32633 (B.g⁻¹ • x) : AuxNs6681 B.I (B.g⁻¹ • x))

theorem aux_eq_zero_lem_338 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Indep Z Z') {x y : W.M.F} (hN : AuxNs3846 x) (hx : aux_sym_34 Z x)
    (hy : aux_sym_34 Z' y) : aux_sym_6129 x y = 0 :=
  let ⟨_, h_step_23016, aux_sym_5603⟩ := Indep.aux_lem_17258 h
  aux_sym_9868 hN (aux_lem_21434 hx h_step_23016) (aux_sym_34.aux_sym_90 hy aux_sym_5603)

private theorem of_finset_lem_331 {p : W.M.F} (hp : aux_sym_6945 p) (I : Finset aux_sym_247) : AuxNs1285 W I p :=
  AuxNs6681.aux_sym_90 (I := ∅) (fun g _ _ _ => hp g) (Finset.disjoint_empty_right I)

theorem AuxNs3846.aux_sym_6021 {x p : W.M.F} (hN : AuxNs3846 x) (hx : auxDef_10762 x) (hp : aux_sym_6945 p) : aux_sym_6129 x p = 0 :=
  eq_zero_of_finset_lem_32 hN hx.choose_spec (of_finset_lem_331 hp _)

private theorem dist_eq_lem_29 {B : aux_sym_788} {x x' y y' : W.M.F} (hx : AuxNs3846 x) (hxB : B.aux_sym_7508 x)
    (hx' : x' = x ∨ x' = 0) (hy : aux_sym_788.aux_sym_10349 W B y) (hy' : aux_sym_788.aux_sym_10349 W B y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
      aux_sym_6129 (x ⊞₂ y) (x' ⊞₂ y') = aux_sym_6129 x x' + aux_sym_6129 y y' ∧
      (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  have hcone : AuxNs5943 {z : W.M.F | ∃ a : NNReal, z = a • x} :=
    { zero := ⟨0, (aux_sym_10020.zero_smul' x).symm⟩
      smul := fun c _ ⟨a, ha⟩ => ⟨c * a, by rw [ha, mul_smul]⟩
      box := fun _ ⟨a, ha⟩ _ ⟨b, hb⟩ => ⟨a + b, by
        simpa only [ha, hb, aux_sym_3680] using eq_of_nnreal_lem_262 0 x a b⟩ }
  refine dist_eq_lem_35 hcone (aux_sym_788.aux_lem_32861 B).1 ?_ ⟨1, (one_smul _ x).symm⟩
    (by rcases hx' with rfl | rfl; exacts [⟨1, (one_smul _ _).symm⟩, hcone.zero]) hy hy'
  rintro _ ⟨a, rfl⟩ z hz
  rw [aux_sym_1725, aux_sym_9868 hx hxB hz, mul_zero]

theorem dist_eq_lem_138 {B : aux_sym_788} {x y y' : W.M.F} (hN : AuxNs3846 x) (hx : B.aux_sym_7508 x) (hy : B.aux_sym_10349 W y)
    (hy' : B.aux_sym_10349 W y') :
    dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' ∧ x ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ y' := by
  refine ⟨(pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_, ?_⟩
  · simpa using (dist_eq_lem_29 hN hx (Or.inl rfl) hy hy').1
  · simpa only [aux_sym_3680, aux_sym_4274] using (dist_eq_lem_29 hN hx (Or.inr rfl) hy hy').2.2.symm

theorem dist_eq_lem_62 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Indep Z Z') {x y y' : W.M.F} (hN : AuxNs3846 x)
    (hx : aux_sym_34 Z x) (hy : aux_sym_34 Z' y) (hy' : aux_sym_34 Z' y') :
    dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' ∧ x ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ y' :=
  let ⟨_, h_step_23016, aux_sym_5603⟩ := Indep.aux_lem_17258 h
  dist_eq_lem_138 hN (aux_lem_21434 hx h_step_23016) (aux_sym_34.aux_sym_90 hy aux_sym_5603) (aux_sym_34.aux_sym_90 hy' aux_sym_5603)

theorem aux_lem_11512 {B : aux_sym_788} {x y : W.M.F} (hN : AuxNs3846 x) (hx : B.aux_sym_7508 x) (hy : B.aux_sym_10349 W y) (hN' : AuxNs3846 y) :
    AuxNs3846 (x ⊞₂ y) := fun p hp => by
  have e := (dist_eq_lem_29 hN hx (Or.inr rfl) hy (y' := p) <| by
    show AuxNs1285 W B.I (B.g⁻¹ • p); rw [hp]; exact of_finset_lem_331 hp _).2.1
  rw [aux_sym_3680, aux_eq_zero_lem_235, zero_add] at e
  exact e ▸ hN' p hp

theorem dist_eq_lem_41 {B : aux_sym_788} {𝒦 : Set W.M.F} (h_step_11735 : AuxNs5943 𝒦) (hN : ∀ x ∈ 𝒦, AuxNs3846 x ∧ B.aux_sym_7508 x)
    {x x' y y' : W.M.F} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : B.aux_sym_10349 W y) (hy' : B.aux_sym_10349 W y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
    aux_sym_6129 (x ⊞₂ y) (x' ⊞₂ y') = aux_sym_6129 x x' + aux_sym_6129 y y' ∧ (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') :=
  dist_eq_lem_35 h_step_11735 (aux_sym_788.aux_lem_32861 B).1 (fun u hu _ aux_sym_6589 => aux_sym_9868 (hN u hu).1 (hN u hu).2 aux_sym_6589)
    hx hx' hy hy'

theorem dist_eq_lem_155 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Indep Z Z') {x x' y y' : W.M.F} (hN : AuxNs3846 x)
    (hN' : AuxNs3846 x') (h_step_48616 : AuxNs3846 (x ⊞₂ x')) (hx : aux_sym_34 Z x) (hx' : aux_sym_34 Z x') (hy : aux_sym_34 Z' y)
    (hy' : aux_sym_34 Z' y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
    aux_sym_6129 (x ⊞₂ y) (x' ⊞₂ y') = aux_sym_6129 x x' + aux_sym_6129 y y' ∧
    (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  have aux_sym_10493 := nnreal_eq_lem_69 x x'
  have aux_sym_903 : aux_sym_34 Z (x ⊞₂ x') := (aux_lem_5172 Z).1.box _ hx _ hx'
  refine dist_eq_lem_35 ⟨aux_sym_10493.zero, aux_sym_10493.smul, aux_sym_10493.box⟩ (aux_lem_5172 Z').1 ?_
    ⟨1, 0, by rw [one_smul, aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_10020.aux_sym_4274]⟩
    ⟨0, 1, by rw [one_smul, aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_10020.aux_sym_3680]⟩ hy hy'
  rintro _ ⟨a, b, rfl⟩ u hu
  rw [aux_sym_10020.aux_sym_876]
  refine eq_zero_of_nnreal_lem_41 ?_ ?_ ?_ a b <;> rw [aux_sym_10020.aux_sym_876]
  exacts [aux_eq_zero_lem_338 h hN hx hu, aux_eq_zero_lem_338 h hN' hx' hu, (aux_eq_zero_lem_338 h h_step_48616 aux_sym_903 hu).le]

theorem aux_eq_lem_716 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Indep Z Z') {x y : W.M.F} (hN : AuxNs3846 x)
    (hx : aux_sym_34 Z x) (hy : aux_sym_34 Z' y) : aux_sym_10645 (x ⊞₂ y) = aux_sym_10645 y ∧ (AuxNs3846 y → AuxNs3846 (x ⊞₂ y)) := by
  have hip : ∀ p, aux_sym_6945 p → aux_sym_6129 (x ⊞₂ y) p = aux_sym_6129 y p := fun p hp => by
    have e := (dist_eq_lem_155 h hN (fun q _ => (aux_sym_10020.aux_eq_zero_lem_1076 q).le)
      (by rwa [aux_sym_10020.aux_sym_4274]) hx (aux_lem_5172 Z).1.zero hy (aux_sym_6945.aux_sym_35 hp Z')).2.1
    rwa [aux_sym_10020.aux_sym_3680, aux_sym_10020.aux_eq_zero_lem_235, zero_add] at e
  have hinv := aux_eq_lem_13789 (X := W.M.F) Set.univ
  exact ⟨aux_eq_lem_6754 (𝒦 := {p | aux_sym_6945 p}) (by simpa [aux_sym_6945] using hinv.1)
    (by simpa [aux_sym_6945] using hinv.2) hip, fun h_step_18367 p hp => (hip p hp).trans_le (h_step_18367 p hp)⟩

section
variable {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {σ : Type} {Γ : σ → Type}
  {Z : ∀ α, aux_sym_1797 → Γ α}
private noncomputable def listDef_18 (l : List σ) (u : σ → X) : X := (l.map u).foldr box 0

private theorem list_mem_lem_6 {K : Set X} (hK : AuxNs5943 K) {u : σ → X} :
    ∀ {l : List σ}, (∀ i ∈ l, u i ∈ K) → listDef_18 l u ∈ K
  | [], _ => hK.zero
  | a :: l, h => hK.box _ (h a (by simp)) _ (list_mem_lem_6 hK fun i hi => h i (by simp [hi]))

private theorem mem_of_list_lem_18 {u : σ → W.M.F} (hu : ∀ α, aux_sym_34 (Z α) (u α)) (l : List σ) :
    aux_sym_34 (fun ω (β : {β // β ∈ l}) => Z β ω) (listDef_18 l u) :=
  list_mem_lem_6 (aux_eq_lem_13789 _).1 fun β hβ =>
    aux_sym_34.mono (hu β) fun _ _ e => congrFun e ⟨β, hβ⟩

private theorem mem_of_list_lem_20 [Fintype σ] (h : AuxNs2970 Z) {a : σ} {l : List σ} (ha : a ∉ l) :
    Indep (Z a) (fun ω (β : {β // β ∈ l}) => Z β ω) := by
  classical
  obtain ⟨g, I, aux_sym_9193, dep⟩ := AuxNs2970.aux_lem_24768 h
  have key : Indep (aux_decl_574 g (Z a)) (aux_decl_574 g fun ω (β : {β // β ∈ l}) => Z β ω) :=
    of_finset_lem_76 (dep a) (I' := l.toFinset.biUnion I) (fun x y hxy => funext fun β =>
      dep β fun i hi => hxy i (Finset.mem_biUnion.2 ⟨β, List.mem_toFinset.2 β.2, hi⟩))
      ((Finset.disjoint_biUnion_right _ _ _).2 fun β hβ =>
        aux_sym_9193 fun e => ha (e ▸ List.mem_toFinset.1 hβ))
  simpa [aux_decl_574, Function.comp_def, Equiv.Perm.inv_def] using Indep.aux_decl_574 key g⁻¹

private theorem dist_sum_eq_lem [W.IsDense] [Fintype σ] (h : AuxNs2970 Z) {𝒦 : σ → Set W.M.F}
    (cone : ∀ α, AuxNs5943 (𝒦 α)) (hN : ∀ α, ∀ x ∈ 𝒦 α, AuxNs3846 x ∧ aux_sym_34 (Z α) x) {x x' : σ → W.M.F}
    (hx : ∀ α, x α ∈ 𝒦 α) (hx' : ∀ α, x' α ∈ 𝒦 α) :
    ∀ {l : List σ}, l.Nodup →
      AuxNs3846 (listDef_18 l x) ∧ AuxNs3846 (listDef_18 l x') ∧
      dist (listDef_18 l x) (listDef_18 l x') ^ 2 = (l.map fun α => dist (x α) (x' α) ^ 2).sum ∧
      aux_sym_6129 (listDef_18 l x) (listDef_18 l x') = (l.map fun α => aux_sym_6129 (x α) (x' α)).sum ∧
      box (listDef_18 l x) (listDef_18 l x') = listDef_18 l (fun α => box (x α) (x' α))
  | [], _ => by simp [listDef_18, aux_sym_4274, AuxNs3846, aux_eq_zero_lem_1076]
  | a :: l, hl => by
    obtain ⟨n, n', d, i, b⟩ := dist_sum_eq_lem h cone hN hx hx' (List.nodup_cons.1 hl).2
    have ind := mem_of_list_lem_20 h (List.nodup_cons.1 hl).1
    have f := mem_of_list_lem_18 (fun α => (hN α _ (hx α)).2) l
    have f' := mem_of_list_lem_18 (fun α => (hN α _ (hx' α)).2) l
    obtain ⟨⟨aux_sym_2268, ha⟩, ⟨na', ha'⟩⟩ := And.intro (hN a _ (hx a)) (hN a _ (hx' a))
    obtain ⟨d₂, i₂, b₂⟩ := dist_eq_lem_155 ind aux_sym_2268 na'
      (hN a _ ((cone a).box _ (hx a) _ (hx' a))).1 ha ha' f f'
    refine ⟨(aux_eq_lem_716 ind aux_sym_2268 ha f).2 n, (aux_eq_lem_716 ind na' ha' f').2 n',
      ?_, ?_, ?_⟩ <;> simp only [listDef_18, List.map_cons, List.foldr_cons, List.sum_cons] at * <;>
      simp only [d₂, d, i₂, i, b₂, b]

end

theorem dist_finset_eq_lem_9 {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, aux_sym_1797 → Γ α} {Z' : aux_sym_1797 → Δ}
    (h : AuxNs2970 Z)
    (h' : Indep (fun ω α => Z α ω) Z') {𝒦 : σ → Set W.M.F} (h_step_11735 : ∀ α, AuxNs5943 (𝒦 α))
    (hN : ∀ α, ∀ x ∈ 𝒦 α, AuxNs3846 x ∧ aux_sym_34 (Z α) x) {x x' : σ → W.M.F} (hx : ∀ α, x α ∈ 𝒦 α)
    (hx' : ∀ α, x' α ∈ 𝒦 α)
    {y y' : W.M.F} (hy : aux_sym_34 Z' y) (hy' : aux_sym_34 Z' y') :
    AuxNs3846 (aux_sym_4518 Finset.univ x) ∧
    dist (aux_sym_4518 Finset.univ x ⊞₂ y) (aux_sym_4518 Finset.univ x' ⊞₂ y') ^ 2 =
      ∑ α, dist (x α) (x' α) ^ 2 + dist y y' ^ 2 ∧
    aux_sym_6129 (aux_sym_4518 Finset.univ x ⊞₂ y) (aux_sym_4518 Finset.univ x' ⊞₂ y') = ∑ α, aux_sym_6129 (x α) (x' α) + aux_sym_6129 y y' ∧
    aux_sym_4518 Finset.univ x ⊞₂ aux_sym_4518 Finset.univ x' = aux_sym_4518 Finset.univ fun α => x α ⊞₂ x' α := by
  have hl := Finset.nodup_toList (Finset.univ : Finset σ)
  obtain ⟨n, n', d, i, b⟩ := dist_sum_eq_lem h h_step_11735 hN hx hx' hl
  have fix : ∀ u : σ → W.M.F, (∀ α, u α ∈ 𝒦 α) → aux_sym_34 (fun ω α => Z α ω) (aux_sym_4518 .univ u) :=
    fun u hu => aux_sym_34.mono (mem_of_list_lem_18 (fun α => (hN α _ (hu α)).2) _)
      fun _ _ e => funext fun β => congrFun e β
  have hb α : box (x α) (x' α) ∈ 𝒦 α := (h_step_11735 α).box _ (hx α) _ (hx' α)
  obtain ⟨d₂, i₂, -⟩ := dist_eq_lem_155 h' n n' (b ▸ (dist_sum_eq_lem h h_step_11735 hN hb hb hl).1)
    (fix x hx) (fix x' hx') hy hy'
  exact ⟨n, d₂.trans (by rw [d, Finset.sum_map_toList]),
    i₂.trans (by rw [i, Finset.sum_map_toList]), b⟩

section
variable {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {σ : Type}
private theorem list_eq_of_nnreal_lem (c : ℝ≥0) (u : σ → X) :
    ∀ l : List σ, c • listDef_18 l u = listDef_18 l (fun i => c • u i)
  | [] => aux_sym_10020.eq_zero_of_nnreal_lem c
  | _ :: l => (aux_sym_10020.aux_sym_7451 ..).trans (congrArg _ (list_eq_of_nnreal_lem c u l))

private theorem list_eq_lem_41 [DecidableEq σ] {u : σ → X} {a : σ} (hu : ∀ i, i ≠ a → u i = 0) :
    ∀ {l : List σ}, l.Nodup → listDef_18 l u = if a ∈ l then u a else 0
  | [], _ => rfl
  | b :: l, hl => by
    rw [listDef_18, List.map_cons, List.foldr_cons, ← listDef_18,
      list_eq_lem_41 hu (List.nodup_cons.1 hl).2]
    by_cases hb : a = b <;> simp_all [aux_sym_4274, aux_sym_7494 (0 : X), eq_comm]

end

theorem aux_mem_lem_1470 {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, aux_sym_1797 → Γ α} (h : AuxNs2970 Z)
    {x : σ → W.M.F} (hx : ∀ α, AuxNs3846 (x α) ∧ aux_sym_34 (Z α) (x α)) :
    ∃ 𝒦 : Set W.M.F, AuxNs938 𝒦 ∧ (∀ α, x α ∈ 𝒦) ∧ ∀ y ∈ 𝒦, AuxNs3846 y := by
  classical
  obtain ⟨l, hl, hσ⟩ : ∃ l : List σ, l.Nodup ∧ ∀ α, α ∈ l :=
    ⟨Finset.univ.toList, Finset.nodup_toList _, by simp⟩
  have P (c d : σ → ℝ≥0) := dist_sum_eq_lem h (𝒦 := fun α => {y | ∃ c : ℝ≥0, y = c • x α})
    (fun α => ⟨⟨0, (zero_smul' _).symm⟩, fun c _ ⟨d, e⟩ => ⟨c * d, e ▸ (mul_smul c d _).symm⟩,
      fun _ ⟨a, e⟩ _ ⟨b, e'⟩ => ⟨a + b, e ▸ e' ▸ aux_sym_2792 a b _⟩⟩)
    (fun α _ ⟨c, e⟩ => e ▸ ⟨fun p hp => (aux_sym_10020.aux_sym_1725 ..).trans_le
      (mul_nonpos_of_nonneg_of_nonpos c.2 ((hx α).1 p hp)), fun g hg => by
        rw [smul_comm, (hx α).2 g hg]⟩) (x := fun α => c α • x α) (x' := fun α => d α • x α)
    (fun α => ⟨c α, rfl⟩) (fun α => ⟨d α, rfl⟩) hl
  have aux_sym_903 (c d : σ → ℝ≥0) : box (listDef_18 l fun α => c α • x α) (listDef_18 l fun α => d α • x α) =
      listDef_18 l fun α => (c + d) α • x α := by
    simp only [(P c d).2.2.2.2, aux_sym_2792, Pi.add_apply]
  refine ⟨{y | ∃ c : σ → ℝ≥0, y = listDef_18 l fun α => c α • x α},
    ⟨⟨0, ((list_eq_of_nnreal_lem 0 x _).symm.trans (zero_smul' _)).symm⟩, ?_, ?_, ?_⟩, fun α => ?_, ?_⟩
  · exact fun a _ ⟨c, e⟩ => ⟨fun α => a * c α, e ▸ (list_eq_of_nnreal_lem a _ _).trans (by simp [mul_smul])⟩
  · exact fun _ ⟨c, e⟩ _ ⟨d, e'⟩ => ⟨c + d, e ▸ e' ▸ aux_sym_903 c d⟩
  · rintro _ ⟨c, rfl⟩ _ ⟨d, rfl⟩ _ ⟨e, rfl⟩
    rw [aux_sym_903, (P e (c + d)).2.2.2.1, (P e c).2.2.2.1, (P e d).2.2.2.1, ← List.sum_map_add]
    refine congrArg _ (List.map_congr_left fun α _ => ?_)
    simp only [Pi.add_apply, aux_sym_10020.aux_sym_1725, aux_sym_10020.eq_of_nnreal_lem_359, NNReal.coe_add]
    ring
  · refine ⟨fun β => if β = α then 1 else 0, ?_⟩
    rw [list_eq_lem_41 (a := α) (fun i hi => by simp [hi]) hl]
    simp [hσ]
  · exact fun _ ⟨c, e⟩ => e ▸ (P c c).1


private theorem aux_sym_3915 {a a' y : W.M.F} (h : aux_sym_6440.aux_sym_9799 a a') (hy : aux_sym_6129 a y = 0)
    (hy' : aux_sym_6129 a' y = 0) :
    aux_sym_6440.AuxNs5301 a a' y ∧ aux_sym_6129 a y = 0 ∧ aux_sym_6129 a' y = 0 :=
  ⟨(aux_sym_6440.aux_sym_9799.aux_sym_6701 h y).2 (by rw [aux_sym_10020.aux_sym_876 y a, aux_sym_10020.aux_sym_876 y a', hy, hy', add_zero]),
    hy, hy'⟩

theorem aux_eq_zero_lem_1848 {B : aux_sym_788} {a a' y : W.M.F} (h : aux_sym_6440.aux_sym_9799 a a') (ha : AuxNs3846 a ∧ B.aux_sym_7508 a)
    (ha' : AuxNs3846 a' ∧ B.aux_sym_7508 a') (hy : B.aux_sym_10349 W y) : aux_sym_6440.AuxNs5301 a a' y ∧ aux_sym_6129 a y = 0 ∧ aux_sym_6129 a' y = 0 :=
  aux_sym_3915 h (aux_sym_9868 ha.1 ha.2 hy) (aux_sym_9868 ha'.1 ha'.2 hy)

theorem aux_eq_zero_lem_277 {a a' p : W.M.F} (h : aux_sym_6440.aux_sym_9799 a a') (ha : AuxNs3846 a ∧ auxDef_10762 a) (ha' : AuxNs3846 a' ∧ auxDef_10762 a')
    (hp : aux_sym_6945 p) : aux_sym_6440.AuxNs5301 a a' p ∧ aux_sym_6129 a p = 0 ∧ aux_sym_6129 a' p = 0 :=
  aux_sym_3915 h (AuxNs3846.aux_sym_6021 ha.1 ha.2 hp) (AuxNs3846.aux_sym_6021 ha'.1 ha'.2 hp)

private theorem of_nnreal_lem_61 [W.IsDense] {a a' x : W.M.F} (h : aux_sym_6440.aux_sym_9799 a a') (ha : AuxNs3846 a ∧ auxDef_10762 a)
    (ha' : AuxNs3846 a' ∧ auxDef_10762 a') (hx : AuxNs3846 x) (hk : aux_sym_6440.AuxNs5301 a a' x) (c : ℝ≥0) :
    AuxNs3846 (x ⊞₂ c • a) := fun p hp => by
  obtain ⟨aux_sym_4428, hap, -⟩ := aux_eq_zero_lem_277 h ha ha' hp
  rw [aux_sym_10020.aux_sym_876, eq_of_nnreal_lem_398 h hk aux_sym_4428 c, aux_sym_10020.aux_sym_876 p x, aux_sym_10020.aux_sym_876 p a, hap, mul_zero,
    add_zero]
  exact hx p hp

theorem of_nnreal_lem_262 {a a' x : W.M.F} (h : aux_sym_6440.aux_sym_9799 a a') (ha : AuxNs3846 a ∧ auxDef_10762 a)
    (ha' : AuxNs3846 a' ∧ auxDef_10762 a')
    (hx : AuxNs3846 x) (hk : aux_sym_6440.AuxNs5301 a a' x) (c : ℝ≥0) : AuxNs3846 (x ⊞₂ c • a) ∧ AuxNs3846 (x ⊞₂ c • a') :=
  ⟨of_nnreal_lem_61 h ha ha' hx hk c, of_nnreal_lem_61 (aux_sym_6440.aux_sym_9799.symm h) ha' ha hx hk.symm c⟩

theorem aux_sym_158 {B : aux_sym_788} {x aux_sym_10735 : W.M.F} (hx : AuxNs3846 x ∧ B.aux_sym_7508 x) (hxc : AuxNs3846 aux_sym_10735 ∧ B.aux_sym_7508 aux_sym_10735)
    (h : x ⊞₂ aux_sym_10735 = B.top W) :
    aux_sym_6440.aux_sym_9799 x (aux_sym_10735 ⊞₂ B.aux_sym_191 W) ∧ AuxNs3846 (aux_sym_10735 ⊞₂ B.aux_sym_191 W) ∧ B.aux_sym_7508 (aux_sym_10735 ⊞₂ B.aux_sym_191 W) ∧
    ∀ u, B.aux_sym_7508 u → (aux_sym_6440.AuxNs5301 x (aux_sym_10735 ⊞₂ B.aux_sym_191 W) u ↔ aux_sym_6129 u (B.top W) ≤ aux_sym_6129 u x + aux_sym_6129 u aux_sym_10735) := by
  have h_step_19063 := (aux_sym_788.aux_sym_2786 (W := W) B).symm
  have aux_sym_5653 := (aux_sym_788.aux_lem_21342 hxc.2).symm
  have aux_sym_2786 : aux_sym_6440.aux_sym_9799 x (box aux_sym_10735 (aux_sym_788.aux_sym_191 W B)) := by
    unfold aux_sym_6440.aux_sym_9799
    rw [← aux_sym_6440.aux_sym_9799.aux_eq_lem_3409 h_step_19063 (aux_sym_788.aux_lem_21342 hx.2).symm aux_sym_5653, h]
    exact aux_sym_788.aux_sym_2786 B
  have h_step_10593 := (aux_sym_788.aux_lem_7423 (W := W) B).2
  refine ⟨aux_sym_2786, fun p hp => ?_, (aux_sym_6925 (X := W.M.F) B).1.box _ hxc.2 _ h_step_10593,
    fun u hu => ?_⟩
  · have hoff : aux_sym_788.aux_sym_10349 W B p := aux_sym_34.aux_sym_90 (aux_sym_6945.aux_sym_35 hp fun _ => ())
      ⟨⟨∅, fun _ _ _ => rfl⟩, fun _ _ _ => rfl⟩
    rw [aux_sym_876, aux_sym_6440.aux_sym_9799.aux_lem_27896 h_step_19063 aux_sym_5653 (aux_sym_788.aux_lem_1993 hoff).symm, aux_sym_876 p, aux_sym_876 p]
    linarith [aux_sym_9868 hxc.1 hxc.2 hoff, aux_sym_9868 (aux_sym_788.aux_sym_3123 B).2 h_step_10593 hoff]
  · have e := (aux_sym_6440.aux_sym_9799.aux_sym_6701 (aux_sym_788.aux_sym_2786 B) u).1 (aux_sym_788.aux_lem_21342 hu)
    have le := aux_sym_6440.aux_sym_9799.aux_le_lem_6218 aux_sym_2786 u
    rw [aux_sym_6440.aux_sym_9799.aux_sym_6701 aux_sym_2786]
    rw [aux_sym_6440.aux_sym_9799.aux_lem_27896 h_step_19063 aux_sym_5653 (aux_sym_788.aux_lem_21342 hu).symm] at le ⊢
    constructor <;> intro h <;> linarith


theorem aux_lem_25551 (h : AuxNs2568 aux_sym_1917.AuxNs392 W.F) {x : W.M.F} (hx : x.aux_sym_181 = 0) : AuxNs3846 x := by
  intro p hp
  have dense : ∀ S : W.M.Sub Unit, ∀ ε > 0, ∃ S', W.AuxNs457 S' ∧ AuxStruct315.aux_decl_247 S S' < ε := fun S =>
    (by rw [AuxStruct53.IsDense.dense]; trivial : S ∈ W.M.aux_sym_995 W.aux_decl_72 Unit)
  have e : p.aux_sym_2728.aux_sym_366 p.aux_sym_181 = p := by
    simp only [aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_eq_lem_752, neg_add_cancel, aux_sym_6440.aux_eq_lem_6083]
  rw [← e, aux_sym_6440.aux_eq_lem_12527, W.aux_eq_zero_lem_467 h dense p fun g => hp g, aux_eq_zero_lem_235, hx,
    mul_zero, add_zero]


end aux_sym_4249.aux_sym_1256
