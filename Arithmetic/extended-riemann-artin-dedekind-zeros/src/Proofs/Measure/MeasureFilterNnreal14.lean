module

public import Proofs.Measure.MeasureFilterDist28

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_1256

open aux_sym_10020 AuxNs355

namespace aux_sym_7945

section Flat

variable {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {σ τ : Type} {s t : Finset σ}
  {u v : σ → X}

def AuxNs3828 (s : Finset σ) (u : σ → X) : Prop := ∃ 𝒦 : Set X, AuxNs938 𝒦 ∧ ∀ i ∈ s, u i ∈ 𝒦

theorem aux_sym_8059 (u : σ → X) : aux_sym_4518 ∅ u = 0 := by
  simp [aux_sym_4518]

theorem aux_eq_lem_1467 (a : σ) (u : σ → X) : aux_sym_4518 {a} u = u a := by
  simp [aux_sym_4518, aux_sym_4274]

theorem aux_eq_lem_11186 (h : ∀ i ∈ s, u i = v i) : aux_sym_4518 s u = aux_sym_4518 s v := by
  exact congrArg (List.foldr box 0) (List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi))

theorem AuxNs3828.mono (h : AuxNs3828 s u) (ht : t ⊆ s) : AuxNs3828 t u := by
  obtain ⟨K, hK, hu⟩ := h; exact ⟨K, hK, fun i hi => hu i (ht hi)⟩

theorem AuxNs3828.aux_lem_218 [DecidableEq σ] {a : σ} (h : AuxNs3828 (insert a s) u) (ha : a ∉ s) :
    aux_sym_4518 (insert a s) u = u a ⊞₂ aux_sym_4518 s u := by
  obtain ⟨_, hK, hu⟩ := h; exact eq_of_finset_lem_289 hK ha hu

theorem AuxNs3828.erase [DecidableEq σ] {a : σ} (h : AuxNs3828 s u) (ha : a ∈ s) :
    aux_sym_4518 s u = u a ⊞₂ aux_sym_4518 (s.erase a) u := by
  have hs := Finset.insert_erase ha
  rw [← AuxNs3828.aux_lem_218 (hs.symm ▸ h) (Finset.notMem_erase a s), hs]

theorem AuxNs3828.aux_eq_lem_7357 [DecidableEq σ] {a b : σ} (h : AuxNs3828 s u) (ha : a ∈ s) (hb : b ∈ s)
    (hab : a ≠ b) : aux_sym_4518 s u = (u a ⊞₂ u b) ⊞₂ aux_sym_4518 ((s.erase a).erase b) u := by
  rw [h.erase ha, (h.mono (s.erase_subset a)).erase (Finset.mem_erase.2 ⟨hab.symm, hb⟩)]
  obtain ⟨K, hK, hu⟩ := h
  exact (hK.aux_lem_58 (hu a ha) (hu b hb) (AuxNs5943.aux_sym_4518 ⟨hK.zero, hK.smul, hK.box⟩ fun i hi =>
    hu i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)))).symm

theorem AuxNs3828.map {s : Finset τ} (e : τ ↪ σ) (h : AuxNs3828 (s.map e) u) :
    aux_sym_4518 (s.map e) u = aux_sym_4518 s (u ∘ e) := by
  classical
  obtain ⟨K, hK, hu⟩ := h
  induction s using Finset.induction_on with
  | empty => simp [aux_sym_4518]
  | insert a s ha ih =>
    simp only [Finset.map_insert, Finset.mem_insert, forall_eq_or_imp] at hu ⊢
    rw [eq_of_finset_lem_289 hK (by simpa using ha) (by simpa using hu), ih hu.2,
      eq_of_finset_lem_289 hK ha (by simpa using hu)]; rfl

theorem AuxNs3828.coe (h : AuxNs3828 s u) : aux_sym_4518 s u = aux_sym_4518 Finset.univ fun i : s => u i := by
  have e : (Finset.univ : Finset s).map (.subtype (· ∈ s)) = s := by ext; simp
  have := AuxNs3828.map (.subtype (· ∈ s)) (s := Finset.univ) (u := u) (by rwa [e])
  rwa [e] at this

theorem aux_eq_lem_3505 [DecidableEq σ] {a : σ} (ha : a ∈ s) (y : X) :
    aux_sym_4518 s (fun i => if i = a then y else 0) = y := by
  suffices ∀ l : List σ, l.Nodup →
      (l.map fun i => if i = a then y else 0).foldr (· ⊞₂ ·) 0 = if a ∈ l then y else 0 by
    simp [aux_sym_4518, this _ s.nodup_toList, ha]
  intro l hl
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.foldr_cons, ih (List.nodup_cons.mp hl).2]
    by_cases hi : i = a <;> simp_all [aux_sym_4274, aux_sym_3680, eq_comm]

end Flat

variable {K : Type} [Field K] {W : AuxStruct53 K} {σ Γ : Type} {Z : σ → aux_sym_1797 → Γ} {s : Finset σ}
  {x x' : σ → W.M.F}

theorem aux_sym_610 : AuxNs3846 (0 : W.M.F) := fun p _ => by rw [aux_eq_zero_lem_1076]

structure AuxNs2000 (E : aux_sym_1797 → Γ) (x x' : W.M.F) : Prop where
  aux_sym_3123 : AuxNs3846 x
  aux_sym_4151 : AuxNs3846 x'
  box : AuxNs3846 (x ⊞₂ x')
  fix : aux_sym_34 E x
  fix' : aux_sym_34 E x'

theorem AuxNs2000.symm {E : aux_sym_1797 → Γ} {x x' : W.M.F} (h : AuxNs2000 E x x') : AuxNs2000 E x' x :=
  ⟨h.aux_sym_4151, h.aux_sym_3123, aux_sym_7494 x x' ▸ h.box, h.fix', h.fix⟩

theorem aux_lem_32744 {E : aux_sym_1797 → Γ} {x : W.M.F} (h : AuxNs3846 x) (hx : aux_sym_34 E x) : AuxNs2000 E x 0 :=
  ⟨h, aux_sym_610, by rwa [aux_sym_4274], hx, fun g _ => aux_sym_9332 g⟩

theorem aux_lem_29144 {E : aux_sym_1797 → Γ} {x : W.M.F} (h : AuxNs3846 x) (hx : aux_sym_34 E x) : AuxNs2000 E x x := by
  refine ⟨h, h, fun p hp => ?_, hx, hx⟩
  rw [← one_smul NNReal x, aux_sym_2792, one_add_one_eq_two, aux_sym_1725]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (h p hp)

variable [W.IsDense]

theorem aux_lem_18019 (aux_sym_5944 : AuxNs2970 fun i : s => Z i)
    (hx : ∀ i ∈ s, AuxNs3846 (x i) ∧ aux_sym_34 (Z i) (x i)) : AuxNs3828 s x := by
  obtain ⟨C, hC, hmem, -⟩ := aux_mem_lem_1470 aux_sym_5944 (x := fun i : s => x i) fun i => hx i i.2
  exact ⟨C, hC, fun i hi => hmem ⟨i, hi⟩⟩

private theorem of_finset_lem_57 [DecidableEq σ] {Z : σ → aux_sym_1797 → Γ} {s t : Finset σ} {a : σ}
    (aux_sym_5944 : AuxNs2970 fun i : s => Z i) (aux_sym_1270 : t ⊆ s) (ha : a ∈ s) (hat : a ∉ t) :
    Indep (Z a) (fun ω (i : t) => Z i ω) := by
  obtain ⟨g, I, hI, h_step_32633⟩ := aux_sym_5944.aux_lem_24768
  have e : ∀ {Δ : Type} (Y : aux_sym_1797 → Δ), aux_decl_574 g⁻¹ (aux_decl_574 g Y) = Y := fun Y => by
    simpa using aux_sym_1069.aux_eq_lem_2021 g⁻¹ Y
  have h := (of_finset_lem_76 (h_step_32633 ⟨a, ha⟩) (Z' := aux_decl_574 g fun ω (i : t) => Z i ω)
    (I' := t.attach.biUnion fun i => I ⟨i, aux_sym_1270 i.2⟩) (fun x y hxy => funext fun i =>
      h_step_32633 ⟨i, aux_sym_1270 i.2⟩ fun n hn => hxy n (by
        simp only [Finset.coe_biUnion, Set.mem_iUnion]; exact ⟨i, by simp, hn⟩))
    ((Finset.disjoint_biUnion_right _ _ _).2 fun i _ => hI fun h => hat (by
      have := congrArg Subtype.val h; simp only at this; exact this ▸ i.2))).aux_decl_574 g⁻¹
  rwa [e, e] at h

omit [W.IsDense] in
private theorem aux_lem_6628 {t : Finset σ} {x : σ → W.M.F} (hx : ∀ i ∈ t, aux_sym_34 (Z i) (x i)) :
    aux_sym_34 (fun ω (i : t) => Z i ω) (aux_sym_4518 t x) := fun g hg => by
  rw [eq_of_finset_lem_52]
  exact aux_eq_lem_11186 fun i hi => hx i hi g (funext fun ω => congrFun (congrFun hg ω) ⟨i, hi⟩)

theorem sum_eq_lem_318 (aux_sym_5944 : AuxNs2970 fun i : s => Z i) (hx : ∀ i ∈ s, AuxNs2000 (Z i) (x i) (x' i)) :
    AuxNs3846 (aux_sym_4518 s x) ∧ aux_sym_6129 (aux_sym_4518 s x) (aux_sym_4518 s x') = ∑ i ∈ s, aux_sym_6129 (x i) (x' i) ∧
      aux_sym_4518 s x ⊞₂ aux_sym_4518 s x' = aux_sym_4518 s fun i => x i ⊞₂ x' i := by
  classical
  have F := fun (y : σ → W.M.F) (hy : ∀ i ∈ s, AuxNs3846 (y i) ∧ aux_sym_34 (Z i) (y i)) =>
    aux_lem_18019 aux_sym_5944 hy
  have F₁ := F x fun i hi => ⟨(hx i hi).aux_sym_3123, (hx i hi).fix⟩
  have F₂ := F x' fun i hi => ⟨(hx i hi).aux_sym_4151, (hx i hi).fix'⟩
  have F₃ := F (fun i => x i ⊞₂ x' i) fun i hi => ⟨(hx i hi).box, fun g hg => by
    rw [aux_sym_5795, (hx i hi).fix g hg, (hx i hi).fix' g hg]⟩
  suffices h : ∀ t ⊆ s, AuxNs3846 (aux_sym_4518 t x) ∧ aux_sym_6129 (aux_sym_4518 t x) (aux_sym_4518 t x') = ∑ i ∈ t, aux_sym_6129 (x i) (x' i) ∧
      aux_sym_4518 t x ⊞₂ aux_sym_4518 t x' = aux_sym_4518 t fun i => x i ⊞₂ x' i from h s subset_rfl
  intro t
  induction t using Finset.induction_on with
  | empty => simpa [aux_sym_8059, aux_eq_zero_lem_235, aux_sym_4274] using aux_sym_610 (W := W)
  | insert a t hat ih =>
    intro hsub
    have aux_sym_1270 := (Finset.subset_insert a t).trans hsub
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hx a (hsub (Finset.mem_insert_self a t))
    obtain ⟨aux_sym_7472, hip, aux_sym_903⟩ := ih aux_sym_1270
    have hind := of_finset_lem_57 aux_sym_5944 aux_sym_1270 (hsub (Finset.mem_insert_self a t)) hat
    have hfix := aux_lem_6628 (Z := Z) fun i hi => (hx i (aux_sym_1270 hi)).fix
    obtain ⟨-, h_step_48806, h_step_7184⟩ := dist_eq_lem_155 hind h₁ h₂ h₃ h₄ h₅ hfix
      (aux_lem_6628 (Z := Z) fun i hi => (hx i (aux_sym_1270 hi)).fix')
    rw [(F₁.mono hsub).aux_lem_218 hat, (F₂.mono hsub).aux_lem_218 hat, (F₃.mono hsub).aux_lem_218 hat,
      Finset.sum_insert hat, h_step_48806, h_step_7184, hip, aux_sym_903]
    exact ⟨(aux_eq_lem_716 hind h₁ h₄ hfix).2 aux_sym_7472, rfl, rfl⟩

theorem aux_eq_lem_13131 [DecidableEq σ] (aux_sym_5944 : AuxNs2970 fun i : s => Z i)
    (hx : ∀ i ∈ s, AuxNs3846 (x i) ∧ aux_sym_34 (Z i) (x i)) {a : σ} (ha : a ∈ s) {y : W.M.F}
    (hy : AuxNs2000 (Z a) (x a) y) : aux_sym_6129 (aux_sym_4518 s x) y = aux_sym_6129 (x a) y ∧
      aux_sym_4518 s x ⊞₂ y = aux_sym_4518 s fun i => if i = a then x a ⊞₂ y else x i := by
  obtain ⟨-, hip, aux_sym_903⟩ := sum_eq_lem_318 aux_sym_5944 (x' := fun i => if i = a then y else 0) fun i hi => by
    by_cases h : i = a
    · subst h; simpa using hy
    · simpa [h] using aux_lem_32744 (E := Z i) (hx i hi).1 (hx i hi).2
  rw [aux_eq_lem_3505 ha y] at hip aux_sym_903
  refine ⟨hip.trans ?_, aux_sym_903.trans ?_⟩
  · simp [apply_ite, aux_eq_zero_lem_235, ha]
  · congr 1
    funext i
    by_cases h : i = a <;> simp [h, aux_sym_4274]

end aux_sym_7945

end aux_sym_4249.aux_sym_1256
