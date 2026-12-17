module

public import Proofs.Measure.MeasureFilterDist10

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
namespace aux_sym_7945

section Flat
variable {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {σ τ : Type} {s t : Finset σ} {u v : σ → X}

def AuxNs3828 (s : Finset σ) (u : σ → X) : Prop := ∃ 𝒦 : Set X, AuxNs938 𝒦 ∧ ∀ i ∈ s, u i ∈ 𝒦

theorem aux_sym_8059 (u : σ → X) : aux_sym_4518 ∅ u = 0 := by simp [aux_sym_4518]
theorem aux_eq_lem_1467 (a : σ) (u : σ → X) : aux_sym_4518 {a} u = u a := by simp [aux_sym_4518]
theorem aux_eq_lem_11186 (h : ∀ i ∈ s, u i = v i) : aux_sym_4518 s u = aux_sym_4518 s v := by
  rw [aux_sym_4518, aux_sym_4518, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
theorem AuxNs3828.mono (h : AuxNs3828 s u) (ht : t ⊆ s) : AuxNs3828 t u := h.imp fun _ h => ⟨h.1, fun i hi => h.2 i (ht hi)⟩
theorem AuxNs3828.aux_lem_218 [DecidableEq σ] {a : σ} (h : AuxNs3828 (insert a s) u) (ha : a ∉ s) :
    aux_sym_4518 (insert a s) u = u a ⊞₂ aux_sym_4518 s u := h.elim fun _ h => eq_of_finset_lem_289 h.1 ha h.2
theorem AuxNs3828.erase [DecidableEq σ] {a : σ} (h : AuxNs3828 s u) (ha : a ∈ s) :
    aux_sym_4518 s u = u a ⊞₂ aux_sym_4518 (s.erase a) u := by
  rw [← AuxNs3828.aux_lem_218 (by rwa [Finset.insert_erase ha]) (Finset.notMem_erase a s), Finset.insert_erase ha]
theorem AuxNs3828.aux_eq_lem_7357 [DecidableEq σ] {a b : σ} (h : AuxNs3828 s u) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    aux_sym_4518 s u = (u a ⊞₂ u b) ⊞₂ aux_sym_4518 ((s.erase a).erase b) u := by
  rw [h.erase ha, (h.mono (Finset.erase_subset a s)).erase (Finset.mem_erase.2 ⟨hab.symm, hb⟩)]
  obtain ⟨𝒦, flat, mem⟩ := h
  exact (flat.aux_lem_58 (mem a ha) (mem b hb) (AuxNs5943.aux_sym_4518 ⟨flat.zero, flat.smul, flat.box⟩ fun i hi =>
    mem i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)))).symm
theorem AuxNs3828.map {s : Finset τ} (e : τ ↪ σ) (h : AuxNs3828 (s.map e) u) : aux_sym_4518 (s.map e) u = aux_sym_4518 s (u ∘ e) := by
  classical
  obtain ⟨𝒦, flat, mem⟩ := h
  induction s using Finset.induction_on with
  | empty => rw [Finset.map_empty, aux_sym_8059, aux_sym_8059]
  | insert a s ha ih =>
    rw [Finset.map_insert] at mem ⊢
    rw [eq_of_finset_lem_289 flat (by simpa using ha) mem, ih fun i hi => mem i (Finset.mem_insert_of_mem hi),
      eq_of_finset_lem_289 (u := u ∘ e) flat ha fun i hi => mem (e i) (by simpa using hi), Function.comp_apply]
theorem AuxNs3828.coe (h : AuxNs3828 s u) : aux_sym_4518 s u = aux_sym_4518 Finset.univ fun i : s => u i := by
  have e : (Finset.univ : Finset s).map (Function.Embedding.subtype _) = s := Finset.attach_map_val
  conv_lhs => rw [← e]
  exact AuxNs3828.map _ (e.symm ▸ h)
theorem aux_eq_lem_3505 [DecidableEq σ] {a : σ} (ha : a ∈ s) (y : X) : aux_sym_4518 s (fun i => if i = a then y else 0) = y := by
  have zero : ∀ l : List σ, a ∉ l → (l.map fun i => if i = a then y else 0).foldr (· ⊞₂ ·) 0 = 0 := fun l hl => by
    induction l with
    | nil => rfl
    | cons b l ih =>
      rw [List.map_cons, List.foldr_cons, ite_eq_right fun e : b = a => hl (e ▸ List.mem_cons_self), aux_sym_3680,
        ih fun h => hl (List.mem_cons_of_mem b h)]
  have one : ∀ l : List σ, l.Nodup → a ∈ l → (l.map fun i => if i = a then y else 0).foldr (· ⊞₂ ·) 0 = y := by
    intro l hl ha
    induction l with
    | nil => simp at ha
    | cons b l ih =>
      obtain ⟨hb, hl⟩ := List.nodup_cons.1 hl
      rcases eq_or_ne b a with rfl | aux_sym_8036
      · rw [List.map_cons, List.foldr_cons, zero l hb, aux_sym_4274, ite_eq_left rfl]
      · rw [List.map_cons, List.foldr_cons, ite_eq_right aux_sym_8036, aux_sym_3680, ih hl (by simpa [aux_sym_8036.symm] using ha)]
  exact one _ s.nodup_toList (Finset.mem_toList.2 ha)
end Flat

variable {K : Type} [Field K] {W : AuxStruct53 K} {σ Γ : Type} {Z : σ → aux_sym_1797 → Γ} {s : Finset σ} {x x' : σ → W.M.F}

theorem aux_sym_610 : AuxNs3846 (0 : W.M.F) := fun p _ => (aux_eq_zero_lem_1076 p).le
structure AuxNs2000 (E : aux_sym_1797 → Γ) (x x' : W.M.F) : Prop where
  aux_sym_3123 : AuxNs3846 x
  aux_sym_4151 : AuxNs3846 x'
  box : AuxNs3846 (x ⊞₂ x')
  fix : aux_sym_34 E x
  fix' : aux_sym_34 E x'
theorem AuxNs2000.symm {E : aux_sym_1797 → Γ} {x x' : W.M.F} (h : AuxNs2000 E x x') : AuxNs2000 E x' x :=
  ⟨h.aux_sym_4151, h.aux_sym_3123, aux_sym_7494 x x' ▸ h.box, h.fix', h.fix⟩
theorem aux_lem_32744 {E : aux_sym_1797 → Γ} {x : W.M.F} (h : AuxNs3846 x) (hx : aux_sym_34 E x) : AuxNs2000 E x 0 :=
  ⟨h, aux_sym_610, by rwa [aux_sym_4274], hx, (aux_lem_5172 E).1.zero⟩
theorem aux_lem_29144 {E : aux_sym_1797 → Γ} {x : W.M.F} (h : AuxNs3846 x) (hx : aux_sym_34 E x) : AuxNs2000 E x x :=
  ⟨h, h, by simpa [← aux_sym_2792] using h.smul (1 + 1), hx, hx⟩

variable [W.IsDense]
theorem aux_lem_18019 (aux_sym_5944 : AuxNs2970 fun i : s => Z i) (hx : ∀ i ∈ s, AuxNs3846 (x i) ∧ aux_sym_34 (Z i) (x i)) : AuxNs3828 s x :=
  let ⟨𝒦, flat, mem, _⟩ := aux_mem_lem_1470 aux_sym_5944 (x := fun i : s => x i) fun i => hx i i.2
  ⟨𝒦, flat, fun i hi => mem ⟨i, hi⟩⟩

theorem sum_eq_lem_318 (aux_sym_5944 : AuxNs2970 fun i : s => Z i) (hx : ∀ i ∈ s, AuxNs2000 (Z i) (x i) (x' i)) :
    AuxNs3846 (aux_sym_4518 s x) ∧ aux_sym_6129 (aux_sym_4518 s x) (aux_sym_4518 s x') = ∑ i ∈ s, aux_sym_6129 (x i) (x' i) ∧
      aux_sym_4518 s x ⊞₂ aux_sym_4518 s x' = aux_sym_4518 s fun i => x i ⊞₂ x' i := by
  have loc : Loc fun ω (i : s) => Z i ω := Loc.aux_decl_151 aux_sym_5944.1
  obtain ⟨E, -, ind⟩ := aux_lem_9289 Unit loc
  have flat := fun i : s => nnreal_eq_lem_69 (x i) (x' i)
  have mem : ∀ i : s, ∀ y ∈ {y | ∃ a b : ℝ≥0, y = a • x i ⊞₂ b • x' i}, AuxNs3846 y ∧ aux_sym_34 (Z i) y := by
    rintro i _ ⟨a, b, rfl⟩
    obtain ⟨n, n', n'', f, f'⟩ := hx i i.2
    exact ⟨aux_lem_1820 n n' n'' (fun p hp => ⟨n.aux_sym_6021 (f.aux_sym_6757 (aux_sym_5944.1 i)) hp, n'.aux_sym_6021 (f'.aux_sym_6757 (aux_sym_5944.1 i)) hp⟩) a b,
      (aux_lem_5172 _).1.box _ ((aux_lem_5172 _).1.smul a _ f) _ ((aux_lem_5172 _).1.smul b _ f')⟩
  obtain ⟨h₁, -, h₂, h₃⟩ := dist_finset_eq_lem_9 aux_sym_5944 ind.symm (fun i => ⟨(flat i).zero, (flat i).smul, (flat i).box⟩) mem
    (x := fun i => x i) (x' := fun i => x' i) (fun i => ⟨1, 0, by simp⟩) (fun i => ⟨0, 1, by simp⟩)
    (aux_lem_5172 E).1.zero (aux_lem_5172 E).1.zero
  rw [(aux_lem_18019 aux_sym_5944 fun i hi => ⟨(hx i hi).aux_sym_3123, (hx i hi).fix⟩).coe,
    (aux_lem_18019 aux_sym_5944 fun i hi => ⟨(hx i hi).aux_sym_4151, (hx i hi).fix'⟩).coe,
    (aux_lem_18019 aux_sym_5944 (x := fun i => x i ⊞₂ x' i) fun i hi =>
      ⟨(hx i hi).box, (aux_lem_5172 _).1.box _ (hx i hi).fix _ (hx i hi).fix'⟩).coe, ← Finset.sum_coe_sort]
  exact ⟨h₁, by simpa using h₂, h₃⟩

theorem aux_eq_lem_13131 [DecidableEq σ] (aux_sym_5944 : AuxNs2970 fun i : s => Z i) (hx : ∀ i ∈ s, AuxNs3846 (x i) ∧ aux_sym_34 (Z i) (x i))
    {a : σ} (ha : a ∈ s) {y : W.M.F} (hy : AuxNs2000 (Z a) (x a) y) : aux_sym_6129 (aux_sym_4518 s x) y = aux_sym_6129 (x a) y ∧
      aux_sym_4518 s x ⊞₂ y = aux_sym_4518 s fun i => if i = a then x a ⊞₂ y else x i := by
  obtain ⟨-, h₁, h₂⟩ := sum_eq_lem_318 aux_sym_5944 (x := x) (x' := fun i => if i = a then y else 0) fun i hi => by
    split_ifs with e
    exacts [e ▸ hy, aux_lem_32744 (hx i hi).1 (hx i hi).2]
  rw [aux_eq_lem_3505 ha] at h₁ h₂
  refine ⟨h₁.trans ?_, h₂.trans (aux_eq_lem_11186 fun i _ => ?_)⟩
  · rw [Finset.sum_eq_single_of_mem a ha fun i _ hi => by rw [ite_eq_right hi, aux_eq_zero_lem_235], ite_eq_left rfl]
  · split_ifs with e
    exacts [by rw [e], aux_sym_4274 _]

end aux_sym_7945
end aux_sym_4249.aux_sym_1256
