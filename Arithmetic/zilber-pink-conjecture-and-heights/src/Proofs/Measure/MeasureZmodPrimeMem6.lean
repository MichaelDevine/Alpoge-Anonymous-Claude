module
public import Proofs.Measure.MeasurableMeasureIntegral124
public import Proofs.Finset.NnrealFinsetSum9
public import Proofs.Measure.MeasureFilterDistEq13

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone.Order
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_1256.AuxNs2796

section Flat
variable {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {𝒦 : Set X}

theorem mem_of_finset_lem_69 (h : AuxNs938 𝒦) {σ : Type} {s : Finset σ} {u : σ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    aux_sym_4518 s u ∈ 𝒦 := by
  have key : ∀ l : List σ, (∀ i ∈ l, u i ∈ 𝒦) → (l.map u).foldr (· ⊞₂ ·) 0 ∈ 𝒦 := by
    intro l
    induction l with
    | nil => intro _; exact h.zero
    | cons x l ih =>
      intro hl
      exact h.box _ (hl x (List.mem_cons_self ..)) _ (ih fun i hi => hl i (List.mem_cons_of_mem _ hi))
  exact key s.toList fun i hi => hu i (Finset.mem_toList.1 hi)

theorem finset_eq_lem_29 (h : AuxNs938 𝒦) {g : ℕ → X} (n : ℕ) (hg : ∀ i, i ≤ n → g i ∈ 𝒦) :
    aux_sym_4518 (Finset.range (n + 1)) g = g 0 ⊞₂ aux_sym_4518 (Finset.range n) fun m => g (m + 1) := by
  induction n with
  | zero => simp [aux_sym_4518]
  | succ n ih =>
    have hB : aux_sym_4518 (Finset.range n) (fun m => g (m + 1)) ∈ 𝒦 :=
      mem_of_finset_lem_69 h fun i hi => hg _ (by simp at hi; omega)
    have h0 := hg 0 (by omega)
    have hn := hg (n + 1) le_rfl
    rw [Finset.range_add_one, eq_of_finset_lem_289 h (by simp) fun i hi => hg i (by simp at hi; omega),
      ih fun i hi => hg i (by omega), Finset.range_add_one,
      eq_of_finset_lem_289 h (by simp) fun i hi => hg _ (by simp at hi; omega), ← h.aux_lem_58 hn h0 hB, aux_sym_7494 (g (n + 1)) (g 0),
      h.aux_lem_58 h0 hn hB]

theorem eq_of_finset_lem_368 (h : AuxNs938 𝒦) {ι κ : Type} [DecidableEq ι] (s : Finset ι) (t : Finset κ)
    {f : ι → κ → X} (hf : ∀ i ∈ s, ∀ j ∈ t, f i j ∈ 𝒦) :
    (aux_sym_4518 s fun i => aux_sym_4518 t (f i)) = aux_sym_4518 t fun j => aux_sym_4518 s fun i => f i j := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [aux_sym_4518, Finset.toList_empty, List.map_nil, List.foldr_nil]
    exact (AuxNs2796.eq_zero_of_finset_lem_6 fun _ _ => rfl).symm
  | insert a s ha ih =>
    have hf' : ∀ i ∈ s, ∀ j ∈ t, f i j ∈ 𝒦 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have ha' := hf a (Finset.mem_insert_self a s)
    rw [eq_of_finset_lem_289 h ha fun i hi => mem_of_finset_lem_69 h fun j hj => hf i hi j hj, ih hf',
      AuxNs2796.aux_sym_8544 h ha' fun j hj => mem_of_finset_lem_69 h fun i hi => hf' i hi j hj]
    exact aux_sym_1256.aux_eq_lem_11186 fun j hj => (eq_of_finset_lem_289 h ha fun i hi => hf i hi j hj).symm

end Flat

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}

theorem aux_mem_lem_2080 {A B : aux_sym_1797 → ZMod (p ^ n)} (h : AuxNs2909 (aux_sym_352 A B)) :
    ∃ ℒ : Set W.M.F, AuxNs938 ℒ ∧ (∀ x, Cone (S.aux_sym_1281 n A) x → x ∈ ℒ) ∧ ∀ x, Cone (S.aux_sym_1281 n B) x → x ∈ ℒ := by
  obtain ⟨ℒ, h_step_50765, hmem, -⟩ := S.eq_zero_of_zmod_lem_25 (AuxNs2909.aux_sym_2781 h)
  exact ⟨ℒ, h_step_50765, fun x hx => hmem 0 x hx, fun x hx => hmem 1 x hx⟩

theorem aux_lem_2157 {κ : ZMod (p ^ n)} {x x' y y' : aux_sym_6687 W n} (hx : ∀ E, AuxNs2909 E → Cone (S.aux_sym_1281 n E) (x E))
    (hx' : ∀ E, AuxNs2909 E → Cone (S.aux_sym_1281 n E) (x' E)) (hy : ∀ E, AuxNs2909 E → Cone (S.aux_sym_1281 n E) (y E))
    (hy' : ∀ E, AuxNs2909 E → Cone (S.aux_sym_1281 n E) (y' E)) (h : AuxNs4970.AuxStruct242 κ x y) (h' : AuxNs4970.AuxStruct242 κ x' y') :
    AuxNs4970.AuxStruct242 κ (fun E => x E ⊞₂ x' E) fun E => y E ⊞₂ y' E := by
  intro E E' hE
  have hK := AuxNs4970.of_zmod_lem_22 hE κ
  obtain ⟨ℒ, h_step_50765, h₁, h₂⟩ := aux_mem_lem_2080 S hK
  obtain ⟨ℒ', h_step_17456, h₁', h₂'⟩ := aux_mem_lem_2080 S hE
  have hA := hK.aux_decl_90
  have hB := hE.aux_decl_90
  have hC := hE.snd
  simp only
  rw [AuxNs2796.AuxNs938.aux_sym_6586 h_step_50765 (h₁ _ (hx _ hA)) (h₁ _ (hx' _ hA)) (h₂ _ (hy _ hC)) (h₂ _ (hy' _ hC)), h E E' hE, h' E E' hE,
    AuxNs2796.AuxNs938.aux_sym_6586 h_step_17456 (h₁' _ (hx _ hB)) (h₂' _ (hy _ hC)) (h₁' _ (hx' _ hB)) (h₂' _ (hy' _ hC))]

theorem of_zmod_finset_lem_20 {κ : ZMod (p ^ n)} {ι : Type} [DecidableEq ι] (s : Finset ι) {x y : ι → aux_sym_6687 W n}
    (hx : ∀ i ∈ s, ∀ E, AuxNs2909 E → Cone (S.aux_sym_1281 n E) (x i E)) (hy : ∀ i ∈ s, ∀ E, AuxNs2909 E → Cone (S.aux_sym_1281 n E) (y i E))
    (h : ∀ i ∈ s, AuxNs4970.AuxStruct242 κ (x i) (y i)) :
    AuxNs4970.AuxStruct242 κ (fun E => aux_sym_4518 s fun i => x i E) fun E => aux_sym_4518 s fun i => y i E := by
  induction s using Finset.induction_on with
  | empty => intro E E' _; simp [aux_sym_4518]
  | insert a s ha ih =>
    have hx₁ := fun i (hi : i ∈ s) => hx i (Finset.mem_insert_of_mem hi)
    have hy₁ := fun i (hi : i ∈ s) => hy i (Finset.mem_insert_of_mem hi)
    refine AuxNs4970.AuxStruct242.congr (aux_lem_2157 S (hx a (Finset.mem_insert_self a s)) (fun E hE => mem_of_finset_lem_69
      (S.aux_lem_5543 hE).1 fun i hi => hx₁ i hi E hE) (hy a (Finset.mem_insert_self a s)) (fun E hE => mem_of_finset_lem_69
      (S.aux_lem_5543 hE).1 fun i hi => hy₁ i hi E hE) (h a (Finset.mem_insert_self a s))
      (ih hx₁ hy₁ fun i hi => h i (Finset.mem_insert_of_mem hi))) ?_ ?_
    · intro E hE
      exact eq_of_finset_lem_289 (S.aux_lem_5543 hE).1 ha fun i hi => hx i hi E hE
    · intro E hE
      exact eq_of_finset_lem_289 (S.aux_lem_5543 hE).1 ha fun i hi => hy i hi E hE

end aux_sym_9833.Cone.Order
