module
public import Proofs.Measure.MeasureZmodFilter22
public import Proofs.Measure.MeasureFilterNnrealMem2
public import Proofs.Measure.MeasureDistSqrt2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs77.MeasureFilterNs20

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686}

section Defs

variable {Γ : Type} [Fintype Γ]

open Classical in
def aux_sym_347 {Θ : Type} (f : Γ → Θ) (a : Γ) : Finset Γ := Finset.univ.filter fun a' => f a' = f a

def nnrealDef_50 {Θ : Type} (c : ℝ≥0) (f : Γ → Θ) : AuxStruct302 w Γ := nnreal_aux c (aux_sym_347 f) aux_sym_256

def aux_decl_49 (t : ℕ → AuxStruct302 w Γ) : ℕ → AuxStruct302 w Γ
  | 0 => aux_sym_256
  | n + 1 => add (aux_decl_49 t n) (t n)

private theorem aux_iff_lem_1387 {Θ : Type} (f : Γ → Θ) (a b : Γ) : aux_sym_347 f a = aux_sym_347 f b ↔ f a = f b := by
  classical
  constructor
  · intro h
    have ha : a ∈ aux_sym_347 f b := by
      rw [← h]
      simp [aux_sym_347]
    simpa [aux_sym_347] using ha
  · intro h
    ext x
    simp [aux_sym_347, h]

private theorem aux_eq_lem_4691 {Θ aux_sym_2771 : Type} (Z : aux_sym_1797 → Θ) (Z' : aux_sym_1797 → aux_sym_2771)
    (h : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') : aux_sym_9505 w.A.toAuxStruct53 Z = aux_sym_9505 w.A.toAuxStruct53 Z' :=
  aux_eq_lem_12077 (fun ω ω' e => (h ω ω').2 e) (fun ω ω' e => (h ω ω').1 e)

private theorem finset_eq_lem_21 {𝒦 : Set w.A.M.F} (h_step_11735 : AuxNs938 𝒦) (t : ℕ → AuxStruct302 w Γ) (X : aux_sym_1797 → Γ)
    (u : ℕ → w.A.M.F) (n : ℕ) (hu : ∀ i < n, (t i).Y X = u i ∧ u i ∈ 𝒦) :
    (aux_decl_49 t n).Y X = aux_sym_4518 (Finset.range n) u := by
  induction n with
  | zero =>
    rw [Finset.range_zero, aux_sym_8059]
    rfl
  | succ n ih =>
    have hmem : ∀ i ∈ insert n (Finset.range n), u i ∈ 𝒦 := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_range] at hi
      exact (hu i (by omega)).2
    rw [Finset.range_add_one, eq_of_finset_lem_289 h_step_11735 (by simp) hmem]
    show (aux_decl_49 t n).Y X ⊞₂ (t n).Y X = _
    rw [ih (fun i hi => hu i (by omega)), (hu n (by omega)).1, aux_sym_7494]

theorem eq_of_nnreal_lem_482 {Θ : Type} (c : ℝ≥0) (f : Γ → Θ) (X : aux_sym_1797 → Γ) :
    (nnrealDef_50 (w := w) c f).Y X = c • aux_sym_9505 w.A.toAuxStruct53 (fun o => f (X o)) := by
  show (0 : w.A.M.F) ⊞₂ c • aux_sym_9505 w.A.toAuxStruct53 (fun o => aux_sym_347 f (X o)) = _
  rw [aux_sym_3680, aux_eq_lem_4691 (fun o => aux_sym_347 f (X o)) (fun o => f (X o)) (fun ω ω' => aux_iff_lem_1387 f _ _)]

theorem aux_lem_18612 {Δ : Type} [Fintype Δ] {act : Γ → Δ → Γ} (hact : ∀ d, Function.Bijective fun a => act a d)
    {t : ℕ → AuxStruct302 w Γ} {y : ℕ → AuxStruct302 w Δ} {δ : ℕ → ℝ} (n : ℕ) (h : ∀ i < n, Le act (t i) (y i) (δ i)) :
    Le act (aux_decl_49 t n) (aux_decl_49 y n) (∑ i ∈ Finset.range n, δ i) := by
  induction n with
  | zero =>
    refine ⟨hact, fun A X _ => ?_⟩
    rw [Finset.range_zero, Finset.sum_empty]
    exact (dist_self _).le
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact aux_lem_398 (ih fun i hi => h i (by omega)) (h n (by omega))

end Defs

section AuxNs4757

variable {Γ Φ : Type} [Fintype Γ]

private def auxDef_7284 {m : ℕ} (v : AuxNs269) (i : ℕ) (x : Φ × Fin (m + 1) → ℤ) : Φ × Fin (m + 1) → ℤ :=
  fun p => if (p.2 : ℕ) ≤ i then auxDef_22 v (fun l => x (p.1, l)) p.2 else 0

private theorem aux_iff_lem_1043 {m : ℕ} (v : AuxNs269) (i : ℕ) (x y : Φ × Fin (m + 1) → ℤ) :
    auxDef_7284 v i x = auxDef_7284 v i y ↔ auxDef_10052 v i x = auxDef_10052 v i y := by
  constructor
  · intro h
    funext p
    have hp := congrFun h (p.1, p.2.1)
    simpa [auxDef_7284, p.2.2, auxDef_10052] using hp
  · intro h
    funext p
    by_cases hp : (p.2 : ℕ) ≤ i
    · have h' := congrFun h (p.1, ⟨p.2, hp⟩)
      simpa [auxDef_7284, hp, auxDef_10052] using h'
    · simp [auxDef_7284, hp]

private theorem aux_eq_lem_2828 {m : ℕ} (v : AuxNs269) {i j : ℕ} (hij : i ≤ j) {x y : Φ × Fin (m + 1) → ℤ}
    (h : auxDef_7284 v j x = auxDef_7284 v j y) : auxDef_7284 v i x = auxDef_7284 v i y := by
  funext p
  by_cases hp : (p.2 : ℕ) ≤ i
  · have h' := congrFun h p
    simpa [auxDef_7284, hp, hp.trans hij] using h'
  · simp [auxDef_7284, hp]

omit [Fintype Γ] in
private theorem aux_lem_4098 {m : ℕ} (v : AuxNs269) (i : ℕ) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : aux_sym_1797 → Γ) :
    aux_sym_9505 w.A.toAuxStruct53 (fun o => auxDef_7284 v i (T (X o))) =
      aux_sym_9505 w.A.toAuxStruct53 (fun o => auxDef_10052 v i (T (X o))) :=
  aux_eq_lem_4691 _ _ fun _ _ => aux_iff_lem_1043 v i _ _

theorem aux_lem_22274 (m : ℕ) (v : AuxNs269) (T : Γ → Φ × Fin (m + 1) → ℤ) :
    aux_sym_7087 (auxDef_66 (w := w) m v T) (aux_decl_49 (fun i => nnrealDef_50 1 fun a => auxDef_10052 v i (T a)) m) 0 := by
  intro X hX
  obtain ⟨𝒦, h_step_11735, hmem⟩ := aux_sym_10207.aux_sym_86.AuxNs5632.aux_mem_lem_78 (w := w) X hX (fun i a => auxDef_7284 v i (T a))
    (fun i j hij a b h => aux_eq_lem_2828 v hij h)
  have hF : ∀ i, aux_sym_9505 w.A.toAuxStruct53 (fun o => auxDef_10052 v i (T (X o))) ∈ 𝒦 := fun i => by
    rw [← aux_lem_4098]
    exact hmem i
  have h1 : (auxDef_66 (w := w) m v T).Y X =
      aux_sym_4518 (Finset.range m) fun i => aux_sym_9505 w.A.toAuxStruct53 (fun o => auxDef_10052 v i (T (X o))) := rfl
  rw [h1, finset_eq_lem_21 h_step_11735 _ X _ m fun i _ => ⟨by simp only [eq_of_nnreal_lem_482, one_smul], hF i⟩]
  exact (dist_self _).le

theorem nnreal_lt_lem_18 {k m : ℕ} (aux_sym_9143 : k ≤ m) (s : ℤ) (T : Γ → Φ × Fin (k + 1) → ℤ) :
    aux_sym_7087 (nnreal_aux ((m - k : ℕ) : ℝ≥0) id (auxDef_66 (w := w) k (some s) T))
      (aux_decl_49 (fun i => if i < k then nnrealDef_50 1 (fun a => auxDef_10052 (some s) i (T a)) else nnrealDef_50 1 id) m)
      0 := by
  intro X hX
  obtain ⟨𝒦, h_step_11735, hmem⟩ := aux_sym_10207.aux_sym_86.AuxNs5632.aux_mem_lem_78 (w := w) X hX
    (fun i a => if i < k then (Sum.inl (auxDef_7284 (some s) i (T a)) : (Φ × Fin (k + 1) → ℤ) ⊕ Γ)
      else Sum.inr a)
    (fun i j hij a b h => by
      by_cases hj : j < k
      · have hi : i < k := by omega
        simp only [hj, hi, ite_true, Sum.inl.injEq] at h ⊢
        exact aux_eq_lem_2828 _ hij    h
      · simp only [hj, ite_false, Sum.inr.injEq] at h
        rw [h])
  have hF : ∀ i < k, aux_sym_9505 w.A.toAuxStruct53 (fun o => auxDef_10052 (some s) i (T (X o))) ∈ 𝒦 := fun i hi => by
    have h' := hmem i
    simp only [hi, ite_true] at h'
    rwa [aux_eq_lem_4691 (fun o => (Sum.inl (auxDef_7284 (some s) i (T (X o))) : (Φ × Fin (k + 1) → ℤ) ⊕ Γ))
      (fun o => auxDef_10052 (some s) i (T (X o)))
      (fun ω ω' => Sum.inl.inj_iff.trans (aux_iff_lem_1043 _ _ _ _))] at h'
  have h_step_1030 : aux_sym_9505 w.A.toAuxStruct53 X ∈ 𝒦 := by
    have h' := hmem k
    simp only [lt_irrefl, ite_false] at h'
    rwa [aux_eq_lem_4691 (fun o => (Sum.inr (X o) : (Φ × Fin (k + 1) → ℤ) ⊕ Γ)) X
      (fun ω ω' => Sum.inr.inj_iff)] at h'
  set p : ℕ → w.A.M.F := fun i => aux_sym_9505 w.A.toAuxStruct53 (fun o => auxDef_10052 (some s) i (T (X o))) with hp
  set u : ℕ → w.A.M.F := fun i => if i < k then p i else aux_sym_9505 w.A.toAuxStruct53 X with hu
  have h_step_15946 : ∀ i, u i ∈ 𝒦 := fun i => by
    by_cases hi : i < k
    · simp only [hu, hi, ite_true]
      exact hF i hi
    · simp only [hu, hi, ite_false]
      exact h_step_1030
  have h1 : (nnreal_aux ((m - k : ℕ) : ℝ≥0) id (auxDef_66 (w := w) k (some s) T)).Y X =
      aux_sym_4518 (Finset.range k) p ⊞₂ ((m - k : ℕ) : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 X := rfl
  have h2 := finset_eq_lem_21 h_step_11735 (fun i => if i < k then nnrealDef_50 1 (fun a => auxDef_10052 (some s) i (T a))
      else nnrealDef_50 1 id) X u m fun i _ => ⟨by
        by_cases hi : i < k
        · simp only [hu, hp, hi, ite_true, eq_of_nnreal_lem_482, one_smul]
        · simp only [hu, hi, ite_false, eq_of_nnreal_lem_482, one_smul]
          rfl, h_step_15946 i⟩
  have hsplit : Finset.range m = Finset.range k ∪ Finset.Ico k m := by
    ext i
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range k) (Finset.Ico k m) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2
    omega
  have e1 : aux_sym_4518 (Finset.range k) u = aux_sym_4518 (Finset.range k) p := aux_eq_lem_11186 fun i hi => by
    have hi' : i < k := Finset.mem_range.1 hi
    simp only [hu, hi', ite_true]
  have e2 : aux_sym_4518 (Finset.Ico k m) u = aux_sym_4518 (Finset.Ico k m) fun _ => aux_sym_9505 w.A.toAuxStruct53 X :=
    aux_eq_lem_11186 fun i hi => by
      have hi' : ¬ i < k := by
        simp only [Finset.mem_Ico] at hi
        omega
      simp only [hu, hi', ite_false]
  rw [h1, h2, hsplit, AuxNs938.eq_of_finset_lem_148 h_step_11735 hdisj fun i _ => h_step_15946 i, e1, e2, nnreal_card_eq_of_finset_lem, Nat.card_Ico]
  exact (dist_self _).le

theorem aux_lt_lem_445 {k m : ℕ} (aux_sym_9143 : k ≤ m) (T : Γ → Φ × Fin (k + 1) → ℤ) :
    aux_sym_7087 (nnreal_aux 0 id (auxDef_66 (w := w) k none T))
      (aux_decl_49 (fun i => if i + k < m then aux_sym_256 else nnrealDef_50 1 fun a => auxDef_10052 none (i + k - m) (T a)) m)
      0 := by
  intro X hX
  obtain ⟨𝒦, h_step_11735, hmem⟩ := aux_sym_10207.aux_sym_86.AuxNs5632.aux_mem_lem_78 (w := w) X hX (fun i a => auxDef_7284 none i (T a))
    (fun i j hij a b h => aux_eq_lem_2828 none hij h)
  set p : ℕ → w.A.M.F := fun i => aux_sym_9505 w.A.toAuxStruct53 (fun o => auxDef_10052 none i (T (X o))) with hp
  have hF : ∀ i, p i ∈ 𝒦 := fun i => by
    simp only [hp]
    rw [← aux_lem_4098]
    exact hmem i
  set u : ℕ → w.A.M.F := fun i => if i + k < m then 0 else p (i + k - m) with hu
  have h_step_15946 : ∀ i, u i ∈ 𝒦 := fun i => by
    by_cases hi : i + k < m
    · simp only [hu, hi, ite_true]
      exact AuxNs938.zero h_step_11735
    · simp only [hu, hi, ite_false]
      exact hF _
  have h1 : (nnreal_aux 0 id (auxDef_66 (w := w) k none T)).Y X =
      aux_sym_4518 (Finset.range k) p ⊞₂ (0 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 X := rfl
  have h2 := finset_eq_lem_21 h_step_11735 (fun i => if i + k < m then aux_sym_256 else nnrealDef_50 1 fun a => auxDef_10052 none (i + k - m) (T a))
      X u m fun i _ => ⟨by
        by_cases hi : i + k < m
        · simp only [hu, hi, ite_true]
          rfl
        · simp only [hu, hp, hi, ite_false, eq_of_nnreal_lem_482, one_smul], h_step_15946 i⟩
  rw [h1, h2, aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_4274]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le aux_sym_9143
  have h3 : aux_sym_4518 (Finset.range (k + d)) u = aux_sym_4518 (Finset.range k) p := by
    refine AuxNs938.eq_of_finset_sum_lem_3 h_step_11735 (fun i _ => h_step_15946 i) (fun i _ => hF i) fun z _ => ?_
    rw [show k + d = d + k from Nat.add_comm k d, Finset.sum_range_add,
      Finset.sum_eq_zero fun i hi => by
        rw [Finset.mem_range] at hi
        simp only [hu, show i + k < k + d by omega, ite_true, aux_eq_zero_lem_235], zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hu, show ¬ (d + j + k < k + d) by omega, ite_false, show d + j + k - (k + d) = j by omega]
  rw [h3]
  exact (dist_self _).le

end AuxNs4757

end aux_sym_10207.AuxNs77.MeasureFilterNs20
