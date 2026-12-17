module

public import Proofs.Measure.MeasurableMeasureIntegralEqZero5
public import Proofs.Measure.MeasurableMeasureIntegral104
public import Proofs.Measure.MeasureZmodPrime107
public import Proofs.General.CardExists
public import Proofs.Measure.MeasurableMeasureIntegral80

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace aux_sym_10207.AuxNs205.ZmodPrimeNs7
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_9833

def aux_sym_212 {κ T : Type} (a : κ × T → ℕ → ℝ → ℝ≥0) (C : Finset κ) (τ : T) : ℕ → ℝ → ℝ≥0 := ∑ l ∈ C, a (l, τ)

theorem sum_eq_of_nnreal_finset_lem_14 {κ T : Type} (a : κ × T → ℕ → ℝ → ℝ≥0) (C : Finset κ) (τ : T) (m : ℕ) (μ : ℝ) :
    aux_sym_212 a C τ m μ = ∑ l ∈ C, a (l, τ) m μ := by
  simp [aux_sym_212, Finset.sum_apply]

theorem le_of_nnreal_finset_lem {κ T : Type} (a : κ × T → ℕ → ℝ → ℝ≥0) {C C' : Finset κ} (h : C ⊆ C') (τ : T) (m : ℕ)
    (μ : ℝ) : aux_sym_212 a C τ m μ ≤ aux_sym_212 a C' τ m μ := by
  rw [sum_eq_of_nnreal_finset_lem_14, sum_eq_of_nnreal_finset_lem_14]
  exact Finset.sum_le_sum_of_subset h

theorem eq_of_nnreal_finset_lem_6 {κ T : Type} [DecidableEq κ] (a : κ × T → ℕ → ℝ → ℝ≥0) {C C' : Finset κ} (h : Disjoint C C')
    (τ : T) : aux_sym_212 a (C ∪ C') τ = aux_sym_212 a C τ + aux_sym_212 a C' τ := by
  simp only [aux_sym_212]
  exact Finset.sum_union h

theorem of_nnreal_lem_269 {n : ℕ} {κ T : Type} [DecidableEq κ] (a : κ × T → ℕ → ℝ → ℝ≥0) (ha : ∀ i, AuxNs5949 n (a i))
    (C : Finset κ) (τ : T) : AuxNs5949 n (aux_sym_212 a C τ) := by
  unfold aux_sym_212
  induction C using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    obtain ⟨h1, ⟨A, hA⟩, h3, h4⟩ := ha (k, τ)
    obtain ⟨g1, ⟨B, hB⟩, aux_sym_8244, aux_sym_10718⟩ := ih
    refine ⟨fun m => (h1 m).add (g1 m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
      fun m μ => add_le_add (h3 m μ) (aux_sym_8244 m μ), fun m hm => ?_⟩
    rw [Pi.add_apply, h4 m hm, aux_sym_10718 m hm, add_zero]

theorem aux_lem_25377 {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m] {Y : aux_sym_1797 → σ → ZMod m}
    (h : AuxNs2909 Y) (α : σ) : AuxNs2909 fun ω => Y ω α :=
  ((aux_iff_lem_1763 (E := fun α ω => Y ω α)).1 h).1 α

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}

include S in
theorem eq_zero_of_zmod_nnreal_lem_4 [NeZero (p ^ n)] {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E) {c : ℕ → ℝ → ℝ≥0}
    (hc : AuxNs5949 n c) : aux_sym_9833.Cone.aux_decl_156 p n 0 c = 0 := by
  have h0 : AuxNs5949 n (0 : ℕ → ℝ → ℝ≥0) :=
    ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  rw [← aux_sym_9833.Cone.aux_eq_lem_13245 S h0 hc hE, aux_sym_9833.Cone.aux_eq_zero_lem_1251 S hE, aux_eq_zero_lem_1076]

include S in
theorem sum_eq_of_zmod_nnreal_lem_13 [NeZero (p ^ n)] {κ T : Type} [DecidableEq κ] (a : κ × T → ℕ → ℝ → ℝ≥0)
    (ha : ∀ i, AuxNs5949 n (a i)) {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E) (C : Finset κ) (τ : T)
    {c : ℕ → ℝ → ℝ≥0} (hc : AuxNs5949 n c) :
    aux_sym_9833.Cone.aux_decl_156 p n (aux_sym_212 a C τ) c = ∑ l ∈ C, aux_sym_9833.Cone.aux_decl_156 p n (a (l, τ)) c := by
  induction C using Finset.induction_on with
  | empty => simpa [aux_sym_212] using eq_zero_of_zmod_nnreal_lem_4 S hE hc
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, ← ih]
    have h := aux_sym_9833.eq_of_nnreal_lem_260 (p := p) (ha (k, τ)) (of_nnreal_lem_269 a ha s τ) hc
    have he : aux_sym_212 a (insert k s) τ = fun i μ => a (k, τ) i μ + aux_sym_212 a s τ i μ := by
      funext i μ
      simp [aux_sym_212, Finset.sum_insert hk, Finset.sum_apply]
    rw [he]
    exact h

include S in
theorem sum_eq_of_zmod_nnreal_lem_15 [NeZero (p ^ n)] {κ T : Type} [DecidableEq κ] (a : κ × T → ℕ → ℝ → ℝ≥0)
    (ha : ∀ i, AuxNs5949 n (a i)) (h_step_6597 : ∀ k l τ, k ≠ l → aux_sym_9833.Cone.aux_decl_156 p n (a (k, τ)) (a (l, τ)) = 0)
    {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E) (C C' : Finset κ) (τ : T) :
    aux_sym_9833.Cone.aux_decl_156 p n (aux_sym_212 a C τ) (aux_sym_212 a C' τ) = ∑ l ∈ C ∩ C', aux_sym_9833.Cone.aux_decl_156 p n (a (l, τ)) (a (l, τ)) := by
  rw [sum_eq_of_zmod_nnreal_lem_13 S a ha hE C τ (of_nnreal_lem_269 a ha C' τ), ← Finset.sum_ite_mem]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [aux_sym_9833.eq_of_nnreal_lem_319, sum_eq_of_zmod_nnreal_lem_13 S a ha hE C' τ (ha (l, τ))]
  split_ifs with h
  · exact Finset.sum_eq_single_of_mem l h fun l' _ aux_sym_8036 => h_step_6597 l' l τ aux_sym_8036
  · exact Finset.sum_eq_zero fun l' hl' => h_step_6597 l' l τ fun e => h (e ▸ hl')

theorem sum_mem_of_zmod_nnreal_lem_4 [NeZero (p ^ n)] {κ T : Type} [Fintype κ] [DecidableEq κ] [Fintype T] [DecidableEq T]
    (a : κ × T → ℕ → ℝ → ℝ≥0) (ha : ∀ i, AuxNs5949 n (a i))
    (h_step_6597 : ∀ k l τ, k ≠ l → aux_sym_9833.Cone.aux_decl_156 p n (a (k, τ)) (a (l, τ)) = 0)
    {E : T → aux_sym_1797 → ZMod (p ^ n)} (hE : ∀ τ, AuxNs2909 (E τ)) {Y : aux_sym_1797 → κ × T → ZMod (p ^ n)} (hY : AuxNs2909 Y)
    (C C' : κ × T → Finset κ) :
    aux_sym_6129 (aux_sym_9833.Cone.aux_decl_413 S n (fun α => aux_sym_212 a (C α) α.2) Y) (aux_sym_9833.Cone.aux_decl_413 S n (fun α => aux_sym_212 a (C' α) α.2) Y) =
      ∑ α : κ × T, ∑ l ∈ C α ∩ C' α, aux_sym_9833.Cone.aux_decl_156 p n (a (l, α.2)) (a (l, α.2)) := by
  rw [aux_sym_9833.Cone.sum_eq_lem_225 S (fun α => of_nnreal_lem_269 a ha _ _) (fun α => of_nnreal_lem_269 a ha _ _) hY]
  exact Finset.sum_congr rfl fun α _ => sum_eq_of_zmod_nnreal_lem_15 S a ha h_step_6597 (hE α.2) _ _ _

include S in
theorem sum_eq_of_zmod_nnreal_lem_6 [NeZero (p ^ n)] {κ T : Type} [DecidableEq κ] (a : κ × T → ℕ → ℝ → ℝ≥0)
    (ha : ∀ i, AuxNs5949 n (a i)) {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E) (C : Finset κ) (τ : T) :
    aux_sym_9833.Cone.aux_sym_127 p n (aux_sym_212 a C τ) = ∑ l ∈ C, aux_sym_9833.Cone.aux_sym_127 p n (a (l, τ)) := by
  induction C using Finset.induction_on with
  | empty =>
    have h0 : aux_sym_212 a (∅ : Finset κ) τ = 0 := by simp [aux_sym_212]
    rw [Finset.sum_empty, ← aux_sym_9833.Cone.aux_eq_lem_10408 S (of_nnreal_lem_269 a ha ∅ τ) hE, h0, aux_sym_9833.Cone.aux_eq_zero_lem_1251 S hE, aux_eq_zero_lem_235]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, ← ih]
    have hx := aux_sym_9833.Cone.aux_sym_460 S (ha (k, τ))
    have hy := aux_sym_9833.Cone.aux_sym_460 S (of_nnreal_lem_269 a ha s τ)
    have he : aux_sym_212 a (insert k s) τ = a (k, τ) + aux_sym_212 a s τ := by simp [aux_sym_212, Finset.sum_insert hk]
    rw [← aux_sym_9833.Cone.aux_eq_lem_10408 S (of_nnreal_lem_269 a ha _ τ) hE, he, aux_sym_9833.Cone.aux_eq_lem_14879 S (ha _) (of_nnreal_lem_269 a ha s τ) hE,
      ← aux_sym_9833.Cone.aux_eq_lem_10408 S (ha (k, τ)) hE, ← aux_sym_9833.Cone.aux_eq_lem_10408 S (of_nnreal_lem_269 a ha s τ) hE]
    have h2 := (aux_sym_9833.Cone.sum_eq_of_list_lem_2 hE id [zmodPrimeNnrealDef_6 S n (a (k, τ)) E, zmodPrimeNnrealDef_6 S n (aux_sym_212 a s τ) E] (by
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      exacts [hx.eqv.aux_sym_35 hE, hy.eqv.aux_sym_35 hE])).2
    simpa using h2

theorem eq_of_zmod_nnreal_lem_11 [NeZero (p ^ n)] {Δ : Type} [Fintype Δ] {Z : aux_sym_1797 → Δ} (aux_sym_5944 : AuxNs2909 Z)
    {c : ℕ → ℝ → ℝ≥0} (hc : AuxNs5949 n c) {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E) (h_step_26938 : auxDef_10189 E Z) :
    aux_sym_6129 (aux_sym_9505 W Z) (zmodPrimeNnrealDef_6 S n c E) = aux_sym_9833.Cone.aux_sym_127 p n c := by
  obtain ⟨m, Y, h_step_38122, h1, h2⟩ := aux_sym_9833.Cone.aux_exists_lem_99 aux_sym_5944 hE h_step_26938
  rw [aux_eq_lem_12077 h2 h1]
  exact aux_sym_9833.Cone.aux_eq_lem_3433 S hc hE h_step_38122

theorem le_of_zmod_nnreal_lem [NeZero (p ^ n)] {σ : Type} [Fintype σ] [DecidableEq σ] {A B : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ α, AuxNs5949 n (A α)) (hB : ∀ α, AuxNs5949 n (B α)) {Y Y' : aux_sym_1797 → σ → ZMod (p ^ n)} (hY : AuxNs2909 Y)
    (hY' : AuxNs2909 Y') : 0 ≤ aux_sym_6129 (aux_sym_9833.Cone.aux_decl_413 S n A Y) (aux_sym_9833.Cone.aux_decl_413 S n B Y') := by
  have hP : AuxNs3134 (aux_sym_9833.Cone.aux_decl_413 S n A Y) := (aux_sym_9833.Cone.aux_lem_11205 S hA hY).aux_lem_32935 hY.1
  show 0 ≤ aux_sym_6129 _ (aux_sym_4518 Finset.univ fun α => zmodPrimeNnrealDef_6 S n (B α) fun ω => Y' ω α)
  refine le_trans (Finset.sum_nonneg fun α _ => ?_) (aux_sym_4249.aux_sym_1256.sum_lem_175 (aux_sym_9833.Cone.aux_decl_413 S n A Y) Finset.univ
    fun α => zmodPrimeNnrealDef_6 S n (B α) fun ω => Y' ω α)
  rw [aux_sym_876]
  exact aux_sym_9833.Cone.aux_lem_3482 S (hB α) (aux_lem_25377 hY' α) hP

theorem sum_eq_lem_701 {κ T : Type} [Fintype κ] [DecidableEq κ] [Fintype T] (k : κ) (f : T → ℝ) :
    ∑ α : κ × T, (if α.1 = k then 0 else f α.2) + ∑ τ, f τ = (Fintype.card κ : ℝ) * ∑ τ, f τ := by
  rw [Fintype.sum_prod_type]
  have h1 : ∀ i : κ, ∑ τ, (if i = k then (0 : ℝ) else f τ) = (∑ τ, f τ) - if i = k then ∑ τ, f τ else 0 := by
    intro i
    split_ifs <;> simp
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

end aux_sym_10207.AuxNs205.ZmodPrimeNs7
