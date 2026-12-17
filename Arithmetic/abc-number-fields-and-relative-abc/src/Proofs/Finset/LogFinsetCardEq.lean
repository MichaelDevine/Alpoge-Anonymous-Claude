module

public import Proofs.Polynomial.PolyFilterExp
import Proofs.Topology.TendstoNhdsFilterLe4

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs1256
variable {V M : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype M] [DecidableEq M]

set_option linter.unusedSectionVars false

theorem aux_lem_8135 {α : Type} {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) {a b : α} :
    ite p a b = ite q a b := if_congr h rfl rfl

theorem aux_lem_22188 {p : Prop} {_ : Decidable p} {a : ℚ} (h : ite p a 0 ≠ 0) : p := (ite_ne_right_iff.1 h).1

def aux_sym_10226 (b : ∀ v, X v → Bool) (o : V) (S : Finset V) (m₀ : M) (T : (∀ v, X v) → ℚ) (z : ∀ v, X v × M) : ℚ :=
  T (fun v => (z v).1) * if b o (z o).1 then finset_aux S fun v => (z v).2 else if ∀ v, (z v).2 = m₀ then 1 else 0

private def aux_decl_288 {A : Type} {n : ℕ} (b : A → Bool) (a : Fin n → A) : Finset (Fin n) := {i | b (a i)}

private theorem aux_eq_lem_5154 {A : Type} [Fintype A] {n : ℕ} (b : A → Bool) (a : Fin n → A) :
    #(aux_decl_288 b a) = aux_sym_4293 b a true := by
  unfold aux_decl_288 aux_sym_4293
  congr

private theorem aux_lem_172 (m₀ : M) (n n₁ : ℕ) :
    ∃ (enc : Finset (Fin n) → (Fin n → M) → Fin n₁ → M) (dec : Finset (Fin n) → (Fin n₁ → M) → Fin n → M),
      ∀ P, #P = n₁ → (∀ μ μ', enc P μ = enc P μ' ↔ ∀ i ∈ P, μ i = μ' i) ∧
        (∀ ν ν', (∀ i ∈ P, dec P ν i = dec P ν' i) ↔ ν = ν') ∧ ∀ ν, ∀ i ∉ P, dec P ν i = m₀ := by
  refine ⟨fun P μ k => if h : #P = n₁ then μ ((P.equivFinOfCardEq h).symm k) else m₀,
    fun P ν i => if h : #P = n₁ ∧ i ∈ P then ν (P.equivFinOfCardEq h.1 ⟨i, h.2⟩) else m₀,
    fun P hP => ⟨fun μ μ' => ?_, fun ν ν' => ⟨fun h => funext fun k => ?_, ?_⟩, fun ν i hi => by simp [hi]⟩⟩
  · simp only [hP, dite_true, funext_iff]
    exact ⟨fun h i hi => by simpa using h (P.equivFinOfCardEq hP ⟨i, hi⟩), fun h k => h _ (Subtype.prop _)⟩
  · simpa [hP] using h _ ((P.equivFinOfCardEq hP).symm k).2
  · rintro rfl _ _
    rfl

variable {b : ∀ v, X v → Bool} {o : V} {S : Finset V} {m₀ : M} {T : (∀ v, X v) → ℚ} {n : ℕ}

private theorem aux_eq_lem_13766 (z : ∀ v, Fin n → X v × M) :
    aux_sym_9569 n (aux_sym_10226 b o S m₀ T) z = aux_sym_9569 n T (fun v i => (z v i).1) *
      if (∀ u ∈ S, ∀ v ∈ S, ∀ i ∈ aux_decl_288 (b o) fun i => (z o i).1, (z u i).2 = (z v i).2) ∧
        ∀ v, ∀ i ∉ aux_decl_288 (b o) fun i => (z o i).1, (z v i).2 = m₀ then 1 else 0 := by
  simp only [aux_sym_9569, aux_sym_10226, prod_mul_distrib]
  congr 1
  split_ifs with h
  · refine prod_eq_one fun i _ => ?_
    by_cases hi : b o (z o i).1 = true
    · rw [ite_eq_left hi, finset_aux, ite_eq_left fun u hu v aux_sym_6589 => h.1 u hu v aux_sym_6589 i (by simp [aux_decl_288, hi])]
    · rw [ite_eq_right hi, ite_eq_left fun v => h.2 v i (by simp [aux_decl_288, hi])]
  · by_contra aux_sym_8036
    have h1 := fun i => prod_ne_zero_iff.1 aux_sym_8036 i (mem_univ i)
    refine h ⟨fun u hu v aux_sym_6589 i hi => ?_, fun v i hi => ?_⟩
    · have h2 := h1 i
      rw [ite_eq_left (by simpa [aux_decl_288] using hi), finset_aux] at h2
      exact aux_lem_22188 h2 u hu v aux_sym_6589
    · have h2 := h1 i
      rw [ite_eq_right (by simpa [aux_decl_288] using hi)] at h2
      exact aux_lem_22188 h2 v

private theorem aux_eq_lem_16110 (hb : ∀ x, T x ≠ 0 → ∀ v, b v (x v) = b o (x o)) {x : ∀ v, Fin n → X v}
    (hx : aux_sym_9569 n T x ≠ 0) (v : V) : aux_decl_288 (b v) (x v) = aux_decl_288 (b o) (x o) :=
  filter_congr fun i _ => by rw [hb _ (prod_ne_zero_iff.1 hx i (mem_univ i)) v]

private theorem sum_eq_lem_395 (wt : ∀ v, X v → ℝ) (c : ℝ) (x : ∀ v, Fin n → X v) :
    ∑ v, ∑ i, (wt v (x v i) + if v = o ∧ b v (x v i) then c else 0) =
      ∑ v, ∑ i, wt v (x v i) + #(aux_decl_288 (b o) (x o)) * c := by
  simp only [sum_add_distrib]
  congr 1
  rw [sum_eq_single o (fun v _ aux_sym_6589 => by simp [aux_sym_6589]) (by simp)]
  simp [aux_decl_288, ← sum_filter]

theorem aux_ne_zero_lem_773 (h0 : T ≠ 0) : aux_sym_10226 b o S m₀ T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  exact Function.ne_iff.2 ⟨fun v => (x v, m₀), by simpa [aux_sym_10226, finset_aux] using hx⟩

private theorem log_card_eq_lem_7 (n₁ : ℕ) :
    Real.log (Fintype.card (Fin n₁ → M)) = n₁ * Real.log (Fintype.card M) := by simp

private theorem log_card_le_lem_121 (φ : AuxNs2581 V) (h0 : T ≠ 0) (hb : ∀ x, T x ≠ 0 → ∀ v, b v (x v) = b o (x o))
    (wt : ∀ v, X v → ℝ) :
    φ.auxDef_2674 (aux_sym_10226 b o S m₀ T) (fun v a => wt v a.1) ≤
      φ.auxDef_2674 T fun v a => wt v a + if v = o ∧ b v a then φ.g S * Real.log (Fintype.card M) else 0 := by
  have : Nonempty M := ⟨m₀⟩
  refine φ.aux_le_lem_2066 (aux_ne_zero_lem_773 h0) fun n σ hp => ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have hσ := aux_eq_lem_15171 hz
  set τ : ∀ v, X v → ℕ := fun v => aux_sym_4293 Prod.fst (z v)
  set n₁ := #(aux_decl_288 (b o) fun i => (z o i).1) with hn₁
  obtain ⟨enc, _, h_step_10939⟩ := aux_lem_172 m₀ n n₁
  have aux_sym_11019 (x : ∀ v, Fin n → X v × M) (hx : ∀ v, aux_sym_4293 (fun a => a) (x v) = σ v) :
      aux_decl_365 (fun _ a => a) T n τ (fun v i => (x v i).1) = aux_sym_9569 n T fun v i => (x v i).1 :=
    aux_eq_lem_1556 _ _ fun v => aux_eq_lem_12646 Prod.fst ((hx v).trans (hσ v).symm)
  have hτ : aux_decl_365 (fun _ a => a) T n τ (fun v i => (z v i).1) ≠ 0 := by
    have h1 := aux_ne_zero_lem_833 hz
    rw [aux_eq_lem_13766] at h1
    exact aux_sym_11019 z hσ ▸ left_ne_zero_of_mul h1
  have hτ' : aux_decl_365 (fun _ a => a) T n τ ≠ 0 := Function.ne_iff.2 ⟨_, hτ⟩
  have hres : AuxNs2818 (aux_decl_365 (fun _ a => a) (aux_sym_10226 b o S m₀ T) n σ)
      (aux_sym_6806 (aux_decl_365 (fun _ a => a) T n τ) (finset_aux (A := Fin n₁ → M) S)) := by
    refine aux_lem_8329 (fun v a => (fun i => (a i).1, enc (aux_decl_288 (b v) fun i => (a i).1) fun i => (a i).2))
      (fun v a => aux_sym_4293 (fun a => a) a = σ v ∧ ∀ i ∉ aux_decl_288 (b v) fun i => (a i).1, (a i).2 = m₀)
      (fun x hx => ?_) fun x hx => ?_
    · rw [aux_eq_lem_1556 _ _ fun v => (hx v).1, aux_eq_lem_13766, aux_sym_6806, aux_sym_11019 x fun v => (hx v).1]
      refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun aux_sym_8036 => ?_)
      have hm := aux_eq_lem_16110 hb aux_sym_8036
      have hcard : #(aux_decl_288 (b o) fun i => (x o i).1) = n₁ := by
        rw [hn₁, aux_eq_lem_5154, aux_eq_lem_5154]
        exact congrFun (aux_eq_lem_12646 (fun a : X o × M => b o a.1) ((hx o).1.trans (hσ o).symm)) true
      simp only [finset_aux, hm, (h_step_10939 _ hcard).1]
      exact aux_lem_8135 (and_iff_left fun v => hm v ▸ (hx v).2)
    · by_contra aux_sym_8036
      have h1 := aux_ne_zero_lem_833 aux_sym_8036
      rw [aux_eq_lem_13766] at h1
      exact hx fun v => ⟨aux_eq_lem_15171 aux_sym_8036 v, aux_eq_lem_16110 hb (left_ne_zero_of_mul h1) v ▸
        (ite_ne_right_iff.1 (right_ne_zero_of_mul h1)).1.2 v⟩
  have h1 := φ.mono hres hp
  have h2 := φ.aux_le_lem_2868 (fun _ a => a)
    (fun v a => wt v a + if v = o ∧ b v a then φ.g S * Real.log (Fintype.card M) else 0) T n τ hτ'
  rw [φ.unit S hτ', log_card_eq_lem_7] at h1
  rw [sum_eq_lem_371 _ (aux_eq_lem_15171 hτ), sum_eq_lem_395] at h2
  rw [sum_eq_lem_371 _ hσ]
  linarith

private theorem log_card_le_lem_84 (φ : AuxNs2581 V) (h0 : T ≠ 0) (hb : ∀ x, T x ≠ 0 → ∀ v, b v (x v) = b o (x o))
    (wt : ∀ v, X v → ℝ) :
    (φ.auxDef_2674 T fun v a => wt v a + if v = o ∧ b v a then φ.g S * Real.log (Fintype.card M) else 0) ≤
      φ.auxDef_2674 (aux_sym_10226 b o S m₀ T) fun v a => wt v a.1 := by
  have : Nonempty M := ⟨m₀⟩
  refine φ.aux_le_lem_2066 h0 fun n τ hp => ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have hτ := aux_eq_lem_15171 hz
  set n₁ := #(aux_decl_288 (b o) (z o)) with hn₁
  obtain ⟨_, dec, h_step_10939⟩ := aux_lem_172 m₀ n n₁
  have h1 := φ.unit (M := Fin n₁ → M) S hp
  have h2 := φ.le_of_sum_lem_20 (T := aux_sym_10226 b o S m₀ T) (wt := fun v a => wt v a.1) (w := sumDef_80 wt τ)
    (R := aux_sym_6806 (aux_decl_365 (fun _ a => a) T n τ) (finset_aux (A := Fin n₁ → M) S))
    (fun v a i => (a.1 i, dec (aux_decl_288 (b v) a.1) a.2 i)) (fun v a => aux_sym_4293 (fun a => a) a.1 = τ v)
    (fun x hx => ?_) (fun x hx => by rw [aux_sym_6806, aux_eq_zero_lem_478 _ T hx, zero_mul])
    (fun x hx => (sum_eq_lem_371 wt hx).le) (aux_ne_zero_lem_132 hp (ne_zero_of_finset_lem_31 S))
  · rw [log_card_eq_lem_7] at h1
    rw [sum_eq_lem_371 _ hτ, sum_eq_lem_395, ← sum_eq_lem_371 wt hτ]
    linarith
  · rw [aux_sym_6806, aux_eq_lem_1556 _ T hx, aux_eq_lem_13766]
    refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun aux_sym_8036 => ?_)
    have hm := aux_eq_lem_16110 hb aux_sym_8036
    have hcard : #(aux_decl_288 (b o) (x o).1) = n₁ := by
      refine Eq.trans ?_ hn₁.symm
      rw [aux_eq_lem_5154, aux_eq_lem_5154, aux_eq_lem_12646 (b o) ((hx o).trans (hτ o).symm)]
    simp only [finset_aux, hm, (h_step_10939 _ hcard).2.1]
    exact aux_lem_8135 (and_iff_left fun v => (h_step_10939 _ hcard).2.2 _).symm

theorem log_card_eq_lem_6 (φ : AuxNs2581 V) (h0 : T ≠ 0) (hb : ∀ x, T x ≠ 0 → ∀ v, b v (x v) = b o (x o))
    (wt : ∀ v, X v → ℝ) :
    φ.auxDef_2674 (aux_sym_10226 b o S m₀ T) (fun v a => wt v a.1) =
      φ.auxDef_2674 T fun v a => wt v a + if v = o ∧ b v a then φ.g S * Real.log (Fintype.card M) else 0 :=
  le_antisymm (log_card_le_lem_121 φ h0 hb wt) (log_card_le_lem_84 φ h0 hb wt)

end aux_sym_4249.AuxNs65.AuxNs1256
