module

public import Proofs.Polynomial.PolyFilterExp2
import Proofs.Topology.TendstoNhdsFilterLe21

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs1256
variable {V M : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype M]
  [DecidableEq M]

set_option linter.unusedSectionVars false

theorem aux_lem_8135 {α : Type} {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) {a b : α} :
    ite p a b = ite q a b :=
  if_congr h rfl rfl

theorem aux_lem_22188 {p : Prop} {_ : Decidable p} {a : ℚ} (h : ite p a 0 ≠ 0) : p :=
  (ite_ne_right_iff.1 h).1

def aux_sym_10226 (b : ∀ v, X v → Bool) (o : V) (S : Finset V) (m₀ : M) (T : (∀ v, X v) → ℚ)
    (z : ∀ v, X v × M) : ℚ :=
  T (fun v => (z v).1) * if b o (z o).1 then finset_aux S fun v => (z v).2 else
    if ∀ v, (z v).2 = m₀ then 1 else 0

private def aux_decl_288 {A : Type} {n : ℕ} (b : A → Bool) (a : Fin n → A) : Finset (Fin n) :=
  {i | b (a i)}

private theorem aux_lem_172 (m₀ : M) (n n₁ : ℕ) :
    ∃ (enc : Finset (Fin n) → (Fin n → M) → Fin n₁ → M)
      (dec : Finset (Fin n) → (Fin n₁ → M) → Fin n → M),
      ∀ P, #P = n₁ → (∀ μ μ', enc P μ = enc P μ' ↔ ∀ i ∈ P, μ i = μ' i) ∧
        (∀ ν ν', (∀ i ∈ P, dec P ν i = dec P ν' i) ↔ ν = ν') ∧ ∀ ν, ∀ i ∉ P, dec P ν i = m₀ := by
  classical
  refine ⟨fun P μ j => if h : #P = n₁ then μ ((P.equivFinOfCardEq h).symm j) else m₀,
    fun P ν i => if h : #P = n₁ then (if hi : i ∈ P then ν (P.equivFinOfCardEq h ⟨i, hi⟩) else m₀)
      else m₀, fun P hP => ?_⟩
  simp only [dif_pos hP, funext_iff]
  refine ⟨fun μ μ' => ⟨fun h i hi => by simpa using h (P.equivFinOfCardEq hP ⟨i, hi⟩),
    fun h j => h _ ((P.equivFinOfCardEq hP).symm j).2⟩, fun ν ν' => ⟨fun h j => ?_,
    fun h i _ => by simp [h]⟩, fun ν i hi => by simp [hi]⟩
  simpa using h _ ((P.equivFinOfCardEq hP).symm j).2

variable {b : ∀ v, X v → Bool} {o : V} {S : Finset V} {m₀ : M} {T : (∀ v, X v) → ℚ} {n : ℕ}

private theorem aux_eq_lem_13766 (z : ∀ v, Fin n → X v × M) :
    aux_sym_9569 n (aux_sym_10226 b o S m₀ T) z = aux_sym_9569 n T (fun v i => (z v i).1) *
      if (∀ u ∈ S, ∀ v ∈ S, ∀ i ∈ aux_decl_288 (b o) fun i => (z o i).1, (z u i).2 = (z v i).2) ∧
        ∀ v, ∀ i ∉ aux_decl_288 (b o) fun i => (z o i).1, (z v i).2 = m₀ then 1 else 0 := by
  simp only [aux_sym_9569, aux_sym_10226, finset_aux, prod_mul_distrib, aux_decl_288, mem_filter, mem_univ, true_and]
  congr 1
  split_ifs with hc
  · refine prod_eq_one fun i _ => ?_
    by_cases hi : b o (z o i).1
    · rw [ite_eq_left hi]; exact ite_eq_left fun u hu v aux_sym_6589 => hc.1 u hu v aux_sym_6589 i hi
    · rw [ite_eq_right hi]; exact ite_eq_left fun v => hc.2 v i hi
  · by_contra h
    have h' := fun i => prod_ne_zero_iff.1 h i (mem_univ i)
    refine hc ⟨fun u hu v aux_sym_6589 i hi => ?_, fun v i hi => ?_⟩
    · have := h' i; rw [ite_eq_left hi] at this; exact aux_lem_22188 this u hu v aux_sym_6589
    · have := h' i; rw [ite_eq_right hi] at this; exact aux_lem_22188 this v

private theorem aux_eq_lem_16110 (hb : ∀ x, T x ≠ 0 → ∀ v, b v (x v) = b o (x o)) {x : ∀ v, Fin n → X v}
    (hx : aux_sym_9569 n T x ≠ 0) (v : V) : aux_decl_288 (b v) (x v) = aux_decl_288 (b o) (x o) := by
  unfold aux_decl_288
  exact filter_congr fun i _ => by rw [hb _ (prod_ne_zero_iff.1 hx i (mem_univ i)) v]

private theorem log_card_eq_lem_2 (φ : AuxNs2581 V) (wt : ∀ v, X v → ℝ) {τ : ∀ v, X v → ℕ}
    {x : ∀ v, Fin n → X v} (h : ∀ v, aux_sym_4293 (fun a => a) (x v) = τ v) :
    sumDef_80 (fun v a => wt v a + if v = o ∧ b v a then φ.g S * Real.log (Fintype.card M) else 0) τ =
      sumDef_80 wt τ + #(aux_decl_288 (b o) (x o)) * (φ.g S * Real.log (Fintype.card M)) := by
  rw [sum_eq_lem_371 _ h, sum_eq_lem_371 _ h]
  simp only [sum_add_distrib]
  congr 1
  rw [sum_eq_single o (fun v _ aux_sym_6589 => by simp [aux_sym_6589]) (by simp)]
  simp [aux_decl_288, ← sum_filter]

private theorem aux_lem_25461 [Nonempty M] (φ : AuxNs2581 V) {Y : V → Type} [∀ v, Fintype (Y v)]
    {R : (∀ v, Y v) → ℚ} (h : R ≠ 0) (k : ℕ) : φ.val (aux_sym_6806 R (finset_aux (A := Fin k → M) S)) =
      φ.val R + k * (φ.g S * Real.log (Fintype.card M)) := by
  rw [φ.unit S h, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]; ring

private theorem aux_eq_lem_7420 {A B : Type} [Fintype A] [Fintype B] (f : A → B) (c : B → Bool)
    {a a' : Fin n → A} (h : aux_sym_4293 (fun x => x) a = aux_sym_4293 (fun x => x) a') :
    #(aux_decl_288 c fun i => f (a i)) = #(aux_decl_288 c fun i => f (a' i)) := by
  have := congrFun (aux_eq_lem_12646 (fun x => c (f x)) h) true
  unfold aux_sym_4293 at this; unfold aux_decl_288; convert this

theorem aux_ne_zero_lem_773 (h0 : T ≠ 0) : aux_sym_10226 b o S m₀ T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  exact Function.ne_iff.2 ⟨fun v => (x v, m₀), by simpa [aux_sym_10226, finset_aux] using hx⟩

theorem log_card_eq_lem_6 (φ : AuxNs2581 V) (h0 : T ≠ 0) (hb : ∀ x, T x ≠ 0 → ∀ v, b v (x v) = b o (x o))
    (wt : ∀ v, X v → ℝ) :
    φ.auxDef_2674 (aux_sym_10226 b o S m₀ T) (fun v a => wt v a.1) =
      φ.auxDef_2674 T fun v a => wt v a + if v = o ∧ b v a then φ.g S * Real.log (Fintype.card M)
        else 0 := by
  classical
  haveI : Nonempty M := ⟨m₀⟩
  refine le_antisymm (φ.aux_le_lem_2066 (aux_ne_zero_lem_773 h0) fun n σ hσ => ?_)
    (φ.aux_le_lem_2066 h0 fun n τ hτ => ?_)
  · obtain ⟨z, hz⟩ := Function.ne_iff.1 hσ
    have hzt := aux_eq_lem_15171 hz
    have hx : ∀ v, aux_sym_4293 (fun a => a) (fun i => (z v i).1) = aux_sym_4293 Prod.fst (z v) := fun _ => rfl
    rw [aux_eq_lem_1556 _ _ hzt, aux_eq_lem_13766] at hz
    have hK : aux_decl_365 (fun _ a => a) T n (fun v => aux_sym_4293 Prod.fst (z v)) ≠ 0 :=
      Function.ne_iff.2 ⟨_, by rw [aux_eq_lem_1556 _ _ hx]; exact left_ne_zero_of_mul hz⟩
    obtain ⟨enc, dec, h_step_10939⟩ := aux_lem_172 m₀ n #(aux_decl_288 (b o) fun i => (z o i).1)
    have := φ.mono (aux_lem_8329 (R := aux_decl_365 (fun _ a => a) (aux_sym_10226 b o S m₀ T) n σ)
      (T := aux_sym_6806 (aux_decl_365 (fun _ a => a) T n fun v => aux_sym_4293 Prod.fst (z v)) (finset_aux (A := Fin _ → M) S))
      (fun v a => (fun i => (a i).1, enc (aux_decl_288 (b v) fun i => (a i).1) fun i => (a i).2))
      (fun v a => aux_sym_4293 (fun a => a) a = σ v ∧ ∀ i ∉ aux_decl_288 (b v) (fun i => (a i).1), (a i).2 = m₀)
      (fun y hy => ?hR) (fun y hy => ?h_step_12408)) hσ
    case hR =>
      simp only [aux_sym_6806]
      rw [aux_eq_lem_1556 _ _ fun v => (hy v).1, aux_eq_lem_13766,
        aux_eq_lem_1556 (fun _ a => a) T (z := fun v i => (y v i).1)
          fun v => aux_eq_lem_12646 Prod.fst ((hy v).1.trans (hzt v).symm)]
      refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun h_step_15993 => ?_)
      have hm := aux_eq_lem_16110 hb h_step_15993
      have hc := h_step_10939 _ (aux_eq_lem_7420 Prod.fst (b o) ((hy o).1.trans (hzt o).symm))
      unfold finset_aux; beta_reduce
      refine aux_lem_8135 ⟨fun h u hu v aux_sym_6589 => ?_, fun h => ⟨fun u hu v aux_sym_6589 => ?_,
        fun v i hi => (hy v).2 i (by rwa [hm v])⟩⟩
      · rw [hm u, hm v]; exact (hc.1 _ _).2 (h.1 u hu v aux_sym_6589)
      · have := h u hu v aux_sym_6589; rw [hm u, hm v] at this; exact (hc.1 _ _).1 this
    case h_step_12408 =>
      by_cases ht : ∀ v, aux_sym_4293 (fun a => a) (y v) = σ v
      · rw [aux_eq_lem_1556 _ _ ht, aux_eq_lem_13766]
        by_cases h_step_15993 : aux_sym_9569 n T (fun v i => (y v i).1) = 0
        · rw [h_step_15993, zero_mul]
        refine mul_eq_zero_of_right _ (ite_eq_right fun h => hy fun v => ⟨ht v, fun i hi => ?_⟩)
        exact h.2 v i (by rwa [← aux_eq_lem_16110 hb h_step_15993 v])
      · exact aux_eq_zero_lem_478 _ _ ht
    refine le_trans ?_ (φ.aux_le_lem_2868 (fun _ a => a) _ T n _ hK)
    rw [aux_lem_25461 φ hK] at this
    rw [log_card_eq_lem_2 φ wt hx, sum_eq_lem_371 _ hzt, sum_eq_lem_371 wt hx]
    linarith
  · obtain ⟨z, hz⟩ := Function.ne_iff.1 hτ
    have hzt := aux_eq_lem_15171 hz
    obtain ⟨enc, dec, h_step_10939⟩ := aux_lem_172 m₀ n #(aux_decl_288 (b o) (z o))
    refine Eq.trans_le ?eq (φ.le_of_sum_lem_20
      (R := aux_sym_6806 (aux_decl_365 (fun _ a => a) T n τ) (finset_aux (A := Fin #(aux_decl_288 (b o) (z o)) → M) S))
      (fun v a i => (a.1 i, dec (aux_decl_288 (b v) a.1) a.2 i)) (fun v a => aux_sym_4293 (fun a => a) a.1 = τ v)
      (fun x hx => ?hR) (fun x hx => ?h_step_12408) (fun x hx => (sum_eq_lem_371 wt hx).le)
      (aux_ne_zero_lem_132 hτ (ne_zero_of_finset_lem_31 S)))
    case eq => rw [log_card_eq_lem_2 φ wt hzt, aux_lem_25461 φ hτ]; ring
    case hR =>
      simp only [aux_sym_6806]
      rw [aux_eq_lem_1556 _ _ hx, aux_eq_lem_13766]
      dsimp only
      refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun h0x => ?_)
      have hm := aux_eq_lem_16110 hb h0x
      have hc := h_step_10939 _ (aux_eq_lem_7420 (fun a => a) (b o) (Eq.trans (hx o) (hzt o).symm))
      unfold finset_aux; beta_reduce
      refine aux_lem_8135 ⟨fun h => ⟨fun u hu v aux_sym_6589 i _ => by rw [hm u, hm v, h u hu v aux_sym_6589],
        fun v i hi => by rw [hm v]; exact hc.2.2 _ i hi⟩, fun h u hu v aux_sym_6589 => (hc.2.1 _ _).1 ?_⟩
      intro i hi
      have := h.1 u hu v aux_sym_6589 i hi
      rwa [hm u, hm v] at this
    case h_step_12408 =>
      simp only [aux_sym_6806]
      rw [aux_eq_zero_lem_478 _ _ hx, zero_mul]

end aux_sym_4249.AuxNs65.AuxNs1256
