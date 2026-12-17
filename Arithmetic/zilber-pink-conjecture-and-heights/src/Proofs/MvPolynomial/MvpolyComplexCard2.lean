import Proofs.MvPolynomial.MvpolyIdealComplexLe2

set_option autoImplicit false
set_option synthInstance.maxSize 99999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace aux_sym_4729.Z.AuxNs2607
open MvPolynomial aux_sym_4729.K AuxNs924
open scoped Classical
variable {κ τ : Type} [Fintype κ] [Fintype τ] {N : ℕ}

def ext (S : Set κ) (μ : aux_sym_5412 S N) : aux_sym_5412 κ N := fun j => if h : j ∈ S then μ ⟨j, h⟩ else 0
def mvpolyComplexEvalDef_21 (V : (κ → ℂ) → Prop) (g a b : MvPolynomial κ ℂ) (S : Set κ) (e : Fin N → MvPolynomial S ℂ) : Prop := ∀ y z, V y →
  ¬ eval y b = 0 → z * eval y b = eval y a * eval y g → z ^ N + ∑ i : Fin N, eval (y ∘ Subtype.val) (e i) * z ^ i.1 = 0
abbrev aux_sym_2554 (κ τ : Type) (N : ℕ) := (aux_sym_5412 κ N → ℂ) × (aux_sym_5412 κ N → ℂ) × (τ → Fin N → aux_sym_5412 κ N → ℂ)
theorem aux_sym_10326 (o : aux_sym_6058 N) (hκ : Fintype.card κ ≤ N) (hτ : Fintype.card τ ≤ N) {V : (κ → ℂ) → Prop} (hV : aux_sym_7604 N V) {g : MvPolynomial κ ℂ}
    (hg : AuxNs30 N g) (S : Set κ) (t : τ) : aux_sym_7604 (A 1 N) fun p : Unit × aux_sym_2554 κ τ N =>
      mvpolyComplexEvalDef_21 V g (aux_sym_9551 p.2.1) (aux_sym_9551 p.2.2.1) S fun i => aux_sym_9551 (p.2.2.2 t i ∘ ext S) := by
  have : aux_sym_2733 (aux_sym_4813 o) (Fintype.card κ) 0 := ⟨hκ⟩
  have : aux_sym_2733 (aux_sym_4813 o) (Fintype.card τ) 0 := ⟨hτ⟩
  have := (aux_sym_7622.aux_decl_157 (s := aux_sym_4813 o) hV).comp
  have := aux_sym_360.aux_sym_1783 (s := aux_sym_4813 o) hg
  unfold mvpolyComplexEvalDef_21
  exact aux_lem_3209 o
theorem aux_sym_7297 (o : aux_sym_6058 N) (hκ : Fintype.card κ ≤ N) (hτ : Fintype.card τ ≤ N) {V : (κ → ℂ) → Prop} (hV : aux_sym_7604 N V) :
    (aux_sym_7604 (A 1 N) fun p : Unit × aux_sym_2554 κ τ N => ∃ y, V y ∧ ¬ eval y (aux_sym_9551 p.2.1) * eval y (aux_sym_9551 p.2.2.1) = 0) ∧ aux_decl_368 ℂ (aux_sym_2554 κ τ N) ≤ A 1 N ∧
      N * N ≤ A 1 N := by
  have : aux_sym_2733 (aux_sym_4813 o) (Fintype.card κ) 0 := ⟨hκ⟩
  have : aux_sym_2733 (aux_sym_4813 o) (Fintype.card τ) 0 := ⟨hτ⟩
  have := (aux_sym_7622.aux_decl_157 (s := aux_sym_4813 o) hV).comp
  exact ⟨aux_lem_3209 o, aux_le_lem_3231 o _, aux_le_lem_3231 o _⟩
theorem aux_sym_216 (o : aux_sym_6058 N) (hκ : Fintype.card κ ≤ N) (hτ : Fintype.card τ ≤ N) {V : (κ → ℂ) → Prop} (hV : aux_sym_7604 N V)
    {g : τ → MvPolynomial κ ℂ} (hg : ∀ t, AuxNs30 N (g t)) (S : τ → Set κ) {a b : MvPolynomial κ ℂ} (ha : a.totalDegree ≤ N)
    (hb : b.totalDegree ≤ N) (e : ∀ t, Fin N → MvPolynomial (S t) ℂ) (he : ∀ t i, (e t i).totalDegree ≤ N)
    (n : ∃ y, V y ∧ ¬ eval y a * eval y b = 0) (h : ∀ t, mvpolyComplexEvalDef_21 V (g t) a b (S t) (e t)) :
    ∃ a b, AuxNs30 (A 4 N) a ∧ AuxNs30 (A 4 N) b ∧ (∃ y, V y ∧ ¬ eval y a * eval y b = 0) ∧
      ∀ t, ∃ e : Fin N → MvPolynomial (S t) ℂ, (∀ i, AuxNs30 (A 4 N) (e i)) ∧ mvpolyComplexEvalDef_21 V (g t) a b (S t) e := by
  obtain ⟨d, c, m⟩ := aux_sym_7297 o hκ hτ hV
  have l : ∀ j R, R ≤ A j R := fun j R => Function.id_le_iterate_of_id_le (fun n => (lt_ack_right 6 n).le) j R
  have u : ∀ R, aux_decl_368 ℂ Unit ≤ R := fun R => Fintype.card_empty.trans_le (Nat.zero_le _)
  obtain ⟨⟨x, ⟨x1, aux_sym_9368⟩, r⟩, -⟩ := AuxNs366.aux_lem_6471 Unit (aux_sym_2554 κ τ N) (A 1 N) (o.trans (l 1 N)) (u _) c (fun _ p => (∃ y, V y ∧
      ¬ eval y (aux_sym_9551 p.2.1) * eval y (aux_sym_9551 p.2.2.1) = 0) ∧ ∀ t, mvpolyComplexEvalDef_21 V (g t) (aux_sym_9551 p.2.1) (aux_sym_9551 p.2.2.1) (S t) fun i => aux_sym_9551 (p.2.2.2 t i ∘ ext (S t)))
    (fun _ _ _ _ q k => ⟨d _ _ _ _ q k.1, fun t => aux_sym_10326 o hκ hτ hV (hg t) (S t) t _ _ _ _ q (k.2 t)⟩) () ()
    (fun μ => a.coeff (aux_sym_1403 μ), fun μ => b.coeff (aux_sym_1403 μ), fun t i μ => (e t i).coeff (aux_sym_1403 fun j => μ j.1)) (by
      have : ∀ t i, aux_sym_9551 ((fun μ : aux_sym_5412 κ N => (e t i).coeff (aux_sym_1403 fun j : S t => μ j.1)) ∘ ext (S t)) = e t i := fun t i =>
        (congrArg aux_sym_9551 (funext fun μ => congrArg (fun ν => (e t i).coeff (aux_sym_1403 ν)) (funext fun j => dif_pos j.2))).trans (coeff_eq_of_mvpoly_lem_9 (he t i))
      simp only [coeff_eq_of_mvpoly_lem_9 ha, coeff_eq_of_mvpoly_lem_9 hb, this]
      exact ⟨n, h⟩)
  have s : auxDef_6426 ℂ (A 4 N) x := AuxNs366.aux_sym_8548.1 Unit (aux_sym_2554 κ τ N) (A 3 N) (o.trans (l 3 N)) (u _) (c.trans (l 2 _)) () x (fun j => j.elim) r
  have k := (Nat.mul_le_mul_right N hκ).trans (m.trans (l 3 _))
  exact ⟨_, _, of_card_lem_56 (fun μ => s (.inl (μ, ()))) k, of_card_lem_56 (fun μ => s (.inr (.inl (μ, ())))) k, x1, fun t =>
    ⟨_, fun i => of_card_lem_56 (fun μ => s (.inr (.inr (t, i, ext _ μ, ())))) ((Nat.mul_le_mul_right N (Fintype.card_subtype_le _)).trans k), aux_sym_9368 t⟩⟩

end aux_sym_4729.Z.AuxNs2607
