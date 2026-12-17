module

public import Proofs.Matrix.MatrixDistNormLe3

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs1314

variable {P : Type} [Fintype P]

def AuxNs74 (a : aux_sym_10314) (n : P → ∀ v, a.X v) (c : P → ℚ) : Prop := ∀ x, a.T x = ∑ p, aux_sym_4076 (x = n p) * c p

theorem AuxNs74.aux_sym_4418 {a b : aux_sym_10314} {n : P → ∀ v, a.X v} {n' : P → ∀ v, b.X v} {c : P → ℚ}
    (ha : AuxNs74 a n c) (hb : AuxNs74 b n' c)
    (h : ∀ v p p', (∀ v', b.y v' = a.y v → n' p v' = n' p' v') → n p v = n p' v)
    (hw : ∀ p, a.aux_decl_350 (n p) ≤ b.aux_decl_350 (n' p)) : a.aux_sym_7606 b := by
  unfold AuxNs74 at ha hb
  let R : a.V → (∀ v, a.X v) → (∀ v, b.X v) → Prop := fun v x x' =>
    ∃ p, x v = n p v ∧ ∀ v', b.y v' = a.y v → x' v' = n' p v'
  have key : ∀ x p, (∀ v, R v x (n' p)) ↔ x = n p := fun x p =>
    ⟨fun hx => funext fun v => by
      obtain ⟨q, hq, hq'⟩ := hx v
      exact hq.trans (h v q p fun v' hv' => (hq' v' hv').symm),
     fun hx v => ⟨p, by rw [hx], fun _ _ => rfl⟩⟩
  refine Relation.ReflTransGen.single (aux_sym_10314.of_sum_lem_4
    (aux_mem_lem_2255 a.y R (fun v x₁ x₂ x₁' x₂' hx hx' => propext (exists_congr fun p =>
      and_congr (by rw [hx v rfl]) (forall₂_congr fun v' hv' => by rw [hx' v' hv'])))
      (P := fun x x' => ∀ v, R v x x') fun _ _ => Iff.rfl) (fun x => ?_) fun x x' hT hK => ?_)
  · simp_rw [ha x, hb, mul_sum, mul_left_comm (aux_sym_4076 (∀ v, R v x _))]
    rw [sum_comm]
    simp_rw [sum_eq_lem_27, key]
  · rw [hb] at hT
    obtain ⟨p, -, hp⟩ := exists_ne_zero_of_sum_ne_zero hT
    obtain rfl : x' = n' p := aux_iff_lem_373.1 (left_ne_zero_of_mul hp)
    obtain rfl := (key x p).1 (aux_iff_lem_373.1 hK)
    exact hw p

theorem AuxNs74.aux_sym_5038 {a : aux_sym_10314} {n : P → ∀ v, a.X v} {c : P → ℚ} (ha : AuxNs74 a n c) {M Q : Type}
    [Fintype M] [Fintype Q] [DecidableEq Q] (v₀ : a.V) (r : a.X v₀ → M) (q : Q → AuxNs119) :
    AuxNs74 (a.aux_sym_5038 v₀ r q) (fun p => Sum.rec (n p) fun _ => r (n p v₀)) c := by
  intro z
  dsimp only [aux_sym_10314.aux_sym_5038]
  rw [aux_eq_lem_3408]
  refine (congrArg (aux_sym_4076 _ * ·) (ha _)).trans ?_
  rw [mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [← mul_assoc, ← aux_eq_lem_3210]
  exact congrArg (fun S => aux_sym_4076 S * c p) (propext ⟨fun ⟨hq, hz⟩ => funext fun t =>
    t.rec (congrFun hz) fun k => (hq k).trans (congrArg r (congrFun hz v₀)),
    by rintro rfl; exact ⟨fun _ => rfl, rfl⟩⟩)

variable {A ι κ : Type} [Fintype A] [Fintype ι] [Fintype κ]

omit [Fintype A] in
private theorem aux_eq_lem_651 {a : ι → aux_sym_340 A} {ψ : ∀ i, A → ∀ l, (a i).X l}
    (h : ∀ i ω x, (a i).T ω x = aux_sym_4076 (x = ψ i ω)) (α : ι × A) (z) :
    (aux_sym_340.aux_sym_7739 a).T α z = aux_sym_4076 (z = aux_sym_340.aux_sym_240 a α.1 (ψ α.1 α.2)) := by
  simp only [aux_sym_340.sum_eq_lem_139, h, mul_comm (aux_sym_4076 (z = _)), sum_eq_lem_27]

theorem of_matrix_lem_268 (s : ℝ) {b : κ → aux_sym_340 A} {a : ι → aux_sym_340 A} {φ : ∀ k, A → ∀ l, (b k).X l}
    {ψ : ∀ i, A → ∀ l, (a i).X l} (hb : ∀ k ω x, (b k).T ω x = aux_sym_4076 (x = φ k ω))
    (ha : ∀ i ω x, (a i).T ω x = aux_sym_4076 (x = ψ i ω)) (m : Matrix κ ι ℚ) :
    AuxNs74 (aux_sym_5631 s b a m)
      (fun p : κ × ι × A =>
        Sum.rec (aux_sym_340.aux_sym_240 b p.1 (φ p.1 p.2.2)) (aux_sym_340.aux_sym_240 a p.2.1 (ψ p.2.1 p.2.2)))
      fun p => m p.1 p.2.1 := by
  classical
  intro x
  have hx : ∀ (E : ∀ l, (aux_sym_340.aux_sym_7739 b).X l) (F : ∀ l, (aux_sym_340.aux_sym_7739 a).X l),
      aux_sym_4076 (x = Sum.rec E F) = aux_sym_4076 ((fun l => x (Sum.inl l)) = E) *
        aux_sym_4076 ((fun l => x (Sum.inr l)) = F) := fun E F => by
    rw [← aux_eq_lem_3210]
    exact congrArg aux_sym_4076 (propext ⟨by rintro rfl; exact ⟨rfl, rfl⟩,
      fun ⟨h1, h2⟩ => funext fun t => t.rec (congrFun h1) (congrFun h2)⟩)
  simp_rw [hx]
  simp only [aux_sym_5631, aux_sym_10314.up, aux_sym_307, Fintype.sum_prod_type, ite_mul, zero_mul, sum_ite_eq, mem_univ,
    ite_true]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun ω _ =>
    (congrArg₂ (fun u v => m k i * u * v) (aux_eq_lem_651 hb (k, ω) fun l => x (Sum.inl l))
      (aux_eq_lem_651 ha (i, ω) fun l => x (Sum.inr l))).trans (by ring)

end aux_sym_4249.AuxNs65.AuxNs1314
