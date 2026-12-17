module

public import Proofs.Polynomial.PolyMatrixEuclideanEq

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs1314

variable {P : Type} [Fintype P]

def AuxNs74 (a : aux_sym_10314) (n : P → ∀ v, a.X v) (c : P → ℚ) : Prop := ∀ x, a.T x = ∑ p, aux_sym_4076 (x = n p) * c p

theorem AuxNs74.aux_sym_4418 {a b : aux_sym_10314} {n : P → ∀ v, a.X v} {n' : P → ∀ v, b.X v} {c : P → ℚ} (ha : AuxNs74 a n c)
    (hb : AuxNs74 b n' c) (h : ∀ v p p', (∀ v', b.y v' = a.y v → n' p v' = n' p' v') → n p v = n p' v)
    (hw : ∀ p, a.aux_decl_350 (n p) ≤ b.aux_decl_350 (n' p)) : a.aux_sym_7606 b := by
  let R (v : a.V) (x : ∀ v, a.X v) (x' : ∀ v, b.X v) : Prop :=
    ∃ p, x v = n p v ∧ ∀ v', b.y v' = a.y v → x' v' = n' p v'
  have hR (x p) : (∀ v, R v x (n' p)) ↔ x = n p :=
    ⟨fun H => funext fun v => let ⟨p', h₁, h₂⟩ := H v; h₁.trans (h v p p' h₂).symm,
      fun H v => ⟨p, congrFun H v, fun _ _ => rfl⟩⟩
  refine (aux_sym_10314.of_sum_lem_4 (aux_mem_lem_2255 a.y R (fun v _ _ _ _ h₁ h₂ => propext (exists_congr fun p => ?_))
    fun _ _ => Iff.rfl) (fun x => ?_) fun x x' h₀ hK => ?_).aux_sym_4418
  · rw [h₁ v rfl]
    exact and_congr_right fun _ => forall₂_congr fun v' hv' => by rw [h₂ v' hv']
  · simp only [ha x, hb _, mul_sum]
    rw [sum_comm]
    simp only [mul_left_comm (aux_sym_4076 (∀ v, R v x _)), sum_eq_lem_27, hR]
  · obtain ⟨p, -, hp⟩ := exists_ne_zero_of_sum_ne_zero (hb x' ▸ h₀)
    obtain rfl := aux_iff_lem_373.1 (left_ne_zero_of_mul hp)
    obtain rfl := (hR x p).1 (aux_iff_lem_373.1 hK)
    exact hw p

theorem AuxNs74.aux_sym_5038 {a : aux_sym_10314} {n : P → ∀ v, a.X v} {c : P → ℚ} (ha : AuxNs74 a n c) {M Q : Type} [Fintype M] [Fintype Q]
    [DecidableEq Q] (v₀ : a.V) (r : a.X v₀ → M) (q : Q → AuxNs119) :
    AuxNs74 (a.aux_sym_5038 v₀ r q) (fun p => Sum.rec (n p) fun _ => r (n p v₀)) c := fun z => by
  refine (aux_eq_lem_3408 _).trans ((congrArg _ (ha _)).trans ((mul_sum ..).trans (sum_congr rfl fun p _ => ?_)))
  refine (mul_assoc ..).symm.trans (congrArg (· * _) ((aux_eq_lem_3210 _ _).symm.trans (congrArg aux_sym_4076 (propext ?_))))
  refine ⟨fun h => funext ?_, ?_⟩
  · rintro (v | u)
    exacts [congrFun h.2 v, (h.1 u).trans (congrArg r (congrFun h.2 v₀))]
  · rintro rfl
    exact ⟨fun _ => rfl, rfl⟩

variable {A ι κ : Type} [Fintype A] [Fintype ι] [Fintype κ]

omit [Fintype A] in
private theorem aux_eq_lem_651 {a : ι → aux_sym_340 A} {ψ : ∀ i, A → ∀ l, (a i).X l} (h : ∀ i ω x, (a i).T ω x = aux_sym_4076 (x = ψ i ω))
    (α : ι × A) (z) : (aux_sym_340.aux_sym_7739 a).T α z = aux_sym_4076 (z = aux_sym_340.aux_sym_240 a α.1 (ψ α.1 α.2)) := by
  simp only [aux_sym_340.sum_eq_lem_139, h, mul_comm (aux_sym_4076 (z = _)), sum_eq_lem_27]

theorem of_matrix_lem_268 (s : ℝ) {b : κ → aux_sym_340 A} {a : ι → aux_sym_340 A} {φ : ∀ k, A → ∀ l, (b k).X l}
    {ψ : ∀ i, A → ∀ l, (a i).X l} (hb : ∀ k ω x, (b k).T ω x = aux_sym_4076 (x = φ k ω))
    (ha : ∀ i ω x, (a i).T ω x = aux_sym_4076 (x = ψ i ω)) (m : Matrix κ ι ℚ) :
    AuxNs74 (aux_sym_5631 s b a m)
      (fun p : κ × ι × A => Sum.rec (aux_sym_340.aux_sym_240 b p.1 (φ p.1 p.2.2)) (aux_sym_340.aux_sym_240 a p.2.1 (ψ p.2.1 p.2.2)))
      fun p => m p.1 p.2.1 := fun z => by
  classical
  have key (k i ω) : aux_sym_4076 (z = Sum.rec (aux_sym_340.aux_sym_240 b k (φ k ω)) (aux_sym_340.aux_sym_240 a i (ψ i ω))) =
      (aux_sym_340.aux_sym_7739 b).T (k, ω) (fun l => z (.inl l)) * (aux_sym_340.aux_sym_7739 a).T (i, ω) fun l => z (.inr l) := by
    refine Eq.trans ?_ ((aux_eq_lem_3210 _ _).trans (congrArg₂ (· * ·) (aux_eq_lem_651 hb _ _) (aux_eq_lem_651 ha _ _)).symm)
    refine congrArg aux_sym_4076 (propext ⟨?_, fun h => funext ?_⟩)
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro (l | l)
      exacts [congrFun h.1 l, congrFun h.2 l]
  simp only [aux_sym_5631, aux_sym_10314.up, aux_sym_307, Fintype.sum_prod_type, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  exact sum_congr rfl fun k _ => sum_comm.trans (sum_congr rfl fun i _ => sum_congr rfl fun ω _ =>
    (mul_assoc ..).trans ((mul_comm ..).trans (congrArg (· * m k i) (key k i ω).symm)))

end aux_sym_4249.AuxNs65.AuxNs1314
