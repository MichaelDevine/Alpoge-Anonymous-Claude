module

public import Proofs.Topology.TendstoNhdsFilter6
public import Proofs.Topology.EventuallyFilterExp3

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

open AuxNs1051

namespace AuxNs2925

variable {Q : Type} [Fintype Q] [DecidableEq Q] {m h k q j : ℕ}

omit [Fintype Q] in
theorem aux_lem_24812 (B : Fin j → (aux_sym_340 (2 * m * h) → Fin k → Q) → ℚ)
    (z : aux_sym_6503 m → Fin j → (aux_sym_340 (2 * m * h) → Fin k → Q) × (Bool → Fin (h * k * q) → Q)) :
    aux_decl_529 (X := fun _ _ => _) (fun i => auxDef_2991 q (B i)) z =
      aux_decl_529 (X := fun _ _ => Fin k → Q) B (fun e i => (z (auxDef_7965 (aux_decl_670 e)) i).1 e) *
        aux_sym_9569 j (aux_decl_431 m (Fin (h * k * q) → Q)) fun v i => (z v i).2 :=
  prod_mul_distrib

theorem aux_eq_lem_5835 {A : Type} [DecidableEq A] (z : aux_sym_6503 m → Fin j → Bool → A) :
    aux_sym_9569 j (aux_decl_431 m A) z = if ∀ e, (fun i => z (auxDef_5503 m e false) i e) = fun i => z (auxDef_5503 m e true) i e then 1
      else 0 := by
  simp only [aux_sym_9569, aux_decl_431, aux_decl_662, funext_iff]
  split_ifs with h
  · exact prod_eq_one fun i _ => ite_eq_left fun e => h e i
  · obtain ⟨i, hi⟩ := not_forall.1 (mt forall_comm.1 h)
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem sum_le_lem_48 {L : Fin 3 → (aux_sym_7379 → Q) → ℚ} {e b : ℝ} (hL : AuxStruct11 L e b) (A A' : ℕ) (θ : ℝ) :
    ∃ (θ₁ : ℝ) (Z : (aux_sym_6503 m → Fin j → (aux_sym_340 (2 * m * h) → Fin k → Q) × (Bool → Fin (h * k * q) → Q)) → ℤ), ∀ z,
      |θ * aux_sym_9569 j (auxDef_2991 q (aux_sym_51 (2 * m * h) (Fin k → Q))) z - θ₁ * ∑ τ ∈ aux_sym_4773 (2 * m * h) k j A A',
        (aux_decl_529 (X := fun _ _ => _) (fun i => auxDef_2991 q (aux_sym_55 L (τ i))) z : ℝ) - Z z| ≤
      1 / 2 ^ A + 3 ^ (j * k * (2 * m * h) ^ 2) * e ^ A' * b ^ (j * k * (2 * m * h) ^ 2 - A') := by
  obtain ⟨θ₁, Z, aux_sym_5944⟩ := aux_decl_412 L hL (2 * m * h) k j A A' θ
  refine ⟨θ₁, fun z => if aux_sym_9569 j (aux_decl_431 m (Fin (h * k * q) → Q)) (fun v i => (z v i).2) = 1 then
    Z fun e i => (z (auxDef_7965 (aux_decl_670 e)) i).1 e else 0, fun z => ?_⟩
  have hz := aux_sym_5944 fun e i => (z (auxDef_7965 (aux_decl_670 e)) i).1 e
  simp only [aux_eq_lem_10077 j (auxDef_2991 q _), aux_lem_24812, ← aux_eq_lem_10077]
  by_cases h1 : aux_sym_9569 j (aux_decl_431 m (Fin (h * k * q) → Q)) (fun v i => (z v i).2) = 1
  · simpa only [h1, mul_one, ite_true] using hz
  · have h0 : aux_sym_9569 j (aux_decl_431 m (Fin (h * k * q) → Q)) (fun v i => (z v i).2) = 0 := by
      rw [aux_eq_lem_5835] at h1 ⊢
      exact ite_eq_right fun h => h1 (ite_eq_left h)
    refine le_trans ?_ ((abs_nonneg _).trans hz)
    simp [h0]

theorem sum_eq_lem_93 {g A A' M : ℕ} {τ : Fin j → AuxNs4497 g k} (hτ : τ ∈ aux_sym_4773 g k j A A')
    (hM : M + A + A' ≤ j * k * g ^ 2) :
    ∃ ω : Fin j → AuxNs3697 g k, (∀ i, (ω i).1.1 = τ i) ∧ ∑ i, aux_decl_288 (ω i) = M := by
  obtain ⟨-, hsum, h2, h1⟩ := mem_filter.1 hτ
  have h_step_25190 : ∑ i, ∑ s, (τ i s 0 : ℕ) + ∑ i, ∑ s, (τ i s 1 : ℕ) + ∑ i, ∑ s, (τ i s 2 : ℕ) = j * k * g ^ 2 := by
    simp only [Fin.sum_univ_three] at hsum
    simp only [← sum_add_distrib, hsum, sum_const, card_univ, card_eq_lem_26, smul_eq_mul, Fintype.card_fin]
    ring
  obtain ⟨μ, hμ, hM'⟩ := sum_le_lem_280 (M := M) (fun p : Fin j × AuxNs2966 g => (τ p.1 p.2 0 : ℕ))
    (by rw [Fintype.sum_prod_type]; dsimp only; omega)
  refine ⟨fun i => ⟨(τ i, fun s => ⟨μ (i, s), (hμ (i, s)).trans_lt (τ i s 0).2⟩), fun s => hμ (i, s)⟩,
    fun _ => rfl, ?_⟩
  rw [← hM', Fintype.sum_prod_type]
  rfl

theorem exp_log_le_lem_58 (g k j A A' : ℕ) : (#(aux_sym_4773 g k j A A') : ℝ) ≤ Real.exp (3 * g ^ 2 * Real.log (k + 1) * j) := by
  have : #(aux_sym_4773 g k j A A') ≤ (k + 1) ^ (3 * g ^ 2 * j) := (card_le_univ _).trans_eq (by simp [← pow_mul])
  refine le_trans (by exact_mod_cast this : _ ≤ ((k : ℝ) + 1) ^ (3 * g ^ 2 * j)) (le_of_eq ?_)
  rw [← Real.exp_log (by positivity : (0 : ℝ) < (k + 1) ^ (3 * g ^ 2 * j)), Real.log_pow]
  congr 1
  push_cast
  ring

theorem aux_eq_lem_10732 {g : ℕ} {A B : Type} [DecidableEq A] [DecidableEq B] {f : A → B} (hf : Function.Injective f)
    (x : aux_sym_340 g → A) : aux_sym_51 g B (fun e => f (x e)) = aux_sym_51 g A x := by
  simp only [aux_sym_51, hf.eq_iff]

theorem aux_exists_lem_350 [Nonempty Q] {ϱ n : ℕ} (hn : n ≤ h * k * j) :
    ∃ r : (Fin n → (aux_sym_340 (2 * m) → Fin ϱ → Q) × (Bool → Fin (ϱ * q) → Q)) →
        Fin j → (aux_sym_340 (2 * m * h) → Fin (k * ϱ) → Q) × (Bool → Fin (h * (k * ϱ) * q) → Q),
      ∀ x, aux_sym_9569 n (aux_decl_205 m (Fin ϱ → Q) (Fin (ϱ * q) → Q)) x =
        aux_sym_9569 j (auxDef_2991 q (aux_sym_51 (2 * m * h) (Fin (k * ϱ) → Q))) fun v => r (x v) := by
  obtain ⟨r, hr⟩ := aux_eq_lem_7179 (Q := Fin ϱ → Q) (a := 2 * m) hn
  obtain ⟨f⟩ : Nonempty ((Fin k → Fin ϱ → Q) ↪ (Fin (k * ϱ) → Q)) :=
    Function.Embedding.nonempty_of_card_le (by simp [← pow_mul, mul_comm])
  obtain ⟨φ⟩ : Nonempty ((Fin n → Fin (ϱ * q) → Q) ↪ (Fin j → Fin (h * (k * ϱ) * q) → Q)) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    simp only [Fintype.card_pi, prod_const, card_univ, Fintype.card_fin, ← pow_mul]
    refine Nat.pow_le_pow_right Fintype.card_pos ((Nat.mul_le_mul_left _ hn).trans_eq ?_)
    ring
  refine ⟨fun w i => (fun e => f (r e (fun t => (w t).1 (aux_decl_670 e)) i), fun b => φ (fun t => (w t).2 b) i),
    fun x => ?_⟩
  have hsrc : aux_sym_9569 n (aux_decl_205 m (Fin ϱ → Q) (Fin (ϱ * q) → Q)) x =
      aux_sym_9569 n (aux_sym_51 (2 * m) (Fin ϱ → Q)) (fun e t => (x (auxDef_7965 e) t).1 e) *
        aux_sym_9569 n (aux_decl_431 m (Fin (ϱ * q) → Q)) fun v t => (x v t).2 := prod_mul_distrib
  rw [hsrc, aux_eq_lem_10077 j, aux_lem_24812, hr, aux_eq_lem_5835, aux_eq_lem_5835]
  congr 1
  · exact prod_congr rfl fun i _ => (aux_eq_lem_10732 f.injective _).symm
  · exact if_congr (forall_congr' fun e => φ.injective.eq_iff.symm) rfl rfl

end AuxNs2925

end aux_sym_4249
