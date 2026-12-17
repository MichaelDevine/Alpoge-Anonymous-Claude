module

public import Proofs.Topology.NhdsFilterContinuous2
public import Proofs.Topology.EventuallyFilterExp8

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
        aux_sym_9569 j (aux_decl_431 m (Fin (h * k * q) → Q)) fun v i => (z v i).2 := by
  simp only [aux_decl_529, auxDef_2991, aux_sym_6806, push, aux_sym_9569, prod_mul_distrib]

theorem aux_eq_lem_5835 {A : Type} [DecidableEq A] (z : aux_sym_6503 m → Fin j → Bool → A) :
    aux_sym_9569 j (aux_decl_431 m A) z =
      if ∀ e, (fun i => z (auxDef_5503 m e false) i e) = fun i => z (auxDef_5503 m e true) i e then 1
      else 0 := by
  simp only [aux_sym_9569, aux_decl_431, aux_decl_662, funext_iff, forall_comm (α := Bool)]
  convert Fintype.prod_boole
  infer_instance

theorem sum_le_lem_48 {L : Fin 3 → (aux_sym_7379 → Q) → ℚ} {e b : ℝ} (hL : AuxStruct11 L e b) (A A' : ℕ) (θ : ℝ) :
    ∃ (θ₁ : ℝ)
      (Z : (aux_sym_6503 m → Fin j → (aux_sym_340 (2 * m * h) → Fin k → Q) × (Bool → Fin (h * k * q) → Q)) → ℤ),
      ∀ z,
      |θ * aux_sym_9569 j (auxDef_2991 q (aux_sym_51 (2 * m * h) (Fin k → Q))) z - θ₁ * ∑ τ ∈ aux_sym_4773 (2 * m * h) k j A A',
        (aux_decl_529 (X := fun _ _ => _) (fun i => auxDef_2991 q (aux_sym_55 L (τ i))) z : ℝ) - Z z| ≤
      1 / 2 ^ A + 3 ^ (j * k * (2 * m * h) ^ 2) * e ^ A' * b ^ (j * k * (2 * m * h) ^ 2 - A') := by
  obtain ⟨θ₁, Z, aux_sym_5944⟩ := AuxNs1051.aux_decl_412 _ hL (2 * m * h) k j A A' θ
  refine ⟨θ₁, fun z => if aux_sym_9569 j (aux_decl_431 m _) (fun v i => (z v i).2) = 1 then
    Z fun e i => (z (auxDef_7965 (aux_decl_670 e)) i).1 e else 0, fun z => ?_⟩
  have := (sum_nonneg fun _ _ => abs_nonneg _).trans hL.small
  have := hL.one_le
  simp only [aux_eq_lem_10077 j (auxDef_2991 _ _), aux_lem_24812, aux_eq_lem_5835]
  split_ifs <;> simp_all [← sum_mul, aux_eq_lem_10077]
  positivity

theorem sum_eq_lem_93 {g A A' M : ℕ} {τ : Fin j → AuxNs4497 g k} (hτ : τ ∈ aux_sym_4773 g k j A A')
    (hM : M + A + A' ≤ j * k * g ^ 2) :
    ∃ ω : Fin j → AuxNs3697 g k, (∀ i, (ω i).1.1 = τ i) ∧ ∑ i, aux_decl_288 (ω i) = M := by
  simp only [aux_sym_4773, mem_filter, mem_univ, true_and, Fin.sum_univ_three] at hτ
  obtain ⟨hk, h2, h1⟩ := hτ
  have e : ∑ i, ∑ s, ((τ i s 0 : ℕ) + τ i s 1 + τ i s 2) = j * k * g ^ 2 := by
    simp [hk]; ring
  simp only [sum_add_distrib] at e
  obtain ⟨μ, hμ, hM'⟩ := sum_le_lem_280 (fun p : Fin j × AuxNs2966 g => (τ p.1 p.2 0 : ℕ)) (M := M)
    (by simp only [Fintype.sum_prod_type]; omega)
  refine ⟨fun i => ⟨(τ i, fun s => ⟨μ (i, s), by have := hμ (i, s); have := (τ i s 0).2; omega⟩),
    fun s => hμ (i, s)⟩, fun _ => rfl, ?_⟩
  simpa [aux_decl_288, Fintype.sum_prod_type] using hM'

theorem exp_log_le_lem_58 (g k j A A' : ℕ) :
    (#(aux_sym_4773 g k j A A') : ℝ) ≤ Real.exp (3 * g ^ 2 * Real.log (k + 1) * j) := by
  calc (#(aux_sym_4773 g k j A A') : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ (3 * g ^ 2 * j) := by
        exact_mod_cast (card_le_univ _).trans (by simp [← pow_mul])
    _ = _ := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]; push_cast; ring_nf

theorem aux_eq_lem_10732 {g : ℕ} {A B : Type} [DecidableEq A] [DecidableEq B] {f : A → B}
    (hf : Function.Injective f)
    (x : aux_sym_340 g → A) : aux_sym_51 g B (fun e => f (x e)) = aux_sym_51 g A x := by
  simp only [aux_sym_51, hf.eq_iff]

theorem aux_exists_lem_350 [Nonempty Q] {ϱ n : ℕ} (hn : n ≤ h * k * j) :
    ∃ r : (Fin n → (aux_sym_340 (2 * m) → Fin ϱ → Q) × (Bool → Fin (ϱ * q) → Q)) →
        Fin j → (aux_sym_340 (2 * m * h) → Fin (k * ϱ) → Q) × (Bool → Fin (h * (k * ϱ) * q) → Q),
      ∀ x, aux_sym_9569 n (aux_decl_205 m (Fin ϱ → Q) (Fin (ϱ * q) → Q)) x =
        aux_sym_9569 j (auxDef_2991 q (aux_sym_51 (2 * m * h) (Fin (k * ϱ) → Q))) fun v => r (x v) := by
  obtain ⟨r₀, hr⟩ := aux_eq_lem_7179 (Q := Fin ϱ → Q) (a := 2 * m) (k := k) hn
  obtain ⟨f⟩ : Nonempty ((Fin k → Fin ϱ → Q) ↪ (Fin (k * ϱ) → Q)) :=
    Function.Embedding.nonempty_of_card_le (by simp [← pow_mul, mul_comm])
  obtain ⟨φ⟩ : Nonempty (Fin n × Fin (ϱ * q) ↪ Fin j × Fin (h * (k * ϱ) * q)) :=
    Function.Embedding.nonempty_of_card_le (by simp; nlinarith [Nat.zero_le (ϱ * q)])
  refine ⟨fun y i => (fun e => f (r₀ e (fun a => (y a).1 (aux_decl_670 e)) i),
    fun b t =>
      Function.extend φ (fun p => (y p.1).2 b p.2) (fun _ => Classical.arbitrary Q) (i, t)),
    fun x => ?_⟩
  simp only [aux_eq_lem_10077 j (auxDef_2991 _ _), aux_lem_24812]
  rw [show aux_sym_9569 n _ x =
      aux_sym_9569 n (aux_sym_51 (2 * m) _) (fun e a => (x (auxDef_7965 e) a).1 e) * aux_sym_9569 n (aux_decl_431 m _) fun v a => (x v a).2
    by simp only [aux_sym_9569, aux_decl_205, aux_sym_6806, push, prod_mul_distrib]]
  congr 1
  · simp only [aux_sym_9569, aux_decl_529, aux_eq_lem_10732 f.injective] at hr ⊢
    exact hr _
  · rw [aux_eq_lem_5835, aux_eq_lem_5835]
    refine if_congr ⟨fun H e => funext fun i => funext fun t => ?_,
      fun H e => funext fun a => funext fun s => ?_⟩ rfl rfl
    · by_cases hp : ∃ p, φ p = (i, t)
      · obtain ⟨p, hp⟩ := hp
        simp only [← hp, φ.injective.extend_apply]
        exact congrFun (congrFun (H e) p.1) p.2
      · simp [Function.extend_apply' _ _ _ hp]
    · have := congrFun (congrFun (H e) (φ (a, s)).1) (φ (a, s)).2
      simpa [φ.injective.extend_apply] using this

end AuxNs2925

end aux_sym_4249
