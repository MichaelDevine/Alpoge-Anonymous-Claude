module

public import Proofs.Convex.ConvexMeasureIntegralEq2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs1352
variable {P ι : Type} {X : P → Type} [Fintype P] [DecidableEq P] [∀ s, Fintype (X s)] [Fintype ι]
  [DecidableEq ι]

def aux_sym_1590 (a : ι → (∀ s, X s) → ℚ) {n : ℕ} (w : Fin n → ι) (z : ∀ s, Fin n → X s) : ℚ :=
  ∏ k, a (w k) fun s => z s k

def auxDef_10451 {n : ℕ} (B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ) (z : ∀ s, Fin n → Σ _ : ι, X s) :
    ℚ :=
  aux_sym_3244 (X := fun _ s => Fin n → X s) B fun s => ⟨fun k => (z s k).1, fun k => (z s k).2⟩

variable [Nonempty P] {n : ℕ}

omit [∀ s, Fintype (X s)] in
theorem aux_eq_lem_2679 (B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ) (w : Fin n → ι)
    (x : ∀ s, Fin n → X s) : auxDef_10451 B (fun s k => ⟨w k, x s k⟩) = B w x :=
  aux_eq_lem_8394 B w x

omit [∀ s, Fintype (X s)] [Nonempty P] in
theorem aux_sym_2656 (z : ∀ s, Fin n → Σ _ : ι, X s) :
    (∃ (w : Fin n → ι) (x : ∀ s, Fin n → X s), z = fun s k => ⟨w k, x s k⟩) ∨
      ((∀ B, auxDef_10451 B z = 0) ∧
        ∀ a : ι → (∀ s, X s) → ℚ, aux_sym_9569 n (aux_sym_3244 (X := fun _ => X) a) z = 0) := by
  refine or_iff_not_imp_left.2 fun hz => ⟨fun B => ?_, fun a => ?_⟩ <;> by_contra h <;> apply hz
  · obtain ⟨w, x, e⟩ := aux_eq_lem_5582 h
    simp only [funext_iff, Sigma.mk.inj_iff, heq_eq_eq] at e
    exact ⟨w, x, funext fun s => funext fun k => Sigma.ext ((e s).1 k) (heq_of_eq ((e s).2 k))⟩
  · choose w x e using fun k => aux_eq_lem_5582 (prod_ne_zero_iff.1 h k (mem_univ k))
    exact ⟨w, fun s k => x k s, funext fun s => funext fun k => congrFun (e k) s⟩

omit [∀ s, Fintype (X s)] in
theorem aux_eq_lem_9418 (a : ι → (∀ s, X s) → ℚ) (w : Fin n → ι) (x : ∀ s, Fin n → X s) :
    aux_sym_9569 n (aux_sym_3244 (X := fun _ => X) a) (fun s k => ⟨w k, x s k⟩) = aux_sym_1590 a w x :=
  prod_congr rfl fun k _ => aux_eq_lem_8394 a (w k) fun s => x s k

omit [Nonempty P] in
theorem log_card_le_lem_10 {Q : Type} (F : AuxStruct18 Q) (B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ)
    (p : P → Q) {s : ℝ} (hB : ∀ w, B w ≠ 0 → F.val (aux_sym_2072 (B w) p) ≤ s) (h0 : auxDef_10451 B ≠ 0) :
    F.val (aux_sym_2072 (auxDef_10451 B) p) ≤ s + F.g p * (n * Real.log (Fintype.card ι)) := by
  have hs : 0 ≤ s := not_lt.1 fun hs => h0 (funext fun z => by
    simp [auxDef_10451, aux_sym_3244, fun w => not_ne_iff.1 fun hw => hs.not_ge ((F.aux_sym_189 _).trans (hB w hw))])
  have hr : AuxNs451 (auxDef_10451 B) (aux_sym_3244 B) :=
    AuxNs451.sub' (fun s z => ⟨fun k => (z k).1, fun k => (z k).2⟩) fun _ => rfl
  refine (F.aux_sym_81 hr p).trans ((F.aux_le_lem_613 _ p hs fun w => ?_).trans_eq ?_)
  · exact (eq_or_ne (B w) 0).elim (fun hw => by rw [hw, F.zero]; exact hs) (hB w)
  · rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]

def aux_sym_7087 (F : Flat) (p : P → AuxNs119) (A B : (∀ s, X s) → ℚ) (N : ℚ) (E s : ℝ) : Prop :=
  Integral B ∧ (∀ z, |(B z : ℝ)| ≤ Real.exp E) ∧ (∀ z, ∃ k : ℤ, A z - B z = N * k) ∧
    (B ≠ 0 → F.val (aux_sym_2072 B p) ≤ s)

theorem log_card_lem_9 {F : Flat} {p : P → AuxNs119} {a : ι → (∀ s, X s) → ℚ}
    {B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ} {N : ℚ} {E s : ℝ}
    (h : ∀ w, aux_sym_7087 F p (aux_sym_1590 a w) (B w) N E s) :
    aux_sym_7087 F p (aux_sym_9569 n (aux_sym_3244 (X := fun _ => X) a)) (auxDef_10451 B) N E
      (s + Flat.aux_sym_9435 p * (n * Real.log (Fintype.card ι))) := by
  refine ⟨fun z => Integral.aux_sym_3244 (fun w => (h w).1) _, fun z => ?_, fun z => ?_, fun h0 => ?_⟩
  · rcases aux_sym_2656 z with ⟨w, x, rfl⟩ | h0
    · rw [aux_eq_lem_2679]; exact (h w).2.1 x
    · simp [h0.1 B, Real.exp_nonneg]
  · rcases aux_sym_2656 z with ⟨w, x, rfl⟩ | h0
    · rw [aux_eq_lem_9418, aux_eq_lem_2679]; exact (h w).2.2.1 x
    · exact ⟨0, by simp [h0.1 B, h0.2 a]⟩
  · rw [← F.aux_eq_lem_6618 p]; exact log_card_le_lem_10 F.toAuxStruct18 B p (fun w => (h w).2.2.2) h0

theorem log_card_of_exp_lem {F : Flat} (hF : F.AuxNs5223) (p : P → AuxNs119) (a : ι → (∀ s, X s) → ℚ) {t : ℝ}
    (ht : 0 ≤ t) (S : Finset ℕ) {s H c : ℝ} (b : ℕ → ℕ → ℕ)
    (h_step_42453 : ∀ n > 0, ∀ ℓ ∈ S, ∀ w : Fin n → ι,
      ∃ B, aux_sym_7087 F p (aux_sym_1590 a w) B (ℓ ^ b n ℓ) (H * n) (s * n))
    (aux_sym_3024 : ∀ n > 0, ∀ (w : Fin n → ι) z,
      |(aux_sym_1590 a w z : ℝ)| * Real.exp (c * n) ≤ ∏ ℓ ∈ S, (ℓ : ℝ) ^ b n ℓ) :
    F.HasFrequentModularPowerApproximants (aux_sym_2072 (aux_sym_3244 (X := fun _ => X) a) fun s => t • p s) S
      (t * (s + Flat.aux_sym_9435 p * Real.log (Fintype.card ι))) H c := by
  choose! B hB using h_step_42453
  refine ((eventually_gt_atTop 0).mono fun m hm => ?_).frequently
  refine ⟨b m, fun ℓ => auxDef_10451 (B m ℓ), fun ℓ hℓ => ?_, fun z => ?_⟩
  · have h := log_card_lem_9 (hB m hm ℓ hℓ)
    exact ⟨h.1, h.2.1, h.2.2.1, fun h0 => (hF (aux_sym_2072 (auxDef_10451 (B m ℓ)) p) t ht).trans_le
      ((mul_le_mul_of_nonneg_left (h.2.2.2 h0) ht).trans_eq (by ring))⟩
  · rcases aux_sym_2656 z with ⟨w, x, rfl⟩ | h0
    · simp only [aux_sym_2072, aux_eq_lem_9418]; exact aux_sym_3024 m hm w x
    · simp only [aux_sym_2072, h0.2 a, Rat.cast_zero, abs_zero, zero_mul]
      exact prod_nonneg fun _ _ => by positivity

end aux_sym_4249.AuxNs65.AuxNs1352
