import Mathlib

set_option autoImplicit false
noncomputable section
namespace aux_sym_4970.AuxNs6503
open Function

theorem aux_sym_838 : Primrec₂ fun (_ n : ℕ) => n + 1 + n / 2 :=
  Primrec.nat_add.comp (Primrec.succ.comp .snd) (Primrec.nat_div.comp .snd (.const 2))
theorem aux_decl_77 {g : ℕ → ℕ} (hg : Primrec g) : Primrec₂ fun (k m : ℕ) => if m = 1 then 2 * g k else m + 1 :=
  Primrec.ite (Primrec.eq.comp .snd (.const 1)) (Primrec.nat_mul.comp (.const 2) (hg.comp .fst)) (Primrec.succ.comp .snd)
theorem aux_decl_28 : Primrec fun k : ℕ => k.unpair.1 := Primrec.fst.comp .unpair
theorem aux_sym_8753 : Primrec fun k : ℕ => k.unpair.2 := Primrec.snd.comp .unpair
theorem aux_sym_4184 : Primrec fun k : ℕ => k.unpair.1.pair (k.unpair.2 / 2) := Primrec₂.natPair.comp aux_decl_28 (Primrec.nat_div.comp aux_sym_8753 (.const 2))
theorem pp : Primrec fun k : ℕ => k.unpair.1.pair (k.unpair.2 - 1) := Primrec₂.natPair.comp aux_decl_28 (Primrec.nat_sub.comp aux_sym_8753 (.const 1))
theorem aux_sym_9551 : PrimrecPred fun k : ℕ => k.unpair.2 % 2 = 0 := Primrec.eq.comp (Primrec.nat_mod.comp aux_sym_8753 (.const 2)) (.const 0)
theorem aux_sym_874 : PrimrecPred fun k : ℕ => k.unpair.2 = 0 := Primrec.eq.comp aux_sym_8753 (.const 0)
theorem computable_eq_lem {S T : Type} (f : S → ℕ) (g : T → ℕ) (i : S) : Encodable.encode ((Sum.inl i : S ⊕ T).map f g) = 2 * f i := rfl
theorem computable_eq_lem_7 {S T : Type} (f : S → ℕ) (g : T → ℕ) (i : T) : Encodable.encode ((Sum.inr i : S ⊕ T).map f g) = 2 * g i + 1 := rfl
theorem computable_eq_lem_2 {S : Type} (f : S → ℕ) (i : S) : Encodable.encode ((some i).map f) = f i + 1 := rfl
theorem computable_option_eq_zero_lem {S : Type} (f : S → ℕ) : Encodable.encode ((none : Option S).map f) = 0 := rfl
theorem aux_eq_zero_lem_1254 {k c n : ℕ} (e : k = c.pair (2 * n)) : k.unpair.2 % 2 = 0 ∧ k.unpair.1.pair (k.unpair.2 / 2) = c.pair n := by simp [e]
theorem aux_eq_zero_lem_1349 {k c n : ℕ} (e : k = c.pair (2 * n + 1)) : ¬ k.unpair.2 % 2 = 0 ∧ k.unpair.1.pair (k.unpair.2 / 2) = c.pair n := by
  have : (2 * n + 1) / 2 = n := by omega
  simp [e, this]
theorem aux_eq_zero_lem_584 {k c n : ℕ} (e : k = c.pair (n + 1)) : ¬ k.unpair.2 = 0 ∧ k.unpair.1.pair (k.unpair.2 - 1) = c.pair n := by simp [e]
theorem aux_lem_6511 {k c : ℕ} (e : k = c.pair 0) : k.unpair.2 = 0 := by simp [e]
theorem aux_iff_lem_30 {p a b c : Prop} (h : p) (e : c ↔ a) : c ↔ (p → a) ∧ (¬ p → b) := by tauto
theorem aux_iff_lem_46 {p a b c : Prop} (h : ¬ p) (e : c ↔ b) : c ↔ (p → a) ∧ (¬ p → b) := by tauto
theorem aux_lem_8135 {p : Prop} [Decidable p] (u a b : ℂ) : (u = if p then a else b) ↔ (p → u = a) ∧ (¬ p → u = b) := by
  by_cases h : p <;> simp [h]
theorem iff_of_complex_lem_107 (u : ℂ) : u = 1 ↔ u = u * u ∧ ¬ u = u + u := by
  refine ⟨fun h => by simp [h], fun h => mul_left_cancel₀ (a := u) (fun e => h.2 (by simp [e])) (by rw [mul_one]; exact h.1.symm)⟩
theorem aux_eq_lem_4263 (z : ℤ) [Decidable (z = (z.natAbs : ℤ))] : (z : ℂ) = if z = (z.natAbs : ℤ) then (z.natAbs : ℂ) else 0 - (z.natAbs : ℂ) := by
  split_ifs with h
  · rw [← Int.cast_natCast, ← h]
  · rw [← Int.cast_natCast, zero_sub, ← Int.cast_neg, ← (Int.natAbs_eq z).resolve_left h]
theorem iff_of_complex_lem_29 {ι : Type} {f : ι → ℕ} (hf : f.Injective) (x : ι → ℂ) (c u : ℂ) (m : ℕ) :
    u = extend f x (fun _ => c) m ↔ (∀ i, f i = m → u = x i) ∧ ((∀ i, ¬ f i = m) → u = c) := by
  by_cases h : ∃ i, f i = m
  · obtain ⟨i, rfl⟩ := h
    rw [hf.extend_apply]
    exact ⟨fun e => ⟨fun j a => hf a ▸ e, fun a => (a i rfl).elim⟩, fun e => e.1 i rfl⟩
  · rw [extend_apply' _ _ _ h]
    exact ⟨fun e => ⟨fun j a => (h ⟨j, a⟩).elim, fun _ => e⟩, fun e => e.2 fun j a => h ⟨j, a⟩⟩
@[to_additive sum_ext]
theorem prod_ext {ι M : Type} [Fintype ι] [CommMonoid M] {f : ι → ℕ} (hf : f.Injective) (x : ι → M) {b : ℕ} (hb : ∀ i, f i < b) :
    ∏ i, x i = ∏ l ∈ Finset.range b, extend f x (fun _ => 1) l :=
  Finset.prod_of_injOn f hf.injOn (fun i _ => by simpa using hb i)
    (fun l _ h => extend_apply' _ _ _ fun ⟨i, e⟩ => h ⟨i, by simp, e⟩) fun i _ => (hf.extend_apply _ _ _).symm
theorem complex_iff_lem_44 {ι : Type} (n : ℕ) (s : ℕ → ι → ℂ) (ψ : ℕ → (ι → ℂ) → ι → ℂ) (hs : ∀ m, s (m + 1) = ψ m (s m)) (u : ℂ) (i : ι) :
    u = s n i ↔ ∀ y : Fin (n + 1) × ι → ℂ, ((∀ l, y (0, l) = s 0 l) ∧
      ∀ w : Fin n × ι, y (w.1.succ, w.2) = ψ w.1 (fun l => y (w.1.castSucc, l)) w.2) → u = y (Fin.last n, i) := by
  refine ⟨fun e y h => ?_, fun h => h (fun w => s w.1 w.2) ⟨fun _ => rfl, fun w => congrFun (hs w.1) w.2⟩⟩
  have : ∀ (m : Fin (n + 1)) l, y (m, l) = s m l := fun m => by
    induction m using Fin.induction with
    | zero => exact h.1
    | succ m ih => intro l; rw [h.2 (m, l), funext ih]; exact (congrFun (hs m) l).symm
  rw [this, e]; rfl
end aux_sym_4970.AuxNs6503
