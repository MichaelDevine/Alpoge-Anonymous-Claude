module
public import Proofs.ZMod.ZmodFinsetFinsuppEq4
public import Proofs.NumberField.NumberFieldZmodFinset
public import Proofs.ZMod.RingHomZmodPrimeExists2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_4249.aux_sym_1256

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace NumberFieldCardNs
open ZmodFinsetNs9
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : AuxNs6046 b c)

def aux_sym_389 (aux_sym_3604 : ℕ) : Fin G.n ⊕ Fin 1 → ℕ := Sum.elim (fun k => G.aux_sym_10933 k) (fun _ => aux_sym_3604)

instance h_step_43656 (aux_sym_3604 : ℕ) [NeZero aux_sym_3604] (α : Fin G.n ⊕ Fin 1) : NeZero (aux_sym_389 G aux_sym_3604 α) := by
  rcases α with k | _
  · exact G.h_step_26104 k
  · exact (inferInstance : NeZero aux_sym_3604)

def aux_sym_2772 {aux_sym_3604 : ℕ} (T : aux_sym_1797 → aux_sym_8728 D aux_sym_3604) : (α : Fin G.n ⊕ Fin 1) → aux_sym_1797 → aux_sym_8728 D (aux_sym_389 G aux_sym_3604 α)
  | Sum.inl k => G.X k
  | Sum.inr _ => T

def aux_sym_2394 {aux_sym_3604 : ℕ} (T : aux_sym_1797 → aux_sym_8728 D aux_sym_3604) (j : ℕ) : aux_sym_1797 → 𝓞 L :=
  if j < G.n then fun ω => aux_sym_1850 b (G.X j ω) else fun ω => aux_sym_1850 b (T ω)

def auxDef_12111 (aux_sym_3604 : ℕ) : ((k : Fin G.n) → aux_sym_8728 D (G.aux_sym_10933 k)) × aux_sym_8728 D aux_sym_3604 →+
    ((α : Fin G.n ⊕ Fin 1) → aux_sym_8728 D (aux_sym_389 G aux_sym_3604 α)) where
  toFun p α := match α with
    | Sum.inl k => p.1 k
    | Sum.inr _ => p.2
  map_zero' := by funext α; rcases α with k | _ <;> rfl
  map_add' x y := by funext α; rcases α with k | _ <;> rfl

theorem aux_surjective_lem_50 (aux_sym_3604 : ℕ) : Function.Surjective (auxDef_12111 G aux_sym_3604) := by
  intro f
  refine ⟨(fun k => f (Sum.inl k), f (Sum.inr 0)), ?_⟩
  funext α
  rcases α with k | i
  · rfl
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl

theorem aux_lem_19081 {aux_sym_3604 : ℕ} [NeZero aux_sym_3604] (T : aux_sym_1797 → aux_sym_8728 D aux_sym_3604)
    (hT : AuxNs2909 fun ω => ((fun k : Fin G.n => G.X k ω), T ω)) :
    AuxNs2909 fun ω α => aux_sym_2772 G T α ω := by
  have h := AuxNs2909.comp hT (aux_lem_30302 (auxDef_12111 G aux_sym_3604) (aux_surjective_lem_50 G aux_sym_3604))
  have e : (fun ω α => aux_sym_2772 G T α ω) = (auxDef_12111 G aux_sym_3604) ∘ (fun ω => ((fun k : Fin G.n => G.X k ω), T ω)) := by
    funext ω α
    rcases α with k | _ <;> rfl
  rw [e]
  exact h

def auxDef_4384 : ((k : Fin G.n) → aux_sym_8728 D (G.aux_sym_10933 k)) × aux_sym_8728 D G.B₀ × aux_sym_8728 D G.aux_sym_447 × (Fin G.N → aux_sym_8728 D G.aux_sym_447 × aux_sym_8728 D G.B₀) →+
    ((k : Fin G.n) → aux_sym_8728 D (G.aux_sym_10933 k)) × aux_sym_8728 D G.B₀ where
  toFun p := (p.1, p.2.1)
  map_zero' := rfl
  map_add' _ _ := rfl

def auxDef_5110 : ((k : Fin G.n) → aux_sym_8728 D (G.aux_sym_10933 k)) × aux_sym_8728 D G.B₀ × aux_sym_8728 D G.aux_sym_447 × (Fin G.N → aux_sym_8728 D G.aux_sym_447 × aux_sym_8728 D G.B₀) →+
    ((k : Fin G.n) → aux_sym_8728 D (G.aux_sym_10933 k)) × aux_sym_8728 D G.aux_sym_447 where
  toFun p := (p.1, p.2.2.1)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem aux_lem_27480 : AuxNs2909 fun ω => ((fun k : Fin G.n => G.X k ω), G.Z ω) :=
  AuxNs2909.comp G.aux_sym_4795 (aux_lem_30302 (auxDef_4384 G) (by rintro ⟨x, z⟩; exact ⟨(x, z, 0, 0), rfl⟩))

theorem aux_lem_19088 : AuxNs2909 fun ω => ((fun k : Fin G.n => G.X k ω), G.R ω) :=
  AuxNs2909.comp G.aux_sym_4795 (aux_lem_30302 (auxDef_5110 G) (by rintro ⟨x, z⟩; exact ⟨(x, 0, z, 0), rfl⟩))

theorem aux_le_lem_9348 (k : ℕ) : G.B₀ ≤ G.aux_sym_10933 k := Nat.le_mul_of_pos_left _ (pow_pos G.q₀.2.pos _)

theorem card_le_lem_269 {aux_sym_3604 : ℕ} [NeZero aux_sym_3604] (T : aux_sym_1797 → aux_sym_8728 D aux_sym_3604)
    (hT : AuxNs2909 fun ω => ((fun k : Fin G.n => G.X k ω), T ω)) (m : ℕ) [NeZero m] (h_step_9677 : m ≤ G.B₀)
    (h_step_40041 : m ≤ aux_sym_3604) :
    ∃ F : aux_sym_1797 → (Fin (G.n + 1) → aux_sym_8728 D m), AuxNs2909 F ∧ ∀ j : Fin (G.n + 1),
      aux_sym_297 (fun ω => F ω j ≠ zmodDef_268 b m (aux_sym_2394 G T j ω)) ≤
        if (j : ℕ) < G.n then (Fintype.card D : ℝ) * m / G.B₀ else (Fintype.card D : ℝ) * m / aux_sym_3604 := by
  have hX := aux_lem_19081 G T hT
  have hm : ∀ α, m ≤ aux_sym_389 G aux_sym_3604 α := by
    rintro (k | _)
    · exact le_trans h_step_9677 (aux_le_lem_9348 G k)
    · exact h_step_40041
  obtain ⟨F', Q, hu, -, he⟩ := card_sum_le_lem_56 (fun _ => b) hX (AuxNs325.aux_lem_10750 ()) (AuxNs325.aux_lem_29309 hX.1) hm
  beta_reduce at he
  let e : ((α : Fin G.n ⊕ Fin 1) → aux_sym_8728 D m × (D → Fin (aux_sym_389 G aux_sym_3604 α / m))) ≃
      ((Fin G.n ⊕ Fin 1) → aux_sym_8728 D m) × ((α : Fin G.n ⊕ Fin 1) → (D → Fin (aux_sym_389 G aux_sym_3604 α / m))) :=
    { toFun := fun f => (fun α => (f α).1, fun α => (f α).2)
      invFun := fun p α => (p.1 α, p.2 α)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hF' : AuxNs2909 fun o α => F' α o :=
    aux_sym_1069.aux_sym_9113 (E' := fun o α => Q α o) (aux_sym_1069.aux_lem_17925 hu e)
  have aux_sym_3024 : ∀ α, aux_sym_297 (fun o => F' α o ≠ zmodDef_268 b m (aux_sym_1850 b (aux_sym_2772 G T α o))) ≤
      Fintype.card D * (m : ℝ) / aux_sym_389 G aux_sym_3604 α := by
    intro α
    refine le_trans (AuxNs325.aux_le_lem_3747 ?_) (he α)
    intro o aux_sym_8036 heq
    apply aux_sym_8036
    rw [heq, aux_eq_lem_9790, aux_eq_zero_lem_1771, add_zero, aux_eq_lem_2846]
  refine ⟨fun ω j => F' (finSumFinEquiv.symm j) ω,
    aux_sym_1069.aux_lem_17925 hF' (Equiv.arrowCongr finSumFinEquiv (Equiv.refl _)), ?_⟩
  rintro ⟨j, hj⟩
  simp only [Fin.val_mk]
  by_cases hjn : j < G.n
  · have hs : finSumFinEquiv.symm (⟨j, hj⟩ : Fin (G.n + 1)) = Sum.inl ⟨j, hjn⟩ :=
      finSumFinEquiv_symm_apply_castAdd (⟨j, hjn⟩ : Fin G.n)
    have hl : aux_sym_2394 G T j = fun ω => aux_sym_1850 b (aux_sym_2772 G T (Sum.inl ⟨j, hjn⟩) ω) := by
      unfold aux_sym_2394
      rw [ite_eq_left hjn]
      rfl
    rw [ite_eq_left hjn, hs, hl]
    refine le_trans (aux_sym_3024 _) (div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast G.aux_lt_lem_1205) ?_)
    exact_mod_cast aux_le_lem_9348 G j
  · obtain rfl : j = G.n := by omega
    have hs : finSumFinEquiv.symm (⟨G.n, hj⟩ : Fin (G.n + 1)) = Sum.inr 0 :=
      finSumFinEquiv_symm_apply_natAdd (0 : Fin 1)
    have hl : aux_sym_2394 G T G.n = fun ω => aux_sym_1850 b (aux_sym_2772 G T (Sum.inr 0) ω) := by
      unfold aux_sym_2394
      rw [ite_eq_right (lt_irrefl _)]
      rfl
    rw [ite_eq_right (lt_irrefl _), hs, hl]
    exact aux_sym_3024 _

theorem sum_lt_lem_21 (n : ℕ) (A B : ℝ) :
    ∑ j : Fin (n + 1), (if (j : ℕ) < n then A else B) = n * A + B := by
  rw [Fin.sum_univ_castSucc]
  simp [Fin.val_last]

end NumberFieldCardNs
end aux_sym_9833.Field
