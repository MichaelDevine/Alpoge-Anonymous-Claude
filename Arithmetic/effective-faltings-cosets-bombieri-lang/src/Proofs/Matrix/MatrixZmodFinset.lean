module

public import Proofs.Finset.FinsetCardOption5
public import Proofs.Matrix.MatrixExpFinsetLe

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs135
open Finset aux_sym_10366 Classical
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
noncomputable section
attribute [local instance] Val.aux_sym_209

variable {ι X AuxStruct224 aux_sym_9807 : Type} [Fintype X]

def aux_sym_9982 (z : X) : ℕ := Fintype.equivFin X z
lemma aux_injective_lem_331 : (aux_sym_9982 : X → ℕ).Injective := fun _ _ h => Equiv.injective _ (Fin.ext h)
lemma card_lt_lem_19 (z : X) : aux_sym_9982 z < card X := Fin.is_lt _

def auxDef_6614 (ρ : X → X) : X → Fin 3 → ℕ := Classical.epsilon fun a => ∀ y, aux_sym_6093 (aux_sym_9982 y) (a (ρ y)) (a y)

lemma card_iff_lem_7 (ρ : Equiv.Perm X) : (∀ y i, auxDef_6614 ρ y i < card X) ∧
    (∀ b : X → Fin 3 → ℕ, (∀ y, aux_sym_6093 (aux_sym_9982 y) (b (ρ y)) (b y)) ↔ b = auxDef_6614 ρ) ∧
    ∀ y z, auxDef_6614 ρ y 0 = auxDef_6614 ρ z 0 → ρ.SameCycle y z := by
  obtain ⟨a, -, a1, a2, a3, -⟩ := aux_decl_229 ρ⁻¹ aux_sym_9982 aux_injective_lem_331 card_lt_lem_19
  have aux_sym_6438 : ∀ b : X → Fin 3 → ℕ, (∀ y, aux_sym_6093 (aux_sym_9982 y) (b (ρ y)) (b y)) ↔ b = a := fun b => by
    rw [← a2, ρ.surjective.forall (p := fun y => aux_sym_6093 (aux_sym_9982 (ρ⁻¹ y)) (b y) (b (ρ⁻¹ y)))]
    simp
  have ok := (aux_sym_6438 a).2 rfl
  obtain rfl : auxDef_6614 ρ = a := (aux_sym_6438 _).1
    (Classical.epsilon_spec (p := fun a : X → Fin 3 → ℕ => ∀ y, aux_sym_6093 (aux_sym_9982 y) (a (ρ y)) (a y)) ⟨a, ok⟩)
  have start : ∀ n y, auxDef_6614 ρ y 1 = n → ∃ u, auxDef_6614 ρ u 1 = 0 ∧ auxDef_6614 ρ u 0 = auxDef_6614 ρ y 0 ∧ ρ.SameCycle u y := fun n => by
    induction n with
    | zero => exact fun y h => ⟨y, h, rfl, .refl ..⟩
    | succ n ih =>
      intro y h
      have := ok y
      unfold aux_sym_6093 at this
      obtain ⟨u, u1, aux_sym_8753, aux_sym_10939⟩ := ih (ρ y) (by omega)
      exact ⟨u, u1, by omega, aux_sym_10939.of_apply_right⟩
  refine ⟨a1, aux_sym_6438, fun y z h => ?_⟩
  obtain ⟨u, u1, aux_sym_8753, aux_sym_10939⟩ := start _ y rfl
  obtain ⟨v, v1, v2, v3⟩ := start _ z rfl
  obtain rfl := a3 u v (by omega) (by omega)
  exact aux_sym_10939.symm.trans v3

omit [Fintype X] in
lemma aux_ne_lem_82 {μ σ : X → X} (hμ : μ.Involutive) (h_step_53767 : ∀ z, μ z ≠ z) (h_step_10489 : ∀ z, σ z ≠ z) (hσ : σ.Involutive)
    (n : ℕ) : ∀ z, (μ ∘ σ)^[n] z ≠ μ z := by
  induction n using Nat.twoStepInduction with
  | zero => exact fun z h => h_step_53767 z h.symm
  | one => exact fun z h => h_step_10489 z (hμ.injective h)
  | more n ih _ =>
    intro z h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply] at h
    refine ih ((μ ∘ σ) z) (hσ.injective ?_)
    rw [hμ.injective h, Function.comp_apply, hμ, hσ]

def aux_sym_389 (μ σ : X → X) (z : X) : F := aux_sym_294 (auxDef_6614 (μ ∘ σ) z 0 < auxDef_6614 (μ ∘ σ) (μ z) 0)

lemma aux_eq_lem_14287 {μ σ : X → X} (hμ : μ.Involutive) (h_step_53767 : ∀ z, μ z ≠ z) (hσ : σ.Involutive) (h_step_10489 : ∀ z, σ z ≠ z)
    (z : X) : aux_sym_389 μ σ (μ z) = aux_sym_389 μ σ z + 1 ∧ aux_sym_389 μ σ (σ z) = aux_sym_389 μ σ z + 1 := by
  obtain ⟨-, a2, a3⟩ := card_iff_lem_7 (hμ.toPerm * hσ.toPerm)
  have pre : ∀ y, auxDef_6614 (μ ∘ σ) (μ (σ y)) 0 = auxDef_6614 (μ ∘ σ) y 0 := fun y => ((a2 _).2 rfl y).1.symm
  have ne : auxDef_6614 (μ ∘ σ) z 0 ≠ auxDef_6614 (μ ∘ σ) (μ z) 0 := fun h => by
    obtain ⟨n, -, e⟩ := (a3 _ _ h).exists_pow_eq'
    exact aux_ne_lem_82 hμ h_step_53767 h_step_10489 hσ n z e
  have := pre (σ z)
  rw [hσ] at this
  simp only [aux_sym_389, hμ z, pre, ← this]
  rcases ne.lt_or_gt with l | l <;> simp [l, l.not_gt, CharTwo.add_self_eq_zero]

lemma aux_lem_6770 [Nonempty ι] {w e : ℕ} (he : e < 2 ^ w) {a b : (ι → F) → Fin 3 × Fin w → F} (ha : ∀ i, aux_sym_9419 (a · i))
    (hb : ∀ i, aux_sym_9419 (b · i)) : auxDef_9346 (400 * (w + 1)) fun x =>
      aux_sym_294 (aux_sym_6093 e (fun i => aux_sym_8261 fun t => b x (i, t)) fun i => aux_sym_8261 fun t => a x (i, t)) := by
  have v : aux_sym_9419 fun z : ι ⊕ Unit → F => z (.inr ()) := .aux_sym_353 _
  have z : ∀ i : Fin w, aux_sym_9419 fun _ : ι ⊕ Unit → F => (0 : Fin w → F) i := fun _ => .const _
  have c : ∀ i : Fin w, aux_sym_9419 fun _ : ι ⊕ Unit → F => aux_sym_7789 w e i := fun _ => .const _
  have A := fun i t => (ha (i, t)).aux_sym_9758 (κ := ι ⊕ Unit) Sum.inl
  have B := fun i t => (hb (i, t)).aux_sym_9758 (κ := ι ⊕ Unit) Sum.inl
  have test := aux_eq_lem_4352 v (aux_lem_26413 (aux_eq_lem_3576 w (B 1) z (A 1) (.const 1)) (aux_eq_lem_3576 w (A 2) z (B 2) (.const 1)))
    (aux_lem_26413 (aux_eq_lem_3576 w c z (A 0) (.const 0)) (aux_lem_26413 (aux_eq_lem_3576 w z z (A 1) (.const 0)) (aux_eq_lem_3576 w z z (B 2) (.const 0))))
  simp only [aux_eq_lem_10083] at test
  refine aux_lem_18852 (card_lem_40 (aux_lem_26413 (aux_lem_26413 (aux_eq_lem_3576 w (B 0) z (A 0) (.const 0)) (AuxNs385.ZmodFinsetNs5.aux_iff_lem_1013 w (A 0) c (.const 0) v)) test)
    (fun x _ => aux_sym_294 (aux_sym_8261 (fun t => a x (0, t)) < e)) fun x u => ?_) (by simp; omega)
  have z0 : aux_sym_8261 (0 : Fin w → F) = 0 := by simp [aux_sym_4844]
  simp only [Sum.elim_inl, Sum.elim_inr, z0, aux_sym_845 he, ZMod.val_zero, ZMod.val_one, add_zero, zero_ne_one, and_false,
    or_false, funext_iff, Unique.forall_iff, aux_iff_lem_858, aux_sym_6093]
  eta_reduce
  generalize (aux_sym_8261 fun t => a x (0, t)) = a0, (aux_sym_8261 fun t => a x (1, t)) = a1, (aux_sym_8261 fun t => a x (2, t)) = a2,
    (aux_sym_8261 fun t => b x (0, t)) = aux_sym_3389, (aux_sym_8261 fun t => b x (1, t)) = aux_sym_8407, (aux_sym_8261 fun t => b x (2, t)) = aux_sym_6691, (u () = 1) = g
  clear test
  grind

lemma card_eq_lem_28 [Fintype AuxStruct224] [Fintype aux_sym_9807] {w : ℕ} (hX : card X < 2 ^ w) {T : (ι → F) → X → AuxStruct224 → F}
    {S : (ι → F) → X → aux_sym_9807 → F} {r r' o : (ι → F) → X → F} (hT : ∀ z k, aux_sym_9419 (T · z k)) (hS : ∀ z k, aux_sym_9419 (S · z k))
    (hr : ∀ z, aux_sym_9419 (r · z)) (hr' : ∀ z, aux_sym_9419 (r' · z)) (ho : ∀ z, aux_sym_9419 (o · z)) (μ σ : (ι → F) → X → X) :
    AuxStruct26 (fun x => aux_sym_5046 (T x) (r x) (μ x) ∧ aux_sym_5046 (S x) (r' x) (σ x))
      (20000 * card X * (card AuxStruct224 + card aux_sym_9807 + w + 1) * (w + 2) ^ 2) fun x => ∀ z, o x z = aux_sym_389 (μ x) (σ x) z := by
  rcases isEmpty_or_nonempty X with _ | ⟨⟨z₀⟩⟩
  · exact ⟨_, aux_lem_2250, fun x _ => by simp⟩
  have : Nonempty ι := ⟨(ho z₀).choose⟩
  let U := fun (n : Fin 3) (x : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F) z i => x (.inr (n, z, i))
  have u : ∀ n z i, aux_sym_9419 (U n · z i) := fun _ _ _ => .aux_sym_353 _
  have f1 := card_eq_lem_90 hX.le (fun z k => (hT z k).aux_sym_9758 Sum.inl) (fun z => (hr z).aux_sym_9758 Sum.inl) (u 0) (u 1)
    fun x => μ fun i => x (.inl i)
  have f2 := card_eq_lem_90 hX.le (fun z k => (hS z k).aux_sym_9758 Sum.inl) (fun z => (hr' z).aux_sym_9758 Sum.inl) (u 1) (u 2)
    fun x => σ fun i => x (.inl i)
  have aux_sym_2616 := card_lem_107 fun z => aux_lem_26413 (aux_lem_6770 ((card_lt_lem_19 z).trans hX) (u 0 z) (u 2 z))
    (AuxNs385.ZmodFinsetNs5.aux_iff_lem_1013 w (fun t => u 0 z (0, t)) (fun t => u 1 z (0, t)) (.const 0) ((ho z).aux_sym_9758 Sum.inl))
  refine (AuxStruct26.elim ((f1.mono le_rfl (fun _ h => h.1) fun _ _ => .rfl).aux_decl_400 ((f2.mono le_rfl (fun _ h => h.1.2)
    fun _ _ => .rfl).aux_decl_400 (AuxStruct26.aux_decl_157 aux_sym_2616 fun _ _ => .rfl))) (fun x t => aux_sym_7789 w (auxDef_6614 (μ x ∘ σ x)
      (![t.2.1, μ x t.2.1, μ x (σ x t.2.1)] t.1) t.2.2.1) t.2.2.2) fun x b h => ?_).mono ?_ (fun _ h => h)
    fun _ _ => .rfl
  swap
  · simp only [Fintype.card_prod, Fintype.card_fin]
    generalize card X = n, card AuxStruct224 = k, card aux_sym_9807 = k'
    have a : n * (w + 1) * 1 ≤ n * (w + 1) * (w + 2) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    nlinarith [Nat.zero_le (n * w), Nat.zero_le (n * k * (w + 2) ^ 2), Nat.zero_le (n * k' * (w + 2) ^ 2),
      Nat.zero_le (n * w * (w + 2) ^ 2), Nat.zero_le (n * (w + 2) ^ 2)]
  obtain ⟨a1, a2, -⟩ := card_iff_lem_7 (Function.Involutive.toPerm _ h.1.aux_sym_2919 * Function.Involutive.toPerm _ h.2.aux_sym_2919)
  have h_step_26993 : ∀ y i, aux_sym_8261 (aux_sym_7789 w (auxDef_6614 (μ x ∘ σ x) y i)) = auxDef_6614 (μ x ∘ σ x) y i := fun y i => aux_sym_845 ((a1 y i).trans hX)
  simp only [U, Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false, aux_sym_389, aux_iff_lem_858]
  refine ⟨fun ⟨h1, h2, h3⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · have e1 : ∀ z i, b (1, z, i) = b (0, μ x z, i) := fun z => congrFun (h1 z)
    have e2 : ∀ z i, b (2, z, i) = b (0, μ x (σ x z), i) := fun z i => (congrFun (h2 z) i).trans (e1 _ i)
    have e0 : ∀ z i, aux_sym_8261 (fun t => b (0, z, i, t)) = auxDef_6614 (μ x ∘ σ x) z i := congrFun₂
      ((a2 fun z i => aux_sym_8261 fun t => b (0, z, i, t)).1 fun z => by
        have := (h3 z).1
        simp only [e2] at this
        exact this)
    refine ⟨funext fun ⟨n, z, i, t⟩ => ?_, fun z => by simpa only [e1, e0] using (h3 z).2⟩
    fin_cases n
    exacts [congrFun (aux_sym_4108 (e0 z i)) t, (e1 ..).trans (congrFun (aux_sym_4108 (e0 _ i)) t),
      (e2 ..).trans (congrFun (aux_sym_4108 (e0 _ i)) t)]
  · subst h1
    refine ⟨fun _ => rfl, fun _ => rfl, fun z => ?_⟩
    simp only [Matrix.cons_val, h_step_26993]
    exact ⟨(a2 _).2 rfl z, h2 z⟩

end
end aux_sym_4249.AuxNs385.AuxNs135
