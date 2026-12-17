module

public import Proofs.Finset.SubgroupFinset

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs4959

section aux_sym_10363
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ}

theorem aux_le_lem_8496 (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) : 0 ≤ logDef_80 T v := Real.log_natCast_nonneg _

theorem le_of_exp_finset_lem_2 (h0 : T ≠ 0) {v : Bool ⊕ E} {α : Type} (S : Finset α) (f : α → X v)
    (h : ∀ x, T x ≠ 0 → ∃ a ∈ S, f a = x v) {c : ℝ} (hc : #S ≤ Real.exp c) : logDef_80 T v ≤ c := by
  classical
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 h0
  rw [logDef_80, Real.log_le_iff_le_exp (Nat.cast_pos.2 (card_pos.2 ⟨x₀ v, by simpa using ⟨x₀, hx₀, rfl⟩⟩))]
  refine le_trans (Nat.cast_le.2 (card_le_card_of_surjOn f fun a ha => ?_)) hc
  obtain ⟨x, hx, rfl⟩ := (mem_filter.1 ha).2
  exact h x hx

theorem log_card_le_lem_80 {v : Bool ⊕ E} {α : Type} [Fintype α] (f : α → X v) (hf : Function.Injective f)
    (h : ∀ a, ∃ x, T x ≠ 0 ∧ x v = f a) : Real.log (Fintype.card α) ≤ logDef_80 T v :=
  log_le_lem_848 (card_le_card_of_injOn f (fun a _ => by simpa using h a) hf.injOn)

end aux_sym_10363

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset auxDef_9505} {E : Finset ℝ} {j n : ℕ}
  {s : aux_sym_10109 auxDef_9505 ρ κ} {τ : finsetDef_450 E → κ ⊕ ρ → ℕ}

theorem exp_log_eq_lem_9 (A : Type) [Fintype A] [Nonempty A] (n : ℕ) :
    (Fintype.card (Fin n → A) : ℝ) = Real.exp (n * Real.log (Fintype.card A)) := by
  rw [Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.2 Fintype.card_pos)]
  simp

theorem aux_nonempty_lem_77 (hn : 0 < n) (h : aux_sym_1848 s I E j n τ ≠ 0) :
    Nonempty ρ ∧ Nonempty κ ∧ Nonempty (aux_sym_8238 I j) :=
  let ⟨r, i, ω, _⟩ := aux_exists_lem_334 h
  ⟨⟨r ⟨0, hn⟩⟩, ⟨i ⟨0, hn⟩⟩, ⟨ω ⟨0, hn⟩⟩⟩

theorem log_card_le_lem_104 (hn : 0 < n) (h : aux_sym_1848 s I E j n τ ≠ 0) :
    logDef_80 (aux_sym_1848 s I E j n τ) (.inl false) ≤ n * aux_sym_2064 I j + n * Real.log (Fintype.card κ) := by
  obtain ⟨-, _, _⟩ := aux_nonempty_lem_77 hn h
  refine le_of_exp_finset_lem_2 h (univ : Finset ((Fin n → aux_sym_8238 I j) × (Fin n → κ)))
    (fun p k => (.inl (p.2 k), (p.1 k).aux_sym_5829 ⊥)) (fun x hx => ?_) ?_
  · obtain ⟨r, i, ω, -, rfl⟩ := aux_eq_lem_6876 hx
    exact ⟨(ω, i), mem_univ _, rfl⟩
  · rw [card_univ, Fintype.card_prod, Nat.cast_mul, exp_log_eq_lem_9, exp_log_eq_lem_9, Real.exp_add, aux_sym_2064]

private theorem le_of_exp_finset_lem_3 (hn : 0 < n) (h : aux_sym_1848 s I E j n τ ≠ 0) (W : Finset (Fin n → ρ))
    (hW : ∀ r, aux_sym_4293 (fun a => a) r = auxDef_1875 τ → r ∈ W) {c : ℝ} (hc : #W ≤ Real.exp c) :
    logDef_80 (aux_sym_1848 s I E j n τ) (.inl true) ≤ n * aux_sym_2064 I j + c := by
  obtain ⟨-, -, _⟩ := aux_nonempty_lem_77 hn h
  refine le_of_exp_finset_lem_2 h ((univ : Finset (Fin n → aux_sym_8238 I j)) ×ˢ W)
    (fun p k => (.inr (p.2 k), (p.1 k).aux_sym_5829 ⊥)) (fun x hx => ?_) ?_
  · obtain ⟨r, i, ω, ho, rfl⟩ := aux_eq_lem_6876 hx
    exact ⟨(ω, r), mem_product.2 ⟨mem_univ _, hW r ho.row⟩, rfl⟩
  · rw [card_product, card_univ, Nat.cast_mul, exp_log_eq_lem_9, Real.exp_add, aux_sym_2064]
    exact mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le

theorem sum_le_lem_63 (hn : 0 < n) (h : aux_sym_1848 s I E j n τ ≠ 0) :
    logDef_80 (aux_sym_1848 s I E j n τ) (.inl true) ≤ n * aux_sym_2064 I j + n * ∑ r, Real.negMulLog (auxDef_1875 τ r / n) := by
  classical
  exact le_of_exp_finset_lem_3 hn h {r | aux_sym_4293 (fun a => a) r = auxDef_1875 τ} (by simp)
    (exp_sum_le_of_finset_lem_2 hn _ _ fun _ hr => (mem_filter.1 hr).2)

theorem log_card_le_lem_126 (hn : 0 < n) (h : aux_sym_1848 s I E j n τ ≠ 0) :
    logDef_80 (aux_sym_1848 s I E j n τ) (.inl true) ≤ n * aux_sym_2064 I j + n * Real.log (Fintype.card ρ) := by
  classical
  obtain ⟨_, -, -⟩ := aux_nonempty_lem_77 hn h
  exact le_of_exp_finset_lem_3 hn h univ (by simp) (exp_log_eq_lem_9 ρ n).le

theorem aux_le_lem_2073 (h : aux_sym_1848 s I E j n τ ≠ 0) : n * aux_sym_2064 I j ≤ logDef_80 (aux_sym_1848 s I E j n τ) (.inl true) := by
  obtain ⟨r, i, -, ho⟩ := aux_exists_lem_334 h
  have := log_card_le_lem_80 (T := aux_sym_1848 s I E j n τ) (fun ω : Fin n → aux_sym_8238 I j => aux_sym_201 s E r i ω (.inl true))
    (fun _ _ e => (aux_eq_lem_9855 e).2) fun ω => ⟨_, ho.aux_ne_zero_lem_1191 ω, rfl⟩
  simpa [aux_sym_2064] using this

theorem log_card_le_lem_14 (hn : 0 < n) (h : aux_sym_1848 s I E j n τ ≠ 0) (e : E) :
    logDef_80 (aux_sym_1848 s I E j n τ) (.inr e) ≤
      n * Real.log (Fintype.card κ) + ∑ c, auxDef_4518 τ c * aux_sym_9555 (s.x c e) I j := by
  classical
  obtain ⟨-, _, _⟩ := aux_nonempty_lem_77 hn h
  let aux_sym_5829 : κ → Finset (AuxNs1832 I j) := fun c => univ.image (aux_sym_8238.aux_sym_5829 (s.x c e))
  let W : Finset (Fin n → κ) := {i | aux_sym_4293 (fun a => a) i = auxDef_4518 τ}
  refine le_of_exp_finset_lem_2 h (W.sigma fun i => Fintype.piFinset fun k => aux_sym_5829 (i k))
    (fun p k => (.inl (p.1 k), p.2 k)) (fun x hx => ?_) ?_
  · obtain ⟨r, i, ω, ho, rfl⟩ := aux_eq_lem_6876 hx
    refine ⟨⟨i, fun k => (ω k).aux_sym_5829 (s.x (i k) e)⟩, mem_sigma.2 ⟨by simpa [W] using ho.aux_sym_139, ?_⟩, rfl⟩
    exact Fintype.mem_piFinset.2 fun k => mem_image_of_mem _ (mem_univ _)
  · have aux_sym_9320 (c : κ) : (#(aux_sym_5829 c) : ℝ) = Real.exp (aux_sym_9555 (s.x c e) I j) :=
      (Real.exp_log (Nat.cast_pos.2 (card_pos.2 (univ_nonempty.image _)))).symm
    have h_step_12338 : ∀ i ∈ W, (#(Fintype.piFinset fun k => aux_sym_5829 (i k)) : ℝ) =
        Real.exp (∑ c, auxDef_4518 τ c * aux_sym_9555 (s.x c e) I j) := fun i hi => by
      rw [Fintype.card_piFinset, Nat.cast_prod, prod_congr rfl fun k _ => aux_sym_9320 (i k), ← Real.exp_sum,
        sum_eq_lem_473 (fun a => a) i fun c => aux_sym_9555 (s.x c e) I j, (mem_filter.1 hi).2]
      simp only [mul_comm]
    rw [card_sigma, Nat.cast_sum, sum_congr rfl h_step_12338, sum_const, nsmul_eq_mul, Real.exp_add, ← exp_log_eq_lem_9]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_univ _)) (Real.exp_pos _).le

theorem aux_eq_lem_14219 (j : ℕ) : aux_sym_197 j ^ 2 = 2 / 2 ^ j := Real.sq_sqrt (by positivity)

theorem aux_le_lem_5365 (j : ℕ) : aux_sym_197 j ^ 2 ≤ 2 := by
  rw [aux_eq_lem_14219]
  exact div_le_self zero_le_two (one_le_pow₀ one_le_two)

theorem aux_sym_5122 (j : ℕ) : aux_sym_197 j ≤ 2 := by nlinarith [aux_le_lem_5365 j, aux_sym_6118 j]

theorem log_card_le_of_finset_lem_14 (I : Finset auxDef_9505) (j : ℕ) : aux_sym_2064 I j * aux_sym_197 j ^ 2 ≤ 2 * Real.log (Fintype.card (aux_decl_75 I)) := by
  have h : aux_sym_2064 I j ≤ 2 ^ j * Real.log (Fintype.card (aux_decl_75 I)) := by
    have := log_le_lem_848 (Fintype.card_le_of_injective (fun ω : aux_sym_8238 I j => ω.1) Subtype.val_injective)
    rwa [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, Nat.cast_pow, Nat.cast_two] at this
  rw [aux_eq_lem_14219]
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq ?_
  field_simp

end aux_sym_4249.AuxNs65.AuxNs4959
