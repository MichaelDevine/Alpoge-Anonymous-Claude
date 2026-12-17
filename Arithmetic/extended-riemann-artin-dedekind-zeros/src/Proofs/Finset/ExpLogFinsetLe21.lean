module

public import Proofs.Finset.SubgroupFinset2

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs4959

section aux_sym_10363
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]
  {T : (∀ v, X v) → ℚ}

theorem aux_le_lem_8496 (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) : 0 ≤ logDef_80 T v :=
  Real.log_natCast_nonneg _

theorem le_of_exp_finset_lem_2 (h0 : T ≠ 0) {v : Bool ⊕ E} {α : Type} (S : Finset α) (f : α → X v)
    (h : ∀ x, T x ≠ 0 → ∃ a ∈ S, f a = x v) {c : ℝ} (hc : #S ≤ Real.exp c) :
    logDef_80 T v ≤ c := by
  classical
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  refine (Real.log_le_iff_le_exp (Nat.cast_pos.2 (card_pos.2 ⟨x v, ?_⟩))).2
    ((Nat.cast_le.2 (card_le_card_of_surjOn f fun a ha => ?_)).trans hc)
  · exact mem_filter.2 ⟨mem_univ _, x, hx, rfl⟩
  · obtain ⟨-, y, hy, rfl⟩ := mem_filter.1 (mem_coe.1 ha)
    exact h y hy

end aux_sym_10363

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset auxDef_9505} {E : Finset ℝ} {j n : ℕ}
  {s : aux_sym_10109 auxDef_9505 ρ κ} {τ : finsetDef_450 E → κ ⊕ ρ → ℕ}

theorem exp_log_eq_lem_9 (A : Type) [Fintype A] [Nonempty A] (n : ℕ) :
    (Fintype.card (Fin n → A) : ℝ) = Real.exp (n * Real.log (Fintype.card A)) := by
  rw [Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.2 Fintype.card_pos)]
  simp [Fintype.card_fun]

theorem aux_nonempty_lem_77 (hn : 0 < n) (h : aux_sym_1848 s I E j n τ ≠ 0) :
    Nonempty ρ ∧ Nonempty κ ∧ Nonempty (aux_sym_8238 I j) := by
  obtain ⟨r, i, ω, -⟩ := aux_exists_lem_334 h
  exact ⟨⟨r ⟨0, hn⟩⟩, ⟨i ⟨0, hn⟩⟩, ⟨ω ⟨0, hn⟩⟩⟩

theorem log_card_le_lem_104 (hn : 0 < n) (h : aux_sym_1848 s I E j n τ ≠ 0) :
    logDef_80 (aux_sym_1848 s I E j n τ) (.inl false) ≤ n * aux_sym_2064 I j + n * Real.log (Fintype.card κ) := by
  obtain ⟨-, hκ, hW⟩ := aux_nonempty_lem_77 hn h
  refine le_of_exp_finset_lem_2 h (univ : Finset ((Fin n → aux_sym_8238 I j) × (Fin n → κ)))
    (fun p k => (.inl (p.2 k), (p.1 k).aux_sym_5829 ⊥)) (fun x hx => ?_) (le_of_eq ?_)
  · obtain ⟨r, i, ω, -, rfl⟩ := aux_eq_lem_6876 hx
    exact ⟨(ω, i), mem_univ _, rfl⟩
  · rw [aux_sym_2064, card_univ, Fintype.card_prod, Nat.cast_mul, exp_log_eq_lem_9, exp_log_eq_lem_9,
      Real.exp_add]

private theorem le_of_exp_finset_lem_3 (hn : 0 < n) (h : aux_sym_1848 s I E j n τ ≠ 0)
    (W : Finset (Fin n → ρ)) (hW : ∀ r, aux_sym_4293 (fun a => a) r = auxDef_1875 τ → r ∈ W) {c : ℝ}
    (hc : #W ≤ Real.exp c) :
    logDef_80 (aux_sym_1848 s I E j n τ) (.inl true) ≤ n * aux_sym_2064 I j + c := by
  obtain ⟨-, -, hω⟩ := aux_nonempty_lem_77 hn h
  refine le_of_exp_finset_lem_2 h ((univ : Finset (Fin n → aux_sym_8238 I j)) ×ˢ W)
    (fun p k => (.inr (p.2 k), (p.1 k).aux_sym_5829 ⊥)) (fun x hx => ?_) ?_
  · obtain ⟨r, i, ω, hr, rfl⟩ := aux_eq_lem_6876 hx
    exact ⟨(ω, r), mem_product.2 ⟨mem_univ _, hW r hr.row⟩, rfl⟩
  · rw [card_product, card_univ, Nat.cast_mul, exp_log_eq_lem_9, Real.exp_add]
    exact mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le

theorem sum_le_lem_63 (hn : 0 < n) (h : aux_sym_1848 s I E j n τ ≠ 0) :
    logDef_80 (aux_sym_1848 s I E j n τ) (.inl true) ≤
      n * aux_sym_2064 I j + n * ∑ r, Real.negMulLog (auxDef_1875 τ r / n) :=
  le_of_exp_finset_lem_3 hn h {u | aux_sym_4293 (fun a => a) u = auxDef_1875 τ}
    (fun r hr => mem_filter.2 ⟨mem_univ r, hr⟩)
    (exp_sum_le_of_finset_lem_2 hn _ _ fun u hu => (mem_filter.1 hu).2)

theorem log_card_le_lem_126 (hn : 0 < n) (h : aux_sym_1848 s I E j n τ ≠ 0) :
    logDef_80 (aux_sym_1848 s I E j n τ) (.inl true) ≤ n * aux_sym_2064 I j + n * Real.log (Fintype.card ρ) := by
  obtain ⟨hρ, -, -⟩ := aux_nonempty_lem_77 hn h
  exact le_of_exp_finset_lem_3 hn h univ (fun r _ => mem_univ r)
    (le_of_eq (by rw [card_univ, exp_log_eq_lem_9]))

theorem aux_le_lem_2073 (h : aux_sym_1848 s I E j n τ ≠ 0) :
    n * aux_sym_2064 I j ≤ logDef_80 (aux_sym_1848 s I E j n τ) (.inl true) := by
  classical
  obtain ⟨r, i, -, hr⟩ := aux_exists_lem_334 h
  rw [logDef_80, filter_congr_decidable]
  refine Eq.trans_le ?_ (log_le_lem_848 (card_le_card_of_injOn (s := univ)
    (fun ω => aux_sym_201 s E r i ω (.inl true))
    (fun ω _ => mem_coe.2 (mem_filter.2 ⟨mem_univ _, _, hr.aux_ne_zero_lem_1191 ω, rfl⟩))
    fun ω _ ω' _ e => (aux_eq_lem_9855 e).2))
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, aux_sym_2064]

theorem log_card_le_lem_14 (hn : 0 < n) (h : aux_sym_1848 s I E j n τ ≠ 0) (e : E) :
    logDef_80 (aux_sym_1848 s I E j n τ) (.inr e) ≤
      n * Real.log (Fintype.card κ) + ∑ c, auxDef_4518 τ c * aux_sym_9555 (s.x c e) I j := by
  obtain ⟨-, hκ, hω⟩ := aux_nonempty_lem_77 hn h
  simp only [mul_comm (auxDef_4518 τ _ : ℝ)]
  refine le_of_exp_finset_lem_2 h (({i | aux_sym_4293 (fun a => a) i = auxDef_4518 τ} : Finset (Fin n → κ)).sigma
    fun i => Fintype.piFinset fun k => univ.image (aux_sym_8238.aux_sym_5829 (s.x (i k) e)))
    (fun p k => (.inl (p.1 k), p.2 k)) (fun x hx => ?_) ?_
  · obtain ⟨r, i, ω, hr, rfl⟩ := aux_eq_lem_6876 hx
    exact ⟨⟨i, _⟩, mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, hr.aux_sym_139⟩,
      Fintype.mem_piFinset.2 fun k => mem_image_of_mem _ (mem_univ (ω k))⟩, rfl⟩
  rw [card_sigma, Nat.cast_sum, Real.exp_add]
  refine (sum_le_card_nsmul _ _ (Real.exp (∑ c, aux_sym_9555 (s.x c e) I j * auxDef_4518 τ c))
    fun i hi => le_of_eq ?_).trans ?_
  · rw [Fintype.card_piFinset, Nat.cast_prod, ← (mem_filter.1 hi).2, ← sum_eq_lem_473,
      Real.exp_sum]
    exact prod_congr rfl fun k _ =>
      (Real.exp_log (Nat.cast_pos.2 (univ_nonempty.image _).card_pos)).symm
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    ((Nat.cast_le.2 (card_le_univ _)).trans (exp_log_eq_lem_9 κ n).le) (Real.exp_pos _).le

theorem aux_eq_lem_14219 (j : ℕ) : aux_sym_197 j ^ 2 = 2 / 2 ^ j :=
  Real.sq_sqrt (by positivity)

theorem aux_le_lem_5365 (j : ℕ) : aux_sym_197 j ^ 2 ≤ 2 :=
  (aux_eq_lem_14219 j).trans_le (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))

theorem aux_sym_5122 (j : ℕ) : aux_sym_197 j ≤ 2 := by
  nlinarith [aux_le_lem_5365 j, aux_sym_6118 j]

theorem log_card_le_of_finset_lem_14 (I : Finset auxDef_9505) (j : ℕ) :
    aux_sym_2064 I j * aux_sym_197 j ^ 2 ≤ 2 * Real.log (Fintype.card (aux_decl_75 I)) := by
  have := log_le_lem_848 (Fintype.card_le_of_injective
    (Subtype.val : aux_sym_8238 I j → Fin (2 ^ j) → aux_decl_75 I) Subtype.val_injective)
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at this
  push_cast at this
  rw [aux_eq_lem_14219, mul_div_left_comm, aux_sym_2064]
  gcongr
  rw [div_le_iff₀ (by positivity)]
  exact this.trans_eq (mul_comm _ _)

end aux_sym_4249.AuxNs65.AuxNs4959
