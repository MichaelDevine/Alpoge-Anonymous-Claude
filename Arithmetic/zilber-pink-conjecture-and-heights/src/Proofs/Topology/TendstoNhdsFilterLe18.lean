module

public import Proofs.Topology.TendstoNhdsFilterNeZero

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs6390
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
  [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable (ψ : AuxNs5882 P B G)

theorem le_of_log_lem_25 {a b C : ℝ} (D : ℕ) (hC : 0 ≤ C)
    (h : ∀ n : ℕ, n * a ≤ n * b + C * Real.log (D * n + 1 : ℕ)) :
    a ≤ b := by
  have hL : Tendsto (fun n : ℕ => C * Real.log (D + 1) / n + C * (Real.log n / n)) atTop
      (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (C * Real.log (D + 1))).add
      ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop).const_mul C)
  refine sub_nonpos.1 (ge_of_tendsto hL (eventually_atTop.2 ⟨1, fun n hn => ?_⟩))
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn : (0 : ℝ) < n := by linarith
  have hl : Real.log (D * n + 1 : ℕ) ≤ Real.log (D + 1) + Real.log n := by
    rw [← Real.log_mul (by positivity : (D + 1 : ℝ) ≠ 0) hn.ne']
    exact Real.log_le_log (by positivity) (by push_cast; nlinarith)
  rw [← mul_div_assoc, ← add_div, le_div_iff₀ hn]
  nlinarith [h n, mul_le_mul_of_nonneg_left hl hC]

theorem aux_eq_lem_7258 {Y : V → Type} [∀ v, Fintype (Y v)] {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0)
    (hT : T ≠ 0) (y : V → P) :
    ψ.val (AuxStruct302.auxDef_12120 B (aux_sym_6806 S T)) y = ψ.val (AuxStruct302.auxDef_12120 B S) y + ψ.val (AuxStruct302.auxDef_12120 B T) y := by
  rw [← ψ.mul y (aux_iff_lem_1009.2 hS) (aux_iff_lem_1009.2 hT)]
  exact aux_lem_24248 ψ (aux_sym_7606.aux_sym_724 (Equiv.prodPUnit _).symm (fun _ => ((), ())) (g := id)
    (fun v _ _ h => h v rfl) fun _ _ _ => rfl) (aux_sym_7606.aux_sym_724 (Equiv.prodPUnit _) (fun _ => ())
    (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl)

theorem sum_eq_lem_73 {n : ℕ} {T : Fin n → (∀ v, X v) → ℚ} (h : ∀ i, T i ≠ 0) (y : V → P) :
    ψ.val (AuxStruct302.auxDef_12120 B (aux_decl_529 (X := fun _ => X) T)) y = ∑ i, ψ.val (AuxStruct302.auxDef_12120 B (T i)) y := by
  rw [← sum_eq_lem_595 ψ _ (fun i => aux_iff_lem_1009.2 (h i))]
  exact aux_lem_24248 ψ (aux_sym_7606.aux_sym_724 (.ofUnique _ _) (fun _ _ => ()) (g := id) (fun v _ _ h => h v rfl)
    fun _ _ _ => rfl) (aux_sym_7606.aux_sym_724 (.ofUnique _ _) (fun _ => ()) (g := id) (fun v _ _ h => h v rfl)
    fun _ _ _ => rfl)

def aux_sym_322 {n : ℕ} (σ : Fin n → Bool) : Fin (n + 1) :=
  ⟨Fintype.card {i // σ i = true},
    Nat.lt_succ_of_le ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n))⟩

theorem aux_eq_lem_14100 {n : ℕ} {σ τ : Fin n → Bool} (h : aux_sym_322 σ = aux_sym_322 τ) :
    ∃ e : Fin n ≃ Fin n, ∀ i, σ (e i) = τ i := by
  have hc : ∀ c, Fintype.card {i // τ i = c} = Fintype.card {i // σ i = c} := by
    rintro (_ | _)
    · simpa using Fintype.card_compl_eq_card_compl (τ · = true) (σ · = true)
        (congrArg Fin.val h).symm
    · exact (congrArg Fin.val h).symm
  exact ⟨.ofFiberEquiv fun c => Fintype.equivOfCardEq (hc c), Equiv.ofFiberEquiv_map _⟩

theorem finset_le_lem_36 (hG : 0 < G) {S T : (∀ v, X v) → ℚ} (y : V → P) (hS : S ≠ 0) (hT : T ≠ 0)
    (h : S + T ≠ 0) :
    ψ.val (AuxStruct302.auxDef_12120 B (S + T)) y ≤ max (ψ.val (AuxStruct302.auxDef_12120 B S) y) (ψ.val (AuxStruct302.auxDef_12120 B T) y) +
      ψ.val (AuxStruct302.auxDef_12120 B (finset_aux (A := Bool) (univ : Finset V))) y := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have h1 : ∀ {X : V → Type} [∀ v, Fintype (X v)] (R : (∀ v, X v) → ℚ),
        ψ.val (AuxStruct302.auxDef_12120 B R) y = 0 := fun R => ψ.aux_sym_10984 R y fun u => isEmptyElim u
    simp [h1]
  refine le_of_log_lem_25 1 hG.le fun n => ?_
  set m := max (ψ.val (AuxStruct302.auxDef_12120 B S) y) (ψ.val (AuxStruct302.auxDef_12120 B T) y)
  set t := fun σ : Fin n → Bool => aux_decl_529 (X := fun _ => X) fun i => cond (σ i) S T
  have hc : ∀ σ : Fin n → Bool, ∀ i, cond (σ i) S T ≠ 0 := fun σ i => by
    cases σ i; exacts [hT, hS]
  set U := fun k : Fin (n + 1) => ∑ σ : {σ // aux_sym_322 σ = k}, t σ.1
  have hu := sum_eq_lem_73 ψ (fun _ : Fin n => ne_zero_of_finset_lem_31 (A := Bool) univ) y
  have hk : ∀ k : Fin (n + 1), AuxStruct302.auxDef_12120 B (U k) ≠ 0 →
      ψ.val (AuxStruct302.auxDef_12120 B (U k)) y ≤
        n * m + n * ψ.val (AuxStruct302.auxDef_12120 B (finset_aux (A := Bool) univ)) y := by
    intro k hk
    rcases isEmpty_or_nonempty {σ // aux_sym_322 σ = k} with _ | aux_sym_8036
    · exact (hk ((congrArg (AuxStruct302.auxDef_12120 B) (Fintype.sum_empty _)).trans aux_eq_zero_lem_967)).elim
    obtain ⟨σ₀⟩ := id aux_sym_8036
    have hr : aux_sym_4249.AuxNs451 (U k) (aux_sym_6806 (finset_aux (A := {σ // aux_sym_322 σ = k}) univ) (t σ₀.1)) :=
      AuxNs451.aux_sym_39 fun σ => by
        obtain ⟨e, he⟩ := aux_eq_lem_14100 (σ₀.2.trans σ.2.symm)
        refine AuxNs451.sub' (fun v a j => a (e.symm j)) fun z => ?_
        simp only [t, aux_decl_529]
        refine Eq.trans ?_ (e.prod_comp _)
        simp [he]
    calc _ ≤ _ := aux_le_lem_8051 ψ (aux_sym_7606.aux_lem_17553 hr)
      _ = _ := aux_eq_lem_7258 ψ (ne_zero_of_finset_lem_31 _) (aux_ne_zero_lem_475 (hc σ₀.1)) y
      _ ≤ ψ.val (AuxStruct302.auxDef_12120 B (aux_sym_9569 n (finset_aux (A := Bool) univ))) y + n * m := by
        refine add_le_add ((aux_le_lem_8051 ψ (aux_sym_7606.aux_lem_17553 ((of_finset_card_lem_8 univ
          (Fintype.card_subtype_le _)).aux_sym_81))).trans
          (aux_le_lem_8051 ψ (aux_sym_7606.aux_lem_17553 (of_finset_lem_283 univ n).2.aux_sym_81))) ?_
        rw [sum_eq_lem_73 ψ (hc σ₀.1)]
        refine (sum_le_sum fun i _ => (?_ : _ ≤ m)).trans (by simp)
        cases (σ₀ : Fin n → Bool) i
        exacts [le_max_right _ _, le_max_left _ _]
      _ = _ := by rw [aux_eq_lem_10077, hu]; simp [add_comm]
  have hF : AuxStruct302.auxDef_12120 B (aux_decl_529 (X := fun _ => X) fun _ : Fin n => S + T) =
      ∑ k, AuxStruct302.auxDef_12120 B (U k) := by
    funext z w x
    simp only [AuxStruct302.auxDef_12120, Finset.sum_apply, U]
    rw [Fintype.sum_fiberwise aux_sym_322 fun σ => t σ x]
    simp only [t, aux_decl_529]
    exact (prod_congr rfl fun i _ => by simp [Fintype.sum_bool]).trans
      (Fintype.prod_sum fun i c => cond c S T fun v => x v i)
  have := aux_lem_504 ψ hG _ y hk (by rw [← hF]; exact aux_iff_lem_1009.2 (aux_ne_zero_lem_475 fun _ => h))
  rw [← hF, sum_eq_lem_73 ψ fun _ => h] at this
  simp at this
  push_cast [one_mul]
  nlinarith

theorem aux_lem_32147 (hG : 0 < G) : ∃ F : AuxStruct18 P, ψ.AuxNs652 F id id :=
  ⟨{ val := fun x => ψ.val (AuxStruct302.auxDef_12120 B x.T) x.y
     zero := ψ.zero
     mono := fun _ _ _ h _ => aux_le_lem_8051 ψ (aux_sym_7606.aux_lem_17553 h)
     mul := fun _ _ y hS hT => aux_eq_lem_7258 ψ hS hT y
     push := fun h _ y hT => ψ.push h y (aux_iff_lem_1009.2 hT)
     add := fun _ _ => finset_le_lem_36 ψ hG
     aux_sym_10984 := ψ.aux_sym_10984 }, fun _ _ => rfl⟩

omit [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
theorem prod_lem_89 (T : AuxStruct302 B Z W V X) (m ν : ℕ)
    (u : Fin m → B → (Fin ν → Z) → Fin ν → W) (θ : Fin m → B → (Fin ν → Z) → ℚ)
    (hθ : ∀ s b z, θ s b z = 0 ∨ θ s b z = 1) :
    ∃ u' θ', (∀ b z, θ' b z = 0 ∨ θ' b z = 1) ∧ ∀ x : ∀ v, Fin (m * ν) → X v,
      (T.aux_sym_9569 (m * ν)).aux_decl_17 u' θ' x =
        ∏ s, (T.aux_sym_9569 ν).aux_decl_17 (u s) (θ s) fun v i => x v (finProdFinEquiv (s, i)) := by
  set e := @finProdFinEquiv m ν
  refine ⟨fun b z k => u (e.symm k).1 b (fun i => z (e ((e.symm k).1, i))) (e.symm k).2,
    fun b z => ∏ s, θ s b fun i => z (e (s, i)), fun b z => ?_, fun x => ?_⟩
  · exact prod_induction _ (fun a => a = 0 ∨ a = 1) (fun a b ha hb => by
      rcases ha with rfl | rfl <;> simpa) (.inr rfl) fun s _ => hθ _ _ _
  simp only [AuxStruct302.aux_decl_17, AuxStruct302.aux_sym_9569, Fintype.prod_sum]
  refine Fintype.sum_equiv ⟨fun z s b i => z b (e (s, i)),
    fun z b k => z (e.symm k).1 b (e.symm k).2,
    fun z => by simp, fun z => by simp⟩ _ _ fun z => ?_
  rw [prod_mul_distrib]
  congr 1
  · exact prod_comm
  · rw [← e.prod_comp, ← univ_product_univ, prod_product]
    simp

end aux_sym_4249.AuxNs65.AuxNs6390
