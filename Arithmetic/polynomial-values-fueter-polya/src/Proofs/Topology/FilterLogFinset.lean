module

public import Proofs.Topology.TendstoNhdsFilterLe9
public import Proofs.Finset.FinsetSum13

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs4565
variable {V M P : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype M]
  [DecidableEq M] {T : (∀ v, X v) → ℚ} {S : Finset V} {c : ∀ v, X v → M}

theorem aux_lem_3499 (hS : S.Nonempty) (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    AuxNs451 T (finsetDef_320 S q c T) := by
  obtain ⟨u₀, h_step_22970⟩ := hS
  let G : M → (∀ v, X v) → ℚ := fun m x => if ∀ u ∈ S, c u (x u) = m then T x else 0
  have h : T = fun x => ∑ m, 1 * G m x := by
    funext x
    rw [sum_eq_single (c u₀ (x u₀)) (fun m _ hm => ?_) fun h => (h (mem_univ _)).elim, one_mul]
    · by_cases hx : T x = 0
      · simp only [G, hx, ite_self]
      · exact (ite_eq_left fun u hu => hc _ hx u hu u₀ h_step_22970).symm
    · rw [one_mul]
      exact ite_eq_right fun h => hm (h u₀ h_step_22970).symm
  have h' : AuxNs451 T (aux_sym_8914 q G) := h ▸ AuxNs451.sum_lem_62 q (fun _ _ => 1) G
  exact h'

omit [∀ v, Fintype (X v)] [Fintype M] in
theorem aux_lem_8874 (q : V) (n : ℕ) (z : ∀ v, Fin n → X v × M) : aux_sym_9569 n (finsetDef_320 S q c T) z =
    finsetDef_320 S q (fun v a i => c v (a i)) (aux_sym_9569 n T) fun v => (fun i => (z v i).1, fun i => (z v i).2) := by
  simp only [finsetDef_320, aux_sym_9569, Fintype.prod_ite_zero, funext_iff]
  exact ite_congr (propext ⟨fun h u hu i => h i u hu, fun h i u hu => h u hu i⟩) (fun _ => rfl) fun _ => rfl

omit [DecidableEq V] [∀ v, Fintype (X v)] [Fintype V] [Fintype M] [DecidableEq M] in
theorem aux_eq_lem_14965 (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) {n : ℕ} {x : ∀ v, Fin n → X v}
    (hx : aux_sym_9569 n T x ≠ 0) : ∀ u ∈ S, ∀ v ∈ S, (fun i => c u (x u i)) = fun i => c v (x v i) :=
  fun u hu v aux_sym_6589 => funext fun i => hc _ (prod_ne_zero_iff.1 hx i (mem_univ i)) u hu v aux_sym_6589

variable (F : AuxStruct18 P)

theorem log_finset_le_lem_59 (h0 : T ≠ 0) (y : V → P) (wt : ∀ v, X v → ℝ) (hS : S.Nonempty)
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    (auxDef_11793 F y).auxDef_2674 (finsetDef_320 S q c T) (fun v a => wt v a.1) ≤ (auxDef_11793 F y).auxDef_2674 T wt +
      ((F.g fun v : (insert q S : Finset V) => y v) - F.g fun v : S => y v) * Real.log (Fintype.card M) := by
  refine AuxNs2581.aux_le_lem_8511 _ ((aux_lem_3499 hS hc q).aux_sym_356 h0) _ fun n τ hτ => ?_
  set b : V → ℝ := fun v => ∑ a : X v × M, wt v a.1 * τ v a
  have hres : AuxNs451 (aux_decl_365 (fun _ a => a) (finsetDef_320 S q c T) n τ)
      (finsetDef_320 S q (fun v a i => c v (a i)) (aux_sym_23 T wt n b)) := by
    refine aux_lem_9178 (fun v a => AuxNs1568 a (τ v)) (fun _ a => (fun i => (a i).1, fun i => (a i).2))
      (fun z hz => ?_) fun z hz => (aux_ne_zero_lem_631 hz).1
    have hz' : ∀ v, ∑ i, wt v (z v i).1 = b v := fun v => (hz v).sum_lem_2 fun a => wt v a.1
    rw [aux_sym_760, ite_eq_left hz, aux_lem_8874]
    simp only [finsetDef_320, aux_sym_23, hz', implies_true, ite_true]
  have h_step_26491 : aux_sym_23 T wt n b ≠ 0 := fun h1 => hres.aux_sym_356 hτ (by
    funext z
    simp only [h1, finsetDef_320, Pi.zero_apply, ite_self])
  have h1 := (auxDef_11793 F y).sum_le_lem_429 h0 wt h_step_26491
  have h2 := (F.aux_sym_81 hres y).trans (F.log_finset_le_lem_29 (aux_sym_23 T wt n b) y S hS (fun v a i => c v (a i))
    (fun x hx => aux_eq_lem_14965 hc (ite_ne_right_iff.1 hx).2) q)
  have h3 : sumDef_80 (fun v (a : X v × M) => wt v a.1) τ = ∑ v, b v := rfl
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h2
  simp only [aux_eq_lem_4486] at h1 ⊢
  linarith

end aux_sym_4249.AuxNs65.AuxNs4565
