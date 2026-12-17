module

public import Proofs.Topology.FilterLogFinsetLe6
public import Proofs.Finset.FinsetSum36

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs4565
variable {V M P : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype M]
  [DecidableEq M] {T : (∀ v, X v) → ℚ} {S : Finset V} {c : ∀ v, X v → M}

theorem aux_lem_3499 (hS : S.Nonempty)
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    AuxNs451 T (finsetDef_320 S q c T) := by
  obtain ⟨u₀, h_step_22970⟩ := hS
  obtain ⟨A, hA⟩ := AuxNs451.sum_lem_62 q (fun _ _ => (1 : ℚ)) fun m x =>
    if ∀ u ∈ S, c u (x u) = m then T x else 0
  refine ⟨A, fun x => Eq.trans ?_ (hA x)⟩
  dsimp only
  rw [sum_eq_single (c u₀ (x u₀)) (fun m _ hm => by
    rw [ite_eq_right fun h => hm (h u₀ h_step_22970).symm, mul_zero]) (by simp), one_mul]
  by_cases h0 : T x = 0
  · simp [h0]
  · exact (ite_eq_left fun u hu => hc x h0 u hu u₀ h_step_22970).symm

omit [∀ v, Fintype (X v)] [Fintype M] in
theorem aux_lem_8874 (q : V) (n : ℕ) (z : ∀ v, Fin n → X v × M) : aux_sym_9569 n (finsetDef_320 S q c T) z =
    finsetDef_320 S q (fun v a i => c v (a i)) (aux_sym_9569 n T)
      fun v => (fun i => (z v i).1, fun i => (z v i).2) := by
  simp only [aux_sym_9569, finsetDef_320, Fintype.prod_ite_zero, funext_iff]
  congr 1
  exact propext ⟨fun h u hu i => h i u hu, fun h i u hu => h u hu i⟩

variable (F : AuxStruct18 P)

theorem log_finset_le_lem_59 (h0 : T ≠ 0) (y : V → P) (wt : ∀ v, X v → ℝ) (hS : S.Nonempty)
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    (auxDef_11793 F y).auxDef_2674 (finsetDef_320 S q c T) (fun v a => wt v a.1) ≤ (auxDef_11793 F y).auxDef_2674 T wt +
      ((F.g fun v : (insert q S : Finset V) => y v) - F.g fun v : S => y v) *
        Real.log (Fintype.card M) := by
  obtain ⟨u₀, h_step_22970⟩ := hS
  have aux_sym_8036 : finsetDef_320 S q c T ≠ 0 := by
    obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
    refine Function.ne_iff.2 ⟨fun v => (x v, c u₀ (x u₀)), ?_⟩
    simpa [finsetDef_320] using And.intro (fun u hu => hc x hx u hu u₀ h_step_22970) hx
  refine AuxNs2581.aux_le_lem_8511 _ aux_sym_8036 _ fun n τ hP => ?_
  set b : V → ℝ := fun v => ∑ l, wt v l.1 * τ v l
  let c' : ∀ v, (Fin n → X v) → Fin n → M := fun v a i => c v (a i)
  have key : ∀ z, (∀ v, AuxNs1568 (z v) (τ v)) → aux_decl_365 (fun _ a => a) (finsetDef_320 S q c T) n τ z =
      finsetDef_320 S q c' (aux_sym_23 T wt n b) fun v => (fun i => (z v i).1, fun i => (z v i).2) := by
    intro z hz
    have h_step_26491 : aux_sym_23 T wt n b (fun v i => (z v i).1) = aux_sym_9569 n T (fun v i => (z v i).1) :=
      ite_eq_left fun v => (hz v).sum_lem_2 fun l => wt v l.1
    rw [aux_sym_760, ite_eq_left hz, aux_lem_8874]
    simp only [finsetDef_320, h_step_26491, c']
  have hres : AuxNs451 (aux_decl_365 (fun _ a => a) (finsetDef_320 S q c T) n τ) (finsetDef_320 S q c' (aux_sym_23 T wt n b)) :=
    aux_lem_9178 (fun v a => AuxNs1568 a (τ v)) (fun v a => (fun i => (a i).1, fun i => (a i).2))
      key fun z h => (aux_ne_zero_lem_631 h).1
  have h_step_47835 : aux_sym_23 T wt n b ≠ 0 := by
    obtain ⟨z, hz⟩ := Function.ne_iff.1 hP
    intro h
    rw [key z (aux_ne_zero_lem_631 hz).1] at hz
    simp [finsetDef_320, h] at hz
  have hc' : ∀ x, aux_sym_23 T wt n b x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c' u (x u) = c' v (x v) := by
    intro x hx u hu v aux_sym_6589
    have : aux_sym_9569 n T x ≠ 0 := fun h => hx (by simp [aux_sym_23, h])
    funext i
    exact hc _ (prod_ne_zero_iff.1 this i (mem_univ _)) u hu v aux_sym_6589
  have h2 := F.log_finset_le_lem_29 (aux_sym_23 T wt n b) y S ⟨u₀, h_step_22970⟩ c' hc' q
  change F.val (aux_sym_2072 (finsetDef_320 S q c' (aux_sym_23 T wt n b)) y) ≤ _ at h2
  have h3 := AuxNs2581.sum_le_lem_429 (auxDef_11793 F y) h0 wt h_step_47835
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h2
  change F.val (aux_sym_2072 _ y) + ∑ v, b v ≤ _
  change F.val (aux_sym_2072 _ y) + ∑ v, b v ≤ _ at h3
  linarith [F.aux_sym_81 hres y]

end aux_sym_4249.AuxNs65.AuxNs4565
