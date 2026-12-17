module

public import Proofs.Convex.ConvexDerivFilterEq2
public import Proofs.Topology.TendstoNhdsFilter29
import Proofs.Calculus.DerivFilterFinset2
import Proofs.Euclidean.EuclideanDerivFilterLe

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

theorem HasStrictFourCycleDiagonalCost.aux_sym_3472 {O : AuxNs5159} (h : HasStrictFourCycleDiagonalCost O) : HasMonotoneFlatCostWith O := by
  obtain ⟨F, hF, hlt⟩ := h
  obtain ⟨Q, G, i, rfl, hG⟩ := F.aux_eq_lem_11790 hF
  by_cases hn : AuxNs1909.AuxNs1658 G
  · simp only [AuxStruct18.aux_eq_lem_2930] at hlt
    exact absurd (hn.aux_sym_3439 (i 0) (i 1) (i 2) (i 3)) (not_le.2 hlt)
  · exact AuxNs1909.aux_lem_33358 hn hG

noncomputable def euclideanDef_3 (l : Fin 2 × Bool) : AuxNs119 :=
  !₂[0, -3] + EuclideanSpace.single l.1 (if l.2 then 8 else -8)

private theorem aux_injective_lem_252 : Function.Injective euclideanDef_3 := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have h0 := congrArg (· 0) h
  have h1 := congrArg (· 1) h
  revert h0 h1
  fin_cases i <;> fin_cases j <;> cases b <;> cases c <;> norm_num [euclideanDef_3]

private theorem norm_le_lem_15 (l : Fin 2 × Bool) : 1 < ‖euclideanDef_3 l‖ ∧ ‖euclideanDef_3 l‖ ≤ 11 := by
  revert l
  simp only [Prod.forall, Fin.forall_fin_two, Bool.forall_bool]
  norm_num [euclideanDef_3, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.lt_sqrt, Real.sqrt_le_left]

private theorem dist_eq_lem_67 (b c : Bool) :
    dist (euclideanDef_3 (1, b)) (euclideanDef_3 (0, c)) ^ 2 = 128 := by
  cases b <;> cases c <;>
    norm_num [euclideanDef_3, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.sq_sqrt]

private theorem aux_lem_24974 (i : Fin 3) :
    euclideanDef_3 (![(0, false), (0, true), (1, true)] i) + !₂[0, 3] =
      (![!₂[-8, 0], !₂[8, 0], !₂[0, 8]] : Fin 3 → AuxNs119) i := by
  fin_cases i <;> ext j <;> fin_cases j <;> norm_num [euclideanDef_3]

private theorem norm_le_of_dist_sum_lem {Λ Q : Type} (pos : Λ → AuxNs119) (e : Fin 2 × Bool → Λ)
    (he : ∀ l, pos (e l) = euclideanDef_3 l) (G : AuxNs4435 Q) (ι : Λ → Q) {δ ε : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1 / 2) (hε : 0 ≤ ε) (h_step_25730 : 816 * δ ≤ ε ^ 2)
    (hd : ∀ p q : Λ, (∀ i b, (p, q) ≠ (e (i, b), e (i, !b))) →
      G.d (ι p) (ι q) ≤ dist (pos p) (pos q))
    (hs : 32 - δ ^ 2 / 32 ≤ ∑ i, G.d (ι (e (i, true))) (ι (e (i, false)))) :
    ∃ F' : Flat, (∀ O, G.AuxNs462 O → F'.AuxNs462 O) ∧ F'.AuxNs5223 ∧ ∀ (x : AuxNs835 Λ) (N : ℝ), x.AuxNs1751 N →
      (∀ v, ‖pos (x.y v)‖ ≤ 1) →
      F'.val { x with y := pos ∘ x.y } ≤ G.val { x with y := ι ∘ x.y } + (ε + 17 * δ) * N := by
  have hinj : e.Injective := fun l l' h =>
    aux_injective_lem_252 (by simpa only [he] using congrArg pos h)
  have hsq : ∀ b c, G.d (ι (e (1, b))) (ι (e (0, c))) ^ 2 ≤ 128 := fun b c => by
    rw [← dist_eq_lem_67 b c, ← he, ← he]
    refine pow_le_pow_left₀ (G.aux_sym_1976 _ _) (hd _ _ fun i d h => ?_) 2
    cases hinj (Prod.mk.inj h).1
    cases hinj (Prod.mk.inj h).2
  rw [Fin.sum_univ_two, G.aux_sym_336 (ι (e (0, true)))] at hs
  obtain ⟨r, hr, θ, hθ, hab, hq, aux_sym_2511, h_step_18966⟩ := AuxNs1909.deriv_dist_le_lem_3 G _ _ _ _ hδ hδ1
    (hsq true false) (hsq true true) (hsq false false) (hsq false true) hs
  obtain ⟨F', h_step_50198, h_step_5346, hF'⟩ :=
    G.aux_decl_892 _ _ _ r θ hr hθ hab hq aux_sym_2511 _ _ _ !₂[0, 3] rfl rfl rfl (by simp)
  refine ⟨F', h_step_5346, h_step_50198, fun x N hN hx => ?_⟩
  choose l h_step_17229 aux_sym_2961 aux_sym_2101 using fun v => AuxNs1909.sum_le_lem_161 (pos (x.y v)) (hx v)
  have aux_sym_8036 : ∀ v i c, x.y v ≠ e (i, c) := fun v i c h => by
    have := hx v
    rw [h, he] at this
    linarith [(norm_le_lem_15 (i, c)).1]
  refine (F'.aux_le_lem_6496 (x := { x with y := _ }) (r := 17 * δ) hN (pos ∘ x.y) (by linarith)
    fun v => ?_).trans
    ((add_le_add (hF' { x with y := ι ∘ x.y } N ε l hN hε (fun v => ⟨h_step_17229 v, aux_sym_2961 v⟩) fun v => ?_)
      le_rfl).trans_eq (by ring))
  · simp only [F'.aux_sym_8423, Function.comp_apply, eq_sub_of_add_eq (aux_sym_2101 v).symm, dist_sub_right]
    exact AuxNs1909.dist_sum_le_lem_32 (h_step_17229 v) (aux_sym_2961 v) h_step_18966
  · refine (AuxNs1909.aux_le_lem_2147 (h_step_17229 v) (aux_sym_2961 v) h_step_18966 (R := 1 + 11) (fun i => G.aux_sym_1976 _ _)
      (fun i => ?_) (fun i => ?_)).trans (by linarith)
    all_goals rw [aux_sym_2101 v, ← aux_lem_24974 i, dist_add_right]
    · rw [← he]
      fin_cases i <;> exact hd _ _ fun j c h => aux_sym_8036 v j c (Prod.mk.inj h).1
    · exact (dist_le_norm_add_norm _ _).trans (add_le_add (hx v) (norm_le_lem_15 _).2)

theorem aux_decl_93 (κ : ℝ) (hκ : 0 < κ) : ∃ γ > 0, ∀ (Λ : Type) (pos : Λ → AuxNs119)
    (e : Fin 2 × Bool → Λ),
    (∀ l, pos (e l) = euclideanDef_3 l) → ∀ (O : AuxNs5159) (G : AuxStruct18 Λ), G.AuxNs462 O →
      (∀ p q : Λ, (∀ i b, (p, q) ≠ (e (i, b), e (i, !b))) → G.d p q ≤ dist (pos p) (pos q)) →
      32 - γ ≤ ∑ i, G.d (e (i, true)) (e (i, false)) →
      ∃ F' : Flat, F'.AuxNs462 O ∧ F'.AuxNs5223 ∧ ∀ (x : AuxNs835 Λ) (N : ℝ), x.AuxNs1751 N →
        (∀ v, ‖pos (x.y v)‖ ≤ 1) →
        F'.val { x with y := pos ∘ x.y } ≤ G.val x + κ * N := by
  obtain ⟨δ, aux_sym_6035, hδ1, h_step_22942, h_step_25730⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ δ ≤ κ / 34 ∧ δ ≤ (κ / 2) ^ 2 / 816 :=
    ⟨_, by positivity, min_le_left _ (min (κ / 34) ((κ / 2) ^ 2 / 816)),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨δ ^ 2 / 32, by positivity, fun Λ pos e he O G hG hd hs => ?_⟩
  obtain ⟨Q, G', ι, rfl, hG'⟩ := G.aux_eq_lem_11790 hG
  obtain ⟨F', h_step_5346, h_step_50198, hF'⟩ := norm_le_of_dist_sum_lem pos e he G' ι aux_sym_6035 hδ1 (by positivity : 0 ≤ κ / 2)
    (by linarith) (by simpa only [AuxStruct18.aux_eq_lem_2930] using hd) (by simpa only [AuxStruct18.aux_eq_lem_2930] using hs)
  refine ⟨F', h_step_5346 O hG', h_step_50198, fun x N hN hx => (hF' x N hN hx).trans ?_⟩
  obtain ⟨A, -, hA⟩ := hN
  have aux_sym_6804 : 0 ≤ N := (sum_nonneg fun v _ => Real.log_natCast_nonneg _).trans hA
  change _ ≤ G'.val { x with y := ι ∘ x.y } + κ * N
  nlinarith [mul_le_mul_of_nonneg_right h_step_22942 aux_sym_6804]

end aux_sym_4249
