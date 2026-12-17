module

public import Proofs.Topology.TendstoFilterLogLe
public import Proofs.Euclidean.EuclideanFilterDist

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

open AuxNs1051

namespace Liouville

theorem dist_norm_le_lem {κ : ℝ} (hκ : 0 < κ) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → AuxNs119) (e : aux_sym_7379 → Λ) (π : AuxNs119 → Λ),
      Function.Injective pos ∧ (∀ l, pos (e l) = euclideanDef_3 l) ∧
        ∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ ∧ ‖pos (π p)‖ ≤ 1 := by
  classical
  obtain ⟨t, aux_sym_1270, ht, hcov⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : AuxNs119) 1) hκ
  set S : Finset AuxNs119 := ht.toFinset ∪ univ.image euclideanDef_3
  let e : aux_sym_7379 → S := fun l => ⟨euclideanDef_3 l, mem_union_right _ (mem_image_of_mem _ (mem_univ l))⟩
  have h_step_42453 : ∀ p : AuxNs119, ∃ q : S, ‖p‖ ≤ 1 → dist p q ≤ κ ∧ ‖(q : AuxNs119)‖ ≤ 1 := fun p => by
    by_cases hp : ‖p‖ ≤ 1
    · obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.1 (hcov (mem_closedBall_zero_iff.2 hp))
      exact ⟨⟨q, mem_union_left _ (ht.mem_toFinset.2 hq)⟩,
        fun _ => ⟨(Metric.mem_ball.1 hpq).le, mem_closedBall_zero_iff.1 (aux_sym_1270 hq)⟩⟩
    · exact ⟨e (0, true), fun h => absurd h hp⟩
  choose π hπ using h_step_42453
  exact ⟨S, inferInstance, inferInstance, Subtype.val, e, π, Subtype.val_injective, fun _ => rfl, hπ⟩

theorem aux_injective_lem_252 : Function.Injective euclideanDef_3 := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have h0 := congrArg (fun p : AuxNs119 => p 0) h
  have h1 := congrArg (fun p : AuxNs119 => p 1) h
  revert h0 h1
  fin_cases i <;> fin_cases j <;> cases b <;> cases c <;> norm_num [euclideanDef_3]

theorem dist_eq_lem_72 (b c : Bool) : dist (euclideanDef_3 (0, b)) (euclideanDef_3 (1, c)) ^ 2 = 128 := by
  rw [EuclideanSpace.dist_sq_eq]
  cases b <;> cases c <;> simp [euclideanDef_3, Real.dist_eq] <;> norm_num

variable {Λ : Type} {pos : Λ → AuxNs119} {e : aux_sym_7379 → Λ}

def auxDef_13736 (e : aux_sym_7379 → Λ) (p q : Λ) : Prop := ∀ i b, (p, q) ≠ (e (i, b), e (i, !b))

theorem aux_lem_2040 (he : ∀ l, pos (e l) = euclideanDef_3 l) (b c : Bool) : auxDef_13736 e (e (0, b)) (e (1, c)) := by
  have hinj : ∀ l l', e l = e l' → l = l' := fun l l' h => aux_injective_lem_252 (by rw [← he, ← he, h])
  intro i b' h
  have h0 := congrArg Prod.fst (hinj _ _ (congrArg Prod.fst h))
  have h1 := congrArg Prod.fst (hinj _ _ (congrArg Prod.snd h))
  exact zero_ne_one (h0.trans h1.symm)

theorem sum_le_of_dist_lem_4 (he : ∀ l, pos (e l) = euclideanDef_3 l) (f : AuxStruct18 Λ) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ p q, auxDef_13736 e p q → f.d p q ≤ s * dist (pos p) (pos q)) :
    ∑ i, f.d (e (i, true)) (e (i, false)) ≤ 32 * s := by
  have side : ∀ b c, f.d (e (0, b)) (e (1, c)) ^ 2 ≤ 128 * s ^ 2 := fun b c => by
    have h1 := pow_le_pow_left₀ (f.aux_sym_1976 ..) (h _ _ (aux_lem_2040 he b c)) 2
    rwa [mul_pow, he, he, dist_eq_lem_72, mul_comm] at h1
  have hq := f.aux_sym_1413 (e (0, true)) (e (1, true)) (e (0, false)) (e (1, false))
  rw [f.aux_sym_336 (e (1, true)) (e (0, false)), f.aux_sym_336 (e (1, false)) (e (0, true))] at hq
  rw [Fin.sum_univ_two]
  refine le_of_sq_le_sq ?_ (by positivity)
  nlinarith [side true true, side true false, side false true, side false false,
    sq_nonneg (f.d (e (0, true)) (e (0, false)) - f.d (e (1, true)) (e (1, false)))]

theorem log_card_le_lem_46 (f : AuxStruct18 Λ) (e : aux_sym_7379 → Λ) (Q : Type) [Fintype Q] [DecidableEq Q] [Nonempty Q] :
    f.val (aux_sym_2072 (aux_sym_4875 Q) e) ≤ (∑ i, f.d (e (i, true)) (e (i, false))) * Real.log (Fintype.card Q) := by
  have h : AuxNs451 (aux_sym_4875 Q) (aux_decl_662 (fun (i : Fin 2) b => ((i, !b) : aux_sym_7379)) fun _ => Q) :=
    AuxNs451.sub' (fun _ x _ => x) fun _ => by simp [aux_sym_4875, aux_decl_662]
  refine (f.aux_sym_81 h e).trans_eq ?_
  rw [f.aux_decl_662, sum_mul]
  rfl

theorem dist_norm_le_lem_4 (F : Flat) {ι : Type} (l : ι → AuxNs835 AuxNs119) (hl : ∀ i v, ‖(l i).y v‖ ≤ 1) {δ κ : ℝ}
    (hκ : 0 < κ) (h_step_44076 : ∀ i, 4 * (κ * (l i).sumLogIndexCard) ≤ δ) : ∃ γ > 0, ∀ (Λ : Type) (pos : Λ → AuxNs119) (e : aux_sym_7379 → Λ)
      (π : AuxNs119 → Λ), (∀ l, pos (e l) = euclideanDef_3 l) → (∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ ∧ ‖pos (π p)‖ ≤ 1) →
      ∀ (x : AuxNs835 AuxNs119) (N v : ℝ), (∀ u, ‖x.y u‖ ≤ 1) → x.sumLogIndexCard ≤ N →
        (∀ G : Flat, G.IsMonotoneForDyadicRestriction → G.AuxNs5223 → (∀ i, G.val (l i) ≤ F.val (l i) + δ) → v ≤ G.val x) →
        ∀ f : AuxStruct18 Λ, f.IsMonotoneForDyadicRestriction → (∀ p q, auxDef_13736 e p q → f.d p q ≤ dist (pos p) (pos q)) →
          ∑ i, f.d (e (i, true)) (e (i, false)) ≤ 32 - γ ∨
          (∃ i, F.val (aux_sym_2072 (l i).T (pos ∘ π ∘ (l i).y)) + δ / 4 ≤ f.val (aux_sym_2072 (l i).T (π ∘ (l i).y))) ∨
          v - 2 * κ * N ≤ f.val (aux_sym_2072 x.T (π ∘ x.y)) := by
  obtain ⟨γ, hγ, h_step_33586⟩ := aux_decl_93 κ hκ
  refine ⟨γ, hγ, fun Λ pos e π he hπ x N v hx hN aux_sym_6589 f hf hd => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  obtain ⟨G, hG, hG', hle⟩ := h_step_33586 Λ pos e he _ f hf hd h1.le
  have below : ∀ (z : AuxNs835 AuxNs119) (M : ℝ), (∀ u, ‖z.y u‖ ≤ 1) → z.sumLogIndexCard ≤ M →
      G.val z ≤ f.val (aux_sym_2072 z.T (π ∘ z.y)) + 2 * κ * M := fun z M hz hM => by
    have hn := z.aux_lem_3916.mono hM
    have a := hle (aux_sym_2072 z.T (π ∘ z.y)) M hn fun u => (hπ _ (hz u)).2
    have b := G.aux_le_lem_6496 (x := aux_sym_2072 z.T (pos ∘ π ∘ z.y)) hn z.y hκ.le fun u => by
      rw [G.aux_sym_8423, dist_comm]; exact (hπ _ (hz u)).1
    have c : G.val z ≤ f.val (aux_sym_2072 z.T (π ∘ z.y)) + κ * M + κ * M := b.trans (add_le_add_left a _)
    linarith
  have h_step_46039 : ∀ i, G.val (l i) ≤ F.val (l i) + δ := fun i => by
    have a : F.val (aux_sym_2072 (l i).T (pos ∘ π ∘ (l i).y)) ≤ F.val (l i) + κ * (l i).sumLogIndexCard :=
      F.aux_le_lem_6496 (l i).aux_lem_3916 (pos ∘ π ∘ (l i).y) hκ.le fun u => by
        rw [F.aux_sym_8423]; exact (hπ _ (hl i u)).1
    linarith [below (l i) _ (hl i) le_rfl, h2 i, h_step_44076 i]
  linarith [aux_sym_6589 G hG hG' h_step_46039, below x N hx hN]

end Liouville

end aux_sym_4249
