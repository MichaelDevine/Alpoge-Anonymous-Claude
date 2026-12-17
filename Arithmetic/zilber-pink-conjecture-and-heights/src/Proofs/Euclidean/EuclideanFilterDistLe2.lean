module

public import Proofs.Matrix.MatrixFilterExpLe3
public import Proofs.Euclidean.EuclideanFilterDist3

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
  obtain ⟨t, aux_sym_1270, ht⟩ := (isCompact_closedBall (0 : AuxNs119) 1).elim_nhds_subcover
    (fun x => Metric.ball x κ) fun x _ => Metric.ball_mem_nhds x hκ
  let S := t ∪ univ.image euclideanDef_3
  let e : aux_sym_7379 → S := fun l => ⟨euclideanDef_3 l, mem_union_right _ (mem_image_of_mem _ (mem_univ l))⟩
  refine ⟨S, inferInstance, inferInstance, Subtype.val, e, fun p =>
    if h : ∃ c ∈ t, p ∈ Metric.ball c κ then ⟨h.choose, mem_union_left _ h.choose_spec.1⟩
    else e (0, true),
    Subtype.val_injective, fun _ => rfl, fun p hp => ?_⟩
  obtain ⟨c, hc, hpc⟩ := Set.mem_iUnion₂.1 (ht (mem_closedBall_zero_iff.2 hp))
  have h : ∃ c ∈ t, p ∈ Metric.ball c κ := ⟨c, hc, hpc⟩
  simp only [h, ↓reduceDIte]
  exact ⟨(Metric.mem_ball.1 h.choose_spec.2).le, mem_closedBall_zero_iff.1 (aux_sym_1270 _ h.choose_spec.1)⟩

theorem aux_injective_lem_252 : Function.Injective euclideanDef_3 := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have h' := congrArg (fun x : AuxNs119 => (x 0, x 1)) h
  fin_cases i <;> fin_cases j <;> cases b <;> cases c <;> first | rfl | norm_num [euclideanDef_3] at h'

theorem dist_eq_lem_72 (b c : Bool) : dist (euclideanDef_3 (0, b)) (euclideanDef_3 (1, c)) ^ 2 = 128 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  cases b <;> cases c <;> norm_num [euclideanDef_3, Real.dist_eq]

variable {Λ : Type} {pos : Λ → AuxNs119} {e : aux_sym_7379 → Λ}

def auxDef_13736 (e : aux_sym_7379 → Λ) (p q : Λ) : Prop := ∀ i b, (p, q) ≠ (e (i, b), e (i, !b))

theorem aux_lem_2040 (he : ∀ l, pos (e l) = euclideanDef_3 l) (b c : Bool) :
    auxDef_13736 e (e (0, b)) (e (1, c)) := by
  intro i b' h
  have inj : Function.Injective e := fun l l' h => aux_injective_lem_252 (by rw [← he l, ← he l', h])
  exact zero_ne_one (α := Fin 2) ((congrArg Prod.fst (inj (Prod.mk.inj h).1)).trans
    (congrArg Prod.fst (inj (Prod.mk.inj h).2)).symm)

theorem sum_le_of_dist_lem_4 (he : ∀ l, pos (e l) = euclideanDef_3 l) (f : AuxStruct18 Λ) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ p q, auxDef_13736 e p q → f.d p q ≤ s * dist (pos p) (pos q)) :
    ∑ i, f.d (e (i, true)) (e (i, false)) ≤ 32 * s := by
  have side : ∀ b c, f.d (e (0, b)) (e (1, c)) ^ 2 ≤ s ^ 2 * 128 := fun b c => by
    have := pow_le_pow_left₀ (f.aux_sym_1976 _ _) (h _ _ (aux_lem_2040 he b c)) 2
    rwa [mul_pow, he, he, dist_eq_lem_72] at this
  have hq := f.aux_sym_1413 (e (0, true)) (e (1, true)) (e (0, false)) (e (1, false))
  rw [f.aux_sym_336 (e (1, true)) (e (0, false)), f.aux_sym_336 (e (1, false)) (e (0, true))] at hq
  rw [Fin.sum_univ_two]
  nlinarith [hs, side true true, side false true, side false false, side true false,
    sq_nonneg (f.d (e (0, true)) (e (0, false)) - f.d (e (1, true)) (e (1, false)))]

theorem log_card_le_lem_46 (f : AuxStruct18 Λ) (e : aux_sym_7379 → Λ) (Q : Type) [Fintype Q] [DecidableEq Q]
    [Nonempty Q] :
    f.val (aux_sym_2072 (aux_sym_4875 Q) e) ≤
      (∑ i, f.d (e (i, true)) (e (i, false))) * Real.log (Fintype.card Q) := by
  have aux_sym_8036 : aux_sym_4875 Q ≠ 0 := fun h => by simpa [aux_sym_4875] using congrFun h fun _ => Classical.ofNonempty
  refine (f.mono _ (aux_decl_662 (fun (i : Fin 2) b => (i, !b)) fun _ => Q) e
    (AuxNs451.sub' (fun _ q _ => q) fun z => by simp [aux_sym_4875, aux_decl_662]) aux_sym_8036).trans_eq ?_
  rw [f.aux_decl_662, sum_mul]
  rfl

theorem dist_norm_le_lem_4 (F : Flat) {ι : Type} (l : ι → AuxNs835 AuxNs119) (hl : ∀ i v, ‖(l i).y v‖ ≤ 1)
    {δ κ : ℝ} (hκ : 0 < κ) (h_step_44076 : ∀ i, 4 * (κ * (l i).sumLogIndexCard) ≤ δ) :
    ∃ γ > 0, ∀ (Λ : Type) (pos : Λ → AuxNs119) (e : aux_sym_7379 → Λ) (π : AuxNs119 → Λ),
      (∀ l, pos (e l) = euclideanDef_3 l) →
      (∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ ∧ ‖pos (π p)‖ ≤ 1) →
      ∀ (x : AuxNs835 AuxNs119) (N v : ℝ), (∀ u, ‖x.y u‖ ≤ 1) → x.sumLogIndexCard ≤ N →
        (∀ G : Flat, G.IsMonotoneForDyadicRestriction → G.AuxNs5223 → (∀ i, G.val (l i) ≤ F.val (l i) + δ) → v ≤ G.val x) →
        ∀ f : AuxStruct18 Λ, f.IsMonotoneForDyadicRestriction → (∀ p q, auxDef_13736 e p q → f.d p q ≤ dist (pos p) (pos q)) →
          ∑ i, f.d (e (i, true)) (e (i, false)) ≤ 32 - γ ∨
          (∃ i, F.val (aux_sym_2072 (l i).T (pos ∘ π ∘ (l i).y)) + δ / 4 ≤
            f.val (aux_sym_2072 (l i).T (π ∘ (l i).y))) ∨
          v - 2 * κ * N ≤ f.val (aux_sym_2072 x.T (π ∘ x.y)) := by
  obtain ⟨γ, hγ, hr⟩ := aux_decl_93 κ hκ
  refine ⟨γ, hγ, fun Λ pos e π he hπ x N v hx hN aux_sym_6589 f hf hd => ?_⟩
  by_contra! hc
  obtain ⟨h1, h2, h3⟩ := hc
  obtain ⟨G, hG, h_step_52989, h_step_22868⟩ := hr Λ pos e he AuxNs5159.aux_decl_103 f hf hd h1.le
  have back : ∀ z : AuxNs835 AuxNs119, (∀ u, ‖z.y u‖ ≤ 1) → ∀ M, z.AuxNs1751 M →
      G.val z ≤ f.val (aux_sym_2072 z.T (π ∘ z.y)) + 2 * κ * M := fun z hz M hM => by
    have h4 : G.val z ≤ G.val (aux_sym_2072 z.T (pos ∘ π ∘ z.y)) + κ * M :=
      G.aux_le_lem_6496 (x := aux_sym_2072 z.T (pos ∘ π ∘ z.y)) hM z.y hκ.le fun u => by
        rw [G.aux_sym_8423, dist_comm]; exact (hπ _ (hz u)).1
    have h5 : G.val (aux_sym_2072 z.T (pos ∘ π ∘ z.y)) ≤ f.val (aux_sym_2072 z.T (π ∘ z.y)) + κ * M :=
      h_step_22868 (aux_sym_2072 z.T (π ∘ z.y)) M hM fun u => (hπ _ (hz u)).2
    linarith
  have hvx := aux_sym_6589 G hG h_step_52989 fun i => by
    have aux_sym_10106 : F.val (aux_sym_2072 (l i).T (pos ∘ π ∘ (l i).y)) ≤ F.val (l i) + κ * (l i).sumLogIndexCard :=
      F.aux_le_lem_6496 (x := l i) (l i).aux_lem_3916 _ hκ.le fun u => by
        rw [F.aux_sym_8423]; exact (hπ _ (hl i u)).1
    linarith [back (l i) (hl i) _ (l i).aux_lem_3916, h2 i, h_step_44076 i]
  obtain ⟨A, hA, hA'⟩ := x.aux_lem_3916
  linarith [back x hx N ⟨A, hA, hA'.trans hN⟩]

end Liouville

end aux_sym_4249
