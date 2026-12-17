import Proofs.MvPolynomial.MvpolyPolyLinearMap10
import Proofs.Matrix.MatrixDetTraceDefs5

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace aux_sym_4729.M.aux_sym_8725
open MvPolynomial Set Function aux_sym_4729.K
open scoped Classical
variable {k κ : Type} [Field k] [Algebra k ℂ] [Fintype κ] {C : (κ → ℂ) → (κ → ℂ) → Prop} {R d i : ℕ}

theorem aux_sym_187 (S : Set (κ → ℂ)) (d : ℕ) : ∃ a : (κ → Fin (d + 1)) → (κ → Fin (d + 1)) → ℂ, ∀ w,
    w ∈ aux_sym_4292 k C S d ↔ C w w ∧ ∀ l, ∑ μ, a l μ * ∏ i, w i ^ (μ i : ℕ) = 0 := by
  let ν := fun (w : κ → ℂ) (μ : κ → Fin (d + 1)) => ∏ i, w i ^ (μ i : ℕ)
  obtain ⟨U, c⟩ := (Submodule.span ℂ (ν '' aux_sym_4292 k C S d)).exists_isCompl
  have e : ∀ v, (∀ l, ∑ μ, LinearMap.toMatrix' (U.projection _ c.symm) l μ * v μ = 0) ↔ v ∈ Submodule.span ℂ (ν '' aux_sym_4292 k C S d) := fun v => by
    rw [← Submodule.projection_apply_eq_zero_iff c.symm, ← LinearMap.toMatrix'_mulVec]
    exact funext_iff.symm
  refine ⟨_, fun w => ⟨fun h => ⟨h.1, (e _).2 (Submodule.subset_span ⟨w, h, rfl⟩)⟩, fun h => ⟨h.1, fun P l z => ?_⟩⟩⟩
  let f : ((κ → Fin (d + 1)) → ℂ) →ₗ[ℂ] ℂ := ∑ μ ∈ P.support, algebraMap k ℂ (P.coeff μ) • LinearMap.proj fun i => Fin.ofNat (d + 1) (μ i)
  have q : ∀ u, f (ν u) = aeval u P := fun u => by
    rw [aeval_def, eval₂_eq', LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun μ m => congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => congrArg (u i ^ ·) (Nat.mod_eq_of_lt
      (Nat.lt_succ_of_le ((monomial_le_degreeOf i m).trans ((degreeOf_le_totalDegree P i).trans l)))))
  exact (q w).symm.trans ((Submodule.span_le (p := LinearMap.ker f)).2 (by rintro _ ⟨u, t, rfl⟩; exact (q u).trans (t.2 P l z)) ((e _).1 h.2))
theorem aux_eq_lem_5506 (i j R : ℕ) : A i (A j R) = A (i + j) R := (iterate_add_apply _ i j R).symm
theorem aux_sym_10029 (j R : ℕ) : R ≤ A j R := id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) j R
variable (aux_sym_407 : auxDef_9569) (aux_sym_3597 : auxDef_12621) (r : AuxNs1361 k C)
include aux_sym_407 aux_sym_3597 r
theorem aux_sym_10829 (b : aux_sym_6058 R) (c : Fintype.card κ ≤ R) (g : aux_sym_7604 R fun p : (κ → ℂ) × (κ → ℂ) => C p.1 p.2) (hd : d ≤ R) (hi : i ≤ R) (S : Set (κ → ℂ)) :
    (vanishingIdeal ℂ ((aux_sym_1065 C)^[i] (aux_sym_4292 k C S d))).minimalPrimes.ncard ≤ A 34 R ∧
      ∀ q ∈ (vanishingIdeal ℂ ((aux_sym_1065 C)^[i] (aux_sym_4292 k C S d))).minimalPrimes, q = Ideal.span {f ∈ q | f.totalDegree ≤ A 34 R} := by
  obtain ⟨a, e⟩ := aux_sym_187 (k := k) (C := C) S d
  have := aux_sym_3597.aux_sym_10768 b
  have : aux_sym_2733 (aux_sym_10768 b) (Fintype.card κ) 0 := ⟨c⟩
  have : aux_sym_2733 (aux_sym_10768 b) d 0 := ⟨hd⟩
  have : aux_sym_2733 (aux_sym_10768 b) i 0 := ⟨hi⟩
  have := (aux_sym_7622.aux_decl_157 (s := aux_sym_10768 b) g).comp₂ (S := fun _ => C)
  have h := aux_sym_407 ((κ → Fin (d + 1)) → (κ → Fin (d + 1)) → ℂ) κ _ (fun p => C p.2 p.2 ∧ ∀ t : Fin (i + 1) → κ → ℂ, t 0 = p.2 →
    (∀ j : Fin i, C (t j.castSucc) (t j.succ)) → C (t (Fin.last i)) (t (Fin.last i)) ∧
      ∀ l, ∑ μ, p.1 l μ * ∏ x, t (Fin.last i) x ^ (μ x : ℕ) = 0) a ((aux_sym_10768 b).aux_sym_8675 30) (aux_sym_5 _ _ _) (aux_sym_5 _ _ _) (aux_sym_10488 (aux_sym_10768 b) 30)
  rw [← aux_eq_lem_5506 4 30, Set.ext fun w => (aux_lem_553 aux_lem_12801.1 r i w).trans (show _ ↔ w ∈ {w | _} from and_congr_right' (forall₃_congr fun t _ _ => e _))]
  exact ⟨h.1, fun q u => (h.2 q (mem_insert_of_mem _ u)).1⟩
variable [Countable k] {B : ℕ → Set (κ → ℂ)} {O : Set (κ → ℂ)}
  (s : ∀ ρ, ∀ w ∈ B ρ, C w w ∧ (∃ b' : κ → k, w = algebraMap k ℂ ∘ b') ∧ ∀ y, C w y → y ∈ B (ρ + 1))
  (cn : ∀ Y : Set (κ → ℂ), (∀ y ∈ Y, ∀ y', C y y' → y' ∈ Y) → ∀ ρ, ∀ b ∈ B ρ, b ∈ Y → O ⊆ Y) (n : (B 0).Nonempty)
include s cn n
theorem aux_decl_240 (m : ℕ) : ∀ R ρ, aux_sym_6058 R → Fintype.card κ ≤ R → (aux_sym_7604 R fun p : (κ → ℂ) × (κ → ℂ) => C p.1 p.2) → m * (A 70)^[m] R ≤ ρ →
    (∀ w ∈ aux_sym_4292 k C (B ρ) R, aux_sym_332 k w < m) → O ⊆ aux_sym_4292 k C (B ρ) R := by
  have aux_sym_1403 : Monotone B := monotone_nat_of_le_succ fun ρ w h => (s ρ w h).2.2 w (s ρ w h).1
  have aux_sym_6682 : ∀ {ρ ρ' d}, ρ ≤ ρ' → B ρ ⊆ aux_sym_4292 k C (B ρ') d := fun l w h => ⟨(s _ w h).1, fun _ _ z => z w (aux_sym_1403 l h)⟩
  have ball : ∀ V i ρ, B (ρ + i) ⊆ V → B ρ ⊆ (aux_sym_1065 C)^[i] V := fun V i => i.rec (fun _ => id) fun i h ρ u w t => by
    rw [iterate_succ_apply']
    exact ⟨(s ρ w t).1, fun y a => h (ρ + 1) (by rwa [add_right_comm]) ((s ρ w t).2.2 y a)⟩
  induction m with
  | zero => exact fun R ρ _ _ _ _ h => (not_lt_bot (h _ (aux_sym_6682 ρ.zero_le n.choose_spec))).elim
  | succ m ih =>
    intro R ρ b c g l h
    have l1 : A 70 R ≤ (A 70)^[m] (A 70 R) := id_le_iterate_of_id_le (aux_sym_10029 70) m _
    rw [iterate_succ_apply, add_one_mul] at l
    obtain ⟨ρ, rfl⟩ := Nat.exists_eq_add_of_le' (l1.trans ((Nat.le_add_left _ _).trans l))
    replace h : ∀ w ∈ aux_sym_4292 k C (B (ρ + A 70 R)) R, aux_sym_332 k w ≤ m := fun w u => Order.le_of_lt_add_one (h w u)
    obtain ⟨i, li, st⟩ := stop r aux_lem_12801 h (aux_sym_10829 aux_sym_407 aux_sym_3597 r (i := 0) b c g le_rfl R.zero_le _).1
    have t := aux_sym_10829 aux_sym_407 aux_sym_3597 r (b.trans (aux_sym_10029 34 R)) (c.trans (aux_sym_10029 34 R)) (P.aux_lem_13039 g (aux_sym_10029 34 R)) (aux_sym_10029 34 R) li (B (ρ + A 70 R))
    rw [iterate_succ_apply'] at st
    rw [aux_eq_lem_5506] at t
    obtain ⟨Y, aux_sym_2778, y2, x, x1, aux_sym_9368⟩ | o := drop r (aux_lem_22396 r aux_lem_12801 i) (fun w u => h w (aux_subset_lem_80 i u)) st
      (ball _ i ρ (aux_sym_6682 (Nat.add_le_add_left (li.trans ((aux_sym_10768 b).up (i := 34) (j := 70))) ρ))) (fun x u => (s ρ x u).2.1) t.1 t.2
      (aux_sym_5 (aux_sym_10768 b) ((aux_sym_10768 b).aux_sym_326 68 * (aux_sym_10768 b).aux_sym_326 68) 70)
    · exact (cn Y y2 ρ x x1 aux_sym_9368).trans (aux_sym_2778.trans (aux_subset_lem_80 i))
    exact fun w u => (ih (A 70 R) ρ (b.trans (aux_sym_10029 70 R)) (c.trans (aux_sym_10029 70 R)) (P.aux_lem_13039 g (aux_sym_10029 70 R)) (by omega) o u).imp_right
      fun a P l z => a P (l.trans (aux_sym_10029 70 R)) fun x e => z x (aux_sym_1403 (Nat.le_add_right _ _) e)
theorem aux_sym_4091 {ρ : ℕ} (b : aux_sym_6058 R) (c : Fintype.card κ < R) (g : aux_sym_7604 R fun p : (κ → ℂ) × (κ → ℂ) => C p.1 p.2) (l : R * (A 70)^[R] R ≤ ρ) :
    O ⊆ aux_sym_4292 k C (B ρ) R := aux_decl_240 aux_sym_407 aux_sym_3597 r s cn n R R ρ b c.le g l fun w _ => (aux_sym_8621 w).trans_lt (Nat.cast_lt.2 c)

end aux_sym_4729.M.aux_sym_8725
