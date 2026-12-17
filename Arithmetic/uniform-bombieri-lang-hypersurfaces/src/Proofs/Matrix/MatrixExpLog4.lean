module

public import Proofs.Polynomial.PolyLogFinsetLe2
public import Proofs.Matrix.MatrixTendstoEventuallyInjective
import Proofs.Finset.FinsetProdEq2
import Proofs.Topology.TendstoNhdsFilterLe4

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs4474
open AuxNs1256
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {E : Finset ℝ} {I : Finset auxDef_9505} {j : ℕ}
  (φ : AuxNs2581 (finsetDef_450 E))

abbrev finsetDef_315 (φ : AuxNs2581 (finsetDef_450 E)) (s : aux_sym_10109 auxDef_9505 ρ κ) (I : Finset auxDef_9505) (j : ℕ) : ℝ :=
  φ.auxDef_2674 (aux_sym_2084 s I E j) (aux_sym_2735 s I E j)

theorem aux_lem_5619 {s : aux_sym_10109 auxDef_9505 ρ κ} (h : s.v ≠ 0) (hj : #I ≤ j) : ∃ u, (aux_sym_3600 s I E j).c u ≠ 0 := by
  obtain ⟨r, hr⟩ := Function.ne_iff.1 h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hr
  exact ⟨(r, i, (aux_sym_8238.aux_nonempty_lem hj).some), Int.cast_ne_zero.2 hi⟩

theorem aux_ne_zero_lem_435 {s : aux_sym_10109 auxDef_9505 ρ κ} (h : s.v ≠ 0) (hj : #I ≤ j) : aux_sym_2084 s I E j ≠ 0 := by
  obtain ⟨⟨r, i, ω⟩, hu⟩ := aux_lem_5619 (E := E) h hj
  exact Function.ne_iff.2 ⟨aux_sym_3773 s I E j r i ω, (AuxNs4959.aux_eq_lem_7946 r i ω).symm ▸ hu⟩

omit [Fintype ρ] [Fintype κ] in
theorem aux_ne_zero_lem_257 [DecidableEq ρ] [Nonempty ρ] {s : aux_sym_10109 auxDef_9505 ρ κ} {Q : aux_sym_1917 auxDef_9505 → Prop} (hs : s.AuxNs91 Q) :
    s.v ≠ 0 := fun h => by
  obtain ⟨r⟩ := ‹Nonempty ρ›
  obtain ⟨i, hi⟩ := hs.2 r
  simpa [h] using hi r

theorem aux_eq_lem_1020 {s : aux_sym_10109 auxDef_9505 ρ κ} {σ : aux_sym_10109 auxDef_9505 ρ' κ'} {f : ρ → ρ'} {g : κ → κ'} (hf : Function.Injective f)
    (hg : Function.Injective g) (aux_sym_6589 : ∀ r i, σ.v (f r) (g i) = s.v r i)
    (h0 : ∀ r i, σ.v r i ≠ 0 → r ∈ Set.range f ∧ i ∈ Set.range g) (hx : ∀ i, σ.x (g i) = s.x i)
    (hβ : ∀ i, σ.β (g i) = s.β i) (hs : s.v ≠ 0) (hj : #I ≤ j) : finsetDef_315 φ σ I j = finsetDef_315 φ s I j := by
  rw [finsetDef_315, finsetDef_315, ← aux_lem_32575, ← aux_lem_32575]
  refine (AuxNs160.aux_eq_lem_5199 (N := aux_sym_3600 σ I E j) (N' := aux_sym_3600 s I E j) φ _ (fun u => (f u.1, g u.2.1, u.2.2))
    ?_ (fun u => congrArg Int.cast (aux_sym_6589 _ _)) ?_ (aux_lem_5619 hs hj) ?_).symm
  · rintro ⟨r, i, ω⟩ hu
    by_contra aux_sym_8036
    obtain ⟨⟨r, rfl⟩, i, rfl⟩ := h0 r i (Int.cast_ne_zero.1 aux_sym_8036)
    exact hu ⟨(r, i, ω), rfl⟩
  · rintro ⟨r, i, ω⟩ ⟨r', i', ω'⟩ ((_ | _) | a) <;> simp [aux_sym_3600, aux_sym_3773, hf.eq_iff, hg.eq_iff, hx]
  · rintro ⟨r, i, ω⟩
    simp [aux_sym_3600, aux_sym_3773, aux_sym_2735, hx, hβ]

def aux_sym_97 (s : aux_sym_10109 auxDef_9505 ρ κ) (s' : aux_sym_10109 auxDef_9505 ρ' κ') (v : Matrix ρ κ ℤ) (v' : Matrix ρ' κ' ℤ) :
    aux_sym_10109 auxDef_9505 (ρ ⊕ ρ') (κ ⊕ κ') :=
  ⟨Matrix.fromBlocks v 0 0 v', (s.aux_sym_39 s').x, (s.aux_sym_39 s').β⟩

theorem aux_eq_lem_7768 {s : aux_sym_10109 auxDef_9505 ρ κ} (s' : aux_sym_10109 auxDef_9505 ρ' κ') (hs : s.v ≠ 0) (hj : #I ≤ j) :
    finsetDef_315 φ (aux_sym_97 s s' s.v 0) I j = finsetDef_315 φ s I j := by
  refine aux_eq_lem_1020 φ Sum.inl_injective Sum.inl_injective (fun _ _ => rfl) ?_ (fun _ => rfl) (fun _ => rfl) hs hj
  rintro (r | r) (i | i) <;> simp [aux_sym_97]

theorem aux_eq_lem_8044 (s : aux_sym_10109 auxDef_9505 ρ κ) {s' : aux_sym_10109 auxDef_9505 ρ' κ'} (hs : s'.v ≠ 0) (hj : #I ≤ j) :
    finsetDef_315 φ (aux_sym_97 s s' 0 s'.v) I j = finsetDef_315 φ s' I j := by
  refine aux_eq_lem_1020 φ Sum.inr_injective Sum.inr_injective (fun _ _ => rfl) ?_ (fun _ => rfl) (fun _ => rfl) hs hj
  rintro (r | r) (i | i) <;> simp [aux_sym_97]

private theorem aux_eq_lem_8835 (s : aux_sym_10109 auxDef_9505 ρ κ) (s' : aux_sym_10109 auxDef_9505 ρ' κ') :
    aux_sym_2084 (s.aux_sym_39 s') I E j = aux_sym_2084 (aux_sym_97 s s' s.v 0) I E j + aux_sym_2084 (aux_sym_97 s s' 0 s'.v) I E j := by
  funext z
  simp only [aux_sym_2084, Pi.add_apply, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => sum_congr rfl fun i _ => sum_congr rfl fun ω _ => ?_
  by_cases h : z = aux_sym_3773 (s.aux_sym_39 s') I E j r i ω
  · rw [ite_eq_left h, ite_eq_left (by exact h), ite_eq_left (by exact h)]
    rcases r with r | r <;> rcases i with i | i <;> simp [aux_sym_97, aux_sym_10109.aux_sym_39, aux_sym_10109.aux_sym_55]
  · rw [ite_eq_right h, ite_eq_right (by exact h), ite_eq_right (by exact h), add_zero]

omit [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] in
theorem aux_ne_zero_lem_685 {s : aux_sym_10109 auxDef_9505 ρ κ} {s' : aux_sym_10109 auxDef_9505 ρ' κ'} (h : s.v ≠ 0 ∨ s'.v ≠ 0) : (s.aux_sym_39 s').v ≠ 0 := fun h0 => by
  have h1 := Matrix.fromBlocks_inj.1 (h0.trans Matrix.fromBlocks_zero.symm)
  exact h.elim (· h1.1) (· h1.2.2.2)

theorem exp_le_lem_243 {s : aux_sym_10109 auxDef_9505 ρ κ} {s' : aux_sym_10109 auxDef_9505 ρ' κ'} (hs : s.v ≠ 0) (hs' : s'.v ≠ 0) (hj : #I ≤ j)
    (hG : 0 < φ.G) : Real.exp (finsetDef_315 φ (s.aux_sym_39 s') I j / φ.G) ≤
      Real.exp (finsetDef_315 φ s I j / φ.G) + Real.exp (finsetDef_315 φ s' I j / φ.G) := by
  classical
  set T : Bool → _ := fun b => if b then aux_sym_2084 (aux_sym_97 s s' s.v 0) I E j else aux_sym_2084 (aux_sym_97 s s' 0 s'.v) I E j
  have hT : ∑ b, T b = aux_sym_2084 (s.aux_sym_39 s') I E j := by simp [T, aux_eq_lem_8835]
  have h := φ.exp_sum_ne_zero_lem T (aux_sym_2735 (s.aux_sym_39 s') I E j) le_rfl hG (hT ▸ aux_ne_zero_lem_435 (aux_ne_zero_lem_685 (.inl hs)) hj)
  rw [hT] at h
  refine h.trans ((sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le).trans_eq ?_)
  rw [Fintype.sum_bool, ← aux_eq_lem_7768 φ s' hs hj, ← aux_eq_lem_8044 φ s hs' hj]
  rfl

theorem log_card_of_finset_lem_3 {M : Type} [Fintype M] {S : Finset (finsetDef_450 E)} (ho : .inl false ∈ S) (m₀ : M)
    {s : aux_sym_10109 auxDef_9505 ρ κ} (hs : s.v ≠ 0) (hj : #I ≤ j) :
    (auxDef_10017 ho m₀ (aux_sym_3600 s I E j)).val φ (.inl false) (fun a => aux_sym_2735 s I E j (.inl false) a.1) =
      finsetDef_315 φ s I j + φ.g S * Real.log (Fintype.card M) :=
  (log_card_lem_15 φ ho m₀ (aux_lem_5619 hs hj) _).trans (congrArg (· + _) (aux_lem_32575 φ s))

theorem log_eq_lem_31 {s : aux_sym_10109 auxDef_9505 ρ κ} (hs : s.v ≠ 0) (hj : #I ≤ j) :
    finsetDef_315 φ (s.aux_sym_39 s) I j = finsetDef_315 φ s I j + φ.g univ * Real.log 2 := by
  have h := log_card_of_finset_lem_3 φ (mem_univ _) false hs hj
  rw [Fintype.card_bool, Nat.cast_ofNat] at h
  rw [← h, finsetDef_315, ← aux_lem_32575]
  refine (AuxNs160.aux_eq_lem_5199 (N := aux_sym_3600 (s.aux_sym_39 s) I E j) (N' := auxDef_10017 (mem_univ _) false (aux_sym_3600 s I E j)) φ _
    (fun u => if u.2 then (.inl u.1.1, .inl u.1.2.1, u.1.2.2) else (.inr u.1.1, .inr u.1.2.1, u.1.2.2))
    ?_ ?_ ?_ ((aux_lem_5619 hs hj).elim fun u hu => ⟨(u, false), hu⟩) ?_).symm
  · rintro ⟨r | r, i | i, ω⟩ hu
    · exact absurd ⟨((r, i, ω), true), rfl⟩ hu
    · exact Int.cast_zero
    · exact Int.cast_zero
    · exact absurd ⟨((r, i, ω), false), rfl⟩ hu
  · rintro ⟨u, _ | _⟩ <;> rfl
  · rintro ⟨⟨r, i, ω⟩, _ | _⟩ ⟨⟨r', i', ω'⟩, _ | _⟩ ((_ | _) | a) <;>
      simp [auxDef_10017, aux_sym_3600, aux_sym_3773, aux_sym_10109.aux_sym_39, aux_sym_10109.aux_sym_55]
  · rintro ⟨u, _ | _⟩ <;> rfl

private def auxDef_8616 : finsetDef_450 E → finsetDef_84 (ρ ⊕ ρ') (κ ⊕ κ') I j → ℕ
  | .inl false, (.inl (.inr _), _) => 1
  | .inl true, (.inr (.inl _), _) => 1
  | _, _ => 0

theorem le_of_matrix_lem_179 (s : aux_sym_10109 auxDef_9505 ρ κ) (u : Matrix ρ κ' ℤ) (s' : aux_sym_10109 auxDef_9505 ρ' κ') (hs : (s.aux_sym_39 s').v ≠ 0) (hj : #I ≤ j) :
    finsetDef_315 φ (s.aux_sym_39 s') I j ≤ finsetDef_315 φ (s.aux_sym_55 u s') I j := by
  refine le_of_sum_lem_39 φ auxDef_8616 1 (fun x hx => ?_) (fun x => ?_) (aux_ne_zero_lem_435 hs hj) _
  · obtain ⟨r, i, ω, rfl, aux_sym_6589⟩ := AuxNs4959.aux_ne_zero_lem_88 hx
    rcases r with r | r <;> rcases i with i | i <;>
      simp [Fintype.sum_sum_type, auxDef_8616, aux_sym_3773, aux_sym_10109.aux_sym_55] at aux_sym_6589 ⊢
  by_cases hx : ∃ r i ω, x = aux_sym_3773 (s.aux_sym_39 s') I E j r i ω
  · obtain ⟨r, i, ω, rfl⟩ := hx
    rw [AuxNs4959.aux_eq_lem_7946, show aux_sym_2084 (s.aux_sym_55 u s') I E j (aux_sym_3773 (s.aux_sym_39 s') I E j r i ω) = _ from
      AuxNs4959.aux_eq_lem_7946 r i ω]
    rcases r with r | r <;> rcases i with i | i <;>
      simp [Fintype.sum_sum_type, auxDef_8616, aux_sym_3773, aux_sym_10109.aux_sym_39, aux_sym_10109.aux_sym_55]
  · have h0 (w : Matrix ρ κ' ℤ) : aux_sym_2084 (s.aux_sym_55 w s') I E j x = 0 := by_contra fun h =>
      let ⟨r, i, ω, h1, _⟩ := AuxNs4959.aux_ne_zero_lem_88 h
      hx ⟨r, i, ω, h1⟩
    rw [h0 u, ite_self]
    exact h0 0

end aux_sym_4249.AuxNs65.AuxNs4474
