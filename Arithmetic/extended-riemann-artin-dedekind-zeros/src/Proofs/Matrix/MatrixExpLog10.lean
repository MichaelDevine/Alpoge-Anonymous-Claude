module

public import Proofs.Polynomial.PolyLogFinsetLe6
public import Proofs.Matrix.MatrixTendstoEventuallyInjective2
import Proofs.Finset.FinsetProdEq6
import Proofs.Topology.TendstoNhdsFilterLe21

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs4474
open AuxNs1256
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {E : Finset ℝ}
  {I : Finset auxDef_9505} {j : ℕ}
  (φ : AuxNs2581 (finsetDef_450 E))

abbrev finsetDef_315 (φ : AuxNs2581 (finsetDef_450 E)) (s : aux_sym_10109 auxDef_9505 ρ κ) (I : Finset auxDef_9505) (j : ℕ) : ℝ :=
  φ.auxDef_2674 (aux_sym_2084 s I E j) (aux_sym_2735 s I E j)

theorem aux_lem_5619 {s : aux_sym_10109 auxDef_9505 ρ κ} (h : s.v ≠ 0) (hj : #I ≤ j) :
    ∃ u, (aux_sym_3600 s I E j).c u ≠ 0 := by
  obtain ⟨r, hr⟩ := Function.ne_iff.1 h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hr
  obtain ⟨ω⟩ := aux_sym_8238.aux_nonempty_lem hj
  exact ⟨(r, i, ω), by simpa [aux_sym_3600] using hi⟩

theorem aux_ne_zero_lem_435 {s : aux_sym_10109 auxDef_9505 ρ κ} (h : s.v ≠ 0) (hj : #I ≤ j) : aux_sym_2084 s I E j ≠ 0 := by
  obtain ⟨⟨r, i, ω⟩, hu⟩ := aux_lem_5619 (E := E) h hj
  exact Function.ne_iff.2 ⟨_, (AuxNs4959.aux_eq_lem_7946 r i ω).trans_ne hu⟩

omit [Fintype ρ] [Fintype κ] in
theorem aux_ne_zero_lem_257 [DecidableEq ρ] [Nonempty ρ] {s : aux_sym_10109 auxDef_9505 ρ κ} {Q : aux_sym_1917 auxDef_9505 → Prop}
    (hs : s.AuxNs91 Q) :
    s.v ≠ 0 := fun h0 => by
  obtain ⟨r⟩ := ‹Nonempty ρ›
  obtain ⟨i, hi⟩ := hs.2 r
  simpa [h0] using hi r

theorem aux_eq_lem_1020 {s : aux_sym_10109 auxDef_9505 ρ κ} {σ : aux_sym_10109 auxDef_9505 ρ' κ'} {f : ρ → ρ'} {g : κ → κ'}
    (hf : Function.Injective f)
    (hg : Function.Injective g) (aux_sym_6589 : ∀ r i, σ.v (f r) (g i) = s.v r i)
    (h0 : ∀ r i, σ.v r i ≠ 0 → r ∈ Set.range f ∧ i ∈ Set.range g) (hx : ∀ i, σ.x (g i) = s.x i)
    (hβ : ∀ i, σ.β (g i) = s.β i) (hs : s.v ≠ 0) (hj : #I ≤ j) :
    finsetDef_315 φ σ I j = finsetDef_315 φ s I j := by
  simp only [finsetDef_315, ← aux_lem_32575]
  refine .symm (AuxNs160.aux_eq_lem_5199 φ (.inl false)
    (fun u : ρ × κ × aux_sym_8238 I j => (f u.1, g u.2.1, u.2.2)) ?_ ?_ ?_ (aux_lem_5619 hs hj) ?_)
  · rintro ⟨r, i, ω⟩ hu
    by_contra hc
    obtain ⟨⟨r, rfl⟩, ⟨i, rfl⟩⟩ := h0 r i (by simpa [aux_sym_3600] using hc)
    exact hu ⟨(r, i, ω), rfl⟩
  · rintro ⟨r, i, ω⟩
    simp [aux_sym_3600, aux_sym_6589]
  · rintro ⟨r, i, ω⟩ ⟨r', i', ω'⟩ ((_ | _) | a) <;>
      simp [aux_sym_3600, aux_sym_3773, hf.eq_iff, hg.eq_iff, hx]
  · rintro ⟨r, i, ω⟩
    simp [aux_sym_3600, aux_sym_3773, aux_sym_2735, hx, hβ]

def aux_sym_97 (s : aux_sym_10109 auxDef_9505 ρ κ) (s' : aux_sym_10109 auxDef_9505 ρ' κ') (v : Matrix ρ κ ℤ) (v' : Matrix ρ' κ' ℤ) :
    aux_sym_10109 auxDef_9505 (ρ ⊕ ρ') (κ ⊕ κ') :=
  ⟨Matrix.fromBlocks v 0 0 v', (s.aux_sym_39 s').x, (s.aux_sym_39 s').β⟩

theorem aux_eq_lem_7768 {s : aux_sym_10109 auxDef_9505 ρ κ} (s' : aux_sym_10109 auxDef_9505 ρ' κ') (hs : s.v ≠ 0) (hj : #I ≤ j) :
    finsetDef_315 φ (aux_sym_97 s s' s.v 0) I j = finsetDef_315 φ s I j :=
  aux_eq_lem_1020 φ Sum.inl_injective Sum.inl_injective
    (fun _ _ => rfl) (by rintro (r | r) (i | i) h <;> simp_all [aux_sym_97])
    (fun _ => rfl) (fun _ => rfl) hs hj

theorem aux_eq_lem_8044 (s : aux_sym_10109 auxDef_9505 ρ κ) {s' : aux_sym_10109 auxDef_9505 ρ' κ'} (hs : s'.v ≠ 0) (hj : #I ≤ j) :
    finsetDef_315 φ (aux_sym_97 s s' 0 s'.v) I j = finsetDef_315 φ s' I j :=
  aux_eq_lem_1020 φ Sum.inr_injective Sum.inr_injective
    (fun _ _ => rfl) (by rintro (r | r) (i | i) h <;> simp_all [aux_sym_97])
    (fun _ => rfl) (fun _ => rfl) hs hj

private theorem aux_eq_lem_8835 (s : aux_sym_10109 auxDef_9505 ρ κ) (s' : aux_sym_10109 auxDef_9505 ρ' κ') :
    aux_sym_2084 (s.aux_sym_39 s') I E j = aux_sym_2084 (aux_sym_97 s s' s.v 0) I E j + aux_sym_2084 (aux_sym_97 s s' 0 s'.v) I E j := by
  funext z
  simp only [aux_sym_2084, Pi.add_apply, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => sum_congr rfl fun i _ => sum_congr rfl fun ω _ => ?_
  have hl (v v') :
      aux_sym_3773 (aux_sym_97 s s' v v') I E j r i ω = aux_sym_3773 (s.aux_sym_39 s') I E j r i ω := rfl
  rw [hl, hl]
  split_ifs <;> rcases r with r | r <;> rcases i with i | i <;> simp [aux_sym_97, aux_sym_10109.aux_sym_39, aux_sym_10109.aux_sym_55]

omit [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] in
theorem aux_ne_zero_lem_685 {s : aux_sym_10109 auxDef_9505 ρ κ} {s' : aux_sym_10109 auxDef_9505 ρ' κ'} (h : s.v ≠ 0 ∨ s'.v ≠ 0) :
    (s.aux_sym_39 s').v ≠ 0 := by
  change Matrix.fromBlocks s.v 0 0 s'.v ≠ 0
  rw [← Matrix.fromBlocks_zero, Ne, Matrix.fromBlocks_inj]
  exact fun h' => h.elim (· h'.1) (· h'.2.2.2)

theorem exp_le_lem_243 {s : aux_sym_10109 auxDef_9505 ρ κ} {s' : aux_sym_10109 auxDef_9505 ρ' κ'} (hs : s.v ≠ 0) (hs' : s'.v ≠ 0)
    (hj : #I ≤ j)
    (hG : 0 < φ.G) : Real.exp (finsetDef_315 φ (s.aux_sym_39 s') I j / φ.G) ≤
      Real.exp (finsetDef_315 φ s I j / φ.G) + Real.exp (finsetDef_315 φ s' I j / φ.G) := by
  have h := φ.exp_sum_ne_zero_lem
    (fun b => bif b then aux_sym_2084 (aux_sym_97 s s' s.v 0) I E j else aux_sym_2084 (aux_sym_97 s s' 0 s'.v) I E j)
    (aux_sym_2735 (s.aux_sym_39 s') I E j) le_rfl hG
  simp only [Fintype.sum_bool, cond_true, cond_false, ← aux_eq_lem_8835] at h
  rw [← aux_eq_lem_7768 φ s' hs hj, ← aux_eq_lem_8044 φ s hs' hj]
  exact ((h (aux_ne_zero_lem_435 (aux_ne_zero_lem_685 (.inl hs)) hj)).trans
    (sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le)).trans_eq (Fintype.sum_bool _)

theorem log_card_of_finset_lem_3 {M : Type} [Fintype M] {S : Finset (finsetDef_450 E)} (ho : .inl false ∈ S)
    (m₀ : M)
    {s : aux_sym_10109 auxDef_9505 ρ κ} (hs : s.v ≠ 0) (hj : #I ≤ j) :
    (auxDef_10017 ho m₀ (aux_sym_3600 s I E j)).val φ (.inl false)
      (fun a => aux_sym_2735 s I E j (.inl false) a.1) =
      finsetDef_315 φ s I j + φ.g S * Real.log (Fintype.card M) := by
  rw [log_card_lem_15 φ ho m₀ (aux_lem_5619 hs hj) (aux_sym_2735 s I E j (.inl false)), aux_lem_32575]

theorem log_eq_lem_31 {s : aux_sym_10109 auxDef_9505 ρ κ} (hs : s.v ≠ 0) (hj : #I ≤ j) :
    finsetDef_315 φ (s.aux_sym_39 s) I j = finsetDef_315 φ s I j + φ.g univ * Real.log 2 := by
  have h := log_card_of_finset_lem_3 φ (S := univ) (mem_univ _) true hs hj
  rw [Fintype.card_bool, Nat.cast_ofNat] at h
  rw [← h, finsetDef_315, ← aux_lem_32575]
  refine .symm (AuxNs160.aux_eq_lem_5199 φ (.inl false)
    (fun p : (ρ × κ × aux_sym_8238 I j) × Bool => bif p.2 then (Sum.inl p.1.1, Sum.inl p.1.2.1, p.1.2.2)
      else (Sum.inr p.1.1, Sum.inr p.1.2.1, p.1.2.2)) ?_ ?_ ?_
    ((aux_lem_5619 hs hj).elim fun u hu => ⟨(u, true), hu⟩) ?_)
  · rintro ⟨r | r, i | i, ω⟩ hu
    on_goal 4 => exact absurd ⟨((r, i, ω), false), rfl⟩ hu
    on_goal 1 => exact absurd ⟨((r, i, ω), true), rfl⟩ hu
    all_goals simp [aux_sym_3600, aux_sym_10109.aux_sym_39, aux_sym_10109.aux_sym_55]
  · rintro ⟨⟨r, i, ω⟩, _ | _⟩ <;> rfl
  · rintro ⟨⟨r, i, ω⟩, _ | _⟩ ⟨⟨r', i', ω'⟩, _ | _⟩ ((_ | _) | a) <;>
      simp [aux_sym_3600, auxDef_10017, aux_sym_3773, aux_sym_10109.aux_sym_39, aux_sym_10109.aux_sym_55]
  · rintro ⟨⟨r, i, ω⟩, _ | _⟩ <;> rfl

private def auxDef_8616 : finsetDef_450 E → finsetDef_84 (ρ ⊕ ρ') (κ ⊕ κ') I j → ℕ
  | .inl false, (.inl (.inr _), _) => 1
  | .inl true, (.inr (.inl _), _) => 1
  | _, _ => 0

theorem le_of_matrix_lem_179 (s : aux_sym_10109 auxDef_9505 ρ κ) (u : Matrix ρ κ' ℤ) (s' : aux_sym_10109 auxDef_9505 ρ' κ')
    (hs : (s.aux_sym_39 s').v ≠ 0) (hj : #I ≤ j) :
    finsetDef_315 φ (s.aux_sym_39 s') I j ≤ finsetDef_315 φ (s.aux_sym_55 u s') I j := by
  refine le_of_sum_lem_39 φ auxDef_8616 1 (fun x hx => ?_) (fun x => ?_) (aux_ne_zero_lem_435 hs hj) _
  · obtain ⟨r, i, ω, rfl, h⟩ := AuxNs4959.aux_ne_zero_lem_88 hx
    rcases r with r | r <;> rcases i with i | i <;>
      simp_all [Fintype.sum_sum_type, auxDef_8616, aux_sym_3773, aux_sym_10109.aux_sym_55]
  by_cases hx : ∃ r i ω, x = aux_sym_3773 (s.aux_sym_39 s') I E j r i ω
  · obtain ⟨r, i, ω, rfl⟩ := hx
    rw [AuxNs4959.aux_eq_lem_7946, show aux_sym_3773 (s.aux_sym_39 s') I E j r i ω =
      aux_sym_3773 (s.aux_sym_55 u s') I E j r i ω from rfl, AuxNs4959.aux_eq_lem_7946]
    rcases r with r | r <;> rcases i with i | i <;>
      simp [Fintype.sum_sum_type, auxDef_8616, aux_sym_3773, aux_sym_10109.aux_sym_39, aux_sym_10109.aux_sym_55]
  rw [show aux_sym_2084 (s.aux_sym_55 u s') I E j x = 0 from ?_, show aux_sym_2084 (s.aux_sym_39 s') I E j x = 0 from ?_,
    ite_self]
    <;> by_contra h
    <;> obtain ⟨r, i, ω, e, -⟩ := AuxNs4959.aux_ne_zero_lem_88 h
    <;> exact hx ⟨r, i, ω, e⟩

end aux_sym_4249.AuxNs65.AuxNs4474
