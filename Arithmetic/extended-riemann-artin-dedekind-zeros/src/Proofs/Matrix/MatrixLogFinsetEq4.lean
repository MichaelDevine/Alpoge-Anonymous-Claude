module

public import Proofs.Matrix.MatrixExpLog10
public import Proofs.Euclidean.PrimeEuclideanFilterEq2
import Proofs.Finset.FinsetProdEq6
import Proofs.Topology.TendstoNhdsFilterLe21

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs4474
open AuxNs1256
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {E : Finset ℝ}
  {I : Finset auxDef_9505} {j : ℕ} (φ : AuxNs2581 (finsetDef_450 E))

open Classical in
private def matrixDef_143 (p : Matrix ρ' ρ ℤ) (q : Matrix κ κ' ℤ) :
    finsetDef_450 E → finsetDef_84 ρ' κ' I j → finsetDef_84 ρ κ I j × κ' → ℤ
  | .inl false, a, ((.inl i, l), m) => if a = (.inl m, l) then q i m else 0
  | .inl true, (.inr r', l'), ((.inr r, l), _) => if l' = l then p r' r else 0
  | .inr _, a, ((_, l), m) => if a = (.inl m, l) then 1 else 0
  | _, _, _ => 0

omit [Fintype ρ] [Fintype κ] [Fintype κ'] in
open Classical in
private theorem sum_prod_eq_of_matrix_lem_2 {s : aux_sym_10109 auxDef_9505 ρ κ} {s' : aux_sym_10109 auxDef_9505 ρ' κ'} (p : Matrix ρ' ρ ℤ)
    (q : Matrix κ κ' ℤ) (hq : ∀ i i', q i i' ≠ 0 → s.x i = s'.x i') (m₀ : κ') (r : ρ) (i : κ)
    (ω : aux_sym_8238 I j) (m : κ') (x : finsetDef_450 E → finsetDef_84 ρ' κ' I j) :
    ∏ v, matrixDef_143 p q v (x v) (aux_sym_3773 s I E j r i ω v, if v ∈ aux_sym_363 E then m else m₀) =
      ∑ r', if x = aux_sym_3773 s' I E j r' m ω then p r' r * q i m else 0 := by
  by_cases hqm : q i m = 0
  · rw [prod_eq_zero (mem_univ (.inl false : finsetDef_450 E))]
    · simp [hqm]
    · simp [matrixDef_143, aux_sym_3773, aux_sym_363, hqm]
  have hx := hq i m hqm
  by_cases hx' : ∃ r', x = aux_sym_3773 s' I E j r' m ω
  · obtain ⟨r', rfl⟩ := hx'
    rw [sum_eq_single r' ?_ (by simp), if_pos rfl, Fintype.prod_sum_type, Fintype.prod_bool]
    · simp [matrixDef_143, aux_sym_3773, aux_sym_363, hx, mul_comm]
    · exact fun b _ hb => if_neg fun h => hb (AuxNs4959.aux_lem_12168 h).1.symm
  rw [sum_eq_zero fun r' _ => ?_]
  swap
  · exact if_neg fun h => hx' ⟨r', h⟩
  by_contra aux_sym_8036
  have aux_sym_6589 := fun v => prod_ne_zero_iff.1 aux_sym_8036 v (mem_univ v)
  have ho := aux_sym_6589 (.inl false)
  have ht := aux_sym_6589 (.inl true)
  rcases h : x (.inl true) with ⟨_ | r', l'⟩ <;> simp [matrixDef_143, aux_sym_3773, aux_sym_363, h] at ho ht
  refine hx' ⟨r', funext fun v => ?_⟩
  rcases v with (_ | _) | e
  · simpa [aux_sym_3773] using ho.1
  · simp [aux_sym_3773, h, ht.1]
  · simpa [matrixDef_143, aux_sym_3773, aux_sym_363, hx] using aux_sym_6589 (.inr e)

theorem log_card_le_of_matrix_lem_5 {s : aux_sym_10109 auxDef_9505 ρ κ} {s' : aux_sym_10109 auxDef_9505 ρ' κ'} (p : Matrix ρ' ρ ℤ) (q : Matrix κ κ' ℤ)
    (aux_sym_6589 : s'.v = p * s.v * q) (hq : ∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i)
    (hs : s.v ≠ 0) (hs' : s'.v ≠ 0) (hj : #I ≤ j) :
    finsetDef_315 φ s' I j ≤ finsetDef_315 φ s I j + φ.g (aux_sym_363 E) * Real.log (Fintype.card κ') := by
  obtain ⟨m₀, -⟩ := Function.ne_iff.1 (Function.ne_iff.1 hs').choose_spec
  letI := Classical.decEq κ'
  refine ((aux_lem_32575 φ s').symm.trans_le (le_of_sum_prod_lem_2 (N := auxDef_10017 aux_mem_lem_1098 m₀
    (aux_sym_3600 s I E j)) (N' := aux_sym_3600 s' I E j) (w := fun a => aux_sym_2735 s I E j (.inl false) a.1) φ
    (.inl false) (matrixDef_143 p q) (fun u' u => if u'.2.1 = u.2 ∧ u'.2.2 = u.1.2.2 then
      p u'.1 u.1.1 * q u.1.2.1 u.2 else 0) ?_ ?_ (aux_lem_5619 hs' hj) ?_)).trans_eq
    ((log_card_lem_15 φ aux_mem_lem_1098 m₀ (aux_lem_5619 hs hj) _).trans
      (congrArg (· + φ.g (aux_sym_363 E) * Real.log (Fintype.card κ')) (aux_lem_32575 φ s)))
  · rintro ⟨⟨r, i, ω⟩, m⟩ x
    refine (sum_prod_eq_of_matrix_lem_2 p q (fun i i' h => (hq i i' h).1) m₀ r i ω m x).trans ?_
    show _ = ∑ u' : ρ' × κ' × aux_sym_8238 I j, _
    simp only [Fintype.sum_prod_type]
    refine sum_congr rfl fun r' _ => ?_
    rw [sum_eq_single_of_mem m (mem_univ _), sum_eq_single_of_mem ω (mem_univ _)]
    · congr 1 <;> simp
    all_goals intro b _ hb; simp [hb]
  · rintro ⟨r', m', ω'⟩
    show (s'.v r' m' : ℚ) = ∑ u : (ρ × κ × aux_sym_8238 I j) × κ', _
    simp [auxDef_10017, aux_sym_3600, aux_sym_6589, Matrix.mul_apply, Fintype.sum_prod_type, sum_mul, ite_and]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · rintro ⟨r', m', ω'⟩ ⟨⟨r, i, ω⟩, m⟩ hk
    simp only [ne_eq, ite_eq_right_iff, not_imp] at hk
    obtain ⟨⟨rfl, rfl⟩, hk⟩ := hk
    obtain ⟨hx, hb⟩ := hq i _ (right_ne_zero_of_mul hk)
    simpa [aux_sym_3600, auxDef_10017, aux_sym_2735, aux_sym_3773, hx] using hb

private theorem aux_eq_lem_13972 {A B : Type} [Fintype A] [DecidableEq B] (e : A ≃ A) {f g : A → B}
    (h : ∀ a b, f (e a) = f (e b) ↔ g a = g b) : #(univ.image f) = #(univ.image g) := by
  have key (k : A → B) : #(univ.image k) = Nat.card (Quotient (Setoid.ker k)) := by
    rw [Nat.card_congr (Setoid.quotientKerEquivRange k), Nat.card_eq_card_toFinset,
      Set.toFinset_range]
  have hk : Setoid.ker (f ∘ e) = Setoid.ker g := Setoid.ext h
  have h1 : #(univ.image f) = #(univ.image (f ∘ e)) := by
    classical
    rw [← image_image, image_univ_equiv]
  rw [h1, key, key, hk]

theorem aux_eq_lem_12004 {g : Equiv.Perm (auxDef_77 auxDef_9505)} (hg : Renaming g I) (x : aux_sym_1917 auxDef_9505) :
    integralFinsetDef_2 (x.move g) I j = integralFinsetDef_2 x I j := by
  obtain ⟨e, he⟩ := aux_lem_1187 hg j
  have key (Y : aux_sym_384 auxDef_9505) : aux_sym_9555 (Y.move g) I j = aux_sym_9555 Y I j := by
    unfold aux_sym_9555
    rw [aux_eq_lem_13972 e (he Y)]
  simp only [integralFinsetDef_2, aux_sym_1917.move, key]

theorem aux_eq_lem_7807 (s : aux_sym_10109 auxDef_9505 ρ κ) (s' : aux_sym_10109 auxDef_9505 ρ' κ') {g : Equiv.Perm (auxDef_77 auxDef_9505)}
    (hg : Renaming g I) (hs : s.v ≠ 0 ∨ s'.v ≠ 0) (hj : #I ≤ j) :
    finsetDef_315 φ ((s.auxDef_11642 (aux_sym_1917.move g)).aux_sym_39 s') I j = finsetDef_315 φ (s.aux_sym_39 s') I j := by
  have := aux_sym_8238.aux_nonempty_lem hj
  have h : (∃ r i, s.v r i ≠ 0) ∨ ∃ u, (aux_sym_3600 s' I E j).c u ≠ 0 := hs.imp (fun h => by
    obtain ⟨r, hr⟩ := Function.ne_iff.1 h
    exact ⟨r, Function.ne_iff.1 hr⟩) fun h => aux_lem_5619 h hj
  obtain ⟨e, he⟩ := aux_lem_1187 hg j
  unfold finsetDef_315
  rw [aux_lem_27698 φ (s.auxDef_11642 (aux_sym_1917.move g)) s' hj h, aux_lem_27698 φ s s' hj h]
  simp only [aux_sym_10109.auxDef_11642, aux_eq_lem_12004 hg]
  refine (aux_sym_190.aux_eq_lem_12427 _ e (fun q a b => ?_) _).symm
  rcases q with _ | ⟨i, e'⟩
  · exact e.injective.eq_iff
  · exact he (s.x i e') a b

section aux_decl_835
variable [DecidableEq κ] (s : aux_sym_10109 auxDef_9505 ρ κ) (i : κ) (a : ℤ) (c : ℝ)

open Classical in
private theorem aux_eq_lem_13539 (z : finsetDef_450 E → finsetDef_84 ρ κ I j) :
    aux_sym_2084 (s.aux_decl_835 i a c) I E j z =
      (if (z (.inl false)).1 = .inl i then (a : ℚ) else 1) * aux_sym_2084 s I E j z := by
  simp only [aux_sym_2084, mul_sum]
  refine sum_congr rfl fun r _ => sum_congr rfl fun i' _ => sum_congr rfl fun ω _ => ?_
  rw [show aux_sym_3773 (s.aux_decl_835 i a c) I E j r i' ω = aux_sym_3773 s I E j r i' ω from rfl]
  by_cases hz : z = aux_sym_3773 s I E j r i' ω
  · subst hz
    by_cases hi : i' = i <;> simp [aux_sym_10109.aux_decl_835, aux_sym_3773, hi]
  · simp [hz]

private theorem aux_eq_lem_4493 (n : ℕ) (τ : finsetDef_450 E → κ ⊕ ρ → ℕ) :
    aux_sym_1848 (s.aux_decl_835 i a c) I E j n τ = (a : ℚ) ^ auxDef_4518 τ i • aux_sym_1848 s I E j n τ := by
  funext z
  simp only [aux_sym_1848, aux_decl_365, Pi.smul_apply, smul_eq_mul]
  split_ifs with hτ
  · simp only [aux_sym_9569, aux_eq_lem_13539, prod_mul_distrib, prod_ite, prod_const, one_pow, mul_one]
    congr 2
    convert hτ (.inl false) (.inl i)
  · simp

private theorem aux_lem_26594 (τ : finsetDef_450 E → κ ⊕ ρ → ℕ) :
    sumDef_80 (Λ := fun _ => κ ⊕ ρ) (finsetDef_121 (s.aux_decl_835 i a c) I E j) τ =
      sumDef_80 (Λ := fun _ => κ ⊕ ρ) (finsetDef_121 s I E j) τ + c * auxDef_4518 τ i := by
  have key (i' : κ) : ((if i' = i then s.β i' + c else s.β i') - integralFinsetDef_2 (s.x i') I j) *
      (τ (.inl false) (.inl i') : ℝ) = (s.β i' - integralFinsetDef_2 (s.x i') I j) * τ (.inl false) (.inl i') +
      if i' = i then c * τ (.inl false) (.inl i') else 0 := by
    split_ifs <;> ring
  simp [sumDef_80, finsetDef_121, Fintype.sum_sum_type, aux_sym_10109.aux_decl_835, key, sum_add_distrib, auxDef_4518]

theorem aux_eq_lem_7909 (ha : a ≠ 0)
    (h : ∀ {X : finsetDef_450 E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), T ≠ 0 →
      φ.val ((a : ℚ) • T) = φ.val T - 1) (hs : s.v ≠ 0) (hs' : (s.aux_decl_835 i a 1).v ≠ 0)
    (hj : #I ≤ j) :
    finsetDef_315 φ (s.aux_decl_835 i a 1) I j = finsetDef_315 φ s I j := by
  have ha' : (a : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha
  have aux_sym_8036 (n : ℕ) (τ : finsetDef_450 E → κ ⊕ ρ → ℕ) :
      aux_sym_1848 (s.aux_decl_835 i a 1) I E j n τ ≠ 0 ↔ aux_sym_1848 s I E j n τ ≠ 0 := by
    rw [aux_eq_lem_4493]
    exact smul_ne_zero_iff_right (pow_ne_zero _ ha')
  have key (n : ℕ) (τ : finsetDef_450 E → κ ⊕ ρ → ℕ) (hp : aux_sym_1848 s I E j n τ ≠ 0) :
      φ.val (aux_sym_1848 (s.aux_decl_835 i a 1) I E j n τ) +
        sumDef_80 (Λ := fun _ => κ ⊕ ρ) (finsetDef_121 (s.aux_decl_835 i a 1) I E j) τ =
      φ.val (aux_sym_1848 s I E j n τ) + sumDef_80 (Λ := fun _ => κ ⊕ ρ) (finsetDef_121 s I E j) τ := by
    rw [aux_eq_lem_4493, aux_eq_lem_7293 φ ha' h hp, aux_lem_26594]
    ring
  rw [finsetDef_315, finsetDef_315, aux_eq_lem_10506, aux_eq_lem_10506]
  exact le_antisymm
    (aux_le_lem_8511 φ _ _ _ _ (aux_ne_zero_lem_435 hs' hj) fun n τ hp =>
      ⟨(aux_sym_8036 n τ).1 hp, (key n τ ((aux_sym_8036 n τ).1 hp)).le⟩)
    (aux_le_lem_8511 φ _ _ _ _ (aux_ne_zero_lem_435 hs hj) fun n τ hp =>
      ⟨(aux_sym_8036 n τ).2 hp, (key n τ hp).ge⟩)

end aux_decl_835
end aux_sym_4249.AuxNs65.AuxNs4474
