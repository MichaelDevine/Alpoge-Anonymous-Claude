module

public import Proofs.Matrix.MatrixExpLog4
public import Proofs.Euclidean.PrimeEuclideanFilterEq
import Proofs.Finset.FinsetProdEq2
import Proofs.Topology.TendstoNhdsFilterLe4

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs4474
open AuxNs1256
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {E : Finset ℝ} {I : Finset auxDef_9505} {j : ℕ}
  (φ : AuxNs2581 (finsetDef_450 E))

open Classical in
private def matrixDef_143 (p : Matrix ρ' ρ ℤ) (q : Matrix κ κ' ℤ) :
    finsetDef_450 E → finsetDef_84 ρ' κ' I j → finsetDef_84 ρ κ I j × κ' → ℤ
  | .inl false, a, ((.inl i, l), m) => if a = (.inl m, l) then q i m else 0
  | .inl true, (.inr r', l'), ((.inr r, l), _) => if l' = l then p r' r else 0
  | .inr _, a, ((_, l), m) => if a = (.inl m, l) then 1 else 0
  | _, _, _ => 0

omit [Fintype ρ] [Fintype κ] [Fintype κ'] in
open Classical in
private theorem sum_prod_eq_of_matrix_lem_2 {s : aux_sym_10109 auxDef_9505 ρ κ} {s' : aux_sym_10109 auxDef_9505 ρ' κ'} (p : Matrix ρ' ρ ℤ) (q : Matrix κ κ' ℤ)
    (hq : ∀ i i', q i i' ≠ 0 → s.x i = s'.x i') (m₀ : κ') (r : ρ) (i : κ) (ω : aux_sym_8238 I j) (m : κ')
    (x : finsetDef_450 E → finsetDef_84 ρ' κ' I j) :
    ∏ v, matrixDef_143 p q v (x v) (aux_sym_3773 s I E j r i ω v, if v ∈ aux_sym_363 E then m else m₀) =
      ∑ r', if x = aux_sym_3773 s' I E j r' m ω then p r' r * q i m else 0 := by
  have ho : matrixDef_143 p q (E := E) (.inl false) (x (.inl false)) ((.inl i, ω.aux_sym_5829 ⊥), m) =
      if x (.inl false) = (.inl m, ω.aux_sym_5829 ⊥) then q i m else 0 := rfl
  rcases eq_or_ne (q i m) 0 with h0 | h0
  · rw [prod_eq_zero (mem_univ (.inl false)) (by simp [aux_sym_3773, aux_sym_363, ho, h0])]
    simp [h0]
  by_cases hx : ∃ r', x = aux_sym_3773 s' I E j r' m ω
  · obtain ⟨r', rfl⟩ := hx
    refine Eq.trans ?_ (sum_eq_single r' (fun _ _ h => ite_eq_right fun e => h (AuxNs4959.aux_lem_12168 e).1.symm)
      (by simp)).symm
    simp [Fintype.prod_sum_type, aux_sym_3773, aux_sym_363, matrixDef_143, hq i m h0]
  · refine Eq.trans ?_ (sum_eq_zero fun r' _ => ite_eq_right fun e => hx ⟨r', e⟩).symm
    by_contra aux_sym_8036
    have h := fun v => prod_ne_zero_iff.1 aux_sym_8036 v (mem_univ v)
    obtain ⟨r', hr'⟩ : ∃ r', x (.inl true) = (.inr r', ω.aux_sym_5829 ⊥) := by
      have ht := h (.inl true)
      rcases hx' : x (.inl true) with ⟨a | r', l⟩ <;> simp [hx', aux_sym_3773, matrixDef_143] at ht
      exact ⟨r', by rw [ht.1]⟩
    refine hx ⟨r', funext ?_⟩
    rintro ((_ | _) | a)
    · exact (by simpa [aux_sym_3773, aux_sym_363, ho] using h (.inl false) : _ ∧ _).1
    · exact hr'
    · simpa [aux_sym_3773, aux_sym_363, matrixDef_143, hq i m h0] using h (.inr a)

theorem log_card_le_of_matrix_lem_5 {s : aux_sym_10109 auxDef_9505 ρ κ} {s' : aux_sym_10109 auxDef_9505 ρ' κ'} (p : Matrix ρ' ρ ℤ) (q : Matrix κ κ' ℤ)
    (aux_sym_6589 : s'.v = p * s.v * q) (hq : ∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) (hs : s.v ≠ 0)
    (hs' : s'.v ≠ 0) (hj : #I ≤ j) :
    finsetDef_315 φ s' I j ≤ finsetDef_315 φ s I j + φ.g (aux_sym_363 E) * Real.log (Fintype.card κ') := by
  classical
  obtain ⟨⟨-, m₀, -⟩, -⟩ := aux_lem_5619 (E := E) hs' hj
  rw [← log_card_of_finset_lem_3 φ aux_mem_lem_1098 m₀ hs hj, finsetDef_315, ← aux_lem_32575]
  refine le_of_sum_prod_lem_2 (N := auxDef_10017 aux_mem_lem_1098 m₀ (aux_sym_3600 s I E j)) (N' := aux_sym_3600 s' I E j) φ _ (matrixDef_143 p q)
    (fun u' u => if u'.2 = (u.2, u.1.2.2) then p u'.1 u.1.1 * q u.1.2.1 u.2 else 0)
    ?_ ?_ (aux_lem_5619 hs' hj) ?_
  · rintro ⟨⟨r, i, ω⟩, m⟩ x
    refine (sum_prod_eq_of_matrix_lem_2 p q (fun i i' h => (hq i i' h).1) m₀ r i ω m x).trans ?_
    refine Eq.trans (sum_congr rfl fun r' _ => ?_) (Fintype.sum_prod_type _).symm
    rw [sum_eq_single (m, ω) (fun _ _ h => by simp [h]) (by simp)]
    simp [aux_sym_3600]
  · rintro ⟨r', m, ω⟩
    have h : s'.v r' m = ∑ r, ∑ i, p r' r * q i m * s.v r i := by
      simp only [aux_sym_6589, Matrix.mul_apply, sum_mul, mul_right_comm _ (s.v _ _)]
      exact sum_comm
    refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
    refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
    simp [aux_sym_3600, auxDef_10017, Fintype.sum_prod_type, h, ite_and]
  · rintro ⟨r', m', ω'⟩ ⟨⟨r, i, ω⟩, m⟩ h
    obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 h
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h1
    obtain ⟨h3, h4⟩ := hq _ _ (right_ne_zero_of_mul h2)
    exact sub_le_sub h4 (congrArg (integralFinsetDef_2 · I j) h3).le

private theorem aux_eq_lem_13972 {A B : Type} [Fintype A] [DecidableEq B] (e : A ≃ A) {f g : A → B}
    (h : ∀ a b, f (e a) = f (e b) ↔ g a = g b) : #(univ.image f) = #(univ.image g) := by
  refine card_bij (fun b hb => g (e.symm (mem_image.1 hb).choose)) (fun _ _ => mem_image_of_mem _ (mem_univ _))
    (fun b hb b' hb' hg => ?_) fun c hc => ?_
  · rw [← (mem_image.1 hb).choose_spec.2, ← (mem_image.1 hb').choose_spec.2]
    simpa using (h _ _).2 hg
  · obtain ⟨a, -, rfl⟩ := mem_image.1 hc
    have hm : f (e a) ∈ univ.image f := mem_image_of_mem _ (mem_univ _)
    exact ⟨_, hm, (h _ _).1 (by rw [e.apply_symm_apply, (mem_image.1 hm).choose_spec.2])⟩

theorem aux_eq_lem_12004 {g : Equiv.Perm (auxDef_77 auxDef_9505)} (hg : Renaming g I) (x : aux_sym_1917 auxDef_9505) :
    integralFinsetDef_2 (x.move g) I j = integralFinsetDef_2 x I j := by
  obtain ⟨e, he⟩ := aux_lem_1187 hg j
  simp only [integralFinsetDef_2, aux_sym_9555, aux_sym_1917.move, aux_eq_lem_13972 e (he _)]

theorem aux_eq_lem_7807 (s : aux_sym_10109 auxDef_9505 ρ κ) (s' : aux_sym_10109 auxDef_9505 ρ' κ') {g : Equiv.Perm (auxDef_77 auxDef_9505)} (hg : Renaming g I)
    (hs : s.v ≠ 0 ∨ s'.v ≠ 0) (hj : #I ≤ j) :
    finsetDef_315 φ ((s.auxDef_11642 (aux_sym_1917.move g)).aux_sym_39 s') I j = finsetDef_315 φ (s.aux_sym_39 s') I j := by
  have := aux_sym_8238.aux_nonempty_lem hj
  obtain ⟨e, he⟩ := aux_lem_1187 hg j
  have aux_sym_8036 : (∃ r i, s.v r i ≠ 0) ∨ ∃ u, (aux_sym_3600 s' I E j).c u ≠ 0 :=
    hs.imp (fun h => (Function.ne_iff.1 h).imp fun _ => Function.ne_iff.1) fun h => aux_lem_5619 h hj
  rw [finsetDef_315, finsetDef_315, aux_lem_27698 φ s s' hj aux_sym_8036, aux_lem_27698 φ (s.auxDef_11642 _) s' hj aux_sym_8036]
  simp only [aux_sym_10109.auxDef_11642, aux_eq_lem_12004 hg]
  refine (aux_sym_190.aux_eq_lem_12427 _ e ?_ _).symm
  rintro (_ | q) a b
  · exact e.injective.eq_iff
  · exact he ..

section aux_decl_835
variable [DecidableEq κ] (s : aux_sym_10109 auxDef_9505 ρ κ) (i : κ) (a : ℤ) (c : ℝ)

open Classical in
private theorem aux_eq_lem_13539 (z : finsetDef_450 E → finsetDef_84 ρ κ I j) :
    aux_sym_2084 (s.aux_decl_835 i a c) I E j z = (if (z (.inl false)).1 = .inl i then (a : ℚ) else 1) * aux_sym_2084 s I E j z := by
  simp only [aux_sym_2084, mul_sum]
  refine sum_congr rfl fun r _ => sum_congr rfl fun i' _ => sum_congr rfl fun ω _ => ?_
  by_cases h : z = aux_sym_3773 s I E j r i' ω
  · rw [ite_eq_left (by exact h), ite_eq_left h, h]
    by_cases hi : i' = i <;> simp [aux_sym_10109.aux_decl_835, aux_sym_3773, hi]
  · rw [ite_eq_right (by exact h), ite_eq_right h, mul_zero]

private theorem aux_eq_lem_4493 (n : ℕ) (τ : finsetDef_450 E → κ ⊕ ρ → ℕ) :
    aux_sym_1848 (s.aux_decl_835 i a c) I E j n τ = (a : ℚ) ^ auxDef_4518 τ i • aux_sym_1848 s I E j n τ := by
  funext z
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases hz : ∀ v, aux_sym_4293 (fun a : finsetDef_84 ρ κ I j => a.1) (z v) = τ v
  · rw [aux_sym_1848, aux_sym_1848, aux_eq_lem_1556 _ _ hz, aux_eq_lem_1556 _ _ hz, auxDef_4518, ← hz]
    simp only [aux_sym_9569, aux_eq_lem_13539, prod_mul_distrib, prod_ite, prod_const, one_pow, mul_one, aux_sym_4293]
    congr
  · rw [aux_sym_1848, aux_sym_1848, aux_eq_zero_lem_478 _ _ hz, aux_eq_zero_lem_478 _ _ hz, mul_zero]

private theorem aux_lem_26594 (τ : finsetDef_450 E → κ ⊕ ρ → ℕ) :
    sumDef_80 (Λ := fun _ => κ ⊕ ρ) (finsetDef_121 (s.aux_decl_835 i a c) I E j) τ =
      sumDef_80 (Λ := fun _ => κ ⊕ ρ) (finsetDef_121 s I E j) τ + c * auxDef_4518 τ i := by
  have h (i' : κ) : (s.aux_decl_835 i a c).β i' = s.β i' + if i' = i then c else 0 := by
    by_cases hi : i' = i <;> simp [aux_sym_10109.aux_decl_835, hi]
  have hx : (s.aux_decl_835 i a c).x = s.x := rfl
  simp [sumDef_80, Fintype.sum_sum_type, finsetDef_121, h, hx, add_sub_right_comm, add_mul, sum_add_distrib]

theorem aux_eq_lem_7909 (ha : a ≠ 0)
    (h : ∀ {X : finsetDef_450 E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), T ≠ 0 →
      φ.val ((a : ℚ) • T) = φ.val T - 1) (hs : s.v ≠ 0) (hs' : (s.aux_decl_835 i a 1).v ≠ 0) (hj : #I ≤ j) :
    finsetDef_315 φ (s.aux_decl_835 i a 1) I j = finsetDef_315 φ s I j := by
  have ha' : (a : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha
  have aux_sym_8036 (n τ) : aux_sym_1848 (s.aux_decl_835 i a 1) I E j n τ ≠ 0 ↔ aux_sym_1848 s I E j n τ ≠ 0 := by
    rw [aux_eq_lem_4493, smul_ne_zero_iff, and_iff_right (pow_ne_zero _ ha')]
  have aux_sym_1515 (n τ) (hτ : aux_sym_1848 s I E j n τ ≠ 0) :
      φ.val (aux_sym_1848 (s.aux_decl_835 i a 1) I E j n τ) + sumDef_80 (Λ := fun _ => κ ⊕ ρ) (finsetDef_121 (s.aux_decl_835 i a 1) I E j) τ =
        φ.val (aux_sym_1848 s I E j n τ) + sumDef_80 (Λ := fun _ => κ ⊕ ρ) (finsetDef_121 s I E j) τ := by
    rw [aux_eq_lem_4493, aux_lem_26594, aux_eq_lem_7293 φ ha' h hτ]
    ring
  rw [finsetDef_315, finsetDef_315, aux_eq_lem_10506, aux_eq_lem_10506]
  exact le_antisymm
    (aux_le_lem_8511 φ _ _ _ _ (aux_ne_zero_lem_435 hs' hj) fun n τ hτ =>
      ⟨(aux_sym_8036 n τ).1 hτ, (aux_sym_1515 n τ ((aux_sym_8036 n τ).1 hτ)).le⟩)
    (aux_le_lem_8511 φ _ _ _ _ (aux_ne_zero_lem_435 hs hj) fun n τ hτ => ⟨(aux_sym_8036 n τ).2 hτ, (aux_sym_1515 n τ hτ).ge⟩)

end aux_decl_835
end aux_sym_4249.AuxNs65.AuxNs4474
