import Proofs.Derivation.DerivationMvpolyRingHom7
import Foundations.WittVector.WittMvpolyPoly2

noncomputable section

namespace aux_sym_4781

open MvPolynomial aux_sym_6310 WittVector

section vanishing

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem ring_hom_mem_of_witt_lem {m n : ℕ} (hmn : m ≤ n) {x : WittVector p S}
    (hx : x ∈ RingHom.ker (truncate (p := p) (R := S) n)) :
    x ∈ RingHom.ker (truncate (p := p) (R := S) m) := by
  rw [mem_ker_truncate] at hx ⊢
  exact fun i hi => hx i (hi.trans_le hmn)

private theorem coeff_eq_of_witt_ring_hom_lem_3 {n : ℕ} (x : WittVector p S) {y : WittVector p S}
    (hy : y ∈ RingHom.ker (truncate (p := p) (R := S) n)) :
    (x + y).coeff n = x.coeff n + y.coeff n := by
  classical
  rw [mem_ker_truncate] at hy
  have coeff_select (P : ℕ → Prop) [DecidablePred P] (v : WittVector p S) (l : ℕ) :
      (select P v).coeff l = if P l then v.coeff l else 0 := by
    simp [select]
  have aux_sym_8976 : ∀ l < n, (select (fun l => ¬l < n) x).coeff l = 0 := fun l hl => by
    simp [coeff_select, hl]
  have h_step_30432 := AuxNs199.coeff_eq_zero_of_witt_lem_2 aux_sym_8976 hy
  have hdisj (l : ℕ) : (select (· < n) x).coeff l = 0 ∨
      (select (fun l => ¬l < n) x + y).coeff l = 0 := by
    by_cases hl : l < n
    · exact Or.inr (h_step_30432.1 l hl)
    · exact Or.inl (by simp [coeff_select, hl])
  have hsplit : x + y = select (· < n) x + (select (fun l => ¬l < n) x + y) := by
    rw [← add_assoc, select_add_select_not]
  rw [hsplit, coeff_add_of_disjoint n _ _ hdisj, h_step_30432.2]
  simp [coeff_select]

private theorem coeff_sum_eq_of_witt_lem {ι : Type} (s : Finset ι) {n : ℕ}
    (f : ι → WittVector p S) (hf : ∀ i ∈ s, f i ∈ RingHom.ker (truncate (p := p) (R := S) n)) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      coeff_eq_of_witt_ring_hom_lem_3 _ (Ideal.sum_mem _ fun k hk => hf k (by simp [hk])),
      ih fun k hk => hf k (by simp [hk])]

variable [CharP S p]

private theorem coeff_eq_of_witt_ring_hom_lem {n : ℕ} (z : WittVector p S) {w : WittVector p S}
    (hw : w ∈ RingHom.ker (truncate (p := p) (R := S) n)) :
    (z * w).coeff n = z.coeff 0 ^ p ^ n * w.coeff n := by
  rw [mem_ker_truncate] at hw
  have hmul := iterate_verschiebung_mul_coeff z (w.shift n) 0 n
  rw [Function.iterate_zero, id, pow_zero, pow_one, zero_add, ← eq_iterate_verschiebung hw,
    shift_coeff, add_zero] at hmul
  exact hmul

private theorem ring_hom_mem_of_witt_lem_2 {m n : ℕ} {x y : WittVector p S}
    (hx : x ∈ RingHom.ker (truncate (p := p) (R := S) m))
    (hy : y ∈ RingHom.ker (truncate (p := p) (R := S) n)) :
    x * y ∈ RingHom.ker (truncate (p := p) (R := S) (m + n)) := by
  rw [mem_ker_truncate] at hx hy ⊢
  rw [eq_iterate_verschiebung hx, eq_iterate_verschiebung hy, iterate_verschiebung_mul]
  exact fun i hi => iterate_verschiebung_coeff_eq_zero _ hi

variable (p S) in
private def wittRingHomDef_10 : aux_sym_6440 (WittVector p S) where
  F x := (RingHom.ker (truncate (p := p) (R := S) (-x).toNat)).toAddSubgroup
  one := (mem_ker_truncate _ _).2 fun _ hi => by simp at hi
  mul {x y _ _} ha hb := ring_hom_mem_of_witt_lem (by omega) (ring_hom_mem_of_witt_lem_2 ha hb)

private theorem mem_of_witt_lem_11 (x : WittVector p S) :
    x ∈ (wittRingHomDef_10 p S).F 0 :=
  (mem_ker_truncate _ _).2 fun _ hi => by simp at hi

private theorem aux_mono_lem_66 : Monotone (wittRingHomDef_10 p S).F :=
  fun _ _ hxy _ hw => ring_hom_mem_of_witt_lem (p := p) (by omega) hw

end vanishing

theorem mvpoly_coeff_of_witt_lem (p : ℕ) [Fact p.Prime] {Λ S σ : Type} [CommRing Λ] [CommRing S]
    [CharP S p] [Fintype σ] (c : Λ →+* WittVector p S) (a : σ → WittVector p S)
    (P : MvPolynomial σ Λ) (j : ℕ) :
    (eval₂ c a P).coeff (j + 1) =
      ∑ i, (eval₂ c a (pderiv i P)).coeff 0 ^ p ^ (j + 1) * (a i).coeff (j + 1) +
        (eval₂ c (fun i => AuxNs199.aux_sym_79 j (a i)) P).coeff (j + 1) := by
  set I := fun n => RingHom.ker (truncate (p := p) (R := S) n)
  set t : σ → WittVector p S := fun i => AuxNs199.aux_sym_79 j (a i)
  set h : σ → WittVector p S := fun i => a i - t i with hh
  have aux_sym_6778 (i : σ) : a i = t i + h i := (add_sub_cancel _ _).symm
  have hI (i : σ) : h i ∈ I (j + 1) := by
    simp only [I, hh, t, mem_ker_truncate, ← le_coeff_eq_iff_le_sub_coeff_eq_zero]
    intro l hl
    simp [AuxNs199.aux_sym_79, Nat.lt_succ_iff.1 hl]
  have hcoeff (i : σ) : (h i).coeff (j + 1) = (a i).coeff (j + 1) := by
    conv_rhs => rw [aux_sym_6778 i, coeff_eq_of_witt_ring_hom_lem_3 _ (hI i)]
    simp [t, AuxNs199.aux_sym_79]
  have aux_sym_6647 (Q : MvPolynomial σ Λ) : (eval₂ c t Q).coeff 0 = (eval₂ c a Q).coeff 0 := by
    refine witt_coeff_iff_lem_4.1 ?_ 0 j.zero_le
    rw [hom_eval₂, hom_eval₂]
    congr 1
    funext i
    exact AuxNs199.witt_eq_lem_8 j (a i)
  set R := eval₂ c a P - eval₂ c t P - ∑ i, eval₂ c t (pderiv i P) * h i with hR
  have hRI : R ∈ I (j + 2) := by
    have hT := (mvpoly_eval_mem_of_ring_hom_lem c (wittRingHomDef_10 p S) 0 (j + 1)
      P.totalDegree t h P aux_mono_lem_66 (fun _ => mem_of_witt_lem_11 _)
      (fun i => ⟨mem_of_witt_lem_11 _, hI i⟩) le_rfl).2
    rw [show t + h = a from funext fun i => (aux_sym_6778 i).symm] at hT
    exact ring_hom_mem_of_witt_lem (by omega) hT
  have hsum : ∀ i ∈ Finset.univ, eval₂ c t (pderiv i P) * h i ∈ I (j + 1) :=
    fun i _ => Ideal.mul_mem_left _ _ (hI i)
  rw [show eval₂ c a P = eval₂ c t P + ((∑ i, eval₂ c t (pderiv i P) * h i) + R) by rw [hR]; ring,
    coeff_eq_of_witt_ring_hom_lem_3 _ (Ideal.add_mem _ (Ideal.sum_mem _ hsum)
      (ring_hom_mem_of_witt_lem (by omega) hRI)),
    coeff_eq_of_witt_ring_hom_lem_3 _ (ring_hom_mem_of_witt_lem (by omega) hRI),
    (mem_ker_truncate _ _).1 hRI (j + 1) (by omega), add_zero, add_comm,
    coeff_sum_eq_of_witt_lem _ _ hsum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_eq_of_witt_ring_hom_lem _ (hI i), aux_sym_6647, hcoeff]

end aux_sym_4781
