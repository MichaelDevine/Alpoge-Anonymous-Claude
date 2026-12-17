module
public import Proofs.WittVector.WittMvpolyFinrank
public import Foundations.WittVector.WittMvpolyPoly4

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs27
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem of_witt_lem_49 {n m : ℕ} {w : WittVector p S} (h : n ≤ m) (hw : aux_sym_6310.WittMvpolyNs16.Z m w) :
    aux_sym_6310.WittMvpolyNs16.Z n w :=
  fun l hl => hw l (lt_of_lt_of_le hl h)

def wittCoeffDef_11 (n : ℕ) : AddSubgroup (WittVector p S) where
  carrier := {w | aux_sym_6310.WittMvpolyNs16.Z n w}
  add_mem' hx hy := (aux_sym_6310.AuxNs199.coeff_eq_zero_of_witt_lem_2 hx hy).1
  zero_mem' l _ := by simp
  neg_mem' {w} hw := by
    have e := WittVector.eq_iterate_verschiebung hw
    intro l hl
    show (-w).coeff l = 0
    rw [e, ← iterate_map_neg]
    exact WittVector.iterate_verschiebung_coeff_eq_zero _ hl

variable (p S) in
def wittDef_10 [CharP S p] : aux_sym_6310.aux_sym_6440 (WittVector p S) where
  F x := wittCoeffDef_11 (-x).toNat
  one l hl := by simp at hl
  mul {x y a b} ha hb := of_witt_lem_49 (by omega) (aux_sym_6310.WittMvpolyNs16.Z.mul ha hb)

theorem aux_mono_lem_97 [CharP S p] : Monotone (wittDef_10 p S).F :=
  fun _ _ hxy _ hw => of_witt_lem_49 (by omega) hw

theorem coeff_eq_of_witt_lem_41 {n : ℕ} (x y : WittVector p S) (hy : aux_sym_6310.WittMvpolyNs16.Z n y) :
    (x + y).coeff n = x.coeff n + y.coeff n := by
  have aux_sym_10991 : ∀ (Q : ℕ → Prop) [DecidablePred Q] (v : WittVector p S) (l : ℕ),
      (WittVector.select Q v).coeff l = if Q l then v.coeff l else 0 := by
    intro Q _ v l; simp [WittVector.select]
  have e := WittVector.select_add_select_not (fun l => l < n) x
  have h2 : aux_sym_6310.WittMvpolyNs16.Z n (WittVector.select (fun l => ¬ l < n) x) := fun l hl => by
    rw [aux_sym_10991, if_neg (not_not.2 hl)]
  have hs := aux_sym_6310.AuxNs199.coeff_eq_zero_of_witt_lem_2 h2 hy
  have ex : x + y = WittVector.select (fun l => l < n) x +
      (WittVector.select (fun l => ¬ l < n) x + y) := by
    rw [← add_assoc, e]
  have hd : ∀ l, (WittVector.select (fun l => l < n) x).coeff l = 0 ∨
      (WittVector.select (fun l => ¬ l < n) x + y).coeff l = 0 := by
    intro l
    by_cases hl : l < n
    · exact Or.inr (hs.1 l hl)
    · left; rw [aux_sym_10991, if_neg hl]
  rw [ex, WittVector.coeff_add_of_disjoint (h := hd), hs.2, aux_sym_10991, aux_sym_10991, if_neg (lt_irrefl n),
    if_pos (lt_irrefl n), zero_add]

theorem coeff_sum_eq_of_witt_lem_2 {ι : Type} (s : Finset ι) (f : ι → WittVector p S) (n : ℕ)
    (h : ∀ i ∈ s, aux_sym_6310.WittMvpolyNs16.Z n (f i)) :
    aux_sym_6310.WittMvpolyNs16.Z n (∑ i ∈ s, f i) ∧ (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun l _ => by simp, by simp⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hs := ih fun k hk => h k (Finset.mem_insert_of_mem hk)
    have ha := aux_sym_6310.AuxNs199.coeff_eq_zero_of_witt_lem_2 (h i (Finset.mem_insert_self i s)) hs.1
    exact ⟨ha.1, by rw [ha.2, hs.2]⟩

theorem coeff_eq_of_witt_lem_11 [CharP S p] {n : ℕ} (z w : WittVector p S) (hw : aux_sym_6310.WittMvpolyNs16.Z n w) :
    (z * w).coeff n = z.coeff 0 ^ p ^ n * w.coeff n := by
  have e := WittVector.eq_iterate_verschiebung hw
  set u := w.shift n
  have hu : w.coeff n = u.coeff 0 := by
    rw [e]; simpa using WittVector.iterate_verschiebung_coeff u n 0
  have hm := WittVector.iterate_verschiebung_mul z u 0 n
  simp only [Function.iterate_zero, id_eq, zero_add] at hm
  have hc := WittVector.iterate_verschiebung_coeff
    ((⇑(WittVector.frobenius (p := p) (R := S)))^[n] z * u) n 0
  rw [zero_add] at hc
  rw [hu, e, hm, hc, WittVector.mul_coeff_zero, WittVector.iterate_frobenius_coeff]

theorem coeff_eval_eq_of_witt_lem_2 {Λ σ : Type} [CommRing Λ] (c : Λ →+* WittVector p S) (a : σ → WittVector p S)
    (Q : MvPolynomial σ Λ) (j : ℕ) :
    (eval₂ c (fun i => aux_sym_6310.AuxNs199.aux_sym_79 j (a i)) Q).coeff 0 = (eval₂ c a Q).coeff 0 := by
  have h : WittVector.truncate (j + 1) (eval₂ c (fun i => aux_sym_6310.AuxNs199.aux_sym_79 j (a i)) Q) =
      WittVector.truncate (j + 1) (eval₂ c a Q) := by
    rw [MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]
    congr 1
    funext i
    exact aux_sym_6310.AuxNs199.witt_eq_lem_8 j (a i)
  exact aux_sym_6310.witt_coeff_iff_lem_4.1 h 0 (Nat.zero_le j)

theorem coeff_of_witt_lem_10 (a : WittVector p S) (j : ℕ) :
    aux_sym_6310.WittMvpolyNs16.Z (j + 1) (a - aux_sym_6310.AuxNs199.aux_sym_79 j a) ∧ (a - aux_sym_6310.AuxNs199.aux_sym_79 j a).coeff (j + 1) = a.coeff (j + 1) := by
  have aux_sym_10991 : ∀ (Q : ℕ → Prop) [DecidablePred Q] (v : WittVector p S) (l : ℕ),
      (WittVector.select Q v).coeff l = if Q l then v.coeff l else 0 := by
    intro Q _ v l; simp [WittVector.select]
  have aux_sym_6778 : aux_sym_6310.AuxNs199.aux_sym_79 j a = WittVector.select (fun l => l ≤ j) a := by
    ext l
    rw [aux_sym_10991]
    simp [aux_sym_6310.AuxNs199.aux_sym_79]
  have e := WittVector.select_add_select_not (fun l => l ≤ j) a
  have hd : a - aux_sym_6310.AuxNs199.aux_sym_79 j a = WittVector.select (fun l => ¬ l ≤ j) a := by
    rw [aux_sym_6778]
    calc a - WittVector.select (fun l => l ≤ j) a
        = (WittVector.select (fun l => l ≤ j) a + WittVector.select (fun l => ¬ l ≤ j) a) -
            WittVector.select (fun l => l ≤ j) a := by rw [e]
      _ = WittVector.select (fun l => ¬ l ≤ j) a := add_sub_cancel_left _ _
  rw [hd]
  refine ⟨fun l hl => ?_, ?_⟩
  · rw [aux_sym_10991, if_neg (by omega)]
  · rw [aux_sym_10991, if_pos (by omega)]

end aux_sym_5167.aux_sym_10678.AuxNs27

open MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs27 in
theorem aux_sym_5167.aux_sym_10678.AuxNs27.prime_lem_15 : ∀ (p : ℕ) [Fact p.Prime], aux_sym_5167.aux_sym_10678.AuxNs27.auxDef_13113 p := by
  intro p _
  unfold aux_sym_5167.aux_sym_10678.AuxNs27.auxDef_13113 aux_sym_5167.aux_sym_10678.AuxNs27.wittMvpolyRingHomDef_7
  intro hT Λ S σ _ _ _ _ _ c a P j
  set t : σ → WittVector p S := fun i => aux_sym_6310.AuxNs199.aux_sym_79 j (a i) with ht
  set h : σ → WittVector p S := fun i => a i - t i with hh
  have aux_sym_5944 : ∀ i, aux_sym_6310.WittMvpolyNs16.Z (j + 1) (h i) := fun i => (coeff_of_witt_lem_10 (a i) j).1
  have hT' := (hT Λ (WittVector p S) σ c (wittDef_10 p S) 0 (j + 1) P.totalDegree t h P aux_mono_lem_97
    (fun x l hl => by simp at hl) (fun i => ⟨fun l hl => by simp at hl,
      of_witt_lem_49 (by simp) (aux_sym_5944 i)⟩) le_rfl).2
  have h_step_17984 : t + h = a := by funext i; simp [hh]
  rw [h_step_17984] at hT'
  set R := eval₂ c a P - eval₂ c t P - ∑ i, eval₂ c t (pderiv i P) * h i with hR
  have h_step_42381 : aux_sym_6310.WittMvpolyNs16.Z (j + 2) R := of_witt_lem_49 (by simp; omega) hT'
  have h_step_12338 : ∀ i ∈ (Finset.univ : Finset σ), aux_sym_6310.WittMvpolyNs16.Z (j + 1) (eval₂ c t (pderiv i P) * h i) :=
    fun i _ => of_witt_lem_49 (by simp) (aux_sym_6310.WittMvpolyNs16.Z.mul (i := 0) (fun l hl => absurd hl (Nat.not_lt_zero l)) (aux_sym_5944 i))
  have hsum := coeff_sum_eq_of_witt_lem_2 Finset.univ _ (j + 1) h_step_12338
  have hY := aux_sym_6310.AuxNs199.coeff_eq_zero_of_witt_lem_2 hsum.1 (of_witt_lem_49 (by omega) h_step_42381)
  have aux_sym_2418 : eval₂ c a P = eval₂ c t P + ((∑ i, eval₂ c t (pderiv i P) * h i) + R) := by
    rw [hR]; ring
  rw [aux_sym_2418, coeff_eq_of_witt_lem_41 _ _ hY.1, hY.2, hsum.2, h_step_42381 (j + 1) (by omega), add_zero, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_eq_of_witt_lem_11 _ _ (aux_sym_5944 i), ht, coeff_eval_eq_of_witt_lem_2, (coeff_of_witt_lem_10 (a i) j).2]
