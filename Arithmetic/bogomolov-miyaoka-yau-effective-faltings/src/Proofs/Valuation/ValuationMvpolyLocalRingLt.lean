module
public import Proofs.Galois.GaloisIntermediateFieldNumberField29

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial

namespace AuxNs2802

theorem aeval_lt_of_mvpoly_alg_hom_lem {E k σ : Type} [Field E] [CommRing k] [Algebra k E] (O : ValuationSubring E)
    (q : MvPolynomial σ k) (hq : ∀ α, algebraMap k E (q.coeff α) ∈ O) {x y : σ → E} (hx : ∀ i, x i ∈ O)
    (hy : ∀ i, y i ∈ O) (hxy : ∀ i, O.valuation (x i - y i) < 1) :
    O.valuation (aeval x q - aeval y q) < 1 := by
  classical
  have key : ∀ (z : σ → E) (hz : ∀ i, z i ∈ O), aeval z q = O.subtype
      (∑ m ∈ q.support, (⟨algebraMap k E (q.coeff m), hq m⟩ : O) * ∏ i ∈ m.support, (⟨z i, hz i⟩ : O) ^ m i) := by
    intro z hz
    simp only [map_sum, map_mul, map_prod, map_pow, ValuationSubring.coe_subtype]
    rw [aeval_def, eval₂_eq]
  have hres : ∀ i, IsLocalRing.residue O ⟨x i, hx i⟩ = IsLocalRing.residue O ⟨y i, hy i⟩ := fun i => by
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, O.valuation_lt_one_iff]
    exact hxy i
  rw [key x hx, key y hy, ← map_sub, ValuationSubring.coe_subtype]
  refine (O.valuation_lt_one_iff _).1 ?_
  rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
  simp only [map_sum, map_mul, map_prod, map_pow, hres]

variable {S : AuxNs1802} {O : ValuationSubring S.E}

theorem aux_lem_24991 {x y : Fin (S.r + 1) → S.E} (hx : S.AuxNs294 O x)
    (hxy : ∀ l, O.valuation (x l - y l) < 1) : S.AuxNs294 O y := by
  obtain ⟨h_step_30374, o, ho, hxo⟩ := hx
  have hy : ∀ l, y l = x l - (x l - y l) := fun l => by ring
  refine ⟨fun l => ?_, o, ho, ?_⟩
  · rw [hy l, ← O.valuation_le_one_iff]
    exact Valuation.map_sub_le _ ((O.valuation_le_one_iff _).2 (h_step_30374 l)) (hxy l).le
  · rw [hy o, Valuation.map_sub_eq_of_lt_left _ (by rw [hxo]; exact hxy o), hxo]

theorem aux_ne_zero_lem_1057 {x : Fin (S.r + 1) → S.E} (hx : S.AuxNs294 O x) : ∃ l, x l ≠ 0 := by
  obtain ⟨-, o, -, hxo⟩ := hx
  exact ⟨o, fun h => by simp [h] at hxo⟩

theorem aeval_lem_76 {p q : S.G.AuxStruct13 S.E} {x y} (hp : p.AuxNs346 x) (hq : q.AuxNs346 y) {j : Fin S.G.n}
    (h : S.AuxNs294 O fun l => aeval (Sum.elim x y) (S.G.law j l)) :
    (p - q).AuxNs346 fun l => aeval (Sum.elim x y) (S.G.law j l) := by
  obtain ⟨l, hl⟩ := aux_ne_zero_lem_1057 h
  exact S.G.sound _ p q x y hp hq j l hl

theorem aux_lem_3830 {p : S.G.AuxStruct13 S.E} (hp : S.Integral O p) : S.AuxNs56 O p p := by
  obtain ⟨x, hx, hxp⟩ := hp
  exact ⟨x, x, hx, hx, hxp, fun l => by simp⟩

theorem aux_lem_27252 {p q : S.G.AuxStruct13 S.E} (h : S.AuxNs56 O p q) : S.AuxNs56 O q p := by
  obtain ⟨x, y, hx, hy, hxp, hxy⟩ := h
  exact ⟨y, x, hy, hx, aux_lem_24991 hxp hxy, fun l => by rw [Valuation.map_sub_swap]; exact hxy l⟩

theorem aux_lem_10024 {p q : S.G.AuxStruct13 S.E} (h : S.AuxNs56 O p q) : S.Integral O p := by
  obtain ⟨x, -, hx, -, hxp, -⟩ := h
  exact ⟨x, hx, hxp⟩

theorem aux_lem_5867 (hO : S.AuxNs6688 O) {p p' q q' : S.G.AuxStruct13 S.E} (hp : S.AuxNs56 O p p')
    (hq : S.AuxNs56 O q q') : S.AuxNs56 O (p - q) (p' - q') := by
  obtain ⟨x, x', hx, hx', hxp, hxx⟩ := hp
  obtain ⟨y, y', hy, hy', hyp, h_step_17688⟩ := hq
  obtain ⟨j, hj⟩ := hO.2.2 p q x y hx hy hxp hyp
  have h_step_37272 := aux_lem_24991 hxp hxx
  have h_step_34129 := aux_lem_24991 hyp h_step_17688
  have h_step_18966 : ∀ l, O.valuation (aeval (Sum.elim x y) (S.G.law j l) - aeval (Sum.elim x' y') (S.G.law j l)) < 1 :=
    fun l => aeval_lt_of_mvpoly_alg_hom_lem O _ (fun α => hO.1 j l α) (fun s => by cases s <;> simp [hxp.1, hyp.1])
      (fun s => by cases s <;> simp [h_step_37272.1, h_step_34129.1]) (fun s => by cases s <;> simp [hxx, h_step_17688])
  exact ⟨_, _, aeval_lem_76 hx hy hj, aeval_lem_76 hx' hy' (aux_lem_24991 hj h_step_18966), hj, h_step_18966⟩

theorem aux_lem_111 (hO : S.AuxNs6688 O) {p q : S.G.AuxStruct13 S.E} (hp : S.Integral O p) (hq : S.Integral O q) :
    S.Integral O (p - q) :=
  aux_lem_10024 (aux_lem_5867 hO (aux_lem_3830 hp) (aux_lem_3830 hq))

end AuxNs2802

open AuxNs2802 in
theorem aux_lem_22504 : AuxNs2802 := by
  intro S O hO
  have h0 : S.AuxNs56 O 0 0 := aux_lem_3830 hO.2.1
  refine ⟨AddSubgroup.ofSub {p | S.Integral O p} ⟨0, hO.2.1⟩ fun p hp q hq => ?_,
    AddSubgroup.ofSub {p | S.AuxNs56 O p 0} ⟨0, h0⟩ fun p hp q hq => ?_,
    fun p => Iff.rfl, fun p => Iff.rfl, fun p hp q hq => ⟨fun h => ?_, fun h => ?_⟩⟩
  · simpa [sub_eq_add_neg] using aux_lem_111 hO hp hq
  · simpa [sub_eq_add_neg] using aux_lem_5867 hO hp hq
  · have h' := aux_lem_5867 hO (aux_lem_3830 (S := S) hp) h
    simp only [sub_sub_cancel, sub_zero] at h'
    exact aux_lem_27252 h'
  · have h' := aux_lem_5867 hO h (aux_lem_3830 (S := S) hq)
    rw [sub_self] at h'
    exact h'

end AuxNs3019.AuxNs3294
