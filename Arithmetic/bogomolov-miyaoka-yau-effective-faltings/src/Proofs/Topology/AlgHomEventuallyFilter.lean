import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly102
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

namespace aux_sym_5167.AuxNs6225.AuxNs96.AlgHomEventuallyNs

open AuxNs6291 Filter

section Limit

variable {I : Type} (U : Ultrafilter I) {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀]
  [Algebra k₀ F₀] [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] {φ : I → k₀ → k}
  {Φ : ∀ i, F₀ → F i}

def eventuallyFilterDef_10 (hΦ : AuxNs5148 (U : Filter I) Φ) (Q : ∀ i, aux_sym_9762 k (F i)) : ValuationSubring F₀ where
  carrier := {f | ∀ᶠ i in U, Φ i f ∈ (Q i).R}
  mul_mem' {a b} ha hb := by
    filter_upwards [ha, hb, hΦ.mul a b] with i h1 h2 h3
    rw [h3]
    exact mul_mem h1 h2
  one_mem' := by
    filter_upwards [hΦ.one] with i h1
    rw [h1]
    exact one_mem _
  add_mem' {a b} ha hb := by
    filter_upwards [ha, hb, hΦ.add a b] with i h1 h2 h3
    rw [h3]
    exact add_mem h1 h2
  zero_mem' := by
    filter_upwards [hΦ.aux_sym_256] with i h1
    rw [h1]
    exact zero_mem _
  neg_mem' {a} ha := by
    filter_upwards [ha, hΦ.aux_sym_191 a] with i h1 h2
    rw [h2]
    exact neg_mem h1
  mem_or_inv_mem' a := by
    by_contra h
    rw [not_or] at h
    have h1 : ∀ᶠ i in U, Φ i a ∉ (Q i).R := Ultrafilter.eventually_not.mpr h.1
    have h2 : ∀ᶠ i in U, Φ i a⁻¹ ∉ (Q i).R := Ultrafilter.eventually_not.mpr h.2
    have h3 : ∀ᶠ i in (U : Filter I), False := by
      filter_upwards [h1, h2, hΦ.aux_decl_130 a] with i g1 g2 aux_sym_8244
      rw [aux_sym_8244] at g2
      exact ((Q i).R.mem_or_inv_mem (Φ i a)).elim g1 g2
    exact h3.exists.elim fun _ h => h

theorem aux_exists_lem_436 (hL : AuxNs6770 U φ Φ) (Q : ∀ i, aux_sym_9762 k (F i)) :
    aux_sym_311 U Φ Q ∨ ∃ P : aux_sym_9762 k₀ F₀, eventuallyDef_16 U Φ Q P := by
  by_cases h : eventuallyFilterDef_10 U hL.hom Q = ⊤
  · left
    intro f
    have hf : f ∈ eventuallyFilterDef_10 U hL.hom Q := h ▸ ValuationSubring.mem_top f
    exact hf
  · right
    refine ⟨⟨eventuallyFilterDef_10 U hL.hom Q, fun c => ?_, h⟩, fun f => Iff.rfl⟩
    show ∀ᶠ i in (U : Filter I), _
    filter_upwards [hL.comm c] with i hi
    rw [hi]
    exact (Q i).alg_hom_fld_13 _

end Limit

theorem aux_eq_zero_lem_1351 (L : AuxNs2638) {k K : Type} [Field k] [Field K] [Algebra k K] [AuxNs699 k K]
    (P : aux_sym_9762 k K) {a : K} (ha : ¬P.aux_decl_218 0 a) : P.val a = 0 := by
  unfold aux_sym_9762.val
  split_ifs with hc0
  · obtain ⟨c, hc⟩ := hc0
    exfalso
    apply ha
    have h : a = (a - algebraMap k K c) + algebraMap k K c := by ring
    rw [h]
    exact L.aux_sym_3120 k K P 0 _ _ (P.aux_lem_27824 (by norm_num) hc) (P.aux_sym_1816 L.fld_124 c)
  · rfl

section eventuallyDef_16

variable {I : Type} (U : Ultrafilter I) {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀]
  [Algebra k₀ F₀] [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] [AuxNs699 k₀ F₀]
  [∀ i, AuxNs699 k (F i)] {φ : I → k₀ → k} {Φ : ∀ i, F₀ → F i} (L : AuxNs2638) (hL : AuxNs6770 U φ Φ)
  {Q : ∀ i, aux_sym_9762 k (F i)} {P : aux_sym_9762 k₀ F₀} (hT : eventuallyDef_16 U Φ Q P)
include L hL hT

theorem aux_eq_zero_lem_1437 {u : F₀} (hu : P.aux_sym_61 u = 0) (hu0 : u ≠ 0) : ∀ᶠ i in U, (Q i).aux_sym_61 (Φ i u) = 0 := by
  have h1 : u ∈ P.R := (L.aux_sym_1768 k₀ F₀ P u).mpr (Or.inr hu.ge)
  have h2 : u⁻¹ ∈ P.R := (L.aux_sym_1768 k₀ F₀ P u⁻¹).mpr (Or.inr (by rw [P.aux_eq_lem_15486 L.aux_sym_7194 hu0, hu]; rfl))
  filter_upwards [(hT u).mp h1, (hT u⁻¹).mp h2, hL.hom.aux_decl_130 u, hL.hom.aux_sym_356 hu0] with i g1 g2 aux_sym_8244 aux_sym_10718
  rw [aux_sym_8244] at g2
  have e1 := ((Q i).aux_iff_lem_967 aux_sym_10718).mp ((L.aux_sym_1768 k (F i) (Q i) _).mp g1)
  have e2 := ((Q i).aux_iff_lem_967 (inv_ne_zero aux_sym_10718)).mp ((L.aux_sym_1768 k (F i) (Q i) _).mp g2)
  rw [(Q i).aux_eq_lem_15486 L.aux_sym_7194 aux_sym_10718] at e2
  omega

theorem eventually_lt_lem_6 : ∀ᶠ i in U, 0 < (Q i).aux_sym_61 (Φ i P.aux_sym_350) := by
  have hz := P.aux_eq_lem_12895 L.fld_1474
  have h_step_18726 := P.aux_ne_zero_lem_266 L.fld_1474
  have h1 : P.aux_sym_350 ∈ P.R := (L.aux_sym_1768 k₀ F₀ P _).mpr (Or.inr (by rw [hz]; norm_num))
  have h2 : P.aux_sym_350⁻¹ ∉ P.R := by
    rw [L.aux_sym_1768 k₀ F₀ P, P.aux_iff_lem_967 (inv_ne_zero h_step_18726), P.aux_eq_lem_15486 L.aux_sym_7194 h_step_18726, hz]
    norm_num
  have h3 : ∀ᶠ i in U, Φ i P.aux_sym_350⁻¹ ∉ (Q i).R := Ultrafilter.eventually_not.mpr fun h => h2 ((hT _).mpr h)
  filter_upwards [h3, hL.hom.aux_decl_130 P.aux_sym_350, hL.hom.aux_sym_356 h_step_18726] with i g1 g2 aux_sym_8244
  rw [g2, L.aux_sym_1768 k (F i) (Q i), (Q i).aux_iff_lem_967 (inv_ne_zero aux_sym_8244), (Q i).aux_eq_lem_15486 L.aux_sym_7194 aux_sym_8244] at g1
  omega

theorem aux_lem_198 (f : F₀) : ∀ᶠ i in U, (Q i).aux_sym_61 (Φ i f) = P.aux_sym_61 f * (Q i).aux_sym_61 (Φ i P.aux_sym_350) := by
  by_cases hf : f = 0
  · filter_upwards [hL.hom.aux_sym_256] with i hi
    rw [hf, hi, (Q i).aux_sym_210, P.aux_sym_210, zero_mul]
  set z := P.aux_sym_350
  have hz := P.aux_eq_lem_12895 L.fld_1474
  have h_step_18726 : z ≠ 0 := P.aux_ne_zero_lem_266 L.fld_1474
  set n := P.aux_sym_61 f
  have h_step_45960 : z ^ (-n) ≠ 0 := zpow_ne_zero _ h_step_18726
  have hu0 : f * z ^ (-n) ≠ 0 := mul_ne_zero hf h_step_45960
  have hu : P.aux_sym_61 (f * z ^ (-n)) = 0 := by
    rw [L.aux_sym_7194 k₀ F₀ P _ _ hf h_step_45960, P.aux_eq_lem_11419 L.aux_sym_7194 h_step_18726, hz]
    ring
  have hfu : f = f * z ^ (-n) * z ^ n := by
    rw [mul_assoc, ← zpow_add₀ h_step_18726, neg_add_cancel, zpow_zero, mul_one]
  filter_upwards [aux_eq_zero_lem_1437 U L hL hT hu hu0, hL.hom.mul (f * z ^ (-n)) (z ^ n), hL.hom.aux_lem_492 z n,
    hL.hom.aux_sym_356 hu0, hL.hom.aux_sym_356 h_step_18726] with i g1 g2 aux_sym_8244 aux_sym_10718 aux_sym_1654
  rw [hfu, g2, aux_sym_8244, L.aux_sym_7194 k (F i) (Q i) _ _ aux_sym_10718 (zpow_ne_zero _ aux_sym_1654), g1,
    (Q i).aux_eq_lem_11419 L.aux_sym_7194 aux_sym_1654, zero_add]

theorem aux_lem_611 (f : F₀) : ∀ᶠ i in U, (Q i).val (Φ i f) = φ i (P.val f) := by
  by_cases hf : P.aux_decl_218 0 f
  · set c := P.val f
    set g := f - algebraMap k₀ F₀ c
    have hg : P.aux_decl_218 1 g := P.aux_sym_1310 L.aux_sym_7926 hf
    filter_upwards [aux_lem_198 U L hL hT g, eventually_lt_lem_6 U L hL hT, hL.hom.aux_sym_60 f (algebraMap k₀ F₀ c),
      hL.comm c, hL.hom.aux_iff_lem_18 g] with i g1 g2 aux_sym_8244 aux_sym_10718 aux_sym_1654
    apply (Q i).aux_lem_611 L.aux_sym_7194 L.aux_sym_3120 L.fld_124 L.aux_sym_7926
    rw [← aux_sym_10718, ← aux_sym_8244]
    rcases hg with hg | hg
    · exact Or.inl (aux_sym_1654.mpr hg)
    · right
      rw [g1]
      nlinarith
  · have h1 : f ∉ P.R := fun h => hf ((L.aux_sym_1768 k₀ F₀ P f).mp h)
    have h2 : ∀ᶠ i in U, Φ i f ∉ (Q i).R := Ultrafilter.eventually_not.mpr fun h => h1 ((hT f).mpr h)
    filter_upwards [h2, hL.const.aux_sym_256] with i g1 g2
    rw [aux_eq_zero_lem_1351 L P hf, g2]
    exact aux_eq_zero_lem_1351 L (Q i) fun h => g1 ((L.aux_sym_1768 k (F i) (Q i) _).mpr h)

end eventuallyDef_16

end AlgHomEventuallyNs

open AlgHomEventuallyNs in
theorem aux_lem_32758 : auxDef_13424 := by
  intro L I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hL Q
  refine ⟨aux_exists_lem_436 U hL Q, fun P hT f => ?_⟩
  filter_upwards [eventually_lt_lem_6 U L hL hT, aux_lem_198 U L hL hT f, aux_lem_611 U L hL hT f] with i h1 h2 h3
  exact ⟨h1, h2, h3⟩

end aux_sym_5167.AuxNs6225.AuxNs96
