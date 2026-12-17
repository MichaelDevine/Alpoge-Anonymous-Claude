import Proofs.General.AuxDefs43
import Proofs.Ideal.IdealRingHomAlgHomLe
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq27
import Proofs.Derivation.DerivationMvpolyMatrixEq36
import Proofs.MvPolynomial.MvpolyPolyIdealNeZero9
import Proofs.MvPolynomial.MvpolySubmoduleIdealNeZero3

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204

open MvPolynomial aux_sym_5167.aux_sym_7962.AuxNs3968 AuxNs3344.AuxNs1551
open scoped LaurentSeries

section Abstract
variable {L A : Type} [Field L] [CommRing A] [Algebra L A]

private theorem eq_zero_of_poly_aeval_lem_6 {a : ℕ} (y z : A) (F : MvPolynomial (Fin 2) L)
    (aux_sym_5181 : ∀ G : MvPolynomial (Fin 2) L, aeval ![y, z] G = 0 → F ∣ G)
    (hFa : F.coeff (Finsupp.single 1 a) ≠ 0) (q : Fin a → Polynomial L)
    (hq : ∑ k, Polynomial.aeval y (q k) * z ^ (k : ℕ) = 0) : ∀ k, q k = 0 := by
  classical
  set G : MvPolynomial (Fin 2) L := ∑ k : Fin a, Polynomial.toMvPolynomial 0 (q k) * X 1 ^ (k : ℕ) with h_step_15761
  have hG : aeval ![y, z] G = 0 := by
    simpa [G, map_sum, aeval_toMvPolynomial] using hq
  obtain ⟨Q, hQ⟩ := aux_sym_5181 G hG
  have h_step_47511 : ∀ p : Polynomial L, degreeOf 1 (Polynomial.toMvPolynomial (0 : Fin 2) p) = 0 := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add]
      exact Nat.eq_zero_of_le_zero ((degreeOf_add_le 1 _ _).trans (by rw [hp, hq]; simp))
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.toMvPolynomial_C,
        Polynomial.toMvPolynomial_X]
      exact Nat.eq_zero_of_le_zero ((degreeOf_C_mul_le _ _ _).trans (by rw [degreeOf_X_pow_of_ne _ (by decide)]))
  by_contra aux_sym_8036
  push Not at aux_sym_8036
  obtain ⟨k₀, hk₀⟩ := aux_sym_8036
  have h_step_41509 : G ≠ 0 := by
    intro h0
    have hφ := congrArg (aeval (R := L) ![(Polynomial.C Polynomial.X : Polynomial (Polynomial L)), Polynomial.X]) h0
    rw [map_zero] at hφ
    have hc := congrArg (fun P : Polynomial (Polynomial L) => P.coeff k₀) hφ
    have hC : ∀ p : Polynomial L,
        Polynomial.aeval (Polynomial.C Polynomial.X : Polynomial (Polynomial L)) p = Polynomial.C p := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add, hp, hq, map_add]
      | monomial n c => simp [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [G, map_sum, map_mul, map_pow, aeval_toMvPolynomial, aeval_X, Polynomial.finsetSum_coeff,
      Matrix.cons_val_zero, Matrix.cons_val_one, hC, Polynomial.coeff_C_mul_X_pow] at hc
    apply hk₀
    rw [Finset.sum_eq_single k₀] at hc
    · simpa using hc
    · intro k _ hk
      split_ifs with h
      · exact absurd (Fin.ext h).symm hk
      · rfl
    · simp
  have h_step_17208 : Q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hQ
    exact h_step_41509 hQ
  have hF0 : F ≠ 0 := by
    rintro rfl
    simp at hFa
  have h1 := degreeOf_mul_eq (n := (1 : Fin 2)) hF0 h_step_17208
  have h_step_55963 := monomial_le_degreeOf 1 (mem_support_iff.2 hFa)
  rw [← hQ] at h1
  have h_step_43943 : degreeOf 1 G ≤ a - 1 := by
    refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun k _ => ?_)
    refine (degreeOf_mul_le _ _ _).trans ?_
    rw [h_step_47511, zero_add]
    refine (degreeOf_le_iff.2 fun m hm => ?_)
    rw [X_pow_eq_monomial, support_monomial] at hm
    split_ifs at hm with h
    · simp at hm
    · simp only [Finset.mem_singleton] at hm
      subst hm
      simp
      omega
  simp at h_step_55963
  have := k₀.pos
  omega

private theorem poly_aeval_ne_zero_of_mvpoly_lem_5 {a : ℕ} (y z : A) (F : MvPolynomial (Fin 2) L)
    (aux_sym_5181 : ∀ G : MvPolynomial (Fin 2) L, aeval ![y, z] G = 0 → F ∣ G)
    (hFa : F.coeff (Finsupp.single 1 a) ≠ 0) [IsDomain A] [Module.Finite (Algebra.adjoin L {y}) A]
    (hrank : Module.finrank (Algebra.adjoin L {y}) A = a) (x : A) :
    ∃ c : Polynomial L, c ≠ 0 ∧ Polynomial.aeval y c * x ∈ (aeval (R := L) ![y, z]).range := by
  classical
  let v : Option (Fin a) → A := fun o => o.elim x (fun k => z ^ (k : ℕ))
  have h_step_45328 : ¬ LinearIndependent (Algebra.adjoin L {y}) v := fun h => by
    have := h.fintype_card_le_finrank
    simp [hrank] at this
  obtain ⟨c', hc', i, hi⟩ := Fintype.not_linearIndependent_iff.1 h_step_45328
  have hR : ∀ r : Algebra.adjoin L {y}, ∃ p : Polynomial L, Polynomial.aeval y p = r := fun r => by
    have h : (r : A) ∈ (Polynomial.aeval (R := L) y).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]
      exact r.2
    exact h
  choose p hp using hR
  rw [Fintype.sum_option] at hc'
  simp only [v, Option.elim, Subalgebra.smul_def, smul_eq_mul] at hc'
  by_cases h0 : c' none = 0
  · exfalso
    rw [h0, ZeroMemClass.coe_zero, zero_mul, zero_add] at hc'
    have hq := eq_zero_of_poly_aeval_lem_6 y z F aux_sym_5181 hFa (fun k => p (c' (some k))) (by simpa [hp] using hc')
    cases i with
    | none => exact hi h0
    | some k => exact hi (Subtype.ext (by rw [← hp (c' (some k)), hq k, map_zero]; rfl))
  · refine ⟨p (c' none), fun h => h0 (Subtype.ext (by rw [← hp, h, map_zero]; rfl)), ?_⟩
    rw [hp, eq_neg_of_add_eq_zero_left hc']
    refine ⟨-∑ k : Fin a, Polynomial.toMvPolynomial 0 (p (c' (some k))) * X 1 ^ (k : ℕ), ?_⟩
    simp [hp, aeval_toMvPolynomial]

private theorem aux_lem_204 (y z : A) [Module.Finite (Algebra.adjoin L {y}) A] :
    Module.Finite (aeval (R := L) ![y, z]).range A := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := Algebra.adjoin L {y}) (M := A)
  have hle : Algebra.adjoin L {y} ≤ (aeval (R := L) ![y, z]).range :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 ⟨X 0, by simp⟩)
  have key : ∀ x ∈ Submodule.span (Algebra.adjoin L {y}) (s : Set A),
      x ∈ Submodule.span (aeval (R := L) ![y, z]).range (s : Set A) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem w hw => exact Submodule.subset_span hw
    | zero => exact zero_mem _
    | add u w _ _ hu hw => exact add_mem hu hw
    | smul r w _ hw =>
      have e : r • w = (⟨r, hle r.2⟩ : (aeval (R := L) ![y, z]).range) • w := rfl
      rw [e]
      exact Submodule.smul_mem _ _ hw
  exact ⟨⟨s, eq_top_iff.2 fun x _ => key x (hs ▸ Submodule.mem_top)⟩⟩

end Abstract

theorem aux_lem_14553 : auxDef_2754 := by
  intro hS L _ _ g a b C y z F aux_sym_6589 ha hb hab hy hz hrel
  classical
  have aux_sym_1515 : ∀ G : MvPolynomial (Fin 2) L, (aeval ![y, z] G : C.ring).1 = aeval ![y.1, z.1] G := by
    intro G
    have e : (fun i => C.ring.val (![y, z] i)) = ![y.1, z.1] := by
      funext i
      fin_cases i <;> rfl
    rw [← Subalgebra.val_apply, comp_aeval_apply, e]
  have hF : aeval ![y, z] F = 0 := Subtype.ext (by rw [aux_sym_1515]; exact hrel.1)
  have aux_sym_5181 : ∀ G : MvPolynomial (Fin 2) L, aeval ![y, z] G = 0 → F ∣ G := fun G hG =>
    ((hS.relation L a b y.1 z.1 ha hb hab hy hz).2.2.1 F G hrel (by rw [← aux_sym_1515, hG]; rfl))
  have hFa : F.coeff (Finsupp.single 1 a) ≠ 0 := by
    have h0 := hrel.2 (Finsupp.single 1 a)
    have hnot : Finsupp.single 1 a ∉ (F - X 1 ^ a + X 0 ^ b).support := fun hm => by
      have := h0 hm
      simp at this
    rw [MvPolynomial.mem_support_iff, not_not] at hnot
    have aux_sym_8036 : (Finsupp.single (0 : Fin 2) b) ≠ Finsupp.single 1 a := by
      intro h
      have := congrArg (fun f => f 0) h
      simp at this
      omega
    intro h
    simp [MvPolynomial.coeff_X_pow, h, aux_sym_8036] at hnot
  obtain ⟨h_step_54932, hrank⟩ := ((hS.aux_sym_9094 L g C.ring).2 C aux_sym_6589 rfl).2.2 a y hy ha
  have hfin := aux_lem_204 (L := L) y z
  have hft : Algebra.FiniteType L C.ring := by
    rw [← Subalgebra.fg_iff_finiteType, ((hS.aux_sym_9134 L g C aux_sym_6589).2.2.2.1)]
    exact ⟨(Finset.Iic (4 * g + 1)).image C.f, by simp⟩
  have : IsNoetherianRing C.ring := Algebra.FiniteType.isNoetherianRing L C.ring
  have h_step_18698 := poly_aeval_ne_zero_of_mvpoly_lem_5 y z F aux_sym_5181 hFa hrank
  have hyc : ∀ t : L, y ≠ algebraMap L C.ring t := by
    intro t h
    have h1 := congrArg (fun w : C.ring => w.1.coeff (-(a : ℤ))) h
    rw [hy.1] at h1
    change (1 : L) = (algebraMap L L⸨X⸩ t).coeff (-(a : ℤ)) at h1
    rw [laurent_alg_hom_eq_lem_28, HahnSeries.coeff_single_of_ne (by omega)] at h1
    exact one_ne_zero h1
  have aux_sym_2202 := fun J aux_sym_5952 => IdealRingHomNs4.ring_hom_alg_hom_le_of_ideal_lem (L := L) (A := C.ring) J aux_sym_5952
  refine ⟨MvpolyMatrixNs5.alg_hom_coeff_iff_of_mvpoly_lem y z F aux_sym_5181 hF hfin aux_sym_2202, fun χ => ?_⟩
  rw [DerivationMvpolyNs5.mvpoly_alg_hom_iff_lem_3 y z F aux_sym_5181 hF χ]
  exact ⟨MvpolyPolyNs85.ideal_ring_hom_le_of_poly_lem y z hyc h_step_18698 χ,
    MvpolySubmoduleNs3.alg_hom_aeval_ne_zero_of_ideal_lem y z hfin aux_sym_2202 χ⟩

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204
