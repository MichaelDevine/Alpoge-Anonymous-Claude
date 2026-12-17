module

public import Proofs.NumberField.NumberFieldDerivationMvpoly14
import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934.AuxNs228
open aux_sym_5167.V.aux_sym_7037

namespace AuxNs5400

theorem aux_sym_10705 {g g' : ℕ} (h : g ≤ g') {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, ⟨hd, hs⟩, he⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right two_pos h)⟩, he⟩

theorem aux_sym_6756 {E : AuxNs1828} {g g' : ℕ} (h : g ≤ g') {ι : Type} [Fintype ι] {w : ι → E.K} (hw : E.AuxStruct302 g w) :
    E.AuxStruct302 g' w :=
  ⟨hw.1.trans h, hw.2.1.trans h, fun l => aux_sym_10705 h (hw.2.2 l)⟩

theorem mvpoly_lem_247 {σ : Type} (j : σ) {i g : ℕ} (h : i ≤ g) :
    aux_sym_388 g (MvPolynomial.X j ^ i : MvPolynomial σ ℤ) := by
  classical
  rw [MvPolynomial.X_pow_eq_monomial]
  refine ⟨?_, ?_⟩
  · rw [MvPolynomial.totalDegree_monomial _ one_ne_zero]
    simpa using h
  · simp only [MvPolynomial.support_monomial, one_ne_zero, ↓reduceIte, Finset.sum_singleton,
      MvPolynomial.coeff_monomial, Int.natAbs_one]
    exact Nat.one_le_two_pow

theorem aux_sym_413 {σ : Type} (g : ℕ) : aux_sym_388 g (1 : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by simp, ?_⟩
  rw [← MvPolynomial.C_1]
  simp only [MvPolynomial.support_C, one_ne_zero, ↓reduceIte, Finset.sum_singleton, MvPolynomial.coeff_C,
    Int.natAbs_one]
  exact Nat.one_le_two_pow

theorem poly_le_lem_3 {G : ℕ → ℕ} (hL : AuxNs32.AuxNs263 G) (E : AuxNs1828) (g : ℕ) {γ : Type} [Fintype γ] {c : γ → E.K}
    {x : E.K} (hc : E.AuxStruct302 g c) (hx : aux_sym_9536 g E.y x) (halg : IsAlgebraic (gen c) x) :
    (minpoly (gen c) x).natDegree ≤ G g := by
  let z : Empty → E.K := fun e => e.elim
  have hz : E.AuxStruct302 g z := ⟨hc.1, by simp, fun l => l.elim⟩
  have hint : IsIntegral (Algebra.adjoin (gen c) (Set.range z)) x := halg.isIntegral.tower_top
  obtain ⟨W, h_step_16576, aux_sym_8921, -, hW⟩ := hL.2.2.2.2.2.2.2.2.2.2.1 E g γ Empty c z x hc hz hx hint
  let e : MvPolynomial Empty (gen c) →+* gen c := (MvPolynomial.isEmptyAlgEquiv (gen c) Empty).toRingHom
  have he : (algebraMap (gen c) E.K).comp e = (MvPolynomial.aeval z).toRingHom :=
    MvPolynomial.ringHom_ext (fun r => by simp [e]) (fun i => i.elim)
  have aux_sym_5102 : Polynomial.aeval x (W.map e) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, he]
    exact hW
  have h_step_38947 : (W.map e).Monic := h_step_16576.map e
  calc (minpoly (gen c) x).natDegree ≤ (W.map e).natDegree :=
        Polynomial.natDegree_le_of_dvd (minpoly.dvd _ x aux_sym_5102) h_step_38947.ne_zero
    _ = W.natDegree := h_step_16576.natDegree_map e
    _ ≤ G g := aux_sym_8921

theorem poly_coeff_eq_lem_27 {F K : Type} [Field F] [Field K] [Algebra F K] {x : K} (hx : IsIntegral F x) :
    ∑ i : Fin (minpoly F x).natDegree, (minpoly F x).coeff i • x ^ (i : ℕ) = -x ^ (minpoly F x).natDegree := by
  have h := minpoly.aeval F x
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, (minpoly.monic hx).coeff_natDegree, one_smul] at h
  rw [Fin.sum_univ_eq_sum_range (fun i => (minpoly F x).coeff i • x ^ i)]
  exact eq_neg_of_add_eq_zero_left h

end AuxNs5400

open AuxNs5400 in
theorem aux_lem_1378 : auxDef_3722 := by
  intro G G' h_step_35702 hL E g γ _ c x hc hx halg
  have hG : aux_sym_8606 G := h_step_35702.1
  have hint : IsIntegral (gen c) x := halg.isIntegral
  have hn : (minpoly (gen c) x).natDegree ≤ G g := poly_le_lem_3 hL E g hc hx halg
  have hsum := poly_coeff_eq_lem_27 hint
  set n := (minpoly (gen c) x).natDegree with h_step_51294
  have hg1 : g ≤ G g := (hG.aux_sym_117 g).le
  have hg2 : G g ≤ G (G g) := (hG.aux_sym_117 (G g)).le
  have h_step_10394 : G g ≤ G' g := h_step_35702.le (i := 1) le_rfl (by norm_num)
  refine ⟨hn.trans h_step_10394, ?_⟩
  have aux_sym_5406 : ∀ i ≤ n, aux_sym_9536 (G (G g)) E.y (x ^ i) := by
    intro i hi
    refine (hL.2.1 E (G g) (Fin 1)).1 ![x] (x ^ i) (fun l => ?_) ?_
    · fin_cases l
      exact aux_sym_10705 hg1 hx
    · refine ⟨MvPolynomial.X 0 ^ i, 1, mvpoly_lem_247 0 (hi.trans hn), aux_sym_413 _, by simp, by simp⟩
  have hmem : x ^ n ∈ Submodule.span (gen c) (Set.range fun i : Fin n => x ^ (i : ℕ)) := by
    refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun i => -(minpoly (gen c) x).coeff i, ?_⟩
    simp only [neg_smul, Finset.sum_neg_distrib, hsum, neg_neg]
  have hzf : E.AuxStruct302 (G (G g)) (fun i : Fin n => x ^ (i : ℕ)) :=
    ⟨hc.1.trans (hg1.trans hg2), by simpa using hn.trans hg2, fun l => aux_sym_5406 l l.2.le⟩
  obtain ⟨a, ha, hxa⟩ := hL.2.2.2.2.2.1 E (G (G g)) γ (Fin n) c (fun i : Fin n => x ^ (i : ℕ)) (x ^ n)
    (aux_sym_6756 (hg1.trans hg2) hc) hzf (aux_sym_5406 n le_rfl) hmem
  have hcoeff : ∀ i : Fin n, ((minpoly (gen c) x).coeff i : E.K) = -a i := by
    intro i
    have hb : ∑ j : Fin n, (⟨a j, (ha j).1⟩ : gen c) • x ^ (j : ℕ) = x ^ n := by
      rw [hxa]
      rfl
    have h0 := Fintype.linearIndependent_iff.1 (linearIndependent_pow (K := gen c) x)
      (fun j => (minpoly (gen c) x).coeff j + ⟨a j, (ha j).1⟩)
      (by rw [Finset.sum_congr rfl fun j _ => add_smul _ _ _, Finset.sum_add_distrib, hsum, hb, neg_add_cancel]) i
    have h1 := congrArg (fun t : gen c => (t : E.K)) h0
    simp only [IntermediateField.coe_add, IntermediateField.coe_zero] at h1
    exact eq_neg_of_add_eq_zero_left h1
  have h_step_37641 : ∀ f : E.K, aux_sym_9536 (G (G (G (G g)))) E.y f → aux_sym_9536 (G' g) E.y f :=
    fun f hf => aux_sym_10705 (h_step_35702.le (i := 4) le_rfl (by norm_num)) hf
  have hconst : ∀ m : ℤ, m.natAbs ≤ 1 → aux_sym_9536 (G' g) E.y (m : E.K) := fun m hm =>
    aux_sym_10705 (h_step_10394)
      ((hL.1 E g x x hx hx).2.2.2.2.2 m (hm.trans Nat.one_le_two_pow))
  intro k
  rcases lt_trichotomy k n with hk | rfl | hk
  · have := hcoeff ⟨k, hk⟩
    simp only at this
    rw [this]
    exact h_step_37641 _ ((hL.1 E _ _ _ (ha ⟨k, hk⟩).2 (ha ⟨k, hk⟩).2).2.2.1)
  · rw [(minpoly.monic hint).coeff_natDegree]
    simpa using hconst 1 le_rfl
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk]
    simpa using hconst 0 (by norm_num)

end aux_sym_5167.V.AuxNs1934.AuxNs228
