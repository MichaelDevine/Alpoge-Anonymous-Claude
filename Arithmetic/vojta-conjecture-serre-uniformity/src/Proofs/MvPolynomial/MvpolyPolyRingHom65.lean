module
public import Proofs.MvPolynomial.MvpolyPolyCard2
import Proofs.MvPolynomial.MvpolyFinsetCoeffLe2

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs32
open MvPolynomial

open aux_sym_5167.aux_sym_10678.AuxNs6472 (mvpolyCoeffSumDef_18 sum_le_of_mvpoly_finset_lem_16 aux_lem_10125 le_of_mvpoly_lem_131 le_of_mvpoly_lem_84 prod_le_of_mvpoly_finset_lem_3)

namespace AuxNs675

theorem aux_sym_6714 {σ : Type} {e e' : ℕ} {P : MvPolynomial σ ℤ} (h : e ≤ e') (hP : aux_sym_388 e P) :
    aux_sym_388 e' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem aux_lem_8754 {σ : Type} {e e' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 e P) (hQ : aux_sym_388 e' Q) :
    aux_sym_388 (e + e') (P * Q) := by
  refine ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1), ?_⟩
  rw [pow_add]
  exact (le_of_mvpoly_lem_131 P Q).trans (Nat.mul_le_mul hP.2 hQ.2)

theorem aux_lem_9332 {σ : Type} {e : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 e P) (k : ℕ) :
    aux_sym_388 (k * e) (P ^ k) := by
  refine ⟨(totalDegree_pow P k).trans (Nat.mul_le_mul_left k hP.1), ?_⟩
  rw [mul_comm k e, pow_mul]
  exact (le_of_mvpoly_lem_84 P k).trans (Nat.pow_le_pow_left hP.2 k)

theorem prod_of_mvpoly_lem_2 {σ ι : Type} [Fintype ι] (f : ι → MvPolynomial σ ℤ) {e : ℕ} (hf : ∀ i, aux_sym_388 e (f i)) :
    aux_sym_388 (Fintype.card ι * e) (∏ i, f i) := by
  refine ⟨(totalDegree_finsetProd _ f).trans ?_, ?_⟩
  · calc ∑ i, (f i).totalDegree ≤ ∑ _i : ι, e := Finset.sum_le_sum fun i _ => (hf i).1
      _ = Fintype.card ι * e := by simp
  · refine (prod_le_of_mvpoly_finset_lem_3 Finset.univ f).trans ?_
    calc ∏ i, mvpolyCoeffSumDef_18 (f i) ≤ ∏ _i : ι, 2 ^ e := Finset.prod_le_prod fun i _ => (hf i).2
      _ = 2 ^ (Fintype.card ι * e) := by rw [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm]

theorem poly_coeff_eq_of_ring_hom_lem {R K : Type} [CommRing R] [CommRing K] (f : R →+* K) {W : Polynomial R}
    (hW : W.Monic) {g : ℕ} (hd : W.natDegree ≤ g) {t : K} (ht : W.eval₂ f t = 0) (k : ℕ) :
    t ^ k = ∑ j : Fin (g + 1), f ((Polynomial.X ^ k %ₘ W).coeff j) * t ^ (j : ℕ) := by
  have h : (Polynomial.X ^ k : Polynomial R).eval₂ f t = (Polynomial.X ^ k %ₘ W).eval₂ f t := by
    conv_lhs => rw [← Polynomial.modByMonic_add_div (Polynomial.X ^ k) W]
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, ht, zero_mul, add_zero]
  rw [Polynomial.eval₂_X_pow] at h
  rw [h, Polynomial.eval₂_eq_sum_range' f
    ((Polynomial.natDegree_modByMonic_le _ hW).trans_lt (Nat.lt_succ_of_le hd)) t]
  exact (Fin.sum_univ_eq_sum_range (fun j => f ((Polynomial.X ^ k %ₘ W).coeff j) * t ^ j) (g + 1)).symm

theorem aux_eq_lem_12383 (g : ℕ) : auxDef_10591 g = auxDef_333 g * auxDef_333 g := by
  unfold auxDef_10591 auxDef_333
  rw [← pow_add]
  congr 1
  ring

theorem aux_le_lem_1204 (g : ℕ) : g * g * g + g * g + 3 * g ≤ auxDef_333 g := by
  unfold auxDef_333
  have h : (4 * (g + 1)) ^ 3 = 64 * (g * g * g) + 192 * (g * g) + 192 * g + 64 := by ring
  calc g * g * g + g * g + 3 * g ≤ (4 * (g + 1)) ^ 3 := by rw [h]; linarith [Nat.zero_le (g * g * g), Nat.zero_le (g * g)]
    _ ≤ (4 * (g + 1)) ^ (4 * g + 4) := Nat.pow_le_pow_right (by omega) (by omega)

theorem aux_le_lem_10234 (g : ℕ) : (g + 1) ^ (4 * g) * 4 ≤ auxDef_333 g := by
  unfold auxDef_333
  calc (g + 1) ^ (4 * g) * 4 ≤ (4 * (g + 1)) ^ (4 * g) * (4 * (g + 1)) ^ 4 :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
          ((show 4 ≤ 4 * (g + 1) by omega).trans (Nat.le_self_pow (by norm_num) _))
    _ = (4 * (g + 1)) ^ (4 * g + 4) := by rw [← pow_add]

theorem aux_lem_18583 {n m g : ℕ} (hnm : n < m) (aux_sym_6613 : m ≤ g) :
    2 * (g + 1) ^ m * (g * (g * auxDef_333 g + (g * g + 1) * auxDef_333 g) + 1) ^ n <
      (auxDef_333 g + 1) ^ m := by
  have h4 := aux_le_lem_10234 g
  generalize auxDef_333 g = D at *
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hpos : 0 < (g + 1) ^ (4 * g) := by positivity
  have hD : 1 ≤ D := by linarith
  have hs : g * (g * D + (g * g + 1) * D) + 1 ≤ (g + 1) ^ 3 * D := by
    have e : (g + 1) ^ 3 * D = g * (g * D + (g * g + 1) * D) + D * (2 * g * g + 2 * g + 1) := by ring
    have h1 : 1 ≤ D * (2 * g * g + 2 * g + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    rw [e]; linarith
  have hlt : 2 * (g + 1) ^ (4 * k + 1) < D := by
    have h1 : (g + 1) ^ (4 * k + 1) ≤ (g + 1) ^ (4 * g) := Nat.pow_le_pow_right (by omega) (by omega)
    linarith
  calc 2 * (g + 1) ^ (k + 1) * (g * (g * D + (g * g + 1) * D) + 1) ^ n
      ≤ 2 * (g + 1) ^ (k + 1) * ((g + 1) ^ 3 * D) ^ k := by
        refine Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by omega) (by omega : n ≤ k)).trans ?_)
        exact Nat.pow_le_pow_left hs k
    _ = 2 * (g + 1) ^ (4 * k + 1) * D ^ k := by
        rw [mul_pow, ← pow_mul, show 4 * k + 1 = (k + 1) + 3 * k by ring, pow_add]; ring
    _ < D * D ^ k := Nat.mul_lt_mul_of_pos_right hlt (by positivity)
    _ = D ^ (k + 1) := by ring
    _ ≤ (D + 1) ^ (k + 1) := Nat.pow_le_pow_left (by omega) _

theorem aux_lem_491 {m g : ℕ} (aux_sym_6613 : m ≤ g) :
    (auxDef_333 g + 1) ^ m * ((auxDef_333 g + 1) ^ m *
      2 ^ (g * (g * auxDef_333 g + (g * g + 1) * auxDef_333 g))) ≤ 2 ^ auxDef_10591 g := by
  have hc := aux_le_lem_1204 g
  rw [aux_eq_lem_12383]
  generalize auxDef_333 g = D at *
  have h1 : (D + 1) ^ m ≤ 2 ^ (D * g) :=
    calc (D + 1) ^ m ≤ (2 ^ D) ^ m := Nat.pow_le_pow_left Nat.lt_two_pow_self m
      _ = 2 ^ (D * m) := by rw [← pow_mul]
      _ ≤ 2 ^ (D * g) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left D aux_sym_6613)
  have h2 : D * g + (D * g + g * (g * D + (g * g + 1) * D)) ≤ D * D := by
    have e : D * g + (D * g + g * (g * D + (g * g + 1) * D)) = D * (g * g * g + g * g + 3 * g) := by ring
    rw [e]
    exact Nat.mul_le_mul_left D hc
  calc (D + 1) ^ m * ((D + 1) ^ m * 2 ^ (g * (g * D + (g * g + 1) * D)))
      ≤ 2 ^ (D * g) * (2 ^ (D * g) * 2 ^ (g * (g * D + (g * g + 1) * D))) :=
        Nat.mul_le_mul h1 (Nat.mul_le_mul_right _ h1)
    _ = 2 ^ (D * g + (D * g + g * (g * D + (g * g + 1) * D))) := by rw [pow_add, pow_add]
    _ ≤ 2 ^ (D * D) := Nat.pow_le_pow_right (by norm_num) h2

def auxDef_5051 {σ κ : Type} [Fintype κ] (D g : ℕ) (a : κ → MvPolynomial σ ℤ)
    (W : κ → Polynomial (MvPolynomial σ ℤ)) (α : κ → Fin (D + 1)) (β : κ → Fin (g + 1)) : MvPolynomial σ ℤ :=
  ∏ l, a l ^ (D - α l) * (Polynomial.X ^ (α l : ℕ) %ₘ W l).coeff (β l)

def aux_sym_10904 {κ : Type} [Fintype κ] {D : ℕ} (α : κ → Fin (D + 1)) : κ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun l => (α l : ℕ)

theorem aux_lem_15850 {κ : Type} [Fintype κ] {D : ℕ} (α : κ → Fin (D + 1)) (l : κ) : aux_sym_10904 α l = α l :=
  Finsupp.equivFunOnFinite_symm_apply_apply _ _

theorem aux_injective_lem_124 {κ : Type} [Fintype κ] {D : ℕ} : Function.Injective (aux_sym_10904 (κ := κ) (D := D)) := by
  intro α β h
  funext l
  have := DFunLike.congr_fun h l
  rw [aux_lem_15850, aux_lem_15850] at this
  exact Fin.ext this

theorem prod_lem_83 {σ κ K : Type} [Fintype κ] [DecidableEq κ] [Field K] {D g : ℕ} (y : σ → K) (z : κ → K)
    (a : κ → MvPolynomial σ ℤ) (W : κ → Polynomial (MvPolynomial σ ℤ))
    (hW : ∀ l, (W l).Monic ∧ (W l).natDegree ≤ g)
    (hz : ∀ l, (W l).eval₂ (aeval y).toRingHom (aeval y (a l) * z l) = 0) (α : κ → Fin (D + 1)) :
    ∏ l, aeval y (a l) ^ D * z l ^ (α l : ℕ) =
      ∑ β : κ → Fin (g + 1), aeval y (auxDef_5051 D g a W α β) * ∏ l, (aeval y (a l) * z l) ^ (β l : ℕ) := by
  have hl : ∀ l, aeval y (a l) ^ D * z l ^ (α l : ℕ) = ∑ j : Fin (g + 1),
      aeval y (a l ^ (D - α l) * (Polynomial.X ^ (α l : ℕ) %ₘ W l).coeff j) * (aeval y (a l) * z l) ^ (j : ℕ) := by
    intro l
    have hα : (α l : ℕ) ≤ D := Nat.lt_succ_iff.mp (α l).isLt
    have hD : aeval y (a l) ^ D = aeval y (a l) ^ (D - α l) * aeval y (a l) ^ (α l : ℕ) := by
      rw [← pow_add, Nat.sub_add_cancel hα]
    rw [hD, mul_assoc, ← mul_pow, poly_coeff_eq_of_ring_hom_lem (aeval y).toRingHom (hW l).1 (hW l).2 (hz l) (α l),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, map_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    ring
  rw [Finset.prod_congr rfl fun l _ => hl l, Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.prod_mul_distrib, auxDef_5051, map_prod]

end AuxNs675

open AuxNs675 in
theorem aux_lem_4683 : AuxNs675 := by
  intro hMod h_step_15133 σ κ K _ _ _ g y z a W h_step_40712 h_step_21145 ha hW hz
  classical
  set D := auxDef_333 g
  set s := g * (g * D + (g * g + 1) * D)
  have hc : ∀ (α : κ → Fin (D + 1)) (β : κ → Fin (g + 1)), aux_sym_388 s (auxDef_5051 D g a W α β) := by
    intro α β
    have hf : ∀ l, aux_sym_388 (g * D + (g * g + 1) * D)
        (a l ^ (D - α l) * (Polynomial.X ^ (α l : ℕ) %ₘ W l).coeff (β l)) := by
      intro l
      have hα : (α l : ℕ) ≤ D := Nat.lt_succ_iff.mp (α l).isLt
      refine aux_lem_8754 (aux_sym_6714 ?_ (aux_lem_9332 (ha l).1 (D - α l)))
        (aux_sym_6714 ?_ (hMod σ (g * g) (α l) (W l) (hW l).1 (hW l).2.2 (β l)))
      · calc (D - α l) * g ≤ D * g := Nat.mul_le_mul_right g (Nat.sub_le _ _)
          _ = g * D := mul_comm _ _
      · exact Nat.mul_le_mul_left _ hα
    exact aux_sym_6714 (Nat.mul_le_mul_right _ h_step_21145) (prod_of_mvpoly_lem_2 _ hf)
  have hcard : 2 * Fintype.card (κ → Fin (g + 1)) * (s + 1) ^ Fintype.card σ < Fintype.card (κ → Fin (D + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    exact aux_lem_18583 h_step_40712 h_step_21145
  obtain ⟨ξ, h_step_12211, h_step_4151, hξ⟩ := h_step_15133 (κ → Fin (D + 1)) (κ → Fin (g + 1)) σ s (auxDef_5051 D g a W) hc hcard
  refine ⟨∑ α, monomial (aux_sym_10904 α) (ξ α), ?_, ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨α₀, hα₀⟩ := Function.ne_iff.mp h_step_12211
    intro h0
    have h_step_36023 : (∑ α, monomial (aux_sym_10904 α) (ξ α)).coeff (aux_sym_10904 α₀) = ξ α₀ := by
      rw [coeff_sum, Finset.sum_eq_single α₀]
      · simp
      · intro α _ aux_sym_8036
        rw [coeff_monomial]
        exact ite_eq_right_iff.mpr fun h => absurd (aux_injective_lem_124 h) aux_sym_8036
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [h0] at h_step_36023
    exact hα₀ (by simpa using h_step_36023.symm)
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun α _ => ?_)
    refine (totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    simp only [id_eq, aux_lem_15850]
    calc ∑ l, (α l : ℕ) ≤ ∑ _l : κ, D := Finset.sum_le_sum fun l _ => Nat.lt_succ_iff.mp (α l).isLt
      _ = Fintype.card κ * D := by simp
      _ ≤ D * D := Nat.mul_le_mul_right D (h_step_21145.trans
          (((by omega : g ≤ 3 * g).trans (Nat.le_add_left _ _)).trans (aux_le_lem_1204 g)))
      _ = auxDef_10591 g := (aux_eq_lem_12383 g).symm
  · show mvpolyCoeffSumDef_18 (∑ α, monomial (aux_sym_10904 α) (ξ α)) ≤ 2 ^ auxDef_10591 g
    calc mvpolyCoeffSumDef_18 (∑ α, monomial (aux_sym_10904 α) (ξ α)) ≤ ∑ α, mvpolyCoeffSumDef_18 (monomial (aux_sym_10904 α) (ξ α)) := sum_le_of_mvpoly_finset_lem_16 _ _
      _ = ∑ α, (ξ α).natAbs := by simp only [aux_lem_10125]
      _ ≤ ∑ _α : κ → Fin (D + 1), Fintype.card (κ → Fin (D + 1)) * 2 ^ s :=
          Finset.sum_le_sum fun α _ => h_step_4151 α
      _ = (D + 1) ^ Fintype.card κ * ((D + 1) ^ Fintype.card κ * 2 ^ s) := by
          simp [Fintype.card_fin]
      _ ≤ 2 ^ auxDef_10591 g := aux_lem_491 h_step_21145
  · have hP : (∏ l, aeval y (a l) ^ D) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => pow_ne_zero _ (ha l).2
    have key : (∏ l, aeval y (a l) ^ D) * aeval z (∑ α, monomial (aux_sym_10904 α) (ξ α)) = 0 := by
      calc (∏ l, aeval y (a l) ^ D) * aeval z (∑ α, monomial (aux_sym_10904 α) (ξ α))
          = ∑ α, (ξ α : K) * ∏ l, aeval y (a l) ^ D * z l ^ (α l : ℕ) := by
            rw [map_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Finset.prod_mul_distrib]
            simp only [aux_lem_15850, algebraMap_int_eq, eq_intCast]
            ring
        _ = ∑ α, (ξ α : K) * ∑ β : κ → Fin (g + 1),
              aeval y (auxDef_5051 D g a W α β) * ∏ l, (aeval y (a l) * z l) ^ (β l : ℕ) := by
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [prod_lem_83 y z a W (fun l => ⟨(hW l).1, (hW l).2.1⟩) hz α]
        _ = ∑ β : κ → Fin (g + 1), aeval y (∑ α, ξ α • auxDef_5051 D g a W α β) *
              ∏ l, (aeval y (a l) * z l) ^ (β l : ℕ) := by
            simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun β _ => ?_
            rw [map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [map_zsmul, zsmul_eq_mul]
            ring
        _ = 0 := by simp only [hξ, map_zero, zero_mul, Finset.sum_const_zero]
    exact (mul_eq_zero.mp key).resolve_left hP

end aux_sym_5167.V.aux_sym_7037.AuxNs32
