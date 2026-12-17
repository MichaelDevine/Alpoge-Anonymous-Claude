module
public import Proofs.Derivation.DerivationMvpolyFinsetEq2

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open Matrix Height aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_6479 MvPolynomial
open aux_sym_5167.aux_sym_10678.AuxNs6472 (aux_sym_270 mvpolyCoeffSumDef_18)
open aux_sym_5167.V.AuxNs1303.DerivationMvpolyNs44
open Fintype (card)

namespace AuxNs6041

section Norm
variable {σ : Type}

theorem le_of_mvpoly_lem_32 (P Q : MvPolynomial σ ℤ) : mvpolyCoeffSumDef_18 (P + Q) ≤ mvpolyCoeffSumDef_18 P + mvpolyCoeffSumDef_18 Q := by
  classical
  unfold mvpolyCoeffSumDef_18
  calc ∑ m ∈ (P + Q).support, ((P + Q).coeff m).natAbs
      ≤ ∑ m ∈ P.support ∪ Q.support, ((P + Q).coeff m).natAbs :=
        Finset.sum_le_sum_of_subset_of_nonneg support_add (fun _ _ _ => Nat.zero_le _)
    _ ≤ ∑ m ∈ P.support ∪ Q.support, ((P.coeff m).natAbs + (Q.coeff m).natAbs) :=
        Finset.sum_le_sum fun m _ => by
          rw [show (P + Q).coeff m = P.coeff m + Q.coeff m by simp]; exact Int.natAbs_add_le _ _
    _ = ∑ m ∈ P.support, (P.coeff m).natAbs + ∑ m ∈ Q.support, (Q.coeff m).natAbs := by
        rw [Finset.sum_add_distrib]
        congr 1
        · exact (Finset.sum_subset (s₁ := P.support) Finset.subset_union_left
            (fun m _ hm => by simp [MvPolynomial.notMem_support_iff.mp hm])).symm
        · exact (Finset.sum_subset (s₁ := Q.support) Finset.subset_union_right
            (fun m _ hm => by simp [MvPolynomial.notMem_support_iff.mp hm])).symm

theorem eq_of_mvpoly_lem_133 (P : MvPolynomial σ ℤ) : mvpolyCoeffSumDef_18 (-P) = mvpolyCoeffSumDef_18 P := by
  simp [mvpolyCoeffSumDef_18, support_neg]

theorem mvpoly_eq_lem_168 (i : σ) : mvpolyCoeffSumDef_18 (X i : MvPolynomial σ ℤ) = 1 := by
  classical
  simp [mvpolyCoeffSumDef_18, support_X, coeff_X]

theorem mvpoly_lem_297 (i j : σ) : mvpolyCoeffSumDef_18 (X i * X j : MvPolynomial σ ℤ) = 1 := by
  classical
  rw [MvPolynomial.X, MvPolynomial.X, monomial_mul_monomial, mul_one]
  simp [mvpolyCoeffSumDef_18, support_monomial, coeff_monomial]

theorem mvpoly_card_le_lem_6 {κ : Type} [Fintype κ] :
    mvpolyCoeffSumDef_18 (∑ i : κ, X i : MvPolynomial κ ℤ) ≤ card κ := by
  classical
  rw [Finset.card_univ.symm]
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simp [mvpolyCoeffSumDef_18]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    exact (le_of_mvpoly_lem_32 _ _).trans (by rw [mvpoly_eq_lem_168]; omega)

theorem aux_lem_2887 {X M a : ℕ} (hX : 2 ≤ X) (haM : a ≤ M) (P : MvPolynomial σ ℤ)
    (hd : P.totalDegree ≤ 2)
    (hn : mvpolyCoeffSumDef_18 P ≤ a + 2) : aux_sym_270 X (size M) P := by
  refine ⟨hd.trans (aux_le_lem_3984 M), hn.trans ?_⟩
  have h1 : M < 2 ^ M := Nat.lt_two_pow_self
  have h2 : 2 ^ M < 2 ^ 2 ^ M := Nat.lt_two_pow_self
  have h3 : size M < X ^ size M := Nat.lt_pow_self (by omega)
  unfold size at h3 ⊢
  omega
end Norm

section aux_sym_8954
variable {𝒢 : Germ ℚ} {a X M : ℕ}

theorem aux_lem_20275 {M' k k' : ℕ} (h : 𝒢.AuxNs1374 a X M k) (ha : a ≤ M')
    (hle : M' + aux_sym_4185 a k' ≤ M + aux_sym_4185 a k) :
    𝒢.AuxNs1374 a X M' k' := by
  obtain ⟨h1, -, h3, h4⟩ := h
  exact ⟨h1, ha, h3, fun H hH hS => h4 H hH ⟨hS.1.trans (aux_sym_7553 hle),
    hS.2.trans (Nat.pow_le_pow_right (by omega) (aux_sym_7553 hle))⟩⟩

variable (hR : derivationMvpolyLogDef)
include hR

theorem aux_lem_30819 (hs : 𝒢.s ≤ a) (haM : a ≤ M) (hX : 2 ≤ X) (ha : 1 ≤ a) {f g : 𝒢.K}
    (hf : 𝒢.aux_sym_8954 X M f) (hg : 𝒢.aux_sym_8954 X M g) : 𝒢.aux_sym_8954 X (M + aux_sym_4185 a 1) (f * g) := by
  have h := (hR ℚ 𝒢 a X M).2.2.2.1 (Fin 2) ![f, g] (MvPolynomial.X 0 * MvPolynomial.X 1) hs haM hX
    (by simp only [Fintype.card_fin]
        exact (Nat.pow_le_pow_right (by norm_num) ha).trans' (by norm_num))
    (fun l => by fin_cases l <;> simpa) (aux_lem_2887 hX haM _ ((totalDegree_mul _ _).trans (by simp))
      (by rw [mvpoly_lem_297]; omega))
  simpa using h

theorem aux_lem_24050 (hs : 𝒢.s ≤ a) (haM : a ≤ M) (hX : 2 ≤ X) (ha : 1 ≤ a) {f g : 𝒢.K}
    (hf : 𝒢.aux_sym_8954 X M f) (hg : 𝒢.aux_sym_8954 X M g) : 𝒢.aux_sym_8954 X (M + aux_sym_4185 a 1) (f - g) := by
  have h := (hR ℚ 𝒢 a X M).2.2.2.1 (Fin 2) ![f, g] (MvPolynomial.X 0 - MvPolynomial.X 1) hs haM hX
    (by simp only [Fintype.card_fin]
        exact (Nat.pow_le_pow_right (by norm_num) ha).trans' (by norm_num))
    (fun l => by fin_cases l <;> simpa) (aux_lem_2887 hX haM _ ((totalDegree_sub _ _).trans (by simp))
      (by rw [sub_eq_add_neg]
          refine (le_of_mvpoly_lem_32 _ _).trans ?_
          rw [eq_of_mvpoly_lem_133, mvpoly_eq_lem_168, mvpoly_eq_lem_168]
          omega))
  simpa using h

theorem sum_of_card_lem_6 (hs : 𝒢.s ≤ a) (haM : a ≤ M) (hX : 2 ≤ X) {κ : Type} [Fintype κ] (hκ : card κ ≤ a)
    {t : κ → 𝒢.K} (ht : ∀ i, 𝒢.aux_sym_8954 X M (t i)) : 𝒢.aux_sym_8954 X (M + aux_sym_4185 a 1) (∑ i, t i) := by
  have h := (hR ℚ 𝒢 a X M).2.2.2.1 κ t (∑ i, MvPolynomial.X i) hs haM hX
    (hκ.trans Nat.lt_two_pow_self.le) ht
    (aux_lem_2887 hX haM _ ((totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => by simp))
      (mvpoly_card_le_lem_6.trans (by omega)))
  simpa using h

theorem aux_lem_25744 {f : 𝒢.K} {d : Derivation ℚ 𝒢.K 𝒢.K} (hr : 𝒢.AuxNs1374 a X M 2) (hf : 𝒢.aux_sym_8954 X M f)
    (hd : ∀ i, 𝒢.aux_sym_8954 X M (d (𝒢.T i))) : 𝒢.aux_sym_8954 X (M + aux_sym_4185 a 2) (d f) :=
  (hR ℚ 𝒢 a X M).2.2.2.2.2.1 f d hr hf hd

theorem aux_lem_26386 {f : 𝒢.K} (hr : 𝒢.AuxNs1374 a X M 0) (hf : 𝒢.aux_sym_8954 X M f) : 𝒢.aux_sym_8954 X (M + 1) f⁻¹ :=
  ((hR ℚ 𝒢 a X M).2.2.2.2.1 f hr hf).2

theorem aux_lem_253 {f : 𝒢.K} (hr : 𝒢.AuxNs1374 a X M 0) (hf : 𝒢.aux_sym_8954 X M f) (h : f ≠ 0) :
    𝒢.z.val f ≠ 0 :=
  ((hR ℚ 𝒢 a X M).2.2.2.2.1 f hr hf).1 h

end aux_sym_8954


section Values
variable {𝒢 : Germ ℚ}

theorem aux_sym_6400 {y : 𝒢.K} (h : y ∈ 𝒢.z.A) : 𝒢.z.val y = 𝒢.z.φ ⟨y, h⟩ := by
  simp [AuxStruct13.val, h]

theorem aux_lem_530 {y y' : 𝒢.K} (h : y ∈ 𝒢.z.A) (h' : y' ∈ 𝒢.z.A) :
    𝒢.z.val (y + y') = 𝒢.z.val y + 𝒢.z.val y' := by
  rw [aux_sym_6400 h, aux_sym_6400 h', aux_sym_6400 (add_mem h h'), ← map_add]; rfl

theorem aux_lem_585 {y y' : 𝒢.K} (h : y ∈ 𝒢.z.A) (h' : y' ∈ 𝒢.z.A) :
    𝒢.z.val (y * y') = 𝒢.z.val y * 𝒢.z.val y' := by
  rw [aux_sym_6400 h, aux_sym_6400 h', aux_sym_6400 (mul_mem h h'), ← map_mul]; rfl

theorem aux_lem_432 {y y' : 𝒢.K} (h : y ∈ 𝒢.z.A) (h' : y' ∈ 𝒢.z.A) :
    𝒢.z.val (y - y') = 𝒢.z.val y - 𝒢.z.val y' := by
  rw [aux_sym_6400 h, aux_sym_6400 h', aux_sym_6400 (sub_mem h h'), ← map_sub]; rfl

theorem aux_sym_290 : 𝒢.z.val 0 = 0 := by
  rw [aux_sym_6400 (zero_mem _), ← map_zero 𝒢.z.φ]; rfl

theorem aux_lem_319 : 𝒢.z.val 1 = 1 := by
  rw [aux_sym_6400 (one_mem _), ← map_one 𝒢.z.φ]; rfl

theorem sum_lem_4 {β : Type} (s : Finset β) {t : β → 𝒢.K} (h : ∀ j, t j ∈ 𝒢.z.A) :
    (∑ j ∈ s, t j) ∈ 𝒢.z.A ∧ 𝒢.z.val (∑ j ∈ s, t j) = ∑ j ∈ s, 𝒢.z.val (t j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp [aux_sym_290]⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨add_mem (h i) ih.1, by rw [aux_lem_530 (h i) ih.1, ih.2]⟩

theorem aux_sym_63 {y : 𝒢.K} (h : y ∈ 𝒢.z.A) (h' : y⁻¹ ∈ 𝒢.z.A) : 𝒢.z.val y⁻¹ = (𝒢.z.val y)⁻¹ := by
  by_cases hy : y = 0
  · simp [hy, aux_sym_290]
  · refine (eq_inv_of_mul_eq_one_right ?_)
    rw [← aux_lem_585 h h', mul_inv_cancel₀ hy, aux_lem_319]

theorem aux_mem_lem_2017 {y : 𝒢.K} (h : y ∈ 𝒢.z.A) (aux_sym_6589 : 𝒢.z.val y ≠ 0) : y⁻¹ ∈ 𝒢.z.A :=
  𝒢.isLocal y h aux_sym_6589

theorem aux_eq_lem_544 (n : ℤ) : (n : 𝒢.K) ∈ 𝒢.z.A ∧ 𝒢.z.val (n : 𝒢.K) = n := by
  refine ⟨intCast_mem _ n, ?_⟩
  rw [aux_sym_6400 (intCast_mem _ n), show (⟨(n : 𝒢.K), intCast_mem _ n⟩ : 𝒢.z.A) = (n : 𝒢.z.A) from
    Subtype.ext (by simp), map_intCast]

theorem aux_eq_lem_12056 (q : ℚ) : (q : 𝒢.K) ∈ 𝒢.z.A ∧ 𝒢.z.val (q : 𝒢.K) = q := by
  obtain ⟨hn, h_step_48919⟩ := aux_eq_lem_544 (𝒢 := 𝒢) q.num
  obtain ⟨hd, h_step_37899⟩ := aux_eq_lem_544 (𝒢 := 𝒢) q.den
  have aux_sym_6653 : 𝒢.z.val ((q.den : ℤ) : 𝒢.K) ≠ 0 := by rw [h_step_37899]; exact_mod_cast q.den_ne_zero
  have hi := aux_mem_lem_2017 hd aux_sym_6653
  have hq : (q : 𝒢.K) = (q.num : 𝒢.K) * ((q.den : ℤ) : 𝒢.K)⁻¹ := by
    rw [Rat.cast_def, div_eq_mul_inv]; norm_cast
  rw [hq]
  refine ⟨mul_mem hn hi, ?_⟩
  rw [aux_lem_585 hn hi, aux_sym_63 hd hi, h_step_48919, h_step_37899]
  push_cast
  rw [← div_eq_mul_inv, Rat.num_div_den]

theorem aux_eq_lem_11178 (q : ℚ) {y : 𝒢.K} (h : y ∈ 𝒢.z.A) :
    (q : 𝒢.K) * y ∈ 𝒢.z.A ∧ 𝒢.z.val ((q : 𝒢.K) * y) = q * 𝒢.z.val y := by
  obtain ⟨hq, hqv⟩ := aux_eq_lem_12056 (𝒢 := 𝒢) q
  exact ⟨mul_mem hq h, by rw [aux_lem_585 hq h, hqv]⟩

theorem sum_eq_lem_791 {β : Type} [Fintype β] (e : β → ℚ) (v : β → Derivation ℚ 𝒢.K 𝒢.K) (y : 𝒢.K) :
    (∑ j, e j • v j) y = ∑ j, (e j : 𝒢.K) * v j y := by
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  simp [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, Rat.smul_def]

theorem aux_lem_6052 {β : Type} [Fintype β] (e : β → ℚ) (v : β → Derivation ℚ 𝒢.K 𝒢.K) {y : 𝒢.K}
    (h : ∀ j, v j y ∈ 𝒢.z.A) :
    (∑ j, e j • v j) y ∈ 𝒢.z.A ∧ 𝒢.z.val ((∑ j, e j • v j) y) = ∑ j, e j * 𝒢.z.val (v j y) := by
  rw [sum_eq_lem_791]
  obtain ⟨h1, h2⟩ := sum_lem_4 (𝒢 := 𝒢) Finset.univ fun j => (aux_eq_lem_11178 (e j) (h j)).1
  exact ⟨h1, by rw [h2]; exact Finset.sum_congr rfl fun j _ => (aux_eq_lem_11178 (e j) (h j)).2⟩

theorem det_eq_of_matrix_lem_29 {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n 𝒢.K)
    (h : ∀ i j, M i j ∈ 𝒢.z.A) :
    𝒢.z.val M.det = (M.map 𝒢.z.val).det := by
  let aux_sym_10643 : Matrix n n 𝒢.z.A := Matrix.of fun i j => ⟨M i j, h i j⟩
  have hM : M = 𝒢.z.A.subtype.mapMatrix aux_sym_10643 := by ext i j; rfl
  have aux_sym_6395 : M.det = 𝒢.z.A.subtype aux_sym_10643.det := by rw [hM, RingHom.map_det]
  have hmem : 𝒢.z.A.subtype aux_sym_10643.det ∈ 𝒢.z.A := aux_sym_10643.det.2
  rw [aux_sym_6395, aux_sym_6400 hmem, show (⟨𝒢.z.A.subtype aux_sym_10643.det, hmem⟩ : 𝒢.z.A) = aux_sym_10643.det from rfl,
    RingHom.map_det]
  congr 1
  ext i j
  simp [aux_sym_10643, aux_sym_6400 (h i j)]

end Values

section AuxNs5246
variable {K ι : Type} [Field K] [CharZero K] [Fintype ι]

def derivationLinearMapRingHomDef_9 (f g : ι → K) : Derivation ℚ K K →ₗ[K] K where
  toFun := aux_sym_6468 f g
  map_add' d e := by
    simp only [aux_sym_6468, Derivation.add_apply, add_div, mul_add, Finset.sum_add_distrib]
  map_smul' k d := by
    simp only [aux_sym_6468, Derivation.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem eq_of_derivation_lem_503 (q : ℚ) (d : Derivation ℚ K K) : q • d = (q : K) • d := by
  ext y; simp [Derivation.smul_apply, Rat.smul_def]

theorem eq_of_derivation_lem_490 (f g : ι → K) (q : ℚ) (d : Derivation ℚ K K) :
    aux_sym_6468 f g (q • d) = (q : K) * aux_sym_6468 f g d := by
  rw [eq_of_derivation_lem_503]; exact (derivationLinearMapRingHomDef_9 f g).map_smul _ _

theorem sum_eq_of_derivation_finset_lem_12 (f g : ι → K) {β : Type} (s : Finset β) (d : β → Derivation ℚ K K) :
    aux_sym_6468 f g (∑ j ∈ s, d j) = ∑ j ∈ s, aux_sym_6468 f g (d j) := map_sum (derivationLinearMapRingHomDef_9 f g) d s

theorem eq_of_derivation_lem_778 (f g : ι → K) (d : Derivation ℚ K K) : aux_sym_6468 f g (-d) = -aux_sym_6468 f g d :=
  map_neg (derivationLinearMapRingHomDef_9 f g) d

theorem eq_of_derivation_lem_672 (f g : ι → K) (c : K) (d : Derivation ℚ K K) :
    aux_sym_6468 f (fun i => g i / c) d = c⁻¹ * aux_sym_6468 f g d := by
  simp only [aux_sym_6468, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem eq_of_derivation_submodule_lem {κ' : Type} [Fintype κ'] (f g : ι → K) (f' g' : κ' → K) {β : Type}
    (b : β → Derivation ℚ K K) (h : ∀ x, aux_sym_6468 f g (b x) = aux_sym_6468 f' g' (b x))
    {d : Derivation ℚ K K} (hd : d ∈ Submodule.span K (Set.range b)) :
    aux_sym_6468 f g d = aux_sym_6468 f' g' d :=
  LinearMap.eqOn_span (f := derivationLinearMapRingHomDef_9 f g) (g := derivationLinearMapRingHomDef_9 f' g')
    (by rintro _ ⟨x, rfl⟩; exact h x) hd

end AuxNs5246

section h_step_25104
variable {𝒢 : Germ ℚ} {κ : Type} [Fintype κ]

theorem sum_eq_of_derivation_lem_13 (F G : κ → 𝒢.K) (d : Derivation ℚ 𝒢.K 𝒢.K) (hG : ∀ i, G i ∈ 𝒢.z.A)
    (hd : ∀ i, d (F i) ∈ 𝒢.z.A) (hF : ∀ i, F i ∈ 𝒢.z.A) (hF' : ∀ i, (F i)⁻¹ ∈ 𝒢.z.A) :
    𝒢.z.val (aux_sym_6468 F G d) = ∑ i, 𝒢.z.val (G i) * (𝒢.z.val (d (F i)) / 𝒢.z.val (F i)) := by
  have he : aux_sym_6468 F G d = ∑ i, G i * (d (F i) * (F i)⁻¹) := by simp [aux_sym_6468, div_eq_mul_inv]
  have hm : ∀ i, d (F i) * (F i)⁻¹ ∈ 𝒢.z.A := fun i => mul_mem (hd i) (hF' i)
  rw [he, (sum_lem_4 Finset.univ fun i => mul_mem (hG i) (hm i)).2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [aux_lem_585 (hG i) (hm i), aux_lem_585 (hd i) (hF' i), aux_sym_63 (hF i) (hF' i), div_eq_mul_inv]

theorem sum_mem_of_derivation_lem_2 (F G : κ → 𝒢.K) (v h : Derivation ℚ 𝒢.K 𝒢.K) (h_step_6200 : ∀ i, v (G i) ∈ 𝒢.z.A)
    (h_step_41708 : ∀ i, h (G i) ∈ 𝒢.z.A) (h_step_28090 : ∀ i, v (F i) ∈ 𝒢.z.A) (h_step_8524 : ∀ i, h (F i) ∈ 𝒢.z.A)
    (hF : ∀ i, F i ∈ 𝒢.z.A) (hF' : ∀ i, (F i)⁻¹ ∈ 𝒢.z.A) :
    derivationSumDef_16 F G v h ∈ 𝒢.z.A ∧ 𝒢.z.val (derivationSumDef_16 F G v h) =
      ∑ i, (𝒢.z.val (h (G i)) * (𝒢.z.val (v (F i)) / 𝒢.z.val (F i)) -
        𝒢.z.val (v (G i)) * (𝒢.z.val (h (F i)) / 𝒢.z.val (F i))) := by
  have he : derivationSumDef_16 F G v h =
      ∑ i, (h (G i) * (v (F i) * (F i)⁻¹) - v (G i) * (h (F i) * (F i)⁻¹)) := by
    simp [derivationSumDef_16, div_eq_mul_inv]
  have hm : ∀ i, h (G i) * (v (F i) * (F i)⁻¹) - v (G i) * (h (F i) * (F i)⁻¹) ∈ 𝒢.z.A := fun i =>
    sub_mem (mul_mem (h_step_41708 i) (mul_mem (h_step_28090 i) (hF' i))) (mul_mem (h_step_6200 i) (mul_mem (h_step_8524 i) (hF' i)))
  obtain ⟨h1, h2⟩ := sum_lem_4 Finset.univ hm
  rw [he]
  refine ⟨h1, h2.trans (Finset.sum_congr rfl fun i _ => ?_)⟩
  rw [aux_lem_432 (mul_mem (h_step_41708 i) (mul_mem (h_step_28090 i) (hF' i)))
      (mul_mem (h_step_6200 i) (mul_mem (h_step_8524 i) (hF' i))),
    aux_lem_585 (h_step_41708 i) (mul_mem (h_step_28090 i) (hF' i)), aux_lem_585 (h_step_6200 i) (mul_mem (h_step_8524 i) (hF' i)),
    aux_lem_585 (h_step_28090 i) (hF' i), aux_lem_585 (h_step_8524 i) (hF' i), aux_sym_63 (hF i) (hF' i), div_eq_mul_inv,
    div_eq_mul_inv]

variable {a X M : ℕ} (hR : derivationMvpolyLogDef)
include hR

theorem of_derivation_card_lem_4 (hs : 𝒢.s ≤ a) (haM : a ≤ M) (hX : 2 ≤ X) (ha : 1 ≤ a) (hκ : card κ ≤ a)
    (hr : 𝒢.AuxNs1374 a X M 2) {F G : κ → 𝒢.K} (hF : ∀ i, 𝒢.aux_sym_8954 X M (F i)) (hG : ∀ i, 𝒢.aux_sym_8954 X M (G i))
    {v : Derivation ℚ 𝒢.K 𝒢.K} (aux_sym_6589 : ∀ j, 𝒢.aux_sym_8954 X M (v (𝒢.T j))) :
    𝒢.aux_sym_8954 X (M + aux_sym_4185 a 2 + 4 * aux_sym_4185 a 1) (aux_sym_6468 F G v) := by
  have hr0 : 𝒢.AuxNs1374 a X M 0 :=
    aux_lem_20275 hr haM (by have := aux_le_lem_2441 a (show 0 ≤ 2 by omega); omega)
  have h1 : 1 ≤ aux_sym_4185 a 2 := aux_le_lem_9288 a 2
  have h_step_28090 : ∀ i, 𝒢.aux_sym_8954 X (M + aux_sym_4185 a 2) (v (F i)) := fun i => aux_lem_25744 hR hr (hF i) aux_sym_6589
  have hFi : ∀ i, 𝒢.aux_sym_8954 X (M + aux_sym_4185 a 2) (F i)⁻¹ := fun i =>
    aux_sym_8761 (by omega) le_rfl (by omega) (aux_lem_26386 hR hr0 (hF i))
  have ht : ∀ i, 𝒢.aux_sym_8954 X (M + aux_sym_4185 a 2 + aux_sym_4185 a 1 + aux_sym_4185 a 1) (G i * (v (F i) * (F i)⁻¹)) :=
    fun i =>
    aux_lem_30819 hR hs (by omega) hX ha (aux_sym_8761 (by omega) le_rfl (by omega) (hG i))
      (aux_lem_30819 hR hs (by omega) hX ha (h_step_28090 i) (hFi i))
  have hsum := sum_of_card_lem_6 hR hs (by omega) hX hκ ht
  have he : aux_sym_6468 F G v = ∑ i, G i * (v (F i) * (F i)⁻¹) := by simp [aux_sym_6468, div_eq_mul_inv]
  rw [he]
  exact aux_sym_8761 (by omega) le_rfl (by omega) hsum

theorem of_derivation_card_lem_5 (hs : 𝒢.s ≤ a) (haM : a ≤ M) (hX : 2 ≤ X) (ha : 1 ≤ a) (hκ : card κ ≤ a)
    (hr : 𝒢.AuxNs1374 a X M 2) {F G : κ → 𝒢.K} (hF : ∀ i, 𝒢.aux_sym_8954 X M (F i)) (hG : ∀ i, 𝒢.aux_sym_8954 X M (G i))
    {v h : Derivation ℚ 𝒢.K 𝒢.K} (aux_sym_6589 : ∀ j, 𝒢.aux_sym_8954 X M (v (𝒢.T j)))
    (hh : ∀ j, 𝒢.aux_sym_8954 X M (h (𝒢.T j))) :
    𝒢.aux_sym_8954 X (M + aux_sym_4185 a 2 + 4 * aux_sym_4185 a 1) (derivationSumDef_16 F G v h) := by
  have hr0 : 𝒢.AuxNs1374 a X M 0 :=
    aux_lem_20275 hr haM (by have := aux_le_lem_2441 a (show 0 ≤ 2 by omega); omega)
  have h1 : 1 ≤ aux_sym_4185 a 2 := aux_le_lem_9288 a 2
  have hFi : ∀ i, 𝒢.aux_sym_8954 X (M + aux_sym_4185 a 2) (F i)⁻¹ := fun i =>
    aux_sym_8761 (by omega) le_rfl (by omega) (aux_lem_26386 hR hr0 (hF i))
  have hq : ∀ (d e : Derivation ℚ 𝒢.K 𝒢.K), (∀ j, 𝒢.aux_sym_8954 X M (d (𝒢.T j))) →
      (∀ j, 𝒢.aux_sym_8954 X M (e (𝒢.T j))) →
      ∀ i, 𝒢.aux_sym_8954 X (M + aux_sym_4185 a 2 + aux_sym_4185 a 1 + aux_sym_4185 a 1) (d (G i) * (e (F i) * (F i)⁻¹)) :=
    fun d e hd he i => aux_lem_30819 hR hs (by omega) hX ha
      (aux_sym_8761 (by omega) le_rfl (by omega) (aux_lem_25744 hR hr (hG i) hd))
      (aux_lem_30819 hR hs (by omega) hX ha (aux_lem_25744 hR hr (hF i) he) (hFi i))
  have ht := fun i => aux_lem_24050 hR hs (by omega) hX ha (hq h v hh aux_sym_6589 i) (hq v h aux_sym_6589 hh i)
  have hsum := sum_of_card_lem_6 hR hs (by omega) hX hκ ht
  have he : derivationSumDef_16 F G v h =
      ∑ i, (h (G i) * (v (F i) * (F i)⁻¹) - v (G i) * (h (F i) * (F i)⁻¹)) := by
    simp [derivationSumDef_16, div_eq_mul_inv]
  rw [he]
  exact aux_sym_8761 (by omega) le_rfl (by omega) hsum

end h_step_25104

theorem eq_of_derivation_lem_415 {K : Type} [Field K] [CharZero K] (q : ℚ) (d e : Derivation ℚ K K) :
    ⁅q • d, e⁆ = q • ⁅d, e⁆ := by
  ext t
  simp only [Derivation.commutator_apply, Derivation.smul_apply, smul_sub,
    Derivation.map_smul_of_tower]

theorem eq_of_derivation_lem_578 {K : Type} [Field K] [CharZero K] (q : ℚ) (d e : Derivation ℚ K K) :
    ⁅d, q • e⁆ = q • ⁅d, e⁆ := by
  ext t
  simp only [Derivation.commutator_apply, Derivation.smul_apply, smul_sub,
    Derivation.map_smul_of_tower]

theorem sum_of_derivation_lem_5 {K κ : Type} [Field K] [CharZero K] [Fintype κ] {r c : ℕ} (f g : κ → K)
    (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ K K)
    (h_step_3470 : ∀ a x, aux_sym_6468 f g ⁅b (.inl (.inl a)), b (.inl x)⁆ = 0)
    (aux_sym_1945 h_step_17205 : Fin r → ℚ) (y y' : Fin c → ℚ) :
    aux_sym_6468 f g ⁅∑ x, Sum.elim aux_sym_1945 y x • b (.inl x), ∑ x, Sum.elim h_step_17205 y' x • b (.inl x)⁆ =
      ∑ i, ∑ j, (y i : K) * ((y' j : K) * aux_sym_6468 f g ⁅b (.inl (.inr i)), b (.inl (.inr j))⁆) := by
  have h_step_16857 : ∀ i a, aux_sym_6468 f g ⁅b (.inl (.inr i)), b (.inl (.inl a))⁆ = 0 := fun i a => by
    rw [← lie_skew, eq_of_derivation_lem_778, h_step_3470, neg_zero]
  have aux_sym_7472 : ∀ d : Derivation ℚ K K, aux_sym_6468 f g ⁅d, ∑ x, Sum.elim h_step_17205 y' x • b (.inl x)⁆ =
      ∑ x, ((Sum.elim h_step_17205 y' x : ℚ) : K) * aux_sym_6468 f g ⁅d, b (.inl x)⁆ := fun d => by
    rw [lie_sum, sum_eq_of_derivation_finset_lem_12]
    exact Finset.sum_congr rfl fun x _ => by rw [eq_of_derivation_lem_578, eq_of_derivation_lem_490]
  rw [sum_lie, sum_eq_of_derivation_finset_lem_12, Fintype.sum_sum_type]
  have h1 : ∀ a, aux_sym_6468 f g
      ⁅Sum.elim aux_sym_1945 y (.inl a) • b (.inl (.inl a)), ∑ x, Sum.elim h_step_17205 y' x • b (.inl x)⁆ = 0 := by
    intro a
    rw [eq_of_derivation_lem_415, eq_of_derivation_lem_490, aux_sym_7472, Finset.sum_eq_zero fun x _ => by rw [h_step_3470, mul_zero],
      mul_zero]
  rw [Finset.sum_eq_zero fun a _ => h1 a, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eq_of_derivation_lem_415, eq_of_derivation_lem_490, aux_sym_7472, Fintype.sum_sum_type,
    Finset.sum_eq_zero fun a _ => by rw [h_step_16857, mul_zero], zero_add, Finset.mul_sum]
  rfl

theorem aux_lem_25807 {ι κ β : Type} [Fintype κ] [Fintype β] [DecidableEq β] {x : ι → ℚ}
    {V : Matrix κ ι ℚ} {U : Matrix β ι ℚ} {G G' : ℝ} (h : AuxNs6593 x V U G) (hle : G' ≤ G) :
    AuxNs6593 x V U G' := by
  obtain ⟨o, h1, h2, h3⟩ := h
  exact ⟨o, h1, hle.trans h2, h3⟩

theorem eq_of_derivation_lem_575 {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K) (n : ℤ) (t : K) :
    D (n * t) = n * D t := by
  rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]

theorem aux_eq_lem_10739 {𝒢 : Germ ℚ} (n : ℤ) {y : 𝒢.K} (h : y ∈ 𝒢.z.A) :
    (n : 𝒢.K) * y ∈ 𝒢.z.A ∧ 𝒢.z.val ((n : 𝒢.K) * y) = n * 𝒢.z.val y := by
  have := aux_eq_lem_11178 (𝒢 := 𝒢) (n : ℚ) h
  push_cast at this
  exact this


end AuxNs6041
end aux_sym_5167.V.AuxNs1303
