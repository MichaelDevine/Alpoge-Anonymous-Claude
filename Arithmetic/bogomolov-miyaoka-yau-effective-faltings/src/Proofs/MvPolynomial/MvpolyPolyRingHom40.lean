module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom26
public import Proofs.MvPolynomial.MvpolyPolyAlgHom31

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
namespace AuxNs1790
open MvPolynomial aux_sym_5167.V.aux_sym_7037

variable {E ι : Type} [Field E] {r : ℕ}

abbrev auxDef_35 (r : ℕ) (ι : Type) : Type := (ℕ × (Fin r →₀ ℕ)) ⊕ (Fin r × ι)

def auxDef_8043 (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) : auxDef_35 r ι → E :=
  Sum.elim (fun a => (P.coeff a.1).coeff a.2) fun a => ℓ a.1 a.2

def aux_sym_9076 (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) :
    MvPolynomial (ι ⊕ auxDef_35 r ι) ℤ →+* MvPolynomial ι E :=
  (map (aeval (auxDef_8043 ℓ P)).toRingHom).comp (sumAlgEquiv ℤ ι (auxDef_35 r ι)).toRingEquiv.toRingHom

theorem aux_eq_lem_5193 (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) (i : ι) :
    aux_sym_9076 ℓ P (X (.inl i)) = X i := by
  simp [aux_sym_9076, sumAlgEquiv_X_inl]

theorem eq_of_mvpoly_poly_lem_53 (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) (a : auxDef_35 r ι) :
    aux_sym_9076 ℓ P (X (.inr a)) = C (auxDef_8043 ℓ P a) := by
  simp [aux_sym_9076, sumAlgEquiv_X_inr]

variable [Fintype ι]

def mvpolySumDef_38 (j : Fin r) : MvPolynomial (ι ⊕ auxDef_35 r ι) ℤ :=
  ∑ i, X (.inr (.inr (j, i))) * X (.inl i)

def mvpolySumDef_23 (t : ι → ℕ) : MvPolynomial (ι ⊕ auxDef_35 r ι) ℤ :=
  ∑ i, (t i : MvPolynomial (ι ⊕ auxDef_35 r ι) ℤ) * X (.inl i)

def mvpolySumDef_41 (P : Polynomial (MvPolynomial (Fin r) E)) (t : ι → ℕ) : MvPolynomial (ι ⊕ auxDef_35 r ι) ℤ :=
  ∑ k ∈ Finset.range (P.natDegree + 1), ∑ α ∈ (P.coeff k).support,
    X (.inr (.inl (k, α))) * (∏ j ∈ α.support, mvpolySumDef_38 j ^ α j) * mvpolySumDef_23 t ^ k

theorem poly_finset_eq_of_mvpoly_lem (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) (t : ι → ℕ) :
    aux_sym_282 ℓ P t = ∑ k ∈ Finset.range (P.natDegree + 1), ∑ α ∈ (P.coeff k).support,
      C ((P.coeff k).coeff α) * (∏ j ∈ α.support, aux_sym_198 ℓ j ^ α j) * mvpolySumDef_26 t ^ k := by
  rw [aux_sym_282, Polynomial.eval₂_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_def, eval₂_eq, Finset.sum_mul, algebraMap_eq]

theorem eq_of_mvpoly_poly_lem_2 (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) (t : ι → ℕ) :
    aux_sym_9076 ℓ P (mvpolySumDef_41 P t) = aux_sym_282 ℓ P t := by
  have hf : ∀ j, aux_sym_9076 ℓ P (mvpolySumDef_38 j) = aux_sym_198 ℓ j := fun j => by
    simp [mvpolySumDef_38, aux_sym_198, aux_eq_lem_5193, eq_of_mvpoly_poly_lem_53, auxDef_8043]
  have hg : aux_sym_9076 ℓ P (mvpolySumDef_23 t) = mvpolySumDef_26 t := by
    simp [mvpolySumDef_23, mvpolySumDef_26, aux_eq_lem_5193]
  rw [poly_finset_eq_of_mvpoly_lem]
  simp only [mvpolySumDef_41, map_sum, map_mul, map_prod, map_pow, eq_of_mvpoly_poly_lem_53, hf, hg]
  rfl

theorem coeff_aeval_of_mvpoly_lem_4 (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) (t : ι → ℕ) (β : ι →₀ ℕ) :
    (aux_sym_282 ℓ P t).coeff β =
      aeval (auxDef_8043 ℓ P) ((sumAlgEquiv ℤ ι (auxDef_35 r ι) (mvpolySumDef_41 P t)).coeff β) := by
  rw [← eq_of_mvpoly_poly_lem_2]
  exact coeff_map _ _ _

private theorem mvpoly_le_lem_126 {q : MvPolynomial (Fin r) E} {α : Fin r →₀ ℕ} (hα : α ∈ q.support)
    (j : Fin r) : α j ≤ q.totalDegree := by
  refine le_trans ?_ (le_totalDegree hα)
  by_cases h : j ∈ α.support
  · exact Finset.single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _) h
  · rw [Finsupp.mem_support_iff, not_not] at h
    rw [h]
    exact Nat.zero_le _

private theorem aux_le_lem_8643 {q : MvPolynomial (Fin r) E} {m : ℕ} (hq : q.totalDegree ≤ m) :
    q.support.card ≤ (m + 1) ^ r := by
  have h := Finset.card_le_card_of_injOn (s := q.support) (t := (Finset.univ : Finset (Fin r → Fin (m + 1))))
    (fun α j => (⟨α j % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m + 1))) (fun _ _ => Finset.mem_univ _) ?_
  · simpa using h
  intro α hα α' hα' he
  ext j
  have h1 := (mvpoly_le_lem_126 (Finset.mem_coe.1 hα) j).trans hq
  have h2 := (mvpoly_le_lem_126 (Finset.mem_coe.1 hα') j).trans hq
  have := congrArg Fin.val (congrFun he j)
  dsimp only at this
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this

theorem of_card_lem_41 {m : ℕ} (hι : Fintype.card ι ≤ m) (j : Fin r) :
    aux_sym_388 (m + 2) (mvpolySumDef_38 (ι := ι) j) := by
  unfold mvpolySumDef_38
  refine AuxNs3511.aux_sym_6714 ?_ (AuxNs1070.sum_of_mvpoly_lem_2 Finset.univ _ fun i _ =>
    AuxNs1070.aux_lem_8754 (AuxNs3511.mvpoly_lem_226 _) (AuxNs3511.mvpoly_lem_226 _))
  rw [Finset.card_univ]
  omega

theorem of_card_lem_2 {m : ℕ} (hι : Fintype.card ι ≤ m) {t : ι → ℕ} (ht : ∀ i, t i ≤ m) :
    aux_sym_388 (2 * m + 1) (mvpolySumDef_23 (r := r) t) := by
  unfold mvpolySumDef_23
  refine AuxNs3511.aux_sym_6714 ?_ (AuxNs1070.sum_of_mvpoly_lem_2 Finset.univ _ fun i _ =>
    AuxNs1070.aux_lem_8754 (g := m) ?_ (AuxNs3511.mvpoly_lem_226 _))
  · rw [Finset.card_univ]
    omega
  · have h := AuxNs3511.mvpoly_lem_66 (σ := ι ⊕ auxDef_35 r ι) (g := m) (t i : ℤ)
      (by rw [Int.natAbs_natCast]; exact (ht i).trans (Nat.lt_two_pow_self).le)
    rwa [map_natCast] at h

private theorem aux_lem_23 (m : ℕ) :
    1 + m * (m * (m + 2)) + m * (2 * m + 1) + (m + 1) ^ m + (m + 1) ≤ (m + 2) ^ (m + 4) := by
  have h1 : (m + 1) ^ m ≤ (m + 2) ^ m := Nat.pow_le_pow_left (by omega) m
  obtain ⟨a, ha⟩ : ∃ a, (m + 2) ^ m = a + 1 := ⟨(m + 2) ^ m - 1, by have := Nat.one_le_pow m (m + 2) (by omega); omega⟩
  have hX : 1 ≤ (m + 2) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have h4 : a ≤ a * (m + 2) ^ 4 := Nat.le_mul_of_pos_right a hX
  have h5 : 1 + m * (m * (m + 2)) + m * (2 * m + 1) + (m + 1) ≤ (m + 2) ^ 4 := by
    nlinarith [Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 2)]
  rw [pow_add, ha]
  rw [ha] at h1
  nlinarith

theorem aux_lem_20180 {m : ℕ} {P : Polynomial (MvPolynomial (Fin r) E)} {t : ι → ℕ} (hr : r ≤ m)
    (hι : Fintype.card ι ≤ m) (ht : ∀ i, t i ≤ m) (h_step_28935 : P.natDegree ≤ m) (hPc : ∀ k, (P.coeff k).totalDegree ≤ m) :
    aux_sym_388 ((m + 2) ^ (m + 4)) (mvpolySumDef_41 P t) := by
  refine AuxNs3511.aux_sym_6714 (aux_lem_23 m) ?_
  unfold mvpolySumDef_41
  have h_step_12338 : ∀ k ∈ Finset.range (P.natDegree + 1), ∀ α ∈ (P.coeff k).support,
      aux_sym_388 (1 + m * (m * (m + 2)) + m * (2 * m + 1))
        (X (.inr (.inl (k, α))) * (∏ j ∈ α.support, mvpolySumDef_38 (ι := ι) j ^ α j) * mvpolySumDef_23 t ^ k) := by
    intro k hk α hα
    have hk' : k ≤ m := by
      have := Finset.mem_range.1 hk
      omega
    have aux_sym_8200 : aux_sym_388 (m * (m * (m + 2))) (∏ j ∈ α.support, mvpolySumDef_38 (ι := ι) j ^ α j) := by
      refine AuxNs3511.aux_sym_6714 ?_ (AuxNs3511.prod_of_mvpoly_lem_2 α.support _ fun j _ =>
        AuxNs3511.aux_sym_6714 (Nat.mul_le_mul_right _ ((mvpoly_le_lem_126 hα j).trans (hPc k)))
          (AuxNs1070.aux_lem_9332 (of_card_lem_41 hι j) (α j)))
      refine Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans ?_)
      simpa using hr
    have h_step_27836 : aux_sym_388 (m * (2 * m + 1)) (mvpolySumDef_23 (r := r) t ^ k) :=
      AuxNs3511.aux_sym_6714 (Nat.mul_le_mul_right _ hk') (AuxNs1070.aux_lem_9332 (of_card_lem_2 hι ht) k)
    exact AuxNs1070.aux_lem_8754 (AuxNs1070.aux_lem_8754 (AuxNs3511.mvpoly_lem_226 _) aux_sym_8200) h_step_27836
  have hinner : ∀ k ∈ Finset.range (P.natDegree + 1),
      aux_sym_388 (1 + m * (m * (m + 2)) + m * (2 * m + 1) + (m + 1) ^ m) (∑ α ∈ (P.coeff k).support,
        X (.inr (.inl (k, α))) * (∏ j ∈ α.support, mvpolySumDef_38 (ι := ι) j ^ α j) * mvpolySumDef_23 t ^ k) :=
    fun k hk => AuxNs3511.aux_sym_6714
      (Nat.add_le_add_left ((aux_le_lem_8643 (hPc k)).trans (Nat.pow_le_pow_right (Nat.succ_pos m) hr)) _)
      (AuxNs1070.sum_of_mvpoly_lem_2 _ _ (h_step_12338 k hk))
  refine AuxNs3511.aux_sym_6714 ?_ (AuxNs1070.sum_of_mvpoly_lem_2 _ _ hinner)
  rw [Finset.card_range]
  omega

theorem mvpoly_le_lem_185 {m : ℕ} (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) (t : ι → ℕ)
    (h_step_28935 : P.natDegree ≤ m) (hPc : ∀ k, (P.coeff k).totalDegree ≤ m) : (aux_sym_282 ℓ P t).totalDegree ≤ 2 * m := by
  have aux_sym_4336 : ∀ j, (aux_sym_198 ℓ j).totalDegree ≤ 1 := fun j => totalDegree_finsetSum_le fun i _ =>
    (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
  have h_step_27836 : (mvpolySumDef_26 (E := E) t).totalDegree ≤ 1 := totalDegree_finsetSum_le fun i _ =>
    (totalDegree_mul _ _).trans (by rw [← map_natCast (C (σ := ι)), totalDegree_C, totalDegree_X])
  rw [poly_finset_eq_of_mvpoly_lem]
  refine totalDegree_finsetSum_le fun k hk => totalDegree_finsetSum_le fun α hα => ?_
  have hk' : k ≤ m := by
    have := Finset.mem_range.1 hk
    omega
  have h1 : (C ((P.coeff k).coeff α) * ∏ j ∈ α.support, aux_sym_198 ℓ j ^ α j).totalDegree ≤ m := by
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun j _ =>
      (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (α j) (aux_sym_4336 j))).trans ?_)
    exact (le_totalDegree hα).trans (hPc k)
  have h2 : (mvpolySumDef_26 t ^ k).totalDegree ≤ m :=
    (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left k h_step_27836).trans (by omega))
  exact (totalDegree_mul _ _).trans (by omega)

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, h0, hb, hH⟩ := hx
  exact ⟨H, h0, AuxNs3511.aux_sym_6714 h hb, hH⟩

theorem mvpoly_alg_hom_le_of_poly_lem_2 {G : ℕ → ℕ} (hG : AuxNs32.aux_sym_309 G) (B : AuxNs1828) {E ι : Type} [Field E]
    [Algebra E B.K] [Fintype ι] {r m : ℕ} (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) (t : ι → ℕ)
    (hr : r ≤ m) (hι : Fintype.card ι ≤ m) (ht : ∀ i, t i ≤ m) (h_step_28935 : P.natDegree ≤ m)
    (hPc : ∀ k, (P.coeff k).totalDegree ≤ m) (hℓ : ∀ k i, aux_sym_9536 m B.y (algebraMap E B.K (ℓ k i)))
    (hPs : ∀ k α, aux_sym_9536 m B.y (algebraMap E B.K ((P.coeff k).coeff α))) :
    (aux_sym_282 ℓ P t).totalDegree ≤ 2 * m ∧
      ∀ β, aux_sym_9536 (G ((m + 2) ^ (m + 4))) B.y (algebraMap E B.K ((aux_sym_282 ℓ P t).coeff β)) := by
  refine ⟨mvpoly_le_lem_185 ℓ P t h_step_28935 hPc, fun β => ?_⟩
  have aux_sym_6613 : m ≤ (m + 2) ^ (m + 4) := le_trans (by omega) (aux_lem_23 m)
  have hw : ∀ v, aux_sym_9536 ((m + 2) ^ (m + 4)) B.y (algebraMap E B.K (auxDef_8043 ℓ P v)) := by
    rintro (⟨k, α⟩ | ⟨j, i⟩)
    · exact aux_sym_10705 aux_sym_6613 (hPs k α)
    · exact aux_sym_10705 aux_sym_6613 (hℓ j i)
  refine (hG B _ (auxDef_35 r ι)).1 _ _ hw ⟨(sumAlgEquiv ℤ ι (auxDef_35 r ι) (mvpolySumDef_41 P t)).coeff β, 1,
    AuxNs3511.coeff_of_mvpoly_lem_27 (aux_lem_20180 hr hι ht h_step_28935 hPc) β, ?_, by simp, ?_⟩
  · simpa using AuxNs3511.mvpoly_lem_66 (σ := auxDef_35 r ι) (g := (m + 2) ^ (m + 4)) 1 (by simp [Nat.one_le_two_pow])
  · rw [map_one, one_mul, coeff_aeval_of_mvpoly_lem_4, ← aeval_algebraMap_apply]
    rfl

end AuxNs1790
end AuxNs3019.AuxNs3294
