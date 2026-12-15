module
public import Proofs.PolynomialRings.LogCotangentSumEq32
public import Proofs.PolynomialRings.LogCotangentMvpolyPolyEqPart4

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
namespace PolynomialRingsNs564
open MvPolynomial Arithmetic2.V.EffectiveForm

variable {E ι : Type} [Field E] {r : ℕ}

abbrev ConvexMeasureStruct (r : ℕ) (ι : Type) : Type := (ℕ × (Fin r →₀ ℕ)) ⊕ (Fin r × ι)

def mvpolyPolyCoeffDef_34 (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) : ConvexMeasureStruct r ι → E :=
  Sum.elim (fun a => (P.coeff a.1).coeff a.2) fun a => ℓ a.1 a.2

def specialise (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) :
    MvPolynomial (ι ⊕ ConvexMeasureStruct r ι) ℤ →+* MvPolynomial ι E :=
  (map (aeval (mvpolyPolyCoeffDef_34 ℓ P)).toRingHom).comp (sumAlgEquiv ℤ ι (ConvexMeasureStruct r ι)).toRingEquiv.toRingHom

theorem polynomial_rings_eq_lem_2262 (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) (i : ι) :
    specialise ℓ P (X (.inl i)) = X i := by
  simp [specialise, sumAlgEquiv_X_inl]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1232 (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) (a : ConvexMeasureStruct r ι) :
    specialise ℓ P (X (.inr a)) = C (mvpolyPolyCoeffDef_34 ℓ P a) := by
  simp [specialise, sumAlgEquiv_X_inr]

variable [Fintype ι]

def mvpolyPolySumDef_76 (j : Fin r) : MvPolynomial (ι ⊕ ConvexMeasureStruct r ι) ℤ :=
  ∑ i, X (.inr (.inr (j, i))) * X (.inl i)

def mvpolyPolySumDef_38 (t : ι → ℕ) : MvPolynomial (ι ⊕ ConvexMeasureStruct r ι) ℤ :=
  ∑ i, (t i : MvPolynomial (ι ⊕ ConvexMeasureStruct r ι) ℤ) * X (.inl i)

def mvpolyPolyDef_1126 (P : Polynomial (MvPolynomial (Fin r) E)) (t : ι → ℕ) : MvPolynomial (ι ⊕ ConvexMeasureStruct r ι) ℤ :=
  ∑ k ∈ Finset.range (P.natDegree + 1), ∑ α ∈ (P.coeff k).support,
    X (.inr (.inl (k, α))) * (∏ j ∈ α.support, mvpolyPolySumDef_76 j ^ α j) * mvpolyPolySumDef_38 t ^ k

theorem supp_coeff_mem_of_mvpoly_poly_lem (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) (t : ι → ℕ) :
    mvpolyPolyAbsDef_2 ℓ P t = ∑ k ∈ Finset.range (P.natDegree + 1), ∑ α ∈ (P.coeff k).support,
      C ((P.coeff k).coeff α) * (∏ j ∈ α.support, sum_eq_lem_32 ℓ j ^ α j) * mvpolyPolySumDef_44 t ^ k := by
  rw [mvpolyPolyAbsDef_2, Polynomial.eval₂_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_def, eval₂_eq, Finset.sum_mul, algebraMap_eq]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_20 (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) (t : ι → ℕ) :
    specialise ℓ P (mvpolyPolyDef_1126 P t) = mvpolyPolyAbsDef_2 ℓ P t := by
  have hf : ∀ j, specialise ℓ P (mvpolyPolySumDef_76 j) = sum_eq_lem_32 ℓ j := fun j => by
    simp [mvpolyPolySumDef_76, sum_eq_lem_32, polynomial_rings_eq_lem_2262, polynomial_rings_eq_of_mvpoly_poly_lem_1232, mvpolyPolyCoeffDef_34]
  have hg : specialise ℓ P (mvpolyPolySumDef_38 t) = mvpolyPolySumDef_44 t := by
    simp [mvpolyPolySumDef_38, mvpolyPolySumDef_44, polynomial_rings_eq_lem_2262]
  rw [supp_coeff_mem_of_mvpoly_poly_lem]
  simp only [mvpolyPolyDef_1126, map_sum, map_mul, map_prod, map_pow, polynomial_rings_eq_of_mvpoly_poly_lem_1232, hf, hg]
  rfl

theorem coeff_eq_of_mvpoly_poly_lem_130 (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) (t : ι → ℕ) (β : ι →₀ ℕ) :
    (mvpolyPolyAbsDef_2 ℓ P t).coeff β =
      aeval (mvpolyPolyCoeffDef_34 ℓ P) ((sumAlgEquiv ℤ ι (ConvexMeasureStruct r ι) (mvpolyPolyDef_1126 P t)).coeff β) := by
  rw [← polynomial_rings_eq_of_mvpoly_poly_lem_20]
  exact coeff_map _ _ _

private theorem tot_deg_le_of_mvpoly_poly_lem_130 {q : MvPolynomial (Fin r) E} {α : Fin r →₀ ℕ} (hα : α ∈ q.support)
    (j : Fin r) : α j ≤ q.totalDegree := by
  refine le_trans ?_ (le_totalDegree hα)
  by_cases h : j ∈ α.support
  · exact Finset.single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _) h
  · rw [Finsupp.mem_support_iff, not_not] at h
    rw [h]
    exact Nat.zero_le _

private theorem card_supp_le_of_mvpoly_poly_lem_30 {q : MvPolynomial (Fin r) E} {m : ℕ} (hq : q.totalDegree ≤ m) :
    q.support.card ≤ (m + 1) ^ r := by
  have h := Finset.card_le_card_of_injOn (s := q.support) (t := (Finset.univ : Finset (Fin r → Fin (m + 1))))
    (fun α j => (⟨α j % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m + 1))) (fun _ _ => Finset.mem_univ _) ?_
  · simpa using h
  intro α hα α' hα' he
  ext j
  have h1 := (tot_deg_le_of_mvpoly_poly_lem_130 (Finset.mem_coe.1 hα) j).trans hq
  have h2 := (tot_deg_le_of_mvpoly_poly_lem_130 (Finset.mem_coe.1 hα') j).trans hq
  have := congrArg Fin.val (congrFun he j)
  dsimp only at this
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this

theorem polynomial_rings_prop_of_card_lem_14 {m : ℕ} (hι : Fintype.card ι ≤ m) (j : Fin r) :
    Bounded2 (m + 2) (mvpolyPolySumDef_76 (ι := ι) j) := by
  unfold mvpolyPolySumDef_76
  refine ArtinGaloisNs1558.witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ (PolynomialRingsNs330.card_sum_mem_of_mvpoly_poly_lem_10 Finset.univ _ fun i _ =>
    PolynomialRingsNs330.polynomial_rings_prop_of_mvpoly_poly_lem_300 (ArtinGaloisNs1558.mvpoly_poly_inj_le_lem_8 _) (ArtinGaloisNs1558.mvpoly_poly_inj_le_lem_8 _))
  rw [Finset.card_univ]
  omega

theorem polynomial_rings_prop_of_card_lem {m : ℕ} (hι : Fintype.card ι ≤ m) {t : ι → ℕ} (ht : ∀ i, t i ≤ m) :
    Bounded2 (2 * m + 1) (mvpolyPolySumDef_38 (r := r) t) := by
  unfold mvpolyPolySumDef_38
  refine ArtinGaloisNs1558.witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ (PolynomialRingsNs330.card_sum_mem_of_mvpoly_poly_lem_10 Finset.univ _ fun i _ =>
    PolynomialRingsNs330.polynomial_rings_prop_of_mvpoly_poly_lem_300 (g := m) ?_ (ArtinGaloisNs1558.mvpoly_poly_inj_le_lem_8 _))
  · rw [Finset.card_univ]
    omega
  · have h := ArtinGaloisNs1558.mvpoly_poly_tot_deg_le_lem_60 (σ := ι ⊕ ConvexMeasureStruct r ι) (g := m) (t i : ℤ)
      (by rw [Int.natAbs_natCast]; exact (ht i).trans (Nat.lt_two_pow_self).le)
    rwa [map_natCast] at h

private theorem matrix_linear_le_lem_2 (m : ℕ) :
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

theorem abelian_heights_prop_lem_444 {m : ℕ} {P : Polynomial (MvPolynomial (Fin r) E)} {t : ι → ℕ} (hr : r ≤ m)
    (hι : Fintype.card ι ≤ m) (ht : ∀ i, t i ≤ m) (h_eq_hyp_4996 : P.natDegree ≤ m) (hPc : ∀ k, (P.coeff k).totalDegree ≤ m) :
    Bounded2 ((m + 2) ^ (m + 4)) (mvpolyPolyDef_1126 P t) := by
  refine ArtinGaloisNs1558.witt_subspace_prop_of_mvpoly_poly_lem_190 (matrix_linear_le_lem_2 m) ?_
  unfold mvpolyPolyDef_1126
  have h_abs_hyp_36 : ∀ k ∈ Finset.range (P.natDegree + 1), ∀ α ∈ (P.coeff k).support,
      Bounded2 (1 + m * (m * (m + 2)) + m * (2 * m + 1))
        (X (.inr (.inl (k, α))) * (∏ j ∈ α.support, mvpolyPolySumDef_76 (ι := ι) j ^ α j) * mvpolyPolySumDef_38 t ^ k) := by
    intro k hk α hα
    have hk' : k ≤ m := by
      have := Finset.mem_range.1 hk
      omega
    have mvpoly_poly_tot_deg_le_lem_206 : Bounded2 (m * (m * (m + 2))) (∏ j ∈ α.support, mvpolyPolySumDef_76 (ι := ι) j ^ α j) := by
      refine ArtinGaloisNs1558.witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ (ArtinGaloisNs1558.prod_mem_of_mvpoly_poly_lem_12 α.support _ fun j _ =>
        ArtinGaloisNs1558.witt_subspace_prop_of_mvpoly_poly_lem_190 (Nat.mul_le_mul_right _ ((tot_deg_le_of_mvpoly_poly_lem_130 hα j).trans (hPc k)))
          (PolynomialRingsNs330.polynomial_rings_prop_of_mvpoly_poly_lem_318 (polynomial_rings_prop_of_card_lem_14 hι j) (α j)))
      refine Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans ?_)
      simpa using hr
    have h_step_hyp_31558 : Bounded2 (m * (2 * m + 1)) (mvpolyPolySumDef_38 (r := r) t ^ k) :=
      ArtinGaloisNs1558.witt_subspace_prop_of_mvpoly_poly_lem_190 (Nat.mul_le_mul_right _ hk') (PolynomialRingsNs330.polynomial_rings_prop_of_mvpoly_poly_lem_318 (polynomial_rings_prop_of_card_lem hι ht) k)
    exact PolynomialRingsNs330.polynomial_rings_prop_of_mvpoly_poly_lem_300 (PolynomialRingsNs330.polynomial_rings_prop_of_mvpoly_poly_lem_300 (ArtinGaloisNs1558.mvpoly_poly_inj_le_lem_8 _) mvpoly_poly_tot_deg_le_lem_206) h_step_hyp_31558
  have hinner : ∀ k ∈ Finset.range (P.natDegree + 1),
      Bounded2 (1 + m * (m * (m + 2)) + m * (2 * m + 1) + (m + 1) ^ m) (∑ α ∈ (P.coeff k).support,
        X (.inr (.inl (k, α))) * (∏ j ∈ α.support, mvpolyPolySumDef_76 (ι := ι) j ^ α j) * mvpolyPolySumDef_38 t ^ k) :=
    fun k hk => ArtinGaloisNs1558.witt_subspace_prop_of_mvpoly_poly_lem_190
      (Nat.add_le_add_left ((card_supp_le_of_mvpoly_poly_lem_30 (hPc k)).trans (Nat.pow_le_pow_right (Nat.succ_pos m) hr)) _)
      (PolynomialRingsNs330.card_sum_mem_of_mvpoly_poly_lem_10 _ _ (h_abs_hyp_36 k hk))
  refine ArtinGaloisNs1558.witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ (PolynomialRingsNs330.card_sum_mem_of_mvpoly_poly_lem_10 _ _ hinner)
  rw [Finset.card_range]
  omega

theorem tot_deg_le_lem_84 {m : ℕ} (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) (t : ι → ℕ)
    (h_eq_hyp_4996 : P.natDegree ≤ m) (hPc : ∀ k, (P.coeff k).totalDegree ≤ m) : (mvpolyPolyAbsDef_2 ℓ P t).totalDegree ≤ 2 * m := by
  have sumDef_264 : ∀ j, (sum_eq_lem_32 ℓ j).totalDegree ≤ 1 := fun j => totalDegree_finsetSum_le fun i _ =>
    (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
  have h_step_hyp_31558 : (mvpolyPolySumDef_44 (E := E) t).totalDegree ≤ 1 := totalDegree_finsetSum_le fun i _ =>
    (totalDegree_mul _ _).trans (by rw [← map_natCast (C (σ := ι)), totalDegree_C, totalDegree_X])
  rw [supp_coeff_mem_of_mvpoly_poly_lem]
  refine totalDegree_finsetSum_le fun k hk => totalDegree_finsetSum_le fun α hα => ?_
  have hk' : k ≤ m := by
    have := Finset.mem_range.1 hk
    omega
  have h1 : (C ((P.coeff k).coeff α) * ∏ j ∈ α.support, sum_eq_lem_32 ℓ j ^ α j).totalDegree ≤ m := by
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun j _ =>
      (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (α j) (sumDef_264 j))).trans ?_)
    exact (le_totalDegree hα).trans (hPc k)
  have h2 : (mvpolyPolySumDef_44 t ^ k).totalDegree ≤ m :=
    (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left k h_step_hyp_31558).trans (by omega))
  exact (totalDegree_mul _ _).trans (by omega)

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, h0, hb, hH⟩ := hx
  exact ⟨H, h0, ArtinGaloisNs1558.witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, hH⟩

theorem tot_deg_le_of_mvpoly_poly_lem_166 {G : ℕ → ℕ} (hG : PolynomialRingsNs10.WittSubspaceNs60 G) (B : ArtinGaloisNs758) {E ι : Type} [Field E]
    [Algebra E B.K] [Fintype ι] {r m : ℕ} (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) (t : ι → ℕ)
    (hr : r ≤ m) (hι : Fintype.card ι ≤ m) (ht : ∀ i, t i ≤ m) (h_eq_hyp_4996 : P.natDegree ≤ m)
    (hPc : ∀ k, (P.coeff k).totalDegree ≤ m) (hℓ : ∀ k i, AlgOfSize m B.y (algebraMap E B.K (ℓ k i)))
    (hPs : ∀ k α, AlgOfSize m B.y (algebraMap E B.K ((P.coeff k).coeff α))) :
    (mvpolyPolyAbsDef_2 ℓ P t).totalDegree ≤ 2 * m ∧
      ∀ β, AlgOfSize (G ((m + 2) ^ (m + 4))) B.y (algebraMap E B.K ((mvpolyPolyAbsDef_2 ℓ P t).coeff β)) := by
  refine ⟨tot_deg_le_lem_84 ℓ P t h_eq_hyp_4996 hPc, fun β => ?_⟩
  have ideal_iff_lem_88 : m ≤ (m + 2) ^ (m + 4) := le_trans (by omega) (matrix_linear_le_lem_2 m)
  have hw : ∀ v, AlgOfSize ((m + 2) ^ (m + 4)) B.y (algebraMap E B.K (mvpolyPolyCoeffDef_34 ℓ P v)) := by
    rintro (⟨k, α⟩ | ⟨j, i⟩)
    · exact artin_galois_prop_lem_3028 ideal_iff_lem_88 (hPs k α)
    · exact artin_galois_prop_lem_3028 ideal_iff_lem_88 (hℓ j i)
  refine (hG B _ (ConvexMeasureStruct r ι)).1 _ _ hw ⟨(sumAlgEquiv ℤ ι (ConvexMeasureStruct r ι) (mvpolyPolyDef_1126 P t)).coeff β, 1,
    ArtinGaloisNs1558.coeff_prop_of_mvpoly_poly_lem_66 (abelian_heights_prop_lem_444 hr hι ht h_eq_hyp_4996 hPc) β, ?_, by simp, ?_⟩
  · simpa using ArtinGaloisNs1558.mvpoly_poly_tot_deg_le_lem_60 (σ := ConvexMeasureStruct r ι) (g := (m + 2) ^ (m + 4)) 1 (by simp [Nat.one_le_two_pow])
  · rw [map_one, one_mul, coeff_eq_of_mvpoly_poly_lem_130, ← aeval_algebraMap_apply]
    rfl

end PolynomialRingsNs564
end Corollaries.LogCotangent
