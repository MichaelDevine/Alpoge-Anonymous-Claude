import Proofs.PolynomialRings.PolynomialRingsNs1732PolynomialRingsStruct146
import Proofs.PolynomialRings.ArtinGaloisNs2960PolynomialRingsLePart3

noncomputable section
namespace Arithmetic2.RelativeForm.PolynomialRingsNs1732
open MvPolynomial Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1322 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) (P : MvPolynomial σ ℤ) :
    mvpolyPolySuppDef_48 (rename f P) = mvpolyPolySuppDef_48 P := by
  classical
  unfold mvpolyPolySuppDef_48
  rw [support_rename_of_injective hf, Finset.sum_image fun m _ m' _ h => Finsupp.mapDomain_injective hf h]
  simp [coeff_rename_mapDomain f hf]

theorem mvpoly_poly_card_le_lem_22 {σ : Type} (P Q : MvPolynomial σ ℤ) : mvpolyPolySuppDef_48 (P - Q) ≤ mvpolyPolySuppDef_48 P + mvpolyPolySuppDef_48 Q := by
  rw [sub_eq_add_neg]
  exact (mvpoly_poly_supp_le_lem_46 _ _).trans (by rw [mvpoly_poly_supp_le_lem_90])

theorem mvpoly_poly_prop_lem_158 {σ : Type} (n : σ) : ConvexMeasurePermNs 2 1 (X n : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X n).le, ?_⟩
  rw [X, mvpoly_poly_supp_eq_zero_lem_6]
  norm_num

theorem mvpoly_poly_tot_deg_le_lem_102 {σ : Type} (n : σ) {t : ℤ} (ht : t.natAbs ≤ 1) : ConvexMeasurePermNs 2 1 (X n - C t : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le (totalDegree_X n).le (by rw [totalDegree_C]; omega)),
    (mvpoly_poly_card_le_lem_22 _ _).trans ?_⟩
  rw [X, C_apply, mvpoly_poly_supp_eq_zero_lem_6, mvpoly_poly_supp_eq_zero_lem_6]
  norm_num
  omega

theorem combinatorics_graph_prop_of_mvpoly_poly_lem_82 {σ τ : Type} {b : ℕ} (Φ : σ → MvPolynomial τ ℤ) (hΦ : ∀ m, ConvexMeasurePermNs 2 1 (Φ m))
    {P : MvPolynomial σ ℤ} (hP : Bounded2 b P) :
    (aeval Φ P).totalDegree ≤ b ∧ mvpolyPolySuppDef_48 (aeval Φ P) ≤ 2 ^ b * 2 ^ b := by
  have hm : ∀ m ∈ P.support, 1 * (m.sum fun _ e => e) ≤ b := fun m hm => by
    rw [one_mul]
    exact (le_totalDegree hm).trans hP.1
  rw [P.as_sum, map_sum]
  constructor
  · exact (totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun m hm' => (tot_deg_le_of_mvpoly_poly_lem_138 Φ hΦ m _).1.trans (hm m hm'))
  · refine (sum_le_of_mvpoly_poly_lem_54 _ _).trans ?_
    calc ∑ m ∈ P.support, mvpolyPolySuppDef_48 (aeval Φ (monomial m (P.coeff m)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * 2 ^ b := Finset.sum_le_sum fun m hm' =>
          (tot_deg_le_of_mvpoly_poly_lem_138 Φ hΦ m _).2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (hm m hm')))
      _ = (∑ m ∈ P.support, (P.coeff m).natAbs) * 2 ^ b := by rw [Finset.sum_mul]
      _ ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul_right _ hP.2

variable {k : Type} [Field k] {d N : ℕ} (𝓛 : PolynomialRingsNs116 (Fin d) 0) (a : Fin d → k) (ξ : Fin N → MvPolynomial (Fin d) ℤ)

theorem polynomial_rings_mem_lem_218 (l : Fin d) : ConvexMeasurePermNs 2 1 (artinGaloisDef_50 𝓛 a ξ l) := by
  by_cases h : l ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    rw [polynomial_rings_eq_lem_614]
    exact mvpoly_poly_prop_lem_158 _
  · rw [mvpoly_poly_eq_lem_1262 𝓛 a ξ ⟨l, h⟩, mvpolyPolyDef_260]
    exact mvpoly_poly_tot_deg_le_lem_102 _ (mvpoly_poly_le_lem_290 a l)

theorem mvpoly_poly_eq_lem_1146 (m : 𝓛.γ ⊕ Fin d) :
    ConvexMeasurePermNs 2 1 (Sum.elim (fun g => X (.inl g)) (fun l => rename .inr (artinGaloisDef_50 𝓛 a ξ l)) m :
      MvPolynomial (𝓛.γ ⊕ ConvexMeasureNs240 𝓛 a ξ) ℤ) := by
  rcases m with g | l
  · exact mvpoly_poly_prop_lem_158 _
  · have h := polynomial_rings_mem_lem_218 𝓛 a ξ l
    exact ⟨(totalDegree_rename_le _ _).trans h.1, by rw [Sum.elim_inr, polynomial_rings_eq_of_mvpoly_poly_lem_1322 Sum.inr_injective]; exact h.2⟩

theorem tot_deg_le_of_mvpoly_poly_lem_368 {b : ℕ} {P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ} (hP : Bounded2 b P) :
    (lift 𝓛 a ξ P).totalDegree ≤ b ∧ mvpolyPolySuppDef_48 (lift 𝓛 a ξ P) ≤ 2 ^ b * 2 ^ b :=
  combinatorics_graph_prop_of_mvpoly_poly_lem_82 _ (mvpoly_poly_eq_lem_1146 𝓛 a ξ) hP

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1020 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {b : ℕ} {P : MvPolynomial σ ℤ}
    (hP : Bounded2 b P) : Bounded2 b (rename f P) :=
  ⟨(totalDegree_rename_le _ _).trans hP.1, (polynomial_rings_eq_of_mvpoly_poly_lem_1322 hf P).trans_le hP.2⟩

theorem polynomial_rings_prop_lem_80 {g e : ℕ} (hg : 𝓛.PolynomialRingsNs10 g) (h_eq_hyp_1312 : e ≤ g) (hξ : ∀ i, Bounded2 e (ξ i)) (δ : Variants 𝓛 a ξ) :
    Bounded2 (2 * g + 1) (mvpolyPolyDef_368 𝓛 a ξ δ) := by
  have h2 : ∀ n : ℕ, n ≤ g → 2 ^ n * 2 ^ n ≤ 2 ^ (2 * g) := fun n hn => by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ (2 * g + 1) = 2 ^ (2 * g) + 2 ^ (2 * g) := by ring
  have h4 : 1 ≤ 2 ^ (2 * g) := Nat.one_le_two_pow
  rcases δ with u | _ | z
  · have h := tot_deg_le_of_mvpoly_poly_lem_368 𝓛 a ξ (hg.2.1 u.1)
    exact ⟨h.1.trans (by omega), h.2.trans ((h2 g le_rfl).trans (by omega))⟩
  · rw [mvpolyPolyDef_368, mvpolyPolyDef_260, rename_X]
    refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by omega)) (by simp)),
      (mvpoly_poly_card_le_lem_22 _ _).trans ?_⟩
    rw [X, mvpoly_poly_supp_eq_zero_lem_6, mvpoly_poly_prod_le_lem_10]
    omega
  · have h := tot_deg_le_of_mvpoly_poly_lem_368 𝓛 a ξ (polynomial_rings_prop_of_mvpoly_poly_lem_1020 Sum.inr_injective (hξ z.1))
    rw [mvpolyPolyDef_368, mvpolyPolyDef_260, rename_X]
    refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by omega)) (h.1.trans (by omega))),
      (mvpoly_poly_card_le_lem_22 _ _).trans ?_⟩
    rw [X, mvpoly_poly_supp_eq_zero_lem_6]
    have := (h.2.trans (h2 e h_eq_hyp_1312))
    simp only [Int.natAbs_one]
    omega

theorem polynomial_rings_prop_lem_1384 {g e : ℕ} (hg : 𝓛.PolynomialRingsNs10 g) (h_eq_hyp_1312 : e ≤ g) (hξ : ∀ i, Bounded2 e (ξ i)) :
    (abelianHeightsDef_224 𝓛 a ξ).PolynomialRingsNs10 (2 * g + 1) :=
  ⟨hg.1.trans (by omega), fun _ => ⟨by simp [abelianHeightsDef_224], by simp [abelianHeightsDef_224]⟩,
    fun j => polynomial_rings_prop_lem_80 𝓛 a ξ hg h_eq_hyp_1312 hξ (cardDef_6 𝓛 a ξ j)⟩

theorem mvpoly_poly_eq_lem_1276 {e : ℕ} (he : 0 < e) (hξ : ∀ i, Bounded2 e (ξ i)) (l : ConvexMeasureNs240 𝓛 a ξ) :
    ∃ P : MvPolynomial (Fin d) ℤ, Bounded2 e P ∧ core_arithmetic_nonempty_lem 𝓛 a ξ l = aeval a P := by
  have h2 : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  rcases l with j | j
  · refine ⟨X (𝓛.e j), ⟨(totalDegree_X _).trans_le he, ?_⟩, by simp [core_arithmetic_nonempty_lem]⟩
    have := (mvpoly_poly_prop_lem_158 (𝓛.e j)).2
    exact this.trans (by simpa using h2)
  · simp only [core_arithmetic_nonempty_lem, Sum.elim_inr]
    rcases cardDef_6 𝓛 a ξ j with u | _ | z
    · have hs := mvpoly_poly_tot_deg_le_lem_102 u.1 (t := -shift a u.1) (by simpa using mvpoly_poly_le_lem_290 a u.1)
      refine ⟨X u.1 - C (-shift a u.1), ⟨hs.1.trans he, hs.2.trans (by simpa using h2)⟩, ?_⟩
      simp [absDef_338]
    · exact ⟨1, ⟨by simp, by rw [← mvpolyPolySuppDef_48, mvpoly_poly_prod_le_lem_10]; exact Nat.one_le_two_pow⟩, by simp [absDef_338]⟩
    · exact ⟨ξ z.1, hξ z.1, rfl⟩

end Arithmetic2.RelativeForm.PolynomialRingsNs1732
