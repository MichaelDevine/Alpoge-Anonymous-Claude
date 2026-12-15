import Proofs.PolynomialRings.PolynomialRingsNs456MvpolyPoly484Part3

section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs1128.AbelianHeightsNs20
open Arithmetic2.V.WittSubspaceNs66

theorem log_height_le_lem_88 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ AbcStatement.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem abelian_heights_le_lem_496 {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) (b : ℕ) : (b + 2) ^ (2 * a + 4) ≤
    G b := by
  refine le_trans ?_ (hG.2 b)
  unfold coreArithmeticDef_1626
  calc (b + 2) ^ (2 * a + 4) ≤ (a + b + 2) ^ (2 * a + 4) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (by nlinarith)

theorem abelian_heights_le_lem_8 {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) (b : ℕ) : b + 2 ≤ G b :=
  le_trans (Nat.le_self_pow (by omega) _) (abelian_heights_le_lem_496 hG b)

theorem submodule_mem_lem_284 {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) {x y u : ℕ} (hx : x ≤ u) (hy : y ≤ u) :
    x * y + x + y + 1 ≤ G u := by
  refine le_trans ?_ (abelian_heights_le_lem_496 hG u)
  calc x * y + x + y + 1 = (x + 1) * (y + 1) := by ring
    _ ≤ (u + 2) * (u + 2) := Nat.mul_le_mul (by omega) (by omega)
    _ = (u + 2) ^ 2 := by ring
    _ ≤ (u + 2) ^ (2 * a + 4) := Nat.pow_le_pow_right (by omega) (by omega)

theorem mono_eq_lem {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) (g : ℕ) {i j : ℕ} (h : i ≤ j) :
    G^[i] g ≤ G^[j] g := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [Function.iterate_succ_apply']; exact ih.trans
                   ((Nat.le_add_right _ 2).trans (abelian_heights_le_lem_8 hG _))

theorem polynomial_rings_le_lem_54 {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) (b : ℕ) : a ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold coreArithmeticDef_1626
  exact le_trans (by omega) (Nat.le_self_pow (by positivity) _)

theorem abelian_heights_le_lem_56 {u v : ℕ} {A X : ℝ} (hX : 1 ≤ X) (hA : A ≤ v * X) :
    (u : ℝ) * (1 + A) ≤ ((u * v + u + v + 1 : ℕ) : ℝ) * X := by
  push_cast
  have hu : (0 : ℝ) ≤ u := Nat.cast_nonneg u
  have core_arithmetic_eq_lem_15176 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  nlinarith [mul_le_mul_of_nonneg_left hA hu]

end Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs1128.AbelianHeightsNs20

namespace Arithmetic2.V.WittSubspaceNs66
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.ArtinGaloisNs3096 Arithmetic2.V.EffectiveForm.CombinatoricsGraphNs518
  Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs1128 Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs1128.AbelianHeightsNs20
  Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs1128.PolynomialRingsNs456 AbcStatement
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)
open Fintype (card)

theorem abelian_heights_prop_of_deriv_lem_2 (relation : IsPolynomialRingsEqPred942) (derivative : PolynomialRingsNs320)
    (factor : PolynomialRingsNs1652) :
    PolynomialRingsNs626 := by
  intro a G G' core_arithmetic_exists_lem_630 hquot h_step_hyp_29918 h_step_hyp_19782 g s F K γ ι _ _ _ _ _ _ c e ρ x hι hγ hρ hx hind
  classical
  have hG := core_arithmetic_exists_lem_630.1
  have hB : ∀ i, G^[i + 1] g = G (G^[i] g) := fun i => Function.iterate_succ_apply' G i g
  have h_finrank_le_hyp_142 : ∀ i {u v : ℕ}, u ≤ G^[i] g → v ≤ G^[i] g → u * v + u + v + 1 ≤ G^[i + 1] g :=
    fun i _ _ hu core_arithmetic_eq_lem_15176 => (hB i).symm ▸ submodule_mem_lem_284 hG hu core_arithmetic_eq_lem_15176
  have hmono : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => mono_eq_lem hG g h
  set S := ∑ k, ht (c k) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => log_height_le_lem_88 (c k)
  obtain ⟨P, hPb, hP0, hPx⟩ := relation a G hG h_step_hyp_29918 g s F K γ ι c e ρ x hι hρ hx
  obtain ⟨V, μ, hVW, hV1, hμ, hVx, h_mem_hyp_2414, hxl⟩ :=
      derivative s F K ι (subst c P) x (x ∘ e) hP0 hind hPx
  have h_tot_deg_le_hyp : (subst c P).totalDegree ≤ G^[2] g := by
    refine le_trans ?_ hPb.1
    exact tot_deg_le_of_mvpoly_poly_lem_124 _ (fun j => by
      rcases j with k | j
      · exact (totalDegree_C _).le.trans zero_le_one
      · exact (totalDegree_X j).le) P
  have h_tot_deg_le_hyp_70 : V.totalDegree ≤ G^[2] g := (tot_deg_le_of_mvpoly_poly_lem_94 hP0 hVW).trans h_tot_deg_le_hyp
  have hs : s ≤ card ι := by simpa using Fintype.card_le_of_embedding e
  have hcard : card (ι ⊕ Option (Fin s)) ≤ 2 * a + 1 := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin]; omega
  have h_step_hyp_23504 : ∀ α, ht ((subst c P).coeff α) ≤ G (G^[2] g) * (1 + S) := by
    intro α
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1128, coeff_eq_of_mvpoly_poly_lem_62]
    exact hquot _ F γ c _ ⟨_, 1, coeff_prop_of_mvpoly_poly_lem_66 (polynomial_rings_prop_of_mvpoly_poly_lem_1020 hPb Sum.swap) α,
        mvpoly_poly_eq_lem_34 _, by simp,
      by simp⟩
  have h_eq_hyp_2598 := h_step_hyp_19782 (G^[2] g) F (ι ⊕ Option (Fin s)) (subst c P) V _ hcard hP0 h_tot_deg_le_hyp h_step_hyp_23504 hVW hV1
  set h_step_hyp_47282 : K := ∑ l, (μ l : K) * x l with h_le_hyp_12898
  have h_step_hyp_19318 : ∀ R : MvPolynomial (ι ⊕ Option (Fin s)) F,
      aeval (fun o : Option (Fin s) => o.elim h_step_hyp_47282 (x ∘ e)) (mvpolyPolyDef_1132 μ R) =
      aeval (sumDef_458 μ x (x ∘ e)) R := by
    intro R
    rw [mvpolyPolyDef_1132, ← AlgHom.comp_apply, comp_aeval]
    refine congrArg (fun f => aeval f R) (funext fun i => ?_)
    rcases i with l | (_ | i) <;> simp [sumDef_458, h_le_hyp_12898]
  set V₁ := mvpolyPolyDef_1132 μ V with hV₁
  have h_step_hyp_4804 : aeval (fun o : Option (Fin s) => o.elim h_step_hyp_47282 (x ∘ e)) V₁ = 0 := by
    rw [hV₁, h_step_hyp_19318]; exact hVx
  have h_ne_zero_hyp_1508 : V₁ ≠ 0 := by
    intro h0
    apply h_mem_hyp_2414
    rw [← h_step_hyp_19318, ← deriv_eq_of_mvpoly_poly_lem_78, ← hV₁, h0, map_zero, map_zero]
  obtain ⟨V₂, h_step_hyp_34130, h_step_hyp_21198, h_step_hyp_60112, core_arithmetic_exists_lem_828, artin_galois_exists_of_submodule_matrix_lem⟩ := factor s F K V₁ h_step_hyp_47282 (x ∘ e) h_ne_zero_hyp_1508 hind h_step_hyp_4804
  have h_tot_deg_le_hyp_64 : V₁.totalDegree ≤ G^[2] g := (tot_deg_le_of_mvpoly_poly_lem_318 μ V).trans h_tot_deg_le_hyp_70
  have h_tot_deg_le_hyp_8 : V₂.totalDegree ≤ G^[2] g := (tot_deg_le_of_mvpoly_poly_lem_94 h_ne_zero_hyp_1508 h_step_hyp_34130).trans h_tot_deg_le_hyp_64
  have h2 : 2 ≤ G^[2] g := by rw [hB 1]; exact (Nat.le_add_left 2 _).trans (abelian_heights_le_lem_8 hG _)
  have h_le_hyp_11880 : ∀ {τ : Type} (i : τ ⊕ (ι ⊕ Option (Fin s))), Bounded2 (G^[2] g)
      ((Sum.elim (fun k => X (Sum.inl k))
          (Sum.elim (fun l => C (μ l : ℤ)) (fun o => X (Sum.inr o)))) i :
        MvPolynomial (τ ⊕ Option (Fin s)) ℤ) := by
    intro τ i
    rcases i with k | l | o
    · exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (mvpoly_poly_inj_le_lem_8 _)
    · refine mvpoly_poly_tot_deg_le_lem_60 ?_
      simpa using (hμ l).trans (h_tot_deg_le_hyp.trans Nat.lt_two_pow_self.le)
    · exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (mvpoly_poly_inj_le_lem_8 _)
  have h_step_hyp_28360 : ∀ {τ : Type} {m : ℕ} {R : MvPolynomial (τ ⊕ (ι ⊕ Option (Fin s))) ℤ}, Bounded2 m R →
      Bounded2 (m + m * G^[2] g) (mvpolyPolyDef_272 μ R) := fun hR => combinatorics_graph_prop_of_mvpoly_poly_lem_82 hR _ h_le_hyp_11880
  have h_step_hyp_50218 : ∀ β, ht (V₁.coeff β) ≤ G ((V.totalDegree + 1 + V.support.card) +
      (V.totalDegree + 1 + V.support.card) * G^[2] g) * (1 + ∑ α : V.support, ht (V.coeff α)) := by
    intro β
    have h_step_hyp_51860 : V₁ = mvpolyPolyDef_484 (fun α : V.support => V.coeff α) (mvpolyPolyDef_272 μ (generic V id)) := by
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_808, polynomial_rings_eq_of_mvpoly_poly_lem_54 V id _ (fun _ => rfl)]
    rw [h_step_hyp_51860, coeff_eq_of_mvpoly_poly_lem_62]
    exact hquot _ F V.support _ _ ⟨_, 1, coeff_prop_of_mvpoly_poly_lem_66
      (polynomial_rings_prop_of_mvpoly_poly_lem_1020 (h_step_hyp_28360 (card_supp_le_of_tot_deg_lem V id)) Sum.swap) β, mvpoly_poly_eq_lem_34 _, by simp, by simp⟩
  have h_card_le_hyp_198 : card (Option (Fin s)) ≤ 2 * a + 1 := by simp; omega
  obtain ⟨d, hd⟩ : ∃ d, V₂.degreeOf none = d := ⟨_, rfl⟩
  rw [hd] at core_arithmetic_exists_lem_828 artin_galois_exists_of_submodule_matrix_lem
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := Nat.exists_eq_succ_of_ne_zero core_arithmetic_exists_lem_828.ne'
  have hQ₂ : (optionEquivLeft F (Fin s) V₂).natDegree = d + 1 :=
      (natDegree_optionEquivLeft F V₂).trans hd
  set c' : γ ⊕ (V.support ⊕ V₂.support) → F :=
      Sum.elim c (Sum.elim (fun α => V.coeff α) (fun β => V₂.coeff β))
    with hc'
  obtain ⟨h_mvpoly_poly_hyp_84, h_ne_zero_hyp_820, h_step_hyp_16666⟩ : ∃ h_mvpoly_poly_hyp_84 : MvPolynomial
      ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ (ι ⊕ Option (Fin s))) ℤ,
      mvpolyPolyDef_484 c' h_mvpoly_poly_hyp_84 = V ∧ Bounded2 (V.totalDegree + 1 + V.support.card) h_mvpoly_poly_hyp_84 :=
    ⟨generic V fun α => Sum.inr (Sum.inl α), polynomial_rings_eq_of_mvpoly_poly_lem_54 _ _ _ fun _ => rfl,
        card_supp_le_of_tot_deg_lem _ _⟩
  obtain ⟨W₂, h_step_hyp_5264, h_step_hyp_38434⟩ : ∃ W₂ : Polynomial
      (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ),
      W₂.map (mvpolyPolyDef_484 c').toRingHom = optionEquivLeft F (Fin s) V₂ ∧
        PolynomialRingsNs1488 (V₂.totalDegree + 1 + V₂.support.card) W₂ :=
    ⟨mvpolyPolyProdDef (generic V₂ fun β => Sum.inr (Sum.inr β)), by
        rw [mvpoly_poly_eq_lem_1282, polynomial_rings_eq_of_mvpoly_poly_lem_54 V₂ (fun β => Sum.inr (Sum.inr β)) c' fun _ => rfl],
      polynomial_rings_prop_of_mvpoly_poly_lem_872 (card_supp_le_of_tot_deg_lem _ _)⟩
  have hℓ : mvpolyPolyDef_484 c' (W₂.coeff (d + 1)) = (optionEquivLeft F (Fin s) V₂).leadingCoeff := by
    rw [Polynomial.leadingCoeff, hQ₂, ← h_step_hyp_5264, Polynomial.coeff_map]; rfl
  have h_step_hyp_7750 : mvpolyPolyDef_484 c' (W₂.coeff (d + 1)) ≠ 0 := by
    rw [hℓ, Ne, Polynomial.leadingCoeff_eq_zero, EmbeddingLike.map_eq_zero_iff]
    rintro rfl
    simp at hd
  obtain ⟨h_poly_hyp_20, h_step_hyp_47898, h_step_hyp_18248⟩ : ∃ h_poly_hyp_20 : Polynomial
      (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ),
      h_poly_hyp_20.map (mvpolyPolyDef_484 c').toRingHom =
          optionEquivLeft F (Fin s) (mvpolyPolyDef_1132 μ (pderiv (Sum.inr none) V)) ∧
        PolynomialRingsNs1488 (2 * (V.totalDegree + 1 + V.support.card) +
          2 * (V.totalDegree + 1 + V.support.card) * G^[2] g) h_poly_hyp_20 :=
    ⟨mvpolyPolyProdDef (mvpolyPolyDef_272 μ (pderiv (Sum.inr (Sum.inr none)) h_mvpoly_poly_hyp_84)),
      by rw [mvpoly_poly_eq_lem_1282, polynomial_rings_eq_of_mvpoly_poly_lem_808, ← deriv_eq_of_mvpoly_poly_lem_36, h_ne_zero_hyp_820],
      polynomial_rings_prop_of_mvpoly_poly_lem_872 (h_step_hyp_28360 (deriv_prop_of_mvpoly_poly_lem_30 h_step_hyp_16666 _))⟩
  have hA : ∀ l, ∃ h_eq_hyp_9084 : Polynomial (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ),
      h_eq_hyp_9084.map (mvpolyPolyDef_484 c').toRingHom =
          optionEquivLeft F (Fin s) (mvpolyPolyDef_1132 μ (-pderiv (Sum.inl l) V)) ∧
        PolynomialRingsNs1488 (2 * (V.totalDegree + 1 + V.support.card) +
          2 * (V.totalDegree + 1 + V.support.card) * G^[2] g) h_eq_hyp_9084 := fun l =>
    ⟨mvpolyPolyProdDef (mvpolyPolyDef_272 μ (-pderiv (Sum.inr (Sum.inl l)) h_mvpoly_poly_hyp_84)),
      by rw [mvpoly_poly_eq_lem_1282, polynomial_rings_eq_of_mvpoly_poly_lem_808, map_neg, ← deriv_eq_of_mvpoly_poly_lem_36, h_ne_zero_hyp_820],
      polynomial_rings_prop_of_mvpoly_poly_lem_872 (h_step_hyp_28360 (mvpoly_poly_tot_deg_eq_lem_20 (deriv_prop_of_mvpoly_poly_lem_30 h_step_hyp_16666 _)))⟩
  choose h_eq_hyp_9084 h_step_hyp_49938 h_log_hyp_526 using hA
  have he := polynomial_rings_eq_of_mvpoly_poly_lem_1390 c' (x ∘ e)
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ (q : Polynomial (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ)) (y : K),
      mvpolyPolyDef_1352 (algebraMap F K ∘ c') (x ∘ e) y q =
        (q.map (mvpolyPolyDef_484 c').toRingHom).eval₂ (aeval (x ∘ e)).toRingHom y := by
    intro q y
    rw [mvpolyPolyDef_1352, Polynomial.eval₂_map, ← he]
  have hsum : ∀ (q : Polynomial (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ)) (y : K)
      (D : ℕ),
      (q.map (mvpolyPolyDef_484 c').toRingHom).natDegree ≤ D →
        ∑ k ∈ Finset.range (D + 1), abelianHeightsDef_36 (algebraMap F K ∘ c') (x ∘ e) (q.coeff k) * y ^ k =
          mvpolyPolyDef_1352 (algebraMap F K ∘ c') (x ∘ e) y q := by
    intro q y D hD
    rw [witt_subspace_prop_of_mvpoly_poly_lem_138, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hD)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [he, Polynomial.coeff_map]
    rfl
  have h_step_hyp_8132 : abelianHeightsDef_36 (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) ≠ 0 := by
    rw [he]
    exact fun h => h_step_hyp_7750 (hind (h.trans (map_zero _).symm))
  have nat_deg_eq_of_mvpoly_poly_lem_12 : ∀ (q : Polynomial (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ))
      (D : ℕ),
      (q.map (mvpolyPolyDef_484 c').toRingHom).natDegree ≤ D →
        mvpolyPolyDef_1352 (algebraMap F K ∘ c') (x ∘ e)
            (abelianHeightsDef_36 (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) * h_step_hyp_47282)
          (tensorLiouvilleDef_6 (W₂.coeff (d + 1)) D q) =
        abelianHeightsDef_36 (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) ^ D * mvpolyPolyDef_1352 (algebraMap F K ∘ c')
            (x ∘ e) h_step_hyp_47282 q := by
    intro q D hD
    rw [mvpolyPolyDef_1352, coeff_sum_mem_of_poly_lem_4, hsum q h_step_hyp_47282 D hD]
  have h_step_hyp_31994 : mvpolyPolyDef_1352 (algebraMap F K ∘ c') (x ∘ e) h_step_hyp_47282 h_poly_hyp_20 =
      aeval (sumDef_458 μ x (x ∘ e)) (pderiv (Sum.inr none) V) := by
    rw [witt_subspace_prop_of_mvpoly_poly_lem_138, h_step_hyp_47898, polynomial_rings_eq_of_mvpoly_poly_lem_666, h_step_hyp_19318]
  have hAv : ∀ l, mvpolyPolyDef_1352 (algebraMap F K ∘ c') (x ∘ e) h_step_hyp_47282 (h_eq_hyp_9084 l) =
      -aeval (sumDef_458 μ x (x ∘ e)) (pderiv (Sum.inl l) V) := by
    intro l
    rw [witt_subspace_prop_of_mvpoly_poly_lem_138, h_step_hyp_49938, polynomial_rings_eq_of_mvpoly_poly_lem_666, h_step_hyp_19318, map_neg]
  have h_step_hyp_46580 : mvpolyPolyDef_1352 (algebraMap F K ∘ c') (x ∘ e) h_step_hyp_47282 W₂ = 0 := by
    rw [witt_subspace_prop_of_mvpoly_poly_lem_138, h_step_hyp_5264, polynomial_rings_eq_of_mvpoly_poly_lem_666]
    exact h_step_hyp_60112
  have h_coeff_deg_lt_hyp : (tensorLiouvilleDef_6 (W₂.coeff (d + 1)) d W₂).degree < ↑(d + 1) :=
    Polynomial.degree_le_natDegree.trans_lt
        (by exact_mod_cast Nat.lt_succ_of_le (nat_deg_le_of_poly_lem_12 _ d W₂))
  have h_deg_hyp_14 : (Polynomial.X ^ (d + 1) + tensorLiouvilleDef_6 (W₂.coeff (d + 1)) d W₂).degree = ↑(d + 1) := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
        Polynomial.degree_X_pow]
  have h_step_hyp_8462 : mvpolyPolyDef_1352 (algebraMap F K ∘ c') (x ∘ e)
      (abelianHeightsDef_36 (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) * h_step_hyp_47282)
      (Polynomial.X ^ (d + 1) + tensorLiouvilleDef_6 (W₂.coeff (d + 1)) d W₂) = 0 := by
    have h1 := hsum W₂ h_step_hyp_47282 (d + 1) (by rw [h_step_hyp_5264, hQ₂])
    rw [h_step_hyp_46580, Finset.sum_range_succ] at h1
    rw [mvpolyPolyDef_1352, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, coeff_sum_mem_of_poly_lem_4]
    linear_combination (abelianHeightsDef_36 (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1))) ^ d * h1
  have hθ : abelianHeightsDef_36 (algebraMap F K ∘ c') x (rename (Sum.map id e) (W₂.coeff (d + 1)) *
      ∑ l, C (μ l : ℤ) * X (Sum.inr l)) =
          abelianHeightsDef_36 (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) * h_step_hyp_47282 := by
    rw [map_mul, map_sum, h_le_hyp_12898]
    congr 1
    · simp [abelianHeightsDef_36, eval₂_rename, Sum.elim_comp_map]
    · simp [abelianHeightsDef_36]
  have hBD : (h_poly_hyp_20.map (mvpolyPolyDef_484 c').toRingHom).natDegree ≤
      2 * (V.totalDegree + 1 + V.support.card) +
      2 * (V.totalDegree + 1 + V.support.card) * G^[2] g + (V₂.totalDegree + 1 + V₂.support.card) :=
    Polynomial.natDegree_map_le.trans (h_step_hyp_18248.1.trans (Nat.le_add_right _ _))
  have hAD : ∀ l, ((h_eq_hyp_9084 l).map (mvpolyPolyDef_484 c').toRingHom).natDegree ≤
      2 * (V.totalDegree + 1 + V.support.card) +
      2 * (V.totalDegree + 1 + V.support.card) * G^[2] g + (V₂.totalDegree + 1 + V₂.support.card) :=
    fun l => Polynomial.natDegree_map_le.trans ((h_log_hyp_526 l).1.trans (Nat.le_add_right _ _))
  have hg : ∀ {i j u v : ℕ}, i + 1 = j → u ≤ G^[i] g → v ≤ G^[i] g → u * v + u + v + 1 ≤ G^[j] g :=
    fun hij hu core_arithmetic_eq_lem_15176 => hij ▸ (hB _).symm ▸ submodule_mem_lem_284 hG hu core_arithmetic_eq_lem_15176
  have hfin : ∀ {i u : ℕ}, u ≤ G^[i] g → i ≤ 9 → u ≤ G' g :=
      fun hu hi => (hu.trans (hmono hi)).trans (core_arithmetic_exists_lem_630.2 g)
  have h_card_supp_le_hyp : V.support.card ≤ G^[3] g := by
    refine (card_supp_le_of_mvpoly_poly_lem_38 V).trans ?_
    rw [hB 2]
    refine le_trans ?_ (abelian_heights_le_lem_496 hG _)
    calc (V.totalDegree + 1) ^ card (ι ⊕ Option (Fin s)) ≤
          (G^[2] g + 2) ^ card (ι ⊕ Option (Fin s)) :=
          Nat.pow_le_pow_left (by omega) _
      _ ≤ (G^[2] g + 2) ^ (2 * a + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  have h_card_supp_le_hyp_2 : V₂.support.card ≤ G^[3] g := by
    refine (card_supp_le_of_mvpoly_poly_lem_38 V₂).trans ?_
    rw [hB 2]
    refine le_trans ?_ (abelian_heights_le_lem_496 hG _)
    calc (V₂.totalDegree + 1) ^ card (Option (Fin s)) ≤ (G^[2] g + 2) ^ card (Option (Fin s)) :=
          Nat.pow_le_pow_left (by omega) _
      _ ≤ (G^[2] g + 2) ^ (2 * a + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  have h23 : G^[2] g ≤ G^[3] g := hmono (by norm_num)
  have h_le_hyp_12202 : G^[2] g ≤ G^[4] g := hmono (by norm_num)
  have hn₁ : V.totalDegree + 1 + V.support.card ≤ G^[4] g := by
    have := hg (by norm_num : 3 + 1 = 4) (h_tot_deg_le_hyp_70.trans h23) h_card_supp_le_hyp
    omega
  have hn₂ : V₂.totalDegree + 1 + V₂.support.card ≤ G^[4] g := by
    have := hg (by norm_num : 3 + 1 = 4) (h_tot_deg_le_hyp_8.trans h23) h_card_supp_le_hyp_2
    omega
  set n₁ := V.totalDegree + 1 + V.support.card with h_step_hyp_14946
  set n₂ := V₂.totalDegree + 1 + V₂.support.card with h_step_hyp_41252
  have hm₁ : 2 * n₁ + 2 * n₁ * G^[2] g ≤ G^[6] g := by
    have h5 := hg (by norm_num : 4 + 1 = 5) hn₁ hn₁
    have core_arithmetic_eq_lem_23628 := hg (by norm_num : 5 + 1 = 6) (u := 2 * n₁) (v := G^[2] g) (by omega)
        (hmono (by norm_num))
    omega
  have hD : 2 * n₁ + 2 * n₁ * G^[2] g + n₂ ≤ G^[7] g := by
    have := hg (by norm_num : 6 + 1 = 7) hm₁ (hn₂.trans (hmono (by norm_num)))
    omega
  set D := 2 * n₁ + 2 * n₁ * G^[2] g + n₂ with h_step_hyp_8568
  have h_le_hyp_13690 : D + D + D * D ≤ G' g := hfin (i := 8)
      (by have := hg (by norm_num : 7 + 1 = 8) hD hD; omega)
    (by norm_num)
  have h_step_hyp_42786 : Bounded2 D (W₂.coeff (d + 1)) := witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (h_step_hyp_38434.2 (d + 1))
  refine ⟨γ ⊕ (V.support ⊕ V₂.support), inferInstance, c', Sum.inl,
    rename (Sum.map id e) (W₂.coeff (d + 1)) * ∑ l, C (μ l : ℤ) * X (Sum.inr l),
    Polynomial.X ^ (d + 1) + tensorLiouvilleDef_6 (W₂.coeff (d + 1)) d W₂,
    tensorLiouvilleDef_6 (W₂.coeff (d + 1)) (2 * (V.totalDegree + 1 + V.support.card) +
      2 * (V.totalDegree + 1 + V.support.card) * G^[2] g +
          (V₂.totalDegree + 1 + V₂.support.card)) h_poly_hyp_20,
    fun l => tensorLiouvilleDef_6 (W₂.coeff (d + 1)) (2 * (V.totalDegree + 1 + V.support.card) +
      2 * (V.totalDegree + 1 + V.support.card) * G^[2] g +
          (V₂.totalDegree + 1 + V₂.support.card)) (h_eq_hyp_9084 l),
    ⟨rfl, ?_, ?_⟩, ?_, ?_, ?_, ?_, Polynomial.monic_X_pow_add h_coeff_deg_lt_hyp, ?_⟩
  rotate_left 6
  · dsimp only
    rw [hθ]
    refine ⟨h_step_hyp_8462, polynomial_rings_prop_of_mvpoly_poly_lem_716 c' (x ∘ e) h_step_hyp_47282 _ (d + 1) _ h_deg_hyp_14 h_step_hyp_7750 artin_galois_exists_of_submodule_matrix_lem, ?_, fun l => ?_⟩
    · rw [nat_deg_eq_of_mvpoly_poly_lem_12 h_poly_hyp_20 _ hBD, h_step_hyp_31994]
      exact mul_ne_zero (pow_ne_zero _ h_step_hyp_8132) h_mem_hyp_2414
    · rw [nat_deg_eq_of_mvpoly_poly_lem_12 h_poly_hyp_20 _ hBD, nat_deg_eq_of_mvpoly_poly_lem_12 (h_eq_hyp_9084 l) _ (hAD l), h_step_hyp_31994, hAv l, ← hxl l]
      ring
  · rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    have h4 := hg (by norm_num : 3 + 1 = 4) h_card_supp_le_hyp h_card_supp_le_hyp_2
    have h_le_hyp_7930 : g ≤ G^[4] g := hmono (i := 0) (by norm_num)
    have h5 := hg (by norm_num : 4 + 1 = 5) (hγ.trans h_le_hyp_7930) (v := V.support.card + V₂.support.card)
        (le_trans (by omega) h4)
    exact hfin (i := 5) (le_trans (by omega) h5) (by norm_num)
  · have hX : (1 : ℝ) ≤ 1 + S := by linarith
    have hcast : ∀ {i j : ℕ}, i ≤ j → ((G^[i] g : ℕ) : ℝ) * (1 + S) ≤
        ((G^[j] g : ℕ) : ℝ) * (1 + S) :=
      fun h => mul_le_mul_of_nonneg_right (by exact_mod_cast hmono h) (by linarith)
    have hV4 : ∀ α, ht (V.coeff α) ≤ (G^[4] g : ℝ) * (1 + S) := fun α =>
      (h_eq_hyp_2598 α).trans ((abelian_heights_le_lem_56 (u := G (G^[2] g)) (v := G (G^[2] g)) hX le_rfl).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hg (by norm_num : 3 + 1 = 4) (hB 2).ge
                                          (hB 2).ge)
          (by linarith)))
    have h_sum_hyp_58 : ∑ α : V.support, ht (V.coeff α) ≤
        ((V.support.card * G^[4] g : ℕ) : ℝ) * (1 + S) := by
      refine (Finset.sum_le_card_nsmul (Finset.univ : Finset V.support) (fun α => ht (V.coeff α)) _
        fun α _ => hV4 α).trans (le_of_eq ?_)
      rw [Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      push_cast
      ring
    have h_step_hyp_52090 : ∀ β, ht (V₁.coeff β) ≤ (G^[7] g : ℝ) * (1 + S) := by
      intro β
      refine (h_step_hyp_50218 β).trans ((abelian_heights_le_lem_56 hX h_sum_hyp_58).trans
          (mul_le_mul_of_nonneg_right ?_ (by linarith)))
      have hu : G (n₁ + n₁ * G^[2] g) ≤ G^[6] g := by
        rw [hB 5]
        refine hG.1 ?_
        have := hg (by norm_num : 4 + 1 = 5) hn₁ h_le_hyp_12202
        omega
      have core_arithmetic_eq_lem_15176 : V.support.card * G^[4] g ≤ G^[6] g := by
        have := hg (by norm_num : 4 + 1 = 5) (h_card_supp_le_hyp.trans (hmono (by norm_num))) (le_refl (G^[4] g))
        exact le_trans (by omega) (this.trans (hmono (by norm_num)))
      exact_mod_cast hg (by norm_num : 6 + 1 = 7) hu core_arithmetic_eq_lem_15176
    have h_step_hyp_9416 : ∀ β, ht (V₂.coeff β) ≤ (G^[8] g : ℝ) * (1 + S) := by
      intro β
      refine (h_step_hyp_19782 (G^[2] g) F (Option (Fin s)) V₁ V₂ _ h_card_le_hyp_198 h_ne_zero_hyp_1508 h_tot_deg_le_hyp_64 h_step_hyp_52090 h_step_hyp_34130 h_step_hyp_21198
          β).trans
        ((abelian_heights_le_lem_56 (u := G (G^[2] g)) (v := G^[7] g) hX le_rfl).trans
          (mul_le_mul_of_nonneg_right ?_ (by linarith)))
      exact_mod_cast hg (by norm_num : 7 + 1 = 8) ((hB 2).ge.trans (hmono (by norm_num))) le_rfl
    have h_le_hyp_30 : ((G^[8] g : ℕ) : ℝ) * (1 + S) ≤ G' g * (1 + S) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (hmono (by norm_num : 8 ≤ 9)).trans (core_arithmetic_exists_lem_630.2 g))
          (by linarith)
    intro k
    rcases k with k | α | β
    · have h1 : ht (c k) ≤ S := Finset.single_le_sum (fun k _ => log_height_le_lem_88 (c k))
          (Finset.mem_univ k)
      have h2 : 1 ≤ G^[8] g := by
        rw [hB 7]
        exact le_trans (by omega) (abelian_heights_le_lem_8 hG (G^[7] g))
      have h2' : (1 : ℝ) ≤ G^[8] g := by exact_mod_cast h2
      refine le_trans ?_ h_le_hyp_30
      show ht (c k) ≤ _
      have := mul_le_mul_of_nonneg_right h2' (by linarith : (0 : ℝ) ≤ 1 + S)
      linarith
    · exact (hV4 α).trans ((hcast (by norm_num : 4 ≤ 8)).trans h_le_hyp_30)
    · exact (h_step_hyp_9416 β).trans h_le_hyp_30
  · have h_abs_hyp_36 : ∀ l ∈ (Finset.univ : Finset ι), Bounded2 (G^[2] g + 1)
        (C (μ l : ℤ) * X (Sum.inr l) : MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ ι) ℤ) :=
            fun l _ =>
      polynomial_rings_prop_of_mvpoly_poly_lem_300 (mvpoly_poly_tot_deg_le_lem_60 (by simpa using (hμ l).trans (h_tot_deg_le_hyp.trans Nat.lt_two_pow_self.le)))
          (mvpoly_poly_inj_le_lem_8 _)
    refine witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_1020 (h_step_hyp_38434.2 (d + 1)) (Sum.map id e))
      (card_sum_mem_of_mvpoly_poly_lem_10 Finset.univ _ h_abs_hyp_36))
    rw [Finset.card_univ]
    have ha4 : card ι ≤ G^[4] g := hι.trans ((polynomial_rings_le_lem_54 hG g).trans (hmono (i := 1) (by norm_num)))
    have h5 := hg (by norm_num : 4 + 1 = 5) h_le_hyp_12202 ha4
    have core_arithmetic_eq_lem_23628 := hg (by norm_num : 5 + 1 = 6) (v := G^[2] g + 1 + card ι)
        (hn₂.trans (hmono (by norm_num))) (le_trans (by omega) h5)
    exact hfin (i := 6) (le_trans (by omega) core_arithmetic_eq_lem_23628) (by norm_num)
  · have h_diff_on_diff_hyp_6 : d + 1 ≤ G^[2] g := hd ▸ (degreeOf_le_totalDegree V₂ none).trans h_tot_deg_le_hyp_8
    refine witt_subspace_prop_of_mvpoly_poly_lem_18 (poly_prop_of_mvpoly_lem_20
        (polynomial_rings_prop_of_mvpoly_poly_lem_1112 (D := d) h_step_hyp_38434 (h_step_hyp_38434.2 (d + 1)))
      (by omega)) ?_
    have h5 := hg (by norm_num : 4 + 1 = 5) (u := d) (by omega) hn₂
    exact hfin (i := 5) (by omega) (by norm_num)
  · exact witt_subspace_prop_of_mvpoly_poly_lem_18 (polynomial_rings_prop_of_mvpoly_poly_lem_1112 (witt_subspace_prop_of_mvpoly_poly_lem_18 h_step_hyp_18248 (by omega)) h_step_hyp_42786) h_le_hyp_13690
  · exact fun l => witt_subspace_prop_of_mvpoly_poly_lem_18 (polynomial_rings_prop_of_mvpoly_poly_lem_1112
        (witt_subspace_prop_of_mvpoly_poly_lem_18 (h_log_hyp_526 l) (by omega)) h_step_hyp_42786) h_le_hyp_13690

end Arithmetic2.V.WittSubspaceNs66
