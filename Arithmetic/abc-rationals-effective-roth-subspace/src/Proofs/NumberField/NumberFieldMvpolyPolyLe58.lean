import Proofs.Derivation.DerivationMvpolyPoly56
import Proofs.MvPolynomial.MvpolyPolyMatrix146

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.aux_sym_2892.AuxNs321
open aux_sym_5167 aux_sym_9190.AuxNs896

theorem aux_sym_6339 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ aux_sym_4157.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem aux_le_lem_4221 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (b : ℕ) : (b + 2) ^ (2 * a + 4) ≤
    G b := by
  refine le_trans ?_ (hG.2 b)
  unfold aux_sym_6031
  calc (b + 2) ^ (2 * a + 4) ≤ (a + b + 2) ^ (2 * a + 4) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (by nlinarith)

theorem aux_le_lem_22 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (b : ℕ) : b + 2 ≤ G b :=
  le_trans (Nat.le_self_pow (by omega) _) (aux_le_lem_4221 hG b)

theorem aux_sym_6938 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) {x y u : ℕ} (hx : x ≤ u) (hy : y ≤ u) :
    x * y + x + y + 1 ≤ G u := by
  refine le_trans ?_ (aux_le_lem_4221 hG u)
  calc x * y + x + y + 1 = (x + 1) * (y + 1) := by ring
    _ ≤ (u + 2) * (u + 2) := Nat.mul_le_mul (by omega) (by omega)
    _ = (u + 2) ^ 2 := by ring
    _ ≤ (u + 2) ^ (2 * a + 4) := Nat.pow_le_pow_right (by omega) (by omega)

theorem aux_lem_192 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (g : ℕ) {i j : ℕ} (h : i ≤ j) :
    G^[i] g ≤ G^[j] g := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [Function.iterate_succ_apply']; exact ih.trans
                   ((Nat.le_add_right _ 2).trans (aux_le_lem_22 hG _))

theorem aux_le_lem_253 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (b : ℕ) : a ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold aux_sym_6031
  exact le_trans (by omega) (Nat.le_self_pow (by positivity) _)

theorem aux_le_lem_517 {u v : ℕ} {A X : ℝ} (hX : 1 ≤ X) (hA : A ≤ v * X) :
    (u : ℝ) * (1 + A) ≤ ((u * v + u + v + 1 : ℕ) : ℝ) * X := by
  push_cast
  have hu : (0 : ℝ) ≤ u := Nat.cast_nonneg u
  have aux_sym_6589 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  nlinarith [mul_le_mul_of_nonneg_left hA hu]

end aux_sym_4781.aux_sym_9190.aux_sym_2892.AuxNs321

namespace aux_sym_4781.aux_sym_9190.AuxNs896
open aux_sym_5167 aux_sym_5167.V MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_9190.aux_sym_2892 aux_sym_9190.aux_sym_2892.AuxNs321
  aux_sym_9190.aux_sym_2892.AuxNs1406 _root_.aux_sym_4157
open Fintype (card)

theorem aux_sym_4843 (relation : aux_sym_2892.auxDef_8073) (derivative : aux_sym_2892.AuxNs1053)
    (factor : aux_sym_2892.AuxNs4881) :
    AuxNs1966 := by
  intro a G G' aux_sym_5024 hquot h_step_26414 h_step_17512 g s F K γ ι _ _ _ _ _ _ c e ρ x hι hγ hρ hx hind
  classical
  have hG := aux_sym_5024.1
  have hB : ∀ i, G^[i + 1] g = G (G^[i] g) := fun i => Function.iterate_succ_apply' G i g
  have h_step_47766 : ∀ i {u v : ℕ}, u ≤ G^[i] g → v ≤ G^[i] g → u * v + u + v + 1 ≤ G^[i + 1] g :=
    fun i _ _ hu aux_sym_6589 => (hB i).symm ▸ aux_sym_2892.AuxNs321.aux_sym_6938 hG hu aux_sym_6589
  have hmono : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g :=
      fun h => aux_sym_2892.AuxNs321.aux_lem_192 hG g h
  set S := ∑ k, ht (c k) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => aux_sym_2892.AuxNs321.aux_sym_6339 (c k)
  obtain ⟨P, hPb, hP0, hPx⟩ := relation a G hG h_step_26414 g s F K γ ι c e ρ x hι hρ hx
  obtain ⟨V, μ, hVW, hV1, hμ, hVx, h_step_31238, hxl⟩ :=
      derivative s F K ι (AuxNs3157.AuxNs47.subst c P) x (x ∘ e) hP0 hind hPx
  have h_step_16 : (AuxNs3157.AuxNs47.subst c P).totalDegree ≤ G^[2] g := by
    refine le_trans ?_ hPb.1
    exact aux_sym_2892.AuxNs1406.mvpoly_aeval_le_lem_16 _ (fun j => by
      rcases j with k | j
      · exact (totalDegree_C _).le.trans zero_le_one
      · exact (totalDegree_X j).le) P
  have h_step_43286 : V.totalDegree ≤ G^[2] g := (aux_sym_2892.AuxNs1406.mvpoly_le_lem_99 hP0
      hVW).trans h_step_16
  have hs : s ≤ card ι := by simpa using Fintype.card_le_of_embedding e
  have hcard : card (ι ⊕ Option (Fin s)) ≤ 2 * a + 1 := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin]; omega
  have h_step_20818 : ∀ α, ht ((AuxNs3157.AuxNs47.subst c P).coeff α) ≤ G (G^[2] g) * (1 + S) := by
    intro α
    rw [aux_sym_2892.AuxNs1406.eq_of_mvpoly_lem_242,
        aux_sym_2892.AuxNs1406.coeff_aeval_eq_of_mvpoly_lem_4]
    exact hquot _ F γ c _ ⟨_, 1, AuxNs3157.AuxNs210.AuxNs3435.coeff_of_mvpoly_lem_27
        (AuxNs3157.AuxNs210.AuxNs3435.aux_sym_10023 hPb Sum.swap) α,
        aux_sym_2892.AuxNs1406.aux_sym_413 _, by simp,
      by simp⟩
  have h_step_14935 := h_step_17512 (G^[2] g) F (ι ⊕ Option (Fin s)) (AuxNs3157.AuxNs47.subst c P) V _ hcard
      hP0 h_step_16 h_step_20818 hVW hV1
  set h_step_41793 : K := ∑ l, (μ l : K) * x l with h_step_46397
  have h_step_17087 : ∀ R : MvPolynomial (ι ⊕ Option (Fin s)) F,
      aeval (fun o : Option (Fin s) => o.elim h_step_41793 (x ∘ e)) (aux_sym_2892.AuxNs1406.aux_sym_8612 μ R) =
          aeval (aux_sym_2892.aux_sym_7399 μ x (x ∘ e)) R := by
    intro R
    rw [aux_sym_2892.AuxNs1406.aux_sym_8612, ← AlgHom.comp_apply, comp_aeval]
    refine congrArg (fun f => aeval f R) (funext fun i => ?_)
    rcases i with l | (_ | i) <;> simp [aux_sym_2892.aux_sym_7399, h_step_46397]
  set V₁ := aux_sym_2892.AuxNs1406.aux_sym_8612 μ V with hV₁
  have h_step_4213 : aeval (fun o : Option (Fin s) => o.elim h_step_41793 (x ∘ e)) V₁ = 0 := by
    rw [hV₁, h_step_17087]; exact hVx
  have h_step_41541 : V₁ ≠ 0 := by
    intro h0
    apply h_step_31238
    rw [← h_step_17087, ← aux_sym_2892.AuxNs1406.mvpoly_eq_of_option_lem, ← hV₁, h0, map_zero, map_zero]
  obtain ⟨V₂, h_step_30086, h_step_18746, h_step_53214, aux_sym_6653, aux_sym_2099⟩ := factor s F K V₁ h_step_41793 (x ∘ e) h_step_41541 hind h_step_4213
  have h_step_39967 : V₁.totalDegree ≤ G^[2] g := (aux_sym_2892.AuxNs1406.mvpoly_le_of_option_lem_11 μ
      V).trans h_step_43286
  have h_step_6795 : V₂.totalDegree ≤ G^[2] g := (aux_sym_2892.AuxNs1406.mvpoly_le_lem_99 h_step_41541
      h_step_30086).trans h_step_39967
  have h2 : 2 ≤ G^[2] g :=
      by rw [hB 1]; exact (Nat.le_add_left 2 _).trans (aux_sym_2892.AuxNs321.aux_le_lem_22 hG _)
  have h_step_42629 : ∀ {τ : Type} (i : τ ⊕ (ι ⊕ Option (Fin s))), aux_sym_388 (G^[2] g)
      ((Sum.elim (fun k => X (Sum.inl k))
        (Sum.elim (fun l => C (μ l : ℤ)) (fun o => X (Sum.inr o)))) i :
            MvPolynomial (τ ⊕ Option (Fin s)) ℤ) := by
    intro τ i
    rcases i with k | l | o
    · exact AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714
        (by omega) (AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_226 _)
    · refine AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_66 ?_
      simpa using (hμ l).trans (h_step_16.trans Nat.lt_two_pow_self.le)
    · exact AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714
        (by omega) (AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_226 _)
  have h_step_25066 : ∀ {τ : Type} {m : ℕ} {R : MvPolynomial (τ ⊕ (ι ⊕ Option (Fin s))) ℤ}, aux_sym_388 m R →
      aux_sym_388 (m + m * G^[2] g) (aux_sym_2892.AuxNs1406.aux_sym_2054 μ R) :=
          fun hR => AuxNs3157.AuxNs210.AuxNs3435.aeval_of_mvpoly_lem_47 hR _ h_step_42629
  have h_step_44448 : ∀ β, ht (V₁.coeff β) ≤ G ((V.totalDegree + 1 + V.support.card) +
      (V.totalDegree + 1 + V.support.card) * G^[2] g) * (1 + ∑ α : V.support, ht (V.coeff α)) := by
    intro β
    have h_step_45921 : V₁ = aux_sym_2892.AuxNs1406.aux_sym_3637
        (fun α : V.support => V.coeff α)
            (aux_sym_2892.AuxNs1406.aux_sym_2054 μ (aux_sym_2892.AuxNs1406.aux_sym_7162 V id)) := by
      rw [aux_sym_2892.AuxNs1406.eq_of_mvpoly_option_lem_13,
          aux_sym_2892.AuxNs1406.eq_of_mvpoly_coeff_lem V id _ (fun _ => rfl)]
    rw [h_step_45921, aux_sym_2892.AuxNs1406.coeff_aeval_eq_of_mvpoly_lem_4]
    exact hquot _ F V.support _ _ ⟨_, 1, AuxNs3157.AuxNs210.AuxNs3435.coeff_of_mvpoly_lem_27
      (AuxNs3157.AuxNs210.AuxNs3435.aux_sym_10023 (h_step_25066
          (aux_sym_2892.AuxNs1406.of_mvpoly_lem_147 V id)) Sum.swap) β,
              aux_sym_2892.AuxNs1406.aux_sym_413 _, by simp, by simp⟩
  have h_step_24792 : card (Option (Fin s)) ≤ 2 * a + 1 := by simp; omega
  obtain ⟨d, hd⟩ : ∃ d, V₂.degreeOf none = d := ⟨_, rfl⟩
  rw [hd] at aux_sym_6653 aux_sym_2099
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := Nat.exists_eq_succ_of_ne_zero aux_sym_6653.ne'
  have hQ₂ : (optionEquivLeft F (Fin s) V₂).natDegree = d + 1 :=
      (natDegree_optionEquivLeft F V₂).trans hd
  set c' : γ ⊕ (V.support ⊕ V₂.support) → F :=
      Sum.elim c (Sum.elim (fun α => V.coeff α) (fun β => V₂.coeff β))
    with hc'
  obtain ⟨h_step_31062, h_step_23220, h_step_14671⟩ : ∃ h_step_31062 : MvPolynomial
      ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ (ι ⊕ Option (Fin s))) ℤ,
          aux_sym_2892.AuxNs1406.aux_sym_3637 c' h_step_31062 = V ∧
          aux_sym_388 (V.totalDegree + 1 + V.support.card) h_step_31062 :=
    ⟨aux_sym_2892.AuxNs1406.aux_sym_7162 V
        fun α => Sum.inr (Sum.inl α), aux_sym_2892.AuxNs1406.eq_of_mvpoly_coeff_lem _ _ _
            fun _ => rfl,
        aux_sym_2892.AuxNs1406.of_mvpoly_lem_147 _ _⟩
  obtain ⟨W₂, h_step_4623, h_step_33936⟩ : ∃ W₂ : Polynomial
      (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ), W₂.map
          (aux_sym_2892.AuxNs1406.aux_sym_3637 c').toRingHom =
        optionEquivLeft F (Fin s) V₂ ∧ AuxNs4315 (V₂.totalDegree + 1 + V₂.support.card) W₂ :=
    ⟨aux_sym_2892.AuxNs1406.aux_sym_131 (aux_sym_2892.AuxNs1406.aux_sym_7162 V₂
        fun β => Sum.inr (Sum.inr β)), by
        rw [aux_sym_2892.AuxNs1406.mvpoly_alg_hom_of_option_lem, aux_sym_2892.AuxNs1406.eq_of_mvpoly_coeff_lem
            V₂ (fun β => Sum.inr (Sum.inr β)) c' fun _ => rfl],
      aux_sym_2892.AuxNs1406.of_mvpoly_option_lem_25 (aux_sym_2892.AuxNs1406.of_mvpoly_lem_147 _
          _)⟩
  have hℓ : aux_sym_2892.AuxNs1406.aux_sym_3637 c' (W₂.coeff (d + 1)) = (optionEquivLeft F (Fin
      s) V₂).leadingCoeff := by
    rw [Polynomial.leadingCoeff, hQ₂, ← h_step_4623, Polynomial.coeff_map]; rfl
  have h_step_6812 : aux_sym_2892.AuxNs1406.aux_sym_3637 c' (W₂.coeff (d + 1)) ≠ 0 := by
    rw [hℓ, Ne, Polynomial.leadingCoeff_eq_zero, EmbeddingLike.map_eq_zero_iff]
    rintro rfl
    simp at hd
  obtain ⟨h_step_14586, h_step_42371, h_step_16121⟩ : ∃ h_step_14586 : Polynomial
      (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ), h_step_14586.map
          (aux_sym_2892.AuxNs1406.aux_sym_3637 c').toRingHom =
        optionEquivLeft F (Fin s) (aux_sym_2892.AuxNs1406.aux_sym_8612 μ (pderiv (Sum.inr none) V)) ∧
          AuxNs4315 (2 * (V.totalDegree + 1 + V.support.card) + 2 *
              (V.totalDegree + 1 + V.support.card) * G^[2] g) h_step_14586 :=
    ⟨aux_sym_2892.AuxNs1406.aux_sym_131 (aux_sym_2892.AuxNs1406.aux_sym_2054 μ (pderiv (Sum.inr
        (Sum.inr none)) h_step_31062)),
      by rw [aux_sym_2892.AuxNs1406.mvpoly_alg_hom_of_option_lem, aux_sym_2892.AuxNs1406.eq_of_mvpoly_option_lem_13,
           ← aux_sym_2892.AuxNs1406.mvpoly_lem_59, h_step_23220],
      aux_sym_2892.AuxNs1406.of_mvpoly_option_lem_25 (h_step_25066
          (AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_307 h_step_14671 _))⟩
  have hA : ∀ l, ∃ h_step_51938 : Polynomial (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ),
      h_step_51938.map (aux_sym_2892.AuxNs1406.aux_sym_3637 c').toRingHom =
        optionEquivLeft F (Fin s) (aux_sym_2892.AuxNs1406.aux_sym_8612 μ (-pderiv (Sum.inl l) V)) ∧
          AuxNs4315 (2 * (V.totalDegree + 1 + V.support.card) + 2 *
              (V.totalDegree + 1 + V.support.card) * G^[2] g) h_step_51938 := fun l =>
    ⟨aux_sym_2892.AuxNs1406.aux_sym_131 (aux_sym_2892.AuxNs1406.aux_sym_2054 μ (-pderiv (Sum.inr
        (Sum.inl l)) h_step_31062)),
      by rw [aux_sym_2892.AuxNs1406.mvpoly_alg_hom_of_option_lem, aux_sym_2892.AuxNs1406.eq_of_mvpoly_option_lem_13,
           map_neg, ← aux_sym_2892.AuxNs1406.mvpoly_lem_59, h_step_23220],
      aux_sym_2892.AuxNs1406.of_mvpoly_option_lem_25 (h_step_25066
          (AuxNs3157.AuxNs210.AuxNs3435.aux_lem_16499
              (AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_307 h_step_14671 _)))⟩
  choose h_step_51938 h_step_44192 h_step_51502 using hA
  have he := aux_sym_2892.AuxNs1406.aux_eq_lem_16572 c' (x ∘ e)
  have aux_sym_5102 : ∀ (q : Polynomial (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ)) (y : K),
      mvpolyPolyEvalDef_8 (algebraMap F K ∘ c') (x ∘ e) y q =
        (q.map (aux_sym_2892.AuxNs1406.aux_sym_3637 c').toRingHom).eval₂ (aeval (x ∘
            e)).toRingHom y := by
    intro q y
    rw [mvpolyPolyEvalDef_8, Polynomial.eval₂_map, ← he]
  have hsum : ∀ (q : Polynomial (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ)) (y : K)
      (D : ℕ), (q.map (aux_sym_2892.AuxNs1406.aux_sym_3637 c').toRingHom).natDegree ≤ D →
        ∑ k ∈ Finset.range (D + 1), aux_sym_416 (algebraMap F K ∘ c') (x ∘ e) (q.coeff k) * y ^ k
            =
          mvpolyPolyEvalDef_8 (algebraMap F K ∘ c') (x ∘ e) y q := by
    intro q y D hD
    rw [aux_sym_5102, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hD)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [he, Polynomial.coeff_map]
    rfl
  have h_step_7147 : aux_sym_416 (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) ≠ 0 := by
    rw [he]
    exact fun h => h_step_6812 (hind (h.trans (map_zero _).symm))
  have aux_sym_3318 : ∀ (q : Polynomial (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ))
      (D : ℕ), (q.map (aux_sym_2892.AuxNs1406.aux_sym_3637 c').toRingHom).natDegree ≤ D →
        mvpolyPolyEvalDef_8 (algebraMap F K ∘ c') (x ∘ e)
            (aux_sym_416 (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) * h_step_41793)
          (aux_sym_2892.AuxNs1406.aux_sym_226 (W₂.coeff (d + 1)) D q) =
        aux_sym_416 (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) ^ D * mvpolyPolyEvalDef_8
            (algebraMap F K ∘ c')
            (x ∘ e) h_step_41793 q := by
    intro q D hD
    rw [mvpolyPolyEvalDef_8, aux_sym_2892.AuxNs1406.finset_coeff_eq_of_poly_lem_9, hsum q h_step_41793 D hD]
  have h_step_28211 : mvpolyPolyEvalDef_8 (algebraMap F K ∘ c') (x ∘ e) h_step_41793 h_step_14586 =
      aeval (aux_sym_2892.aux_sym_7399 μ x (x ∘ e)) (pderiv (Sum.inr none) V) := by
    rw [aux_sym_5102, h_step_42371, aux_sym_2892.AuxNs1406.aeval_eval_of_mvpoly_lem_8, h_step_17087]
  have hAv : ∀ l, mvpolyPolyEvalDef_8 (algebraMap F K ∘ c') (x ∘ e) h_step_41793 (h_step_51938 l) =
      -aeval (aux_sym_2892.aux_sym_7399 μ x (x ∘ e)) (pderiv (Sum.inl l) V) := by
    intro l
    rw [aux_sym_5102, h_step_44192, aux_sym_2892.AuxNs1406.aeval_eval_of_mvpoly_lem_8, h_step_17087, map_neg]
  have h_step_41148 : mvpolyPolyEvalDef_8 (algebraMap F K ∘ c') (x ∘ e) h_step_41793 W₂ = 0 := by
    rw [aux_sym_5102, h_step_4623, aux_sym_2892.AuxNs1406.aeval_eval_of_mvpoly_lem_8]
    exact h_step_53214
  have h_step_53224 : (aux_sym_2892.AuxNs1406.aux_sym_226 (W₂.coeff (d + 1)) d W₂).degree < ↑(d + 1) :=
    Polynomial.degree_le_natDegree.trans_lt
        (by exact_mod_cast Nat.lt_succ_of_le
              (aux_sym_2892.AuxNs1406.poly_le_lem_184 _ d W₂))
  have h_step_31189 : (Polynomial.X ^ (d + 1) + aux_sym_2892.AuxNs1406.aux_sym_226 (W₂.coeff (d + 1)) d
      W₂).degree = ↑(d + 1) := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
        Polynomial.degree_X_pow]
  have h_step_7449 : mvpolyPolyEvalDef_8 (algebraMap F K ∘ c') (x ∘ e)
      (aux_sym_416 (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) * h_step_41793)
      (Polynomial.X ^ (d + 1) + aux_sym_2892.AuxNs1406.aux_sym_226 (W₂.coeff (d + 1)) d W₂) = 0 := by
    have h1 := hsum W₂ h_step_41793 (d + 1) (by rw [h_step_4623, hQ₂])
    rw [h_step_41148, Finset.sum_range_succ] at h1
    rw [mvpolyPolyEvalDef_8, Polynomial.eval₂_add, Polynomial.eval₂_X_pow,
        aux_sym_2892.AuxNs1406.finset_coeff_eq_of_poly_lem_9]
    linear_combination (aux_sym_416 (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1))) ^ d * h1
  have hθ : aux_sym_416 (algebraMap F K ∘ c') x (rename (Sum.map id e) (W₂.coeff (d + 1)) *
      ∑ l, C (μ l : ℤ) * X (Sum.inr l)) =
          aux_sym_416 (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) * h_step_41793 := by
    rw [map_mul, map_sum, h_step_46397]
    congr 1
    · simp [aux_sym_416, eval₂_rename, Sum.elim_comp_map]
    · simp [aux_sym_416]
  have hBD : (h_step_14586.map (aux_sym_2892.AuxNs1406.aux_sym_3637 c').toRingHom).natDegree ≤
      2 * (V.totalDegree + 1 + V.support.card) + 2 *
          (V.totalDegree + 1 + V.support.card) * G^[2] g + (V₂.totalDegree + 1 + V₂.support.card) :=
    Polynomial.natDegree_map_le.trans (h_step_16121.1.trans (Nat.le_add_right _ _))
  have hAD : ∀ l, ((h_step_51938 l).map (aux_sym_2892.AuxNs1406.aux_sym_3637 c').toRingHom).natDegree ≤
      2 * (V.totalDegree + 1 + V.support.card) + 2 *
          (V.totalDegree + 1 + V.support.card) * G^[2] g + (V₂.totalDegree + 1 + V₂.support.card) :=
    fun l => Polynomial.natDegree_map_le.trans ((h_step_51502 l).1.trans (Nat.le_add_right _ _))
  have hg : ∀ {i j u v : ℕ}, i + 1 = j → u ≤ G^[i] g → v ≤ G^[i] g → u * v + u + v + 1 ≤ G^[j] g :=
    fun hij hu aux_sym_6589 => hij ▸ (hB _).symm ▸ aux_sym_2892.AuxNs321.aux_sym_6938 hG hu aux_sym_6589
  have hfin : ∀ {i u : ℕ}, u ≤ G^[i] g → i ≤ 9 → u ≤ G' g :=
      fun hu hi => (hu.trans (hmono hi)).trans (aux_sym_5024.2 g)
  have h_step_7101 : V.support.card ≤ G^[3] g := by
    refine (aux_sym_2892.AuxNs1406.card_le_of_mvpoly_lem_13 V).trans ?_
    rw [hB 2]
    refine le_trans ?_ (aux_sym_2892.AuxNs321.aux_le_lem_4221 hG _)
    calc (V.totalDegree + 1) ^ card (ι ⊕ Option (Fin s)) ≤
          (G^[2] g + 2) ^ card (ι ⊕ Option (Fin s)) :=
          Nat.pow_le_pow_left (by omega) _
      _ ≤ (G^[2] g + 2) ^ (2 * a + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  have h_step_30104 : V₂.support.card ≤ G^[3] g := by
    refine (aux_sym_2892.AuxNs1406.card_le_of_mvpoly_lem_13 V₂).trans ?_
    rw [hB 2]
    refine le_trans ?_ (aux_sym_2892.AuxNs321.aux_le_lem_4221 hG _)
    calc (V₂.totalDegree + 1) ^ card (Option (Fin s)) ≤ (G^[2] g + 2) ^ card (Option (Fin s)) :=
          Nat.pow_le_pow_left (by omega) _
      _ ≤ (G^[2] g + 2) ^ (2 * a + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  have h23 : G^[2] g ≤ G^[3] g := hmono (by norm_num)
  have h_step_43846 : G^[2] g ≤ G^[4] g := hmono (by norm_num)
  have hn₁ : V.totalDegree + 1 + V.support.card ≤ G^[4] g := by
    have := hg (by norm_num : 3 + 1 = 4) (h_step_43286.trans h23) h_step_7101
    omega
  have hn₂ : V₂.totalDegree + 1 + V₂.support.card ≤ G^[4] g := by
    have := hg (by norm_num : 3 + 1 = 4) (h_step_6795.trans h23) h_step_30104
    omega
  set n₁ := V.totalDegree + 1 + V.support.card with h_step_13191
  set n₂ := V₂.totalDegree + 1 + V₂.support.card with h_step_36416
  have hm₁ : 2 * n₁ + 2 * n₁ * G^[2] g ≤ G^[6] g := by
    have h5 := hg (by norm_num : 4 + 1 = 5) hn₁ hn₁
    have aux_sym_10106 := hg (by norm_num : 5 + 1 = 6) (u := 2 * n₁) (v := G^[2] g) (by omega)
        (hmono (by norm_num))
    omega
  have hD : 2 * n₁ + 2 * n₁ * G^[2] g + n₂ ≤ G^[7] g := by
    have := hg (by norm_num : 6 + 1 = 7) hm₁ (hn₂.trans (hmono (by norm_num)))
    omega
  set D := 2 * n₁ + 2 * n₁ * G^[2] g + n₂ with h_step_7547
  have h_step_49550 : D + D + D * D ≤ G' g := hfin (i := 8)
      (by have := hg (by norm_num : 7 + 1 = 8) hD hD; omega)
    (by norm_num)
  have h_step_37775 : aux_sym_388 D (W₂.coeff (d + 1)) := AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714
      (by omega) (h_step_33936.2 (d + 1))
  refine ⟨γ ⊕ (V.support ⊕ V₂.support), inferInstance, c', Sum.inl,
    rename (Sum.map id e) (W₂.coeff (d + 1)) * ∑ l, C (μ l : ℤ) * X (Sum.inr l),
    Polynomial.X ^ (d + 1) + aux_sym_2892.AuxNs1406.aux_sym_226 (W₂.coeff (d + 1)) d W₂,
    aux_sym_2892.AuxNs1406.aux_sym_226 (W₂.coeff (d + 1)) (2 * (V.totalDegree + 1 + V.support.card) +
      2 * (V.totalDegree + 1 + V.support.card) * G^[2] g +
      (V₂.totalDegree + 1 + V₂.support.card)) h_step_14586,
    fun l => aux_sym_2892.AuxNs1406.aux_sym_226 (W₂.coeff (d + 1))
        (2 * (V.totalDegree + 1 + V.support.card) +
      2 * (V.totalDegree + 1 + V.support.card) * G^[2] g +
      (V₂.totalDegree + 1 + V₂.support.card)) (h_step_51938 l),
    ⟨rfl, ?_, ?_⟩, ?_, ?_, ?_, ?_, Polynomial.monic_X_pow_add h_step_53224, ?_⟩
  rotate_left 6
  · dsimp only
    rw [hθ]
    refine ⟨h_step_7449, aux_sym_2892.AuxNs1406.alg_hom_of_mvpoly_poly_lem_3 c' (x ∘ e) h_step_41793 _ (d + 1) _ h_step_31189 h_step_6812 aux_sym_2099,
        ?_, fun l => ?_⟩
    · rw [aux_sym_3318 h_step_14586 _ hBD, h_step_28211]
      exact mul_ne_zero (pow_ne_zero _ h_step_7147) h_step_31238
    · rw [aux_sym_3318 h_step_14586 _ hBD, aux_sym_3318 (h_step_51938 l) _ (hAD l), h_step_28211, hAv l, ← hxl l]
      ring
  · rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    have h4 := hg (by norm_num : 3 + 1 = 4) h_step_7101 h_step_30104
    have h_step_28395 : g ≤ G^[4] g := hmono (i := 0) (by norm_num)
    have h5 := hg (by norm_num : 4 + 1 = 5) (hγ.trans h_step_28395) (v := V.support.card + V₂.support.card)
        (le_trans (by omega) h4)
    exact hfin (i := 5) (le_trans (by omega) h5) (by norm_num)
  · have hX : (1 : ℝ) ≤ 1 + S := by linarith
    have hcast : ∀ {i j : ℕ}, i ≤ j → ((G^[i] g : ℕ) : ℝ) * (1 + S) ≤
        ((G^[j] g : ℕ) : ℝ) * (1 + S) :=
      fun h => mul_le_mul_of_nonneg_right (by exact_mod_cast hmono h) (by linarith)
    have hV4 : ∀ α, ht (V.coeff α) ≤ (G^[4] g : ℝ) * (1 + S) := fun α =>
      (h_step_14935 α).trans ((aux_sym_2892.AuxNs321.aux_le_lem_517 (u := G (G^[2] g)) (v := G (G^[2] g)) hX
          le_rfl).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hg (by norm_num : 3 + 1 = 4) (hB 2).ge
                                          (hB 2).ge)
          (by linarith)))
    have h_step_8354 : ∑ α : V.support, ht (V.coeff α) ≤
        ((V.support.card * G^[4] g : ℕ) : ℝ) * (1 + S) := by
      refine (Finset.sum_le_card_nsmul (Finset.univ : Finset V.support) (fun α => ht (V.coeff α)) _
        fun α _ => hV4 α).trans (le_of_eq ?_)
      rw [Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      push_cast
      ring
    have h_step_46125 : ∀ β, ht (V₁.coeff β) ≤ (G^[7] g : ℝ) * (1 + S) := by
      intro β
      refine (h_step_44448 β).trans ((aux_sym_2892.AuxNs321.aux_le_lem_517 hX h_step_8354).trans
          (mul_le_mul_of_nonneg_right ?_ (by linarith)))
      have hu : G (n₁ + n₁ * G^[2] g) ≤ G^[6] g := by
        rw [hB 5]
        refine hG.1 ?_
        have := hg (by norm_num : 4 + 1 = 5) hn₁ h_step_43846
        omega
      have aux_sym_6589 : V.support.card * G^[4] g ≤ G^[6] g := by
        have := hg (by norm_num : 4 + 1 = 5) (h_step_7101.trans (hmono (by norm_num))) (le_refl (G^[4] g))
        exact le_trans (by omega) (this.trans (hmono (by norm_num)))
      exact_mod_cast hg (by norm_num : 6 + 1 = 7) hu aux_sym_6589
    have h_step_8267 : ∀ β, ht (V₂.coeff β) ≤ (G^[8] g : ℝ) * (1 + S) := by
      intro β
      refine (h_step_17512 (G^[2] g) F (Option (Fin s)) V₁ V₂ _ h_step_24792 h_step_41541 h_step_39967 h_step_46125 h_step_30086 h_step_18746
          β).trans
        ((aux_sym_2892.AuxNs321.aux_le_lem_517 (u := G (G^[2] g)) (v := G^[7] g) hX le_rfl).trans
          (mul_le_mul_of_nonneg_right ?_ (by linarith)))
      exact_mod_cast hg (by norm_num : 7 + 1 = 8) ((hB 2).ge.trans (hmono (by norm_num))) le_rfl
    have h_step_163 : ((G^[8] g : ℕ) : ℝ) * (1 + S) ≤ G' g * (1 + S) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (hmono (by norm_num : 8 ≤ 9)).trans (aux_sym_5024.2 g))
          (by linarith)
    intro k
    rcases k with k | α | β
    · have h1 : ht (c k) ≤ S := Finset.single_le_sum (fun k _ => aux_sym_2892.AuxNs321.aux_sym_6339 (c k))
          (Finset.mem_univ k)
      have h2 : 1 ≤ G^[8] g := by
        rw [hB 7]
        exact le_trans (by omega) (aux_sym_2892.AuxNs321.aux_le_lem_22 hG (G^[7] g))
      have h2' : (1 : ℝ) ≤ G^[8] g := by exact_mod_cast h2
      refine le_trans ?_ h_step_163
      show ht (c k) ≤ _
      have := mul_le_mul_of_nonneg_right h2' (by linarith : (0 : ℝ) ≤ 1 + S)
      linarith
    · exact (hV4 α).trans ((hcast (by norm_num : 4 ≤ 8)).trans h_step_163)
    · exact (h_step_8267 β).trans h_step_163
  · have h_step_12338 : ∀ l ∈ (Finset.univ : Finset ι), aux_sym_388 (G^[2] g + 1)
        (C (μ l : ℤ) * X (Sum.inr l) : MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ ι) ℤ) :=
            fun l _ =>
      AuxNs3157.AuxNs210.AuxNs3435.aux_lem_8754 (AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_66
          (by simpa using (hμ l).trans (h_step_16.trans Nat.lt_two_pow_self.le)))
          (AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_226 _)
    refine AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 ?_ (AuxNs3157.AuxNs210.AuxNs3435.aux_lem_8754
        (AuxNs3157.AuxNs210.AuxNs3435.aux_sym_10023 (h_step_33936.2 (d + 1)) (Sum.map id e))
      (AuxNs3157.AuxNs210.AuxNs3435.sum_of_mvpoly_lem_2 Finset.univ _ h_step_12338))
    rw [Finset.card_univ]
    have ha4 : card ι ≤ G^[4] g := hι.trans ((aux_sym_2892.AuxNs321.aux_le_lem_253 hG g).trans (hmono (i := 1)
        (by norm_num)))
    have h5 := hg (by norm_num : 4 + 1 = 5) h_step_43846 ha4
    have aux_sym_10106 := hg (by norm_num : 5 + 1 = 6) (v := G^[2] g + 1 + card ι)
        (hn₂.trans (hmono (by norm_num))) (le_trans (by omega) h5)
    exact hfin (i := 6) (le_trans (by omega) aux_sym_10106) (by norm_num)
  · have h_step_12493 : d + 1 ≤ G^[2] g := hd ▸ (degreeOf_le_totalDegree V₂ none).trans h_step_6795
    refine aux_sym_2892.AuxNs1406.of_mvpoly_poly_lem_7
        (aux_sym_2892.AuxNs1406.poly_of_mvpoly_lem_15
      (aux_sym_2892.AuxNs1406.of_mvpoly_poly_lem_117 (D := d) h_step_33936 (h_step_33936.2 (d + 1))) (by omega)) ?_
    have h5 := hg (by norm_num : 4 + 1 = 5) (u := d) (by omega) hn₂
    exact hfin (i := 5) (by omega) (by norm_num)
  · exact aux_sym_2892.AuxNs1406.of_mvpoly_poly_lem_7
      (aux_sym_2892.AuxNs1406.of_mvpoly_poly_lem_117
          (aux_sym_2892.AuxNs1406.of_mvpoly_poly_lem_7 h_step_16121 (by omega)) h_step_37775) h_step_49550
  · exact fun l => aux_sym_2892.AuxNs1406.of_mvpoly_poly_lem_7
        (aux_sym_2892.AuxNs1406.of_mvpoly_poly_lem_117
        (aux_sym_2892.AuxNs1406.of_mvpoly_poly_lem_7 (h_step_51502 l) (by omega)) h_step_37775) h_step_49550

end aux_sym_4781.aux_sym_9190.AuxNs896
