module
public import Proofs.ArtinGalois.CurveReductionMatrixLinearNe
public import Proofs.ArtinGalois.CurveReductionMono
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart18
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart21
public import Proofs.ArtinGalois.ArtinGaloisNs2170ArtinGaloisEqPart12

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [CoreArithmeticNs2252 k L]

theorem artin_galois_exists_of_submodule_card_lem {io : Type} [Fintype io] {A : CoreArithmeticNs1746 k L} {n n₀ c : ℕ} (hA : A.degree = n)
    (hg : 2 * genus k L + 1 ≤ n) (hc : ArtinGaloisNs1268 k c) (core_arithmetic_mem_lem_832 : n₀ * n + n ≤ c) {e : io → L}
    (he : Submodule.span k (Set.range e) = matrixDef_200 A) (T : Finset (CoreArithmeticNs226 k L)) (hT : T.Nonempty)
    (hcard : T.card ≤ n₀) {s₀ : L} (hs₀ : s₀ ∈ matrixDef_200 A) (hex : ∀ P ∈ T, ArtinGaloisNs998 A s₀ P) :
    ∃ (la₁ la₂ : io → Fin (c + 1)) (G : k[X][Y]),
      ArtinGaloisNs2528 A ![s₀, submoduleSumDef e la₁, submoduleSumDef e la₂] G ∧
        ∀ P ∈ T, ArtinGaloisNs3078 (submoduleSumDef e la₁ / s₀) (submoduleSumDef e la₂ / s₀) G P := by
  classical
  have h_step_hyp_52054 : 2 * (genus k L : ℤ) + 1 ≤ A.degree := by rw [hA]; exact_mod_cast hg
  obtain ⟨P₀, hP₀⟩ := hT
  have hs0 : s₀ ≠ 0 := (hex P₀ hP₀).matrix_linear_ne_zero_lem_18
  have hmem : ∀ la : io → Fin (c + 1), submoduleSumDef e la ∈ matrixDef_200 A := fun la => he ▸ submodule_mem_lem_32 e la
  have hlt : ∀ {P : CoreArithmeticNs226 k L} {f : L}, ArtinGaloisNs998 A s₀ P → P.1 f < 1 →
      P.1 (f * s₀) < WithZero.exp (A P) := fun h hf => by
    rw [map_mul, h]
    exact mul_lt_of_lt_one_left (zero_lt_iff.2 WithZero.exp_ne_zero) hf
  have hle : ∀ {P : CoreArithmeticNs226 k L} {t : L}, ArtinGaloisNs998 A s₀ P → t ∈ matrixDef_200 A → P.1 (t / s₀) ≤ 1 := by
    intro P t h ht
    have := artin_galois_iff_lem_392.1 ht P
    rw [← h, ← div_mul_cancel₀ t hs0, map_mul] at this
    exact (mul_le_iff_le_one_left (zero_lt_iff.2 (by rw [h]; exact WithZero.exp_ne_zero))).1 this
  have hsub : ∀ {D : CoreArithmeticNs1746 k L} {P : CoreArithmeticNs226 k L} {f : L}, f ∈ matrixDef_200 D → P.1 f < WithZero.exp (D P) →
      f ∈ matrixDef_200 (D - IsConvexMeasureExistsPred2 P) := fun hf h => by
    by_contra h'
    exact h.ne ((artin_galois_iff_lem_298 hf).2 h')
  have log_height_le_lem_26 : ∀ (t : L) (b : k), t - b • s₀ = (t / s₀ - algebraMap k L b) * s₀ := fun t b => by
    rw [Algebra.smul_def, sub_mul, div_mul_cancel₀ t hs0]
  have supp_deg_mem_lem : ∀ b : k, b • s₀ ∈ (k ∙ s₀) := fun b =>
    Submodule.smul_mem _ b (Submodule.mem_span_singleton_self s₀)
  have hsup : ∀ P Q : CoreArithmeticNs226 k L, ¬matrixDef_200 A ≤ (k ∙ s₀) ⊔ matrixDef_200 (A - IsConvexMeasureExistsPred2 P - IsConvexMeasureExistsPred2 Q) := fun P Q h => by
    have h1 := Submodule.finrank_mono h
    have h2 := Submodule.finrank_add_le_finrank_add_finrank (k ∙ s₀) (matrixDef_200 (A - IsConvexMeasureExistsPred2 P - IsConvexMeasureExistsPred2 Q))
    have h3 := artin_galois_eq_of_deg_lem_4 h_step_hyp_52054 P Q
    rw [finrank_span_singleton hs0] at h2
    unfold tensorLiouvilleDef_12 at h3
    omega
  have matrix_linear_exists_lem_288 : ∀ Q : CoreArithmeticNs226 k L, ¬matrixDef_200 A ≤ matrixDef_200 (A - IsConvexMeasureExistsPred2 Q) := fun Q h => by
    have h1 := Submodule.finrank_mono h
    have hQ : (IsConvexMeasureExistsPred2 Q : CoreArithmeticNs1746 k L).degree = 1 := Finsupp.degree_single Q 1
    have h2 := deg_eq_lem_80 (D := A) (by omega)
    have h3 := deg_eq_lem_80 (D := A - IsConvexMeasureExistsPred2 Q) (by rw [map_sub]; omega)
    rw [map_sub] at h3
    unfold tensorLiouvilleDef_12 at h2 h3
    omega
  obtain ⟨Z₀, h_step_hyp_40372, h_le_hyp_14048⟩ := card_deg_iff_lem_4 hs₀ hs0
  have hn₀ : n₀ ≤ n₀ * n := Nat.le_mul_of_pos_right n₀ (by omega)
  obtain ⟨la₁, h_step_hyp_31596⟩ := artin_galois_mem_of_submodule_card_lem hc e (Z₀.disjSum T)
    (by rw [Finset.card_disjSum]; omega)
    (Sum.elim (fun Q => matrixDef_200 (A - IsConvexMeasureExistsPred2 Q)) fun P => (k ∙ s₀) ⊔ matrixDef_200 (A - IsConvexMeasureExistsPred2 P - IsConvexMeasureExistsPred2 P))
    (by rintro (Q | P) - <;> rw [he]; exacts [matrix_linear_exists_lem_288 Q, hsup P P])
  set s₁ := submoduleSumDef e la₁
  have h_ideal_le_hyp_20 : ∀ P ∈ T, s₁ ∉ (k ∙ s₀) ⊔ matrixDef_200 (A - IsConvexMeasureExistsPred2 P - IsConvexMeasureExistsPred2 P) := fun P hP =>
    h_step_hyp_31596 (.inr P) (Finset.inr_mem_disjSum.2 hP)
  have h_supp_mem_hyp_54 : ∀ P, ArtinGaloisNs998 A s₀ P ∨ ArtinGaloisNs998 A s₁ P := fun P => by
    by_cases h : ArtinGaloisNs998 A s₀ P
    · exact .inl h
    · exact .inr ((artin_galois_iff_lem_298 (hmem la₁)).2
        (h_step_hyp_31596 (.inl P) (Finset.inl_mem_disjSum.2 ((h_le_hyp_14048 P).2 h))))
  set a : CoreArithmeticNs226 k L → k := fun P => P.ev (s₁ / s₀)
  have hd : ∀ P, s₁ - a P • s₀ ∈ matrixDef_200 A := fun P => sub_mem (hmem la₁) (Submodule.smul_mem _ _ hs₀)
  have core_arithmetic_exists_lem_828 : ∀ P ∈ T, s₁ - a P • s₀ ≠ 0 := fun P hP h => h_ideal_le_hyp_20 P hP <| by
    rw [sub_eq_zero.1 h]
    exact Submodule.mem_sup_left (supp_deg_mem_lem _)
  have hx1 : ∀ P ∈ T, P.nat_deg_exists_lem (s₁ / s₀ - algebraMap k L (a P)) = 1 := fun P hP => by
    have h_step_hyp_30262 : P.1 (s₁ - a P • s₀) < WithZero.exp (A P) := by
      rw [log_height_le_lem_26]
      exact hlt (hex P hP) (P.schemes_curves_le_lem_178 (hle (hex P hP) (hmem la₁)))
    have hnot : s₁ - a P • s₀ ∉ matrixDef_200 (A - IsConvexMeasureExistsPred2 P - IsConvexMeasureExistsPred2 P) := fun h => h_ideal_le_hyp_20 P hP <|
      Submodule.mem_sup.2 ⟨_, supp_deg_mem_lem (a P), _, h, add_sub_cancel _ _⟩
    have h := (artin_galois_iff_lem_682 (core_arithmetic_exists_lem_828 P hP)).1 (matrix_linear_eq_lem_12646 (hsub (hd P) h_step_hyp_30262) hnot)
    have coeff_ne_zero_of_val_lem : s₁ / s₀ - algebraMap k L (a P) ≠ 0 := fun h' => core_arithmetic_exists_lem_828 P hP (by rw [log_height_le_lem_26, h', zero_mul])
    rw [log_height_le_lem_26, P.artin_galois_ne_zero_lem_4 coeff_ne_zero_of_val_lem hs0, (artin_galois_iff_lem_682 hs0).1 (hex P hP)] at h
    simp at h
    omega
  have : ∀ P, ∃ Z : Finset (CoreArithmeticNs226 k L), P ∈ T →
      (Z.card : ℤ) ≤ A.degree ∧ ∀ Q, Q ∈ Z ↔ ¬ArtinGaloisNs998 A (s₁ - a P • s₀) Q := fun P =>
    if hP : P ∈ T then (card_deg_iff_lem_4 (hd P) (core_arithmetic_exists_lem_828 P hP)).imp fun _ IsConvexMeasureExistsPred82 _ => IsConvexMeasureExistsPred82
    else ⟨∅, fun h => (hP h).elim⟩
  choose Z IsConvexMeasureExistsPred82 using this
  obtain ⟨la₂, h_step_hyp_14884⟩ := artin_galois_mem_of_submodule_card_lem hc e (T.sigma Z)
    (by
      have h := Finset.sum_le_card_nsmul T (fun P => (Z P).card) n fun P hP => by
        have := (IsConvexMeasureExistsPred82 P hP).1; omega
      rw [Finset.card_sigma]
      have := Nat.mul_le_mul_right n hcard
      rw [smul_eq_mul] at h
      omega)
    (fun j => (k ∙ s₀) ⊔ matrixDef_200 (A - IsConvexMeasureExistsPred2 j.1 - IsConvexMeasureExistsPred2 j.2)) fun j _ => by rw [he]; exact hsup _ _
  set s₂ := submoduleSumDef e la₂
  set b : CoreArithmeticNs226 k L → k := fun P => P.ev (s₂ / s₀)
  have hy1 : ∀ P ∈ T, P.1 (s₂ / s₀ - algebraMap k L (b P)) < 1 := fun P hP =>
    P.schemes_curves_le_lem_178 (hle (hex P hP) (hmem la₂))
  have hsep : ∀ P ∈ T, ∀ Q : CoreArithmeticNs226 k L, Q.1 (s₁ / s₀ - algebraMap k L (a P)) < 1 →
      Q.1 (s₂ / s₀ - algebraMap k L (b P)) < 1 → Q = P := by
    intro P hP Q hx hy
    by_contra hQP
    have h_ne_zero_hyp_604 : ArtinGaloisNs998 A s₀ Q := by
      rcases h_supp_mem_hyp_54 Q with h | h
      · exact h
      have hle₁ : Q.1 (s₁ / s₀) ≤ 1 := by
        rw [← sub_add_cancel (s₁ / s₀) (algebraMap k L (a P))]
        exact Q.1.map_add_le hx.le ((Q.val_eq_zero_lem_16 _).1 (Q.artin_galois_ne_zero_lem_566 _).ge)
      have : Q.1 s₁ ≤ Q.1 s₀ := by
        rw [← div_mul_cancel₀ s₁ hs0, map_mul]
        exact mul_le_of_le_one_left' hle₁
      exact le_antisymm (artin_galois_iff_lem_392.1 hs₀ Q) (h.symm.trans_le this)
    have h_eq_hyp_6798 : Q ∈ Z P := ((IsConvexMeasureExistsPred82 P hP).2 Q).2 fun h => (hlt h_ne_zero_hyp_604 hx).ne (by rw [← log_height_le_lem_26]; exact h)
    refine h_step_hyp_14884 ⟨P, Q⟩ (Finset.mem_sigma.2 ⟨hP, h_eq_hyp_6798⟩) <|
      Submodule.mem_sup.2 ⟨_, supp_deg_mem_lem (b P), _, ?_, add_sub_cancel _ _⟩
    have hP' := hsub (sub_mem (hmem la₂) (Submodule.smul_mem _ (b P) hs₀))
      (by rw [log_height_le_lem_26]; exact hlt (hex P hP) (hy1 P hP))
    refine hsub hP' ?_
    rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hQP, sub_zero, log_height_le_lem_26]
    exact hlt h_ne_zero_hyp_604 hy
  have hX : artinGaloisDef_278 ![s₀, s₁, s₂] = s₁ / s₀ := rfl
  have h_step_hyp_260 : IsChart A ![s₀, s₁, s₂] :=
    { mem := fun i => by fin_cases i <;> simp [hs₀] <;> exact hmem _
      free := h_supp_mem_hyp_54
      transcendental := artin_galois_iff_lem_116.2 fun ⟨c', hc'⟩ => by
        have h := hx1 P₀ hP₀
        rw [← hX, ← hc', ← map_sub, CoreArithmeticNs226.artin_galois_ne_zero_lem_566] at h
        exact zero_ne_one h
      artin_galois_eq_lem_5068 := artin_galois_eq_lem_10206  P₀ (hx1 P₀ hP₀) (hy1 P₀ hP₀) (hsep P₀ hP₀) }
  obtain ⟨G, hG⟩ := h_step_hyp_260.artin_galois_exists_of_deg_lem_8 (by
    rw [hA, Int.cast_natCast]
    exact hc n (by omega) (by omega))
  exact ⟨la₁, la₂, G, hG, fun P hP =>
    hG.CombinatoricsGraphNs350.artin_galois_prop_lem_920 P (hx1 P hP) (hy1 P hP) (hsep P hP)⟩

end Arithmetic2.CurveReduction
