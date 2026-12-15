import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
import Proofs.PolynomialRings.ArtinGaloisNs2226PolynomialRingsEq
import Proofs.ArtinGalois.ArtinGaloisNs2226ArtinGaloisMem
import Proofs.ArtinGalois.ArtinGaloisNs2226ArtinGaloisIff
import Proofs.PolynomialRings.PolynomialRingsNs966ConvexMeasureNs2086

noncomputable section

namespace Arithmetic2.MilnorWood.PolynomialRingsNs966

open MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm
open MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm

namespace ArtinGaloisNs2674

theorem artin_galois_prop_lem_3028 {ι L : Type} [CommRing L] {y : ι → L} {x : L} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hB, hz⟩ := hx
  exact ⟨H, hH, (combinatorics_graph_eq_lem_6106 (Option ι) PUnit g g' H H).1 h hB, hz⟩

abbrev artinGaloisDef_576 {d : ℕ} (X : ConvexMeasureNs2086 d) : ArtinGaloisNs758 where
  K := X.K
  τ := Fin X.n
  y := X.τ
  indep := X.basis.1

theorem inj_le_lem_42 {d s : ℕ} (X : ConvexMeasureNs2086 d) (hy : X.ConvexMeasureNs1988 s X.y) : X.n ≤ s := by
  have hinj : Function.Injective X.T := X.basis.1.injective.of_comp
  have := Fintype.card_le_of_injective X.T hinj
  simp only [Fintype.card_fin] at this
  exact this.trans hy.1

theorem matrix_ne_zero_lem_8 {d : ℕ} (X : ConvexMeasureNs2086 d) : matrixLinearDef_1496 X.D X.τ ≠ 0 := by
  have hM : (Matrix.of fun a i => X.D a (X.τ i) / X.τ i) =
      Matrix.diagonal fun i => (X.τ i)⁻¹ := by
    ext a i
    rw [Matrix.of_apply, Matrix.diagonal_apply,
      show X.D a (X.τ i) = if a = i then 1 else 0 from X.dual a i]
    split_ifs with h
    · subst h; rw [one_div]
    · rw [zero_div]
  unfold matrixLinearDef_1496
  rw [hM, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (X.basis.1.ne_zero i)

theorem val_iff_lem_108 {K : Type} [Field K] (O : ValuationSubring K) {x y : K} (hy : y ≠ 0) :
    x * y⁻¹ ∈ O ↔ O.valuation x ≤ O.valuation y := by
  rw [← O.valuation_le_one_iff, map_mul, map_inv₀]
  have core_arithmetic_eq_lem_15176 : O.valuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  constructor
  · intro h
    calc O.valuation x = O.valuation x * (O.valuation y)⁻¹ * O.valuation y := by
          rw [inv_mul_cancel_right₀ core_arithmetic_eq_lem_15176]
      _ ≤ 1 * O.valuation y := mul_le_mul_left h _
      _ = O.valuation y := one_mul _
  · intro h
    calc O.valuation x * (O.valuation y)⁻¹ ≤ O.valuation y * (O.valuation y)⁻¹ :=
          mul_le_mul_left h _
      _ = 1 := mul_inv_cancel₀ core_arithmetic_eq_lem_15176

variable {G : ℕ → ℕ}

theorem artin_galois_prop_lem_3090 (hG : CoreArithmeticNs3170 G) (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) {d s : ℕ} (X : ConvexMeasureNs2086 d)
    (hy : X.ConvexMeasureNs1988 s X.y) (u : Fin X.n → X.K) (hu : ∀ i, AlgOfSize (G s) X.τ (u i)) :
    AlgOfSize (G^[4] s) X.τ (matrixLinearDef_1496 X.D u) := by
  obtain ⟨h_mem_hyp_2498, hR, -, -, -, -, -, hD, -⟩ := hL
  have hn : X.n ≤ s := inj_le_lem_42 X hy
  have hn1 : X.n ≤ G s := hn.trans (hG.core_arithmetic_le_lem_36 s).le
  have hc : ∀ j i, AlgOfSize (G s) X.τ (X.D j (X.τ i)) := by
    intro j i
    have hk := (h_mem_hyp_2498 (artinGaloisDef_576 X) s (X.y 0) (X.y 0) (hy.2 0) (hy.2 0)).2.2.2.2.2
    rw [show X.D j (X.τ i) = if j = i then 1 else 0 from X.dual j i]
    split_ifs
    · simpa using hk 1 (by simpa using Nat.one_le_two_pow)
    · simpa using hk 0 (by simp)
  have diff_deriv_eq_lem_12 : ∀ j i, AlgOfSize (G (G s)) X.τ (X.D j (u i)) := fun j i =>
    hD (artinGaloisDef_576 X) (G s) (X.D j) (u i)
      ⟨by show Fintype.card (Fin X.n) ≤ _; simpa using hn1,
        by show Fintype.card (Fin X.n) ≤ _; simpa using hn1, fun l => hc j l⟩ (hu i)
  have h_step_hyp_1538 : ∀ j i, AlgOfSize (G (G (G s))) X.τ (X.D j (u i) / u i) := fun j i => by
    have h1 := (h_mem_hyp_2498 (artinGaloisDef_576 X) (G s) (u i) (u i) (hu i) (hu i)).2.2.2.1
    have h2 := (h_mem_hyp_2498 (artinGaloisDef_576 X) (G (G s)) (X.D j (u i)) (u i)⁻¹ (diff_deriv_eq_lem_12 j i)
      (artin_galois_prop_lem_3028 (le_refl _) h1)).2.1
    rw [div_eq_mul_inv]
    exact h2
  have hn3 : X.n ≤ G (G (G s)) := hn.trans (hG.core_arithmetic_le_lem_262 3 s)
  exact (hR (artinGaloisDef_576 X) (G (G (G s))) (Fin X.n)).2 (Matrix.of fun a i => X.D a (u i) / u i)
    (by simpa using hn3) (fun a i => h_step_hyp_1538 a i)

end ArtinGaloisNs2674

theorem ArtinGaloisNs2674 : IsPolynomialRingsEqPred1146 := by
  classical
  have mono := @ArtinGaloisNs2674.artin_galois_prop_lem_3028
  have mem_iff := @ArtinGaloisNs2674.val_iff_lem_108
  intro G G' hGG' hL hC h_mem_hyp_232 h_step_hyp_48220 s d m N X e b hy he hm hb
  have hG : CoreArithmeticNs3170 G := hGG'.1
  have hL' := hL
  obtain ⟨h_mem_hyp_2498, hR, -⟩ := hL'
  have hn : X.n ≤ s := ArtinGaloisNs2674.inj_le_lem_42 X hy
  obtain ⟨h_step_hyp_54108, h_le_hyp_7466, h_step_hyp_6586⟩ : ∃ O, IsDivisorial X.n O ∧ ∀ u, ¬ X.Le O m b u := by
    unfold ConvexMeasureNs2086.CoreArithmeticNs2582 at hb
    push_neg at hb
    exact hb
  obtain ⟨hfin, hcard⟩ := hC (ArtinGaloisNs2674.artinGaloisDef_576 X) (G s)
    (by show Fintype.card (Fin X.n) ≤ _; simpa using hn.trans (hG.core_arithmetic_le_lem_36 s).le)
  obtain ⟨MatrixLinearNs718, h_step_hyp_39358, h_step_hyp_24356⟩ : ∃ MatrixLinearNs718 : Finset (Fin X.n → X.K),
      (∀ u, u ∈ MatrixLinearNs718 ↔ ∀ i, AlgOfSize (G s) X.τ (u i)) ∧ MatrixLinearNs718.card ≤ G^[3] s := by
    refine ⟨Fintype.piFinset fun _ => hfin.toFinset, fun u => ?_, ?_⟩
    · simp only [Fintype.mem_piFinset, Set.Finite.mem_toFinset]
      rfl
    · rw [Fintype.card_piFinset_const, ← Set.ncard_eq_toFinset_card _ hfin]
      exact hG.artin_galois_le_of_nat_deg_lem (i := 2) hcard (hn.trans (hG.core_arithmetic_le_lem_262 2 s))
  have hy0 := h_mem_hyp_2498 (ArtinGaloisNs2674.artinGaloisDef_576 X) s (X.y 0) (X.y 0) (hy.2 0) (hy.2 0)
  have h_mem_hyp_4058 : ∀ i, AlgOfSize (G s) X.τ (X.τ i) := fun i => hy0.2.2.2.2.1 i
  have h_mem_hyp_756 : X.τ ∈ MatrixLinearNs718 := (h_step_hyp_39358 _).2 h_mem_hyp_4058
  obtain ⟨u₀, h_ne_zero_hyp_810, hmax⟩ := MatrixLinearNs718.exists_max_image (fun u => h_step_hyp_54108.valuation (matrixLinearDef_1496 X.D u))
    ⟨_, h_mem_hyp_756⟩
  set J := matrixLinearDef_1496 X.D u₀ with matrix_eq_zero_lem_168
  have h_lt_hyp_1466 : J ≠ 0 := by
    intro h0
    have h1 := hmax _ h_mem_hyp_756
    rw [h0, map_zero] at h1
    exact ArtinGaloisNs2674.matrix_ne_zero_lem_8 X
      ((Valuation.zero_iff _).1 (le_antisymm h1 zero_le))
  have hJs : AlgOfSize (G^[4] s) X.τ J :=
    ArtinGaloisNs2674.artin_galois_prop_lem_3090 hG hL X hy u₀ ((h_step_hyp_39358 _).1 h_ne_zero_hyp_810)
  have hls : AlgOfSize (G^[5] s) X.τ (J ^ m)⁻¹ := by
    have hXm : Bounded2 (G^[4] s) (MvPolynomial.X 0 ^ m : MvPolynomial (Fin 1) ℤ) := by
      have h1 :=
        (combinatorics_graph_eq_lem_6106 (Fin 1) PUnit 1 1 (MvPolynomial.X 0) (MvPolynomial.X 0)).2.2.2.2.2.2.2.1
        ((combinatorics_graph_eq_lem_6106 (Fin 1) PUnit 1 1 (MvPolynomial.X 0) (MvPolynomial.X 0)).2.2.1 0) m
      exact (combinatorics_graph_eq_lem_6106 (Fin 1) PUnit _ _ (MvPolynomial.X 0 ^ m) 0).1
        (by rw [mul_one]; exact hm.trans (hG.core_arithmetic_le_lem_262 4 s)) h1
    have h1 : Bounded2 (G^[4] s) (1 : MvPolynomial (Fin 1) ℤ) := by
      have := (combinatorics_graph_eq_lem_6106 (Fin 1) PUnit (G^[4] s) 0 0 0).2.2.2.1 1 (Nat.one_le_two_pow)
      simpa using this
    have := (hR (ArtinGaloisNs2674.artinGaloisDef_576 X) (G^[4] s) (Fin 1)).1 (fun _ => J) (J ^ m)⁻¹
      (fun _ => hJs) ⟨1, MvPolynomial.X 0 ^ m, h1, hXm, by simp [pow_ne_zero _ h_lt_hyp_1466],
        by simp [pow_ne_zero _ h_lt_hyp_1466]⟩
    exact this
  let t : Fin X.n → X.K := fun i => if X.τ i ∈ h_step_hyp_54108 then X.τ i else (X.τ i)⁻¹
  let wf : {u // u ∈ MatrixLinearNs718} ⊕ Fin X.n → X.K := Sum.elim (fun u => matrixLinearDef_1496 X.D u.1 * J⁻¹) t
  let eqv := Fintype.equivFin ({u // u ∈ MatrixLinearNs718} ⊕ Fin X.n)
  let w : Fin (Fintype.card ({u // u ∈ MatrixLinearNs718} ⊕ Fin X.n)) → X.K := wf ∘ eqv.symm
  have hwf : ∀ c, ∃ k, w k = wf c := fun c => ⟨eqv c, by simp [w]⟩
  have hQ : ∀ q : ℚ, (q : X.K) ∈ h_step_hyp_54108 := fun q => by simpa using h_le_hyp_7466.1 q
  have hcont : SchemesCurvesSchemeNs h_step_hyp_54108 w := by
    refine ⟨hQ, fun k => ?_⟩
    show wf (eqv.symm k) ∈ h_step_hyp_54108
    rcases eqv.symm k with u | i
    · exact (mem_iff h_step_hyp_54108 h_lt_hyp_1466).2 (hmax _ u.2)
    · show (if X.τ i ∈ h_step_hyp_54108 then X.τ i else (X.τ i)⁻¹) ∈ h_step_hyp_54108
      split_ifs with h
      · exact h
      · exact (h_step_hyp_54108.mem_or_inv_mem (X.τ i)).resolve_left h
  have hgen : ∀ i, X.τ i ∈ gen w := by
    intro i
    obtain ⟨k, hk⟩ := hwf (Sum.inr i)
    have ht : t i ∈ gen w := IntermediateField.subset_adjoin _ _ ⟨k, hk⟩
    by_cases h : X.τ i ∈ h_step_hyp_54108
    · rwa [show t i = X.τ i by simp only [t, h, ↓reduceIte]] at ht
    · rw [show t i = (X.τ i)⁻¹ by simp only [t, h, ↓reduceIte]] at ht
      have := inv_mem ht
      rwa [inv_inv] at this
  have hsize : X.ConvexMeasureNs1988 (G^[6] s) w := by
    refine ⟨?_, fun k => ?_⟩
    · rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
      exact hG.up (hG.log_le_lem_14 (hG.up h_step_hyp_24356 (by norm_num)) (hn.trans (hG.core_arithmetic_le_lem_262 3 s)))
        (by norm_num)
    · show AlgOfSize _ X.τ (wf (eqv.symm k))
      rcases eqv.symm k with u | i
      · have h1 := ArtinGaloisNs2674.artin_galois_prop_lem_3090 hG hL X hy u.1 ((h_step_hyp_39358 _).1 u.2)
        have h2 := (h_mem_hyp_2498 (ArtinGaloisNs2674.artinGaloisDef_576 X) (G^[4] s) J J hJs hJs).2.2.2.1
        exact (h_mem_hyp_2498 (ArtinGaloisNs2674.artinGaloisDef_576 X) (G^[5] s) _ _
          (mono (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl) h1) h2).2.1
      · have h2 := (h_mem_hyp_2498 (ArtinGaloisNs2674.artinGaloisDef_576 X) (G s) _ _ (h_mem_hyp_4058 i) (h_mem_hyp_4058 i)).2.2.2.1
        show AlgOfSize _ X.τ (if X.τ i ∈ h_step_hyp_54108 then X.τ i else (X.τ i)⁻¹)
        split_ifs
        · exact mono (hG.core_arithmetic_le_lem_2330 (i := 1) (by norm_num) le_rfl) (h_mem_hyp_4058 i)
        · exact mono (hG.core_arithmetic_le_lem_2330 (i := 2) (by norm_num) le_rfl) h2
  have core_arithmetic_eq_lem_9086 : X.ConvexMeasureNs1988 (G^[6] s) X.y :=
    ⟨hy.1.trans (hG.core_arithmetic_le_lem_262 6 s), fun i => mono (hG.core_arithmetic_le_lem_262 6 s) (hy.2 i)⟩
  have hbl : b * (J ^ m)⁻¹ ∉ h_step_hyp_54108 := fun h =>
    h_step_hyp_6586 u₀ ((mem_iff h_step_hyp_54108 (pow_ne_zero _ h_lt_hyp_1466)).1 h |>.trans_eq (map_pow _ _ _))
  obtain ⟨O', h_step_hyp_47216, hcont', h_step_hyp_25040⟩ := h_step_hyp_48220 (G^[6] s) d _ X w _ h_step_hyp_54108 core_arithmetic_eq_lem_9086 hsize hgen hcont hbl
  have h7 : G (G^[6] s) ≤ G' s := hGG'.le (i := 7) (le_of_eq rfl) (by norm_num)
  refine ⟨O', (J ^ m)⁻¹, ?_, mono (hGG'.le le_rfl (by norm_num)) hls, h_step_hyp_25040, ?_⟩
  · obtain ⟨z, hz, hzs, hind⟩ := h_step_hyp_47216
    exact ⟨z, hz, fun i => mono h7 (hzs i), hind⟩
  · rintro f ⟨hfe, h_finrank_le_hyp_2⟩
    obtain ⟨u, hu, hle⟩ := h_mem_hyp_232 s d m N X e hy he hm f hfe h_finrank_le_hyp_2 O' hcont'.1
    obtain ⟨k, hk⟩ := hwf (Sum.inl ⟨u, (h_step_hyp_39358 _).2 hu.2⟩)
    have log_height_finrank_le_lem_62 := hcont'.2 k
    rw [hk] at log_height_finrank_le_lem_62
    have h_supp_ne_hyp := (mem_iff O' h_lt_hyp_1466).1 log_height_finrank_le_lem_62
    refine (mem_iff O' (pow_ne_zero _ h_lt_hyp_1466)).2 ?_
    rw [map_pow]
    exact hle.trans (pow_le_pow_left' h_supp_ne_hyp m)

end Arithmetic2.MilnorWood.PolynomialRingsNs966
