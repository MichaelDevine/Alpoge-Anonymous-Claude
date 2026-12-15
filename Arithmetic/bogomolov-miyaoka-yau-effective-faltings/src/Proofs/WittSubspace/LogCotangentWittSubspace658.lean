module
public import Proofs.WittSubspace.WittSubspaceNs644HelpersProdLePred22
public import Proofs.WittSubspace.WittSubspaceNs644PolynomialRingsEq
public import Proofs.CombinatoricsGraph.WittSubspaceNs644PolynomialRingsMvpoly
public import Proofs.WittSubspace.WittSubspaceNs644CombinatoricsGraphLe
public import Proofs.WittSubspace.WittSubspaceNs988FinPlaceNe
public import Proofs.WittSubspace.WittSubspaceNs988FinPlaceIdeal
public import Proofs.PolynomialRings.WittSubspaceNs988PolynomialRingsEq
public import Proofs.WittSubspace.PolynomialRingsNs1850FinPlaceNe

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial IsDedekindDomain Arithmetic2.V Arithmetic2.V.EffectiveForm WittSubspaceNs988 WittSubspaceNs644

namespace WittSubspaceNs644

variable {G : ℕ → ℕ} {g : ℕ} {γ k : Type} [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : PolynomialRingsNs1216 ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {Φ : ω.SchemesCurvesNs168 o ξ} {U : Finset γ} {T : Finset (Fin (r + 1))}

private theorem witt_subspace_prop_lem_658 (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) (hG : CoreArithmeticNs3170 G) (hΦ : Φ.PolynomialRingsNs1340 g c U T) {b : Fin (r + 1)}
    (hb : ξ b ≠ 0) (β : Fin (r + 1) → Bool) {u₀ : K} (h_ne_zero_hyp_810 : AlgOfSize (G^[2] g) (polynomialRingsDef_1208 c U ξ T) u₀)
    (t : Fin (r + 2)) : AlgOfSize (G^[2] g) (polynomialRingsDef_1208 c U ξ T) (IsCardAbsSumLePred2 ξ b β u₀ t) := by
  refine Fin.cases ?_ (fun l => ?_) t
  · simpa [IsCardAbsSumLePred2] using h_ne_zero_hyp_810
  · simpa [IsCardAbsSumLePred2] using (artin_galois_prop_lem_1542 hL hG hΦ hb β l).2

private theorem log_le_lem_574 {x y C : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (h : x ≤ C * y) (hC : 0 < C) :
    Real.log x ≤ Real.log C + Real.log y := by
  have hy' : 0 < y := by
    rcases hy.lt_or_eq with hy' | hy'
    · exact hy'
    · rw [← hy', mul_zero] at h; linarith
  rw [← Real.log_mul hC.ne' hy'.ne']
  exact Real.log_le_log hx h

end WittSubspaceNs644

set_option maxHeartbeats 1000000 in
theorem witt_subspace_eq_lem_2640 : WittSubspaceNs644 := by
  intro G G' matrix_eq_zero_lem_168 hT g γ k _ _ _ c r ι ρ hρ ω K _ _ _ o ξ Φ U T hΦ F _ _ z hz a b
  classical
  have hG : CoreArithmeticNs3170 G := matrix_eq_zero_lem_168.1
  have hL : PolynomialRingsNs10.CoreArithmeticNs134 G := hT.1
  obtain ⟨s, hs⟩ := hΦ.2.2.2.1
  have val_fld_4140 := sum_eq_lem_120 s Φ.e hs
  have hn : Φ.n ≤ g := by
    have h1 := Φ.independent.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_fin_fun] at h1
    have := hΦ.2.1
    omega
  have hr : r + 1 ≤ g := by have := hΦ.2.1; omega
  have h_step_hyp_14014 : ∀ {i : ℕ} {x : K}, i ≤ 99 → AlgOfSize (G^[i] g) (polynomialRingsDef_1208 c U ξ T) x →
      x ∈ z.A ∧ (x ≠ 0 → z.val x ≠ 0) := fun hi hx => hz _ (artin_galois_prop_lem_3028 hx (abelian_heights_le_lem_1150 matrix_eq_zero_lem_168 hi g))
  have hg2 : g ≤ G^[2] g := combinatorics_graph_le_lem_1586 hG (i := 0) (by norm_num) le_rfl
  have h_step_hyp_59752 : ξ o = 1 := Φ.mvpolyPolyCardDef_18.2.1
  have h_step_hyp_7720 : ω.Λ o = ∅ := Φ.mvpolyPolyCardDef_18.1
  have h_coeff_ne_hyp : z.val (ξ o) = 1 := by rw [h_step_hyp_59752, WittSubspaceNs988.tensor_liouville_eq_zero_lem_2]
  have h_step_hyp_61688 : ∀ j, algebraMap k K (c j) ∈ z.A := fun j => (h_step_hyp_14014 (i := 0) (by norm_num) (polynomial_rings_prop_lem_688 hΦ j)).1
  have h_mem_hyp_3902 : ∀ l, ξ l ∈ z.A := fun l => (h_step_hyp_14014 (i := 0) (by norm_num) (combinatorics_graph_prop_lem_1190 hΦ l)).1
  have h_le_hyp_3174 : ∀ b l, ξ b ≠ 0 → ξ l / ξ b ∈ z.A := fun b l hb =>
    (h_step_hyp_14014 (i := 2) (by norm_num) (artin_galois_prop_lem_1542 hL hG hΦ hb (fun _ => false) l).1).1
  have h_mem_hyp_3576 : ∀ u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K,
      (∀ b β, ξ b ≠ 0 → AlgOfSize (G^[2] g) (polynomialRingsDef_1208 c U ξ T) (u₀ b β)) →
      ∀ b β (τ : Fin Φ.n → Fin (r + 2)), ξ b ≠ 0 → matrixDetDef_46 Φ (fun m => IsCardAbsSumLePred2 ξ b β (u₀ b β) (τ m)) ∈ z.A := by
    intro u₀ h_ne_zero_hyp_810 b β τ hb
    have h := combinatorics_graph_prop_lem_256 hL hG hΦ hg2 _ fun m => witt_subspace_prop_lem_658 hL hG hΦ hb β (h_ne_zero_hyp_810 b β hb) (τ m)
    rw [← Function.iterate_add_apply] at h
    exact (h_step_hyp_14014 (by norm_num) h).1
  obtain ⟨h_supp_finite_hyp_4, h_card_le_hyp_118⟩ := card_le_lem_840 (G := G) hG hΦ
  haveI : Fintype (ConvexMeasureNs564 g Φ c U T) := Fintype.ofFinite _
  have h_mem_hyp_18 : ∀ β : ConvexMeasureNs564 g Φ c U T, Φ.D β.1.2 β.1.1 / β.1.1 ∈ z.A := fun β =>
    (h_step_hyp_14014 (i := 3) (by norm_num) (combinatorics_graph_prop_lem_976 hL hG hΦ le_rfl β.2.1 β.1.2).2).1
  have h_abs_le_hyp_170 : ∀ β : ConvexMeasureNs564 g Φ c U T, z.val β.1.1 ≠ 0 := fun β =>
    (h_step_hyp_14014 (i := 0) (by norm_num) β.2.1).2 fun h => β.2.2 (by rw [h, map_zero])
  set src : Fin (r + 1) → (Fin (r + 1) → Bool) → Option (ConvexMeasureNs564 g Φ c U T) → K :=
    fun b β p => p.elim (coreArithmeticDef_646 ξ b β o) fun p => p.1.1 with hsrc
  have h_ne_zero_hyp_868 : ∀ b β p, ξ b ≠ 0 → AlgOfSize (G^[2] g) (polynomialRingsDef_1208 c U ξ T) (src b β p) := by
    intro b β p hb
    rcases p with _ | p
    · exact (artin_galois_prop_lem_1542 hL hG hΦ hb β o).2
    · exact artin_galois_prop_lem_3028 p.2.1 hg2
  set matrixLinearDef_1036 : Fin (r + 1) × (Fin (r + 1) → Bool) × (Fin Φ.n → Fin (r + 2)) × Option (ConvexMeasureNs564 g Φ c U T) →
      Fin Φ.n → K := fun f m => IsCardAbsSumLePred2 ξ f.1 f.2.1 (src f.1 f.2.1 f.2.2.2) (f.2.2.1 m) with h_step_hyp_58952
  have h_ne_zero_hyp_1620 : ∀ f, ξ f.1 ≠ 0 → ∀ m, AlgOfSize (G^[2] g) (polynomialRingsDef_1208 c U ξ T) (matrixLinearDef_1036 f m) := fun f hb m =>
    witt_subspace_prop_lem_658 hL hG hΦ hb f.2.1 (h_ne_zero_hyp_868 _ _ _ hb) _
  let Y := {f : Fin (r + 1) × (Fin (r + 1) → Bool) × (Fin Φ.n → Fin (r + 2)) × Option (ConvexMeasureNs564 g Φ c U T) //
    ξ f.1 ≠ 0 ∧ matrixDetDef_46 Φ (matrixLinearDef_1036 f) ≠ 0}
  have h_card_le_hyp_222 : Fintype.card Y ≤ G^[20] g := by
    refine (Fintype.card_subtype_le _).trans ?_
    have hP : Fintype.card (ConvexMeasureNs564 g Φ c U T) ≤ G^[3] g := by rw [← Nat.card_eq_fintype_card]; exact h_card_le_hyp_118
    have h := witt_subspace_le_lem_982 hG hr hn hP
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Fintype.card_option]
    calc _ = (r + 1) * 2 ^ (r + 1) * (r + 2) ^ Φ.n * (Fintype.card (ConvexMeasureNs564 g Φ c U T) + 1) := by ring
      _ ≤ _ := h
  have hyA : ∀ f : Y, ∀ m, z.val (matrixLinearDef_1036 f.1 m) ≠ 0 := fun f m =>
    (h_step_hyp_14014 (i := 2) (by norm_num) (h_ne_zero_hyp_1620 f.1 f.2.1 m)).2 fun h0 => f.2.2 (by
      unfold matrixDetDef_46
      exact Matrix.det_eq_zero_of_row_eq_zero m fun t => by simp [h0])
  have h_step_hyp_39358 := witt_subspace_prop_of_mvpoly_poly_lem_326 matrix_eq_zero_lem_168 hT hΦ (Y := Y) (fun f => matrixLinearDef_1036 f.1) h_card_le_hyp_222
    (fun f m => artin_galois_prop_lem_3028 (h_ne_zero_hyp_1620 f.1 f.2.1 m) (combinatorics_graph_le_lem_1586 hG (by norm_num) le_rfl))
    (fun f => f.2.2) z hz
  set ν : AbsoluteValue F ℝ → ℝ := fun w => IsProdLePred22 w fun j => z.val (algebraMap k K (c j)) with hν
  have h_le_hyp_8874 : ∀ w, 1 ≤ ν w := fun w => witt_subspace_le_lem_154 w _
  have h_step_hyp_60440 : ∀ v : InfinitePlace F, ∃ f : Y,
      Real.log (v ((fun β : Option (ConvexMeasureNs564 g Φ c U T) => β.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1)) (a v))) ≤
        Real.log ((((r : ℝ) + 2) * 2 ^ g * ν v.1 ^ g) ^ Φ.n) + Real.log (v (z.val (matrixDetDef_46 Φ (matrixLinearDef_1036 f.1)))) := by
    intro v
    have hK : 0 < (((r : ℝ) + 2) * 2 ^ g * ν v.1 ^ g) ^ Φ.n :=
      pow_pos (mul_pos (mul_pos (by positivity) (by positivity)) (pow_pos (by linarith [h_le_hyp_8874 v.1]) _)) _
    have key : ∀ (q : K) (p : Option (ConvexMeasureNs564 g Φ c U T)) (J : Fin Φ.n → Fin (Φ.n + 1)),
        MatrixLinearNs450 Φ (IsCoreArithmeticExistsPred22 s) q (fun b β => src b β p) J → q ∈ z.A → z.val q ≠ 0 →
        ∃ f : Y, v (z.val q) ≤ (((r : ℝ) + 2) * 2 ^ g * ν v.1 ^ g) ^ Φ.n * v (z.val (matrixDetDef_46 Φ (matrixLinearDef_1036 f.1))) := by
      intro q p J hq h_mem_hyp_2038 polynomial_rings_eq_lem_1442
      obtain ⟨b', β', τ, hb', hle⟩ := card_prod_ne_zero_of_inf_place_lem hρ Φ s c g hΦ.2.2.1 z h_step_hyp_61688 h_mem_hyp_3902 h_le_hyp_3174 q _ J hq h_mem_hyp_2038
        (h_mem_hyp_3576 _ fun b β hb => h_ne_zero_hyp_868 b β p hb) v
      have h_lt_hyp_1466 : matrixDetDef_46 Φ (fun m => IsCardAbsSumLePred2 ξ b' β' (src b' β' p) (τ m)) ≠ 0 := by
        intro h
        rw [h, WittSubspaceNs988.artin_galois_eq_zero_lem_6, map_zero, mul_zero] at hle
        exact (not_le.2 (InfinitePlace.pos_iff.2 polynomial_rings_eq_lem_1442)) hle
      exact ⟨⟨(b', β', τ, p), hb', h_lt_hyp_1466⟩, hle⟩
    by_cases hc : ∃ β, a v = some β ∧ z.val (Φ.D β.1.2 β.1.1 / β.1.1) ≠ 0
    · obtain ⟨β, hβ, coeff_ne_zero_of_val_lem⟩ := hc
      obtain ⟨f, hf⟩ := key _ (some β) _ (polynomial_rings_eq_of_sum_lem_10 hρ Φ (IsCoreArithmeticExistsPred22 s) val_fld_4140 β.1.1 β.1.2) (h_mem_hyp_18 β) coeff_ne_zero_of_val_lem
      refine ⟨f, ?_⟩
      simp only [hβ, Option.elim]
      exact log_le_lem_574 (InfinitePlace.pos_iff.2 coeff_ne_zero_of_val_lem) (apply_nonneg v _) hf hK
    · have h_log_le_hyp_998 : Real.log (v ((fun β : Option (ConvexMeasureNs564 g Φ c U T) =>
          β.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1)) (a v))) = 0 := by
        rcases hav : a v with _ | β
        · simp
        · have h0 : z.val (Φ.D β.1.2 β.1.1 / β.1.1) = 0 := by
            by_contra h
            exact hc ⟨β, hav, h⟩
          simp [h0]
      obtain ⟨f, hf⟩ := key 1 none Fin.succ (polynomial_rings_prop_of_sum_lem_32 hρ Φ (IsCoreArithmeticExistsPred22 s) val_fld_4140 _) (one_mem _)
        (by rw [WittSubspaceNs988.tensor_liouville_eq_zero_lem_2]; exact one_ne_zero)
      refine ⟨f, ?_⟩
      rw [h_log_le_hyp_998]
      rw [WittSubspaceNs988.tensor_liouville_eq_zero_lem_2, map_one] at hf
      have := log_le_lem_574 one_pos (apply_nonneg v _) hf hK
      rwa [Real.log_one] at this
  have val_fld_4070 : ∀ w : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := fun w =>
    Real.log_nonneg (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le)
  have h_step_hyp_23124 : ∀ (w : FinitePlace F) (p p' q' : Prop) [Decidable p] [Decidable p'] [Decidable q'],
      (p → p' ∨ q') → (if p then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
        (if p' then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
          (if q' then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro w p p' q' _ _ _ h
    have := val_fld_4070 w
    by_cases hp : p
    · rw [if_pos hp]
      rcases h hp with h' | h'
      · rw [if_pos h']; split_ifs <;> linarith
      · rw [if_pos h' (c := q')]; split_ifs <;> linarith
    · rw [if_neg hp]; split_ifs <;> linarith
  set PolynomialRingsNs1260 : FinitePlace F → Prop := fun w => ∀ o', ω.Λ o' = ∅ → ∃ j, w (z.val (ξ o')) < w (z.val (ξ j)) with hPb
  have h_finite_hyp_136 : ∀ w : FinitePlace F, ∃ f : Y,
      Real.log (w ((fun β : Option (ConvexMeasureNs564 g Φ c U T) => β.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1)) (b w))) -
          (if ∃ t, w ((fun (β : Option (ConvexMeasureNs564 g Φ c U T)) (_ : Unit) => β.elim 1 fun β => z.val β.1.1) (b w) t) ≠ 1
            then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
        Real.log (ν w.1 ^ (g * Φ.n)) + (Real.log (w (z.val (matrixDetDef_46 Φ (matrixLinearDef_1036 f.1)))) -
          (if ∃ t, w (z.val (matrixLinearDef_1036 f.1 t)) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)) +
          (if PolynomialRingsNs1260 w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro w
    have hK : 0 < ν w.1 ^ (g * Φ.n) := pow_pos (by linarith [h_le_hyp_8874 w.1]) _
    have key : ∀ (q : K) (p : Option (ConvexMeasureNs564 g Φ c U T)) (J : Fin Φ.n → Fin (Φ.n + 1)),
        MatrixLinearNs450 Φ (IsCoreArithmeticExistsPred22 s) q (fun b β => src b β p) J → q ∈ z.A → z.val q ≠ 0 →
        ∃ (f : Y) (b' : Fin (r + 1)) (β' : Fin (r + 1) → Bool),
          (∀ m, w (z.val (matrixLinearDef_1036 f.1 m)) ≠ 1 → w (z.val (src b' β' p)) ≠ 1 ∨ PolynomialRingsNs1260 w) ∧
          (∀ l, w (z.val (coreArithmeticDef_646 ξ b' β' l)) ≠ 1 → PolynomialRingsNs1260 w) ∧
          Real.log (w (z.val q)) ≤ Real.log (ν w.1 ^ (g * Φ.n)) + Real.log (w (z.val (matrixDetDef_46 Φ (matrixLinearDef_1036 f.1)))) := by
      intro q p J hq h_mem_hyp_2038 polynomial_rings_eq_lem_1442
      obtain ⟨b', β', τ, hb', hle, hunit⟩ := prod_ne_zero_of_fin_place_lem hρ Φ s c g hΦ.2.2.1 z h_step_hyp_61688 h_mem_hyp_3902 h_le_hyp_3174 q _ J hq
        h_mem_hyp_2038 (h_mem_hyp_3576 _ fun b β hb => h_ne_zero_hyp_868 b β p hb) w
      have h_step_hyp_23164 : 0 < w (z.val q) := FinitePlace.pos_iff.2 polynomial_rings_eq_lem_1442
      have h_lt_hyp_1466 : matrixDetDef_46 Φ (fun m => IsCardAbsSumLePred2 ξ b' β' (src b' β' p) (τ m)) ≠ 0 := by
        intro h
        rw [h, WittSubspaceNs988.artin_galois_eq_zero_lem_6, map_zero, mul_zero] at hle
        linarith
      refine ⟨⟨(b', β', τ, p), hb', h_lt_hyp_1466⟩, b', β', fun m hm => ?_, hunit,
        log_le_lem_574 h_step_hyp_23164 (apply_nonneg w _) hle hK⟩
      rcases Fin.eq_zero_or_eq_succ (τ m) with h | ⟨l, h⟩
      · refine Or.inl ?_
        have hm' : w (z.val (IsCardAbsSumLePred2 ξ b' β' (src b' β' p) (τ m))) ≠ 1 := hm
        rw [h] at hm'
        simpa [IsCardAbsSumLePred2] using hm'
      · refine Or.inr (hunit l ?_)
        have hm' : w (z.val (IsCardAbsSumLePred2 ξ b' β' (src b' β' p) (τ m))) ≠ 1 := hm
        rw [h] at hm'
        simpa [IsCardAbsSumLePred2] using hm'
    by_cases hc : ∃ β, b w = some β ∧ z.val (Φ.D β.1.2 β.1.1 / β.1.1) ≠ 0
    · obtain ⟨β, hβ, coeff_ne_zero_of_val_lem⟩ := hc
      obtain ⟨f, b', β', h_step_hyp_59480, -, diff_on_diff_exists_lem_8⟩ :=
        key _ (some β) _ (polynomial_rings_eq_of_sum_lem_10 hρ Φ (IsCoreArithmeticExistsPred22 s) val_fld_4140 β.1.1 β.1.2) (h_mem_hyp_18 β) coeff_ne_zero_of_val_lem
      refine ⟨f, ?_⟩
      have hp := h_step_hyp_23124 w (∃ t, w (z.val (matrixLinearDef_1036 f.1 t)) ≠ 1) (∃ t : Unit, w (z.val β.1.1) ≠ 1) (PolynomialRingsNs1260 w)
        (fun ⟨m, hm⟩ => (h_step_hyp_59480 m hm).imp (fun h => ⟨(), h⟩) id)
      simp only [hβ, Option.elim]
      linarith
    · have h_log_le_hyp_998 : Real.log (w ((fun β : Option (ConvexMeasureNs564 g Φ c U T) =>
          β.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1)) (b w))) = 0 := by
        rcases hbw : b w with _ | β
        · simp
        · have h0 : z.val (Φ.D β.1.2 β.1.1 / β.1.1) = 0 := by
            by_contra h
            exact hc ⟨β, hbw, h⟩
          simp [h0]
      obtain ⟨f, b', β', h_step_hyp_59480, h_step_hyp_33320, diff_on_diff_exists_lem_8⟩ := key 1 none Fin.succ (polynomial_rings_prop_of_sum_lem_32 hρ Φ (IsCoreArithmeticExistsPred22 s) val_fld_4140 _)
        (one_mem _) (by rw [WittSubspaceNs988.tensor_liouville_eq_zero_lem_2]; exact one_ne_zero)
      refine ⟨f, ?_⟩
      rw [WittSubspaceNs988.tensor_liouville_eq_zero_lem_2, map_one, Real.log_one] at diff_on_diff_exists_lem_8
      have hp := h_step_hyp_23124 w (∃ t, w (z.val (matrixLinearDef_1036 f.1 t)) ≠ 1) False (PolynomialRingsNs1260 w) (fun ⟨m, hm⟩ => by
        rcases h_step_hyp_59480 m hm with h | h
        · exact Or.inr (h_step_hyp_33320 o h)
        · exact Or.inr h)
      have hours : 0 ≤ (if ∃ t, w ((fun (β : Option (ConvexMeasureNs564 g Φ c U T)) (_ : Unit) =>
          β.elim 1 fun β => z.val β.1.1) (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
        split_ifs
        · exact val_fld_4070 w
        · exact le_rfl
      rw [if_neg not_false] at hp
      rw [h_log_le_hyp_998]
      linarith
  choose a' ha' using h_step_hyp_60440
  choose b' hb' using h_finite_hyp_136
  have h_step_hyp_36870 : ∀ (β : Option (ConvexMeasureNs564 g Φ c U T)) (t : Unit),
      (fun (β : Option (ConvexMeasureNs564 g Φ c U T)) (_ : Unit) => β.elim 1 fun β => z.val β.1.1) β t ≠ 0 := by
    rintro (_ | β) t
    · simp
    · simpa using h_abs_le_hyp_170 β
  have h_fin_place_log_eq_hyp_24 : (Function.support fun w : FinitePlace F => Real.log (ν w.1)).Finite := by
    have hfin : (⋃ j, {w : FinitePlace F | 1 < w (z.val (algebraMap k K (c j)))}).Finite := by
      refine Set.finite_iUnion fun j => ?_
      by_cases hj : z.val (algebraMap k K (c j)) = 0
      · refine Set.finite_empty.subset fun w hw => ?_
        have hlt : (1 : ℝ) < w (z.val (algebraMap k K (c j))) := hw
        rw [hj, map_zero] at hlt
        exact absurd hlt (by norm_num)
      · exact (FinitePlace.hasFiniteMulSupport hj).subset fun w hw => ne_of_gt hw
    refine hfin.subset fun w hw => ?_
    by_contra hnot
    apply hw
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_lt] at hnot
    have h1 : ν w.1 = 1 := Finset.prod_eq_one fun j _ => max_eq_left (hnot j)
    simp [h1]
  have h_fin_place_log_eq_hyp_10 : (Function.support fun w : FinitePlace F => Real.log (ν w.1 ^ (g * Φ.n))).Finite :=
    h_fin_place_log_eq_hyp_24.subset fun w hw h0 => hw (by
      show Real.log (ν w.1 ^ (g * Φ.n)) = 0
      rw [Real.log_pow, show Real.log (ν w.1) = 0 from h0, mul_zero])
  have h_abs_eq_hyp_18 : {w | PolynomialRingsNs1260 w}.Finite := by
    have hfin : (⋃ l, {w : FinitePlace F | 1 < w (z.val (ξ l))}).Finite := by
      refine Set.finite_iUnion fun l => ?_
      by_cases hl : z.val (ξ l) = 0
      · refine Set.finite_empty.subset fun w hw => ?_
        have hlt : (1 : ℝ) < w (z.val (ξ l)) := hw
        rw [hl, map_zero] at hlt
        exact absurd hlt (by norm_num)
      · exact (FinitePlace.hasFiniteMulSupport hl).subset fun w hw => ne_of_gt hw
    refine hfin.subset fun w hw => ?_
    obtain ⟨l, hl⟩ := hw o h_step_hyp_7720
    rw [h_coeff_ne_hyp, map_one] at hl
    exact Set.mem_iUnion.2 ⟨l, hl⟩
  have hcmp := witt_subspace_prop_of_inf_place_fin_place_lem_8
    (fun β : Option (ConvexMeasureNs564 g Φ c U T) => β.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1))
    (fun (β : Option (ConvexMeasureNs564 g Φ c U T)) (_ : Unit) => β.elim 1 fun β => z.val β.1.1) a b
    (fun f : Y => z.val (matrixDetDef_46 Φ (matrixLinearDef_1036 f.1))) (fun f m => z.val (matrixLinearDef_1036 f.1 m)) a' b' h_step_hyp_36870 hyA
    (fun v => Real.log ((((r : ℝ) + 2) * 2 ^ g * ν v.1 ^ g) ^ Φ.n)) (fun w => Real.log (ν w.1 ^ (g * Φ.n)))
    h_fin_place_log_eq_hyp_10 PolynomialRingsNs1260 h_abs_eq_hyp_18 ha' (fun w => by convert hb' w)
  have h_step_hyp_47076 := h_step_hyp_39358 a' b'
  have supp_coeff_le_of_mvpoly_poly_lem_80 := PolynomialRingsNs1850.fin_place_ideal_norm_le_of_sum_lem ω (fun l => z.val (ξ l)) o h_coeff_ne_hyp h_step_hyp_7720 PolynomialRingsNs1260 fun w h => h
  have h_le_hyp_350 : 0 ≤ ω.IsPrimeSpectrumIdealNormIdealExistsPred14 (fun l => z.val (ξ l)) := by
    have h := PolynomialRingsNs1850.fin_place_ideal_norm_le_of_sum_lem ω (fun l => z.val (ξ l)) o h_coeff_ne_hyp h_step_hyp_7720 (fun _ => False)
      fun w h => h.elim
    simpa using h
  set C₀ : ℝ := Real.log ((r : ℝ) + 2) + g * Real.log 2 with hC₀
  have h_abs_hyp_36 : ∀ v : InfinitePlace F, (v.mult : ℝ) * Real.log ((((r : ℝ) + 2) * 2 ^ g * ν v.1 ^ g) ^ Φ.n) =
      (v.mult : ℝ) * (Φ.n * C₀) + (Φ.n * g) * ((v.mult : ℝ) * Real.log (ν v.1)) := by
    intro v
    have h_lt_hyp_468 : ν v.1 ≠ 0 := by linarith [h_le_hyp_8874 v.1]
    rw [Real.log_pow, Real.log_mul (by positivity) (pow_ne_zero _ h_lt_hyp_468), Real.log_mul (by positivity)
      (by positivity), Real.log_pow, Real.log_pow, hC₀]
    ring
  have h_le_hyp_14488 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log ((((r : ℝ) + 2) * 2 ^ g * ν v.1 ^ g) ^ Φ.n) =
      finrank ℚ F * (Φ.n * C₀) + (Φ.n * g) * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (ν v.1) := by
    rw [Finset.sum_congr rfl fun v _ => h_abs_hyp_36 v, Finset.sum_add_distrib, inf_place_ideal_norm_exists_of_sum_lem, ← Finset.mul_sum]
  have h_le_hyp_9416 : ∑ᶠ w : FinitePlace F, Real.log (ν w.1 ^ (g * Φ.n)) =
      (g * Φ.n) * ∑ᶠ w : FinitePlace F, Real.log (ν w.1) := by
    simp_rw [Real.log_pow]
    rw [mul_finsum]
    push_cast
    rfl
  set Hc : ℝ := ∑ j, logHeight₁ (z.val (algebraMap k K (c j))) with h_ne_zero_hyp_124
  have hsum : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (ν v.1) + ∑ᶠ w : FinitePlace F, Real.log (ν w.1) =
      Hc := fin_place_log_height_eq_of_inf_place_lem_2 (F := F) fun j => z.val (algebraMap k K (c j))
  have h_le_hyp_8412 : 0 ≤ Hc := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  have h4 : (4 * (Φ.n * g) : ℝ) ≤ G' g := by
    exact_mod_cast (polynomial_rings_le_lem_278 hG hn).trans (abelian_heights_le_lem_1150 matrix_eq_zero_lem_168 (i := 5) (by norm_num) g)
  have h_le_hyp_13138 : (1 : ℝ) ≤ G' g := by
    have h : g ≤ G' g := abelian_heights_le_lem_1150 matrix_eq_zero_lem_168 (i := 0) (by norm_num) g
    have : 1 ≤ G' g := by omega
    exact_mod_cast this
  have IsPolyCoeffNatDegLePred6 : (2 * (finrank ℚ F * (Φ.n * (g + 1 + g))) : ℝ) ≤ G' (g + finrank ℚ F) := by
    exact_mod_cast (witt_subspace_le_lem_688 hG hn (d := finrank ℚ F)).trans
      (abelian_heights_le_lem_1150 matrix_eq_zero_lem_168 (i := 8) (by norm_num) _)
  have h_le_hyp_8088 : C₀ ≤ g + 1 + g := by
    have h1 : Real.log ((r : ℝ) + 2) ≤ r + 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < r + 2 by positivity); linarith
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    have hr' : (r : ℝ) + 1 ≤ g := by exact_mod_cast hr
    have h3 : (g : ℝ) * Real.log 2 ≤ g := by nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]
    rw [hC₀]; linarith
  have val_fld_5668 := discr_log_abs_le_lem_26 F
  have h_mvpoly_poly_hyp_58 : (finrank ℚ F : ℝ) * (Φ.n * C₀) ≤ G' (g + finrank ℚ F) / 2 * (1 + Real.log |(discr F : ℝ)|) := by
    have val_fld_5594 : 0 ≤ C₀ := by
      rw [hC₀]
      have := Real.log_nonneg (show (1 : ℝ) ≤ r + 2 by linarith [(r.cast_nonneg : (0 : ℝ) ≤ r)])
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
      positivity
    have e1 : (finrank ℚ F : ℝ) * (Φ.n * C₀) ≤ finrank ℚ F * (Φ.n * (g + 1 + g)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonneg_left h_le_hyp_8088 (Nat.cast_nonneg _)
    have e2 : (0 : ℝ) ≤ G' (g + finrank ℚ F) := Nat.cast_nonneg _
    nlinarith
  have h_le_hyp_12568 : (Φ.n * g : ℝ) * Hc ≤ G' g / 4 * Hc := by
    apply mul_le_mul_of_nonneg_right _ h_le_hyp_8412
    linarith
  have h_step_hyp_42734 : ω.IsPrimeSpectrumIdealNormIdealExistsPred14 (fun l => z.val (ξ l)) ≤ G' g * ω.IsPrimeSpectrumIdealNormIdealExistsPred14 (fun l => z.val (ξ l)) := by
    nlinarith
  have h_eq_hyp_7670 : (0 : ℝ) ≤ G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by positivity
  unfold PolynomialRingsNs1216.mvpolyPolyDef_786
  rw [h_le_hyp_14488, h_le_hyp_9416] at hcmp
  have h_step_hyp_16344 : (Φ.n * g : ℝ) * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (ν v.1) +
      (g * Φ.n) * ∑ᶠ w : FinitePlace F, Real.log (ν w.1) = (Φ.n * g) * Hc := by
    rw [← hsum]; ring
  nlinarith


end Corollaries.LogCotangent
