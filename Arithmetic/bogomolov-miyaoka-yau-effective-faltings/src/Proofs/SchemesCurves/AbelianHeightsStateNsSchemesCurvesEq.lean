import Proofs.CoreArithmetic.AbelianHeightsStateNsCoreArithmeticStruct36

noncomputable section

namespace Arithmetic2.SmoothCurve.AbelianHeightsStateNs



namespace SchemesCurvesNs890
open CategoryTheory AlgebraicGeometry

theorem schemes_curves_eq_of_scheme_lem_404 (matrixLinearDef_1286 : SchemesCurvesNs258) {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L]
    {p : Spec (.of L) ⟶ X} {f : X.functionField} {z z' : L} (h : Value2 p f z) (h' : Value2 p f z') :
    z = z' := by
  obtain ⟨⟨ψ, hψ, -⟩, -⟩ := matrixLinearDef_1286 X L p
  obtain ⟨a, rfl⟩ := (hψ f z).1 h
  obtain ⟨b, rfl⟩ := (hψ f z').1 h'
  rfl

theorem schemes_curves_prop_lem_6 (hG : CoreArithmeticStruct36) {E : Type} [Field E] [NumberField E] (C : SmoothCurve E) :
    Algebra.Transcendental E C.field := by
  obtain ⟨⟨x, hx, -⟩, -⟩ := (hG.words' E C).1
  exact Algebra.transcendental_def.mpr ⟨x, hx⟩

theorem SchemesCurvesStruct4 {Φ : SchemesCurvesNs914} (P : Φ.ArtinGaloisNs1844) : Algebra.FiniteType P.A P.B :=
  HasRingHomProperty.appLE @LocallyOfFiniteType Φ.π inferInstance ⟨P.V, P.val_fld_1762⟩
    ⟨P.U, P.affine⟩ P.le

theorem mvpolyPolyDegDef {K : Type} [Field K] (x y d ε κ : K) (m : ℕ) (hd : d ≠ 0) (hε : ε ≠ 0)
    (hκ : κ ≠ 0) :
    x * κ ^ m * (y / (d * ε * κ)) ^ m = x * ε⁻¹ ^ m * (y / d) ^ m := by
  rw [div_pow, div_pow, mul_pow, mul_pow, inv_pow]
  field_simp

end SchemesCurvesNs890

theorem schemes_curves_exists_lem_6 : IsCoreArithmeticEqPred342 := by
  intro hG hCD h_step_hyp_41126 hL h_subset_hyp_122 h_eq_hyp_6948 val_fld_5846 h_step_hyp_46990 h_le_hyp_12420 h_mem_hyp_2840 Φ P n m N h_le_hyp_9956
  classical
  have IsPolyCoeffNatDegLePred6 : ∀ l, ∃ ArtinGaloisNs2240, IsMvpolyPolyLogExistsPred16 P.A (P.u l) (P.δ (P.u l)) ArtinGaloisNs2240 :=
    fun l => hCD P.A P.B P.δ P.val_fld_5656 (P.u l)
  choose CombinatoricsGraphNs1088 h_tot_deg_le_hyp_6 using IsPolyCoeffNatDegLePred6
  have h_step_hyp_19934 : ∀ a : P.g, IsRigid P.B (a : P.A) := fun a => h_mem_hyp_2840 Φ P.toArtinGaloisNs1844 a h_le_hyp_9956 fun τ hτ =>
    (P.smooth τ (Φ.T.basicOpen_le _ hτ)).2 ⟨a, a.2, hτ⟩
  have h_eq_hyp_7622 := fun (l : Fin P.n) (a : P.g) => h_step_hyp_41126 P.A P.B a a (P.u l) (P.δ (P.u l)) (CombinatoricsGraphNs1088 l) n
    (SchemesCurvesNs890.SchemesCurvesStruct4 P.toArtinGaloisNs1844) (h_tot_deg_le_hyp_6 l) (h_step_hyp_19934 a)
  choose ch hch using h_eq_hyp_7622
  obtain ⟨M', hM'⟩ := hL P.n m N
  have : Fintype P.g := P.finite.fintype
  refine ⟨P.n * Fintype.card P.g + ∑ l, CombinatoricsGraphNs1088 l, ∑ l, ∑ a : P.g, ch l a, M', ?_⟩
  intro E _ _ φ τ κ z G sumDef_264 h_step_hyp_52800
  by_cases hU : sum_eq_lem_44 φ.q ∈ P.U
  swap
  · refine ⟨∅, by simp, by simp, ?_⟩
    intro β η η' _ hb _
    exact absurd hb.1 hU
  obtain ⟨t, ρ, hres⟩ := (h_step_hyp_46990 Φ E φ P.toArtinGaloisNs1844).1 hU
  obtain ⟨hgen, -⟩ := (h_step_hyp_46990 Φ E φ P.toArtinGaloisNs1844).2 t ρ hres
  obtain ⟨⟨ψ, hψ, h_integrable_hyp_66⟩, -⟩ := h_subset_hyp_122 Φ.X φ.C.field φ.q
  have hc : Φ.c (sum_eq_lem_44 φ.q) ≠ 0 := (val_fld_5846 Φ _).1
  have h_step_hyp_13926 : IsUnitAt (sum_eq_lem_44 φ.q) (P.e / Φ.c (sum_eq_lem_44 φ.q)) := P.unit _ hU
  set ε := ψ ⟨P.e / Φ.c (sum_eq_lem_44 φ.q), h_step_hyp_13926.2.1⟩ with h_step_hyp_16728
  have hε : ε ≠ 0 := (h_integrable_hyp_66 _).2 h_step_hyp_13926
  have hκ : κ ≠ 0 := by
    rintro rfl
    exact sumDef_264.1 (zero_smul _ _)
  have core_arithmetic_eq_lem_15176 : ∀ b, ∃ h, ψ ⟨P.ι b, h⟩ = ρ b := fun b => (hψ _ _).1 (hres.2.2 b)
  have hD : ∀ l, KaehlerDifferential.D E φ.C.field (ρ (P.u l)) =
      (ρ (P.δ (P.u l)) * ε * κ) • KaehlerDifferential.D E φ.C.field τ := by
    intro l
    obtain ⟨h1, e1⟩ := core_arithmetic_eq_lem_15176 (P.δ (P.u l))
    have h_step_hyp_49996 : Φ.WittSubspaceWeightsNs (Φ.c (sum_eq_lem_44 φ.q)) (P.ι (P.u l))
        (P.ι (P.δ (P.u l)) * (P.e / Φ.c (sum_eq_lem_44 φ.q))) := by
      unfold SchemesCurvesNs914.WittSubspaceWeightsNs
      rw [P.slope (P.u l)]
      congr 1
      field_simp
    have zmodDef_48 : Value2 φ.q (P.ι (P.δ (P.u l)) * (P.e / Φ.c (sum_eq_lem_44 φ.q))) (ρ (P.δ (P.u l)) * ε) :=
      (hψ _ _).2 ⟨mul_mem h1 h_step_hyp_13926.2.1, by
        rw [show (⟨_, mul_mem h1 h_step_hyp_13926.2.1⟩ : localRing (sum_eq_lem_44 φ.q)) =
          ⟨_, h1⟩ * ⟨_, h_step_hyp_13926.2.1⟩ from rfl, map_mul, e1]⟩
    rw [sumDef_264.2 _ _ _ _ h_step_hyp_49996 (hres.2.2 _) zmodDef_48, smul_smul]
  have matrix_linear_mem_lem_1702 := SchemesCurvesNs890.schemes_curves_prop_lem_6 hG φ.C
  let cell : Fin P.n × P.g → φ.C.field × φ.C.field × E := fun p =>
    (ρ (P.u p.1), ρ (P.δ (P.u p.1)) * ε * κ, t p.2)
  let S := (Finset.univ : Finset (Fin P.n × P.g)).filter
    (fun p => ρ (P.δ (P.u p.1)) ≠ 0 ∧ t p.2 ≠ 0)
  refine ⟨S.image cell, ?_, ?_, ?_⟩
  · refine (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans ?_
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    exact Nat.le_add_right _ _
  · intro w hw
    obtain ⟨⟨l, a⟩, hp, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨-, hd, core_arithmetic_prop_lem_2528⟩ := Finset.mem_filter.1 hp
    refine ⟨hD l, mul_ne_zero (mul_ne_zero hd hε) hκ, ?_, core_arithmetic_prop_lem_2528, ?_⟩
    · refine ((h_tot_deg_le_hyp_6 l E φ.C.field t ρ hgen hd).2).trans ?_
      refine (Finset.single_le_sum (f := CombinatoricsGraphNs1088) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ l)).trans ?_
      exact Nat.le_add_left _ _
    · refine (hch l a E φ.C.field t ρ z G matrix_linear_mem_lem_1702 hgen hd core_arithmetic_prop_lem_2528 h_step_hyp_52800).trans ?_
      have h0 : (0 : ℝ) ≤ logHeightSuppCoeffDef G + Module.finrank ℚ E := by
        unfold logHeightSuppCoeffDef
        have := Finset.sum_nonneg (s := G.support) fun m _ => Height.zero_le_logHeight₁ (G.coeff m)
        positivity
      refine mul_le_mul_of_nonneg_right ?_ h0
      have : ch l a ≤ ∑ l, ∑ a : P.g, ch l a :=
        (Finset.single_le_sum (f := fun a => ch l a) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ a)).trans
          (Finset.single_le_sum (f := fun l => ∑ a : P.g, ch l a) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ l))
      exact_mod_cast this
  · intro β η η' hβ hb val_fld_128
    obtain ⟨w, h_step_hyp_55350, hw⟩ := hb.2 _ (Set.mem_insert _ _)
    have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ b, P.ι b ∈ P.wittSubspaceDef_970 → ρ b ∈ β N := by
      intro b hb'
      obtain ⟨y, hy, hvy⟩ := hb.2 _ (Set.mem_insert_of_mem _ hb')
      rwa [SchemesCurvesNs890.schemes_curves_eq_of_scheme_lem_404 h_subset_hyp_122 (hres.2.2 b) hvy]
    have hwe : w = η' * ε⁻¹ ^ m := by
      obtain ⟨h1, e1⟩ := (hψ _ _).1 val_fld_128
      obtain ⟨h2, e2⟩ := (hψ _ _).1 hw
      have he : P.e ≠ 0 := by
        intro h0
        exact h_step_hyp_13926.1 (by rw [h0, zero_div])
      have hinv : ψ ⟨(P.e / Φ.c (sum_eq_lem_44 φ.q))⁻¹, h_step_hyp_13926.2.2⟩ = ε⁻¹ := by
        refine eq_inv_of_mul_eq_one_right ?_
        rw [h_step_hyp_16728, ← map_mul, ← map_one ψ]
        congr 1
        exact Subtype.ext (mul_inv_cancel₀ h_step_hyp_13926.1)
      have hsplit : (⟨η / P.e ^ m, h2⟩ : localRing (sum_eq_lem_44 φ.q)) =
          ⟨η / Φ.c (sum_eq_lem_44 φ.q) ^ m, h1⟩ * ⟨(P.e / Φ.c (sum_eq_lem_44 φ.q))⁻¹, h_step_hyp_13926.2.2⟩ ^ m := by
        apply Subtype.ext
        change η / P.e ^ m = η / Φ.c (sum_eq_lem_44 φ.q) ^ m * ((P.e / Φ.c (sum_eq_lem_44 φ.q))⁻¹) ^ m
        rw [inv_div, div_pow]
        field_simp
      rw [← e2, hsplit, map_mul, map_pow, e1, hinv]
    obtain ⟨h_step_hyp_39522, -⟩ := hres.2.1 0
    obtain ⟨a, ha, hab⟩ := (P.smooth _ h_step_hyp_39522).1 (h_le_hyp_12420 Φ E φ).2
    obtain ⟨χ, hχ⟩ := ((h_eq_hyp_6948 Φ.T P.V E).1 φ.t).1 h_step_hyp_39522
    have core_arithmetic_prop_lem_2528 : t a ≠ 0 := by
      rw [← ((hχ a).1 (t a)).1 (hres.2.1 a)]
      exact (hχ a).2.2 hab
    have h_supp_subset_hyp_14 : ∀ x : P.A, ρ (algebraMap P.A P.B x) = algebraMap E φ.C.field (t x) :=
      fun x => RingHom.congr_fun hgen.1 x
    set e : Fin P.n → φ.C.field := fun l => ρ (P.δ (P.u l)) with h_step_hyp_48986
    have hsa : algebraMap E φ.C.field (t a) = ∑ l, ρ (P.h a l) * e l := by
      rw [← h_supp_subset_hyp_14, P.eq' a ha, map_sum]
      simp only [map_mul, h_step_hyp_48986]
    have artin_galois_eq_lem_9628 : ∀ l, ρ (P.u l) = ∑ l', ρ (P.γ l l') * e l' := by
      intro l
      conv_lhs => rw [P.eq l]
      rw [map_sum]
      simp only [map_mul, h_step_hyp_48986]
    have coeff_ne_zero_of_val_lem : e ≠ 0 := by
      intro h0
      apply core_arithmetic_prop_lem_2528
      apply (algebraMap E φ.C.field).injective
      rw [hsa, map_zero]
      simp [h0]
    obtain ⟨l, h_le_hyp_4608, hl⟩ := (hM' φ.C.field β e hβ).2 coeff_ne_zero_of_val_lem
    refine ⟨cell (l, ⟨a, ha⟩), Finset.mem_image_of_mem _ (Finset.mem_filter.2
      ⟨Finset.mem_univ _, h_le_hyp_4608, core_arithmetic_prop_lem_2528⟩), ?_, ?_, ?_⟩
    · exact hβ.mono N M' (supp_coeff_le_of_mvpoly_poly_lem_80 _ ⟨_, Or.inl (Or.inl ⟨l, rfl⟩), rfl⟩)
    · have key := hl (fun l' => ρ (P.γ l l')) w
        (fun l' => supp_coeff_le_of_mvpoly_poly_lem_80 _ ⟨_, Or.inl (Or.inr ⟨(l, l'), rfl⟩), rfl⟩) h_step_hyp_55350
      rw [← artin_galois_eq_lem_9628, hwe] at key
      convert key using 1
      exact SchemesCurvesNs890.mvpolyPolyDegDef _ _ _ _ _ _ h_le_hyp_4608 hε hκ
    · have key := hl (fun l' => ρ (P.h a l')) w
        (fun l' => supp_coeff_le_of_mvpoly_poly_lem_80 _ ⟨_, Or.inr ⟨a, ha, l', trivial, rfl⟩, rfl⟩) h_step_hyp_55350
      rw [← hsa, hwe] at key
      convert key using 1
      exact SchemesCurvesNs890.mvpolyPolyDegDef _ _ _ _ _ _ h_le_hyp_4608 hε hκ

end Arithmetic2.SmoothCurve.AbelianHeightsStateNs
