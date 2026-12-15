module
public import Proofs.ArtinGalois.LocMvpolyPolyPrime
public import Proofs.CombinatoricsGraph.LocCoreArithmeticNs3732
public import Proofs.WittSubspace.LocDataMvpolyPolyEq
public import Proofs.PolynomialRings.LocPolynomialRings598

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.Loc.Sized2
open WittSubspaceDataNs PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.Core

theorem witt_subspace_prop_of_mvpoly_poly_lem_26 (h_step_hyp_20206 : IsMvpolyPolyPropPred194) {γ σ ν η ζ φ : Type} [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] [Fintype φ]
    (𝒜 : WittSubspaceNs1056 γ (σ ⊕ ν) η ζ φ) {δ n coreArithmeticDef_2748 inf_place_fld_8 k IsArtinGaloisLtPred82 combinatoricsGraphDef_556 k' κ m J₀' Q' J₀ Q : ℕ} (hn : 0 < n) (hk : 0 < k) (h_nat_deg_eq_hyp : 𝒜.W.natDegree ≤ δ)
    (h_step_hyp_32698 : ∀ f i, (𝒜.witt_subspace_eq_lem_2366 f i).natDegree ≤ δ) (h_step_hyp_61688 : IsMvpolyPolyPrimeEqPred4 δ n coreArithmeticDef_2748)
    {D' : Option φ → MvPolynomial (γ ⊕ (σ ⊕ ArtinGaloisStruct252 ν ζ φ δ)) ℤ} {M N : Option φ → ℕ}
    {b' : ∀ f, Fin (M f) → MvPolynomial (γ ⊕ (σ ⊕ ArtinGaloisStruct252 ν ζ φ δ)) ℤ}
    (h_eq_hyp_6184 : ∀ f, IsArtinGaloisPropPred28 (mvpolyPolyDef_878 𝒜 δ f) (coreArithmeticDef_2748 * inf_place_fld_8) (linear_recurrence_eq_lem_500 coreArithmeticDef_2748 inf_place_fld_8 k) (D' f) (N f) (b' f))
    (hF : ∀ g, IsMvpolyPolyPropPred92 𝒜 δ k (coreArithmeticDef_2748 * inf_place_fld_8) (N (some g)) g (D' (some g)) (b' (some g)) IsArtinGaloisLtPred82)
    (hI : IsMvpolyPolyPropPred100 𝒜 δ k (N none) (D' none) (b' none) combinatoricsGraphDef_556) (hk' : 2 * k + 2 * linear_recurrence_eq_lem_500 coreArithmeticDef_2748 inf_place_fld_8 k + 2 + IsArtinGaloisLtPred82 + combinatoricsGraphDef_556 ≤ k')
    (hS : ∀ (J : ℝ) (c : γ → ℤ), J₀ ≤ J → (∀ g, Q * artinGaloisDef (c g) ≤ J) → ArtinGaloisNs60 k' Q' J (mvpolyPolyDef_454 c X (mvpolyPolyDerivDef D' N)) ∧
      (∀ f w, ArtinGaloisNs60 k' Q' J (mvpolyPolyDef_454 c X (coreArithmeticDef_472 D' N M b' f w))) ∧ ∀ w, ArtinGaloisNs60 k' Q' J (mvpolyPolyDef_454 c X (ncard_abs_lt_of_card_lem D' N M w)))
    (h_le_hyp_8720 : IsMvpolyPolyLogHeightNeZeroPred8 σ (ArtinGaloisStruct252 ν ζ φ δ) (ArtinGaloisNs64 σ φ M) (Option φ) n k' κ m J₀' Q') (hJ₀ : J₀' + 2 * k + 2 * Q' * combinatoricsGraphDef_556 + 1 ≤ J₀)
    (hQ : 2 * Q' * combinatoricsGraphDef_556 + 1 ≤ Q) : WittSubspaceNs38.IsLogHeightGaloisPrimeNeZeroPred2 𝒜 δ n (δ * (δ + 1) ^ 4 * (coreArithmeticDef_2748 + 1)) inf_place_fld_8 k κ m J₀ Q := by
  classical
  let h_step_hyp_30012 : Option (Option φ) → ArtinGaloisNs64 σ φ M → MvPolynomial (γ ⊕ (σ ⊕ ArtinGaloisStruct252 ν ζ φ δ)) ℤ := fun o =>
    o.elim (coreArithmeticDef_472 D' N M b' none) fun o' => o'.elim (ncard_abs_lt_of_card_lem D' N M) fun g => coreArithmeticDef_472 D' N M b' (some g)
  let h_step_hyp_27344 : Option (Option φ) → ArtinGaloisStruct252 ν ζ φ δ := fun o =>
    o.elim (.inr (.inr (none, .inr (.inr 1)))) fun o' => o'.elim (.inr (.inl ())) fun g => .inr (.inr (some g, .inr (.inr 1)))
  intro J c t CoreArithmeticNs3780 matrix_eq_zero_lem_168 hc h_step_hyp_57534 h_step_hyp_7972 hD0 hsep hM hMb L _ _ _ ϑ Ps cls w τ h_step_hyp_49662 hWs h_step_hyp_21860 val_fld_2606 hbv hPs h_sum_hyp_22 h_step_hyp_9278 hyv witt_subspace_prop_lem_538
    h_eq_hyp_1620 sumDef_264
  replace hS := hS J c matrix_eq_zero_lem_168 hc
  have hJ' := (Nat.cast_le.2 hJ₀).trans matrix_eq_zero_lem_168
  have hQ' := (Nat.cast_le (α := ℝ)).2 hQ
  push_cast at hJ' hQ'
  generalize (Q : ℝ) = CoreArithmeticNs842 at hc hyv witt_subspace_prop_lem_538 hQ'
  have h_le_hyp_5314 : (0 : ℝ) ≤ J₀' := Nat.cast_nonneg _
  have h_deriv_ne_zero_hyp_2 : (0 : ℝ) ≤ Q' * combinatoricsGraphDef_556 := by positivity
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hJ1 : 1 ≤ J := by linarith
  have h_lt_hyp_1466 : 0 ≤ J := by linarith
  have h_step_hyp_9322 : 1 ≤ CoreArithmeticNs842 := by linarith
  have h_lt_hyp_742 : 0 < CoreArithmeticNs842 := by linarith
  have h_step_hyp_17692 : ∀ g, artinGaloisDef (c g) ≤ J := fun g =>
    le_trans (le_mul_of_one_le_left (Real.log_nonneg (le_max_left _ _)) h_step_hyp_9322) (hc g)
  have h_step_hyp_29500 : ArtinGaloisStruct162 𝒜 δ k J c t L ϑ := ⟨⟨h_nat_deg_eq_hyp, h_step_hyp_32698⟩, ⟨hJ1, h_step_hyp_17692, h_step_hyp_7972⟩, ⟨h_step_hyp_57534, hD0, hsep⟩, ⟨h_step_hyp_49662, hWs, h_step_hyp_21860, val_fld_2606⟩, hbv⟩
  have hY := fun g : φ => hF g J c t L ϑ (Ps.filter fun q => cls q = g) w h_step_hyp_29500
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q _ _ => Real.log_natCast_nonneg _).trans
      h_sum_hyp_22) (fun q hq => by obtain ⟨hq', rfl⟩ := Finset.mem_filter.1 hq; exact h_step_hyp_9278 q hq')
  choose IsArtinGaloisExistsPred140 h_log_height_hyp_42 h_step_hyp_36436 h_mem_hyp_1488 h_step_hyp_62276 using hY
  set h := J / CoreArithmeticNs842 with hh
  have infPlaceFinPlaceDiscrDef : 0 ≤ h := div_nonneg h_lt_hyp_1466 h_lt_hyp_742.le
  obtain ⟨CoreArithmeticStruct12, h_step_hyp_17954, h_step_hyp_9034, h_step_hyp_1690, h_step_hyp_2504⟩ := hI J c t L ϑ τ h h_step_hyp_29500 infPlaceFinPlaceDiscrDef (fun i => log_exp_le_lem_92 h_lt_hyp_742 (hyv i))
    (fun i => log_exp_le_lem_92 h_lt_hyp_742 (witt_subspace_prop_lem_538 i))
  let t' : σ ⊕ ArtinGaloisStruct252 ν ζ φ δ → ℚ :=
    Sum.elim (fun l => t (.inl l)) (Sum.elim (fun l => t (.inr l)) (Sum.elim (fun _ => 1) fun s => s.1.elim CoreArithmeticStruct12 IsArtinGaloisExistsPred140 s.2))
  have h_step_hyp_2064 : t' ∘ core_arithmetic_eq_lem_15082 = t := by funext l; rcases l with l | l <;> rfl
  have h_step_hyp_54848 : ∀ f, mvpolyPolyDef_454 c t' (D' f) ≠ 0 := fun f => by
    cases f with
    | none => exact (h_step_hyp_2504 t' h_step_hyp_2064 fun _ => rfl).1
    | some g => exact (h_step_hyp_62276 g t' h_step_hyp_2064 fun _ => rfl).1
  have hu : t' (.inr (.inr (.inl ()))) = 1 := rfl
  have hden : mvpolyPolyDef_454 c t' (mvpolyPolyDerivDef D' N) ≠ 0 := by
    rw [prod_eq_lem_130, hu, one_mul]
    exact Finset.prod_ne_zero_iff.2 fun f _ => pow_ne_zero _ (h_step_hyp_54848 f)
  have h_eq_hyp_5340 : 0 < 𝒜.W.natDegree := by
    rcases Nat.eq_zero_or_pos 𝒜.W.natDegree with h0 | h0
    · exfalso
      rw [Polynomial.eq_one_of_monic_natDegree_zero 𝒜.monic.1 h0] at val_fld_2606
      simp [zmodDef_250] at val_fld_2606
    · exact h0
  have h_le_hyp_916 : (k : ℝ) ≤ k' := by exact_mod_cast (by omega : k ≤ k')
  refine h_le_hyp_8720 J t' (mvpolyPolyDef_454 c X (mvpolyPolyDerivDef D' N)) (fun o w => mvpolyPolyDef_454 c X (h_step_hyp_30012 o w)) h_step_hyp_27344
    (fun q => if q ∈ Ps then some (cls q) else none) CoreArithmeticNs3780 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hM ?_ ?_
  · linarith
  · rintro (l | l | ⟨⟩ | ⟨_ | g, v⟩)
    · exact (h_step_hyp_7972 (.inl l)).trans (mul_le_mul_of_nonneg_right h_le_hyp_916 h_lt_hyp_1466)
    · exact (h_step_hyp_7972 (.inr l)).trans (mul_le_mul_of_nonneg_right h_le_hyp_916 h_lt_hyp_1466)
    · show Height.logHeight₁ (1 : ℚ) ≤ _
      rw [Height.logHeight₁_one]
      positivity
    · exact (h_step_hyp_17954 v).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : combinatoricsGraphDef_556 ≤ k')) h_lt_hyp_1466)
    · exact (h_log_height_hyp_42 g v).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : IsArtinGaloisLtPred82 ≤ k')) h_lt_hyp_1466)
  · exact hS.1
  · rintro (_ | _ | g) w'
    exacts [hS.2.1 none w', hS.2.2 w', hS.2.1 (some g) w']
  · rw [mvpoly_poly_eq_lem_1094]
    exact hden
  · rintro (_ | _ | g)
    · exact h_step_hyp_9034
    · exact one_ne_zero
    · exact h_step_hyp_36436 g
  · intro q w'
    rw [mvpoly_poly_eq_lem_1094, mvpoly_poly_eq_lem_1094]
    by_cases hq : q ∈ Ps
    · simp only [hq, ↓reduceIte]
      rcases w' with s | l
      · show 0 ≤ padicValRat q (mvpolyPolyDef_454 c t' (coreArithmeticDef_472 D' N M b' (some (cls q)) (.inl s)) / mvpolyPolyDef_454 c t' (mvpolyPolyDerivDef D' N))
        rw [witt_subspace_eq_lem_2500 D' N M b' c t' hu h_step_hyp_54848]
        split_ifs with hs
        · obtain ⟨g', a⟩ := s
          simp only at hs
          subst hs
          exact (h_step_hyp_62276 (cls q) t' h_step_hyp_2064 fun _ => rfl).2 q (Finset.mem_filter.2 ⟨hq, rfl⟩) a
        · simp
      · show 0 ≤ padicValRat q (mvpolyPolyDef_454 c t' 0 / _)
        simp
    · simp only [hq, ↓reduceIte]
      rcases w' with s | l | u
      · show 0 ≤ padicValRat q (mvpolyPolyDef_454 c t' 0 / _)
        simp
      · show 0 ≤ padicValRat q (mvpolyPolyDef_454 c t' (ncard_abs_lt_of_card_lem D' N M (.inr (.inl l))) / _)
        rw [witt_subspace_eq_lem_1014 D' N M c t' hden]
        exact hPs q hq l
      · show 0 ≤ padicValRat q (mvpolyPolyDef_454 c t' (ncard_abs_lt_of_card_lem D' N M (.inr (.inr ()))) / _)
        rw [witt_subspace_eq_lem_338 D' N M c t' hu hden]
        simp
  · have h_step_hyp_11992 : 2 * ((Q' : ℝ) * combinatoricsGraphDef_556) ≤ CoreArithmeticNs842 := by linarith
    have e2 : h * CoreArithmeticNs842 = J := by rw [hh]; field_simp
    have hQe : (Q' : ℝ) * (combinatoricsGraphDef_556 * (h + 1)) ≤ J :=         by nlinarith [mul_le_mul_of_nonneg_left h_step_hyp_11992 infPlaceFinPlaceDiscrDef]
    intro w'
    rw [mvpoly_poly_eq_lem_1094, mvpoly_poly_eq_lem_1094]
    have hbound : |((mvpolyPolyDef_454 c t' (h_step_hyp_30012 none w') / mvpolyPolyDef_454 c t' (mvpolyPolyDerivDef D' N) : ℚ) : ℝ)| ≤ Real.exp (combinatoricsGraphDef_556 * (h + 1)) := by
      rcases w' with s | l
      · show |((mvpolyPolyDef_454 c t' (coreArithmeticDef_472 D' N M b' none (.inl   s)) / mvpolyPolyDef_454 c t' (mvpolyPolyDerivDef D' N) : ℚ) : ℝ)| ≤ _
        rw [witt_subspace_eq_lem_2500 D' N M b' c t' hu h_step_hyp_54848]
        split_ifs with hs
        · obtain ⟨g', a⟩ := s
          simp only at hs
          subst hs
          exact (h_step_hyp_2504 t' h_step_hyp_2064 fun _ => rfl).2          a
        · simp only [Rat.cast_zero, abs_zero]
          positivity
      · show |((mvpolyPolyDef_454 c t' 0 / _ : ℚ) : ℝ)| ≤ _
        simp only [map_zero, zero_div, Rat.cast_zero,        abs_zero]
        positivity
    have hmax : max 1 |((mvpolyPolyDef_454 c t' (h_step_hyp_30012 none w')      / mvpolyPolyDef_454 c t' (mvpolyPolyDerivDef D' N) : ℚ) : ℝ)| ≤ Real.exp (combinatoricsGraphDef_556 * (h + 1)) :=
      max_le (Real.one_le_exp (by positivity)) hbound
    calc (Q' : ℝ) * Real.log (max 1 |((mvpolyPolyDef_454 c t'          (h_step_hyp_30012 none w') / mvpolyPolyDef_454 c t' (mvpolyPolyDerivDef D' N) : ℚ) : ℝ)|)
        ≤ Q' * (combinatoricsGraphDef_556 * (h + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          calc _ ≤ Real.log (Real.exp (combinatoricsGraphDef_556 * (h +        1))) := Real.log_le_log (by positivity) hmax
            _ = _ := Real.log_exp _
      _ ≤ J := hQe
  · have hfin : ∑ᶠ q : Nat.Primes, (padicValRat q (t' (.inr (h_step_hyp_27344 (some (if q ∈ Ps then some (cls q) else none))))) : ℝ) *
        Real.log (q : ℕ) = ∑ q ∈ Ps, (padicValRat q (IsArtinGaloisExistsPred140 (cls q) (.inr (.inr 1))) : ℝ) * Real.log (q : ℕ) := by
      rw [finsum_eq_sum_of_support_subset _ (s := Ps) ?_]
      · refine Finset.sum_congr rfl fun q hq => ?_
        simp only [hq, ↓reduceIte]
        rfl
      · intro q hq
        rw [Function.mem_support] at hq
        by_contra hq'
        apply hq
        simp only [Finset.mem_coe] at hq'
        simp only [hq', ↓reduceIte]
        show (padicValRat q (1 : ℚ) : ℝ) * _ = 0
        simp
    rw [hfin]
    have h_abs_hyp_36 : ∀ q ∈ Ps, (matrix_linear_eventually_lem_124 (w q) q (𝒜.wittSubspaceDef_30 c t ϑ (cls q)) - 1 -
        if 𝒜.schemes_curves_eq_lem_2522 (cls q) then ((δ * (δ + 1) ^ 4 * (coreArithmeticDef_2748 + 1) : ℕ) : ℝ) * (inf_place_fld_8 + 1) else 0) * Real.log (q : ℕ) ≤
        (padicValRat q (IsArtinGaloisExistsPred140 (cls q) (.inr (.inr 1))) : ℝ) * Real.log (q : ℕ) := by
      intro q hq
      refine mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)
      have h1 := h_mem_hyp_1488 (cls q) q (Finset.mem_filter.2 ⟨hq, rfl⟩)
      refine le_trans ?_ h1
      have : (artinGaloisDef_152 δ (𝒜.schemes_curves_eq_lem_2522 (cls q)) : ℝ) * (((coreArithmeticDef_2748 * inf_place_fld_8 : ℕ) : ℝ) + 1) ≤
          if 𝒜.schemes_curves_eq_lem_2522 (cls q) then ((δ * (δ + 1) ^ 4 * (coreArithmeticDef_2748 + 1) : ℕ) : ℝ) * (inf_place_fld_8 + 1) else 0 := by
        unfold artinGaloisDef_152
        split_ifs
        · push_cast
          have hd : (0 : ℝ) ≤ δ * (δ + 1) ^ 4 := by positivity
          have hc0 : (0 : ℝ) ≤ coreArithmeticDef_2748 := Nat.cast_nonneg _
          have h_le_hyp_5262 : (0 : ℝ) ≤ inf_place_fld_8 := Nat.cast_nonneg _
          nlinarith [mul_nonneg hd hc0, mul_nonneg hd h_le_hyp_5262]
        · simp
      push_cast at this ⊢
      linarith
    have hsum := Finset.sum_le_sum h_abs_hyp_36
    have h_norm_lt_hyp_50 : 0 < ‖τ (𝒜.wittSubspaceDef_30 c t ϑ 𝒜.inf)‖ := norm_pos_iff.2 ((map_ne_zero τ).2 (hbv _))
    have h_step_hyp_52078 : 0 < |(CoreArithmeticStruct12 (.inr (.inr 1)) : ℝ)| := abs_pos.2 (by exact_mod_cast h_step_hyp_9034)
    have diff_on_diff_exists_lem_8 : Real.log |(CoreArithmeticStruct12 (.inr (.inr 1)) : ℝ)| ≤ Real.log 2 + Real.log ‖τ (𝒜.wittSubspaceDef_30 c t ϑ 𝒜.inf)‖ := by
      rw [← Real.log_mul two_ne_zero h_norm_lt_hyp_50.ne']
      exact Real.log_le_log h_step_hyp_52078 h_step_hyp_1690
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have h_lt_hyp_660 : (0 : ℝ) < k := by exact_mod_cast hk
    have core_arithmetic_eq_lem_1694 : 2 * (k : ℝ) ≤ k' := by exact_mod_cast (by omega : 2 * k ≤ k')
    have h_le_hyp_7954 : 2 * (k : ℝ) ≤ J := by linarith
    have log_height_le_lem_26 : J / k' ≤ J / (2 * k) := div_le_div_of_nonneg_left h_lt_hyp_1466 (by positivity) core_arithmetic_eq_lem_1694
    have h_le_hyp_1738 : J / (2 * k) = J / k - J / (2 * k) := by field_simp; ring
    have h1 : 1 ≤ J / (2 * k) := by rw [le_div_iff₀ (by positivity)]; linarith
    show J / k' ≤ _ - Real.log |((CoreArithmeticStruct12 (.inr (.inr 1)) : ℚ) : ℝ)|
    linarith
  · exact hMb.trans (mul_le_mul_of_nonneg_right h_le_hyp_916 h_lt_hyp_1466)
  · intro p _ hp h_not_hyp_164
    obtain ⟨Q₀, R, h_ne_zero_hyp_604, h_coeff_mem_hyp_6, hR⟩ := sumDef_264 p (by omega) h_not_hyp_164
    have hprime : ∀ f : Option φ, ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) Ω] [CharP Ω p]
        (x : ArtinGaloisNs1088 p (σ ⊕ ArtinGaloisStruct252 ν ζ φ δ) Ω) (r : ArtinGaloisNs1088 p (Fin (M f)) Ω), (mvpolyPolyDef_454 c x (D' f)).coeff 0 ≠ 0 →
        (∀ a, mvpolyPolyDef_454 c x (D' f) ^ N f * r a = mvpolyPolyDef_454 c x (b' f a)) →
        ∃ R' ∈ IsSubmoduleAbsLePred p (fun _ : Fin (M f) => n) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) 1 ((2 * linear_recurrence_eq_lem_500 coreArithmeticDef_2748 inf_place_fld_8 k + 2 : ℕ) : ℝ),
          ev _ _ (fun l => x (.inl l)) Q₀ = (x (artinGaloisDef_450 f (.inr (.inr 1)))).coeff 0 ^ p ^ (n - 1) * ev _ _ r R' :=
      fun f Ω _ _ _ _ x r hx hr => h_step_hyp_61688 γ σ ν η ζ φ 𝒜 inf_place_fld_8 k (M f) (N f) f (D' f) (b' f) c p Ω x r Q₀
        (R (f.getD 𝒜.inf)) hn h_eq_hyp_5340 (fun i => h_step_hyp_32698 _ i) (h_eq_hyp_6184 f) h_step_hyp_57534 (hR _).1 (hR _).2.1 (hR _).2.2 hx hr
    have hK1 : ((2 * linear_recurrence_eq_lem_500 coreArithmeticDef_2748 inf_place_fld_8 k + 2 : ℕ) : ℝ) ≤ k' := by exact_mod_cast (by omega : 2 * linear_recurrence_eq_lem_500 coreArithmeticDef_2748 inf_place_fld_8 k + 2 ≤ k')
    have hK2 : (k : ℝ) + 1 ≤ k' := by exact_mod_cast (by omega : k + 1 ≤ k')
    have h_mem_hyp_1784 : ∀ o : Option (Option φ), ∃ R' ∈ IsSubmoduleAbsLePred p (fun _ : ArtinGaloisNs64 σ φ M => n) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) 1 (k' : ℝ),
        IsMvpolyPolyPropPred24 p n (mvpolyPolyDef_454 c X (mvpolyPolyDerivDef D' N)) (fun w => mvpolyPolyDef_454 c X (h_step_hyp_30012 o w)) (h_step_hyp_27344 o) Q₀ R' := by
      rintro (_ | _ | g)
      · obtain ⟨R', h1, h2⟩ := witt_subspace_prop_of_prime_coeff_lem_2 D' N M b' c h_step_hyp_20206 n hn none Q₀ _ (hprime none)
        exact ⟨R', witt_subspace_mem_lem_394 hK1 h1, h2⟩
      · obtain ⟨R', h1, h2⟩ := witt_subspace_exists_of_prime_lem_8 D' N M c h_step_hyp_20206 n hn Q₀ k h_coeff_mem_hyp_6
        exact ⟨R', witt_subspace_mem_lem_394 hK2 h1, h2⟩
      · obtain ⟨R', h1, h2⟩ := witt_subspace_prop_of_prime_coeff_lem_2 D' N M b' c h_step_hyp_20206 n hn (some g) Q₀ _ (hprime (some g))
        exact ⟨R', witt_subspace_mem_lem_394 hK1 h1, h2⟩
    choose h_step_hyp_16494 h_step_hyp_1010 using h_mem_hyp_1784
    exact ⟨Q₀, h_step_hyp_16494, h_ne_zero_hyp_604, witt_subspace_mem_lem_394 h_le_hyp_916 h_coeff_mem_hyp_6, h_step_hyp_1010⟩

theorem witt_subspace_prop_of_mvpoly_poly_lem_234 {γ ι : Type} [Fintype γ] {F : MvPolynomial (γ ⊕ ι) ℤ} {s g Q T : ℕ} {J : ℝ} {c : γ → ℤ}
    (hF : WittSubspaceNs38.Bounded2 s F) (hγ : Fintype.card γ ≤ g) (hT : 2 * Q * s * (g + 1) ≤ T) (matrix_eq_zero_lem_168 : T ≤ J)
    (hc : ∀ x, T * artinGaloisDef (c x) ≤ J) : ArtinGaloisNs60 s Q J (mvpolyPolyDef_454 c X F) := by
  refine ⟨(mvpoly_poly_tot_deg_le_lem_132 c F).trans hF.1, fun a => ?_⟩
  have convexMeasureDef_642 : ∀ x, 0 ≤ artinGaloisDef (c x) := fun x => Real.log_nonneg (le_max_left _ _)
  have S0 : 0 ≤ ∑ x, artinGaloisDef (c x) := Finset.sum_nonneg fun x _ => convexMeasureDef_642 x
  have h₁ : artinGaloisDef ((mvpolyPolyDef_454 c (X : ι → MvPolynomial ι ℤ) F).coeff a) ≤ s + s * ∑ x, artinGaloisDef (c x) := by
    refine (Real.log_le_iff_le_exp (by positivity)).2 (max_le (Real.one_le_exp (by positivity))
      ((mvpoly_poly_coeff_le_lem_6 c F a).trans ?_))
    rw [Real.exp_add, Finset.mul_sum, Real.exp_sum]
    refine mul_le_mul ?_ (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun x _ => ?_) (by positivity) (by positivity)
    · rw [← mul_one (s : ℝ), Real.exp_nat_mul]
      exact le_trans (by exact_mod_cast hF.2) (pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp (1 : ℝ)]) s)
    · rw [Real.exp_nat_mul, artinGaloisDef, Real.exp_log (by positivity)]
      exact pow_le_pow_right₀ (le_max_left _ _) hF.1
  have hT' : (2 * Q * s * (g + 1) : ℝ) ≤ T := by exact_mod_cast hT
  have ConvexMeasureNs1902 : 0 ≤ J := (Nat.cast_nonneg T).trans matrix_eq_zero_lem_168
  have h₂ : T * ∑ x, artinGaloisDef (c x) ≤ (g + 1) * J := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_card_nsmul _ _ J fun x _ => hc x).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hγ.trans g.le_succ) ConvexMeasureNs1902
  have h₃ : 2 * Q * s * ∑ x, artinGaloisDef (c x) ≤ J := le_of_mul_le_mul_left
    (a := (g : ℝ) + 1) (by linarith [mul_le_mul_of_nonneg_right hT' S0]) (by positivity)
  have h₄ : (0 : ℝ) ≤ Q * s * g := by positivity
  linarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) Q)]

theorem mvpoly_poly_inj_le_lem_8 {ι : Type} (v : ι) : WittSubspaceNs38.Bounded2 1 (X v : MvPolynomial ι ℤ) :=
  ⟨(totalDegree_X v).le, (ArtinGaloisNs2960.mvpoly_poly_supp_eq_zero_lem_6 _ _).trans_le (by norm_num)⟩

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1020 {ι ι' : Type} (f : ι → ι') {g G : ℕ} (hG : g ≤ G) {P : MvPolynomial ι ℤ} (h : WittSubspaceNs38.Bounded2 g P) :
    WittSubspaceNs38.Bounded2 G (rename f P) := by
  refine (mvpolyPolyDef_126 ι').mono ⟨(totalDegree_rename_le f P).trans h.1, le_trans ?_ h.2⟩ hG
  conv_lhs => rw [P.as_sum, map_sum]
  refine (ArtinGaloisNs2960.sum_le_of_mvpoly_poly_lem_54 _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [rename_monomial, ArtinGaloisNs2960.mvpoly_poly_supp_eq_zero_lem_6]

theorem witt_subspace_prop_lem_886 {γ σ ν η ζ φ : Type} {𝒜 : WittSubspaceNs1056 γ (σ ⊕ ν) η ζ φ} {δ g G : ℕ} (h : WittSubspaceNs38.IsWittSubspaceEqPred650 g 𝒜) (hδ : δ ≤ g)
    (hG : g + 1 ≤ G) (f : Option φ) : (mvpolyPolyDef_878 𝒜 δ f).Bounded2 G := by
  obtain ⟨h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7⟩ := h
  have up : ∀ {q}, WittSubspaceNs38.PolynomialRingsNs1488 g q → WittSubspaceNs38.PolynomialRingsNs1488 G (q.map
      (rename (R := ℤ) (Sum.map (id : γ → γ) (core_arithmetic_eq_lem_15082 (σ := σ) (ν := ν) (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom) := fun hq =>
    ⟨Polynomial.natDegree_map_le.trans (hq.1.trans (by omega)), fun k => by
      rw [Polynomial.coeff_map]
      exact polynomial_rings_prop_of_mvpoly_poly_lem_1020 _ (by omega) (hq.2 k)⟩
  have var : ∀ v, WittSubspaceNs38.Bounded2 G (X v : MvPolynomial (γ ⊕ (σ ⊕ ArtinGaloisStruct252 ν ζ φ δ)) ℤ) := fun v =>
    (mvpolyPolyDef_126 _).mono (mvpoly_poly_inj_le_lem_8 v) (by omega)
  have new : ∀ v : Fin δ → γ ⊕ (σ ⊕ ArtinGaloisStruct252 ν ζ φ δ),
      WittSubspaceNs38.PolynomialRingsNs1488 G (∑ k : Fin δ, Polynomial.C (X (v k) : MvPolynomial _ ℤ) * Polynomial.X ^ (k : ℕ)) := fun v =>
    ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega), fun k => by
      rw [Polynomial.finset_sum_coeff]
      refine (mvpolyPolyDef_126 _).mono ((mvpolyPolyDef_126 _).log_card_sum_le_lem_2 (a := 1) (c := δ) _ _ (by simp) fun j _ => ?_) (by omega)
      rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs
      exacts [mvpoly_poly_inj_le_lem_8 _, (mvpolyPolyDef_126 _).mvpoly_poly_eq_lem_20 1]⟩
  exact ⟨⟨polynomial_rings_prop_of_mvpoly_poly_lem_1020 _ (by omega) h1, var _, var _⟩, ⟨up h2, up (h3 _), new _⟩, fun j => up (h4 _ j),
    fun i => ⟨up (h5 _ i), up (core_arithmetic_eq_lem_23628 _ i), up (h7 _ i), new _, new _⟩⟩

variable (coreArithmeticDef_2748 : ℕ → ℕ → ℕ) (IsArtinGaloisLtPred82 combinatoricsGraphDef_556 ce : ℕ → ℕ)

def wittSubspaceDef_274 (δ n : ℕ) : ℕ := δ * (δ + 1) ^ 4 * (coreArithmeticDef_2748 δ n + 1)
def wittSubspaceDef_432 (g : ℕ) : ℕ := coreArithmeticDef_2748 g g * g + linear_recurrence_eq_lem_500 (coreArithmeticDef_2748 g g) g g + g + 1
def wittSubspaceDef_462 (g : ℕ) : ℕ :=
  (g + 1) * ((ce (wittSubspaceDef_432 coreArithmeticDef_2748 g) + 1) * ce (wittSubspaceDef_432 coreArithmeticDef_2748 g)) + 2 * ce (wittSubspaceDef_432 coreArithmeticDef_2748 g) + 2
def wittSubspaceDef_774 (g : ℕ) : ℕ :=
  2 * wittSubspaceDef_432 coreArithmeticDef_2748 g + IsArtinGaloisLtPred82 (wittSubspaceDef_432 coreArithmeticDef_2748 g) + combinatoricsGraphDef_556 (wittSubspaceDef_432 coreArithmeticDef_2748 g) + wittSubspaceDef_462 coreArithmeticDef_2748 ce g
def coreArithmeticDef_2414 (g : ℕ) : ℕ :=
  2 * wittSubspaceDef_774 coreArithmeticDef_2748 IsArtinGaloisLtPred82 combinatoricsGraphDef_556 ce g * (g + 1) + (g + 1) * (g * (2 * g) + (g + 2)) + (g + 1) * ce (wittSubspaceDef_432 coreArithmeticDef_2748 g) + 6 * g + 4

variable {coreArithmeticDef_2748 IsArtinGaloisLtPred82 combinatoricsGraphDef_556 ce}

theorem witt_subspace_prop_lem_1000 (h_step_hyp_20206 : IsMvpolyPolyPropPred194) (hP : ∀ δ n, IsMvpolyPolyPrimeEqPred4 δ n (coreArithmeticDef_2748 δ n)) (h_step_hyp_61688 : ∀ δ n g, δ ≤ g → n ≤ g → coreArithmeticDef_2748 δ n ≤ coreArithmeticDef_2748 g g)
    (hF : IsMvpolyPolyCardLePred IsArtinGaloisLtPred82) (hI : IsMvpolyPolyCardLePred36 combinatoricsGraphDef_556) (hC : IsMvpolyPolyCardExistsPred34 ce) :
    WittSubspaceNs38.IsWittSubspaceEqPred376 (wittSubspaceDef_274 coreArithmeticDef_2748) (coreArithmeticDef_2414 coreArithmeticDef_2748 IsArtinGaloisLtPred82 combinatoricsGraphDef_556 ce) := by
  classical
  intro ackermannBound monoAbsDef h_step_hyp_56518 δ n γ σ ν η ζ φ _ _ _ _ _ _ 𝒜 inf_place_fld_8 k g m hn hk h_nat_deg_eq_hyp h_step_hyp_32698 hg hA
  have c1 := h_step_hyp_61688 δ n g (by omega) (by omega)
  have c2 : coreArithmeticDef_2748 δ n * inf_place_fld_8 ≤ coreArithmeticDef_2748 g g * g := Nat.mul_le_mul c1 (by omega)
  have matrix_linear_eq_lem_12938 : linear_recurrence_eq_lem_500 (coreArithmeticDef_2748 δ n) inf_place_fld_8 k ≤ linear_recurrence_eq_lem_500 (coreArithmeticDef_2748 g g) g g := by
    unfold linear_recurrence_eq_lem_500
    gcongr <;> omega
  simp only [WittSubspaceNs38.wittSubspaceDef_570, Function.comp]
  obtain ⟨S, hS⟩ : ∃ S, S = coreArithmeticDef_2414 coreArithmeticDef_2748 IsArtinGaloisLtPred82 combinatoricsGraphDef_556 ce g := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = wittSubspaceDef_774 coreArithmeticDef_2748 IsArtinGaloisLtPred82 combinatoricsGraphDef_556 ce g := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = wittSubspaceDef_462 coreArithmeticDef_2748 ce g := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = wittSubspaceDef_432 coreArithmeticDef_2748 g := ⟨_, rfl⟩
  rw [← hS]
  rw [coreArithmeticDef_2414, ← hK, ← hG] at hS
  rw [wittSubspaceDef_774, ← hs, ← hG] at hK
  rw [wittSubspaceDef_462, ← hG] at hs
  rw [wittSubspaceDef_432] at hG
  have poly : ∀ {q : Polynomial (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)}, WittSubspaceNs38.PolynomialRingsNs1488 g q → WittSubspaceNs38.PolynomialRingsNs1488 G q := fun h =>
    ⟨h.1.trans (by omega), fun i => (mvpolyPolyDef_126 _).mono (h.2 i) (by omega)⟩
  have hA' : WittSubspaceNs38.IsWittSubspaceEqPred650 G 𝒜 := ⟨(mvpolyPolyDef_126 _).mono hA.1 (by omega), poly hA.2.1, fun f => poly (hA.2.2.1 f),
    fun f i => poly (hA.2.2.2.1 f i), fun f i => poly (hA.2.2.2.2.1 f i), fun f i => poly (hA.2.2.2.2.2.1 f i),
    fun f i => poly (hA.2.2.2.2.2.2 f i)⟩
  choose D' M N b' h_eq_hyp_6184 hM hN hD hb using fun f : Option φ => hC _ η ζ (mvpolyPolyDef_878 𝒜 δ f) (coreArithmeticDef_2748 δ n * inf_place_fld_8) (linear_recurrence_eq_lem_500 (coreArithmeticDef_2748 δ n) inf_place_fld_8 k) G
    (𝒜.monic.1.map _) (fun i => (𝒜.monic.2 _ i).map _) (by omega) (witt_subspace_prop_lem_886 hA (by omega) (by omega) f)
  have val_fld_1126 : Fintype.card (Option φ) ≤ g + 1 := by rw [Fintype.card_option]; omega
  have CoreArithmeticNs1442 : 2 * K + 2 * K * g ≤ 2 * K * (g + 1) := le_of_eq (by ring)
  have h_le_hyp_8720 := h_step_hyp_56518 σ (ArtinGaloisStruct252 ν ζ φ δ) (ArtinGaloisNs64 σ φ M) (Option φ) n K S m hn (by omega) (by
    have h₁ : ∑ f, M f ≤ (g + 1) * ce G :=
      (Finset.sum_le_card_nsmul _ _ _ fun f _ => hM f).trans (Nat.mul_le_mul_right _ val_fld_1126)
    have h₂ : (Fintype.card φ + 1) * (Fintype.card ζ * (2 * δ) + (δ + 2)) ≤ (g + 1) * (g * (2 * g) + (g + 2)) := by
      gcongr <;> omega
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option, Fintype.card_sigma,
      Fintype.card_unit]
    omega)
  generalize monoAbsDef S m = T at h_le_hyp_8720 ⊢
  have t1 : T * (2 * combinatoricsGraphDef_556 G + 1) ≤ T * S := Nat.mul_le_mul_left T (by omega)
  have t2 : T * (2 * K * (g + 1)) ≤ T * S := Nat.mul_le_mul_left T (by omega)
  have hk₂ : 0 < linear_recurrence_eq_lem_500 (coreArithmeticDef_2748 δ n) inf_place_fld_8 k := Nat.succ_pos _
  refine witt_subspace_prop_of_mvpoly_poly_lem_26 h_step_hyp_20206 𝒜 hn hk h_nat_deg_eq_hyp h_step_hyp_32698 (hP δ n) h_eq_hyp_6184
    (fun f => hF γ σ ν η ζ φ 𝒜 δ k _ _ _ _ G f _ _ hA' (by omega) hk₂ (h_eq_hyp_6184 _))
    (hI γ σ ν η ζ φ 𝒜 δ k _ _ _ _ G _ _ hA' (by omega) hk₂ (h_eq_hyp_6184 _)) (by omega) (fun J c matrix_eq_zero_lem_168 hc => ?_) h_le_hyp_8720
    (by linarith [show 2 * k + 1 ≤ S by omega]) (by linarith [show 1 ≤ S by omega, Nat.zero_le T])
  have witt_subspace_prop_of_exp_tot_deg_lem : ∀ {a} {F : MvPolynomial (γ ⊕ (σ ⊕ ArtinGaloisStruct252 ν ζ φ δ)) ℤ}, (mvpolyPolyDef_126 _).F a F → a ≤ K → ArtinGaloisNs60 K T J (mvpolyPolyDef_454 c X F) :=
    fun h ha => witt_subspace_prop_of_mvpoly_poly_lem_234 ((mvpolyPolyDef_126 _).mono h ha) (by omega : Fintype.card γ ≤ g) (by linarith [Nat.zero_le S]) matrix_eq_zero_lem_168 hc
  have prod : ∀ t : Finset (Option φ), (mvpolyPolyDef_126 _).F ((g + 1) * ((ce G + 1) * ce G)) (∏ f ∈ t, D' f ^ (N f + 1)) :=
    fun t => (mvpolyPolyDef_126 _).sum_prod_mem_of_mvpoly_poly_lem _ _ ((Finset.card_le_univ t).trans val_fld_1126) fun f _ =>
      (mvpolyPolyDef_126 _).pow (hD f) (Nat.succ_le_succ (hN f))
  have den := (mvpolyPolyDef_126 _).mul (mvpoly_poly_inj_le_lem_8 mvpolyPolyDef_258) (prod Finset.univ)
  refine ⟨witt_subspace_prop_of_exp_tot_deg_lem den (by omega), ?_, ?_⟩
  · rintro f (w | w)
    · rw [coreArithmeticDef_472, Sum.elim_inl]
      split_ifs
      · exact witt_subspace_prop_of_exp_tot_deg_lem ((mvpolyPolyDef_126 _).mul ((mvpolyPolyDef_126 _).mul ((mvpolyPolyDef_126 _).mul (mvpoly_poly_inj_le_lem_8 _) (hb _ _)) (hD _)) (prod _)) (by omega)
      · exact witt_subspace_prop_of_exp_tot_deg_lem ((mvpolyPolyDef_126 _).mvpoly_poly_eq_lem_20 0) K.zero_le
    · exact witt_subspace_prop_of_exp_tot_deg_lem ((mvpolyPolyDef_126 _).mvpoly_poly_eq_lem_20 0) K.zero_le
  · rintro (w | w | w)
    exacts [witt_subspace_prop_of_exp_tot_deg_lem ((mvpolyPolyDef_126 _).mvpoly_poly_eq_lem_20 0) K.zero_le, witt_subspace_prop_of_exp_tot_deg_lem ((mvpolyPolyDef_126 _).mul den (mvpoly_poly_inj_le_lem_8 _)) (by omega),
      witt_subspace_prop_of_exp_tot_deg_lem (prod _) (by omega)]

end Arithmetic2.WittSubspaceWeightNs10.Loc.Sized2
