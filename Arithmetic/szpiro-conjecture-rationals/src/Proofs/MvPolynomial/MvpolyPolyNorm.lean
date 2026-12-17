module
public import Proofs.Galois.GaloisNumberFieldMvpoly5
public import Proofs.MvPolynomial.MvpolyPolyMatrixDefs4
public import Proofs.WittVector.WittMvpolyPolyEq29
public import Proofs.MvPolynomial.MvpolyLogFinset2

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.Loc.AuxNs302
open AuxNs4370 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.Core

theorem of_mvpoly_poly_lem_8 (h_step_17875 : mvpolyAevalDef_89) {γ σ ν η ζ φ : Type} [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] [Fintype φ]
    (𝒜 : aux_sym_9507 γ (σ ⊕ ν) η ζ φ) {δ n aux_sym_10311 aux_sym_6518 k aux_sym_8653 aux_sym_8859 k' κ m J₀' Q' J₀ Q : ℕ} (hn : 0 < n) (hk : 0 < k) (h_step_2235 : 𝒜.W.natDegree ≤ δ)
    (h_step_28818 : ∀ f i, (𝒜.aux_sym_7331 f i).natDegree ≤ δ) (h_step_54585 : mvpolyPolyPrimeDef_3 δ n aux_sym_10311)
    {D' : Option φ → MvPolynomial (γ ⊕ (σ ⊕ aux_sym_4414 ν ζ φ δ)) ℤ} {M N : Option φ → ℕ}
    {b' : ∀ f, Fin (M f) → MvPolynomial (γ ⊕ (σ ⊕ aux_sym_4414 ν ζ φ δ)) ℤ}
    (h_step_35614 : ∀ f, auxDef_1961 (mvpolyOptionSumDef_2 𝒜 δ f) (aux_sym_10311 * aux_sym_6518) (aux_sym_5555 aux_sym_10311 aux_sym_6518 k) (D' f) (N f) (b' f))
    (hF : ∀ g, galoisNumberFieldMvpolyDef 𝒜 δ k (aux_sym_10311 * aux_sym_6518) (N (some g)) g (D' (some g)) (b' (some g)) aux_sym_8653)
    (hI : galoisNumberFieldMvpolyDef_2 𝒜 δ k (N none) (D' none) (b' none) aux_sym_8859) (hk' : 2 * k + 2 * aux_sym_5555 aux_sym_10311 aux_sym_6518 k + 2 + aux_sym_8653 + aux_sym_8859 ≤ k')
    (hS : ∀ (J : ℝ) (c : γ → ℤ), J₀ ≤ J → (∀ g, Q * aux_sym_17 (c g) ≤ J) → AuxNs296 k' Q' J (aux_sym_3563 c X (aux_decl_84 D' N)) ∧
      (∀ f w, AuxNs296 k' Q' J (aux_sym_3563 c X (aux_sym_1845 D' N M b' f w))) ∧ ∀ w, AuxNs296 k' Q' J (aux_sym_3563 c X (aux_sym_6262 D' N M w)))
    (h_step_31185 : mvpolyPrimeLogDef_11 σ (aux_sym_4414 ν ζ φ δ) (aux_sym_264 σ φ M) (Option φ) n k' κ m J₀' Q') (hJ₀ : J₀' + 2 * k + 2 * Q' * aux_sym_8859 + 1 ≤ J₀)
    (hQ : 2 * Q' * aux_sym_8859 + 1 ≤ Q) : AuxNs239.galoisNumberFieldRingHomDef_7 𝒜 δ n (δ * (δ + 1) ^ 4 * (aux_sym_10311 + 1)) aux_sym_6518 k κ m J₀ Q := by
  classical
  let h_step_26501 : Option (Option φ) → aux_sym_264 σ φ M → MvPolynomial (γ ⊕ (σ ⊕ aux_sym_4414 ν ζ φ δ)) ℤ := fun o =>
    o.elim (aux_sym_1845 D' N M b' none) fun o' => o'.elim (aux_sym_6262 D' N M) fun g => aux_sym_1845 D' N M b' (some g)
  let h_step_24177 : Option (Option φ) → aux_sym_4414 ν ζ φ δ := fun o =>
    o.elim (.inr (.inr (none, .inr (.inr 1)))) fun o' => o'.elim (.inr (.inl ())) fun g => .inr (.inr (some g, .inr (.inr 1)))
  intro J c t aux_sym_10389 aux_sym_5952 hc h_step_50921 h_step_7003 hD0 hsep hM hMb L _ _ _ ϑ Ps cls w τ h_step_43967 hWs h_step_19332 aux_sym_4395 hbv hPs h_step_4334 h_step_8154 hyv aux_sym_6080
    h_step_9445 aux_sym_4336
  replace hS := hS J c aux_sym_5952 hc
  have hJ' := (Nat.cast_le.2 hJ₀).trans aux_sym_5952
  have hQ' := (Nat.cast_le (α := ℝ)).2 hQ
  push_cast at hJ' hQ'
  generalize (Q : ℝ) = aux_sym_2117 at hc hyv aux_sym_6080 hQ'
  have h_step_19081 : (0 : ℝ) ≤ J₀' := Nat.cast_nonneg _
  have h_step_14231 : (0 : ℝ) ≤ Q' * aux_sym_8859 := by positivity
  have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hJ1 : 1 ≤ J := by linarith
  have h_step_35628 : 0 ≤ J := by linarith
  have h_step_8187 : 1 ≤ aux_sym_2117 := by linarith
  have h_step_18664 : 0 < aux_sym_2117 := by linarith
  have h_step_15598 : ∀ g, aux_sym_17 (c g) ≤ J := fun g =>
    le_trans (le_mul_of_one_le_left (Real.log_nonneg (le_max_left _ _)) h_step_8187) (hc g)
  have h_step_26073 : aux_decl_575 𝒜 δ k J c t L ϑ := ⟨⟨h_step_2235, h_step_28818⟩, ⟨hJ1, h_step_15598, h_step_7003⟩, ⟨h_step_50921, hD0, hsep⟩, ⟨h_step_43967, hWs, h_step_19332, aux_sym_4395⟩, hbv⟩
  have hY := fun g : φ => hF g J c t L ϑ (Ps.filter fun q => cls q = g) w h_step_26073
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q _ _ => Real.log_natCast_nonneg _).trans
      h_step_4334) (fun q hq => by obtain ⟨hq', rfl⟩ := Finset.mem_filter.1 hq; exact h_step_8154 q hq')
  choose auxDef_4256 h_step_25392 h_step_32150 h_step_18346 h_step_55134 using hY
  set h := J / aux_sym_2117 with hh
  have aux_sym_8602 : 0 ≤ h := div_nonneg h_step_35628 h_step_18664.le
  obtain ⟨aux_sym_404, h_step_15858, h_step_7946, h_step_1468, h_step_2153⟩ := hI J c t L ϑ τ h h_step_26073 aux_sym_8602 (fun i => exp_le_of_log_lem_6 h_step_18664 (hyv i))
    (fun i => exp_le_of_log_lem_6 h_step_18664 (aux_sym_6080 i))
  let t' : σ ⊕ aux_sym_4414 ν ζ φ δ → ℚ :=
    Sum.elim (fun l => t (.inl l)) (Sum.elim (fun l => t (.inr l)) (Sum.elim (fun _ => 1) fun s => s.1.elim aux_sym_404 auxDef_4256 s.2))
  have h_step_1781 : t' ∘ aux_sym_6542 = t := by funext l; rcases l with l | l <;> rfl
  have h_step_48561 : ∀ f, aux_sym_3563 c t' (D' f) ≠ 0 := fun f => by
    cases f with
    | none => exact (h_step_2153 t' h_step_1781 fun _ => rfl).1
    | some g => exact (h_step_55134 g t' h_step_1781 fun _ => rfl).1
  have hu : t' (.inr (.inr (.inl ()))) = 1 := rfl
  have hden : aux_sym_3563 c t' (aux_decl_84 D' N) ≠ 0 := by
    rw [prod_eq_lem_39, hu, one_mul]
    exact Finset.prod_ne_zero_iff.2 fun f _ => pow_ne_zero _ (h_step_48561 f)
  have h_step_30767 : 0 < 𝒜.W.natDegree := by
    rcases Nat.eq_zero_or_pos 𝒜.W.natDegree with h0 | h0
    · exfalso
      rw [Polynomial.eq_one_of_monic_natDegree_zero 𝒜.monic.1 h0] at aux_sym_4395
      simp [aux_sym_7206] at aux_sym_4395
    · exact h0
  have h_step_3248 : (k : ℝ) ≤ k' := by exact_mod_cast (by omega : k ≤ k')
  refine h_step_31185 J t' (aux_sym_3563 c X (aux_decl_84 D' N)) (fun o w => aux_sym_3563 c X (h_step_26501 o w)) h_step_24177
    (fun q => if q ∈ Ps then some (cls q) else none) aux_sym_10389 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hM ?_ ?_
  · linarith
  · rintro (l | l | ⟨⟩ | ⟨_ | g, v⟩)
    · exact (h_step_7003 (.inl l)).trans (mul_le_mul_of_nonneg_right h_step_3248 h_step_35628)
    · exact (h_step_7003 (.inr l)).trans (mul_le_mul_of_nonneg_right h_step_3248 h_step_35628)
    · show Height.logHeight₁ (1 : ℚ) ≤ _
      rw [Height.logHeight₁_one]
      positivity
    · exact (h_step_15858 v).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : aux_sym_8859 ≤ k')) h_step_35628)
    · exact (h_step_25392 g v).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : aux_sym_8653 ≤ k')) h_step_35628)
  · exact hS.1
  · rintro (_ | _ | g) w'
    exacts [hS.2.1 none w', hS.2.2 w', hS.2.1 (some g) w']
  · rw [mvpoly_aeval_eq_lem_55]
    exact hden
  · rintro (_ | _ | g)
    · exact h_step_7946
    · exact one_ne_zero
    · exact h_step_32150 g
  · intro q w'
    rw [mvpoly_aeval_eq_lem_55, mvpoly_aeval_eq_lem_55]
    by_cases hq : q ∈ Ps
    · simp only [hq, ↓reduceIte]
      rcases w' with s | l
      · show 0 ≤ padicValRat q (aux_sym_3563 c t' (aux_sym_1845 D' N M b' (some (cls q)) (.inl s)) / aux_sym_3563 c t' (aux_decl_84 D' N))
        rw [eq_of_option_lem_65 D' N M b' c t' hu h_step_48561]
        split_ifs with hs
        · obtain ⟨g', a⟩ := s
          simp only at hs
          subst hs
          exact (h_step_55134 (cls q) t' h_step_1781 fun _ => rfl).2 q (Finset.mem_filter.2 ⟨hq, rfl⟩) a
        · simp
      · show 0 ≤ padicValRat q (aux_sym_3563 c t' 0 / _)
        simp
    · simp only [hq, ↓reduceIte]
      rcases w' with s | l | u
      · show 0 ≤ padicValRat q (aux_sym_3563 c t' 0 / _)
        simp
      · show 0 ≤ padicValRat q (aux_sym_3563 c t' (aux_sym_6262 D' N M (.inr (.inl l))) / _)
        rw [aux_eq_lem_4872 D' N M c t' hden]
        exact hPs q hq l
      · show 0 ≤ padicValRat q (aux_sym_3563 c t' (aux_sym_6262 D' N M (.inr (.inr ()))) / _)
        rw [aux_eq_lem_1812 D' N M c t' hu hden]
        simp
  · have h_step_10560 : 2 * ((Q' : ℝ) * aux_sym_8859) ≤ aux_sym_2117 := by linarith
    have e2 : h * aux_sym_2117 = J := by rw [hh]; field_simp
    have hQe : (Q' : ℝ) * (aux_sym_8859 * (h + 1)) ≤ J :=         by nlinarith [mul_le_mul_of_nonneg_left h_step_10560 aux_sym_8602]
    intro w'
    rw [mvpoly_aeval_eq_lem_55, mvpoly_aeval_eq_lem_55]
    have hbound : |((aux_sym_3563 c t' (h_step_26501 none w') / aux_sym_3563 c t' (aux_decl_84 D' N) : ℚ) : ℝ)| ≤ Real.exp (aux_sym_8859 * (h + 1)) := by
      rcases w' with s | l
      · show |((aux_sym_3563 c t' (aux_sym_1845 D' N M b' none (.inl   s)) / aux_sym_3563 c t' (aux_decl_84 D' N) : ℚ) : ℝ)| ≤ _
        rw [eq_of_option_lem_65 D' N M b' c t' hu h_step_48561]
        split_ifs with hs
        · obtain ⟨g', a⟩ := s
          simp only at hs
          subst hs
          exact (h_step_2153 t' h_step_1781 fun _ => rfl).2          a
        · simp only [Rat.cast_zero, abs_zero]
          positivity
      · show |((aux_sym_3563 c t' 0 / _ : ℚ) : ℝ)| ≤ _
        simp only [map_zero, zero_div, Rat.cast_zero,        abs_zero]
        positivity
    have hmax : max 1 |((aux_sym_3563 c t' (h_step_26501 none w')      / aux_sym_3563 c t' (aux_decl_84 D' N) : ℚ) : ℝ)| ≤ Real.exp (aux_sym_8859 * (h + 1)) :=
      max_le (Real.one_le_exp (by positivity)) hbound
    calc (Q' : ℝ) * Real.log (max 1 |((aux_sym_3563 c t'          (h_step_26501 none w') / aux_sym_3563 c t' (aux_decl_84 D' N) : ℚ) : ℝ)|)
        ≤ Q' * (aux_sym_8859 * (h + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          calc _ ≤ Real.log (Real.exp (aux_sym_8859 * (h +        1))) := Real.log_le_log (by positivity) hmax
            _ = _ := Real.log_exp _
      _ ≤ J := hQe
  · have hfin : ∑ᶠ q : Nat.Primes, (padicValRat q (t' (.inr (h_step_24177 (some (if q ∈ Ps then some (cls q) else none))))) : ℝ) *
        Real.log (q : ℕ) = ∑ q ∈ Ps, (padicValRat q (auxDef_4256 (cls q) (.inr (.inr 1))) : ℝ) * Real.log (q : ℕ) := by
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
    have h_step_12338 : ∀ q ∈ Ps, (aux_sym_7136 (w q) q (𝒜.aux_decl_460 c t ϑ (cls q)) - 1 -
        if 𝒜.aux_sym_6848 (cls q) then ((δ * (δ + 1) ^ 4 * (aux_sym_10311 + 1) : ℕ) : ℝ) * (aux_sym_6518 + 1) else 0) * Real.log (q : ℕ) ≤
        (padicValRat q (auxDef_4256 (cls q) (.inr (.inr 1))) : ℝ) * Real.log (q : ℕ) := by
      intro q hq
      refine mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)
      have h1 := h_step_18346 (cls q) q (Finset.mem_filter.2 ⟨hq, rfl⟩)
      refine le_trans ?_ h1
      have : (aux_sym_905 δ (𝒜.aux_sym_6848 (cls q)) : ℝ) * (((aux_sym_10311 * aux_sym_6518 : ℕ) : ℝ) + 1) ≤
          if 𝒜.aux_sym_6848 (cls q) then ((δ * (δ + 1) ^ 4 * (aux_sym_10311 + 1) : ℕ) : ℝ) * (aux_sym_6518 + 1) else 0 := by
        unfold aux_sym_905
        split_ifs
        · push_cast
          have hd : (0 : ℝ) ≤ δ * (δ + 1) ^ 4 := by positivity
          have hc0 : (0 : ℝ) ≤ aux_sym_10311 := Nat.cast_nonneg _
          have h_step_18868 : (0 : ℝ) ≤ aux_sym_6518 := Nat.cast_nonneg _
          nlinarith [mul_nonneg hd hc0, mul_nonneg hd h_step_18868]
        · simp
      push_cast at this ⊢
      linarith
    have hsum := Finset.sum_le_sum h_step_12338
    have h_step_26935 : 0 < ‖τ (𝒜.aux_decl_460 c t ϑ 𝒜.inf)‖ := norm_pos_iff.2 ((map_ne_zero τ).2 (hbv _))
    have h_step_46113 : 0 < |(aux_sym_404 (.inr (.inr 1)) : ℝ)| := abs_pos.2 (by exact_mod_cast h_step_7946)
    have aux_sym_5417 : Real.log |(aux_sym_404 (.inr (.inr 1)) : ℝ)| ≤ Real.log 2 + Real.log ‖τ (𝒜.aux_decl_460 c t ϑ 𝒜.inf)‖ := by
      rw [← Real.log_mul two_ne_zero h_step_26935.ne']
      exact Real.log_le_log h_step_46113 h_step_1468
    have aux_sym_7560 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have h_step_17142 : (0 : ℝ) < k := by exact_mod_cast hk
    have aux_sym_969 : 2 * (k : ℝ) ≤ k' := by exact_mod_cast (by omega : 2 * k ≤ k')
    have h_step_28526 : 2 * (k : ℝ) ≤ J := by linarith
    have aux_sym_2075 : J / k' ≤ J / (2 * k) := div_le_div_of_nonneg_left h_step_35628 (by positivity) aux_sym_969
    have h_step_6520 : J / (2 * k) = J / k - J / (2 * k) := by field_simp; ring
    have h1 : 1 ≤ J / (2 * k) := by rw [le_div_iff₀ (by positivity)]; linarith
    show J / k' ≤ _ - Real.log |((aux_sym_404 (.inr (.inr 1)) : ℚ) : ℝ)|
    linarith
  · exact hMb.trans (mul_le_mul_of_nonneg_right h_step_3248 h_step_35628)
  · intro p _ hp h_step_41104
    obtain ⟨Q₀, R, h_step_17208, h_step_17065, hR⟩ := aux_sym_4336 p (by omega) h_step_41104
    have hprime : ∀ f : Option φ, ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) Ω] [CharP Ω p]
        (x : aux_sym_3628 p (σ ⊕ aux_sym_4414 ν ζ φ δ) Ω) (r : aux_sym_3628 p (Fin (M f)) Ω), (aux_sym_3563 c x (D' f)).coeff 0 ≠ 0 →
        (∀ a, aux_sym_3563 c x (D' f) ^ N f * r a = aux_sym_3563 c x (b' f a)) →
        ∃ R' ∈ submoduleDef_45 p (fun _ : Fin (M f) => n) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) 1 ((2 * aux_sym_5555 aux_sym_10311 aux_sym_6518 k + 2 : ℕ) : ℝ),
          ev _ _ (fun l => x (.inl l)) Q₀ = (x (aux_sym_2944 f (.inr (.inr 1)))).coeff 0 ^ p ^ (n - 1) * ev _ _ r R' :=
      fun f Ω _ _ _ _ x r hx hr => h_step_54585 γ σ ν η ζ φ 𝒜 aux_sym_6518 k (M f) (N f) f (D' f) (b' f) c p Ω x r Q₀
        (R (f.getD 𝒜.inf)) hn h_step_30767 (fun i => h_step_28818 _ i) (h_step_35614 f) h_step_50921 (hR _).1 (hR _).2.1 (hR _).2.2 hx hr
    have hK1 : ((2 * aux_sym_5555 aux_sym_10311 aux_sym_6518 k + 2 : ℕ) : ℝ) ≤ k' := by exact_mod_cast (by omega : 2 * aux_sym_5555 aux_sym_10311 aux_sym_6518 k + 2 ≤ k')
    have hK2 : (k : ℝ) + 1 ≤ k' := by exact_mod_cast (by omega : k + 1 ≤ k')
    have h_step_22216 : ∀ o : Option (Option φ), ∃ R' ∈ submoduleDef_45 p (fun _ : aux_sym_264 σ φ M => n) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) 1 (k' : ℝ),
        mvpolyPrimeCoeffDef p n (aux_sym_3563 c X (aux_decl_84 D' N)) (fun w => aux_sym_3563 c X (h_step_26501 o w)) (h_step_24177 o) Q₀ R' := by
      rintro (_ | _ | g)
      · obtain ⟨R', h1, h2⟩ := mem_of_prime_coeff_lem D' N M b' c h_step_17875 n hn none Q₀ _ (hprime none)
        exact ⟨R', aux_sym_6652 hK1 h1, h2⟩
      · obtain ⟨R', h1, h2⟩ := mem_of_prime_lem_33 D' N M c h_step_17875 n hn Q₀ k h_step_17065
        exact ⟨R', aux_sym_6652 hK2 h1, h2⟩
      · obtain ⟨R', h1, h2⟩ := mem_of_prime_coeff_lem D' N M b' c h_step_17875 n hn (some g) Q₀ _ (hprime (some g))
        exact ⟨R', aux_sym_6652 hK1 h1, h2⟩
    choose h_step_14526 h_step_843 using h_step_22216
    exact ⟨Q₀, h_step_14526, h_step_17208, aux_sym_6652 h_step_3248 h_step_17065, h_step_843⟩

theorem of_mvpoly_card_lem_16 {γ ι : Type} [Fintype γ] {F : MvPolynomial (γ ⊕ ι) ℤ} {s g Q T : ℕ} {J : ℝ} {c : γ → ℤ}
    (hF : AuxNs239.aux_sym_388 s F) (hγ : Fintype.card γ ≤ g) (hT : 2 * Q * s * (g + 1) ≤ T) (aux_sym_5952 : T ≤ J)
    (hc : ∀ x, T * aux_sym_17 (c x) ≤ J) : AuxNs296 s Q J (aux_sym_3563 c X F) := by
  refine ⟨(mvpoly_le_lem_178 c F).trans hF.1, fun a => ?_⟩
  have aux_sym_7933 : ∀ x, 0 ≤ aux_sym_17 (c x) := fun x => Real.log_nonneg (le_max_left _ _)
  have S0 : 0 ≤ ∑ x, aux_sym_17 (c x) := Finset.sum_nonneg fun x _ => aux_sym_7933 x
  have h₁ : aux_sym_17 ((aux_sym_3563 c (X : ι → MvPolynomial ι ℤ) F).coeff a) ≤ s + s * ∑ x, aux_sym_17 (c x) := by
    refine (Real.log_le_iff_le_exp (by positivity)).2 (max_le (Real.one_le_exp (by positivity))
      ((mvpoly_coeff_le_lem_2 c F a).trans ?_))
    rw [Real.exp_add, Finset.mul_sum, Real.exp_sum]
    refine mul_le_mul ?_ (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun x _ => ?_) (by positivity) (by positivity)
    · rw [← mul_one (s : ℝ), Real.exp_nat_mul]
      exact le_trans (by exact_mod_cast hF.2) (pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp (1 : ℝ)]) s)
    · rw [Real.exp_nat_mul, aux_sym_17, Real.exp_log (by positivity)]
      exact pow_le_pow_right₀ (le_max_left _ _) hF.1
  have hT' : (2 * Q * s * (g + 1) : ℝ) ≤ T := by exact_mod_cast hT
  have aux_sym_9461 : 0 ≤ J := (Nat.cast_nonneg T).trans aux_sym_5952
  have h₂ : T * ∑ x, aux_sym_17 (c x) ≤ (g + 1) * J := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_card_nsmul _ _ J fun x _ => hc x).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hγ.trans g.le_succ) aux_sym_9461
  have h₃ : 2 * Q * s * ∑ x, aux_sym_17 (c x) ≤ J := le_of_mul_le_mul_left
    (a := (g : ℝ) + 1) (by linarith [mul_le_mul_of_nonneg_right hT' S0]) (by positivity)
  have h₄ : (0 : ℝ) ≤ Q * s * g := by positivity
  linarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) Q)]

theorem mvpoly_lem_226 {ι : Type} (v : ι) : AuxNs239.aux_sym_388 1 (X v : MvPolynomial ι ℤ) :=
  ⟨(totalDegree_X v).le, (AuxNs6472.aux_lem_10125 _ _).trans_le (by norm_num)⟩

theorem aux_sym_10023 {ι ι' : Type} (f : ι → ι') {g G : ℕ} (hG : g ≤ G) {P : MvPolynomial ι ℤ} (h : AuxNs239.aux_sym_388 g P) :
    AuxNs239.aux_sym_388 G (rename f P) := by
  refine (mvpolyFinsetSumDef ι').mono ⟨(totalDegree_rename_le f P).trans h.1, le_trans ?_ h.2⟩ hG
  conv_lhs => rw [P.as_sum, map_sum]
  refine (AuxNs6472.sum_le_of_mvpoly_finset_lem_16 _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [rename_monomial, AuxNs6472.aux_lem_10125]

theorem of_option_lem_50 {γ σ ν η ζ φ : Type} {𝒜 : aux_sym_9507 γ (σ ⊕ ν) η ζ φ} {δ g G : ℕ} (h : AuxNs239.auxDef_5707 g 𝒜) (hδ : δ ≤ g)
    (hG : g + 1 ≤ G) (f : Option φ) : (mvpolyOptionSumDef_2 𝒜 δ f).aux_sym_388 G := by
  obtain ⟨h1, h2, h3, h4, h5, aux_sym_10106, h7⟩ := h
  have up : ∀ {q}, AuxNs239.AuxNs4315 g q → AuxNs239.AuxNs4315 G (q.map
      (rename (R := ℤ) (Sum.map (id : γ → γ) (aux_sym_6542 (σ := σ) (ν := ν) (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom) := fun hq =>
    ⟨Polynomial.natDegree_map_le.trans (hq.1.trans (by omega)), fun k => by
      rw [Polynomial.coeff_map]
      exact aux_sym_10023 _ (by omega) (hq.2 k)⟩
  have var : ∀ v, AuxNs239.aux_sym_388 G (X v : MvPolynomial (γ ⊕ (σ ⊕ aux_sym_4414 ν ζ φ δ)) ℤ) := fun v =>
    (mvpolyFinsetSumDef _).mono (mvpoly_lem_226 v) (by omega)
  have new : ∀ v : Fin δ → γ ⊕ (σ ⊕ aux_sym_4414 ν ζ φ δ),
      AuxNs239.AuxNs4315 G (∑ k : Fin δ, Polynomial.C (X (v k) : MvPolynomial _ ℤ) * Polynomial.X ^ (k : ℕ)) := fun v =>
    ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega), fun k => by
      rw [Polynomial.finset_sum_coeff]
      refine (mvpolyFinsetSumDef _).mono ((mvpolyFinsetSumDef _).aux_lem_504 (a := 1) (c := δ) _ _ (by simp) fun j _ => ?_) (by omega)
      rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs
      exacts [mvpoly_lem_226 _, (mvpolyFinsetSumDef _).aux_sym_256 1]⟩
  exact ⟨⟨aux_sym_10023 _ (by omega) h1, var _, var _⟩, ⟨up h2, up (h3 _), new _⟩, fun j => up (h4 _ j),
    fun i => ⟨up (h5 _ i), up (aux_sym_10106 _ i), up (h7 _ i), new _, new _⟩⟩

variable (aux_sym_10311 : ℕ → ℕ → ℕ) (aux_sym_8653 aux_sym_8859 ce : ℕ → ℕ)

def auxDef_3184 (δ n : ℕ) : ℕ := δ * (δ + 1) ^ 4 * (aux_sym_10311 δ n + 1)
def auxDef_5276 (g : ℕ) : ℕ := aux_sym_10311 g g * g + aux_sym_5555 (aux_sym_10311 g g) g g + g + 1
def auxDef_5753 (g : ℕ) : ℕ :=
  (g + 1) * ((ce (auxDef_5276 aux_sym_10311 g) + 1) * ce (auxDef_5276 aux_sym_10311 g)) + 2 * ce (auxDef_5276 aux_sym_10311 g) + 2
def auxDef_10204 (g : ℕ) : ℕ :=
  2 * auxDef_5276 aux_sym_10311 g + aux_sym_8653 (auxDef_5276 aux_sym_10311 g) + aux_sym_8859 (auxDef_5276 aux_sym_10311 g) + auxDef_5753 aux_sym_10311 ce g
def auxDef_11720 (g : ℕ) : ℕ :=
  2 * auxDef_10204 aux_sym_10311 aux_sym_8653 aux_sym_8859 ce g * (g + 1) + (g + 1) * (g * (2 * g) + (g + 2)) + (g + 1) * ce (auxDef_5276 aux_sym_10311 g) + 6 * g + 4

variable {aux_sym_10311 aux_sym_8653 aux_sym_8859 ce}

theorem aux_lem_32505 (h_step_17875 : mvpolyAevalDef_89) (hP : ∀ δ n, mvpolyPolyPrimeDef_3 δ n (aux_sym_10311 δ n)) (h_step_54585 : ∀ δ n g, δ ≤ g → n ≤ g → aux_sym_10311 δ n ≤ aux_sym_10311 g g)
    (hF : mvpolyCardDef aux_sym_8653) (hI : mvpolyCardDef_19 aux_sym_8859) (hC : auxDef_8966 ce) :
    AuxNs239.auxDef_3226 (auxDef_3184 aux_sym_10311) (auxDef_11720 aux_sym_10311 aux_sym_8653 aux_sym_8859 ce) := by
  classical
  intro aux_sym_10288 aux_sym_7575 h_step_50015 δ n γ σ ν η ζ φ _ _ _ _ _ _ 𝒜 aux_sym_6518 k g m hn hk h_step_2235 h_step_28818 hg hA
  have c1 := h_step_54585 δ n g (by omega) (by omega)
  have c2 : aux_sym_10311 δ n * aux_sym_6518 ≤ aux_sym_10311 g g * g := Nat.mul_le_mul c1 (by omega)
  have aux_sym_10146 : aux_sym_5555 (aux_sym_10311 δ n) aux_sym_6518 k ≤ aux_sym_5555 (aux_sym_10311 g g) g g := by
    unfold aux_sym_5555
    gcongr <;> omega
  simp only [AuxNs239.auxDef_7485, Function.comp]
  obtain ⟨S, hS⟩ : ∃ S, S = auxDef_11720 aux_sym_10311 aux_sym_8653 aux_sym_8859 ce g := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = auxDef_10204 aux_sym_10311 aux_sym_8653 aux_sym_8859 ce g := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = auxDef_5753 aux_sym_10311 ce g := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = auxDef_5276 aux_sym_10311 g := ⟨_, rfl⟩
  rw [← hS]
  rw [auxDef_11720, ← hK, ← hG] at hS
  rw [auxDef_10204, ← hs, ← hG] at hK
  rw [auxDef_5753, ← hG] at hs
  rw [auxDef_5276] at hG
  have poly : ∀ {q : Polynomial (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)}, AuxNs239.AuxNs4315 g q → AuxNs239.AuxNs4315 G q := fun h =>
    ⟨h.1.trans (by omega), fun i => (mvpolyFinsetSumDef _).mono (h.2 i) (by omega)⟩
  have hA' : AuxNs239.auxDef_5707 G 𝒜 := ⟨(mvpolyFinsetSumDef _).mono hA.1 (by omega), poly hA.2.1, fun f => poly (hA.2.2.1 f),
    fun f i => poly (hA.2.2.2.1 f i), fun f i => poly (hA.2.2.2.2.1 f i), fun f i => poly (hA.2.2.2.2.2.1 f i),
    fun f i => poly (hA.2.2.2.2.2.2 f i)⟩
  choose D' M N b' h_step_35614 hM hN hD hb using fun f : Option φ => hC _ η ζ (mvpolyOptionSumDef_2 𝒜 δ f) (aux_sym_10311 δ n * aux_sym_6518) (aux_sym_5555 (aux_sym_10311 δ n) aux_sym_6518 k) G
    (𝒜.monic.1.map _) (fun i => (𝒜.monic.2 _ i).map _) (by omega) (of_option_lem_50 hA (by omega) (by omega) f)
  have aux_sym_2139 : Fintype.card (Option φ) ≤ g + 1 := by rw [Fintype.card_option]; omega
  have aux_sym_3673 : 2 * K + 2 * K * g ≤ 2 * K * (g + 1) := le_of_eq (by ring)
  have h_step_31185 := h_step_50015 σ (aux_sym_4414 ν ζ φ δ) (aux_sym_264 σ φ M) (Option φ) n K S m hn (by omega) (by
    have h₁ : ∑ f, M f ≤ (g + 1) * ce G :=
      (Finset.sum_le_card_nsmul _ _ _ fun f _ => hM f).trans (Nat.mul_le_mul_right _ aux_sym_2139)
    have h₂ : (Fintype.card φ + 1) * (Fintype.card ζ * (2 * δ) + (δ + 2)) ≤ (g + 1) * (g * (2 * g) + (g + 2)) := by
      gcongr <;> omega
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option, Fintype.card_sigma,
      Fintype.card_unit]
    omega)
  generalize aux_sym_7575 S m = T at h_step_31185 ⊢
  have t1 : T * (2 * aux_sym_8859 G + 1) ≤ T * S := Nat.mul_le_mul_left T (by omega)
  have t2 : T * (2 * K * (g + 1)) ≤ T * S := Nat.mul_le_mul_left T (by omega)
  have hk₂ : 0 < aux_sym_5555 (aux_sym_10311 δ n) aux_sym_6518 k := Nat.succ_pos _
  refine of_mvpoly_poly_lem_8 h_step_17875 𝒜 hn hk h_step_2235 h_step_28818 (hP δ n) h_step_35614
    (fun f => hF γ σ ν η ζ φ 𝒜 δ k _ _ _ _ G f _ _ hA' (by omega) hk₂ (h_step_35614 _))
    (hI γ σ ν η ζ φ 𝒜 δ k _ _ _ _ G _ _ hA' (by omega) hk₂ (h_step_35614 _)) (by omega) (fun J c aux_sym_5952 hc => ?_) h_step_31185
    (by linarith [show 2 * k + 1 ≤ S by omega]) (by linarith [show 1 ≤ S by omega, Nat.zero_le T])
  have aux_sym_4420 : ∀ {a} {F : MvPolynomial (γ ⊕ (σ ⊕ aux_sym_4414 ν ζ φ δ)) ℤ}, (mvpolyFinsetSumDef _).F a F → a ≤ K → AuxNs296 K T J (aux_sym_3563 c X F) :=
    fun h ha => of_mvpoly_card_lem_16 ((mvpolyFinsetSumDef _).mono h ha) (by omega : Fintype.card γ ≤ g) (by linarith [Nat.zero_le S]) aux_sym_5952 hc
  have prod : ∀ t : Finset (Option φ), (mvpolyFinsetSumDef _).F ((g + 1) * ((ce G + 1) * ce G)) (∏ f ∈ t, D' f ^ (N f + 1)) :=
    fun t => (mvpolyFinsetSumDef _).aux_decl_100 _ _ ((Finset.card_le_univ t).trans aux_sym_2139) fun f _ =>
      (mvpolyFinsetSumDef _).pow (hD f) (Nat.succ_le_succ (hN f))
  have den := (mvpolyFinsetSumDef _).mul (mvpoly_lem_226 auxDef_2379) (prod Finset.univ)
  refine ⟨aux_sym_4420 den (by omega), ?_, ?_⟩
  · rintro f (w | w)
    · rw [aux_sym_1845, Sum.elim_inl]
      split_ifs
      · exact aux_sym_4420 ((mvpolyFinsetSumDef _).mul ((mvpolyFinsetSumDef _).mul ((mvpolyFinsetSumDef _).mul (mvpoly_lem_226 _) (hb _ _)) (hD _)) (prod _)) (by omega)
      · exact aux_sym_4420 ((mvpolyFinsetSumDef _).aux_sym_256 0) K.zero_le
    · exact aux_sym_4420 ((mvpolyFinsetSumDef _).aux_sym_256 0) K.zero_le
  · rintro (w | w | w)
    exacts [aux_sym_4420 ((mvpolyFinsetSumDef _).aux_sym_256 0) K.zero_le, aux_sym_4420 ((mvpolyFinsetSumDef _).mul den (mvpoly_lem_226 _)) (by omega),
      aux_sym_4420 (prod _) (by omega)]

end aux_sym_5167.aux_sym_10678.Loc.AuxNs302
