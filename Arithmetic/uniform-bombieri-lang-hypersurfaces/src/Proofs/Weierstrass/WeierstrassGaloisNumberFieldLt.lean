module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField8
public import Proofs.Weierstrass.WeierstrassGaloisNumberFieldLe4
public import Proofs.Valuation.ValuationMvpolyPolyEq6
public import Proofs.Weierstrass.WeierstrassGaloisNumberFieldEq8
public import Proofs.NumberField.NumberFieldValuationIdealLt2

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module Polynomial UpperHalfPlane Filter
open scoped MatrixGroups NNReal Classical

private lemma lt_of_number_field_lem_10 {F : Type} [Field F] [NumberField F]
    {v : HeightOneSpectrum (𝓞 F)} {x : F} (h : 0 < aux_sym_7900 v x) : v.valuation F x < 1 := by
  have h0 : v.valuation F x ≠ 0 := by
    intro h0
    simp [aux_sym_7900, h0] at h
  unfold aux_sym_7900 at h
  rw [← WithZero.log_lt_log h0 one_ne_zero, WithZero.log_one]
  omega

private lemma aux_lt_lem_43 {F : Type} [Field F] [NumberField F]
    {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0) (h : v.valuation F x < 1) :
    0 < aux_sym_7900 v x := by
  have h0 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hl := (WithZero.log_lt_log h0 one_ne_zero).2 h
  rw [WithZero.log_one] at hl
  unfold aux_sym_7900
  omega

private lemma aux_eq_lem_7037 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (x : F) : aux_sym_7900 v (-x) = aux_sym_7900 v x := by
  simp [aux_sym_7900, Valuation.map_neg]

private lemma aux_sym_5099 {K : Type} [Field K] (v : Valuation K ℝ≥0) (n : ℕ) :
    v (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact v.map_add_le ih (by simp)

theorem le_of_weierstrass_galois_lem_3 {L M M' : Type} [Field L] [NumberField L] [Field M] [NumberField M]
    [Algebra L M] [FiniteDimensional L M] [IsGalois L M] [Field M'] [NumberField M']
    [Algebra M M'] (ι : L →+* ℂ) {p : ℕ} [Fact p.Prime] (hp : 10 ^ 40 ≤ p) (τ : Fin 2 → ℍ) (j : Fin 2 → L) (ξ : Fin 2 → Fin 3 → (Fin 2 → ZMod p) → L)
    (hτ : ∀ i, ι (j i) = aux_sym_10519 (τ i) ∧ j i ≠ 0 ∧ j i ≠ 1728 ∧ ∀ k v, ι (ξ i k v) = zmodComplexDef_17 k p v (τ i))
    {κ : M →+* ℂ} {ζ : M} (hζ : IsPrimitiveRoot ζ p)
    (h_step_13970 : κ.comp (algebraMap L M) = ι) {W : WeierstrassCurve L} (hΔ : W.Δ ≠ 0)
    (P : aux_decl_720 L M W p κ ζ) (h_step_24634 : aux_sym_4971 W = j 0) (γ₀ : SL(2, ℤ)) (h_step_13602 : P.τ = γ₀ • τ 0)
    (κ' : M' →+* ℂ) (hκ' : κ'.comp (algebraMap M M') = κ)
    (h_step_828 : ∀ c : ℕ, c = 0 ∨ c = 1728 → subfieldZmodComplexDef κ'.fieldRange p c)
    {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → aux_sym_540 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → aux_sym_540 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : AuxNs1031 t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (e : ℕ) (hle : ∀ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t →
      AnalyticAt ℂ (fun z => R ψ' (τ 0) (ofComplex z)) (τ 1) ∧
        (e : ℕ∞) ≤ analyticOrderAt (fun z => R ψ' (τ 0) (ofComplex z)) (τ 1))
    (H : ℂ → ℂ) (hH : AnalyticAt ℂ H (τ 1))
    (h_step_2868 : ∀ᶠ z in nhds ((τ 1 : ℍ) : ℂ),
      R ψ (τ 0) (ofComplex z) = (aux_sym_10519 (ofComplex z) - aux_sym_10519 (τ 1)) ^ e * H z)
    (ρ : M') (hρ : κ' ρ = H (τ 1)) (h_step_22640 : ρ ≠ 0) (w : HeightOneSpectrum (𝓞 L)) (w'' : HeightOneSpectrum (𝓞 M))
    (w' : HeightOneSpectrum (𝓞 M')) (h₁ : algHomComapDef_4 w' w'') (h₂ : algHomComapDef_4 w'' w) (g : ℝ)
    (hw : aux_sym_7900 w (6 * p : L) = 0 ∧ 0 ≤ aux_sym_7900 w (j 0) ∧ 0 < g ∧ g ≤ aux_sym_7900 w (j 0 - j 1) ∧
      (∀ c : L, c = 0 ∨ c = 1728 → 0 < aux_sym_7900 w (j 0 - c) → g ≤ aux_sym_7900 w (j 0 - c)) ∧
      ∃ S : Matrix (Fin 2) (Fin 2) (ZMod p), S.det = 1 ∧ (S.adjugate * ψ).trace = 0 ∧
        ∀ k v, v ≠ 0 → w.valuation L (ξ 1 k (S.mulVec v) - ξ 0 k v) < 1) :
    ((auxDef_3039 (F := M) w' * auxDef_3039 (F := L) w'' : ℕ) : ℝ) * ⌈g⌉₊ *
      ((N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) / 3 - e) ≤ aux_sym_7900 w' ρ := by
  obtain ⟨h_step_33581, h_step_40599, hg, h_step_9107, aux_sym_8786, S, hS, aux_sym_6778, h_step_7438⟩ := hw
  subst hκ'
  subst h_step_13970
  set K := κ'.fieldRange with h_step_23840
  obtain ⟨v', aux_sym_9549, hv'⟩ := valuation_alg_hom_ne_zero_of_number_field_lem κ' w'' w' h₁
  let f : L →+* K := κ'.rangeRestrictField.comp ((algebraMap M M').comp (algebraMap L M))
  have hfe : ∀ (x : L) (y : ℂ) (hy : y ∈ K), (κ'.comp (algebraMap M M')).comp (algebraMap L M) x = y →
      (⟨y, hy⟩ : K) = f x := fun x y hy h => Subtype.ext h.symm
  have h_step_27698 : ∀ y : ℂ, ∀ x : L, (κ'.comp (algebraMap M M')).comp (algebraMap L M) x = y → y ∈ K :=
    fun y x h => h ▸ ⟨algebraMap M M' (algebraMap L M x), rfl⟩
  set e₂ := auxDef_3039 (F := L) w'' with h_step_14524
  set e₁ := auxDef_3039 (F := M) w' with h_step_55070
  have he₂ : 0 < e₂ := w''.asIdeal.ramificationIdx_pos (𝓞 L)
  have he₁ : 0 < e₁ := w'.asIdeal.ramificationIdx_pos (𝓞 M)
  have hvf : ∀ x : L, x ≠ 0 → v' (f x) = (2 : ℝ≥0) ^ (-((e₂ : ℝ) * aux_sym_7900 w x)) := by
    intro x hx
    have h := aux_sym_9549 (algebraMap L M x) ((_root_.map_ne_zero _).2 hx)
    rw [alg_hom_eq_lem_345 h₂] at h
    refine h.trans ?_
    rw [← NNReal.rpow_intCast]
    push_cast
    rfl
  have h_step_38485 : ∀ (x : L) (n : ℕ), (n : ℤ) ≤ aux_sym_7900 w x →
      v' (f x) ≤ (2 : ℝ≥0) ^ (-((e₂ : ℝ) * n)) := by
    intro x n hn
    by_cases hx : x = 0
    · simp [hx]
    rw [hvf x hx]
    apply NNReal.rpow_le_rpow_of_exponent_le one_le_two
    have : (n : ℝ) ≤ aux_sym_7900 w x := by exact_mod_cast hn
    exact neg_le_neg (mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _))
  have h_step_37856 : ∀ x : L, w.valuation L x < 1 → v' (f x) < 1 := by
    intro x hx1
    by_cases hx : x = 0
    · simp [hx]
    rw [hvf x hx]
    apply NNReal.rpow_lt_one_of_one_lt_of_neg one_lt_two
    have h1 : (0 : ℝ) < aux_sym_7900 w x := by exact_mod_cast aux_lt_lem_43 hx hx1
    have h2 : (0 : ℝ) < e₂ := by exact_mod_cast he₂
    exact neg_neg_of_pos (mul_pos h2 h1)
  have hceil : ∀ o : ℤ, g ≤ o → ((⌈g⌉₊ : ℕ) : ℤ) ≤ o := by
    intro o ho
    have h1 := Nat.ceil_lt_add_one hg.le
    have h2 : (((⌈g⌉₊ : ℕ) : ℤ) : ℝ) < ((o + 1 : ℤ) : ℝ) := by push_cast; linarith
    exact Int.lt_add_one_iff.1 (by exact_mod_cast h2)
  set ε : ℝ≥0 := (2 : ℝ≥0) ^ (-((e₂ : ℝ) * ⌈g⌉₊)) with h_step_14735
  have hε : 0 < ε := NNReal.rpow_pos two_pos
  have aux_sym_3785 : ε ≤ 1 := by
    rw [h_step_14735, ← NNReal.rpow_zero 2]
    apply NNReal.rpow_le_rpow_of_exponent_le one_le_two
    have : (0 : ℝ) ≤ (e₂ : ℝ) * ⌈g⌉₊ := by positivity
    linarith
  have aux_sym_1391 : aux_sym_10519 (τ 0) ∈ K := h_step_27698 _ _ (hτ 0).1
  have hj₁ : aux_sym_10519 (τ 1) ∈ K := h_step_27698 _ _ (hτ 1).1
  have h_step_17685 : ∀ k a, zmodComplexDef_17 k p a (τ 0) ∈ K := fun k a => h_step_27698 _ _ ((hτ 0).2.2.2 k a)
  have h_step_37497 : ∀ k a, zmodComplexDef_17 k p a (τ 1) ∈ K := fun k a => h_step_27698 _ _ ((hτ 1).2.2.2 k a)
  have hHK : H (τ 1) ∈ K := hρ ▸ ⟨ρ, rfl⟩
  have hinj := ((κ'.comp (algebraMap M M')).comp (algebraMap L M)).injective
  have h0 : aux_sym_10519 (τ 1) ≠ 0 := by
    rw [← (hτ 1).1]
    exact (_root_.map_ne_zero _).2 (hτ 1).2.1
  have h1728 : aux_sym_10519 (τ 1) ≠ 1728 := by
    rw [← (hτ 1).1]
    intro h
    apply (hτ 1).2.2.1
    apply hinj
    rw [h, map_ofNat]
  have h_step_8903 : ∀ k a, a ≠ 0 → v' (⟨_, h_step_37497 k (S.mulVec a)⟩ - ⟨_, h_step_17685 k a⟩) < 1 := by
    intro k a ha
    rw [hfe _ _ _ ((hτ 1).2.2.2 k _), hfe _ _ _ ((hτ 0).2.2.2 k a), ← map_sub]
    exact h_step_37856 _ (h_step_7438 k a ha)
  have h_step_18966 : v' (⟨_, hj₁⟩ - ⟨_, aux_sym_1391⟩) ≤ ε := by
    rw [hfe _ _ _ (hτ 1).1, hfe _ _ _ (hτ 0).1, ← map_sub]
    apply h_step_38485
    rw [← neg_sub, aux_eq_lem_7037]
    exact hceil _ h_step_9107
  have hbound : v' ⟨H (τ 1), hHK⟩ ≤ ε ^ ((N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) / 3 - e) := by
    have hell : ∀ c : ℕ, (c = 0 ∨ c = 1728) → 0 < aux_sym_7900 w (j 0 - c) →
        v' ⟨H (τ 1), hHK⟩ ≤ ε ^ ((N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) / 3 - e) := by
      intro c hc hpos
      have aux_sym_10160 : (c : L) = 0 ∨ (c : L) = 1728 := by
        rcases hc with rfl | rfl
        · simp
        · right; norm_num
      have hjc : w.valuation L (aux_sym_4971 W - c) < 1 := by
        rw [h_step_24634]
        exact lt_of_number_field_lem_10 hpos
      have h_step_27818 : v' (⟨_, aux_sym_1391⟩ - (c : K)) ≤ ε := by
        rw [hfe _ _ _ (hτ 0).1, ← map_natCast f c, ← map_sub]
        exact h_step_38485 _ _ (hceil _ (aux_sym_8786 _ aux_sym_10160 hpos))
      have h_step_36533 : v' (⟨_, hj₁⟩ - (c : K)) ≤ ε := by
        have : (⟨_, hj₁⟩ - (c : K) : K) = (⟨_, hj₁⟩ - ⟨_, aux_sym_1391⟩) + (⟨_, aux_sym_1391⟩ - (c : K)) := by ring
        rw [this]
        exact v'.map_add_le h_step_18966 h_step_27818
      exact le_of_weierstrass_galois_lem_4 hp hζ hΔ P h₂ h_step_33581 hc hjc K
        (fun x => ⟨algebraMap M M' x, rfl⟩) v' aux_sym_9549 (h_step_828 c hc) hR ψ S hψ hS aux_sym_6778 (τ 0) (τ 1) γ₀
        h_step_13602 aux_sym_1391 hj₁ h0 h1728 h_step_17685 h_step_37497 h_step_8903 ε hε aux_sym_3785 h_step_27818 h_step_36533 e hle H hH.continuousAt h_step_2868 hHK
    by_cases hc0 : 0 < aux_sym_7900 w (j 0 - ((0 : ℕ) : L))
    · exact hell 0 (Or.inl rfl) hc0
    by_cases hc1 : 0 < aux_sym_7900 w (j 0 - ((1728 : ℕ) : L))
    · exact hell 1728 (Or.inr rfl) hc1
    simp only [Nat.cast_zero, sub_zero, not_lt] at hc0
    have h_step_34386 : aux_sym_7900 w (j 0) = 0 := le_antisymm hc0 h_step_40599
    have hu : v' ⟨_, aux_sym_1391⟩ = 1 := by
      rw [hfe _ _ _ (hτ 0).1, hvf _ (hτ 0).2.1, h_step_34386]
      simp
    have hu' : v' (⟨_, aux_sym_1391⟩ - 1728) = 1 := by
      have aux_sym_8036 : j 0 - 1728 ≠ 0 := sub_ne_zero.2 (hτ 0).2.2.1
      have hf : (⟨_, aux_sym_1391⟩ - 1728 : K) = f (j 0 - 1728) := by
        rw [hfe _ _ _ (hτ 0).1, map_sub, map_ofNat]
      apply le_antisymm
      · rw [sub_eq_add_neg]
        apply v'.map_add_le (le_of_eq hu)
        rw [Valuation.map_neg]
        exact_mod_cast aux_sym_5099 v' 1728
      · rw [hf, hvf _ aux_sym_8036, ← NNReal.rpow_zero 2]
        apply NNReal.rpow_le_rpow_of_exponent_le one_le_two
        have : (aux_sym_7900 w (j 0 - 1728) : ℝ) ≤ 0 := by exact_mod_cast (not_lt.1 (by exact_mod_cast hc1))
        have : (0 : ℝ) ≤ e₂ := Nat.cast_nonneg _
        nlinarith
    have h_step_14477 : v' ((6 * p : ℕ) : K) = 1 := by
      have aux_sym_10106 : (6 * p : L) ≠ 0 := by
        have : ((6 * p : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.2 (by have := (Fact.out : p.Prime).pos; omega)
        exact_mod_cast this
      have : ((6 * p : ℕ) : K) = f (6 * p : L) := by rw [← map_natCast f]; push_cast; rfl
      rw [this, hvf _ aux_sym_10106, h_step_33581]
      simp
    have hcyc : ∀ x ∈ aux_sym_540 p, x ∈ K := by
      have hle : aux_sym_540 p ≤ K.toSubring := by
        rw [aux_sym_540, Subring.closure_le, Set.singleton_subset_iff]
        have hprim : IsPrimitiveRoot ((κ'.comp (algebraMap M M')) ζ) p :=
          hζ.map_of_injective (κ'.comp (algebraMap M M')).injective
        have aux_sym_5406 : ((ZMod.stdAddChar (1 : ZMod p) : ℂ)) ^ p = 1 := by
          rw [← AddChar.map_nsmul_eq_pow]
          simp
        obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one aux_sym_5406
        rw [← hi]
        exact pow_mem (⟨algebraMap M M' ζ, rfl⟩ : (κ'.comp (algebraMap M M')) ζ ∈ K) i
      exact fun x hx => hle hx
    have hgen := le_of_valuation_matrix_lem hp K v' hcyc h_step_14477 hR ψ S hψ hS aux_sym_6778 (τ 0) (τ 1)
      aux_sym_1391 hj₁ h0 h1728 hu hu' h_step_17685 h_step_37497 (h_step_8903 0) ε hε aux_sym_3785 h_step_18966 e hle H hH.continuousAt h_step_2868 hHK
    refine hgen.trans (NNReal.rpow_le_rpow_of_exponent_ge hε aux_sym_3785 ?_)
    have : (0 : ℝ) ≤ (N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) := by positivity
    linarith
  have h_step_19964 : (⟨H (τ 1), hHK⟩ : K) = ⟨κ' ρ, ρ, rfl⟩ := Subtype.ext hρ.symm
  rw [h_step_19964, hv' ρ h_step_22640, h_step_14735, ← NNReal.rpow_mul] at hbound
  set x : ℝ := (N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) / 3 - e
  have h_step_29089 : (0 : ℝ) < e₁ := by exact_mod_cast he₁
  have aux_sym_4200 : -(aux_sym_7900 w' ρ : ℝ) / e₁ ≤ -((e₂ : ℝ) * ⌈g⌉₊) * x := by
    by_contra hlt
    push Not at hlt
    exact absurd hbound (not_le.2 (NNReal.rpow_lt_rpow_of_exponent_lt one_lt_two hlt))
  rw [div_le_iff₀ h_step_29089] at aux_sym_4200
  push_cast
  nlinarith

end AuxNs3019.AuxNs273
