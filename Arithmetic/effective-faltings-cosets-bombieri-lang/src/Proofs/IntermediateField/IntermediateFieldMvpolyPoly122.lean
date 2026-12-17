module
public import Proofs.Galois.GaloisIntermediateFieldNumberField35

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs6472
open aux_sym_5167.aux_sym_10678.Core MvPolynomial IntermediateField

namespace IntermediateFieldMvpolyNs19

def finsetSumDef_76 (G : ℕ → ℕ) (b : ℕ) : ℕ := ∑ i ∈ Finset.range (b + 1), G i

theorem aux_mono_lem_31 (G : ℕ → ℕ) : Monotone (finsetSumDef_76 G) := fun _ _ h =>
  Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ h))

theorem aux_le_lem_2076 (G : ℕ → ℕ) (b : ℕ) : G b ≤ finsetSumDef_76 G b :=
  Finset.single_le_sum (f := G) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ b)

def auxDef_5779 (F V : ℕ → ℕ) (b : ℕ) : ℕ :=
  F (F (V b + 2 * b + 2) + (V b + 2 * b + 2)) + (F (V b + 2 * b + 2) + (V b + 2 * b + 2))

theorem mvpoly_lem_55 {σ : Type} (c : ℤ) : mvpolyCoeffSumDef_18 (C c : MvPolynomial σ ℤ) = c.natAbs := by
  classical
  unfold mvpolyCoeffSumDef_18
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [C_apply, support_monomial, if_neg hc, Finset.sum_singleton, coeff_monomial, if_pos rfl]

theorem mvpoly_lem_191 {X : ℕ} {σ : Type} : aux_sym_270 X 0 (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [← C_1, mvpoly_lem_55]
  simp

theorem aux_lem_12292 {X : ℕ} (hX : 2 ≤ X) {σ : Type} (i : σ) : aux_sym_270 X 1 (MvPolynomial.X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by rw [totalDegree_X], ?_⟩
  unfold mvpolyCoeffSumDef_18
  rw [support_X, Finset.sum_singleton, coeff_X]
  simpa using (by omega : 1 ≤ X)

theorem mvpoly_lem_218 {X a : ℕ} {σ : Type} {c : ℤ} (h : c.natAbs ≤ X ^ a) : aux_sym_270 X a (C c : MvPolynomial σ ℤ) :=
  ⟨by rw [totalDegree_C]; exact Nat.zero_le _, by rw [mvpoly_lem_55]; exact h⟩

theorem aux_lem_30828 (hSC : mvpolyAevalDef_75) {X a b : ℕ} (hX : 2 ≤ X) {σ : Type} {P : MvPolynomial σ ℤ}
    (h : aux_sym_270 X a P) (hab : a ≤ b) : aux_sym_270 X b P :=
  (hSC σ X a b P P hX).1 h hab

theorem mvpoly_prod_lem_6 (hSC : mvpolyAevalDef_75) {X : ℕ} (hX : 2 ≤ X) {σ : Type} :
    ∀ (n : ℕ) (f : Fin n → σ), aux_sym_270 X n (∏ i, (MvPolynomial.X (f i) : MvPolynomial σ ℤ))
  | 0, f => by simpa using mvpoly_lem_191 (σ := σ) (X := X)
  | n + 1, f => by
    rw [Fin.prod_univ_succ]
    have h := (hSC σ X 1 n _ _ hX).2.2.2.1 (aux_lem_12292 hX (f 0)) (mvpoly_prod_lem_6 hSC hX n fun i => f i.succ)
    rwa [Nat.add_comm 1 n] at h

theorem aux_lem_4770 {X s : ℕ} (hX : 2 ≤ X) (n : ℕ) : AuxNs211 X n (1 : auxDef_9537 s) := by
  intro χ r hr _
  rw [map_one, norm_one]
  have hX2 : (2 : ℝ) ≤ X := by exact_mod_cast hX
  exact one_le_pow₀ (by nlinarith)

theorem aux_lem_26520 (h_step_52281 : auxDef_4380) {X a n s : ℕ} {K : intermediateFieldDef_17 s} {f : K} (hX : 2 ≤ X) (h : aux_sym_907 X a f)
    (han : a ≤ n) : aux_sym_907 X n f := by
  obtain ⟨y, z, hy, hz, aux_sym_4960, sz, h_step_18726, e⟩ := h
  exact ⟨y, z, hy, hz, (h_step_52281 s X a n y y hX).1 aux_sym_4960 han, (h_step_52281 s X a n z z hX).1 sz han, h_step_18726, e⟩

theorem aux_lem_24765 {X n s : ℕ} {K : intermediateFieldDef_17 s} (hX : 2 ≤ X) : aux_sym_907 X n (1 : K) :=
  ⟨1, 1, by simpa using one_mem K, by simpa using one_mem K, aux_lem_4770 hX n, aux_lem_4770 hX n, one_ne_zero,
    by simp⟩

theorem aux_ne_zero_lem_77 {K : Type} [Field K] (a : K) : auxDef_12804 a ≠ 0 := by
  unfold auxDef_12804
  split_ifs with h
  · exact one_ne_zero
  · exact h

theorem aux_lem_25909 {X n s : ℕ} {K : intermediateFieldDef_17 s} (hX : 2 ≤ X) {a : K} (h : aux_sym_907 X n a) : aux_sym_907 X n (auxDef_12804 a) := by
  unfold auxDef_12804
  split_ifs
  · exact aux_lem_24765 hX
  · exact h

theorem aux_ne_zero_lem_292 (h_step_52281 : auxDef_4380) {X s : ℕ} (hX : 2 ≤ X) (K : intermediateFieldDef_17 s) (i : Fin s) :
    mvpolyAlgHomDef_19 K i ≠ 0 ∧ aux_sym_907 X 1 (mvpolyAlgHomDef_19 K i) := by
  have hcoe : ((ringHomDef (MvPolynomial.X i) : auxDef_9537 s) : auxDef_5737 s) =
      algebraMap (localizationDef_13 s) (auxDef_5737 s) (algebraMap (mvpolyDef_89 s) (localizationDef_13 s) (MvPolynomial.X i)) := by
    rw [← IsScalarTower.algebraMap_apply]
    rfl
  refine ⟨(map_ne_zero_iff _ (algebraMap (localizationDef_13 s) K).injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective (mvpolyDef_89 s) (localizationDef_13 s))).mpr (X_ne_zero i)),
    ringHomDef (MvPolynomial.X i), 1, ?_, by simpa using one_mem K,
    (h_step_52281 s X 1 1 0 0 hX).2.2.2.2.1 _ (aux_lem_12292 hX i), aux_lem_4770 hX 1, one_ne_zero, ?_⟩
  · rw [hcoe]
    exact K.algebraMap_mem _
  · rw [hcoe, OneMemClass.coe_one, mul_one]
    rfl

theorem aux_lem_30789 {s : ℕ} (Θ : auxDef_9537 s) : IsIntegral (localizationDef_13 s) (Θ : auxDef_5737 s) :=
  IsIntegral.tower_top (A := localizationDef_13 s) (Θ.2 : IsIntegral (mvpolyDef_89 s) (Θ : auxDef_5737 s))

theorem aux_lem_22560 {s : ℕ} (Θ : auxDef_9537 s) : FiniteDimensional (localizationDef_13 s) (auxDef_13582 Θ) :=
  IntermediateField.adjoin.finiteDimensional (aux_lem_30789 Θ)

theorem poly_finrank_le_lem {s : ℕ} (Θ : auxDef_9537 s) :
    Module.finrank (localizationDef_13 s) (auxDef_13582 Θ) ≤ (minpoly (mvpolyDef_89 s) Θ).natDegree := by
  have hΘ : IsIntegral (mvpolyDef_89 s) Θ := integralClosure.isIntegral Θ
  have hm := minpoly.monic hΘ
  rw [IntermediateField.adjoin.finrank (aux_lem_30789 Θ)]
  have h0 : Polynomial.aeval (Θ : auxDef_5737 s) ((minpoly (mvpolyDef_89 s) Θ).map (algebraMap (mvpolyDef_89 s) (localizationDef_13 s))) = 0 := by
    rw [Polynomial.aeval_map_algebraMap]
    have h := Polynomial.aeval_algHom_apply (auxDef_9537 s).val Θ (minpoly (mvpolyDef_89 s) Θ)
    rw [minpoly.aeval, map_zero] at h
    exact h
  calc (minpoly (localizationDef_13 s) (Θ : auxDef_5737 s)).natDegree
      ≤ ((minpoly (mvpolyDef_89 s) Θ).map (algebraMap (mvpolyDef_89 s) (localizationDef_13 s))).natDegree :=
        Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ h0) (hm.map _).ne_zero
    _ = (minpoly (mvpolyDef_89 s) Θ).natDegree := hm.natDegree_map _

theorem ne_zero_of_complex_finset_lem_4 (hSC : mvpolyAevalDef_75) (h_step_52281 : auxDef_4380) {F V : ℕ → ℕ}
    (hF : AuxNs6562 F) (hV : complexDef_369 V) (X b₀ b₁ b s d : ℕ) (t : Fin s → ℚ) (c : Fin d → ℂ)
    (𝔽 : AuxNs4659 X b₀ s d t c) (𝒟 : AuxNs2465 (auxDef_13582 𝔽.Θ)) (S : Finset (Frame d s))
    (𝒯 : AuxNs2436 𝒟 (auxDef_5146 𝔽.aux_sym_6651 𝔽.conj) X b₁ S) (hX : 2 ≤ X) (hb₀ : b₀ ≤ b) (hb₁ : b₁ ≤ b)
    (hs : s ≤ b) (hd : d ≤ b) (hc : ∀ i, c i ≠ 0 ∧ c i ≠ 1) (φ : finsetDef_344 d s S) :
    𝒯.aux_sym_104 φ ≠ 0 ∧ aux_sym_907 X (auxDef_5779 F V b) (𝒯.aux_sym_104 φ) := by
  obtain ⟨B₀, hB₀⟩ : ∃ B₀, B₀ = V b + 2 * b + 2 := ⟨_, rfl⟩
  obtain ⟨B₁, hB₁⟩ : ∃ B₁, B₁ = F B₀ + B₀ := ⟨_, rfl⟩
  obtain ⟨B₂, hB₂⟩ : ∃ B₂, B₂ = F B₁ + B₁ := ⟨_, rfl⟩
  have hfi : auxDef_5779 F V b = B₂ := by rw [auxDef_5779, ← hB₀, ← hB₁, ← hB₂]
  rw [hfi]
  haveI : FiniteDimensional (localizationDef_13 s) (auxDef_13582 𝔽.Θ) := aux_lem_22560 𝔽.Θ
  have hrank : ∀ n, b ≤ n → Module.finrank (localizationDef_13 s) (auxDef_13582 𝔽.Θ) ≤ n := fun n hn =>
    (poly_finrank_le_lem 𝔽.Θ).trans (𝔽.hΘ.2.trans (hb₀.trans hn))
  have h_step_45528 := fun n (hn : b ≤ n) => hF X n s (auxDef_13582 𝔽.Θ) 𝒟 hX (hs.trans hn) (hrank n hn)
  have h_step_48307 : b ≤ B₀ := by omega
  have h_step_52432 : b ≤ B₁ := by omega
  have h_step_26428 : b ≤ B₂ := by omega
  have h_step_11492 : F B₀ ≤ B₁ := by omega
  have h_step_34059 : F B₁ ≤ B₂ := by omega
  have h_step_18204 : 𝔽.χ (𝔽.g₀ : auxDef_9537 s) = (𝔽.g₀ : ℂ) := map_intCast 𝔽.χ 𝔽.g₀
  have hg0 : (𝔽.g₀ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr 𝔽.hg.1
  have h_step_13974 : (𝔽.g₀ : auxDef_9537 s) ≠ 0 := fun h => hg0 (by rw [← h_step_18204, h, map_zero])
  have h_step_46364 : ((𝔽.g₀ : auxDef_9537 s) : auxDef_5737 s) = (𝔽.g₀ : auxDef_5737 s) := map_intCast (auxDef_9537 s).val 𝔽.g₀
  have h_step_37401 : (𝔽.g₀ : auxDef_5737 s) ≠ 0 := by
    intro h
    apply h_step_13974
    apply Subtype.ext
    rw [h_step_46364, h]
    rfl
  have h_step_47195 : ∀ i, ((𝔽.conj i : auxDef_13582 𝔽.Θ) : auxDef_5737 s) = (𝔽.y i : auxDef_5737 s) / (𝔽.g₀ : auxDef_5737 s) := by
    intro i
    show (auxDef_13582 𝔽.Θ).val (⟨𝔽.y i, (𝔽.hy i).1⟩ / (𝔽.g₀ : auxDef_13582 𝔽.Θ)) = _
    rw [map_div₀, map_intCast]
    rfl
  have hx0 : ∀ i, 𝔽.conj i ≠ 0 := by
    intro i h
    have h1 : (𝔽.y i : auxDef_5737 s) / 𝔽.g₀ = 0 := by
      rw [← h_step_47195]
      exact congrArg Subtype.val h
    rcases div_eq_zero_iff.mp h1 with h1 | h1
    · have h3 : 𝔽.y i = 0 := Subtype.ext h1
      have h2 := (𝔽.hy i).2.2
      rw [h3, map_zero] at h2
      exact (hc i).1 ((mul_eq_zero.mp h2.symm).resolve_left hg0)
    · exact h_step_37401 h1
  have hx1 : ∀ i, 1 - 𝔽.conj i ≠ 0 := by
    intro i h
    have h1 : (𝔽.y i : auxDef_5737 s) / 𝔽.g₀ = 1 := by
      rw [← h_step_47195]
      exact congrArg Subtype.val (sub_eq_zero.mp h).symm
    rw [div_eq_one_iff_eq h_step_37401] at h1
    have h3 : 𝔽.y i = (𝔽.g₀ : auxDef_9537 s) := Subtype.ext (h1.trans h_step_46364.symm)
    have h2 := (𝔽.hy i).2.2
    rw [h3, h_step_18204] at h2
    exact (hc i).2 (mul_left_cancel₀ hg0 (h2.symm.trans (mul_one _).symm))
  have h_step_25500 : AuxNs211 X b₀ (𝔽.g₀ : auxDef_9537 s) := by
    have h := (h_step_52281 s X b₀ b₀ 0 0 hX).2.2.2.2.1 (C 𝔽.g₀) (mvpoly_lem_218 𝔽.hg.2)
    rwa [eq_intCast C, map_intCast] at h
  have h_step_26656 : ∀ i, aux_sym_907 X B₀ (𝔽.conj i) := fun i => aux_lem_26520 h_step_52281 hX
    ⟨𝔽.y i, 𝔽.g₀, (𝔽.hy i).1, by rw [h_step_46364]; exact intCast_mem _ _, (𝔽.hy i).2.1, h_step_25500, h_step_13974,
      by rw [h_step_47195, h_step_46364, div_mul_cancel₀ _ h_step_37401]⟩ (by omega)
  have h_step_7743 : AuxNs211 X 0 𝔽.ζ := by
    intro χ' r _ _
    have aux_sym_5406 : ‖χ' 𝔽.ζ‖ ^ d.factorial = 1 := by rw [← norm_pow, ← map_pow, 𝔽.hζ.2.1, map_one, norm_one]
    rw [pow_zero]
    exact le_of_eq ((pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.factorial_ne_zero d)).mp aux_sym_5406)
  have h_step_6134 : aux_sym_907 X 0 𝔽.aux_sym_6651 :=
    ⟨𝔽.ζ, 1, 𝔽.hζ.1, by simpa using one_mem (auxDef_13582 𝔽.Θ), h_step_7743, aux_lem_4770 hX 0, one_ne_zero, by
      rw [OneMemClass.coe_one, mul_one]
      rfl⟩
  have aux_sym_4691 : 𝔽.aux_sym_6651 ≠ 0 := by
    intro h
    have h1 : (𝔽.ζ : auxDef_5737 s) = 0 := congrArg Subtype.val h
    have h2 : 𝔽.ζ = 0 := Subtype.ext h1
    have h3 := 𝔽.hζ.2.1
    rw [h2, zero_pow (Nat.factorial_ne_zero d)] at h3
    exact zero_ne_one h3
  have h_step_40667 : ∀ j, mvpolyAlgHomDef_19 (auxDef_13582 𝔽.Θ) j ≠ 0 ∧ aux_sym_907 X B₀ (mvpolyAlgHomDef_19 (auxDef_13582 𝔽.Θ) j) := fun j =>
    ⟨(aux_ne_zero_lem_292 h_step_52281 hX _ j).1, aux_lem_26520 h_step_52281 hX (aux_ne_zero_lem_292 h_step_52281 hX _ j).2 (by omega)⟩
  have aux_sym_1515 : ∀ a : AuxNs323 d, auxDef_5146 𝔽.aux_sym_6651 𝔽.conj a ≠ 0 ∧ aux_sym_907 X B₀ (auxDef_5146 𝔽.aux_sym_6651 𝔽.conj a) :=
    fun a => ⟨aux_ne_zero_lem_77 _, aux_lem_26520 h_step_52281 hX (hV X b₀ b s d t c 𝔽 hX hb₀ hs hd a).1 (by omega)⟩
  have hbase : ∀ a : AuxNs323 d, auxDef_12804 (a.aux_sym_363 𝔽.aux_sym_6651 𝔽.conj) ≠ 0 ∧ aux_sym_907 X B₀ (auxDef_12804 (a.aux_sym_363 𝔽.aux_sym_6651 𝔽.conj)) :=
    fun a => ⟨aux_ne_zero_lem_77 _, aux_lem_26520 h_step_52281 hX (hV X b₀ b s d t c 𝔽 hX hb₀ hs hd a).2 (by omega)⟩
  have hframe : ∀ (β : Fin s → Option (AuxNs323 d)) (i : Fin s),
      optionDef_16 (auxDef_5146 𝔽.aux_sym_6651 𝔽.conj) β i ≠ 0 ∧ aux_sym_907 X B₀ (optionDef_16 (auxDef_5146 𝔽.aux_sym_6651 𝔽.conj) β i) := by
    intro β i
    unfold optionDef_16
    cases β i with
    | none => exact h_step_40667 i
    | some a => exact aux_sym_1515 a
  have h_step_5968 : ∀ (β : Fin s → Option (AuxNs323 d)) (j : Fin s) (o : Option (Fin s)),
      aux_sym_907 X B₀ (optionDef_98 (auxDef_5146 𝔽.aux_sym_6651 𝔽.conj) β j o) := by
    intro β j o
    cases o with
    | none => exact (h_step_40667 j).2
    | some i => exact (hframe β i).2
  have h_step_27123 : ∀ (β : S) (o : Option (Fin s)), aux_sym_270 X B₀ (pderiv o (𝒯.P β)) := fun β o =>
    aux_lem_30828 hSC hX ((hSC _ X b₁ b₁ (𝒯.P β) (𝒯.P β) hX).2.2.2.2.1 o (𝒯.aux_sym_8781 β).2) (by omega)
  have hpd : ∀ (β : S) (o : Option (Fin s)), aux_sym_907 X B₂
      (auxDef_12804 (aeval (optionDef_98 (auxDef_5146 𝔽.aux_sym_6651 𝔽.conj) (β : Fin s → Option (AuxNs323 d)) (𝒯.pos β))
        (pderiv o (𝒯.P β)))⁻¹) := by
    intro β o
    have hE := (h_step_45528 B₀ h_step_48307).2.2 (Option (Fin s)) (optionDef_98 (auxDef_5146 𝔽.aux_sym_6651 𝔽.conj) β (𝒯.pos β))
      (pderiv o (𝒯.P β)) (by rw [Fintype.card_option, Fintype.card_fin]; omega) (h_step_5968 β (𝒯.pos β))
      (h_step_27123 β o)
    exact aux_lem_26520 h_step_52281 hX (aux_lem_25909 hX ((h_step_45528 B₁ h_step_52432).1 _ (aux_lem_26520 h_step_52281 hX hE h_step_11492)).1) (by omega)
  have hderiv : ∀ i j, aux_sym_907 X B₂ (auxDef_12804 (𝒟.D j (𝔽.conj i))) := fun i j =>
    aux_lem_26520 h_step_52281 hX (aux_lem_25909 hX (((h_step_45528 B₀ h_step_48307).1 _ (h_step_26656 i)).2 j)) (by omega)
  have hsub : ∀ i, aux_sym_907 X B₂ (1 - 𝔽.conj i) := by
    intro i
    have hP : aux_sym_270 X B₀ (1 + -MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ) :=
      aux_lem_30828 hSC hX ((hSC (Fin 1) X 0 1 1 (-MvPolynomial.X 0) hX).2.2.1 mvpoly_lem_191
        ((hSC (Fin 1) X 1 1 (MvPolynomial.X 0) (MvPolynomial.X 0) hX).2.1 (aux_lem_12292 hX 0))) (by omega)
    have h := (h_step_45528 B₀ h_step_48307).2.2 (Fin 1) (fun _ => 𝔽.conj i) _ (by rw [Fintype.card_fin]; omega)
      (fun _ => h_step_26656 i) hP
    rw [map_add, map_one, map_neg, aeval_X, ← sub_eq_add_neg] at h
    exact aux_lem_26520 h_step_52281 hX h (by omega)
  have h_step_13197 : ∀ β : S,
      (∏ i, optionDef_16 (auxDef_5146 𝔽.aux_sym_6651 𝔽.conj) β i) / 𝒟.det (optionDef_16 (auxDef_5146 𝔽.aux_sym_6651 𝔽.conj) β) ≠ 0 ∧
      aux_sym_907 X B₂ ((∏ i, optionDef_16 (auxDef_5146 𝔽.aux_sym_6651 𝔽.conj) β i) /
        𝒟.det (optionDef_16 (auxDef_5146 𝔽.aux_sym_6651 𝔽.conj) β)) := by
    intro β
    have hP : (∏ i, optionDef_16 (auxDef_5146 𝔽.aux_sym_6651 𝔽.conj) β i) =
        aeval (optionDef_16 (auxDef_5146 𝔽.aux_sym_6651 𝔽.conj) β) (∏ i : Fin s, (MvPolynomial.X i : MvPolynomial (Fin s) ℤ)) := by
      rw [map_prod]
      simp only [aeval_X]
    have aux_sym_8200 : aux_sym_907 X (F B₀) (∏ i, optionDef_16 (auxDef_5146 𝔽.aux_sym_6651 𝔽.conj) β i) := by
      rw [hP]
      exact (h_step_45528 B₀ h_step_48307).2.2 (Fin s) _ _ (by rw [Fintype.card_fin]; omega) (fun i => (hframe β i).2)
        (aux_lem_30828 hSC hX (mvpoly_prod_lem_6 hSC hX s id) (by omega))
    have aux_sym_6395 : aux_sym_907 X (F B₀) (𝒟.det (optionDef_16 (auxDef_5146 𝔽.aux_sym_6651 𝔽.conj) β)) :=
      (h_step_45528 B₀ h_step_48307).2.1 _ (fun a => (hframe β a).2)
    have hinv : aux_sym_907 X B₁ (𝒟.det (optionDef_16 (auxDef_5146 𝔽.aux_sym_6651 𝔽.conj) β))⁻¹ :=
      ((h_step_45528 B₁ h_step_52432).1 _ (aux_lem_26520 h_step_52281 hX aux_sym_6395 h_step_11492)).1
    have h_step_10359 : aux_sym_270 X B₁ (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) :=
      aux_lem_30828 hSC hX ((hSC (Fin 2) X 1 1 _ _ hX).2.2.2.1 (aux_lem_12292 hX 0) (aux_lem_12292 hX 1)) (by omega)
    have hq : (∏ i, optionDef_16 (auxDef_5146 𝔽.aux_sym_6651 𝔽.conj) β i) / 𝒟.det (optionDef_16 (auxDef_5146 𝔽.aux_sym_6651 𝔽.conj) β) =
        aeval ![∏ i, optionDef_16 (auxDef_5146 𝔽.aux_sym_6651 𝔽.conj) β i, (𝒟.det (optionDef_16 (auxDef_5146 𝔽.aux_sym_6651 𝔽.conj) β))⁻¹]
          (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) := by
      simp [div_eq_mul_inv]
    refine ⟨div_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => (hframe β i).1) (𝒯.aux_sym_8781 β).1, ?_⟩
    rw [hq]
    refine aux_lem_26520 h_step_52281 hX ((h_step_45528 B₁ h_step_52432).2.2 (Fin 2) _ _ (by rw [Fintype.card_fin]; omega) ?_ h_step_10359) h_step_34059
    intro i
    fin_cases i
    · exact aux_lem_26520 h_step_52281 hX aux_sym_8200 h_step_11492
    · exact hinv
  have h_step_7688 : ∀ ψ, 𝒯.aux_sym_104 (false, ψ) ≠ 0 ∧ aux_sym_907 X B₂ (𝒯.aux_sym_104 (false, ψ)) := by
    rintro (j | a | a | ⟨i, _ | _⟩ | ⟨i, j⟩ | ⟨⟩ | ⟨β, k⟩)
    · exact ⟨(h_step_40667 j).1, aux_lem_26520 h_step_52281 hX (h_step_40667 j).2 (by omega)⟩
    · exact ⟨(aux_sym_1515 a).1, aux_lem_26520 h_step_52281 hX (aux_sym_1515 a).2 (by omega)⟩
    · exact ⟨(hbase a).1, aux_lem_26520 h_step_52281 hX (hbase a).2 (by omega)⟩
    · exact ⟨hx0 i, aux_lem_26520 h_step_52281 hX (h_step_26656 i) (by omega)⟩
    · exact ⟨hx1 i, hsub i⟩
    · exact ⟨aux_ne_zero_lem_77 _, hderiv i j⟩
    · exact ⟨aux_sym_4691, aux_lem_26520 h_step_52281 hX h_step_6134 (Nat.zero_le _)⟩
    · simp only [AuxNs2436.aux_sym_104, Bool.false_eq_true, ↓reduceIte, Sum.elim_inr]
      fin_cases k <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
      · exact ⟨aux_ne_zero_lem_77 _, hpd β none⟩
      · exact ⟨aux_ne_zero_lem_77 _, hpd β (some (𝒯.pos β))⟩
      · exact h_step_13197 β
  obtain ⟨e, ψ⟩ := φ
  cases e
  · exact h_step_7688 ψ
  · have h : 𝒯.aux_sym_104 (true, ψ) = (𝒯.aux_sym_104 (false, ψ))⁻¹ := rfl
    rw [h]
    exact ⟨inv_ne_zero (h_step_7688 ψ).1, ((h_step_45528 B₂ h_step_26428).1 _ (h_step_7688 ψ).2).1⟩

end IntermediateFieldMvpolyNs19

open IntermediateFieldMvpolyNs19 in
theorem aux_lem_1125 : auxDef_3602 := by
  rintro hSC h_step_52281 ⟨G₁, hG₁⟩ ⟨G₂, hG₂⟩
  refine ⟨auxDef_5779 (finsetSumDef_76 G₁) (finsetSumDef_76 G₂), fun G _ hle => ?_⟩
  have hF := hG₁ _ (aux_mono_lem_31 G₁) (aux_le_lem_2076 G₁)
  have hV := hG₂ _ (aux_mono_lem_31 G₂) (aux_le_lem_2076 G₂)
  intro X b₀ b₁ b s d t c 𝔽 𝒟 S 𝒯 hX hb₀ hb₁ hs hd hc φ
  obtain ⟨h0, hfr⟩ := ne_zero_of_complex_finset_lem_4 hSC h_step_52281 hF hV X b₀ b₁ b s d t c 𝔽 𝒟 S 𝒯 hX hb₀ hb₁ hs hd hc φ
  exact ⟨h0, aux_lem_26520 h_step_52281 hX hfr (hle b)⟩

end aux_sym_5167.aux_sym_10678.AuxNs6472
