module

public import Proofs.PolynomialRings.AbelianHeightsNs378NcardLePred2
public import Proofs.AbelianHeights.AbelianHeightsNs378FinrankLt100

public section

namespace Corollaries.AbelianHeightsNs378

open Module AbcStatement Corollaries.ArtinGaloisNs490 Corollaries.WittSubspaceNs402

private theorem inj_mem_of_ncard_lem_4 {α : Type*} {S : Set α} {k : ℕ}
    (h : (k : ℕ∞) ≤ S.encard) : ∃ f : Fin k → α, Function.Injective f ∧ ∀ i, f i ∈ S := by
  obtain ⟨T, hTS, hT⟩ := Set.exists_subset_encard_eq h
  have hfin : T.Finite := Set.finite_of_encard_eq_coe hT
  have hcard : Nat.card T = k := by
    rw [Nat.card_coe_set_eq, ← Nat.cast_inj (R := ℕ∞), hfin.cast_ncard_eq, hT]
  have : Finite T := hfin
  let g : Fin k ≃ T := (finCongr hcard.symm).trans (Finite.equivFin T).symm
  exact ⟨fun i => g i, Subtype.val_injective.comp g.injective, fun i => hTS (g i).2⟩

variable {K : Type} [Field K]

private theorem polynomial_rings_ne_zero_lem_336 {a b c z : K} (hab : a ≠ b) (hac : a ≠ c) (hzb : z ≠ b)
    (deriv_card_coeff_prop_lem : z ≠ c) : tensorLiouvilleDef_8 a b c z ≠ 0 := by
  rw [tensorLiouvilleDef_8]
  exact div_ne_zero (mul_ne_zero (sub_ne_zero.2 hac) (sub_ne_zero.2 hzb))
    (mul_ne_zero (sub_ne_zero.2 hab) (sub_ne_zero.2 deriv_card_coeff_prop_lem))

variable [NumberField K]

private theorem sum_le_lem_1096 {x y p q r J C : ℝ} (matrix_eq_zero_lem_168 : 1 ≤ J) (hC : 0 ≤ C)
    (hx : x ≤ y + 4 * (1 + p + q + r)) (hp : p ≤ J) (hq : q ≤ J) (hr : r ≤ J)
    (hy : y ≤ (x + J) / 68 + C) : x + J ≤ 2 * C + 34 * J ∧ y ≤ J / 2 + 2 * C := by
  have h : x + J ≤ 2 * C + 34 * J := by linarith
  exact ⟨h, by linarith⟩

private def IsNcardExistsPred44 (S : Set K) (M J : ℕ) : Prop :=
  1 ≤ J ∧ ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ e : Fin M → K, IsPrimeSpectrumInjNeZeroPred e ∧
    (∀ i, e i ∈ tensorLiouvilleDef_8 a b c '' (S \ {c})) ∧ ∀ i, ht (e i) ≤ J

private theorem polynomial_rings_exists_of_ncard_lem (hCF : PolynomialRingsStruct308) (σ : K ≃ₐ[ℚ] K) {S : Set K} {M : ℕ}
    (hS : ((M + 3 : ℕ) : ℕ∞) ≤ S.encard) : ∃ J, IsNcardExistsPred44 S M J := by
  obtain ⟨f, hf, artin_galois_exists_lem_314⟩ := inj_mem_of_ncard_lem_4 hS
  have coeff_ne_zero_of_val_lem {p q : Fin (M + 3)} (h : p.val ≠ q.val) : f p ≠ f q :=
    fun hpq => h (congrArg Fin.val (hf hpq))
  set a := f (Fin.natAdd M 0)
  set b := f (Fin.natAdd M 1)
  set c := f (Fin.natAdd M 2)
  have hab : a ≠ b := coeff_ne_zero_of_val_lem (by simp)
  have hac : a ≠ c := coeff_ne_zero_of_val_lem (by simp)
  have hbc : b ≠ c := coeff_ne_zero_of_val_lem (by simp)
  have hwb (i : Fin M) : f (Fin.castAdd 3 i) ≠ b := coeff_ne_zero_of_val_lem (by simp; omega)
  have hwc (i : Fin M) : f (Fin.castAdd 3 i) ≠ c := coeff_ne_zero_of_val_lem (by simp; omega)
  obtain ⟨hinj, -, -, -⟩ := hCF K σ S a b c hab hac hbc
  set e : Fin M → K := fun i => tensorLiouvilleDef_8 a b c (f (Fin.castAdd 3 i))
  refine ⟨⌈∑ i, ht (e i)⌉₊ + 1, Nat.le_add_left _ _, a, artin_galois_exists_lem_314 _, b, artin_galois_exists_lem_314 _, c, artin_galois_exists_lem_314 _, hab, hac, hbc,
    e, ⟨fun i j h => Fin.castAdd_injective _ _ (hf (hinj (Set.mem_compl_singleton_iff.2 (hwc i))
      (Set.mem_compl_singleton_iff.2 (hwc j)) h)), fun i => polynomial_rings_ne_zero_lem_336 hab hac (hwb i) (hwc i)⟩,
    fun i => ⟨_, Set.mem_sdiff_singleton.2 ⟨artin_galois_exists_lem_314 _, hwc i⟩, rfl⟩, fun i => ?_⟩
  calc ht (e i) ≤ ∑ j, ht (e j) :=
        Finset.single_le_sum (fun j _ => log_height_le_lem_88 (e j)) (Finset.mem_univ i)
    _ ≤ ⌈∑ j, ht (e j)⌉₊ := Nat.le_ceil _
    _ ≤ ((⌈∑ j, ht (e j)⌉₊ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _

theorem ncard_le_lem_40 : IsPolynomialRingsEqPred1630 := by
  intro h_le_hyp_9776 hCF h_ne_zero_hyp_828 B M n R C h_mem_hyp_3848 K _ _ σ S hK hS hB hN
  classical
  have hM3 : ((M + 3 : ℕ) : ℕ∞) ≤ S.encard := by
    refine le_trans ?_ hN.le
    rw [polynomialRingsDef_864]
    exact_mod_cast (by generalize R + M ^ 4 + polynomialRingsDef_690 (138 * C + 136) = x; omega :
      M + 3 ≤ R + M ^ 4 + polynomialRingsDef_690 (138 * C + 136) + M + 3)
  have hex := polynomial_rings_exists_of_ncard_lem hCF σ hM3
  obtain ⟨hJ1, a, ha, b, hb, c, hc, hab, hac, hbc, e, he, artin_galois_eq_lem_10008, h_step_hyp_2564⟩ := Nat.find_spec hex
  set J := Nat.find hex with h_log_height_sum_hyp_2
  obtain ⟨-, h_step_hyp_28838, h_step_hyp_5720, h_lt_hyp_1852⟩ := hCF K σ S a b c hab hac hbc
  have h_le_hyp_1856 : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
  have val_fld_5594 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  obtain ⟨P, hP0, h_mem_hyp_3346, hX⟩ := h_mem_hyp_3848 K σ _ e J hK (h_step_hyp_5720 ha hb hc hS) (h_lt_hyp_1852 B hB) he artin_galois_eq_lem_10008 h_le_hyp_1856 h_step_hyp_2564
  refine ⟨a, ha, b, hb, c, hc, hab, hac, hbc, P, hP0, h_mem_hyp_3346, ?_⟩
  set S' := tensorLiouvilleDef_8 a b c '' (S \ {c}) with hS'
  let T : Fin M × Fin M × Fin M → Set K := fun t => {z ∈ S' | (∀ i, z ≠ e i) ∧ t.1 ≠ t.2.1 ∧
    t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ ht (tensorLiouvilleDef_8 (e t.1) (e t.2.1) (e t.2.2) z) ≤ (ht z + J) / 68 + C}
  have hsub : {z ∈ S' | MvPolynomial.aeval ![z, σ z] P ≠ 0} ⊆
      {z ∈ S' | MvPolynomial.aeval ![z, σ z] P ≠ 0 ∧ ¬ ((∀ i, z ≠ e i) ∧ ∃ i j l, i ≠ j ∧ i ≠ l ∧
        j ≠ l ∧ ht (tensorLiouvilleDef_8 (e i) (e j) (e l) z) ≤ (ht z + J) / 68 + C)} ∪ ⋃ t, T t := by
    rintro z ⟨h_step_hyp_3496, h_step_hyp_8818⟩
    by_cases h : (∀ i, z ≠ e i) ∧ ∃ i j l, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
        ht (tensorLiouvilleDef_8 (e i) (e j) (e l) z) ≤ (ht z + J) / 68 + C
    · obtain ⟨h_step_hyp_40174, i, j, l, hij, artin_galois_eq_lem_4524, hjl, hχ⟩ := h
      exact Or.inr (Set.mem_iUnion.2 ⟨(i, j, l), h_step_hyp_3496, h_step_hyp_40174, hij, artin_galois_eq_lem_4524, hjl, hχ⟩)
    · exact Or.inl ⟨h_step_hyp_3496, h_step_hyp_8818, h⟩
  have matrix_linear_exists_lem_288 : ∀ t, ∀ z ∈ T t, ht z + J ≤ 2 * C + 34 * J ∧
      ht (tensorLiouvilleDef_8 (e t.1) (e t.2.1) (e t.2.2) z) ≤ J / 2 + 2 * C := by
    rintro ⟨i, j, l⟩ z ⟨-, h_step_hyp_40174, hij, artin_galois_eq_lem_4524, hjl, hχ⟩
    exact sum_le_lem_1096 h_le_hyp_1856 val_fld_5594
      (h_le_hyp_9776 K _ _ _ z (he.1.ne hij) (he.1.ne artin_galois_eq_lem_4524) (he.1.ne hjl) (h_step_hyp_40174 l)) (h_step_hyp_2564 i) (h_step_hyp_2564 j) (h_step_hyp_2564 l) hχ
  have hU : (⋃ t, T t).encard ≤ ((M ^ 4 : ℕ) : ℕ∞) + (polynomialRingsDef_690 (138 * C + 136) : ℕ∞) := by
    by_cases h1 : ∃ t, (M : ℕ∞) ≤ (T t).encard
    · refine le_add_left ?_
      obtain ⟨⟨i, j, l⟩, h_step_hyp_29554⟩ := h1
      obtain ⟨f, hf, h_prime_spectrum_val_lt_hyp⟩ := inj_mem_of_ncard_lem_4 h_step_hyp_29554
      obtain ⟨-, -, hij, artin_galois_eq_lem_4524, hjl, -⟩ := h_prime_spectrum_val_lt_hyp ⟨0, i.pos⟩
      obtain ⟨a', ha', hai⟩ := artin_galois_eq_lem_10008 i
      obtain ⟨b', hb', hbj⟩ := artin_galois_eq_lem_10008 j
      obtain ⟨c', hc', polynomial_rings_eq_lem_148⟩ := artin_galois_eq_lem_10008 l
      rw [Set.mem_sdiff_singleton] at ha' hb' hc'
      obtain ⟨hinj, -, -, -⟩ :=
        hCF K σ S (e i) (e j) (e l) (he.1.ne hij) (he.1.ne artin_galois_eq_lem_4524) (he.1.ne hjl)
      have hJ' : IsNcardExistsPred44 S M ⌈(J : ℝ) / 2 + 2 * C⌉₊ := by
        refine ⟨Nat.ceil_pos.2 (by linarith), a', ha'.1, b', hb'.1, c', hc'.1,
          fun h => he.1.ne hij (by rw [← hai, ← hbj, h]),
          fun h => he.1.ne artin_galois_eq_lem_4524 (by rw [← hai, ← polynomial_rings_eq_lem_148, h]),
          fun h => he.1.ne hjl (by rw [← hbj, ← polynomial_rings_eq_lem_148, h]),
          fun m => tensorLiouvilleDef_8 (e i) (e j) (e l) (f m),
          ⟨fun m m' h => hf (hinj (Set.mem_compl_singleton_iff.2 ((h_prime_spectrum_val_lt_hyp m).2.1 l))
            (Set.mem_compl_singleton_iff.2 ((h_prime_spectrum_val_lt_hyp m').2.1 l)) h),
            fun m => polynomial_rings_ne_zero_lem_336 (he.1.ne hij) (he.1.ne artin_galois_eq_lem_4524) ((h_prime_spectrum_val_lt_hyp m).2.1 j) ((h_prime_spectrum_val_lt_hyp m).2.1 l)⟩,
          fun m => ?_, fun m => (matrix_linear_exists_lem_288 (i, j, l) (f m) (h_prime_spectrum_val_lt_hyp m)).2.trans (Nat.le_ceil _)⟩
        obtain ⟨w, hw, h_lt_hyp_1256⟩ := (h_prime_spectrum_val_lt_hyp m).1
        rw [Set.mem_sdiff_singleton] at hw
        have h_ne_hyp_206 : w ≠ c' := fun h => (h_prime_spectrum_val_lt_hyp m).2.1 l (by rw [← h_lt_hyp_1256, ← polynomial_rings_eq_lem_148, h])
        refine ⟨w, Set.mem_sdiff_singleton.2 ⟨hw.1, h_ne_hyp_206⟩, ?_⟩
        change tensorLiouvilleDef_8 a' b' c' w = tensorLiouvilleDef_8 (e i) (e j) (e l) (f m)
        rw [← hai, ← hbj, ← polynomial_rings_eq_lem_148, ← h_lt_hyp_1256]
        exact (h_step_hyp_28838 a' b' c' w ha'.2 hb'.2 hc'.2 hw.2).symm
      have h_le_hyp_4674 : (J : ℝ) < J / 2 + 2 * C + 1 :=
        (Nat.cast_le.2 (Nat.find_min' hex hJ')).trans_lt (Nat.ceil_lt_add_one (by positivity))
      have h_step_hyp_7400 : ⋃ t, T t ⊆ {z : K | ht z ≤ ((138 * C + 136 : ℕ) : ℝ)} := by
        intro z hz
        obtain ⟨t, hzt⟩ := Set.mem_iUnion.1 hz
        have := (matrix_linear_exists_lem_288 t z hzt).1
        simp only [Set.mem_ofPred_eq]
        push_cast
        linarith
      exact (Set.encard_le_encard h_step_hyp_7400).trans (h_ne_zero_hyp_828 _ K hK)
    · push Not at h1
      refine le_add_right ?_
      calc (⋃ t, T t).encard ≤ ∑ t, (T t).encard := Set.encard_iUnion_le_of_fintype T
        _ ≤ ∑ _t : Fin M × Fin M × Fin M, (M : ℕ∞) := Finset.sum_le_sum fun t _ => (h1 t).le
        _ = ((M ^ 4 : ℕ) : ℕ∞) := by simp; ring
  calc _ ≤ _ := Set.encard_le_encard hsub
    _ ≤ _ := Set.encard_union_le _ _
    _ ≤ (R : ℕ∞) + (((M ^ 4 : ℕ) : ℕ∞) + (polynomialRingsDef_690 (138 * C + 136) : ℕ∞)) :=
      add_le_add hX hU
    _ ≤ polynomialRingsDef_864 M R C := by
      rw [polynomialRingsDef_864]
      exact_mod_cast (by generalize M ^ 4 = x; generalize polynomialRingsDef_690 _ = y; omega :
        R + (M ^ 4 + polynomialRingsDef_690 (138 * C + 136)) ≤
          R + M ^ 4 + polynomialRingsDef_690 (138 * C + 136) + M + 3)

end Corollaries.AbelianHeightsNs378
