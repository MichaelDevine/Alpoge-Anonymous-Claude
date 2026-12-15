import Proofs.CoreArithmetic.ArtinGaloisNs3152CountSumMem402

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152

open Module Polynomial IntermediateField
open scoped NNReal Classical

section h_step_hyp_15536

variable {L K : Type} [Field L] [Field K] [Algebra L K] [MatrixLinearNs232 L K]

def artinGaloisDef_1242 (n : ℕ) (y : K) : SchemesCurvesNs8 L K :=
  SchemesCurvesNs8.wittCoeffWittDef fun P : Place L K => -((n : ℤ) * min 0 (P.nat_deg_exists_lem y))

theorem artin_galois_eq_lem_8540 (hC : LinearRecurrenceNs64) {y : K} (hy : y ≠ 0) (n : ℕ) (P : Place L K) :
    artinGaloisDef_1242 n y P = -((n : ℤ) * min 0 (P.nat_deg_exists_lem y)) := by
  unfold artinGaloisDef_1242
  refine SchemesCurvesNs8.matrix_linear_eq_of_supp_lem_20 _ ((hC.val_fld_6160 L K y hy).subset fun Q hQ => ?_) P
  rw [Function.mem_support] at hQ
  intro h0
  apply hQ
  simp [h0]

theorem artin_galois_prop_lem_2626 (hC : LinearRecurrenceNs64) {y : K} (hy : y ≠ 0) (n : ℕ) (q : K) :
    q ∈ matrixDef_200 L (artinGaloisDef_1242 n y) ↔ ∀ P : Place L K, P.suppSumProdDef ((n : ℤ) * min 0 (P.nat_deg_exists_lem y)) q := by
  rw [hC.val_fld_2362 L K]
  simp only [artin_galois_eq_lem_8540 hC hy, neg_neg]

theorem supp_subset_lem_4 (hC : LinearRecurrenceNs64) {y : K} (hy : y ≠ 0) :
    (core_arithmetic_eq_lem_300 L y).support ⊆ (hC.val_fld_6160 L K y hy).toFinset := by
  intro P hP
  rw [Finsupp.mem_support_iff, supp_eq_lem hC.val_fld_6160 hy] at hP
  rw [Set.Finite.mem_toFinset]
  exact hP

theorem artin_galois_eq_lem_2204 (hC : LinearRecurrenceNs64) {y : K} (hy : y ≠ 0) (n : ℕ) :
    (artinGaloisDef_1242 n y : SchemesCurvesNs8 L K).deg_ne_lem = n * (core_arithmetic_eq_lem_300 L y).artinGaloisDef_748 := by
  have hE : (artinGaloisDef_1242 n y : SchemesCurvesNs8 L K).support ⊆ (hC.val_fld_6160 L K y hy).toFinset := by
    intro P hP
    rw [Finsupp.mem_support_iff, artin_galois_eq_lem_8540 hC hy] at hP
    rw [Set.Finite.mem_toFinset]
    intro h0
    apply hP
    simp [h0]
  unfold SchemesCurvesNs8.deg_ne_lem SchemesCurvesNs8.artinGaloisDef_748
  rw [Finsupp.sum_of_support_subset _ hE _ (fun _ _ => rfl),
    Finsupp.sum_of_support_subset _ (supp_subset_lem_4 hC hy) _ (fun _ _ => by simp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [artin_galois_eq_lem_8540 hC hy, supp_eq_lem hC.val_fld_6160 hy]
  rcases le_total (P.nat_deg_exists_lem y) 0 with h | h
  · rw [min_eq_right h, max_eq_right (by omega)]
    ring
  · rw [min_eq_left h, max_eq_left (by omega)]
    ring

theorem artin_galois_le_lem_1660 (hC : LinearRecurrenceNs64) {y : K} (hy : ∀ l : L, y ≠ algebraMap L K l) :
    ∃ Q : Place L K, Q.nat_deg_exists_lem y < 0 ∧ 1 ≤ (core_arithmetic_eq_lem_300 L y).artinGaloisDef_748 := by
  have hy0 : y ≠ 0 := by simpa using hy 0
  obtain ⟨Q, hQ⟩ := matrix_linear_exists_lem_1142 hC hy
  have hQ' : Q.nat_deg_exists_lem y < 0 := by
    have h := (not_or.1 hQ).2
    omega
  refine ⟨Q, hQ', ?_⟩
  unfold SchemesCurvesNs8.artinGaloisDef_748
  rw [Finsupp.sum_of_support_subset _ (supp_subset_lem_4 hC hy0) _ (fun _ _ => by simp)]
  have h_eq_hyp_6798 : Q ∈ (hC.val_fld_6160 L K y hy0).toFinset := by
    rw [Set.Finite.mem_toFinset]
    exact ne_of_lt hQ'
  calc (1 : ℤ) ≤ max 0 (-(core_arithmetic_eq_lem_300 L y Q)) := by
        rw [supp_eq_lem hC.val_fld_6160 hy0]
        exact le_max_of_le_right (by omega)
    _ ≤ _ := Finset.single_le_sum (f := fun P => max 0 (-(core_arithmetic_eq_lem_300 L y P))) (fun P _ => le_max_left _ _) h_eq_hyp_6798

theorem artin_galois_prop_lem_1944 (hC : LinearRecurrenceNs64) {y : K} (hy : ∀ l : L, y ≠ algebraMap L K l)
    (T : Finset (Place L K)) (hT : ∀ P ∈ T, P.suppSumProdDef 0 y) (h : Place L K → K) (hh : ∀ P : Place L K, P.suppSumProdDef 0 (h P)) :
    ∃ f : K, ∃ m : ℕ, (∀ P ∈ T, P.suppSumProdDef 1 (f - h P)) ∧
      ∀ n ≥ m, ∀ P : Place L K, P.suppSumProdDef ((n : ℤ) * min 0 (P.nat_deg_exists_lem y)) f := by
  obtain ⟨Q, hQ, -⟩ := artin_galois_le_lem_1660 hC hy
  have h_step_hyp_55370 : Q ∉ T := fun hm => by
    rcases hT Q hm with h0 | h0
    · exact (hy 0) (by simp [h0])
    · omega
  obtain ⟨f, hf1, hf2⟩ := hC.val_fld_5480 L K T Q h (fun _ => 1) h_step_hyp_55370
  refine ⟨f, (-(Q.nat_deg_exists_lem f)).toNat, hf1, fun n hn P => ?_⟩
  have artin_galois_exists_of_submodule_matrix_lem : (n : ℤ) * min 0 (P.nat_deg_exists_lem y) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (min_le_left _ _)
  by_cases hPQ : P = Q
  · rw [hPQ]
    rcases eq_or_ne f 0 with h0 | h0
    · exact Or.inl h0
    · right
      have h1 : min 0 (Q.nat_deg_exists_lem y) ≤ -1 := min_le_of_right_le (by omega)
      have h2 : (n : ℤ) * min 0 (Q.nat_deg_exists_lem y) ≤ (n : ℤ) * (-1) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : (-(Q.nat_deg_exists_lem f)).toNat ≤ n := hn
      omega
  · by_cases h_step_hyp_50318 : P ∈ T
    · have h1 : P.suppSumProdDef 1 (f - h P) := hf1 P h_step_hyp_50318
      have h2 : P.suppSumProdDef 0 f := by
        have e : f = (f - h P) + h P := by ring
        rw [e]
        exact hC.artinGaloisDef_482 L K P 0 _ _ (P.sum_mem_lem_1812 (by norm_num) h1) (hh P)
      exact P.sum_mem_lem_1812 artin_galois_exists_of_submodule_matrix_lem h2
    · exact P.sum_mem_lem_1812 artin_galois_exists_of_submodule_matrix_lem (hf2 P h_step_hyp_50318 hPQ)

theorem artin_galois_eq_lem_8424 (hC : LinearRecurrenceNs64) (P : Place L K) {a a' : K} (ha : P.suppSumProdDef 0 a) (ha' : P.suppSumProdDef 0 a') :
    P.val (a + a') = P.val a + P.val a' :=
  P.artin_galois_mem_lem_22 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 ha ha'

theorem artin_galois_eq_lem_2770 (hC : LinearRecurrenceNs64) (P : Place L K) {a : K} (ha : P.suppSumProdDef 0 a) (c : L) :
    P.val (c • a) = c * P.val a := by
  rw [Algebra.smul_def, P.artin_galois_mem_lem_24 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (P.artin_galois_eq_lem_1500 hC.val_fld_270 c) ha,
    P.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816]

end h_step_hyp_15536

theorem artin_galois_eq_lem_6466 : IsArtinGaloisEqPred956 := by
  intro hC h_mem_hyp_2910 h_step_hyp_57816 hRK val_fld_4704 hDE h_step_hyp_34740 h_le_hyp_5934
  intro L Ω F _ _ _ _ _ _ b S V hb hV
  intro f B π hf hB
  haveI := S.pos
  have hK : V.ArtinGaloisNs206 b := hRK L Ω F b S V hb hV
  have hCK : V.CoreArithmeticStruct294 b f := val_fld_4704 L Ω F b S V hb hV f hf
  have hgf : ∀ i, ArtinGaloisNs1820 b (V.v i) f := fun i => (hf (V.v i)).2 ⟨i, rfl⟩
  have hvf : ∀ i, V.v i f = 1 := fun i => ((h_mem_hyp_2910 L Ω F b hb (V.v i) f).2 (hgf i)).1
  have hnc : ∀ i (l : L), V.red i f ≠ algebraMap L (S.K i) l := fun i => ((hK.matrix_linear_dvd_of_ideal_prime_lem i f).1 (hgf i)).2
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by
    intro h
    exact hCK.matrix_linear_ne_lem_12 0 (by simp [h])
  have hfi : IsMatrixIffPred b V.v f⁻¹ := by
    intro w
    constructor
    · intro hw
      have h := ((h_mem_hyp_2910 L Ω F b hb w f⁻¹).2 hw).2.1
      rw [inv_inv] at h
      exact (hf w).1 h
    · rintro ⟨i, rfl⟩
      exact ((h_mem_hyp_2910 L Ω F b hb (V.v i) f).2 (hgf i)).2.1
  have h_eq_hyp_3172 : V.CoreArithmeticStruct294 b f⁻¹ := val_fld_4704 L Ω F b S V hb hV f⁻¹ hfi
  have h_eq_hyp_7176 : ∀ i, V.v i f⁻¹ = 1 := fun i => by rw [map_inv₀, hvf i, inv_one]
  have h_mem_hyp_798 : ∀ β ∈ B, β.2.suppSumProdDef 0 (V.red β.1 f) ∧ (π β).2.suppSumProdDef 0 (V.red (π β).1 f) ∧ π β ∉ B :=
    fun β hβ => ⟨(hB β hβ).1.1, (hB β hβ).1.2.1, (hB β hβ).2⟩
  obtain ⟨n₀, hn₀⟩ := h_le_hyp_5934 L S (fun i => V.red i f) B π hnc h_mem_hyp_798
  have h_eq_hyp_322 : ∀ (n : ℕ) (a : F), a ∈ matrixDef_200 Ω (artinGaloisDef_1242 n f) → (∀ i, V.v i a ≤ 1) →
      a ∈ V.A Ω f ∧ ∀ β : S.CoreArithmeticNs3758, β.2.suppSumProdDef ((n : ℤ) * min 0 (β.2.nat_deg_exists_lem (V.red β.1 f))) (V.red β.1 a) := by
    intro n a ha hva
    have ha' := (artin_galois_prop_lem_2626 hC core_arithmetic_eq_zero_lem_46 n a).1 ha
    have hA : a ∈ V.A Ω f := by
      refine ⟨fun x hx => ?_, hva⟩
      rcases hx with h | h
      · exact absurd h core_arithmetic_eq_zero_lem_46
      · have h' := ha' x
        rwa [min_eq_left h, mul_zero] at h'
    refine ⟨hA, fun β => ?_⟩
    have artin_galois_exists_of_submodule_matrix_lem : (n : ℤ) * min 0 (β.2.nat_deg_exists_lem (V.red β.1 f)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (min_le_left _ _)
    by_cases hr : V.MatrixLinearNs2330 f β
    · exact β.2.sum_mem_lem_1812 artin_galois_exists_of_submodule_matrix_lem (hCK.reg a hA β hr)
    · have hr' := not_or.1 hr
      have h_step_hyp_17126 : V.red β.1 f ≠ 0 := hr'.1
      have hneg : β.2.nat_deg_exists_lem (V.red β.1 f) < 0 := by
        have h := hr'.2
        omega
      have hmem : a * f⁻¹ ^ n ∈ V.A Ω f⁻¹ := by
        refine ⟨fun x hx => ?_, fun i => ?_⟩
        · rcases eq_or_ne a 0 with h0 | h0
          · left
            simp [h0]
          · right
            have hxf : x.nat_deg_exists_lem f ≤ 0 := by
              rcases hx with h | h
              · exact absurd (inv_eq_zero.1 h) core_arithmetic_eq_zero_lem_46
              · rw [x.artin_galois_eq_lem_9850 hC.val_eq_lem_308 core_arithmetic_eq_zero_lem_46] at h
                omega
            have hxa := ha' x
            rw [min_eq_right hxf] at hxa
            rcases hxa with h | h
            · exact absurd h h0
            · rw [hC.val_eq_lem_308 Ω F x a _ h0 (pow_ne_zero _ (inv_ne_zero core_arithmetic_eq_zero_lem_46)),
                x.artin_galois_eq_lem_18 hC.val_eq_lem_308 (inv_ne_zero core_arithmetic_eq_zero_lem_46), x.artin_galois_eq_lem_9850 hC.val_eq_lem_308 core_arithmetic_eq_zero_lem_46]
              linarith
        · rw [map_mul, map_pow, h_eq_hyp_7176 i, one_pow, mul_one]
          exact hva i
      have h_step_hyp_34394 : V.MatrixLinearNs2330 f⁻¹ β := by
        unfold CoreArithmeticNs3360.MatrixLinearNs2330
        rw [hK.inv β.1 f (hvf β.1)]
        right
        rw [β.2.artin_galois_eq_lem_9850 hC.val_eq_lem_308 h_step_hyp_17126]
        omega
      have h1 := h_eq_hyp_3172.reg _ hmem β h_step_hyp_34394
      unfold CoreArithmeticNs3360.MatrixLinearNs2330 at h1
      rw [hV.zmod_le_lem_74 β.1 a _ (hva β.1) (by rw [map_pow, h_eq_hyp_7176, one_pow]),
        hK.pow β.1 _ n (le_of_eq (h_eq_hyp_7176 β.1)), hK.inv β.1 f (hvf β.1)] at h1
      rcases eq_or_ne (V.red β.1 a) 0 with h0 | h0
      · exact Or.inl h0
      · right
        rcases h1 with h | h
        · exact absurd h (mul_ne_zero h0 (pow_ne_zero _ (inv_ne_zero h_step_hyp_17126)))
        · rw [hC.val_eq_lem_308 L (S.K β.1) β.2 _ _ h0 (pow_ne_zero _ (inv_ne_zero h_step_hyp_17126)),
            β.2.artin_galois_eq_lem_18 hC.val_eq_lem_308 (inv_ne_zero h_step_hyp_17126), β.2.artin_galois_eq_lem_9850 hC.val_eq_lem_308 h_step_hyp_17126] at h
          rw [min_eq_right hneg.le]
          linarith
  have hd := hDE L Ω F b S V hb hV f hf
  have h_step_hyp_31524 : ∀ n : ℕ, AbelianHeightsNs22 b (coreArithmeticDef_744 V.v) (matrixDef_200 Ω (artinGaloisDef_1242 n f)) := fun n =>
    h_step_hyp_57816 L Ω F b hb f S.ι V.v (hC.artinGaloisDef_748 Ω F f hCK.matrix_linear_ne_lem_12).1 hf _ (hC.val_fld_3990 Ω F _)
  obtain ⟨_, _, core_arithmetic_eq_lem_3242⟩ := artin_galois_le_lem_1660 hC hCK.matrix_linear_ne_lem_12
  have hW : ∀ n : ℕ, 2 * genus Ω F ≤ n →
      (finrank Ω (matrixDef_200 Ω (artinGaloisDef_1242 n f)) : ℤ) = n * (core_arithmetic_eq_lem_300 Ω f).artinGaloisDef_748 + 1 - genus Ω F := by
    intro n hn
    have hg' : (2 * genus Ω F : ℤ) ≤ n := by exact_mod_cast hn
    have core_arithmetic_le_lem_1142 : (0 : ℤ) ≤ n := by positivity
    rw [hC.val_fld_3828 Ω F _ (by rw [artin_galois_eq_lem_2204 hC core_arithmetic_eq_zero_lem_46]; nlinarith), artin_galois_eq_lem_2204 hC core_arithmetic_eq_zero_lem_46]
  have h_eq_hyp_1326 : ∀ n : ℕ, n₀ ≤ n → ∃ U : Submodule L (∀ i, S.K i), Module.Finite L U ∧
      (∀ q, q ∈ U ↔ (∀ β : S.CoreArithmeticNs3758, β.2.suppSumProdDef (n * min 0 (β.2.nat_deg_exists_lem (V.red β.1 f))) (q β.1)) ∧
        ∀ β ∈ B, β.2.val (q β.1) = (π β).2.val (q (π β).1)) ∧
      (finrank L U + B.card + ∑ i, genus L (S.K i) : ℤ) = n * ∑ i, (core_arithmetic_eq_lem_300 L (V.red i f)).artinGaloisDef_748 + S.n ∧
      finrank Ω (matrixDef_200 Ω (artinGaloisDef_1242 n f)) ≤ finrank L U ∧
      (finrank L U ≤ finrank Ω (matrixDef_200 Ω (artinGaloisDef_1242 n f)) → ∀ y ∈ U, ∃ a ∈ matrixDef_200 Ω (artinGaloisDef_1242 n f),
        ∀ i, V.v i a ≤ 1 ∧ V.red i a = y i) := by
    intro n hn
    obtain ⟨U, hUf, h_step_hyp_16730, prop_fld_1338⟩ := hn₀ n hn
    have mvpoly_poly_coeff_eq_lem_106 : ∀ a ∈ matrixDef_200 Ω (artinGaloisDef_1242 n f), (∀ i, V.v i a ≤ 1) → (fun i => V.red i a) ∈ U := by
      intro a ha hva
      obtain ⟨hA, mvpoly_poly_log_height_exists_lem_14⟩ := h_eq_hyp_322 n a ha hva
      exact (h_step_hyp_16730 _).2 ⟨mvpoly_poly_log_height_exists_lem_14, fun β hβ => (hB β hβ).1.2.2 a hA⟩
    exact ⟨U, hUf, h_step_hyp_16730, prop_fld_1338, h_step_hyp_34740 L Ω F b S V hb hV _ U (h_step_hyp_31524 n) hUf mvpoly_poly_coeff_eq_lem_106⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨U, -, -, prop_fld_1338, hle, -⟩ := h_eq_hyp_1326 (n₀ + 2 * genus Ω F) (Nat.le_add_right _ _)
    have h1 := hW (n₀ + 2 * genus Ω F) (Nat.le_add_left _ _)
    have h2 : (finrank Ω (matrixDef_200 Ω (artinGaloisDef_1242 (n₀ + 2 * genus Ω F) f)) : ℤ) ≤ finrank L U := by
      exact_mod_cast hle
    rw [hd] at h1
    have h3 : ((∑ i, genus L (S.K i) + B.card + 1 : ℕ) : ℤ) ≤ ((genus Ω F + S.n : ℕ) : ℤ) := by
      push_cast at prop_fld_1338 h1 ⊢
      linarith
    exact_mod_cast h3
  · intro IsSumExistsPred28 q polynomial_rings_eq_lem_774 norm_le_lem_540
    have IsConvexMeasureExistsPred82 : ∀ i, {P : Place L (S.K i) | P.nat_deg_exists_lem (V.red i f) ≠ 0}.Finite := fun i =>
      hC.val_fld_6160 L (S.K i) _ (fun h => hnc i 0 (by simp [h]))
    obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ∑ i, ∑ P ∈ (IsConvexMeasureExistsPred82 i).toFinset, (-(P.nat_deg_exists_lem (q i))).toNat := ⟨_, rfl⟩
    obtain ⟨n, hn⟩ : ∃ n : ℕ, n = n₀ + 2 * genus Ω F + N := ⟨_, rfl⟩
    obtain ⟨U, -, h_step_hyp_16730, prop_fld_1338, -, h_eq_hyp_158⟩ := h_eq_hyp_1326 n (by omega)
    have h_mem_hyp_3974 : q ∈ U := by
      refine (h_step_hyp_16730 q).2 ⟨fun β => ?_, norm_le_lem_540⟩
      have artin_galois_exists_of_submodule_matrix_lem : (n : ℤ) * min 0 (β.2.nat_deg_exists_lem (V.red β.1 f)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (min_le_left _ _)
      by_cases hr : V.MatrixLinearNs2330 f β
      · exact β.2.sum_mem_lem_1812 artin_galois_exists_of_submodule_matrix_lem (polynomial_rings_eq_lem_774 β hr)
      · have hr' := not_or.1 hr
        have hneg : β.2.nat_deg_exists_lem (V.red β.1 f) < 0 := by
          have h := hr'.2
          omega
        rcases eq_or_ne (q β.1) 0 with h0 | h0
        · exact Or.inl h0
        · right
          have h_le_hyp_2190 : β.2 ∈ (IsConvexMeasureExistsPred82 β.1).toFinset := by
            rw [Set.Finite.mem_toFinset]
            exact ne_of_lt hneg
          have hle : (-(β.2.nat_deg_exists_lem (q β.1))).toNat ≤ N := by
            rw [hN]
            exact le_trans (Finset.single_le_sum (f := fun P => (-(P.nat_deg_exists_lem (q β.1))).toNat)
              (fun _ _ => Nat.zero_le _) h_le_hyp_2190)
              (Finset.single_le_sum (f := fun i => ∑ P ∈ (IsConvexMeasureExistsPred82 i).toFinset, (-(P.nat_deg_exists_lem (q i))).toNat)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ β.1))
          have h1 : min 0 (β.2.nat_deg_exists_lem (V.red β.1 f)) ≤ -1 := min_le_of_right_le (by omega)
          have h2 : (n : ℤ) * min 0 (β.2.nat_deg_exists_lem (V.red β.1 f)) ≤ (n : ℤ) * (-1) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          have h3 : N ≤ n := by omega
          omega
    have hle : finrank L U ≤ finrank Ω (matrixDef_200 Ω (artinGaloisDef_1242 n f)) := by
      have h1 := hW n (by omega)
      rw [hd] at h1
      have h_step_hyp_45862 : ((genus Ω F + S.n : ℕ) : ℤ) ≤ ((∑ i, genus L (S.K i) + B.card + 1 : ℕ) : ℤ) := by
        exact_mod_cast IsSumExistsPred28
      have h4 : (finrank L U : ℤ) ≤ finrank Ω (matrixDef_200 Ω (artinGaloisDef_1242 n f)) := by
        push_cast at h_step_hyp_45862 prop_fld_1338 h1
        linarith
      exact_mod_cast h4
    obtain ⟨a, ha, h_step_hyp_26672⟩ := h_eq_hyp_158 hle q h_mem_hyp_3974
    exact ⟨a, (h_eq_hyp_322 n a ha fun i => (h_step_hyp_26672 i).1).1, fun i => (h_step_hyp_26672 i).2⟩

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152
