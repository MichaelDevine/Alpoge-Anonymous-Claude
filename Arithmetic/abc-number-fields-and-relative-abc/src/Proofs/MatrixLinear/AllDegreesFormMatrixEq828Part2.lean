import Proofs.MatrixLinear.AllDegreesFormDefsWittSubspaceExists
import Proofs.MatrixLinear.AllDegreesFormMatrixLinearLePart3
import Proofs.WittSubspace.AllDegreesFormCoreArithmeticStruct184

namespace Arithmetic2.AllDegreesForm

open Matrix

theorem matrix_eq_lem_828 : IsMatrixSumExistsPred10 := by
  classical
  intro d N M z hz
  let A : Matrix (Fin d) (Fin N) ℝ := M.map (Int.cast)
  let f : (Fin N → ℝ) →ₗ[ℝ] (Fin d → ℝ) := A.mulVecLin
  let φ : Module.Dual ℝ (Fin N → ℝ) := ∑ j, z j • LinearMap.proj j
  have h_step_hyp_52698 : ∀ x, φ x = ∑ j, z j * x j := by
    intro x
    simp [φ]
  have hφ : φ ∈ (LinearMap.ker f).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro x hx
    rw [h_step_hyp_52698]
    refine hz x fun i => ?_
    have h := congrFun (LinearMap.mem_ker.1 hx) i
    simpa [f, A, Matrix.mulVec, dotProduct] using h
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hφ
  obtain ⟨ψ, hψ⟩ := hφ
  refine ⟨fun i => ψ (Pi.single i 1), fun j => ?_⟩
  have h := LinearMap.congr_fun hψ (Pi.single j 1)
  have h1 : φ (Pi.single j 1) = z j := by
    rw [h_step_hyp_52698]
    simp [Pi.single_apply]
  have h2 : f (Pi.single j 1) = ∑ i, (M i j : ℝ) • (Pi.single i 1 : Fin d → ℝ) := by
    ext i
    simp [f, A, Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_apply]
  rw [← h1, ← h, LinearMap.dualMap_apply, h2, map_sum]
  simp [mul_comm]

end Arithmetic2.AllDegreesForm

namespace Arithmetic2.AllDegreesForm

theorem core_arithmetic_eq_lem_19294 : IsMatrixAbsSumExistsPred :=
  matrix_linear_eq_lem_12156 matrix_linear_eq_lem_13858 core_arithmetic_eq_lem_1430
    matrix_eq_lem_828

end Arithmetic2.AllDegreesForm

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField Module

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
private lemma combinatorics_graph_eq_lem_2070 {r : ℕ} (s : Fin r → 𝓞 F) (a b : Finset (Fin r) → ℤ) :
    value_2 s (a - b) = value_2 s a - value_2 s b := by
  simp only [value_2, Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]

private lemma prod_mem_lem_286 {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) (J : Finset (Fin r)) :
    absProdMatrixDef s ∅ J = ∏ i ∈ J, s i := by
  simp [absProdMatrixDef]

private lemma exp_exists_lem_6 (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) n

private def mvpolyPolyMvpolyDef_412 {r r' : ℕ} (e : Fin r ↪ Fin r') (v : Fin r → ℤ) (c : Finset (Fin r) → ℤ) :
    Finset (Fin r') → ℤ :=
  fun L => ∑ J, ∑ K ∈ J.powerset, if K.map e = L then c J * ∏ i ∈ J \ K, (-v i) else 0

omit [NumberField F] in
private lemma combinatorics_graph_eq_lem_1982 {r r' : ℕ} (s : Fin r → 𝓞 F) (s' : Fin r' → 𝓞 F) (e : Fin r ↪ Fin r')
    (v : Fin r → ℤ) (hs : ∀ i, s' (e i) = s i + v i) (c : Finset (Fin r) → ℤ) :
    value_2 s' (mvpolyPolyMvpolyDef_412 e v c) = value_2 s c := by
  have key : ∀ J : Finset (Fin r), ∏ i ∈ J, s i =
      ∑ K ∈ J.powerset, (∏ i ∈ K, s' (e i)) * ∏ i ∈ J \ K, ((-v i : ℤ) : 𝓞 F) := by
    intro J
    rw [← Finset.prod_add]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hs]
    push_cast
    ring
  simp only [value_2, prod_mem_lem_286, mvpolyPolyMvpolyDef_412, key, Finset.mul_sum, Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun K _ => ?_
  simp only [apply_ite (Int.cast : ℤ → 𝓞 F), Int.cast_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.prod_map]
  push_cast
  ring

private lemma exp_abs_le_lem_6 {r r' : ℕ} (e : Fin r ↪ Fin r') (v : Fin r → ℤ)
    (c : Finset (Fin r) → ℤ) (ℓ M : ℝ) (hℓ : 0 ≤ ℓ) (core_arithmetic_eq_lem_15176 : ∀ i, |(v i : ℝ)| ≤ Real.exp ℓ)
    (hc : ∀ J, |(c J : ℝ)| ≤ M) (L : Finset (Fin r')) :
    |(mvpolyPolyMvpolyDef_412 e v c L : ℝ)| ≤ 2 ^ r * (2 ^ r * (M * Real.exp (ℓ * r))) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hc ∅)
  have h_abs_hyp_36 : ∀ J K, |((if K.map e = L then c J * ∏ i ∈ J \ K, (-v i) else 0 : ℤ) : ℝ)| ≤
      M * Real.exp (ℓ * r) := by
    intro J K
    split_ifs
    · push_cast
      rw [abs_mul, Finset.abs_prod]
      refine mul_le_mul (hc J) ?_ (Finset.prod_nonneg fun _ _ => abs_nonneg _) hM
      calc ∏ i ∈ J \ K, |-(v i : ℝ)| ≤ ∏ _i ∈ J \ K, Real.exp ℓ :=
            Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => by rw [abs_neg]; exact core_arithmetic_eq_lem_15176 i
        _ = Real.exp ℓ ^ (J \ K).card := Finset.prod_const _
        _ ≤ Real.exp ℓ ^ r := by
            refine pow_le_pow_right₀ (Real.one_le_exp hℓ) ?_
            simpa using Finset.card_le_univ (J \ K)
        _ = Real.exp (ℓ * r) := by rw [← Real.exp_nat_mul, mul_comm]
    · simp only [Int.cast_zero, abs_zero]
      exact mul_nonneg hM (Real.exp_pos _).le
  have hinner : ∀ J : Finset (Fin r), ∑ K ∈ J.powerset,
      |((if K.map e = L then c J * ∏ i ∈ J \ K, (-v i) else 0 : ℤ) : ℝ)| ≤
      2 ^ r * (M * Real.exp (ℓ * r)) := by
    intro J
    refine (Finset.sum_le_card_nsmul _ _ _ fun K _ => h_abs_hyp_36 J K).trans ?_
    rw [Finset.card_powerset, nsmul_eq_mul]
    push_cast
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hM (Real.exp_pos _).le)
    exact pow_le_pow_right₀ (by norm_num) (by simpa using Finset.card_le_univ J)
  unfold mvpolyPolyMvpolyDef_412
  push_cast
  calc _ ≤ ∑ J, |∑ K ∈ J.powerset,
        ((if K.map e = L then c J * ∏ i ∈ J \ K, (-v i) else 0 : ℤ) : ℝ)| := by
        push_cast
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ J : Finset (Fin r), 2 ^ r * (M * Real.exp (ℓ * r)) :=
        Finset.sum_le_sum fun J _ => (Finset.abs_sum_le_sum_abs _ _).trans (hinner J)
    _ = 2 ^ r * (2 ^ r * (M * Real.exp (ℓ * r))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

private lemma convex_measure_eq_lem_1906 {r r' : ℕ} (s : Fin r → 𝓞 F) (s' : Fin r' → 𝓞 F) (e : Fin r ↪ Fin r')
    (v : Fin r → ℤ) (Λ ℓ : ℝ) (h_step_hyp_20072 : ExpAbsStruct14 s Λ) (hs : ∀ i, s' (e i) = s i + v i)
    (hℓ : 1 ≤ ℓ) (hΛ : ℓ * r' ≤ Λ) (core_arithmetic_eq_lem_15176 : ∀ i, |(v i : ℝ)| ≤ Real.exp ℓ) (x : 𝓞 F) :
    ∃ c, value_2 s' c = x ∧ ∀ J, |(c J : ℝ)| ≤ Real.exp (4 * Λ) * (1 + house (x : F)) := by
  obtain ⟨c, hcx, hc⟩ := h_step_hyp_20072.lift x
  refine ⟨mvpolyPolyMvpolyDef_412 e v c, by rw [combinatorics_graph_eq_lem_1982 s s' e v hs, hcx], fun L => ?_⟩
  have h_eq_hyp_2206 : (r : ℝ) ≤ r' := by
    have := Fintype.card_le_of_embedding e
    simp only [Fintype.card_fin] at this
    exact_mod_cast this
  have hr' : (r' : ℝ) ≤ ℓ * r' := le_mul_of_one_le_left (Nat.cast_nonneg _) hℓ
  have h_step_hyp_19148 : ℓ * r ≤ ℓ * r' := mul_le_mul_of_nonneg_left h_eq_hyp_2206 (by linarith)
  have hx : 0 ≤ 1 + house (x : F) := by linarith [house_nonneg (x : F)]
  refine (exp_abs_le_lem_6 e v c ℓ _ (by linarith) core_arithmetic_eq_lem_15176 hc L).trans ?_
  have h2 := exp_exists_lem_6 r
  have hE : Real.exp r * (Real.exp r * (Real.exp Λ * Real.exp (ℓ * r))) ≤ Real.exp (4 * Λ) := by
    simp only [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  calc (2 : ℝ) ^ r * (2 ^ r * (Real.exp Λ * (1 + house (x : F)) * Real.exp (ℓ * r)))
      = 2 ^ r * (2 ^ r * (Real.exp Λ * Real.exp (ℓ * r))) * (1 + house (x : F)) := by ring
    _ ≤ Real.exp r * (Real.exp r * (Real.exp Λ * Real.exp (ℓ * r))) * (1 + house (x : F)) := by
        gcongr
    _ ≤ Real.exp (4 * Λ) * (1 + house (x : F)) := mul_le_mul_of_nonneg_right hE hx

theorem combinatorics_graph_le_lem_172 : ExpAbsStruct := by
  intro F _ _ r r' s s' e v Λ ℓ h_step_hyp_20072 hs hℓ hΛ core_arithmetic_eq_lem_15176 hs'
  have hr' : (r' : ℝ) ≤ ℓ * r' := le_mul_of_one_le_left (Nat.cast_nonneg _) hℓ
  have h_le_hyp_6862 : 0 ≤ Λ := by linarith [(Nat.cast_nonneg r' : (0 : ℝ) ≤ r')]
  have hlift := convex_measure_eq_lem_1906 s s' e v Λ ℓ h_step_hyp_20072 hs hℓ hΛ core_arithmetic_eq_lem_15176
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · obtain ⟨c, hcx, hc⟩ := hlift x
    refine ⟨c, hcx, fun J => (hc J).trans ?_⟩
    have hx : 0 ≤ 1 + house (x : F) := by linarith [house_nonneg (x : F)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hx
  · set n : Finset (Fin r') → ℤ := fun J => round (x J)
    have h_eq_hyp_7540 : ∀ J, |x J - n J| ≤ 1 / 2 := fun J => abs_sub_round (x J)
    have hy : house ((value_2 s' n : 𝓞 F) : F) ≤ Real.exp (2 * Λ) := by
      rw [house, canonicalEmbedding.norm_le_iff]
      intro φ
      have zmodDef_48 : φ ((value_2 s' n : 𝓞 F) : F) =
          ∑ J, (((n J : ℝ) - x J : ℝ) : ℂ) * ∏ i ∈ J, φ (s' i : F) := by
        have h0 := hx φ
        simp only [prod_mem_lem_286] at h0
        simp only [value_2, prod_mem_lem_286, map_sum, map_mul, map_intCast, map_prod,
          RingOfIntegers.coe_eq_algebraMap] at *
        push_cast
        simp only [sub_mul, Finset.sum_sub_distrib, h0, sub_zero]
      rw [zmodDef_48]
      calc ‖∑ J, (((n J : ℝ) - x J : ℝ) : ℂ) * ∏ i ∈ J, φ (s' i : F)‖
          ≤ ∑ J : Finset (Fin r'), ‖(((n J : ℝ) - x J : ℝ) : ℂ) * ∏ i ∈ J, φ (s' i : F)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _J : Finset (Fin r'), Real.exp (ℓ * r') := by
            refine Finset.sum_le_sum fun J _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_prod]
            have h1 : |(n J : ℝ) - x J| ≤ 1 := by
              rw [abs_sub_comm]; linarith [h_eq_hyp_7540 J]
            have h2 : ∏ i ∈ J, ‖φ (s' i : F)‖ ≤ Real.exp (ℓ * r') := by
              calc ∏ i ∈ J, ‖φ (s' i : F)‖ ≤ ∏ _i ∈ J, Real.exp ℓ :=
                    Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
                      fun i _ => (norm_embedding_le_house _ φ).trans (hs' i)
                _ = Real.exp ℓ ^ J.card := Finset.prod_const _
                _ ≤ Real.exp ℓ ^ r' := by
                    refine pow_le_pow_right₀ (Real.one_le_exp (by linarith)) ?_
                    simpa using Finset.card_le_univ J
                _ = Real.exp (ℓ * r') := by rw [← Real.exp_nat_mul, mul_comm]
            calc |(n J : ℝ) - x J| * ∏ i ∈ J, ‖φ (s' i : F)‖ ≤ 1 * Real.exp (ℓ * r') :=
                  mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
              _ = Real.exp (ℓ * r') := one_mul _
        _ = 2 ^ r' * Real.exp (ℓ * r') := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
              nsmul_eq_mul]
            push_cast
            ring
        _ ≤ Real.exp r' * Real.exp (ℓ * r') :=
            mul_le_mul_of_nonneg_right (exp_exists_lem_6 r') (Real.exp_pos _).le
        _ ≤ Real.exp (2 * Λ) := by
            rw [← Real.exp_add]
            exact Real.exp_le_exp.mpr (by linarith)
    obtain ⟨c', h_step_hyp_21548, hc'⟩ := hlift (value_2 s' n)
    refine ⟨n - c', by rw [combinatorics_graph_eq_lem_2070, h_step_hyp_21548, sub_self], fun J => ?_⟩
    have hb := hc' J
    have hh : 1 + house ((value_2 s' n : 𝓞 F) : F) ≤ 1 + Real.exp (2 * Λ) := by linarith
    have h4 : Real.exp (4 * Λ) * (1 + Real.exp (2 * Λ)) ≤ 2 * Real.exp (6 * Λ) := by
      rw [mul_add, mul_one, ← Real.exp_add, show 4 * Λ + 2 * Λ = 6 * Λ by ring]
      have : Real.exp (4 * Λ) ≤ Real.exp (6 * Λ) := Real.exp_le_exp.mpr (by linarith)
      linarith
    have core_arithmetic_eq_lem_23628 : 1 ≤ Real.exp (6 * Λ) := Real.one_le_exp (by linarith)
    have h_step_hyp_48100 : 3 * Real.exp (6 * Λ) ≤ Real.exp (10 * Λ + 5) := by
      have : Real.exp (10 * Λ + 5) = Real.exp (6 * Λ) * Real.exp (4 * Λ + 5) := by
        rw [← Real.exp_add]; ring_nf
      rw [this]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le |>.trans_eq' (mul_comm _ _)
      linarith [Real.add_one_le_exp (4 * Λ + 5)]
    have hmul : |(c' J : ℝ)| ≤ Real.exp (4 * Λ) * (1 + Real.exp (2 * Λ)) :=
      hb.trans (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le)
    calc |x J - ((n - c') J : ℤ)| = |(x J - n J) + c' J| := by
          congr 1; simp only [Pi.sub_apply, Int.cast_sub]; ring
      _ ≤ |x J - n J| + |(c' J : ℝ)| := abs_add_le _ _
      _ ≤ Real.exp (10 * Λ + 5) := by linarith [h_eq_hyp_7540 J]

end Arithmetic2.AllDegreesForm

end

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField Module

variable {F : Type} [Field F] [NumberField F]

private lemma finrank_abs_le_lem_18 (β : F) :
    |((Algebra.trace ℚ F β : ℚ) : ℝ)| ≤ finrank ℚ F * house β := by
  have h := trace_eq_sum_embeddings (K := ℚ) (L := F) (E := ℂ) (x := β)
  rw [← Complex.norm_ratCast, ← eq_ratCast (algebraMap ℚ ℂ), h]
  calc ‖∑ σ : F →ₐ[ℚ] ℂ, σ β‖ ≤ ∑ σ : F →ₐ[ℚ] ℂ, ‖σ β‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : F →ₐ[ℚ] ℂ, house β :=
        Finset.sum_le_sum fun σ _ ↦ norm_embedding_le_house β σ.toRingHom
    _ = finrank ℚ F * house β := by
        rw [Finset.sum_const, Finset.card_univ, AlgHom.card, nsmul_eq_mul]

private lemma sum_eq_of_finrank_card_lem {ι : Type} [Fintype ι] [DecidableEq ι] (b b' : ι → F)
    (hcard : Fintype.card ι = finrank ℚ F)
    (h_sum_hyp_218 : ∀ i j, Algebra.trace ℚ F (b' i * b j) = if i = j then 1 else 0) (x : F) :
    x = ∑ i, (Algebra.trace ℚ F (b' i * x) : F) * b i := by
  have hli : LinearIndependent ℚ b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := congrArg (fun y ↦ Algebra.trace ℚ F (b' i * y)) hg
    simp only [Finset.mul_sum, map_sum, mul_zero, map_zero, mul_smul_comm, map_smul, h_sum_hyp_218,
      smul_eq_mul, mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
    exact h
  have : Nonempty ι := Fintype.card_pos_iff.mp (hcard ▸ Module.finrank_pos)
  let B := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hB : ∀ i, B i = b i := fun i ↦ by
    simp [B]
  have h_step_hyp_46074 : ∀ k, Algebra.trace ℚ F (b' k * x) = B.repr x k := by
    intro k
    conv_lhs => rw [← B.sum_repr x]
    simp only [hB, Finset.mul_sum, map_sum, mul_smul_comm, map_smul, h_sum_hyp_218, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  conv_lhs => rw [← B.sum_repr x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [h_step_hyp_46074, hB, Rat.smul_def]

omit [NumberField F] in
private lemma matrix_linear_eq_lem_1072 {r : ℕ} (φ : F →+* ℂ) (s : Fin r → 𝓞 F) (J : Finset (Fin r)) :
    absProdMatrixDef (fun i ↦ φ (s i : F)) ∅ J = φ ((absProdMatrixDef s ∅ J : 𝓞 F) : F) := by
  simp [absProdMatrixDef, map_prod]

private lemma sum_eq_lem_1944 {r : ℕ} (φ : F →+* ℂ) (s : Fin r → 𝓞 F) (c : Finset (Fin r) → ℤ) :
    φ ((value_2 s c : 𝓞 F) : F) = ∑ J, (c J : ℂ) * φ ((absProdMatrixDef s ∅ J : 𝓞 F) : F) := by
  simp [value_2, map_sum, map_mul, map_intCast]

theorem matrix_linear_eq_lem_1946 : FinrankExpStruct := by
  intro F _ _ r s ℓ Λ hP x
  obtain ⟨c, G, hG, ⟨hb, b', h_sum_hyp_218, hb'⟩, hw⟩ := hP.frame
  obtain ⟨hℓ, h_step_hyp_19148, -⟩ := hP.size
  let q : Fin (finrank ℚ F) → ℚ := fun i ↦ Algebra.trace ℚ F (b' i * (x : F))
  let X : Finset (Fin r) → ℝ := fun J ↦ ∑ i, (q i : ℝ) * (c i J : ℝ)
  have hx : (x : F) = ∑ i, (q i : F) * ((value_2 s (c i) : 𝓞 F) : F) :=
    sum_eq_of_finrank_card_lem (fun i ↦ ((value_2 s (c i) : 𝓞 F) : F)) b' (Fintype.card_fin _) h_sum_hyp_218 x
  obtain ⟨c0, hc0, -⟩ := hP.mvpolyPolyDef_368.lift x
  have hrel : ∀ φ : F →+* ℂ, ∑ J, (((X J - c0 J : ℝ)) : ℂ) * absProdMatrixDef (fun i ↦ φ (s i : F)) ∅ J
      = 0 := by
    intro φ
    have h0 : φ (x : F) = ∑ J, (c0 J : ℂ) * φ ((absProdMatrixDef s ∅ J : 𝓞 F) : F) := by
      rw [← hc0, sum_eq_lem_1944]
    have h1 : φ (x : F) =
        ∑ J, (∑ i, (q i : ℂ) * (c i J : ℂ)) * φ ((absProdMatrixDef s ∅ J : 𝓞 F) : F) := by
      conv_lhs => rw [hx]
      simp only [map_sum, map_mul, map_ratCast, sum_eq_lem_1944, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun J _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    simp only [matrix_linear_eq_lem_1072, X, Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_ratCast, Complex.ofReal_intCast, sub_mul, Finset.sum_sub_distrib]
    rw [← h0, ← h1, sub_self]
  obtain ⟨c1, hc1, h_step_hyp_47996⟩ := hP.mvpolyPolyDef_368.sum_ne_zero_of_abs_lem (fun J ↦ X J - c0 J) hrel
  refine ⟨c0 + c1, ?_, ?_⟩
  · have : value_2 s (c0 + c1) = value_2 s c0 + value_2 s c1 := by
      simp only [value_2, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]
    rw [this, hc0, hc1, add_zero]
  have hq : ∀ i, |(q i : ℝ)| * (2 * G) ≤ 8 * finrank ℚ F * house (x : F) := by
    intro i
    have h1 : |(q i : ℝ)| ≤ finrank ℚ F * (house (b' i) * house (x : F)) :=
      (finrank_abs_le_lem_18 _).trans
        (mul_le_mul_of_nonneg_left (house_mul_le _ _) (Nat.cast_nonneg _))
    have hxh := house_nonneg (x : F)
    calc |(q i : ℝ)| * (2 * G) ≤ (finrank ℚ F * (house (b' i) * house (x : F))) * (2 * G) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 2 * finrank ℚ F * house (x : F) * (house (b' i) * G) := by ring
      _ ≤ 2 * finrank ℚ F * house (x : F) * 4 := mul_le_mul_of_nonneg_left (hb' i) (by positivity)
      _ = 8 * finrank ℚ F * house (x : F) := by ring
  have hX : ∀ J : Finset (Fin r),
      |X J| * Real.exp (ℓ * J.card) ≤ 8 * finrank ℚ F ^ 2 * house (x : F) := by
    intro J
    have he := (Real.exp_pos (ℓ * J.card)).le
    calc |X J| * Real.exp (ℓ * J.card)
        ≤ (∑ i, |(q i : ℝ)| * |(c i J : ℝ)|) * Real.exp (ℓ * J.card) := by
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          simp only [abs_mul]
      _ = ∑ i, |(q i : ℝ)| * (|(c i J : ℝ)| * Real.exp (ℓ * J.card)) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ i, |(q i : ℝ)| * (2 * G) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hw i J) (abs_nonneg _)
      _ ≤ ∑ _i : Fin (finrank ℚ F), 8 * finrank ℚ F * house (x : F) :=
          Finset.sum_le_sum fun i _ ↦ hq i
      _ = 8 * finrank ℚ F ^ 2 * house (x : F) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  intro J
  have matrix_eq_zero_lem_168 : (J.card : ℝ) ≤ r := by
    exact_mod_cast (Finset.card_le_univ J).trans (Fintype.card_fin r).le
  have matrix_linear_eq_lem_5150 : Real.exp Λ * Real.exp (ℓ * J.card) ≤ Real.exp (2 * Λ) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left matrix_eq_zero_lem_168 hℓ])
  have hdiff : |(((c0 + c1) J : ℤ) : ℝ) - X J| ≤ Real.exp Λ := by
    have := h_step_hyp_47996 J
    rw [← abs_neg]
    convert this using 2
    simp only [Pi.add_apply, Int.cast_add]
    ring
  have he := (Real.exp_pos (ℓ * J.card)).le
  calc |(((c0 + c1) J : ℤ) : ℝ)| * Real.exp (ℓ * J.card)
      ≤ (|X J| + Real.exp Λ) * Real.exp (ℓ * J.card) := by
        gcongr
        calc |(((c0 + c1) J : ℤ) : ℝ)| = |X J + ((((c0 + c1) J : ℤ) : ℝ) - X J)| := by ring_nf
          _ ≤ |X J| + |(((c0 + c1) J : ℤ) : ℝ) - X J| := abs_add_le _ _
          _ ≤ |X J| + Real.exp Λ := by gcongr
    _ = |X J| * Real.exp (ℓ * J.card) + Real.exp Λ * Real.exp (ℓ * J.card) := by ring
    _ ≤ 8 * finrank ℚ F ^ 2 * house (x : F) + Real.exp (2 * Λ) := add_le_add (hX J) matrix_linear_eq_lem_5150

end Arithmetic2.AllDegreesForm

end
