import Proofs.ArtinGalois.MatrixLinearNs748ArtinGaloisNs2550

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ArtinGaloisNs2820
open Matrix Complex NumberField OptimalSubvarieties.MatrixLinearNs1842 OptimalSubvarieties.MatrixLinearNs748
open MatrixLinearNs790 (artinGaloisDef_26 matrixNormSumDef artinGaloisDef_98 matrix_linear_exists_lem SchemesCurvesNs116 CoreArithmeticNs1748 MatrixLinearNs2040 Std IsSumMatrixExistsPred det_eq_lem_278 IsRat matrixMatrixDef_106 submoduleMatrixMatrixDef_2 InjTypeclass ConvexMeasurePermNs)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma abs_le_lem_1954 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a : Γ} (h : 1 ≤ a) (k : ℕ) : 1 ≤ a ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ]; simpa using mul_le_mul' ih h

lemma artin_galois_le_lem_848 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) {ζ : ℂ} {n : ℕ} (hn : 0 < n)
    (h : ζ ^ n = 1) : ν ζ ≤ 1 := by
  by_contra hc
  push_neg at hc
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h2 : ν ζ ≤ ν ζ ^ (k + 1) := by
    rw [pow_succ]; simpa using mul_le_mul' (abs_le_lem_1954 hc.le k) (le_refl (ν ζ))
  have h3 : ν ζ ^ (k + 1) = 1 := by rw [← map_pow, h, map_one]
  exact absurd (hc.trans_le (h2.trans h3.le)) (lt_irrefl _)

lemma card_sum_le_lem_54 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) (t : Γ) (ht : ArtinGaloisNs2550 ν t) {β : Type}
    [DecidableEq β] (s : Finset β) (f : β → ℂ) (B : Γ) (hB : ∀ b ∈ s, ν (f b) ≤ B) :
    ν (∑ b ∈ s, f b) ≤ t ^ s.card * B := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hc : (insert a s).card = s.card + 1 := by simp [ha]
    rw [hc]
    have h3 := ih (fun b hb => hB b (Finset.mem_insert_of_mem hb))
    have h2 : ν (f a) ≤ t ^ s.card * B :=
      (hB a (Finset.mem_insert_self a s)).trans (by simpa using mul_le_mul' (abs_le_lem_1954 ht.1 s.card) (le_refl B))
    calc ν (f a + ∑ b ∈ s, f b) ≤ t * max (ν (f a)) (ν (∑ b ∈ s, f b)) := ht.2 _ _
      _ ≤ t * (t ^ s.card * B) := mul_le_mul' (le_refl t) (max_le h2 h3)
      _ = t ^ (s.card + 1) * B := by rw [pow_succ, mul_assoc]; exact mul_left_comm _ _ _

lemma artin_galois_exists_lem_178 (k : IntermediateField ℚ ℂ) {κ : Type} (v : κ → ℂ) (h : ArtinGaloisNs2632 k v) :
    ∃ R : ℂ, ∀ i, ∃ c ∈ k, v i = c * R := by
  by_cases h0 : ∃ i0, v i0 ≠ 0
  · obtain ⟨i0, matrix_linear_eq_zero_lem_1390⟩ := h0
    exact ⟨v i0, fun i => ⟨v i / v i0, h i i0, (div_mul_cancel₀ _ matrix_linear_eq_zero_lem_1390).symm⟩⟩
  · push_neg at h0
    exact ⟨0, fun i => ⟨0, zero_mem k, by simp [h0 i]⟩⟩

lemma artin_galois_prop_lem_3124 (k : IntermediateField ℚ ℂ) {κ : Type} (v : κ → ℂ) (R : ℂ) (h : ∀ i, ∃ c ∈ k, v i = c * R) :
    ArtinGaloisNs2632 k v := by
  intro i j
  obtain ⟨ci, hci, hi⟩ := h i
  obtain ⟨val_lt_lem_128, hcj, hj⟩ := h j
  rw [hi, hj]
  by_cases hR : R = 0
  · simp [hR, zero_mem]
  · rw [mul_div_mul_right _ _ hR]; exact div_mem hci hcj

lemma artin_galois_eq_lem_5836 (a b : ℝ) : MatrixLinearNs790.complexAnalyticDef_42 (a + b) = MatrixLinearNs790.complexAnalyticDef_42 a * MatrixLinearNs790.complexAnalyticDef_42 b := by
  unfold MatrixLinearNs790.complexAnalyticDef_42; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma artin_galois_eq_lem_8442 (a : ℝ) (n : ℕ) : MatrixLinearNs790.complexAnalyticDef_42 a ^ n = MatrixLinearNs790.complexAnalyticDef_42 (n * a) := by
  unfold MatrixLinearNs790.complexAnalyticDef_42; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma artin_galois_ne_zero_lem_248 (z : ℤ) : MatrixLinearNs790.complexAnalyticDef_42 z = 1 := by
  unfold MatrixLinearNs790.complexAnalyticDef_42
  rw [← Complex.exp_int_mul_two_pi_mul_I z]; congr 1; push_cast; ring

lemma matrix_ne_zero_lem_40 (a : ℝ) : MatrixLinearNs790.complexAnalyticDef_42 a ≠ 0 := Complex.exp_ne_zero _

lemma matrix_eq_lem_1468 (E : Matrix ι ι ℤ) (x x' y : ι → ℝ) : artinGaloisDef_26 E (x + x') y = artinGaloisDef_26 E x y + artinGaloisDef_26 E x' y := by
  unfold MatrixLinearNs790.artinGaloisDef_26; rw [add_dotProduct]

lemma matrix_exists_lem_302 (E : Matrix ι ι ℤ) (x y y' : ι → ℝ) : artinGaloisDef_26 E x (y + y') = artinGaloisDef_26 E x y + artinGaloisDef_26 E x y' := by
  unfold MatrixLinearNs790.artinGaloisDef_26; rw [mulVec_add, dotProduct_add]

lemma artin_galois_exists_of_matrix_lem (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (θ : (ι → ℝ) → ℂ) (h_eq_hyp_1070 : CoreArithmeticNs1748 E J θ) (N : ℕ) (hN : 0 < N)
    (x : ι → ℤ) : ∃ (r : ι → Fin N) (u : ℂ), u ^ (2 * N) = 1 ∧ ∀ P, SchemesCurvesNs116 E (matrix_linear_exists_lem N x) θ P = u * core_arithmetic_eq_lem_154 E θ N P r := by
  have h_step_hyp_62912 : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  have h_le_hyp_1950 : (0 : ℤ) < N := by exact_mod_cast hN
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  let r : ι → Fin N := fun i => ⟨(x i % N).toNat, by
      have h1 := Int.emod_nonneg (x i) h_step_hyp_62912
      have h2 := Int.emod_lt_of_pos (x i) h_le_hyp_1950
      omega⟩
  let t : ι → ℤ := fun i => x i / N
  have hR : ∀ i, (((r i : ℕ)) : ℤ) = x i % N := fun i => Int.toNat_of_nonneg (Int.emod_nonneg _ h_step_hyp_62912)
  have hx : matrix_linear_exists_lem N x = matrix_linear_exists_lem N (fun i => ((r i : ℕ) : ℤ)) + artinGaloisDef_98 t := by
    funext i
    show (x i : ℝ) / N = ((((r i : ℕ)) : ℤ) : ℝ) / N + ((x i / N : ℤ) : ℝ)
    rw [hR]
    have hxi : (x i : ℝ) = ((x i % N : ℤ) : ℝ) + N * ((x i / N : ℤ) : ℝ) := by
      exact_mod_cast (Int.emod_add_mul_ediv (x i) N).symm
    rw [hxi]
    field_simp
  obtain ⟨ε, hε2, hper⟩ : ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ Q, MatrixLinearNs790.complexAnalyticDef_42 (artinGaloisDef_26 E (artinGaloisDef_98 t) Q / 2) * θ (Q + artinGaloisDef_98 t) = ε * θ Q := by
    rcases h_eq_hyp_1070.convex_measure_exists_lem_240 t with hp | hp
    · exact ⟨1, by norm_num, fun Q => by simpa [MatrixLinearNs790.SchemesCurvesNs116] using congrFun hp Q⟩
    · exact ⟨-1, by norm_num, fun Q => by simpa [MatrixLinearNs790.SchemesCurvesNs116] using congrFun hp Q⟩
  set R : ι → ℤ := fun i => ((r i : ℕ) : ℤ) with h_eq_hyp_7114
  refine ⟨r, ε * MatrixLinearNs790.complexAnalyticDef_42 (-(artinGaloisDef_26 E (artinGaloisDef_98 t) (matrix_linear_exists_lem N R)) / 2), ?_, ?_⟩
  · obtain ⟨z0, h_step_hyp_21172⟩ : ∃ z0 : ℤ, artinGaloisDef_26 E (artinGaloisDef_98 t) (matrix_linear_exists_lem N R) * N = z0 := by
      refine ⟨t ⬝ᵥ E *ᵥ R, ?_⟩
      simp only [MatrixLinearNs790.artinGaloisDef_26, MatrixLinearNs790.matrix_linear_exists_lem, MatrixLinearNs790.artinGaloisDef_98, dotProduct, mulVec, Matrix.map_apply]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp
    rw [mul_pow, pow_mul, hε2, one_pow, one_mul, artin_galois_eq_lem_8442]
    have : ((2 * N : ℕ) : ℝ) * (-(artinGaloisDef_26 E (artinGaloisDef_98 t) (matrix_linear_exists_lem N R)) / 2) = ((-z0 : ℤ) : ℝ) := by
      push_cast; rw [← h_step_hyp_21172]; ring
    rw [this, artin_galois_ne_zero_lem_248]
  · intro P
    have h_step_hyp_14604 := hper (P + matrix_linear_exists_lem N R)
    show MatrixLinearNs790.complexAnalyticDef_42 (artinGaloisDef_26 E (matrix_linear_exists_lem N x) P / 2) * θ (P + matrix_linear_exists_lem N x) = _ * (MatrixLinearNs790.complexAnalyticDef_42 (artinGaloisDef_26 E (matrix_linear_exists_lem N R) P / 2) * θ (P + matrix_linear_exists_lem N R))
    rw [hx, ← add_assoc]
    have key : MatrixLinearNs790.complexAnalyticDef_42 (artinGaloisDef_26 E (matrix_linear_exists_lem N R + artinGaloisDef_98 t) P / 2) =
        MatrixLinearNs790.complexAnalyticDef_42 (artinGaloisDef_26 E (artinGaloisDef_98 t) (P + matrix_linear_exists_lem N R) / 2) * MatrixLinearNs790.complexAnalyticDef_42 ((artinGaloisDef_26 E (matrix_linear_exists_lem N R) P - artinGaloisDef_26 E (artinGaloisDef_98 t) (matrix_linear_exists_lem N R)) / 2) := by
      rw [← artin_galois_eq_lem_5836, matrix_eq_lem_1468, matrix_exists_lem_302]; congr 1; ring
    have core_arithmetic_eq_of_matrix_lem_356 : MatrixLinearNs790.complexAnalyticDef_42 (-(artinGaloisDef_26 E (artinGaloisDef_98 t) (matrix_linear_exists_lem N R)) / 2) * MatrixLinearNs790.complexAnalyticDef_42 (artinGaloisDef_26 E (matrix_linear_exists_lem N R) P / 2) =
        MatrixLinearNs790.complexAnalyticDef_42 ((artinGaloisDef_26 E (matrix_linear_exists_lem N R) P - artinGaloisDef_26 E (artinGaloisDef_98 t) (matrix_linear_exists_lem N R)) / 2) := by
      rw [← artin_galois_eq_lem_5836]; congr 1; ring
    rw [key, mul_comm (MatrixLinearNs790.complexAnalyticDef_42 (artinGaloisDef_26 E (artinGaloisDef_98 t) (P + matrix_linear_exists_lem N R) / 2)), mul_assoc, h_step_hyp_14604, ← core_arithmetic_eq_of_matrix_lem_356]
    ring

lemma artin_galois_eq_lem_10180 (h_zmod_eq_hyp_34 : ℕ) (h_step_hyp_33772 : 0 < h_zmod_eq_hyp_34) (c : ι → Fin 2) :
    matrix_linear_exists_lem (2 * h_zmod_eq_hyp_34) (fun i => (h_zmod_eq_hyp_34 : ℤ) * ((c i : ℕ) : ℤ)) = det_eq_lem_278 c := by
  funext i
  have : (h_zmod_eq_hyp_34 : ℝ) ≠ 0 := by exact_mod_cast h_step_hyp_33772.ne'
  simp only [MatrixLinearNs790.matrix_linear_exists_lem, MatrixLinearNs790.det_eq_lem_278]
  push_cast
  field_simp

theorem artin_galois_eq_lem_2534 (h_le_hyp_1782 : AbelianHeightsNs24) : ArtinGaloisNs26 := by
  intro ι _ _ E J θ A D M p k h_eq_hyp_1070 h_step_hyp_28710 h_step_hyp_25218 h_step_hyp_42678 prop_fld_1538 hM2
  obtain ⟨h_zmod_eq_hyp_34, rfl⟩ := hM2
  intro N p'
  have h_step_hyp_33772 : 0 < h_zmod_eq_hyp_34 := by omega
  have hD : 0 < D := h_step_hyp_42678.1
  have hN : 0 < N := by positivity
  obtain ⟨s, hs0, hsK⟩ := h_step_hyp_25218 (Fin 2) A D h_step_hyp_42678
  obtain ⟨y, hy⟩ : ∃ y : ι × Fin 2 → ℝ, ∀ i, y (i, 0) = 0 ∧ y (i, 1) = p i :=
    ⟨fun q => if q.2 = 1 then p q.1 else 0, fun i => by simp⟩
  have hp' : (fun i => ((D : ℝ)⁻¹ • submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 A) *ᵥ y) (i, 0)) = p' := by
    funext i
    simp only [p', Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, hy, Matrix.smul_apply,
      Pi.smul_apply, smul_eq_mul, MatrixLinearNs790.submoduleMatrixMatrixDef_2, MatrixLinearNs790.matrixMatrixDef_106, OptimalSubvarieties.submoduleMatrixMatrixDef_2, coreArithmeticDef_1294, Matrix.map_apply, Matrix.of_apply, mul_zero,
      zero_add, Finset.mul_sum]
  obtain ⟨cc, hcc⟩ := h_step_hyp_28710 (fun i => ((D : ℝ)⁻¹ • submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 A) *ᵥ y) (i, 1))
  let c1 : ι → ℤ := fun i => (h_zmod_eq_hyp_34 : ℤ) * ((cc i : ℕ) : ℤ)
  set F := SchemesCurvesNs116 E (matrix_linear_exists_lem (2 * h_zmod_eq_hyp_34) c1) θ (fun i => ((D : ℝ)⁻¹ • submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 A) *ᵥ y) (i, 1)) with h_step_hyp_33128
  have hF : F ≠ 0 := by
    rw [h_step_hyp_33128, artin_galois_eq_lem_10180 h_zmod_eq_hyp_34 h_step_hyp_33772 cc]
    exact mul_ne_zero (matrix_ne_zero_lem_40 _) hcc
  have hsF : s * F ≠ 0 := mul_ne_zero hs0 hF
  obtain ⟨cc', h_step_hyp_39990⟩ := h_step_hyp_28710 p'
  let h_step_hyp_4560 : ι → Fin (2 * h_zmod_eq_hyp_34) := fun i => ⟨h_zmod_eq_hyp_34 * (cc' i : ℕ), by
    have h1 : (cc' i : ℕ) < 2 := (cc' i).2
    have h2 : h_zmod_eq_hyp_34 * (cc' i : ℕ) ≤ h_zmod_eq_hyp_34 * 1 := Nat.mul_le_mul_left _ (by omega)
    omega⟩
  have h_lt_hyp_850 : core_arithmetic_eq_lem_154 E θ (2 * h_zmod_eq_hyp_34) p' h_step_hyp_4560 ≠ 0 := by
    have : matrix_linear_exists_lem (2 * h_zmod_eq_hyp_34) (fun i => ((h_step_hyp_4560 i : ℕ) : ℤ)) = det_eq_lem_278 cc' := by
      rw [← artin_galois_eq_lem_10180 h_zmod_eq_hyp_34 h_step_hyp_33772 cc']
      funext i
      simp [h_step_hyp_4560]
    show SchemesCurvesNs116 E (matrix_linear_exists_lem (2 * h_zmod_eq_hyp_34) (fun i => ((h_step_hyp_4560 i : ℕ) : ℤ))) θ p' ≠ 0
    rw [this]
    exact mul_ne_zero (matrix_ne_zero_lem_40 _) h_step_hyp_39990
  obtain ⟨matrix_deriv_coeff_eq_lem, hca⟩ : ∃ f : (ι → Fin (2 * h_zmod_eq_hyp_34)) → ι × Fin 2 → ℤ, ∀ a i, f a (i, 0) = ((a i : ℕ) : ℤ) ∧ f a (i, 1) = c1 i :=
    ⟨fun a q => if q.2 = 1 then c1 q.1 else ((a q.1 : ℕ) : ℤ), fun a i => by simp⟩
  choose ζ X hζ hX using fun a => hsK (2 * h_zmod_eq_hyp_34) prop_fld_1538 (matrix_deriv_coeff_eq_lem a)
  have h_zmod_eq_hyp_14 : ∀ a, s * (core_arithmetic_eq_lem_154 E θ (2 * h_zmod_eq_hyp_34) p' a * F) = ∑ m, ζ a m *
      (SchemesCurvesNs116 E (matrix_linear_exists_lem N (fun i => X a m (i, 0))) θ 0 * SchemesCurvesNs116 E (matrix_linear_exists_lem N (fun i => X a m (i, 1))) θ p) := by
    intro a
    have h := hX a y
    simp only [Fin.prod_univ_two] at h
    have e0 : (fun i => matrix_deriv_coeff_eq_lem a (i, 0)) = fun i => ((a i : ℕ) : ℤ) := funext fun i => (hca a i).1
    have e1 : (fun i => matrix_deriv_coeff_eq_lem a (i, 1)) = c1 := funext fun i => (hca a i).2
    have sumDef_200 : (fun i => y (i, 0)) = 0 := funext fun i => (hy i).1
    have core_arithmetic_le_lem_1694 : (fun i => y (i, 1)) = p := funext fun i => (hy i).2
    rw [e0, e1, hp'] at h
    simp only [sumDef_200, core_arithmetic_le_lem_1694] at h
    exact h
  let w : (ι → Fin N) × (ι → Fin N) → ℂ := fun q => core_arithmetic_eq_lem_154 E θ N p q.1 * core_arithmetic_eq_lem_154 E θ N 0 q.2
  have h_abs_hyp_36 : ∀ a m, ∃ (ρ : ℂ) (q : (ι → Fin N) × (ι → Fin N)), ρ ^ (2 * N ^ 2) = 1 ∧
      ζ a m * (SchemesCurvesNs116 E (matrix_linear_exists_lem N (fun i => X a m (i, 0))) θ 0 * SchemesCurvesNs116 E (matrix_linear_exists_lem N (fun i => X a m (i, 1))) θ p) = ρ * w q := by
    intro a m
    obtain ⟨abelianHeightsDef_526, u0, hu0, h0⟩ := artin_galois_exists_of_matrix_lem E J θ h_eq_hyp_1070 N hN (fun i => X a m (i, 0))
    obtain ⟨r1, u1, hu1, h1⟩ := artin_galois_exists_of_matrix_lem E J θ h_eq_hyp_1070 N hN (fun i => X a m (i, 1))
    have hz : ζ a m ^ (2 * N ^ 2) = 1 := hζ a m
    have sq : ∀ u : ℂ, u ^ (2 * N) = 1 → u ^ (2 * N ^ 2) = 1 := by
      intro u hu; rw [show 2 * N ^ 2 = 2 * N * N by ring, pow_mul, hu, one_pow]
    refine ⟨ζ a m * u0 * u1, (r1, abelianHeightsDef_526), ?_, ?_⟩
    · rw [mul_pow, mul_pow, hz, sq u0 hu0, sq u1 hu1]; simp
    · rw [h0, h1]; simp only [w]; ring
  choose ρ q hρ hq using h_abs_hyp_36
  have h_step_hyp_44132 : ∀ a, ((s * F) • core_arithmetic_eq_lem_154 E θ (2 * h_zmod_eq_hyp_34) p') a = ∑ m, ρ a m * w (q a m) := by
    intro a
    rw [Pi.smul_apply, smul_eq_mul, show s * F * core_arithmetic_eq_lem_154 E θ (2 * h_zmod_eq_hyp_34) p' a = s * (core_arithmetic_eq_lem_154 E θ (2 * h_zmod_eq_hyp_34) p' a * F) by ring,
      h_zmod_eq_hyp_14 a]
    exact Finset.sum_congr rfl fun m _ => hq a m
  have hcard : Fintype.card (ι × Fin 2 → Fin (2 * D)) = (2 * D) ^ (2 * Fintype.card ι) := by
    simp [Fintype.card_fun, Fintype.card_prod, mul_comm]
  have h_step_hyp_41426 : Le ((2 * D) ^ (2 * Fintype.card ι)) ((s * F) • core_arithmetic_eq_lem_154 E θ (2 * h_zmod_eq_hyp_34) p') w := by
    intro Γ _ ν t ht
    apply Finset.sup_le
    intro a _
    rw [h_step_hyp_44132 a, ← hcard, ← Finset.card_univ]
    refine card_sum_le_lem_54 ν t ht _ _ _ fun m _ => ?_
    rw [map_mul]
    calc ν (ρ a m) * ν (w (q a m)) ≤ 1 * val_iff_lem_8 ν w :=
          mul_le_mul' (artin_galois_le_lem_848 ν (by positivity) (hρ a m))
            (Finset.le_sup (f := fun i => ν (w i)) (Finset.mem_univ (q a m)))
      _ = val_iff_lem_8 ν w := one_mul _
  constructor
  · intro h_eq_hyp_6110 h_ne_zero_hyp_1368
    obtain ⟨h_eq_hyp_822, h_eq_hyp_6708⟩ := h_le_hyp_1782.2.2 _ _ (core_arithmetic_eq_lem_154 E θ N p) (core_arithmetic_eq_lem_154 E θ N 0) h_eq_hyp_6110 h_ne_zero_hyp_1368
    have hx0 : (s * F) • core_arithmetic_eq_lem_154 E θ (2 * h_zmod_eq_hyp_34) p' ≠ 0 := by
      intro h
      have := congrFun h h_step_hyp_4560
      rw [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      exact mul_ne_zero hsF h_lt_hyp_850 this
    obtain ⟨hAx, hpx⟩ := (h_le_hyp_1782.1 _ _ ((s * F) • core_arithmetic_eq_lem_154 E θ (2 * h_zmod_eq_hyp_34) p') w _ h_step_hyp_41426).2 h_eq_hyp_822 hx0
    obtain ⟨h_step_hyp_3162, h_step_hyp_2054⟩ := (h_le_hyp_1782.2.1 _ _ hAx).1 (s * F)⁻¹ (inv_ne_zero hsF)
    rw [inv_smul_smul₀ hsF] at h_step_hyp_3162 h_step_hyp_2054
    refine ⟨h_step_hyp_3162, ?_⟩
    rw [h_step_hyp_2054]
    have h_eq_hyp_30 : absDef_560 w = absDef_560 (core_arithmetic_eq_lem_154 E θ N p) + absDef_560 (core_arithmetic_eq_lem_154 E θ N 0) := h_eq_hyp_6708
    rw [h_eq_hyp_30] at hpx
    push_cast at hpx ⊢
    linarith
  · intro hex h_step_hyp_29856 h_step_hyp_14068
    have hprim : IsPrimitiveRoot (MatrixLinearNs2372.ex (1 / ((2 * N ^ 2 : ℕ) : ℂ))) (2 * N ^ 2) := by
      have := Complex.isPrimitiveRoot_exp (2 * N ^ 2) (by positivity)
      convert this using 1
      unfold MatrixLinearNs2372.ex
      congr 1
      ring
    haveI : NeZero (2 * N ^ 2) := ⟨by positivity⟩
    have h_step_hyp_32098 : ∀ a m, ρ a m ∈ k := by
      intro a m
      obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one (hρ a m)
      rw [← hi]
      exact pow_mem hex i
    obtain ⟨ArtinGaloisNs1956, hR1⟩ := artin_galois_exists_lem_178 k _ h_step_hyp_29856
    obtain ⟨MatrixLinearNs1918, h_step_hyp_56502⟩ := artin_galois_exists_lem_178 k _ h_step_hyp_14068
    choose h_mem_hyp_2270 h_le_hyp_2576 h_step_hyp_19014 using hR1
    choose h_ne_zero_hyp_520 h_le_hyp_5262 h_step_hyp_12826 using h_step_hyp_56502
    have h_step_hyp_37832 : ArtinGaloisNs2632 k ((s * F) • core_arithmetic_eq_lem_154 E θ (2 * h_zmod_eq_hyp_34) p') := by
      apply artin_galois_prop_lem_3124 k _ (ArtinGaloisNs1956 * MatrixLinearNs1918)
      intro a
      refine ⟨∑ m, ρ a m * (h_mem_hyp_2270 (q a m).1 * h_ne_zero_hyp_520 (q a m).2), ?_, ?_⟩
      · exact sum_mem fun m _ => mul_mem (h_step_hyp_32098 a m) (mul_mem (h_le_hyp_2576 _) (h_le_hyp_5262 _))
      · rw [h_step_hyp_44132 a, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [w]
        rw [h_step_hyp_19014, h_step_hyp_12826]
        ring
    intro a a'
    have := h_step_hyp_37832 a a'
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ hsF] at this
    exact this

end OptimalSubvarieties.ArtinGaloisNs2820
