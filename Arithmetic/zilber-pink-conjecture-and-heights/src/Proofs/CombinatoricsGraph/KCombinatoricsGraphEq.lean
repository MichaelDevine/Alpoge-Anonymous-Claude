import Proofs.CoreArithmetic.MatrixLinearNs1854CoreArithmetic3652
import Proofs.MatrixLinear.CurveReductionPolynomialRingsNs1260
import Proofs.CoreArithmetic.CoreArithmeticNs3844MatrixLinearEq
import Proofs.MatrixLinear.MatrixLinearNs1698CoreArithmeticNs3878
import Proofs.CoreArithmetic.KCoreArithmeticEqPart11

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842.K
open Matrix Complex MatrixLinearNs2372
open MatrixLinearNs2372.ComplexAnalyticNs108 (ArtinGaloisFramesNs coreArithmeticDef_62 sumDef_8 coreArithmeticDef_20 coreArithmeticDef_2886 IsCardExistsPred94)
open OptimalSubvarieties.MatrixLinearNs748 (polynomial_rings_eq_lem_1228 val_iff_lem_8 ArtinGaloisNs2550)
open MatrixLinearNs2372.CurveReduction (PolynomialRingsNs1260)
variable {g r M : ℕ}

theorem combinatorics_graph_eq_lem_2442 : MatrixLinearNs1698.IsPolynomialRingsEqPred1098 := by
  rintro ⟨-, -, -, -, -, ⟨-, -, -, good, coreArithmeticDef_2492, gc⟩, -, coreArithmeticDef_2204, -⟩ g
  obtain ⟨M₀, p, h⟩ := good g
  refine ⟨M₀, p, fun M hM convexMeasureDef_96 r T k σ ⟨hT, _, hz, hk⟩ hσ => ?_⟩
  obtain ⟨c, 𝒯, G⟩ := h M hM convexMeasureDef_96
  have B := coreArithmeticDef_2492 g r M c 𝒯 G
  obtain ⟨T₁, u, m, -, -, s, s0, hs⟩ := gc g r M hM G.galois_mem_lem_4 σ (by
    rw [MatrixLinearNs2372.CoreArithmeticNs3844.artin_galois_eq_lem_3402, map_pow]; exact congrArg (· ^ 4) (hσ _ hz)) T hT
  obtain ⟨c₀, n0⟩ := (B.off T hT).2 none
  have n1 := (map_ne_zero σ).2 n0
  obtain ⟨γ, hγ, e⟩ := B.sep T₁ m.tgt T hT ⟨_, div_ne_zero n0 (mul_ne_zero s0 n1), funext fun c => by
    have := hσ _ (hk c (none, c₀))
    rw [map_div₀, div_eq_div_iff n1 n0] at this
    rw [hs, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    field_simp
    linear_combination -this⟩
  obtain ⟨ε, e0, e1, e2⟩ : ∃ ε : IsMultiplicativeSpectrumPoint (g + r), MatrixLinearNs1276 ε ∧ TensorLiouvilleNs68 (2 * M) (artin_galois_mem_lem_1100 ε.1) 1 ∧ arithmeticAction γ.1 T₁ = arithmeticAction ε.1 T₁ := by
    obtain a | ⟨rfl, a⟩ := (B.polynomial_rings_prop_of_mvpoly_poly_lem_702 γ hγ).1
    · exact ⟨γ, ((B.mem γ).1 hγ).1, a, rfl⟩
    · exact ⟨⟨-γ.1, SymplecticGroup.neg_mem γ.2⟩, fun j => j.elim0, CoreArithmeticNs3844.matrix_lt_lem_52 a, (CoreArithmeticNs3844.polynomial_rings_eq_lem_5172 _ _).symm⟩
  have log_sum_prod_exists_lem : TensorLiouvilleStruct16 σ T (arithmeticAction ε.1 T₁) fun N => ε.1 * u N := ((coreArithmeticDef_2204 g r).1 _ _ _ _ m).2.1 _ _ _
    ((coreArithmeticDef_2204 g r).2 ε e0 (PolynomialRingsNs244.matrix_linear_eq_lem_9064 (G.polynomial_rings_prop_lem_952.2.1.mul_left 2) e1) T₁ m.tgt)
  exact ⟨_, (e.trans e2).symm ▸ log_sum_prod_exists_lem⟩

theorem combinatorics_graph_eq_lem_1428 (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) {N : ℕ} (hN : 0 < N) (x : artinGaloisDef_1040 g → ℤ) (m : Fin r → ℤ) :
    polynomial_rings_eq_lem_1228 T (MatrixLinearNs790.matrix_linear_exists_lem N x) m = matrix_linear_ne_zero_lem_22 T fun i => ((matrix_det_eq_lem x + up (-(N : ℤ) • m) : ArtinGaloisFramesNs (g + r)) i : ℚ) / N := by
  have MatrixLinearNs996 : (N : ℚ) ≠ 0 := by positivity
  have := ((mvpoly_poly_eq_lem_1986 g r).1 T hT).1 (fun i => x i / N) 0 fun l => m l
  simp only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, Pi.zero_apply, Rat.cast_zero] at this
  rw [show (fun _ : Fin r => (0 : ℂ)) = 0 from rfl, add_zero] at this
  refine this.symm.trans (congrArg (matrix_linear_ne_zero_lem_22 T) (core_arithmetic_eq_lem_6052 (fun i => by simp [matrix_linear_eq_lem_9940, up]) (fun i => by simp [matrix_linear_eq_lem_9940, up])
    (fun i => by simp [matrix_linear_eq_lem_9940, up]) fun i => ?_))
  simp [matrix_linear_eq_lem_9940, up]; field_simp

theorem combinatorics_graph_eq_lem_1678 {q : ℕ} (hq : 0 < q) (N : ℕ) (T : ArtinGaloisNs1088 (g + r)) (a : ArtinGaloisFramesNs (g + r)) :
    (matrix_linear_ne_zero_lem_22 T fun i => (a i : ℚ) / N) = matrix_linear_ne_zero_lem_22 T fun i => (((q : ℤ) • a : ArtinGaloisFramesNs (g + r)) i : ℚ) / (q * N : ℕ) := by
  have : (q : ℚ) ≠ 0 := by positivity
  congr 1; funext i
  simp only [Pi.smul_apply, smul_eq_mul]; push_cast
  rw [mul_div_mul_left _ _ this]

theorem combinatorics_graph_ne_zero_lem_376 (h4 : 4 ∣ M) (hM : 0 < M) (c₀ : MatrixLinearNs1568 g M) {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r)
    (n0 : OptimalSubvarieties.co M T (none, c₀) ≠ 0) (o : complexAnalyticDef_96 r) (m : ArtinGaloisFramesNs g) : ∃ c : MatrixLinearNs1568 g M, MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs950 m c ∧ OptimalSubvarieties.co M T (o, c) ≠ 0 := by
  obtain ⟨q, hq⟩ := h4
  have S := core_arithmetic_prop_lem_752 CoreArithmeticNs3844.core_arithmetic_ne_zero_lem_348 (Nat.mul_pos hM one_pos) c₀ hT n0
  obtain ⟨e, he⟩ := S.nz ((-(4 * (M * (1 : ℕ))) : ℤ) • up (IsMvpolyPolyLtPred22 o) + (M : ℤ) • matrix_det_eq_lem m)
  have : ∀ i, ∃ (c : Fin 4) (k : ℤ), m i + 2 * e i = (c : ℕ) + 4 * k := fun i =>
    ⟨⟨((m i + 2 * e i) % 4).toNat, by omega⟩, (m i + 2 * e i) / 4, by simp only; omega⟩
  choose c k h using this
  have hq' : (M : ℤ) = 4 * q := by exact_mod_cast hq
  let c' : MatrixLinearNs1568 g M := fun i => ⟨q * c i, (Nat.mul_lt_mul_of_pos_left (Fin.is_lt _) (by omega)).trans_eq (by omega)⟩
  have hc : ∀ i, ((c' i : ℕ) : ℤ) = q * (c i : ℕ) := fun i => Nat.cast_mul _ _
  refine ⟨c', fun i => ⟨e i - 2 * k i, by rw [hc, hq']; linear_combination (-4 * q : ℤ) * h i⟩, fun z => he ?_⟩
  have := S.convex_measure_exists_lem_240 ((-(4 * (M * (1 : ℕ))) : ℤ) • up (IsMvpolyPolyLtPred22 o) + (4 * (1 : ℕ) : ℤ) • matrix_det_eq_lem fun i => ((c' i : ℕ) : ℤ)) k
  rw [core_arithmetic_eq_lem_7450 hM one_pos, F.linear_recurrence_le_lem, z, zero_div, mul_zero] at this
  refine Eq.trans (congrArg _ ?_) this
  simp only [add_assoc, ← core_arithmetic_eq_lem_2944, ← matrix_linear_eq_of_submodule_lem_124]
  congr 2; funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hc]; push_cast
  rw [hq']; linear_combination (4 * q : ℤ) * h i

theorem combinatorics_graph_exists_lem_98 (h4 : 4 ∣ M) (hM : 0 < M) (c₀ : MatrixLinearNs1568 g M) {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r)
    (n0 : OptimalSubvarieties.co M T (none, c₀) ≠ 0) : ∃ U, IsAbsProdExistsPred U ∧ ∀ c ∈ U, OptimalSubvarieties.co M T c ≠ 0 := by
  classical
  choose f f1 f2 using fun e => combinatorics_graph_ne_zero_lem_376 h4 hM c₀ hT n0 none (coreArithmeticDef_20 e)
  refine ⟨Finset.univ.filter fun c => OptimalSubvarieties.co M T c ≠ 0, ⟨⟨Finset.univ.image f, ⟨?_, fun a => ?_⟩, fun c hc => ?_⟩,
    fun o => (combinatorics_graph_ne_zero_lem_376 h4 hM c₀ hT n0 o 0).imp fun c h => by simpa using h.2⟩, fun c hc => (Finset.mem_filter.1 hc).2⟩
  · rw [Finset.card_image_of_injective _ fun e e' h => funext fun i => Fin.ext ?_]
    · simp [pow_add, ← mul_pow]
    · obtain ⟨k, hk⟩ := f1 e i
      obtain ⟨k', hk'⟩ := f1 e' i
      rw [h] at hk
      have : coreArithmeticDef_20 e i - coreArithmeticDef_20 e' i = 2 * (k' - k) := mul_left_cancel₀ (Nat.cast_ne_zero.2 hM.ne' : (M : ℤ) ≠ 0)
        (by linear_combination hk' - hk)
      have a := (e i).2
      have b := (e' i).2
      simp only [coreArithmeticDef_20] at this
      omega
  · refine ⟨_, Finset.mem_image_of_mem f (Finset.mem_univ fun i => ⟨(a i % 2).toNat, by omega⟩), fun i => ?_⟩
    obtain ⟨k, hk⟩ := f1 (fun i => ⟨(a i % 2).toNat, by omega⟩) i
    have : coreArithmeticDef_20 (fun i => (⟨(a i % 2).toNat, by omega⟩ : Fin 2)) i = a i - 2 * (a i / 2) := by simp only [coreArithmeticDef_20]; omega
    exact ⟨k - a i / 2, by rw [this] at hk; linear_combination hk⟩
  · obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hc
    simpa using f2 e

theorem sum_le_of_inj_lem_2 {Γ ι : Type} [LinearOrderedCommGroupWithZero Γ] {ν : ℂ →*₀ Γ} {t γ : Γ} (h : ArtinGaloisNs2550 ν t) (s : Finset ι)
    {f : ι → ℂ} (hf : ∀ i, ν (f i) ≤ γ) : ν (∑ i ∈ s, f i) ≤ t ^ s.card * γ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, pow_succ', mul_assoc]
    exact (h.2 _ _).trans (mul_le_mul' le_rfl (max_le ((hf i).trans (le_mul_of_one_le_left' (one_le_pow₀ h.1))) ih))

theorem combinatorics_graph_eq_lem_5832 : MatrixLinearNs748.IsComplexAnalyticEqPred294 := by
  rintro ⟨-, -, -, -, -, ⟨-, mvpoly_poly_eq_lem_1986, -⟩, -⟩ tr - g
  obtain ⟨e, gb⟩ := SumStruct2 CoreArithmeticNs3844.core_arithmetic_ne_zero_lem_348 tr
  refine ⟨(Fintype.card (artinGaloisDef_1040 g → Fin 2) + (g + 1)) * e, fun r M h4 hM T hT c₀ n0 N n x m hN hm Γ _ ν t hp => ?_⟩
  rw [← (((mvpoly_poly_eq_lem_1986 g r).1 T hT).2.2.2 M (none, c₀)).2] at n0 ⊢
  obtain ⟨p, hR⟩ := @Finite.exists_max _ _ _ ⟨(0, (none, c₀), (none, c₀))⟩ _
    fun p : Fin 2 × tensorLiouvilleDef_74 g r M × tensorLiouvilleDef_74 g r M => ν (![1, 1 / 2] p.1 * IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T) p.2)
  obtain ⟨R, coreArithmeticDef_1016⟩ : ∃ R, R = ν (![1, 1 / 2] p.1 * IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T) p.2) := ⟨_, rfl⟩
  rw [← coreArithmeticDef_1016] at hR
  have abelianHeightsDef_526 : ∀ a b, ν (OptimalSubvarieties.co M T a / OptimalSubvarieties.co M T b) ≤ R := fun a b => (congrArg ν (one_mul _).symm).trans_le (hR (0, a, b))
  have r1 : 1 ≤ R := by have := abelianHeightsDef_526 (none, c₀) (none, c₀); rwa [div_self n0, map_one] at this
  have r2 : ν (1 / 2) ≤ R := (congrArg ν (by simp [IsMvpolyPolyCoeffNeZeroPred, n0])).trans_le (hR (1, (none, c₀), (none, c₀)))
  have convexMeasureDef_642 : 0 < M * N := Nat.mul_pos hM hN
  have := (gb g r M c₀ h4 hM T hT n0 N hN Γ ν ⊤ (R ^ g * t ^ Fintype.card (artinGaloisDef_1040 g → Fin 2)) R
    (one_le_mul (one_le_pow₀ r1) (one_le_pow₀ hp.1)) r1 (fun _ => trivial)
    (fun k => ⟨trivial, (pow_eq_one_iff_of_nonneg zero_le' (n := 32 * (M * N) ^ 2) (by positivity)).1 (by
      rw [← map_pow, matrix_card_exists_lem convexMeasureDef_642, map_one])⟩) (fun x _ y _ => map_mul _ x y) (fun x _ f _ e => by
      obtain ⟨i, hi⟩ := Finite.exists_max fun i => ν (f i)
      refine ⟨i, ?_⟩
      rw [show x = (1 / 2) ^ g * ∑ i, f i by rw [← e, ← mul_assoc, ← mul_pow]; simp, map_mul, map_pow, mul_assoc]
      exact mul_le_mul' (pow_le_pow_left' r2 g) (sum_le_of_inj_lem_2 hp _ hi)) (fun a => by
      obtain ⟨m, hm⟩ := (core_arithmetic_prop_lem_752 CoreArithmeticNs3844.core_arithmetic_ne_zero_lem_348 convexMeasureDef_642 c₀ hT n0).nz a
      exact ⟨(2 : ℤ) • m, (map_ne_zero ν).2 (by rwa [core_arithmetic_eq_lem_2944, ← mul_smul, mul_comm _ (2 : ℤ)])⟩) (fun c => abelianHeightsDef_526 _ _)
    ((combinatorics_graph_exists_lem_98 h4 hM c₀ hT n0).imp fun U h => ⟨h.1, fun c hc => le_of_eq_of_le (by
      rw [← map_mul, F.linear_recurrence_le_lem, div_mul_div_cancel₀ (h.2 c hc), div_self n0, map_one]) (mul_le_mul' (abelianHeightsDef_526 (none, c₀) c) le_rfl)⟩)
    ((M : ℤ) • ((4 : ℕ) : ℤ) • (matrix_det_eq_lem x + up (-(N : ℤ) • m))) n (sum_mem_lem_182 M (by
      simp only [Pi.smul_apply, Pi.add_apply, core_arithmetic_eq_zero_lem_1018, up, Sum.elim_inr, Fin.addCases_right, zero_add, smul_eq_mul, abs_mul,
        abs_neg, Nat.abs_cast, ← Finset.mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg N)) (by norm_num)))).1
  rw [core_arithmetic_eq_lem_5574 hM, CoreArithmeticNs3844.core_arithmetic_eq_lem_12532, ← combinatorics_graph_eq_lem_1678 four_pos, ← combinatorics_graph_eq_lem_1428 mvpoly_poly_eq_lem_1986 hT hN, ← mul_assoc, ← pow_succ', mul_pow, ← pow_mul,
    ← pow_mul, mul_comm] at this
  refine Finset.sup_le fun i _ => ?_
  rw [Subsingleton.elim i 0, mul_assoc]
  refine this.trans (mul_le_mul' (pow_le_pow_right₀ hp.1 (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
    ((pow_le_pow_right₀ r1 (Nat.mul_le_mul_right _ (Nat.le_add_left _ (Fintype.card (artinGaloisDef_1040 g → Fin 2))))).trans ?_))
  rw [coreArithmeticDef_1016, ← map_pow]
  exact Finset.le_sup (f := fun p : Fin 2 × tensorLiouvilleDef_74 g r M × tensorLiouvilleDef_74 g r M => ν ((![1, 1 / 2] p.1 * IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T) p.2) ^ _))
    (Finset.mem_univ p)

open Classical in
def absMeasurableDef {K : ℕ} (d : artinGaloisDef_1040 (g + r) × artinGaloisDef_1040 (g + r) → Fin K) (a : ArtinGaloisFramesNs (g + r)) : ArtinGaloisFramesNs (g + r) := fun i =>
  if ∃ j, i = .inr (Fin.natAdd g j) then a i else ((Matrix.of fun i j => ((d (i, j)).1 : ℤ)) *ᵥ a) i

theorem combinatorics_graph_dvd_lem_12 {K : ℕ} (K0 : 0 < K) {A : AbelianHeightsNs14 (g + r) ℤ}
    (row : ∀ j, A (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1) :
    ∃ d : artinGaloisDef_1040 (g + r) × artinGaloisDef_1040 (g + r) → Fin K, ∀ a, (∀ i, (K : ℤ) ∣ (A *ᵥ a) i - absMeasurableDef d a i) ∧ CoreArithmeticNs3844.core_arithmetic_le_lem_90 (A *ᵥ a) = CoreArithmeticNs3844.core_arithmetic_le_lem_90 (absMeasurableDef d a) := by
  have matrix_linear_eq_lem_4104 : ∀ x : ℤ, 0 ≤ x % K := fun x => Int.emod_nonneg _ (by positivity)
  refine ⟨fun p => ⟨(A p.1 p.2 % K).toNat, (Int.toNat_lt (matrix_linear_eq_lem_4104 _)).2 (Int.emod_lt_of_pos _ (by positivity))⟩,
    fun a => ⟨fun i => ?_, (CoreArithmeticNs3844.core_arithmetic_eq_lem_12768 row a).trans (funext fun j => (if_pos ⟨j, rfl⟩).symm)⟩⟩
  rw [absMeasurableDef]
  split_ifs with h
  · obtain ⟨j, rfl⟩ := h
    exact ⟨0, by rw [mul_zero, sub_eq_zero]; exact congrFun (CoreArithmeticNs3844.core_arithmetic_eq_lem_12768 row a) j⟩
  · refine CoreArithmeticNs1376.core_arithmetic_dvd_lem_166 (fun i j => ?_) a i
    rw [Matrix.sub_apply, of_apply, Int.toNat_of_nonneg (matrix_linear_eq_lem_4104 _)]
    exact Int.dvd_self_sub_emod

theorem combinatorics_graph_eq_lem_1826 : MatrixLinearNs748.IsMatrixLinearEqPred726 := by
  rintro ⟨-, -, -, -, -, ⟨-, mvpoly_poly_eq_lem_1986, -⟩, -⟩ g r M hM
  classical
  obtain ⟨c, hc⟩ := ((PolynomialRingsNs1260.const 2).mul (PolynomialRingsNs1260.polynomial_rings_eq_lem_6.pow 2)).mul (((PolynomialRingsNs1260.const 2).mul (((PolynomialRingsNs1260.const M).mul PolynomialRingsNs1260.polynomial_rings_eq_lem_6).pow 2)).pow
    (Fintype.card (artinGaloisDef_1040 (g + r) × artinGaloisDef_1040 (g + r))))
  refine ⟨c, fun T k _ N 𝓜 hN mk => ?_⟩
  have hT := (mk (RingEquiv.refl ℂ) fun _ _ => rfl).choose_spec.src
  have convexMeasureDef_642 : 0 < M * N := Nat.mul_pos hM hN
  have p2 : 0 < 2 * N ^ 2 := by positivity
  have : NeZero (2 * N ^ 2) := ⟨p2.ne'⟩
  have pr := CoreArithmeticNs1376.artin_galois_eq_lem_9808 p2
  let s : ArtinGaloisFramesNs (g + r) → ℂ := fun a => matrix_linear_ne_zero_lem_22 T fun i => (a i : ℚ) / (M * N : ℕ)
  let κ := MatrixLinearNs1568 g M × (artinGaloisDef_1040 g → Fin (2 * N ^ 2)) × 𝓜
  let a₁ : κ → ArtinGaloisFramesNs (g + r) := fun p => (M : ℤ) • (matrix_det_eq_lem (fun i => ((p.2.1 i : ℕ) : ℤ)) + up (-(N : ℤ) • p.2.2.1))
  let a₀ : κ → ArtinGaloisFramesNs (g + r) := fun p => (N : ℤ) • CoreArithmeticNs3844.coreArithmeticDef_1940 (none, p.1)
  obtain ⟨k', fd, le, rk, mem⟩ := MatrixLinearNs790.linear_recurrence_eq_lem_6 MatrixLinearNs790.polynomial_rings_eq_lem_3572 k (Option κ)
    (fun o => o.elim (ex (1 / (2 * N ^ 2 : ℕ))) fun p => s (a₁ p) / s (a₀ p))
    (Finset.univ.image fun (d : Fin (2 * N ^ 2) × (artinGaloisDef_1040 (g + r) × artinGaloisDef_1040 (g + r) → Fin (2 * (M * N) ^ 2))) o =>
      o.elim (ex (1 / (2 * N ^ 2 : ℕ)) ^ d.1.1) fun p => s (absMeasurableDef d.2 (a₁ p)) / s (absMeasurableDef d.2 (a₀ p))) fun σ hσ => by
    obtain ⟨u, m⟩ := mk σ hσ
    obtain ⟨z, z0, hz⟩ := m.val
    obtain ⟨d, hd⟩ := combinatorics_graph_dvd_lem_12 (K := 2 * (M * N) ^ 2) (by positivity) (m.row (2 * (M * N) ^ 2))
    have e : ∀ a, σ (s a) = z * s (absMeasurableDef d a) := fun a =>
      (hz _ _ (by positivity) dvd_rfl a).trans (congrArg _ (CoreArithmeticNs3844.statement_type_bridge hT.1 convexMeasureDef_642 (hd a).1 (hd a).2))
    obtain ⟨i, hi, matrixLinearDef_166⟩ := pr.eq_pow_of_pow_eq_one (ξ := σ (ex (1 / (2 * N ^ 2 : ℕ)))) (by
      rw [← map_pow, pr.pow_eq_one, map_one])
    refine Finset.mem_image.2 ⟨(⟨i, hi⟩, d), Finset.mem_univ _, funext fun o => ?_⟩
    cases o with
    | none => exact matrixLinearDef_166
    | some p => simp only [Option.elim_some]; rw [map_div₀, e, e, mul_div_mul_left _ _ z0]
  refine ⟨k', fd, le, rk.trans (Nat.mul_le_mul_left _ (Finset.card_image_le.trans (le_trans ?_ (hc (N + 2) (by omega))))),
    mem none, fun c₀ x m hm => ?_⟩
  · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    beta_reduce
    gcongr <;> omega
  · have matrix_linear_eq_lem_4104 : ∀ x : ℤ, 0 ≤ x % (2 * N ^ 2 : ℕ) := fun x => Int.emod_nonneg _ (by positivity)
    let x' : artinGaloisDef_1040 g → Fin (2 * N ^ 2) := fun i => ⟨(x i % (2 * N ^ 2 : ℕ)).toNat,
      (Int.toNat_lt (matrix_linear_eq_lem_4104 _)).2 (Int.emod_lt_of_pos _ (by positivity))⟩
    have d : ∀ i, ((2 * N ^ 2 : ℕ) : ℤ) ∣ x i - (x' i : ℕ) := fun i => by
      rw [Int.toNat_of_nonneg (matrix_linear_eq_lem_4104 _)]; exact Int.dvd_self_sub_emod
    clear_value x'
    choose y hy using d
    rw [← (((mvpoly_poly_eq_lem_1986 g r).1 T hT).2.2.2 M (none, c₀)).2, combinatorics_graph_eq_lem_1428 mvpoly_poly_eq_lem_1986 hT hN, CoreArithmeticNs3844.complex_analytic_eq_lem_226 hM, combinatorics_graph_eq_lem_1678 hN M, mul_comm N,
      CoreArithmeticNs3844.statement_type_bridge hT.1 hN (b := matrix_det_eq_lem (fun i => ((x' i : ℕ) : ℤ)) + up (-(N : ℤ) • m)) (fun i => ⟨matrix_det_eq_lem y i, by
        rw [show x = (fun i => ((x' i : ℕ) : ℤ)) + ((2 * N ^ 2 : ℕ) : ℤ) • y from funext fun i => eq_add_of_sub_eq' (hy i),
          matrix_linear_eq_of_submodule_lem_124, core_arithmetic_eq_lem_2944]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring⟩) (funext fun j => by simp), combinatorics_graph_eq_lem_1678 hM N]
    exact mem (some (c₀, x', ⟨m, hm⟩))

end OptimalSubvarieties.MatrixLinearNs1842.K
