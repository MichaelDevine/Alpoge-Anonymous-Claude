import Proofs.ComplexAnalytic.PMatrixLinearNs774
import Proofs.CombinatoricsGraph.MatrixLinearNs1854CombinatoricsGraphEq

set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs1418.P
open MatrixLinearNs2372 Matrix Complex MatrixLinearNs2372.CoreArithmeticNs4000
open MatrixLinearNs2372.MatrixLinearNs1854 (combinatoricsGraphDef_40 hb sum_mem_lem_1938 combinatorics_graph_eq_zero_of_sum_lem)
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym ArtinGaloisNs2080)
variable {g : ℕ}

theorem sum_eq_lem_34 {ι κ : Type} [Fintype ι] [Fintype κ] (D : ι → κ) (w : ι → ℂ) : ∃ z : κ → ℂ,
    (∀ d, z d ≠ 0 → ∃ p, D p = d) ∧ ∀ T : κ → ℂ, ∑ d, z d * T d = ∑ p, w p * T (D p) := by
  classical
  refine ⟨fun d => ∑ p with D p = d, w p, fun d h => ?_, fun T => ?_⟩
  · obtain ⟨p, hp, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact ⟨p, (Finset.mem_filter.1 hp).2⟩
  · rw [← Finset.sum_fiberwise Finset.univ D]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.1 hp).2]

def artin_galois_eq_lem_1714 (τ : ArtinGaloisNs1088 g) (A B m : MatrixLinearNs774 g) : ℂ := ex ((m - A) ⬝ᵥ τ *ᵥ (m - A) / 2 + (m - A) ⬝ᵥ B)
def normSumDef_14 (τ : ArtinGaloisNs1088 g) (A B : MatrixLinearNs774 g) : ℂ := ∑' k, artin_galois_eq_lem_1714 τ A B (submoduleDef_248 k)

theorem norm_eq_lem_472 {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) (A B : MatrixLinearNs774 g) : Summable fun k => ‖artin_galois_eq_lem_1714 τ A B (submoduleDef_248 k)‖ := by
  have e : ∀ k, artin_galois_eq_lem_1714 τ A B (submoduleDef_248 k) = ex (-(A ⬝ᵥ B / 2)) * term τ (Sum.elim B A) k := fun k => by
    simp only [artin_galois_eq_lem_1714, term, ← artin_galois_eq_lem_10166, Sum.elim_comp_inl, Sum.elim_comp_inr]
    congr 1; ring
  simpa only [e, norm_mul] using (diff_norm_eq_lem_6 h _).mul_left _
theorem core_arithmetic_eq_lem_9984 (τ : ArtinGaloisNs1088 g) (A B a b m : MatrixLinearNs774 g) :
    artin_galois_eq_lem_1714 τ (A + a) (B + b) m = ex (b ⬝ᵥ m - b ⬝ᵥ (a + A)) * artin_galois_eq_lem_1714 τ A B (m - a) := by
  simp only [artin_galois_eq_lem_1714, ← artin_galois_eq_lem_10166, add_comm A a, ← sub_sub]
  congr 1
  generalize _ ⬝ᵥ τ *ᵥ _ = s
  simp only [dotProduct_add, add_dotProduct, sub_dotProduct, dotProduct_comm b]
  ring
theorem core_arithmetic_prop_lem_3632 (τ : ArtinGaloisNs1088 g) (x y z w x' y' z' w' a b c d : MatrixLinearNs774 g) :
    artin_galois_eq_lem_1714 τ ((1 / 2 : ℂ) • (x + y + z + w)) ((1 / 2 : ℂ) • (x' + y' + z' + w')) ((1 / 2 : ℂ) • (a + b + c + d)) *
      artin_galois_eq_lem_1714 τ ((1 / 2 : ℂ) • (x + y - z - w)) ((1 / 2 : ℂ) • (x' + y' - z' - w')) ((1 / 2 : ℂ) • (a + b - c - d)) *
      (artin_galois_eq_lem_1714 τ ((1 / 2 : ℂ) • (x - y + z - w)) ((1 / 2 : ℂ) • (x' - y' + z' - w')) ((1 / 2 : ℂ) • (a - b + c - d)) *
      artin_galois_eq_lem_1714 τ ((1 / 2 : ℂ) • (x - y - z + w)) ((1 / 2 : ℂ) • (x' - y' - z' + w')) ((1 / 2 : ℂ) • (a - b - c + d))) =
    artin_galois_eq_lem_1714 τ x x' a * artin_galois_eq_lem_1714 τ y y' b * (artin_galois_eq_lem_1714 τ z z' c * artin_galois_eq_lem_1714 τ w w' d) := by
  simp only [artin_galois_eq_lem_1714, ← artin_galois_eq_lem_10166]
  congr 1
  simp only [dotProduct, mulVec_sub, mulVec_add, mulVec_smul, Finset.sum_div,
    ← Finset.sum_add_distrib, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem sum_eq_lem_856 (x y z w : MatrixLinearNs774 g) : ∃ κ : (Fin g → Fin 2) → (Fin g → Fin 2) → ℂ, ∀ τ ∈ absDef_314 g, ∀ x' y' z' w' : MatrixLinearNs774 g,
    2 ^ g * (normSumDef_14 τ x x' * normSumDef_14 τ y y' * normSumDef_14 τ z z' * normSumDef_14 τ w w') = ∑ α, ∑ β, κ α β *
      (normSumDef_14 τ ((1 / 2 : ℂ) • (x + y + z + w) + hb α) ((1 / 2 : ℂ) • (x' + y' + z' + w') + hb β) *
      normSumDef_14 τ ((1 / 2 : ℂ) • (x + y - z - w) + hb α) ((1 / 2 : ℂ) • (x' + y' - z' - w') + hb β) *
      normSumDef_14 τ ((1 / 2 : ℂ) • (x - y + z - w) + hb α) ((1 / 2 : ℂ) • (x' - y' + z' - w') + hb β) *
      normSumDef_14 τ ((1 / 2 : ℂ) • (x - y - z + w) + hb α) ((1 / 2 : ℂ) • (x' - y' - z' + w') + hb β)) := by
  refine ⟨fun α β => ex (hb β ⬝ᵥ (hb α + (1 / 2 : ℂ) • (x + y + z + w)) + hb β ⬝ᵥ (hb α + (1 / 2 : ℂ) • (x + y - z - w)) +
    hb β ⬝ᵥ (hb α + (1 / 2 : ℂ) • (x - y + z - w)) + hb β ⬝ᵥ (hb α + (1 / 2 : ℂ) • (x - y - z + w))),
    fun τ h x' y' z' w' => ?_⟩
  let φ : (Fin g → Fin 2) × ((Fin g → ℤ) × (Fin g → ℤ)) × (Fin g → ℤ) × (Fin g → ℤ) → _ := fun p =>
    ((p.2.1.1 - combinatoricsGraphDef_40 p.1, p.2.1.1 - p.2.2.1 - p.2.2.2), p.2.1.1 - p.2.1.2 - p.2.2.2, p.2.1.1 - p.2.1.2 - p.2.2.1)
  have hφ : φ.Bijective := by
    constructor
    · rintro ⟨α, ⟨a, b⟩, c, d⟩ ⟨α', ⟨a', b'⟩, c', d'⟩ h
      simp only [φ, Prod.mk.injEq, funext_iff, Pi.sub_apply, combinatoricsGraphDef_40, ← forall_and, Fin.ext_iff] at h ⊢
      intro i
      have := h i
      have := (α i).2
      have := (α' i).2
      omega
    · rintro ⟨⟨a, b⟩, c, d⟩
      have : ∀ i, ∃ (α : Fin 2) (p q r s : ℤ), (p - (α : ℕ) = a i ∧ p - r - s = b i) ∧ p - q - s = c i ∧ p - q - r = d i := by
        intro i
        obtain ⟨k, h | h⟩ := Int.even_or_odd' (a i + b i + c i + d i)
        · exact ⟨0, a i, k - c i - d i, k - b i - d i, k - b i - c i, by simp; omega⟩
        · exact ⟨1, a i + 1, k + 1 - c i - d i, k + 1 - b i - d i, k + 1 - b i - c i, by simp; omega⟩
      choose α p q r s h using this
      refine ⟨⟨α, ⟨p, q⟩, r, s⟩, ?_⟩
      simpa only [φ, Prod.mk.injEq, funext_iff, Pi.sub_apply, combinatoricsGraphDef_40, ← forall_and] using h
  have S := norm_eq_lem_472 h
  have L := (Equiv.ofBijective φ hφ).hasSum_iff.2 ((sum_mem_lem_1938 (S x x') (S y y') (S z z') (S w w')).mul_left (2 ^ g))
  refine (L.prod_fiberwise fun α => ?_).unique (hasSum_fintype _)
  clear L
  have S' : ∀ β A B, Summable fun k => ‖ex (hb β ⬝ᵥ submoduleDef_248 k - hb β ⬝ᵥ (hb α + A)) * artin_galois_eq_lem_1714 τ A B (submoduleDef_248 k - hb α)‖ := fun β A B => by
    simp only [← core_arithmetic_eq_lem_9984]
    exact S _ _
  have combinatoricsGraphDef_634 : ∀ β (a b c d : Fin g → ℤ) (p q r s A B C D : ℂ), ex (p + q + r + s) *
      (ex (hb β ⬝ᵥ submoduleDef_248 a - p) * A * (ex (hb β ⬝ᵥ submoduleDef_248 b - q) * B) * (ex (hb β ⬝ᵥ submoduleDef_248 c - r) * C * (ex (hb β ⬝ᵥ submoduleDef_248 d - s) * D))) =
      ex (hb β ⬝ᵥ submoduleDef_248 (a + b + c + d)) * (A * B * (C * D)) := by
    intro β a b c d p q r s A B C D
    rw [mul_mul_mul_comm _ A, mul_mul_mul_comm _ C, mul_mul_mul_comm _ (A * B), ← mul_assoc]
    simp only [← artin_galois_eq_lem_10166, map_add, dotProduct_add]
    congr 2
    ring
  simp only [normSumDef_14, core_arithmetic_eq_lem_9984 τ _ _ (hb α)]
  let ψ : ((Fin g → ℤ) × (Fin g → ℤ)) × (Fin g → ℤ) × (Fin g → ℤ) → _ := fun p =>
    ((p.1.1 + p.1.1 - p.1.2 - p.2.1 - p.2.2, p.1.2), p.2)
  have hψ : ψ.Injective := by
    rintro ⟨⟨a, b⟩, c, d⟩ ⟨⟨a', b'⟩, c', d'⟩ h
    simp only [ψ, Prod.mk.injEq, funext_iff, Pi.sub_apply, Pi.add_apply, ← forall_and] at h ⊢
    exact fun i => by have := h i; omega
  refine HasSum.congr_fun ((hψ.hasSum_iff fun ⟨⟨a, b⟩, c, d⟩ hk => ?_).2 (hasSum_sum fun β _ =>
    (sum_mem_lem_1938 (S' β _ _) (S' β _ _) (S' β _ _) (S' β _ _)).mul_left _)) fun ⟨⟨a, b⟩, c, d⟩ => ?_
  · obtain ⟨j, hj⟩ : ∃ j, Odd ((a + b + c + d) j) := by
      by_contra! H
      choose m hm using fun j => Int.not_odd_iff_even.1 (H j)
      exact hk ⟨((m, b), c, d), by simp [ψ, show m + m = a + b + c + d from (funext hm).symm]; abel⟩
    refine (Finset.sum_congr rfl fun β _ => combinatoricsGraphDef_634 β _ _ _ _ _ _ _ _ _ _ _ _).trans ?_
    rw [← Finset.sum_mul, combinatorics_graph_eq_zero_of_sum_lem _ hj, zero_mul]
  · refine Eq.trans ?_ (Finset.sum_congr rfl fun β _ => combinatoricsGraphDef_634 β _ _ _ _ _ _ _ _ _ _ _ _).symm
    rw [← Finset.sum_mul, Finset.sum_congr rfl fun β _ => (complex_analytic_exists_lem_2 (b := 0) (combinatoricsGraphDef_40 β ⬝ᵥ a) (by
      simp only [ψ, ← matrix_linear_eq_lem_13424, map_add, map_sub, dotProduct_add, dotProduct_sub, smul_dotProduct, smul_eq_mul]
      ring)).trans torus_fourier_ne_zero_lem]
    refine congrArg₂ _ (by simp) ((core_arithmetic_prop_lem_3632 τ _ _ _ _ _ _ _ _ _ _ _ _).symm.trans ?_)
    congr 3 <;> simp only [Equiv.ofBijective_apply, φ, ψ, hb, map_add, map_sub] <;> module

theorem core_arithmetic_exists_lem_392 (M : ℕ) (c : MatrixLinearNs1568 g M) : ∃ p, ∀ (v : complexAnalyticDef_90 g) (s : MatrixLinearNs774 g), sumDef_210 M c (complexAnalyticDef_58 s) v = ex p *
    normSumDef_14 (sym v) (fun j => ((c (.inr j) : ℕ) : ℂ) / M) fun j => ((c (.inl j) : ℕ) : ℂ) / M + s j / (2 * Real.pi * I) := by
  refine ⟨_, fun v s => congrArg _ (tsum_congr fun n => ?_)⟩
  have e : (fun j => ((-((c (.inr j) : ℕ) : ℝ) / M : ℝ) : ℂ) + (1 : ℕ) * n j) = submoduleDef_248 n - fun j => ((c (.inr j) : ℕ) : ℂ) / M := by
    funext j; simp only [complex_analytic_eq_lem_268, Pi.sub_apply]; push_cast; ring
  simp only [e, artin_galois_eq_lem_1714, complexAnalyticDef_58, ex, ← exp_add]
  congr 1
  generalize _ ⬝ᵥ sym v *ᵥ _ = q
  generalize submoduleDef_248 n - _ = u
  have := two_pi_I_ne_zero
  simp only [dotProduct, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  push_cast
  rw [add_comm, add_assoc]
  congr 2
  exact Finset.sum_congr rfl fun j _ => by rw [mul_left_comm, mul_div_cancel₀ _ this]
theorem core_arithmetic_exists_lem_472 {M : ℕ} (hM : 0 < M) (e : artinGaloisDef_1040 g → ℤ) : ∃ (d : MatrixLinearNs1568 g M) (z : ℂ), ∀ (v : complexAnalyticDef_90 g) (s A B : MatrixLinearNs774 g),
    (∀ j, A j = e (.inr j) / M) → (∀ j, B j = e (.inl j) / M + s j / (2 * Real.pi * I)) →
    normSumDef_14 (sym v) A B = z * sumDef_210 M d (complexAnalyticDef_58 s) v := by
  have M0 : (0 : ℤ) < M := by exact_mod_cast hM
  let d : MatrixLinearNs1568 g M := fun i => ⟨(e i % M).toNat, by have := Int.emod_lt_of_pos (e i) M0; omega⟩
  have hd : ∀ i, (e i : ℂ) / M = ((d i : ℕ) : ℂ) / M + (e i / M : ℤ) := fun i => by
    have h : e i = (d i : ℕ) + M * (e i / M) := by
      rw [show ((d i : ℕ) : ℤ) = e i % M from Int.toNat_of_nonneg (Int.emod_nonneg _ M0.ne'), Int.emod_add_mul_ediv]
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    conv_lhs => rw [h]
    push_cast; field_simp
  obtain ⟨p, hp⟩ := core_arithmetic_exists_lem_392 M d
  refine ⟨d, ex (-(submoduleDef_248 (fun j => e (.inl j) / M) ⬝ᵥ fun j => ((d (.inr j) : ℕ) : ℂ) / M) - p), fun v s A B hA hB => ?_⟩
  rw [hp, ← mul_assoc, ← artin_galois_eq_lem_10166, sub_add_cancel,
    show A = (fun j => ((d (.inr j) : ℕ) : ℂ) / M) + submoduleDef_248 fun j => e (.inr j) / M from funext fun j => (hA j).trans (hd _),
    show B = (fun j => ((d (.inl j) : ℕ) : ℂ) / M + s j / (2 * Real.pi * I)) + submoduleDef_248 fun j => e (.inl j) / M from
      funext fun j => (hB j).trans (by rw [hd, add_right_comm]; rfl), normSumDef_14, normSumDef_14, ← tsum_mul_left,
    ← (Equiv.addRight fun j => e (.inr j) / M).tsum_eq]
  refine tsum_congr fun k => ?_
  rw [core_arithmetic_eq_lem_9984, Equiv.coe_addRight, map_add, add_sub_cancel_right]
  congr 1
  refine complex_analytic_exists_lem_2 ((fun j => e (.inl j) / M) ⬝ᵥ k) ?_
  rw [← matrix_linear_eq_lem_13424, dotProduct_add, dotProduct_add]; ring

theorem core_arithmetic_ne_zero_lem_612 : IsSumExistsPred62 := by
  rintro g _ c hM ⟨Λ, rfl⟩ hc
  choose h hh using hc
  have h_eq_hyp_7516 : (Λ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have e0 : ∀ i, ((c 0 i : ℕ) : ℂ) = 2 * h i - (c 1 i : ℕ) - (c 2 i : ℕ) - (c 3 i : ℕ) := fun i => by
    have := hh i
    rw [Fin.sum_univ_four] at this
    have : ((c 0 i : ℕ) : ℂ) + (c 1 i : ℕ) + (c 2 i : ℕ) + (c 3 i : ℕ) = 2 * h i := by exact_mod_cast this
    linear_combination this
  choose p hp using core_arithmetic_exists_lem_392 (g := g) (2 * Λ)
  choose d z hd using core_arithmetic_exists_lem_472 (g := g) hM
  obtain ⟨κ, hκ⟩ := sum_eq_lem_856 (fun j => ((c 0 (.inr j) : ℕ) : ℂ) / (2 * Λ : ℕ)) (fun j => ((c 1 (.inr j) : ℕ) : ℂ) / (2 * Λ : ℕ))
    (fun j => ((c 2 (.inr j) : ℕ) : ℂ) / (2 * Λ : ℕ)) fun j => ((c 3 (.inr j) : ℕ) : ℂ) / (2 * Λ : ℕ)
  let e : (Fin g → Fin 2) × (Fin g → Fin 2) → Fin 4 → artinGaloisDef_1040 g → ℤ := fun q r i => h i + Λ * Sum.elim (combinatoricsGraphDef_40 q.2) (combinatoricsGraphDef_40 q.1) i -
    ![0, (c 2 i : ℕ) + (c 3 i : ℕ), (c 1 i : ℕ) + (c 3 i : ℕ), (c 1 i : ℕ) + (c 2 i : ℕ)] r
  obtain ⟨Z, -, IsConvexMeasureExistsPred82⟩ := sum_eq_lem_34 (fun q r => d (e q r)) fun q => ex (p (c 0)) * ex (p (c 1)) * ex (p (c 2)) * ex (p (c 3)) /
    2 ^ g * (κ q.1 q.2 * (z (e q 0) * z (e q 1) * z (e q 2) * z (e q 3)))
  refine ⟨Z, fun v core_arithmetic_eq_lem_15176 s t => ?_⟩
  rw [IsConvexMeasureExistsPred82, show (1 : MatrixLinearNs774 g → ℂ) = complexAnalyticDef_58 0 from funext fun u => by simp [complexAnalyticDef_58], hp (c 0), hp (c 1), hp (c 2), hp (c 3),
    mul_mul_mul_comm (ex _), mul_mul_mul_comm (ex _ * ex _), mul_mul_mul_comm (ex _ * ex _ * ex _),
    ← div_mul_cancel₀ (ex _ * ex _ * ex _ * ex _) (pow_ne_zero g two_ne_zero), mul_assoc _ (2 ^ g), hκ _ core_arithmetic_eq_lem_15176,
    ← Fintype.sum_prod_type', Finset.mul_sum, div_mul_cancel₀ _ (pow_ne_zero g two_ne_zero)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hd (e q 0) v ((1 / 2 : ℂ) • (s + t)), hd (e q 1) v ((1 / 2 : ℂ) • (s + t)), hd (e q 2) v ((1 / 2 : ℂ) • (s - t)),
    hd (e q 3) v ((1 / 2 : ℂ) • (s - t))]
  · ring
  all_goals
    intro j
    simp only [e, hb, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, complex_analytic_eq_lem_268, e0, Sum.elim_inl,
      Sum.elim_inr, cons_val_zero, cons_val_one, cons_val]
    generalize 2 * (Real.pi : ℂ) * I = ω
    push_cast
    try simp only [div_eq_mul_inv _ ω]
    generalize ω⁻¹ = ω'
    field_simp
    ring

end CoreArithmeticNs1418.P
