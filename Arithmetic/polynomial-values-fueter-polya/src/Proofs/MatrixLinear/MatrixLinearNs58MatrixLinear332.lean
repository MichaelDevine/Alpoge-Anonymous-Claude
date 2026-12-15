module
public import Proofs.MatrixLinear.MatrixLinearNs2264AbsSumExists

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs2264.MatrixLinearNs58

variable {K : Type} [Field K] [CharZero K] {r : ℕ}

theorem matrix_linear_prop_lem_332 (v : Fin r → Derivation ℚ K K) {m : ℕ} (b : Fin r) (a : Fin m → Fin r) (y : K) :
    abs_sum_exists_of_deg_lem (v ∘ Fin.cons b a) y = v b (abs_sum_exists_of_deg_lem (v ∘ a) y) := by
  simp [abs_sum_exists_of_deg_lem, List.ofFn_succ]

theorem matrix_linear_lt_lem_74 (v : Fin r → Derivation ℚ K K) (a : Fin 0 → Fin r) (y : K) : abs_sum_exists_of_deg_lem (v ∘ a) y = y := by
  simp [abs_sum_exists_of_deg_lem]

variable {τ : Type} [Fintype τ]

def matrixLinearDef_770 (v : Fin r → Derivation ℚ K K) (x : τ → K) (p : Σ m, Fin m → Fin r) : τ → K :=
  fun l => abs_sum_exists_of_deg_lem (v ∘ p.2) (x l)

def IsPolynomialRingsEqZeroPred8 (v : Fin r → Derivation ℚ K K) (x : τ → K) (c : τ → K) : Prop :=
  ∀ (m : ℕ) (a : Fin m → Fin r), ∑ l, c l * abs_sum_exists_of_deg_lem (v ∘ a) (x l) = 0

theorem matrix_linear_prop_lem_588 {v : Fin r → Derivation ℚ K K} {x c : τ → K} (hc : IsPolynomialRingsEqZeroPred8 v x c) (k : K) :
    IsPolynomialRingsEqZeroPred8 v x (k • c) := by
  intro m a
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hc m a, mul_zero]

theorem matrix_linear_eq_lem_2660 {v : Fin r → Derivation ℚ K K} {x c : τ → K} (hc : IsPolynomialRingsEqZeroPred8 v x c)
    (b : Fin r) : IsPolynomialRingsEqZeroPred8 v x fun l => v b (c l) := by
  intro m a
  have h0 := congrArg (v b) (hc m a)
  have h1 := hc (m + 1) (Fin.cons b a)
  simp only [matrix_linear_prop_lem_332] at h1
  rw [map_sum, map_zero] at h0
  simp only [Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib] at h0
  rw [h1, zero_add] at h0
  rw [← h0]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

open Classical in
theorem card_ne_zero_lem_4 {v : Fin r → Derivation ℚ K K} {x : τ → K}
    (hx : IsSumEqZeroPred26 v x) :
    ∀ (n : ℕ) (c : τ → K), (Finset.univ.filter fun l => c l ≠ 0).card = n → IsPolynomialRingsEqZeroPred8 v x c → c = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro c hn hc
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨l₀, hl₀⟩ : ∃ l, c l ≠ 0 := Function.ne_iff.mp coeff_ne_zero_of_val_lem
  have hdl : ((c l₀)⁻¹ • c) l₀ = 1 := by simp [hl₀]
  have hda : IsPolynomialRingsEqZeroPred8 v x ((c l₀)⁻¹ • c) := matrix_linear_prop_lem_588 hc _
  have hconst : ∀ l b, v b (((c l₀)⁻¹ • c) l) = 0 := by
    intro l b
    have hlt : (Finset.univ.filter fun l => v b (((c l₀)⁻¹ • c) l) ≠ 0).card < n := by
      rw [← hn]
      apply Finset.card_lt_card
      refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨l₀, ?_, ?_⟩
      · intro l hl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
        intro h
        apply hl
        simp [h]
      · simp [hl₀]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
        rw [hdl]
        exact Derivation.map_one_eq_zero _
    exact congrFun (ih _ hlt (fun l => v b (((c l₀)⁻¹ • c) l)) rfl (matrix_linear_eq_lem_2660 hda b)) l
  have hsum : ∑ l, ((c l₀)⁻¹ • c) l * x l = 0 := by
    simpa [matrix_linear_lt_lem_74] using hda 0 Fin.elim0
  have h0 := congrFun (hx _ hconst hsum) l₀
  rw [hdl] at h0
  exact one_ne_zero h0

theorem submodule_eq_lem_200 {v : Fin r → Derivation ℚ K K} {x : τ → K}
    (hx : IsSumEqZeroPred26 v x) : Submodule.span K (Set.range (matrixLinearDef_770 v x)) = ⊤ := by
  classical
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr coeff_ne_zero_of_val_lem)
  have hfc : ∀ y : τ → K, f y = ∑ l, (f fun j => if l = j then 1 else 0) * y l := by
    intro y
    rw [LinearMap.pi_apply_eq_sum_univ f y]
    exact Finset.sum_congr rfl fun l _ => by rw [smul_eq_mul, mul_comm]
  have hc : IsPolynomialRingsEqZeroPred8 v x fun l => f fun j => if l = j then 1 else 0 := by
    intro m a
    have h := hle (Submodule.subset_span ⟨⟨m, a⟩, rfl⟩)
    rw [LinearMap.mem_ker, hfc] at h
    simpa [matrixLinearDef_770] using h
  have h0 := card_ne_zero_lem_4 hx _ _ rfl hc
  have h_deriv_hyp_28 : ∀ l, (f fun j => if l = j then 1 else 0) = 0 := fun l => congrFun h0 l
  exact hf (LinearMap.ext fun y => by rw [hfc y]; simp [h_deriv_hyp_28])

end Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs2264.MatrixLinearNs58

namespace Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs2264

open MatrixLinearNs58 in
theorem detMatrixDef : MatrixLinearNs58 := by
  intro K _ _ r τ _ _ v x hx
  obtain ⟨s, hs, h_mem_hyp_2074, hli⟩ := exists_linearIndependent K (Set.range (matrixLinearDef_770 v x))
  have htop : ⊤ ≤ Submodule.span K (Set.range ((↑) : s → τ → K)) := by
    rw [Subtype.range_coe, h_mem_hyp_2074, submodule_eq_lem_200 hx]
  let e : τ ≃ s := (Pi.basisFun K τ).indexEquiv (Module.Basis.mk hli htop)
  have hmem : ∀ b, ∃ p, matrixLinearDef_770 v x p = (e b : τ → K) := fun b => hs (e b).2
  choose p hp using hmem
  refine ⟨fun b => (p b).1, fun b => (p b).2, ?_⟩
  have hM : (Matrix.of fun b l => abs_sum_exists_of_deg_lem (v ∘ (p b).2) (x l)) = Matrix.of fun b => (e b : τ → K) := by
    ext b l
    exact congrFun (hp b) l
  rw [hM, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_rows_iff_isUnit]
  exact hli.comp e e.injective

end Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs2264
