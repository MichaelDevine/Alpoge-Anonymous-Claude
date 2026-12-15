import Proofs.CoreArithmetic.TTensorLiouville2

set_option autoImplicit false
namespace PureShimura.MatrixLinearNs1342.T
open Matrix Finset PureShimura.LT.R
attribute [-simp] zsmul_eq_mul
variable {n : ℕ}

def lam (n : ℕ) (i : Fin 2) : Fin (n + 1 + 3) → ℤ := fun k => if i.1 = 1 ∧ n % 2 = 0 ∧ k.1 = n + 3 then -1 else 1
def IsAbsExistsPred342 (n : ℕ) (i : Fin 2) : Fin (n + 1 + 3) := ⟨if i.1 = 1 ∧ n % 2 = 0 then n + 2 else n + 3, by split_ifs <;> omega⟩
def matrix_linear_eq_lem_8260 (n : ℕ) (i : Fin 2) (a : Fin (n + 3)) : Fin (n + 1 + 3) :=
  ⟨if i.1 = 1 ∧ n % 2 = 0 ∧ a.1 = n + 2 then n + 3 else a, by split_ifs <;> omega⟩
abbrev CoreArithmeticNs2922 (k : Fin (n + 1 + 3)) : Prop := 1 ≤ k.1 ∧ k.1 ≤ (n + 3) / 2 * 2
def core_arithmetic_eq_lem_246 (k : Fin (n + 1 + 3)) : Fin (n + 1 + 3) := ⟨if CoreArithmeticNs2922 k then (n + 3) / 2 * 2 + 1 - k else k, by unfold CoreArithmeticNs2922; split_ifs <;> omega⟩
def coreArithmeticDef_62 (n : ℕ) (s : ℤ) : Fin (n + 1 + 3) → ℤ := fun k => if k.1 = 0 then s else if k.1 % 2 = 1 then 1 else -1
def CoreArithmeticNs3162 (y : IsMvpolyPolyEqPred104 (n + 1 + 3)) (ξ : Fin (n + 1 + 3) → ℤ) : Prop :=
  CoreArithmeticNs3762 (n + 1) *ᵥ ξ = (2 : ℤ) • y ∧ (ξ = 0 ∨ ξ = Pi.single 0 2 ∨ ξ = coreArithmeticDef_62 n 1 ∨ ξ = coreArithmeticDef_62 n (-1))
theorem matrix_linear_eq_lem_6072 (ξ : Fin (n + 1 + 3) → ℤ) (a : Fin (n + 1 + 3)) : (CoreArithmeticNs3762 (n + 1) *ᵥ ξ) a =
    ξ ⟨min a (n + 2), by omega⟩ + (if a.1 = n + 3 then 1 else -1) * ξ ⟨min (a + 1) (n + 3), by omega⟩ := by
  change (_ + _) ⬝ᵥ ξ = _
  rw [add_dotProduct, single_dotProduct, single_dotProduct, one_mul]
theorem matrix_abs_iff_lem_14 (k : Fin (n + 1 + 3)) : core_arithmetic_eq_lem_246 (core_arithmetic_eq_lem_246 k) = k ∧ (CoreArithmeticNs2922 (core_arithmetic_eq_lem_246 k) ↔ CoreArithmeticNs2922 k) ∧ (CoreArithmeticNs2922 k → core_arithmetic_eq_lem_246 k ≠ k) := by
  simp only [core_arithmetic_eq_lem_246, CoreArithmeticNs2922, Fin.ext_iff, ne_eq]
  split_ifs <;> omega
theorem matrix_abs_exists_lem_14 (h : ComplexAnalyticNs18 (CartanMatrix.D (n + 1 + 3))) (x : IsMvpolyPolyEqPred104 (n + 1 + 3)) : ∃ y ∈ {y | ∃ ξ, CoreArithmeticNs3162 y ξ}, ConvexMeasureGenNs (CartanMatrix.D (n + 1 + 3)) x y := by
  obtain ⟨e, polynomial_rings_ne_zero_of_matrix_abs_lem⟩ := matrix_exists_lem_14 (n + 1)
  rw [e] at h ⊢
  obtain ⟨P, p1, -⟩ := artin_galois_lt_lem_314 (O := fun _ _ => False) (fun _ _ _ a => a.elim) ⟨h.two, h.pos, .rfl⟩ 0 polynomial_rings_ne_zero_of_matrix_abs_lem
  have k : ∀ ξ η : Fin (n + 1 + 3) → ℤ, P *ᵥ x = ξ + (2 : ℤ) • η → Even (∑ i, η i) → (ξ = 0 ∨ ξ = Pi.single 0 2 ∨ ξ = coreArithmeticDef_62 n 1 ∨ ξ = coreArithmeticDef_62 n (-1)) →
      ∃ y ∈ {y | ∃ ξ, CoreArithmeticNs3162 y ξ}, ConvexMeasureGenNs (CoreArithmeticNs3762 (n + 1) * (CoreArithmeticNs3762 (n + 1))ᵀ) x y := fun ξ η a ⟨c, b⟩ d => by
    obtain ⟨v, q⟩ : η ∈ LinearMap.range (CoreArithmeticNs3762 (n + 1)).vecMulLinear := by
      convert (LinearMap.range (CoreArithmeticNs3762 (n + 1)).vecMulLinear).add_mem (sum_mem fun i (_ : i ∈ univ) =>
        Submodule.smul_mem _ (η i) (polynomial_rings_ne_zero_of_matrix_abs_lem i 0).2) (Submodule.smul_mem _ c (polynomial_rings_ne_zero_of_matrix_abs_lem 0 0).1)
      simp only [smul_sub, sum_sub_distrib, ← sum_smul, b, ← pi_eq_sum_univ' η]
      module
    exact ⟨x - CoreArithmeticNs3762 (n + 1) *ᵥ η, ⟨ξ, by rw [smul_sub, ← p1, a, mulVec_add, mulVec_smul, add_sub_cancel_right], d⟩, v, by
      rw [sub_sub_cancel, ← mulVec_mulVec, mulVec_transpose, ← q]; rfl⟩
  have linear_recurrence_eq_lem_500 : ∀ ξ val_fld_48 : Fin (n + 1 + 3) → ℤ, val_fld_48 = ξ + Pi.single 0 2 → (∀ i, ξ i % 2 = (P *ᵥ x) 0 % 2) → _ → _ → _ := fun ξ val_fld_48 a b c d => by
    have q : P *ᵥ x = ξ + (2 : ℤ) • fun i => ((P *ᵥ x) i - ξ i) / 2 := funext fun i => by
      obtain ⟨v, q⟩ := (polynomial_rings_ne_zero_of_matrix_abs_lem i 0).2
      have := dotProduct_mulVec v (CoreArithmeticNs3762 (n + 1)) (P *ᵥ x)
      have := b i
      simp only [p1, q, sub_dotProduct, single_dotProduct, dotProduct_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
      omega
    generalize (fun i => ((P *ᵥ x) i - ξ i) / 2) = η at q
    exact (Int.even_or_odd _).elim (k ξ η q · c) fun o => k val_fld_48 (η - Pi.single 0 1) (by
      rw [q, a, smul_sub, ← Pi.single_smul]; simp) (by simpa [sum_sub_distrib] using o.sub_odd odd_one) d
  rcases Int.emod_two_eq_zero_or_one ((P *ᵥ x) 0) with q | q
  · exact linear_recurrence_eq_lem_500 0 _ (zero_add _).symm (fun _ => q.symm) (.inl rfl) (.inr (.inl rfl))
  exact linear_recurrence_eq_lem_500 (coreArithmeticDef_62 n (-1)) (coreArithmeticDef_62 n 1) (funext fun i => by by_cases q : i = 0 <;> simp [coreArithmeticDef_62, q]) (fun i => by
    unfold coreArithmeticDef_62; split_ifs <;> omega) (.inr (.inr (.inr rfl))) (.inr (.inr (.inl rfl)))
theorem sum_eq_lem_26 : ∀ i, (CartanMatrix.D (n + 1 + 3)).submatrix (matrix_linear_eq_lem_8260 n i) (matrix_linear_eq_lem_8260 n i) = CartanMatrix.A (n + 3) := fun i => Matrix.ext fun a b => by
  simp only [CartanMatrix.D, CartanMatrix.A, matrix_linear_eq_lem_8260, submatrix_apply, of_apply, Fin.ext_iff]
  split_ifs <;> omega
theorem coreArithmeticDef_14 : ∀ i, univ.image (matrix_linear_eq_lem_8260 n i) = univ.erase (IsAbsExistsPred342 n i) := fun i => Finset.ext fun k => by
  simp only [mem_image, mem_erase, mem_univ, true_and, and_true, matrix_linear_eq_lem_8260, IsAbsExistsPred342, ne_eq, Fin.ext_iff]
  exact ⟨fun ⟨a, q⟩ => by split_ifs at * <;> omega, fun q => ⟨⟨min k (n + 2), by omega⟩, by dsimp only; split_ifs at * <;> omega⟩⟩
theorem matrix_abs_iff_lem_2 : ∀ i j, i ≠ j → CartanMatrix.D (n + 1 + 3) i j ≠ 0 → (i ∈ ({i | min i.1 (n + 2) % 2 = 0} : Finset (Fin (n + 1 + 3))) ↔
    j ∉ ({i | min i.1 (n + 2) % 2 = 0} : Finset (Fin (n + 1 + 3)))) := fun i j d q => by
  simp only [CartanMatrix.D, of_apply, d, if_false, mem_filter, mem_univ, true_and] at q ⊢
  split_ifs at q <;> omega
theorem sum_eq_zero_lem_190 (y : Fin (n + 1 + 3) → ℤ) : ∀ i, y ⬝ᵥ lam n i = ∑ k, (if CoreArithmeticNs2922 k then y k else 0) + y ⬝ᵥ Pi.single 0 1 +
    y ⬝ᵥ Pi.single (Fin.last _) (if n % 2 = 0 then 1 - 2 * (i.1 : ℤ) else 0) := fun i => by
  simp only [dotProduct, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  have := i.2
  simp only [lam, CoreArithmeticNs2922, Pi.single_apply, Fin.ext_iff, Fin.val_zero, Fin.val_last]
  generalize i.1 = i at *
  interval_cases i <;> split_ifs <;> first | omega | (exfalso; tauto)
theorem matrix_linear_eq_lem_8196 {k k' : Fin (n + 1 + 3)} {ε ε' : ℤ} (a : ¬ CoreArithmeticNs2922 k) (a' : ¬ CoreArithmeticNs2922 k') (p : ε = 1 ∨ ε = -1) (p' : ε' = 1 ∨ ε' = -1)
    (c : ∀ i, (ε * lam n i k + ε' * lam n i k') % 4 = 2) : k = k' ∧ ε = ε' := by
  have := c 0; have := c 1
  simp only [lam, CoreArithmeticNs2922, Fin.ext_iff, Fin.val_zero, Fin.val_one, zero_ne_one, false_and, if_false, true_and] at *
  split_ifs at this <;> omega
set_option maxHeartbeats 400000 in
theorem TensorLiouvilleStruct {𝓝 : Set (IsMvpolyPolyEqPred104 (n + 1 + 3))} (h : ComplexAnalyticNs18 (CartanMatrix.D (n + 1 + 3))) (l : 𝓝 ⊆ {y | ∃ ξ, CoreArithmeticNs3162 y ξ})
    (z : ∀ i, ∃ y ∈ 𝓝, y ≠ 0 ∧ (n ≠ 0 ∨ ∃ ξ, CoreArithmeticNs3162 y ξ ∧ lam n i ⬝ᵥ ξ = 0)) : AbelianHeightsNs136 (CartanMatrix.D (n + 1 + 3)) 𝓝 := by
  obtain ⟨e, polynomial_rings_ne_zero_of_matrix_abs_lem⟩ := matrix_exists_lem_14 (n + 1)
  have g1 := sum_eq_lem_26 (n := n)
  have g2 := coreArithmeticDef_14 (n := n)
  have col := matrix_abs_iff_lem_2 (n := n)
  have coreArithmeticDef_2204 := fun i => g2 i ▸ log_card_sum_le_lem (g1 i) (by omega)
  rw [show CartanMatrix.D (n + 1 + 3) = _ from e] at h g1 coreArithmeticDef_2204 col ⊢
  obtain ⟨P, -, p2, -⟩ := artin_galois_lt_lem_314 (O := fun _ _ => False) (fun _ _ _ a => a.elim) ⟨h.two, h.pos, .rfl⟩ 0 polynomial_rings_ne_zero_of_matrix_abs_lem
  have mk : ∀ a k ε, (CoreArithmeticNs3762 (n + 1) *ᵥ Pi.single k ε) a = (if min a.1 (n + 2) = k then ε else 0) +
      (if a.1 = n + 3 then 1 else -1) * if min (a.1 + 1) (n + 3) = k then ε else 0 := fun a k ε => by
    simp only [matrix_linear_eq_lem_6072, Pi.single_apply, Fin.ext_iff]
  obtain ⟨s, s1, s2⟩ := h.suppCoeffDef (o := 0) col (fun q => by simpa [q] using mk 0 0 1) fun m k ε a _ => or_iff_not_imp_left.2 fun q =>
    ⟨⟨if ε = 1 then k - 1 else k, by split_ifs <;> omega⟩, (dotProduct_single _ _ _).symm.trans ((mk _ k ε).trans (by
      simp only [Fin.ext_iff, Fin.val_zero] at q ⊢
      split_ifs <;> omega))⟩
  have l1 : ∀ i k, lam n i k = 1 ∨ lam n i k = -1 := fun i k => by unfold lam; split_ifs <;> simp
  have sqrtNormIntegralDef : ∀ i k, |lam n i k| ≤ 1 := fun i k => by rcases l1 i k with q | q <;> simp [q]
  have core_arithmetic_le_lem_1308 : ∀ i, CoreArithmeticNs3762 (n + 1) *ᵥ lam n i = Pi.single (IsAbsExistsPred342 n i) 2 := fun i => funext fun a => by
    simp only [matrix_linear_eq_lem_6072, lam, IsAbsExistsPred342, Pi.single_apply, Fin.ext_iff]
    split_ifs <;> omega
  have core_arithmetic_le_lem_2090 : ∀ i v, (v ᵥ* CoreArithmeticNs3762 (n + 1)) ⬝ᵥ lam n i = IsPolynomialRingsIffPred48 (univ.erase (IsAbsExistsPred342 n i)) v * 2 := fun i v => by
    rw [← dotProduct_mulVec, core_arithmetic_le_lem_1308, dotProduct_single, matrix_le_lem_90 (mem_univ _) (by simp)]
  have core_arithmetic_le_lem_6338 : ∀ i m k ε, Pi.single 0 1 - m ᵥ* CoreArithmeticNs3762 (n + 1) = Pi.single k ε → 1 - IsPolynomialRingsIffPred48 (univ.erase (IsAbsExistsPred342 n i)) m * 2 = ε * lam n i k :=
    fun i m k ε a => by simpa [core_arithmetic_le_lem_2090, lam] using congrArg (· ⬝ᵥ lam n i) a
  have core_arithmetic_le_lem_4034 : ∀ i m, m ∈ s ∧ Even (IsPolynomialRingsIffPred48 (univ.erase (IsAbsExistsPred342 n i)) m + 0) ↔ ∃ k, Pi.single 0 1 - m ᵥ* CoreArithmeticNs3762 (n + 1) = Pi.single k (lam n i k) :=
    fun i m => ⟨fun ⟨a, b⟩ => ((s2 m).1 a).imp fun k ⟨ε, a, c⟩ => c.trans (congrArg _ (by
      have := core_arithmetic_le_lem_6338 i m k ε c; have := l1 i k
      rw [Int.even_iff] at b
      rcases a with rfl | rfl <;> omega)), fun ⟨k, a⟩ => ⟨(s2 m).2 ⟨k, _, l1 i k, a⟩, by
      have := core_arithmetic_le_lem_6338 i m k _ a
      rw [mul_self_eq_one_iff.2 (l1 i k)] at this
      exact ⟨0, by omega⟩⟩⟩
  have core_arithmetic_le_lem_1406 : ∀ i (u u' : IsMvpolyPolyEqPred104 (n + 1 + 3)), (∀ j ∈ univ.erase (IsAbsExistsPred342 n i), ((CoreArithmeticNs3762 (n + 1) * (CoreArithmeticNs3762 (n + 1))ᵀ) *ᵥ u) j = (_ *ᵥ u') j) →
      ∃ c : ℤ, u ᵥ* CoreArithmeticNs3762 (n + 1) - u' ᵥ* CoreArithmeticNs3762 (n + 1) = c • lam n i ∧ (u ᵥ* CoreArithmeticNs3762 (n + 1) - u' ᵥ* CoreArithmeticNs3762 (n + 1)) ⬝ᵥ lam n i = c * (n + 4) :=
    fun i u u' a => by
    obtain ⟨c, q⟩ := h.core_arithmetic_eq_lem_3978 (b := lam n i ᵥ* P) (t := 4) (by simp) (fun k _ => by
      rw [← mulVec_mulVec, mulVec_transpose, p2, mulVec_smul, core_arithmetic_le_lem_1308, ← Pi.single_smul]; rfl) (by simp) (by simp) a
    replace q := congrArg (· ᵥ* CoreArithmeticNs3762 (n + 1)) q
    simp only [smul_vecMul, p2, sub_vecMul] at q
    generalize u ᵥ* CoreArithmeticNs3762 (n + 1) - u' ᵥ* CoreArithmeticNs3762 (n + 1) = w at q
    obtain rfl : w = (c / 2) • lam n i := funext fun k => by
      have : 4 * w k = c * (2 * lam n i k) := congrFun q k
      change _ = c / 2 * lam n i k
      rcases l1 i k with q | q <;> rw [q] at this ⊢ <;> omega
    exact ⟨_, rfl, by rw [smul_dotProduct, dotProduct, sum_congr rfl fun k _ => mul_self_eq_one_iff.2 (l1 i k)]; simp; omega⟩
  have h_dvd_hyp_108 : ∀ i, ∀ m ∈ s, ∀ m' ∈ s, (∀ j ∈ univ.erase (IsAbsExistsPred342 n i), wt (CoreArithmeticNs3762 (n + 1) * (CoreArithmeticNs3762 (n + 1))ᵀ) (CoreArithmeticNs3762 (n + 1) *ᵥ Pi.single 0 1) m j =
      wt _ _ m' j) → m = m' := fun i m a m' a' q => by
    obtain ⟨c, c1, c2⟩ := core_arithmetic_le_lem_1406 i m m' fun j k => by
      rw [← h.sym, mulVec_transpose, mulVec_transpose]; exact sub_right_injective (q j k)
    obtain ⟨k, ε, b, d⟩ := (s2 m).1 a
    obtain ⟨k', ε', b', d'⟩ := (s2 m').1 a'
    have := core_arithmetic_le_lem_6338 i _ _ _ d; have := core_arithmetic_le_lem_6338 i _ _ _ d'; have := l1 i k; have := l1 i k'
    rw [sub_dotProduct, core_arithmetic_le_lem_2090, core_arithmetic_le_lem_2090] at c2
    have : -2 ≤ c * (n + 4) ∧ c * (n + 4) ≤ 2 := by rcases b with rfl | rfl <;> rcases b' with rfl | rfl <;> omega
    obtain rfl : c = 0 := by nlinarith [Nat.cast_nonneg (α := ℤ) n]
    exact h.inj (y := 0) (congrArg _ (sub_eq_zero.1 (c1.trans (zero_smul _ _))))
  have r1 : ∀ {y ξ}, CoreArithmeticNs3162 y ξ → ∀ v, (v ᵥ* CoreArithmeticNs3762 (n + 1)) ⬝ᵥ ξ = 2 * v ⬝ᵥ y := fun a v => by
    rw [← dotProduct_mulVec, a.1, dotProduct_smul, smul_eq_mul]
  have r2 : ∀ u : Fin (n + 1 + 3) → ℤ, u ⬝ᵥ u = 2 → ∀ k, -1 ≤ u k ∧ u k ≤ 1 := fun u a k => by
    have := (single_le_sum (f := fun k => u k * u k) (fun _ _ => mul_self_nonneg _) (mem_univ k)).trans_eq a
    constructor <;> nlinarith
  have abelianHeightsDef_526 : ∀ i (k : Fin (n + 1 + 3)), k.1 ≤ 1 → k ∈ univ.erase (IsAbsExistsPred342 n i) := fun i k a => mem_erase.2 ⟨fun q => by
    have := congrArg Fin.val q
    simp only [IsAbsExistsPred342] at this
    split_ifs at this <;> omega, mem_univ _⟩
  have matrix_linear_le_lem_238 : ∀ i, ∀ y ∈ 𝓝, y ≠ 0 → ∃ j ∈ univ.erase (IsAbsExistsPred342 n i), y j ≠ 0 := fun i y a d => by
    obtain ⟨ξ, b, c⟩ := l a
    by_contra! q
    have p := (matrix_linear_eq_lem_6072 ξ 0).symm.trans (congrFun b 0)
    have p' := (matrix_linear_eq_lem_6072 ξ 1).symm.trans (congrFun b 1)
    rw [Pi.smul_apply, q _ (abelianHeightsDef_526 i _ (by simp))] at p p'
    rcases c with rfl | rfl | rfl | rfl
    · exact d (by simpa using b.symm)
    all_goals simp [coreArithmeticDef_62, Pi.single_apply, Fin.ext_iff] at p p'
  choose V v using fun k => (polynomial_rings_ne_zero_of_matrix_abs_lem k (core_arithmetic_eq_lem_246 k)).1
  have v1 : ∀ k u, V k ⬝ᵥ CoreArithmeticNs3762 (n + 1) *ᵥ u = u k + u (core_arithmetic_eq_lem_246 k) := fun k u => by simp [dotProduct_mulVec, v]
  have v2 : ∀ k u, u ⬝ᵥ (CoreArithmeticNs3762 (n + 1) * (CoreArithmeticNs3762 (n + 1))ᵀ) *ᵥ V k = (u ᵥ* CoreArithmeticNs3762 (n + 1)) k + (u ᵥ* CoreArithmeticNs3762 (n + 1)) (core_arithmetic_eq_lem_246 k) := fun k u => by
    rw [h.supp_coeff_eq_lem_16, ← mulVec_mulVec, mulVec_transpose, v1]
  choose W w using fun i k => show ∃ m, Pi.single 0 1 - m ᵥ* CoreArithmeticNs3762 (n + 1) = Pi.single k (lam n i k) from (l1 i k).elim
    (fun q => (polynomial_rings_ne_zero_of_matrix_abs_lem 0 k).2.imp fun m a => by simp [a, q]) fun q => (polynomial_rings_ne_zero_of_matrix_abs_lem 0 k).1.imp fun m a => by simp [a, q, Pi.single_neg]
  have cd : ∀ i, #(univ : Finset (Fin (n + 1 + 3))) = #{m ∈ s | Even (IsPolynomialRingsIffPred48 (univ.erase (IsAbsExistsPred342 n i)) m + 0)} := fun i =>
    card_bij (fun k _ => W i k) (fun k _ => mem_filter.2 ((core_arithmetic_le_lem_4034 i _).2 ⟨k, w i k⟩)) (fun k _ k' _ q => by_contra fun d => by
      have := congrFun ((w i k).symm.trans (q ▸ w i k')) k
      rcases l1 i k with q | q <;> simp [d, q] at this) fun m a => ((core_arithmetic_le_lem_4034 i m).1 (mem_filter.1 a)).imp fun k b =>
        ⟨mem_univ _, h.inj ((w i k).trans b.symm)⟩
  refine ⟨_, s, _, fun i => univ.erase (IsAbsExistsPred342 n i), (univ.filter CoreArithmeticNs2922).image V, fun _ => 0, s1, ⟨fun i => ⟨subset_univ _, coreArithmeticDef_2204 i⟩,
    forall_mem_image.2 fun k a => ?_, fun i u _ _ a _ b => ⟨a.1, fun j q => ?_⟩, fun u _ _ a _ b => ?_, fun i => (z i).imp fun y a =>
    ⟨a.1, matrix_linear_le_lem_238 i y a.1 a.2.1, fun u u' b b' q => ?_⟩⟩, fun y a => ?_, (cd 0).symm.trans (cd 1), ⟨0, 1, one_pos, fun i => ⟨abelianHeightsDef_526 i 0 zero_le_one,
      card_eq_one.2 ⟨0, eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨s1.z.1, by simp [IsPolynomialRingsIffPred48], by
      simpa [wt] using mk 0 0 1⟩, fun m a => ?_⟩⟩⟩⟩, .inr fun m a m' a' b c => ?_, fun i => ⟨_, matrix_linear_eq_lem_8260 n i, ∅, (by
      rw [g2]; exact h.triv (coreArithmeticDef_2204 i) ((z i).imp fun y a => ⟨a.1, matrix_linear_le_lem_238 i y a.1 a.2.1⟩)), ⟨g1 i, by omega, fun a => g2 i ▸ mem_image_of_mem _ (mem_univ a)⟩,
      ⟨0, s1.z.1, by simp [IsPolynomialRingsIffPred48], fun a => ?_⟩, fun m a m' a' q => h_dvd_hyp_108 i m a m' a' q ▸ ⟨_, rfl⟩, fun _ _ m a m' a' _ _ b b' =>
      h_dvd_hyp_108 i m a m' a' (g2 i ▸ forall_mem_image.2 fun k _ => (b k).trans (b' k).symm) ▸ rfl⟩⟩
  · replace a := (mem_filter.1 a).2
    have d := (matrix_abs_iff_lem_14 k).2.2 a
    refine ⟨core_arithmetic_eq_lem_5040 (by simp [v2, v, d, d.symm]), fun y b => ?_, fun i => ⟨0, ?_⟩, forall_mem_image.2 fun k' _ q => ?_⟩
    · obtain ⟨ξ, b, c⟩ := l b
      have := v1 k ξ
      rw [b, dotProduct_smul, smul_eq_mul] at this
      rcases c with rfl | rfl | rfl | rfl <;> simp only [coreArithmeticDef_62, core_arithmetic_eq_lem_246, CoreArithmeticNs2922, Pi.zero_apply, Pi.single_apply, Fin.ext_iff, Fin.val_zero] at this a <;>
        (try split_ifs at this) <;> omega
    · have := core_arithmetic_le_lem_2090 i (V k)
      simp only [v, add_dotProduct, single_dotProduct, lam, core_arithmetic_eq_lem_246, CoreArithmeticNs2922] at this a
      split_ifs at this <;> omega
    have witt_subspace_eq_lem_336 : k' ≠ k := fun o => q (o ▸ rfl)
    have core_arithmetic_exists_lem_182 : k' ≠ core_arithmetic_eq_lem_246 k := fun o => q (h.inj (y := 0) (by rw [v, v, o, (matrix_abs_iff_lem_14 k).1, add_comm (Pi.single k 1)]))
    have matrix_linear_ne_zero_lem_334 : core_arithmetic_eq_lem_246 k' ≠ k := fun o => core_arithmetic_exists_lem_182 (by rw [← o, (matrix_abs_iff_lem_14 k').1])
    have core_arithmetic_exists_lem_1208 : core_arithmetic_eq_lem_246 k' ≠ core_arithmetic_eq_lem_246 k := fun o => witt_subspace_eq_lem_336 (by rw [← (matrix_abs_iff_lem_14 k).1, ← o, (matrix_abs_iff_lem_14 k').1])
    simp [v2, v, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208]
  · have := abs_le.1 ((det_norm_le_of_matrix_card_lem (sqrtNormIntegralDef i)).trans_eq ((matrix_linear_eq_lem_4448 u).symm.trans a.1))
    rw [core_arithmetic_le_lem_2090, Int.even_iff, matrix_le_lem_90 (mem_univ _) a.2] at *
    rw [show j = IsAbsExistsPred342 n i by simpa using q]
    omega
  · have p := r2 _ ((matrix_linear_eq_lem_4448 u).symm.trans a.1)
    have q := fun i => core_arithmetic_le_lem_2090 i u
    replace b := fun k m => (v2 k u).symm.trans (b _ (mem_image_of_mem V (mem_filter.2 ⟨mem_univ k, m⟩)))
    generalize u ᵥ* CoreArithmeticNs3762 (n + 1) = y at p q b
    have t : ∑ k, (if CoreArithmeticNs2922 k then y k else 0) + ∑ k, (if CoreArithmeticNs2922 k then y k else 0) = 0 := by
      nth_rw 1 [← Equiv.sum_comp (Function.Involutive.toPerm core_arithmetic_eq_lem_246 fun k => (matrix_abs_iff_lem_14 k).1), ← sum_add_distrib]
      exact sum_eq_zero fun k _ => by
        change ite (CoreArithmeticNs2922 (core_arithmetic_eq_lem_246 k)) (y (core_arithmetic_eq_lem_246 k)) 0 + _ = 0
        have := (matrix_abs_iff_lem_14 k).2.1; have := b k
        split_ifs <;> omega
    have := sum_eq_zero_lem_190 y 0; have := sum_eq_zero_lem_190 y 1; have := p 0; have := p (Fin.last _)
    simp only [q, dotProduct_single, Fin.exists_fin_two, Int.even_iff, Fin.val_zero, Fin.val_one] at *
    split_ifs at * <;> omega
  · obtain ⟨c, c1, c2⟩ := core_arithmetic_le_lem_1406 i u u' q
    obtain ⟨ξ, p, d⟩ : ∃ ξ, CoreArithmeticNs3162 y ξ ∧ c * lam n i ⬝ᵥ ξ = 0 := a.2.2.elim (fun d => (l a.1).imp fun ξ p => ⟨p, by
      have f : ∀ u, u = 0 ∨ ArtinGaloisNs2632 (CoreArithmeticNs3762 (n + 1) * (CoreArithmeticNs3762 (n + 1))ᵀ) univ u → |(u ᵥ* CoreArithmeticNs3762 (n + 1)) ⬝ᵥ lam n i| ≤ 2 := fun u b =>
        b.elim (fun o => by simp [o]) fun b => (det_norm_le_of_matrix_card_lem (sqrtNormIntegralDef i)).trans_eq ((matrix_linear_eq_lem_4448 u).symm.trans b.1)
      have := abs_le.1 (f u b); have := abs_le.1 (f u' b')
      have : (1 : ℤ) ≤ n := by omega
      rw [sub_dotProduct] at c2
      rw [show c = 0 by nlinarith, zero_mul]⟩) (Exists.imp fun ξ p => ⟨p.1, by rw [p.2, mul_zero]⟩)
    rw [← smul_eq_mul, ← smul_dotProduct, ← c1, sub_dotProduct, r1 p, r1 p] at d
    omega
  · obtain ⟨ξ, p⟩ := l a
    refine ⟨fun u b => ?_, min (ξ 0) 0, fun i m b c => ?_⟩
    · have q := r1 p u
      have b := (matrix_linear_eq_lem_4448 u).symm.trans b.1
      have := r2 _ b 0
      have f : ∀ s : ℤ, |s| ≤ 1 → _ := fun s d => abs_le.1 ((det_norm_le_of_matrix_card_lem (ξ := coreArithmeticDef_62 n s) fun k => by unfold coreArithmeticDef_62; split_ifs <;> simp [d]).trans_eq b)
      have := f 1 (by simp); have := f (-1) (by simp)
      rcases p.2 with rfl | rfl | rfl | rfl <;> simp only [dotProduct_zero, dotProduct_single, abs_le] at * <;> omega
    obtain ⟨k, q⟩ := (core_arithmetic_le_lem_4034 i m).1 ⟨b, c⟩
    have := congrArg (· ⬝ᵥ ξ) q
    simp only [sub_dotProduct, single_dotProduct, r1 p] at this
    rcases p.2 with rfl | rfl | rfl | rfl <;> simp only [coreArithmeticDef_62, lam, Pi.zero_apply, Pi.single_apply, Fin.ext_iff, Fin.val_zero, if_true] at this ⊢ <;>
      split_ifs at this <;> omega
  · obtain ⟨a, b, c⟩ := mem_filter.1 a
    obtain ⟨k, q⟩ := (core_arithmetic_le_lem_4034 i m).1 ⟨a, b⟩
    rw [core_arithmetic_eq_lem_23926, q, mk] at c
    obtain rfl : k = 0 := Fin.ext (by
      simp only [lam, Fin.val_zero, Nat.zero_min, show ¬ 0 = n + 3 by omega, show min (0 + 1) (n + 3) = 1 by omega, if_false] at c ⊢
      split_ifs at c <;> omega)
    exact h.inj (q.trans (by simp [lam]))
  · obtain ⟨k, ε, p, q⟩ := (s2 m).1 a
    obtain ⟨k', ε', p', q'⟩ := (s2 m').1 a'
    simp only [core_arithmetic_eq_lem_23926, q, q', forall_mem_image, v1, mem_filter, mem_univ, true_and] at b
    obtain ⟨rfl, rfl⟩ := matrix_linear_eq_lem_8196 (k := k) (k' := k') (fun o => by rcases p with rfl | rfl <;> simpa [(matrix_abs_iff_lem_14 k).2.2 o] using (b o).1)
      (fun o => by rcases p' with rfl | rfl <;> simpa [(matrix_abs_iff_lem_14 k').2.2 o] using (b o).2) p p' fun i => by
        have := core_arithmetic_le_lem_6338 i _ _ _ q; have := core_arithmetic_le_lem_6338 i _ _ _ q'; have := Int.even_iff.1 (c i)
        omega
    exact h.inj (q.trans q'.symm)
  simp only [wt, zero_vecMul, sub_zero, mk, matrix_linear_eq_lem_8260, Fin.ext_iff, Fin.val_zero, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> first | omega | contradiction
theorem matrix_prop_lem_32 {𝓜 : Set (IsMvpolyPolyEqPred104 (n + 1 + 3))} (h : ComplexAnalyticNs18 (CartanMatrix.D (n + 1 + 3))) (m : ∀ μ ∈ 𝓜, MatrixLinearNs36 (CartanMatrix.D (n + 1 + 3)) μ)
    (z : ∃ x ∈ 𝓜, x ≠ 0) : IsValExistsPred50 (CartanMatrix.D (n + 1 + 3)) 𝓜 := by
  rcases eq_or_ne n 0 with rfl | d
  swap
  · exact artin_galois_eq_lem_8102 _ (fun x _ => matrix_abs_exists_lem_14 h x) fun 𝓝 l c => TensorLiouvilleStruct h l fun _ => (h.matrix_linear_ne_zero_of_matrix_lem_2 m z c).imp fun _ a => ⟨a.1, a.2, .inl d⟩
  have a : ∀ 𝓜 : Set (IsMvpolyPolyEqPred104 4), (∀ i : Fin 2, ∃ x ∈ 𝓜, (x 0 + x 2) % 2 = i ∧ (x 0 + x 3) % 2 = 1 - i) → IsValExistsPred50 (CartanMatrix.D 4) 𝓜 :=
    fun 𝓜 k => artin_galois_eq_lem_8102 _ (fun x _ => matrix_abs_exists_lem_14 h x) fun 𝓝 l c => TensorLiouvilleStruct h l fun i => by
      obtain ⟨x, a, b⟩ := k i
      obtain ⟨y, p, q⟩ := c x a
      obtain ⟨ξ, u, v⟩ := l p
      have q := polynomial_rings_subset_lem_10.1 q
      have f := fun j => (matrix_linear_eq_lem_6072 ξ j).symm.trans (congrFun u j)
      have linear_recurrence_eq_lem_96 := f 0; have f2 := f 2; have linear_recurrence_eq_lem_228 := f 3
      refine ⟨y, p, fun o => by simp [o] at q; omega, .inr ⟨ξ, ⟨u, v⟩, ?_⟩⟩
      fin_cases i <;> rcases v with rfl | rfl | rfl | rfl <;> first | decide | (simp [coreArithmeticDef_62] at linear_recurrence_eq_lem_96 f2 linear_recurrence_eq_lem_228 b; omega)
  have t : ∀ e : Fin 4 ≃ Fin 4, (CartanMatrix.D 4).submatrix e e = CartanMatrix.D 4 → ∀ i j k, e 0 = i ∧ e 2 = j ∧ e 3 = k →
      ¬ IsValExistsPred50 (CartanMatrix.D 4) 𝓜 → (∃ x ∈ 𝓜, (x i + x j) % 2 ≠ 0) ∧ ∀ x ∈ 𝓜, ∀ y ∈ 𝓜,
        ¬ (((x i + x j) % 2 = 0 ∧ (x i + x k) % 2 = 1) ∧ (y i + y j) % 2 = 1 ∧ (y i + y k) % 2 = 0) := by
    rintro e q _ _ _ ⟨rfl, rfl, rfl⟩ c
    exact ⟨by_contra fun o => c (polynomial_rings_prop_lem_444 e (q.symm ▸ core_arithmetic_prop_lem_448 h (Set.forall_mem_image.2 fun x a => q ▸ (m x a).linear_recurrence_eq_of_computable_lem e)
      (let ⟨x, a, d⟩ := z; ⟨_, ⟨x, a, rfl⟩, fun o => d (funext fun i => by simpa using congrFun o (e.symm i))⟩)
      (Set.forall_mem_image.2 fun x a => by_contra fun d => o ⟨x, a, d⟩))), fun x p y p' o => c (polynomial_rings_prop_lem_444 e (q.symm ▸ a _
      (Fin.forall_fin_two.2 ⟨⟨_, ⟨x, p, rfl⟩, o.1⟩, _, ⟨y, p', rfl⟩, o.2⟩)))⟩
  by_contra c
  obtain ⟨⟨x, x1, core_arithmetic_le_lem_5742⟩, p⟩ := t (.refl _) rfl 0 2 3 (by decide) c
  obtain ⟨⟨y, core_arithmetic_le_lem_1694, y2⟩, q⟩ := t (.swap 0 3) (by decide) 3 2 0 (by decide) c
  obtain ⟨⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩, -⟩ := t (.swap 2 3) (by decide) 0 3 2 (by decide) c
  obtain ⟨-, u⟩ := t (.swap 0 2) (by decide) 2 0 3 (by decide) c
  have := p w abelianHeightsDef_260 x x1; have := q w abelianHeightsDef_260 x x1; have := q x x1 y core_arithmetic_le_lem_1694; have := u y core_arithmetic_le_lem_1694 x x1
  omega

end PureShimura.MatrixLinearNs1342.T
