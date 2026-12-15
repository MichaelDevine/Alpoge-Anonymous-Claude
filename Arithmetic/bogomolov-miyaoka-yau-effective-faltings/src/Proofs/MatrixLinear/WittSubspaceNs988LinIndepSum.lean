module
public import Proofs.WittSubspace.LogCotangentSchemesCurvesNs168
public import Proofs.WittSubspace.WittSubspaceNs418MatrixDetProd

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.WittSubspaceNs988
open Module MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : PolynomialRingsNs1216 ρ}
  {K : Type} [Field K] [CharZero K] [Algebra k K]

theorem lin_indep_sum_exists_lem_12 [CharZero k] : IsScalarTower ℚ k K :=
  IsScalarTower.of_algebraMap_eq fun q => by simp

theorem polynomial_rings_eq_lem_2502 {n g : ℕ} (e : Fin n → Fin g → k) (he : LinearIndependent k e) :
    ∃ lam : Fin n → Fin g → k, ∀ j m, ∑ a, lam j a * e m a = if j = m then 1 else 0 := by
  classical
  let f : (Fin n → k) →ₗ[k] (Fin g → k) := Fintype.linearCombination k e
  have hf : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    exact funext (Fintype.linearIndependent_iff.1 he c (by simpa [f, Fintype.linearCombination_apply] using hc))
  obtain ⟨G, hG⟩ := LinearMap.exists_leftInverse_of_injective f hf
  refine ⟨fun j a => G (Pi.single a 1) j, fun j m => ?_⟩
  have hem : e m = ∑ a, e m a • (Pi.single a 1 : Fin g → k) := by
    funext x
    simp [Finset.sum_apply, Pi.single_apply]
  have h1 : G (e m) = Pi.single m 1 := by
    have : f (Pi.single m 1) = e m := by simp [f, Fintype.linearCombination_apply_single]
    rw [← this, ← LinearMap.comp_apply, hG, LinearMap.id_apply]
  have h2 := congrFun h1 j
  rw [hem, map_sum] at h2
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at h2
  rw [← h2]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

def coreArithmeticDef_646 (ξ : Fin (r + 1) → K) (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (l : Fin (r + 1)) : K :=
  bif β l then 1 + ξ l / ξ b else ξ l / ξ b

def matrixLinearDef_1300 {n : ℕ} (ω : PolynomialRingsNs1216 ρ) (lam : Fin n → Fin ω.g → k) (ξ : Fin (r + 1) → K) (b : Fin (r + 1))
    (β : Fin (r + 1) → Bool) (j : Fin n) (l : Fin (r + 1)) : K :=
  ∑ a, algebraMap k K (lam j a) * aeval (fun i => ξ i / ξ b) (ω.c a b l) *
    if l ∈ ω.Λ b then 1 else coreArithmeticDef_646 ξ b β l

def IsCardAbsSumLePred2 (ξ : Fin (r + 1) → K) (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (u₀ : K) : Fin (r + 2) → K :=
  Fin.cons u₀ (coreArithmeticDef_646 ξ b β)

def IsSumMemPred2 {n : ℕ} (ω : PolynomialRingsNs1216 ρ) (lam : Fin n → Fin ω.g → k) (ξ : Fin (r + 1) → K) (b : Fin (r + 1))
    (β : Fin (r + 1) → Bool) : Fin (n + 1) → Fin (r + 2) → K :=
  Fin.cons (Fin.cons 1 0) fun j => Fin.cons 0 (matrixLinearDef_1300 ω lam ξ b β j)

variable {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

theorem sum_eq_lem_232 {n : ℕ} (hρ : Homogeneous2 ρ) (Φ : ω.SchemesCurvesNs168 o ξ) (lam : Fin n → Fin ω.g → k)
    {b : Fin (r + 1)} (hb : ξ b ≠ 0) (β : Fin (r + 1) → Bool) (hβ : ∀ l ∈ ω.Λ b, β l = false)
    (D : Derivation k K K) (j : Fin n) :
    ∑ a, algebraMap k K (lam j a) * ω.value_2 a o ξ D =
      ∑ l, matrixLinearDef_1300 ω lam ξ b β j l * (D (coreArithmeticDef_646 ξ b β l) / coreArithmeticDef_646 ξ b β l) := by
  have key : ∀ l, (if l ∈ ω.Λ b then D (ξ l / ξ b) / (ξ l / ξ b) else D (ξ l / ξ b)) =
      (if l ∈ ω.Λ b then 1 else coreArithmeticDef_646 ξ b β l) * (D (coreArithmeticDef_646 ξ b β l) / coreArithmeticDef_646 ξ b β l) := by
    intro l
    by_cases hl : l ∈ ω.Λ b
    · simp [hl, coreArithmeticDef_646, hβ l hl]
    · rw [if_neg hl, if_neg hl]
      have hD : D (coreArithmeticDef_646 ξ b β l) = D (ξ l / ξ b) := by
        unfold coreArithmeticDef_646
        cases β l <;> simp
      by_cases h0 : coreArithmeticDef_646 ξ b β l = 0
      · rw [← hD, h0]
        simp
      · rw [mul_comm, div_mul_cancel₀ _ h0, hD]
  simp_rw [PolynomialRingsNs1216.sum_mem_lem_1618 hρ Φ.mvpolyPolyCardDef_18 hb, key, Finset.mul_sum, matrixLinearDef_1300, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => ?_
  ring

theorem sum_eq_lem_594 {n : ℕ} (lam : Fin n → Fin ω.g → k) (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (u₀ : K)
    (D : K → K) :
    ∑ l, IsSumMemPred2 ω lam ξ b β 0 l * (D (IsCardAbsSumLePred2 ξ b β u₀ l) / IsCardAbsSumLePred2 ξ b β u₀ l) = D u₀ / u₀ := by
  simp [Fin.sum_univ_succ, IsSumMemPred2, IsCardAbsSumLePred2]

theorem sum_eq_lem_2428 {n : ℕ} (hρ : Homogeneous2 ρ) (Φ : ω.SchemesCurvesNs168 o ξ) (lam : Fin n → Fin ω.g → k)
    {b : Fin (r + 1)} (hb : ξ b ≠ 0) (β : Fin (r + 1) → Bool) (hβ : ∀ l ∈ ω.Λ b, β l = false) (u₀ : K)
    (D : Derivation k K K) (j : Fin n) :
    ∑ l, IsSumMemPred2 ω lam ξ b β j.succ l * (D (IsCardAbsSumLePred2 ξ b β u₀ l) / IsCardAbsSumLePred2 ξ b β u₀ l) =
      ∑ a, algebraMap k K (lam j a) * ω.value_2 a o ξ D := by
  rw [sum_eq_lem_232 hρ Φ lam hb β hβ D j, Fin.sum_univ_succ]
  simp [IsSumMemPred2, IsCardAbsSumLePred2]

theorem sum_eq_lem_1578 (hρ : Homogeneous2 ρ) (Φ : ω.SchemesCurvesNs168 o ξ) (lam : Fin Φ.n → Fin ω.g → k)
    (val_fld_4140 : ∀ j m, ∑ a, lam j a * Φ.e m a = if j = m then 1 else 0) {b : Fin (r + 1)} (hb : ξ b ≠ 0)
    (β : Fin (r + 1) → Bool) (hβ : ∀ l ∈ ω.Λ b, β l = false) (u₀ : K) (j t : Fin Φ.n) :
    ∑ l, IsSumMemPred2 ω lam ξ b β j.succ l * (Φ.D t (IsCardAbsSumLePred2 ξ b β u₀ l) / IsCardAbsSumLePred2 ξ b β u₀ l) =
      if j = t then 1 else 0 := by
  rw [sum_eq_lem_2428 hρ Φ lam hb β hβ u₀ (Φ.D t) j]
  simp_rw [Φ.tensor_liouville_eq_lem_180 t, ← map_mul, ← map_sum, val_fld_4140 j t]
  split_ifs <;> simp

theorem matrix_det_eq_of_sum_lem_12 [CharZero k] (hρ : Homogeneous2 ρ) (Φ : ω.SchemesCurvesNs168 o ξ) (lam : Fin Φ.n → Fin ω.g → k)
    (val_fld_4140 : ∀ j m, ∑ a, lam j a * Φ.e m a = if j = m then 1 else 0) {b : Fin (r + 1)} (hb : ξ b ≠ 0)
    (β : Fin (r + 1) → Bool) (hβ : ∀ l ∈ ω.Λ b, β l = false) (u₀ : K) :
    (1 : K) = ∑ τ : Fin Φ.n → Fin (r + 2), (∏ m, IsSumMemPred2 ω lam ξ b β m.succ (τ m)) *
      (Matrix.of fun m t => Φ.D t (IsCardAbsSumLePred2 ξ b β u₀ (τ m)) / IsCardAbsSumLePred2 ξ b β u₀ (τ m)).det := by
  classical
  haveI := lin_indep_sum_exists_lem_12 (k := k) (K := K)
  let deriv_sum_eq_of_coeff_lem : Fin Φ.n → Derivation ℚ K K := fun t => (Φ.D t).restrictScalars ℚ
  have diff_deriv_eq_lem_12 : ∀ t x, deriv_sum_eq_of_coeff_lem t x = Φ.D t x := fun _ _ => rfl
  have h := WittSubspaceNs418.matrix_det_prod_eq_lem_54 deriv_sum_eq_of_coeff_lem
    (fun s D => ∑ l, IsSumMemPred2 ω lam ξ b β s l * (D (IsCardAbsSumLePred2 ξ b β u₀ l) / IsCardAbsSumLePred2 ξ b β u₀ l)) 1
    (IsSumMemPred2 ω lam ξ b β) (IsCardAbsSumLePred2 ξ b β u₀) (fun _ _ => by rw [one_mul]) Fin.succ
  simp only [one_pow, one_mul, diff_deriv_eq_lem_12] at h
  rw [← h]
  have h_eq_hyp_8270 : (Matrix.of fun (m t : Fin Φ.n) => ∑ l, IsSumMemPred2 ω lam ξ b β m.succ l *
      (Φ.D t (IsCardAbsSumLePred2 ξ b β u₀ l) / IsCardAbsSumLePred2 ξ b β u₀ l)) = 1 := by
    ext m t
    rw [Matrix.of_apply, sum_eq_lem_1578 hρ Φ lam val_fld_4140 hb β hβ u₀ m t, Matrix.one_apply]
  rw [h_eq_hyp_8270, Matrix.det_one]

theorem sum_eq_of_matrix_det_lem_12 [CharZero k] (hρ : Homogeneous2 ρ) (Φ : ω.SchemesCurvesNs168 o ξ) (lam : Fin Φ.n → Fin ω.g → k)
    (val_fld_4140 : ∀ j m, ∑ a, lam j a * Φ.e m a = if j = m then 1 else 0) {b : Fin (r + 1)} (hb : ξ b ≠ 0)
    (β : Fin (r + 1) → Bool) (hβ : ∀ l ∈ ω.Λ b, β l = false) (u : K) (i : Fin Φ.n) :
    Φ.D i u / u = ∑ τ : Fin Φ.n → Fin (r + 2),
      (∏ m, IsSumMemPred2 ω lam ξ b β (if m = i then 0 else m.succ) (τ m)) *
      (Matrix.of fun m t => Φ.D t (IsCardAbsSumLePred2 ξ b β u (τ m)) / IsCardAbsSumLePred2 ξ b β u (τ m)).det := by
  classical
  haveI := lin_indep_sum_exists_lem_12 (k := k) (K := K)
  let deriv_sum_eq_of_coeff_lem : Fin Φ.n → Derivation ℚ K K := fun t => (Φ.D t).restrictScalars ℚ
  have diff_deriv_eq_lem_12 : ∀ t x, deriv_sum_eq_of_coeff_lem t x = Φ.D t x := fun _ _ => rfl
  have h := WittSubspaceNs418.matrix_det_prod_eq_lem_54 deriv_sum_eq_of_coeff_lem
    (fun s D => ∑ l, IsSumMemPred2 ω lam ξ b β s l * (D (IsCardAbsSumLePred2 ξ b β u l) / IsCardAbsSumLePred2 ξ b β u l)) 1
    (IsSumMemPred2 ω lam ξ b β) (IsCardAbsSumLePred2 ξ b β u) (fun _ _ => by rw [one_mul])
    (fun m => if m = i then 0 else m.succ)
  simp only [one_pow, one_mul, diff_deriv_eq_lem_12] at h
  rw [← h]
  have h_eq_hyp_8270 : (Matrix.of fun (m t : Fin Φ.n) => ∑ l, IsSumMemPred2 ω lam ξ b β (if m = i then 0 else m.succ) l *
      (Φ.D t (IsCardAbsSumLePred2 ξ b β u l) / IsCardAbsSumLePred2 ξ b β u l)) =
      (1 : Matrix (Fin Φ.n) (Fin Φ.n) K).updateRow i (fun t => Φ.D t u / u) := by
    ext m t
    by_cases hm : m = i
    · subst hm
      rw [Matrix.of_apply, if_pos rfl, sum_eq_lem_594, Matrix.updateRow_self]
    · rw [Matrix.of_apply, if_neg hm, sum_eq_lem_1578 hρ Φ lam val_fld_4140 hb β hβ u m t,
        Matrix.updateRow_ne hm, Matrix.one_apply]
  rw [h_eq_hyp_8270, ← Matrix.transpose_one, Matrix.updateRow_transpose, Matrix.det_transpose, ← Matrix.cramer_apply,
    Matrix.cramer_one]
  rfl

end Corollaries.LogCotangent.WittSubspaceNs988
