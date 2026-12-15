import Mathlib.NumberTheory.SumFourSquares
import Proofs.MatrixLinear.AbelianHeightsNs338MatrixLinearEq

section
open ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
open Matrix Module
noncomputable section
namespace ExplicitBounds.AbelianVariety.AbelianHeightsNs338

variable {K M : artinGaloisDef_1604} {A B C : SchemesCurvesPointsNs K} {e : artinGaloisDef_782 →+* ℂ} {ε : ℚ →
    artinGaloisDef_782} {g : ℕ} {π : WittSubspaceStruct296 (Fin g) →+ SchemesCurvesStruct92 A}
variable {n : Type} [Fintype n] [DecidableEq n]

abbrev CoreArithmeticStruct298 (n : Type) : Type := Σ _ : Fin 8, n

def IsCoreArithmeticExistsPred394 (L : AddSubgroup (WittSubspaceStruct296 n)) (a : WittSubspaceStruct296 n) : Prop :=
  ∀ b ∈ L, ∃ z : ℤ, wittSubspaceDef_194 a b = z

structure CoreArithmeticNs314 (L : AddSubgroup (WittSubspaceStruct296 n))
    (T : WittSubspaceStruct296 (CoreArithmeticStruct298 n) ≃ₗ[ℚ] WittSubspaceStruct296 (CoreArithmeticStruct298 n)) (l : ℕ) : Prop where
  sp : ∀ a b, wittSubspaceDef_194 (T a) (T b) = wittSubspaceDef_194 a b
  ne : l ≠ 0
  low : ∀ a, (∀ i, IsMatrixLinearEqPred254 i (T a) ∈ L) → a ∈ submoduleMatrixPrimeDef _
  up : ∀ a ∈ submoduleMatrixPrimeDef _, ∀ i, l • IsMatrixLinearEqPred254 i (T a) ∈ L
  keep : ∀ y : WittSubspaceStruct296 n →ₗ[ℚ] WittSubspaceStruct296 n, (∀ a ∈ L, y a ∈ L) →
    (∀ a, IsCoreArithmeticExistsPred394 L a → IsCoreArithmeticExistsPred394 L (y a)) →
    ∀ a ∈ submoduleMatrixPrimeDef _, T.symm (infPlaceMatrixDef_4 (fun _ : Fin 8 => y) (T a)) ∈ submoduleMatrixPrimeDef _

def coreArithmeticDef_2928 : AddSubgroup ℚ where
  carrier := {x | ∃ z : ℤ, x = z}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨a, p⟩ ⟨b, q⟩ => ⟨a + b, by rw [p, q, Int.cast_add]⟩
  neg_mem' := fun ⟨a, p⟩ => ⟨-a, by rw [p, Int.cast_neg]⟩

def coreArithmeticDef_1518 (L : AddSubgroup (WittSubspaceStruct296 n)) : AddSubgroup (WittSubspaceStruct296 n) where
  carrier := {a | ∀ b ∈ L, matrixLinearDef_1084 n a b ∈ coreArithmeticDef_2928}
  zero_mem' := fun _ _ => by rw [map_zero]; exact zero_mem _
  add_mem' := fun p q b m => by rw [map_add]; exact add_mem (p b m) (q b m)
  neg_mem' := fun p b m => by rw [map_neg]; exact neg_mem (p b m)

def matrixDef_22 (A : Matrix (Fin 4) (Fin 4) ℤ) :
    (Fin 4 → WittSubspaceStruct296 n) →ₗ[ℚ] Fin 4 → WittSubspaceStruct296 n :=
  LinearMap.pi fun i => ∑ j, A i j • LinearMap.proj j

def matrixSumDef_14 : (Fin 4 → WittSubspaceStruct296 n) →ₗ[ℚ] (Fin 4 → WittSubspaceStruct296 n) →ₗ[ℚ] ℚ :=
  ∑ i, (matrixLinearDef_1084 n).compl₁₂ (LinearMap.proj i) (LinearMap.proj i)

section
variable {G G' : AddSubgroup (WittSubspaceStruct296 n)} {u v : Fin 4 → WittSubspaceStruct296 n}

theorem sum_eq_of_matrix_lem_164 (A : Matrix (Fin 4) (Fin 4) ℤ) (u : Fin 4 → WittSubspaceStruct296 n) (i) :
    matrixDef_22 A u i = ∑ j, A i j • u j := by
  simp [matrixDef_22]

theorem sum_eq_lem_2536 (u v : Fin 4 → WittSubspaceStruct296 n) :
    matrixSumDef_14 u v = ∑ i, matrixLinearDef_1084 n (u i) (v i) := by
  simp [matrixSumDef_14]

theorem core_arithmetic_eq_lem_14822 (u v : Fin 4 → WittSubspaceStruct296 n) :
    matrixSumDef_14 u v = -matrixSumDef_14 v u := by
  rw [sum_eq_lem_2536, sum_eq_lem_2536, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => matrix_linear_eq_lem_6862 _ _

theorem core_arithmetic_eq_of_matrix_lem_578 (A : Matrix (Fin 4) (Fin 4) ℤ) (u v : Fin 4 →
    WittSubspaceStruct296 n) :
    matrixSumDef_14 u (matrixDef_22 A v) = matrixSumDef_14 (matrixDef_22 Aᵀ u) v := by
  simp only [sum_eq_lem_2536, sum_eq_of_matrix_lem_164, map_sum, map_zsmul, LinearMap.sum_apply,
    LinearMap.smul_apply,
    transpose_apply]
  exact Finset.sum_comm

theorem core_arithmetic_eq_of_matrix_lem_518 {A A' : Matrix (Fin 4) (Fin 4) ℤ} {s : ℤ}
    (h : A * A' = s • 1)
    (u : Fin 4 → WittSubspaceStruct296 n) : matrixDef_22 A (matrixDef_22 A' u) = s • u := by
  funext i
  have : ∀ k, ∑ j, A i j * A' j k = if i = k then s else 0 := fun k => by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun h i) k
  simp only [sum_eq_of_matrix_lem_164, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, this]
  simp

theorem core_arithmetic_mem_of_matrix_lem_58 (A : Matrix (Fin 4) (Fin 4) ℤ) (h : ∀ i, u i ∈ G) (i) :
    matrixDef_22 A u i ∈ G :=
  sum_eq_of_matrix_lem_164 A u i ▸ sum_mem fun j _ => zsmul_mem (h j) _

theorem core_arithmetic_mem_lem_814 (h : ∀ i, u i ∈ coreArithmeticDef_1518 G) (h' : ∀ i, v i ∈ G) :
    matrixSumDef_14 u v ∈ coreArithmeticDef_2928 :=
  sum_eq_lem_2536 u v ▸ sum_mem fun i _ => h i _ (h' i)

theorem core_arithmetic_mem_lem_1294 (h : ∀ i, u i ∈ G) (h' : ∀ i, v i ∈ coreArithmeticDef_1518 G) :
    matrixSumDef_14 u v ∈ coreArithmeticDef_2928 :=
  core_arithmetic_eq_lem_14822 u v ▸ neg_mem (core_arithmetic_mem_lem_814 h' h)

theorem core_arithmetic_mem_lem_154 (h : ∀ v : Fin 4 → WittSubspaceStruct296 n, (∀ i, v i ∈ G) →
    matrixSumDef_14 u v ∈ coreArithmeticDef_2928) (i) : u i ∈ coreArithmeticDef_1518 G :=
  fun b m => by
    have := h (Pi.single i b) fun j => by
      rw [Pi.single_apply]
      split_ifs
      exacts [m, zero_mem _]
    rwa [sum_eq_lem_2536, Finset.sum_eq_single i (fun j _ c => by
      rw [Pi.single_eq_of_ne c, map_zero])
      (by simp), Pi.single_eq_same] at this

theorem core_arithmetic_mem_lem_1278 {m : ℕ} (k : ∀ a ∈ submoduleMatrixPrimeDef n,
    m • a ∈ G) {a : WittSubspaceStruct296 n} (h : a ∈ coreArithmeticDef_1518 G) : m • a ∈ submoduleMatrixPrimeDef n :=
  matrix_linear_mem_lem_728 fun b q => by
    have := h _ (k b q)
    rw [map_nsmul] at this
    rw [matrix_linear_exists_lem_684, map_nsmul]
    exact this

theorem core_arithmetic_mem_lem_1160 (h : G ≤ submoduleMatrixPrimeDef n) {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ a ∈ submoduleMatrixPrimeDef n, m • a ∈ G) {x : WittSubspaceStruct296 n}
    (q : x ∈ coreArithmeticDef_1518 (coreArithmeticDef_1518 G)) : x ∈ G := by
  have c : ∀ y : WittSubspaceStruct296 n, m • (m : ℚ)⁻¹ • y = y := fun y => by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 m0)]
  have := matrix_linear_mem_lem_796 m0 (Q := G.comap (nsmulAddMonoidHom m)) k
    (x := (m : ℚ)⁻¹ • x)
    (by
      rw [c]
      exact matrix_linear_mem_lem_728 fun b p => q b fun a r =>
        matrix_linear_eq_lem_7478 p (h r)) fun b _ r => by
      have := q ((m : ℚ)⁻¹ • b) fun a p => by
        have := r ((m : ℚ)⁻¹ • a) (by change m • _ ∈ G; rwa [c]) (by rw [c]; exact h p)
        rw [matrix_linear_exists_lem_684, map_smul] at this
        rw [map_smul]
        exact this
      rw [map_smul] at this
      rw [matrix_linear_exists_lem_684, map_smul]
      exact this
  exact c x ▸ this

theorem core_arithmetic_mem_of_matrix_lem_64 (h : G ≤ submoduleMatrixPrimeDef n) {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ a ∈ submoduleMatrixPrimeDef n, m • a ∈ G)
    {A : Matrix (Fin 4) (Fin 4) ℤ} {s : ℤ} (a₁ : A * Aᵀ = s • 1) (a₂ : Aᵀ * A = s • 1)
    (e : s + 1 = m * m) (u v : Fin 4 → WittSubspaceStruct296 n) :
    ((∀ i, u i ∈ coreArithmeticDef_1518 G) ∧ ∀ i, (v - matrixDef_22 A u) i ∈ G) ↔ ∀ u' v' : Fin 4 →
      WittSubspaceStruct296 n,
      (∀ i, u' i ∈ coreArithmeticDef_1518 G) → (∀ i, (v' - matrixDef_22 A u') i ∈ G) →
        matrixSumDef_14 u u' + matrixSumDef_14 v v' ∈ coreArithmeticDef_2928 := by
  have le : G ≤ coreArithmeticDef_1518 G :=
    fun a p b q => matrix_linear_eq_lem_7478 (h p) (h q)
  have iso : ∀ u v : Fin 4 → WittSubspaceStruct296 n, (∀ i, u i ∈ coreArithmeticDef_1518 G) →
    (∀ i, (v - matrixDef_22 A u) i ∈ G) →
      ∀ u' v' : Fin 4 → WittSubspaceStruct296 n, (∀ i, u' i ∈ coreArithmeticDef_1518 G) →
        (∀ i, (v' - matrixDef_22 A u') i ∈ G) →
        matrixSumDef_14 u u' + matrixSumDef_14 v v' ∈ coreArithmeticDef_2928 := fun u v p q u' v' p' q' => by
    obtain ⟨w, rfl⟩ : ∃ w, v = matrixDef_22 A u + w := ⟨v - matrixDef_22 A u, by abel⟩
    obtain ⟨w', rfl⟩ : ∃ w', v' = matrixDef_22 A u' + w' := ⟨v' - matrixDef_22 A u', by abel⟩
    rw [add_sub_cancel_left] at q q'
    have b₁ : matrixSumDef_14 (m • u) (m • u') ∈ coreArithmeticDef_2928 :=
      sum_eq_lem_2536 (m • u) (m • u') ▸ sum_mem fun i _ =>
        matrix_linear_eq_lem_7478 (core_arithmetic_mem_lem_1278 k
          (p i)) (core_arithmetic_mem_lem_1278 k (p' i))
    have b₂ := core_arithmetic_mem_lem_814 (core_arithmetic_mem_of_matrix_lem_58 A p) q'
    have b₃ := core_arithmetic_mem_lem_1294 q (core_arithmetic_mem_of_matrix_lem_58 A p')
    have b₄ := core_arithmetic_mem_lem_814 (fun i => le (q i)) q'
    have h_le_hyp_11920 : matrixSumDef_14 (matrixDef_22 A u) (matrixDef_22 A u') = s * matrixSumDef_14 u
      u' := by
      rw [core_arithmetic_eq_of_matrix_lem_578, core_arithmetic_eq_of_matrix_lem_518 a₂, map_zsmul,
        LinearMap.smul_apply, zsmul_eq_mul]
    have e' : (s : ℚ) + 1 = m * m := by exact_mod_cast e
    convert add_mem (add_mem b₁ b₂) (add_mem b₃ b₄) using 1
    simp only [map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply, h_le_hyp_11920]
    simp only [nsmul_eq_mul]
    linear_combination matrixSumDef_14 u u' * e'
  refine ⟨fun p u' v' => iso u v p.1 p.2 u' v', fun p => ?_⟩
  have pu := core_arithmetic_mem_lem_154 (u := u) (G := G) fun x q => by
    simpa using p x 0 (fun i => le (q i)) fun i => by
      rw [zero_sub]
      exact neg_mem (core_arithmetic_mem_of_matrix_lem_58 A q i)
  have coreArithmeticDef_584 := core_arithmetic_mem_lem_154 (u := v) (G := G) fun x q => by
    simpa using p 0 x (fun i => zero_mem _) (by simpa using q)
  refine ⟨pu, fun i => ?_⟩
  have tensorPower : ∀ i, (v - matrixDef_22 A u) i ∈ coreArithmeticDef_1518 G :=
    fun i => sub_mem (coreArithmeticDef_584 i) (core_arithmetic_mem_of_matrix_lem_58 A pu i)
  have pt := core_arithmetic_mem_lem_154 (u := matrixDef_22 Aᵀ (v - matrixDef_22 A u))
    (G := coreArithmeticDef_1518 G) fun x q => by
    have z : ∀ y : Fin 4 → WittSubspaceStruct296 n, ∀ i, (matrixDef_22 A y - matrixDef_22 A y) i ∈ G :=
      fun y i => by
      rw [sub_self]
      exact zero_mem _
    have := sub_mem (p x _ q (z x)) (iso u _ pu (z u) x _ q (z x))
    rwa [add_sub_add_left_eq_sub, ← LinearMap.sub_apply, ← map_sub,
      core_arithmetic_eq_of_matrix_lem_578] at this
  have := core_arithmetic_mem_of_matrix_lem_58 A (fun i => core_arithmetic_mem_lem_1160 h m0 k (pt i)) i
  rw [core_arithmetic_eq_of_matrix_lem_518 a₁] at this
  have := sub_mem (k _ (core_arithmetic_mem_lem_1278 k (tensorPower i))) this
  rwa [Pi.smul_apply, ← mul_smul, ← natCast_zsmul, ← sub_smul, Nat.cast_mul, ← e,
    add_sub_cancel_left,
    one_smul] at this

theorem matrix_exists_lem_214 {m : ℕ} (m0 : m ≠ 0) :
    ∃ (A : Matrix (Fin 4) (Fin 4) ℤ) (s : ℤ),
    A * Aᵀ = s • 1 ∧ Aᵀ * A = s • 1 ∧ s + 1 = m * m := by
  obtain ⟨a, b, c, d, e⟩ := Nat.sum_four_squares (m * m - 1)
  have := Nat.mul_pos (Nat.pos_of_ne_zero m0) (Nat.pos_of_ne_zero m0)
  refine ⟨!![a, -b, -c, -d; b, a, -d, c; c, d, a, -b; d, -c, b, a],
    a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2, ?_, ?_, by exact_mod_cast (by omega)⟩
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

end

end ExplicitBounds.AbelianVariety.AbelianHeightsNs338

end

end

section
open ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
open Matrix Module
noncomputable section
namespace ExplicitBounds.AbelianVariety.AbelianHeightsNs338

variable {K M : artinGaloisDef_1604} {A B C : SchemesCurvesPointsNs K} {e : artinGaloisDef_782 →+* ℂ} {ε : ℚ →
    artinGaloisDef_782} {g : ℕ} {X : MatrixLinearStruct148 M e ε (Fin g)}
  {π : WittSubspaceStruct296 (Fin g) →+ SchemesCurvesStruct92 A}
variable {T : WittSubspaceStruct296 (CoreArithmeticStruct298 (Fin g)) ≃ₗ[ℚ] WittSubspaceStruct296 (CoreArithmeticStruct298 (Fin g))} {l : ℕ}

theorem CoreArithmeticNs314.core_arithmetic_ne_zero_lem_554 (h : ArtinGaloisNs292 A X π)
    (z : CoreArithmeticNs314 π.ker T l) {γ : primeDef_158 K} (f : IsMatrixLinearEqZeroPred2 A ε γ) :
    ∃ c : ℕ, c ≠ 0 ∧ ∀ (N : ℕ) (U : WittSubspaceStruct296 (Fin g) →ₗ[ℚ] WittSubspaceStruct296 (Fin g)), c ∣ N →
      (∀ a, π (N • a) = 0 → γ • π a = π (U a) ∧
        ∀ b, π (N • b) = 0 → γ.1 (ε (wittSubspaceDef_194 a b)) = ε (wittSubspaceDef_194 (U a) (U b))) →
      ∀ a, 8 • a ∈ submoduleMatrixPrimeDef _ →
        T.symm (infPlaceMatrixDef_4 (fun _ : Fin 8 => U) (T a)) - a ∈ submoduleMatrixPrimeDef _ := by
  obtain ⟨k₁, m, m0, k₂⟩ := h.ker
  have t := X.IsIntegralExistsPred.matrixDef_210 2 le_rfl
  obtain ⟨c, hc⟩ : ∃ c, c = m * (m * 8) := ⟨_, rfl⟩
  have c0 : c ≠ 0 := by rw [hc]; positivity
  refine ⟨c, c0, fun N U ⟨d, hd⟩ u a ha => ?_⟩
  have lv : ∀ {j : ℕ} {a}, j ∣ c → π (j • a) = 0 → π (N • a) = 0 := fun ⟨i, p⟩ q => by
    rw [hd, p, mul_assoc, mul_comm, mul_smul, map_nsmul, q, smul_zero]
  have l1 : ∀ {a}, π a = 0 → π (N • a) = 0 := fun q => by rw [map_nsmul, q, smul_zero]
  have u1 : ∀ {a}, π a = 0 → π (U a) = 0 := fun q => by rw [← (u _ (l1 q)).1, q, smul_zero]
  have h_step_hyp_22606 : ∀ a, π (8 • a) = 0 → π (U a - a) = 0 := fun a q => by
    rw [map_sub, ← (u _ (lv ⟨m * m, by rw [hc]; ring⟩ q)).1, f.1 _ (map_nsmul π 8 a ▸ q), sub_self]
  obtain ⟨y, hy⟩ : ∃ y : WittSubspaceStruct296 (Fin g) →ₗ[ℚ] WittSubspaceStruct296 (Fin g), ∀ a, y (8 • a) = U a - a :=
    ⟨(8 : ℚ)⁻¹ • (U - LinearMap.id), fun a => by
      rw [map_nsmul, LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
      norm_num⟩
  convert z.keep y (fun x q => ?_) (fun x q b hb => ?_) _ ha using 1
  · refine T.injective (matrix_linear_eq_lem_9212 fun i => ?_)
    rw [map_sub, T.apply_symm_apply, T.apply_symm_apply, map_sub, matrix_linear_eq_lem_5536,
      matrix_linear_eq_lem_5536, map_nsmul T,
      map_nsmul (IsMatrixLinearEqPred254 i), hy]
  · obtain ⟨x, rfl⟩ := matrix_linear_exists_lem_1340 (m := 8) (by decide) x
    exact hy x ▸ h_step_hyp_22606 x q
  obtain ⟨x, rfl⟩ := matrix_linear_exists_lem_1340 (m := 8) (by decide) x
  have x1 : π (c • x) = 0 := by
    rw [hc, mul_smul, mul_smul]
    exact k₂ _ (matrix_linear_mem_lem_728 fun w p => by
      simpa only [matrix_linear_exists_lem_684, map_nsmul, LinearMap.smul_apply,
        smul_comm m 8] using q _ (k₂ w p))
  obtain ⟨b, rfl⟩ := matrix_linear_exists_lem_1340 c0 b
  have mvpoly_poly_eq_lem_1986 : c • γ⁻¹ • π b = 0 := by rw [← smul_comm, ← map_nsmul, hb, smul_zero]
  obtain ⟨s, hs⟩ := h.combinatorics_graph_eq_lem_462 _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨c, Nat.pos_of_ne_zero c0, mvpoly_poly_eq_lem_1986⟩)
  rw [← hs, ← map_nsmul] at mvpoly_poly_eq_lem_1986
  have abelianHeightsDef_260 : π (b - U s) = 0 := by
    rw [map_sub, ← (u _ (lv dvd_rfl mvpoly_poly_eq_lem_1986)).1, hs, smul_inv_smul, sub_self]
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := matrix_linear_exists_lem_1340 (m := 8) (by decide) (c • s)
  obtain ⟨z₁, e₁⟩ := complex_analytic_eq_lem_670 (k₁ (u1 x1)) (k₁ abelianHeightsDef_260)
  obtain ⟨z₂, e₂⟩ := complex_analytic_eq_lem_670 (k₁ x1) (k₁ abelianHeightsDef_260)
  obtain ⟨z₃, e₃⟩ := q _ (h_step_hyp_22606 v (core_arithmetic_eq_lem_15176 ▸ mvpoly_poly_eq_lem_1986))
  obtain ⟨h_le_hyp_1426, e₄⟩ := q _ mvpoly_poly_eq_lem_1986
  have e₅ := (u x (lv dvd_rfl x1)).2 _ (l1 mvpoly_poly_eq_lem_1986)
  have e₆ : wittSubspaceDef_194 x (c • s) = h_le_hyp_1426 * (1 / 8) := by
    rw [← e₄, matrix_linear_exists_lem_684 (8 • x), map_nsmul (matrixLinearDef_1084 _), LinearMap.smul_apply,
      nsmul_eq_mul, matrix_linear_exists_lem_684]
    ring
  rw [e₆, (complex_analytic_ne_zero_lem_28 t _ _).1, map_zpow₀, f.2, ← (complex_analytic_ne_zero_lem_28 t _ _).1,
    ← e₆] at e₅
  have e₇ : ε (wittSubspaceDef_194 (U x) (U (c • s)) - wittSubspaceDef_194 x (c • s)) = 1 :=
    mul_right_cancel₀ (complex_analytic_ne_zero_lem_28 t 0 _).2
    (by rw [← t.add, sub_add_cancel, one_mul, e₅])
  obtain ⟨h_le_hyp_2404, e₈⟩ := (matrix_linear_ne_zero_lem_216 _).1 ((X.finrankDef_12.ex _).symm.trans (by
    rw [two_mul, t.add, e₇, one_mul, map_one]))
  have h_eq_hyp_4348 := congrArg (fun w => wittSubspaceDef_194 x (U w - w)) core_arithmetic_eq_lem_15176
  refine ⟨z₁ - z₂ - z₃ + h_le_hyp_2404, ?_⟩
  simp only [hy]
  simp only [matrix_linear_exists_lem_684, map_sub, map_nsmul, LinearMap.sub_apply,
    LinearMap.smul_apply] at e₁ e₂ e₃ e₈ h_eq_hyp_4348 ⊢
  simp only [nsmul_eq_mul] at e₁ e₂ e₃ e₈ h_eq_hyp_4348 ⊢
  push_cast at *
  linear_combination e₁ - e₂ - e₃ + e₈ - h_eq_hyp_4348

end ExplicitBounds.AbelianVariety.AbelianHeightsNs338

end

end
