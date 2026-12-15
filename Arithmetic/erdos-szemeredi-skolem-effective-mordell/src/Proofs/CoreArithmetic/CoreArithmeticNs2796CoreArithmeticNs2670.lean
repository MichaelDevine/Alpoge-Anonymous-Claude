import Proofs.TorusFourier.CoreArithmeticNs3620TorusFourierExists
import Proofs.MatrixLinear.CoreArithmeticNs3620MatrixLinearNs372
import Proofs.CoreArithmetic.CoreArithmeticNs3620MatrixLinearIff

open ArtinGaloisNs790 SchemesCurvesNs36 SchemesCurvesNs286.T CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 Matrix Module
noncomputable section
namespace CoreArithmeticNs1650.CoreArithmeticNs2796

variable {K M : AlgClosureLoc10} {A B C : SchemesCurvesNs602 K} {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers} {g : ℕ} {π : PolynomialRingsStruct384 (Fin g) →+ SchemesCurvesNs36.CoreArithmeticNs1034 A}
variable {n : Type} [Fintype n] [DecidableEq n]

abbrev CoreArithmeticNs2670 (n : Type) : Type := Σ _ : Fin 8, n

def LinearRecurrenceNs14 (L : AddSubgroup (PolynomialRingsStruct384 n)) (a : PolynomialRingsStruct384 n) : Prop := ∀ b ∈ L, ∃ z : ℤ, IsMatrixSumEqPred2 a b = z

structure CoreArithmeticNs1934 (L : AddSubgroup (PolynomialRingsStruct384 n)) (T : PolynomialRingsStruct384 (CoreArithmeticNs2670 n) ≃ₗ[ℚ] PolynomialRingsStruct384 (CoreArithmeticNs2670 n)) (l : ℕ) : Prop where
  sp : ∀ a b, IsMatrixSumEqPred2 (T a) (T b) = IsMatrixSumEqPred2 a b
  ne : l ≠ 0
  low : ∀ a, (∀ i, matrix_linear_iff_of_submodule_lem_24 i (T a) ∈ L) → a ∈ MatrixLinearNs2444 _
  up : ∀ a ∈ MatrixLinearNs2444 _, ∀ i, l • matrix_linear_iff_of_submodule_lem_24 i (T a) ∈ L
  keep : ∀ y : PolynomialRingsStruct384 n →ₗ[ℚ] PolynomialRingsStruct384 n, (∀ a ∈ L, y a ∈ L) → (∀ a, LinearRecurrenceNs14 L a → LinearRecurrenceNs14 L (y a)) →
    ∀ a ∈ MatrixLinearNs2444 _, T.symm (coreArithmeticDef_856 (fun _ : Fin 8 => y) (T a)) ∈ MatrixLinearNs2444 _

def coreArithmeticDef_1094 : AddSubgroup ℚ where
  carrier := {x | ∃ z : ℤ, x = z}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨a, p⟩ ⟨b, q⟩ => ⟨a + b, by rw [p, q, Int.cast_add]⟩
  neg_mem' := fun ⟨a, p⟩ => ⟨-a, by rw [p, Int.cast_neg]⟩

def coreArithmeticDef_1548 (L : AddSubgroup (PolynomialRingsStruct384 n)) : AddSubgroup (PolynomialRingsStruct384 n) where
  carrier := {a | ∀ b ∈ L, coreArithmeticDef_1346 n a b ∈ coreArithmeticDef_1094}
  zero_mem' := fun _ _ => by rw [map_zero]; exact zero_mem _
  add_mem' := fun p q b m => by rw [map_add]; exact add_mem (p b m) (q b m)
  neg_mem' := fun p b m => by rw [map_neg]; exact neg_mem (p b m)

def sumMatrixDef_8 (A : Matrix (Fin 4) (Fin 4) ℤ) : (Fin 4 → PolynomialRingsStruct384 n) →ₗ[ℚ] Fin 4 → PolynomialRingsStruct384 n :=
  LinearMap.pi fun i => ∑ j, A i j • LinearMap.proj j

def matrixSumDef_38 : (Fin 4 → PolynomialRingsStruct384 n) →ₗ[ℚ] (Fin 4 → PolynomialRingsStruct384 n) →ₗ[ℚ] ℚ :=
  ∑ i, (coreArithmeticDef_1346 n).compl₁₂ (LinearMap.proj i) (LinearMap.proj i)

section
set_option linter.unusedSectionVars false
variable {G G' : AddSubgroup (PolynomialRingsStruct384 n)} {u v : Fin 4 → PolynomialRingsStruct384 n}

theorem sum_eq_of_matrix_lem_318 (A : Matrix (Fin 4) (Fin 4) ℤ) (u : Fin 4 → PolynomialRingsStruct384 n) (i) :
    sumMatrixDef_8 A u i = ∑ j, A i j • u j := by
  simp [sumMatrixDef_8]

theorem sum_eq_lem_1246 (u v : Fin 4 → PolynomialRingsStruct384 n) : matrixSumDef_38 u v = ∑ i, coreArithmeticDef_1346 n (u i) (v i) := by
  simp [matrixSumDef_38]

theorem matrix_eq_lem_1596 (u v : Fin 4 → PolynomialRingsStruct384 n) : matrixSumDef_38 u v = -matrixSumDef_38 v u := by
  rw [sum_eq_lem_1246, sum_eq_lem_1246, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => matrix_linear_iff_lem_1260 _ _

theorem core_arithmetic_eq_of_matrix_lem_330 (A : Matrix (Fin 4) (Fin 4) ℤ) (u v : Fin 4 → PolynomialRingsStruct384 n) :
    matrixSumDef_38 u (sumMatrixDef_8 A v) = matrixSumDef_38 (sumMatrixDef_8 Aᵀ u) v := by
  simp only [sum_eq_lem_1246, sum_eq_of_matrix_lem_318, map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply,
    transpose_apply]
  exact Finset.sum_comm

theorem core_arithmetic_eq_of_matrix_lem_460 {A A' : Matrix (Fin 4) (Fin 4) ℤ} {s : ℤ} (h : A * A' = s • 1)
    (u : Fin 4 → PolynomialRingsStruct384 n) : sumMatrixDef_8 A (sumMatrixDef_8 A' u) = s • u := by
  funext i
  have : ∀ k, ∑ j, A i j * A' j k = if i = k then s else 0 := fun k => by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun h i) k
  simp only [sum_eq_of_matrix_lem_318, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, this]
  simp

theorem core_arithmetic_mem_of_matrix_lem_56 (A : Matrix (Fin 4) (Fin 4) ℤ) (h : ∀ i, u i ∈ G) (i) : sumMatrixDef_8 A u i ∈ G :=
  sum_eq_of_matrix_lem_318 A u i ▸ sum_mem fun j _ => zsmul_mem (h j) _

theorem core_arithmetic_mem_lem_956 (h : ∀ i, u i ∈ coreArithmeticDef_1548 G) (h' : ∀ i, v i ∈ G) : matrixSumDef_38 u v ∈ coreArithmeticDef_1094 :=
  sum_eq_lem_1246 u v ▸ sum_mem fun i _ => h i _ (h' i)

theorem core_arithmetic_mem_lem_350 (h : ∀ i, u i ∈ G) (h' : ∀ i, v i ∈ coreArithmeticDef_1548 G) : matrixSumDef_38 u v ∈ coreArithmeticDef_1094 :=
  matrix_eq_lem_1596 u v ▸ neg_mem (core_arithmetic_mem_lem_956 h' h)

theorem core_arithmetic_mem_lem_198 (h : ∀ v : Fin 4 → PolynomialRingsStruct384 n, (∀ i, v i ∈ G) → matrixSumDef_38 u v ∈ coreArithmeticDef_1094) (i) : u i ∈ coreArithmeticDef_1548 G :=
  fun b m => by
    have := h (Pi.single i b) fun j => by
      rw [Pi.single_apply]
      split_ifs
      exacts [m, zero_mem _]
    rwa [sum_eq_lem_1246, Finset.sum_eq_single i (fun j _ c => by rw [Pi.single_eq_of_ne c, map_zero])
      (by simp), Pi.single_eq_same] at this

theorem core_arithmetic_mem_lem_476 {m : ℕ} (k : ∀ a ∈ MatrixLinearNs2444 n, m • a ∈ G) {a : PolynomialRingsStruct384 n} (h : a ∈ coreArithmeticDef_1548 G) : m • a ∈ MatrixLinearNs2444 n :=
  core_arithmetic_exists_lem_376 fun b q => by
    have := h _ (k b q)
    rw [map_nsmul] at this
    rw [core_arithmetic_exists_lem_688, map_nsmul]
    exact this

theorem core_arithmetic_mem_lem_946 (h : G ≤ MatrixLinearNs2444 n) {m : ℕ} (m0 : m ≠ 0) (k : ∀ a ∈ MatrixLinearNs2444 n, m • a ∈ G) {x : PolynomialRingsStruct384 n}
    (q : x ∈ coreArithmeticDef_1548 (coreArithmeticDef_1548 G)) : x ∈ G := by
  have c : ∀ y : PolynomialRingsStruct384 n, m • (m : ℚ)⁻¹ • y = y := fun y => by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 m0)]
  have := torus_fourier_mem_lem_2 m0 (Q := G.comap (nsmulAddMonoidHom m)) k (x := (m : ℚ)⁻¹ • x)
    (by rw [c]; exact core_arithmetic_exists_lem_376 fun b p => q b fun a r => sum_eq_zero_lem_48 p (h r)) fun b _ r => by
      have := q ((m : ℚ)⁻¹ • b) fun a p => by
        have := r ((m : ℚ)⁻¹ • a) (by change m • _ ∈ G; rwa [c]) (by rw [c]; exact h p)
        rw [core_arithmetic_exists_lem_688, map_smul] at this
        rw [map_smul]
        exact this
      rw [map_smul] at this
      rw [core_arithmetic_exists_lem_688, map_smul]
      exact this
  exact c x ▸ this

theorem core_arithmetic_mem_of_matrix_lem_48 (h : G ≤ MatrixLinearNs2444 n) {m : ℕ} (m0 : m ≠ 0) (k : ∀ a ∈ MatrixLinearNs2444 n, m • a ∈ G)
    {A : Matrix (Fin 4) (Fin 4) ℤ} {s : ℤ} (a₁ : A * Aᵀ = s • 1) (a₂ : Aᵀ * A = s • 1)
    (e : s + 1 = m * m) (u v : Fin 4 → PolynomialRingsStruct384 n) :
    ((∀ i, u i ∈ coreArithmeticDef_1548 G) ∧ ∀ i, (v - sumMatrixDef_8 A u) i ∈ G) ↔ ∀ u' v' : Fin 4 → PolynomialRingsStruct384 n,
      (∀ i, u' i ∈ coreArithmeticDef_1548 G) → (∀ i, (v' - sumMatrixDef_8 A u') i ∈ G) → matrixSumDef_38 u u' + matrixSumDef_38 v v' ∈ coreArithmeticDef_1094 := by
  have le : G ≤ coreArithmeticDef_1548 G := fun a p b q => sum_eq_zero_lem_48 (h p) (h q)
  have iso : ∀ u v : Fin 4 → PolynomialRingsStruct384 n, (∀ i, u i ∈ coreArithmeticDef_1548 G) → (∀ i, (v - sumMatrixDef_8 A u) i ∈ G) →
      ∀ u' v' : Fin 4 → PolynomialRingsStruct384 n, (∀ i, u' i ∈ coreArithmeticDef_1548 G) → (∀ i, (v' - sumMatrixDef_8 A u') i ∈ G) →
        matrixSumDef_38 u u' + matrixSumDef_38 v v' ∈ coreArithmeticDef_1094 := fun u v p q u' v' p' q' => by
    obtain ⟨w, rfl⟩ : ∃ w, v = sumMatrixDef_8 A u + w := ⟨v - sumMatrixDef_8 A u, by abel⟩
    obtain ⟨w', rfl⟩ : ∃ w', v' = sumMatrixDef_8 A u' + w' := ⟨v' - sumMatrixDef_8 A u', by abel⟩
    rw [add_sub_cancel_left] at q q'
    have b₁ : matrixSumDef_38 (m • u) (m • u') ∈ coreArithmeticDef_1094 :=
      sum_eq_lem_1246 (m • u) (m • u') ▸ sum_mem fun i _ => sum_eq_zero_lem_48 (core_arithmetic_mem_lem_476 k (p i)) (core_arithmetic_mem_lem_476 k (p' i))
    have b₂ := core_arithmetic_mem_lem_956 (core_arithmetic_mem_of_matrix_lem_56 A p) q'
    have b₃ := core_arithmetic_mem_lem_350 q (core_arithmetic_mem_of_matrix_lem_56 A p')
    have b₄ := core_arithmetic_mem_lem_956 (fun i => le (q i)) q'
    have h_le_hyp_11920 : matrixSumDef_38 (sumMatrixDef_8 A u) (sumMatrixDef_8 A u') = s * matrixSumDef_38 u u' := by
      rw [core_arithmetic_eq_of_matrix_lem_330, core_arithmetic_eq_of_matrix_lem_460 a₂, map_zsmul, LinearMap.smul_apply, zsmul_eq_mul]
    have e' : (s : ℚ) + 1 = m * m := by exact_mod_cast e
    convert add_mem (add_mem b₁ b₂) (add_mem b₃ b₄) using 1
    simp only [map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply, h_le_hyp_11920]
    simp only [nsmul_eq_mul]
    linear_combination matrixSumDef_38 u u' * e'
  refine ⟨fun p u' v' => iso u v p.1 p.2 u' v', fun p => ?_⟩
  have pu := core_arithmetic_mem_lem_198 (u := u) (G := G) fun x q => by
    simpa using p x 0 (fun i => le (q i)) fun i => by
      rw [zero_sub]
      exact neg_mem (core_arithmetic_mem_of_matrix_lem_56 A q i)
  have coreArithmeticDef_584 := core_arithmetic_mem_lem_198 (u := v) (G := G) fun x q => by
    simpa using p 0 x (fun i => zero_mem _) (by simpa using q)
  refine ⟨pu, fun i => ?_⟩
  have tensorPower : ∀ i, (v - sumMatrixDef_8 A u) i ∈ coreArithmeticDef_1548 G := fun i => sub_mem (coreArithmeticDef_584 i) (core_arithmetic_mem_of_matrix_lem_56 A pu i)
  have pt := core_arithmetic_mem_lem_198 (u := sumMatrixDef_8 Aᵀ (v - sumMatrixDef_8 A u)) (G := coreArithmeticDef_1548 G) fun x q => by
    have z : ∀ y : Fin 4 → PolynomialRingsStruct384 n, ∀ i, (sumMatrixDef_8 A y - sumMatrixDef_8 A y) i ∈ G := fun y i => by
      rw [sub_self]
      exact zero_mem _
    have := sub_mem (p x _ q (z x)) (iso u _ pu (z u) x _ q (z x))
    rwa [add_sub_add_left_eq_sub, ← LinearMap.sub_apply, ← map_sub, core_arithmetic_eq_of_matrix_lem_330] at this
  have := core_arithmetic_mem_of_matrix_lem_56 A (fun i => core_arithmetic_mem_lem_946 h m0 k (pt i)) i
  rw [core_arithmetic_eq_of_matrix_lem_460 a₁] at this
  have := sub_mem (k _ (core_arithmetic_mem_lem_476 k (tensorPower i))) this
  rwa [Pi.smul_apply, ← mul_smul, ← natCast_zsmul, ← sub_smul, Nat.cast_mul, ← e, add_sub_cancel_left,
    one_smul] at this

theorem matrix_exists_lem_250 {m : ℕ} (m0 : m ≠ 0) : ∃ (A : Matrix (Fin 4) (Fin 4) ℤ) (s : ℤ),
    A * Aᵀ = s • 1 ∧ Aᵀ * A = s • 1 ∧ s + 1 = m * m := by
  obtain ⟨a, b, c, d, e⟩ := Nat.sum_four_squares (m * m - 1)
  have := Nat.mul_pos (Nat.pos_of_ne_zero m0) (Nat.pos_of_ne_zero m0)
  refine ⟨!![a, -b, -c, -d; b, a, -d, c; c, d, a, -b; d, -c, b, a],
    a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2, ?_, ?_, by exact_mod_cast (by omega)⟩
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

end

end CoreArithmeticNs1650.CoreArithmeticNs2796

end
