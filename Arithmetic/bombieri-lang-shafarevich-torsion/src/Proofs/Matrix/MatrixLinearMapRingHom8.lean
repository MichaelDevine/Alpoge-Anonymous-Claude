import Proofs.NumberField.NumberFieldMatrixRingHomEq4
import Proofs.NumberField.NumberFieldMatrixFinrankDefs2
import Proofs.Matrix.MatrixLinearMapComplex17

open AuxNs1944 AuxNs372 aux_sym_2950.T AuxNs2092.K aux_sym_1701 aux_sym_9917 Matrix Module
noncomputable section
namespace aux_sym_4240.aux_sym_7528

variable {K M : AuxStruct297} {A B C : AuxNs4256 K} {e : aux_sym_4014 →+* ℂ} {ε : ℚ → aux_sym_4014} {g : ℕ} {π : aux_sym_9092 (Fin g) →+ AuxNs372.AuxStruct92 A}
variable {n : Type} [Fintype n] [DecidableEq n]

abbrev AuxNs4571 (n : Type) : Type := Σ _ : Fin 8, n

def aux_sym_574 (L : AddSubgroup (aux_sym_9092 n)) (a : aux_sym_9092 n) : Prop := ∀ b ∈ L, ∃ z : ℤ, aux_sym_4960 a b = z

structure aux_sym_5085 (L : AddSubgroup (aux_sym_9092 n)) (T : aux_sym_9092 (AuxNs4571 n) ≃ₗ[ℚ] aux_sym_9092 (AuxNs4571 n)) (l : ℕ) : Prop where
  sp : ∀ a b, aux_sym_4960 (T a) (T b) = aux_sym_4960 a b
  ne : l ≠ 0
  low : ∀ a, (∀ i, aux_sym_3763 i (T a) ∈ L) → a ∈ AuxStruct291 _
  up : ∀ a ∈ AuxStruct291 _, ∀ i, l • aux_sym_3763 i (T a) ∈ L
  keep : ∀ y : aux_sym_9092 n →ₗ[ℚ] aux_sym_9092 n, (∀ a ∈ L, y a ∈ L) → (∀ a, aux_sym_574 L a → aux_sym_574 L (y a)) →
    ∀ a ∈ AuxStruct291 _, T.symm (linearMapDef_36 (fun _ : Fin 8 => y) (T a)) ∈ AuxStruct291 _

def auxDef_5185 : AddSubgroup ℚ where
  carrier := {x | ∃ z : ℤ, x = z}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨a, p⟩ ⟨b, q⟩ => ⟨a + b, by rw [p, q, Int.cast_add]⟩
  neg_mem' := fun ⟨a, p⟩ => ⟨-a, by rw [p, Int.cast_neg]⟩

def auxDef_7380 (L : AddSubgroup (aux_sym_9092 n)) : AddSubgroup (aux_sym_9092 n) where
  carrier := {a | ∀ b ∈ L, linearMapDef_61 n a b ∈ auxDef_5185}
  zero_mem' := fun _ _ => by rw [map_zero]; exact zero_mem _
  add_mem' := fun p q b m => by rw [map_add]; exact add_mem (p b m) (q b m)
  neg_mem' := fun p b m => by rw [map_neg]; exact neg_mem (p b m)

def matrixLinearMapSumDef_2 (A : Matrix (Fin 4) (Fin 4) ℤ) : (Fin 4 → aux_sym_9092 n) →ₗ[ℚ] Fin 4 → aux_sym_9092 n :=
  LinearMap.pi fun i => ∑ j, A i j • LinearMap.proj j

def linearMapSumDef_10 : (Fin 4 → aux_sym_9092 n) →ₗ[ℚ] (Fin 4 → aux_sym_9092 n) →ₗ[ℚ] ℚ :=
  ∑ i, (linearMapDef_61 n).compl₁₂ (LinearMap.proj i) (LinearMap.proj i)

section
set_option linter.unusedSectionVars false
variable {G G' : AddSubgroup (aux_sym_9092 n)} {u v : Fin 4 → aux_sym_9092 n}

theorem sum_eq_of_matrix_lem_73 (A : Matrix (Fin 4) (Fin 4) ℤ) (u : Fin 4 → aux_sym_9092 n) (i) :
    matrixLinearMapSumDef_2 A u i = ∑ j, A i j • u j := by
  simp [matrixLinearMapSumDef_2]

theorem sum_eq_lem_436 (u v : Fin 4 → aux_sym_9092 n) : linearMapSumDef_10 u v = ∑ i, linearMapDef_61 n (u i) (v i) := by
  simp [linearMapSumDef_10]

theorem aux_eq_lem_8621 (u v : Fin 4 → aux_sym_9092 n) : linearMapSumDef_10 u v = -linearMapSumDef_10 v u := by
  rw [sum_eq_lem_436, sum_eq_lem_436, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => aux_eq_lem_16521 _ _

theorem eq_of_matrix_lem_324 (A : Matrix (Fin 4) (Fin 4) ℤ) (u v : Fin 4 → aux_sym_9092 n) :
    linearMapSumDef_10 u (matrixLinearMapSumDef_2 A v) = linearMapSumDef_10 (matrixLinearMapSumDef_2 Aᵀ u) v := by
  simp only [sum_eq_lem_436, sum_eq_of_matrix_lem_73, map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply,
    transpose_apply]
  exact Finset.sum_comm

theorem eq_of_matrix_lem_457 {A A' : Matrix (Fin 4) (Fin 4) ℤ} {s : ℤ} (h : A * A' = s • 1)
    (u : Fin 4 → aux_sym_9092 n) : matrixLinearMapSumDef_2 A (matrixLinearMapSumDef_2 A' u) = s • u := by
  funext i
  have : ∀ k, ∑ j, A i j * A' j k = if i = k then s else 0 := fun k => by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun h i) k
  simp only [sum_eq_of_matrix_lem_73, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, this]
  simp

theorem mem_of_matrix_lem_46 (A : Matrix (Fin 4) (Fin 4) ℤ) (h : ∀ i, u i ∈ G) (i) : matrixLinearMapSumDef_2 A u i ∈ G :=
  sum_eq_of_matrix_lem_73 A u i ▸ sum_mem fun j _ => zsmul_mem (h j) _

theorem aux_mem_lem_1953 (h : ∀ i, u i ∈ auxDef_7380 G) (h' : ∀ i, v i ∈ G) : linearMapSumDef_10 u v ∈ auxDef_5185 :=
  sum_eq_lem_436 u v ▸ sum_mem fun i _ => h i _ (h' i)

theorem aux_mem_lem_675 (h : ∀ i, u i ∈ G) (h' : ∀ i, v i ∈ auxDef_7380 G) : linearMapSumDef_10 u v ∈ auxDef_5185 :=
  aux_eq_lem_8621 u v ▸ neg_mem (aux_mem_lem_1953 h' h)

theorem aux_mem_lem_376 (h : ∀ v : Fin 4 → aux_sym_9092 n, (∀ i, v i ∈ G) → linearMapSumDef_10 u v ∈ auxDef_5185) (i) : u i ∈ auxDef_7380 G :=
  fun b m => by
    have := h (Pi.single i b) fun j => by
      rw [Pi.single_apply]
      split_ifs
      exacts [m, zero_mem _]
    rwa [sum_eq_lem_436, Finset.sum_eq_single i (fun j _ c => by rw [Pi.single_eq_of_ne c, map_zero])
      (by simp), Pi.single_eq_same] at this

theorem aux_mem_lem_971 {m : ℕ} (k : ∀ a ∈ AuxStruct291 n, m • a ∈ G) {a : aux_sym_9092 n} (h : a ∈ auxDef_7380 G) : m • a ∈ AuxStruct291 n :=
  aux_mem_lem_743 fun b q => by
    have := h _ (k b q)
    rw [map_nsmul] at this
    rw [aux_eq_lem_8131, map_nsmul]
    exact this

theorem aux_mem_lem_1937 (h : G ≤ AuxStruct291 n) {m : ℕ} (m0 : m ≠ 0) (k : ∀ a ∈ AuxStruct291 n, m • a ∈ G) {x : aux_sym_9092 n}
    (q : x ∈ auxDef_7380 (auxDef_7380 G)) : x ∈ G := by
  have c : ∀ y : aux_sym_9092 n, m • (m : ℚ)⁻¹ • y = y := fun y => by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 m0)]
  have := aux_mem_lem_839 m0 (Q := G.comap (nsmulAddMonoidHom m)) k (x := (m : ℚ)⁻¹ • x)
    (by rw [c]; exact aux_mem_lem_743 fun b p => q b fun a r => aux_eq_lem_3110 p (h r)) fun b _ r => by
      have := q ((m : ℚ)⁻¹ • b) fun a p => by
        have := r ((m : ℚ)⁻¹ • a) (by change m • _ ∈ G; rwa [c]) (by rw [c]; exact h p)
        rw [aux_eq_lem_8131, map_smul] at this
        rw [map_smul]
        exact this
      rw [map_smul] at this
      rw [aux_eq_lem_8131, map_smul]
      exact this
  exact c x ▸ this

theorem iff_of_matrix_lem_40 (h : G ≤ AuxStruct291 n) {m : ℕ} (m0 : m ≠ 0) (k : ∀ a ∈ AuxStruct291 n, m • a ∈ G)
    {A : Matrix (Fin 4) (Fin 4) ℤ} {s : ℤ} (a₁ : A * Aᵀ = s • 1) (a₂ : Aᵀ * A = s • 1)
    (e : s + 1 = m * m) (u v : Fin 4 → aux_sym_9092 n) :
    ((∀ i, u i ∈ auxDef_7380 G) ∧ ∀ i, (v - matrixLinearMapSumDef_2 A u) i ∈ G) ↔ ∀ u' v' : Fin 4 → aux_sym_9092 n,
      (∀ i, u' i ∈ auxDef_7380 G) → (∀ i, (v' - matrixLinearMapSumDef_2 A u') i ∈ G) → linearMapSumDef_10 u u' + linearMapSumDef_10 v v' ∈ auxDef_5185 := by
  have le : G ≤ auxDef_7380 G := fun a p b q => aux_eq_lem_3110 (h p) (h q)
  have iso : ∀ u v : Fin 4 → aux_sym_9092 n, (∀ i, u i ∈ auxDef_7380 G) → (∀ i, (v - matrixLinearMapSumDef_2 A u) i ∈ G) →
      ∀ u' v' : Fin 4 → aux_sym_9092 n, (∀ i, u' i ∈ auxDef_7380 G) → (∀ i, (v' - matrixLinearMapSumDef_2 A u') i ∈ G) →
        linearMapSumDef_10 u u' + linearMapSumDef_10 v v' ∈ auxDef_5185 := fun u v p q u' v' p' q' => by
    obtain ⟨w, rfl⟩ : ∃ w, v = matrixLinearMapSumDef_2 A u + w := ⟨v - matrixLinearMapSumDef_2 A u, by abel⟩
    obtain ⟨w', rfl⟩ : ∃ w', v' = matrixLinearMapSumDef_2 A u' + w' := ⟨v' - matrixLinearMapSumDef_2 A u', by abel⟩
    rw [add_sub_cancel_left] at q q'
    have b₁ : linearMapSumDef_10 (m • u) (m • u') ∈ auxDef_5185 :=
      sum_eq_lem_436 (m • u) (m • u') ▸ sum_mem fun i _ => aux_eq_lem_3110 (aux_mem_lem_971 k (p i)) (aux_mem_lem_971 k (p' i))
    have b₂ := aux_mem_lem_1953 (mem_of_matrix_lem_46 A p) q'
    have b₃ := aux_mem_lem_675 q (mem_of_matrix_lem_46 A p')
    have b₄ := aux_mem_lem_1953 (fun i => le (q i)) q'
    have h_step_42786 : linearMapSumDef_10 (matrixLinearMapSumDef_2 A u) (matrixLinearMapSumDef_2 A u') = s * linearMapSumDef_10 u u' := by
      rw [eq_of_matrix_lem_324, eq_of_matrix_lem_457 a₂, map_zsmul, LinearMap.smul_apply, zsmul_eq_mul]
    have e' : (s : ℚ) + 1 = m * m := by exact_mod_cast e
    convert add_mem (add_mem b₁ b₂) (add_mem b₃ b₄) using 1
    simp only [map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply, h_step_42786]
    simp only [nsmul_eq_mul]
    linear_combination linearMapSumDef_10 u u' * e'
  refine ⟨fun p u' v' => iso u v p.1 p.2 u' v', fun p => ?_⟩
  have pu := aux_mem_lem_376 (u := u) (G := G) fun x q => by
    simpa using p x 0 (fun i => le (q i)) fun i => by
      rw [zero_sub]
      exact neg_mem (mem_of_matrix_lem_46 A q i)
  have aux_sym_2167 := aux_mem_lem_376 (u := v) (G := G) fun x q => by
    simpa using p 0 x (fun i => zero_mem _) (by simpa using q)
  refine ⟨pu, fun i => ?_⟩
  have aux_sym_9569 : ∀ i, (v - matrixLinearMapSumDef_2 A u) i ∈ auxDef_7380 G := fun i => sub_mem (aux_sym_2167 i) (mem_of_matrix_lem_46 A pu i)
  have pt := aux_mem_lem_376 (u := matrixLinearMapSumDef_2 Aᵀ (v - matrixLinearMapSumDef_2 A u)) (G := auxDef_7380 G) fun x q => by
    have z : ∀ y : Fin 4 → aux_sym_9092 n, ∀ i, (matrixLinearMapSumDef_2 A y - matrixLinearMapSumDef_2 A y) i ∈ G := fun y i => by
      rw [sub_self]
      exact zero_mem _
    have := sub_mem (p x _ q (z x)) (iso u _ pu (z u) x _ q (z x))
    rwa [add_sub_add_left_eq_sub, ← LinearMap.sub_apply, ← map_sub, eq_of_matrix_lem_324] at this
  have := mem_of_matrix_lem_46 A (fun i => aux_mem_lem_1937 h m0 k (pt i)) i
  rw [eq_of_matrix_lem_457 a₁] at this
  have := sub_mem (k _ (aux_mem_lem_971 k (aux_sym_9569 i))) this
  rwa [Pi.smul_apply, ← mul_smul, ← natCast_zsmul, ← sub_smul, Nat.cast_mul, ← e, add_sub_cancel_left,
    one_smul] at this

theorem matrix_eq_lem_279 {m : ℕ} (m0 : m ≠ 0) : ∃ (A : Matrix (Fin 4) (Fin 4) ℤ) (s : ℤ),
    A * Aᵀ = s • 1 ∧ Aᵀ * A = s • 1 ∧ s + 1 = m * m := by
  obtain ⟨a, b, c, d, e⟩ := Nat.sum_four_squares (m * m - 1)
  have := Nat.mul_pos (Nat.pos_of_ne_zero m0) (Nat.pos_of_ne_zero m0)
  refine ⟨!![a, -b, -c, -d; b, a, -d, c; c, d, a, -b; d, -c, b, a],
    a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2, ?_, ?_, by exact_mod_cast (by omega)⟩
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

end

end aux_sym_4240.aux_sym_7528

end
