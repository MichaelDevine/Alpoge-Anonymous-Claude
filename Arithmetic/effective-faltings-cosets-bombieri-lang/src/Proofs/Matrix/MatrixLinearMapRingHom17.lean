import Mathlib.NumberTheory.SumFourSquares
import Proofs.NumberField.NumberFieldMatrixSubmoduleEq6

section
open aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5210
open Matrix Module
noncomputable section
namespace aux_sym_4781.AuxNs6036.AuxNs4048

variable {K M : intermediateFieldDef_80} {A B C : AuxNs4790 K} {e : auxDef_6726 →+* ℂ} {ε : ℚ →
    auxDef_6726} {g : ℕ} {π : auxDef_12653 (Fin g) →+ auxDef_4766 A}
variable {n : Type} [Fintype n] [DecidableEq n]

abbrev auxDef_8038 (n : Type) : Type := Σ _ : Fin 8, n

def auxDef_10490 (L : AddSubgroup (auxDef_12653 n)) (a : auxDef_12653 n) : Prop :=
  ∀ b ∈ L, ∃ z : ℤ, auxDef_2073 a b = z

structure AuxNs582 (L : AddSubgroup (auxDef_12653 n))
    (T : auxDef_12653 (auxDef_8038 n) ≃ₗ[ℚ] auxDef_12653 (auxDef_8038 n)) (l : ℕ) : Prop where
  sp : ∀ a b, auxDef_2073 (T a) (T b) = auxDef_2073 a b
  ne : l ≠ 0
  low : ∀ a, (∀ i, linearMapDef_21 i (T a) ∈ L) → a ∈ auxDef_6338 _
  up : ∀ a ∈ auxDef_6338 _, ∀ i, l • linearMapDef_21 i (T a) ∈ L
  keep : ∀ y : auxDef_12653 n →ₗ[ℚ] auxDef_12653 n, (∀ a ∈ L, y a ∈ L) →
    (∀ a, auxDef_10490 L a → auxDef_10490 L (y a)) →
    ∀ a ∈ auxDef_6338 _, T.symm (linearMapDef_40 (fun _ : Fin 8 => y) (T a)) ∈ auxDef_6338 _

def auxDef_14164 : AddSubgroup ℚ where
  carrier := {x | ∃ z : ℤ, x = z}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨a, p⟩ ⟨b, q⟩ => ⟨a + b, by rw [p, q, Int.cast_add]⟩
  neg_mem' := fun ⟨a, p⟩ => ⟨-a, by rw [p, Int.cast_neg]⟩

def auxDef_7210 (L : AddSubgroup (auxDef_12653 n)) : AddSubgroup (auxDef_12653 n) where
  carrier := {a | ∀ b ∈ L, linearMapDef_89 n a b ∈ auxDef_14164}
  zero_mem' := fun _ _ => by rw [map_zero]; exact zero_mem _
  add_mem' := fun p q b m => by rw [map_add]; exact add_mem (p b m) (q b m)
  neg_mem' := fun p b m => by rw [map_neg]; exact neg_mem (p b m)

def matrixLinearMapSumDef (A : Matrix (Fin 4) (Fin 4) ℤ) :
    (Fin 4 → auxDef_12653 n) →ₗ[ℚ] Fin 4 → auxDef_12653 n :=
  LinearMap.pi fun i => ∑ j, A i j • LinearMap.proj j

def linearMapSumDef_4 : (Fin 4 → auxDef_12653 n) →ₗ[ℚ] (Fin 4 → auxDef_12653 n) →ₗ[ℚ] ℚ :=
  ∑ i, (linearMapDef_89 n).compl₁₂ (LinearMap.proj i) (LinearMap.proj i)

section
variable {G G' : AddSubgroup (auxDef_12653 n)} {u v : Fin 4 → auxDef_12653 n}

theorem sum_eq_of_matrix_lem_43 (A : Matrix (Fin 4) (Fin 4) ℤ) (u : Fin 4 → auxDef_12653 n) (i) :
    matrixLinearMapSumDef A u i = ∑ j, A i j • u j := by
  simp [matrixLinearMapSumDef]

theorem sum_eq_lem_903 (u v : Fin 4 → auxDef_12653 n) :
    linearMapSumDef_4 u v = ∑ i, linearMapDef_89 n (u i) (v i) := by
  simp [linearMapSumDef_4]

theorem aux_eq_lem_9549 (u v : Fin 4 → auxDef_12653 n) :
    linearMapSumDef_4 u v = -linearMapSumDef_4 v u := by
  rw [sum_eq_lem_903, sum_eq_lem_903, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => aux_eq_lem_7994 _ _

theorem eq_of_matrix_lem_603 (A : Matrix (Fin 4) (Fin 4) ℤ) (u v : Fin 4 →
    auxDef_12653 n) :
    linearMapSumDef_4 u (matrixLinearMapSumDef A v) = linearMapSumDef_4 (matrixLinearMapSumDef Aᵀ u) v := by
  simp only [sum_eq_lem_903, sum_eq_of_matrix_lem_43, map_sum, map_zsmul, LinearMap.sum_apply,
    LinearMap.smul_apply,
    transpose_apply]
  exact Finset.sum_comm

theorem eq_of_matrix_lem_523 {A A' : Matrix (Fin 4) (Fin 4) ℤ} {s : ℤ}
    (h : A * A' = s • 1)
    (u : Fin 4 → auxDef_12653 n) : matrixLinearMapSumDef A (matrixLinearMapSumDef A' u) = s • u := by
  funext i
  have : ∀ k, ∑ j, A i j * A' j k = if i = k then s else 0 := fun k => by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun h i) k
  simp only [sum_eq_of_matrix_lem_43, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, this]
  simp

theorem mem_of_matrix_lem_48 (A : Matrix (Fin 4) (Fin 4) ℤ) (h : ∀ i, u i ∈ G) (i) :
    matrixLinearMapSumDef A u i ∈ G :=
  sum_eq_of_matrix_lem_43 A u i ▸ sum_mem fun j _ => zsmul_mem (h j) _

theorem aux_mem_lem_1723 (h : ∀ i, u i ∈ auxDef_7210 G) (h' : ∀ i, v i ∈ G) :
    linearMapSumDef_4 u v ∈ auxDef_14164 :=
  sum_eq_lem_903 u v ▸ sum_mem fun i _ => h i _ (h' i)

theorem aux_mem_lem_2748 (h : ∀ i, u i ∈ G) (h' : ∀ i, v i ∈ auxDef_7210 G) :
    linearMapSumDef_4 u v ∈ auxDef_14164 :=
  aux_eq_lem_9549 u v ▸ neg_mem (aux_mem_lem_1723 h' h)

theorem aux_mem_lem_278 (h : ∀ v : Fin 4 → auxDef_12653 n, (∀ i, v i ∈ G) →
    linearMapSumDef_4 u v ∈ auxDef_14164) (i) : u i ∈ auxDef_7210 G :=
  fun b m => by
    have := h (Pi.single i b) fun j => by
      rw [Pi.single_apply]
      split_ifs
      exacts [m, zero_mem _]
    rwa [sum_eq_lem_903, Finset.sum_eq_single i (fun j _ c => by
      rw [Pi.single_eq_of_ne c, map_zero])
      (by simp), Pi.single_eq_same] at this

theorem aux_mem_lem_2708 {m : ℕ} (k : ∀ a ∈ auxDef_6338 n,
    m • a ∈ G) {a : auxDef_12653 n} (h : a ∈ auxDef_7210 G) : m • a ∈ auxDef_6338 n :=
  aux_mem_lem_724 fun b q => by
    have := h _ (k b q)
    rw [map_nsmul] at this
    rw [aux_eq_lem_7429, map_nsmul]
    exact this

theorem aux_mem_lem_2423 (h : G ≤ auxDef_6338 n) {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ a ∈ auxDef_6338 n, m • a ∈ G) {x : auxDef_12653 n}
    (q : x ∈ auxDef_7210 (auxDef_7210 G)) : x ∈ G := by
  have c : ∀ y : auxDef_12653 n, m • (m : ℚ)⁻¹ • y = y := fun y => by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 m0)]
  have := aux_mem_lem_794 m0 (Q := G.comap (nsmulAddMonoidHom m)) k
    (x := (m : ℚ)⁻¹ • x)
    (by
      rw [c]
      exact aux_mem_lem_724 fun b p => q b fun a r =>
        aux_eq_lem_8726 p (h r)) fun b _ r => by
      have := q ((m : ℚ)⁻¹ • b) fun a p => by
        have := r ((m : ℚ)⁻¹ • a) (by change m • _ ∈ G; rwa [c]) (by rw [c]; exact h p)
        rw [aux_eq_lem_7429, map_smul] at this
        rw [map_smul]
        exact this
      rw [map_smul] at this
      rw [aux_eq_lem_7429, map_smul]
      exact this
  exact c x ▸ this

theorem iff_of_matrix_lem_46 (h : G ≤ auxDef_6338 n) {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ a ∈ auxDef_6338 n, m • a ∈ G)
    {A : Matrix (Fin 4) (Fin 4) ℤ} {s : ℤ} (a₁ : A * Aᵀ = s • 1) (a₂ : Aᵀ * A = s • 1)
    (e : s + 1 = m * m) (u v : Fin 4 → auxDef_12653 n) :
    ((∀ i, u i ∈ auxDef_7210 G) ∧ ∀ i, (v - matrixLinearMapSumDef A u) i ∈ G) ↔ ∀ u' v' : Fin 4 →
      auxDef_12653 n,
      (∀ i, u' i ∈ auxDef_7210 G) → (∀ i, (v' - matrixLinearMapSumDef A u') i ∈ G) →
        linearMapSumDef_4 u u' + linearMapSumDef_4 v v' ∈ auxDef_14164 := by
  have le : G ≤ auxDef_7210 G :=
    fun a p b q => aux_eq_lem_8726 (h p) (h q)
  have iso : ∀ u v : Fin 4 → auxDef_12653 n, (∀ i, u i ∈ auxDef_7210 G) →
    (∀ i, (v - matrixLinearMapSumDef A u) i ∈ G) →
      ∀ u' v' : Fin 4 → auxDef_12653 n, (∀ i, u' i ∈ auxDef_7210 G) →
        (∀ i, (v' - matrixLinearMapSumDef A u') i ∈ G) →
        linearMapSumDef_4 u u' + linearMapSumDef_4 v v' ∈ auxDef_14164 := fun u v p q u' v' p' q' => by
    obtain ⟨w, rfl⟩ : ∃ w, v = matrixLinearMapSumDef A u + w := ⟨v - matrixLinearMapSumDef A u, by abel⟩
    obtain ⟨w', rfl⟩ : ∃ w', v' = matrixLinearMapSumDef A u' + w' := ⟨v' - matrixLinearMapSumDef A u', by abel⟩
    rw [add_sub_cancel_left] at q q'
    have b₁ : linearMapSumDef_4 (m • u) (m • u') ∈ auxDef_14164 :=
      sum_eq_lem_903 (m • u) (m • u') ▸ sum_mem fun i _ =>
        aux_eq_lem_8726 (aux_mem_lem_2708 k
          (p i)) (aux_mem_lem_2708 k (p' i))
    have b₂ := aux_mem_lem_1723 (mem_of_matrix_lem_48 A p) q'
    have b₃ := aux_mem_lem_2748 q (mem_of_matrix_lem_48 A p')
    have b₄ := aux_mem_lem_1723 (fun i => le (q i)) q'
    have h_step_42786 : linearMapSumDef_4 (matrixLinearMapSumDef A u) (matrixLinearMapSumDef A u') = s * linearMapSumDef_4 u
      u' := by
      rw [eq_of_matrix_lem_603, eq_of_matrix_lem_523 a₂, map_zsmul,
        LinearMap.smul_apply, zsmul_eq_mul]
    have e' : (s : ℚ) + 1 = m * m := by exact_mod_cast e
    convert add_mem (add_mem b₁ b₂) (add_mem b₃ b₄) using 1
    simp only [map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply, h_step_42786]
    simp only [nsmul_eq_mul]
    linear_combination linearMapSumDef_4 u u' * e'
  refine ⟨fun p u' v' => iso u v p.1 p.2 u' v', fun p => ?_⟩
  have pu := aux_mem_lem_278 (u := u) (G := G) fun x q => by
    simpa using p x 0 (fun i => le (q i)) fun i => by
      rw [zero_sub]
      exact neg_mem (mem_of_matrix_lem_48 A q i)
  have aux_sym_2167 := aux_mem_lem_278 (u := v) (G := G) fun x q => by
    simpa using p 0 x (fun i => zero_mem _) (by simpa using q)
  refine ⟨pu, fun i => ?_⟩
  have aux_sym_9569 : ∀ i, (v - matrixLinearMapSumDef A u) i ∈ auxDef_7210 G :=
    fun i => sub_mem (aux_sym_2167 i) (mem_of_matrix_lem_48 A pu i)
  have pt := aux_mem_lem_278 (u := matrixLinearMapSumDef Aᵀ (v - matrixLinearMapSumDef A u))
    (G := auxDef_7210 G) fun x q => by
    have z : ∀ y : Fin 4 → auxDef_12653 n, ∀ i, (matrixLinearMapSumDef A y - matrixLinearMapSumDef A y) i ∈ G :=
      fun y i => by
      rw [sub_self]
      exact zero_mem _
    have := sub_mem (p x _ q (z x)) (iso u _ pu (z u) x _ q (z x))
    rwa [add_sub_add_left_eq_sub, ← LinearMap.sub_apply, ← map_sub,
      eq_of_matrix_lem_603] at this
  have := mem_of_matrix_lem_48 A (fun i => aux_mem_lem_2423 h m0 k (pt i)) i
  rw [eq_of_matrix_lem_523 a₁] at this
  have := sub_mem (k _ (aux_mem_lem_2708 k (aux_sym_9569 i))) this
  rwa [Pi.smul_apply, ← mul_smul, ← natCast_zsmul, ← sub_smul, Nat.cast_mul, ← e,
    add_sub_cancel_left,
    one_smul] at this

theorem matrix_eq_lem_253 {m : ℕ} (m0 : m ≠ 0) :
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

end aux_sym_4781.AuxNs6036.AuxNs4048

end

end

section
open aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5210
open Matrix Module
noncomputable section
namespace aux_sym_4781.AuxNs6036.AuxNs4048

variable {K M : intermediateFieldDef_80} {A B C : AuxNs4790 K} {e : auxDef_6726 →+* ℂ} {ε : ℚ →
    auxDef_6726} {g : ℕ} {X : MatrixRingHomComplexStruct2 M e ε (Fin g)}
  {π : auxDef_12653 (Fin g) →+ auxDef_4766 A}
variable {T : auxDef_12653 (auxDef_8038 (Fin g)) ≃ₗ[ℚ] auxDef_12653 (auxDef_8038 (Fin g))} {l : ℕ}

theorem AuxNs582.linear_map_ne_zero_lem_2 (h : AuxNs872 A X π)
    (z : AuxNs582 π.ker T l) {γ : auxDef_8156 K} (f : auxDef_1408 A ε γ) :
    ∃ c : ℕ, c ≠ 0 ∧ ∀ (N : ℕ) (U : auxDef_12653 (Fin g) →ₗ[ℚ] auxDef_12653 (Fin g)), c ∣ N →
      (∀ a, π (N • a) = 0 → γ • π a = π (U a) ∧
        ∀ b, π (N • b) = 0 → γ.1 (ε (auxDef_2073 a b)) = ε (auxDef_2073 (U a) (U b))) →
      ∀ a, 8 • a ∈ auxDef_6338 _ →
        T.symm (linearMapDef_40 (fun _ : Fin 8 => U) (T a)) - a ∈ auxDef_6338 _ := by
  obtain ⟨k₁, m, m0, k₂⟩ := h.ker
  have t := X.aux_sym_7835.aux_sym_2332 2 le_rfl
  obtain ⟨c, hc⟩ : ∃ c, c = m * (m * 8) := ⟨_, rfl⟩
  have c0 : c ≠ 0 := by rw [hc]; positivity
  refine ⟨c, c0, fun N U ⟨d, hd⟩ u a ha => ?_⟩
  have lv : ∀ {j : ℕ} {a}, j ∣ c → π (j • a) = 0 → π (N • a) = 0 := fun ⟨i, p⟩ q => by
    rw [hd, p, mul_assoc, mul_comm, mul_smul, map_nsmul, q, smul_zero]
  have l1 : ∀ {a}, π a = 0 → π (N • a) = 0 := fun q => by rw [map_nsmul, q, smul_zero]
  have u1 : ∀ {a}, π a = 0 → π (U a) = 0 := fun q => by rw [← (u _ (l1 q)).1, q, smul_zero]
  have h_step_19994 : ∀ a, π (8 • a) = 0 → π (U a - a) = 0 := fun a q => by
    rw [map_sub, ← (u _ (lv ⟨m * m, by rw [hc]; ring⟩ q)).1, f.1 _ (map_nsmul π 8 a ▸ q), sub_self]
  obtain ⟨y, hy⟩ : ∃ y : auxDef_12653 (Fin g) →ₗ[ℚ] auxDef_12653 (Fin g), ∀ a, y (8 • a) = U a - a :=
    ⟨(8 : ℚ)⁻¹ • (U - LinearMap.id), fun a => by
      rw [map_nsmul, LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
      norm_num⟩
  convert z.keep y (fun x q => ?_) (fun x q b hb => ?_) _ ha using 1
  · refine T.injective (aux_eq_lem_10814 fun i => ?_)
    rw [map_sub, T.apply_symm_apply, T.apply_symm_apply, map_sub, eq_of_linear_map_lem_35,
      eq_of_linear_map_lem_35, map_nsmul T,
      map_nsmul (linearMapDef_21 i), hy]
  · obtain ⟨x, rfl⟩ := aux_eq_lem_14413 (m := 8) (by decide) x
    exact hy x ▸ h_step_19994 x q
  obtain ⟨x, rfl⟩ := aux_eq_lem_14413 (m := 8) (by decide) x
  have x1 : π (c • x) = 0 := by
    rw [hc, mul_smul, mul_smul]
    exact k₂ _ (aux_mem_lem_724 fun w p => by
      simpa only [aux_eq_lem_7429, map_nsmul, LinearMap.smul_apply,
        smul_comm m 8] using q _ (k₂ w p))
  obtain ⟨b, rfl⟩ := aux_eq_lem_14413 c0 b
  have aux_sym_8407 : c • γ⁻¹ • π b = 0 := by rw [← smul_comm, ← map_nsmul, hb, smul_zero]
  obtain ⟨s, hs⟩ := h.aux_sym_1139 _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨c, Nat.pos_of_ne_zero c0, aux_sym_8407⟩)
  rw [← hs, ← map_nsmul] at aux_sym_8407
  have aux_sym_3055 : π (b - U s) = 0 := by
    rw [map_sub, ← (u _ (lv dvd_rfl aux_sym_8407)).1, hs, smul_inv_smul, sub_self]
  obtain ⟨v, aux_sym_6589⟩ := aux_eq_lem_14413 (m := 8) (by decide) (c • s)
  obtain ⟨z₁, e₁⟩ := aux_eq_lem_10841 (k₁ (u1 x1)) (k₁ aux_sym_3055)
  obtain ⟨z₂, e₂⟩ := aux_eq_lem_10841 (k₁ x1) (k₁ aux_sym_3055)
  obtain ⟨z₃, e₃⟩ := q _ (h_step_19994 v (aux_sym_6589 ▸ aux_sym_8407))
  obtain ⟨h_step_5260, e₄⟩ := q _ aux_sym_8407
  have e₅ := (u x (lv dvd_rfl x1)).2 _ (l1 aux_sym_8407)
  have e₆ : auxDef_2073 x (c • s) = h_step_5260 * (1 / 8) := by
    rw [← e₄, aux_eq_lem_7429 (8 • x), map_nsmul (linearMapDef_89 _), LinearMap.smul_apply,
      nsmul_eq_mul, aux_eq_lem_7429]
    ring
  rw [e₆, (aux_ne_zero_lem_350 t _ _).1, map_zpow₀, f.2, ← (aux_ne_zero_lem_350 t _ _).1,
    ← e₆] at e₅
  have e₇ : ε (auxDef_2073 (U x) (U (c • s)) - auxDef_2073 x (c • s)) = 1 :=
    mul_right_cancel₀ (aux_ne_zero_lem_350 t 0 _).2
    (by rw [← t.add, sub_add_cancel, one_mul, e₅])
  obtain ⟨h_step_8834, e₈⟩ := (aux_iff_lem_480 _).1 ((X.aux_sym_5355.ex _).symm.trans (by
    rw [two_mul, t.add, e₇, one_mul, map_one]))
  have h_step_24692 := congrArg (fun w => auxDef_2073 x (U w - w)) aux_sym_6589
  refine ⟨z₁ - z₂ - z₃ + h_step_8834, ?_⟩
  simp only [hy]
  simp only [aux_eq_lem_7429, map_sub, map_nsmul, LinearMap.sub_apply,
    LinearMap.smul_apply] at e₁ e₂ e₃ e₈ h_step_24692 ⊢
  simp only [nsmul_eq_mul] at e₁ e₂ e₃ e₈ h_step_24692 ⊢
  push_cast at *
  linear_combination e₁ - e₂ - e₃ + e₈ - h_step_24692

end aux_sym_4781.AuxNs6036.AuxNs4048

end

end
