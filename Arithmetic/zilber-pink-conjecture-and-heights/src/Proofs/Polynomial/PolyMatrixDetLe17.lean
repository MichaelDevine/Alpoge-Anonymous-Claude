import Mathlib
import Proofs.NumberField.NumberFieldMvpolyPoly139

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.M.AuxStruct4
open Matrix

section h_step_47727
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem card_sum_le_lem_49 {κ : Type} [Fintype κ] (a b : κ → ℤ) (B : ℕ) (ha : ∀ k, |a k| ≤ B)
    (hb : ∀ k, |b k| ≤ B) : |∑ k, a k * b k| ≤ ((Fintype.card κ * B * B : ℕ) : ℤ) := by
  calc |∑ k, a k * b k| ≤ ∑ k, |a k * b k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : κ, ((B : ℤ) * B) := by
        apply Finset.sum_le_sum; intro k _; rw [abs_mul]
        exact mul_le_mul (ha k) (hb k) (abs_nonneg _) (by positivity)
    _ = ((Fintype.card κ * B * B : ℕ) : ℤ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; push_cast; ring

def matrixDef_46 (v : ι → Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n × Fin n) ι ℤ := fun aux_sym_9366 i => v i aux_sym_9366.1 aux_sym_9366.2

def matrixDef_192 (T : Matrix (Fin n) (Fin n) ℤ) : Fin n × Fin n → ℤ := fun aux_sym_9366 => T aux_sym_9366.1 aux_sym_9366.2

theorem eq_of_matrix_lem_593 {α β : Type} [Fintype β] (M : Matrix α β ℤ) (w : β → ℤ) :
    M.map (Int.cast : ℤ → ℚ) *ᵥ (fun i => (w i : ℚ)) = fun i => ((M *ᵥ w) i : ℚ) := by
  funext i
  simp [mulVec, dotProduct]

theorem card_sum_ne_zero_of_matrix_lem (v : ι → Matrix (Fin n) (Fin n) ℤ) (T : Matrix (Fin n) (Fin n) ℤ) (B : ℕ)
    (aux_sym_6589 : ∀ i p q, |v i p q| ≤ B) (hT : ∀ p q, |T p q| ≤ B)
    (hli : LinearIndependent ℚ fun i => (v i).map (Int.cast : ℤ → ℚ))
    (hmem : T.map (Int.cast : ℤ → ℚ) ∈ Submodule.span ℚ (Set.range fun i => (v i).map (Int.cast : ℤ → ℚ))) :
    ∃ (d : ℤ) (N : ι → ℤ), d ≠ 0 ∧
      |d| ≤ (((Fintype.card ι).factorial * (n * n * B * B) ^ Fintype.card ι : ℕ) : ℤ) ∧
      (∀ i, |N i| ≤ (((Fintype.card ι).factorial * (n * n * B * B) ^ Fintype.card ι : ℕ) : ℤ)) ∧
      T.map (Int.cast : ℤ → ℚ) = ∑ i, ((N i : ℚ) / d) • (v i).map (Int.cast : ℤ → ℚ) := by
  classical
  set A : Matrix (Fin n × Fin n) ι ℤ := matrixDef_46 v with hA
  set G : Matrix ι ι ℤ := Aᵀ * A with hG
  set y : ι → ℤ := Aᵀ *ᵥ matrixDef_192 T with hy
  set aux_sym_1863 : Matrix (Fin n × Fin n) ι ℚ := A.map (Int.cast : ℤ → ℚ) with h_step_37499
  set aux_sym_3717 : Matrix ι ι ℚ := G.map (Int.cast : ℤ → ℚ) with h_step_17067
  have h_step_5078 : aux_sym_3717 = aux_sym_1863ᵀ * aux_sym_1863 := by
    rw [h_step_17067, hG, h_step_37499]
    ext i j
    simp [Matrix.mul_apply]
  obtain ⟨x₀, hx₀⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hmem
  have h_step_19579 : aux_sym_1863 *ᵥ x₀ = fun aux_sym_9366 => (matrixDef_192 T aux_sym_9366 : ℚ) := by
    funext aux_sym_9366
    have := congrFun (congrFun hx₀ aux_sym_9366.1) aux_sym_9366.2
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at this
    rw [show ((matrixDef_192 T aux_sym_9366 : ℤ) : ℚ) = ((T aux_sym_9366.1 aux_sym_9366.2 : ℤ) : ℚ) from rfl, ← this]
    simp [h_step_37499, hA, matrixDef_46, mulVec, dotProduct, mul_comm]
  have h_step_15781 : ∀ x : ι → ℚ, aux_sym_1863 *ᵥ x = 0 → x = 0 := by
    intro x hx
    have h0 : ∑ i, x i • (v i).map (Int.cast : ℤ → ℚ) = 0 := by
      ext p q
      have := congrFun hx (p, q)
      simpa [h_step_37499, hA, matrixDef_46, mulVec, dotProduct, Matrix.sum_apply, mul_comm] using this
    funext i
    exact (Fintype.linearIndependent_iff.1 hli) x h0 i
  have h_step_1398 : ∀ x : ι → ℚ, aux_sym_3717 *ᵥ x = 0 → x = 0 := by
    intro x hx
    apply h_step_15781
    have h1 : x ⬝ᵥ (aux_sym_3717 *ᵥ x) = 0 := by rw [hx, dotProduct_zero]
    rw [h_step_5078, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at h1
    exact dotProduct_self_eq_zero.1 h1
  have h_step_49406 : aux_sym_3717.det = ((G.det : ℤ) : ℚ) := by
    rw [h_step_17067]
    exact (RingHom.map_det (Int.castRingHom ℚ) G).symm
  have hd : G.det ≠ 0 := by
    intro h0
    have : aux_sym_3717.det = 0 := by rw [h_step_49406, h0, Int.cast_zero]
    obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 this
    exact hx0 (h_step_1398 x hx)
  have h_step_4260 : ∀ i j, |G i j| ≤ ((n * n * B * B : ℕ) : ℤ) := by
    intro i j
    have h := card_sum_le_lem_49 (fun aux_sym_9366 : Fin n × Fin n => A aux_sym_9366 i) (fun aux_sym_9366 => A aux_sym_9366 j) B
      (fun aux_sym_9366 => aux_sym_6589 i aux_sym_9366.1 aux_sym_9366.2) (fun aux_sym_9366 => aux_sym_6589 j aux_sym_9366.1 aux_sym_9366.2)
    have e : G i j = ∑ aux_sym_9366 : Fin n × Fin n, A aux_sym_9366 i * A aux_sym_9366 j := by simp [hG, Matrix.mul_apply]
    rw [e]; refine h.trans (le_of_eq ?_); simp [Fintype.card_prod, Fintype.card_fin]
  have hyb : ∀ i, |y i| ≤ ((n * n * B * B : ℕ) : ℤ) := by
    intro i
    have h := card_sum_le_lem_49 (fun aux_sym_9366 : Fin n × Fin n => A aux_sym_9366 i) (fun aux_sym_9366 => matrixDef_192 T aux_sym_9366) B
      (fun aux_sym_9366 => aux_sym_6589 i aux_sym_9366.1 aux_sym_9366.2) (fun aux_sym_9366 => hT aux_sym_9366.1 aux_sym_9366.2)
    have e : y i = ∑ aux_sym_9366 : Fin n × Fin n, A aux_sym_9366 i * matrixDef_192 T aux_sym_9366 := by simp [hy, mulVec, dotProduct]
    rw [e]; refine h.trans (le_of_eq ?_); simp [Fintype.card_prod, Fintype.card_fin]
  have aux_sym_6395 : ∀ M : Matrix ι ι ℤ, (∀ i j, |M i j| ≤ ((n * n * B * B : ℕ) : ℤ)) →
      |M.det| ≤ (((Fintype.card ι).factorial * (n * n * B * B) ^ Fintype.card ι : ℕ) : ℤ) := by
    intro M hM
    have h := Matrix.det_le (abv := AbsoluteValue.abs) hM
    simp only [AbsoluteValue.abs_apply, nsmul_eq_mul] at h
    refine h.trans (le_of_eq ?_); push_cast; ring
  have h_step_26332 : aux_sym_3717 *ᵥ x₀ = fun i => (y i : ℚ) := by
    rw [h_step_5078, ← mulVec_mulVec, h_step_19579, hy, ← eq_of_matrix_lem_593, h_step_37499, Matrix.transpose_map]
  have h_step_36781 : aux_sym_3717 *ᵥ (fun i => (cramer G y i : ℚ)) = (G.det : ℚ) • fun i => (y i : ℚ) := by
    rw [h_step_17067, eq_of_matrix_lem_593, mulVec_cramer]
    funext i; simp
  have h_step_2799 : (fun i => (cramer G y i : ℚ)) = (G.det : ℚ) • x₀ := by
    have h : aux_sym_3717 *ᵥ ((fun i => (cramer G y i : ℚ)) - (G.det : ℚ) • x₀) = 0 := by
      rw [mulVec_sub, mulVec_smul, h_step_36781, h_step_26332, sub_self]
    exact sub_eq_zero.1 (h_step_1398 _ h)
  have hd' : (G.det : ℚ) ≠ 0 := by exact_mod_cast hd
  have hx : ∀ i, x₀ i = (cramer G y i : ℚ) / G.det := by
    intro i
    have h := congrFun h_step_2799 i
    simp only [Pi.smul_apply, smul_eq_mul] at h
    rw [eq_div_iff hd', h]; ring
  refine ⟨G.det, cramer G y, hd, aux_sym_6395 G h_step_4260, ?_, ?_⟩
  · intro i
    rw [cramer_apply]
    apply aux_sym_6395
    intro a b
    rw [updateCol_apply]
    split_ifs
    · exact hyb a
    · exact h_step_4260 a b
  · rw [← hx₀]
    exact Finset.sum_congr rfl fun i _ => by rw [hx i]

end h_step_47727

section aux_sym_8238
variable {n : ℕ}

def matrixDef_114 (γ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℚ := γ.1.map (Int.cast : ℤ → ℚ)

theorem aux_eq_lem_8068 (a b : GL (Fin n) ℤ) : matrixDef_114 (a * b) = matrixDef_114 a * matrixDef_114 b := by
  ext i j
  simp [matrixDef_114, Units.val_mul, Matrix.mul_apply]

theorem aux_eq_lem_13302 : matrixDef_114 (1 : GL (Fin n) ℤ) = 1 := by
  simp [matrixDef_114]

theorem aux_injective_lem_317 : Function.Injective (matrixDef_114 (n := n)) := by
  intro a b h
  apply Units.ext
  ext i j
  have := congrFun (congrFun h i) j
  simpa [matrixDef_114] using this

def listProdDef_7 (aux_sym_4746 : Set (GL (Fin n) ℤ)) (k : ℕ) : Set (GL (Fin n) ℤ) :=
  {γ | ∃ l : List (GL (Fin n) ℤ), (∀ g ∈ l, g ∈ aux_sym_4746) ∧ l.length ≤ k ∧ l.prod = γ}

def matrixSubmoduleDef_15 (aux_sym_4746 : Set (GL (Fin n) ℤ)) (k : ℕ) : Submodule ℚ (Matrix (Fin n) (Fin n) ℚ) :=
  Submodule.span ℚ (matrixDef_114 '' listProdDef_7 aux_sym_4746 k)

variable (aux_sym_4746 : Set (GL (Fin n) ℤ))

theorem aux_subset_lem_94 {k k' : ℕ} (h : k ≤ k') : listProdDef_7 aux_sym_4746 k ⊆ listProdDef_7 aux_sym_4746 k' := by
  rintro γ ⟨l, hl, hlen, rfl⟩
  exact ⟨l, hl, hlen.trans h, rfl⟩

theorem aux_mono_lem_38 : Monotone (matrixSubmoduleDef_15 aux_sym_4746) := fun _ _ h =>
  Submodule.span_mono (Set.image_mono (aux_subset_lem_94 aux_sym_4746 h))

theorem linear_map_comap_le_lem {g : GL (Fin n) ℤ} (hg : g ∈ aux_sym_4746) (k : ℕ) :
    matrixSubmoduleDef_15 aux_sym_4746 k ≤ (matrixSubmoduleDef_15 aux_sym_4746 (k + 1)).comap (LinearMap.mulLeft ℚ (matrixDef_114 g)) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨γ, ⟨l, hl, hlen, rfl⟩, rfl⟩
  show matrixDef_114 g * matrixDef_114 l.prod ∈ matrixSubmoduleDef_15 aux_sym_4746 (k + 1)
  rw [← aux_eq_lem_8068]
  refine Submodule.subset_span ⟨g * l.prod, ⟨g :: l, ?_, by simpa using hlen, by simp⟩, rfl⟩
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact hg
  · exact hl x hx

theorem aux_le_lem_4496 (k : ℕ) (h : matrixSubmoduleDef_15 aux_sym_4746 (k + 1) ≤ matrixSubmoduleDef_15 aux_sym_4746 k) : matrixSubmoduleDef_15 aux_sym_4746 (k + 2) ≤ matrixSubmoduleDef_15 aux_sym_4746 (k + 1) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨γ, ⟨l, hl, hlen, rfl⟩, rfl⟩
  cases l with
  | nil => exact Submodule.subset_span ⟨1, ⟨[], by simp, by simp, rfl⟩, rfl⟩
  | cons g l' =>
    have hg : g ∈ aux_sym_4746 := hl g (List.mem_cons_self ..)
    have hl' : ∀ x ∈ l', x ∈ aux_sym_4746 := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hlen' : l'.length ≤ k + 1 := by simpa using hlen
    have hm : matrixDef_114 l'.prod ∈ matrixSubmoduleDef_15 aux_sym_4746 k := h (Submodule.subset_span ⟨l'.prod, ⟨l', hl', hlen', rfl⟩, rfl⟩)
    have := linear_map_comap_le_lem aux_sym_4746 hg k hm
    simpa [List.prod_cons, aux_eq_lem_8068] using this

theorem aux_le_lem_7931 (j : ℕ) (h : matrixSubmoduleDef_15 aux_sym_4746 (j + 1) ≤ matrixSubmoduleDef_15 aux_sym_4746 j) : ∀ m, j ≤ m → matrixSubmoduleDef_15 aux_sym_4746 m ≤ matrixSubmoduleDef_15 aux_sym_4746 j := by
  have hs : ∀ m, j ≤ m → matrixSubmoduleDef_15 aux_sym_4746 (m + 1) ≤ matrixSubmoduleDef_15 aux_sym_4746 m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact h
    | succ m _ ih => exact aux_le_lem_4496 aux_sym_4746 m ih
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact (hs m hm).trans ih

theorem aux_le_lem_3553 : ∃ j ≤ n * n, matrixSubmoduleDef_15 aux_sym_4746 (j + 1) ≤ matrixSubmoduleDef_15 aux_sym_4746 j := by
  by_contra hc
  push_neg at hc
  have key : ∀ j, j ≤ n * n + 1 → j ≤ Module.finrank ℚ (matrixSubmoduleDef_15 aux_sym_4746 j) := by
    intro j
    induction j with
    | zero => intro _; exact Nat.zero_le _
    | succ j ih =>
      intro hj
      have hlt : matrixSubmoduleDef_15 aux_sym_4746 j < matrixSubmoduleDef_15 aux_sym_4746 (j + 1) :=
        lt_of_le_not_ge (aux_mono_lem_38 aux_sym_4746 (Nat.le_succ j)) (hc j (by omega))
      have := Submodule.finrank_lt_finrank_of_lt hlt
      have := ih (by omega)
      omega
  have h1 := key (n * n + 1) le_rfl
  have h2 : Module.finrank ℚ (matrixSubmoduleDef_15 aux_sym_4746 (n * n + 1)) ≤ n * n := by
    have := Submodule.finrank_le (matrixSubmoduleDef_15 aux_sym_4746 (n * n + 1))
    simpa [Module.finrank_matrix] using this
  omega

theorem aux_le_lem_9772 (m : ℕ) : matrixSubmoduleDef_15 aux_sym_4746 m ≤ matrixSubmoduleDef_15 aux_sym_4746 (n * n) := by
  obtain ⟨j, hj, h⟩ := aux_le_lem_3553 aux_sym_4746
  rcases le_total m (n * n) with hm | hm
  · exact aux_mono_lem_38 aux_sym_4746 hm
  · exact (aux_le_lem_7931 aux_sym_4746 j h m (hj.trans hm)).trans (aux_mono_lem_38 aux_sym_4746 hj)

def subgroupListProdDef (hs : ∀ g ∈ aux_sym_4746, g⁻¹ ∈ aux_sym_4746) : Subgroup (GL (Fin n) ℤ) where
  carrier := {γ | ∃ l : List (GL (Fin n) ℤ), (∀ g ∈ l, g ∈ aux_sym_4746) ∧ l.prod = γ}
  mul_mem' := by
    rintro _ _ ⟨l, hl, rfl⟩ ⟨l', hl', rfl⟩
    refine ⟨l ++ l', ?_, by simp⟩
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hl x hx
    · exact hl' x hx
  one_mem' := ⟨[], by simp, rfl⟩
  inv_mem' := by
    rintro _ ⟨l, hl, rfl⟩
    refine ⟨(l.map (·⁻¹)).reverse, ?_, by simp [List.prod_inv_reverse]⟩
    intro x hx
    simp only [List.mem_reverse, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hs y (hl y hy)

theorem submodule_subgroup_le_lem (hs : ∀ g ∈ aux_sym_4746, g⁻¹ ∈ aux_sym_4746) :
    Submodule.span ℚ (matrixDef_114 '' (Subgroup.closure aux_sym_4746 : Set (GL (Fin n) ℤ))) ≤ matrixSubmoduleDef_15 aux_sym_4746 (n * n) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨γ, hγ, rfl⟩
  have hc : Subgroup.closure aux_sym_4746 ≤ subgroupListProdDef aux_sym_4746 hs :=
    (Subgroup.closure_le _).2 fun g hg => ⟨[g], by simpa using hg, by simp⟩
  obtain ⟨l, hl, rfl⟩ := hc hγ
  exact aux_le_lem_9772 aux_sym_4746 l.length (Submodule.subset_span ⟨l.prod, ⟨l, hl, le_rfl, rfl⟩, rfl⟩)

theorem prod_le_of_list_lem_2 (b : ℕ) (l : List (GL (Fin n) ℤ)) (hl : ∀ g ∈ l, ∀ i j, |g.1 i j| ≤ b) :
    ∀ i j, |l.prod.1 i j| ≤ (((n * b + 1) ^ l.length : ℕ) : ℤ) := by
  induction l with
  | nil =>
    intro i j
    by_cases h : i = j <;> simp [h]
  | cons g l ih =>
    intro i j
    have ih' := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hg := hl g (List.mem_cons_self ..)
    rw [List.prod_cons, Units.val_mul, Matrix.mul_apply]
    calc |∑ r, g.1 i r * l.prod.1 r j| ≤ ∑ r, |g.1 i r * l.prod.1 r j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r : Fin n, ((b : ℤ) * (((n * b + 1) ^ l.length : ℕ) : ℤ)) := by
          apply Finset.sum_le_sum; intro r _; rw [abs_mul]
          exact mul_le_mul (hg i r) (ih' r j) (abs_nonneg _) (by positivity)
      _ ≤ (((n * b + 1) ^ (g :: l).length : ℕ) : ℤ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, List.length_cons, pow_succ]
          push_cast
          have : (0 : ℤ) ≤ ((n : ℤ) * b + 1) ^ l.length := by positivity
          nlinarith

end aux_sym_8238

section Core
variable {n : ℕ}

theorem finset_sum_ne_zero_of_matrix_lem (aux_sym_4746 : Set (GL (Fin n) ℤ)) (hs : ∀ g ∈ aux_sym_4746, g⁻¹ ∈ aux_sym_4746) (b : ℕ)
    (hb : ∀ g ∈ aux_sym_4746, ∀ i j, |g.1 i j| ≤ b) (T : Matrix (Fin n) (Fin n) ℤ) (B : ℕ)
    (hT : ∀ i j, |T i j| ≤ B) (hB : (n * b + 1) ^ (n * n) ≤ B)
    (hmem : T.map (Int.cast : ℤ → ℚ) ∈
      Submodule.span ℚ (matrixDef_114 '' (Subgroup.closure aux_sym_4746 : Set (GL (Fin n) ℤ)))) :
    ∃ (s : Finset (GL (Fin n) ℤ)) (c : GL (Fin n) ℤ → ℚ), (∀ γ ∈ s, γ ∈ listProdDef_7 aux_sym_4746 (n * n) ∧
      ∃ d N : ℤ, d ≠ 0 ∧ |d| ≤ (((n * n).factorial * (n * n * B * B + 1) ^ (n * n) : ℕ) : ℤ) ∧
        |N| ≤ (((n * n).factorial * (n * n * B * B + 1) ^ (n * n) : ℕ) : ℤ) ∧ c γ = (N : ℚ) / d) ∧
      T.map (Int.cast : ℤ → ℚ) = ∑ γ ∈ s, c γ • matrixDef_114 γ := by
  classical
  have hW : T.map (Int.cast : ℤ → ℚ) ∈ matrixSubmoduleDef_15 aux_sym_4746 (n * n) := submodule_subgroup_le_lem aux_sym_4746 hs hmem
  obtain ⟨bs, hbs, h_step_26873, hli⟩ := exists_linearIndependent ℚ (matrixDef_114 '' listProdDef_7 aux_sym_4746 (n * n))
  haveI : Finite bs := hli.finite
  letI : Fintype bs := Fintype.ofFinite bs
  have hch : ∀ m : bs, ∃ γ, γ ∈ listProdDef_7 aux_sym_4746 (n * n) ∧ matrixDef_114 γ = m.1 := fun m => hbs m.2
  choose e he1 aux_sym_5187 using hch
  have h_step_24987 : Function.Injective e := by
    intro m m' h
    apply Subtype.ext
    rw [← aux_sym_5187 m, ← aux_sym_5187 m', h]
  set v : bs → Matrix (Fin n) (Fin n) ℤ := fun m => (e m).1 with aux_sym_6589
  have h_step_508 : (fun m => (v m).map (Int.cast : ℤ → ℚ)) = ((↑) : bs → Matrix (Fin n) (Fin n) ℚ) := by
    funext m; exact aux_sym_5187 m
  have h_step_39804 : LinearIndependent ℚ fun m => (v m).map (Int.cast : ℤ → ℚ) := by rw [h_step_508]; exact hli
  have h_step_22192 : T.map (Int.cast : ℤ → ℚ) ∈ Submodule.span ℚ (Set.range fun m => (v m).map (Int.cast : ℤ → ℚ)) := by
    rw [h_step_508, Subtype.range_coe, h_step_26873]; exact hW
  have hvb : ∀ m p q, |v m p q| ≤ B := by
    intro m p q
    obtain ⟨l, hl, hlen, hle⟩ := he1 m
    have h1 := prod_le_of_list_lem_2 b l (fun g hg => hb g (hl g hg)) p q
    rw [hle] at h1
    have h2 : (n * b + 1) ^ l.length ≤ (n * b + 1) ^ (n * n) := Nat.pow_le_pow_right (by omega) hlen
    calc |v m p q| ≤ (((n * b + 1) ^ l.length : ℕ) : ℤ) := h1
      _ ≤ (B : ℤ) := by exact_mod_cast h2.trans hB
  obtain ⟨d, N, hd, hdb, h_step_16038, hrep⟩ := card_sum_ne_zero_of_matrix_lem v T B hvb hT h_step_39804 h_step_22192
  have hk : Fintype.card bs ≤ n * n := by
    have := hli.fintype_card_le_finrank
    simpa [Module.finrank_matrix] using this
  have hH : (Fintype.card bs).factorial * (n * n * B * B) ^ Fintype.card bs ≤
      (n * n).factorial * (n * n * B * B + 1) ^ (n * n) := by
    apply Nat.mul_le_mul (Nat.factorial_le hk)
    calc (n * n * B * B) ^ Fintype.card bs ≤ (n * n * B * B + 1) ^ Fintype.card bs :=
          Nat.pow_le_pow_left (Nat.le_succ _) _
      _ ≤ (n * n * B * B + 1) ^ (n * n) := Nat.pow_le_pow_right (Nat.succ_pos _) hk
  have h_step_47210 : (((Fintype.card bs).factorial * (n * n * B * B) ^ Fintype.card bs : ℕ) : ℤ) ≤
      (((n * n).factorial * (n * n * B * B + 1) ^ (n * n) : ℕ) : ℤ) := by exact_mod_cast hH
  let c : GL (Fin n) ℤ → ℚ := fun γ => if h : ∃ m, e m = γ then (N h.choose : ℚ) / d else 0
  have hce : ∀ m, c (e m) = (N m : ℚ) / d := by
    intro m
    have h : ∃ m', e m' = e m := ⟨m, rfl⟩
    simp only [c, dif_pos h]
    rw [h_step_24987 h.choose_spec]
  refine ⟨Finset.univ.image e, c, ?_, ?_⟩
  · intro γ hγ
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.1 hγ
    exact ⟨he1 m, d, N m, hd, hdb.trans h_step_47210, (h_step_16038 m).trans h_step_47210, hce m⟩
  · rw [Finset.sum_image fun x _ y _ h => h_step_24987 h, hrep]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hce m, show (v m).map (Int.cast : ℤ → ℚ) = matrixDef_114 (e m) from rfl]

end Core

section Num

theorem aux_le_lem_4241 (z : ℕ) : 2 ^ z ≤ ack 3 z := by
  rw [ack_three]
  have h1 : 2 ^ (z + 3) = 8 * 2 ^ z := by ring
  have h2 : 1 ≤ 2 ^ z := Nat.one_le_two_pow
  omega

theorem aux_le_lem_5379 (x : ℕ) (hx : 10 ≤ x) : 3 * (x * x + 1) + 2 ≤ 2 ^ x := by
  induction x, hx using Nat.le_induction with
  | base => norm_num
  | succ x hx ih =>
    rw [pow_succ]
    nlinarith

theorem aux_le_lem_7336 (x : ℕ) (hx : 10 ≤ x) :
    (x * x).factorial * (x * x * ((x * x + 1) ^ (x * x)) * ((x * x + 1) ^ (x * x)) + 1) ^ (x * x) ≤
      ack 3 (ack 3 (ack 3 x)) := by
  set y := x * x + 1 with hy
  set B := y ^ (x * x) with hB
  have hy1 : 1 ≤ y := by omega
  have hxy : x * x ≤ y := by omega
  have hB1 : 1 ≤ B := Nat.one_le_pow _ _ hy1
  have h_step_19676 : B ≤ y ^ y := Nat.pow_le_pow_right hy1 hxy
  have h1 : x * x * B * B + 1 ≤ y ^ (2 * y + 1) := by
    have : x * x * B * B + 1 ≤ y * B * B := by
      have : 1 ≤ B * B := Nat.one_le_iff_ne_zero.2 (by positivity)
      nlinarith
    calc x * x * B * B + 1 ≤ y * B * B := this
      _ ≤ y * y ^ y * y ^ y := by gcongr
      _ = y ^ (2 * y + 1) := by ring
  have h2 : (x * x * B * B + 1) ^ (x * x) ≤ y ^ ((2 * y + 1) * y) := by
    calc (x * x * B * B + 1) ^ (x * x) ≤ (y ^ (2 * y + 1)) ^ (x * x) := Nat.pow_le_pow_left h1 _
      _ ≤ (y ^ (2 * y + 1)) ^ y := Nat.pow_le_pow_right (Nat.one_le_pow _ _ hy1) hxy
      _ = y ^ ((2 * y + 1) * y) := by rw [← pow_mul]
  have h3 : (x * x).factorial ≤ y ^ y :=
    (Nat.factorial_le_pow _).trans ((Nat.pow_le_pow_left hxy _).trans (Nat.pow_le_pow_right hy1 hxy))
  have h4 : (x * x).factorial * (x * x * B * B + 1) ^ (x * x) ≤ y ^ (y + (2 * y + 1) * y) := by
    rw [pow_add]; exact Nat.mul_le_mul h3 h2
  have h5 : y ^ (y + (2 * y + 1) * y) ≤ 2 ^ (y * (y + (2 * y + 1) * y)) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
  have aux_sym_10106 : y * (y + (2 * y + 1) * y) ≤ 2 ^ (3 * y + 2) := by
    have h_step_17688 : y ≤ 2 ^ y := (Nat.lt_two_pow_self).le
    have : y * (y + (2 * y + 1) * y) ≤ 4 * (y * y * y) := by nlinarith
    calc y * (y + (2 * y + 1) * y) ≤ 4 * (y * y * y) := this
      _ ≤ 4 * (2 ^ y * 2 ^ y * 2 ^ y) := by gcongr
      _ = 2 ^ (3 * y + 2) := by ring
  have h7 : 3 * y + 2 ≤ 2 ^ x := aux_le_lem_5379 x hx
  calc (x * x).factorial * (x * x * B * B + 1) ^ (x * x) ≤ 2 ^ (y * (y + (2 * y + 1) * y)) := h4.trans h5
    _ ≤ 2 ^ (2 ^ (2 ^ x)) := Nat.pow_le_pow_right (by norm_num)
        (aux_sym_10106.trans (Nat.pow_le_pow_right (by norm_num) h7))
    _ ≤ ack 3 (ack 3 (ack 3 x)) := by
        refine (aux_le_lem_4241 _).trans (ack_mono_right 3 ?_)
        refine (Nat.pow_le_pow_right (by norm_num) (aux_le_lem_4241 x)).trans ?_
        exact aux_le_lem_4241 _

end Num

section Final

theorem aux_lem_26879 (K : ℕ) (d N : ℤ) (hd : d ≠ 0) (h_step_2288 : |d| ≤ K) (aux_sym_1206 : |N| ≤ K) (hK : 1 ≤ K) :
    aux_sym_1701 K ((N : ℚ) / d) := by
  refine ⟨Polynomial.C d * Polynomial.X - Polynomial.C N, ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun P => Polynomial.coeff P 1) h
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_zero] at h1
    simp at h1
    exact hd h1
  · have : (Polynomial.C d * Polynomial.X - Polynomial.C N).natDegree ≤ 1 := by compute_degree
    omega
  · intro i
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    split_ifs with h1 h0
    · exact absurd (h1.symm.trans h0) (by norm_num)
    · simpa using h_step_2288
    · simpa using aux_sym_1206
    · simp
  · have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
    rw [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C]
    simp only [algebraMap_int_eq, eq_intCast]
    field_simp
    simp

theorem aux_le_lem_5017 (x : ℕ) : ack 3 (ack 3 (ack 3 x)) ≤ A 9 x := by
  have aux_sym_8526 : id ≤ ack 6 := fun y => (lt_ack_right 6 y).le
  have hm : Monotone (ack 6) := ack_mono_right 6
  have h3 : ack 3 (ack 3 (ack 3 x)) ≤ (ack 6)^[3] x := by
    show ack 3 (ack 3 (ack 3 x)) ≤ ack 6 (ack 6 (ack 6 x))
    calc ack 3 (ack 3 (ack 3 x)) ≤ ack 6 (ack 3 (ack 3 x)) := ack_mono_left _ (by norm_num)
      _ ≤ ack 6 (ack 6 (ack 3 x)) := hm (ack_mono_left _ (by norm_num))
      _ ≤ ack 6 (ack 6 (ack 6 x)) := hm (hm (ack_mono_left _ (by norm_num)))
  have e : (ack 6)^[9] x = (ack 6)^[3] ((ack 6)^[6] x) := by rw [← Function.iterate_add_apply]
  unfold A; rw [e]
  exact h3.trans (hm.iterate 3 (Function.id_le_iterate_of_id_le aux_sym_8526 6 x))

theorem aux_le_lem_5413 {F : ℕ → ℕ} (g : AuxStruct114 F) (y : ℕ) : y ≤ F y := by
  have aux_sym_8526 : id ≤ ack 6 := fun y => (lt_ack_right 6 y).le
  exact (Function.id_le_iterate_of_id_le aux_sym_8526 9 y).trans (g.le y)

theorem aux_le_lem_871 {F : ℕ → ℕ} (g : AuxStruct114 F) (R : ℕ) : F (F R) ≤ aux_sym_8270 F R := by
  have aux_sym_8526 : id ≤ F := fun y => aux_le_lem_5413 g y
  have e : F^[99] R = F^[97] (F^[2] R) := by rw [← Function.iterate_add_apply]
  unfold aux_sym_8270; rw [e]
  exact Function.id_le_iterate_of_id_le aux_sym_8526 97 _

theorem aux_lem_31162 (F G : ℕ → ℕ) (g : AuxStruct114 F) (hG : ∀ R, aux_sym_8270 F R ≤ G R) (red : auxDef_12687 F)
    (aux_sym_6542 : aux_sym_6671.AuxNs64.auxDef_5158) : auxDef_5158 G := by
  intro D M R hSd h_step_55136 hTi i
  obtain ⟨aux_sym_9862, h_step_11312, hy⟩ := hSd
  obtain ⟨hn, hc⟩ := h_step_11312
  have gen := (red D R ⟨aux_sym_9862, ⟨hn, hc⟩, hy⟩).2.2 M h_step_55136.1 h_step_55136.2.2
  have h_step_33415 : R ≤ F R := aux_le_lem_5413 g R
  have h_step_40006 : 10 ≤ F R := by unfold aux_sym_6058 at aux_sym_9862; omega
  have hnx : D.n ≤ F R := hn.trans h_step_33415
  let aux_sym_4746 : Set (aux_sym_6671.aux_sym_5527 D.n) := {γ | γ ∈ D.aux_sym_5807 M ∧ aux_sym_4990 (F R) γ}
  have hs : ∀ g ∈ aux_sym_4746, g⁻¹ ∈ aux_sym_4746 := fun g hg =>
    ⟨inv_mem hg.1, fun a b => ⟨(hg.2 a b).2, by simpa using (hg.2 a b).1⟩⟩
  have hb : ∀ g ∈ aux_sym_4746, ∀ a b, |g.1 a b| ≤ F R := fun g hg a b => (hg.2 a b).1
  have hT' : aux_sym_6671.ad D.L ℚ (Pi.single i 1) = (D.L.c i).map (Int.cast : ℤ → ℚ) := by
    first
    | simp [aux_sym_6671.ad, Pi.single_apply]
    | (unfold aux_sym_6671.ad; simp [Pi.single_apply])
  have hmem : (D.L.c i).map (Int.cast : ℤ → ℚ) ∈
      Submodule.span ℚ (matrixDef_114 '' (Subgroup.closure aux_sym_4746 : Set (aux_sym_6671.aux_sym_5527 D.n))) := by
    rw [← hT']
    refine Submodule.span_mono ?_ (aux_sym_6542 D M h_step_55136.1 h_step_55136.2.1 hTi (Pi.single i 1))
    first
    | exact Set.image_mono fun γ hγ => gen.1 hγ
    | (rintro _ ⟨γ, hγ, rfl⟩; exact ⟨γ, gen.1 hγ, rfl⟩)
  have hxx : F R ≤ F R * F R + 1 := by nlinarith
  have h_step_43167 : F R * F R + 1 ≤ (F R * F R + 1) ^ (F R * F R) :=
    Nat.le_self_pow (by positivity) _
  have h_step_44532 : ∀ p q, |D.L.c i p q| ≤ (((F R * F R + 1) ^ (F R * F R) : ℕ) : ℤ) := by
    intro p q
    have h1 : R ≤ (F R * F R + 1) ^ (F R * F R) := h_step_33415.trans (hxx.trans h_step_43167)
    exact (hc i p q).trans (by exact_mod_cast h1)
  have h_step_16121 : (D.n * F R + 1) ^ (D.n * D.n) ≤ (F R * F R + 1) ^ (F R * F R) := by
    have h1 : D.n * F R + 1 ≤ F R * F R + 1 := by have := Nat.mul_le_mul_right (F R) hnx; omega
    have h2 : D.n * D.n ≤ F R * F R := Nat.mul_le_mul hnx hnx
    exact (Nat.pow_le_pow_left h1 _).trans (Nat.pow_le_pow_right (by omega) h2)
  obtain ⟨s, c, aux_sym_9897, heq⟩ := finset_sum_ne_zero_of_matrix_lem aux_sym_4746 hs (F R) hb (D.L.c i) _ h_step_44532 h_step_16121 hmem
  set aux_sym_8115 := (F R * F R + 1) ^ (F R * F R) with h_step_56047
  have hH : (D.n * D.n).factorial * (D.n * D.n * aux_sym_8115 * aux_sym_8115 + 1) ^ (D.n * D.n) ≤ G R := by
    have h2 : D.n * D.n ≤ F R * F R := Nat.mul_le_mul hnx hnx
    have h3 : D.n * D.n * aux_sym_8115 * aux_sym_8115 + 1 ≤ F R * F R * aux_sym_8115 * aux_sym_8115 + 1 := by
      have := Nat.mul_le_mul_right aux_sym_8115 (Nat.mul_le_mul_right aux_sym_8115 h2); omega
    calc (D.n * D.n).factorial * (D.n * D.n * aux_sym_8115 * aux_sym_8115 + 1) ^ (D.n * D.n)
        ≤ (F R * F R).factorial * (F R * F R * aux_sym_8115 * aux_sym_8115 + 1) ^ (F R * F R) :=
          Nat.mul_le_mul (Nat.factorial_le h2)
            ((Nat.pow_le_pow_left h3 _).trans (Nat.pow_le_pow_right (by omega) h2))
      _ ≤ ack 3 (ack 3 (ack 3 (F R))) := aux_le_lem_7336 (F R) h_step_40006
      _ ≤ A 9 (F R) := aux_le_lem_5017 (F R)
      _ ≤ F (F R) := g.le (F R)
      _ ≤ aux_sym_8270 F R := aux_le_lem_871 g R
      _ ≤ G R := hG R
  have h_step_6656 : 1 ≤ (D.n * D.n).factorial * (D.n * D.n * aux_sym_8115 * aux_sym_8115 + 1) ^ (D.n * D.n) :=
    Nat.mul_pos (Nat.factorial_pos _) (pow_pos (Nat.succ_pos _) _)
  refine ⟨s, c, fun γ hγ => ?_, ?_⟩
  · obtain ⟨⟨l, hl, _, rfl⟩, d, N, hd, hdb, h_step_16038, h_step_34663⟩ := aux_sym_9897 γ hγ
    refine ⟨(D.aux_sym_5807 M).list_prod_mem fun g hg => (hl g hg).1, ?_⟩
    rw [h_step_34663]
    have h_step_21811 : ((((D.n * D.n).factorial * (D.n * D.n * aux_sym_8115 * aux_sym_8115 + 1) ^ (D.n * D.n) : ℕ) : ℤ)) ≤ (G R : ℤ) := by
      exact_mod_cast hH
    exact aux_lem_26879 (G R) d N hd (hdb.trans h_step_21811) (h_step_16038.trans h_step_21811) (h_step_6656.trans hH)
  · rw [hT', heq]
    rfl

theorem aux_lem_26259 (F : ℕ → ℕ) (g : AuxStruct114 F) (red : auxDef_12687 F) (aux_sym_6542 : aux_sym_6671.AuxNs64.auxDef_5158) : auxDef_5158 (aux_sym_8270 F) :=
  aux_lem_31162 F (aux_sym_8270 F) g (fun _ => le_rfl) red aux_sym_6542

end Final

end aux_sym_4729.M.AuxStruct4
