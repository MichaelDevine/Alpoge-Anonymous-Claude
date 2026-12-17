import Proofs.Matrix.MatrixTraceSubmoduleEq17

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.AuxNs5557
open Matrix aux_sym_2832 aux_sym_2832.aux_sym_2594 aux_sym_9078
open aux_sym_2832.aux_sym_7288 (aux_sym_9860)

theorem aux_lem_26281 (hA : aux_sym_2832.aux_sym_2594.auxDef_3277) : aux_sym_2832.aux_sym_2594.aux_sym_2246 := by
  intro g r
  obtain ⟨aux_sym_10311, h_step_54585⟩ := hA (Fin r) (Fin r)
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, m₀ = Fintype.card (aux_sym_6975 g) := ⟨_, rfl⟩
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℕ, k₁ = 2 * m₀ * m₀ + 3 + 2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = (r * r + 3 + 2 + k₁ * aux_sym_10311) * aux_sym_10311 + k₁ * aux_sym_10311 := ⟨_, rfl⟩
  refine ⟨c, ?_⟩
  intro U X hU
  obtain ⟨X₁, hX₁⟩ : ∃ X₁ : ℕ, X₁ = 2 * (m₀ * (m₀ * X * X)) + 1 := ⟨_, rfl⟩
  have h_step_11932 : 1 ≤ X₁ := by rw [hX₁]; exact Nat.le_add_left 1 _
  let S₀ : Set (Matrix (Fin r) (Fin r) ℤ) := {a | (∃ B B' : aux_sym_2832.aux_sym_8656 g r ℤ, B.map (Int.cast : ℤ → ℚ) ∈ U ∧
      B'.map (Int.cast : ℤ → ℚ) ∈ U ∧ (∀ i j, |B i j| ≤ X) ∧ (∀ i j, |B' i j| ≤ X) ∧ a = auxDef_6759 B B') ∨
      ∃ i j, a = aux_decl_436 i j}
  have h_step_11691 : ∀ a ∈ S₀, ∀ i j, |a i j| ≤ (X₁ : ℤ) := by
    rintro a (⟨B, B', -, -, hB, hB', rfl⟩ | ⟨i', j', rfl⟩) i j
    · have aux_sym_5952 : ∀ i j, |J (Fin g) ℤ i j| ≤ 1 := aux_le_lem_8947
      have h1 := aux_le_lem_4495 (B'ᵀ * J (Fin g) ℤ) B _ (X : ℤ)
        (aux_le_lem_4495 B'ᵀ (J (Fin g) ℤ) (X : ℤ) 1 (fun i j => hB' j i) aux_sym_5952) hB i j
      have h2 := aux_le_lem_4495 (Bᵀ * J (Fin g) ℤ) B' _ (X : ℤ)
        (aux_le_lem_4495 Bᵀ (J (Fin g) ℤ) (X : ℤ) 1 (fun i j => hB j i) aux_sym_5952) hB' i j
      rw [← hm₀] at h1 h2
      simp only [mul_one] at h1 h2
      have : (X₁ : ℤ) = 2 * ((m₀ : ℤ) * ((m₀ : ℤ) * (X : ℤ) * X)) + 1 := by rw [hX₁]; push_cast; ring
      rw [this, auxDef_6759, Matrix.sub_apply]
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · exact aux_le_lem_359 i' j' i j (by exact_mod_cast h_step_11932)
  obtain ⟨-, -, W, -, -, -, h_step_32015, hW, -, -⟩ := h_step_54585 X₁ S₀ 0 (fun i j => by simp) fun a ha =>
    ⟨h_step_11691 a ha, 1, 0, one_pos, h_step_11932, by simp⟩
  have h_step_32509 : ∀ χ' : Matrix (Fin r) (Fin r) ℤ, χ'.map (Int.cast : ℤ → ℚ) ∈ W → AuxNs2332 χ' U := by
    intro χ' hχ'
    rw [hW] at hχ'
    have hsym : χ'.IsSymm := Matrix.IsSymm.ext fun i j => by
      have h := hχ' (aux_decl_436 i j) (Or.inr ⟨i, j, rfl⟩)
      rw [sum_eq_of_matrix_lem_56] at h
      simp only [Matrix.map_apply] at h
      exact_mod_cast (sub_eq_zero.mp h).symm
    refine ⟨hsym, ?_⟩
    have hgen : ∀ w ∈ {A ∈ U | ∃ B : aux_sym_2832.aux_sym_8656 g r ℤ, (∀ i j, |B i j| ≤ X) ∧ B.map (Int.cast : ℤ → ℚ) = A},
        ∀ w' ∈ {A ∈ U | ∃ B : aux_sym_2832.aux_sym_8656 g r ℤ, (∀ i j, |B i j| ≤ X) ∧ B.map (Int.cast : ℤ → ℚ) = A},
        (χ'.map (Int.cast : ℤ → ℚ) * aux_sym_6869 w w').trace = 0 := by
      rintro _ ⟨hw, B, hB, rfl⟩ _ ⟨hw', B', hB', rfl⟩
      rw [← aux_eq_lem_1428, trace_eq_of_matrix_lem_14 _ hsym]
      have h := hχ' (auxDef_6759 B B') (Or.inl ⟨B, B', hw, hw', hB, hB', rfl⟩)
      simp only [Matrix.map_apply] at h ⊢
      exact (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _).trans h
    exact fun w hw w' hw' => trace_submodule_eq_zero_of_matrix_lem _ _ hgen w (hU hw) w' (hU hw')
  obtain ⟨χ, hχ, h_step_26873⟩ := aux_sym_425 W h_step_32015
  have h_step_13100 : ∀ l, (χ l).IsSymm := fun l => (h_step_32509 _ (hχ l).1).1
  have h_step_52999 : (X₁ + 2) ^ aux_sym_10311 ≤ (X + 2) ^ (k₁ * aux_sym_10311) := by
    rw [pow_mul]
    refine Nat.pow_le_pow_left ?_ aux_sym_10311
    rw [hX₁, hk₁]; exact aux_sym_1023 m₀ X
  refine ⟨χ, fun l => ⟨h_step_32509 _ (hχ l).1, fun i j => ?_⟩, ?_⟩
  · have h1 := (hχ l).2 i j
    have h2 : (X₁ + 2) ^ aux_sym_10311 ≤ (X + 2) ^ c :=
      h_step_52999.trans (Nat.pow_le_pow_right (by omega) (by rw [hc]; exact Nat.le_add_left _ _))
    calc |χ l i j| ≤ (((X₁ + 2) ^ aux_sym_10311 : ℕ) : ℤ) := h1
      _ ≤ (((X + 2) ^ c : ℕ) : ℤ) := by exact_mod_cast h2
      _ = ((X : ℤ) + 2) ^ c := by push_cast; ring
  intro s Y n hn h_step_55190 hs hXY hsY aux_sym_9300
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, N₁ = (X₁ + 2) ^ aux_sym_10311 := ⟨_, rfl⟩
  obtain ⟨X₂, hX₂⟩ : ∃ X₂ : ℕ, X₂ = r * r * (Y * N₁) + Y * Y + Y + 1 := ⟨_, rfl⟩
  have h_step_28201 : 1 ≤ X₂ := by rw [hX₂]; exact Nat.le_add_left 1 _
  have h_step_23926 : Y ≤ X₂ := by
    rw [hX₂]; exact (Nat.le_add_left Y _).trans (Nat.le_add_right _ 1)
  let S : Set (Matrix (Fin r) (Fin r) ℤ) := {A | (∃ b : Fin (r * r) → ℤ, (∀ j, |(b j : ℝ)| ≤ Y) ∧
      (∃ (e : ℕ) (a : Unit → ℤ), 0 < e ∧ (e : ℝ) ≤ Y ∧
        e • ((replicateRow Unit fun l => (n : ℂ) * ((χ l).map Int.cast * s).trace) *ᵥ fun j => (b j : ℂ)) =
          fun i => (a i : ℂ)) ∧ A = ∑ l, b l • χ l) ∨ ∃ i j, A = aux_decl_436 i j}
  have hS : ∀ A ∈ S, ∀ i j, |A i j| ≤ (X₂ : ℤ) := by
    rintro A (⟨b, hb, -, rfl⟩ | ⟨i', j', rfl⟩) i j
    · have h := sum_le_of_matrix_lem_23 b χ (Y : ℤ) (N₁ : ℤ) (fun l => by exact_mod_cast hb l)
        (fun l i j => by rw [hN₁]; exact_mod_cast (hχ l).2 i j) i j
      have : ((r * r : ℕ) : ℤ) * ((Y : ℤ) * N₁) ≤ X₂ := by
        exact_mod_cast (show r * r * (Y * N₁) ≤ X₂ by
          rw [hX₂]; exact ((Nat.le_add_right _ (Y * Y)).trans (Nat.le_add_right _ Y)).trans (Nat.le_add_right _ 1))
      exact h.trans this
    · exact aux_le_lem_359 i' j' i j (by exact_mod_cast h_step_28201)
  have h_step_35753 : ∀ A ∈ S, ∃ (e : ℕ) (z : ℤ), 0 < e ∧ e ≤ X₂ ∧ (e : ℂ) * ∑ i, ∑ j, (A i j : ℂ) * s i j = z := by
    rintro A (⟨b, -, ⟨e, a, he, h_step_52113, h_step_15935⟩, rfl⟩ | ⟨i, j, rfl⟩)
    · refine ⟨e * n, a (), Nat.mul_pos he hn, ?_, ?_⟩
      · have h_step_35689 : e ≤ Y := by exact_mod_cast h_step_52113
        calc e * n ≤ Y * Y := Nat.mul_le_mul h_step_35689 h_step_55190
          _ ≤ X₂ := by
            rw [hX₂]; exact ((Nat.le_add_left _ _).trans (Nat.le_add_right _ Y)).trans (Nat.le_add_right _ 1)
      · have h := congrFun h_step_15935 ()
        simp only [Pi.smul_apply, nsmul_eq_mul, Matrix.mulVec, dotProduct, Matrix.replicateRow_apply] at h
        rw [sum_lem_224, ← h]
        push_cast
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [trace_eq_of_matrix_lem_14 _ (h_step_13100 l)]
        ring
    · exact ⟨1, 0, one_pos, h_step_28201, by rw [sum_eq_of_matrix_lem_56, eq_of_matrix_lem_116 hs i j]; simp⟩
  obtain ⟨q, z, L, hq, hqb, hzb, h_step_32933, hL, aux_sym_2965, hK⟩ := h_step_54585 X₂ S s
    (fun i j => (hsY i j).trans (by exact_mod_cast h_step_23926)) (fun A hA => ⟨hS A hA, h_step_35753 A hA⟩)
  have h_step_4995 : (X₂ + 2) ^ aux_sym_10311 ≤ (Y + 2) ^ c := by
    have hN1 : 1 ≤ N₁ := by rw [hN₁]; exact Nat.one_le_pow _ _ (by omega)
    have h_step_21492 : N₁ ≤ (Y + 2) ^ (k₁ * aux_sym_10311) := by
      rw [hN₁]; exact h_step_52999.trans (Nat.pow_le_pow_left (by omega) _)
    have h1 : X₂ + 2 ≤ (Y + 2) ^ (r * r + 3 + 2 + k₁ * aux_sym_10311) := by
      rw [pow_add, hX₂]
      exact (aux_sym_6826 (r * r) Y N₁ hN1).trans (Nat.mul_le_mul le_rfl h_step_21492)
    calc (X₂ + 2) ^ aux_sym_10311 ≤ ((Y + 2) ^ (r * r + 3 + 2 + k₁ * aux_sym_10311)) ^ aux_sym_10311 := Nat.pow_le_pow_left h1 aux_sym_10311
      _ = (Y + 2) ^ ((r * r + 3 + 2 + k₁ * aux_sym_10311) * aux_sym_10311) := by rw [← pow_mul]
      _ ≤ (Y + 2) ^ c := Nat.pow_le_pow_right (by omega) (by rw [hc]; exact Nat.le_add_right _ _)
  have aux_sym_2439 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have h_step_55813 : ∀ i j, z j i = z i j := by
    intro i j
    have h := aux_sym_2965 (aux_decl_436 i j) (Or.inr ⟨i, j, rfl⟩)
    have h' : s i j + (z i j : ℂ) / q - (s j i + (z j i : ℂ) / q) = 0 :=
      (sum_eq_of_matrix_lem_56 (R := ℂ) i j (fun a b => s a b + (z a b : ℂ) / q)).symm.trans h
    rw [eq_of_matrix_lem_116 hs i j] at h'
    have h'' : (z i j : ℂ) / q = z j i / q := by linear_combination h'
    rw [div_left_inj' aux_sym_2439] at h''
    exact_mod_cast h''.symm
  refine ⟨q, z, L, hq, hqb.trans h_step_4995, fun i j => (hzb i j).trans (by exact_mod_cast h_step_4995),
    of_matrix_lem_315 h_step_32933 h_step_4995, ?_, ?_, ?_, ?_, ?_⟩
  · exact Matrix.IsSymm.ext fun i j => by simp only [aux_sym_8277, Matrix.smul_apply, Matrix.map_apply, h_step_55813 i j]
  · intro S' hS'
    exact Matrix.IsSymm.ext fun i j => by
      have h := (hL S').1 hS' (aux_decl_436 i j) (Or.inr ⟨i, j, rfl⟩)
      rw [sum_eq_of_matrix_lem_56] at h
      exact (sub_eq_zero.mp h).symm
  · intro w hw w' hw'
    refine (hL _).2 ?_
    rintro a (⟨b, -, -, rfl⟩ | ⟨i, j, rfl⟩)
    · rw [sum_lem_224]
      exact Finset.sum_eq_zero fun l _ => by
        rw [← trace_eq_of_matrix_lem_14 _ (h_step_13100 l), (h_step_32509 _ (hχ l).1).2 w hw w' hw', mul_zero]
    · rw [sum_eq_of_matrix_lem_56, eq_of_matrix_lem_116 (aux_lem_19593 w w') i j, sub_self]
  · have aux_sym_6188 : ∀ i j, (s + aux_sym_267 (aux_sym_4062 (aux_sym_8277 q z))) i j = s i j + (z i j : ℂ) / q := fun i j => by
      simp [aux_sym_267, aux_sym_4062, aux_sym_8277, div_eq_inv_mul]
    refine (hK ℂ _).2 fun a ha => ?_
    simp only [aux_sym_6188]
    exact aux_sym_2965 a ha
  · rintro χ' hP ⟨β, hβ⟩ S' hS'
    have hW' : χ'.map (Int.cast : ℤ → ℚ) ∈ W := by
      rw [hW]
      rintro a (⟨B, B', hw, hw', -, -, rfl⟩ | ⟨i, j, rfl⟩)
      · have := hP.2 _ hw _ hw'
        rw [← aux_eq_lem_1428, trace_eq_of_matrix_lem_14 _ hP.1] at this
        simp only [Matrix.map_apply] at this ⊢
        exact (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _).trans this
      · rw [sum_eq_of_matrix_lem_56]; simp only [Matrix.map_apply]; rw [eq_of_matrix_lem_116 hP.1 i j]; simp
    obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (h_step_26873 hW')
    obtain ⟨N, hN, m, hm⟩ := aux_lem_18546 t
    have h_step_53133 : ∀ i j, ∑ l, m l * χ l i j = (N : ℤ) * χ' i j := by
      intro i j
      have := congrFun (congrFun ht i) j
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at this
      have h2 : ((∑ l, m l * χ l i j : ℤ) : ℚ) = ((N * χ' i j : ℤ) : ℚ) := by
        push_cast
        simp only [← hm, mul_assoc, ← Finset.mul_sum, this]
      exact_mod_cast h2
    have h_step_1308 : ∀ (R : Type) [CommRing R] (i j : Fin r),
        (((∑ l, m l • χ l) i j : ℤ) : R) = (N : R) * (χ' i j : R) := by
      intro R _ i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [h_step_53133 i j]; push_cast; ring
    have key : ∑ l, (m l : ℂ) * ((χ l).map Int.cast * s).trace = (N : ℂ) * β := by
      have e1 : ∀ l, ((χ l).map (Int.cast : ℤ → ℂ) * s).trace = ∑ i, ∑ j, (χ l i j : ℂ) * s i j :=
        fun l => trace_eq_of_matrix_lem_14 _ (h_step_13100 l) s
      simp only [e1]
      rw [← sum_lem_224 m χ s, ← hβ, trace_eq_of_matrix_lem_14 _ hP.1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [h_step_1308 ℂ i j, mul_assoc]
    obtain ⟨q', hq', hmem⟩ := aux_sym_9300 m (by
      refine ⟨β.den, fun _ => n * N * β.num, β.den_pos, ?_⟩
      funext u
      simp only [Pi.smul_apply, nsmul_eq_mul, Matrix.mulVec, dotProduct, Matrix.replicateRow_apply]
      have e2 : ∑ x, (n : ℂ) * ((χ x).map Int.cast * s).trace * (m x : ℂ) =
          n * ∑ x, (m x : ℂ) * ((χ x).map Int.cast * s).trace := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
      rw [e2, key]
      have hb : ((β * β.den : ℚ) : ℂ) = ((β.num : ℚ) : ℂ) := by rw [Rat.mul_den_eq_num]
      push_cast at hb ⊢
      linear_combination ((n : ℂ) * N) * hb)
    have hz : ∑ l, (((q' • m) l : ℤ) : ℚ) * ∑ i, ∑ j, (χ l i j : ℚ) * S' i j = 0 :=
      Submodule.span_induction (p := fun x _ => ∑ l, ((x l : ℤ) : ℚ) * ∑ i, ∑ j, (χ l i j : ℚ) * S' i j = 0)
        (fun x hx => by
          obtain ⟨hxb, e, a, he, h_step_52113, h_step_15935⟩ := hx
          rw [← sum_lem_224 x χ S']
          exact (hL S').1 hS' _ (Or.inl ⟨x, hxb, ⟨e, a, he, h_step_52113, h_step_15935⟩, rfl⟩))
        (by simp)
        (fun x y _ _ hx hy => by
          simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib, hx, hy, add_zero])
        (fun c x _ hx => by
          simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, mul_assoc, ← Finset.mul_sum, hx, mul_zero])
        hmem
    simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, mul_assoc, ← Finset.mul_sum] at hz
    rw [← sum_lem_224 m χ S'] at hz
    simp only [h_step_1308 ℚ] at hz
    rw [trace_eq_of_matrix_lem_14 _ hP.1]
    simp only [mul_assoc, ← Finset.mul_sum] at hz
    rcases mul_eq_zero.1 hz with h | h
    · exact absurd (by exact_mod_cast h) hq'
    rcases mul_eq_zero.1 h with h | h
    · exact absurd (by exact_mod_cast h) hN.ne'
    exact h
