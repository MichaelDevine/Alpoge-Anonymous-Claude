import Proofs.NumberField.NumberFieldPlaceMvpoly138
import Proofs.NumberField.NumberFieldPlaceMvpoly144
import Proofs.NumberField.NumberFieldPlaceValuation21

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField Module aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.aux_sym_10058 aux_sym_5167.AuxNs108
open aux_sym_4157 (ht)

namespace AuxNs6795

theorem aux_mono_lem_145 : Monotone (aux_sym_6031 0) := fun a b h => by
  unfold aux_sym_6031
  exact Nat.pow_le_pow_left (by omega) _

theorem aux_le_lem_7640 (b : ℕ) : b ≤ aux_sym_6031 0 b := by
  unfold aux_sym_6031
  exact le_trans (by omega) (Nat.le_self_pow (by norm_num) (0 + b + 2))

theorem aux_le_lem_5421 {i j : ℕ} (b : ℕ) (h : i ≤ j) : (aux_sym_6031 0)^[i] b ≤ (aux_sym_6031 0)^[j] b :=
  Monotone.monotone_iterate_of_le_map aux_mono_lem_145 (aux_le_lem_7640 b) h

theorem aux_le_lem_3625 (g : ℕ) : (g + 1) ^ 3 ≤ aux_sym_6031 0 g := by
  unfold aux_sym_6031
  calc (g + 1) ^ 3 ≤ (0 + g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) _
    _ ≤ (0 + g + 2) ^ (0 + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem aux_le_lem_6827 (g : ℕ) : aux_sym_217 0 1 ((g + 1) ^ 3) ≤ (aux_sym_6031 0)^[10] g := by
  unfold aux_sym_217
  rw [show (9 : ℕ) ^ 1 = 9 by norm_num, Function.iterate_succ_apply]
  exact aux_mono_lem_145.iterate 9 (aux_le_lem_3625 g)

theorem aux_le_lem_7891 (X : ℕ) : X * (X * (X * (X + 1) + 1) + 2) ≤ aux_sym_6031 0 X := by
  unfold aux_sym_6031
  calc X * (X * (X * (X + 1) + 1) + 2) ≤ (0 + X + 2) ^ 4 := by ring_nf; nlinarith [Nat.zero_le X]
    _ ≤ (0 + X + 2) ^ (0 + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem aux_le_lem_4047 {k N g : ℕ} (hk : k ≤ g) (hN : N ≤ g) :
    k * (N * (aux_sym_217 0 1 ((g + 1) ^ 3) * (N + 1) + 1) + 2) ≤ aux_sym_217 0 2 g := by
  set X := (aux_sym_6031 0)^[10] g with hX
  have h_step_40088 : g ≤ X := aux_le_lem_5421 (i := 0) g (Nat.zero_le 10)
  have h₁ : aux_sym_217 0 1 ((g + 1) ^ 3) ≤ X := aux_le_lem_6827 g
  calc k * (N * (aux_sym_217 0 1 ((g + 1) ^ 3) * (N + 1) + 1) + 2)
      ≤ X * (X * (X * (X + 1) + 1) + 2) := by gcongr <;> omega
    _ ≤ aux_sym_6031 0 X := aux_le_lem_7891 X
    _ = (aux_sym_6031 0)^[11] g := (Function.iterate_succ_apply' _ _ _).symm
    _ ≤ aux_sym_217 0 2 g := aux_le_lem_5421 g (by norm_num)

theorem le_of_place_lem_19 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (t : 𝓞 F) :
    w (t : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one F (FinitePlace.maximalIdeal w) t

theorem exp_le_of_number_field_place_lem_2 {F : Type} [Field F] [NumberField F] (w : InfinitePlace F)
    (t : 𝓞 F) : w (t : F) ≤ Real.exp (aux_sym_349.aux_sym_2211 t) := by
  unfold aux_sym_349.aux_sym_2211
  rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _)), ← InfinitePlace.norm_embedding_eq]
  exact le_trans (norm_embedding_le_house _ _) (le_max_right _ _)

theorem aux_le_lem_9477 {F : Type} [Field F] [NumberField F] (a b : F) : ht (a / b) ≤ ht a + ht b := by
  unfold aux_sym_4157.ht
  rw [← add_div, div_eq_mul_inv a b]
  gcongr
  exact le_trans (Height.logHeight₁_mul_le _ _) (by rw [Height.logHeight₁_inv])

theorem le_of_number_field_lem_18 (F : Type) [Field F] [NumberField F] : 0 ≤ aux_sym_7889 F := by
  unfold aux_sym_7889
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hR : 0 ≤ numberFieldFinrankLogDef_102 F := by
    unfold numberFieldFinrankLogDef_102
    exact div_nonneg (Real.log_nonneg hD) (by positivity)
  linarith [Real.log_nonneg hd]

theorem aux_sym_6339 {F : Type} [Field F] [NumberField F] (a : F) : 0 ≤ ht a := by
  unfold aux_sym_4157.ht
  exact div_nonneg (Height.zero_le_logHeight₁ a) (Nat.cast_nonneg _)

end AuxNs6795

open AuxNs6795 in
theorem aux_lem_16124 : AuxNs6795 := by
  intro _ h_step_3041 h_step_20468 F _ _ k s r g 𝓛 c x V A J hk hs h_step_5822 hsr _ hV aux_sym_5952 h_step_41736
  by_contra hcon
  simp only [not_exists, not_le] at hcon
  apply h_step_41736
  have aux_sym_10693 : (k : ℝ) * (((s + r : ℕ) : ℝ) * ((aux_sym_217 0 1 ((g + 1) ^ 3) : ℕ) * ((s + r : ℕ) + 1) + 1)
      + 2) ≤ (aux_sym_217 0 2 g : ℕ) := by exact_mod_cast aux_le_lem_4047 h_step_5822 hsr
  have h_step_51548 : 0 < ((aux_sym_217 0 2 g : ℕ) : ℝ) := by
    have h₁ : 0 < aux_sym_6031 0 g := by unfold aux_sym_6031; positivity
    exact_mod_cast lt_of_lt_of_le h₁ (aux_le_lem_5421 (i := 1) g (by norm_num : 1 ≤ 9 ^ 2))
  set G : ℝ := ((aux_sym_217 0 2 g : ℕ) : ℝ) with h_step_15761
  set G₁ : ℝ := ((aux_sym_217 0 1 ((g + 1) ^ 3) : ℕ) : ℝ) with h_step_52391
  set N : ℝ := ((s + r : ℕ) : ℝ) with h_step_50861
  have hG₁ : 0 ≤ G₁ := Nat.cast_nonneg _
  have hN : 0 ≤ N := Nat.cast_nonneg _
  clear_value G G₁ N
  have hfe := le_of_number_field_lem_18 F
  have h_step_15177 : 1 ≤ aux_decl_136 c := by
    unfold aux_decl_136
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => aux_sym_6339 (c k)]
  rw [mul_add] at aux_sym_5952
  have h_step_50699 : G * aux_decl_136 c ≤ J := by nlinarith
  have h_step_2825 : G * aux_sym_7889 F ≤ J := by nlinarith
  have h_step_35628 : 0 ≤ J := by nlinarith
  have hS : G * ∑ l, ht (x l) ≤ N * J := by
    rw [Finset.mul_sum]
    calc ∑ l, G * ht (x l) ≤ ∑ _l : Fin s ⊕ Fin r, J := Finset.sum_le_sum fun l _ => (hcon l).le
      _ = N * J := by simp [h_step_50861]
  let i₀ : Fin s := ⟨0, hs⟩
  have hVl : ∀ l, ht (V i₀ l) ≤ G₁ * (aux_decl_136 c + ∑ l, ht (x l)) := by
    intro l
    have h := h_step_20468 ((g + 1) ^ 3) F (𝓛.γ ⊕ (Fin s ⊕ Fin r)) (Sum.elim c x) (V i₀ l) (hV i₀ l)
    rw [Fintype.sum_sum_type] at h
    simp only [Sum.elim_inl, Sum.elim_inr] at h
    rw [← h_step_52391] at h
    calc ht (V i₀ l) ≤ _ := h
      _ = G₁ * (aux_decl_136 c + ∑ l, ht (x l)) := by unfold aux_decl_136; ring
  have aux_sym_4173 : ∀ l, G * ht (V i₀ l / x l) ≤ (G₁ * (N + 1) + 1) * J := by
    intro l
    have h₁ := aux_le_lem_9477 (V i₀ l) (x l)
    have h₂ := hVl l
    have h₃ := (hcon l).le
    calc G * ht (V i₀ l / x l) ≤ G * (G₁ * (aux_decl_136 c + ∑ l, ht (x l)) + ht (x l)) := by
          gcongr; linarith
      _ = G₁ * (G * aux_decl_136 c + G * ∑ l, ht (x l)) + G * ht (x l) := by ring
      _ ≤ G₁ * (J + N * J) + J := by gcongr
      _ = (G₁ * (N + 1) + 1) * J := by ring
  have hsum : G * ∑ l, ht (V i₀ l / x l) ≤ N * ((G₁ * (N + 1) + 1) * J) := by
    rw [Finset.mul_sum]
    calc ∑ l, G * ht (V i₀ l / x l) ≤ ∑ _l : Fin s ⊕ Fin r, (G₁ * (N + 1) + 1) * J :=
          Finset.sum_le_sum fun l _ => aux_sym_4173 l
      _ = N * ((G₁ * (N + 1) + 1) * J) := by simp [h_step_50861]
  have hB : (k : ℝ) * (∑ l, ht (V i₀ l / x l) + 2 * aux_sym_7889 F) ≤ J := by
    have h_step_16681 : G * (∑ l, ht (V i₀ l / x l) + 2 * aux_sym_7889 F) ≤
        (N * (G₁ * (N + 1) + 1) + 2) * J := by
      calc G * (∑ l, ht (V i₀ l / x l) + 2 * aux_sym_7889 F)
          = G * ∑ l, ht (V i₀ l / x l) + 2 * (G * aux_sym_7889 F) := by ring
        _ ≤ N * ((G₁ * (N + 1) + 1) * J) + 2 * J := by gcongr
        _ = (N * (G₁ * (N + 1) + 1) + 2) * J := by ring
    have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    refine le_of_mul_le_mul_left ?_ h_step_51548
    calc G * ((k : ℝ) * (∑ l, ht (V i₀ l / x l) + 2 * aux_sym_7889 F))
        = k * (G * (∑ l, ht (V i₀ l / x l) + 2 * aux_sym_7889 F)) := by ring
      _ ≤ k * ((N * (G₁ * (N + 1) + 1) + 2) * J) := by gcongr
      _ = (k * (N * (G₁ * (N + 1) + 1) + 2)) * J := by ring
      _ ≤ G * J := by gcongr
  have h_step_23733 : ∑ l, ht (V i₀ l / x l) + 2 * aux_sym_7889 F ≤ J / k := by
    rw [le_div_iff₀ (by exact_mod_cast hk), mul_comm]
    exact hB
  obtain ⟨m, y, hm0, -, hy⟩ := h_step_3041 F (Fin s ⊕ Fin r) Finset.univ fun l => V i₀ l / x l
  have h_step_40667 : ∀ l, Matrix.vecMul (Pi.single i₀ (m : F)) V l / x l = (y l : F) := by
    intro l
    rw [Matrix.single_vecMul, (hy l (Finset.mem_univ _)).1]
    simp [Matrix.row, mul_div_assoc]
  refine ⟨Pi.single i₀ (m : F), ?_, ?_, ?_⟩
  · intro h
    apply hm0
    have h' := congr_fun h i₀
    simpa using h'
  · intro w
    refine ⟨0, by simp, fun l => ?_⟩
    rw [h_step_40667, zero_mul, sub_zero]
    exact le_of_place_lem_19 w _
  · intro w l
    rw [h_step_40667]
    exact le_trans (exp_le_of_number_field_place_lem_2 w _)
      (Real.exp_le_exp.mpr (le_trans (hy l (Finset.mem_univ _)).2 h_step_23733))

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField Module aux_sym_5167.V.AuxNs391 aux_sym_5167.aux_sym_10058 aux_sym_5167.AuxNs108
open aux_sym_4157 (ht)

private theorem aux_sym_6339 {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem aux_sym_5700 {K γ : Type} [Field K] [NumberField K] [Fintype γ] (c : γ → K) :
    0 ≤ aux_decl_136 c := by
  unfold aux_decl_136
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => aux_sym_6339 (c j)]

private theorem aux_le_lem_9731 (K : Type) [Field K] [NumberField K] : 0 ≤ numberFieldFinrankLogDef_102 K := by
  unfold numberFieldFinrankLogDef_102
  have hd : (1 : ℝ) ≤ |(discr K : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  exact div_nonneg (Real.log_nonneg hd) (Nat.cast_nonneg _)

private theorem le_of_number_field_lem_18 (K : Type) [Field K] [NumberField K] : 0 ≤ aux_sym_7889 K := by
  unfold aux_sym_7889
  linarith [Real.log_natCast_nonneg (finrank ℚ K), aux_le_lem_9731 K]

private theorem aux_le_lem_10651 (n : ℕ) : n ≤ (n + 1) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (Nat.le_succ n).trans (Nat.le_self_pow hn.ne' (n + 1))

private theorem aux_le_lem_3825 (k K s y : ℕ) :
    k ≤ 20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) := by
  have hX : 0 < 20 * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) := by
    have := (s + 2).factorial_pos
    positivity
  calc k = k * 1 := (mul_one k).symm
    _ ≤ k * (20 * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1)))) :=
        Nat.mul_le_mul_left k hX
    _ = 20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) := by ring

theorem aux_lem_3793 : AuxNs1026 := by
  intro F _ _ K k s r W T y g γ _ c J _ _ hK h_step_33947 hKW hT h_step_53399 aux_sym_5952
  refine ⟨(aux_le_lem_3825 k K s y).trans (hT.trans (h_step_33947.trans h_step_53399)),
    hK.trans ((aux_le_lem_10651 K).trans (hKW.trans h_step_53399)), ?_⟩
  exact (mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg (aux_sym_5700 c) (le_of_number_field_lem_18 F))).trans aux_sym_5952

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open Matrix

namespace AuxNs4746
variable {F : Type} [Field F] [NumberField F] {s r : ℕ}

theorem aux_sym_5048 (d : aux_sym_3910 F s r) (V : Matrix (Fin s) (Fin s ⊕ Fin r) F)
    (hx : ∀ l, d.x l ≠ 0) (hV : ∀ i j, V i (.inl j) = if i = j then 1 else 0)
    {C : Matrix (Fin s) (Fin s) F} (hC : C.det ≠ 0) (hν : d.ν = matrixDef_226 d.x V * C) :
    ((d.aux_sym_288 finSumFinEquiv.symm s).submatrix finSumFinEquiv.symm id).det ≠ 0 := by
  have h_step_8435 : ((d.aux_sym_288 finSumFinEquiv.symm s).submatrix finSumFinEquiv.symm id).submatrix
      finSumFinEquiv finSumFinEquiv = fromBlocks (diagonal (fun i => (d.x (.inl i))⁻¹) * C) 0
        (d.ν.submatrix Sum.inr id) 1 := by
    ext (a | m) (k | m')
    · simp [aux_sym_3910.aux_sym_288, hν, matrixDef_226, Matrix.mul_apply, hV, diagonal_apply, div_eq_inv_mul]
    · simp [aux_sym_3910.aux_sym_288]
    · simp [aux_sym_3910.aux_sym_288]
    · simp [aux_sym_3910.aux_sym_288, one_apply]
  rw [← det_submatrix_equiv_self finSumFinEquiv, h_step_8435, det_fromBlocks_zero₁₂, det_one, mul_one,
    det_mul, det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (hx _)) hC

theorem det_ne_zero_lem_31 (d : aux_sym_3910 F s r) {j : ℕ} (hj : j < s)
    {π : Fin (s + r) → Fin s ⊕ Fin r}
    (hπ : ((d.aux_sym_288 π (j + 1)).submatrix finSumFinEquiv.symm id).det ≠ 0) :
    ∃ π' : Fin (s + r) → Fin s ⊕ Fin r,
      ((d.aux_sym_288 π' j).submatrix finSumFinEquiv.symm id).det ≠ 0 := by
  set A := (d.aux_sym_288 π (j + 1)).submatrix finSumFinEquiv.symm id with hA
  set k : Fin (s + r) := ⟨j, by omega⟩ with hk
  obtain ⟨i, hi⟩ : ∃ i, A.adjugate k i ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    have h0 : A.adjugate.det = 0 := det_eq_zero_of_row_eq_zero k h
    rw [det_adjugate] at h0
    exact hπ (pow_eq_zero_iff'.mp h0).1
  refine ⟨Function.update π k (finSumFinEquiv.symm i), ?_⟩
  have hcol : (d.aux_sym_288 (Function.update π k (finSumFinEquiv.symm i)) j).submatrix
      finSumFinEquiv.symm id = A.updateCol k (Pi.single i 1) := by
    ext a c
    by_cases hc : c = k
    · subst hc
      simp [hk, aux_sym_3910.aux_sym_288, Pi.single_apply]
    · have hiff : ((c : ℕ) < j ∧ (c : ℕ) < s) ↔ ((c : ℕ) < j + 1 ∧ (c : ℕ) < s) := by
        have : (c : ℕ) ≠ j := fun h => hc (Fin.ext h)
        omega
      simp only [hA, submatrix_apply, aux_sym_3910.aux_sym_288, updateCol_ne hc,
        Function.update_of_ne hc, id, hiff]
  rw [hcol, ← cramer_apply, cramer_eq_adjugate_mulVec, mulVec_single_one]
  simpa using hi

end AuxNs4746

open AuxNs4746 in
theorem aux_lem_23121 : AuxNs4746 := by
  intro F _ _ s r d V hx hV ⟨C, hC, hν⟩
  have key : ∀ t ≤ s, ∃ π : Fin (s + r) → Fin s ⊕ Fin r,
      ((d.aux_sym_288 π (s - t)).submatrix finSumFinEquiv.symm id).det ≠ 0 := by
    intro t
    induction t with
    | zero => intro _; exact ⟨_, by simpa using aux_sym_5048 d V hx hV hC hν⟩
    | succ t ih =>
      intro ht
      obtain ⟨π, hπ⟩ := ih (by omega)
      rw [show s - t = s - (t + 1) + 1 by omega] at hπ
      exact det_ne_zero_lem_31 d (by omega) hπ
  choose π hπ using key
  refine ⟨fun j => if h : j ≤ s then π (s - j) (Nat.sub_le s j) else finSumFinEquiv.symm,
    fun j => ?_⟩
  have hj : (j : ℕ) ≤ s := Nat.lt_succ_iff.mp j.isLt
  simp only [hj, ↓reduceDIte]
  have h := hπ (s - j) (Nat.sub_le s j)
  rwa [Nat.sub_sub_self hj] at h

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField aux_sym_5167.AuxNs108 aux_sym_5167.AuxNs108.AuxNs3317

namespace AuxNs5225
variable {F ι : Type} [Field F] [Fintype ι] [DecidableEq ι]

def matrixDef_89 (i₀ : ι) (e : ι → ℤ) (u : F) : Matrix ι ι F :=
  Matrix.updateCol 1 i₀ fun l => if l = i₀ then u / e i₀ else -(e l : F) / e i₀

theorem matrix_eq_lem_269 (i₀ : ι) (a t : ι → F) (l : ι) :
    (Matrix.updateCol (1 : Matrix ι ι F) i₀ a).mulVec t l =
        (if l = i₀ then 0 else t l) + a l * t i₀ := by
  simp only [Matrix.mulVec, dotProduct, Matrix.updateCol_apply, Matrix.one_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    Finset.sum_congr rfl (g := fun k => if l = k then t k else 0) fun k hk => by
      simp [Finset.ne_of_mem_erase hk], Finset.sum_ite_eq]
  by_cases h : l = i₀ <;> simp [h, add_comm]

theorem matrix_eq_lem_28 {i₀ : ι} {e : ι → ℤ} {u : F} (he : (e i₀ : F) ≠ 0) (hu : u ≠ 0) :
    Matrix.updateCol (1 : Matrix ι ι F) i₀ (fun l => (e l : F) / u) * matrixDef_89 i₀ e u = 1 := by
  ext i j
  change (Matrix.updateCol (1 : Matrix ι ι F) i₀ _).mulVec (fun k => matrixDef_89 i₀ e u k j) i = _
  rw [matrix_eq_lem_269]
  by_cases hj : j = i₀
  · subst hj
    by_cases hi : i = j
    · subst hi
      simp [matrixDef_89]
      field_simp
    · simp [matrixDef_89, hi]
      field_simp
      ring
  · have hj' : i₀ ≠ j := Ne.symm hj
    by_cases hi : i = i₀ <;> simp [matrixDef_89, hi, hj, hj', Matrix.one_apply]

variable [NumberField F]

theorem eq_of_place_lem_13 {w : FinitePlace F} {y u : F} {k : ℤ} (hy : y ≠ 0) (hu : u ≠ 0)
    (aux_sym_1189 : order w u = 1) (h₁ : w (y * u ^ (-k)) ≤ 1) (h₂ : w (u ^ k / y) ≤ 1) : order w y = k := by
  have hL := lt_of_place_lem_19 w
  have aux_sym_10818 : 0 < w y := FinitePlace.pos_iff.2 hy
  have pu : 0 < w u := FinitePlace.pos_iff.2 hu
  rw [map_mul, map_zpow₀] at h₁
  rw [map_div₀, map_zpow₀] at h₂
  have a₁ := Real.log_nonpos (by positivity) h₁
  have a₂ := Real.log_nonpos (by positivity) h₂
  rw [Real.log_mul aux_sym_10818.ne' (by positivity), Real.log_zpow, log_lem_8 w hy, log_lem_8 w hu, aux_sym_1189] at a₁
  rw [Real.log_div (by positivity) aux_sym_10818.ne', Real.log_zpow, log_lem_8 w hy, log_lem_8 w hu, aux_sym_1189] at a₂
  push_cast at a₁ a₂
  have b₁ : (k : ℝ) ≤ order w y := le_of_mul_le_mul_right (by linarith) hL
  have b₂ : (order w y : ℝ) ≤ k := le_of_mul_le_mul_right (by linarith) hL
  exact_mod_cast le_antisymm b₂ b₁

theorem ideal_eq_of_place_lem_6 {w : FinitePlace F} {u : F} (hu : u ≠ 0) (aux_sym_1189 : order w u = 1) :
    w u = ((Ideal.absNorm w.maximalIdeal.asIdeal : ℕ) : ℝ)⁻¹ := by
  have pu : 0 < w u := FinitePlace.pos_iff.2 hu
  have aux_sym_1137 : (0 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℕ) :=
    Nat.cast_pos.2 (lt_trans one_pos (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal))
  have h := log_lem_8 w hu
  rw [aux_sym_1189, Int.cast_one, one_mul, placeIdealLogDef_3, ← Real.log_inv] at h
  exact Real.log_injOn_pos pu (inv_pos.2 aux_sym_1137) h

end AuxNs5225
open AuxNs5225

theorem aux_lem_2395 : AuxNs5225 := by
  intro F ι _ _ _ _ K D W x J u aux_sym_6518 κ₁ S hx hK w
  obtain ⟨hu, -, h₁, -⟩ := hK
  obtain ⟨⟨-, -, h_step_3829⟩, -, hS, huw, aux_sym_4200, aux_sym_3753⟩ := h₁ w
  have h_step_22970 := (hu false).1
  by_cases hk : (κ₁ w).kind = 1
  · have he : ((κ₁ w).e (κ₁ w).i₀ : F) ≠ 0 := Int.cast_ne_zero.2 (h_step_3829 hk)
    obtain ⟨aux_sym_1189, hwe⟩ := aux_sym_3753 hk
    have hM := matrix_eq_lem_28 he h_step_22970
    show (matrixDef_245 (κ₁ w) (u false)).det ≠ 0 ∧ _
    simp only [matrixDef_245, hk, ↓reduceIte, Matrix.inv_eq_right_inv hM]
    refine ⟨?_, fun i l => ?_, fun hw => absurd (hS hw) (by simp [hk]), fun v aux_sym_6589 => ?_⟩
    · exact right_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hM, Matrix.det_one])
    · simp only [matrixDef_89, Matrix.updateCol_apply]
      split_ifs with hl hi
      · rw [map_div₀, hwe, div_one]
        exact huw
      · rw [show -((κ₁ w).e i : F) = ((-(κ₁ w).e i : ℤ) :
            F) by push_cast; rfl, map_div₀, hwe, div_one]
        exact aux_le_lem_6103 w _
      · rw [Matrix.one_apply]
        split_ifs <;> simp
    · set y : ι → F := fun l => v l / x l
      set t := (matrixDef_89 (κ₁ w).i₀ (κ₁ w).e (u false)).mulVec y
      have hy : ∀ l, y l = (if l = (κ₁ w).i₀ then 0 else t l) + (κ₁ w).e l / u false * t
          (κ₁ w).i₀ := by
        intro l
        rw [← matrix_eq_lem_269 (κ₁ w).i₀ (fun l => ((κ₁ w).e l : F) / u false) t l]
        simp only [t, Matrix.mulVec_mulVec, hM, Matrix.one_mulVec]
      refine ⟨t (κ₁ w).i₀ / u false, ?_, fun l => ?_⟩
      · rw [map_div₀, ideal_eq_of_place_lem_6 h_step_22970 aux_sym_1189, div_inv_eq_mul]
        exact le_trans (mul_le_mul_of_nonneg_right (aux_sym_6589 _) (Nat.cast_nonneg _)) (one_mul _).le
      · have ho : order w (x l) = (κ₁ w).e l :=
          eq_of_place_lem_13 (hx l) h_step_22970 aux_sym_1189 (aux_sym_4200 l).1 (by simpa [hk] using (aux_sym_4200 l).2)
        rw [ho]
        change w (y l - _) ≤ 1
        rw [hy l, show ∀ a b c d : F, a + b / c * d - d / c * b = a by intros; ring]
        split_ifs
        · simp
        · exact aux_sym_6589 l
  · have h1 : matrixDef_245 (κ₁ w) (u false) = 1 := by simp [matrixDef_245, hk]
    simp only [h1]
    refine ⟨by simp, fun i l => ?_, fun _ => trivial, fun v aux_sym_6589 =>
        ⟨0, by simp, fun l => by simpa using aux_sym_6589 l⟩⟩
    rw [Matrix.one_apply]
    split_ifs <;> simp

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField Module aux_sym_5167.AuxNs108
open aux_sym_4157 (ht)

theorem aux_lem_28596 : finrankDef_67 := by
  intro aux_sym_9899 F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_step_31185, -, -, -, -, hK, -, -, ht₀⟩ := hP
  have h_step_19888 : ∀ κ, κ.auxDef_3529 d.W → ∀ τ, ch.shape (ch.cls κ τ) = κ :=
    fun κ hκ τ => (hC.2.1 κ hκ τ).1
  have hsum := aux_sym_9899 F (Fin s ⊕ Fin r) φ d.K d.D d.W d.x d.J d.u d.aux_sym_6518 d.κ₁ S ch.shape
    (d.placeDef_23 ch) (d.placeDef_4 ch) ch.l₁ e d.t h_step_31185.ne_zero hK
    (fun w => h_step_19888 _ (hK.2.1 w).1 _) (fun w => h_step_19888 _ (hK.2.2.1 w).1 _)
  have aux_sym_5952 : d.J ≤ (d.t : ℝ) * ht (d.x ch.l₁) := by
    rw [ht₀]; exact hC.2.2.2
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  calc finrank ℚ F * d.J ≤ finrank ℚ F * ((d.t : ℝ) * ht (d.x ch.l₁)) :=
        mul_le_mul_of_nonneg_left aux_sym_5952 hd
    _ = finrank ℚ F * d.t * ht (d.x ch.l₁) := by ring
    _ ≤ _ := hsum

end aux_sym_5167.AuxNs1036

end
