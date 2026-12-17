module

public import Proofs.Measure.MeasureGaloisNumberField75

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace aux_sym_10207.AuxNs214.aux_sym_7961.AuxNs5982

open aux_sym_4249 aux_sym_9833 aux_sym_9833.Field aux_sym_10020 aux_sym_10207.AuxNs214.aux_sym_7961

open AuxNs5382

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

theorem aux_exists_lem_410 {k : ℕ} (E : h.AuxNs4061 k) (h₀ : E.aux_sym_10349 (0, 1)) (u : Fin k → h.W.M.F) (b : ℕ)
    (hu : ∀ v, aux_sym_10033.AuxNs2652 (u v) b) :
    ∃ σ : Fin (k * b) ⊕ (Fin (aux_sym_8738 k b) ⊕ Fin (k * b)) ≃ Fin (aux_sym_8738 k (2 * b)),
      auxDef_7742 h E u (2 * b) =
        ((⊤ : h.W.M.Sub (Fin (k * b))).aux_sym_6126 ((auxDef_7742 h E u b).aux_sym_6126 (⊥ : h.W.M.Sub (Fin (k * b))))).map
          (aux_sym_2775 L σ) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨sig 0 b, ?_⟩
    apply AuxStruct26.Sub.ext
    intro x
    have hx : x = 0 := funext fun i => absurd i.2 (by simp [aux_sym_8738])
    subst hx
    exact ⟨fun _ => Submodule.zero_mem _, fun _ => Submodule.zero_mem _⟩
  refine ⟨sig k b, ?_⟩
  have hbot : ∀ v (a : ℝ), (b : ℝ) + 1 ≤ a → (u v).step a = ⊥ := fun v a ha =>
    le_bot_iff.mp ((hu v).2.2 ▸ (u v).anti ha)
  have htop : ∀ v (a : ℝ), a ≤ -(b : ℝ) → (u v).step a = ⊤ := fun v a ha =>
    top_le_iff.mp ((hu v).2.1 ▸ (u v).anti ha)
  have aux_sym_989 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hu2 : ∀ v, aux_sym_10033.AuxNs2652 (u v) (2 * b) := fun v =>
    ⟨(hu v).1, htop v _ (by push_cast; linarith), hbot v _ (by push_cast; linarith)⟩
  have hG : ∀ c, (∀ v, aux_sym_10033.AuxNs2652 (u v) c) →
      auxDef_7742 h E u c = AuxStruct26.Sub.aux_sym_254 (toF (aux_sym_1749 E c)) (⨅ v, auxDef_3260 E u v (c : ℤ) (aux_sym_8738 k c)) := fun c hc => by
    unfold auxDef_7742
    rw [i_inf_eq_lem_21 h E u c hc]
  let Z : ℕ → h.W.M.Sub Unit := fun j => if j < b then ⊥ else ⊤
  have h_step_24546 : Monotone Z := by
    intro i j hij
    by_cases hj : j < b
    · have hi : i < b := lt_of_le_of_lt hij hj
      simp only [Z, hi, hj, if_true, le_refl]
    · simp only [Z, hj, if_false]
      exact le_top
  have h_step_34918 : ∀ v, auxDef_3260 E u v ((2 * b : ℕ) : ℤ) (aux_sym_8738 k (2 * b)) ≤ aux_sym_10033.AuxNs2650.aux_sym_118 (E.g v) Z (aux_sym_8738 k (2 * b)) :=
    fun v => le_of_matrix_lem_48 (E.g v) (U := fun j : ℕ => (u v).step ((((2 * b : ℕ) : ℤ) : ℝ) - (j : ℝ))) (U' := Z)
      (fun j => by
        by_cases hj : j < b
        · simp only [Z, hj, if_true]
          refine le_of_eq (hbot v _ ?_)
          have : (j : ℝ) + 1 ≤ b := by exact_mod_cast hj
          push_cast
          linarith
        · simp only [Z, hj, if_false]
          exact le_top) _
  have hA1 : ∀ v (y : Fin (k * b) → h.W.M.W),
      aux_sym_47 h.W.M.W (aux_sym_3594 E b) y ∈ (auxDef_3260 E u v ((2 * b : ℕ) : ℤ) (aux_sym_8738 k (2 * b))).1 := fun v y => by
    rw [aux_eq_lem_10748 E hk, aux_sym_10662]
    have hle := aux_le_lem_1695 E hk b v (fun j : ℕ => (u v).step ((((2 * b : ℕ) : ℤ) : ℝ) - (j : ℝ)))
      (fun j => htop v _ (by push_cast; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]))
    exact AuxStruct26.Sub.aux_iff_lem_16.mp hle (AuxStruct26.Sub.aux_sym_206.mpr ⟨_, Submodule.mem_top, rfl⟩)
  have aux_sym_1266 : ∀ v (y : Fin (k * b) → h.W.M.W),
      aux_sym_47 h.W.M.W (aux_sym_3594 E b) y ∈ (aux_sym_10033.AuxNs2650.aux_sym_118 (E.g v) Z (aux_sym_8738 k (2 * b))).1 := fun v y => by
    rw [aux_eq_lem_10748 E hk, aux_sym_10662]
    have hle := aux_le_lem_1695 E hk b v Z (fun j => by simp only [Z]; rw [if_neg (by omega)])
    exact AuxStruct26.Sub.aux_iff_lem_16.mp hle (AuxStruct26.Sub.aux_sym_206.mpr ⟨_, Submodule.mem_top, rfl⟩)
  have hZ2 : ∀ v (y : Fin (aux_sym_8738 k b) → h.W.M.W),
      aux_sym_47 h.W.M.W (aux_sym_3018 E b) y ∈ (aux_sym_10033.AuxNs2650.aux_sym_118 (E.g v) Z (aux_sym_8738 k (2 * b))).1 := fun v y => by
    rw [matrix_eq_lem_12 E hk, aux_sym_10662]
    have hle := aux_le_lem_1988 E hk b v Z (fun j => by simp only [Z]; rw [if_neg (by omega)])
    exact AuxStruct26.Sub.aux_iff_lem_16.mp hle (AuxStruct26.Sub.aux_sym_206.mpr ⟨_, Submodule.mem_top, rfl⟩)
  have hA2 : ∀ v (y : Fin (aux_sym_8738 k b) → h.W.M.W),
      aux_sym_47 h.W.M.W (aux_sym_3018 E b) y ∈ (auxDef_3260 E u v ((2 * b : ℕ) : ℤ) (aux_sym_8738 k (2 * b))).1 ↔
        aux_sym_47 h.W.M.W (toF (aux_sym_1749 E b) : Matrix (Fin (aux_sym_8738 k b)) (Fin (aux_sym_8738 k b)) L) y ∈ (auxDef_3260 E u v (b : ℤ) (aux_sym_8738 k b)).1 :=
    fun v y => by
      rw [matrix_eq_lem_12 E hk, aux_sym_10662, ← aux_eq_lem_6282 E hk h₀ u b v, AuxStruct26.Sub.iff_of_matrix_lem]
  have aux_sym_5044 : ∀ y : Fin (k * b) → h.W.M.W,
      (∀ v, aux_sym_47 h.W.M.W (matrixDef_113 E b) y ∈ (aux_sym_10033.AuxNs2650.aux_sym_118 (E.g v) Z (aux_sym_8738 k (2 * b))).1) → y = 0 := by
    intro y H
    let aux_sym_1455 : Matrix (Fin (k * b)) (Fin (k * b)) L :=
      aux_sym_10033.AuxNs777.aux_sym_3327 (fun m : Fin (k * b) => polyProdDef_12 E ^ ((k * b - 1 - m) / k) * X ^ (m : ℕ)) (k * b)
    have aux_sym_5952 : ∀ v, aux_sym_47 h.W.M.W (aux_sym_10033.matrixDef_76 (E.g v) b (k * b)) (aux_sym_47 h.W.M.W aux_sym_1455 y) = 0 := fun v => by
      have h1 := H v
      rw [poly_eq_lem_111 E hk, aux_sym_10662, ← AuxStruct26.Sub.iff_of_matrix_lem, poly_lem_47 E h₀ b v h_step_24546,
        aux_sym_10033.AuxNs2650.eq_of_det_lem_38 (E.det v) h_step_24546 (q := b) (by simp [Z]) (k * b),
        aux_eq_lem_16022 (U := Z) (q := b) (fun j hj => by simp [Z, hj]), AuxStruct26.Sub.iff_of_matrix_lem, AuxStruct26.Sub.aux_eq_lem_65,
        Submodule.mem_bot] at h1
      exact h1
    have hB0 := eq_zero_of_matrix_det_lem_20 E.g E.det E.aux_sym_6434 b (k * b) (by simp [mul_comm]) _ aux_sym_5952
    refine eq_zero_of_matrix_lem aux_sym_1455 (fun i j hij => ?_) (fun i => ?_) y hB0
    · simp only [aux_sym_1455, aux_sym_10033.AuxNs777.aux_sym_3327]
      rw [coeff_mul_X_pow', if_neg (by have := Fin.lt_def.mp hij; omega)]
    · simp only [aux_sym_1455, aux_sym_10033.AuxNs777.aux_sym_3327]
      rw [coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
        ← Polynomial.coeff_zero_eq_eval_zero]
      exact pow_ne_zero _ (coeff_ne_zero_lem_4 E h₀)
  have key : ∀ y : Fin (k * b) ⊕ (Fin (aux_sym_8738 k b) ⊕ Fin (k * b)) → h.W.M.W,
      (∀ v, aux_sym_47 h.W.M.W (toF (aux_sym_1749 E (2 * b)) : Matrix (Fin (aux_sym_8738 k (2 * b))) (Fin (aux_sym_8738 k (2 * b))) L)
        (y ∘ (sig k b).symm) ∈ (auxDef_3260 E u v ((2 * b : ℕ) : ℤ) (aux_sym_8738 k (2 * b))).1) ↔
      y ∈ ((⊤ : h.W.M.Sub (Fin (k * b))).aux_sym_6126 ((AuxStruct26.Sub.aux_sym_254 (toF (aux_sym_1749 E b))
        (⨅ v, auxDef_3260 E u v (b : ℤ) (aux_sym_8738 k b))).aux_sym_6126 (⊥ : h.W.M.Sub (Fin (k * b))))).1 := by
    intro y
    rw [matrix_lem_53, AuxStruct26.Sub.aux_iff_lem_1132, AuxStruct26.Sub.aux_iff_lem_1132, AuxStruct26.Sub.aux_eq_lem_252, AuxStruct26.Sub.aux_eq_lem_65, AuxStruct26.Sub.iff_of_matrix_lem,
      aux_sym_10033.AuxNs777.i_inf_iff_lem, Submodule.mem_bot]
    simp only [Submodule.mem_top, true_and]
    constructor
    · intro H
      have h3 : (fun m => y (Sum.inr (Sum.inr m))) = 0 := aux_sym_5044 _ fun v => by
        have hs := AuxStruct26.Sub.aux_iff_lem_16.mp (h_step_34918 v) (H v)
        have := Submodule.sub_mem _ (Submodule.sub_mem _ hs (aux_sym_1266 v (fun m => y (Sum.inl m))))
          (hZ2 v (fun m => y (Sum.inr (Sum.inl m))))
        convert this using 1
        abel
      refine ⟨fun v => (hA2 v _).mp ?_, h3⟩
      have := Submodule.sub_mem _ (H v) (hA1 v (fun m => y (Sum.inl m)))
      rw [h3, map_zero, add_zero, add_sub_cancel_left] at this
      exact this
    · rintro ⟨h2, h3⟩ v
      rw [h3, map_zero, add_zero]
      exact Submodule.add_mem _ (hA1 v _) ((hA2 v _).mpr (h2 v))
  rw [aux_sym_9833.Field.GaloisNumberFieldNs72.aux_eq_lem_1441, hG (2 * b) hu2, hG b hu]
  apply AuxStruct26.Sub.ext
  intro x
  rw [AuxStruct26.Sub.aux_iff_lem_1537, AuxStruct26.Sub.iff_of_matrix_lem, aux_sym_10033.AuxNs777.i_inf_iff_lem]
  constructor
  · intro hx
    refine ⟨x ∘ sig k b, (key _).mp ?_, ?_⟩
    · have e : (x ∘ sig k b) ∘ (sig k b).symm = x := by funext i; simp
      rw [e]
      exact hx
    · funext i
      simp
  · rintro ⟨y, hy, rfl⟩
    exact (key y).mpr hy

end aux_sym_10207.AuxNs214.aux_sym_7961.AuxNs5982
