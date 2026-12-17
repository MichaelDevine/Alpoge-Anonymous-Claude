import Proofs.WittVector.WittMatrixRingHom2

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058

namespace AuxNs4616

variable {p : ℕ} [Fact p.Prime]

def matrixDef_122 {A : Type} (a b c d : AuxNs265 p) (w : Matrix Bool A (AuxNs265 p)) : Matrix Bool A (AuxNs265 p) :=
  fun α l => if α then c * w false l + d * w true l else a * w false l + b * w true l

theorem eq_of_matrix_lem_673 {A : Type} (t : AuxNs265 p) (w : Matrix Bool A (AuxNs265 p)) :
    matrixDef_12 t w = matrixDef_122 1 t 0 1 w := by
  funext α l
  cases α <;> simp [matrixDef_12, matrixDef_287, matrixDef_122]

theorem of_matrix_lem_100 {A : Type} {w : Matrix Bool A (AuxNs265 p)} (hw : AuxNs564 w) {a b c d : AuxNs265 p}
    (h : IsUnit (a * d - b * c)) : AuxNs564 (matrixDef_122 a b c d w) := by
  have h0 : a.coeff 0 * d.coeff 0 - b.coeff 0 * c.coeff 0 ≠ 0 := by
    have := (h.map (WittVector.constantCoeff (p := p) (R := aux_sym_1256.aux_sym_7932 p))).ne_zero
    simpa [map_sub, map_mul] using this
  unfold AuxNs564 at hw ⊢
  rw [Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  have key := hw (fun α => if α then g true * d.coeff 0 + g false * b.coeff 0
      else g true * c.coeff 0 + g false * a.coeff 0) (by
    funext l
    have := congr_fun hg l
    simp only [Fintype.sum_bool, matrixDef_122, WittVector.add_coeff_zero, WittVector.mul_coeff_zero,
        Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ite_true, Bool.false_eq_true, ite_false] at this ⊢
    linear_combination this)
  have aux_sym_5336 := key true
  have aux_sym_5555 := key false
  simp only [ite_true, Bool.false_eq_true, ite_false] at aux_sym_5336 aux_sym_5555
  intro α
  cases α
  · have e : g false * (a.coeff 0 * d.coeff 0 - b.coeff 0 * c.coeff 0) = 0 := by
      linear_combination d.coeff 0 * aux_sym_5555 - c.coeff 0 * aux_sym_5336
    exact (mul_eq_zero.mp e).resolve_right h0
  · have e : g true * (a.coeff 0 * d.coeff 0 - b.coeff 0 * c.coeff 0) = 0 := by
      linear_combination a.coeff 0 * aux_sym_5336 - b.coeff 0 * aux_sym_5555
    exact (mul_eq_zero.mp e).resolve_right h0

variable {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ} {ζ : AuxNs5297 W n} {ξ : matrixZmodNnrealDef_2 W n} {κ : ℝ}
  {A : Type} [Fintype A] [DecidableEq A] {Z : A → aux_sym_1797 → ZMod (p ^ n)}

theorem eq_of_matrix_nnreal_lem_7 (hξ : MatrixZmodNnrealStruct ζ ξ κ) (aux_sym_5944 : AuxNs2909 (fun ω α => Z α ω))
    {M M' : Matrix Bool A (AuxNs265 p)}
    (hM : AuxNs564 M) (a : Bool × Fin n → ℝ≥0) (α γ : Bool) (χ : AuxNs265 p) (hαγ : α ≠ γ)
    (h_step_21305 : ∀ m, aux_sym_5807 (fun i => a (α, i)) m ≤ aux_sym_5807 (fun i => a (γ, i)) m)
    (hM' : M' = M.updateRow α (M α + χ • M γ)) : ξ Z M a = ξ Z M' a := by
  subst hM'
  have := hξ.aux_sym_4519 Z M a α γ 0 χ hαγ aux_sym_5944 hM (fun m => by simpa using h_step_21305 m)
  simpa only [pow_zero, one_mul] using this.symm

theorem eq_of_matrix_nnreal_lem_3 (hξ : MatrixZmodNnrealStruct ζ ξ κ) (aux_sym_5944 : AuxNs2909 (fun ω α => Z α ω))
    {M M' : Matrix Bool A (AuxNs265 p)}
    (hM : AuxNs564 M) (a : Bool × Fin n → ℝ≥0) (u : Bool → AuxNs265 p) (hu : ∀ α, IsUnit (u α))
    (hM' : M' = Matrix.of fun α l => u α * M α l) : ξ Z M' a = ξ Z M a := by
  subst hM'
  exact hξ.unit Z M a u aux_sym_5944 hM hu

theorem aux_le_lem_4042 (j : Fin n) (m : ℕ) :
    aux_sym_5807 (fun i => nnrealDef_161 j (true, i)) m ≤ aux_sym_5807 (fun i => nnrealDef_161 j (false, i)) m := by
  have hr : aux_sym_5807 (fun i => nnrealDef_161 j (false, i)) m = if m ≤ (j : ℕ) then 1 else 0 := by
    unfold aux_sym_5807 nnrealDef_161
    rw [Fintype.sum_eq_single j (fun i hi => by simp [hi])]
    simp
  rw [hr]
  unfold aux_sym_5807 nnrealDef_161
  by_cases hj : (j : ℕ) = 0
  · rw [Finset.sum_eq_zero (fun i _ => by simp; omega)]
    exact zero_le
  · rw [Fintype.sum_eq_single (⟨(j : ℕ) - 1, by have := j.isLt; omega⟩ : Fin n) (fun i hi => ?_)]
    · simp only
      split_ifs <;> first | rfl | exact zero_le | omega
    · have : (i : ℕ) + 1 ≠ j := fun h => hi (Fin.ext (by simp; omega))
      simp [this]

theorem eq_of_matrix_lem_782 (hξ : MatrixZmodNnrealStruct ζ ξ κ) (aux_sym_5944 : AuxNs2909 (fun ω α => Z α ω))
    {w : Matrix Bool A (AuxNs265 p)}
    (hw : AuxNs564 w) (j : Fin n) {N N' : AuxNs265 p} (h : IsUnit (N' - N)) :
    ξ Z (matrixDef_12 N w) (nnrealDef_161 j) = ξ Z (matrixDef_122 1 N 1 N' w) (nnrealDef_161 j) := by
  set χ : AuxNs265 p := ↑h.unit⁻¹
  have hχ : χ * (N' - N) = 1 := h.val_inv_mul
  have h_step_3967 : IsUnit χ := h.unit⁻¹.isUnit
  rw [eq_of_matrix_lem_673]
  calc ξ Z (matrixDef_122 1 N 0 1 w) (nnrealDef_161 j) = ξ Z (matrixDef_122 1 N χ (χ * N') w) (nnrealDef_161 j) :=
        eq_of_matrix_nnreal_lem_7 (M := matrixDef_122 1 N 0 1 w) hξ aux_sym_5944 (of_matrix_lem_100 hw (by simp)) _ true false χ
            (by decide)
          (aux_le_lem_4042 j) (by
            funext α l
            cases α
            · simp [matrixDef_122, Matrix.updateRow_apply]
            · simp [matrixDef_122, Matrix.updateRow_apply]
              linear_combination (w true l) * hχ)
    _ = ξ Z (matrixDef_122 1 N 1 N' w) (nnrealDef_161 j) :=
        eq_of_matrix_nnreal_lem_3 (M := matrixDef_122 1 N 1 N' w) hξ aux_sym_5944
            (of_matrix_lem_100 hw (by convert h using 1; ring)) _ (fun α => if α then χ else 1)
          (fun α => by cases α <;> simp [h_step_3967])
          (by
            funext α l
            cases α
            · simp [matrixDef_122]
            · simp [matrixDef_122]
              ring)

theorem eq_of_matrix_nnreal_lem (hξ : MatrixZmodNnrealStruct ζ ξ κ) (aux_sym_5944 : AuxNs2909 (fun ω α => Z α ω))
    {w : Matrix Bool A (AuxNs265 p)}
    {N N' : AuxNs265 p} (hM : AuxNs564 (matrixDef_122 1 N 1 N' w)) (a : Bool × Fin n → ℝ≥0) :
    ξ Z (matrixDef_122 1 N' 1 N w) a = ξ Z (matrixDef_122 1 N 1 N' w) fun q => a (!q.1, q.2) := by
  have e := hξ.sub Z (matrixDef_122 1 N 1 N' w) ⟨(! ·), Bool.not_injective⟩
      (fun q => a (!q.1, q.2)) aux_sym_5944 hM
    (fun q hq => absurd ⟨!q.1, by simp⟩ hq)
  rw [e]
  have hsub : (matrixDef_122 1 N 1 N' w).submatrix (⟨(! ·), Bool.not_injective⟩ : Bool ↪ Bool) id =
      matrixDef_122 1 N' 1 N w := by
    funext α l
    cases α <;> simp [matrixDef_122]
  rw [hsub]
  congr 1
  funext q
  simp

theorem aux_eq_lem_2363 (j : Fin n) :
    (nnrealDef_161 j + fun q => nnrealDef_161 j (!q.1, q.2)) = aux_sym_2299 j := by
  funext q
  rcases q with ⟨α, i⟩
  cases α <;> simp [nnrealDef_161, aux_sym_2299, add_comm]

theorem eq_of_matrix_lem_482 (hξ : MatrixZmodNnrealStruct ζ ξ κ) (aux_sym_5944 : AuxNs2909 (fun ω α => Z α ω))
    {w : Matrix Bool A (AuxNs265 p)}
    (hw : AuxNs564 w) (j : Fin n) {N N' : AuxNs265 p} (h : IsUnit (N' - N)) (s : AuxNs265 p) :
    ξ Z (matrixDef_122 1 N 1 N' w) (aux_sym_2299 j) = ξ Z (matrixDef_12 s w) (aux_sym_2299 j) := by
  rw [eq_of_matrix_lem_673]
  calc ξ Z (matrixDef_122 1 N 1 N' w) (aux_sym_2299 j) = ξ Z (matrixDef_122 1 N 0 (N' - N) w) (aux_sym_2299 j) :=
        eq_of_matrix_nnreal_lem_7 (M := matrixDef_122 1 N 1 N' w) hξ aux_sym_5944
            (of_matrix_lem_100 hw (by convert h using 1; ring)) _ true
          false (-1) (by decide) (fun _ => le_rfl) (by
            funext α l
            cases α
            · simp [matrixDef_122, Matrix.updateRow_apply]
            · simp [matrixDef_122, Matrix.updateRow_apply]
              ring)
    _ = ξ Z (matrixDef_122 1 N 0 1 w) (aux_sym_2299 j) :=
        eq_of_matrix_nnreal_lem_3 (M := matrixDef_122 1 N 0 1 w) hξ aux_sym_5944 (of_matrix_lem_100 hw (by simp)) _
          (fun α => if α then N' - N else 1) (fun α => by cases α <;> simp [h]) (by
            funext α l
            cases α
            · simp [matrixDef_122]
            · simp [matrixDef_122])
    _ = ξ Z (matrixDef_122 1 s 0 1 w) (aux_sym_2299 j) :=
        eq_of_matrix_nnreal_lem_7 (M := matrixDef_122 1 N 0 1 w) hξ aux_sym_5944
            (of_matrix_lem_100 hw (by simp)) _ false true (s - N)
          (by decide) (fun _ => le_rfl) (by
            funext α l
            cases α
            · simp [matrixDef_122, Matrix.updateRow_apply]
              ring
            · simp [matrixDef_122, Matrix.updateRow_apply])

end AuxNs4616

open AuxNs4616 in
theorem aux_lem_23489 : AuxNs4616 := by
  intro p _ _ W n ζ ξ κ hξ A _ _ Z w j N N' s aux_sym_5944 hw h
  have h' : IsUnit (N' - N) := by simpa using h.neg
  have hM : AuxNs564 (matrixDef_122 1 N 1 N' w) := of_matrix_lem_100 hw (by convert h' using 1; ring)
  rw [eq_of_matrix_lem_782 hξ aux_sym_5944 hw j h', eq_of_matrix_lem_782 hξ aux_sym_5944 hw j h, eq_of_matrix_nnreal_lem hξ aux_sym_5944 hM,
      ← hξ.add Z _ _ _ aux_sym_5944 hM,
    aux_eq_lem_2363, eq_of_matrix_lem_482 hξ aux_sym_5944 hw j h' s]

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209

end

end

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058

private theorem eq_of_zmod_prime_lem_26 {p : ℕ} [Fact p.Prime] [NeZero p] (W : aux_sym_1256.zmodPrimeDef_17 p) {k : ℕ}
    {N : Fin (k + 2) → OnePoint (AlgebraicClosure (ZMod p))} (hN : Function.Injective N)
    (a b : W.M.F)
    (s : OnePoint (AlgebraicClosure (ZMod p))) :
    aux_decl_254 p N (Fin.cons a (Fin.cons b 0) : Fin (k + 2) → W.M.F) s = a ⊞₂ b := by
  classical
  have aux_sym_3145 : N 0 ≠ N 1 := hN.ne (by simp)
  unfold aux_decl_254
  refine (aux_sym_1256.eq_of_finset_lem_73 p _ s (N := {N 0, N 1}) ?_ ?_).trans ?_
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro w hw hw'
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hw
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw'
    rw [hN.extend_apply]
    refine Fin.cases (fun h => absurd rfl h.1) (fun i h => ?_) v hw'
    exact Fin.cases (fun h' => absurd rfl h'.2) (fun j _ => rfl) i h
  · refine (aux_sym_1256.aux_eq_lem_6162 p _ s aux_sym_3145).trans ?_
    rw [hN.extend_apply, hN.extend_apply]
    rfl

private theorem dist_sum_le_of_zmod_lem {p : ℕ} [Fact p.Prime] [NeZero p] (W : aux_sym_1256.zmodPrimeDef_17 p) {k : ℕ}
    {N : Fin k → OnePoint (AlgebraicClosure (ZMod p))} (hN : Function.Injective N)
    (z z' : Fin k → W.M.F)
    (s : OnePoint (AlgebraicClosure (ZMod p))) :
    dist (aux_decl_254 p N z s) (aux_decl_254 p N z' s) ≤ ∑ v, dist (z v) (z' v) := by
  classical
  unfold aux_decl_254
  refine (aux_sym_1256.dist_sum_le_lem_6 p _ _ _ s).trans_eq ?_
  rw [Finset.sum_image hN.injOn]
  simp only [hN.extend_apply]

theorem aux_lem_17575 : zmodPrimeDistDef_7 := by
  intro p _ _ W k N u s hN
  have hK : Function.Injective (fun v => algHomZmodDef_7 (N v : ZMod p)) := fun v w h =>
    hN ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h))
  set u' : Fin (k + 2) → W.M.F := Fin.cons (u 0) (Fin.cons (u 1) 0)
  have h_step_16059 := eq_of_zmod_prime_lem_26 W hK (u 0) (u 1) (auxDef_5373 s)
  calc dist (aux_decl_254 p (fun v => algHomZmodDef_7 (N v : ZMod p)) u (auxDef_5373 s)) (u 0 ⊞₂ u 1)
      = dist (aux_decl_254 p (fun v => algHomZmodDef_7 (N v : ZMod p)) u (auxDef_5373 s))
          (aux_decl_254 p (fun v => algHomZmodDef_7 (N v : ZMod p)) u' (auxDef_5373 s)) := by rw [h_step_16059]
    _ ≤ ∑ v, dist (u v) (u' v) := dist_sum_le_of_zmod_lem W hK u u' _
    _ = ∑ v : Fin k, aux_sym_10020.aux_sym_2804 (u v.succ.succ) := by
      simp [Fin.sum_univ_succ, u', aux_sym_10020.aux_sym_2804]

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058

namespace AuxNs3865

variable {p : ℕ} [Fact p.Prime] {A : Type}

theorem coeff_eq_of_matrix_lem_2 (t : AuxNs265 p) (w : Matrix Bool A (AuxNs265 p)) (α : Bool) (l : A) :
    (matrixDef_12 t w α l).coeff 0 =
      (w α l).coeff 0 + if α = false then t.coeff 0 * (w true l).coeff 0 else 0 := by
  cases α <;> simp [matrixDef_12, matrixDef_287, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]

theorem aux_lem_15481 (t : AuxNs265 p) {w : Matrix Bool A (AuxNs265 p)} (hw : AuxNs564 w) :
    AuxNs564 (matrixDef_12 t w) := by
  unfold AuxNs564 at *
  rw [Fintype.linearIndependent_iff] at *
  intro g hg
  have key := hw (fun α => if α then g true + g false * t.coeff 0 else g false) (by
    rw [Fintype.sum_bool] at hg ⊢
    funext l
    have e := congrFun hg l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        coeff_eq_of_matrix_lem_2] at e ⊢
    simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero] at e ⊢
    linear_combination e)
  have h0 : g false = 0 := by simpa using key false
  have h1 : g true = 0 := by simpa [h0] using key true
  intro i
  cases i <;> assumption

theorem of_zmod_lem_262 {a b : ℤ} (h : (a : ZMod p) ≠ (b : ZMod p)) :
    IsUnit ((a : AuxNs265 p) - (b : AuxNs265 p)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [← WittVector.constantCoeff_apply, map_sub, map_intCast, map_intCast]
  intro e
  apply h
  have e' : algebraMap (ZMod p) (aux_sym_1256.aux_sym_7932 p) (a : ZMod p) =
      algebraMap (ZMod p) (aux_sym_1256.aux_sym_7932 p) (b : ZMod p) := by
    simpa [sub_eq_zero] using e
  exact (algebraMap (ZMod p) (aux_sym_1256.aux_sym_7932 p)).injective e'

end AuxNs3865

open AuxNs3865

theorem aux_lem_22797 : AuxNs3865 := by
  intro h_step_14264 h_step_28269 h_step_41740 h_step_53000 h_step_15448 p _ _ W n ζ ξ κ _ _ _ _ h_step_41516 aux_sym_7773 A _ _ Z w j k N c s aux_sym_5944 hw
      hinj hunit
    hc0 hc1 hcle
  show dist (aux_decl_254 p (fun v => algHomZmodDef_7 (N v : ZMod p))
      (fun v => c v • ξ Z (matrixDef_12 (N v : AuxNs265 p) w) (nnrealDef_161 j))
      (auxDef_5373 s)) ((∑ v, c v) • ξ Z (matrixDef_12 s w) (nnrealDef_161 j)) ≤ √(2 * κ)
  have hframe : ∀ t : AuxNs265 p, AuxNs564 (matrixDef_12 t w) := fun t => aux_lem_15481 t hw
  have h_step_14260 : ∀ v, aux_sym_2804 (ξ Z (matrixDef_12 (N v : AuxNs265 p) w) (nnrealDef_161 j)) =
      aux_sym_2804 (ξ Z (matrixDef_12 s w) (nnrealDef_161 j)) := by
    intro v
    have h1 := (h_step_28269 p W n ζ ξ κ h_step_41516 Z (matrixDef_12 (N v : AuxNs265 p) w) j aux_sym_5944 (hframe _)).1
    have h2 := (h_step_28269 p W n ζ ξ κ h_step_41516 Z (matrixDef_12 s w) j aux_sym_5944 (hframe s)).1
    exact (pow_left_inj₀ (aux_sym_10020.aux_sym_6881 _) (aux_sym_10020.aux_sym_6881 _) two_ne_zero).1 (h1.trans h2.symm)
  obtain ⟨-, g2, aux_sym_8244⟩ := h_step_28269 p W n ζ ξ κ h_step_41516 Z (matrixDef_12 s w) j aux_sym_5944 (hframe s)
  have aux_sym_8036 : (N 0 : ZMod p) ≠ (N 1 : ZMod p) := fun e => by
    have := congrArg Fin.val (hinj e)
    simp at this
  have h_step_16059 := h_step_14264 p W n ζ ξ κ h_step_41516 Z w j (N 0) (N 1) s aux_sym_5944 hw (of_zmod_lem_262 aux_sym_8036)
  have h_step_2673 := h_step_15448 p W k N (fun v =>
      c v • ξ Z (matrixDef_12 (N v : AuxNs265 p) w) (nnrealDef_161 j)) s hinj
  simp only [hc0, hc1, one_smul, h_step_16059, aux_sym_10020.aux_eq_lem_14871, h_step_14260] at h_step_2673
  rw [← Finset.sum_mul] at h_step_2673
  have h_step_25907 := h_step_53000 p W n ζ ξ κ h_step_41516 aux_sym_7773 Z w j (k + 2) N c s aux_sym_5944 hw hinj hunit hcle
  have hsum : ∑ v, c v = (∑ v : Fin k, c v.succ.succ) + 2 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one, hc0, hc1]
    ring
  have h_step_33349 : ∑ v, (c v : ℝ) = ((∑ v : Fin k, c v.succ.succ : ℝ≥0) : ℝ) + 2 := by
    rw [← NNReal.coe_sum, hsum]
    push_cast
    ring
  rw [h_step_33349] at h_step_25907
  rw [hsum]
  exact h_step_41740 p W _ _ _ _ κ h_step_25907 (by exact_mod_cast h_step_2673) g2 aux_sym_8244

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209

end

end
