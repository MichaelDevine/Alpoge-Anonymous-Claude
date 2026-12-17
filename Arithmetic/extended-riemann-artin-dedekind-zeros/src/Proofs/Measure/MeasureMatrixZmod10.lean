module

public import Proofs.Measure.MeasureMatrixZmodEq6
public import Proofs.Measure.MeasureFilterNnreal12
public import Proofs.Measure.MeasureDistLogLe7
public import Proofs.Measure.MeasureZmodDist39

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_86.MeasureMatrixNs57

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_86 aux_sym_10207.AuxNs77.MeasureFilterNs20
  aux_sym_10207.aux_sym_86.MeasureMatrixNs42

variable {w : aux_sym_9833.AuxNs1686}

section aux_sym_7087

variable {Γ : Type} [Fintype Γ]

theorem aux_lem_26128 {y y' : AuxStruct302 w Γ} {e : ℝ} (h : aux_sym_7087 y y' e) : aux_sym_7087 y' y e :=
  fun X hX => by rw [dist_comm]; exact h X hX

theorem aux_lem_17280 {y y' y'' : AuxStruct302 w Γ} {e e' : ℝ} (h : aux_sym_7087 y y' e) (h' : aux_sym_7087 y' y'' e') :
    aux_sym_7087 y y'' (e + e') :=
  fun X hX => (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

theorem aux_sym_10229 {y y' : AuxStruct302 w Γ} (h : ∀ X, AuxNs2909 X → y.Y X = y'.Y X) : aux_sym_7087 y y' 0 :=
  fun X hX => by rw [h X hX, dist_self]

theorem aux_lem_9100 {t t' : ℕ → AuxStruct302 w Γ} (h : ∀ i, aux_sym_7087 (t i) (t' i) 0) (n : ℕ) :
    aux_sym_7087 (aux_decl_49 t n) (aux_decl_49 t' n) 0 := by
  induction n with
  | zero => exact aux_sym_10229 fun _ _ => rfl
  | succ n ih =>
    have := aux_sym_7087.add ih (h n)
    rw [add_zero] at this
    exact this

end aux_sym_7087

theorem aux_eq_lem_12077 {Γ Δ Δ' : Type} (X : aux_sym_1797 → Γ) (f : Γ → Δ) (f' : Γ → Δ')
    (h : ∀ a a', f a = f a' ↔ f' a = f' a') :
    aux_sym_9505 w.A.toAuxStruct53 (fun o => f (X o)) = aux_sym_9505 w.A.toAuxStruct53 (fun o => f' (X o)) := by
  unfold aux_sym_9505
  congr 2
  exact Setoid.ext fun o o' => h (X o) (X o')

theorem aux_lem_17232 {m : ℕ} (Z : Fin (m + 1) → ℤ) : aux_sym_8814 (0 : ℤ) Z = Z := by
  funext i
  simp only [aux_sym_8814, matrixDef_314, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single i]
  · simp
  · intro l _ hl
    rcases lt_or_gt_of_ne hl with h | h
    · rw [Nat.choose_eq_zero_of_lt (Fin.lt_def.mp h)]
      simp
    · have : (l : ℕ) - i ≠ 0 := by
        have := Fin.lt_def.mp h
        omega
      rw [zero_pow this]
      simp
  · simp

section AuxStruct121

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

variable {Γ : Type} [Fintype Γ]

theorem zmod_of_log_finset_lem (v : AuxNs269) (T : Γ → Φ × Fin (r + 1) → ℤ) {ι : Type} (s : ι → Φ × Fin (r + 1))
    {aux_sym_2771 : Type} (ψ : Γ → aux_sym_2771) (g : aux_sym_2771 → ι → ℤ) (hg : ∀ γ j, aux_decl_980 v (T γ) (s j) = g (ψ γ) j)
    {τ H : ℝ} (h_step_13602 : 0 ≤ τ)
    (hτ : ((Finset.univ.filter fun p : ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) × Γ =>
        aux_decl_489 v T p.1 p.2 ≠ 0).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) * Fintype.card Γ))
    (hH : Real.log ((Finset.univ.image fun p : ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) × Γ =>
        aux_decl_489 v T p.1 p.2).card) ≤ H) :
    Le (zmodDef_202 v T) (nnrealDef_50 1 fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => fun j => p.2 (s j))
      (nnrealDef_50 1 ψ : AuxStruct302 w Γ) (2 * aux_sym_406 τ H) := by
  refine ⟨zmod_bijective_lem_13 v T, fun A X h_step_34477 => ?_⟩
  simp only [eq_of_nnreal_lem_482, one_smul]
  exact aux_sym_10207.AuxNs77.MeasureDistNs24.dist_le_of_log_finset_lem_3 (zmod_bijective_lem_13 v T)
    (fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => fun j => p.2 (s j)) ψ (aux_decl_489 v T)
    (fun e u x j => x j + ((u (s j) - g e j : ℤ) : ZMod (q (s j))))
    (fun e u x y hxy => funext fun j => by simpa using congrFun hxy j)
    (fun a d => by
      funext j
      simp only [zmodDef_202, zmodDef_66, aux_decl_489, Pi.add_apply, Pi.sub_apply]
      rw [← hg]
      push_cast
      ring)
    0 _ (fun a d => Finset.mem_image_of_mem _ (Finset.mem_univ (a, d))) h_step_13602 hτ hH A X h_step_34477

def AuxNs3283 (v : AuxNs269) (T : Γ → Φ × Fin (r + 1) → ℤ) (q q' : Φ × Fin (r + 1) → ℕ) [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] (τ H : ℝ) : Prop :=
  0 ≤ τ ∧
    ((Finset.univ.filter fun p : ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) × Γ =>
        aux_decl_489 v T p.1 p.2 ≠ 0).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) * Fintype.card Γ) ∧
    Real.log ((Finset.univ.image fun p : ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) × Γ =>
        aux_decl_489 v T p.1 p.2).card) ≤ H

theorem zmod_lem_80 (v : AuxNs269) (T : Γ → Φ × Fin (r + 1) → ℤ) {Θ : ℕ → Type}
    (h : ∀ i, (Φ × Fin (r + 1) → ℤ) → Θ i) (g : ∀ i, Θ i → Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i} → ℤ)
    (hg : ∀ i x, auxDef_10052 v i x = g i (h i x)) {τ H : ℝ} (hR : AuxNs3283 v T q q' τ H) :
    Le (zmodDef_202 v T)
      (aux_decl_49 (fun i => nnrealDef_50 1 fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => zmodDef_88 i p.2) r)
      (aux_decl_49 (fun i => nnrealDef_50 1 fun γ => h i (T γ)) r : AuxStruct302 w Γ) (r * (2 * aux_sym_406 τ H)) := by
  have := aux_lem_18612 (zmod_bijective_lem_13 v T) r fun i _ =>
    zmod_of_log_finset_lem (w := w) v T (fun j : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i} => (j.1, j.2.1))
      (fun γ => h i (T γ)) (g i) (fun γ j => by rw [← hg]; rfl) hR.1 hR.2.1 hR.2.2
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  exact this

theorem zmod_of_nnreal_lem_26 (v : AuxNs269) (T : Γ → Φ × Fin (r + 1) → ℤ) (ρ₀ : ℝ≥0) {τ H : ℝ}
    (hR : AuxNs3283 v T q q' τ H) :
    Le (zmodDef_202 v T) (nnrealDef_50 ρ₀ fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => p.2)
      (nnrealDef_50 ρ₀ T : AuxStruct302 w Γ) (ρ₀ * (2 * aux_sym_406 τ H)) := by
  have h1 := aux_lem_6993 (zmod_of_log_finset_lem (w := w) v T (q := q) (q' := q') (fun j => j) T
    (fun e j => aux_decl_980 v e j) (fun _ _ => rfl) hR.1 hR.2.1 hR.2.2) ρ₀
  have h2 := aux_lem_32163 (aux_lem_9056 h1 (aux_sym_10229 (y' := nnrealDef_50 ρ₀
    fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => p.2) fun X _ => by
      simp only [AuxStruct302.smul, eq_of_nnreal_lem_482, one_smul]))
    (aux_sym_10229 (y' := nnrealDef_50 ρ₀ T) fun X _ => by simp only [AuxStruct302.smul, eq_of_nnreal_lem_482, one_smul])
  simpa using h2

omit [Fintype Φ] [DecidableEq Φ] [∀ α, NeZero (q' α)] in
theorem iff_of_zmod_lem (i : ℕ) (A B : ∀ α, ZMod (q α)) :
    zmodDef_88 i A = zmodDef_88 i B ↔ auxDef_10052 (some 0) i (lift A) = auxDef_10052 (some 0) i (lift B) := by
  have e : ∀ C : ∀ α, ZMod (q α), auxDef_10052 (some 0) i (lift C) = fun j => ((C (j.1, j.2.1)).val : ℤ) := by
    intro C
    funext j
    change aux_sym_8814 (0 : ℤ) (fun l => lift C (j.1, l)) j.2 = _
    rw [aux_lem_17232]
    rfl
  rw [e, e]
  constructor
  · intro hAB
    funext j
    have : A (j.1, j.2.1) = B (j.1, j.2.1) := congrFun hAB j
    rw [this]
  · intro hAB
    funext j
    have := congrFun hAB j
    exact ZMod.val_injective _ (by exact_mod_cast this)

theorem of_zmod_nnreal_lem_82 (v : AuxNs269) (ρ₀ : ℝ≥0) (Y : AuxStruct302 w (∀ α, ZMod (q α))) (T : Γ → Φ × Fin (r + 1) → ℤ)
    {Θ : ℕ → Type} (h : ∀ i, (Φ × Fin (r + 1) → ℤ) → Θ i)
    (g : ∀ i, Θ i → Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i} → ℤ) (hg : ∀ i x, auxDef_10052 v i x = g i (h i x))
    {τ H : ℝ} (hR : AuxNs3283 v T q q' τ H) :
    Le (zmodDef_202 v T) (zmodNnrealDef_32 (q' := q') v ρ₀ Y)
      (add (aux_decl_49 (fun i => nnrealDef_50 1 fun γ => h i (T γ)) r) (nnrealDef_50 ρ₀ T) : AuxStruct302 w Γ)
      ((r + ρ₀) * (2 * aux_sym_406 τ H)) := by
  have aux_sym_10077 : ∀ i, aux_sym_7087 (w := w)
      (nnrealDef_50 1 fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => zmodDef_88 i p.2)
      (nnrealDef_50 1 fun p => auxDef_10052 (some 0) i (lift p.2)) 0 := fun i => aux_sym_10229 fun X _ => by
    simp only [eq_of_nnreal_lem_482]
    rw [aux_eq_lem_12077 X _ _ fun a a' => iff_of_zmod_lem i a.2 a'.2]
  have hC := aux_lem_17280 (aux_lem_9100 aux_sym_10077 r)
    (aux_lem_26128 (aux_lem_22274 r (some 0) fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => lift p.2))
  rw [add_zero] at hC
  have aux_sym_9303 := aux_sym_7087.add (aux_sym_10229 (y := zmodDef_198 (q' := q') v Y) fun _ _ => rfl)
    (aux_sym_7087.add hC (aux_sym_10229 (y := nnrealDef_50 ρ₀ fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => p.2)
      fun _ _ => rfl))
  have hL2 : aux_sym_7087 (add (zmodDef_198 (q' := q') v Y) (add (auxDef_66 r (some 0)
      fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => lift p.2) (nnrealDef_50 ρ₀ fun p => p.2)))
      (zmodNnrealDef_32 v ρ₀ Y) 0 := aux_sym_10229 fun X _ => by
    simp only [add, AuxStruct302.auxDef_12680, zmodDef_198, AuxStruct302.aux_sym_254, aux_sym_363, zmodNnrealDef_32, zmodNnrealFinsetDef_17, auxDef_66, finsetDef_102, eq_of_nnreal_lem_482]
    congr 2
    refine congrArg _ (funext fun i => ?_)
    exact aux_eq_lem_12077 X _ _ fun a a' => (iff_of_zmod_lem i a.2 a'.2).symm
  have h_step_2433 : aux_sym_7087 (add (aux_sym_256 : AuxStruct302 w Γ) (add (aux_decl_49 (fun i => nnrealDef_50 1 fun γ => h i (T γ)) r) (nnrealDef_50 ρ₀ T)))
      (add (aux_decl_49 (fun i => nnrealDef_50 1 fun γ => h i (T γ)) r) (nnrealDef_50 ρ₀ T)) 0 :=
    aux_sym_10229 fun X _ => by simp [add, AuxStruct302.auxDef_12680, aux_sym_256]
  have hle := aux_lem_398 (of_zmod_lem_188 v T Y) (aux_lem_398 (zmod_lem_80 v T h g hg hR) (zmod_of_nnreal_lem_26 v T ρ₀ hR))
  have := aux_lem_32163 (aux_lem_9056 hle (aux_lem_17280 aux_sym_9303 hL2)) h_step_2433
  exact aux_lem_29511 this (le_of_eq (by ring))

end AuxStruct121

end aux_sym_10207.aux_sym_86.MeasureMatrixNs57
