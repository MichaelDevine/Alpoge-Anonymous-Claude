import Proofs.Matrix.MatrixZmodPrime32
import Proofs.Matrix.MatrixZmodPrime34
import Proofs.WittVector.WittMatrixDet18

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058

namespace AuxNs3577

variable {p : ℕ} [Fact p.Prime]

theorem of_matrix_lem_276 {A σ B : Type} [Fintype σ] [DecidableEq σ] [Fintype B] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (s : AuxNs265 p) {M : Matrix σ A (AuxNs265 p)}
    (hM : AuxNs564 M) :
    AuxNs564 (matrixDef_287 top bot s M) := by
  have hsep : ∀ β β', bot β' ≠ top β := fun β β' h => Sum.inl_ne_inr (hinj h.symm)
  unfold AuxNs564 at hM ⊢
  rw [Fintype.linearIndependent_iff] at hM ⊢
  intro g hg
  set s₀ := s.coeff 0
  set g' : σ → aux_sym_1256.aux_sym_7932 p := fun γ => g γ + ∑ β, if bot β =
      γ then g (top β) * s₀ else 0 with hg'
  have key : ∑ γ, g' γ • (fun l => (M γ l).coeff 0) = 0 := by
    rw [← hg]
    funext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, matrixDef_287, hg']
    simp only [← WittVector.constantCoeff_apply, map_add, map_sum,
        apply_ite WittVector.constantCoeff, map_mul,
      map_zero]
    simp only [WittVector.constantCoeff_apply, add_mul, mul_add, Finset.sum_add_distrib,
        Finset.sum_mul, Finset.mul_sum,
      mul_ite, ite_mul, mul_zero, zero_mul]
    congr 1
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [s₀]
    ring
  have h0 := hM g' key
  have htop : ∀ β, g (top β) = 0 := fun β => by
    have := h0 (top β)
    simpa [hg', hsep β] using this
  intro γ
  have := h0 γ
  simpa [hg', htop] using this

def matrixFinsetSumDef {A σ B : Type} [DecidableEq σ] (top bot : B → σ) (t : AuxNs265 p)
    (w : Matrix σ A (AuxNs265 p))
    (S : Finset B) : Matrix σ A (AuxNs265 p) :=
  fun α l => w α l + ∑ β ∈ S, if top β = α then t * w (bot β) l else 0

theorem of_matrix_finset_lem {A σ B : Type} [DecidableEq σ] (top bot : B → σ) (t : AuxNs265 p)
    (w : Matrix σ A (AuxNs265 p))
    (S : Finset B) : matrixFinsetSumDef top bot t w S =
        matrixDef_287 (fun β : S => top β) (fun β : S => bot β) t w := by
  ext α l
  simp only [matrixFinsetSumDef, matrixDef_287]
  rw [Finset.sum_coe_sort S (fun β => if top β = α then t * w (bot β) l else 0)]

theorem of_matrix_finset_lem_3 {A σ B : Type} [Fintype σ] [DecidableEq σ] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (t : AuxNs265 p) {w : Matrix σ A (AuxNs265 p)}
    (hw : AuxNs564 w)
    (S : Finset B) : AuxNs564 (matrixFinsetSumDef top bot t w S) := by
  rw [of_matrix_finset_lem]
  refine of_matrix_lem_276 ?_ t hw
  have h : (Sum.elim (fun β : S => top β) fun β : S => bot β) =
      Sum.elim top bot ∘ Sum.map Subtype.val Subtype.val := by
    funext x
    rcases x with x | x <;> rfl
  rw [h]
  exact hinj.comp (Function.Injective.sumMap Subtype.val_injective Subtype.val_injective)

theorem of_matrix_finset_lem_5 {A σ B : Type} [DecidableEq σ] [DecidableEq B] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (t : AuxNs265 p) (w : Matrix σ A (AuxNs265 p))
    {S : Finset B} {β : B}
    (hβ : β ∉ S) : matrixFinsetSumDef top bot t w (insert β S) =
      (matrixFinsetSumDef top bot t w S).updateRow (top β)
        (matrixFinsetSumDef top bot t w S (top β) + ((p : AuxNs265 p) ^ 0 * t) • matrixFinsetSumDef top bot t w S
            (bot β)) := by
  have hsep : ∀ β', top β' ≠ bot β := fun β' h => Sum.inl_ne_inr (hinj h)
  funext α l
  simp only [matrixFinsetSumDef, Matrix.updateRow_apply, Finset.sum_insert hβ, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul,
    pow_zero, one_mul]
  by_cases hα : α = top β
  · subst hα
    simp only [↓reduceIte, hsep, Finset.sum_const_zero, add_zero]
    ring
  · simp only [hα, (Ne.symm hα : top β ≠ α), ↓reduceIte, zero_add]

theorem eq_of_matrix_zmod_lem_14 [NeZero p] {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ} {ξ : matrixZmodNnrealDef_2 W n}
    {κ : ℝ} {ζ : AuxNs5297 W n} (hR : MatrixZmodNnrealStruct ζ ξ κ) {A σ B : Type} [Fintype A] [DecidableEq A]
        [Fintype σ]
    [DecidableEq σ] [Fintype B] (Z : A → aux_sym_1797 → ZMod (p ^ n)) (w : Matrix σ A (AuxNs265 p))
        (top bot : B → σ) (t : AuxNs265 p)
    (b : σ × Fin n → ℝ≥0) (aux_sym_5944 : AuxNs2909 (fun ω α => Z α ω)) (hw : AuxNs564 w)
    (hinj : Function.Injective (Sum.elim top bot)) (hb : ∀ β j, b (top β, j) = b (bot β, j)) :
    ξ Z (matrixDef_287 top bot t w) b = ξ Z w b := by
  classical
  have key : ∀ S : Finset B, ξ Z (matrixFinsetSumDef top bot t w S) b = ξ Z w b := by
    intro S
    induction S using Finset.induction_on with
    | empty => congr 1; ext α l; simp [matrixFinsetSumDef]
    | insert β S hβ ih =>
      have aux_sym_8036 : top β ≠ bot β := fun h => Sum.inl_ne_inr (hinj h)
      rw [of_matrix_finset_lem_5 hinj t w hβ, hR.aux_sym_4519 Z _ b (top β) (bot β) 0 t aux_sym_8036 aux_sym_5944
          (of_matrix_finset_lem_3 hinj t hw S)
        (fun m => by simp only [add_zero, hb]; exact le_rfl), ih]
  have hu : matrixDef_287 top bot t w = matrixFinsetSumDef top bot t w Finset.univ := by
    ext α l
    simp only [matrixDef_287, matrixFinsetSumDef]
  rw [hu]
  exact key _

end AuxNs3577

theorem aux_lem_21121 : AuxNs3577 := by
  intro p _ _ W n ξ κ ζ hR A σ B _ _ _ _ _ Z w top bot k N s a b aux_sym_5944 hw hinj hb
  have h_step_45126 : ∀ t, ξ Z (matrixDef_287 top bot t w) b = ξ Z w b := fun t =>
    AuxNs3577.eq_of_matrix_zmod_lem_14 hR Z w top bot t b aux_sym_5944 hw hinj hb
  have hm : aux_sym_2564 κ top bot b = 0 := by
    unfold aux_sym_2564
    refine Finset.sum_eq_zero fun β _ => ?_
    simp only [hb, sub_self]
  refine ⟨aux_sym_1256.aux_sym_6479.aux_lem_25337 _, ?_, ?_, ?_⟩
  · rw [aux_sym_10033.AuxNs4528.aux_eq_lem_12057, h_step_45126]
  · exact Eventually.of_forall fun t => by rw [aux_sym_10033.AuxNs4528.aux_eq_lem_12057, h_step_45126]
  · simp only [h_step_45126, hm, aux_sym_10033.AuxNs4528.aux_eq_lem_1582, aux_sym_10033.AuxNs4528.aux_sym_92, aux_sym_10033.AuxNs4528.aux_eq_zero_lem_167, ENNReal.toReal_zero, sub_zero,
        le_refl]

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058

namespace AuxNs5012

variable {p : ℕ} [Fact p.Prime] [NeZero p]

theorem eq_of_nnreal_lem_245 {n : ℕ} (κ : ℝ) {σ B : Type} [Fintype B] (top bot : B → σ)
    (a b : σ × Fin n → ℝ≥0) :
    aux_sym_2564 κ top bot (a + b) = aux_sym_2564 κ top bot a + aux_sym_2564 κ top bot b := by
  unfold aux_sym_2564
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [AuxNs1028.aux_sym_127, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]
  ring

theorem aux_eq_lem_6757 {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ} {ξ : matrixZmodNnrealDef_2 W n} {κ : ℝ} {ζ : AuxNs5297 W n}
    (hR : MatrixZmodNnrealStruct ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
    {Z : A → aux_sym_1797 → ZMod (p ^ n)} {w : Matrix σ A (AuxNs265 p)} (aux_sym_5944 : AuxNs2909 (fun ω α => Z α ω))
    (hw : AuxNs564 w)
    (a b₁ b₂ : σ × Fin n → ℝ≥0) :
    aux_sym_6129 (ξ Z w a) (ξ Z w (b₁ + b₂)) = aux_sym_6129 (ξ Z w a) (ξ Z w b₁) + aux_sym_6129 (ξ Z w a) (ξ Z w b₂) := by
  rw [hR.gram Z w a _ aux_sym_5944 hw, hR.gram Z w a _ aux_sym_5944 hw, hR.gram Z w a _ aux_sym_5944 hw, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Pi.add_apply, NNReal.coe_add]
  ring

theorem aux_sym_4277 {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ} {ξ : matrixZmodNnrealDef_2 W n} {κ : ℝ} {ζ : AuxNs5297 W n}
    (hR : MatrixZmodNnrealStruct ζ ξ κ) {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
        [Fintype B]
    {Z : A → aux_sym_1797 → ZMod (p ^ n)} {w : Matrix σ A (AuxNs265 p)} {top bot : B → σ} {k : ℕ} {N : Fin k → ℤ}
    {s : AuxNs265 p}
    {a b₁ b₂ : σ × Fin n → ℝ≥0} {c₁ c₂ : aux_sym_10033.AuxNs4528 (aux_sym_10033.AuxNs1460.aux_decl_111 (aux_sym_1256.aux_sym_7932 p) p) W.M}
    (aux_sym_5944 : AuxNs2909 (fun ω α => Z α ω)) (hw : AuxNs564 w) (hinj : Function.Injective (Sum.elim top bot))
    (h₁ : WittMatrixZmodStruct ξ κ Z w top bot N s a b₁ c₁) (h₂ : WittMatrixZmodStruct ξ κ Z w top bot N s a b₂ c₂) :
    aux_sym_6129 c₁ c₂ = ∑ x, ∑ y, (b₁ x : ℝ) * AuxNs1028.aux_decl_156 σ n κ x y * b₂ y := by
  have hlim := (aux_sym_10033.AuxNs4528.tendsto_nhds_lem_252 c₁ c₂).comp
    (OnePoint.coe_injective (X := aux_sym_1256.aux_sym_7932 p)).tendsto_cofinite
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [h₁.aux_sym_7162, h₂.aux_sym_7162] with t e₁ e₂
  simp only [Function.comp_apply, e₁, e₂]
  exact (hR.gram _ _ _ _ aux_sym_5944 (AuxNs3577.of_matrix_lem_276 hinj _ hw)).symm

end AuxNs5012

theorem aux_lem_28089 : AuxNs5012 := by
  intro p _ _ W n ξ κ ζ hR A σ B _ _ _ _ _ Z w top bot k N s a b₁ b₂ c₁ c₂ aux_sym_5944 hw hinj hN h₁ h₂
  have hfr : ∀ x, AuxNs564 (matrixDef_287 top bot x w) :=
      fun x => AuxNs3577.of_matrix_lem_276 hinj x hw
  have hip := AuxNs5012.aux_sym_4277 hR aux_sym_5944 hw hinj h₁ h₂
  have aux_sym_903 : ∀ t x, c₁.aux_sym_347 t = ξ Z (matrixDef_287 top bot x w) b₁ → c₂.aux_sym_347 t =
      ξ Z (matrixDef_287 top bot x w) b₂ →
      (c₁ ⊞₂ c₂).aux_sym_347 t = ξ Z (matrixDef_287 top bot x w) (b₁ + b₂) := by
    intro t x e₁ e₂
    rw [aux_sym_10033.AuxNs4528.aux_eq_lem_11007 c₁ c₂ t (le_of_eq (by rw [e₁, e₂, hip, hR.gram _ _ _ _ aux_sym_5944 (hfr x)])), e₁, e₂,
      hR.add _ _ _ _ aux_sym_5944 (hfr x)]
  refine ⟨h₁.fin.box h₂.fin, aux_sym_903 _ _ h₁.fib h₂.fib, ?_, ?_⟩
  · filter_upwards [h₁.aux_sym_7162, h₂.aux_sym_7162] with t e₁ e₂ using aux_sym_903 _ _ e₁ e₂
  · have aux_sym_2202 : Function.Injective fun v => algHomZmodDef_7 (N v : ZMod p) := fun u v h =>
      hN (RingHom.injective _ (OnePoint.coe_injective h))
    have hD : ∀ c : aux_sym_10033.AuxNs4528 (aux_sym_10033.AuxNs1460.aux_decl_111 (aux_sym_1256.aux_sym_7932 p) p) W.M,
        aux_sym_10033.AuxNs4528.AuxNs6552 (Finset.univ.map ⟨_, aux_sym_2202⟩)
          (Function.extend (fun v => algHomZmodDef_7 (N v : ZMod p))
            (fun v => ξ Z (matrixDef_287 top bot (N v : AuxNs265 p) w) a) fun _ => 0) c =
        ∑ v, c.aux_sym_281 (algHomZmodDef_7 (N v : ZMod p)) (ξ Z (matrixDef_287 top bot (N v : AuxNs265 p) w) a) - c.aux_sym_92 := by
      intro c
      rw [aux_sym_10033.AuxNs4528.AuxNs6552, Finset.sum_map]
      refine congrArg (· - c.aux_sym_92) (Finset.sum_congr rfl fun v _ => ?_)
      exact congrArg (fun y => aux_sym_10033.AuxNs4528.aux_sym_281 _ y c) (aux_sym_2202.extend_apply _ (fun _ => 0) v)
    have hsup := aux_sym_10033.AuxNs4528.aux_le_lem_7187 (Finset.univ.map ⟨_, aux_sym_2202⟩)
      (Function.extend (fun v => algHomZmodDef_7 (N v : ZMod p))
        (fun v => ξ Z (matrixDef_287 top bot (N v : AuxNs265 p) w) a) fun _ => 0) h₁.fin h₂.fin
    rw [hD, hD, hD] at hsup
    have e₁ := h₁.deg
    have e₂ := h₂.deg
    rw [AuxNs5012.eq_of_nnreal_lem_245, Finset.sum_congr rfl fun v _ =>
        AuxNs5012.aux_eq_lem_6757 hR aux_sym_5944 (hfr _) a b₁ b₂,
      Finset.sum_add_distrib]
    linarith

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058

variable {p : ℕ} [Fact p.Prime] [NeZero p]

def aux_sym_2299 {n : ℕ} (j : Fin n) : Bool × Fin n → ℝ≥0 := fun x =>
  (if x.2 = j then 1 else 0) + if (x.2 : ℕ) + 1 = j then 1 else 0

def matrixDef_12 {A : Type} (t : AuxNs265 p) (w : Matrix Bool A (AuxNs265 p)) : Matrix Bool A (AuxNs265 p) :=
  matrixDef_287 (fun _ : Unit => false) (fun _ => true) t w

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058

def AuxNs4616 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : aux_sym_1256.zmodPrimeDef_17 p) (n : ℕ) (ζ : AuxNs5297 W n)
      (ξ : matrixZmodNnrealDef_2 W n) (κ : ℝ),
    MatrixZmodNnrealStruct ζ ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → aux_sym_1797 → ZMod (p ^ n))
      (w : Matrix Bool A (AuxNs265 p)) (j : Fin n) (N N' s : AuxNs265 p), AuxNs2909 (fun ω α => Z α ω) →
          AuxNs564 w →
      IsUnit (N - N') →
      ξ Z (matrixDef_12 N w) (nnrealDef_161 j) ⊞₂ ξ Z (matrixDef_12 N' w) (nnrealDef_161 j) =
          ξ Z (matrixDef_12 s w) (aux_sym_2299 j)

def AuxNs1868 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : aux_sym_1256.zmodPrimeDef_17 p) (n : ℕ) (ζ : AuxNs5297 W n)
      (ξ : matrixZmodNnrealDef_2 W n) (κ : ℝ),
    MatrixZmodNnrealStruct ζ ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → aux_sym_1797 → ZMod (p ^ n))
      (w : Matrix Bool A (AuxNs265 p)) (j : Fin n), AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w →
      aux_sym_2804 (ξ Z w (nnrealDef_161 j)) ^ 2 = (2 * (j : ℕ) + 1) * κ ∧
      aux_sym_6129 (ξ Z w (nnrealDef_161 j)) (ξ Z w (aux_sym_2299 j)) = 2 * aux_sym_2804 (ξ Z w (nnrealDef_161 j)) ^ 2 - κ ∧
      aux_sym_6129 (ξ Z w (aux_sym_2299 j)) (ξ Z w (aux_sym_2299 j)) + 4 * aux_sym_2804 (ξ Z w (nnrealDef_161 j)) ^ 2 -
        4 * aux_sym_6129 (ξ Z w (nnrealDef_161 j)) (ξ Z w (aux_sym_2299 j)) = 2 * κ

def AuxNs1166 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : aux_sym_1256.zmodPrimeDef_17 p) (h z V : W.M.F) (c : ℝ≥0) (κ : ℝ),
    (c + 2) * aux_sym_2804 z ^ 2 - κ ≤ aux_sym_6129 h z → dist h V ≤ c * aux_sym_2804 z → aux_sym_6129 z V = 2 * aux_sym_2804 z ^ 2 - κ →
    aux_sym_6129 V V + 4 * aux_sym_2804 z ^ 2 - 4 * aux_sym_6129 z V = 2 * κ → dist h ((c + 2) • z) ≤ √(2 * κ)

def AuxNs1200 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : aux_sym_1256.zmodPrimeDef_17 p) (n : ℕ) (ζ : AuxNs5297 W n)
      (ξ : matrixZmodNnrealDef_2 W n) (κ : ℝ),
    MatrixZmodNnrealStruct ζ ξ κ → matrixZmodDistDef_3 ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A]
        (Z : A → aux_sym_1797 → ZMod (p ^ n))
      (w : Matrix Bool A (AuxNs265 p)) (j : Fin n) (k : ℕ) (N : Fin k → ℤ) (c : Fin k → ℝ≥0)
      (s : AuxNs265 p),
      AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w → Function.Injective (fun v => (N v : ZMod p)) →
      (∀ v, IsUnit (s - (N v : AuxNs265 p))) → (∀ v, c v ≤ 1) →
      (∑ v, (c v : ℝ)) * aux_sym_2804 (ξ Z (matrixDef_12 s w) (nnrealDef_161 j)) ^ 2 - κ ≤
        aux_sym_6129 (aux_decl_254 p (fun v => algHomZmodDef_7 (N v : ZMod p))
                 (fun v => c v • ξ Z (matrixDef_12 (N v : AuxNs265 p) w) (nnrealDef_161 j))
          (auxDef_5373 s)) (ξ Z (matrixDef_12 s w) (nnrealDef_161 j))

def zmodPrimeDistDef_7 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : aux_sym_1256.zmodPrimeDef_17 p) (k : ℕ) (N : Fin (k + 2) → ℤ)
      (u : Fin (k + 2) → W.M.F)
    (s : AuxNs265 p), Function.Injective (fun v => (N v : ZMod p)) →
    dist (aux_decl_254 p (fun v => algHomZmodDef_7 (N v : ZMod p)) u (auxDef_5373 s)) (u 0 ⊞₂ u 1) ≤ ∑ v : Fin k,
        aux_sym_2804 (u v.succ.succ)

def AuxNs3865 : Prop := AuxNs4616 → AuxNs1868 → AuxNs1166 → AuxNs1200 → zmodPrimeDistDef_7 →
    auxDef_5183

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058

namespace AuxNs1868

variable {n : ℕ}

def sumDef_16 (κ : ℝ) (a b : Bool × Fin n → ℝ≥0) : ℝ :=
  ∑ x, ∑ y, (a x : ℝ) * aux_decl_156 Bool n κ x y * b y

def nnrealDef_47 (q : Bool × Fin n) : Bool × Fin n → ℝ≥0 := fun x => if x = q then 1 else 0

theorem eq_of_nnreal_lem_489 (κ : ℝ) (a a' b : Bool × Fin n → ℝ≥0) :
    sumDef_16 κ (a + a') b = sumDef_16 κ a b + sumDef_16 κ a' b := by
  simp only [sumDef_16, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]

theorem eq_of_nnreal_lem_231 (κ : ℝ) (a b b' : Bool × Fin n → ℝ≥0) :
    sumDef_16 κ a (b + b') = sumDef_16 κ a b + sumDef_16 κ a b' := by
  simp only [sumDef_16, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]

theorem aux_eq_lem_11221 (κ : ℝ) (q r : Bool × Fin n) :
    sumDef_16 κ (nnrealDef_47 q) (nnrealDef_47 r) = aux_decl_156 Bool n κ q r := by
  simp only [sumDef_16, nnrealDef_47, apply_ite NNReal.toReal, NNReal.coe_one, NNReal.coe_zero,
      ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem aux_lem_23998 (h : 0 < n) : nnrealDef_161 (⟨0, h⟩ : Fin n) =
    nnrealDef_47 (false, ⟨0, h⟩) := by
  funext ⟨b, i⟩
  cases b <;> simp [nnrealDef_161, nnrealDef_47, Fin.ext_iff]

theorem aux_eq_lem_13714 {k : ℕ} (h : k + 1 < n) :
    nnrealDef_161 (⟨k + 1, h⟩ : Fin n) = nnrealDef_47 (false, ⟨k + 1, h⟩) + nnrealDef_47
        (true, ⟨k, by omega⟩) := by
  funext ⟨b, i⟩
  cases b <;> simp [nnrealDef_161, nnrealDef_47, Fin.ext_iff]

theorem aux_eq_lem_2120 (h : 0 < n) :
    aux_sym_2299 (⟨0, h⟩ : Fin n) = nnrealDef_47 (false, ⟨0, h⟩) + nnrealDef_47 (true, ⟨0, h⟩) := by
  funext ⟨b, i⟩
  cases b <;> simp [aux_sym_2299, nnrealDef_47, Fin.ext_iff]

theorem aux_eq_lem_13058 {k : ℕ} (h : k + 1 < n) :
    aux_sym_2299 (⟨k + 1, h⟩ : Fin n) = (nnrealDef_47 (false, ⟨k + 1, h⟩) + nnrealDef_47
        (true, ⟨k + 1, h⟩)) +
      (nnrealDef_47 (false, ⟨k, by omega⟩) + nnrealDef_47 (true, ⟨k, by omega⟩)) := by
  funext ⟨b, i⟩
  cases b <;> simp [aux_sym_2299, nnrealDef_47, Fin.ext_iff]

end AuxNs1868

open AuxNs1868 in
theorem aux_lem_6077 : AuxNs1868 := by
  intro p _ _ W n ζ ξ κ hξ A _ _ Z w j aux_sym_5944 hw
  have key : ∀ a b, aux_sym_6129 (ξ Z w a) (ξ Z w b) = sumDef_16 κ a b := fun a b => hξ.gram Z w a b aux_sym_5944 hw
  rw [← aux_sym_2604, key, key, key]
  obtain ⟨j, hj⟩ := j
  cases j with
  | zero =>
    rw [aux_lem_23998 hj, aux_eq_lem_2120 hj]
    simp only [eq_of_nnreal_lem_489, eq_of_nnreal_lem_231, aux_eq_lem_11221]
    simp [aux_decl_156]
    exact ⟨by ring, by ring⟩
  | succ k =>
    rw [aux_eq_lem_13714 hj, aux_eq_lem_13058 hj]
    simp only [eq_of_nnreal_lem_489, eq_of_nnreal_lem_231, aux_eq_lem_11221]
    simp [aux_decl_156]
    exact ⟨by ring, by ring, by ring⟩

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209

end

end

section

open scoped NNReal
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
open aux_sym_4249 aux_sym_10020

namespace AuxNs1166

variable {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X]

theorem dist_le_of_nnreal_lem_25 {h z V : X} {c : ℝ≥0} {κ : ℝ} (h_step_46627 : (c + 2) * aux_sym_2804 z ^ 2 - κ ≤ aux_sym_6129 h z)
    (h_step_12512 : dist h V ≤ c * aux_sym_2804 z) (hzV : aux_sym_6129 z V = 2 * aux_sym_2804 z ^ 2 - κ) : dist h (c • z ⊞₂ V) ≤ 0 := by
  have hy := aux_lem_27896 h (c • z) V
  rw [eq_of_nnreal_lem_359] at hy
  have hn := aux_eq_lem_15214 (c • z) V
  rw [aux_eq_lem_14871, aux_sym_1725] at hn
  have hsq : dist h V ^ 2 ≤ (c * aux_sym_2804 z) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg h_step_12512 2
  rw [dist_lem] at hsq
  have hd := dist_lem h (c • z ⊞₂ V)
  have hc : (0 : ℝ) ≤ c := c.2
  have hle : dist h (c • z ⊞₂ V) ^ 2 ≤ 0 := by
    rw [hd, hn]; nlinarith
  nlinarith [dist_nonneg (x := h) (y := c • z ⊞₂ V)]

theorem dist_nnreal_eq_lem_6 {z V : X} {κ : ℝ} (h_step_29830 : aux_sym_6129 V V + 4 * aux_sym_2804 z ^ 2 - 4 * aux_sym_6129 z V = 2 * κ) :
    dist V ((2 : ℝ≥0) • z) = √(2 * κ) := by
  have hd := dist_lem V ((2 : ℝ≥0) • z)
  rw [aux_eq_lem_14871, eq_of_nnreal_lem_359, ← aux_sym_2604, aux_sym_876 V z] at hd
  push_cast at hd
  rw [← Real.sqrt_sq dist_nonneg, hd, ← h_step_29830]
  ring_nf

theorem dist_nnreal_le_lem (z V : X) (c : ℝ≥0) : dist (c • z ⊞₂ V) ((c + 2) • z) ≤
    dist V ((2 : ℝ≥0) • z) := by
  rw [← aux_sym_2792 c 2 z]
  simpa using dist_lem_19 (c • z) V (c • z) ((2 : ℝ≥0) • z)

end AuxNs1166

theorem aux_lem_12717 : AuxNs1166 := by
  intro p _ _ W h z V c κ h_step_46627 h_step_12512 hzV h_step_29830
  calc dist h ((c + 2) • z) ≤ dist h (c • z ⊞₂ V) + dist (c • z ⊞₂ V) ((c + 2) • z) :=
        dist_triangle _ _ _
    _ ≤ 0 + dist V ((2 : ℝ≥0) • z) :=
        add_le_add (AuxNs1166.dist_le_of_nnreal_lem_25 h_step_46627 h_step_12512 hzV) (AuxNs1166.dist_nnreal_le_lem z V c)
    _ = √(2 * κ) := by rw [zero_add, AuxNs1166.dist_nnreal_eq_lem_6 h_step_29830]

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209

end

end
