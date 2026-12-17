import Proofs.WittVector.WittMatrixDet19

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058
open aux_sym_4249.AuxNs4096 (AuxNs285 aux_sym_7087 aux_sym_2222)

namespace AuxNs1313

variable {p : ℕ} [Fact p.Prime]

theorem witt_matrix_lem_6 {B : Type} [Fintype B] [DecidableEq B] (l : B) (t : (aux_sym_1256.aux_sym_7932 p)ˣ) :
    IsUnit (Matrix.diagonal (Function.update 1 l
        (WittVector.teichmuller p (t : aux_sym_1256.aux_sym_7932 p)))).det := by
  rw [Matrix.det_diagonal]
  refine Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one fun k _ => ?_
  rcases eq_or_ne k l with rfl | hk
  · rw [Function.update_self]
    exact t.isUnit.map (WittVector.teichmuller p)
  · rw [Function.update_of_ne hk]
    exact isUnit_one

theorem witt_matrix_lem_4 {A σ : Type} [Fintype A] [DecidableEq A] (l : A)
    (t : (aux_sym_1256.aux_sym_7932 p)ˣ)
    (w : Matrix σ A (AuxNs265 p)) :
    w * Matrix.diagonal (Function.update 1 l (WittVector.teichmuller p (t : aux_sym_1256.aux_sym_7932 p))) =
        aux_sym_4969 l t w := by
  ext α k
  rw [Matrix.mul_diagonal, aux_sym_4969, Matrix.of_apply]
  rcases eq_or_ne k l with rfl | hk
  · rw [Function.update_self, ite_eq_left rfl, mul_comm]
  · rw [Function.update_of_ne hk, ite_eq_right hk, Pi.one_apply, mul_one]

theorem aux_lem_682 {W : aux_sym_1256.zmodPrimeDef_17 p} (u : (aux_sym_4249.AuxNs4096.aux_sym_340 W.M)ˣ) :
    ∃ (Φ : W.M.toAuxStruct26.Hom W.M.toAuxStruct26) (hΦ : aux_sym_3844.AuxNs2400 Φ), ∀ x, aux_sym_2222 hΦ x =
        aux_sym_4249.AuxNs4096.auxDef_4375 u • x := by
  obtain ⟨Φ, hΦ, app⟩ := aux_sym_3844.aux_eq_lem_6104 u
  exact ⟨Φ, hΦ, fun x => aux_sym_6440.ext (funext
      fun s => by rw [aux_sym_4249.AuxNs4096.aux_eq_lem_7943, aux_sym_4249.AuxNs4096.aux_eq_lem_12919, app])⟩

theorem eventually_filter_le_lem_107 (c : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ D : ℕ in atTop,
    c / (p : ℝ) ^ D ≤ ε :=
  (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt
    (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt))).eventually (ge_mem_nhds hε)

end AuxNs1313

open AuxNs1313 in
theorem aux_lem_33027 : AuxNs1313 := by
  intro p _ _ _ _ _ ξ _ _ _ _ rule _ _ _ l t
  refine ⟨witt_matrix_lem_6 l t, fun Z I τ _ _ L a aux_sym_5944 hL => ⟨Z, aux_sym_5944, fun ε hε => ?_⟩⟩
  obtain ⟨N, -, aux_sym_8479⟩ := rule.aux_sym_2624 Z l aux_sym_5944
  choose c hc using fun i => aux_sym_8479 (L i) (a i) t (hL i)
  obtain ⟨D, hD⟩ := ((eventually_all.2 hc).and
      (eventually_all.2 fun i => eventually_filter_le_lem_107 (p := p) (c i) hε)).exists
  obtain ⟨Φ, hΦ, h_step_34320⟩ := aux_lem_682 (N.tor p D (auxDef_10369 D t))
  obtain ⟨Ψ, hΨ, h_step_30419⟩ := aux_lem_682 (N.tor p D (auxDef_10369 D t))⁻¹
  refine ⟨Φ, Ψ, hΦ, hΨ, fun y => ?_, fun i => ?_⟩
  · rw [h_step_30419, h_step_34320, smul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
  · rw [h_step_34320, witt_matrix_lem_4]
    exact (hD.1 i).mono (hD.2 i)

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100

end

end

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058
open aux_sym_4249.AuxNs4096 (AuxNs285 aux_sym_7087 aux_sym_2222)
open aux_sym_4249.aux_sym_1256 (AuxNs2909 aux_lem_30302)

namespace AuxNs2820

def matrixDef_337 {σ A : Type} [DecidableEq A] (i : σ ↪ A) : Matrix σ (A ⊕ Unit) ℤ :=
  Matrix.of fun α x => if x = Sum.inl (i α) then 1 else 0

theorem sum_eq_lem_540 {σ A R : Type} [Fintype A] [DecidableEq A] [Ring R] (i : σ ↪ A)
    (x : A ⊕ Unit → R)
    (α : σ) : ∑ β, ((matrixDef_337 i α β : ℤ) : R) * x β = x (Sum.inl (i α)) := by
  simp [matrixDef_337]

theorem eq_of_matrix_lem_797 {τ σ A R : Type} [Fintype σ] [DecidableEq A] [Ring R] (i : σ ↪ A)
    (M : Matrix τ σ R) (γ : τ) (β : σ) :
    (M * (matrixDef_337 i).map (Int.cast : ℤ → R)) γ (Sum.inl (i β)) = M γ β := by
  rw [Matrix.mul_apply, Finset.sum_eq_single β]
  · simp [matrixDef_337]
  · intro b _ hb
    have : i β ≠ i b := fun h => hb (i.injective h).symm
    simp [matrixDef_337, this]
  · simp

variable {p : ℕ} [Fact p.Prime]

theorem of_matrix_lem_26 {τ σ A : Type} [Fintype σ] [DecidableEq A] (i : σ ↪ A)
    {M : Matrix τ σ (AuxNs265 p)} (hM : AuxNs564 M) :
        AuxNs564 (M * (matrixDef_337 i).map (Int.cast : ℤ → AuxNs265 p)) := by
  refine LinearIndependent.of_comp (LinearMap.funLeft (aux_sym_1256.aux_sym_7932 p) (aux_sym_1256.aux_sym_7932 p) fun β =>
      Sum.inl (i β)) ?_
  have h : (LinearMap.funLeft (aux_sym_1256.aux_sym_7932 p) (aux_sym_1256.aux_sym_7932 p) fun β => Sum.inl (i β)) ∘
      (fun γ l => ((M * (matrixDef_337 i).map (Int.cast : ℤ → AuxNs265 p)) γ l).coeff 0) = fun γ β =>
          (M γ β).coeff 0 := by
    funext γ β
    simp [LinearMap.funLeft_apply, eq_of_matrix_lem_797]
  rw [h]
  exact hM

theorem of_matrix_lem_45 {τ σ A : Type} [Fintype σ] {L : Matrix τ σ (AuxNs265 p)} {w : Matrix σ A (AuxNs265 p)}
    (hL : AuxNs564 L) (hw : AuxNs564 w) : AuxNs564 (L * w) := by
  let f : AuxNs265 p →+* aux_sym_1256.aux_sym_7932 p := WittVector.constantCoeff
  have hw' : (w.map f).row = fun α l => (w α l).coeff 0 := by
    funext α l
    simp [Matrix.row, f, WittVector.constantCoeff_apply]
  have hinj : Function.Injective fun v => Matrix.vecMul v (w.map f) :=
    Matrix.vecMul_injective_iff.2 (by rw [hw']; exact hw)
  have := hL.map' (Matrix.vecMulLinear (w.map f)) (LinearMap.ker_eq_bot.2 hinj)
  have h : (Matrix.vecMulLinear (w.map f)) ∘ (fun γ α => (L γ α).coeff 0) = fun γ l =>
      ((L * w) γ l).coeff 0 := by
    funext γ l
    simp [Matrix.vecMulLinear, Matrix.vecMul, dotProduct, Matrix.mul_apply, f,
        ← WittVector.constantCoeff_apply,
      map_sum]
  rw [h] at this
  exact this

end AuxNs2820

open AuxNs2820 in
theorem aux_lem_29034 : AuxNs2820 := by
  intro aux_sym_3081 p _ _ W n ζ ξ κ _ _ _ rule aux_sym_8187 A σ I τ _ _ _ _ _ _ Z w L a aux_sym_5944 hw hL
  classical
  obtain ⟨i, g, aux_sym_6395, hg⟩ := aux_sym_3081 p A σ w hw
  obtain ⟨V, h_step_14523, -, -⟩ := rule.aux_sym_2695 (B := Unit) Z Z aux_sym_5944 aux_sym_5944
  let e : A ⊕ Unit ≃ Option A := (Equiv.optionEquivSumPUnit A).symm
  let g' : Matrix (A ⊕ Unit) (A ⊕ Unit) (AuxNs265 p) := g.submatrix e e
  let P : Matrix σ (A ⊕ Unit) (AuxNs265 p) := (matrixDef_337 i).map (Int.cast : ℤ → AuxNs265 p)
  let Q : Matrix A (A ⊕ Unit) (AuxNs265 p) :=
      (matrixDef_337 (Function.Embedding.refl A)).map (Int.cast : ℤ → AuxNs265 p)
  have hdet' : g'.det = 1 := by simp [g', Matrix.det_submatrix_equiv_self, aux_sym_6395]
  have h_step_38128 : P * g' = w * Q := by
    refine Matrix.ext fun α y => ?_
    rcases y with l | u
    · rw [show Sum.inl l = Sum.inl ((Function.Embedding.refl A) l) from rfl, eq_of_matrix_lem_797]
      simp [g', e, P, Matrix.mul_apply, matrixDef_337, (hg α).2 l]
    · simp [g', e, P, Q, Matrix.mul_apply, matrixDef_337, (hg α).1]
  obtain ⟨-, h_step_27897⟩ := aux_sym_8187 g' hdet'
  obtain ⟨E, hE, h_step_42453⟩ := h_step_27897 (Sum.elim Z V) (fun j => L j * P) a h_step_14523 fun j =>
      of_matrix_lem_26 i (hL j)
  have hsub : AuxNs2909 fun ω α => E (Sum.inl (i α)) ω := by
    have hinj : Function.Injective fun α => (Sum.inl (i α) : A ⊕ Unit) :=
      Sum.inl_injective.comp i.injective
    exact hE.comp (aux_lem_30302 (AddMonoidHom.pi fun α => Pi.evalAddMonoidHom _ (Sum.inl (i α)))
      fun c => ⟨Function.extend _ c 0, funext fun α => hinj.extend_apply c 0 α⟩)
  refine ⟨fun α => E (Sum.inl (i α)), hsub, fun ε hε => ?_⟩
  obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, hN⟩ := h_step_42453 ε hε
  refine ⟨Φ, Ψ, hΦ, hΨ, hinv, fun j => ?_⟩
  have h_step_42058 : (fun α ω => ∑ β, ((matrixDef_337 i α β : ℤ) : ZMod (p ^ n)) * E β ω) = fun α =>
      E (Sum.inl (i α)) := by
    funext α ω
    exact sum_eq_lem_540 i (fun β => E β ω) α
  have h_step_311 : (fun ω α => ∑ β, ((matrixDef_337 i α β : ℤ) : ZMod (p ^ n)) * E β ω) = fun ω α =>
      E (Sum.inl (i α)) ω := by
    funext ω α
    exact sum_eq_lem_540 i (fun β => E β ω) α
  have hZ' : (fun l ω => ∑ β, ((matrixDef_337 (Function.Embedding.refl A) l β : ℤ) : ZMod (p ^ n)) *
      Sum.elim Z V β ω) = Z := by
    funext l ω
    exact sum_eq_lem_540 (Function.Embedding.refl A) (fun β => Sum.elim Z V β ω) l
  have h_step_32611 : (fun ω l => ∑ β, ((matrixDef_337 (Function.Embedding.refl A) l β : ℤ) : ZMod (p ^ n)) *
      Sum.elim Z V β ω) = fun ω l => Z l ω := by
    funext ω l
    exact sum_eq_lem_540 (Function.Embedding.refl A) (fun β => Sum.elim Z V β ω) l
  have h1 := rule.pull E (matrixDef_337 i) (L j) (a j) hE (by rw [h_step_311]; exact hsub) (hL j)
  have h2 := rule.pull (Sum.elim Z V) (matrixDef_337 (Function.Embedding.refl A)) (L j * w) (a j) h_step_14523
    (by rw [h_step_32611]; exact aux_sym_5944) (of_matrix_lem_45 (hL j) hw)
  rw [h_step_42058] at h1
  rw [hZ'] at h2
  have h3 : L j * w * Q = L j * P * g' := by rw [Matrix.mul_assoc, ← h_step_38128, ← Matrix.mul_assoc]
  have hj := hN j
  beta_reduce at hj h1 h2 ⊢
  rw [h1, h2, h3]
  exact hj

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058

def AuxNs1611 : Prop := AuxNs3848 → AuxNs5594 → AuxNs5140 →
    primeDef_21 fun {p} _ _ _ {n} ζ ξ _ =>
  matrixZmodNnrealDef_4 ξ → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → aux_sym_1797 → ZMod (p ^ n)) a
      (α γ : σ) (i : ℕ)
    (t : aux_sym_1256.aux_sym_7932 p), α ≠ γ → AuxNs2909 (fun ω α => E α ω) →
        (∀ m, aux_sym_5807 (fun j => a (α, j)) (m + i) ≤ aux_sym_5807 (fun j => a (γ, j)) m) →
    ξ E ((1 : Matrix σ σ (AuxNs265 p)).updateRow α
      (Pi.single α (1 : AuxNs265 p) + ((p : AuxNs265 p) ^ i * WittVector.teichmuller p t) •
          (Pi.single γ (1 : AuxNs265 p) : σ → AuxNs265 p)))
      a = ζ E a

def AuxNs3195 : Prop := AuxNs3848 → auxDef_5487 → AuxNs6850 → AuxNs3135 → AuxNs5594 → AuxNs5140 →
    AuxNs1611 →
  primeDef_21 fun {p} _ _ _ {n} ζ ξ _ => matrixZmodNnrealDef_4 ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → aux_sym_1797 → ZMod (p ^ n)) a (u : σ → AuxNs265 p),
    AuxNs2909 (fun ω α => E α ω) → (∀ α, (p : AuxNs265 p) ∣ u α - 1) → ξ E (Matrix.diagonal u) a = ζ E a

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100

end

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100
open aux_sym_5167.aux_sym_10058

theorem aux_lem_2467 (h_step_6512 : auxDef_5487) (gram : AuxNs3135) (sub : AuxNs6850) (h_step_36330 : AuxNs5594)
    (aux_sym_8355 : AuxNs5140) (h_step_47687 : AuxNs1611) (one : AuxNs3195) :
        matrixZmodDef_32 :=
  fun lim => one lim h_step_6512 sub gram h_step_36330 aux_sym_8355 h_step_47687

theorem aux_lem_16474 (h_step_6512 : auxDef_5487) (gram : AuxNs3135) (sub : AuxNs6850) (normal : AuxNs4754)
    (h_step_36330 : AuxNs5594)
    (aux_sym_8355 : AuxNs5140) (h_step_47687 : AuxNs1611) (one : AuxNs3195)
    (unit : AuxNs3209)
    (h_step_33757 : AuxNs5759) (aux_sym_4519 : AuxNs3212) : auxDef_7281 :=
  aux_lem_7338 h_step_6512 gram sub normal h_step_36330 aux_sym_8355
    (aux_lem_2467 h_step_6512 gram sub h_step_36330 aux_sym_8355 h_step_47687 one) unit h_step_33757 aux_sym_4519

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058
open aux_sym_4249.AuxNs4096 (AuxNs285 aux_sym_7087 aux_sym_2222)

private theorem aux_eq_lem_8815 (lim : AuxNs3848) {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} (aux_sym_1256.aux_sym_7932 p)}
    {x y : M.F}
    (C : ℝ) (h : ∀ ε > 0, aux_sym_7087 x y (C * ε)) : x = y := by
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  refine (lim p M fun _ => x).2.1 x y ⟨0, .of_forall fun D => aux_sym_7087.aux_sym_169 x (by simp)⟩
      ⟨C, .of_forall fun D => ?_⟩
  have e := h (1 / (p : ℝ) ^ D) (by positivity)
  rwa [mul_one_div] at e

private theorem aux_lem_9340 {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} (aux_sym_1256.aux_sym_7932 p)} {x y : M.F} {c : ℝ}
    (t : ℝ≥0) (h : aux_sym_7087 x y c) : aux_sym_7087 (t • x) (t • y) (t * c) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_10020.nnreal_eq_zero_lem_2]
    exact aux_sym_7087.aux_sym_169 _ (by simp)
  have tpos : (0 : ℝ) < t := by positivity
  refine ⟨fun a => ?_, fun a => ?_⟩ <;> rw [aux_sym_6440.aux_sym_10291 ht, aux_sym_6440.aux_sym_10291 ht]
  · convert h.1 (a / t) using 2
    field_simp
  · convert h.2 (a / t) using 2
    field_simp

private theorem matrix_lem_148 {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] :
    AuxNs564 (1 : Matrix σ σ (AuxNs265 p)) := by
  have e : (fun α l => ((1 : Matrix σ σ (AuxNs265 p)) α l).coeff 0) = fun α =>
      Pi.basisFun (aux_sym_1256.aux_sym_7932 p) σ α := by
    ext α l
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    split_ifs <;> simp
  unfold AuxNs564
  rw [e]
  exact (Pi.basisFun _ _).linearIndependent

theorem aux_lem_20813 : auxDef_5487 := by
  intro lim p _ _ W n ζ ξ κ _ _ ex rule tr
  obtain ⟨κ₁, l, z⟩ := ex.zeta
  classical
  refine ⟨fun {A σ} _ _ _ Z w a b aux_sym_5944 hw => ?_, fun {A σ} _ _ _ Z w t a aux_sym_5944 hw => ?_⟩
  · obtain ⟨E, hE, aux_sym_3679⟩ := tr (I := Fin 3) (τ := fun _ => σ) Z w (fun _ => 1) ![a, b, a + b] aux_sym_5944 hw
      fun _ => matrix_lem_148
    refine aux_eq_lem_8815 lim 3 fun ε hε => ?_
    obtain ⟨Φ, Ψ, hΦ, hΨ, -, hN⟩ := aux_sym_3679 ε hε
    have n0 := hN 0
    have n1 := hN 1
    have aux_sym_6544 := hN 2
    simp only [Matrix.one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons,
      Matrix.tail_cons, rule.base E _ hE, z.add E a b hE] at n0 n1 aux_sym_6544
    rw [aux_sym_2222, aux_sym_3844.aux_sym_1736] at aux_sym_6544
    have := aux_sym_6544.symm.trans (n0.box n1)
    exact this.mono (by linarith)
  · obtain ⟨E, hE, aux_sym_3679⟩ := tr (I := Fin 2) (τ := fun _ => σ) Z w (fun _ => 1) ![a, t • a] aux_sym_5944 hw
      fun _ => matrix_lem_148
    refine aux_eq_lem_8815 lim (1 + t) fun ε hε => ?_
    obtain ⟨Φ, Ψ, hΦ, hΨ, -, hN⟩ := aux_sym_3679 ε hε
    have n0 := hN 0
    have n1 := hN 1
    simp only [Matrix.one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, rule.base E _ hE,
      z.smul E t a hE] at n0 n1
    rw [aux_sym_2222, aux_sym_3844.aux_sym_10195] at n1
    have := n1.symm.trans (aux_lem_9340 t n0)
    exact this.mono (by nlinarith)

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100

end

end
