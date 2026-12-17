import Proofs.Matrix.MatrixDetSubmoduleNeZero20
import Proofs.Polynomial.PolyMatrixDet82
import Proofs.Matrix.MatrixComplex25

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace AuxNs1671.AuxNs30
open Matrix Complex aux_sym_6671 aux_sym_6671.L AuxNs1671.S Set Filter Topology
open aux_sym_2832 (aux_sym_2758 aux_sym_267)
section
variable {ι κ κ' h_step_54886 : Type} {𝓡 : Subalgebra ℂ (ι → ℂ)} {M M' : ι → Matrix κ κ' ℂ} {v v' : ι → κ → ℂ}
def AuxNs2769 (𝓡 : Subalgebra ℂ (ι → ℂ)) (M : ι → Matrix κ κ' ℂ) : Prop := ∀ i j, (fun x => M x i j) ∈ 𝓡
def AuxNs2107 (𝓡 : Subalgebra ℂ (ι → ℂ)) (v : ι → κ → ℂ) : Prop := ∀ i, (fun x => v x i) ∈ 𝓡
theorem aux_sym_2745 (z : ℂ) : (fun _ => z) ∈ 𝓡 := 𝓡.algebraMap_mem z
theorem aux_sym_5526 {s : Finset κ} {f : κ → ι → ℂ} (h : ∀ i, f i ∈ 𝓡) : (fun x => ∑ i ∈ s, f i x) ∈ 𝓡 := Finset.sum_fn s f ▸ sum_mem fun i _ => h i
theorem AuxNs2769.c (A : Matrix κ κ' ℂ) : AuxNs2769 𝓡 fun _ => A := fun _ _ => aux_sym_2745 _
theorem AuxNs2107.c (A : κ → ℂ) : AuxNs2107 𝓡 fun _ => A := fun _ => aux_sym_2745 _
theorem AuxNs2769.aux_sym_79 (h : AuxNs2769 𝓡 M) : AuxNs2769 𝓡 fun x => (M x)ᵀ := fun i j => h j i
theorem AuxNs2769.add (h : AuxNs2769 𝓡 M) (h' : AuxNs2769 𝓡 M') : AuxNs2769 𝓡 fun x => M x + M' x := fun i j => add_mem (h i j) (h' i j)
theorem AuxNs2769.aux_sym_10448 (h : AuxNs2769 𝓡 M) (c : ℂ) : AuxNs2769 𝓡 fun x => c • M x := fun i j => mul_mem (aux_sym_2745 c) (h i j)
theorem AuxNs2107.add (h : AuxNs2107 𝓡 v) (h' : AuxNs2107 𝓡 v') : AuxNs2107 𝓡 fun x => v x + v' x := fun i => add_mem (h i) (h' i)
theorem AuxNs2107.aux_sym_60 (h : AuxNs2107 𝓡 v) (h' : AuxNs2107 𝓡 v') : AuxNs2107 𝓡 fun x => v x - v' x := fun i => sub_mem (h i) (h' i)
theorem AuxNs2107.aux_sym_10448 (h : AuxNs2107 𝓡 v) (c : ℂ) : AuxNs2107 𝓡 fun x => c • v x := fun i => mul_mem (aux_sym_2745 c) (h i)
theorem AuxNs2107.ad {n : ℕ} (L : MatrixSumStruct n) {v : ι → aux_sym_3583 n ℂ} (h : AuxNs2107 𝓡 v) : AuxNs2769 𝓡 fun x => ad L ℂ (v x) := fun i j => by
  simp only [aux_sym_6671.ad, Matrix.sum_apply]; exact aux_sym_5526 fun l => mul_mem (h l) (aux_sym_2745 _)
variable [Fintype κ']
theorem AuxNs2769.mul {N : ι → Matrix κ' h_step_54886 ℂ} (h : AuxNs2769 𝓡 M) (h' : AuxNs2769 𝓡 N) : AuxNs2769 𝓡 fun x => M x * N x := fun i j => aux_sym_5526 fun l => mul_mem (h i l) (h' l j)
theorem AuxNs2769.aux_sym_192 {u : ι → κ' → ℂ} (h : AuxNs2769 𝓡 M) (h' : AuxNs2107 𝓡 u) : AuxNs2107 𝓡 fun x => M x *ᵥ u x := fun i => aux_sym_5526 fun l => mul_mem (h i l) (h' l)
variable [DecidableEq κ'] {N : ι → Matrix κ' κ' ℂ}
theorem AuxNs2769.det (h : AuxNs2769 𝓡 N) : (fun x => (N x).det) ∈ 𝓡 := by
  simp only [det_apply']
  exact aux_sym_5526 fun σ => mul_mem (aux_sym_2745 _) (Finset.prod_fn Finset.univ (fun i x => N x (σ i) i) ▸ prod_mem fun i _ => h _ i)
theorem AuxNs2769.aux_decl_130 (h : AuxNs2769 𝓡 N) (d : (fun x => (N x).det⁻¹) ∈ 𝓡) : AuxNs2769 𝓡 fun x => (N x)⁻¹ := fun i j => by
  have : AuxNs2769 𝓡 fun x => (N x).updateRow j (Pi.single i 1) := fun p q => by
    simp only [updateRow_apply]
    split_ifs
    exacts [aux_sym_2745 _, h p q]
  rw [show (fun x => (N x)⁻¹ i j) = fun x => (N x).det⁻¹ * ((N x).updateRow j (Pi.single i 1)).det from funext fun x => by
    rw [Matrix.inv_def, Matrix.smul_apply, adjugate_apply, Ring.inverse_eq_inv', smul_eq_mul]]
  exact mul_mem d this.det
def aux_sym_5420 {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] (x : X) : Subalgebra ℂ (X → ℂ) where
  carrier := {f | AnalyticAt ℂ f x}
  mul_mem' := AnalyticAt.mul
  add_mem' := AnalyticAt.add
  algebraMap_mem' _ := analyticAt_const
def aux_sym_6909 (S : Set ι) (t : ι → ℝ) : Subalgebra ℂ (ι → ℂ) where
  carrier := {f | ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ x ∈ S, ‖f x‖ ≤ C * max 1 (t x) ^ k}
  algebraMap_mem' z := ⟨‖z‖, 0, norm_nonneg _, fun _ _ => by simp⟩
  mul_mem' := fun ⟨C, k, p, h⟩ ⟨C', k', p', h'⟩ => ⟨C * C', k + k', mul_nonneg p p', fun y u => by
    rw [Pi.mul_apply, norm_mul, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (h y u) (h' y u) (norm_nonneg _) ((norm_nonneg _).trans (h y u))⟩
  add_mem' := fun ⟨C, k, p, h⟩ ⟨C', k', p', h'⟩ => ⟨C + C', k + k', add_nonneg p p', fun y u => by
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((h y u).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_max_left _ _) (k.le_add_right k')) p))
      ((h' y u).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_max_left _ _) (k'.le_add_left k)) p')))⟩
theorem aux_lem_8129 {S : Set ι} {t : ι → ℝ} {f : ι → ℂ} (C : ℝ) (k : ℕ) (p : 0 ≤ C) (h : ∀ x ∈ S, ‖f x‖ ≤ C * max 1 (t x) ^ k) : f ∈ aux_sym_6909 S t :=
  ⟨C, k, p, h⟩
theorem mem_of_complex_norm_lem_3 {S : Set ι} {t : ι → ℝ} {f f' : ι → ℂ} (h : f' ∈ aux_sym_6909 S t) (u : ∀ x ∈ S, ‖f x‖ ≤ ‖f' x‖) : f ∈ aux_sym_6909 S t :=
  let ⟨C, k, p, q⟩ := h; ⟨C, k, p, fun x v => (u x v).trans (q x v)⟩
theorem complex_norm_mem_lem_4 {S : Set ι} {t : ι → ℝ} {u : ι → κ' → ℂ} (h : AuxNs2107 (aux_sym_6909 S t) u) (C : ℝ) (N : ℕ) :
    (fun x => ((C * (1 + ‖u x‖) ^ N : ℝ) : ℂ)) ∈ aux_sym_6909 S t := by
  push_cast
  refine mul_mem (aux_sym_2745 _) (pow_mem (add_mem (aux_sym_2745 _) (mem_of_complex_norm_lem_3 (aux_sym_5526 (s := Finset.univ) fun i => mem_of_complex_norm_lem_3 (f := fun x => (‖u x i‖ : ℂ)) (h i)
    fun _ _ => by simp) fun x _ => ?_)) N)
  rw [← ofReal_sum, norm_real, norm_real, norm_norm]
  exact ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => Finset.single_le_sum (f := fun i => ‖u x i‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ i)).trans (le_abs_self _)
end
variable {n : ℕ} {D : aux_sym_2482 n} {μ₀ μ μ' x y s : aux_sym_3583 n ℂ} {J : aux_sym_3583 n ℝ} {a b : aux_sym_5046 n ℝ} {B B' B₁ : aux_sym_2504 D μ₀} {χ : aux_sym_3583 n ℚ}
  {A : Matrix (Fin n) (Fin (aux_sym_3558 D μ₀)) ℂ}
theorem aux_sym_111 {m : ℕ} {N : aux_sym_5046 n ℂ} {F : Matrix (Fin n) (Fin m) ℂ} (h : N * F = 0) (r : F.rank = n - N.rank) (u : N *ᵥ x = 0) : ∃ c, F *ᵥ c = x := by
  have := N.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at this
  exact (Submodule.eq_of_le_of_finrank_eq (S₁ := F.mulVecLin.range) (S₂ := N.mulVecLin.ker) (by
    rintro _ ⟨c, rfl⟩; exact (mulVec_mulVec c N F).trans (by rw [h, zero_mulVec])) (r.trans (by rw [rank]; omega))).ge u
theorem aux_lem_29296 (h : AuxNs564 D μ₀ μ B) : (ad D.L ℂ μ + 1)ᵀ * of B = 0 := by
  rw [transpose_add, transpose_one, Matrix.add_mul, h.2.1, Matrix.one_mul, neg_add_cancel]
theorem aux_eq_lem_14501 (aux_sym_3015 : auxDef_6503) (h : μ ∈ aux_sym_94 D μ₀) : aux_sym_94 D μ = aux_sym_94 D μ₀ ∧ aux_sym_3558 D μ = aux_sym_3558 D μ₀ := by
  have k : ∀ μ₀ μ, μ ∈ aux_sym_94 D μ₀ → aux_sym_3558 D μ₀ ≤ aux_sym_3558 D μ := fun μ₀ μ u => by
    obtain ⟨B₀, A, Ω, Φ, -, -, c, -, -, -, -, f, -⟩ := aux_sym_3015 n D μ₀ (connectedComponentIn_nonempty_iff.1 ⟨μ, u⟩)
    obtain ⟨w, v, rfl⟩ := c.surjOn u
    have := rank_add_rank_le_card_of_mul_eq_zero (aux_lem_29296 (f w v))
    rw [(f w v).2.2, rank_transpose, Fintype.card_fin] at this
    exact Nat.le_sub_of_add_le' this
  have e : aux_sym_94 D μ = aux_sym_94 D μ₀ := (connectedComponentIn_eq h).symm
  exact ⟨e, le_antisymm (k _ _ (e ▸ mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨μ, h⟩))) (k _ _ h)⟩
theorem aux_sym_822 (aux_sym_3015 : auxDef_6503) (aut : auxDef_11238) (h : μ₀ ∈ aux_sym_8060 D) : AuxStruct232 D μ₀ := by
  obtain ⟨B₀, A, Ω, Φ, -, -, c, -, -, -, -, f, -⟩ := aux_sym_3015 n D μ₀ h
  refine ⟨(aut n D μ₀ h).1, fun μ u => ((aut n D μ₀ h).2.1 μ u).1, fun μ u => (c.surjOn u).elim fun w v => ⟨_, v.2 ▸ f w v.1⟩,
    fun μ B B' u u' => ?_⟩
  choose g e using fun j => aux_sym_111 (x := fun i => B' i j) (aux_lem_29296 u) (by rw [u.2.2, rank_transpose, ← (aux_eq_lem_14501 aux_sym_3015 u.1).2, aux_sym_3558])
    (funext fun i => congrFun₂ (aux_lem_29296 u') i j)
  have e' : of B' = of B * of fun i j => g j i := Matrix.ext fun i j => (congrFun (e j) i).symm
  refine ⟨_, ((isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1 (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq
    (S := (of fun i j => g j i).mulVecLin.range) (le_antisymm (Submodule.finrank_le _) ?_))))).ne_zero, e'⟩
  rw [Module.finrank_fin_fun]
  exact u'.2.2.ge.trans (e' ▸ rank_mul_le_right _ _)
theorem aux_lem_15976 (aux_sym_3015 : auxDef_6503) (aut : auxDef_11238) : auxDef_8867 := fun _ _ _ h _ W A => (aux_sym_822 aux_sym_3015 aut h).aux_lem_15976 A W
theorem aux_sym_9946 (h : AuxNs94 D J) (x) : ad D.L ℂ (complexDef_265 D J) *ᵥ ad D.L ℂ (complexDef_265 D J) *ᵥ ad D.L ℂ (complexDef_265 D J) *ᵥ x = ad D.L ℂ (complexDef_265 D J) *ᵥ x := by
  rw [← aux_decl_456 (D := D) x]
  simp only [mulVec_add, complex_eq_lem_436 h (aux_lem_419 x), (complex_lem_39 h (aux_sym_341 x)).1.2, complex_eq_lem_757 h (aux_sym_1112 x), mulVec_neg, neg_neg]
theorem aux_sym_2427 (h : AuxNs94 D J) (u : ad D.L ℂ (complexDef_265 D J) *ᵥ x = -x) (v : ad D.L ℂ (complexDef_265 D J) *ᵥ y = -y) : ad D.L ℂ x *ᵥ y = 0 := by
  have e : ad D.L ℂ (complexDef_265 D J) *ᵥ ad D.L ℂ x *ᵥ y = (-2 : ℂ) • ad D.L ℂ x *ᵥ y := by rw [aux_sym_211, u, v, aux_eq_lem_14178, neg_mulVec, mulVec_neg]; module
  have := aux_sym_9946 h (ad D.L ℂ x *ᵥ y)
  simp only [e, mulVec_smul] at this
  linear_combination (norm := module) -(6 : ℂ)⁻¹ • this
theorem eq_of_complex_lem_132 (h : AuxNs94 D J) (u : s ∈ G D ℂ 2) : aux_sym_344 D s *ᵥ complexDef_265 D J = complexDef_265 D J + s := by rw [aux_sym_344, add_mulVec, one_mulVec, aux_eq_lem_10312, complex_eq_lem_757 h u, neg_neg]
theorem aux_sym_1413 {χ : aux_sym_3583 n ℝ} (P : aux_sym_7951 D J χ) : ∃ c : ℝ, 0 < c ∧ ∀ x, aux_sym_10141 D J x → c * ‖x‖ ^ 2 ≤ -aux_sym_9083 D χ x := by
  refine (((isCompact_sphere (0 : aux_sym_3583 n ℂ) 1).inter_right (t := {x | aux_sym_10141 D J x}) ((G D ℂ 1).closed_of_finiteDimensional.inter
    (isClosed_eq (by fun_prop) (by fun_prop)))).exists_forall_le' (f := fun x => -aux_sym_9083 D χ x) (Continuous.continuousOn (by
      unfold aux_sym_9083 ad; fun_prop)) fun x u => neg_pos.2 (lt_of_not_ge fun v => by simpa [u.2.aux_sym_191 P v] using u.1)).imp fun c q => ⟨q.1, fun x u => ?_⟩
  by_cases z : x = 0
  · simp [z, aux_sym_9083]
  have p := norm_pos_iff.2 z
  have := q.2 (((‖x‖ : ℂ))⁻¹ • x) ⟨by simp [norm_smul, p.ne'], Submodule.smul_mem _ _ u.1, by rw [mulVec_smul, u.2, smul_neg]⟩
  rwa [norm_eq_of_complex_lem_14, norm_inv, norm_real, norm_norm, inv_pow, ← mul_neg, ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at this
structure aux_sym_7615 (J : aux_sym_3583 n ℝ) (A : Matrix (Fin n) (Fin (aux_sym_3558 D μ₀)) ℂ) (B₁ : aux_sym_2504 D μ₀) : Prop extends AuxStruct232 D μ₀ where
  pu : AuxNs94 D J
  fr : AuxNs564 D μ₀ (complexDef_265 D J) B₁
  hA : ∀ c, ad D.L ℂ (complexDef_265 D J) *ᵥ A *ᵥ c = -(A *ᵥ c)
  one : ∀ c, (of B₁)ᵀ *ᵥ A *ᵥ c = c
  aux_sym_625 : ∀ x, ad D.L ℂ (complexDef_265 D J) *ᵥ x = -x → ∃ c, A *ᵥ c = x
  tr : ∀ B ∈ auxDef_241 D μ₀, ((of B)ᵀ * A).det ≠ 0
  pt : ∀ μ ∈ aux_sym_94 D μ₀, ∃ J' ∈ aux_sym_7783 D J, AuxNs49 D ℂ *ᵥ μ = complexDef_265 D J'
  size : ∃ (C : ℝ) (N : ℕ), ∀ a, auxDef_4889 D μ₀ a → ∀ i j, |a i j| + |a⁻¹ i j| ≤ C * (1 + ‖aux_sym_267 a *ᵥ complexDef_265 D J‖) ^ N
def aux_sym_4323 (J : aux_sym_3583 n ℝ) (A : Matrix (Fin n) (Fin (aux_sym_3558 D μ₀)) ℂ) (B : aux_sym_2504 D μ₀) : aux_sym_3583 (aux_sym_3558 D μ₀) ℂ := ((of B)ᵀ * A)⁻¹ *ᵥ (of B)ᵀ *ᵥ complexDef_265 D J
def aux_sym_9439 (A : Matrix (Fin n) (Fin (aux_sym_3558 D μ₀)) ℂ) (B : aux_sym_2504 D μ₀) : ℂ := ((of B)ᵀ * A).det⁻¹
def ex (J : aux_sym_3583 n ℝ) (A : Matrix (Fin n) (Fin (aux_sym_3558 D μ₀)) ℂ) (χ : aux_sym_3583 n ℚ) (B : aux_sym_2504 D μ₀) : ℂ := aux_sym_2758 (aux_decl_221 ℂ χ ⬝ᵥ aux_sym_3199 D ℂ *ᵥ A *ᵥ aux_sym_4323 J A B)
theorem eq_of_complex_lem_1061 (h : aux_sym_5046 n ℂ) : (of (aux_sym_192 h B))ᵀ = (of B)ᵀ * h := (transpose_mul hᵀ (of B)).trans (by rw [transpose_transpose])
theorem aux_eq_lem_9832 (g) : (of (aux_sym_9945 B g))ᵀ = gᵀ * (of B)ᵀ := transpose_mul (of B) g
theorem of_subalgebra_complex_lem_4 {ι : Type} {𝓡 : Subalgebra ℂ (ι → ℂ)} {β : ι → aux_sym_2504 D μ₀} (h : AuxNs2769 𝓡 fun x => of (β x)) (d : (fun x => aux_sym_9439 A (β x)) ∈ 𝓡) :
    AuxNs2107 𝓡 fun x => aux_sym_4323 J A (β x) := ((h.aux_sym_79.mul (.c A)).aux_decl_130 d).aux_sym_192 (h.aux_sym_79.aux_sym_192 (.c _))
variable (K : aux_sym_7615 J A B₁)
include K
theorem aux_sym_7615.aux_iff_lem_525 (m : B ∈ auxDef_241 D μ₀) {c} : aux_sym_4323 J A B = c ↔ (of B)ᵀ *ᵥ A *ᵥ c = (of B)ᵀ *ᵥ complexDef_265 D J :=
  ⟨fun e => by rw [← e, aux_sym_4323, mulVec_mulVec, mulVec_mulVec, mul_nonsing_inv _ (K.tr B m).isUnit, one_mulVec], fun e => by
    rw [aux_sym_4323, ← e, mulVec_mulVec c, mulVec_mulVec, nonsing_inv_mul _ (K.tr B m).isUnit, one_mulVec]⟩
theorem aux_sym_7615.aux_decl_519 (u : s ∈ G D ℂ 2) : aux_sym_344 D s * A = A := aux_eq_lem_4159 fun c => by
  rw [← mulVec_mulVec, aux_sym_344, add_mulVec, one_mulVec, aux_eq_lem_10312, complex_eq_zero_lem_20 K.pu (K.hA c) u, neg_zero, add_zero]
theorem aux_sym_7615.eq_of_det_lem_24 (m : B ∈ auxDef_241 D μ₀) {g} (d : g.det ≠ 0) : aux_sym_4323 J A (aux_sym_9945 B g) = aux_sym_4323 J A B := by
  obtain ⟨μ, u⟩ := m
  rw [K.aux_iff_lem_525 ⟨μ, of_det_lem_17 d u⟩, aux_eq_lem_9832, ← mulVec_mulVec, ← mulVec_mulVec, (K.aux_iff_lem_525 ⟨μ, u⟩).1 rfl]
theorem aux_sym_7615.eq_of_complex_lem_35 (m : B ∈ auxDef_241 D μ₀) (u : s ∈ G D ℂ 2) : A *ᵥ aux_sym_4323 J A (aux_sym_192 (aux_sym_344 D s) B) = A *ᵥ aux_sym_4323 J A B + s := by
  obtain ⟨σ, rfl⟩ := K.aux_sym_625 s (complex_eq_lem_757 K.pu u)
  rw [← mulVec_add, (K.aux_iff_lem_525 (m.elim fun _ v => ⟨_, K.of_complex_lem_632 u v⟩) (c := aux_sym_4323 J A B + σ)).2]
  rw [eq_of_complex_lem_1061, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec _ _ A, K.aux_decl_519 u, eq_of_complex_lem_132 K.pu u, mulVec_add, mulVec_add, mulVec_add, (K.aux_iff_lem_525 m).1 rfl]
theorem aux_sym_7615.aux_sym_5420 (m : B ∈ auxDef_241 D μ₀) : aux_sym_9439 A ∈ aux_sym_5420 B ∧ AuxNs2107 (aux_sym_5420 B) (aux_sym_4323 J A) :=
  have h : AuxNs2769 (AuxNs30.aux_sym_5420 B) fun x => of x := aux_lem_11905 B
  have d : aux_sym_9439 A ∈ AuxNs30.aux_sym_5420 B := AnalyticAt.inv (h.aux_sym_79.mul (.c A)).det (K.tr B m)
  ⟨d, of_subalgebra_complex_lem_4 h d⟩
theorem aux_sym_7615.aux_lem_27670 : aux_sym_4509 D μ₀ 1 0 (aux_sym_9439 A) := ⟨fun _ m => AnalyticAt.analyticWithinAt (K.aux_sym_5420 m).1, fun B _ g d => by
  rw [aux_sym_9439, aux_eq_lem_9832, Matrix.mul_assoc, det_mul, det_transpose, pow_one, mul_inv, mul_right_comm, inv_mul_cancel₀ d, one_mul, aux_sym_9439], fun s u B _ => by
  rw [aux_sym_9439, eq_of_complex_lem_1061, Matrix.mul_assoc, K.aux_decl_519 u, aux_sym_9439]; simp [aux_sym_2758, aux_decl_221, dotProduct]⟩
theorem aux_sym_7615.aux_lem_14681 (χ) : aux_sym_4509 D μ₀ 0 χ (ex J A χ) := ⟨fun _ m => (AnalyticAt.cexp' (analyticAt_const.mul (show _ ∈ AuxNs30.aux_sym_5420 _ from
  aux_sym_5526 fun i => mul_mem (aux_sym_2745 _) ((AuxNs2769.c _).aux_sym_192 ((AuxNs2769.c A).aux_sym_192 (K.aux_sym_5420 m).2) i)))).analyticWithinAt, fun B m g d => by
  rw [ex, K.eq_of_det_lem_24 m d, pow_zero, mul_one, ex], fun s u B m => by
  rw [ex, K.eq_of_complex_lem_35 m u, mulVec_add, (aux_sym_8228 u).2.2, dotProduct_add, aux_eq_lem_4171, mul_comm, ex]⟩
theorem aux_sym_7615.aux_sym_1524 (u : auxDef_4889 D μ₀ a) : aux_sym_5908 D a := ⟨u.2.1, fun _ => eq_of_complex_lem_881 u, by
  obtain ⟨J', -, e⟩ := K.pt _ (aux_mem_lem_2098 u K.fr.1)
  have := congrArg star e
  rw [← complex_eq_lem_741.1, eq_of_matrix_complex_lem_91, eq_of_matrix_complex_lem_91, complex_eq_lem_147, complex_eq_lem_147, complex_eq_lem_741.1, mulVec_sub, mulVec_sub, e, mulVec_neg, mulVec_neg] at this
  exact neg_injective (sub_left_injective this)⟩
theorem aux_sym_7615.aux_sym_9366 (x) : A *ᵥ (of B₁)ᵀ *ᵥ x = (2 : ℂ)⁻¹ • (ad D.L ℂ (complexDef_265 D J) *ᵥ ad D.L ℂ (complexDef_265 D J) *ᵥ x - ad D.L ℂ (complexDef_265 D J) *ᵥ x) := by
  obtain ⟨c, e⟩ := K.aux_sym_625 ((2 : ℂ)⁻¹ • (ad D.L ℂ (complexDef_265 D J) *ᵥ ad D.L ℂ (complexDef_265 D J) *ᵥ x - ad D.L ℂ (complexDef_265 D J) *ᵥ x))
    (by rw [mulVec_smul, mulVec_sub, aux_sym_9946 K.pu]; module)
  have z : ∀ y, (of B₁)ᵀ *ᵥ ad D.L ℂ (complexDef_265 D J) *ᵥ y = -((of B₁)ᵀ *ᵥ y) := fun y => by
    rw [mulVec_mulVec, ← transpose_transpose (ad _ _ _), ← transpose_mul, K.fr.2.1, transpose_neg, neg_mulVec]
  rw [← e, ← K.one c, e, mulVec_smul, mulVec_sub, z, z]
  congr 1; module
theorem aux_sym_7615.aux_sym_6827 (cone : aux_sym_10665.auxDef_10560) : ∃ C : ℝ, ∀ a b, auxDef_4889 D μ₀ a → auxDef_4889 D μ₀ b → a * b = 1 → ∃ J' η, AuxNs94 D J' ∧
    AuxNs49 D ℂ *ᵥ aux_sym_267 a *ᵥ complexDef_265 D J = complexDef_265 D J' ∧ ‖aux_sym_9439 A (aux_sym_192 (aux_sym_267 b) B₁)‖ ≤ 1 ∧ ‖J'‖ ≤ C * ‖aux_sym_9439 A (aux_sym_192 (aux_sym_267 b) B₁)‖⁻¹ ^ 2 ∧ aux_sym_10141 D J η ∧
    (∀ χ, aux_sym_7951 D J (aux_decl_221 ℝ (-χ)) → ‖ex J A χ (aux_sym_192 (aux_sym_267 b) B₁)‖ ≤ Real.exp (aux_sym_9083 D (aux_decl_221 ℝ (-χ)) η)) ∧
    ad D.L ℂ (complexDef_265 D J') *ᵥ (aux_sym_918 D ℂ *ᵥ aux_sym_267 a *ᵥ aux_decl_221 ℂ D.w + η) = 0 := by
  obtain ⟨C, c⟩ := det_lem_24 K.pu cone
  refine ⟨|C|, fun a b u v e => ?_⟩
  obtain ⟨J', p, q⟩ := K.pt _ (aux_mem_lem_2098 u K.fr.1)
  obtain ⟨c1, c2⟩ := c a b J' (K.aux_sym_1524 u) (K.aux_sym_1524 v) e p q
  have aux_sym_10146 := aux_lem_25567 K.pu (K.aux_sym_1524 v)
  obtain ⟨g1, g2, aux_sym_8244⟩ := aux_sym_3533 K.pu (K.aux_sym_1524 u) (K.aux_sym_1524 v) e (η := -(A *ᵥ aux_sym_4323 J A (aux_sym_192 (aux_sym_267 b) B₁))) (by rw [mulVec_neg, K.hA]) (by
    have := K.aux_sym_9366 (aux_sym_267 b *ᵥ (complexDef_265 D J + -(A *ᵥ aux_sym_4323 J A (aux_sym_192 (aux_sym_267 b) B₁))))
    rw [mulVec_mulVec _ _ (aux_sym_267 b), ← eq_of_complex_lem_1061, mulVec_add (of _)ᵀ, mulVec_neg, (K.aux_iff_lem_525 (aux_mem_lem_1343 v ⟨_, K.fr⟩)).1 rfl, add_neg_cancel, mulVec_zero] at this
    linear_combination (norm := module) -(2 : ℂ) • this)
  have d : ‖aux_sym_9439 A (aux_sym_192 (aux_sym_267 b) B₁)‖⁻¹ = ‖(1 + aux_decl_244 D J * (aux_sym_267 b - 1)).det‖ * ‖(1 + aux_sym_1323 D J * (aux_sym_267 b - 1)).det‖ := by
    rw [aux_sym_9439, norm_inv, inv_inv, ← norm_mul, ← aux_decl_778 K.pu (K.aux_sym_1524 v), show aux_decl_244 D J + aux_sym_1323 D J + aux_sym_3199 D ℂ = A * (of B₁)ᵀ from aux_eq_lem_4159 fun x => by
      rw [← mulVec_mulVec, K.aux_sym_9366]
      conv_rhs => rw [← aux_decl_456 (D := D) x]
      simp only [aux_decl_244, aux_sym_1323, add_mulVec, ← mulVec_mulVec, smul_mulVec, sub_mulVec, neg_mulVec, one_mulVec, mulVec_add, (complex_lem_39 K.pu (aux_sym_341 x)).1.2,
        complex_eq_lem_757 K.pu (aux_sym_1112 x), mulVec_neg]
      module, Matrix.mul_assoc, det_one_add_mul_comm, eq_of_complex_lem_1061, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      show (of B₁)ᵀ * A = 1 from aux_eq_lem_4159 fun c => by rw [← mulVec_mulVec, K.one, one_mulVec], add_sub_cancel]
  refine ⟨J', _, aux_sym_7783.aux_lem_276 p, q, by rw [← inv_inv ‖_‖, d]; exact inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le c1 aux_sym_10146), c2.trans ?_, g1,
    fun χ P => ?_, q ▸ aux_sym_8244⟩
  · rw [d]
    exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_right (norm_nonneg _) aux_sym_10146) 2) (by positivity)
      (abs_nonneg C)
  · have := g2 _ P
    rw [show aux_sym_135 (aux_decl_221 ℝ (-χ)) = -aux_decl_221 ℂ χ from funext fun i => by simp [aux_sym_135, aux_decl_221], mulVec_neg _ (aux_sym_3199 D ℂ), neg_dotProduct_neg] at this
    rw [ex, norm_exp_eq_of_complex_lem_2, Real.exp_le_exp]
    nlinarith [g1.le P, Real.pi_gt_three]
theorem aux_sym_7615.aux_lem_6697 (cone : aux_sym_10665.auxDef_10560) (P : aux_sym_7951 D J (aux_decl_221 ℝ (-χ))) : aux_sym_6412 B₁ 0 χ (ex J A χ) := ⟨K.aux_lem_14681 χ, 1, 0, fun b v => by
  obtain ⟨_, c⟩ := K.aux_sym_6827 cone
  obtain ⟨_, η, -, -, -, -, e1, e2, -⟩ := c _ b (K.grp b b v v).2 v (nonsing_inv_mul _ v.1.isUnit)
  simpa using (e2 χ P).trans (Real.exp_le_one_iff.2 (e1.le P))⟩
theorem aux_sym_7615.complex_lem_323 (cone : aux_sym_10665.auxDef_10560) (i) : aux_sym_6412 B₁ 0 0 fun B => ((1 - aux_sym_3199 D ℂ) *ᵥ A *ᵥ aux_sym_4323 J A B) i := by
  refine ⟨⟨fun _ m => AnalyticAt.analyticWithinAt ((AuxNs2769.c _).aux_sym_192 ((AuxNs2769.c A).aux_sym_192 (K.aux_sym_5420 m).2) i), fun B m g d => by
    rw [K.eq_of_det_lem_24 m d, pow_zero, mul_one], fun s u B m => by
    rw [K.eq_of_complex_lem_35 m u, mulVec_add, sub_mulVec _ _ s, (aux_sym_8228 u).2.2]; simp [aux_sym_2758, aux_decl_221, dotProduct]⟩, ?_⟩
  obtain ⟨_, c⟩ := K.aux_sym_6827 cone
  obtain ⟨C, N, -, q⟩ := (AuxNs2769.c (1 - aux_sym_3199 D ℂ)).aux_sym_192 ((AuxNs2769.c A).aux_sym_192 (of_subalgebra_complex_lem_4 (J := J) (A := A) (𝓡 := aux_sym_6909 {a | auxDef_4889 D μ₀ a} aux_decl_53) (β := fun a => aux_sym_192 (aux_sym_267 a) B₁)
    (AuxNs2769.mul (AuxNs2769.aux_sym_79 (M := aux_sym_267) fun i j => aux_lem_8129 1 1 zero_le_one fun a _ => by simpa [aux_sym_267] using .inr (aux_sym_7684 a i j)) (.c (of B₁)))
    ⟨1, 0, zero_le_one, fun b v => by
      obtain ⟨_, _, -, -, e, -⟩ := c _ b (K.grp b b v v).2 v (nonsing_inv_mul _ v.1.isUnit)
      simpa using e⟩)) i
  exact ⟨C, N, fun a v => max_eq_right (aux_le_lem_4498 a) ▸ q a v⟩
theorem aux_sym_7615.aux_decl_456 (cone : aux_sym_10665.auxDef_10560) (P : aux_sym_7951 D J (aux_decl_221 ℝ (-χ))) : ∃ (C : ℝ) (N : ℕ), ∀ a, auxDef_4889 D μ₀ a → ∃ s ∈ G D ℝ 2,
    aux_decl_53 (a * aux_sym_344 D s) * ‖(aux_sym_9439 A * ex J A χ) (aux_sym_192 (aux_sym_267 a) B₁)‖ ^ (N + 1) ≤ C ∧ aux_decl_53 (a * aux_sym_344 D s)⁻¹ * ‖(aux_sym_9439 A * ex J A χ) (aux_sym_192 (aux_sym_267 a) B₁)‖ ^ (N + 1) ≤ C := by
  obtain ⟨C, c⟩ := K.aux_sym_6827 cone
  obtain ⟨κ, h_step_15108, q⟩ := aux_sym_1413 P
  obtain ⟨Z, N, z⟩ := K.size
  choose! Y η c1 c2 aux_sym_10146 aux_sym_10046 aux_sym_4544 aux_sym_6327 aux_sym_6317 using fun b (v : auxDef_4889 D μ₀ b) => c _ b (K.grp b b v v).2 v (nonsing_inv_mul _ v.1.isUnit)
  obtain ⟨ε, e⟩ : ∃ ε : aux_sym_5046 n ℝ → ℝ, ∀ a, ‖(aux_sym_9439 A * ex J A χ) (aux_sym_192 (aux_sym_267 a) B₁)‖ = ε a := ⟨_, fun _ => rfl⟩
  have t : ∀ b, auxDef_4889 D μ₀ b → 0 < ε b ∧ ε b ≤ 1 ∧ ‖Y b‖ ≤ |C| * max 1 (ε b)⁻¹ ^ 2 ∧ ‖η b‖ ≤ (1 + κ⁻¹) * max 1 (ε b)⁻¹ ^ 1 := fun b v => by
    have d0 : 0 < ‖aux_sym_9439 A (aux_sym_192 (aux_sym_267 b) B₁)‖ := norm_pos_iff.2 (inv_ne_zero (K.tr _ (aux_mem_lem_1343 v ⟨_, K.fr⟩)))
    have x0 : 0 < ‖ex J A χ (aux_sym_192 (aux_sym_267 b) B₁)‖ := norm_pos_iff.2 (aux_ne_zero_lem_412 _)
    have x1 := aux_sym_6327 b v χ P
    have aux_sym_9368 := x1.trans (Real.exp_le_one_iff.2 ((aux_sym_4544 b v).le P))
    have aux_sym_9616 := aux_sym_10146 b v
    have aux_sym_647 := (le_inv_mul_iff₀ h_step_15108).2 ((q _ (aux_sym_4544 b v)).trans (((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)).trans
      ((Real.exp_neg _).trans_le ((inv_anti₀ (mul_pos d0 x0) ((mul_le_of_le_one_left x0.le aux_sym_9616).trans x1)).trans (le_max_right 1 _)))))
    rw [← e, Pi.mul_apply, norm_mul]
    exact ⟨mul_pos d0 x0, mul_le_one₀ aux_sym_9616 x0.le aux_sym_9368, (aux_sym_10046 b v).trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (inv_pos.2 d0).le
      (le_max_of_le_right (inv_anti₀ (mul_pos d0 x0) (mul_le_of_le_one_right d0.le aux_sym_9368))) 2) (sq_nonneg _) (abs_nonneg C)), by
      nlinarith [le_max_left 1 (‖aux_sym_9439 A (aux_sym_192 (aux_sym_267 b) B₁)‖ * ‖ex J A χ (aux_sym_192 (aux_sym_267 b) B₁)‖)⁻¹, sq_nonneg (‖η b‖ - 1), norm_nonneg (η b)]⟩
  simp only [e]
  have v1 : AuxNs2107 (aux_sym_6909 {a | auxDef_4889 D μ₀ a} fun a => (ε a)⁻¹) fun b => complexDef_265 D (Y b) := (AuxNs2107.aux_sym_10448 (v := fun b => aux_sym_135 (Y b)) (fun i => aux_lem_8129 _ 2 (abs_nonneg C)
    fun b v => (norm_real _).trans_le ((norm_le_pi_norm _ i).trans (t b v).2.2.1)) _).aux_sym_60 (.c _)
  have v2 := (v1.ad D.L).aux_sym_192 (u := η) fun i => ⟨_, 1, by positivity, fun b v => (norm_le_pi_norm _ i).trans (t b v).2.2.2⟩
  have v3 : AuxNs2107 (aux_sym_6909 {a | auxDef_4889 D μ₀ a} fun a => (ε a)⁻¹) fun b => aux_sym_918 D ℂ *ᵥ aux_sym_267 b⁻¹ *ᵥ aux_decl_221 ℂ D.w := fun i => mem_of_complex_norm_lem_3 (add_mem (v2 i)
    (mem_of_complex_norm_lem_3 (f := fun b => star (ad D.L ℂ (complexDef_265 D (Y b)) *ᵥ η b) i) (v2 i) fun _ _ => (norm_star _).le)) fun b v => le_of_eq (by
      have k := aux_sym_6317 b v
      rw [mulVec_add] at k
      have k' := congrArg star k
      rw [star_add, complex_eq_lem_449, ← complex_eq_lem_741.2.1, eq_of_matrix_complex_lem_91, eq_of_matrix_complex_lem_91, ← complex_eq_lem_113, aux_eq_lem_2997, complex_eq_lem_113, complex_eq_lem_741.2.1, complex_eq_lem_147, aux_sym_6328, aux_eq_lem_14178, sub_mulVec, neg_mulVec, ← W,
        aux_iff_lem_718.1 (aux_sym_341 _), star_zero] at k'
      exact congrArg (‖· i‖) (show aux_sym_918 D ℂ *ᵥ aux_sym_267 b⁻¹ *ᵥ aux_decl_221 ℂ D.w = ad D.L ℂ (complexDef_265 D (Y b)) *ᵥ η b + star (ad D.L ℂ (complexDef_265 D (Y b)) *ᵥ η b) by
        linear_combination (norm := module) -k - k'))
  obtain ⟨X, r, aux_sym_2679, x⟩ := complex_norm_mem_lem_4 ((v1.add ((v1.ad D.L).aux_sym_192 v3)).aux_sym_60 (((v3.ad D.L).aux_sym_192 ((v1.ad D.L).aux_sym_192 v3)).aux_sym_10448 2⁻¹)) Z N
  refine ⟨1 + n * (n * X), r, fun b v => ?_⟩
  have u := (K.grp b b v v).2
  have m := (G D ℝ 2).smul_mem 2⁻¹ (aux_sym_1112 (b⁻¹ *ᵥ aux_decl_221 ℝ D.w))
  have u' := (K.grp _ _ u (K.aux_decl_416 m)).1
  have k := (K.aux_sym_1524 u).aux_sym_1028 (aux_decl_221 ℂ D.w) (complexDef_265 D J)
  rw [← W, aux_iff_lem_718.1 (complex_mem_lem_63 K.pu), Nat.cast_zero, zero_smul, mulVec_zero] at k
  have aux_sym_5336 := congrArg (aux_sym_918 D ℂ *ᵥ ·) k
  have aux_sym_5555 := congrArg (aux_sym_3199 D ℂ *ᵥ ·) k
  simp only [(aux_sym_2134 (aux_sym_267 b⁻¹ *ᵥ _) _).2, (K.aux_sym_1524 u).w, ← W.eq_1, c2 b v, aux_iff_lem_718.1 (aux_sym_341 _), aux_iff_lem_718.1 (aux_sym_1112 _), mulVec_zero, aux_eq_lem_10312 _ (complexDef_265 D (Y b)),
    complex_eq_lem_757 (c1 b v) (aux_sym_1112 _), Nat.cast_one, one_smul] at aux_sym_5336 aux_sym_5555
  have aux_sym_7014 := z _ u'
  rw [aux_eq_lem_698, aux_eq_lem_14031, ← mulVec_mulVec, eq_of_complex_lem_132 K.pu (complex_mem_lem_14 m), mulVec_add, eq_of_complex_lem_881 u (complex_mem_lem_14 m), ← S.aux_decl_456 (D := D) (aux_sym_267 b⁻¹ *ᵥ _), c2 b v, add_assoc,
    show aux_sym_3199 D ℂ *ᵥ _ + aux_sym_135 _ = -((2 : ℂ)⁻¹ • ad D.L ℂ (aux_sym_918 D ℂ *ᵥ aux_sym_267 b⁻¹ *ᵥ aux_decl_221 ℂ D.w) *ᵥ aux_sym_918 D ℂ *ᵥ aux_sym_267 b⁻¹ *ᵥ complexDef_265 D J) by
      rw [show aux_sym_135 _ = (2 : ℂ)⁻¹ • aux_sym_3199 D ℂ *ᵥ aux_sym_267 b⁻¹ *ᵥ aux_decl_221 ℂ D.w by
        rw [← complex_eq_lem_113, ← complex_eq_lem_741.2.2, aux_sym_267, aux_sym_267, ← eq_of_matrix_lem_759, ← eq_of_matrix_lem_759]; exact funext fun i => by simp [aux_sym_135, -mulVec_mulVec]]
      linear_combination (norm := module) -(2 : ℂ)⁻¹ • aux_sym_5555, add_neg_eq_zero.1 aux_sym_5336.symm, ← sub_eq_add_neg] at aux_sym_7014
  obtain ⟨t1, t2, -⟩ := t b v
  have x1 := ((le_abs_self _).trans (norm_real _).ge).trans (x b v)
  rw [max_eq_right ((one_le_inv₀ t1).2 t2), inv_pow, ← div_eq_mul_inv] at x1
  have f : ∀ a : aux_sym_5046 n ℝ, (∀ i j, |a i j| ≤ X / ε b ^ r) → aux_decl_53 a * ε b ^ (r + 1) ≤ 1 + n * (n * X) := fun a w => by
    have := Finset.sum_le_sum (s := Finset.univ) fun i _ => Finset.sum_le_sum (s := Finset.univ) fun j _ => w i j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc, le_div_iff₀ (pow_pos t1 r)] at this
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one t1.le t2 r.le_succ) (zero_le_one.trans (aux_le_lem_4498 a))).trans ?_
    rw [aux_decl_53, add_mul, one_mul]
    exact add_le_add (pow_le_one₀ t1.le t2) this
  refine ⟨_, neg_mem m, ?_⟩
  generalize (2 : ℝ)⁻¹ • aux_sym_3199 D ℝ *ᵥ b⁻¹ *ᵥ aux_decl_221 ℝ D.w = σ at m u' aux_sym_7014
  rw [show b * aux_sym_344 D (-σ) = (b⁻¹ * aux_sym_344 D σ)⁻¹ from (inv_eq_right_inv (by
    rw [show b * aux_sym_344 D (-σ) = aux_sym_344 D (-σ) * b by rw [aux_sym_344, mul_add, add_mul, v.2.1, v.2.2.1 _ (neg_mem m), mul_one, one_mul], mul_assoc,
      ← mul_assoc (aux_sym_344 D σ), aux_eq_lem_8006 m, one_mul, nonsing_inv_mul _ v.1.isUnit])).symm, nonsing_inv_nonsing_inv _ u'.1.isUnit]
  exact ⟨f _ fun i j => ((le_add_of_nonneg_left (abs_nonneg _)).trans (aux_sym_7014 i j)).trans x1,
    f _ fun i j => ((le_add_of_nonneg_right (abs_nonneg _)).trans (aux_sym_7014 i j)).trans x1⟩
omit K
theorem aux_lem_1227 {ψ : aux_sym_3583 n ℚ} (P : aux_sym_7951 D J (aux_decl_221 ℝ (-ψ))) (χ : aux_sym_3583 n ℚ) : ∀ᶠ m : ℕ in atTop, aux_sym_7951 D J (aux_decl_221 ℝ (-(χ + m • ψ))) := by
  have := ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (aux_decl_221 ℝ χ)).const_sub (aux_decl_221 ℝ (-ψ))
  rw [zero_smul, sub_zero] at this
  filter_upwards [this.eventually (eventually_nhds_lem_3 P), eventually_gt_atTop 0] with m u m0 v w z
  have p : (0 : ℝ) < m := Nat.cast_pos.2 m0
  rw [show aux_decl_221 ℝ (-(χ + m • ψ)) = (m : ℝ) • (aux_decl_221 ℝ (-ψ) - (m : ℝ)⁻¹ • aux_decl_221 ℝ χ) from funext fun i => by
    simp [aux_decl_221, p.ne', sub_eq_add_neg, mul_add], smul_dotProduct]
  exact mul_pos p (u v w z)
def AuxStruct76 (D : aux_sym_2482 n) (μ : aux_sym_3583 n ℂ) (X : Set (aux_sym_3583 n ℂ)) (m : ℕ) : Prop := ∃ (B₀ A : Matrix (Fin n) (Fin m) ℂ) (Ω : Set (aux_sym_3583 m ℂ)) (Φ : _ → aux_sym_3583 n ℂ),
  IsOpen Ω ∧ BijOn Φ Ω X ∧ ad D.L ℂ μ * A = -A ∧ Aᵀ * B₀ = 1 ∧ ∀ w ∈ Ω, ContinuousAt Φ w ∧
    (ad D.L ℂ (Φ w))ᵀ * ((e2 D (-(A *ᵥ w)))ᵀ * B₀) = -((e2 D (-(A *ᵥ w)))ᵀ * B₀) ∧ ((e2 D (-(A *ᵥ w)))ᵀ * B₀).rank = m
theorem aux_sym_110 (cone : aux_sym_10665.auxDef_10560) (aux_sym_3015 : auxDef_6503) (aut : auxDef_11238) (h : μ₀ ∈ aux_sym_8060 D) : ∃ B₀ : aux_sym_2504 D μ₀, ∃ k χ E, AuxNs411 B₀ k χ E := by
  have c := aux_sym_822 aux_sym_3015 aut h
  obtain ⟨J, v₀, s₀, pu, aux_sym_6589, hs, e0⟩ := id h
  have dq := fun μ => complex_iff_lem_17 (μ := μ) pu aux_sym_6589 hs
  rw [← show μ₀ = aux_sym_6220 D J v₀ s₀ from e0] at dq
  have m : complexDef_265 D J ∈ aux_sym_94 D μ₀ := (dq _).2 ⟨J, mem_connectedComponentIn pu, 0, zero_mem _, 0, zero_mem _, by
    obtain ⟨a, b, c⟩ := complex_eq_lem_154 pu (zero_mem (G D ℝ 1)) (zero_mem (G D ℂ 2))
    rw [← S.aux_decl_456 (D := D) (aux_sym_6220 D J 0 0), a, b, c, show aux_sym_135 (0 : aux_sym_3583 n ℝ) = 0 from funext fun _ => ofReal_zero, complexDef_265]; simp⟩
  obtain ⟨de, aux_sym_4684⟩ := aux_eq_lem_14501 aux_sym_3015 m
  obtain ⟨B₀, A, Ω, Φ, op, aux_sym_8152, hA, aux_sym_1303, f⟩ : AuxStruct76 D (complexDef_265 D J) (aux_sym_94 D μ₀) (aux_sym_3558 D μ₀) := by
    rw [← de, ← aux_sym_4684]
    obtain ⟨B₀, A, Ω, Φ, a1, -, a2, a3, -, aux_sym_6438, aux_sym_6135, aux_sym_1912, -⟩ := aux_sym_3015 n D _ (connectedComponentIn_subset _ _ m)
    exact ⟨B₀, A, Ω, Φ, a1, a2, aux_sym_6438, aux_sym_6135, fun w v => ⟨(a3 w v).continuousAt, (aux_sym_1912 w v).2⟩⟩
  have tr := fun μ u => ((aut n D _ (connectedComponentIn_subset _ _ m)).2.1 μ u).2.1
  simp only [show ∀ a, auxDef_4889 D (complexDef_265 D J) a ↔ auxDef_4889 D μ₀ a from fun a => by simp only [auxDef_4889, de], de] at tr
  have hA' : ∀ c, ad D.L ℂ (complexDef_265 D J) *ᵥ A *ᵥ c = -(A *ᵥ c) := fun c => by rw [mulVec_mulVec, hA, neg_mulVec]
  have aux_sym_10261 : ∀ c, B₀ᵀ *ᵥ A *ᵥ c = c := fun c => by rw [mulVec_mulVec, ← transpose_transpose A, ← transpose_mul, aux_sym_1303, transpose_one, one_mulVec]
  obtain ⟨fb, aux_sym_10778, aux_sym_5926, f1, f2⟩ : ∃ fb : _ → aux_sym_2504 D μ₀, (∀ x, AnalyticAt ℂ fb x) ∧ (∀ w ∈ Ω, AuxNs564 D μ₀ (Φ w) (fb w)) ∧
      (∀ w c, (of (fb w))ᵀ *ᵥ A *ᵥ c = c) ∧ ∀ w, (of (fb w))ᵀ *ᵥ complexDef_265 D J = B₀ᵀ *ᵥ complexDef_265 D J - w := by
    refine ⟨fun w => aux_sym_192 (e2 D (-(A *ᵥ w))) (of.symm B₀), fun x => AnalyticAt.pi fun i => AnalyticAt.pi fun j => ?_,
      fun w v => ⟨aux_sym_8152.mapsTo v, (f w v).2⟩, fun w c => ?_, fun w => ?_⟩
    · have a : AuxNs2769 (aux_sym_5420 x) fun w => ad D.L ℂ (-(A *ᵥ w)) := AuxNs2107.ad _ fun i => neg_mem
        ((AuxNs2769.c A).aux_sym_192 (u := id) (fun i => analyticAt_pi_iff.1 analyticAt_id i) i)
      simp only [e2, pow_two]
      exact ((((AuxNs2769.c 1).add a).add ((a.mul a).aux_sym_10448 _)).aux_sym_79.mul (.c B₀)) i j
    all_goals simp only [eq_of_complex_lem_1061, Equiv.apply_symm_apply, aux_sym_10261, sub_eq_add_neg, e2, pow_two, ← mulVec_mulVec, add_mulVec, smul_mulVec, one_mulVec, aux_eq_lem_14178, neg_mulVec, mulVec_neg,
      aux_sym_2427 pu (hA' _) (hA' _), aux_eq_lem_10312 _ (complexDef_265 D J), hA', neg_neg, neg_zero, mulVec_zero, smul_zero, add_zero, mulVec_add]
  have aux_sym_2616 : ∀ w, (of (fb w))ᵀ * A = 1 := fun w => aux_eq_lem_4159 fun c => by rw [← mulVec_mulVec, f1, one_mulVec]
  have st : ∀ μ B, AuxNs564 D μ₀ μ B → ∃ w ∈ Ω, Φ w = μ ∧ ((of B)ᵀ * A)ᵀ.det ≠ 0 ∧ B = aux_sym_9945 (fb w) ((of B)ᵀ * A)ᵀ := fun μ B u => by
    obtain ⟨w, v, rfl⟩ := aux_sym_8152.surjOn u.1
    obtain ⟨g, d, rfl⟩ := c.two _ _ _ (aux_sym_5926 w v) u
    rw [aux_eq_lem_9832, Matrix.mul_assoc, aux_sym_2616, Matrix.mul_one, transpose_transpose]
    exact ⟨w, v, rfl, d, rfl⟩
  obtain ⟨w₀, o, e1⟩ := aux_sym_8152.surjOn m
  have K : aux_sym_7615 J A (fb w₀) := ⟨c, pu, e1 ▸ aux_sym_5926 w₀ o, hA', f1 w₀, fun x u => aux_sym_111 (N := ad D.L ℂ (complexDef_265 D J) + 1)
    (by rw [Matrix.add_mul, hA, Matrix.one_mul, neg_add_cancel]) ((le_antisymm (rank_le_width A) (by
      simpa [aux_sym_2616] using rank_mul_le_right (of (fb w₀))ᵀ A)).trans aux_sym_4684.symm) (by rw [add_mulVec, u, one_mulVec, neg_add_cancel]),
    fun B ⟨μ, u⟩ => (st μ B u).elim fun _ v => det_transpose ((of B)ᵀ * A) ▸ v.2.2.1,
    fun μ u => let ⟨y, a, _, b, _, d, e⟩ := (dq μ).1 u; ⟨y, a, e ▸ (complex_eq_lem_154 (aux_sym_7783.aux_lem_276 a) b d).1⟩, ((aut n D μ₀ h).2.1 _ m).2.2⟩
  replace st : ∀ μ B, AuxNs564 D μ₀ μ B → B₀ᵀ *ᵥ complexDef_265 D J - aux_sym_4323 J A B ∈ Ω ∧ Φ (B₀ᵀ *ᵥ complexDef_265 D J - aux_sym_4323 J A B) = μ ∧ ((of B)ᵀ * A)ᵀ.det ≠ 0 ∧
      B = aux_sym_9945 (fb (B₀ᵀ *ᵥ complexDef_265 D J - aux_sym_4323 J A B)) ((of B)ᵀ * A)ᵀ := fun μ B u => by
    obtain ⟨w, v⟩ := st μ B u
    rwa [show aux_sym_4323 J A B = B₀ᵀ *ᵥ complexDef_265 D J - w by
      rw [v.2.2.2, K.eq_of_det_lem_24 ⟨_, aux_sym_5926 w v.1⟩ v.2.2.1, K.aux_iff_lem_525 ⟨_, aux_sym_5926 w v.1⟩, f1, f2], sub_sub_cancel]
  obtain ⟨ψ, P⟩ := (DenseRange.piMap fun _ : Fin n => Rat.denseRange_cast (𝕜 := ℝ)).mem_nhds
    (eventually_nhds_lem_3 (show aux_sym_7951 D J _ from fun v m => (pu.2.2.1.choose_spec v m).2))
  replace P : aux_sym_7951 D J (aux_decl_221 ℝ (- -ψ)) := (neg_neg ψ).symm ▸ P
  refine ⟨fb w₀, 1, -ψ, aux_sym_9439 A * ex J A (-ψ), c, ⟨_, K.fr⟩, ⟨Ω, fb, fun B => B₀ᵀ *ᵥ complexDef_265 D J - aux_sym_4323 J A B, fun B => ((of B)ᵀ * A)ᵀ, op, aux_sym_10778,
    fun w v => ⟨_, aux_sym_5926 w v⟩, fun B ⟨μ, u⟩ => ⟨AnalyticAt.pi ((AuxNs2107.c _).aux_sym_60 (K.aux_sym_5420 ⟨μ, u⟩).2), ((AuxNs2769.aux_sym_79 (𝓡 := aux_sym_5420 B) (M := fun x => of x)
      (aux_lem_11905 B)).mul (.c A)).aux_sym_79.det, (st μ B u).1, (st μ B u).2.2⟩, fun x u => ?_⟩, by simpa using K.aux_lem_27670.mul (K.aux_lem_14681 (-ψ)),
    fun B u => mul_ne_zero (inv_ne_zero (K.tr B u)) (aux_ne_zero_lem_412 _), K.aux_decl_456 cone P, fun μ μ' B B' u u' ne => by_contra fun z => ?_, fun χ => ?_⟩
  · obtain ⟨Z, N, z⟩ := K.size
    obtain ⟨X, r, aux_sym_2679, q⟩ := (((AuxNs2769.c (of (fb w₀))ᵀ).mul (N := fun a => aux_sym_267 a⁻¹) (𝓡 := aux_sym_6909 {a | auxDef_4889 D μ₀ a} fun a => 1 + ‖aux_sym_267 a *ᵥ complexDef_265 D J‖)
      fun i j => ⟨|Z|, N, abs_nonneg Z, fun a v => (norm_real _).trans_le (((le_add_of_nonneg_left (abs_nonneg _)).trans (z a v i j)).trans
        (mul_le_mul (le_abs_self Z) (pow_le_pow_left₀ (by positivity) (le_max_right _ _) N) (by positivity) (abs_nonneg Z)))⟩).mul (.c A)).det
    obtain ⟨R, -, w⟩ := norm_le_of_continuous_lem_2 (φ := fun μ : aux_sym_3583 n ℂ => max ‖-((2 : ℂ)⁻¹ • ad D.L ℂ μ *ᵥ star μ)‖
      (X * max 1 (1 + ‖μ - (2 : ℂ)⁻¹ • ad D.L ℂ μ *ᵥ star μ‖) ^ r)) (by unfold ad; fun_prop) (‖Φ x‖ + 1)
    refine ⟨R, ((f x u).1.norm.eventually_lt_const (lt_add_one _)).mp (mem_of_superset (op.mem_nhds u) fun y v t => ?_)⟩
    obtain ⟨a, s, a1, s1, e⟩ := tr _ (aux_sym_8152.mapsTo v)
    obtain ⟨p, p1, t', t1, rfl⟩ := of_complex_lem_855 s1
    have a2 := (c.grp _ _ a1 (c.aux_decl_416 p1)).1
    have s2 := (G D ℂ 2).smul_mem I (complex_mem_lem_14 t1)
    have aux_sym_9323 : star (I • aux_sym_135 t') = -(I • aux_sym_135 t') := by rw [star_smul, aux_eq_lem_2997, star_def, conj_I, neg_smul]
    rw [← aux_sym_344, ← aux_lem_7907 (complex_mem_lem_14 p1) s2, ← aux_eq_lem_14031, ← mul_assoc, ← aux_sym_267, ← aux_eq_lem_698] at e
    generalize a * aux_sym_344 D p = a' at a2 e
    generalize I • aux_sym_135 t' = σ at s2 aux_sym_9323 e
    have e' : (2 : ℂ)⁻¹ • ad D.L ℂ (Φ y) *ᵥ star (Φ y) = σ := by
      rw [e, ← mulVec_mulVec, eq_of_matrix_complex_lem_91, ← (K.aux_sym_1524 a2).aux_sym_1028, eq_of_complex_lem_132 pu s2, star_add, aux_sym_9323, complex_eq_lem_147, ← mulVec_smul]
      refine Eq.trans (congrArg _ ?_) (eq_of_complex_lem_881 a2 s2)
      simp only [aux_sym_5935, add_mulVec, mulVec_add, mulVec_sub, mulVec_neg, aux_sym_6513, aux_eq_lem_3853 (complex_mem_lem_63 pu), aux_eq_lem_3853 s2, complex_eq_lem_757 pu s2, aux_eq_lem_10312 σ (complexDef_265 D J)]
      module
    have aux_sym_2778 := c.of_complex_lem_632 (neg_mem s2) (of_det_complex_lem (aux_lem_10617 (c.grp _ _ a2 a2).2.2.1) (det_ne_zero_lem_56 (c.grp _ _ a2 a2).2) (aux_mem_lem_2098 a2 m)
      (by rw [mulVec_mulVec, ← aux_eq_lem_698, nonsing_inv_mul _ a2.1.isUnit, aux_eq_lem_3313, one_mulVec]; exact K.fr))
    rw [neg_neg, mulVec_mulVec, ← eq_of_complex_lem_772 a2 s2, ← e] at aux_sym_2778
    obtain ⟨g, d, y2⟩ := c.two _ _ _ aux_sym_2778 (aux_sym_5926 y v)
    have h_step_28263 := congrArg det (aux_sym_2616 y)
    rw [y2, aux_eq_lem_9832, eq_of_complex_lem_1061, eq_of_complex_lem_1061, Matrix.mul_assoc, Matrix.mul_assoc, K.aux_decl_519 (neg_mem s2), det_mul, det_transpose, det_one] at h_step_28263
    have aux_sym_9215 := w _ t.le
    rw [e', max_le_iff, e, ← mulVec_mulVec, eq_of_complex_lem_132 pu s2, mulVec_add, eq_of_complex_lem_881 a2 s2, add_sub_cancel_right] at aux_sym_9215
    exact ⟨_, _, g, ⟨(c.grp _ _ a2 a2).2, neg_mem s2, d, y2⟩, aux_sym_9215.1, (inv_eq_of_mul_eq_one_right h_step_28263).symm ▸ (q _ a2).trans aux_sym_9215.2⟩
  · have s : A *ᵥ aux_sym_4323 J A B' - A *ᵥ aux_sym_4323 J A B ∈ G D ℂ 2 := by
      have : (1 - aux_sym_3199 D ℂ) *ᵥ A *ᵥ aux_sym_4323 J A B = (1 - aux_sym_3199 D ℂ) *ᵥ A *ᵥ aux_sym_4323 J A B' := funext fun i => not_not.1 fun v => z ⟨_, K.complex_lem_323 cone i, v⟩
      rw [sub_mulVec, sub_mulVec, one_mulVec, one_mulVec] at this
      rw [show _ - _ = aux_sym_3199 D ℂ *ᵥ (A *ᵥ aux_sym_4323 J A B' - A *ᵥ aux_sym_4323 J A B) by rw [mulVec_sub]; linear_combination (norm := module) -this]
      exact aux_sym_1112 _
    have := (st _ _ (c.of_complex_lem_632 s u)).2.1
    rw [← aux_sym_10261 (aux_sym_4323 _ _ _), K.eq_of_complex_lem_35 ⟨_, u⟩ s, add_sub_cancel, aux_sym_10261, (st _ _ u').2.1] at this
    exact ne _ s (by rw [this, mulVec_mulVec, aux_eq_lem_8006 s, one_mulVec])
  · obtain ⟨j, u, v⟩ := ((aux_lem_1227 P χ).and (aux_lem_1227 P 0)).exists
    rw [zero_add] at v
    exact ⟨j, _, _, K.aux_lem_6697 cone u, K.aux_lem_6697 cone v, fun _ _ => aux_ne_zero_lem_412 _, fun _ _ => aux_ne_zero_lem_412 _⟩
theorem aux_lem_17009 (cone : aux_sym_10665.auxDef_10560) (aux_sym_3015 : auxDef_6503) (aut : auxDef_11238) : auxDef_8653 := fun _ _ _ h _ A => let ⟨_, _, _, _, K⟩ := aux_sym_110 cone aux_sym_3015 aut h; K.aux_sym_4706 A
end AuxNs1671.AuxNs30
