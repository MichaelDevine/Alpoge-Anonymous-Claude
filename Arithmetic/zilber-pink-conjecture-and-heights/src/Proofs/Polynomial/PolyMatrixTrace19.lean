import Proofs.Polynomial.PolyMatrixTraceEqZero2
import Proofs.Matrix.MatrixLinearMapAlgHomMem
import Proofs.Polynomial.PolyMatrixSubmoduleLt2
import Proofs.Polynomial.PolyMatrixTraceIff

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4958
open Matrix Topology Polynomial
open scoped Kronecker
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]
section
variable [CharZero K]
abbrev aux_sym_4055 (K : Type) [Field K] [CharZero K] : Matrix ι ι ℚ →+* Matrix ι ι K := (Rat.castHom K).mapMatrix
theorem aux_lem_30062 : Function.Injective (aux_sym_4055 (ι := ι) K) := Matrix.map_injective Rat.cast_injective
theorem aux_eq_lem_9471 (c : ℚ) (x : Matrix ι ι ℚ) : aux_sym_4055 K (c • x) = (c : K) • aux_sym_4055 K x := by ext; simp
theorem trace_eq_of_matrix_lem (x : Matrix ι ι ℚ) : (aux_sym_4055 K x).trace = (x.trace : ℚ) := by simp [trace]
theorem aux_eq_lem_4021 (φ : K →ₗ[ℚ] ℚ) (g : Matrix ι ι ℚ) (w : Matrix ι ι K) : (aux_sym_4055 K g * w).map φ = g * w.map φ := by
  ext; simp [mul_apply, ← Rat.smul_def]
theorem aux_sym_6485 (φ : K →ₗ[ℚ] ℚ) (g : Matrix ι ι ℚ) (w : Matrix ι ι K) : (w * aux_sym_4055 K g).map φ = w.map φ * g := by
  ext; simp [mul_apply, mul_comm (w _ _), mul_comm (φ _), ← Rat.smul_def]
theorem of_linear_map_lem_17 {a b : K} (h : ∀ φ : K →ₗ[ℚ] ℚ, φ a = φ b) : a = b :=
  (Module.Basis.ofVectorSpace ℚ K).ext_elem fun i => h ((Module.Basis.ofVectorSpace ℚ K).coord i)
theorem submodule_linear_map_iff_lem_2 {Z : Submodule ℚ (Matrix ι ι ℚ)} {w : Matrix ι ι K} :
    w ∈ Submodule.span K (aux_sym_4055 K '' (Z : Set (Matrix ι ι ℚ))) ↔ ∀ φ : K →ₗ[ℚ] ℚ, w.map φ ∈ Z := by
  classical
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨x, h, rfl⟩ := h
      intro φ
      convert Z.smul_mem (φ 1) h using 1
      ext i j; simpa [mul_comm, Rat.smul_def] using φ.map_smul (x i j) 1
    | zero => exact fun φ => Matrix.map_zero _ φ.map_zero ▸ zero_mem Z
    | add _ _ _ _ a b => exact fun φ => Matrix.map_add _ φ.map_add _ _ ▸ add_mem (a φ) (b φ)
    | smul c _ _ a => exact fun φ => a (φ ∘ₗ LinearMap.mulLeft ℚ c)
  let B := Module.Basis.ofVectorSpace ℚ K
  have : w = ∑ j ∈ Finset.univ.biUnion fun p : ι × ι => (B.repr (w p.1 p.2)).support, B j • aux_sym_4055 K (w.map (B.coord j)) := by
    ext r s
    rw [Matrix.sum_apply]
    refine (B.linearCombination_repr _).symm.trans ((Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem
      (fun p : ι × ι => (B.repr (w p.1 p.2)).support) (Finset.mem_univ (r, s))) _ fun _ _ => by simp).trans
      (Finset.sum_congr rfl fun j _ => by simp [Rat.smul_def, mul_comm]))
  rw [this]
  exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h _, rfl⟩)
theorem mem_of_matrix_subalgebra_lem {s : Set (Matrix ι ι ℚ)} {A : Subalgebra K (Matrix ι ι K)} (h : ∀ x ∈ s, aux_sym_4055 K x ∈ A) {x : Matrix ι ι ℚ}
    (m : x ∈ Algebra.adjoin ℚ s) : aux_sym_4055 K x ∈ A := by
  induction m using Algebra.adjoin_induction with
  | mem x m => exact h x m
  | algebraMap r => rw [Algebra.algebraMap_eq_smul_one, aux_eq_lem_9471, map_one]; exact A.smul_mem (one_mem _) _
  | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
  | mul _ _ _ _ a b => rw [map_mul]; exact mul_mem a b
abbrev aux_sym_5053 (K : Type) [Field K] [CharZero K] (A : Subalgebra ℚ (Matrix ι ι ℚ)) : Subalgebra K (Matrix ι ι K) :=
  Algebra.adjoin K (aux_sym_4055 K '' (A : Set (Matrix ι ι ℚ)))
theorem matrix_submodule_eq_of_subalgebra_lem (A : Subalgebra ℚ (Matrix ι ι ℚ)) :
    (aux_sym_5053 K A).toSubmodule = Submodule.span K (aux_sym_4055 K '' (A.toSubmodule : Set (Matrix ι ι ℚ))) := by
  rw [Algebra.adjoin_eq_span]
  exact congrArg (fun S : Submonoid _ => Submodule.span K (S : Set (Matrix ι ι K))) (A.toSubmonoid.map (aux_sym_4055 K)).closure_eq
theorem aux_sym_574.aux_sym_10091 {A : Subalgebra ℚ (Matrix ι ι ℚ)} {κ : Type} [Fintype κ] {b b' : κ → Matrix ι ι ℚ} (d : aux_sym_574 A.toSubmodule b b') :
    aux_sym_574 (aux_sym_5053 K A).toSubmodule (fun j => aux_sym_4055 K (b j)) fun j => aux_sym_4055 K (b' j) := by
  have : ∀ {b b' : κ → Matrix ι ι ℚ}, (∀ a ∈ A, ∑ j, (a * b' j).trace • b j = a) → ∀ a ∈ Submodule.span K (aux_sym_4055 K '' (A.toSubmodule : Set (Matrix ι ι ℚ))),
      ∑ j, (a * aux_sym_4055 K (b' j)).trace • aux_sym_4055 K (b j) = a := fun h a m => by
    induction m using Submodule.span_induction with
    | mem _ m => obtain ⟨x, m, rfl⟩ := m; simp only [← map_mul, trace_eq_of_matrix_lem, ← aux_eq_lem_9471, ← map_sum, h x m]
    | zero => simp
    | add _ _ _ _ p q => simp only [add_mul, trace_add, add_smul, Finset.sum_add_distrib, p, q]
    | smul c _ _ p => simp only [smul_mul_assoc, trace_smul, smul_assoc, ← Finset.smul_sum, p]
  rw [matrix_submodule_eq_of_subalgebra_lem]
  exact ⟨fun j => ⟨Submodule.subset_span ⟨_, (d.m j).1, rfl⟩, Submodule.subset_span ⟨_, (d.m j).2, rfl⟩⟩,
    fun a m => ⟨this (fun a m => (d.e a m).1) a m, this (fun a m => (d.e a m).2) a m⟩⟩
theorem aux_sym_574.aux_sym_7456 {A : Subalgebra ℚ (Matrix ι ι ℚ)} {κ : Type} [Fintype κ] {b b' : κ → Matrix ι ι ℚ} (d : aux_sym_574 A.toSubmodule b b')
    {w : Matrix ι ι K} (h : ∀ y, (∀ a ∈ A, a * y = y * a) → w * aux_sym_4055 K y = aux_sym_4055 K y * w) : w ∈ aux_sym_5053 K A :=
  (matrix_submodule_eq_of_subalgebra_lem A).ge (submodule_linear_map_iff_lem_2.2 fun φ => d.aux_sym_7769 fun y c => by rw [← aux_sym_6485, h y c, aux_eq_lem_4021])
end
theorem aux_sym_9567 {K : Type} [NormedField K] [CharZero K] (hd : DenseRange (Rat.cast : ℚ → K)) (t : Matrix ι ι K)
    {O : Set (Matrix ι ι K)} (h : O ∈ 𝓝 t) : ∃ φ : K →ₗ[ℚ] ℚ, aux_sym_4055 K (t.map φ) ∈ O := by
  let B := Module.Basis.ofVectorSpace ℚ K
  let F : (Module.Basis.ofVectorSpaceIndex ℚ K → K) → Matrix ι ι K := fun c a b => (B.repr (t a b)).sum fun j q => q * c j
  have c : Continuous F := continuous_pi fun a => continuous_pi fun b => continuous_finset_sum _ fun j _ => by fun_prop
  have e : F B = t := Matrix.ext fun a b => by
    simpa only [Finsupp.linearCombination_apply, Rat.smul_def] using B.linearCombination_repr (t a b)
  obtain ⟨q, a⟩ := (DenseRange.piMap fun _ => hd).mem_nhds (c.continuousAt.preimage_mem_nhds (e ▸ h))
  refine ⟨B.constr ℚ q, ?_⟩
  refine (congrArg (· ∈ O) ?_).mp a
  ext; simp [F, Module.Basis.constr_apply, Finsupp.sum]
def aux_sym_4028 (T : Matrix ι ι K) : ι × ι → K := fun p => T p.1 p.2
omit [DecidableEq ι] in
theorem eq_of_matrix_lem_77 (A B T : Matrix ι ι K) : (A ⊗ₖ B) *ᵥ aux_sym_4028 T = aux_sym_4028 (A * T * Bᵀ) := by
  ext p; simp only [aux_sym_4028, mulVec, dotProduct, mul_apply, Fintype.sum_prod_type_right, Finset.sum_mul, kroneckerMap_apply,
    transpose_apply, mul_right_comm]
omit [DecidableEq ι] in
theorem trace_eq_of_matrix_lem_17 (S T : Matrix ι ι K) : aux_sym_4028 S ⬝ᵥ aux_sym_4028 T = (Sᵀ * T).trace := by
  simp only [aux_sym_4028, dotProduct, trace, diag, mul_apply, Fintype.sum_prod_type_right, transpose_apply]
theorem trace_eq_of_matrix_lem_26 {Q₁ Q₂ ψ ψ' : Matrix ι ι ℝ} (p : Q₁.PosDef) (h : ψᵀ * Q₂ = Q₁ * ψ') (T : Matrix ι ι ℝ) :
    aux_sym_4028 ψ ⬝ᵥ (Q₂ ⊗ₖ Q₁⁻¹) *ᵥ aux_sym_4028 T = (ψ' * T).trace := by
  rw [eq_of_matrix_lem_77, trace_eq_of_matrix_lem_17, show Q₁⁻¹ᵀ = Q₁⁻¹ from p.inv.1, ← mul_assoc, ← mul_assoc, h, trace_mul_comm, mul_assoc,
    nonsing_inv_mul_cancel_left _ _ p.det_pos.ne'.isUnit]
theorem eq_zero_of_matrix_trace_lem_3 {Q₁ Q₂ ψ ψ' : Matrix ι ι ℝ} (p : Q₁.PosDef) (p' : Q₂.PosDef) (h : ψᵀ * Q₂ = Q₁ * ψ') (z : (ψ' * ψ).trace = 0) :
    ψ = 0 := by_contra fun n => ((p'.kronecker p.inv).dotProduct_mulVec_pos (x := aux_sym_4028 ψ) fun o => n
      (Matrix.ext fun a b => congrFun o (a, b))).ne' ((trace_eq_of_matrix_lem_26 p h ψ).trans z)
theorem aux_eq_lem_11378 {Q : Matrix ι ι K} {s : Set (Matrix ι ι K)} (h : ∀ x ∈ s, ∃ y ∈ Algebra.adjoin K s, xᵀ * Q = Q * y)
    {x : Matrix ι ι K} (m : x ∈ Algebra.adjoin K s) : ∃ y ∈ Algebra.adjoin K s, xᵀ * Q = Q * y := by
  induction m using Algebra.adjoin_induction with
  | mem x m => exact h x m
  | algebraMap r => exact ⟨_, algebraMap_mem _ r, by simp [Algebra.algebraMap_eq_smul_one]⟩
  | add _ _ _ _ a b =>
    obtain ⟨y, a, c⟩ := a
    obtain ⟨z, b, d⟩ := b
    exact ⟨_, add_mem a b, by rw [transpose_add, add_mul, c, d, mul_add]⟩
  | mul _ _ _ _ a b =>
    obtain ⟨y, a, c⟩ := a
    obtain ⟨z, b, d⟩ := b
    exact ⟨_, mul_mem b a, by rw [transpose_mul, mul_assoc, c, ← mul_assoc, d, mul_assoc]⟩
theorem trace_eq_zero_of_matrix_subalgebra_lem {A : Subalgebra ℝ (Matrix ι ι ℝ)} {Q : Matrix ι ι ℝ} (p : Q.PosDef) (h : ∀ x ∈ A, ∃ y ∈ A, xᵀ * Q = Q * y) :
    ∀ a ∈ A, (∀ c ∈ A, (a * c).trace = 0) → a = 0 := fun a m z => by
  obtain ⟨y, b, c⟩ := h a m
  exact eq_zero_of_matrix_trace_lem_3 p p c ((trace_mul_comm _ _).trans (z y b))
theorem aux_lem_11155 {A : Subalgebra ℚ (Matrix ι ι ℚ)} {Q : Matrix ι ι ℝ} (p : Q.PosDef)
    (h : ∀ x ∈ A, ∃ y ∈ aux_sym_5053 ℝ A, (aux_sym_4055 ℝ x)ᵀ * Q = Q * y) :
    ∀ a ∈ A, (∀ c ∈ A, (a * c).trace = 0) → a = 0 := fun a m z => aux_lem_30062 (K := ℝ) (by
  obtain ⟨y, b, c⟩ := h a m
  refine (eq_zero_of_matrix_trace_lem_3 p p c (of_linear_map_lem_17 fun φ => ?_)).trans (map_zero _).symm
  rw [AddMonoidHom.map_trace, aux_sym_6485, trace_mul_comm, z _ (submodule_linear_map_iff_lem_2.1 ((matrix_submodule_eq_of_subalgebra_lem A).le b) φ), map_zero])

def aux_sym_8690 {Y : Type} (b : ℕ) (S : Y → Prop) : Prop := ∃ F : Finset Y, F.card ≤ b ∧ ∀ y, S y → y ∈ F
theorem aux_sym_4293 {X C Y : Type} {a b : ℕ} (s : X → Prop) (f : X → C → Prop) (t : X → Y → Prop) {P : C → Prop} (h0 : aux_sym_8690 a P)
    (h1 : ∀ x, s x → ∃ c, P c ∧ f x c) (h2 : ∀ x₀ c, s x₀ → f x₀ c → ∃ F : Finset Y, F.card ≤ b ∧ ∀ x, s x ∧ f x c → ∃ y ∈ F, t x y) :
    ∃ F : Finset Y, F.card ≤ a * b ∧ ∀ x, s x → ∃ y ∈ F, t x y := by
  classical
  obtain ⟨G, g1, g2⟩ := h0
  have : ∀ c, ∃ F : Finset Y, F.card ≤ b ∧ ∀ x, s x ∧ f x c → ∃ y ∈ F, t x y := fun c =>
    (em (∃ x, s x ∧ f x c)).elim (fun ⟨x, p, q⟩ => h2 x c p q) fun n => ⟨∅, Nat.zero_le _, fun x p => (n ⟨x, p⟩).elim⟩
  choose F f1 f2 using this
  refine ⟨G.biUnion F, (Finset.card_biUnion_le_card_mul _ _ _ fun c _ => f1 c).trans (Nat.mul_le_mul_right _ g1), fun x p => ?_⟩
  obtain ⟨c, q, r⟩ := h1 x p
  obtain ⟨y, u, v⟩ := f2 c x ⟨p, r⟩
  exact ⟨y, Finset.mem_biUnion.2 ⟨c, g2 c q, u⟩, v⟩
theorem card_lem_97 {κ Y : Type} [Fintype κ] {b : ℕ} {S : κ → Y → Prop} (h : ∀ k, aux_sym_8690 b (S k)) :
    aux_sym_8690 (b ^ Fintype.card κ) fun f : κ → Y => ∀ k, S k (f k) := by
  classical
  choose F f1 f2 using h
  exact ⟨Fintype.piFinset F, by rw [Fintype.card_piFinset]; exact Finset.prod_le_pow_card _ _ _ fun k _ => f1 k,
    fun f h => Fintype.mem_piFinset.2 fun k => f2 k _ (h k)⟩
theorem aux_lem_21111 {X Y : Type} {b : ℕ} {S : Y → Prop} {T : X → Prop} (h : aux_sym_8690 b S) (f : X → Y) (m : ∀ x, T x → S (f x))
    (i : ∀ x y, T x → T y → f x = f y → x = y) : aux_sym_8690 b T := by
  obtain ⟨F, a, c⟩ := h
  have k := Set.Finite.of_injOn (s := {x | T x}) (fun x p => c _ (m x p)) (fun x p y q => i x y p q) F.finite_toSet
  exact ⟨k.toFinset, (Finset.card_le_card_of_injOn f (fun x p => c _ (m x (by simpa using p)))
    fun x p y q => i x y (by simpa using p) (by simpa using q)).trans a, fun y p => k.mem_toFinset.2 p⟩
theorem aux_decl_388 {S : Set (Matrix ι ι ℂ)} (c : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x)
    (n : ∀ x ∈ S, ∀ y ∈ S, IsNilpotent (x - y) → x = y) {p : ℂ[X]} (p0 : p ≠ 0) {d : ℕ} (p1 : p.natDegree ≤ d)
    (h : ∀ x ∈ S, aeval x p = 0) : aux_sym_8690 ((d + 1) ^ Fintype.card ι ^ 2) (· ∈ S) := by
  classical
  obtain ⟨Z, aux_sym_5944⟩ : ∃ Z, Z = Algebra.adjoin ℂ S := ⟨_, rfl⟩
  have m : ∀ x ∈ S, x ∈ Z := fun x a => aux_sym_5944 ▸ Algebra.subset_adjoin a
  have aux_sym_7755 : ∀ x ∈ Z, ∀ y ∈ Z, x * y = y * x := aux_sym_5944 ▸ fun x a y b => aux_sym_6257 a fun x a => (aux_sym_6257 b fun y b => c y b x a).symm
  have li := linearIndependent_algHom_toLinearMap ℂ Z ℂ
  have := li.finite
  have := Fintype.ofFinite (Z →ₐ[ℂ] ℂ)
  obtain ⟨F, f1, f2⟩ := aux_lem_21111 (T := (· ∈ S)) (card_lem_97 (κ := Z →ₐ[ℂ] ℂ) (b := d + 1) (S := fun _ t => t ∈ p.roots) fun _ =>
    ⟨p.roots.toFinset, (Multiset.toFinset_card_le _).trans ((card_roots' p).trans (by omega)), fun t a => Multiset.mem_toFinset.2 a⟩)
    (fun x χ => if h : x ∈ Z then χ ⟨x, h⟩ else 0) (fun x a χ => by
      beta_reduce
      rw [dif_pos (m x a), mem_roots p0, IsRoot, ← coe_aeval_eq_eval, aeval_algHom_apply, ← map_zero χ]
      exact congrArg χ (Subtype.ext ((aeval_algHom_apply Z.val _ p).symm.trans (h x a)))) fun x y a b e => n x a y b (by
      refine ⟨_, (aeval_X_pow (R := ℂ) _).symm.trans (card_aeval_eq_zero_of_poly_lem (p := X) fun t v v0 k => ?_)⟩
      obtain ⟨w, aux_sym_6643, aux_sym_3055, aux_sym_2416⟩ := aux_lem_32432 (Z := (Z : Set (Matrix ι ι ℂ))) aux_sym_7755 (A := x - y) (Z.sub_mem (m x a) (m y b)) (a := t) (by
        rw [← spectrum_toLin']
        exact (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 k, v0⟩).mem_spectrum)
      choose g hg using fun z : Z => aux_sym_2416 z z.2
      have i : ∀ {s t : ℂ}, s • w = t • w → s = t := fun e => smul_left_injective ℂ aux_sym_6643 e
      have g1 : ∀ a b : Z, g (a + b) = g a + g b := fun a b => i (by rw [← hg, add_smul, ← hg, ← hg, ← add_mulVec]; rfl)
      have g2 : ∀ (c : ℂ) (a : Z), g (c • a) = c • g a := fun c a => i (by rw [smul_assoc, ← hg, ← hg, ← smul_mulVec]; rfl)
      have aux_sym_8244 : g 1 = 1 := i (by rw [one_smul]; exact (hg 1).symm.trans (one_mulVec w))
      have aux_sym_10718 : ∀ a b : Z, g (a * b) = g a * g b := fun a b => i (by
        rw [← hg, mul_comm (g a), mul_smul, ← hg, ← mulVec_smul, ← hg, mulVec_mulVec]; rfl)
      have := congrFun e (AlgHom.ofLinearMap ⟨⟨g, g1⟩, g2⟩ aux_sym_8244 aux_sym_10718)
      simp only [dif_pos (m x a), dif_pos (m y b)] at this
      rw [eval_X]
      exact i (by rw [← aux_sym_3055, sub_mulVec, hg ⟨x, m x a⟩, hg ⟨y, m y b⟩, show g ⟨x, m x a⟩ = g ⟨y, m y b⟩ from this, sub_self, zero_smul]))
  refine ⟨F, f1.trans (Nat.pow_le_pow_right (by omega) (li.fintype_card_le_finrank.trans ?_)), f2⟩
  rw [Subspace.dual_finrank_eq]
  simpa [Module.finrank_matrix, sq] using Z.toSubmodule.finrank_le

end aux_sym_6671.aux_sym_4958
