import Proofs.Polynomial.PolyMatrixSubmoduleEq20
import Proofs.Polynomial.PolyMatrixTraceEqZero2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4958.aux_sym_2197
open Matrix aux_sym_6671.L aux_sym_3199
open scoped Kronecker
variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : AuxStruct54} {y : aux_sym_3583 D.n ℝ} {U : aux_sym_5898 D.n} {Γ : Subring ℚ}

def aux_sym_4028 {K : Type} (T : Matrix ι ι K) : ι × ι → K := fun p => T p.1 p.2
theorem eq_of_matrix_lem_77 {K : Type} [Field K] (A B T : Matrix ι ι K) : (A ⊗ₖ B) *ᵥ aux_sym_4028 T = aux_sym_4028 (A * T * Bᵀ) := funext fun p => by
  simp only [aux_sym_4028, mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, mul_apply, transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem trace_eq_of_matrix_lem_17 {K : Type} [Field K] (S T : Matrix ι ι K) : aux_sym_4028 Sᵀ ⬝ᵥ aux_sym_4028 T = (S * T).trace := by
  simp only [aux_sym_4028, dotProduct, Fintype.sum_prod_type, trace, diag_apply, mul_apply, transpose_apply]
  rw [Finset.sum_comm]
theorem eq_of_matrix_lem_322 {K : Type} [Field K] {S T : Matrix ι ι K} (h : aux_sym_4028 S = aux_sym_4028 T) : S = T := Matrix.ext fun a b => congrFun h (a, b)
theorem aux_lem_8408 {K : Type} [Field K] {Γ : Subring K} {c : K} {x : Matrix ι ι K} (a : c ∈ Γ) (h : x ∈ Γ.matrix) : c • x ∈ Γ.matrix :=
  fun i j => Γ.mul_mem a (h i j)
theorem aux_sym_5080 {K : Type} [Field K] {Γ : Subring K} {x : Matrix ι ι K} {v : ι → K} (h : x ∈ Γ.matrix) (a : ∀ j, v j ∈ Γ) (j : ι) :
    (x *ᵥ v) j ∈ Γ := sum_mem fun k _ => Γ.mul_mem (h j k) (a k)
theorem aux_lem_31915 (j k : ι) : (Pi.single j 1 : ι → ℚ) k ∈ Γ := by
  rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]

theorem aux_decl_188 {N : ℕ} (h : D.AuxNs313 U N) (u : (N : ℚ)⁻¹ ∈ Γ) : ∃ p ∈ Γ.matrix, aux_sym_1158 U p (aux_sym_9261 D.L ℚ)⁻¹ := by
  choose b p q using fun j => h.2 (Pi.single j 1)
  have n : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h.1.ne'
  let P : aux_sym_5046 D.n ℚ := of fun i j => (N : ℚ)⁻¹ * b j i
  have e : ∀ z, P *ᵥ z = ∑ j, z j • (N : ℚ)⁻¹ • aux_sym_7755 (b j) := fun z => funext fun i => by
    simp [P, mulVec, dotProduct, aux_sym_7755, mul_comm]
  have m : ∀ z, P *ᵥ z ∈ U := fun z => e z ▸ sum_mem fun j _ => U.smul_mem _ (U.smul_mem _ (p j))
  have a : ∀ x ∈ U, ∀ z, x ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ P *ᵥ z = x ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ z := fun x hx z => by
    rw [aux_eq_lem_3627, aux_eq_lem_3627 x, e, sum_dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := q j x hx
    rw [sub_dotProduct, sub_eq_zero, smul_dotProduct, show aux_sym_7755 (Pi.single j 1) = Pi.single j 1 from
      funext fun i => by by_cases e : i = j <;> simp [aux_sym_7755, e], single_dotProduct] at this
    rw [smul_dotProduct, smul_dotProduct, ← this]; simp [n]
  refine ⟨P, fun i j => Γ.mul_mem u (intCast_mem Γ _), m, fun x hx => sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero
    (det_ne_zero_lem_7 D.mem) (funext fun i => ?_)), a, mul_nonsing_inv _ (det_ne_zero_lem_7 D.mem).isUnit⟩
  have : Pi.single i 1 ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ P *ᵥ x = Pi.single i 1 ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ x := by
    rw [aux_eq_lem_3627, ← a _ (m x), aux_eq_lem_3627, a _ (m _), aux_eq_lem_3627, a _ hx, aux_eq_lem_3627]
  rw [single_dotProduct, single_dotProduct, one_mul, one_mul] at this
  rw [mulVec_sub, Pi.sub_apply, this, sub_self]; rfl

def aux_sym_41 {K : Type} [Field K] (A B : Matrix ι ι K) : Matrix (ι × ι) (ι × ι) K := A ⊗ₖ 1 - 1 ⊗ₖ Bᵀ
theorem eq_of_matrix_lem_901 {K : Type} [Field K] (A B T : Matrix ι ι K) : aux_sym_41 A B *ᵥ aux_sym_4028 T = aux_sym_4028 (A * T - T * B) := by
  rw [aux_sym_41, sub_mulVec, eq_of_matrix_lem_77, eq_of_matrix_lem_77]; simp; rfl
theorem eq_of_matrix_lem_779 {K : Type} [Field K] {A B : Matrix (ι × ι) (ι × ι) K} (h : ∀ T, A *ᵥ aux_sym_4028 T = B *ᵥ aux_sym_4028 T) : A = B :=
  toLin'.injective (LinearMap.ext fun v => h (of fun a b => v (a, b)))
theorem eq_of_matrix_lem_763 {K : Type} [Field K] (S T : Matrix ι ι K) : aux_sym_4028 S - aux_sym_4028 T = aux_sym_4028 (S - T) := rfl
theorem eq_of_matrix_lem_708 {K : Type} [Field K] (A B : Matrix ι ι K) : (aux_sym_41 A B)ᵀ = aux_sym_41 Aᵀ Bᵀ := by
  rw [aux_sym_41, aux_sym_41, transpose_sub, ← kroneckerMap_transpose, ← kroneckerMap_transpose, transpose_one]

structure aux_sym_8586 (y : aux_sym_3583 D.n ℝ) (U : aux_sym_5898 D.n) (Γ : Subring ℚ) (ρ : aux_sym_3583 D.n ℚ →ₗ[ℚ] Matrix ι ι ℚ) : Prop where
  r : ∀ x ∈ U, ∀ z ∈ U, ρ (ad D.L ℚ x *ᵥ z) = ρ x * ρ z - ρ z * ρ x
  q : ∃ Q : Matrix ι ι ℝ, Q.PosDef ∧ ∀ x ∈ aux_sym_4713 U, (aux_sym_6249 ρ ℝ x)ᵀ * Q = -(Q * aux_sym_6249 ρ ℝ (aux_sym_2332 D.L y *ᵥ x))
  m : ∀ x ∈ U, (∀ j, x j ∈ Γ) → ρ x ∈ Γ.matrix

theorem aux_sym_8482 (fx : ∀ c : ℂ, (∀ σ : ℂ ≃+* ℂ, σ c = c) → ∃ q : ℚ, (q : ℂ) = c) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5655 : F.AuxNs5713) (t : D.AuxNs458 U y)
    {N : ℕ} (h : D.AuxNs313 U N) (u : (N : ℚ)⁻¹ ∈ Γ) (k : (aux_sym_9261 D.L ℚ)⁻¹ ∈ Γ.matrix)
    (u' : ∀ a : ℕ, a ≤ aux_sym_6769 D.n (Fintype.card (ι × ι)) → (a : ℚ)⁻¹ ∈ Γ) {ρ₁ ρ₂ : aux_sym_3583 D.n ℚ →ₗ[ℚ] Matrix ι ι ℚ}
    (r₁ : aux_sym_8586 y U Γ ρ₁) (r₂ : aux_sym_8586 y U Γ ρ₂) : ∃ π : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ, ∀ T, (T ∈ Γ.matrix → π T ∈ Γ.matrix) ∧
      (∀ x ∈ U, π T * ρ₁ x = ρ₂ x * π T) ∧ ∀ ψ, (∀ x ∈ U, ψ * ρ₂ x = ρ₁ x * ψ) → (ψ * π T).trace = (ψ * T).trace := by
  obtain ⟨p, p1, p2⟩ := aux_decl_188 h u
  obtain ⟨a, a1, a2⟩ := (aux_sym_10256 D U y t.1).2.2.1
  obtain ⟨Q₁, aux_sym_1323, h_step_14288⟩ := r₁.q
  obtain ⟨Q₂, aux_sym_1492, h_step_19344⟩ := r₂.q
  let X : aux_sym_3583 D.n ℚ →ₗ[ℚ] Matrix (ι × ι) (ι × ι) ℚ :=
    { toFun := fun x => aux_sym_41 (ρ₂ x) (ρ₁ x)
      map_add' := fun x z => by simp only [aux_sym_41, map_add, add_kronecker, kronecker_add, transpose_add]; abel
      map_smul' := fun c x => by
        simp only [aux_sym_41, map_smul, smul_kronecker, kronecker_smul, transpose_smul, smul_sub, RingHom.id_apply] }
  have aux_sym_4502 : ∀ x, X x = aux_sym_41 (ρ₂ x) (ρ₁ x) := fun _ => rfl
  have aux_sym_9032 : ∀ x, aux_sym_6249 X ℝ x = aux_sym_41 (aux_sym_6249 ρ₂ ℝ x) (aux_sym_6249 ρ₁ ℝ x) := fun x => by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [aux_sym_6249, Fintype.linearCombination_apply, Matrix.sum_apply, aux_sym_4502, aux_sym_41, Matrix.smul_apply, map_apply,
      Matrix.sub_apply,
      kroneckerMap_apply, transpose_apply, one_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [mul_sub]
  have aux_sym_8863 : ∀ x, (∀ j, x j ∈ Γ) → X (p *ᵥ x) ∈ Γ.matrix := fun x hx i j =>
    Γ.sub_mem (Γ.mul_mem (r₂.m _ (p2.m x) (aux_sym_5080 p1 hx) _ _) (Γ.matrix.one_mem _ _))
      (Γ.mul_mem (Γ.matrix.one_mem _ _) (r₁.m _ (p2.m x) (aux_sym_5080 p1 hx) _ _))
  obtain ⟨π, h_step_31248, h_step_20213, h_step_40393⟩ := aux_sym_8755 (X := X) fx t ((aux_sym_5655 D U y).2 t).2.1 a1 (fun x e => by
      have := aux_iff_lem_1689.1 a2 x e
      rw [aux_eq_lem_10312, neg_eq_zero, aux_sym_6328, sub_mulVec, sub_eq_zero] at this
      exact this.symm) p2 (fun x e z f => eq_of_matrix_lem_779 fun T => by
      rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
      simp only [aux_sym_4502, eq_of_matrix_lem_901, eq_of_matrix_lem_763, r₁.r x e z f, r₂.r x e z f]
      congr 1; noncomm_ring) (aux_sym_1492.kronecker aux_sym_1323.inv) (fun x e => eq_of_matrix_lem_779 fun T => by
      have s : Q₁ᵀ = Q₁ := aux_sym_1323.1
      have i : IsUnit Q₁.det := aux_sym_1323.det_pos.ne'.isUnit
      have : Q₁⁻¹ * (aux_sym_6249 ρ₁ ℝ x)ᵀ = -(aux_sym_6249 ρ₁ ℝ (aux_sym_2332 D.L y *ᵥ x) * Q₁⁻¹) := by
        rw [← mul_nonsing_inv_cancel_right _ (aux_sym_6249 ρ₁ ℝ x)ᵀ i, h_step_14288 x e, neg_mul, mul_neg, mul_assoc,
          nonsing_inv_mul_cancel_left _ _ i]
      rw [neg_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, aux_sym_9032, aux_sym_9032, eq_of_matrix_lem_708, eq_of_matrix_lem_77, eq_of_matrix_lem_901, eq_of_matrix_lem_901, eq_of_matrix_lem_77, transpose_nonsing_inv, s,
        mul_assoc _ Q₁⁻¹, this, ← mul_assoc, ← mul_assoc, h_step_19344 x e]
      refine congrArg aux_sym_4028 (a₂ := -_) ?_
      noncomm_ring) Γ u' fun j => ⟨aux_sym_8863 _ (aux_lem_31915 j), aux_sym_8863 _ (aux_sym_5080 k (aux_lem_31915 j))⟩
  refine ⟨{ toFun := fun T => of fun a b => (π *ᵥ aux_sym_4028 T) (a, b)
            map_add' := fun S T => eq_of_matrix_lem_322 (mulVec_add π (aux_sym_4028 S) (aux_sym_4028 T))
            map_smul' := fun c T => eq_of_matrix_lem_322 (mulVec_smul π c (aux_sym_4028 T)) }, fun T => ⟨fun m a b => aux_sym_5080 h_step_31248 (fun j => m _ _) _,
    fun x e => (sub_eq_zero.1 (eq_of_matrix_lem_322 ((eq_of_matrix_lem_901 _ _ _).symm.trans ?_))).symm, fun ψ e => ?_⟩⟩
  · exact (mulVec_mulVec (aux_sym_4028 T) (X x) π).trans (by rw [h_step_20213 x e, zero_mulVec]; rfl)
  · refine (trace_eq_of_matrix_lem_17 ψ _).symm.trans (((dotProduct_mulVec _ π (aux_sym_4028 T)).trans ?_).trans (trace_eq_of_matrix_lem_17 ψ T))
    rw [h_step_40393 _ fun x f => by
      rw [← mulVec_transpose, aux_sym_4502, eq_of_matrix_lem_708, eq_of_matrix_lem_901, ← transpose_mul, ← transpose_mul, e x f, sub_self]; rfl]

theorem aux_sym_288 {ρ : aux_sym_3583 D.n ℚ →ₗ[ℚ] Matrix ι ι ℚ} {i : Matrix ι ι ℚ} (aux_sym_7635 : i * i = -1) (aux_sym_4725 : ∀ x ∈ U, i * ρ x = ρ x * i)
    (aux_sym_7502 : i ∈ Γ.matrix) (u : ((2 : ℕ) : ℚ)⁻¹ ∈ Γ) {B : Subalgebra ℚ (Matrix ι ι ℚ)}
    (hB : B = Subalgebra.centralizer ℚ (insert i (ρ '' U))) (n : ∀ a ∈ B, (∀ c ∈ B, (a * c).trace = 0) → a = 0)
    {π : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ} (p : ∀ T, (T ∈ Γ.matrix → π T ∈ Γ.matrix) ∧
      (∀ x ∈ U, π T * ρ x = ρ x * π T) ∧ ∀ ψ, (∀ x ∈ U, ψ * ρ x = ρ x * ψ) → (ψ * π T).trace = (ψ * T).trace) :
    ∃ b b' : ι × ι → Matrix ι ι ℚ, aux_sym_574 B.toSubmodule b b' ∧ ∀ j, b j ∈ Γ.matrix ∧ b' j ∈ Γ.matrix := by
  let E : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ := ((2 : ℕ) : ℚ)⁻¹ • (π - LinearMap.mulLeft ℚ i ∘ₗ LinearMap.mulRight ℚ i ∘ₗ π)
  have e0 : ∀ T, E T = ((2 : ℕ) : ℚ)⁻¹ • (π T - i * (π T * i)) := fun _ => rfl
  have e1 : ∀ T, E T ∈ B := fun T => B.smul_mem (x := π T - i * (π T * i)) (by
    rw [hB]
    rintro a (e | ⟨x, e, rfl⟩)
    · rw [e, mul_sub, sub_mul, ← mul_assoc, aux_sym_7635, mul_assoc, mul_assoc, aux_sym_7635]; noncomm_ring
    · rw [mul_sub, sub_mul, ← mul_assoc, ← aux_sym_4725 x e, mul_assoc, mul_assoc, mul_assoc, aux_sym_4725 x e, ← mul_assoc (π T),
        (p T).2.1 x e, mul_assoc]) _
  have aux_sym_7858 : ∀ a ∈ B, ∀ T, (a * E T).trace = (a * T).trace := fun a o T => by
    rw [hB] at o
    have k := (p T).2.2 a fun x e => (o _ (.inr ⟨x, e, rfl⟩)).symm
    rw [e0, mul_smul_comm, trace_smul, mul_sub, trace_sub, ← mul_assoc, ← mul_assoc, trace_mul_comm _ i, ← mul_assoc,
      ← o i (.inl rfl), ← mul_assoc, aux_sym_7635, neg_one_mul, neg_mul, trace_neg, k, smul_eq_mul]
    push_cast; ring
  have aux_sym_3994 : ∀ a b, E (single a b 1) ∈ Γ.matrix := fun a b => by
    have k := (p (single a b 1)).1 fun s t => by
      rw [single_apply]; split_ifs; exacts [Γ.one_mem, Γ.zero_mem]
    exact aux_lem_8408 u (sub_mem k (mul_mem aux_sym_7502 (mul_mem k aux_sym_7502)))
  exact ⟨_, _, of_matrix_trace_lem (A := B.toSubmodule) E e1 (fun a o => sub_eq_zero.1 (n _ (sub_mem (e1 a) o) fun c k => by
    rw [trace_mul_comm, mul_sub, trace_sub, aux_sym_7858 c k, sub_self])) aux_sym_7858, fun j => ⟨aux_sym_3994 _ _, aux_sym_3994 _ _⟩⟩

theorem aux_sym_181 {B : Subalgebra ℚ (Matrix ι ι ℚ)} {κ : Type} [Fintype κ] {b b' : κ → Matrix ι ι ℚ} (d : aux_sym_574 B.toSubmodule b b')
    {w : Matrix ι ι ℚ} (aux_sym_2416 : w ∈ B) (aux_sym_9490 : ∀ a ∈ B, a * w = w * a) (aux_sym_4648 : w * ∑ j, b j * b' j = 1) (γ₁ γ₂ : (Matrix ι ι ℚ)ˣ)
    (S φ : Matrix ι ι ℚ) (f : φ = ∑ j, γ₂.1 * b j * γ₂⁻¹.1 * S * (γ₁.1 * (b' j * w) * γ₁⁻¹.1)) :
    (∀ a ∈ B, φ * (γ₁.1 * a * γ₁⁻¹.1) = γ₂.1 * a * γ₂⁻¹.1 * φ) ∧
      (∀ ψ, (∀ a ∈ B, ψ * (γ₂.1 * a * γ₂⁻¹.1) = γ₁.1 * a * γ₁⁻¹.1 * ψ) → (ψ * φ).trace = (ψ * S).trace) ∧
      ∀ x₁ x₂, S * x₁ = x₂ * S → (∀ a ∈ B, γ₁.1 * a * γ₁⁻¹.1 * x₁ = x₁ * (γ₁.1 * a * γ₁⁻¹.1)) →
        (∀ a ∈ B, γ₂.1 * a * γ₂⁻¹.1 * x₂ = x₂ * (γ₂.1 * a * γ₂⁻¹.1)) → φ * x₁ = x₂ * φ := by
  have f' : φ = γ₂.1 * ((∑ j, b j * (γ₂⁻¹.1 * S * γ₁.1) * b' j) * w) * γ₁⁻¹.1 := by
    simp only [f, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  refine ⟨fun a o => ?_, fun ψ k => ?_, fun x₁ x₂ q c₁ c₂ => ?_⟩
  · have k := d.aux_sym_5619 o (γ₂⁻¹.1 * S * γ₁.1)
    generalize ∑ j, b j * (γ₂⁻¹.1 * S * γ₁.1) * b' j = R at k f'
    simp only [f', mul_assoc, Units.inv_mul_cancel_left]
    rw [← mul_assoc a, k, ← mul_assoc w, ← aux_sym_9490 a o]
    simp only [mul_assoc]
  · have s : ∀ a ∈ B, a * (γ₁⁻¹.1 * ψ * γ₂.1) = γ₁⁻¹.1 * ψ * γ₂.1 * a := fun a o => by
      have := congrArg (γ₁⁻¹.1 * · * γ₂.1) (k a o)
      simpa only [mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one] using this.symm
    have t := d.aux_sym_8235 (γ₂⁻¹.1 * S * γ₁.1) (w * (γ₁⁻¹.1 * ψ * γ₂.1)) fun a o => by
      rw [← mul_assoc, aux_sym_9490 a o, mul_assoc, s a o, mul_assoc w]
    generalize ∑ j, b j * (γ₂⁻¹.1 * S * γ₁.1) * b' j = R at t f'
    calc _ = (ψ * γ₂.1 * (R * (w * γ₁⁻¹.1))).trace := by simp only [f', mul_assoc]
      _ = (R * (w * (γ₁⁻¹.1 * ψ * γ₂.1))).trace := by rw [trace_mul_comm]; simp only [mul_assoc]
      _ = (γ₂⁻¹.1 * (S * ψ * γ₂.1)).trace := by
        rw [t, s w aux_sym_2416, mul_assoc _ w, aux_sym_4648, mul_one]; simp only [mul_assoc, Units.mul_inv_cancel_left]
      _ = _ := by rw [trace_mul_comm, Units.mul_inv_cancel_right, trace_mul_comm]
  · rw [f, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, c₁ _ (mul_mem (d.m' j).2 aux_sym_2416), ← mul_assoc, mul_assoc _ S, q, ← mul_assoc _ x₂, c₂ _ (d.m' j).1]
    simp only [mul_assoc]

abbrev aux_sym_5249 (l : ℕ) [Fact l.Prime] : Subring ℚ := (PadicInt.subring l).comap (Rat.castHom ℚ_[l])
theorem mem_of_prime_lem_34 {l : ℕ} [Fact l.Prime] {a : ℕ} (h : ¬l ∣ a) : (a : ℚ)⁻¹ ∈ aux_sym_5249 l := by
  show ‖(((a : ℚ)⁻¹ : ℚ) : ℚ_[l])‖ ≤ 1
  rw [Rat.cast_inv, Rat.cast_natCast, norm_inv, Padic.norm_natCast_eq_one_iff.2
    ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 h), inv_one]
theorem aux_lem_15790 (k : Matrix ι ι ℚ) (u : ∀ a ≤ ∑ p : ι × ι, (k p.1 p.2).den, (a : ℚ)⁻¹ ∈ Γ) : k ∈ Γ.matrix := fun a b => by
  rw [← Rat.num_div_den (k a b), div_eq_mul_inv]
  exact Γ.mul_mem (intCast_mem _ _) (u _ (Finset.single_le_sum (f := fun p : ι × ι => (k p.1 p.2).den)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (a, b))))

end aux_sym_6671.aux_sym_4958.aux_sym_2197
