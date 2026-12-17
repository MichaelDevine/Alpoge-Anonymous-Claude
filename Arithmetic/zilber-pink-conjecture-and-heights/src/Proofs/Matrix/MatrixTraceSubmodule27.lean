import Proofs.MvPolynomial.MvpolyPolyMatrixInjective3
import Proofs.Matrix.MatrixFinsetCardIff2
import Proofs.MvPolynomial.MvpolyPolyMatrixLe15

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_532
open Matrix Finset
open aux_sym_4729 (aux_sym_4554)
open aux_sym_4729.B (aux_sym_3383 AuxNs643 aux_lem_31587)
open aux_sym_3620 (aux_sym_6058 E aux_sym_8093)
open scoped Pointwise
def matrixCardDef_3 : Prop := ∀ (a b : Type) [Fintype a] [Fintype b] R (A : Matrix a b ℚ), aux_sym_6058 R → Fintype.card a ≤ R → Fintype.card b ≤ R →
  (∀ i j, aux_sym_4554 R (A i j)) → ∃ G : Matrix b a ℚ, A * G * A = A ∧ ∀ i j, aux_sym_4554 (E 1 R) (G i j)
def aux_sym_4628 {α β : Type} (k Q : ℕ) (x : Matrix α β ℚ) : Prop := ∀ i j, aux_sym_4554 (E k Q) (x i j)
variable {n k l Q : ℕ} {α β γ : Type} {ψ a : M n ℚ} {U : Submodule ℚ (M n ℚ)} {S : Set (M n ℚ)}
theorem aux_sym_4628.mono {x : Matrix α β ℚ} (h : aux_sym_4628 k Q x) (e : k ≤ l := by omega) : aux_sym_4628 l Q x := fun i j => aux_lem_31587 (h i j) (aux_sym_3620.aux_le_lem_9176 e Q)
theorem aux_sym_4628.aux_sym_41 {x : Matrix α β ℚ} (h : aux_sym_4628 k Q x) : AuxNs643 0 (E k Q) x := fun i j => .aux_decl_256 (h i j) le_rfl
theorem aux_sym_8737.aux_decl_336 {ι κ : Type} [Fintype ι] [Fintype κ] {b b' : ι → M n ℚ} {d d' : κ → M n ℚ} (h : aux_sym_8737 U b b') (h' : aux_sym_8737 U d d') {N : Type}
    [AddCommGroup N] [Module ℚ N] (β : M n ℚ →ₗ[ℚ] M n ℚ →ₗ[ℚ] N) : ∑ i, β (b i) (b' i) = ∑ j, β (d j) (d' j) := by
  rw [sum_congr rfl fun i _ => congrArg (β · (b' i)) (h'.e _ (h.m i)).symm, sum_congr rfl fun j _ => congrArg (β (d j)) (h.e' _ (h'.m' j)).symm]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, trace_mul_comm (b _)]
  exact sum_comm
theorem aux_sym_8737.aux_lem_11640 {ι κ : Type} [Fintype ι] [Fintype κ] {b b' : ι → M n ℚ} {d d' : κ → M n ℚ} (h : aux_sym_8737 U b b') (h' : aux_sym_8737 U d d') (y : M n ℚ) :
    ∑ i, b i * y * b' i = ∑ j, d j * y * d' j := h.aux_decl_336 h' (LinearMap.mul ℚ _ ∘ₗ LinearMap.mulRight ℚ y)
theorem aux_sym_10650 (S : Set (M n ℚ)) : Submodule.span ℚ (insert 1 S ^ (n * n)) = (Algebra.adjoin ℚ S).toSubmodule :=
  le_antisymm (Submodule.span_le.2 (aux_decl_501 (P := fun _ x => x ∈ Algebra.adjoin ℚ S) (one_mem _) (fun _ _ _ r p =>
    mul_mem p (r.elim (fun e => e ▸ one_mem _) fun e => Algebra.subset_adjoin e)) _)) (aux_sym_472 S (by simp [Module.finrank_matrix]))
variable (g : aux_sym_6058 Q)
include g
theorem aux_sym_4865 {x : Matrix α β ℚ} {j : ℕ} (h : AuxNs643 j (E k Q) x) (e : j ≤ 99 := by omega) : aux_sym_4628 (k + 1) Q x := fun i j => (h i j).aux_sym_302 g e
theorem aux_lem_237 [Fintype β] (c : Fintype.card β ≤ Q) {x : Matrix α β ℚ} {y : Matrix β γ ℚ} (u : aux_sym_4628 k Q x) (v : aux_sym_4628 k Q y) :
    aux_sym_4628 (k + 1) Q (x * y) := aux_sym_4865 g (AuxNs643.mul (g.E k) (aux_sym_8093 k c) u.aux_sym_41 v.aux_sym_41)
theorem aux_decl_294 {r : ℕ} (c : r ≤ Q) {f : Fin r → Matrix α β ℚ} (u : ∀ i, aux_sym_4628 k Q (f i)) : aux_sym_4628 (k + 1) Q (∑ i, f i) :=
  aux_sym_4865 g (AuxNs643.aux_sym_39 (g.E k) (aux_sym_8093 k ((Fintype.card_fin r).trans_le c)) fun i => (u i).aux_sym_41)
theorem aux_sym_3753 [DecidableEq α] : aux_sym_4628 (k + 1) Q (1 : Matrix α α ℚ) := aux_sym_4865 g (AuxNs643.aux_sym_62 (j := 0))
theorem aux_lem_2822 (lin : matrixCardDef_3) [Fintype α] [Fintype β] (c : Fintype.card α ≤ Q) (d : Fintype.card β ≤ Q) {A : Matrix α β ℚ} (h : aux_sym_4628 k Q A) :
    ∃ G : Matrix β α ℚ, A * G * A = A ∧ aux_sym_4628 (k + 1) Q G := lin _ _ _ A (g.E k) (aux_sym_8093 k c) (aux_sym_8093 k d) h
variable (h_step_46465 : n * n ≤ Q)
include h_step_46465
omit g in
theorem aux_decl_458 : Fintype.card (Fin n) ≤ Q := (Fintype.card_fin n).trans_le ((Nat.le_mul_self n).trans h_step_46465)
theorem aux_decl_370 {x y : M n ℚ} (u : aux_sym_4628 k Q x) (v : aux_sym_4628 k Q y) : aux_sym_4628 (k + 1) Q (x * y) := aux_lem_237 g (aux_decl_458 h_step_46465) u v
theorem aux_sym_6778 {x : M n ℚ} (u : aux_sym_4628 k Q x) : aux_sym_4554 (E (k + 1) Q) x.trace :=
  (aux_sym_3383.aux_sym_39 (g.E k) (.aux_decl_256 (aux_sym_8093 k (aux_decl_458 h_step_46465))) fun i => u.aux_sym_41 i i).aux_sym_302 g
theorem aux_sym_197 (h : ∀ s ∈ S, aux_sym_4628 0 Q s) : ∀ x ∈ insert 1 S ^ (n * n), aux_sym_4628 2 Q x := fun x p i j => aux_lem_31587
  ((aux_decl_501 (P := fun j x => AuxNs643 (4 * j) Q x) AuxNs643.aux_sym_62 (fun _ _ _ r p => AuxNs643.mul g (aux_decl_458 h_step_46465) p (r.elim (fun e => e ▸ AuxNs643.aux_sym_62) fun e =>
    (h _ e).aux_sym_41.mono (Nat.zero_le _))) _ x p i j).aux_sym_249 g) ((aux_sym_3620.aux_le_lem_2757 (by omega) Q).trans (aux_sym_3620.aux_decl_214 g h_step_46465))
variable (lin : matrixCardDef_3)
include lin
theorem aux_lem_6511 {T : Set (M n ℚ)} (e : Submodule.span ℚ T = U) (nd : aux_sym_10849 U) (h : ∀ x ∈ T, aux_sym_4628 k Q x) :
    ∃ r ≤ Q, ∃ b b' : Fin r → M n ℚ, aux_sym_8737 U b b' ∧ ∀ i, b i ∈ T ∧ aux_sym_4628 (k + 5) Q (b' i) := by
  obtain ⟨r, l, v, m, rfl⟩ : ∃ r ≤ Q, ∃ v : Fin r → M n ℚ, (∀ i, v i ∈ T) ∧ Submodule.span ℚ (Set.range v) = U :=
    (Submodule.exists_fun_fin_finrank_span_eq ℚ T).elim fun v p => ⟨_, (Submodule.finrank_le _).trans
      (by simpa [Module.finrank_matrix] using h_step_46465), v, p.1, p.2.1.trans e⟩
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : M r ℚ, Γ = of fun i j => (v i * v j).trace := ⟨_, rfl⟩
  have c := (Fintype.card_fin r).trans_le l
  obtain ⟨G, g1, g2⟩ := aux_lem_2822 g lin c c (A := Γ) (k := k + 2) (by subst hΓ; exact fun i j => aux_sym_6778 g h_step_46465 (aux_decl_370 g h_step_46465 (h _ (m i)) (h _ (m j))))
  have s : ∀ c : Fin r → ℚ, ∑ i, c i • v i ∈ Submodule.span ℚ (Set.range v) := fun c =>
    sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have t : ∀ (c : Fin r → ℚ) j, (v j * ∑ i, c i • v i).trace = (Γ *ᵥ c) j := fun c j => by
    simp only [hΓ, mul_sum, mul_smul_comm, trace_sum, trace_smul, mulVec, dotProduct, of_apply, smul_eq_mul, mul_comm (c _)]
  have z : ∀ (G : M r ℚ) c, Γ * G * Γ = Γ → ∑ i, (G *ᵥ Γ *ᵥ c) i • v i = ∑ i, c i • v i := fun G c p => sub_eq_zero.1
    (nd _ (sub_mem (s _) (s _)) fun y r => by
      obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 r
      rw [trace_mul_comm, sum_mul, trace_sum]
      exact sum_eq_zero fun j _ => by
        rw [smul_mul_assoc, trace_smul, mul_sub, trace_sub, t, t, mulVec_mulVec, mulVec_mulVec, p, sub_self, smul_zero])
  refine ⟨r, l, v, fun i => ∑ j, G i j • v j, ⟨fun i => Submodule.subset_span ⟨i, rfl⟩, fun i => s _, fun x p => ?_, fun x p => ?_⟩,
    fun i => ⟨m i, aux_decl_294 g l fun j => aux_sym_4865 g (AuxNs643.smul (g2.aux_sym_41 i j) ((h _ (m j)).mono (l := k + 3)).aux_sym_41)⟩⟩ <;>
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 p
  · refine (sum_congr rfl fun i _ => congrArg (· • v i) ?_).trans (z G c g1)
    rw [sum_mul, trace_sum]
    exact sum_congr rfl fun j _ => by rw [smul_mul_assoc, trace_smul, t]; rfl
  have y : Γᵀ = Γ := hΓ ▸ Matrix.ext fun i j => trace_mul_comm (v j) (v i)
  refine Eq.trans ?_ (z Gᵀ c (by simpa only [transpose_mul, y, Matrix.mul_assoc] using congrArg transpose g1))
  simp only [t]
  generalize Γ *ᵥ c = u
  simp only [smul_sum, smul_smul, mulVec, dotProduct, transpose_apply, sum_smul, mul_comm (u _)]
  exact sum_comm
theorem aux_le_lem_883 (nd : aux_sym_10849 (Algebra.adjoin ℚ S).toSubmodule) (h : ∀ s ∈ S, aux_sym_4628 0 Q s) : ∃ r ≤ Q, ∃ b b' : Fin r → M n ℚ,
    aux_sym_8737 (Algebra.adjoin ℚ S).toSubmodule b b' ∧ ∀ i, b i ∈ insert 1 S ^ (n * n) ∧ aux_sym_4628 7 Q (b i) ∧ aux_sym_4628 7 Q (b' i) := by
  obtain ⟨r, l, b, b', c, p⟩ := aux_lem_6511 g h_step_46465 lin (aux_sym_10650 S) nd (aux_sym_197 g h_step_46465 h)
  exact ⟨r, l, b, b', c, fun i => ⟨(p i).1, (aux_sym_197 g h_step_46465 h _ (p i).1).mono, (p i).2⟩⟩
theorem aux_eq_lem_4748 (f : aux_sym_4831 ψ a) {r : ℕ} (l : r ≤ Q) {b b' : Fin r → M n ℚ} (h : aux_sym_8737 (B a).toSubmodule b b') (p : ∀ i, aux_sym_4628 7 Q (b i) ∧ aux_sym_4628 7 Q (b' i)) :
    ∃ ν, (∑ k, (∑ i, b i * b k * b' i) * b' k) * ν = 1 ∧ (∀ x ∈ B a, Commute x ν) ∧ aux_sym_4628 13 Q ν := by
  obtain ⟨_, d, d', ν, c, n1, aux_sym_6544⟩ := f.aux_sym_344
  have e : ∑ k, (∑ i, b i * d k * b' i) * d' k = ∑ k, (∑ i, b i * b k * b' i) * b' k := by
    simpa [sum_mul] using c.aux_decl_336 h (LinearMap.mul ℚ _ ∘ₗ ∑ i, LinearMap.mulLeftRight ℚ (b i, b' i))
  simp only [c.aux_lem_11640 h, e] at n1
  obtain ⟨G, g1, g2⟩ := aux_lem_2822 g lin (aux_decl_458 h_step_46465) (aux_decl_458 h_step_46465) (aux_decl_294 g l fun k => aux_decl_370 g h_step_46465 (aux_decl_294 g l fun i =>
    aux_decl_370 g h_step_46465 (aux_decl_370 g h_step_46465 (p i).1 (p k).1) (p i).2.mono) (p k).2.mono)
  refine ⟨ν, n1, aux_sym_6544, (?_ : G = ν) ▸ g2⟩
  have := congrArg (ν * · * ν) g1
  simp only [← mul_assoc, mul_eq_one_comm.1 n1, one_mul] at this
  rwa [mul_assoc, n1, mul_one] at this
theorem mem_of_linear_map_subring_lem (le : Algebra.adjoin ℚ S ≤ B a) (nd : aux_sym_10849 (Algebra.adjoin ℚ S).toSubmodule) (h : ∀ s ∈ S, aux_sym_4628 0 Q s) {x : M n ℚ}
    (p : x ∈ Algebra.adjoin ℚ S) (s : aux_sym_4628 15 Q x) {c : ℕ} (l : E 17 Q < c) (R : Type) [Ring R] [Algebra ℚ R] (Λ : Subring R)
    (κ : M n ℚ →ₗ[ℚ] R) (q : ℕ) (o : κ 1 = 1) (k : ∀ {x y}, x ∈ B a → y ∈ B a → κ (x * y) = κ x * κ y) (d : c.factorial ∣ q)
    (u : ∀ s ∈ S, q • κ s ∈ Λ) : q ^ c • κ x ∈ Λ := by
  obtain ⟨r, -, b, b', e, w⟩ := aux_le_lem_883 g h_step_46465 lin nd h
  rw [← e.e x p, map_sum, smul_sum]
  refine sum_mem fun i _ => ?_
  obtain ⟨z, hz⟩ := aux_lem_10720 ((aux_sym_6778 g h_step_46465 (aux_decl_370 g h_step_46465 (w i).2.2.mono s)).2.trans l.le)
  obtain ⟨t, ht⟩ : c.factorial * q ^ (n * n) ∣ q ^ c := (Nat.mul_dvd_mul_right d _).trans
    ((pow_succ' q _).symm.dvd.trans (pow_dvd_pow q ((aux_sym_8093 17 h_step_46465).trans_lt l)))
  have := (aux_decl_501 (P := fun j x => x ∈ B a ∧ q ^ j • κ x ∈ Λ) ⟨one_mem _, by rw [pow_zero, one_smul, o]; exact one_mem _⟩ (fun j x s r p => by
    have v : s ∈ B a ∧ q • κ s ∈ Λ := r.elim (fun e => e ▸ ⟨one_mem _, o ▸ nsmul_mem (one_mem _) q⟩) fun e =>
      ⟨le (Algebra.subset_adjoin e), u s e⟩
    exact ⟨mul_mem p.1 v.1, by simpa only [k p.1 v.1, smul_mul_smul_comm, pow_succ] using mul_mem p.2 v.2⟩) _ _ (w i).1).2
  rw [ht, mul_comm, mul_smul, mul_smul, map_smul, smul_comm (q ^ (n * n)), ← smul_assoc c.factorial, hz, Int.cast_smul_eq_zsmul]
  exact nsmul_mem (zsmul_mem this z) t
theorem aux_lem_2913 {ι : Type} [Fintype ι] (c : Fintype.card ι * (n * n) ≤ Q) {s : ι → M n ℚ} (h : ∀ i, aux_sym_4628 0 Q (s i)) {x : M n ℚ}
    (p : x ∈ Subalgebra.centralizer ℚ (Set.range s)) :
    x ∈ Submodule.span ℚ {y | y ∈ Subalgebra.centralizer ℚ (Set.range s) ∧ aux_sym_4628 6 Q y} := by
  obtain ⟨A, hA⟩ : ∃ A : Matrix (ι × Fin n × Fin n) (Fin n × Fin n) ℚ,
    A = of fun i p => (s i.1 * single p.1 p.2 1 - single p.1 p.2 1 * s i.1 : M n ℚ) i.2.1 i.2.2 := ⟨_, rfl⟩
  have o : ∀ i j, aux_sym_4628 1 Q (single i j 1 : M n ℚ) := fun i j => aux_sym_4865 g (j := 0) fun _ _ => aux_sym_3383.aux_lem_591 _ aux_sym_3383.aux_sym_62
  have c' : Fintype.card (ι × Fin n × Fin n) ≤ Q := by simpa using c
  obtain ⟨G, g1, g2⟩ := aux_lem_2822 g lin c' (by simpa using h_step_46465) (A := A) (k := 3) (hA ▸ fun i p =>
    aux_sym_4865 g (AuxNs643.aux_sym_60 (aux_decl_370 g h_step_46465 (h _).mono (o _ _)).aux_sym_41 (aux_decl_370 g h_step_46465 (o _ _) (h _).mono).aux_sym_41) (by omega) _ _)
  have a3 : aux_sym_4628 4 Q A := hA ▸ fun i p => (aux_sym_4865 g (AuxNs643.aux_sym_60 (aux_decl_370 g h_step_46465 (h _).mono (o _ _)).aux_sym_41 (aux_decl_370 g h_step_46465 (o _ _) (h _).mono).aux_sym_41)).mono
    (by omega) _ _
  have aux_sym_7835 : ∀ y : M n ℚ, y ∈ Subalgebra.centralizer ℚ (Set.range s) ↔ A *ᵥ (fun p => y p.1 p.2) = 0 := fun y => by
    have : ∀ i, (A *ᵥ fun p => y p.1 p.2) i = (s i.1 * y - y * s i.1 : M n ℚ) i.2.1 i.2.2 := fun i => by
      have e : y = ∑ p : Fin n × Fin n, y p.1 p.2 • single p.1 p.2 (1 : ℚ) := by
        simpa [Fintype.sum_prod_type] using matrix_eq_sum_single y
      conv_rhs => rw [e]
      simp only [hA, mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc, ← sum_sub_distrib, ← smul_sub, Matrix.sum_apply, Matrix.smul_apply,
        mulVec, dotProduct, of_apply, smul_eq_mul, mul_comm (y _ _)]
    exact ⟨fun r => funext fun i => (this i).trans (congrFun₂ (sub_eq_zero.2 (r _ ⟨i.1, rfl⟩)) _ _), fun r => Set.forall_mem_range.2
      fun i => sub_eq_zero.1 (Matrix.ext fun u v => (this (i, u, v)).symm.trans (congrFun r _))⟩
  obtain ⟨P, hP⟩ : ∃ P, P = 1 - G * A := ⟨_, rfl⟩
  have e1 : A * P = 0 := by rw [hP, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, g1, sub_self]
  have e2 : P *ᵥ (fun p => x p.1 p.2) = fun p => x p.1 p.2 := by
    rw [hP, sub_mulVec, one_mulVec, ← mulVec_mulVec, (aux_sym_7835 x).1 p, mulVec_zero, sub_zero]
  have aux_sym_7858 : aux_sym_4628 6 Q P := hP ▸ aux_sym_4865 g (AuxNs643.aux_sym_60 AuxNs643.aux_sym_62 (aux_lem_237 g c' g2 a3).aux_sym_41)
  rw [show x = ∑ q : Fin n × Fin n, x q.1 q.2 • of fun i j => P (i, j) q from Matrix.ext fun i j => (congrFun e2 (i, j)).symm.trans (by
    simp only [mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, of_apply, smul_eq_mul, mul_comm (x _ _)])]
  exact sum_mem fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(aux_sym_7835 _).2 (funext fun i => congrFun₂ e1 i q), fun _ _ => aux_sym_7858 _ _⟩)

end aux_sym_6671.aux_sym_532
