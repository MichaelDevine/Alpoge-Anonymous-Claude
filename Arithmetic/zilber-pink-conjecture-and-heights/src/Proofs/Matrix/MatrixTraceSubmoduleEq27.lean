import Mathlib
import Proofs.Matrix.MatrixSubmoduleComplex18

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2639
open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

section
variable {n : ℕ} (L : MatrixSumStruct n)

theorem complex_sum_eq_lem_23 (x : Fin n → ℂ) (a b : Fin n) : ad L ℂ x a b = ∑ i, x i * (L.c i a b : ℂ) := by
  simp [ad, Matrix.sum_apply]

theorem complex_eq_lem_477 (x y : Fin n → ℂ) : ad L ℂ (x + y) = ad L ℂ x + ad L ℂ y := by
  ext a b
  simp only [complex_sum_eq_lem_23, Matrix.add_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem complex_eq_lem_248 (c : ℂ) (x : Fin n → ℂ) : ad L ℂ (c • x) = c • ad L ℂ x := by
  ext a b
  simp only [complex_sum_eq_lem_23, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem complex_sum_eq_lem_72 (x y : Fin n → ℂ) (a : Fin n) :
    (ad L ℂ x *ᵥ y) a = ∑ i, ∑ b, x i * y b * (L.c i a b : ℂ) := by
  simp only [Matrix.mulVec, dotProduct, complex_sum_eq_lem_23, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem complex_eq_lem_440 (x y : Fin n → ℂ) : ad L ℂ x *ᵥ y = -(ad L ℂ y *ᵥ x) := by
  funext a
  rw [Pi.neg_apply, complex_sum_eq_lem_72, complex_sum_eq_lem_72]
  conv_rhs => rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [L.alt b i a]
  push_cast
  ring

theorem complex_eq_lem_680 (x y : Fin n → ℂ) :
    ad L ℂ (ad L ℂ x *ᵥ y) = ad L ℂ x * ad L ℂ y - ad L ℂ y * ad L ℂ x := by
  set C : Fin n → Matrix (Fin n) (Fin n) ℂ := fun i => (L.c i).map (Int.cast : ℤ → ℂ) with hC
  have h_step_53129 : ∀ z : Fin n → ℂ, ad L ℂ z = ∑ i, z i • C i := fun z => rfl
  have aux_sym_7020 : ∀ i j, C i * C j - C j * C i = ∑ k, (L.c i k j : ℂ) • C k := by
    intro i j
    ext a b
    have := congrFun (congrFun (L.jac i j) a) b
    simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply] at this
    simp only [C, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.map_apply]
    exact_mod_cast this
  have e1 : ad L ℂ (ad L ℂ x *ᵥ y) = ∑ i, ∑ j, (x i * y j) • (C i * C j - C j * C i) := by
    rw [h_step_53129 (ad L ℂ x *ᵥ y)]
    simp only [complex_sum_eq_lem_72, aux_sym_7020, Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  have e2 : ad L ℂ x * ad L ℂ y = ∑ i, ∑ j, (x i * y j) • (C i * C j) := by
    rw [h_step_53129 x, h_step_53129 y, Finset.sum_mul_sum]
    simp only [smul_mul_smul_comm]
  have aux_sym_7858 : ad L ℂ y * ad L ℂ x = ∑ i, ∑ j, (x i * y j) • (C j * C i) := by
    rw [h_step_53129 x, h_step_53129 y, Finset.sum_mul_sum, Finset.sum_comm]
    simp only [smul_mul_smul_comm, mul_comm (y _)]
  rw [e1, e2, aux_sym_7858, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_sub]

theorem complex_eq_lem_553 (s x y : Fin n → ℂ) :
    ad L ℂ s *ᵥ (ad L ℂ x *ᵥ y) = ad L ℂ (ad L ℂ s *ᵥ x) *ᵥ y + ad L ℂ x *ᵥ (ad L ℂ s *ᵥ y) := by
  rw [complex_eq_lem_680, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  abel

def matrixComplexDef_123 (x : Fin n → ℂ) : Module.End ℂ (Fin n → ℂ) := Matrix.toLinAlgEquiv' (ad L ℂ x)

theorem complex_eq_lem_213 (x v : Fin n → ℂ) : matrixComplexDef_123 L x v = ad L ℂ x *ᵥ v := Matrix.toLinAlgEquiv'_apply _ _

theorem complex_eq_lem_356 (x v : Fin n → ℂ) : ⁅matrixComplexDef_123 L x, v⁆ = ad L ℂ x *ᵥ v := complex_eq_lem_213 L x v

theorem complex_eq_lem_658 (x y : Fin n → ℂ) : ⁅matrixComplexDef_123 L x, matrixComplexDef_123 L y⁆ = matrixComplexDef_123 L (ad L ℂ x *ᵥ y) := by
  rw [Ring.lie_def, matrixComplexDef_123, matrixComplexDef_123, matrixComplexDef_123, complex_eq_lem_680, map_sub, map_mul, map_mul]

theorem eq_of_complex_lem_1083 (c : ℂ) (x : Fin n → ℂ) : matrixComplexDef_123 L (c • x) = c • matrixComplexDef_123 L x := by
  rw [matrixComplexDef_123, matrixComplexDef_123, complex_eq_lem_248, map_smul]

end

theorem ne_zero_of_complex_lem_79 {G M : Type} [LieRing G] [LieAlgebra ℂ G] [AddCommGroup M] [Module ℂ M]
    [LieRingModule G M] [LieModule ℂ G M] [FiniteDimensional ℂ M] {h e f : G} {v : M}
    (t : IsSl2Triple h e f) (aux_sym_6589 : v ≠ 0) (μ : ℕ) (hμ : 0 < μ) (h_step_29782 : ⁅h, v⁆ = (μ : ℂ) • v) :
    ⁅f, v⁆ ≠ 0 := by
  intro H
  have P : t.symm.HasPrimitiveVectorWith v (-(μ : ℂ)) := ⟨aux_sym_6589, by rw [neg_lie, h_step_29782, neg_smul], H⟩
  obtain ⟨k, hk⟩ := P.exists_nat
  have h1 : ((k + μ : ℕ) : ℂ) = 0 := by push_cast; linear_combination -hk
  have h2 : k + μ = 0 := by exact_mod_cast h1
  omega

theorem ne_zero_of_complex_lem_89 {G M : Type} [LieRing G] [LieAlgebra ℂ G] [AddCommGroup M] [Module ℂ M]
    [LieRingModule G M] [LieModule ℂ G M] [FiniteDimensional ℂ M] {h e f : G} {v : M}
    (t : IsSl2Triple h e f) (aux_sym_6589 : v ≠ 0) (μ : ℕ) (hμ : 0 < μ) (h_step_29782 : ⁅h, v⁆ = (μ : ℂ) • v)
    (aux_sym_2720 : ∀ r : ℕ, ((LieModule.toEnd ℂ G M f) ^ r) (((LieModule.toEnd ℂ G M e) ^ r) v) ∈ ℂ ∙ v) :
    ⁅e, ⁅f, v⁆⁆ ≠ 0 := by
  set E := LieModule.toEnd ℂ G M e with hE
  set F := LieModule.toEnd ℂ G M f with hF
  have hw : ∀ k : ℕ, ⁅h, (E ^ k) v⁆ = ((μ : ℂ) + 2 * k) • (E ^ k) v := t.lie_h_pow_toEnd_e h_step_29782
  have hz : ∃ k, (E ^ k) v = 0 := by
    by_contra! contra
    let h_step_35229 (k : ℕ) : ℂ := (μ : ℂ) + 2 * (k : ℂ)
    have h_inj : Function.Injective h_step_35229 := fun a b hab => by
      simpa [h_step_35229, add_right_inj, mul_eq_mul_left_iff, Nat.cast_inj] using hab
    have aux (ν : Set.range h_step_35229) :
        (LieModule.toEnd ℂ G M h).HasEigenvector ν ((E ^ ν.property.choose) v) := by
      set k := ν.property.choose
      refine ⟨?_, contra k⟩
      rw [Module.End.mem_eigenspace_iff, LieModule.toEnd_apply_apply, ← ν.property.choose_spec]
      exact hw k
    have _i := ((LieModule.toEnd ℂ G M h).eigenvectors_linearIndependent (Set.range h_step_35229) _ aux).finite
    exact (Set.infinite_range_of_injective h_inj) (Set.toFinite _)
  obtain ⟨r, h_step_4446, h_step_4381⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
    (p := fun k => (E ^ k) v = 0) (by simpa using aux_sym_6589) hz
  have hex : ⁅e, (E ^ r) v⁆ = 0 := by
    rw [← LieModule.toEnd_apply_apply ℂ, ← hE, ← Module.End.mul_apply, ← pow_succ']
    exact h_step_4381
  have P : t.HasPrimitiveVectorWith ((E ^ r) v) ((μ : ℂ) + 2 * r) := ⟨h_step_4446, hw r, hex⟩
  obtain ⟨N, hN⟩ := P.exists_nat
  have aux_sym_3331 : μ + 2 * r = N := by exact_mod_cast hN
  have hfr : (F ^ r) ((E ^ r) v) ≠ 0 := P.pow_toEnd_f_ne_zero_of_eq_nat hN (by omega)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (aux_sym_2720 r)
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    exact hfr hc.symm
  have key := P.lie_e_pow_succ_toEnd_f r
  have hFs : (F ^ (r + 1)) ((E ^ r) v) = c • ⁅f, v⁆ := by
    rw [pow_succ', Module.End.mul_apply, ← hc, map_smul, hF, LieModule.toEnd_apply_apply]
  rw [hFs, lie_smul, ← hc, smul_smul] at key
  intro H
  rw [H, smul_zero] at key
  have hk : ((r : ℂ) + 1) * ((μ : ℂ) + 2 * r - r) * c ≠ 0 := by
    have : ((r : ℂ) + 1) * ((μ : ℂ) + 2 * r - r) = (((r + 1) * (μ + r) : ℕ) : ℂ) := by push_cast; ring
    rw [this]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by positivity)) hc0
  exact hk (smul_eq_zero.mp key.symm |>.resolve_right aux_sym_6589)

section
variable {n : ℕ} {L : MatrixSumStruct n} {T : Submodule ℂ (aux_sym_3583 n ℂ)} (R : aux_sym_6929.AuxNs2394 L T)

theorem complex_mem_lem_53 (i : Fin R.m) : ad L ℂ (R.z i) *ᵥ R.z (R.aux_sym_6568 i) ∈ T := (R.co i).1
theorem complex_eq_lem_164 (i j : Fin R.m) : R.α j (ad L ℂ (R.z i) *ᵥ R.z (R.aux_sym_6568 i)) = (R.A i j : ℂ) := ((R.co i).2.2 j).1
theorem aux_eq_lem_8950 (i : Fin R.m) : R.A i i = 2 := (R.co i).2.1
theorem complex_eq_lem_34 (i : Fin R.m) : ∀ s ∈ T, ad L ℂ s *ᵥ R.z i = R.α i s • R.z i := fun s hs => ((R.aux_sym_7358 s hs).2 i).1
theorem aux_eq_lem_12016 (i : Fin R.m) : ∀ s ∈ T, R.α (R.aux_sym_6568 i) s = - R.α i s := fun s hs => ((R.aux_sym_7358 s hs).2 i).2
theorem aux_eq_lem_4495 (i : Fin R.m) : R.aux_sym_6568 (R.aux_sym_6568 i) = i :=
  R.inj _ _ fun s hs => by rw [aux_eq_lem_12016 R _ s hs, aux_eq_lem_12016 R _ s hs, neg_neg]

theorem submodule_complex_eq_lem_5 (l : aux_sym_3583 n ℂ → ℂ) (y : aux_sym_3583 n ℂ) (hy : ∀ s ∈ T, ad L ℂ s *ᵥ y = l s • y)
    (s₀ : aux_sym_3583 n ℂ) (hs₀ : s₀ ∈ T) (hl : l s₀ ≠ 0) (hy0 : y ≠ 0) :
    ∃ k, (∀ s ∈ T, R.α k s = l s) ∧ y ∈ Submodule.span ℂ {R.z k} := by
  classical
  obtain ⟨ht, hπ⟩ := R.dec y
  choose c hc using fun i => Submodule.mem_span_singleton.mp (hπ i)
  set t := y - ∑ i, R.π i *ᵥ y with h_step_40009
  have h_step_42552 : y = t + ∑ i, c i • R.z i := by simp only [hc, h_step_40009, sub_add_cancel]
  have h_step_25499 : ∀ b i, R.π b *ᵥ R.z i = if i = b then R.z b else 0 := by
    intro b i
    split_ifs with h
    · subst h; exact (R.aux_sym_3763 i).2.1
    · exact (R.aux_sym_3763 i).2.2.1 b (Ne.symm h)
  have h_step_4765 : ∀ b (t' : aux_sym_3583 n ℂ) (d : Fin R.m → ℂ), t' ∈ T →
      R.π b *ᵥ (t' + ∑ i, d i • R.z i) = d b • R.z b := by
    intro b t' d ht'
    rw [Matrix.mulVec_add, (R.aux_sym_3763 b).2.2.2 t' ht', zero_add, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, h_step_25499, smul_ite, smul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  have h_step_39208 : ∀ s ∈ T, ad L ℂ s *ᵥ y = ∑ i, (c i * R.α i s) • R.z i := by
    intro s hs
    rw [h_step_42552, Matrix.mulVec_add, (R.aux_sym_7358 s hs).1 t ht, zero_add, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_smul, complex_eq_lem_34 R i s hs, smul_smul]
  have hcb : ∀ b, c b ≠ 0 → ∀ s ∈ T, R.α b s = l s := by
    intro b hb s hs
    have h1 : R.π b *ᵥ (ad L ℂ s *ᵥ y) = R.π b *ᵥ (l s • y) := by rw [hy s hs]
    rw [h_step_39208 s hs, ← zero_add (∑ i, (c i * R.α i s) • R.z i), h_step_4765 b 0 _ T.zero_mem, h_step_42552,
      Matrix.mulVec_smul, h_step_4765 b t c ht, smul_smul] at h1
    have h2 : (c b * R.α b s - l s * c b) • R.z b = 0 := by rw [sub_smul, h1, sub_self]
    rcases smul_eq_zero.mp h2 with h3 | h3
    · have : c b * (R.α b s - l s) = 0 := by linear_combination h3
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hb)
    · exact absurd h3 (R.aux_sym_3763 b).1
  have aux_sym_9449 : t = 0 := by
    have h1 := hy s₀ hs₀
    rw [h_step_39208 s₀ hs₀] at h1
    have h2 : ∑ i, (c i * R.α i s₀) • R.z i = l s₀ • ∑ i, c i • R.z i := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul]
      by_cases hi : c i = 0
      · simp [hi]
      · rw [hcb i hi s₀ hs₀, mul_comm]
    have h4 : l s₀ • y = l s₀ • t + l s₀ • ∑ i, c i • R.z i := by rw [← smul_add, ← h_step_42552]
    rw [h2, h4] at h1
    have h3 : l s₀ • t = 0 := add_eq_right.mp h1.symm
    exact (smul_eq_zero.mp h3).resolve_left hl
  have hy' : y = ∑ i, c i • R.z i := by rw [h_step_42552, aux_sym_9449, zero_add]
  have hex : ∃ k, c k ≠ 0 := by
    by_contra! h0
    exact hy0 (by rw [hy']; simp [h0])
  obtain ⟨k, hk⟩ := hex
  refine ⟨k, hcb k hk, ?_⟩
  have : y = c k • R.z k := by
    rw [hy', Finset.sum_eq_single k]
    · intro b _ h_step_2843
      by_cases hb : c b = 0
      · simp [hb]
      · exact absurd (R.inj b k fun s hs => by rw [hcb b hb s hs, hcb k hk s hs]) h_step_2843
    · simp
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

theorem submodule_complex_mem_lem_10 (i : Fin R.m) (y : aux_sym_3583 n ℂ) (hy : ∀ s ∈ T, ad L ℂ s *ᵥ y = R.α i s • y) :
    y ∈ Submodule.span ℂ {R.z i} := by
  by_cases hy0 : y = 0
  · rw [hy0]; exact Submodule.zero_mem _
  have hl : R.α i (ad L ℂ (R.z i) *ᵥ R.z (R.aux_sym_6568 i)) ≠ 0 := by
    rw [complex_eq_lem_164, aux_eq_lem_8950]; norm_num
  obtain ⟨k, hk, hyk⟩ := submodule_complex_eq_lem_5 R (R.α i) y hy _ (complex_mem_lem_53 R i) hl hy0
  rwa [R.inj k i hk] at hyk

theorem complex_eq_lem_251 (x y : aux_sym_3583 n ℂ) (a b : aux_sym_3583 n ℂ → ℂ) (hx : ∀ s ∈ T, ad L ℂ s *ᵥ x = a s • x)
    (hy : ∀ s ∈ T, ad L ℂ s *ᵥ y = b s • y) :
    ∀ s ∈ T, ad L ℂ s *ᵥ (ad L ℂ x *ᵥ y) = (a s + b s) • (ad L ℂ x *ᵥ y) := by
  intro s hs
  rw [complex_eq_lem_553, hx s hs, hy s hs, complex_eq_lem_248, Matrix.smul_mulVec, Matrix.mulVec_smul, add_smul]

end

section
variable {n : ℕ} (L : MatrixSumStruct n)

def matrixTraceComplexDef_3 (x y : aux_sym_3583 n ℂ) : ℂ := Matrix.trace (ad L ℂ x * ad L ℂ y)

theorem complex_eq_lem_655 (x y w : aux_sym_3583 n ℂ) : matrixTraceComplexDef_3 L (ad L ℂ x *ᵥ y) w = matrixTraceComplexDef_3 L x (ad L ℂ y *ᵥ w) := by
  unfold matrixTraceComplexDef_3
  rw [complex_eq_lem_680, complex_eq_lem_680, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub]
  have : Matrix.trace (ad L ℂ y * ad L ℂ x * ad L ℂ w) = Matrix.trace (ad L ℂ x * (ad L ℂ w * ad L ℂ y)) := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [this, Matrix.mul_assoc]

theorem eq_of_complex_lem_989 (x y : aux_sym_3583 n ℂ) : matrixTraceComplexDef_3 L x y = matrixTraceComplexDef_3 L y x := Matrix.trace_mul_comm _ _

theorem eq_of_complex_lem_775 (x y : aux_sym_3583 n ℂ) (c : ℂ) : matrixTraceComplexDef_3 L x (c • y) = c * matrixTraceComplexDef_3 L x y := by
  unfold matrixTraceComplexDef_3
  rw [complex_eq_lem_248, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

end

section
variable {n : ℕ} {L : MatrixSumStruct n} {T : Submodule ℂ (aux_sym_3583 n ℂ)} (R : aux_sym_6929.AuxNs2394 L T)

theorem complex_eq_lem_281 (j : Fin R.m) (s : aux_sym_3583 n ℂ) (hs : s ∈ T) :
    matrixTraceComplexDef_3 L (ad L ℂ (R.z j) *ᵥ R.z (R.aux_sym_6568 j)) s = R.α j s * matrixTraceComplexDef_3 L (R.z j) (R.z (R.aux_sym_6568 j)) := by
  rw [complex_eq_lem_655, complex_eq_lem_440 L (R.z (R.aux_sym_6568 j)) s, complex_eq_lem_34 R _ s hs, aux_eq_lem_12016 R j s hs, neg_smul, neg_neg,
    eq_of_complex_lem_775]

theorem complex_sum_eq_lem_89 (j : Fin R.m) :
    matrixTraceComplexDef_3 L (ad L ℂ (R.z j) *ᵥ R.z (R.aux_sym_6568 j)) (ad L ℂ (R.z j) *ᵥ R.z (R.aux_sym_6568 j)) = ∑ a, ((R.A j a : ℂ)) ^ 2 := by
  set h := ad L ℂ (R.z j) *ᵥ R.z (R.aux_sym_6568 j) with hh
  have hT : h ∈ T := complex_mem_lem_53 R j
  have h_step_26873 : ∀ a (w : aux_sym_3583 n ℂ), w ∈ Submodule.span ℂ {R.z a} → ad L ℂ h *ᵥ w = (R.A j a : ℂ) • w := by
    intro a w hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [Matrix.mulVec_smul, complex_eq_lem_34 R a h hT, hh, complex_eq_lem_164, smul_comm]
  have hH : ∀ y, ad L ℂ h *ᵥ y = ∑ a, (R.A j a : ℂ) • (R.π a *ᵥ y) := by
    intro y
    obtain ⟨ht, hπ⟩ := R.dec y
    have e : y = (y - ∑ a, R.π a *ᵥ y) + ∑ a, R.π a *ᵥ y := (sub_add_cancel _ _).symm
    conv_lhs => rw [e]
    rw [Matrix.mulVec_add, (R.aux_sym_7358 h hT).1 _ ht, zero_add, Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun a _ => h_step_26873 a _ (hπ a)
  have h_step_45267 : ad L ℂ h * ad L ℂ h = ∑ a, ((R.A j a : ℂ)) ^ 2 • R.π a := by
    refine Matrix.toLin'.injective (LinearMap.ext fun y => ?_)
    simp only [Matrix.toLin'_apply]
    rw [← Matrix.mulVec_mulVec, hH y, Matrix.mulVec_sum, Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mulVec_smul, h_step_26873 a _ ((R.dec y).2 a), smul_smul, Matrix.smul_mulVec, sq]
  have aux_sym_6778 : ∀ a, Matrix.trace (R.π a) = 1 := by
    intro a
    have hP : LinearMap.IsProj (Submodule.span ℂ {R.z a}) (Matrix.toLin' (R.π a)) :=
      ⟨fun y => by rw [Matrix.toLin'_apply]; exact (R.dec y).2 a, fun w hw => by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
        rw [Matrix.toLin'_apply, Matrix.mulVec_smul, (R.aux_sym_3763 a).2.1]⟩
    have := hP.trace
    rw [finrank_span_singleton (R.aux_sym_3763 a).1, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin n)),
      LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin'] at this
    exact_mod_cast this
  unfold matrixTraceComplexDef_3
  rw [h_step_45267, Matrix.trace_sum]
  simp only [Matrix.trace_smul, aux_sym_6778, smul_eq_mul, mul_one]

theorem sum_lt_lem_11 (j : Fin R.m) : 0 < ∑ a, (R.A j a) ^ 2 := by
  have h1 : (R.A j j) ^ 2 ≤ ∑ a, (R.A j a) ^ 2 :=
    Finset.single_le_sum (f := fun a => (R.A j a) ^ 2) (fun a _ => sq_nonneg _) (Finset.mem_univ j)
  rw [aux_eq_lem_8950] at h1
  linarith

theorem sum_eq_lem_36 (i j : Fin R.m) : R.A j i * ∑ a, (R.A i a) ^ 2 = R.A i j * ∑ a, (R.A j a) ^ 2 := by
  have aux_sym_1530 : 2 * matrixTraceComplexDef_3 L (R.z i) (R.z (R.aux_sym_6568 i)) = ∑ a, ((R.A i a : ℂ)) ^ 2 := by
    rw [← complex_sum_eq_lem_89 R i, complex_eq_lem_281 R i _ (complex_mem_lem_53 R i), complex_eq_lem_164, aux_eq_lem_8950]; push_cast; ring
  have aux_sym_2646 : 2 * matrixTraceComplexDef_3 L (R.z j) (R.z (R.aux_sym_6568 j)) = ∑ a, ((R.A j a : ℂ)) ^ 2 := by
    rw [← complex_sum_eq_lem_89 R j, complex_eq_lem_281 R j _ (complex_mem_lem_53 R j), complex_eq_lem_164, aux_eq_lem_8950]; push_cast; ring
  have aux_sym_5336 := complex_eq_lem_281 R i _ (complex_mem_lem_53 R j)
  have aux_sym_5555 := complex_eq_lem_281 R j _ (complex_mem_lem_53 R i)
  rw [complex_eq_lem_164] at aux_sym_5336 aux_sym_5555
  have aux_sym_1211 := eq_of_complex_lem_989 L (ad L ℂ (R.z i) *ᵥ R.z (R.aux_sym_6568 i)) (ad L ℂ (R.z j) *ᵥ R.z (R.aux_sym_6568 j))
  rw [aux_sym_5336, aux_sym_5555] at aux_sym_1211
  have : ((R.A j i * ∑ a, (R.A i a) ^ 2 : ℤ) : ℂ) = ((R.A i j * ∑ a, (R.A j a) ^ 2 : ℤ) : ℂ) := by
    push_cast
    rw [← aux_sym_1530, ← aux_sym_2646]
    linear_combination 2 * aux_sym_1211
  exact_mod_cast this

theorem aux_lt_lem_1020 (i j : Fin R.m) (h : 0 < R.A i j) : 0 < R.A j i := by
  have e := sum_eq_lem_36 R i j
  have s1 := sum_lt_lem_11 R i
  have s2 := sum_lt_lem_11 R j
  by_contra hc
  push Not at hc
  nlinarith

theorem complex_eq_lem_640 (x v : aux_sym_3583 n ℂ) (a b : aux_sym_3583 n ℂ → ℂ) (hx : ∀ s ∈ T, ad L ℂ s *ᵥ x = b s • x)
    (aux_sym_6589 : ∀ s ∈ T, ad L ℂ s *ᵥ v = a s • v) (k : ℕ) :
    ∀ s ∈ T, ad L ℂ s *ᵥ (((LieModule.toEnd ℂ (Module.End ℂ (Fin n → ℂ)) (Fin n → ℂ) (matrixComplexDef_123 L x)) ^ k) v)
      = (a s + k * b s) • (((LieModule.toEnd ℂ (Module.End ℂ (Fin n → ℂ)) (Fin n → ℂ) (matrixComplexDef_123 L x)) ^ k) v) := by
  induction k with
  | zero => intro s hs; simpa using aux_sym_6589 s hs
  | succ k ih =>
    intro s hs
    rw [pow_succ', Module.End.mul_apply, LieModule.toEnd_apply_apply, complex_eq_lem_356,
      complex_eq_lem_251 x _ b (fun s => a s + k * b s) hx ih s hs]
    congr 1
    push_cast
    ring

end

section
variable {n : ℕ} {L : MatrixSumStruct n} {T : Submodule ℂ (aux_sym_3583 n ℂ)} (R : aux_sym_6929.AuxNs2394 L T)

theorem complex_lem_312 (j : Fin R.m) :
    IsSl2Triple (matrixComplexDef_123 L (ad L ℂ (R.z j) *ᵥ R.z (R.aux_sym_6568 j))) (matrixComplexDef_123 L (R.z j)) (matrixComplexDef_123 L (R.z (R.aux_sym_6568 j))) where
  h_ne_zero := by
    intro h0
    have := congrArg (fun φ : Module.End ℂ (Fin n → ℂ) => φ (R.z j)) h0
    simp only [complex_eq_lem_213, LinearMap.zero_apply] at this
    rw [complex_eq_lem_34 R j _ (complex_mem_lem_53 R j), complex_eq_lem_164, aux_eq_lem_8950] at this
    exact (R.aux_sym_3763 j).1 ((smul_eq_zero.mp this).resolve_left (by norm_num))
  lie_e_f := complex_eq_lem_658 L _ _
  lie_h_e_nsmul := by
    rw [complex_eq_lem_658, complex_eq_lem_34 R j _ (complex_mem_lem_53 R j), complex_eq_lem_164, aux_eq_lem_8950, eq_of_complex_lem_1083]
    push_cast
    rw [two_smul ℂ, two_nsmul]
  lie_h_f_nsmul := by
    rw [complex_eq_lem_658, complex_eq_lem_34 R (R.aux_sym_6568 j) _ (complex_mem_lem_53 R j), aux_eq_lem_12016 R j _ (complex_mem_lem_53 R j), complex_eq_lem_164, aux_eq_lem_8950, eq_of_complex_lem_1083]
    push_cast
    rw [neg_smul, two_smul ℂ, two_nsmul]

theorem eq_of_submodule_complex_lem_2 (V : Submodule ℂ (aux_sym_3583 n ℂ)) (hV : Lie.Sub L V) (i j : Fin R.m) (hij : i ≠ j)
    (hA : 0 < R.A j i) :
    ∃ k, (∀ s ∈ T, R.α k s = R.α i s - R.α j s) ∧ (R.z k ∈ V → R.z j ∈ V → R.z i ∈ V) := by
  have t := complex_lem_312 R j
  set μ := (R.A j i).toNat with hμ
  have h_step_5761 : ((μ : ℂ)) = (R.A j i : ℂ) := by
    rw [hμ]; exact_mod_cast Int.toNat_of_nonneg hA.le
  have hμ0 : 0 < μ := by omega
  have aux_sym_10642 : R.z i ≠ 0 := (R.aux_sym_3763 i).1
  have h_step_29782 : ⁅matrixComplexDef_123 L (ad L ℂ (R.z j) *ᵥ R.z (R.aux_sym_6568 j)), R.z i⁆ = (μ : ℂ) • R.z i := by
    rw [complex_eq_lem_356, complex_eq_lem_34 R i _ (complex_mem_lem_53 R j), complex_eq_lem_164, h_step_5761]
  have hf := ne_zero_of_complex_lem_79 t aux_sym_10642 μ hμ0 h_step_29782
  rw [complex_eq_lem_356] at hf
  have hwz : ∀ s ∈ T, ad L ℂ s *ᵥ (ad L ℂ (R.z (R.aux_sym_6568 j)) *ᵥ R.z i) =
      (R.α i s - R.α j s) • (ad L ℂ (R.z (R.aux_sym_6568 j)) *ᵥ R.z i) := by
    intro s hs
    rw [complex_eq_lem_251 (R.z (R.aux_sym_6568 j)) (R.z i) (R.α (R.aux_sym_6568 j)) (R.α i) (complex_eq_lem_34 R _) (complex_eq_lem_34 R _) s hs,
      aux_eq_lem_12016 R j s hs]
    congr 1
    ring
  have hs₀ : ∃ s ∈ T, R.α i s - R.α j s ≠ 0 := by
    by_contra! hc
    exact hij (R.inj i j fun s hs => sub_eq_zero.mp (hc s hs))
  obtain ⟨s₀, h_step_8392, hs₀⟩ := hs₀
  obtain ⟨k, hk, hwk⟩ := submodule_complex_eq_lem_5 R (fun s => R.α i s - R.α j s) _ hwz s₀ h_step_8392 hs₀ hf
  refine ⟨k, hk, fun h_step_24308 h_step_43549 => ?_⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hwk
  have aux_sym_2720 : ∀ r : ℕ, ((LieModule.toEnd ℂ (Module.End ℂ (Fin n → ℂ)) (Fin n → ℂ) (matrixComplexDef_123 L (R.z (R.aux_sym_6568 j)))) ^ r)
      (((LieModule.toEnd ℂ (Module.End ℂ (Fin n → ℂ)) (Fin n → ℂ) (matrixComplexDef_123 L (R.z j))) ^ r) (R.z i)) ∈
        ℂ ∙ R.z i := by
    intro r
    apply submodule_complex_mem_lem_10 R i
    intro s hs
    have h1 := complex_eq_lem_640 (T := T) (R.z j) (R.z i) (R.α i) (R.α j) (complex_eq_lem_34 R j) (complex_eq_lem_34 R i) r
    have h2 := complex_eq_lem_640 (T := T) (R.z (R.aux_sym_6568 j)) _ (fun s => R.α i s + r * R.α j s) (R.α (R.aux_sym_6568 j))
      (complex_eq_lem_34 R _) h1 r s hs
    rw [h2, aux_eq_lem_12016 R j s hs]
    congr 1
    ring
  have hef := ne_zero_of_complex_lem_89 t aux_sym_10642 μ hμ0 h_step_29782 aux_sym_2720
  rw [complex_eq_lem_356, complex_eq_lem_356] at hef
  have hu : ∀ s ∈ T, ad L ℂ s *ᵥ (ad L ℂ (R.z j) *ᵥ (ad L ℂ (R.z (R.aux_sym_6568 j)) *ᵥ R.z i)) =
      R.α i s • (ad L ℂ (R.z j) *ᵥ (ad L ℂ (R.z (R.aux_sym_6568 j)) *ᵥ R.z i)) := by
    intro s hs
    rw [complex_eq_lem_251 (R.z j) _ (R.α j) (fun s => R.α i s - R.α j s) (complex_eq_lem_34 R j) hwz s hs]
    congr 1
    ring
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp (submodule_complex_mem_lem_10 R i _ hu)
  have aux_sym_6653 : d ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hd
    exact hef hd.symm
  have huV : ad L ℂ (R.z j) *ᵥ (ad L ℂ (R.z (R.aux_sym_6568 j)) *ᵥ R.z i) ∈ V := by
    rw [← hc, Matrix.mulVec_smul]
    exact V.smul_mem c (hV _ h_step_43549 _ h_step_24308)
  have e : R.z i = d⁻¹ • (ad L ℂ (R.z j) *ᵥ (ad L ℂ (R.z (R.aux_sym_6568 j)) *ᵥ R.z i)) := by
    rw [← hd, smul_smul, inv_mul_cancel₀ aux_sym_6653, one_smul]
  rw [e]
  exact V.smul_mem _ huV

end

theorem submodule_complex_mem_lem_15 : ∀ n (L : MatrixSumStruct n) T (R : aux_sym_6929.AuxNs2394 L T) (V : Submodule ℂ (aux_sym_3583 n ℂ)), (aux_sym_8060 L).Nonempty →
    Lie.Sub L V → (∀ j, R.z j ∈ V → R.z (R.aux_sym_6568 j) ∈ V) → ∀ i,
      (R.A · i) ∈ Submodule.span ℤ ((fun j => (R.A · j)) '' {j | R.z j ∈ V}) → R.z i ∈ V := by
  intro n L T R V _ hV hng i hi
  classical
  have h_step_36223 : ∀ l j, R.A l (R.aux_sym_6568 j) = - R.A l j := fun l j => by
    have := aux_eq_lem_12016 R j _ (complex_mem_lem_53 R l)
    rw [complex_eq_lem_164, complex_eq_lem_164] at this
    exact_mod_cast this
  have key : ∀ N : ℕ, ∀ i (c : Fin R.m → ℤ), (∀ j, c j ≠ 0 → R.z j ∈ V) → (∑ j, (c j).natAbs) ≤ N →
      (fun k => R.A k i) = ∑ j, c j • (fun k => R.A k j) → R.z i ∈ V := by
    intro N
    induction N with
    | zero =>
      intro i c hc hN hu
      have h0 : ∀ j, c j = 0 := fun j => by
        have := Finset.sum_eq_zero_iff.mp (Nat.le_zero.mp hN) j (Finset.mem_univ j)
        exact Int.natAbs_eq_zero.mp this
      have := congrFun hu i
      simp [h0, aux_eq_lem_8950] at this
    | succ N ih =>
      intro i c hc hN hu
      by_contra hzi
      have h2 : ∑ j, c j * R.A i j = 2 := by
        have := congrFun hu i
        rw [Finset.sum_apply] at this
        simp only [Pi.smul_apply, smul_eq_mul, aux_eq_lem_8950] at this
        exact this.symm
      obtain ⟨j, -, hj⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => (0 : ℤ))
        (g := fun j => c j * R.A i j) (by simp [h2])
      have hcj : c j ≠ 0 := by
        rintro h
        simp [h] at hj
      have h_step_43549 := hc j hcj
      have gen : ∀ (j' : Fin R.m) (ε : ℤ), R.z j' ∈ V → 0 < R.A j' i →
          (fun k => R.A k j') = ε • (fun k => R.A k j) → (ε = 1 ∧ 0 < c j ∨ ε = -1 ∧ c j < 0) → R.z i ∈ V := by
        intro j' ε h_step_26030 hA hu' hε
        have hij : i ≠ j' := fun h => hzi (h ▸ h_step_26030)
        obtain ⟨k, hk, himp⟩ := eq_of_submodule_complex_lem_2 R V hV i j' hij hA
        have h_step_27189 : (fun l => R.A l k) = (fun l => R.A l i) - (fun l => R.A l j') := funext fun l => by
          have := hk _ (complex_mem_lem_53 R l)
          rw [complex_eq_lem_164, complex_eq_lem_164, complex_eq_lem_164] at this
          simp only [Pi.sub_apply]
          exact_mod_cast this
        set c' : Fin R.m → ℤ := fun l => c l - if l = j then ε else 0 with hc'
        have hsum : ∑ l, c' l • (fun k => R.A k l) = ∑ l, c l • (fun k => R.A k l) - ε • (fun k => R.A k j) := by
          simp only [hc', sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
            Finset.mem_univ, ite_true]
        have h_step_44355 : ∀ l, c' l ≠ 0 → R.z l ∈ V := by
          intro l hl
          by_cases hlj : l = j
          · rw [hlj]; exact h_step_43549
          · apply hc l
            simpa [hc', hlj] using hl
        have hlt : ∑ l, (c' l).natAbs < ∑ l, (c l).natAbs := by
          apply Finset.sum_lt_sum
          · intro l _
            by_cases hlj : l = j
            · subst hlj
              rcases hε with ⟨rfl, hp⟩ | ⟨rfl, hn⟩
              · simp only [hc', ite_true]; exact (Int.natAbs_lt_natAbs_of_nonneg_of_lt (by omega) (by omega)).le
              · simp only [hc', ite_true]
                rw [← Int.natAbs_neg, ← Int.natAbs_neg (c l)]
                exact (Int.natAbs_lt_natAbs_of_nonneg_of_lt (by omega) (by omega)).le
            · simp [hc', hlj]
          · refine ⟨j, Finset.mem_univ j, ?_⟩
            rcases hε with ⟨rfl, hp⟩ | ⟨rfl, hn⟩
            · simp only [hc', ite_true]; exact Int.natAbs_lt_natAbs_of_nonneg_of_lt (by omega) (by omega)
            · simp only [hc', ite_true]
              rw [← Int.natAbs_neg, ← Int.natAbs_neg (c j)]
              exact Int.natAbs_lt_natAbs_of_nonneg_of_lt (by omega) (by omega)
        have h_step_24308 : R.z k ∈ V := ih k c' h_step_44355 (by omega) (by rw [h_step_27189, hsum, ← hu, hu'])
        exact himp h_step_24308 h_step_26030
      rcases lt_or_gt_of_ne hcj with hneg | hpos
      · have h_step_54645 : R.A i j < 0 := by nlinarith
        have hA' : 0 < R.A i (R.aux_sym_6568 j) := by rw [h_step_36223]; omega
        refine hzi (gen (R.aux_sym_6568 j) (-1) (hng j h_step_43549) (aux_lt_lem_1020 R i _ hA') ?_ (Or.inr ⟨rfl, hneg⟩))
        funext l
        simp [h_step_36223]
      · have h_step_54645 : 0 < R.A i j := by nlinarith
        exact hzi (gen j 1 h_step_43549 (aux_lt_lem_1020 R i j h_step_54645) (by simp) (Or.inl ⟨rfl, hpos⟩))
  rw [Finsupp.mem_span_image_iff_linearCombination] at hi
  obtain ⟨l, hl, hli⟩ := hi
  refine key _ i (fun j => l j) (fun j hj => ?_) le_rfl ?_
  · have : j ∈ (l.support : Set (Fin R.m)) := Finsupp.mem_support_iff.mpr hj
    exact hl this
  · rw [← hli, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
    intro j
    exact zero_smul _ _

theorem aux_lem_32727 : auxDef_3369 := submodule_complex_mem_lem_15

end aux_sym_6671.aux_sym_2639
