import Proofs.NumberField.NumberFieldMatrixSubmoduleEq12
import Proofs.Polynomial.PolyMatrixDet66

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.E7
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_2639 aux_sym_6671.E aux_sym_6671.E.AuxNs2752 aux_sym_6671.Top.U Module NumberField Polynomial
open aux_sym_6671.aux_sym_2902 (aux_sym_9930)
open aux_sym_6671.LT.A.K (aux_sym_11009 aux_mem_lem_1143 aux_lem_12049 aux_lem_11039 aux_lem_1662)
open W (aux_sym_8415 aux_sym_816 auxDef_194)
open Algebra (adjoin)
section
variable {n : ℕ} {L : MatrixSumStruct n} {K : Type} [Field K] {h v : aux_sym_3583 n K} {p : ℤ → Prop} {g g' A M : aux_sym_5046 n K}
theorem aux_mem_lem_959 (i : g * g' = 1) (m : M ∈ adjoin K {A}) : g * M * g' ∈ adjoin K {g * A * g'} := by
  induction m using Algebra.adjoin_induction with
  | mem g m => exact Algebra.subset_adjoin (m ▸ rfl)
  | algebraMap c => rw [← Algebra.commutes, mul_assoc _ g, i, mul_one]; exact Subalgebra.algebraMap_mem _ c
  | add a b _ _ p q => rw [mul_add, add_mul]; exact add_mem p q
  | mul a b _ _ p q =>
    have := mul_mem p q
    rwa [mul_assoc (g * a), ← mul_assoc g', ← mul_assoc g', mul_eq_one_comm.1 i, one_mul, ← mul_assoc (g * a), mul_assoc g a] at this
variable [CharZero K]
theorem poly_finset_iff_lem : v ∈ aux_sym_11009 L h p ↔ ∃ s : Finset ℤ, (∀ i ∈ s, p i) ∧ aeval (ad L K h) (∏ i ∈ s, (X - C i) : ℤ[X]) *ᵥ v = 0 := by
  have e : ∀ (i : ℤ) w, aeval (ad L K h) (X - C i : ℤ[X]) *ᵥ w = ad L K h *ᵥ w - (i : K) • w := fun i w => by
    rw [map_sub, aeval_X, aeval_C, sub_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, Int.cast_smul_eq_zsmul]
  have d : ∀ s t : Finset ℤ, s ⊆ t → ∀ w, aeval (ad L K h) (∏ i ∈ s, (X - C i) : ℤ[X]) *ᵥ w = 0 →
      aeval (ad L K h) (∏ i ∈ t, (X - C i) : ℤ[X]) *ᵥ w = 0 := fun s t u w z => by
    rw [← Finset.prod_sdiff u, map_mul, ← mulVec_mulVec, z, mulVec_zero]
  refine ⟨aux_lem_12049 ⟨⟨⟨{v | ∃ s : Finset ℤ, (∀ i ∈ s, p i) ∧ aeval (ad L K h) (∏ i ∈ s, (X - C i) : ℤ[X]) *ᵥ v = 0},
    fun ⟨s, a, b⟩ ⟨t, a', b'⟩ => ⟨s ∪ t, fun i u => (Finset.mem_union.1 u).elim (a i) (a' i), by
      rw [mulVec_add, d _ _ Finset.subset_union_left _ b, d _ _ Finset.subset_union_right _ b', add_zero]⟩⟩, ∅, by simp, mulVec_zero _⟩,
    fun c _ ⟨s, a, b⟩ => ⟨s, a, by rw [mulVec_smul, b, smul_zero]⟩⟩ fun i u w z => ⟨{i}, by simpa using u, by
      rw [Finset.prod_singleton, e, z, sub_self]⟩, ?_⟩
  rintro ⟨s, a, b⟩
  refine aux_lem_11039 a ?_
  clear a
  induction s using Finset.induction_on generalizing v with
  | empty =>
    rw [Finset.prod_empty, map_one, one_mulVec] at b
    exact b ▸ zero_mem _
  | insert i s u ih =>
    rw [Finset.prod_insert u, mul_comm, map_mul, ← mulVec_mulVec] at b
    obtain ⟨w, m, q⟩ := aux_lem_12049 ((aux_sym_11009 L h (· ∈ s)).map (aeval (ad L K h) (X - C i : ℤ[X])).mulVecLin) (fun j r w z =>
      ⟨((j : K) - i)⁻¹ • w, Submodule.smul_mem _ _ (aux_mem_lem_1143 r z), by
        rw [map_smul, mulVecLin_apply, e, z, ← sub_smul, inv_smul_smul₀ (sub_ne_zero.2 fun q => u ((Int.cast_injective (α := K) q : j = i) ▸ r))]⟩) (ih b)
    rw [← sub_add_cancel v w]
    refine add_mem (aux_mem_lem_1143 (Finset.mem_insert_self i s) (sub_eq_zero.1 ?_)) (aux_lem_11039 (fun _ => Finset.mem_insert_of_mem) m)
    rw [← e, mulVec_sub, ← q, mulVecLin_apply, sub_self]
theorem aux_eq_zero_lem_667 (a : v ∈ wt L h 0) (b : v ∈ aux_sym_11009 L h (· > 0)) : v = 0 := by
  obtain ⟨M, -, q⟩ := LT.A.K.aux_sym_3763 L h (· = 0)
  have e1 := aux_lem_12049 ⊥ (fun i k => absurd k.2 k.1.ne') (q _ v b).1
  have e2 := aux_lem_12049 ⊥ (fun i k => absurd k.1 k.2) (q (· = 0) v (aux_mem_lem_1143 rfl (End.mem_eigenspace_iff.1 a))).2
  rwa [(Submodule.mem_bot K).1 e1, sub_zero] at e2
omit [CharZero K] in
theorem aux_sym_4381 : v ∈ wt L h 0 ↔ ad L K h *ᵥ v = 0 := End.mem_eigenspace_iff.trans (by simp)
variable {D : AuxStruct54} (𝔱 : aux_sym_5898 D.n) (K)
def aux_sym_6470 : Subalgebra K (aux_sym_5046 D.n K) := adjoin K (ad D.L K '' (aux_sym_10744 K '' (𝔱 : Set _)))
variable {𝔱 K} {M N : aux_sym_5046 D.n K}
theorem mem_of_submodule_lem_82 {b} (m : b ∈ Submodule.span K (aux_sym_10744 K '' (𝔱 : Set _))) : ad D.L K b ∈ aux_sym_6470 K 𝔱 :=
  Algebra.span_le_adjoin _ _ (Submodule.apply_mem_span_image_of_mem_span (aux_sym_5248 D.L K) m)
theorem mem_of_ring_hom_lem_32 {K' : Type} [Field K'] [CharZero K'] (f : K →+* K') (m : M ∈ aux_sym_6470 K 𝔱) : M.map f ∈ aux_sym_6470 K' 𝔱 := by
  induction m using Algebra.adjoin_induction with
  | mem g m =>
    obtain ⟨_, ⟨t, u, rfl⟩, rfl⟩ := m
    exact Algebra.subset_adjoin ⟨_, ⟨t, u, rfl⟩, by rw [aux_eq_lem_10227, eq_of_ring_hom_lem_31]⟩
  | algebraMap c =>
    rw [show (algebraMap K (aux_sym_5046 D.n K) c).map f = algebraMap K' _ (f c) from diagonal_map (map_zero f)]
    exact Subalgebra.algebraMap_mem _ _
  | add a b _ _ p q => rw [Matrix.map_add _ (map_add f)]; exact add_mem p q
  | mul a b _ _ p q => rw [Matrix.map_mul]; exact mul_mem p q
theorem aux_lem_26343 (c : D.aux_sym_5619 𝔱 = 𝔱) (m : M ∈ aux_sym_6470 K 𝔱) (m' : N ∈ aux_sym_6470 K 𝔱) : Commute M N := by
  refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute m' fun _ ⟨_, ⟨t, u, e⟩, e'⟩ =>
    (Algebra.commute_of_mem_adjoin_of_forall_mem_commute m fun _ ⟨_, ⟨t', u', f⟩, f'⟩ => sub_eq_zero.1 ?_).symm
  rw [← e', ← e, ← f', ← f, ← aux_eq_lem_5927, aux_eq_lem_13835, aux_sym_2247, aux_iff_lem_1823.1 (c.ge u') t u, aux_eq_lem_13835, aux_eq_zero_lem_1359, matrix_eq_zero_lem_18]
theorem eq_of_ring_hom_complex_lem_49 (re : AuxNs2552) {x} (p : D.aux_sym_7570 𝔱 x) (c : D.aux_sym_5619 𝔱 = 𝔱) (m : M ∈ aux_sym_6470 K 𝔱) (a : Lie.AuxNs120 D.L M) (o : IsOfFinOrder M)
    (τ : K ≃+* ℂ) (i j) : star (τ (M i j)) = τ (M i j) := by
  have m' := mem_of_ring_hom_lem_32 τ.toRingHom m
  have a' := of_ring_hom_lem_197 τ.toRingHom a
  refine congrFun₂ (re _ D.L x (connectedComponentIn_subset _ _ p.1) _ (aux_sym_10576.aux_sym_9261 a'.2 (aux_lem_273 a').1) (aux_lem_26343 c m' ?_)
    (aux_lem_26343 c m' (mem_of_ring_hom_lem_32 (starRingEnd ℂ) m')) (τ.toRingHom.mapMatrix.toMonoidHom.isOfFinOrder o)) i j
  rw [complex_eq_lem_106]
  exact mem_of_ring_hom_lem_32 Complex.ofRealHom (mem_of_submodule_lem_82 p.2.2)
theorem eq_of_ring_hom_complex_lem_98 (re : AuxNs2552) (c : M ∈ aux_decl_138 D.L K) (d : M * M = M) (τ : K ≃+* ℂ) (i j) : star (τ (M i j)) = τ (M i j) := by
  have c' := sub_mem (one_mem _) (add_mem (aux_sym_10330 τ.toRingHom c) (aux_sym_10330 τ.toRingHom c))
  have d' : M.map τ.toRingHom * M.map τ.toRingHom = M.map τ.toRingHom := by rw [← Matrix.map_mul, d]
  have q : ∀ s, s = 1 - (M.map τ.toRingHom + M.map τ.toRingHom) → s * s = 1 := fun s e => by
    simp only [e, mul_sub, sub_mul, mul_add, add_mul, d', mul_one, one_mul]
    abel
  have := congrFun₂ (re _ D.L _ D.mem _ (aux_lem_10768 fun u v => by
    rw [mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec, aux_eq_lem_11030 c', mulVec_mulVec v, q _ rfl, one_mulVec])
    (aux_sym_3892.1 c' _) (aux_eq_lem_2951 D.mem c' (aux_sym_10330 (starRingEnd ℂ) c')) (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, (sq _).trans (q _ rfl)⟩)) i j
  simp only [map_apply, Matrix.sub_apply, Matrix.add_apply, star_sub, star_add, one_apply, apply_ite star, star_one, star_zero,
    sub_right_inj] at this
  rw [← two_mul, ← two_mul] at this
  exact mul_left_cancel₀ two_ne_zero this
end
variable {F : Type} [Field F] [NumberField F] {D₀ D : AuxStruct54} {l : ℕ} [Fact l.Prime] {ι : aux_sym_3340 D₀ D} {ω : F →+* aux_sym_5046 D.n ℚ} {e : aux_sym_5046 D₀.n F}
  {P : aux_sym_9930 D₀.n D.n F} {i : F →+* auxDef_8242 l} {ε : aux_sym_5046 D.n ℚ_[l]} {a b : aux_sym_3583 D.n ℚ_[l]} {p : ℤ → Prop}
namespace aux_sym_7730
variable (h : aux_sym_7730 ι ω e P)
include h
theorem ev (Q : ℤ[X]) : ∀ b, aux_sym_8905 P i (aeval (ad D.L ℚ_[l] a) Q *ᵥ b) = aeval (ad D₀.L _ (aux_sym_8905 P i a)) Q *ᵥ aux_sym_8905 P i b := by
  induction Q using Polynomial.induction_on with
  | C c =>
    intro b
    simp only [aeval_C, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, map_zsmul]
  | add p q u v => exact fun b => by rw [map_add, map_add, add_mulVec, map_add, u, v, add_mulVec]
  | monomial k c u =>
    intro b
    rw [pow_succ, ← mul_assoc, map_mul, map_mul _ _ X, aeval_X, aeval_X, ← mulVec_mulVec, u, h.aux_sym_1028, mulVec_mulVec]
theorem aux_mem_lem_360 (m : b ∈ aux_sym_11009 D.L a p) : aux_sym_8905 P i b ∈ aux_sym_11009 D₀.L (aux_sym_8905 P i a) p :=
  poly_finset_iff_lem.2 ((poly_finset_iff_lem.1 m).imp fun _ q => ⟨q.1, (h.ev _ b).symm.trans ((congrArg (aux_sym_8905 P i) q.2).trans (map_zero _))⟩)
theorem aux_sym_8264 (t : aux_sym_6738 P i ε) (u : ε *ᵥ b = b) {Q : ℤ[X]} (z : aeval (ad D₀.L _ (aux_sym_8905 P i a)) Q *ᵥ aux_sym_8905 P i b = 0) :
    aeval (ad D.L ℚ_[l] a) Q *ᵥ b = 0 := by
  have := (t.ker _).1 ((h.ev Q b).trans z)
  rwa [mulVec_mulVec, (Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton ℤ _) (aux_sym_3892.1 t.c a)).eq,
    ← mulVec_mulVec, u] at this
theorem aux_mem_lem_2137 (t : aux_sym_6738 P i ε) (u : ε *ᵥ b = b) (m : aux_sym_8905 P i b ∈ aux_sym_11009 D₀.L (aux_sym_8905 P i a) p) : b ∈ aux_sym_11009 D.L a p :=
  poly_finset_iff_lem.2 ((poly_finset_iff_lem.1 m).imp fun _ q => ⟨q.1, h.aux_sym_8264 t u q.2⟩)
theorem aux_lem_30719 (t : aux_sym_6738 P i ε) (u : ε *ᵥ a = a) (m : aux_decl_371 D₀.L (aux_sym_8905 P i a) = ⊤) : aux_decl_371 D.L a = ⊤ := Submodule.eq_top_iff'.2 fun b => by
  rw [← add_sub_cancel (ε *ᵥ b) b, aux_lem_1662]
  refine add_mem (h.aux_mem_lem_2137 t (by rw [mulVec_mulVec, t.id]) (aux_lem_1662.1 (m.ge trivial))) (LT.A.K.aux_lem_21308 trivial ?_)
  rw [mulVec_sub, ← aux_eq_lem_12483 t.c, u, sub_self]
theorem aux_sym_209 (t : aux_sym_6738 P i ε) (u : ε *ᵥ a = a) (m : IsNilpotent (ad D₀.L _ (aux_sym_8905 P i a))) : IsNilpotent (ad D.L ℚ_[l] a) :=
  m.elim fun k q => ⟨k + 1, ext_iff_mulVec.2 fun b => by
    have := h.aux_sym_8264 (a := a) (Q := X ^ k) t (show ε *ᵥ ad D.L _ a *ᵥ b = _ by rw [aux_eq_lem_14165 t.c, ← aux_eq_lem_12483 t.c, u]) (by
      rw [aeval_X_pow, q, zero_mulVec])
    rwa [aeval_X_pow, mulVec_mulVec, ← pow_succ, ← zero_mulVec b] at this⟩
theorem aux_lem_10112 (x : aux_sym_1042 ι) {g} (u : g ∈ aux_decl_292 D₀.L ℚ_[l]) : ∀ b, aux_sym_8905 P i (x.ex _ g *ᵥ b) = g.map (aux_sym_1197 l) *ᵥ aux_sym_8905 P i b :=
  x.top (V := LinearMap.eqLocus (aux_sym_8905 P i ∘ₗ (x.ex _ g).mulVecLin) ((g.map (aux_sym_1197 l)).mulVecLin.restrictScalars ℚ_[l] ∘ₗ aux_sym_8905 P i))
    fun X c b => show aux_sym_8905 P i (x.ex _ g *ᵥ _) = g.map (aux_sym_1197 l) *ᵥ aux_sym_8905 P i _ by
      rw [mulVec_mulVec, aux_iff_lem_389.1 (x.aux_mem_lem_2058 u) _ (aux_mem_lem_1184 c), ← mulVec_mulVec, mulVec_mulVec b, x.aux_eq_lem_16650 u, ← mulVec_mulVec]
      obtain ⟨f, rfl⟩ := h.aux_sym_5619.ge (aux_sym_3892.1 c)
      rw [h.aux_sym_6979, h.aux_sym_6979, h.aux_decl_151, h.aux_decl_151, mulVec_smul, aux_eq_lem_2050, mulVec_mulVec, mulVec_mulVec, aux_iff_lem_389.1 (mem_of_ring_hom_lem_17 (aux_sym_1197 l) u) _ h.aux_sym_4538.1]
omit [Fact l.Prime] in
theorem aux_sym_6437 {s : aux_sym_5046 D₀.n F} (c : s * e = e * s) (a : aux_sym_10576 D₀.L s) (o : IsOfFinOrder s) {𝔱 : aux_sym_5898 D₀.n} {x} (p : D₀.aux_sym_7570 𝔱 x)
    (f : ∀ b ∈ 𝔱, s *ᵥ aux_sym_10744 F b = aux_sym_10744 F b) : ∃ t, P * aux_sym_3042 F t = s * P ∧ D.Hom D t ∧ IsOfFinOrder t ∧ t ∈ aux_decl_292 D.L ℚ ∧
      ∀ b ∈ 𝔱, t *ᵥ ι *ᵥ b = ι *ᵥ b := by
  obtain ⟨t, q⟩ := h.lt.aux_lem_9409 (s * P)
  rw [← Matrix.mul_assoc, ← c, Matrix.mul_assoc, h.lt.aux_sym_35] at q
  obtain ⟨N, aux_sym_3759, o⟩ := isOfFinOrder_iff_pow_eq_one.1 o
  have o' : t ^ N = 1 := h.lt.of_matrix_lem_155 (by
    rw [aux_eq_lem_9661, Matrix.mul_one, ← Matrix.one_mul P, ← o, Matrix.mul_assoc, o, Matrix.one_mul, ← o]
    clear o aux_sym_3759
    induction N with
    | zero => rw [pow_zero, pow_zero, aux_eq_lem_9661, Matrix.mul_one, Matrix.one_mul]
    | succ N ih => rw [pow_succ, eq_of_matrix_lem_643, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, q, pow_succ, Matrix.mul_assoc])
  have f' : ∀ b ∈ 𝔱, t *ᵥ ι *ᵥ b = ι *ᵥ b := fun b u => h.lt.aux_eq_lem_2303 (by
    rw [← aux_sym_2247, ← aux_sym_2247, mulVec_mulVec, q, mulVec_mulVec, Matrix.mul_assoc, mulVec_mulVec, h.io, c, ← mulVec_mulVec, f b u])
  obtain ⟨X, aux_sym_10091⟩ := h.aux_sym_10091
  have m := aux_sym_10091.2.2.2.1 x p.1
  refine ⟨t, q, aux_lem_16080 (fun z => h.lt.of_matrix_lem_155 ?_) ((mul_pow_sub_one aux_sym_3759.ne' t).trans o') m ?_, isOfFinOrder_iff_pow_eq_one.2 ⟨N, aux_sym_3759, o'⟩,
    aux_iff_lem_1560.2 fun X c => h.lt.of_matrix_lem_155 ?_, f'⟩
  · rw [eq_of_matrix_lem_643, eq_of_matrix_lem_643, ← Matrix.mul_assoc, ← Matrix.mul_assoc, q, ← aux_eq_lem_13835, ← aux_eq_lem_13835, h.aux_sym_2211, Matrix.mul_assoc, h.aux_sym_2211, Matrix.mul_assoc, q,
      ← Matrix.mul_assoc, a, ← aux_sym_2247, mulVec_mulVec, mulVec_mulVec, q, Matrix.mul_assoc]
  · rwa [← aux_eq_lem_8987, show aux_sym_816 (t * ι) x = aux_sym_816 ι x from (aux_lem_31391 (W := LinearMap.eqLocus (aux_sym_4062 (t * ι)).mulVecLin (aux_sym_4062 ι).mulVecLin)).2
      (fun b u => (eq_of_matrix_lem_481 _ b).trans ((congrArg aux_sym_8218 ((mulVec_mulVec _ _ _).symm.trans (f' b u))).trans (eq_of_matrix_lem_481 _ b).symm)) p.2.2]
  · obtain ⟨f, rfl⟩ := h.aux_sym_5619.ge c
    rw [eq_of_matrix_lem_643, eq_of_matrix_lem_643, ← Matrix.mul_assoc, ← Matrix.mul_assoc, q, h.om, Matrix.mul_assoc, h.om, Matrix.smul_mul, q, Matrix.mul_smul]
theorem aux_sym_9828 (t : aux_sym_6738 P i ε) {h₁ : aux_sym_3583 D₀.n (auxDef_8242 l)} {s : Finset (aux_sym_3583 D₀.n (auxDef_8242 l))} (f : aux_decl_371 D₀.L h₁ = ⊤)
    (u : ∀ w ∈ insert h₁ (s : Set _), ∃ b, ε *ᵥ b = b ∧ aux_sym_8905 P i b = w)
    (v : ∀ a ∈ s, aux_decl_371 D₀.L a = ⊤ ∧ ∀ b, Lie.aux_sym_1028 D₀.L _ h₁ b = 0 → Lie.aux_sym_1028 D₀.L _ a b = 0)
    (w : ∀ b ∈ LinearMap.range (e.map i).mulVecLin, Lie.aux_sym_1028 D₀.L _ h₁ b = 0 → b ∈ Submodule.span (auxDef_8242 l) (s : Set _)) : AuxNs4126 D ε := by
  obtain ⟨a, a1, rfl⟩ := u h₁ (.inl rfl)
  have z : ∀ b, Lie.aux_sym_1028 D.L _ a b = 0 → Lie.aux_sym_1028 D₀.L _ (aux_sym_8905 P i a) (aux_sym_8905 P i b) = 0 := fun b q =>
    (h.aux_sym_1028 a b).symm.trans ((congrArg _ q).trans (map_zero _))
  refine ⟨a, a1, h.aux_lem_30719 t a1 f, fun b aux_sym_8407 aux_sym_6691 => aux_sym_8407 ▸ h.aux_sym_110 t (fun f v m => ?_) (Submodule.span_mono (fun c m => ?_) (w _ ⟨_, h.aux_sym_9551 b⟩ (z b aux_sym_6691)))⟩
  · rw [← mulVecLin_apply, ← Submodule.mem_comap]
    refine Submodule.span_le.2 ?_ m
    rintro _ ⟨X, c, s, s1, s2, aux_sym_7098, rfl⟩
    exact Submodule.subset_span ⟨_, aux_sym_3892.1 (mul_mem (h.aux_sym_1860 f) (aux_sym_3892.2 c)), s, s1, s2, aux_sym_7098, (mulVec_mulVec _ _ _).trans
      (congrArg (· *ᵥ s) (eq_of_matrix_lem_643 _ _).symm)⟩
  · obtain ⟨c, c1, rfl⟩ := u c (.inr m)
    have k : ∀ b, Lie.aux_sym_1028 D.L _ a b = 0 → Lie.aux_sym_1028 D.L _ c b = 0 := fun b q => by
      have := (t.ker _).1 ((h.aux_sym_1028 c b).trans ((v _ m).2 _ (z b q)))
      rwa [aux_eq_lem_14165 t.c, ← aux_eq_lem_12483 t.c, c1] at this
    exact ⟨c, Submodule.subset_span ⟨1, aux_sym_3892.1 (one_mem _), c, h.aux_lem_30719 t c1 (v _ m).1, LT.A.K.aux_eq_zero_lem_1820 (k a (aux_sym_6513 a)), k,
      ((congrArg (· *ᵥ c) aux_eq_lem_9661).trans (one_mulVec c)).symm⟩, rfl⟩
end aux_sym_7730
end aux_sym_6671.E7
