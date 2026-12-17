import Proofs.Matrix.MatrixFinrankSubmodule21

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.E7
open Matrix Complex aux_sym_6671.L aux_sym_6671.LT aux_sym_6671.aux_sym_2639 aux_sym_6671.E aux_sym_6671.E.AuxNs2752 aux_sym_6671.Top.U Module aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_2639.R
open aux_sym_10278 (aux_sym_9701)
open NormedSpace (exp)
section
variable {n : ℕ} {L : MatrixSumStruct n} {e A X : aux_sym_5046 n ℂ} {W C : Submodule ℂ (aux_sym_3583 n ℂ)}
theorem ne_zero_of_finrank_linear_map_lem_3 (a : ∀ v, A *ᵥ A *ᵥ A *ᵥ v = A *ᵥ v) (c : ∀ v, e *ᵥ A *ᵥ v = A *ᵥ e *ᵥ v) (k : ∀ v ∈ W, A *ᵥ v ∈ W)
    (p : ∀ v ∈ W, v - e *ᵥ v ∈ C) (q : ∀ b, ∃ v ∈ W, e *ᵥ v = e *ᵥ b) (d : finrank ℂ ↥(C ⊓ End.eigenspace A.mulVecLin 1) <
      finrank ℂ ↥(LinearMap.range e.mulVecLin ⊓ End.eigenspace A.mulVecLin 1)) : ∃ x ∈ W, e *ᵥ x = x ∧ x ≠ 0 := by
  have w : ∀ v, v ∈ End.eigenspace A.mulVecLin 1 ↔ A *ᵥ v = v := fun v => End.mem_eigenspace_iff.trans (by rw [one_smul, mulVecLin_apply])
  by_contra! z
  refine d.not_ge (((Submodule.finrank_mono (t := (W ⊓ End.eigenspace A.mulVecLin 1).map e.mulVecLin) ?_).trans
    (Submodule.finrank_map_le _ _)).trans (LinearMap.finrank_le_finrank_of_injective (f := (LinearMap.id - e.mulVecLin).restrict
      fun v u => ⟨p v u.1, (w _).2 (show A *ᵥ (v - e *ᵥ v) = v - e *ᵥ v by rw [mulVec_sub, ← c, (w v).1 u.2])⟩)
      ((injective_iff_map_eq_zero _).2 fun v u => Subtype.ext (z v.1 v.2.1 (sub_eq_zero.1 (congrArg Subtype.val u)).symm))))
  rintro _ ⟨⟨b, rfl⟩, u⟩
  obtain ⟨v, m, r⟩ := q b
  refine ⟨(2 : ℂ)⁻¹ • (A *ᵥ A *ᵥ v + A *ᵥ v), Submodule.smul_mem _ _ ⟨add_mem (k _ (k v m)) (k v m), (w _).2 (by
    rw [mulVec_add, a, add_comm])⟩, ?_⟩
  have := (w _).1 u
  rw [mulVecLin_apply] at this
  rw [mulVecLin_apply, mulVecLin_apply, mulVec_smul, mulVec_add, c, c, r, this, this, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero]
theorem aux_lem_15956 {B : aux_sym_5046 n ℝ} (h : X * B.map ofReal = B.map ofReal * X) : X * (exp B).map ofReal = (exp B).map ofReal * X := by
  have q : ∀ φ : ℂ →ₗ[ℝ] ℝ, (X * (exp B).map ofReal).map φ = ((exp B).map ofReal * X).map φ := fun φ =>
    (aux_sym_6485 φ X _).trans ((exp_eq_of_matrix_lem_4 ((aux_sym_6485 φ X B).symm.trans ((congrArg (·.map φ) h).trans (aux_eq_lem_4021 φ B X)))).trans (aux_eq_lem_4021 φ _ X).symm)
  exact Matrix.ext fun i j => Complex.ext (congrFun₂ (q reLm) i j) (congrFun₂ (q imLm) i j)
theorem aux_eq_lem_15351 {K : Type} [Field K] [CharZero K] (φ : K →ₗ[ℚ] ℚ) (a : aux_sym_3583 n K) (t : aux_sym_3583 n ℚ) :
    φ ∘ (ad L K (aux_sym_10744 K t) *ᵥ a) = ad L ℚ t *ᵥ (φ ∘ a) := by
  rw [aux_eq_lem_13835]
  exact aux_eq_lem_13155 φ _ a
theorem submodule_mem_of_ring_hom_lem {K K' : Type} [Field K] [CharZero K] [Field K'] [CharZero K'] (f : K →+* K') {U : aux_sym_5898 n} {a : aux_sym_3583 n K}
    (h : a ∈ Submodule.span K (aux_sym_10744 K '' (U : Set _))) : f ∘ a ∈ Submodule.span K' (aux_sym_10744 K' '' (U : Set _)) :=
  aux_sym_4674.2 fun ψ => aux_sym_4674.1 h (ψ ∘ₗ f.toRatAlgHom.toLinearMap)
theorem eq_zero_of_linear_map_lem_7 {K : Type} [Field K] [CharZero K] {M : aux_sym_5046 n ℚ} {w : aux_sym_3583 n K} (h : aux_sym_3042 K M *ᵥ w = 0) (φ : K →ₗ[ℚ] ℚ) : M *ᵥ (φ ∘ w) = 0 :=
  (aux_eq_lem_13155 φ M w).symm.trans ((congrArg (φ ∘ ·) h).trans (funext fun _ => φ.map_zero))
theorem complex_eq_lem_346 (a : aux_sym_3583 n ℚ) : aux_sym_5937 n a = aux_sym_10744 ℂ a := (aux_eq_lem_16066 a).trans (funext fun _ => ofReal_ratCast _)
end
variable {l : ℕ} [Fact l.Prime] {S : aux_sym_10109} {D D₁ : AuxStruct54} {k : AuxStruct297} {y : aux_sym_3583 D.n ℝ} {U : aux_sym_5898 D.n} {g : aux_sym_5046 D.n ℚ_[l]} {a : aux_sym_3583 D.n ℚ_[l]}
  {e : aux_sym_5046 D.n ℂ}
theorem submodule_mem_lem_42 (aux_sym_4428 : AuxNs2521.auxDef_11578 S) (h : y ∈ D.X) (m : g ∈ aux_sym_6952 l (S.C D) k y) {t} (v : t ∈ D.aux_decl_364 y) :
    g *ᵥ aux_sym_10744 ℚ_[l] t ∈ Submodule.span ℚ_[l] (aux_sym_10744 ℚ_[l] '' (D.aux_decl_364 y : Set _)) := by
  obtain ⟨A, A1, A2⟩ := aux_sym_4391 (D.aux_decl_364 y)
  obtain ⟨d, B, -, d0, q, -⟩ := aux_lt_lem_165 (1 - A) (1 - A)
  obtain ⟨u, ⟨σ, -, p⟩, c⟩ := m
  have e0 : ∀ z, aux_sym_7755 z ∈ D.aux_decl_364 y → ∀ j i, ((l ^ j : ℕ) : ℤ) ∣ ((B * u (l ^ j)) *ᵥ z - (0 : aux_sym_5046 D.n ℤ) *ᵥ z) i := fun z w j i => by
    obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := aux_sym_4428 D σ y u _ p (aux_lem_32166 h) _ (aux_sym_17 (l := l) j) z w
    have r : B *ᵥ b = 0 := aux_injective_lem_79 (by rw [aux_eq_lem_11509, q, smul_mulVec, sub_mulVec, one_mulVec, A2 _ aux_sym_8407, sub_self, smul_zero, aux_lem_11929])
    rw [zero_mulVec, ← r, ← mulVec_mulVec, ← mulVec_sub]
    generalize u (l ^ j) *ᵥ z - b = x at aux_sym_6691
    show _ ∣ ∑ i', B i i' * x i'
    exact Finset.dvd_sum fun i' _ => (aux_sym_6691 i').mul_left _
  have e1 : (aux_sym_10578 l B * g) *ᵥ aux_sym_9275 t = aux_sym_10578 l (0 : aux_sym_5046 D.n ℤ) *ᵥ aux_sym_9275 t :=
    aux_sym_7292.on ((aux_sym_7292.const B).mul (show aux_sym_7292 (fun j => u (l ^ j)) g from c)) (aux_sym_7292.const (l := l) (0 : aux_sym_5046 D.n ℤ)) e0 v
  have e2 : aux_sym_3042 ℚ_[l] ((d : ℚ) • (1 - A)) *ᵥ g *ᵥ aux_sym_10744 ℚ_[l] t = 0 := by
    rw [show aux_sym_10578 l (0 : aux_sym_5046 D.n ℤ) = 0 from Matrix.map_zero _ Int.cast_zero, zero_mulVec, ← mulVec_mulVec] at e1
    rw [← q, aux_eq_lem_2241]
    exact e1
  generalize g *ᵥ aux_sym_10744 ℚ_[l] t = w at e2
  refine aux_sym_4674.2 fun φ => ?_
  have aux_sym_7858 := eq_zero_of_linear_map_lem_7 e2 φ
  rw [smul_mulVec, sub_mulVec, one_mulVec] at aux_sym_7858
  rw [sub_eq_zero.1 ((smul_eq_zero.1 aux_sym_7858).resolve_left (Nat.cast_ne_zero.2 d0.ne'))]
  exact A1 _
theorem mem_of_ring_hom_complex_lem_13 (t1 : auxDef_10135) (aux_sym_4428 : AuxNs2521.auxDef_11578 S) (h : y ∈ D.X) (m : g ∈ aux_sym_6952 l (S.C D) k y) (s : aux_sym_5128 D.L g a) (κ : ℚ_[l] →+* ℂ) :
    κ ∘ a ∈ aux_sym_13 (aux_sym_6519 D (D.aux_decl_364 y) (D.aux_decl_364 y) ⊓ D.aux_sym_5619 (D.aux_sym_5619 (D.aux_decl_364 y))) := by
  have o : a ∈ aux_sym_9307 D.L (Submodule.span ℚ_[l] (aux_sym_10744 ℚ_[l] '' (D.aux_decl_364 y : Set _))) := aux_mem_lem_151 s fun v u => by
    rw [← mulVecLin_apply, ← Submodule.mem_comap]
    refine Submodule.span_le.2 ?_ u
    rintro _ ⟨t, v, rfl⟩
    exact submodule_mem_lem_42 aux_sym_4428 h m v
  refine aux_lem_3956.2 (aux_sym_4674.1 (submodule_mem_of_ring_hom_lem κ (aux_sym_4674.2 fun φ => Submodule.mem_inf.2
    ⟨aux_iff_lem_523.2 fun t v => ?_, aux_iff_lem_1823.2 fun t v => ?_⟩)))
  · rw [aux_eq_lem_10312, neg_mem_iff, ← aux_eq_lem_15351, aux_eq_lem_10312]
    exact aux_sym_4674.1 (neg_mem (E7.aux_iff_lem_1782.1 o _ (Submodule.subset_span ⟨t, v, rfl⟩))) φ
  · rw [← aux_eq_lem_15351, aux_eq_lem_10312, show ad D.L _ a *ᵥ aux_sym_10744 _ t = 0 from aux_eq_zero_lem_641 s (aux_eq_lem_15115 t1 m (fun t v =>
      aux_iff_lem_1689.1 (aux_sym_7515 v) y (aux_lem_32166 h).2.2) v), neg_zero]
    exact funext fun _ => φ.map_zero
omit [Fact l.Prime] in
theorem aux_lem_21228 (h : D.aux_sym_5787 U y) : ∀ a ∈ aux_sym_6519 D U U ⊓ D.aux_sym_5619 (D.aux_sym_5619 U), ∀ b ∈ aux_sym_6519 D U U ⊓ D.aux_sym_5619 (D.aux_sym_5619 U), ad D.L ℚ a *ᵥ b ∈ aux_sym_251 D (D.aux_sym_1508 U) :=
  fun a u b v => by
    obtain ⟨m, p, c, q, r⟩ := Submodule.mem_sup.1 (aux_le_lem_9195 h u.1)
    obtain ⟨m', p', c', q', rfl⟩ := Submodule.mem_sup.1 (aux_le_lem_9195 h v.1)
    rw [mulVec_add, aux_eq_lem_10312 a c', aux_iff_lem_1823.1 u.2 c' q', neg_zero, add_zero, ← r, aux_sym_5935, add_mulVec, aux_eq_lem_10312 c, aux_iff_lem_1823.1 q m' p', neg_zero,
      add_zero]
    exact aux_le_lem_5559 (Submodule.subset_span ⟨m, p, m', p', rfl⟩)
theorem mem_of_submodule_lem_23 (aux_sym_3795 : auxDef_306) {b : aux_sym_3583 D.n (auxDef_8242 l)} (H : ∀ A : aux_sym_5046 D.n ℚ, (∀ a, A *ᵥ a ∈ U) → ∀ z ≠ 0,
    aux_sym_1100 {X | ∃ g ∈ aux_sym_6952 l (S.C D) k y, X = g.map (aux_sym_1197 l) * aux_sym_3042 _ A} (aux_sym_255 (ad D.L _ b) z * aux_sym_3042 _ A)) {v} (m : v ∈ aux_sym_3262 l k y (S.C D))
    (m' : v ∈ Submodule.span (auxDef_8242 l) (aux_sym_10744 _ '' (aux_sym_251 D U : Set _))) : ad D.L _ b *ᵥ v ∈ aux_sym_3262 l k y (S.C D) := by
  obtain ⟨A, A1, A2⟩ := aux_sym_4391 U
  obtain ⟨f, q⟩ := (Submodule.span_le (p := aux_sym_3555 D.L (aux_sym_3042 (auxDef_8242 l) A))).2 (Set.image_subset_iff.2 fun t r => aux_lem_21184 (by
    rintro _ ⟨ω, w, a, u, rfl⟩
    rw [← A2 a u, ← aux_sym_2247, ← aux_sym_2247]
    exact aux_mem_lem_700 (aux_mem_lem_1184 (aux_sym_3892.2 w)) _) t r) m'
  refine mem_of_submodule_tendsto_lem (tendsto_nhds_of_norm_lem _ aux_sym_4070 tendsto_nhds_lem_34) fun j => sub_mem ?_ m
  rw [← q _ fun X c => aux_eq_lem_11522 (aux_sym_3892.1 c b).symm, ← Submodule.mem_comap]
  refine (H A A1 _ (aux_sym_4070 j).2).aux_sym_378 ?_
  rintro _ ⟨g, u, rfl⟩
  rw [Submodule.mem_comap, q _ (aux_iff_lem_389.1 (mem_of_ring_hom_lem_17 (aux_sym_1197 l) (aux_iff_lem_606.1 (aux_lem_11543 aux_sym_3795 u))))]
  exact aux_mem_lem_2358 (aux_mem_lem_165 aux_sym_3795 u) v m
theorem aux_sym_1139 (s : aux_sym_5784 D.L (aux_sym_13 (aux_sym_251 D U))) (h : aux_sym_6941 D.L (aux_sym_13 (aux_sym_251 D U)) e) {φ : aux_sym_3340 D₁ D} (aux_sym_2211 : Top.U.aux_sym_10518 D₁.L D.L φ)
    (aux_sym_5923 : LinearMap.range φ.mulVecLin = U) (κ : ℚ_[l] →+* ℂ) {P : aux_sym_3583 D₁.n ℚ_[l] → Prop} {M : Submodule ℂ (aux_sym_3583 D.n ℂ)}
    (H : ∀ V : aux_sym_6650 D₁.n ℚ_[l], (∀ ω ∈ aux_decl_138 D₁.L ℚ, ∀ a, P a → aux_sym_3042 _ ω *ᵥ a ∈ V) → ∀ b, b ∈ V)
    (p : ∀ a, P a → e *ᵥ aux_sym_3042 ℂ φ *ᵥ (κ ∘ a) ∈ M) (b) : e *ᵥ b ∈ M := by
  have f1 : ∀ x, aux_sym_3042 ℂ φ *ᵥ x ∈ aux_sym_13 (aux_sym_251 D U) := aux_sym_9875 (V := (aux_sym_13 (aux_sym_251 D U)).comap (aux_sym_3042 ℂ φ).mulVecLin) fun v => by
    rw [Submodule.mem_comap, mulVecLin_apply, aux_sym_2247, ← complex_eq_lem_346]; exact R.aux_lem_15541 (aux_le_lem_5559 (aux_sym_5923.le ⟨v, rfl⟩))
  have f2 : ∀ b, ∃ x, e *ᵥ aux_sym_3042 ℂ φ *ᵥ x = e *ᵥ b := fun b => by
    obtain ⟨a, u, r⟩ := h.aux_sym_1139 s b
    obtain ⟨x, rfl⟩ := (aux_lem_4604 (S := LinearMap.range (aux_sym_3042 ℂ φ).mulVecLin)).2 (fun a v => (aux_sym_5923.ge v).elim fun x q =>
      ⟨aux_sym_10744 ℂ x, (aux_sym_2247 φ x).trans ((congrArg _ q).trans (complex_eq_lem_346 a).symm)⟩) u
    exact ⟨x, r⟩
  have aux_sym_2616 : ∀ x z, aux_sym_1028 D.L (e *ᵥ aux_sym_3042 ℂ φ *ᵥ x) (e *ᵥ aux_sym_3042 ℂ φ *ᵥ z) = e *ᵥ aux_sym_3042 ℂ φ *ᵥ ad D₁.L ℂ x *ᵥ z := fun x z => by
    rw [(aux_sym_2211.aux_decl_221 ℂ).aux_sym_1028, h.hom s (s.sub _ (f1 x))]
  obtain ⟨x, r⟩ := f2 b
  refine r ▸ (eq_of_linear_map_lem_14 D₁.mem (V := M.comap (e.mulVecLin ∘ₗ (aux_sym_3042 ℂ φ).mulVecLin)) fun ε c i d x => ?_).ge (Submodule.mem_top (x := x))
  show e *ᵥ aux_sym_3042 ℂ φ *ᵥ ε *ᵥ x ∈ M
  by_cases z : e *ᵥ aux_sym_3042 ℂ φ *ᵥ ε *ᵥ x = 0
  · exact z ▸ zero_mem _
  have q : ∀ v, e *ᵥ aux_sym_3042 ℂ φ *ᵥ ε *ᵥ v = e *ᵥ aux_sym_3042 ℂ φ *ᵥ v := fun v => by
    rw [← sub_eq_zero, ← mulVec_sub, ← mulVec_sub]
    refine h.aux_eq_zero_lem_871 s (h.aux_sym_2758 _) fun b u => ?_
    obtain ⟨w, r⟩ := h.min (LinearMap.range (e.mulVecLin ∘ₗ (aux_sym_3042 ℂ φ).mulVecLin ∘ₗ ε.mulVecLin)) (fun a u b ⟨w, r⟩ v => by
      obtain ⟨x, q⟩ := f2 a
      rw [h.aux_sym_47 s (s.sub a u) v, ← q, ← r]
      exact ⟨_, ((aux_sym_2616 _ _).trans (congrArg (e *ᵥ aux_sym_3042 ℂ φ *ᵥ ·) (aux_eq_lem_14165 c x w).symm)).symm⟩) _ ⟨x, rfl⟩ (h.aux_sym_2758 _) z b
    rw [← u, ← r]
    refine (aux_sym_2616 _ _).trans ?_
    rw [mulVecLin_apply, aux_eq_lem_12483 c, mulVec_sub, mulVec_mulVec v, i, sub_self, mulVec_zero, mulVec_zero, mulVec_zero]
  letI := κ.toAlgebra
  refine aux_sym_9875 (V := M.comap (e.mulVecLin ∘ₗ (aux_sym_3042 ℂ φ).mulVecLin ∘ₗ ε.mulVecLin)) (fun v => eq_of_ring_hom_lem_31 κ v ▸ H (((M.comap (e.mulVecLin ∘ₗ
    (aux_sym_3042 ℂ φ).mulVecLin ∘ₗ ε.mulVecLin)).restrictScalars ℚ_[l]).comap ((Algebra.linearMap ℚ_[l] ℂ).compLeft _)) (fun ω w a u =>
      show e *ᵥ aux_sym_3042 ℂ φ *ᵥ ε *ᵥ (κ ∘ (aux_sym_3042 _ ω *ᵥ a)) ∈ M from ?_) _) x
  obtain ⟨t, r⟩ := eq_of_linear_map_lem_69 D₁.mem c i d (aux_mem_lem_1184 w)
  rw [aux_eq_lem_2050, eq_of_matrix_ring_hom_lem_15, mulVec_mulVec _ ε, r, smul_mulVec, mulVec_smul, mulVec_smul, q]
  exact M.smul_mem t (p a u)
end aux_sym_6671.E7
