import Proofs.Polynomial.PolyMatrixDet72
import Proofs.Submodule.TraceFinrankSubmodule3
import Proofs.Matrix.MatrixDetFinrankIff2
import Proofs.Matrix.MatrixDetSubmodule19

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4230.aux_sym_7172
open Matrix Finset aux_sym_6671.L Module
open scoped ComplexOrder

variable {n : ℕ} {L : MatrixSumStruct n}
theorem aux_sym_212 (z u : aux_sym_3583 n ℂ) : star (ad L ℂ z *ᵥ u) = ad L ℂ (star z) *ᵥ star u := funext fun i => by
  simp [ad, mulVec, dotProduct, Matrix.sum_apply]
theorem aux_eq_lem_8564 (y : aux_sym_3583 n ℝ) : star (aux_sym_135 y) = aux_sym_135 y := funext fun i => Complex.conj_ofReal (y i)
theorem aux_sym_5344 (y : aux_sym_3583 n ℂ) (w : aux_sym_3583 n ℂ) : aux_sym_2332 L y *ᵥ w = w + (2 : ℂ) • ad L ℂ y *ᵥ ad L ℂ y *ᵥ w := by
  rw [aux_sym_2332, add_mulVec, one_mulVec, smul_mulVec, sq, mulVec_mulVec]
theorem eq_of_complex_lem_423 (y : aux_sym_3583 n ℝ) (w : aux_sym_3583 n ℂ) : star (aux_sym_2332 L (aux_sym_135 y) *ᵥ w) = aux_sym_2332 L (aux_sym_135 y) *ᵥ star w := by
  rw [aux_sym_5344, aux_sym_5344, star_add, star_smul, aux_sym_212, aux_sym_212, aux_eq_lem_8564, star_ofNat]
variable (L) in
def aux_sym_10325 : aux_sym_3583 n ℂ →ₗ[ℂ] End ℂ (aux_sym_3583 n ℂ) := toLin'.toLinearMap ∘ₗ aux_sym_5248 L ℂ
theorem aux_sym_1028 (x v : aux_sym_3583 n ℂ) : aux_sym_10325 L x v = ad L ℂ x *ᵥ v := rfl
theorem aux_lem_4604 {U : aux_sym_5898 n} {W : Submodule ℂ (aux_sym_3583 n ℂ)} (h : ∀ x ∈ U, aux_sym_135 (aux_sym_8218 x) ∈ W) : aux_sym_13 U ≤ W :=
  Submodule.span_le.2 (Set.image_subset_iff.2 h)
theorem aux_sym_5619 {D : AuxStruct54} {U : aux_sym_5898 D.n} {c : aux_sym_3583 D.n ℂ} : aux_sym_2428 (aux_sym_10325 D.L) (aux_sym_13 U) c ↔ c ∈ aux_sym_13 (D.aux_sym_5619 U) := by
  refine ⟨fun h => aux_lem_3956.2 fun φ => aux_iff_lem_1823.2 fun x a => funext fun i => ?_, fun h => aux_lem_4604 (W := LinearMap.ker ((aux_sym_10325 D.L).flip c))
    fun x a => aux_lem_4604 (W := LinearMap.ker (aux_sym_10325 D.L (aux_sym_135 (aux_sym_8218 x)))) (fun z b => ?_) h⟩
  · have := congrArg φ (congrFun (h _ (Submodule.subset_span ⟨x, a, rfl⟩)) i)
    rw [aux_sym_1028, complex_eq_lem_106, aux_eq_lem_11692] at this
    simpa [aux_sym_4062, mulVec, dotProduct, ← Rat.smul_def] using this
  · rw [LinearMap.mem_ker, aux_sym_1028, complex_eq_lem_106, ← eq_of_matrix_lem_759, aux_eq_lem_7051, aux_iff_lem_1823.1 b x a]
    exact funext fun _ => by simp [aux_sym_135, aux_sym_8218]

theorem aux_sym_110 (o : auxDef_6686) {𝔥 : Set (aux_sym_5046 n ℂ)} {U : aux_sym_5898 n} {V : Submodule ℂ (aux_sym_3583 n ℂ)} (i : ∀ x ∈ 𝔥, ∃ a ∈ V, x = ad L ℂ a)
    (H : ∀ T P, AuxNs3239 L T P → (∀ x ∈ 𝔥, aux_sym_6440 P x) → AuxNs11 P U) (h : aux_sym_3583 n ℂ) (aux_sym_5862 : ⨆ t : ℝ, End.eigenspace (aux_sym_10325 L h) t = ⊤)
    (v : V ≤ aux_sym_9563 (aux_sym_10325 L h)) : ∀ a ∈ aux_sym_13 U, a ∈ aux_sym_9563 (aux_sym_10325 L h) ∧ (a ∈ aux_sym_9563 (aux_sym_10325 L (-h)) → aux_sym_10325 L h a = 0) := by
  obtain ⟨T, P, t, g, m, t0, e⟩ := o n L (ad L ℂ h) (fun x => (aux_eq_lem_5927 h x).symm) aux_sym_5862
  have aux_sym_10448 : ∀ a, ∑ k ∈ T, P k *ᵥ a = a := fun a => by rw [← sum_mulVec, g.sum, one_mulVec]
  have ev : ∀ k a, ad L ℂ h *ᵥ P k *ᵥ a = (t k : ℂ) • P k *ᵥ a := fun k a => by rw [mulVec_mulVec, e, smul_mulVec]
  have aux_sym_8204 : ∀ k a, P k *ᵥ ad L ℂ h *ᵥ a = (t k : ℂ) • P k *ᵥ a := fun k a => by
    rw [← aux_sym_10448 a, mulVec_sum, mulVec_sum, mulVec_sum, smul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [ev, mulVec_smul]
    by_cases q : k = l
    · rw [q]
    · rw [mulVec_mulVec, g.aux_sym_4253 k l q, zero_mulVec, smul_zero, smul_zero]
  have kl : ∀ k (s : ℝ) a, ad L ℂ h *ᵥ a = (s : ℂ) • a → (k ∈ T → t k ≠ s) → P k *ᵥ a = 0 := fun k s a q z => by
    by_cases c : k ∈ T
    · have := aux_sym_8204 k a
      rw [q, mulVec_smul, ← sub_eq_zero, ← sub_smul] at this
      exact (smul_eq_zero.1 this).resolve_left fun w => z c (Complex.ofReal_injective (sub_eq_zero.1 w)).symm
    · rw [g.off k c, zero_mulVec]
  have aux_sym_6568 : ∀ k < 0, aux_sym_9563 (aux_sym_10325 L h) ≤ LinearMap.ker (P k).mulVecLin := fun k aux_sym_5270 => Submodule.span_le.2 fun a ⟨s, s0, q⟩ =>
    kl k s a q fun c => ((m (Or.inr c) (Or.inl rfl) aux_sym_5270).trans_le (t0.trans_le s0)).ne
  have aux_sym_6886 : ∀ k > 0, aux_sym_9563 (aux_sym_10325 L (-h)) ≤ LinearMap.ker (P k).mulVecLin := fun k aux_sym_5270 => Submodule.span_le.2 fun a ⟨s, s0, q⟩ =>
    kl k (-s) a (by rw [Complex.ofReal_neg, neg_smul, ← q, aux_sym_1028, aux_eq_lem_14178, neg_mulVec, neg_neg])
      fun c => (((neg_nonpos.2 s0).trans t0.ge).trans_lt (m (Or.inl rfl) (Or.inr c) aux_sym_5270)).ne'
  have aux_sym_6979 := H T P g fun x hx k l kl => by
    obtain ⟨a, b, rfl⟩ := i x hx
    rw [← aux_sym_10448 a, sum_eq_of_finset_lem_161, mul_sum, sum_mul]
    refine sum_eq_zero fun j _ => ?_
    by_cases q : l = j + k
    · rw [show P j *ᵥ a = 0 from aux_sym_6568 j (by omega) (v b), aux_eq_zero_lem_1359, mul_zero, zero_mul]
    · exact g.aux_sym_1028 j k l a q
  intro a ha
  have z : ∀ k < 0, P k *ᵥ a = 0 := fun k aux_sym_5270 => aux_lem_4604 (W := LinearMap.ker (P k).mulVecLin) (fun x b =>
    (congrArg (P k *ᵥ ·) (funext fun i => Complex.ofReal_ratCast (x i))).trans (aux_sym_6979 x b k aux_sym_5270)) ha
  refine ⟨aux_sym_10448 a ▸ Submodule.sum_mem _ fun k c => ?_, fun w => ?_⟩
  · rcases lt_or_ge k 0 with q | q
    · rw [z k q]; exact zero_mem _
    · exact Submodule.subset_span ⟨t k, t0.ge.trans (m.monotoneOn (Or.inl rfl) (Or.inr c) q), ev k a⟩
  · rw [aux_sym_1028, ← aux_sym_10448 a, mulVec_sum]
    refine sum_eq_zero fun k _ => ?_
    rcases lt_trichotomy k 0 with q | rfl | q
    · rw [z k q, mulVec_zero]
    · rw [ev, t0, Complex.ofReal_zero, zero_smul]
    · rw [show P k *ᵥ a = 0 from aux_sym_6886 k q w, mulVec_zero]

theorem aux_lem_30531 : auxDef_8555 := fun o D y hy 𝔥 h1 h2 => by
  have h := aux_sym_10142 hy
  have i : ∀ x ∈ 𝔥, ∃ a ∈ Submodule.span ℂ {a | ad D.L ℂ a ∈ 𝔥}, x = ad D.L ℂ a := fun x m => by
    obtain ⟨a, rfl⟩ := eq_of_matrix_lem_467 h fun a => ((h1 x m).1 a).symm
    exact ⟨a, Submodule.subset_span m, rfl⟩
  have sp : ∀ (W : Submodule ℂ (aux_sym_3583 D.n ℂ)) w, (∀ x ∈ 𝔥, x *ᵥ w ∈ W) → ∀ a ∈ Submodule.span ℂ {a | ad D.L ℂ a ∈ 𝔥}, aux_sym_10325 D.L a w ∈ W :=
    fun W w k => Submodule.span_le (p := W.comap ((aux_sym_10325 D.L).flip w)) |>.2 fun a m => k _ m
  obtain ⟨Q, q, e⟩ : ∃ Q : aux_sym_5046 D.n ℂ, Q.PosDef ∧ Q = -(aux_sym_9261 D.L ℂ * aux_sym_2332 D.L (aux_sym_135 y)) := ⟨_, aux_sym_5219 h.2, by
    rw [aux_sym_2332, complex_eq_lem_278, complex_eq_lem_106]
    ext a b
    simp [sq, Matrix.mul_apply, Matrix.one_apply, apply_ite]⟩
  have ay : ∀ a ∈ aux_sym_13 (D.aux_decl_364 y), ad D.L ℂ (aux_sym_135 y) *ᵥ a ∈ aux_sym_13 (D.aux_decl_364 y) :=
    aux_lem_4604 (W := (aux_sym_13 (D.aux_decl_364 y)).comap (aux_sym_10325 D.L (aux_sym_135 y))) fun x b => by
      rw [Submodule.mem_comap, aux_sym_1028, complex_eq_lem_106, ← eq_of_matrix_lem_759]
      exact aux_lem_3956.2 fun φ => aux_lem_33201.1 ((aux_lem_4423 (aux_lem_32166 hy)).2.2 x b) (φ ∘ₗ Complex.ofRealAm.toLinearMap.restrictScalars ℚ)
  obtain ⟨σ, hσ⟩ : ∃ σ : aux_sym_3583 D.n ℂ →ₛₗ[starRingEnd ℂ] aux_sym_3583 D.n ℂ, ∀ a, σ a = -(aux_sym_2332 D.L (aux_sym_135 y) *ᵥ star a) :=
    ⟨⟨⟨fun a => -(aux_sym_2332 D.L (aux_sym_135 y) *ᵥ star a), fun a b => by rw [star_add, mulVec_add, neg_add]⟩, fun c a => by
      simp only [star_smul, mulVec_smul, smul_neg, starRingEnd_apply]⟩, fun _ => rfl⟩
  obtain ⟨A, B⟩ := aux_lem_19823 (σ := σ)
    { inner := fun u v => star u ⬝ᵥ Q *ᵥ v
      conj_inner_symm := fun u v => by
        rw [star_dotProduct v, starRingEnd_apply, star_star, star_mulVec, q.1.eq, ← dotProduct_mulVec]
      re_inner_nonneg := fun u => q.posSemidef.re_dotProduct_nonneg u
      add_left := fun u v w => by rw [star_add, add_dotProduct]
      smul_left := fun u v c => by rw [star_smul, smul_dotProduct]; rfl
      definite := fun u z => by_contra fun k => (q.dotProduct_mulVec_pos k).ne' z }
    ⟨aux_eq_lem_10312, fun a b => LinearMap.ext fun v => by
      simp only [aux_sym_1028, aux_eq_lem_5927, LinearMap.sub_apply, End.mul_apply, sub_mulVec, mulVec_mulVec], toLin'.injective.comp (aux_injective_lem_139 h), fun d k => by
        obtain ⟨δ, rfl⟩ := toLin'.surjective d
        obtain ⟨a, rfl⟩ := eq_of_matrix_lem_467 (δ := δ) h fun x => toLin'.injective (by rw [map_sub, toLin'_mul, toLin'_mul]; exact k x)
        exact ⟨a, rfl⟩, fun a m c k => sp ⊥ c (fun x b => (h1 x b).2 c (aux_sym_5619.1 k)) a m, aux_sym_110 o i h2⟩
    (fun a u v => by
      show star (ad D.L ℂ (σ a) *ᵥ u) ⬝ᵥ Q *ᵥ v = star u ⬝ᵥ Q *ᵥ ad D.L ℂ a *ᵥ v
      rw [aux_sym_212, hσ, star_neg, eq_of_complex_lem_423, star_star, e, aux_eq_lem_14178, neg_mulVec, neg_mulVec, neg_mulVec, neg_dotProduct_neg, ← mulVec_mulVec,
        ← mulVec_mulVec, aux_eq_lem_8861, (aux_lem_19859 (complex_eq_lem_155 h)).aux_sym_1028, dotProduct_neg])
    (aux_lem_4604 (W := (aux_sym_13 (D.aux_decl_364 y)).comap σ) fun x b => by
      have m : aux_sym_135 (aux_sym_8218 x) ∈ aux_sym_13 (D.aux_decl_364 y) := Submodule.subset_span ⟨x, b, rfl⟩
      rw [Submodule.mem_comap, hσ, aux_eq_lem_8564, aux_sym_5344]
      exact neg_mem (add_mem m (Submodule.smul_mem _ _ (ay _ (ay _ m)))))
  refine ⟨fun a k => aux_sym_5619.1 (A a (sp ⊥ a k)), fun W k => (B W fun a m w b => sp W w (fun x c => k x c w b) a m).imp fun W' c =>
    ⟨c.1, fun x m w b => ?_⟩⟩
  obtain ⟨a, d, rfl⟩ := i x m
  exact c.2 a d w b

end aux_sym_6671.aux_sym_4230.aux_sym_7172
