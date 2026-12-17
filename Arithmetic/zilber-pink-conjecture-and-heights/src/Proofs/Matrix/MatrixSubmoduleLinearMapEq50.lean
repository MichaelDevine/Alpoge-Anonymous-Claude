import Proofs.Matrix.MatrixSubmoduleRingHomIff
import Proofs.IntermediateField.IntermediateFieldMatrixSubmodule20

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929.AuxNs2157
open Matrix Finset aux_sym_6671.L aux_sym_6671.LT aux_sym_6671.aux_sym_2639.R AuxNs6250
open aux_sym_10278 (aux_sym_9701)
variable {n : ℕ} {L : MatrixSumStruct n} {T S : Submodule ℂ (aux_sym_3583 n ℂ)} (R : AuxNs2394 L T) {a y : aux_sym_3583 n ℂ} {e w M : aux_sym_5046 n ℂ}

theorem aux_sym_874 (j : Fin R.m) (y : aux_sym_3583 n ℂ) : ∃ t : ℂ, t • R.z j = R.π j *ᵥ y := Submodule.mem_span_singleton.1 ((R.dec y).2 j)
theorem aux_eq_lem_708 (h : a ∈ T) (j : Fin R.m) (y : aux_sym_3583 n ℂ) : R.π j *ᵥ aux_sym_1028 L a y = R.α j a • R.π j *ᵥ y := by
  rw [aux_sym_1028, sum_eq_lem_722 R h, mulVec_sum, sum_eq_single j (fun k _ d => ?_) (by simp)]
  · obtain ⟨t, e⟩ := aux_sym_874 R j y
    rw [← e, mulVec_smul, mulVec_smul, (R.aux_sym_3763 j).2.1]
  · obtain ⟨t, e⟩ := aux_sym_874 R k y
    rw [← e, mulVec_smul, mulVec_smul, (R.aux_sym_3763 k).2.2.1 j d.symm, smul_zero, smul_zero]
theorem aux_decl_67 (j : Fin R.m) : R.α j (ad L ℂ (R.z j) *ᵥ R.z (R.aux_sym_6568 j)) = 2 := ((R.co j).2.2 j).1.trans (by rw [(R.co j).2.1]; norm_num)
theorem aux_mem_lem_940 (h : ∀ j, R.π j *ᵥ y = 0) : y ∈ T := by simpa [h] using (R.dec y).1
include R in
theorem aux_sym_5924 (h : ∀ s ∈ T, aux_sym_1028 L s y = 0) : y ∈ T := aux_mem_lem_940 R fun j => by
  have := aux_eq_lem_708 R (R.co j).1 j y
  rw [h _ (R.co j).1, mulVec_zero, aux_decl_67] at this
  exact (smul_eq_zero.1 this.symm).resolve_left two_ne_zero
theorem aux_sym_10039 (j : Fin R.m) : R.z j ∉ T := fun m => (R.aux_sym_3763 j).1 ((R.aux_sym_3763 j).2.1.symm.trans ((R.aux_sym_3763 j).2.2.2 _ m))
theorem aux_sym_215 {i : Fin R.m} (h : ∀ s ∈ T, aux_sym_1028 L s y = R.α i s • y) : y = R.π i *ᵥ y := by
  have k : ∀ j, j ≠ i → R.π j *ᵥ y = 0 := fun j d => by_contra fun z => d (R.inj _ _ fun s m => smul_left_injective ℂ z
    ((aux_eq_lem_708 R m j y).symm.trans (by rw [h s m, mulVec_smul])))
  have := (h _ (R.co i).1).symm.trans (sum_eq_lem_722 R (R.co i).1 y)
  rw [sum_eq_single i (fun j _ d => by rw [k j d, smul_zero]) (by simp), aux_decl_67] at this
  exact smul_right_injective _ two_ne_zero this
theorem aux_decl_110 (i : M * M = M) (c : ∀ s ∈ T, ∀ x, M *ᵥ aux_sym_1028 L s x = aux_sym_1028 L s (M *ᵥ x)) (j : Fin R.m) :
    M *ᵥ R.z j = R.z j ∨ M *ᵥ R.z j = 0 := by
  obtain ⟨t, k⟩ := aux_sym_874 R j (M *ᵥ R.z j)
  rw [← aux_sym_215 R fun s m => by rw [← c s m, aux_sym_1028, ((R.aux_sym_7358 s m).2 j).1, mulVec_smul]] at k
  have := congrArg (M *ᵥ ·) k
  simp only [mulVec_smul, mulVec_mulVec, i] at this
  by_cases z : M *ᵥ R.z j = 0
  · exact Or.inr z
  · rw [smul_left_injective ℂ z (this.trans (one_smul _ _).symm), one_smul] at k
    exact Or.inl k.symm
include R in
theorem aux_lem_22432 (h : a ∈ T) (t : ⨆ i : ℤ, wt L a i = ⊤) : ∃ c, aux_sym_9732 L c a := by
  have k : ∀ j, ∃ k : ℤ, R.α j a = k := fun j => by_contra fun d => (R.aux_sym_3763 j).1 ((R.aux_sym_3763 j).2.1.symm.trans
    ((t.ge.trans (iSup_le fun i y m => (aux_sym_3203 R h m j).resolve_right fun e => d ⟨i, e⟩) :
      _ ≤ LinearMap.ker (R.π j).mulVecLin) trivial))
  choose k hk using k
  refine ⟨∑ j, (k j).natAbs, top_unique fun y _ => ?_⟩
  rw [← sub_add_cancel y (∑ j, R.π j *ᵥ y)]
  refine add_mem (Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (by constructor <;> omega) (aux_iff_lem_1556.2 (by
    rw [(R.aux_sym_7358 a h).1 _ (R.dec y).1, Int.cast_zero, zero_smul])))) (sum_mem fun j _ => Submodule.mem_iSup_of_mem (k j)
      (Submodule.mem_iSup_of_mem ?_ (aux_iff_lem_1556.2 ?_)))
  · have := single_le_sum (f := fun j => (k j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ j)
    constructor <;> omega
  · obtain ⟨t, e⟩ := aux_sym_874 R j y
    rw [← e, mulVec_smul, ((R.aux_sym_7358 a h).2 j).1, hk, smul_comm]
theorem of_complex_lem_577 (h : ad L ℂ a ^ 3 = ad L ℂ a) : aux_sym_9732 L 1 a := top_unique fun y _ => by
  have k : ad L ℂ a *ᵥ ad L ℂ a *ᵥ ad L ℂ a *ᵥ y = ad L ℂ a *ᵥ y := by rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', h]
  have m : ∀ (i : ℤ) x, |i| ≤ 1 → ad L ℂ a *ᵥ x = (i : ℂ) • x → x ∈ ⨆ i ∈ Set.Icc (-(1 : ℕ) : ℤ) (1 : ℕ), wt L a i := fun i x p q =>
    Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem (abs_le.1 p) (aux_iff_lem_1556.2 q))
  rw [show y = (y - ad L ℂ a *ᵥ ad L ℂ a *ᵥ y) + (2 : ℂ)⁻¹ • ((ad L ℂ a *ᵥ ad L ℂ a *ᵥ y + ad L ℂ a *ᵥ y) +
    (ad L ℂ a *ᵥ ad L ℂ a *ᵥ y - ad L ℂ a *ᵥ y)) by module]
  exact add_mem (m 0 _ (by simp) (by rw [mulVec_sub, k]; simp)) (Submodule.smul_mem _ _ (add_mem
    (m 1 _ (by simp) (by rw [mulVec_add, k, add_comm, Int.cast_one, one_smul]))
    (m (-1) _ (by simp) (by rw [mulVec_sub, k, Int.cast_neg, Int.cast_one, neg_one_smul, neg_sub]))))
theorem aux_sym_369 {k : GL (Fin n) ℂ} (g : k ∈ G L ℂ) (a b : aux_sym_3583 n ℂ) : aux_decl_12 L (k.1 *ᵥ a) b = aux_decl_12 L a (k⁻¹.1 *ᵥ b) := complex_iff_lem_41.1 (by
  rw [← aux_sym_10576.aux_sym_9261 (show aux_sym_10576 L k.1 from g.1.1) k.mul_inv, mul_assoc _ k.1, k.mul_inv, mul_one, aux_sym_10576.aux_sym_9261 (show aux_sym_10576 L k.1 from g.1.1) k.mul_inv]) a b
theorem eq_of_complex_lem_161 (s : aux_sym_5784 L S) (i : ∀ a, w *ᵥ w *ᵥ a = a) (o : ∀ a b, aux_decl_12 L (w *ᵥ a) b = aux_decl_12 L a (w *ᵥ b)) {f : aux_sym_3583 n ℂ →+ aux_sym_3583 n ℂ}
    {f' : aux_sym_3583 n ℂ → aux_sym_3583 n ℂ} (k : ∀ a b, aux_decl_12 L a (f' b) = 0 → aux_decl_12 L (f a) b = 0) (p : ∀ b, w *ᵥ b = b → w *ᵥ f b = f b)
    (p' : ∀ b, w *ᵥ b = b → w *ᵥ f' b = f' b) (a : aux_sym_3583 n ℂ) : w *ᵥ f a = f (w *ᵥ a) := by
  have q : ∀ b, w *ᵥ (b + w *ᵥ b) = b + w *ᵥ b := fun b => by rw [mulVec_add, i, add_comm]
  have h1 := p _ (q a)
  have h2 : f (a - w *ᵥ a) + w *ᵥ f (a - w *ᵥ a) = 0 := s.aux_sym_115 fun b => by
    have := k (a - w *ᵥ a) (b + w *ᵥ b) ((sub_dotProduct _ _ _).trans (sub_eq_zero.2 ((o a _).trans (by rw [p' _ (q b)])).symm))
    rwa [aux_decl_12, add_dotProduct, show (w *ᵥ _) ⬝ᵥ _ = _ from o _ b, ← dotProduct_add, ← mulVec_add]
  rw [map_add, mulVec_add] at h1
  rw [map_sub, mulVec_sub] at h2
  linear_combination (norm := module) (2 : ℂ)⁻¹ • (h1 + h2)
theorem aux_decl_445 (h : aux_sym_6941 L S e) (s : aux_sym_5784 L S) {k : GL (Fin n) ℂ} (g : k ∈ G L ℂ) (a0 : a ≠ 0) (a1 : e *ᵥ a = a) (f : k.1 *ᵥ a = a)
    (m : ∀ x b, e *ᵥ b = b → e *ᵥ aux_sym_1028 L (k.1 *ᵥ e *ᵥ x) b = aux_sym_1028 L (k.1 *ᵥ e *ᵥ x) b) (b : aux_sym_3583 n ℂ) :
    e *ᵥ k.1 *ᵥ e *ᵥ b = k.1 *ᵥ e *ᵥ b :=
  h.min (LinearMap.eqLocus (e.mulVecLin ∘ₗ k.1.mulVecLin) k.1.mulVecLin) (fun x u b v r => by
    change e *ᵥ k.1 *ᵥ _ = k.1 *ᵥ _
    rw [h.aux_sym_47 s (s.sub x u) r, aux_sym_1028, aux_sym_10576.aux_sym_1028 (show aux_sym_10576 L k.1 from g.1.1)]
    exact m x _ v) a (by change e *ᵥ k.1 *ᵥ a = k.1 *ᵥ a; rw [f, a1]) a1 a0 b
theorem eq_zero_of_matrix_lem_35 {m m' : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {B : Matrix (Fin m') (Fin n) ℚ} (h : ∀ b, A *ᵥ b = 0 → B *ᵥ b = 0)
    (k : aux_sym_9701 A *ᵥ y = 0) : aux_sym_9701 B *ᵥ y = 0 :=
  aux_lem_7480 (W := LinearMap.ker A.mulVecLin) (V := ⊥) (fun b m => (eq_of_matrix_lem_336 B b).trans (by rw [h b m, map_zero])) y
    (aux_lem_3956.2 fun φ => funext fun i => by
      simpa [aux_sym_9701, mulVec, dotProduct, map_sum, ← Rat.smul_def] using congrArg φ (congrFun k i))
theorem submodule_complex_mem_lem_8 {D : AuxStruct54} {ω : aux_sym_5046 D.n ℂ} (h : ω ∈ aux_sym_5619 D.L ℂ) : ω ∈ Submodule.span ℂ (aux_sym_9701 '' W.auxDef_2239 D) := by
  classical
  let B := Module.Basis.ofVectorSpace ℚ ℂ
  rw [show ω = ∑ b ∈ univ.biUnion fun p : _ × _ => (B.repr (ω p.1 p.2)).support, B b • aux_sym_9701 (ω.map (B.coord b)) from ext fun i j => by
    rw [← B.linearCombination_repr (ω i j), Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
      (subset_biUnion_of_mem (fun p : _ × _ => (B.repr (ω p.1 p.2)).support) (mem_univ (i, j))) _ (by simp), Matrix.sum_apply]
    exact sum_congr rfl fun b _ => (Rat.smul_def _ _).trans (mul_comm _ _)]
  refine sum_mem fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, fun x => ext fun i j => ?_, rfl⟩)
  have := congrArg (B.coord b) (congrFun₂ (h (aux_sym_5937 _ x)) i j)
  simp only [aux_sym_10566, mul_apply, map_apply, map_sum, ← Algebra.smul_def, mul_comm (ω _ _), map_smul, smul_eq_mul] at this
  simpa only [mul_apply, map_apply, mul_comm (B.coord b _)] using this

end aux_sym_6671.aux_sym_6929.AuxNs2157
