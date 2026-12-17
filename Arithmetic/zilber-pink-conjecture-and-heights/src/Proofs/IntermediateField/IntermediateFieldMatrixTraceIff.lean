import Proofs.Matrix.MatrixTraceSubmodule24

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5183
open Matrix Finset
variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {ϖ u v m : aux_sym_8101 r} {s : Finset (aux_sym_8101 r)} {col I : Finset (Fin r)} {i : Fin r}

theorem aux_lem_25174 {π : ℤ} {p : s} : p ∈ aux_sym_10408 s I π ↔ Even (aux_sym_9748 I p.1 + π) := by simp [aux_sym_10408]
theorem aux_eq_lem_12271 (π : ℤ) : aux_sym_5955 (aux_sym_10408 s I π) = diagonal fun p : s => -(-1 : ℂ) ^ (aux_sym_9748 I p.1 + π) := congrArg _ (funext fun p => by
  simp only [aux_lem_25174]
  split_ifs with h
  exacts [by rw [h.neg_one_zpow], by rw [(Int.not_even_iff_odd.1 h).neg_one_zpow, neg_neg]])
theorem complex_eq_lem_466 (π : ℤ) : aux_sym_5955 (aux_sym_10408 s I π) * aux_sym_3073 A ϖ s col v = (-1 : ℂ) ^ aux_sym_9748 I v • (aux_sym_3073 A ϖ s col v * aux_sym_5955 (aux_sym_10408 s I π)) := by
  rw [aux_eq_lem_12271, ← Matrix.mul_smul, ← diagonal_smul]
  refine aux_decl_278 fun p q e => ?_
  rw [Pi.smul_apply, e, aux_eq_lem_4078, smul_eq_mul, mul_neg, ← zpow_add₀ (by norm_num)]
  exact congrArg _ (aux_decl_242 ⟨-aux_sym_9748 I v, by ring⟩)
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] (U : Finset ι)
theorem aux_eq_lem_6080 : aux_sym_5955 U * aux_sym_5955 U = 1 := by
  rw [aux_sym_5955, diagonal_mul_diagonal, ← diagonal_one]
  exact congrArg _ (funext fun p => by split_ifs <;> simp)
theorem aux_eq_lem_9476 : (aux_sym_5955 U)ᴴ = aux_sym_5955 U := by
  rw [aux_sym_5955, diagonal_conjTranspose]
  exact congrArg _ (funext fun p => by simp [apply_ite star])
theorem aux_iff_lem_1238 {C : aux_sym_9930 ι} (h : aux_decl_188 U * C = C * aux_decl_188 U) {p q : ι} (n : C p q ≠ 0) : p ∈ U ↔ q ∈ U := by
  have := congrFun₂ h p q
  simp only [aux_decl_188, diagonal_mul, mul_diagonal] at this
  grind
end
theorem aux_lem_10332 {C : aux_sym_9930 s} (a : ∀ v, aux_sym_9152 A I v → C * aux_sym_3073 A ϖ s col v = aux_sym_3073 A ϖ s col v * C)
    (b : ∀ i ∈ I, C * aux_sym_774 A ϖ s (Pi.single i 1) = aux_sym_774 A ϖ s (Pi.single i 1) * C) : aux_sym_1951 (aux_decl_370 A ϖ s col I) C := fun _ m =>
  sub_eq_zero.1 (mem_of_submodule_complex_lem_11 (W := ⊥) m (fun v h => sub_eq_zero.2 (a v h)) fun v h => sub_eq_zero.2 (b v h))
theorem aux_lem_10938 (π : ℤ) : aux_sym_1951 (aux_decl_370 A ϖ s col I) (aux_decl_188 (aux_sym_10408 s I π)) :=
  aux_lem_10332 (fun _ h => aux_decl_278 fun p q e => by simp only [aux_lem_25174, e, aux_eq_lem_4078, h.aux_sym_9748, add_zero]) fun _ _ => aux_sym_4684 _ _
theorem of_intermediate_field_complex_lem_16 (E : IntermediateField ℚ ℂ) : matrixDef_318 E (aux_sym_3073 A ϖ s col v) := fun p q => by
  rw [aux_sym_3073, of_apply]
  split_ifs
  exacts [zpow_mem (neg_mem (one_mem _)) _, zero_mem _]
theorem aux_eq_lem_12537 : (aux_sym_3073 A ϖ s col v)ᴴ = (aux_sym_3073 A ϖ s col v)ᵀ := Matrix.ext fun p q => by simp [aux_sym_3073, aux_sym_178, apply_ite star]
theorem prod_of_complex_lem_11 {η : Fin r → ℂ} (n : ∀ i, η i ≠ 0) : (diagonal fun p : s => ∏ i, η i ^ p.1 i) * (aux_sym_3073 A ϖ s col v)ᵀ =
    (∏ i, η i ^ v i) • ((aux_sym_3073 A ϖ s col v)ᵀ * diagonal fun p : s => ∏ i, η i ^ p.1 i) := by
  refine transpose_injective ?_
  rw [transpose_smul, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose, ← Matrix.smul_mul, ← diagonal_smul]
  exact (aux_decl_278 fun p q e => by simp [e, zpow_add₀ (n _), prod_mul_distrib, mul_comm]).symm
theorem aux_lem_23092 (μ : aux_sym_8101 r) : aux_sym_3073 A ϖ s col v * aux_sym_92 (fun p : s => p.1 ⬝ᵥ μ) - aux_sym_92 (fun p : s => p.1 ⬝ᵥ μ) * aux_sym_3073 A ϖ s col v =
    (v ⬝ᵥ μ) • aux_sym_3073 A ϖ s col v := by
  rw [← neg_sub, aux_sym_4726 (c := -(v ⬝ᵥ μ)) fun p q e => by simp [e]]
  simp [← Int.cast_smul_eq_zsmul ℂ]
theorem aux_lem_20471 {μ : aux_sym_8101 r} (a : |v ⬝ᵥ μ| ≤ 1) (b : v ⬝ᵥ μ ≠ 0) : aux_sym_8204 (fun p : s => p.1 ⬝ᵥ μ) (aux_sym_3073 A ϖ s col v) := fun p q n => by
  simp only [(ite_ne_right_iff.1 n).1, add_dotProduct, add_sub_cancel_left]
  rw [← sq_abs, le_antisymm a (Int.one_le_abs b), one_pow]
theorem aux_ne_zero_lem_1089 {μ : aux_sym_8101 r} {Z : aux_sym_9930 s} (m : Z ∈ aux_decl_370 A ϖ s col I) (h : aux_sym_8204 (fun p : s => p.1 ⬝ᵥ μ) Z) {p q : s} (n : Z p q ≠ 0) :
    (q.1 - p.1) ⬝ᵥ μ ≠ 0 ∧ q.1 - p.1 ≠ 0 ∧ aux_sym_9152 A I (q.1 - p.1) := by
  have a : (q.1 - p.1) ⬝ᵥ μ ≠ 0 := fun z => by simpa [← sub_dotProduct, z] using h p q n
  have b : q.1 - p.1 ≠ 0 := fun z => a (by rw [z, zero_dotProduct])
  exact ⟨a, b, ((rep m).1 p q n).resolve_left b⟩

namespace aux_sym_10804
variable (w : aux_sym_10804 A ϖ s col)
include w
theorem aux_eq_zero_lem_1647 {C : aux_sym_9930 s} (h : C * aux_sym_774 A ϖ s (Pi.single i 1) = aux_sym_774 A ϖ s (Pi.single i 1) * C) {p q : s} (n : C p q ≠ 0) :
    wt A ϖ p i = wt A ϖ q i ∧ (A *ᵥ (q.1 - p.1)) i = 0 := by
  have := aux_eq_lem_16405 h n
  exact ⟨by simpa using this, by simpa using (w.aux_sym_197 p q).symm.trans (sub_eq_zero.2 this)⟩
theorem aux_eq_lem_14059 {C : aux_sym_9930 s} (h : ∀ i, C * aux_sym_774 A ϖ s (Pi.single i 1) = aux_sym_774 A ϖ s (Pi.single i 1) * C) {p q : s} (n : C p q ≠ 0) : q = p :=
  Subtype.ext (sub_eq_zero.1 (w.aux_sym_11028 (I := univ) (by simp) fun i _ => (w.aux_eq_zero_lem_1647 (h i) n).2))
theorem aux_sym_4680 (c : auxDef_157 A I) {μ x : aux_sym_8101 r} (a : ∃ j ∈ I, μ j ≠ 0) (h : ∀ v, aux_sym_9152 A I v → v ⬝ᵥ μ ≠ 0 → v ⬝ᵥ x = 0) : ∀ j ∈ I, x j = 0 := by
  classical
  have aux_sym_8801 : ∀ i ∈ I, ∀ v, aux_sym_9152 A I v → aux_sym_9152 A I (v + Pi.single i (-(A *ᵥ v) i)) := fun i m v b => w.aux_lem_14189 m b.2 (by rw [b.1]; ring)
  have k := (c.2 {i ∈ I | ∃ v, aux_sym_9152 A I v ∧ v ⬝ᵥ μ ≠ 0 ∧ (A *ᵥ v) i ≠ 0} (filter_subset _ _) (a.imp fun j b => mem_filter.2
    ⟨b.1, _, w.aux_lem_3710 b.1, by simpa using b.2, by simp [w.two]⟩) fun i b j m z => by
      obtain ⟨b, v, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := mem_filter.1 b
      rw [← congrFun₂ w.sym i j, transpose_apply] at z
      refine mem_filter.2 ⟨m, ?_⟩
      by_cases e : μ i = 0
      · by_cases q : (A *ᵥ v) j = 0
        exacts [⟨_, aux_sym_8801 i b v aux_sym_8407, by simpa [e] using aux_sym_6691, by simp [mulVec_add, q, z, aux_sym_5404]⟩, ⟨v, aux_sym_8407, aux_sym_6691, q⟩]
      · exact ⟨_, w.aux_lem_3710 b, by simpa using e, by simpa using z⟩).ge
  intro j m
  obtain ⟨-, v, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := mem_filter.1 (k m)
  by_cases e : μ j = 0
  · simpa [h v aux_sym_8407 aux_sym_6691, aux_sym_5404] using h _ (aux_sym_8801 j m v aux_sym_8407) (by simpa [e] using aux_sym_6691)
  · simpa using h _ (w.aux_lem_3710 m) (by simpa using e)
theorem aux_lem_538 (c : auxDef_157 A I) {d : s → ℂ} (h : aux_sym_1951 (aux_decl_370 A ϖ s col I) (diagonal d)) (a : i ∈ I)
    (z : ∑ p : s, (if wt A ϖ p i = 1 then d p else 0) = 0) : ∀ X ∈ aux_decl_370 A ϖ s col I, (X * X * diagonal d).trace = 0 := by
  let W := aux_decl_370 A ϖ s col I ⊓ ⨅ Z ∈ aux_decl_370 A ϖ s col I, LinearMap.ker (traceLinearMap _ ℂ ℂ ∘ₗ LinearMap.mulRight ℂ (Z * diagonal d))
  have aux_sym_5687 : ∀ X, X ∈ W ↔ X ∈ aux_decl_370 A ϖ s col I ∧ ∀ Z ∈ aux_decl_370 A ϖ s col I, (X * (Z * diagonal d)).trace = 0 := by simp [W, mul_assoc]
  refine fun X m => mul_assoc X X _ ▸ ((aux_sym_5687 X).1 ((((w.aux_sym_10448 c).min W inf_le_left fun Y b X m => ?_).resolve_left
    fun e => w.aux_ne_zero_lem_262 i (transpose_eq_zero.1 (e.le ((aux_sym_5687 _).2 ⟨w.aux_mem_lem_2144 (w.aux_lem_3710 a), fun Z m => ?_⟩)))).ge m)).2 X m
  · refine (aux_sym_5687 _).2 ⟨w.aux_decl_27 Y b X m.1, fun Z k => ?_⟩
    have := ((aux_sym_5687 X).1 m).2 _ (w.aux_decl_27 Z k Y b)
    simp only [sub_mul, mul_sub, trace_sub, mul_assoc, trace_mul_comm Y, h Y b] at this ⊢
    exact this
  obtain ⟨t, e⟩ := (rep m).2.2 (Pi.single i 1) (by simp)
  have : ((aux_sym_3073 A ϖ s col (Pi.single i 1))ᵀ * (Z * diagonal d)).trace =
      ((aux_sym_3073 A ϖ s col (Pi.single i 1))ᵀ * (t • aux_sym_3073 A ϖ s col (Pi.single i 1) * diagonal d)).trace := by
    simp only [← e, trace, Matrix.diag, mul_apply (M := _ᵀ), mul_diagonal, transpose_apply, w.aux_eq_lem_2063, of_apply, sub_eq_iff_eq_add']
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by split_ifs <;> simp
  rw [this, Matrix.smul_mul, Matrix.mul_smul, ← h _ (aux_mem_lem_1690 (w.aux_lem_3710 a)), trace_smul, trace_mul_comm, mul_assoc,
    (w.aux_eq_zero_lem_1554 (w.aux_lem_3710 a)).1]
  simp [aux_decl_188, z, -univ_eq_attach]
end aux_sym_10804

theorem aux_sym_326 : aux_sym_3085 := by
  intro r A ϖ s col E η μ w hη aux_sym_2926
  have aux_sym_10576 := fun I i (a : i ∈ I) => aux_mem_lem_2361 (A := A) (ϖ := ϖ) (s := s) (col := col) (w.aux_lem_3710 a).2
  have aux_sym_5940 : ∀ i, (η i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (left_ne_zero_of_mul (hη i).2.ne')
  refine ⟨w.aux_sym_10448 w.con, fun C h => ⟨C ⟨0, w.z.1⟩ ⟨0, w.z.1⟩, ?_⟩, fun U C h => aux_lem_11769 fun p q n => by
    rw [w.aux_eq_lem_14059 (fun i => h _ (aux_sym_10576 _ i (mem_univ i)) (aux_sym_4684 _ _)) n], fun I I' β t i π => ⟨?_, fun o a X m => ?_⟩⟩
  · obtain ⟨d, rfl⟩ : ∃ d, C = diagonal d := ⟨_, (IsDiag.diagonal_diag fun p q n => by_contra fun z =>
      n (w.aux_eq_lem_14059 (fun i => h _ (aux_sym_10576 _ i (mem_univ i))) z).symm).symm⟩
    rw [smul_one_eq_diagonal, diagonal_apply_eq]
    refine congrArg _ (funext fun p => w.aux_sym_294 (P := fun m => ∀ a, d ⟨m, a⟩ = d ⟨0, w.z.1⟩) (fun _ => rfl) (fun m a i _ k b => ?_) _ p.2 _)
    have := congrFun₂ (h _ (aux_mem_lem_1690 (w.aux_lem_3710 (mem_univ i)))) ⟨m, a⟩ ⟨_, b⟩
    rw [diagonal_mul, mul_diagonal, w.aux_eq_lem_2063, if_pos rfl, mul_one, one_mul] at this
    exact this ▸ k a
  swap
  · have c : ∀ (P : aux_sym_8101 r → Prop) [DecidablePred P], (#{m ∈ s | P m} : ℂ) = ∑ p : s, if P p then 1 else 0 := fun P _ => by
      rw [sum_coe_sort s fun m => if P m then (1 : ℂ) else 0, sum_boole]
    generalize e : (#{m ∈ s | wt A ϖ m o = 1} : ℂ) = N
    generalize e' : (#{m ∈ s | Even (aux_sym_9748 (I' i) m + π) ∧ wt A ϖ m o = 1} : ℂ) = N'
    have k : diagonal (fun p => N * (if p ∈ aux_sym_10408 s (I' i) π then 1 else 0) - N') = N • aux_decl_188 (aux_sym_10408 s (I' i) π) - N' • 1 := by
      rw [aux_decl_188, ← diagonal_smul, smul_one_eq_diagonal, diagonal_sub]; rfl
    have := w.aux_lem_538 (d := fun p => N * (if p ∈ aux_sym_10408 s (I' i) π then 1 else 0) - N') (t.sub i).2
      (fun X m => by rw [k]; simp [sub_mul, mul_sub, aux_lem_10938 π X m]) a (by
      refine Eq.trans ?_ (sub_eq_zero.2 (mul_comm N N'))
      nth_rw 2 [← e']
      nth_rw 3 [← e]
      rw [c, c, mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun p _ => by simp only [aux_lem_25174]; grind) X m
    rw [k] at this
    simpa [mul_sub, sub_eq_zero, mul_comm] using this
  obtain ⟨le, cn⟩ := t.sub i
  obtain ⟨_, ⟨σ, rfl⟩, m0, nd⟩ := t.nd i
  have aux_sym_8294 : matrixDef_318 E (aux_sym_5955 (aux_sym_10408 s (I' i) π)) := fun p q => by
    rw [aux_sym_5955, diagonal_apply]
    split_ifs
    exacts [neg_mem (one_mem _), one_mem _, zero_mem _]
  have aux_sym_7125 : ∀ d, aux_sym_5955 (aux_sym_10408 s (I' i) π) * diagonal d * aux_sym_5955 (aux_sym_10408 s (I' i) π) = diagonal d := fun d => by
    rw [show aux_sym_5955 _ * diagonal d = _ from aux_sym_4684 _ _, mul_assoc]
    exact (congrArg _ (aux_eq_lem_6080 _)).trans (mul_one _)
  refine ⟨⟨⟨aux_eq_lem_6080 _, aux_sym_8294, aux_sym_8294, by rw [aux_eq_lem_9476, aux_sym_7125]⟩, fun _ => aux_sym_4684 _ _, fun X m => and_self_iff.2 (aux_le_lem_8213 (P := .comap
    (LinearMap.mulRight ℂ (aux_sym_5955 (aux_sym_10408 s (I' i) π)) ∘ₗ LinearMap.mulLeft ℂ (aux_sym_5955 (aux_sym_10408 s (I' i) π))) (aux_decl_370 A ϖ s col I)) (fun v a => ?_)
      (fun j a => (congrArg (· ∈ aux_decl_370 A ϖ s col I) (aux_sym_7125 _)).mpr (aux_sym_10576 _ j a)) m)⟩,
    ⟨w.aux_sym_10448 cn, aux_le_lem_8213 (fun v a => aux_mem_lem_1690 (a.mono le)) fun j a => aux_sym_10576 _ j (le a), aux_lem_10938 π⟩, fun τ X m pp c => aux_sym_5150 m fun p q n => ?_,
    ⟨σ, fun W lw h Z m => ?_⟩, ?_⟩
  · show aux_sym_5955 _ * aux_sym_3073 A ϖ s col v * aux_sym_5955 _ ∈ aux_decl_370 A ϖ s col I
    rw [complex_eq_lem_466, Matrix.smul_mul, mul_assoc, aux_eq_lem_6080, mul_one]
    exact Submodule.smul_mem _ _ (aux_mem_lem_1690 a)
  · obtain ⟨a1, a2, a3⟩ := aux_ne_zero_lem_1089 m pp n
    have := aux_iff_lem_1238 _ c n
    rw [aux_lem_25174, aux_lem_25174, ← sub_add_cancel q.1 p.1, aux_eq_lem_4078] at this
    exact ⟨a2, aux_mem_lem_1690 (t.aux_sym_5807 i _ _ ⟨τ, rfl⟩ a3 a1 (by grind))⟩
  · convert comp (𝒟 := (fun v (p : s) => v ⬝ᵥ wt A ϖ p.1) '' {v | aux_sym_9152 A (I' i) v ∧ v ⬝ᵥ μ σ ≠ 0}) (Set.forall_mem_image.2 fun v a => ?_) m
      (fun p q => -((q.1 - p.1) ⬝ᵥ μ σ : ℤ)) fun p q p' q' n n' k => ?_ using 1
    · ext p q
      simp [aux_sym_92]; ring
    · have b := aux_lem_20471 (A := A) (ϖ := ϖ) (s := s) (col := col) (aux_sym_2926 σ v (a.1.mono (subset_univ _))) a.2
      exact (congrArg (AuxStruct23 · W) (w.aux_eq_lem_10340 a.1)).mp ((h _ (aux_mem_lem_1690 a.1) b).aux_sym_1028 (h _ (w.aux_mem_lem_2144 a.1) fun p q n => by rw [← b q p n]; ring))
    · rw [nd _ _ ((rep (lw m)).1 p q n) ((rep (lw m)).1 p' q' n') fun j a => sub_eq_zero.1 (w.aux_sym_4680 cn m0 (x := A *ᵥ _ - A *ᵥ _)
        (fun v b c => by rw [dotProduct_sub, ← w.aux_sym_197, ← w.aux_sym_197]; exact sub_eq_zero.2 (k _ ⟨v, ⟨b, c⟩, rfl⟩)) j a)]
  let g := (I' i).orderEmbOfFin rfl
  have g1 : ∀ a, g a ∈ I' i := orderEmbOfFin_mem _ _
  have g2 : ∀ j ∈ I' i, ∃ a, g a = j := fun j a => (range_orderEmbOfFin _ rfl).ge a
  have re := fun a => w.aux_lem_3710 (g1 a)
  refine ⟨_, A.submatrix g g, fun a => aux_sym_3073 A ϖ s col (Pi.single (g a) 1), fun a => -(η (g a) : ℂ)⁻¹, fun τ a => μ τ (g a), cn.1,
    by rw [transpose_submatrix, w.sym], (PosDef.of_dotProduct_mulVec_pos w.sym w.pos).submatrix g.injective, fun S ⟨a, b⟩ c => ?_,
    ⟨σ, fun z => ?_⟩, fun a => ⟨w.two _, w.aux_ne_zero_lem_262 _, of_intermediate_field_complex_lem_16 E, ?_, fun τ => by rw [aux_lem_23092, single_dotProduct, one_mul], fun b =>
      ⟨fun n => ⟨w.neg _ _ (g.injective.ne n), ?_⟩, ?_⟩⟩, ⟨w.aux_decl_27, fun a => w.aux_sym_218.1.2 _ (g1 a)⟩,
    fun W h => w.aux_sym_218.2 ⟨h.1, fun j a => let ⟨b, e⟩ := g2 j a; e ▸ h.2 b⟩⟩
  · classical
    have := (cn.2 {j ∈ I' i | ∃ a ∈ S, g a = j} (filter_subset _ _) ⟨_, mem_filter.2 ⟨g1 a, a, b, rfl⟩⟩ fun j u k v z => by
      obtain ⟨-, a, b, rfl⟩ := mem_filter.1 u
      obtain ⟨d, rfl⟩ := g2 k v
      exact mem_filter.2 ⟨v, d, c a b d z, rfl⟩).ge
    exact Set.eq_univ_of_forall fun a => let ⟨_, _, u, e⟩ := mem_filter.1 (this (g1 a)); g.injective e ▸ u
  · obtain ⟨j, a, b⟩ := m0
    obtain ⟨d, rfl⟩ := g2 j a
    exact b (congrFun z d)
  · rw [aux_eq_lem_12537, prod_of_complex_lem_11 aux_sym_5940, smul_smul, prod_eq_single (g a) (fun j _ n => by simp [n]) (by simp)]
    simp [aux_sym_5940]
  · have := w.neg _ _ (g.injective.ne n)
    have e : Pi.single (g a) 1 ⬝ᵥ A *ᵥ -Pi.single (g b) 1 = -A (g a) (g b) := by simp [mulVec_neg]
    have k := w.aux_sym_1028 (re a) (re b).aux_sym_191 (by omega)
    rw [if_neg (by omega), zero_smul, sub_eq_zero] at k
    simp only [w.aux_sym_1042, Matrix.mul_smul, Matrix.smul_mul, k]
  · simp only [w.aux_eq_lem_10340 (re b), w.aux_sym_7695, w.aux_decl_190, Int.cast_smul_eq_zsmul]
    simp

end aux_sym_6671.aux_sym_5183
