import Proofs.Matrix.MatrixFinrankSubmodule45

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_2902
open Matrix Module aux_sym_6671.L
variable {D : AuxStruct54} {U U' V W : aux_sym_5898 D.n} {u u' : ℕ → aux_sym_5046 D.n ℤ}

theorem aux_mem_lem_1054 (h : ∀ x ∈ U, ∀ x' ∈ V, ad D.L ℚ x *ᵥ x' ∈ W) {y z : aux_sym_3583 D.n aux_sym_7833} (a : y ∈ aux_sym_10903 U) (b : z ∈ aux_sym_10903 V) :
    ad D.L aux_sym_7833 y *ᵥ z ∈ aux_sym_10903 W := by
  rw [aux_eq_lem_10312]
  refine neg_mem (aux_sym_351 (fun x c => ?_) y a)
  rw [aux_eq_lem_10312, aux_eq_lem_7134]
  exact neg_mem (aux_mem_lem_322 (h x c) b)
theorem aux_iff_lem_1835 {y : aux_sym_3583 D.n aux_sym_7833} : y ∈ aux_sym_10903 (D.aux_sym_5619 U) ↔ ∀ x ∈ aux_sym_10903 U, ad D.L aux_sym_7833 x *ᵥ y = 0 :=
  ⟨fun h _ a => aux_eq_zero_lem_2039 (aux_mem_lem_1054 (fun x b _ c => aux_iff_lem_1823.1 c x b) a h),
    fun h φ => aux_iff_lem_1823.2 fun x a => eq_zero_of_linear_map_lem_2 (by rw [← aux_eq_lem_7134]; exact h _ (aux_iff_lem_1497.2 a)) φ⟩
def aux_sym_1099 (D : AuxStruct54) (U : aux_sym_5898 D.n) : aux_sym_5898 D.n :=
  ⨅ x ∈ U, LinearMap.ker (replicateRow (Fin 1) (aux_sym_9261 D.L ℚ *ᵥ x)).mulVecLin
theorem aux_iff_lem_1116 {z : aux_sym_3583 D.n ℚ} : z ∈ aux_sym_1099 D U ↔ ∀ x ∈ U, aux_decl_12 D z x = 0 := by
  simp only [aux_sym_1099, Submodule.mem_iInf, LinearMap.mem_ker, aux_decl_12, dotProduct_comm z]
  exact forall₂_congr fun _ _ => ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
theorem eq_of_linear_map_lem_19 (φ : aux_sym_7833 →ₗ[ℚ] ℚ) (y : aux_sym_3583 D.n aux_sym_7833) (x : aux_sym_3583 D.n ℚ) : φ (aux_decl_12 D y (aux_sym_4055 x)) = aux_decl_12 D (φ ∘ y) x := by
  rw [aux_decl_12, aux_decl_12, aux_eq_lem_9349, aux_sym_587, dotProduct_comm, dotProduct_comm (φ ∘ y)]
  exact congrFun (eq_of_linear_map_lem_49 φ (replicateRow (Fin 1) (aux_sym_9261 D.L ℚ *ᵥ x)) y) 0
theorem aux_iff_lem_1113 {y : aux_sym_3583 D.n aux_sym_7833} : y ∈ aux_sym_10903 (aux_sym_1099 D U) ↔ ∀ x ∈ aux_sym_10903 U, aux_decl_12 D y x = 0 := by
  refine ⟨fun h x a => ?_, fun h φ => aux_iff_lem_1116.2 fun x a => by rw [← eq_of_linear_map_lem_19, h _ (aux_iff_lem_1497.2 a), map_zero]⟩
  have := aux_sym_351 (g := replicateRow (Fin 1) y * aux_sym_9261 D.L aux_sym_7833) (W := ⊥) (fun z b => by
    rw [← mulVec_mulVec]
    exact funext fun _ => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ =>
      (eq_of_linear_map_lem_19 φ y z).trans (aux_iff_lem_1116.1 (h φ) z b)) x a
  rw [← mulVec_mulVec] at this
  exact congrFun this 0
theorem aux_iff_lem_1277 {N : ℕ} {v : aux_sym_5046 D.n ℤ} :
    D.AuxNs244 U N v ↔ 0 < N ∧ ∀ x, aux_sym_3395 v *ᵥ x ∈ U ∧ ((N : ℚ) • (1 : aux_sym_5046 D.n ℚ) - aux_sym_3395 v) *ᵥ x ∈ aux_sym_1099 D U := by
  have e : ∀ a, ((N : ℚ) • (1 : aux_sym_5046 D.n ℚ) - aux_sym_3395 v) *ᵥ aux_sym_7755 a = (N : ℚ) • aux_sym_7755 a - aux_sym_7755 (v *ᵥ a) := fun a => by
    rw [sub_mulVec, smul_mulVec, one_mulVec, aux_eq_lem_11509]
  refine and_congr_right fun _ => ⟨fun h x => aux_sym_3266 (U := ⊤) (W := U.comap (aux_sym_3395 v).mulVecLin ⊓
    (aux_sym_1099 D U).comap ((N : ℚ) • (1 : aux_sym_5046 D.n ℚ) - aux_sym_3395 v).mulVecLin) (fun a _ => ⟨?_, ?_⟩) trivial, fun h a => ⟨?_, ?_⟩⟩
  · exact (congrArg (· ∈ U) (aux_eq_lem_11509 v a)).mp (h a).1
  · exact (congrArg (· ∈ aux_sym_1099 D U) (e a)).mpr (aux_iff_lem_1116.2 (h a).2)
  · exact (congrArg (· ∈ U) (aux_eq_lem_11509 v a)).mpr (h _).1
  · exact aux_iff_lem_1116.1 (e a ▸ (h _).2)
theorem aux_exists_lem_143 {N : ℕ} (h : D.AuxNs313 U N) : ∃ v, D.AuxNs244 U N v := by
  choose b p q using fun j => h.2 (Pi.single j 1)
  refine ⟨of fun i j => b j i, aux_iff_lem_1277.2 ⟨h.1, fun x => ?_⟩⟩
  rw [pi_eq_sum_univ' x, mulVec_sum, mulVec_sum]
  refine ⟨sum_mem fun j _ => ?_, sum_mem fun j _ => ?_⟩ <;> rw [mulVec_smul] <;> refine Submodule.smul_mem _ _ ?_
  · rw [mulVec_single_one]; exact p j
  · refine (congrArg (· ∈ aux_sym_1099 D U) (funext fun i => ?_)).mp (aux_iff_lem_1116.2 (q j))
    by_cases e : i = j <;> simp [aux_sym_7755, e]
theorem aux_le_lem_10687 {N : ℕ} {v : aux_sym_5046 D.n ℤ} (h : D.AuxNs244 U N v) : U ⊓ aux_sym_1099 D U ≤ ⊥ := fun z ⟨a, b⟩ =>
  eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_7 D.mem) (funext fun i => by
    have e := aux_iff_lem_1116.1 ((aux_iff_lem_1277.1 h).2 (Pi.single i 1)).2 z a
    have e' := aux_iff_lem_1116.1 b _ ((aux_iff_lem_1277.1 h).2 (Pi.single i 1)).1
    rw [aux_decl_12, aux_eq_lem_3627] at e'
    rw [aux_decl_12, sub_mulVec, sub_dotProduct, e', sub_zero, smul_mulVec, one_mulVec, smul_dotProduct, single_dotProduct, one_mul] at e
    exact (mul_eq_zero.1 e).resolve_left (Nat.cast_ne_zero.2 h.1.ne'))

theorem k : K := fun D u u' w U U' h => by
  have g := (aux_iff_lem_713 w.c).1 h
  refine ⟨aux_lem_550 w.i g, fun V V' h' => ?_, aux_lem_5489 w.c fun x a => ?_, (aux_iff_lem_713 w.symm.c).2 fun y a => aux_iff_lem_1835.2 fun x b => ?_,
    fun r => ?_⟩
  · have g' := (aux_iff_lem_713 w.c).1 h'
    refine ⟨(aux_iff_lem_713 w.c).2 fun y a => aux_mem_lem_2256 (g y (aux_le_lem_7405 inf_le_left a)) (g' y (aux_le_lem_7405 inf_le_right a)),
      aux_lem_5489 w.c fun x a => ?_⟩
    obtain ⟨b, p, c, q, rfl⟩ := Submodule.mem_sup.1 a
    rw [map_add, mulVec_add]
    exact add_mem (aux_le_lem_7405 le_sup_left (g _ (aux_iff_lem_1497.2 p))) (aux_le_lem_7405 le_sup_right (g' _ (aux_iff_lem_1497.2 q)))
  · refine (Submodule.span_le (p := (((aux_sym_10903 (D.aux_sym_1508 U')).comap (aux_sym_41 u).mulVecLin).restrictScalars ℚ).comap aux_sym_4055)).2 ?_ a
    rintro _ ⟨b, p, c, q, rfl⟩
    show aux_sym_41 u *ᵥ aux_sym_4055 _ ∈ aux_sym_10903 _
    rw [← aux_sym_587, ← aux_eq_lem_7134, w.h.aux_sym_1028]
    refine aux_mem_lem_1054 (fun x a x' b => ?_) (g _ (aux_iff_lem_1497.2 p)) (g _ (aux_iff_lem_1497.2 q))
    exact Submodule.subset_span ⟨x, a, x', b, rfl⟩
  · rw [← w.symm.aux_sym_1850 x, ← w.symm.h.aux_sym_1028, aux_iff_lem_1835.1 a _ (g x b), mulVec_zero]
  have g' := (aux_decl_16 w.i g r).1
  refine ⟨(aux_iff_lem_713 w.symm.c).2 g', fun N v N' p d => ?_⟩
  obtain ⟨t, q⟩ := aux_exists_lem_143 d
  obtain ⟨aux_sym_1137, p⟩ := aux_iff_lem_1277.1 p
  obtain ⟨h_step_44937, q'⟩ := aux_iff_lem_1277.1 q
  have z : (N' : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h_step_44937.ne'
  have s : ∀ x, ((N / N' : ℚ) • aux_sym_3395 t) *ᵥ x ∈ U' ∧ ((N : ℚ) • (1 : aux_sym_5046 D.n ℚ) - (N / N' : ℚ) • aux_sym_3395 t) *ᵥ x ∈ aux_sym_1099 D U' := fun x => by
    rw [show (N : ℚ) • (1 : aux_sym_5046 D.n ℚ) = (N / N' : ℚ) • (N' : ℚ) • 1 by rw [smul_smul, div_mul_cancel₀ _ z], ← smul_sub,
      smul_mulVec, smul_mulVec]
    exact ⟨U'.smul_mem _ (q' x).1, Submodule.smul_mem _ _ (q' x).2⟩
  have e : aux_sym_41 (fun M => u M * v * u' M) = aux_sym_7848 ((N / N' : ℚ) • aux_sym_3395 t) := mulVec_injective (funext fun y => by
    rw [aux_eq_lem_308, aux_eq_lem_308, aux_lem_10617, ← mulVec_mulVec, ← mulVec_mulVec, ← sub_eq_zero]
    refine aux_eq_zero_lem_2039 (aux_le_lem_7405 (aux_le_lem_10687 q) (aux_mem_lem_2256 (sub_mem (g _ (aux_mem_lem_322 (fun x _ => (p x).1) (aux_mem_lem_1206 _)))
      (aux_mem_lem_322 (fun x _ => (s x).1) (aux_mem_lem_1206 _))) ?_))
    have a := sub_mem (aux_mem_lem_322 (fun x _ => (s x).2) (aux_mem_lem_1206 y)) (aux_iff_lem_1113.2 fun x b => (congrArg _ (w.aux_sym_1850 x).symm).trans
      ((w.k _ _).trans (aux_iff_lem_1113.1 (aux_mem_lem_322 (fun x _ => (p x).2) (aux_mem_lem_1206 (aux_sym_41 u' *ᵥ y))) _ (g' x b))))
    rwa [map_sub, map_sub, map_smul, aux_eq_lem_885, sub_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, one_mulVec,
      mulVec_sub, mulVec_smul, w.aux_sym_1850, sub_sub_sub_cancel_left] at a)
  obtain ⟨v', ev⟩ := aux_eq_lem_8362 ((w.c.mul (.const v)).mul w.symm.c) e
  refine ⟨v', aux_iff_lem_1277.2 ⟨aux_sym_1137, ev ▸ s⟩, (aux_iff_lem_1443 w.c w.c).2 ?_⟩
  rw [← ev, ← e, aux_eq_lem_308, aux_eq_lem_308, aux_lem_10617, mul_assoc, w.symm.i, mul_one]

end aux_sym_6671.aux_sym_2902
