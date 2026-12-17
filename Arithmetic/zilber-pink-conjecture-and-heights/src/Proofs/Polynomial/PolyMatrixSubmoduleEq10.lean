import Proofs.Matrix.MatrixSubmoduleLinearMapMem3

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_2902
open Matrix Module aux_sym_6671.L

theorem alg_hom_eq_lem_130 (D : AuxStruct54) (a b : aux_sym_3583 D.n ℚ) : aux_decl_12 D (aux_sym_4055 a) (aux_sym_4055 b) = algebraMap ℚ aux_sym_7833 (aux_decl_12 D a b) := by
  rw [aux_decl_12, aux_decl_12, aux_eq_lem_9349, aux_sym_587]; exact ((algebraMap ℚ aux_sym_7833).map_dotProduct _ _).symm
theorem eq_of_linear_map_lem_64 (D : AuxStruct54) (φ : aux_sym_7833 →ₗ[ℚ] ℚ) (y : aux_sym_3583 D.n aux_sym_7833) : ad D.L ℚ (φ ∘ y) = (ad D.L aux_sym_7833 y).map φ := by
  ext i j
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, map_sum, smul_eq_mul, mul_comm _ (Int.cast _), ← zsmul_eq_mul,
    map_zsmul, Function.comp]
theorem aux_eq_lem_5211 {m n : ℕ} {g : aux_sym_9930 m n aux_sym_7833} (h : ∀ x, ∃ b, g *ᵥ aux_sym_4055 x = aux_sym_4055 b) : ∃ β, g = aux_sym_7848 β := by
  choose b e using fun j => h (aux_sym_7755 (Pi.single j 1))
  simp only [aux_eq_lem_8346, mulVec_single_one] at e
  exact ⟨of fun i j => b j i, Matrix.ext fun i j => congrFun (e j) i⟩

theorem aux_sym_3262 : aux_sym_7836 := fun D u u' w => by
  simp only [aux_iff_lem_1864 w.c, aux_iff_lem_1864 w.symm.c, aux_iff_lem_888 w.c w.c]
  refine ⟨fun a a' h => ⟨by rw [← h, w.symm.aux_sym_1850], fun c => by rw [map_smul, map_smul, mulVec_smul, h], fun b b' h' =>
    ⟨by rw [map_add, map_add, mulVec_add, h, h'], by rw [← aux_sym_587, ← aux_sym_587, ← aux_eq_lem_7134, ← aux_eq_lem_7134, w.h.aux_sym_1028, h, h'],
      (algebraMap ℚ aux_sym_7833).injective (by rw [← alg_hom_eq_lem_130, ← alg_hom_eq_lem_130, ← h, ← h', w.k]), fun e => aux_lem_30062 (by rw [← h, ← h', e])⟩,
    fun U U' c p => aux_iff_lem_1497.1 (h ▸ (aux_iff_lem_713 w.c).1 c _ (aux_iff_lem_1497.2 p)), by rw [← aux_eq_lem_7134, ← aux_eq_lem_7134, w.h, h], fun A e => ?_⟩,
    fun U U' h => aux_lem_5489 w.c fun x p => ?_, fun a B h => ?_, fun α β Q h => ?_⟩
  · subst e
    obtain ⟨B, rfl⟩ := aux_eq_lem_284 w.c h
    exact ⟨B, rfl, (aux_iff_lem_1245 w.c).2 h⟩
  · obtain ⟨b, q, e⟩ := h x p
    exact e ▸ aux_iff_lem_1497.2 q
  · obtain ⟨φ, p⟩ := aux_sym_8751
    have e : ad D.L aux_sym_7833 (aux_sym_41 u *ᵥ aux_sym_4055 a) = aux_sym_7848 B := by rw [w.h.aux_eq_lem_13733 w.i, aux_eq_lem_7134, h, mul_assoc, w.i, mul_one]
    have e' : B = ad D.L ℚ (φ ∘ (aux_sym_41 u *ᵥ aux_sym_4055 a)) := by rw [eq_of_linear_map_lem_64, e]; exact Matrix.ext fun i j => (p _).symm
    exact ⟨_, aux_decl_321 fun ψ => aux_injective_lem_139 D.mem (by rw [eq_of_linear_map_lem_64, eq_of_linear_map_lem_64 D ψ, aux_eq_lem_7134, ← e', e]), e'⟩
  · induction Q using Polynomial.induction_on with
    | C c => simp only [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, map_smul, aux_eq_lem_885, mul_smul_comm, smul_mul_assoc,
        mul_one, one_mul]
    | add p q a b => simp only [map_add, mul_add, add_mul, a, b]
    | monomial j c a =>
      rw [pow_succ, ← mul_assoc, map_mul, map_mul (Polynomial.aeval β), Polynomial.aeval_X, Polynomial.aeval_X, aux_eq_lem_11842, aux_eq_lem_11842,
        ← mul_assoc, a, mul_assoc, h, mul_assoc]

theorem aux_sym_1390 : auxDef_13884 := fun D D' u u' v v' α w w' => by
  simp only [aux_iff_lem_1864 w.c, aux_iff_lem_1864 w'.c, aux_iff_lem_888 w.c w'.c, aux_iff_lem_1450 w.c w'.c, aux_iff_lem_713 w.c, aux_iff_lem_713 w.symm.c]
  have t : ∀ U U' (β : aux_sym_9930 D'.n D.n ℚ), (∀ y ∈ aux_sym_10903 U, aux_sym_41 v *ᵥ aux_sym_7848 α *ᵥ y = aux_sym_7848 β *ᵥ aux_sym_41 u *ᵥ y) → (∀ y ∈ aux_sym_10903 U, aux_sym_41 u *ᵥ y ∈ aux_sym_10903 U') →
      (∀ y ∈ aux_sym_10903 U', aux_sym_41 u' *ᵥ y ∈ aux_sym_10903 U) → AuxNs339 v (U.map α.mulVecLin) (U'.map β.mulVecLin) ∧
        AuxNs339 v' (U'.map β.mulVecLin) (U.map α.mulVecLin) := fun U U' β h c c' => by
    refine ⟨aux_lem_5489 w'.c ?_, aux_lem_5489 w'.symm.c ?_⟩ <;> rintro _ ⟨x, p, rfl⟩ <;> rw [mulVecLin_apply, ← aux_sym_587]
    · rw [h _ (aux_iff_lem_1497.2 p)]; exact aux_mem_lem_322 (fun z q => Submodule.mem_map_of_mem (f := β.mulVecLin) q) (c _ (aux_iff_lem_1497.2 p))
    · rw [← w.aux_sym_1850 (aux_sym_4055 x), ← h _ (c' _ (aux_iff_lem_1497.2 p)), w'.symm.aux_sym_1850]
      exact aux_mem_lem_322 (fun z q => Submodule.mem_map_of_mem (f := α.mulVecLin) q) (c' _ (aux_iff_lem_1497.2 p))
  refine ⟨fun β h => ⟨?_, fun l x => aux_lem_8156 ?_⟩, fun U U' β h c => ⟨t U U' β h c, fun V i i' s => ?_⟩⟩
  · obtain ⟨a, b⟩ := t ⊤ ⊤ β (fun y _ => by rw [mulVec_mulVec, h, mulVec_mulVec]) (fun _ _ => aux_mem_lem_1206 _) fun _ _ => aux_mem_lem_1206 _
    rw [Submodule.map_top, Submodule.map_top] at a b
    exact le_antisymm (k D' v' v w'.symm _ _ b).1 (k D' v v' w' _ _ a).1
  · have e : aux_sym_7848 β = aux_sym_41 v * (aux_sym_7848 α * aux_sym_41 u') := by rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, w.i, Matrix.mul_one]
    have l' := aux_lem_1673 (L := D.L) (L' := D'.L) (g :=                 aux_sym_7848 α) fun a => by rw [aux_sym_587, aux_eq_lem_7134, aux_eq_lem_7134, ← aux_eq_lem_11842, ← aux_eq_lem_11842, l]
    rw [aux_eq_lem_11842, aux_eq_lem_11842, ← aux_eq_lem_7134, ← aux_eq_lem_7134, ← aux_sym_587,           e, ← mulVec_mulVec, ← mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      w.symm.h, ← Matrix.mul_assoc (aux_sym_7848 α), l', Matrix.mul_assoc, ← Matrix.mul_assoc (aux_sym_41 v), w'.h, Matrix.mul_assoc]
  · have c' := (aux_decl_16 w.i c (Nat.add_right_cancel ((Submodule.finrank_add_eq_of_isCompl i').trans
      (Submodule.finrank_add_eq_of_isCompl i).symm)).le).1
    have e : ∀ a ∈ U', (aux_sym_41 v * aux_sym_7848 α * aux_sym_41 u') *ᵥ aux_sym_4055 a = aux_sym_4055 (β *ᵥ a) := fun a p => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, h _ (c' _ (aux_iff_lem_1497.2 p)), w.aux_sym_1850, aux_sym_587]
    obtain ⟨β₁, f⟩ := aux_eq_lem_5211 (g := aux_sym_41 v * aux_sym_7848 α * aux_sym_41 u') fun x => by
      obtain ⟨a, p, b, q, rfl⟩ := Submodule.mem_sup.1 (i'.sup_eq_top.ge (Submodule.mem_top (x := x)))
      obtain ⟨r, z, r'⟩ := s b q
      refine ⟨β *ᵥ a + z, ?_⟩
      rw [map_add, map_add, mulVec_add, e a p, ← r, ← mulVec_mulVec, w.symm.aux_sym_1850, ← mulVec_mulVec, aux_sym_587, r']
    exact ⟨β₁, by rw [← f, Matrix.mul_assoc, w.symm.i, Matrix.mul_one], fun a p => aux_lem_30062 (by rw [← aux_sym_587, ← f, e a p])⟩

end aux_sym_6671.aux_sym_2902
