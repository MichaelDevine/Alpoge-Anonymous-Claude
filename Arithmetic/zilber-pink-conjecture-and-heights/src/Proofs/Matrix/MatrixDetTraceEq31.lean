import Proofs.NumberField.NumberFieldMatrixLinearMapEq10
import Proofs.Matrix.MatrixDetSubmoduleEq49
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_2832.aux_sym_6662
open Matrix Complex aux_sym_9078
open aux_sym_2832.aux_sym_2594 (aux_sym_2926 Ext)
open aux_sym_2832.aux_sym_6390 (aux_sym_4484 aux_sym_10749 matrixLinearMapDef_14 aux_sym_1352 aux_decl_329 AuxNs2290 aux_sym_4033)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {R : Type} [CommRing R] (A B : AuxNs196 g R) (M : Matrix (aux_sym_6975 g × Fin r) (aux_sym_6975 g × Fin r) R)
theorem aux_eq_lem_12757 : aux_sym_2926 (Fin r) (A * B) = aux_sym_2926 (Fin r) A * aux_sym_2926 (Fin r) B := blockDiagonal_mul (fun _ => A) fun _ => B
theorem aux_eq_lem_8802 : (aux_sym_2926 (Fin r) A)ᵀ = aux_sym_2926 (Fin r) Aᵀ := blockDiagonal_transpose _
theorem aux_eq_lem_3015 : aux_sym_2926 (Fin r) (1 : AuxNs196 g R) = 1 := blockDiagonal_one
theorem aux_eq_lem_1273 : aux_sym_2926 (Fin r) (-A) = -aux_sym_2926 (Fin r) A := blockDiagonal_neg fun _ => A
theorem eq_of_ring_hom_lem_52 {S : Type} [CommRing S] (φ : R →+* S) : (aux_sym_2926 (Fin r) A).map φ = aux_sym_2926 (Fin r) (A.map φ) :=
  blockDiagonal_map _ _ (map_zero φ)
theorem aux_eq_lem_8763 (w : aux_sym_2832.aux_sym_8656 g r R) : aux_sym_2926 (Fin r) A *ᵥ aux_sym_5049 w = aux_sym_5049 (A * w) := by
  funext ⟨i, j⟩
  simp [mulVec, dotProduct, Fintype.sum_prod_type, aux_sym_2926, blockDiagonal_apply, aux_sym_5049, Matrix.mul_apply]
theorem aux_iff_lem_916 : aux_sym_2926 (Fin r) A * M = M * aux_sym_2926 (Fin r) A ↔ ∀ p : Fin r × Fin r,
    A * M.submatrix (·, p.1) (·, p.2) = M.submatrix (·, p.1) (·, p.2) * A := by
  have e1 : ∀ i j i' j', (aux_sym_2926 (Fin r) A * M) (i, j) (i', j') = (A * M.submatrix (·, j) (·, j')) i i' := fun i j i' j' => by
    simp [Fintype.sum_prod_type, aux_sym_2926, blockDiagonal_apply, Matrix.mul_apply]
  have e2 : ∀ i j i' j', (M * aux_sym_2926 (Fin r) A) (i, j) (i', j') = (M.submatrix (·, j) (·, j') * A) i i' := fun i j i' j' => by
    simp [Fintype.sum_prod_type, aux_sym_2926, blockDiagonal_apply, Matrix.mul_apply]
  exact ⟨fun h p => Matrix.ext fun i i' => by rw [← e1, h, e2], fun h => Matrix.ext fun ⟨i, j⟩ ⟨i', j'⟩ => by
    rw [e1, e2, h (j, j')]⟩
end
theorem trace_lem_5 {κ : Type} [Fintype κ] [DecidableEq κ] {e : Matrix κ κ ℝ} (h : e * e = e) : e.trace ≤ Fintype.card κ := by
  have h1 : IsIdempotentElem (toLin' e) := by rw [IsIdempotentElem, Module.End.mul_eq_comp, ← toLin'_mul, h]
  rw [← trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ h1).trace, ← Module.finrank_fintype_fun_eq_card ℝ]
  exact_mod_cast Submodule.finrank_le _

theorem aux_lem_12772 (aux_sym_1247 : AuxNs459) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) {D P} (h : AuxNs61 (r := r) τ D P) (γ : aux_sym_5458 g) :
    AuxNs61 (aux_sym_47 γ.1 τ) D (aux_sym_2926 (Fin r) γ.1 * P * aux_sym_2926 (Fin r) γ⁻¹.1) := by
  have aux_sym_7635 : ∀ γ : aux_sym_5458 g, γ.1 * γ⁻¹.1 = 1 := fun γ => congrArg Subtype.val (mul_inv_cancel γ)
  have aux_sym_4725 : aux_sym_2926 (Fin r) γ⁻¹.1 * aux_sym_2926 (Fin r) γ.1 = 1 := by
    rw [← aux_eq_lem_12757, show γ⁻¹.1 * γ.1 = 1 from congrArg Subtype.val (inv_mul_cancel γ), aux_eq_lem_3015]
  have aux_sym_5959 : ∀ γ : aux_sym_5458 g, (aux_sym_2926 (Fin r) γ.1)ᵀ * aux_sym_2926 (Fin r) (J _ ℤ) = aux_sym_2926 (Fin r) (J _ ℤ) * aux_sym_2926 (Fin r) γ⁻¹.1 := fun γ => by
    rw [aux_eq_lem_8802, ← aux_eq_lem_12757, ← aux_eq_lem_12757, ← mul_one (_ * J _ ℤ), ← aux_sym_7635 γ, ← mul_assoc, SymplecticGroup.mem_iff'.1 γ.2]
  refine ⟨h.1, ?_, ?_, ?_⟩
  · rw [mul_assoc, ← mul_assoc _ (_ * P), ← mul_assoc _ _ P, aux_sym_4725, one_mul, mul_assoc, ← mul_assoc P, h.2.1, smul_mul_assoc,
      mul_smul_comm, mul_assoc]
  · rw [transpose_mul, transpose_mul, mul_assoc, mul_assoc, aux_sym_5959, ← mul_assoc Pᵀ, h.2.2.1, mul_assoc, ← mul_assoc, aux_sym_5959, inv_inv]
    simp only [mul_assoc]
  · let φ := (Rat.castHom ℝ).comp (Int.castRingHom ℚ)
    have h4 : aux_sym_2926 (Fin r) (aux_sym_822 τ) * P.map φ = P.map φ * aux_sym_2926 (Fin r) (aux_sym_822 τ) := h.2.2.2
    have aux_sym_6145 := congrArg (·.map φ) aux_sym_4725
    simp only [Matrix.map_mul, eq_of_ring_hom_lem_52, Matrix.map_one _ (map_zero φ) (map_one φ)] at aux_sym_6145
    show aux_sym_2926 (Fin r) _ * (_ : Matrix _ _ ℤ).map φ = (_ : Matrix _ _ ℤ).map φ * aux_sym_2926 (Fin r) _
    rw [(aux_sym_1247 g).1, (((aux_sym_1247 g).2.2.2 _ ((aux_sym_1247 g).2.1 γ).1).2 τ hτ).2.1, show toR (aux_sym_345 γ.1) = γ.1.map φ from rfl,
      inv_eq_right_inv (B := γ⁻¹.1.map φ) (by rw [← Matrix.map_mul, aux_sym_7635, Matrix.map_one _ (map_zero φ) (map_one φ)]),
      Matrix.map_mul, Matrix.map_mul, eq_of_ring_hom_lem_52, eq_of_ring_hom_lem_52, aux_eq_lem_12757, aux_eq_lem_12757]
    simp only [mul_assoc]
    rw [← mul_assoc (aux_sym_2926 _ (γ⁻¹.1.map φ)), ← mul_assoc (aux_sym_2926 _ (γ⁻¹.1.map φ)), aux_sym_6145, one_mul, one_mul, ← mul_assoc (aux_sym_2926 _ (aux_sym_822 τ)), h4,
      mul_assoc]

theorem aux_le_lem_9529 (fr : aux_sym_7320.Frame) (g r : ℕ) {c₀ : ℝ} (c0 : 0 < c₀) : ∃ f, aux_sym_6390.Poly f ∧ ∀ τ : aux_sym_3628 g, AuxNs143 c₀ τ →
    ∀ D P, AuxNs61 (r := r) τ D P → ∀ i j, |P i j| ≤ (f D : ℕ) := by
  obtain ⟨c', hc', aux_sym_9858⟩ := fr.aux_sym_2784 g c₀ c0
  have hc := lt_min hc' one_pos
  obtain ⟨C, aux_sym_4813⟩ := fr.aux_sym_4548 (aux_sym_6975 g × Fin r) _ (pow_pos hc 2)
  refine ⟨_, (aux_sym_6390.Poly.const ⌈C⌉₊).mul ((aux_sym_6390.Poly.aux_decl_6.mul (aux_sym_6390.Poly.aux_decl_6.mul (.const (Fintype.card (aux_sym_6975 g × Fin r))))).add (.const 1)),
    fun τ hτ D P h i j => ?_⟩
  have w := ((fr.aux_sym_6639 _ (Fin r) _ _ _ hc ((fr.aux_sym_6639 _ (Fin r) _ _ _ hc' (aux_sym_9858 τ hτ).1).1 _ hc (min_le_left _ _))).2 1 (fun _ => 1)
    ⟨isSymm_one, fun _ => one_pos, fun i j => by rw [Matrix.one_apply]; split_ifs <;> simp, fun m => by
      simp only [one_mul, one_mulVec, sq]
      exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (min_le_right _ _)⟩).1
  rw [show kroneckerMap (· * ·) (aux_sym_9137 τ) (1 : Matrix (Fin r) (Fin r) ℝ) = aux_sym_2926 (Fin r) (aux_sym_9137 τ) from kronecker_one _] at w
  have u : IsUnit (aux_sym_2926 (Fin r) (aux_sym_9137 τ)).det := isUnit_det_of_right_inverse (B := aux_sym_2926 (Fin r) (aux_sym_9137 τ)⁻¹) (by
    rw [← aux_eq_lem_12757, mul_nonsing_inv _ (by rw [((fr.aux_sym_9303 g).1 τ hτ.1).2.2.2.1]; exact isUnit_one), aux_eq_lem_3015])
  have tm : ∀ A B : Matrix (aux_sym_6975 g × Fin r) (aux_sym_6975 g × Fin r) ℤ, matrixDef_73 (A * B) = matrixDef_73 A * matrixDef_73 B := fun A B =>
    Matrix.map_mul (f := Int.castRingHom ℝ)
  have h2 := congrArg matrixDef_73 h.2.1
  have h3 := congrArg matrixDef_73 h.2.2.1
  have h4 : aux_sym_2926 (Fin r) (aux_sym_822 τ) * aux_sym_2859.aux_sym_4062 (aux_sym_2859.aux_sym_3395 P) = aux_sym_2859.aux_sym_4062 (aux_sym_2859.aux_sym_3395 P) * aux_sym_2926 (Fin r) (aux_sym_822 τ) := h.2.2.2
  rw [show aux_sym_2859.aux_sym_4062 (aux_sym_2859.aux_sym_3395 P) = matrixDef_73 P by ext; simp [aux_sym_2859.aux_sym_4062, aux_sym_2859.aux_sym_3395, matrixDef_73]] at h4
  rw [tm, show matrixDef_73 ((D : ℤ) • P) = (D : ℝ) • matrixDef_73 P from Matrix.ext fun i j =>
    (Int.cast_mul (D : ℤ) (P i j)).trans (by rw [Int.cast_natCast]; rfl)] at h2
  rw [tm, tm, show matrixDef_73 (aux_sym_2926 (Fin r) (J (Fin g) ℤ)) = aux_sym_2926 (Fin r) (J (Fin g) ℝ) from (eq_of_ring_hom_lem_52 _ (Int.castRingHom ℝ)).trans
    (congrArg _ (by ext (i | i) (j | j) <;> simp [J, Matrix.one_apply])), show matrixDef_73 Pᵀ = (matrixDef_73 P)ᵀ from rfl] at h3
  have h5 : (matrixDef_73 P)ᵀ * aux_sym_2926 (Fin r) (aux_sym_9137 τ) = aux_sym_2926 (Fin r) (aux_sym_9137 τ) * matrixDef_73 P := by
    rw [aux_sym_9137, aux_eq_lem_1273, aux_eq_lem_12757, mul_neg, neg_mul, ← mul_assoc, h3, mul_assoc, mul_assoc, h4]
  have aux_sym_1531 : (0 : ℝ) < D := by exact_mod_cast h.1
  have aux_sym_10106 := trace_lem_5 (e := (D : ℝ)⁻¹ • matrixDef_73 P) (by rw [smul_mul_assoc, mul_smul_comm, h2, inv_smul_smul₀ aux_sym_1531.ne'])
  rw [trace_smul, smul_eq_mul, inv_mul_le_iff₀ aux_sym_1531] at aux_sym_10106
  have := aux_sym_4813 _ _ (D * (D * Fintype.card (aux_sym_6975 g × Fin r)) + 1) {P} w (by positivity) (by
    rintro _ rfl
    rw [h5, trace_mul_comm, mul_assoc, nonsing_inv_mul_cancel_left _ _ u, h2, trace_smul, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left aux_sym_10106 aux_sym_1531.le).trans (le_add_of_nonneg_right zero_le_one)) P rfl (by
    rw [mul_assoc, h5, nonsing_inv_mul_cancel_left _ _ u]; exact Submodule.subset_span ⟨P, rfl, rfl⟩) i j
  exact_mod_cast this.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity))

theorem aux_lem_18388 : auxDef_5297 := by
  rintro ⟨fr, -⟩ g r
  obtain ⟨c₀, c0, red⟩ := fr.aux_sym_5178 g
  obtain ⟨f, hf, H⟩ := aux_le_lem_9529 fr g r c0
  obtain ⟨l1, ⟨𝔰, s1, s2⟩, -, aux_sym_3490, -⟩ := fr.aux_sym_2854 g
  obtain ⟨f', hf', H'⟩ := aux_sym_6390.exists_of_matrix_submodule_lem 𝔰.toSubmodule
  have k := aux_sym_6390.Poly.const (Fintype.card (aux_sym_6975 g))
  obtain ⟨e, he⟩ := (hf'.comp ((k.mul ((aux_sym_6390.Poly.const 1).mul hf)).add (k.mul (hf.mul (.const 1))))).add
    ((aux_sym_6390.aux_lem_31769 (aux_sym_6975 g × Fin r)).comp (hf.add (aux_sym_6390.Poly.aux_decl_6.mul (.const 1))))
  refine ⟨e, fun τ hτ D P h => ?_⟩
  obtain ⟨γ, hγ⟩ := red τ hτ
  have h' := aux_lem_12772 fr.hL2 hτ h γ
  have aux_sym_7081 : ∀ A B : Matrix (aux_sym_6975 g × Fin r) (aux_sym_6975 g × Fin r) ℤ, aux_sym_2859.aux_sym_3395 (A * B) = aux_sym_2859.aux_sym_3395 A * aux_sym_2859.aux_sym_3395 B := fun A B =>
    Matrix.map_mul (f := Int.castRingHom ℚ)
  have aux_sym_10669 : ∀ A : AuxNs196 g ℤ, aux_sym_2859.aux_sym_3395 (aux_sym_2926 (Fin r) A) = aux_sym_2926 (Fin r) (aux_sym_345 A) := fun A => eq_of_ring_hom_lem_52 A (Int.castRingHom ℚ)
  have aux_sym_7635 : aux_sym_2926 (Fin r) (aux_sym_345 γ⁻¹.1) * aux_sym_2926 (Fin r) (aux_sym_345 γ.1) = 1 := by
    rw [← aux_eq_lem_12757, ← aux_sym_6390.aux_eq_lem_16242, nonsing_inv_mul _ (SymplecticGroup.symplectic_det ((fr.hL2 g).2.1 γ).1), aux_eq_lem_3015]
  have aux_sym_4725 : ∀ w, aux_sym_4831 D (aux_sym_2926 (Fin r) γ.1 * P * aux_sym_2926 (Fin r) γ⁻¹.1) (aux_sym_345 γ.1 * w) ↔ aux_sym_4831 D P w := fun w => by
    rw [aux_sym_4831, aux_sym_4831, ← aux_eq_lem_8763, mulVec_mulVec, aux_sym_7081, aux_sym_7081, aux_sym_10669, aux_sym_10669, mul_assoc, aux_sym_7635, mul_one, ← mulVec_mulVec, ← mulVec_smul]
    refine ⟨fun a => ?_, congrArg _⟩
    have := congrArg (aux_sym_2926 (Fin r) (aux_sym_345 γ⁻¹.1) *ᵥ ·) a
    simpa only [mulVec_mulVec _ (aux_sym_2926 (Fin r) (aux_sym_345 γ⁻¹.1)), aux_sym_7635, one_mulVec] using this
  generalize aux_sym_2926 (Fin r) γ.1 * P * aux_sym_2926 (Fin r) γ⁻¹.1 = P' at h' aux_sym_4725
  have ib : aux_sym_4484 (f D) (aux_sym_2859.aux_sym_3395 P') := ⟨P', H _ hγ D P' h', rfl⟩
  obtain ⟨𝔷, aux_sym_7014, aux_sym_619⟩ := aux_sym_3490 (Set.range fun p : Fin r × Fin r => (aux_sym_2859.aux_sym_3395 P').submatrix (·, p.1) (·, p.2))
  simp only [Set.forall_mem_range] at aux_sym_7014 aux_sym_619
  let ψ : aux_sym_2832.aux_sym_8656 g r ℚ →ₗ[ℚ] (aux_sym_6975 g × Fin r → ℚ) := toLin' (aux_sym_2859.aux_sym_3395 P' - (D : ℚ) • 1) ∘ₗ (matrixLinearMapDef_14 ℚ).toLinearMap
  have hB : ∀ w, w ∈ LinearMap.ker ψ ↔ aux_sym_4831 D P' w := fun w => by
    show (aux_sym_2859.aux_sym_3395 P' - (D : ℚ) • 1) *ᵥ aux_sym_5049 w = 0 ↔ _
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, aux_sym_4831]
  refine ⟨γ, 𝔷 ⊓ 𝔰, LinearMap.ker ψ, ⟨hγ.1, fun A hA => (s1 A).1 hA.2, ?_⟩, fun a ha w hw => (hB _).2 ?_,
    aux_sym_6390.of_matrix_lem_315 (H' 𝔷.toSubmodule _ ⟨{l | ∃ (p : Fin r × Fin r) (x y : aux_sym_6975 g), l = entryLinearMap ℚ ℚ x y ∘ₗ
      (LinearMap.mulRight ℚ ((aux_sym_2859.aux_sym_3395 P').submatrix (·, p.1) (·, p.2)) -
        LinearMap.mulLeft ℚ ((aux_sym_2859.aux_sym_3395 P').submatrix (·, p.1) (·, p.2)))}, ?_, fun A => (aux_sym_7014 A).trans ⟨?_, fun k p => ?_⟩⟩)
      ((Nat.le_add_right _ _).trans (he D)),
    aux_sym_6390.of_matrix_lem_315 (aux_sym_6390.aux_lem_6833 ⟨Set.range fun p => LinearMap.proj p ∘ₗ ψ, ?_, fun w => ?_⟩) ((Nat.le_add_left _ _).trans (he D)),
    fun w => (hB _).trans (aux_sym_4725 w)⟩
  · rw [← sInf_pair, l1, iInf_pair]
    exact ⟨(aux_sym_619 _).2 ((aux_iff_lem_916 _ (aux_sym_2859.aux_sym_4062 (aux_sym_2859.aux_sym_3395 P'))).1 h'.2.2.2), (s2 _).2 ((fr.aux_sym_9303 g).1 _ hγ.1).2.1⟩
  · rw [aux_sym_4831, ← aux_eq_lem_8763, mulVec_mulVec, ← (aux_iff_lem_916 _ _).2 ((aux_sym_7014 a).1 ha.1), ← mulVec_mulVec, (hB w).1 hw, mulVec_smul]
  · rintro _ ⟨p, x, y, rfl⟩
    exact aux_sym_6390.iff_of_matrix_lem_27.2 fun i j => aux_sym_6390.iff_of_matrix_lem_27.1 (((aux_sym_6390.aux_lem_32845 i j).mul (ib.sub' (·, p.1) (·, p.2))).aux_sym_60
      ((ib.sub' (·, p.1) (·, p.2)).mul (aux_sym_6390.aux_lem_32845 i j))) x y
  · rintro k _ ⟨p, x, y, rfl⟩
    exact congrFun₂ (sub_eq_zero.2 (k p)) x y
  · exact sub_eq_zero.1 (Matrix.ext fun x y => k _ ⟨p, x, y, rfl⟩)
  · rintro _ ⟨p, rfl⟩
    refine aux_sym_6390.iff_of_matrix_lem_27.2 fun i j => (aux_sym_6390.iff_of_matrix_lem_27.1 (ib.aux_sym_60 (aux_sym_6390.matrix_lem_126.smul D)) p (i, j)).imp fun z hz => ⟨hz.1, hz.2.trans ?_⟩
    show _ = ((aux_sym_2859.aux_sym_3395 P' - (D : ℚ) • 1) *ᵥ aux_sym_5049 (single i j 1)) p
    rw [show aux_sym_5049 (single i j (1 : ℚ)) = Pi.single (i, j) 1 from funext fun q => by
      simp [aux_sym_5049, single, Pi.single_apply, Prod.ext_iff, eq_comm], mulVec_single_one]
    rfl
  · rw [Set.forall_mem_range]; exact funext_iff

end aux_sym_2832.aux_sym_6662
