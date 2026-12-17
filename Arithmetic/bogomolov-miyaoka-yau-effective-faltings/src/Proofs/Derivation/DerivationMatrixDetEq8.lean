import Proofs.Derivation.DerivationMatrixDet33

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs253

open scoped Classical

namespace DerivationMatrixNs4

variable {k F : Type} [Field k] [Field F] [Algebra k F] {r : ℕ}

theorem eq_of_derivation_lem (X : Frame k F) (n : ℤ) {d : Derivation ℤ k k} {a : Derivation ℤ F F} (h : AuxNs1031 d a)
    (c : k) (f : F) : aux_decl_27 X n a (c • f) = c • aux_decl_27 X n a f + d c • f := by
  rw [aux_decl_27, aux_decl_27, Algebra.smul_def, Derivation.leibniz, smul_eq_mul, smul_eq_mul, h, Algebra.smul_def,
    Algebra.smul_def]
  ring

theorem sum_eq_of_derivation_lem (X : Frame k F) (n : ℤ) {d : Derivation ℤ k k} {a : Derivation ℤ F F} (h : AuxNs1031 d a)
    (c : Fin r → k) (q : Fin r → F) : aux_decl_27 X n a (∑ j, c j • q j) = ∑ j, (c j • aux_decl_27 X n a (q j) + d (c j) • q j) := by
  have aux_sym_1264 : ∀ f g, aux_decl_27 X n a (f + g) = aux_decl_27 X n a f + aux_decl_27 X n a g := fun f g => by
    simp only [aux_decl_27, map_add]; ring
  have hs := map_sum (AddMonoidHom.mk' (aux_decl_27 X n a) aux_sym_1264) (fun j => c j • q j) Finset.univ
  simp only [AddMonoidHom.mk'_apply] at hs
  rw [hs]
  exact Finset.sum_congr rfl fun j _ => eq_of_derivation_lem X n h (c j) (q j)

theorem sum_eq_lem_737 (M M' : Matrix (Fin r) (Fin r) k) (q : Fin r → F) (i : Fin r) :
    ∑ j, M i j • ∑ l, M' j l • q l = ∑ l, (M * M') i l • q l := by
  simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

variable [AuxNs699 k F]

theorem linear_map_eq_lem_56 (hC : algHomDef_52) (X : Frame k F) (P : aux_sym_9762 k F) {z : F} (hz : P.aux_sym_61 z = 1) (n l : ℤ) :
    ∃ L : F →ₗ[k] k, ∀ f, aux_decl_138 X n z P l f = L f := by
  obtain ⟨aux_sym_1264, aux_sym_2955, -⟩ := hC k F X P z hz
  refine ⟨{ toFun := aux_decl_138 X n z P l, map_add' := fun f g => ?_, map_smul' := fun c f => ?_ }, fun _ => rfl⟩
  · simp only [aux_decl_138, add_div]
    exact aux_sym_1264 _ _ _
  · simp only [aux_decl_138, smul_div_assoc, RingHom.id_apply, smul_eq_mul]
    exact aux_sym_2955 _ _ _

theorem aux_eq_zero_lem_1046 (hC : algHomDef_52) (X : Frame k F) (P : aux_sym_9762 k F) {z : F} (hz : P.aux_sym_61 z = 1) (n : ℤ) (j : ℕ)
    {f : F} (hf : f ∈ X.R n 0) : aux_decl_138 X n z P (aux_sym_6568 j) f = 0 := by
  obtain ⟨L, hL⟩ := linear_map_eq_lem_56 hC X P hz n (aux_sym_6568 j)
  obtain ⟨-, -, -, -, aux_sym_1561, -, -, -, hK, -⟩ := hC k F X P z hz
  rw [hL, ← LinearMap.mem_ker]
  refine (Submodule.span_le.mpr fun g hg => ?_) hf
  have h0 : P.aux_decl_218 0 (g / X.D z ^ n) := (hK n 0 g).mp (by simpa using hg P)
  rw [SetLike.mem_coe, LinearMap.mem_ker, ← hL]
  exact (aux_sym_1561 0 _).mp h0 _ (by simp [aux_sym_6568]; omega)

end DerivationMatrixNs4

open DerivationMatrixNs4

theorem aux_sym_10121 : AuxNs2262 := by
  intro _ hC aux_sym_5952 k F _ _ _ _ X d a D z N n r q g τ hl hz hq hg hH
  obtain ⟨e, he, m, aux_sym_10077, hτ⟩ := hH
  have hu : IsUnit g.det := isUnit_iff_ne_zero.mpr hg
  refine ⟨e, he, (g * m + g.map d) * g⁻¹, fun i => ?_, ?_⟩
  · beta_reduce at aux_sym_10077 ⊢
    have hc : ∀ x ∈ D, ∀ j : ℕ, aux_decl_138 X n (z x) x (aux_sym_6568 j) (aux_decl_27 X n a (∑ l, g i l • q l)) =
        ∑ l, g i l * aux_decl_138 X n (z x) x (aux_sym_6568 j) (aux_decl_27 X n a (q l)) := by
      intro x hx j
      obtain ⟨L, hL⟩ := linear_map_eq_lem_56 hC X x (hz x hx) n (aux_sym_6568 j)
      have h0 : ∀ l, L (q l) = 0 := fun l => (hL _).symm.trans (aux_eq_zero_lem_1046 hC X x (hz x hx) n j (hq l))
      simp only [hL, sum_eq_of_derivation_lem X n hl, map_sum, map_add, map_smul, h0, smul_eq_mul, mul_zero, add_zero]
    have hp : ∑ x ∈ D, ∑ j ∈ Finset.range N, aux_decl_138 X n (z x) x (aux_sym_6568 j) (aux_decl_27 X n a (∑ l, g i l • q l)) • e x j =
        ∑ l, g i l • ∑ x ∈ D, ∑ j ∈ Finset.range N, aux_decl_138 X n (z x) x (aux_sym_6568 j) (aux_decl_27 X n a (q l)) • e x j := by
      rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun j _ => by rw [hc x hx j, Finset.sum_smul]]
      simp only [Finset.smul_sum, smul_smul]
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
    have hr : ∑ l, g i l • aux_decl_27 X n a (q l) = ∑ l, g i l • (∑ j, m l j • q j +
        ∑ x ∈ D, ∑ j ∈ Finset.range N, aux_decl_138 X n (z x) x (aux_sym_6568 j) (aux_decl_27 X n a (q l)) • e x j) :=
      Finset.sum_congr rfl fun l _ => congrArg _ (aux_sym_10077 l)
    rw [hp, sum_eq_lem_737, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one, sum_eq_of_derivation_lem X n hl]
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib, Matrix.map_apply]
    rw [← sum_eq_lem_737 g m, hr]
    simp only [smul_add, Finset.sum_add_distrib]
    abel
  · rw [hτ, Matrix.add_mul, Matrix.trace_add, aux_sym_5952 k d r g hg, Matrix.mul_assoc, Matrix.trace_mul_comm,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
    ring

end aux_sym_5167.AuxNs6291.AuxNs253
