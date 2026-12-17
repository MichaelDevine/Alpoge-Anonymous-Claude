import Proofs.MvPolynomial.MvpolyMatrixDet56
import Proofs.Galois.GaloisNumberFieldMvpolyEq
import Proofs.Galois.GaloisNumberFieldPolyLe
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq18

set_option autoImplicit false
noncomputable section
namespace aux_sym_7646.E
open MvPolynomial NumberField Module
open aux_sym_4033 (AuxNs211 AuxNs32)
open aux_sym_4033.aux_sym_7037 (aux_sym_2926)
open aux_sym_4033.AuxNs4685 (eq_of_ring_hom_lem_336 aux_eq_lem_2601)


theorem aux_lem_23756 : AuxStruct3 → AuxStruct338 → finrankCoeffDef_3 → numberFieldFinrankAlgHomDef_20 → matrixCoeffDef_3 → finrankCoeffDef_5 := by
  intro o aux_sym_8995 ⟨c₃, k₃, h3⟩ ⟨c₄, k₄, h4⟩ ⟨c₆, h_step_1136, aux_sym_10106⟩
  obtain ⟨h_step_17870, h_step_22847, h5⟩ := aux_sym_8995.fld_660
  have aux_sym_9404 := o.aux_sym_6299
  have sh := o.fld_2969
  have aux_sym_8265 := o.fld_484
  have aux_sym_3452 := aux_sym_8995.aux_sym_9467
  have A := fun {f g : ℕ → ℕ} (a : Computable f) (b : Computable g) => ((aux_sym_8995.fld_1204 f g).2 a b).1
  have P := fun {f g : ℕ → ℕ} (a : Computable f) (b : Computable g) => ((aux_sym_8995.fld_1204 f g).2 a b).2.1
  refine ⟨fun σ => c₃ σ * (σ * σ + 1) + c₄ σ * (σ + 1) + (c₆ σ + c₆ σ + h_step_17870 σ + (σ + σ + 4)) +
      ((8 + 2 * (σ * (σ * σ))) * c₆ σ + 1),
    A (A (A (P k₃ (A (P .id .id) (.const 1))) (P k₄ (A .id (.const 1)))) (A (A (A h_step_1136 h_step_1136) h_step_22847) (A (A .id .id) (.const 4))))
      (A (P (A (.const 8) (P (.const 2) (P .id (P .id .id)))) h_step_1136) (.const 1)), ?_⟩
  intro σ s N n d a b K _ _ F hσ ha hF M H hM H1 hG ⟨L, _, _, _, g, hL, hS⟩
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  have a1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have a2 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have hY := one_le_mul_of_one_le_of_one_le a1 a2
  have hX := one_le_mul_of_one_le_of_one_le hY H1
  have l1 : H ≤ (M : ℝ) * |(discr K : ℝ)| * H := le_mul_of_one_le_left (zero_le_one.trans H1) hY
  have aux_sym_1247 : (M : ℝ) * |(discr K : ℝ)| ≤ (M : ℝ) * |(discr K : ℝ)| * H := le_mul_of_one_le_right (zero_le_one.trans hY) H1
  beta_reduce
  generalize (M : ℝ) * |(discr K : ℝ)| * H = X₀ at hX l1 aux_sym_1247 ⊢
  generalize hC : c₃ σ * (σ * σ + 1) + c₄ σ * (σ + 1) + (c₆ σ + c₆ σ + h_step_17870 σ + (σ + σ + 4)) = aux_sym_10149
  have aux_sym_1403 := fun {c : ℕ} (l : c ≤ aux_sym_10149) {x : ℝ} (p : 1 ≤ x) (q : x ≤ X₀) => (aux_sym_3452 c _ _ _ 0 x _ r1 p).2.2.1 l le_rfl q
  have aux_sym_4826 := fun {c : ℕ} (l : c ≤ aux_sym_10149) => (aux_sym_3452 0 0 _ 0 c _ 0 r1 hX).2.1.trans (aux_sym_1403 l hX le_rfl)
  have aux_sym_9368 : (2 : ℝ) ≤ aux_sym_2926 aux_sym_10149 (finrank ℚ K) X₀ := Nat.cast_ofNat.symm.trans_le (aux_sym_4826 (c := 2) (by omega))
  have x1 := one_le_two.trans aux_sym_9368
  have H2 : (1 : ℝ) ≤ aux_sym_2926 (c₆ σ + (0 + c₆ σ) + 1) (finrank ℚ K) X₀ := hX.trans (aux_sym_3452 _ 0 _ 0 0 _ 0 r1 hX).1
  have aux_sym_2187 : c₆ σ * H ^ c₆ σ ≤ aux_sym_2926 (c₆ σ + (0 + c₆ σ) + 1) (finrank ℚ K) X₀ :=
    (mul_le_mul (aux_sym_3452 0 0 _ 0 (c₆ σ) _ 0 r1 hX).2.1 ((pow_le_pow_left₀ (zero_le_one.trans H1) (l1.trans (aux_sym_3452 0 0 _ 0 0 _ 0 r1 hX).1) _).trans
      (aux_sym_3452 0 0 _ 0 (c₆ σ) _ 0 r1 hX).2.2.2.2.1) (pow_nonneg (zero_le_one.trans H1) _)
      ((Nat.cast_nonneg _).trans (aux_sym_3452 0 0 _ 0 (c₆ σ) _ 0 r1 hX).2.1)).trans (aux_sym_3452 _ _ _ 0 0 _ 0 r1 hX).2.2.2.1
  have aux_sym_2575 : AuxNs2921 n d a b (map (algebraMap K L) F) := ((aux_sym_8265 s N n d a b K F).2 L _).2 hF
  have aux_sym_7426 := fun w => (((aux_sym_8265 s N n d a b L _).1 aux_sym_2575).1 w).1
  obtain ⟨t, ht, -, hT⟩ := (aux_sym_10106 σ s N n d a b L _ hσ ha (aux_sym_7426 g) H H1).2 hS
  have hb' : (t : L) ≠ 0 := Nat.cast_ne_zero.2 ht.ne'
  rw [← ((aux_sym_9404 s N L _).2.2.2.1 d aux_sym_2575.aux_sym_3079).2.1] at hT
  obtain ⟨h, aux_sym_8600⟩ : ∃ h : GL (Fin N) L, h.val = (t : L) • g.val := ⟨⟨(t : L) • g.val, (t : L)⁻¹ • (g⁻¹).val, by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hb', one_smul, Units.mul_inv], by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hb', one_smul, Units.inv_mul]⟩, rfl⟩
  rw [← aux_sym_8600] at hT
  replace hT := fun α => GaloisNumberFieldNs19.mono (hT α) aux_sym_2187
  obtain ⟨D, hD, h_step_44809, hW⟩ := h4 σ s N n d a b L _ hσ ha (aux_sym_7426 h) _ H2 hT
  obtain ⟨L', _, _, _, h_step_50758, hL'⟩ := aux_sym_4033.AuxNs1090.aux_sym_138 _ L le_rfl
  let _ : Algebra K L' := ((algebraMap L L').comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L L' := .of_algebraMap_eq fun _ => rfl
  have : Module.Finite K L := Module.Finite.right ℚ K L
  have := Fintype.ofFinite (L →ₐ[K] L')
  obtain ⟨d1, d2⟩ := IntermediateFieldNumberFieldNs25.card (L' := L') (N := N) hL (by omega)
  let ι := IsScalarTower.toAlgHom K L L'
  have z : ∀ p : (L →ₐ[K] L') × Fin N × Fin N,
      AuxNs32 (aux_sym_2926 aux_sym_10149 (finrank ℚ K) X₀) (∑ k, ι ((h⁻¹).val p.2.1 k) * p.1 (h.val k p.2.2)) := by
    rintro ⟨τ, i, j⟩
    obtain ⟨E, _, _, _, _, ι', τ', e1, e2, hE⟩ := IntermediateFieldNumberFieldNs25.aux_sym_105 ι τ
    have q := ((sh E _).2.2 L' _).1.2 (IntermediateFieldNumberFieldNs25.aux_sym_1289 aux_sym_9404 ι' τ' h F H2 hT (fun w => h3 σ s N n d a b E _ hσ ha
      (((aux_sym_8265 s N n d a b L _).2 E _).2 (aux_sym_7426 h)) w _ H2) i j)
    simp only [map_sum, map_mul, e1, e2] at q
    have le := ((aux_sym_3452 (c₃ σ) (c₆ σ + (0 + c₆ σ) + 1) _ (finrank ℚ E) (σ * σ) _ 0 r1 hX).2.2.2.2.2.2.1 (by
      rw [← IntermediateFieldNumberFieldNs25.aux_sym_8097 K E, mul_comm]
      exact Nat.mul_le_mul_right _ (hE.trans (Nat.mul_le_mul d1 d1)))).1.trans (aux_sym_1403 (by omega) hX le_rfl)
    exact ⟨q.1.imp fun _ k => ⟨k.1, k.2.1.trans le, k.2.2⟩, fun e => (q.2 e).trans le⟩
  obtain ⟨u, u0, u1, aux_sym_8753⟩ := GaloisNumberFieldNs19.den d2 (zero_le_one.trans x1) z
  have hF' : AuxNs2921 n d a b (map (algebraMap K L') F) := ((aux_sym_8265 s N n d a b K F).2 L' _).2 hF
  let h' : GL (Fin N) L' := Matrix.GeneralLinearGroup.map (ι : L →+* L') h
  have aux_sym_7858 : map (algebraMap L L') (aux_sym_6299 h.val (map (algebraMap K L) F)) = aux_sym_6299 h'.val (map (algebraMap K L') F) :=
    IntermediateFieldNumberFieldNs25.aux_decl_78 aux_sym_9404 ι h.val F
  obtain ⟨γ, hγ⟩ := h5 σ N (by omega) K L' h' u (M * D) _ u0 (Nat.mul_pos hM hD)
    (fun w i j => ⟨aux_sym_8753 ((w : L' →ₐ[K] L').comp ι, i, j), (z ((w : L' →ₐ[K] L').comp ι, i, j)).2⟩) (by
    intro O hO
    rw [Nat.cast_mul] at hO
    obtain ⟨v1, v2⟩ := aux_eq_lem_2601 O _ _ (natCast_mem O M) (natCast_mem O D) hO
    have := o.aux_sym_10516.1 L' O
    exact (o.fld_1115 s N n d a b L' O _ 1 h' ha hF.pos hF'.aux_sym_3079 (((o.fld_135 s N n d a b K _ F hF.aux_sym_3079).2.2
      (hG _ (eq_of_ring_hom_lem_336 O _ _ (by rw [map_natCast]; exact v1)))).2.2 L' O rfl)
      (by rw [Units.val_one, C_1, one_mul, ← aux_sym_7858]; exact hW L' O v2)).2 rfl)
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ := (aux_sym_3452 (c₄ σ) (c₆ σ + (0 + c₆ σ) + 1) _ _ _ _ 0 r1 hX).2.2.2.2.2.2.1 hL
  have aux_sym_3055 := IntermediateFieldNumberFieldNs25.aux_sym_373 aux_sym_9368 (abs_nonneg (discr K : ℝ)) (aux_sym_1403 (c := h_step_17870 σ) (by omega) le_rfl hX)
    ((Nat.cast_le.2 hL').trans (aux_sym_6691.trans (aux_sym_1403 (by omega) hX le_rfl))) u1 (h_step_44809.trans (aux_sym_8407.trans (aux_sym_1403 (by omega) hX le_rfl)))
    (aux_sym_1247.trans (aux_sym_3452 aux_sym_10149 0 _ 0 0 _ 0 r1 hX).1)
  have aux_sym_2416 : aux_sym_2926 aux_sym_10149 (finrank ℚ K) X₀ ≤ aux_sym_2926 aux_sym_10149 (finrank ℚ K) X₀ ^ (8 + 2 * (σ * (σ * σ))) := le_self_pow₀ x1 (by omega)
  refine ⟨γ, fun α => ((sh K _).2.2 L' _).2.1 ?_⟩
  rw [← coeff_map, ((aux_sym_9404 s N K F).2.2.2.2.2.1 L' (algebraMap K L')).1, ← GaloisNumberFieldNs19.eq_of_matrix_lem_466 aux_sym_9404 h']
  refine GaloisNumberFieldNs19.mono ((aux_sym_10106 σ s N n d a b L' _ hσ ha (((aux_sym_8265 s N n d a b L' _).1 hF').1 h').1 _ (x1.trans aux_sym_2416)).1 _ (fun β => ?_)
    (fun i j => GaloisNumberFieldNs19.mono (hγ i j) aux_sym_3055) α) (le_trans ?_ (aux_sym_3452 aux_sym_10149 0 _ 0 _ _ 0 r1 hX).2.2.2.2.1)
  · rw [← aux_sym_7858, coeff_map]
    exact GaloisNumberFieldNs19.mono (IntermediateFieldNumberFieldNs25.up (hT β) _) ((aux_sym_1403 (by omega) hX le_rfl).trans aux_sym_2416)
  · rw [← pow_mul, pow_succ']
    exact mul_le_mul_of_nonneg_right (aux_sym_4826 (by omega)) (pow_nonneg (zero_le_one.trans x1) _)

end aux_sym_7646.E
