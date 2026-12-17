import Proofs.Matrix.MatrixLocalRingRingHomMem
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixRingHomLe
import Proofs.Matrix.MatrixLocalRingRingHom
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566.AuxNs3190
open Matrix aux_sym_6671.L aux_sym_10 IsLocalRing
open aux_sym_7836 (AuxNs4060)
open aux_sym_4504 (aux_sym_2464)
variable {n l : ℕ} {H : AuxNs4060 n l} {Λ : AuxStruct24 l} {p ε : ℕ} {K F : Type} [Field K] [Field F] {ϱ h_step_25787 t : aux_sym_5046 n F}
variable (E : aux_sym_2464 p ε K F)
theorem aux_lem_2549 : aux_sym_4504.auxDef_1491 := fun la ta n l H σ => by
  obtain ⟨c0, p0, h0⟩ := σ.aux_le_lem_2507
  obtain ⟨c1, -, h1⟩ := la n l H σ
  obtain ⟨c2, -, h2⟩ := ta n l H σ
  refine ⟨c0 + c1 + c2, by omega, fun Λ p ε K F _ _ E μ b ϱ hp c hb bs h d a => ?_⟩
  have pr := E.aux_sym_7164.2.2.2.2.1
  have u : ∀ c < p, IsUnit (c.factorial : E.W.toSubring) := fun c f => aux_sym_1175 E (pr.coprime_iff_not_dvd.2 fun z =>
    (pr.dvd_factorial.1 z).not_gt f).symm
  have γ : aux_sym_2617 H E.W.toSubring := ⟨(h0 c0 le_rfl _ (u _ (by omega))).1, (h0 c0 le_rfl _ (u _ (by omega))).2⟩
  have h_step_28931 := (aux_sym_8570 E γ).d.toAuxStruct77
  have h_step_31654 := (aux_sym_10862 E γ).d.toAuxStruct77
  have h_step_42162 := aux_sym_5207 E γ
  obtain ⟨r1, r2, aux_sym_1252⟩ := aux_eq_lem_10691 h_step_31654 h
  obtain ⟨w, m, hw, m1, aux_sym_1112, aux_sym_9946, ⟨s, s1, w', s2, aux_sym_7098⟩, g, aux_sym_6713, ν, hν, ⟨k, aux_sym_5336, r⟩, y, aux_sym_2778, y2, h_step_28263⟩ := aux_lem_22678 E γ
    (aux_sym_9921 E γ (u c2 (by omega)) (aux_sym_1175 E (Nat.coprime_of_lt_prime E.aux_sym_7164.2.2.2.2.2.ne' (by omega) pr).symm) h2)
    (of_local_ring_ring_hom_lem E γ (u c1 (by omega)) h1) (by omega) c hb bs h r2 d (a _ (.inl rfl)) (a _ (.inr rfl))
  obtain ⟨g1, g2, aux_sym_8244⟩ := aux_eq_lem_10691 h_step_28931 aux_sym_6713
  obtain ⟨aux_sym_5555, aux_sym_3657, aux_sym_9236⟩ := aux_eq_lem_10691 h_step_31654 aux_sym_5336
  have h_step_18029 := aux_eq_lem_16063 (aux_eq_lem_1721 (H := H) ν E.v) aux_sym_3657
  have r' : ϱ⁻¹ = k⁻¹ * H.aux_sym_9569 (-ν) E.v * g⁻¹.map E.ι := inv_eq_right_inv (r ▸ aux_eq_lem_16063 (aux_eq_lem_13814 E.ι g2) h_step_18029)
  obtain ⟨t, t1, t2, k₀, aux_sym_9222, aux_sym_8421, z, aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := aux_sym_5 E h_step_18029 (w := w) (by
    rwa [r', r, Matrix.map_mul, aux_sym_9729, mul_assoc, aux_decl_336 (aux_eq_lem_13814 E.ι aux_sym_8244)] at hw) γ hν aux_sym_5336 rfl m1 aux_sym_1112 aux_sym_9946 (fun i f => f.2) (by omega)
  replace aux_sym_9222 := aux_lem_12449 inf_le_left aux_sym_9222
  obtain ⟨aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := aux_eq_lem_10691 h_step_28931 (mul_mem aux_sym_9222 s1)
  have sg : ∀ {M}, M ∈ G H Λ E.W.toSubring → M.map E.σ ∈ G H Λ E.W.toSubring := mem_of_ring_hom_subring_lem (E.σ : K →+* K) h_step_28931.two (aux_sym_8799 E)
  have pl : ∀ j ∈ G H Λ (⊤ : Subring K), aux_sym_8690 E.O.toSubring E.v (ϱ⁻¹ * j.map E.ι * ϱ) 1 →
      (g * (k₀ * s))⁻¹ * j * (g * (k₀ * s)) ∈ G H Λ E.W.toSubring := fun j a b => by
    have := mul_mem (mul_mem aux_sym_1323 (aux_decl_306 E γ hν (mul_mem (mul_mem g1 a) aux_sym_6713) (by
      have := b.aux_sym_4629 (aux_mem_lem_800 h_step_42162 aux_sym_5336) (aux_mem_lem_800 h_step_42162 aux_sym_5555)
      rw [mul_one, aux_sym_3657, r', r] at this
      simpa only [aux_eq_lem_5002, Matrix.map_mul, mul_assoc, aux_decl_336 aux_sym_3657, aux_sym_3657, mul_one] using this))) (mul_mem aux_sym_9222 s1)
    rw [Matrix.mul_inv_rev g]
    simpa only [mul_assoc] using this
  have h1 := mul_mem aux_sym_6713 (aux_sym_5971 le_top (mul_mem aux_sym_9222 s1))
  have f : b * g = y * g * t := map_injective E.ι.injective ((IsUnit.of_mul_eq_one _ aux_sym_1252).mul_left_cancel
    ((IsUnit.of_mul_eq_one _ h_step_18029).mul_right_cancel (show ϱ⁻¹ * Matrix.map _ _ * _ = ϱ⁻¹ * Matrix.map _ _ * _ by
      rw [Matrix.map_mul, ← mul_assoc ϱ⁻¹, mul_assoc _ (g.map _), ← r, ← h_step_28263, Matrix.map_mul, Matrix.map_mul, t2, mul_assoc ϱ⁻¹ _ (_ * k),
        mul_assoc _ _ (_ * k), mul_assoc _ _ (_ * k), mul_eq_one_comm.1 h_step_18029, mul_one, ← mul_assoc (_ * g.map _), mul_assoc _ (g.map _), ← r]
      simp only [mul_assoc])))
  obtain ⟨aux_sym_9858, aux_sym_4813, aux_sym_2697⟩ := aux_eq_lem_10691 h_step_31654 (aux_mem_lem_2546 E γ s1)
  have aux_sym_6329 : aux_sym_87 H w' (s.map E.ι) := fun i j f => (congrArg E.ι (s2 i j f)).trans E.ι.map_zero
  refine ⟨_, h1, ⟨_, mul_mem (mul_mem aux_sym_1323 aux_sym_2778) (sg (mul_mem (aux_lem_12449 inf_le_left aux_sym_8421) s1)), ?_⟩, aux_iff_lem_981 (A := E.O.toSubring)
    (M := (p : F) • _).1 ?_, fun j a b => pl j a (aux_iff_lem_235.1 b), ring_hom_mem_of_subring_lem E γ h h1 (a _ (.inl rfl)) bs ?_ y2 h_step_28263 pl rfl, s.map E.ι,
    ⟨aux_sym_5971 le_top (aux_mem_lem_2546 E γ s1), fun j f => (aux_sym_6329.ex h_step_31654 (aux_mem_lem_2546 E γ s1) j).imp fun i e => aux_sym_6329.aux_sym_139 f e.1⟩, _,
    mul_mem (mul_mem (aux_mem_lem_2546 E γ aux_sym_1323) (aux_lem_12449 inf_le_left aux_sym_7014)) (aux_mem_lem_2546 E γ s1), aux_iff_lem_235.2 ?_, ?_⟩
  · rw [← aux_eq_lem_16576 E μ, Matrix.mul_inv_rev g, ← bs]
    simp only [mul_assoc, ← Matrix.map_mul, s2.aux_sym_9569 aux_sym_7098, aux_decl_336 (aux_eq_lem_9752 _ _)]
    rw [← mul_assoc b, f, mul_assoc, mul_assoc]
  · rw [r', Matrix.map_mul, mul_assoc, aux_decl_336 (aux_eq_lem_13814 E.ι aux_sym_8244), ← smul_mul_assoc, ← mul_smul_comm]
    refine mul_mem (mul_mem (aux_mem_lem_800 h_step_42162 aux_sym_5555) (aux_iff_lem_981.2 fun i j => ?_)) (aux_mem_lem_800 h_step_42162 (aux_mem_lem_2546 E γ (mul_mem aux_sym_9222 s1)))
    rw [AuxNs4060.aux_sym_9569, Matrix.smul_apply, diagonal_apply]
    split_ifs
    · rw [smul_eq_mul, ← E.aux_sym_7164.2.2.2.1, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← _root_.zpow_add]
      exact ((aux_sym_1959 E.aux_sym_7164.2.1).pow _).2 (by rw [dotProduct_neg]; have := abs_le.1 (hν i); omega)
    · simp
  · rw [Matrix.mul_inv_rev g]
    simpa only [Matrix.map_mul, mul_assoc] using mul_mem (mul_mem aux_sym_1323 aux_sym_2778) (sg (mul_mem aux_sym_9222 s1))
  · have := aux_sym_619.aux_sym_4629 (aux_mem_lem_800 h_step_42162 (aux_mem_lem_2546 E γ aux_sym_1323)) (aux_mem_lem_800 h_step_42162 (aux_mem_lem_2546 E γ s1))
    rwa [mul_assoc _ (k₀.map _), ← Matrix.map_mul, aux_eq_lem_13814 E.ι aux_sym_4257] at this
  · convert aux_lem_5231 aux_sym_6329 aux_sym_4813 aux_sym_2634 aux_sym_7098 using 1
    rw [Matrix.mul_inv_rev ϱ, r', Matrix.map_mul]
    generalize k₀ * s = x at aux_sym_1492
    simp only [mul_assoc, aux_decl_336 (aux_eq_lem_13814 E.ι aux_sym_8244), aux_decl_336 (aux_eq_lem_13814 E.ι aux_sym_1492)]
end aux_sym_6671.aux_sym_5566.AuxNs3190
