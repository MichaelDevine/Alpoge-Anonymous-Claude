import Proofs.Polynomial.PolyMatrixTrace14
import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly111
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly171
import Proofs.IntermediateField.IntermediateFieldNumberFieldPadicMem
import Proofs.Matrix.MatrixSubmoduleLinearMap13
import Proofs.Matrix.MatrixDetFinrankIff2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.H
open Polynomial Finset Matrix AuxStruct54 aux_sym_6671.L

theorem aux_decl_371 : aux_sym_4831 := fun _ h => IntermediateField.mem_bot.1 (AuxNs5964.aux_lem_2095 ⊥ fun σ _ => h σ)
variable {n : ℕ} {L : MatrixSumStruct n} {S : Finset ℂ} {P : ℚ[X]}
theorem alg_hom_eq_lem_45 (K : Type) [Field K] [CharZero K] (x : aux_sym_3583 n ℚ) : aux_sym_8633 K (ad L ℚ x) = ad L K (algebraMap ℚ K ∘ x) := by
  ext; simp [ad, Matrix.sum_apply, Rat.smul_def]
theorem aux_lem_15630 (A : aux_sym_5046 n ℤ) : IsIntegral ℤ (aux_sym_7836.aux_sym_3395 A) :=
  map_isIntegral_int (Int.castRingHom ℚ).mapMatrix (Algebra.IsIntegral.isIntegral A)
theorem aux_sym_9054 {K : Type} [Field K] [Algebra ℚ K] [Algebra K ℂ] {x r : K} (h : aeval (algebraMap K ℂ x) P = algebraMap K ℂ r) :
    aeval x P = r := (algebraMap K ℂ).injective ((aeval_algebraMap_apply ℂ x P).symm.trans h)
theorem aux_lem_1673 {t : aux_sym_3583 n ℚ} (h : AuxNs2617 S (ad L ℚ t)) (m : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S → aeval (a + b) P = aeval a P * aeval b P) :
    aux_sym_10576 L (aeval (ad L ℚ t) P) := fun x => aux_injective_lem_242 (K := ℂ) (by
  have E := fun {v b} e => aeval_eq_of_poly_lem_5 (K := ℂ) (A := ad L ℚ t) (v := v) (b := b) e P
  rw [map_mul, map_mul, alg_hom_eq_lem_45 ℂ x, alg_hom_eq_lem_45 ℂ (_ *ᵥ x), ← alg_hom_complex_eq_lem_22]
  generalize aux_sym_8633 ℂ (aeval (ad L ℚ t) P) = g at E
  refine h.ext (f := LinearMap.mulLeft ℂ g ∘ₗ aux_sym_5248 L ℂ) (f' := LinearMap.mulRight ℂ g ∘ₗ aux_sym_5248 L ℂ ∘ₗ toLin' g) (fun a aux_sym_9440 u aux_sym_538 => ?_) _
  refine Matrix.ext_of_mulVec_single fun i => h.ext (f := toLin' (g * ad L ℂ u)) (f' := toLin' (ad L ℂ (g *ᵥ u) * g))
    (fun b aux_sym_9404 v ev => ?_) _
  have e : aux_sym_8633 ℂ (ad L ℚ t) *ᵥ ad L ℂ u *ᵥ v = (a + b) • ad L ℂ u *ᵥ v := by
    rw [alg_hom_eq_lem_45] at aux_sym_538 ev ⊢
    rw [aux_sym_211, aux_sym_538, ev, aux_sym_8511, smul_mulVec, mulVec_smul, add_smul]
  rw [toLin'_apply, toLin'_apply, ← mulVec_mulVec, ← mulVec_mulVec, E e, E aux_sym_538, E ev, aux_sym_8511, smul_mulVec, mulVec_smul, smul_smul]
  by_cases z : ad L ℂ u *ᵥ v = 0
  · rw [z, smul_zero, smul_zero]
  · rw [m a aux_sym_9440 b aux_sym_9404 (h.aux_sym_208 e z)])
theorem aux_lem_2174 {y : aux_sym_3583 n ℝ} (h : y ∈ aux_sym_8060 L) {t : aux_sym_3583 n ℚ} (e : ad L ℝ y *ᵥ aux_sym_8218 t = 0) : (minpoly ℚ (ad L ℚ t)).Separable := by
  refine aux_lem_25596 (aux_lem_13689 h) ?_ (Commute.refl _).neg_right
  have c := aux_eq_lem_5927 (L := L) y (aux_sym_8218 t)
  rw [e, aux_eq_zero_lem_1359] at c
  rw [show aux_sym_8633 ℝ (ad L ℚ t) = ad L ℝ (aux_sym_8218 t) from alg_hom_eq_lem_45 ℝ t, aux_sym_9137, mul_neg, ← mul_assoc, aux_eq_lem_351, aux_sym_2332, two_smul]
  linear_combination (norm := noncomm_ring) 2 * (aux_sym_9261 L ℝ * (ad L ℝ y * c + c * ad L ℝ y))

theorem aux_sym_153 (aux_sym_1524 : AuxNs5964.detNormAevalDef) : auxDef_9208 := fun D => by
  classical
  obtain ⟨c, hc⟩ := aux_sym_216 aux_decl_371 (D.n + 1)
  obtain ⟨C, hC⟩ := (Set.finite_range fun i => ∑ j, ∑ k, (D.L.c k i j).natAbs).bddAbove
  refine ⟨(C + 1 + 1) * (2 * (D.n + 1) * (D.n + 1) + c), fun y hy t B hB e => ?_⟩
  have eT : ad D.L ℚ (aux_sym_7755 t) = aux_sym_7836.aux_sym_3395 (ad D.L ℤ t) := by
    ext; simp only [ad, aux_sym_7836.aux_sym_3395, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply]; simp [aux_sym_7755]
  have aux_sym_5223 : aux_sym_8633 ℝ (ad D.L ℚ (aux_sym_7755 t)) *ᵥ y = (0 : ℝ) • y := by
    rw [show aux_sym_8633 ℝ (ad D.L ℚ (aux_sym_7755 t)) = ad D.L ℝ (aux_sym_8218 (aux_sym_7755 t)) from alg_hom_eq_lem_45 ℝ _, aux_eq_lem_10312, e, neg_zero, zero_smul]
  have h := (aux_lem_3426 (aux_lem_2174 (connectedComponentIn_subset _ _ hy) e)).mono (subset_insert 0 _)
  have st : AuxStruct23 (insert 0 (aux_sym_676 (ad D.L ℚ (aux_sym_7755 t)))) := fun σ b => by rw [mem_insert, mem_insert, aux_lem_14485 σ b, map_eq_zero]
  have cd := (card_insert_le 0 _).trans (Nat.succ_le_succ (card_le_lem_426 (A := ad D.L ℚ (aux_sym_7755 t))))
  have z := mem_insert_self 0 (aux_sym_676 (ad D.L ℚ (aux_sym_7755 t)))
  have hS : ∀ b ∈ insert 0 (aux_sym_676 (ad D.L ℚ (aux_sym_7755 t))), aux_decl_528 b ∧ ‖b‖ ≤ (C * B : ℕ) := fun b m => by
    rcases mem_insert.1 m with rfl | m
    · exact ⟨isIntegral_zero, norm_zero.trans_le (Nat.cast_nonneg _)⟩
    obtain ⟨v, v0, ev⟩ := complex_ne_zero_lem_53 m
    refine ⟨aux_lem_24688 (eT ▸ aux_lem_15630 _) ev v0, aux_le_lem_6607 (fun i => ?_) (Nat.cast_nonneg _) ev v0⟩
    refine le_trans ?_ (Nat.cast_le.2 (Nat.mul_le_mul_right B (hC ⟨i, rfl⟩)))
    rw [sum_mul, Nat.cast_sum, alg_hom_eq_lem_45]
    refine sum_le_sum fun j _ => ?_
    rw [sum_mul, Nat.cast_sum, ad, Matrix.sum_apply]
    refine norm_sum_le_of_le _ fun k _ => ?_
    have : |(t k : ℝ)| ≤ B := by exact_mod_cast hB k
    simpa [aux_sym_7755, Nat.cast_natAbs, mul_comm] using mul_le_mul_of_nonneg_left this (abs_nonneg (D.L.c k i j : ℝ))
  generalize insert 0 (aux_sym_676 (ad D.L ℚ (aux_sym_7755 t))) = S at h st cd z hS
  obtain ⟨F, W, aux_sym_5737, aux_sym_1475, aux_sym_5369, aux_sym_4354, aux_sym_10335, aux_sym_4995⟩ := hc S _ cd st z hS
  obtain ⟨d, d0, dl, hd⟩ := h.den aux_decl_371 st (R := C * B) cd one_pos (fun i j => by simpa [eT, aux_sym_7836.aux_sym_3395] using aux_lem_21022 _) (by simpa using hS)
  have aux_sym_849 : F 0 = 1 := mul_left_cancel₀ (aux_sym_4354 0).1 (by rw [← aux_sym_10335 0 z 0 z (by rwa [add_zero]), add_zero, mul_one])
  obtain ⟨P, hP⟩ := aux_decl_478 aux_decl_371 st (Set.injOn_id _) (fun _ _ _ => rfl) fun σ b _ => aux_sym_5369 σ b
  obtain ⟨Q, hQ⟩ := aux_decl_478 aux_decl_371 st (F := fun b => (F b)⁻¹) (Set.injOn_id _) (fun _ _ _ => rfl) fun σ b _ => by rw [map_inv₀, aux_sym_5369]
  simp only [id] at hP hQ
  have aux_sym_7635 : aeval (ad D.L ℚ (aux_sym_7755 t)) Q * aeval (ad D.L ℚ (aux_sym_7755 t)) P = 1 := (map_mul _ _ _).symm.trans
    ((h.eq fun b m => by rw [map_mul, map_one, hP b m, hQ b m, inv_mul_cancel₀ (aux_sym_4354 b).1]).trans (map_one _))
  have aux_sym_4725 := mul_eq_one_comm.1 aux_sym_7635
  have hm := aux_lem_1673 h fun a aux_sym_9440 b aux_sym_9404 m => by rw [hP a aux_sym_9440, hP b aux_sym_9404, hP _ m, aux_sym_10335 a aux_sym_9440 b aux_sym_9404 m]
  have aux_sym_10730 : ∀ P : ℚ[X], aeval (0 : ℂ) P = 1 → aux_sym_4062 (aeval (ad D.L ℚ (aux_sym_7755 t)) P) *ᵥ y = y := fun P h =>
    (aeval_eq_of_poly_lem_5 aux_sym_5223 P).trans (by rw [aux_sym_9054 (r := 1) (by rwa [map_zero, map_one]), one_smul])
  have aux_sym_4684 : ∀ P : ℚ[X], (∀ b ∈ S, aux_decl_528 (W * aeval b P)) → ∀ i j, ((d * W : ℕ) * aeval (ad D.L ℚ (aux_sym_7755 t)) P i j).den = 1 := fun P h i j => by
    obtain ⟨z, hz⟩ := hd ((W : ℚ) • aeval (ad D.L ℚ (aux_sym_7755 t)) P) (fun b m => ⟨_, h b m, fun v e => by
      rw [map_smul, smul_mulVec, aeval_eq_of_poly_lem_5 e, mul_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]⟩) i j
    rw [Nat.cast_mul, mul_assoc, ← show (z : ℚ) = d * (W * _) from hz, Rat.den_intCast]
  refine ⟨_, d * W, ?_, ⟨mul_pos d0 aux_sym_5737, (aux_sym_1524 D y hy _ hm (det_ne_zero_of_left_inverse aux_sym_7635) (aux_sym_10730 P ((hP 0 z).trans aux_sym_849))).1.2.2, _,
    (aux_sym_1524 D y hy _ (hm.aux_decl_130 aux_sym_4725) (det_ne_zero_of_left_inverse aux_sym_4725) (aux_sym_10730 Q (by rw [hQ 0 z, aux_sym_849, inv_one]))).1.2.2, aux_sym_7635, aux_sym_4725, fun i j =>
    ⟨aux_sym_4684 P (fun b m => hP b m ▸ (aux_sym_4354 b).2.1) i j, aux_sym_4684 Q (fun b m => hQ b m ▸ (aux_sym_4354 b).2.2) j i⟩⟩, aeval_mem_adjoin_singleton ℚ _,
    fun m m0 => ?_⟩
  · rw [pow_mul]
    refine ((Nat.mul_le_mul dl aux_sym_1475).trans_eq (pow_add _ _ _).symm).trans (Nat.pow_le_pow_left ?_ _)
    rw [pow_succ]; exact le_trans (by nlinarith) (Nat.mul_le_mul_right _ (aux_le_lem_10351 _ B))
  obtain ⟨G, hG⟩ := aux_decl_478 aux_decl_371 st (F := id) (aux_sym_4995 m m0) (fun σ b _ => by rw [map_pow, aux_sym_5369]) fun _ _ _ => rfl
  have h_step_37178 : aeval (aeval (ad D.L ℚ (aux_sym_7755 t)) P ^ m) G = ad D.L ℚ (aux_sym_7755 t) := by
    rw [← map_pow, aeval_algHom_apply]
    exact (h.eq fun b aux_sym_9404 => by rw [← aeval_algHom_apply, map_pow, hP b aux_sym_9404, aeval_X]; exact hG b aux_sym_9404).trans (aeval_X _)
  refine ⟨Set.mem_of_eq_of_mem h_step_37178.symm (aeval_mem_adjoin_singleton ℚ _), fun a => ⟨fun e => ?_, fun e => ?_⟩⟩
  · rw [← h_step_37178, aeval_eq_of_poly_lem_2 (e.trans (one_smul ℚ a).symm), aux_sym_9054 (r := 0) (by simpa [aux_sym_849] using hG 0 z), zero_smul]
  · rw [← map_pow, aeval_eq_of_poly_lem_2 (e.trans (zero_smul ℚ a).symm), aux_sym_9054 (r := 1) (by simp [hP 0 z, aux_sym_849]), one_smul]

theorem den (sp : AuxNs5964.auxDef_13919) (aux_sym_1524 : AuxNs5964.detNormAevalDef) : auxDef_4243 := fun D => ⟨2 * D.n * D.n, fun 𝔱 x δ₀ δ N N' aux_sym_4537 h₀ h ⟨aux_sym_3759, _, A, _, hA, _⟩ l => by
  have a : ∀ δ, AuxNs742 D 𝔱 δ → (minpoly ℚ δ).Separable ∧ ∀ b ∈ aux_sym_676 δ, ‖b‖ = 1 := fun δ h =>
    have := aux_sym_1524 D x aux_sym_4537.1.1 δ h.1.1 h.2.1 ((aux_lem_31391 (W := LinearMap.eqLocus (toLin' (aux_sym_4062 δ)) LinearMap.id)).2
      (fun a m => (eq_of_matrix_lem_481 δ a).trans (congrArg aux_sym_8218 (h.2.2 a m))) aux_sym_4537.1.2.2)
    ⟨this.2.1, fun b m => this.2.2.1 b (mem_rootSet.2 ⟨aux_lem_8853 _, aeval_iff_lem_4.1 m⟩)⟩
  have aux_sym_10448 : ∀ {g : aux_sym_5046 D.n ℚ} {v : aux_sym_3583 D.n ℂ} {b : ℂ} (N : ℕ), aux_sym_8633 ℂ g *ᵥ v = b • v → aux_sym_8633 ℂ ((N : ℚ) • g) *ᵥ v = (N * b) • v :=
    fun N e => by rw [map_smul, smul_mulVec, e, mul_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  obtain ⟨s, u⟩ := a _ h₀
  obtain ⟨l1, aux_sym_1247⟩ := aux_sym_51 s h₀.2.2 l
  refine ⟨s, fun a => ⟨l1 a, h₀.2.2 a⟩, fun aux_sym_10678 i => ?_⟩
  obtain ⟨d, d0, dl, hd⟩ := (aux_lem_3426 s).den aux_decl_371 aux_lem_14485 (R := N) card_le_lem_426 aux_sym_3759 (fun i j => by
    have := congrArg (fun B : aux_sym_5046 D.n ℚ => (B i j : ℂ)) hA
    simp only [aux_sym_7836.aux_sym_3395, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at this
    exact this ▸ aux_lem_21022 _) fun b m => by
      obtain ⟨v, v0, e⟩ := complex_ne_zero_lem_53 m
      exact ⟨aux_lem_24688 (hA ▸ aux_lem_15630 A) (aux_sym_10448 N e) v0, by rw [norm_mul, u b m, mul_one, Complex.norm_natCast]⟩
  obtain ⟨δ₁, -, pl, -⟩ := sp D 𝔱 x aux_sym_4537
  have c : δ * δ₀ = δ₀ * δ := by
    obtain ⟨P, rfl⟩ := pl δ h
    obtain ⟨Q, rfl⟩ := pl δ₀ h₀
    rw [← map_mul, ← map_mul, mul_comm]
  have k : ∀ b ∈ aux_sym_676 δ₀, ∃ a : ℂ, aux_decl_528 (N' * a) ∧ ‖a‖ = 1 ∧ ∀ v, aux_sym_8633 ℂ δ₀ *ᵥ v = b • v → aux_sym_8633 ℂ δ *ᵥ v = a • v := fun b m => by
    obtain ⟨r, hr⟩ := aux_sym_1247 δ c h.2.2 b m
    obtain ⟨v, v0, e⟩ := complex_ne_zero_lem_53 m
    exact ⟨r, aux_lem_24688 i (aux_sym_10448 N' (hr v e)) v0, (a δ h).2 r ((aux_lem_3426 (a δ h).1).aux_sym_208 (hr v e) v0), hr⟩
  choose Z aux_sym_5944 using hd ((N' : ℚ) • δ) fun b m => (k b m).elim fun r hr => ⟨_, hr.1, fun v e => aux_sym_10448 N' (hr.2.2 v e)⟩
  choose Z' hZ' using hd ((N' : ℚ) • δ⁻¹) fun b m => (k b m).elim fun r hr => ⟨N' * r⁻¹, by
    rw [Complex.inv_eq_conj hr.2.1, ← map_natCast (starRingEnd ℂ), ← map_mul]
    exact map_isIntegral_int _ hr.1, fun v e => aux_sym_10448 N' (by
      rw [eq_inv_smul_iff₀ (norm_ne_zero_iff.1 (hr.2.1.trans_ne one_ne_zero)), ← mulVec_smul, ← hr.2.2 v e, mulVec_mulVec, ← map_mul,
        nonsing_inv_mul _ h.2.1.isUnit, map_one, one_mulVec])⟩
  refine ⟨d, dl, mul_pos d0 aux_sym_10678, h.2.1, of Z, of Z', Matrix.ext fun i j => (aux_sym_5944 i j).trans ?_, Matrix.ext fun i j => (hZ' i j).trans ?_⟩ <;>
  simp [mul_assoc]⟩

end aux_sym_6671.aux_sym_4504.H
