import Proofs.IntermediateField.IntermediateFieldPolyMatrix40
import Proofs.Complex.ComplexFinsetCardIff

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs5718
open aux_sym_6671 aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_4504.H Polynomial Finset

def aux_sym_801 (k : ℕ) : ℕ := (2 * AuxNs4390.K k + 1) ^ k * (AuxNs4390.K k * AuxNs4390.K k)
def aux_sym_9789 (k : ℕ) : ℕ := (3 * (k * k * (k * (aux_sym_801 k + aux_sym_801 k))) + 1 + 1) * aux_sym_801 k * k
def aux_sym_10075 (n C : ℕ) : ℕ := (C + 1 + 1) * (2 * (n + 1) * (n + 1) + aux_sym_9789 (n + 1))
theorem aux_sym_10904 (k : ℕ) : ∀ S : Finset ℂ, S.card ≤ k → AuxStruct23 S → 0 ∈ S → ∃ e : ℂ → ℂ → ℤ, (∀ a b, |e a b| ≤ aux_sym_801 k) ∧
    (∀ a ∈ S, ∀ b ∈ S, a + b ∈ S → ∀ c, e (a + b) c = e a c + e b c) ∧ (∀ (σ : ℂ ≃+* ℂ) a b, e (σ a) (σ b) = e a b) ∧
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∃ c ∈ S, c ≠ 0 ∧ e a c ≠ e b c := by
  classical
  have hK := AuxNs4390.aux_le_lem_6935 k
  rw [aux_sym_801]
  generalize AuxNs4390.K k = K at hK ⊢
  intro S c st z
  let V := (Fintype.piFinset fun _ : S => Icc (-K : ℤ) K).filter (aux_sym_7833 Subtype.val)
  have aux_sym_6617 : ∀ v, v ∈ V ↔ (∀ a, |v a| ≤ K) ∧ aux_sym_7833 Subtype.val v := fun v => by
    simp only [V, mem_filter, Fintype.mem_piFinset, mem_Icc, abs_le]
  let u : (S → ℤ) → ℂ → ℤ := fun v a => if h : a ∈ S then v ⟨a, h⟩ else 0
  have hu : ∀ v a (h : a ∈ S), u v a = v ⟨a, h⟩ := fun v a h => dite_eq_left h
  have ub : ∀ v ∈ V, ∀ a, |u v a| ≤ K := fun v m a => by
    by_cases h : a ∈ S
    · rw [hu v a h]; exact ((aux_sym_6617 v).1 m).1 _
    · simp [u, h]
  refine ⟨fun a b => ∑ v ∈ V, u v a * u v b, fun a b => ?_, fun a aux_sym_9440 b aux_sym_9404 m c => ?_, fun σ a b => ?_, fun a aux_sym_9440 b aux_sym_9404 ne => ?_⟩
  · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ ((K : ℤ) * K) fun v m => ?_).trans ?_)
    · rw [abs_mul]; exact mul_le_mul (ub v m a) (ub v m b) (abs_nonneg _) K.cast_nonneg
    · have : V.card ≤ (2 * K + 1) ^ k := (card_filter_le _ _).trans (by
        rw [Fintype.card_piFinset, prod_const, Int.card_Icc, card_univ, Fintype.card_coe]
        exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) c))
      rw [nsmul_eq_mul, Nat.cast_mul, Nat.cast_mul K]
      exact mul_le_mul_of_nonneg_right (Int.ofNat_le.2 this) (mul_self_nonneg _)
  · rw [← sum_add_distrib]
    exact sum_congr rfl fun v mv => by rw [← add_mul, hu v a aux_sym_9440, hu v b aux_sym_9404, hu v _ m, ((aux_sym_6617 v).1 mv).2 _ _ ⟨_, m⟩ rfl]
  · let g : S ≃ S := σ.toEquiv.subtypeEquiv (st σ)
    have e : ∀ v a, u v (σ a) = u (v ∘ g) a := fun v a => by
      by_cases h : a ∈ S
      · rw [hu _ _ h, hu _ _ ((st σ a).1 h)]; rfl
      · simp only [u, dite_eq_right h, dite_eq_right (mt (st σ a).2 h)]
    refine sum_bijective (· ∘ g) g.bijective.comp_right (fun v => ?_) fun v _ => by rw [e, e]
    rw [aux_sym_6617, aux_sym_6617, g.surjective.forall, aux_sym_7833, g.surjective.forall₃]
    exact and_congr_right fun _ => forall₃_congr fun a b c => imp_congr_left
      (show σ a + σ b = σ c ↔ _ by rw [← map_add, σ.injective.eq_iff])
  · by_contra! h
    have h0 : ∀ c ∈ S, ∑ v ∈ V, u v a * u v c = ∑ v ∈ V, u v b * u v c := fun c m => by
      by_cases c0 : c = 0
      · refine sum_congr rfl fun v mv => ?_
        have := ((aux_sym_6617 v).1 mv).2 ⟨c, m⟩ ⟨c, m⟩ ⟨c, m⟩ (by simp [c0])
        rw [hu v c m, show v ⟨c, m⟩ = 0 by omega, mul_zero, mul_zero]
      · exact h c m c0
    obtain ⟨v, h1, h2, h3⟩ := hK S (by simpa using c) Subtype.val ⟨a, aux_sym_9440⟩ ⟨b, aux_sym_9404⟩ ne
    have : ∑ v ∈ V, (u v a - u v b) * (u v a - u v b) = 0 := by
      simp only [mul_sub, sub_mul, sum_sub_distrib, h0 a aux_sym_9440, h0 b aux_sym_9404, sub_self]
    have := (sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).1 this v ((aux_sym_6617 v).2 ⟨h1, h2⟩)
    rw [mul_self_eq_zero, sub_eq_zero, hu _ _ aux_sym_9440, hu _ _ aux_sym_9404] at this
    exact h3 this
theorem aux_sym_216 (fx : aux_sym_4831) (k : ℕ) : ∀ (S : Finset ℂ) (R : ℕ), S.card ≤ k → AuxStruct23 S → 0 ∈ S → (∀ b ∈ S, aux_decl_528 b ∧ ‖b‖ ≤ R) →
    ∃ (F : ℂ → ℂ) (W : ℕ), 0 < W ∧ W ≤ (R + 2) ^ aux_sym_9789 k ∧ (∀ (σ : ℂ ≃+* ℂ) b, σ (F b) = F (σ b)) ∧
      (∀ b, F b ≠ 0 ∧ aux_decl_528 (W * F b) ∧ aux_decl_528 (W * (F b)⁻¹)) ∧ (∀ a ∈ S, ∀ b ∈ S, a + b ∈ S → F (a + b) = F a * F b) ∧
      ∀ m, 0 < m → Set.InjOn (F · ^ m) S := by
  classical
  have hE := aux_sym_10904 k
  rw [aux_sym_9789]
  generalize aux_sym_801 k = E at hE ⊢
  intro S R c st z hS
  generalize hM : k * k * (k * (E + E)) = M
  obtain ⟨e, e1, e2, aux_sym_7858, aux_sym_755⟩ := hE S c st z
  let Q : ℂ[X] := ∏ x ∈ S.offDiag, (up S (e x.1 - e x.2) - up S (e x.2 - e x.1))
  have dg : ∀ a b, (up S (e a - e b)).natDegree ≤ k * (E + E) := fun a b => (poly_card_le_of_complex_lem (E := E + E) fun c => by
    have := abs_le.1 (e1 a c); have := abs_le.1 (e1 b c); simp only [Pi.sub_apply]; omega).trans (Nat.mul_le_mul_right _ c)
  have aux_sym_9284 : Q ≠ 0 := prod_ne_zero_iff.2 fun x m => sub_ne_zero.2 (by
    obtain ⟨c, m, c0, ne⟩ := aux_sym_755 _ (mem_offDiag.1 m).1 _ (mem_offDiag.1 m).2.1 (mem_offDiag.1 m).2.2
    rcases ne.lt_or_gt with l | l
    · exact (ne_of_complex_lem_3 m c0 (sub_pos.2 l) (sub_nonpos.2 l.le)).symm
    · exact ne_of_complex_lem_3 m c0 (sub_pos.2 l) (sub_nonpos.2 l.le))
  have aux_sym_3956 : Q.natDegree ≤ M := (natDegree_prod_le _ _).trans ((sum_le_card_nsmul _ _ _ fun x _ =>
    (natDegree_sub_le _ _).trans (max_le (dg _ _) (dg _ _))).trans (hM ▸ Nat.mul_le_mul_right _
      (by rw [offDiag_card]; exact (Nat.sub_le _ _).trans (Nat.mul_le_mul c c))))
  obtain ⟨s, sl, hs⟩ : ∃ s ≤ M, Q.eval ↑(3 * s) ≠ 0 := by
    by_contra! h
    refine aux_sym_9284 (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Q ((range (M + 1)).image fun s => (3 * s : ℕ))
      (forall_mem_image.2 fun s m => h s (Nat.lt_succ_iff.1 (mem_range.1 m))) ?_)
    rw [card_image_of_injective _ fun a b h => by simpa using h, card_range]; omega
  let u : ℂ → ℂ := fun c => 1 + c * (3 * s : ℕ)
  have aux_sym_10939 : ∀ c ∈ S, u c ∈ aux_sym_8256 := fun c m => by
    have := (hS c m).1.mul (aux_lem_16001 s)
    change aux_decl_528 _; convert this using 1; simp only [u]; push_cast; ring
  have u0 := fun c m => aux_ne_zero_lem_43 (aux_sym_10939 c m)
  have us : ∀ (σ : ℂ ≃+* ℂ) c, σ (u c) = u (σ c) := fun σ c => by simp only [u, map_add, map_one, map_mul, map_natCast]
  have ev : ∀ d, (up S d).eval ↑(3 * s) = ∏ c ∈ S, u c ^ (d c).toNat := fun d => by
    simp only [u, up, eval_prod, eval_pow, eval_add, eval_one, eval_mul, eval_C, eval_X]
  have aux_sym_838 : ∀ d : ℂ → ℕ, ∏ c ∈ S, u c ^ d c ∈ aux_sym_8256 := fun d => prod_mem fun c m => pow_mem (aux_sym_10939 c m) _
  obtain ⟨W, aux_sym_5737, hW, aux_sym_10936⟩ := norm_lt_of_ring_hom_complex_lem fx (fun σ => st.aux_decl_100 σ fun b _ => by rw [map_pow, us]) (aux_lem_21305 (aux_sym_838 fun _ => E)) (aux_ne_zero_lem_43 (aux_sym_838 _))
  have it : ∀ d : ℂ → ℤ, (∀ c, |d c| ≤ E) → aux_decl_528 (W * ∏ c ∈ S, u c ^ d c) := fun d h => aux_sym_10936 _ (by
    convert aux_lem_21305 (aux_sym_838 fun c => (E + d c).toNat) using 1
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun c m => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (u0 c m), Int.toNat_of_nonneg (by have := abs_le.1 (h c); omega)])
  have aux_sym_849 : ∀ a, ∏ c ∈ S, u c ^ e a c ≠ 0 := fun a => prod_ne_zero_iff.2 fun c m => zpow_ne_zero _ (u0 c m)
  refine ⟨fun a => ∏ c ∈ S, u c ^ e a c, W, aux_sym_5737, ?_, fun σ b => st.aux_decl_100 σ fun c _ => by rw [map_zpow₀, us, aux_sym_7858],
    fun b => ⟨aux_sym_849 b, it _ (e1 b), ?_⟩, fun a aux_sym_9440 b aux_sym_9404 m => ?_, fun m m0 a aux_sym_9440 b aux_sym_9404 h => by_contra fun ne => ?_⟩
  · have b : 1 + R * (3 * s) ≤ (R + 2) ^ (3 * M + 1 + 1) := by
      rw [pow_succ]; exact le_trans (by nlinarith) (Nat.mul_le_mul_right _ (aux_le_lem_10351 _ R))
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ c))
    rw [← Nat.cast_le (α := ℝ), hW, norm_prod, pow_mul, ← prod_const, Nat.cast_prod]
    refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun c m => ?_
    rw [norm_pow, pow_mul, Nat.cast_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (le_trans ?_ (Nat.cast_le.2 b))) _
    rw [norm_one, norm_mul, Complex.norm_natCast, Nat.cast_add, Nat.cast_one, Nat.cast_mul R]
    gcongr; exact (hS c m).2
  · simpa only [zpow_neg, prod_inv_distrib] using it (fun c => -e b c) fun c => (abs_neg _).trans_le (e1 b c)
  · rw [← prod_mul_distrib]
    exact prod_congr rfl fun c aux_sym_9701 => by rw [e2 a aux_sym_9440 b aux_sym_9404 m, zpow_add₀ (u0 c aux_sym_9701)]
  · refine hs ((eval_prod _ _ _).trans (prod_eq_zero (i := (a, b)) (mem_offDiag.2 ⟨aux_sym_9440, aux_sym_9404, ne⟩) ?_))
    rw [eval_sub, ev, ev, sub_eq_zero]
    refine eq_of_complex_lem_91 fx (aux_sym_838 _) (aux_sym_838 _) m0 ((div_pow _ _ _).trans ((div_eq_one_iff_eq (pow_ne_zero _ (aux_sym_849 b))).2 h)) ?_
    rw [← prod_div_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun c aux_sym_9701 => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (u0 c aux_sym_9701), ← zpow_add₀ (u0 c aux_sym_9701)]
    congr 1; simp only [Pi.sub_apply]; omega
open Matrix AuxStruct54 aux_sym_6671.L
theorem aux_sym_153 (aux_sym_1524 : AuxNs5964.detNormAevalDef) (D : AuxStruct54) {C : ℕ} (hC : ∀ i, ∑ j, ∑ k, (D.L.c k i j).natAbs ≤ C) : ∀ y ∈ D.X, ∀ (t : aux_sym_3583 D.n ℤ) (B : ℕ),
    (∀ i, |t i| ≤ B) → ad D.L ℝ y *ᵥ aux_sym_8218 (aux_sym_7755 t) = 0 → ∃ θ, ∃ N ≤ (B + 2) ^ aux_sym_10075 D.n C, aux_sym_4504.aux_sym_4578 D t θ N := by
  classical
  have hc := aux_sym_216 aux_decl_371 (D.n + 1)
  rw [aux_sym_10075]
  generalize aux_sym_9789 (D.n + 1) = c at hc ⊢
  intro y hy t B hB e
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
    refine le_trans ?_ (Nat.cast_le.2 (Nat.mul_le_mul_right B (hC i)))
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

end aux_sym_4729.AuxNs5718
