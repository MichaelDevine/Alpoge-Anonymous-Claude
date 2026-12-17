import Proofs.MvPolynomial.MvpolyMatrixRingHom11

namespace AuxNs4304

open AuxNs2092.K Matrix SchemeGaloisNs MvPolynomial AuxNs852

variable {K : AuxStruct297} {e : aux_sym_4014 →+* ℂ} {g q k m m' d n n' : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C']
  {Y : AuxNs852 g q m C (aux_sym_34 (e '' K))} {Y' : AuxNs852 g q m' C' (aux_sym_34 (e '' K))} {c : AuxNs5881 g k m}
  {c' : AuxNs5881 g k m'}

private theorem aux_lem_3257 {R R' κ I : Type} [Field R] [Field R'] [Fintype κ] (φ : R →+* R') (P : I → Prop)
    (A : κ → I → R) (r : κ → R) {x : κ → R'} (hx : ∀ i, P i → ∑ j, x j * φ (A j i) = 0)
    (h : ∑ j, x j * φ (r j) ≠ 0) : ∃ y : κ → R, (∀ i, P i → ∑ j, y j * A j i = 0) ∧ ∑ j, y j * r j ≠ 0 := by
  by_contra! ne
  refine h ((aux_sym_4240.K.aux_sym_7618.of_ring_hom_lem φ P A _).2 (fun y hy => ?_) x hx)
  simpa only [map_sum, map_mul, map_zero] using congrArg φ (ne y hy)

private theorem sum_eq_lem_549 {R α β : Type} [Field R] [Fintype α] [DecidableEq α] [Fintype β] (x : α × β → R) (i : α)
    (f : β → R) : ∑ j, x j * (if j.1 = i then f j.2 else 0) = ∑ μ, x (i, μ) * f μ := by
  simp [Fintype.sum_prod_type_right]

private theorem aux_ne_zero_lem_1176 (k₀ : k ≠ 0) : aux_sym_608 g k ≠ 0 := by
  unfold aux_sym_608 auxDef_1742
  positivity

private theorem aux_lem_9818 {s : ℕ} (hs : s ≠ 0) (x : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ (l : aux_sym_6119 (Fin g) s) (t : (Fin g → ℤ) × (Fin g → ℤ)), aux_sym_6445.up l = x + s • t := by
  have := NeZero.mk hs
  obtain ⟨r, hr⟩ := aux_sym_6445.aux_sym_27 (m := s) x
  obtain ⟨t, ht⟩ := hr 0
  rw [show aux_sym_6445.up (0 : aux_sym_6119 (Fin g) s) = 0 from rfl, zero_add, zero_add, natCast_zsmul] at ht
  exact ⟨r, -t, by rw [ht, smul_neg, add_neg_cancel_right]⟩

private theorem aux_eq_lem_15876 (l : auxDef_13180 g k) :
    auxDef_4250 l = ((16 * aux_sym_608 g k : ℕ) : ℝ)⁻¹ • aux_sym_5846 (aux_sym_6445.up l) := by
  rw [auxDef_4250, aux_decl_185, smul_smul, Nat.cast_mul, mul_inv, Nat.cast_ofNat]

private theorem aux_eq_lem_7950 (k₀ : k ≠ 0) (l : auxDef_13180 g k) : ∃ l' : auxDef_13180 g k,
    (∃ t, aux_sym_6445.up l' = 2 • (aux_sym_6445.up l + (8 * k * aux_sym_608 g k) • t)) ∧ ∀ {m C} [AddCommGroup C] {Γ}
      (Y : AuxNs852 g q m C Γ), q ∣ k → Y.cover.map (auxDef_4250 l') = Y.cover.map (2 • auxDef_4250 l) := by
  obtain ⟨l', t, h⟩ := aux_lem_9818 (s := 16 * k * aux_sym_608 g k)
    (by have := aux_ne_zero_lem_1176 (g := g) k₀; positivity) (2 • aux_sym_6445.up l)
  refine ⟨l', ⟨t, ?_⟩, fun Y hq => ?_⟩
  · rw [h, smul_add, smul_smul, ← mul_assoc, ← mul_assoc, show 2 * 8 = 16 from rfl]
  · rw [aux_eq_lem_3113 k₀ hq h, aux_eq_lem_15876, two_smul, two_smul, aux_sym_6445.aux_lem_8507, smul_add]

variable {U : V (Fin g) ≃ₗ[ℝ] V (Fin g)}

private theorem AuxNs852.AuxNs6401.congr {U : V (Fin g) →ₗ[ℝ] V (Fin g)} (h : Y.AuxNs6401 Y' U) {a b : V (Fin g)}
    (e : Y.cover.map a = Y.cover.map b) : Y'.cover.map (U a) = Y'.cover.map (U b) := by
  rw [← sub_eq_zero, ← map_sub] at e ⊢
  rw [← map_sub]
  exact h.kernel _ e

private theorem AuxNs852.AuxNs6401.aux_lem_143 {U : V (Fin g) →ₗ[ℝ] V (Fin g)} (h : Y.AuxNs6401 Y' U) {a : V (Fin g)} {r : ℕ}
    (e : r • Y.cover.map a = 0) : r • Y'.cover.map (U a) = 0 := by
  rw [← map_nsmul] at e ⊢
  rw [← map_nsmul]
  exact h.kernel _ e

variable (Y Y') in
private def aux_sym_1882 (k : ℕ) (U : V (Fin g) →ₗ[ℝ] V (Fin g)) : Set (auxDef_13180 g k × auxDef_13180 g k) :=
  {p | (16 * aux_sym_608 g k) • Y.cover.map (auxDef_4250 p.1) = 0 ∧
    Y'.cover.map (U (auxDef_4250 p.1)) = Y'.cover.map (auxDef_4250 p.2)}

private theorem aux_eq_lem_8498 (h : Y.AuxNs6401 Y' U) (h' : Y'.AuxNs6401 Y U.symm) :
    Prod.swap ⁻¹' aux_sym_1882 Y Y' k U = aux_sym_1882 Y' Y k U.symm := Set.ext fun _ =>
  ⟨fun hp => ⟨hp.2 ▸ h.aux_lem_143 hp.1, by simpa using (h'.congr hp.2).symm⟩,
    fun hp => ⟨hp.2 ▸ h'.aux_lem_143 hp.1, by simpa using (h.congr hp.2).symm⟩⟩

private theorem of_linear_map_lem_19 (v : c.AuxNs91 K n) (dvd : q ∣ k) (t : Y.AuxNs1323 e c) (t' : Y'.AuxNs1323 e c')
    {U : V (Fin g) →ₗ[ℝ] V (Fin g)} (h : Y.AuxNs6401 Y' U) (aux_sym_4531 : ∃ G, Y.auxDef_8468 Y' d (Y.aux_sym_38 Y' U) G) :
    c.AuxNs2020 c' q d (aux_sym_1882 Y Y' k U) := by
  have k₀ := v.ne_zero
  have M₀ := aux_ne_zero_lem_1176 (g := g) k₀
  refine ⟨fun l ⟨x, hx⟩ => ?_, ?_⟩
  · have z : (16 * aux_sym_608 g k) • Y.cover.map (auxDef_4250 l) = 0 := by
      rw [← map_nsmul, aux_eq_lem_15876, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (by positivity), hx,
        show aux_sym_5846 (q • x) = q • aux_sym_5846 x from map_nsmul (auxDef_1591 g) q x]
      exact Y.cover.exponent x
    obtain ⟨l', hl'⟩ := aux_eq_lem_2657 k₀ dvd (h.aux_lem_143 z)
    exact ⟨l', z, hl'.symm⟩
  obtain ⟨G, hG, ⟨i₀, h₀⟩, send⟩ := aux_sym_4531
  choose w hw using fun i => AuxNs6881 (hG i)
  have := NeZero.mk (show 16 * k * aux_sym_608 g k ≠ 0 by positivity)
  have origin : ∀ i, Y.aux_sym_9165 0 i = e (c.origin i) := fun i => by
    rw [← (v.zero 0 rfl).1 i, ← t.aux_sym_9165, aux_eq_lem_15876, show aux_sym_6445.up (0 : auxDef_13180 g k) = 0 from rfl,
      aux_sym_6445.aux_eq_zero_lem_1117, smul_zero]
  obtain ⟨y, hy, y₀⟩ := aux_lem_3257 e (fun z : _ × Fin m' × Fin m' => z.1 ∈ aux_sym_1882 Y Y' k U)
    (fun (j : Fin m' × (Fin d → Fin m)) z =>
      (if j.1 = z.2.1 then (∏ s, c.value (j.2 s) z.1.1) * c'.value z.2.2 z.1.2 else 0) -
        if j.1 = z.2.2 then (∏ s, c.value (j.2 s) z.1.1) * c'.value z.2.1 z.1.2 else 0)
    (fun j => if j.1 = i₀ then ∏ s, c.origin (j.2 s) else 0) (x := fun j => w j.1 j.2)
    (fun ⟨p, i, j⟩ hp => by
      obtain ⟨a, ha⟩ := send (auxDef_4250 p.1) (auxDef_4250 p.2) ⟨_, Prod.ext rfl hp.2⟩
      simp only [hw, t.aux_sym_9165, t'.aux_sym_9165] at ha
      simp only [map_sub, apply_ite e, map_zero, map_mul, map_prod, mul_sub, Finset.sum_sub_distrib]
      rw [sum_eq_lem_549 _ i fun μ : Fin d → Fin m => (∏ s, e (c.value (μ s) p.1)) * e (c'.value j p.2),
        sum_eq_lem_549 _ j fun μ : Fin d → Fin m => (∏ s, e (c.value (μ s) p.1)) * e (c'.value i p.2)]
      simp only [← mul_assoc, ← Finset.sum_mul, ha]
      ring)
    (by
      simp only [apply_ite e, map_zero, map_prod, ← origin]
      rwa [sum_eq_lem_549 _ i₀ fun μ : Fin d → Fin m => ∏ s, Y.aux_sym_9165 0 (μ s), ← hw])
  refine ⟨fun i μ => y (i, μ), ⟨i₀, by rwa [sum_eq_lem_549 _ i₀ fun μ : Fin d → Fin m => ∏ s, c.origin (μ s)] at y₀⟩,
    fun p hp i j => ?_⟩
  have z := hy (p, i, j) hp
  simp only [mul_sub, Finset.sum_sub_distrib] at z
  rw [sum_eq_lem_549 _ i fun μ : Fin d → Fin m => (∏ s, c.value (μ s) p.1) * c'.value j p.2,
    sum_eq_lem_549 _ j fun μ : Fin d → Fin m => (∏ s, c.value (μ s) p.1) * c'.value i p.2, sub_eq_zero] at z
  simpa only [← mul_assoc, ← Finset.sum_mul] using z

private theorem aux_lem_10862 (t : Y.AuxNs1323 e c) {s : RingAut aux_sym_4014} {σ : SchemeGaloisNs.aux_sym_34 (e '' K)}
    (hσ : ∀ a, σ.1 (e a) = e (s a)) {l l' : auxDef_13180 g k}
    (h : Y.action σ (Y.cover.map (auxDef_4250 l)) = Y.cover.map (auxDef_4250 l')) : c.aux_sym_9908 s l l' := by
  obtain ⟨a, ha⟩ := complex_iff_lem_9.1 h
  simp only [t.aux_sym_9165, hσ] at ha
  exact fun i j => e.injective (by rw [map_mul, map_mul, ha, ha, mul_right_comm])

theorem AuxNs5881.of_linear_map_lem_5 (v : c.AuxNs91 K n) (v' : c'.AuxNs91 K n') (dvd : q ∣ k) (t : Y.AuxNs1323 e c)
    (t' : Y'.AuxNs1323 e c') {U : V (Fin g) ≃ₗ[ℝ] V (Fin g)} (h : Y.AuxNs6401 Y' U) (h' : Y'.AuxNs6401 Y U.symm)
    (aux_sym_4531 : ∃ G, Y.auxDef_8468 Y' d (Y.aux_sym_38 Y' U) G) (h_step_28288 : ∃ G, Y'.auxDef_8468 Y d (Y'.aux_sym_38 Y U.symm) G) :
    c.aux_decl_673 c' K q d := by
  have k₀ := v.ne_zero
  have M₀ := aux_ne_zero_lem_1176 (g := g) k₀
  have := NeZero.mk (show 16 * k * aux_sym_608 g k ≠ 0 by positivity)
  refine ⟨aux_sym_1882 Y Y' k U, ⟨0, ?_, rfl, rfl⟩, fun p hp => ?_, fun s p hp => ?_, of_linear_map_lem_19 v dvd t t' h aux_sym_4531, ?_⟩
  · have z : auxDef_4250 (0 : auxDef_13180 g k) = 0 := by
      rw [aux_eq_lem_15876, show aux_sym_6445.up (0 : auxDef_13180 g k) = 0 from rfl, aux_sym_6445.aux_eq_zero_lem_1117, smul_zero]
    simp [aux_sym_1882, z]
  · obtain ⟨l, h₁, h₂⟩ := aux_eq_lem_7950 (q := q) k₀ p.1
    obtain ⟨l', k₁, k₂⟩ := aux_eq_lem_7950 (q := q) k₀ p.2
    refine ⟨(l, l'), ⟨?_, ?_⟩, h₁, k₁⟩
    · rw [h₂ Y dvd, map_nsmul, smul_comm, hp.1, smul_zero]
    · rw [h.congr (h₂ Y dvd), k₂ Y' dvd, map_nsmul, map_nsmul, map_nsmul, hp.2]
  · obtain ⟨σ, hσ⟩ := aux_sym_2950.T.complex_eq_of_ring_hom_lem_21 e s.1
    let τ : SchemeGaloisNs.aux_sym_34 (e '' K) := ⟨σ, by
      rintro _ ⟨z, hz, rfl⟩
      rw [hσ, s.2 z hz]⟩
    have z : (16 * aux_sym_608 g k) • Y.action τ (Y.cover.map (auxDef_4250 p.1)) = 0 := by
      rw [← map_nsmul, hp.1, map_zero]
    obtain ⟨l, hl⟩ := aux_eq_lem_2657 k₀ dvd z
    obtain ⟨l', hl'⟩ := aux_eq_lem_2657 k₀ dvd (h.aux_lem_143 (hl ▸ z))
    have act := h.action τ (16 * aux_sym_608 g k) _ _ (by positivity) ((map_nsmul _ _ _).trans hp.1) hl.symm
    exact ⟨(l, l'), ⟨hl ▸ z, hl'.symm⟩, aux_lem_10862 t hσ hl.symm,
      aux_lem_10862 t' hσ (by rw [← hp.2, act, hl'])⟩
  · rw [aux_eq_lem_8498 h h']
    exact of_linear_map_lem_19 v' dvd t' t h' h_step_28288

end AuxNs4304
