import Proofs.MvPolynomial.MvpolyMatrixRingHom11

namespace AuxNs4304

open AuxNs2092.K Matrix SchemeGaloisNs MvPolynomial AuxNs852

variable {K : AuxStruct297} {e : aux_sym_4014 →+* ℂ} {g q k m m' d n n' : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C']
  {Y : AuxNs852 g q m C (aux_sym_34 (e '' K))} {Y' : AuxNs852 g q m' C' (aux_sym_34 (e '' K))} {c : AuxNs5881 g k m}
  {c' : AuxNs5881 g k m'}

theorem AuxNs5881.AuxNs442.symm {S} (h : c.AuxNs442 c' K q d S) : c'.AuxNs442 c K q d (Prod.swap ⁻¹' S) := by
  obtain ⟨⟨p, hp, z₁, z₂⟩, double, aux_sym_940, forward, backward⟩ := h
  refine ⟨⟨p.swap, hp, z₂, z₁⟩, fun p hp => ?_, fun s p hp => ?_, backward, forward⟩
  · obtain ⟨p', hp', u, v⟩ := double _ hp
    exact ⟨p'.swap, hp', v, u⟩
  · obtain ⟨p', hp', u, v⟩ := aux_sym_940 s _ hp
    exact ⟨p'.swap, hp', v, u⟩

private theorem aux_eq_lem_15876 (l : auxDef_13180 g k) :
    auxDef_4250 l = ((16 * aux_sym_608 g k : ℕ) : ℝ)⁻¹ • aux_sym_5846 (aux_sym_6445.up l) := by
  rw [auxDef_4250, aux_decl_185, smul_smul, Nat.cast_mul, mul_inv, Nat.cast_ofNat]

private theorem aux_eq_zero_lem_181 {l : auxDef_13180 g k} (h : aux_sym_6445.up l = 0) : auxDef_4250 l = 0 := by
  rw [aux_eq_lem_15876, h, aux_sym_6445.aux_eq_zero_lem_1117, smul_zero]

private theorem aux_eq_lem_11839 (k₀ : k ≠ 0) (hq : q ∣ k) {l l' : auxDef_13180 g k}
    (h : ∃ t, aux_sym_6445.up l' = 2 • (aux_sym_6445.up l + (8 * k * aux_sym_608 g k) • t)) :
    Y.cover.map (auxDef_4250 l') = 2 • Y.cover.map (auxDef_4250 l) := by
  obtain ⟨t, h⟩ := h
  rw [aux_eq_lem_3113 k₀ hq (x := 2 • aux_sym_6445.up l) (t := t) (by rw [h, smul_add, smul_smul]; congr 2; ring), ← map_nsmul,
    aux_eq_lem_15876, smul_comm 2, show aux_sym_5846 (2 • aux_sym_6445.up l) = 2 • aux_sym_5846 (aux_sym_6445.up l) from map_nsmul (auxDef_1591 g) 2 _]

private theorem aux_eq_lem_10613 (t : Y.AuxNs1323 e c) {σ : SchemeGaloisNs.aux_sym_34 (e '' K)} {s : RingAut aux_sym_4014}
    (hs : ∀ x, σ.1 (e x) = e (s x)) {l l' : auxDef_13180 g k} (h : c.aux_sym_9908 s l l') :
    Y.action σ (Y.cover.map (auxDef_4250 l)) = Y.cover.map (auxDef_4250 l') :=
  complex_iff_lem_9.2 ((aux_iff_lem_1584 (aux_ne_zero_lem_1044 _)).2 fun i j => by
    simp only [t.aux_sym_9165, hs, ← map_mul, h i j])

private theorem aux_lem_33279 {R : ℕ} (k₀ : k ≠ 0) (dvd : q * q * R.factorial ∣ k) {S : Set C}
    (h : ∀ l : auxDef_13180 g k, (∃ t, aux_sym_6445.up l = q • t) → Y.cover.map (auxDef_4250 l) ∈ S) : Y.IsDense R S := by
  intro r hr Q hQ zero a
  have hq : q ∣ k := (dvd_mul_of_dvd_left (dvd_mul_right q q) _).trans dvd
  have M₀ : aux_sym_608 g k ≠ 0 := by
    unfold aux_sym_608 auxDef_1742
    positivity
  have := NeZero.mk (mul_ne_zero (mul_ne_zero (by decide : 16 ≠ 0) k₀) M₀)
  obtain ⟨u, hu⟩ := dvd
  have hM : aux_sym_608 g k = q * (16 * q * R.factorial * (u * auxDef_1742 g (16 * k))) := by
    rw [aux_sym_608]
    nth_rw 1 [hu]
    ring
  suffices (fun x => eval (Y.ψ · x) Q) = 0 from congrFun this (16 • a)
  by_contra F₀
  obtain ⟨l, hl⟩ := (AuxNs6166.eval (w := 1) (x := fun x i => Y.ψ i x)
    (fun i => (Y.aux_sym_2293.isTheta i).aux_lem_157) hQ).aux_ne_zero_lem_673 Y.cover.aux_sym_5808 (Even.mul_right (by decide) q)
    (right_ne_zero_of_mul (hM ▸ M₀)) (dvd_mul_right _ _) hr F₀
  obtain ⟨b, hb⟩ := aux_sym_6445.aux_sym_27 (m := 16 * k * aux_sym_608 g k) (q • l)
  obtain ⟨l', hl'⟩ := hb 0
  have hb : aux_sym_6445.up b = q • l + (16 * k * aux_sym_608 g k) • (-l') := by
    rw [zero_add b, show aux_sym_6445.up (0 : auxDef_13180 g k) = 0 by ext <;> simp [aux_sym_6445.up], zero_add, natCast_zsmul] at hl'
    rw [hl', smul_neg, add_neg_cancel_right]
  have := zero _ (aux_eq_lem_3113 (Y := Y) k₀ hq hb ▸ h b (hq.elim fun v aux_sym_6589 => ⟨l + (16 * v * aux_sym_608 g k) • (-l'), by
    rw [hb, smul_add, smul_smul]
    nth_rw 1 [aux_sym_6589]
    congr 2
    ring⟩))
  refine hl (Eq.trans ?_ this)
  have q₀ : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Y.cover.ne_zero
  congr 2
  funext i
  rw [aux_sym_9165, show aux_sym_5846 (q • l) = q • aux_sym_5846 l from map_nsmul (auxDef_1591 g) q l, ← Nat.cast_smul_eq_nsmul ℝ,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul, aux_decl_185, hM]
  congr 2
  push_cast
  field_simp

theorem AuxNs5881.AuxNs442.aux_lem_15993 {S} (h : c.AuxNs442 c' K q d S) (v : c.AuxNs91 K n)
    (dvd : q * q * (auxDef_4401 g q d).factorial ∣ k) (t : Y.AuxNs1323 e c) (t' : Y'.AuxNs1323 e c') :
    Y.AuxNs1349 Y' d ((fun p => (Y.cover.map (auxDef_4250 p.1), Y'.cover.map (auxDef_4250 p.2))) '' S) := by
  have hq : q ∣ k := (dvd_mul_of_dvd_left (dvd_mul_right q q) _).trans dvd
  obtain ⟨⟨o, ho, z₁, z₂⟩, double, aux_sym_940, ⟨aux_sym_7090, G, ⟨i₀, G₀⟩, hG⟩, -⟩ := h
  refine ⟨⟨o, ho, by simp [aux_eq_zero_lem_181, z₁, z₂]⟩, ?_, fun σ => ?_, aux_lem_33279 v.ne_zero dvd fun l hl => ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨p', hp', u, w⟩ := double p hp
    exact ⟨p', hp', Prod.ext (aux_eq_lem_11839 v.ne_zero hq u) (aux_eq_lem_11839 v.ne_zero hq w)⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨s, hs⟩ := aux_sym_2950.T.eq_of_ring_hom_complex_lem_51 e (K := K) (σ := σ.1) fun x hx => σ.2 _ ⟨x, hx, rfl⟩
    obtain ⟨p', hp', u, w⟩ := aux_sym_940 ⟨s.1, s.2⟩ p hp
    exact ⟨p', hp', Prod.ext (aux_eq_lem_10613 t hs u).symm (aux_eq_lem_10613 t' hs w).symm⟩
  · obtain ⟨l', hl'⟩ := aux_sym_7090 l hl
    exact ⟨_, ⟨_, hl', rfl⟩, rfl⟩
  choose Q hQ value using fun i => mvpoly_complex_eq_lem_16 fun μ => e (G i μ)
  have table (l i) : eval (Y.aux_sym_9165 (auxDef_4250 l)) (Q i) = e (∑ μ, G i μ * ∏ t, c.value (μ t) l) := by
    simp only [value, t.aux_sym_9165, map_sum, map_mul, map_prod]
  refine ⟨Q, hQ, ⟨i₀, ?_⟩, ?_⟩
  · rw [← aux_eq_zero_lem_181 z₁, table]
    simpa only [(v.zero _ z₁).1, map_ne_zero] using G₀
  rintro a a' ⟨p, hp, q⟩
  obtain ⟨κ, hκ⟩ := complex_iff_lem_5.1 (Prod.ext_iff.1 q).1.symm
  obtain ⟨κ', hκ'⟩ := complex_iff_lem_5.1 (Prod.ext_iff.1 q).2
  obtain ⟨u, hu⟩ := (aux_iff_lem_1584 (x := fun i => eval (Y.aux_sym_9165 (auxDef_4250 p.1)) (Q i))
    (Y'.aux_ne_zero_lem_1044 (auxDef_4250 p.2))).2 fun i j => by
      simp only [table, t'.aux_sym_9165, ← map_mul, hG p hp i j]
  refine ⟨κ ^ d * (u * κ'), fun i => ?_⟩
  rw [show Y.aux_sym_9165 a = _ from _root_.funext hκ, eval_of_mvpoly_lem_5 (hQ i), hu, hκ']
  ring

end AuxNs4304
