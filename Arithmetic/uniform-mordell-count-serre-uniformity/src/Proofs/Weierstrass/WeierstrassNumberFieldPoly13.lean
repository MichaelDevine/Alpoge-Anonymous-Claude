module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField19

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Module WeierstrassCurve Matrix
open scoped MatrixGroups

private def auxDef_12558 {R : Type} [CommRing R] (x y : Fin 2 → R) : R := x 0 * y 1 - x 1 * y 0

private lemma det_eq_of_matrix_lem {R : Type} [CommRing R] (t : R) (G : Matrix (Fin 2) (Fin 2) R)
    (x y : Fin 2 → R) :
    auxDef_12558 (![x 0, t * x 1] ᵥ* G) (![y 0, t * y 1] ᵥ* G) = G.det * t * auxDef_12558 x y := by
  simp [auxDef_12558, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

private lemma aux_eq_lem_3775 {R : Type} [CommRing R] (x y z : Fin 2 → R) :
    auxDef_12558 (x + y) z = auxDef_12558 x z + auxDef_12558 y z := by
  simp [auxDef_12558]
  ring

private lemma aux_eq_lem_6868 {R : Type} [CommRing R] (x y z : Fin 2 → R) :
    auxDef_12558 x (y + z) = auxDef_12558 x y + auxDef_12558 x z := by
  simp [auxDef_12558]
  ring

private lemma aux_eq_lem_8581 {R : Type} [CommRing R] (r : R) (x y : Fin 2 → R) :
    auxDef_12558 (r • x) y = r * auxDef_12558 x y := by
  simp [auxDef_12558]
  ring

private lemma aux_eq_lem_14083 {R : Type} [CommRing R] (r : R) (x y : Fin 2 → R) :
    auxDef_12558 x (r • y) = r * auxDef_12558 x y := by
  simp [auxDef_12558]
  ring

private lemma aux_eq_zero_lem_760 {R : Type} [CommRing R] (x : Fin 2 → R) : auxDef_12558 x x = 0 := by
  simp [auxDef_12558]
  ring

private lemma zmod_ne_zero_of_prime_lem_10 {p : ℕ} [Fact p.Prime] (u : Fin 2 → ZMod p) (hu : u ≠ 0) :
    ∃ b : Fin 2 → ZMod p, auxDef_12558 u b ≠ 0 := by
  by_cases h1 : u 1 = 0
  · have h0 : u 0 ≠ 0 := by
      intro h0
      apply hu
      funext i
      fin_cases i <;> simp [h0, h1]
    exact ⟨![0, 1], by simpa [auxDef_12558] using h0⟩
  · exact ⟨![1, 0], by simpa [auxDef_12558] using h1⟩

private lemma eq_of_zmod_prime_lem_4 {p : ℕ} [Fact p.Prime] (L : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p))
    (hL : ∀ x, ∃ r : ZMod p, L x = r • x) (a : Fin 2 → ZMod p) (c : ZMod p) (ha : L a = c • a)
    (b : Fin 2 → ZMod p) (hb : auxDef_12558 a b ≠ 0) :
    auxDef_12558 (L a) (L b) = c ^ 2 * auxDef_12558 a b := by
  obtain ⟨l, hl⟩ := hL b
  obtain ⟨m, hm⟩ := hL (a + b)
  have hsum : c • a + l • b = m • a + m • b := by rw [← ha, ← hl, ← map_add, hm, smul_add]
  have h1 := congrArg (fun x => auxDef_12558 x b) hsum
  have h2 := congrArg (fun x => auxDef_12558 a x) hsum
  simp only [aux_eq_lem_3775, aux_eq_lem_6868, aux_eq_lem_8581, aux_eq_lem_14083,
    aux_eq_zero_lem_760] at h1 h2
  have aux_sym_7610 : c = m := mul_right_cancel₀ hb (by linear_combination h1)
  have hlm : l = m := mul_right_cancel₀ hb (by linear_combination h2)
  rw [ha, hl, aux_eq_lem_8581, aux_eq_lem_14083, hlm, ← aux_sym_7610]
  ring

private lemma of_prime_lem_127 (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∃ n s k, auxDef_9115 p n s k := by
  have h2 : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have h_step_54981 : p % 3 ≠ 0 := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  have h_step_21241 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  obtain ⟨s, k, hsk⟩ : ∃ s k : ℕ, p % 3 = 2 ∧ s = 1 ∧ k = 2 ∨ p % 3 = 1 ∧ s = 17 ∧ k = 10 := by
    rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with h | h
    · exact ⟨17, 10, Or.inr ⟨h, rfl, rfl⟩⟩
    · exact ⟨1, 2, Or.inl ⟨h, rfl, rfl⟩⟩
  unfold auxDef_9115
  rcases h_step_21241 with h | h | h | h
  · exact ⟨7, s, k, by simp, by omega, hsk⟩
  · exact ⟨13, s, k, by simp, by omega, hsk⟩
  · exact ⟨19, s, k, by simp, by omega, hsk⟩
  · exact ⟨1, s, k, by simp, by omega, hsk⟩

private lemma of_ring_hom_zmod_lem_4 {F : Type} [Field F] (p : ℕ) [Fact p.Prime]
    (ι : AlgebraicClosure F →+* ℂ) (ζ : AlgebraicClosure F)
    (hζ : ι ζ = ZMod.stdAddChar (1 : ZMod p)) : IsPrimitiveRoot ζ p := by
  refine IsPrimitiveRoot.of_map_of_injective (f := ι) ?_ ι.injective
  rw [hζ]
  have aux_sym_5406 : ∀ l : ℕ, (ZMod.stdAddChar (1 : ZMod p)) ^ l = ZMod.stdAddChar (l : ZMod p) := by
    intro l
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  refine ⟨?_, fun l hl => ?_⟩
  · rw [aux_sym_5406, ZMod.natCast_self, AddChar.map_zero_eq_one]
  · rw [aux_sym_5406, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at hl
    exact (ZMod.natCast_eq_zero_iff l p).1 (ZMod.injective_stdAddChar hl)

private lemma ring_hom_complex_nonempty_of_number_field_lem (F : Type) [Field F] [NumberField F] :
    Nonempty (AlgebraicClosure F →+* ℂ) := by
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure F) := Algebra.IsAlgebraic.trans ℚ F _
  exact ⟨(IsAlgClosed.lift (R := ℚ) (S := AlgebraicClosure F) (M := ℂ)).toRingHom⟩

private lemma eq_zero_of_zmod_lem_24 {p : ℕ} (z : Fin 2 → ZMod p) : p • z = 0 := by
  funext i
  simp [nsmul_eq_mul]

private lemma zmod_eq_lem {p : ℕ} {M : Type} [AddCommGroup M]
    (φ : (Fin 2 → ZMod p) →+ M) (n : ℤ) (z : Fin 2 → ZMod p) :
    n • φ z = φ ((n : ZMod p) • z) := by
  rw [← map_zsmul, Int.cast_smul_eq_zsmul]

theorem aux_lem_6880 : auxDef_1125 := by
  classical
  intro h_step_17311 hTS h_step_25124 h_step_33883 h_step_25231 F _ _ W p K w v D T hΔ hp h_step_44895 hK hwp h_step_36498 h_step_31723 hT h_step_19762
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, s₀, k, hType⟩ := of_prime_lem_127 p hp (by omega)
  obtain ⟨κ, hκ⟩ := hTS n hType.1
  obtain ⟨ρ, hρ⟩ := h_step_25124 p (by omega)
  obtain ⟨ι⟩ := ring_hom_complex_nonempty_of_number_field_lem F
  have hc : ι (algebraMap F _ W.c₄) ^ 3 ≠ ι (algebraMap F _ W.c₆) ^ 2 := by
    intro h
    have hinj := (ι.comp (algebraMap F (AlgebraicClosure F))).injective
    have h1728 : (1728 : F) * W.Δ = 0 := by
      apply hinj
      simp only [RingHom.comp_apply, map_zero]
      rw [W.c_relation, map_sub, map_sub, map_pow, map_pow, map_pow, map_pow, h, sub_self]
    exact hΔ ((mul_eq_zero.1 h1728).resolve_left (by norm_num))
  obtain ⟨τ, μ, -, aux_sym_3024, -⟩ := h_step_33883 _ _ hc
  obtain ⟨e, f, ζ, he, -, hζ, hact⟩ := h_step_17311 F W p n s₀ k κ ρ ι τ μ hΔ h_step_44895 hType hκ hρ aux_sym_3024
  have hprim : IsPrimitiveRoot ζ p := of_ring_hom_zmod_lem_4 p ι ζ hζ
  have h_step_30331 : ∀ x, p • e x = 0 := fun x => by rw [← map_nsmul, eq_zero_of_zmod_lem_24, map_zero]
  obtain ⟨aux_sym_6784, h_step_22780⟩ := he.2 T (by rw [← hT]; exact addOrderOf_nsmul_eq_zero T)
  have h_step_56120 : aux_sym_6784 ≠ 0 := by
    rintro rfl
    rw [map_zero] at h_step_22780
    have h1 : addOrderOf T = 1 := by rw [← h_step_22780, addOrderOf_zero]
    rw [hT] at h1
    exact hp.one_lt.ne' h1
  obtain ⟨b, hb⟩ := zmod_ne_zero_of_prime_lem_10 aux_sym_6784 h_step_56120
  have hsub : {y | ∃ σ, AuxNs743 K v σ ∧ σ ζ = y} ⊆
      (((Polynomial.nthRootsFinset 6 (1 : ZMod p)).image fun t : ZMod p => ζ ^ t.val :
        Finset (AlgebraicClosure F)) : Set (AlgebraicClosure F)) := by
    rintro y ⟨σ, hσ, rfl⟩
    obtain ⟨c, h_step_14040, h_step_19645⟩ := h_step_19762 σ hσ
    obtain ⟨t, g, h_step_25150, h_step_44511, -⟩ := hact σ
    let L : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
      { toFun := fun x => ![x 0, t * x 1] ᵥ* g.1
        map_zero' := by
          simp only [Pi.zero_apply, mul_zero]
          rw [show (![0, 0] : Fin 2 → ZMod p) = 0 by funext i; fin_cases i <;> rfl]
          exact Matrix.zero_vecMul _
        map_add' := fun x y => by
          rw [← Matrix.add_vecMul]
          congr 1
          funext i
          fin_cases i <;> simp [mul_add] }
    have h_step_36575 : ∀ x, aux_sym_5431 W σ (e x) = e (L x) := h_step_44511
    have hL : ∀ x, ∃ r : ZMod p, L x = r • x := by
      intro x
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (h_step_31723 σ hσ.1 (e x) (h_step_30331 x))
      refine ⟨(m : ZMod p), he.1 ?_⟩
      rw [← h_step_36575, ← hm, zmod_eq_lem]
    have h_step_20551 : L aux_sym_6784 = (c : ZMod p) • aux_sym_6784 := by
      apply he.1
      rw [← h_step_36575, h_step_22780, h_step_14040, ← h_step_22780, zmod_eq_lem]
    have aux_sym_6395 := det_eq_of_matrix_lem t g.1 aux_sym_6784 b
    rw [Matrix.SpecialLinearGroup.det_coe, one_mul] at aux_sym_6395
    have hdet' : auxDef_12558 (L aux_sym_6784) (L b) = t * auxDef_12558 aux_sym_6784 b := aux_sym_6395
    rw [eq_of_zmod_prime_lem_4 L hL aux_sym_6784 (c : ZMod p) h_step_20551 b hb] at hdet'
    have ht : t = (c : ZMod p) ^ 2 := (mul_right_cancel₀ hb hdet').symm
    rw [Finset.coe_image]
    refine ⟨t, ?_, h_step_25150.symm⟩
    rw [Finset.mem_coe, Polynomial.mem_nthRootsFinset (by norm_num), ht, ← pow_mul]
    exact h_step_19645
  have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at h1
  have aux_sym_10106 : (Polynomial.nthRootsFinset 6 (1 : ZMod p)).card ≤ 6 :=
    by
      unfold Polynomial.nthRootsFinset
      convert (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 6 (1 : ZMod p))
  have h2 := h1.trans (Finset.card_image_le.trans aux_sym_10106)
  have h3 := h_step_25231 F K w v D p ζ hp hK hwp h_step_36498 hprim
  calc p - 1 ≤ finrank F K * finrank ℚ F * {y | ∃ σ, AuxNs743 K v σ ∧ σ ζ = y}.ncard := h3
    _ ≤ finrank F K * finrank ℚ F * 6 := Nat.mul_le_mul_left _ h2
    _ = 6 * finrank F K * finrank ℚ F := by ring

end AuxNs3019
