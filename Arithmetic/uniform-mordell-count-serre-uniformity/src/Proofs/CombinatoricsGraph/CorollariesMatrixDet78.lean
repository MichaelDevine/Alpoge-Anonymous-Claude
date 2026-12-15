module
public import Proofs.AbelianHeights.CorollariesAbelianHeights554

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Module WeierstrassCurve Matrix
open scoped MatrixGroups

private def matrixDetDef_78 {R : Type} [CommRing R] (x y : Fin 2 → R) : R := x 0 * y 1 - x 1 * y 0

private lemma det_eq_of_matrix_lem_6 {R : Type} [CommRing R] (t : R) (G : Matrix (Fin 2) (Fin 2) R)
    (x y : Fin 2 → R) :
    matrixDetDef_78 (![x 0, t * x 1] ᵥ* G) (![y 0, t * y 1] ᵥ* G) = G.det * t * matrixDetDef_78 x y := by
  simp [matrixDetDef_78, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

private lemma combinatorics_graph_eq_lem_1264 {R : Type} [CommRing R] (x y z : Fin 2 → R) :
    matrixDetDef_78 (x + y) z = matrixDetDef_78 x z + matrixDetDef_78 y z := by
  simp [matrixDetDef_78]
  ring

private lemma combinatorics_graph_eq_lem_2502 {R : Type} [CommRing R] (x y z : Fin 2 → R) :
    matrixDetDef_78 x (y + z) = matrixDetDef_78 x y + matrixDetDef_78 x z := by
  simp [matrixDetDef_78]
  ring

private lemma combinatorics_graph_eq_lem_3172 {R : Type} [CommRing R] (r : R) (x y : Fin 2 → R) :
    matrixDetDef_78 (r • x) y = r * matrixDetDef_78 x y := by
  simp [matrixDetDef_78]
  ring

private lemma combinatorics_graph_eq_lem_5384 {R : Type} [CommRing R] (r : R) (x y : Fin 2 → R) :
    matrixDetDef_78 x (r • y) = r * matrixDetDef_78 x y := by
  simp [matrixDetDef_78]
  ring

private lemma prime_zmod_exists_lem {R : Type} [CommRing R] (x : Fin 2 → R) : matrixDetDef_78 x x = 0 := by
  simp [matrixDetDef_78]
  ring

private lemma zmod_ne_zero_of_prime_lem_24 {p : ℕ} [Fact p.Prime] (u : Fin 2 → ZMod p) (hu : u ≠ 0) :
    ∃ b : Fin 2 → ZMod p, matrixDetDef_78 u b ≠ 0 := by
  by_cases h1 : u 1 = 0
  · have h0 : u 0 ≠ 0 := by
      intro h0
      apply hu
      funext i
      fin_cases i <;> simp [h0, h1]
    exact ⟨![0, 1], by simpa [matrixDetDef_78] using h0⟩
  · exact ⟨![1, 0], by simpa [matrixDetDef_78] using h1⟩

private lemma combinatorics_graph_eq_of_prime_zmod_lem_2 {p : ℕ} [Fact p.Prime] (L : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p))
    (hL : ∀ x, ∃ r : ZMod p, L x = r • x) (a : Fin 2 → ZMod p) (c : ZMod p) (ha : L a = c • a)
    (b : Fin 2 → ZMod p) (hb : matrixDetDef_78 a b ≠ 0) :
    matrixDetDef_78 (L a) (L b) = c ^ 2 * matrixDetDef_78 a b := by
  obtain ⟨l, hl⟩ := hL b
  obtain ⟨m, hm⟩ := hL (a + b)
  have hsum : c • a + l • b = m • a + m • b := by rw [← ha, ← hl, ← map_add, hm, smul_add]
  have h1 := congrArg (fun x => matrixDetDef_78 x b) hsum
  have h2 := congrArg (fun x => matrixDetDef_78 a x) hsum
  simp only [combinatorics_graph_eq_lem_1264, combinatorics_graph_eq_lem_2502, combinatorics_graph_eq_lem_3172, combinatorics_graph_eq_lem_5384,
    prime_zmod_exists_lem] at h1 h2
  have abs_eq_lem_1044 : c = m := mul_right_cancel₀ hb (by linear_combination h1)
  have hlm : l = m := mul_right_cancel₀ hb (by linear_combination h2)
  rw [ha, hl, combinatorics_graph_eq_lem_3172, combinatorics_graph_eq_lem_5384, hlm, ← abs_eq_lem_1044]
  ring

private lemma abelian_heights_exists_of_prime_lem_4 (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∃ n s k, IsPrimeZmodDvdPred p n s k := by
  have h2 : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have h_eq_hyp_9622 : p % 3 ≠ 0 := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  have h_dvd_hyp_98 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  obtain ⟨s, k, hsk⟩ : ∃ s k : ℕ, p % 3 = 2 ∧ s = 1 ∧ k = 2 ∨ p % 3 = 1 ∧ s = 17 ∧ k = 10 := by
    rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with h | h
    · exact ⟨17, 10, Or.inr ⟨h, rfl, rfl⟩⟩
    · exact ⟨1, 2, Or.inl ⟨h, rfl, rfl⟩⟩
  unfold IsPrimeZmodDvdPred
  rcases h_dvd_hyp_98 with h | h | h | h
  · exact ⟨7, s, k, by simp, by omega, hsk⟩
  · exact ⟨13, s, k, by simp, by omega, hsk⟩
  · exact ⟨19, s, k, by simp, by omega, hsk⟩
  · exact ⟨1, s, k, by simp, by omega, hsk⟩

private lemma combinatorics_graph_prop_of_prime_zmod_lem_4 {F : Type} [Field F] (p : ℕ) [Fact p.Prime]
    (ι : AlgebraicClosure F →+* ℂ) (ζ : AlgebraicClosure F)
    (hζ : ι ζ = ZMod.stdAddChar (1 : ZMod p)) : IsPrimitiveRoot ζ p := by
  refine IsPrimitiveRoot.of_map_of_injective (f := ι) ?_ ι.injective
  rw [hζ]
  have deriv_coeff_nat_deg_le_lem_6 : ∀ l : ℕ, (ZMod.stdAddChar (1 : ZMod p)) ^ l = ZMod.stdAddChar (l : ZMod p) := by
    intro l
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  refine ⟨?_, fun l hl => ?_⟩
  · rw [deriv_coeff_nat_deg_le_lem_6, ZMod.natCast_self, AddChar.map_zero_eq_one]
  · rw [deriv_coeff_nat_deg_le_lem_6, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at hl
    exact (ZMod.natCast_eq_zero_iff l p).1 (ZMod.injective_stdAddChar hl)

private lemma combinatorics_graph_nonempty_lem_2 (F : Type) [Field F] [NumberField F] :
    Nonempty (AlgebraicClosure F →+* ℂ) := by
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure F) := Algebra.IsAlgebraic.trans ℚ F _
  exact ⟨(IsAlgClosed.lift (R := ℚ) (S := AlgebraicClosure F) (M := ℂ)).toRingHom⟩

private lemma zmod_eq_zero_lem_50 {p : ℕ} (z : Fin 2 → ZMod p) : p • z = 0 := by
  funext i
  simp [nsmul_eq_mul]

private lemma zmod_eq_lem {p : ℕ} {M : Type} [AddCommGroup M]
    (φ : (Fin 2 → ZMod p) →+ M) (n : ℤ) (z : Fin 2 → ZMod p) :
    n • φ z = φ ((n : ZMod p) • z) := by
  rw [← map_zsmul, Int.cast_smul_eq_zsmul]

theorem prime_eq_lem_56 : IsAbelianHeightsEqPred80 := by
  classical
  intro h_step_hyp_19554 hTS h_le_hyp_7008 h_le_hyp_9524 h_step_hyp_28544 F _ _ W p K w v D T hΔ hp h_le_hyp_12504 hK hwp h_ne_zero_hyp_1314 h_step_hyp_35954 hT h_mem_hyp_1586
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, s₀, k, hType⟩ := abelian_heights_exists_of_prime_lem_4 p hp (by omega)
  obtain ⟨κ, hκ⟩ := hTS n hType.1
  obtain ⟨ρ, hρ⟩ := h_le_hyp_7008 p (by omega)
  obtain ⟨ι⟩ := combinatorics_graph_nonempty_lem_2 F
  have hc : ι (algebraMap F _ W.c₄) ^ 3 ≠ ι (algebraMap F _ W.c₆) ^ 2 := by
    intro h
    have hinj := (ι.comp (algebraMap F (AlgebraicClosure F))).injective
    have h1728 : (1728 : F) * W.Δ = 0 := by
      apply hinj
      simp only [RingHom.comp_apply, map_zero]
      rw [W.c_relation, map_sub, map_sub, map_pow, map_pow, map_pow, map_pow, h, sub_self]
    exact hΔ ((mul_eq_zero.1 h1728).resolve_left (by norm_num))
  obtain ⟨τ, μ, -, absDef_164, -⟩ := h_le_hyp_9524 _ _ hc
  obtain ⟨e, f, ζ, he, -, hζ, hact⟩ := h_step_hyp_19554 F W p n s₀ k κ ρ ι τ μ hΔ h_le_hyp_12504 hType hκ hρ absDef_164
  have hprim : IsPrimitiveRoot ζ p := combinatorics_graph_prop_of_prime_zmod_lem_4 p ι ζ hζ
  have h_exists_hyp_262 : ∀ x, p • e x = 0 := fun x => by rw [← map_nsmul, zmod_eq_zero_lem_50, map_zero]
  obtain ⟨sum_mem_lem_1264, h_step_hyp_25766⟩ := he.2 T (by rw [← hT]; exact addOrderOf_nsmul_eq_zero T)
  have h_ne_zero_hyp_2082 : sum_mem_lem_1264 ≠ 0 := by
    rintro rfl
    rw [map_zero] at h_step_hyp_25766
    have h1 : addOrderOf T = 1 := by rw [← h_step_hyp_25766, addOrderOf_zero]
    rw [hT] at h1
    exact hp.one_lt.ne' h1
  obtain ⟨b, hb⟩ := zmod_ne_zero_of_prime_lem_24 sum_mem_lem_1264 h_ne_zero_hyp_2082
  have hsub : {y | ∃ σ, ArtinGaloisNs222 K v σ ∧ σ ζ = y} ⊆
      (((Polynomial.nthRootsFinset 6 (1 : ZMod p)).image fun t : ZMod p => ζ ^ t.val :
        Finset (AlgebraicClosure F)) : Set (AlgebraicClosure F)) := by
    rintro y ⟨σ, hσ, rfl⟩
    obtain ⟨c, h_card_hyp_30, h_le_hyp_5458⟩ := h_mem_hyp_1586 σ hσ
    obtain ⟨t, g, h_step_hyp_28446, h_zmod_eq_hyp_50, -⟩ := hact σ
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
    have h_step_hyp_41426 : ∀ x, schemesCurvesDef_452 W σ (e x) = e (L x) := h_zmod_eq_hyp_50
    have hL : ∀ x, ∃ r : ZMod p, L x = r • x := by
      intro x
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (h_step_hyp_35954 σ hσ.1 (e x) (h_exists_hyp_262 x))
      refine ⟨(m : ZMod p), he.1 ?_⟩
      rw [← h_step_hyp_41426, ← hm, zmod_eq_lem]
    have h_le_hyp_5712 : L sum_mem_lem_1264 = (c : ZMod p) • sum_mem_lem_1264 := by
      apply he.1
      rw [← h_step_hyp_41426, h_step_hyp_25766, h_card_hyp_30, ← h_step_hyp_25766, zmod_eq_lem]
    have diff_det_eq_of_matrix_lem_6 := det_eq_of_matrix_lem_6 t g.1 sum_mem_lem_1264 b
    rw [Matrix.SpecialLinearGroup.det_coe, one_mul] at diff_det_eq_of_matrix_lem_6
    have hdet' : matrixDetDef_78 (L sum_mem_lem_1264) (L b) = t * matrixDetDef_78 sum_mem_lem_1264 b := diff_det_eq_of_matrix_lem_6
    rw [combinatorics_graph_eq_of_prime_zmod_lem_2 L hL sum_mem_lem_1264 (c : ZMod p) h_le_hyp_5712 b hb] at hdet'
    have ht : t = (c : ZMod p) ^ 2 := (mul_right_cancel₀ hb hdet').symm
    rw [Finset.coe_image]
    refine ⟨t, ?_, h_step_hyp_28446.symm⟩
    rw [Finset.mem_coe, Polynomial.mem_nthRootsFinset (by norm_num), ht, ← pow_mul]
    exact h_le_hyp_5458
  have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at h1
  have core_arithmetic_eq_lem_23628 : (Polynomial.nthRootsFinset 6 (1 : ZMod p)).card ≤ 6 :=
    by
      unfold Polynomial.nthRootsFinset
      convert (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 6 (1 : ZMod p))
  have h2 := h1.trans (Finset.card_image_le.trans core_arithmetic_eq_lem_23628)
  have h3 := h_step_hyp_28544 F K w v D p ζ hp hK hwp h_ne_zero_hyp_1314 hprim
  calc p - 1 ≤ finrank F K * finrank ℚ F * {y | ∃ σ, ArtinGaloisNs222 K v σ ∧ σ ζ = y}.ncard := h3
    _ ≤ finrank F K * finrank ℚ F * 6 := Nat.mul_le_mul_left _ h2
    _ = 6 * finrank F K * finrank ℚ F := by ring

end Corollaries
