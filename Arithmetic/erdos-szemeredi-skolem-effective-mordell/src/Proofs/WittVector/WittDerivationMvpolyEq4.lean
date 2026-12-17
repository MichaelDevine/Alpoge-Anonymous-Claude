module
public import Proofs.MvPolynomial.MvpolyPolyDet

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

local instance (priority := 2000) h_step_15803 (R : Type*) [CommRing R] : Algebra ℤ R :=
  (Int.castRingHom R).toAlgebra

theorem aeval_eq_of_mvpoly_ring_hom_lem_11 {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (s : Fin 2 → A)
    (g : MvPolynomial (Fin 2) ℤ) : φ (aeval s g) = aeval (fun i => φ (s i)) g := by
  induction g using MvPolynomial.induction_on
  · rename_i c
    simp
  · rename_i f g hf hg
    rw [map_add, map_add, map_add, hf, hg]
  · rename_i f i hf
    rw [map_mul, map_mul, map_mul, hf, aeval_X, aeval_X]

theorem mvpoly_aeval_lem_56 {A : Type*} [CommRing A] (a u : Fin 2 → A) (q : A)
    (g : MvPolynomial (Fin 2) ℤ) :
    q ^ 2 ∣ aeval (a + q • u) g - aeval a g -
      q * (u 0 * aeval a (pderiv 0 g) + u 1 * aeval a (pderiv 1 g)) := by
  induction g using MvPolynomial.induction_on
  · rename_i c
    simp
  · rename_i f g hf hg
    convert dvd_add hf hg using 1
    simp only [map_add]
    ring
  · rename_i f i hf
    obtain ⟨r, hr⟩ := hf
    have he : u 0 * aeval a (pderiv 0 (X i : MvPolynomial (Fin 2) ℤ)) +
        u 1 * aeval a (pderiv 1 (X i : MvPolynomial (Fin 2) ℤ)) = u i := by
      fin_cases i <;> simp [pderiv_X, Pi.single_apply]
    refine ⟨r * (a i + q * u i) + (u 0 * aeval a (pderiv 0 f) + u 1 * aeval a (pderiv 1 f)) * u i, ?_⟩
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, aeval_X, Pi.add_apply, Pi.smul_apply]
    linear_combination (a i + q * u i) * hr - q * aeval a f * he

theorem aeval_eq_of_mvpoly_lem_204 {S : Type*} [CommRing S] (p : ℕ) (s : Fin 2 → S) (g : MvPolynomial (Fin 2) ℤ) :
    aeval s (expand p g) = aeval (fun i => s i ^ p) g := by
  induction g using MvPolynomial.induction_on
  · rename_i c
    rw [expand_C, aeval_C, aeval_C]
  · rename_i f g hf hg
    rw [map_add, map_add, map_add, hf, hg]
  · rename_i f i hf
    rw [map_mul, map_mul, map_mul, hf, expand_X, map_pow, aeval_X, aeval_X]

theorem aeval_eq_of_mvpoly_prime_lem_3 {S : Type*} [CommRing S] (p : ℕ) [hp : Fact p.Prime] [CharP S p] (s : Fin 2 → S)
    (g : MvPolynomial (Fin 2) ℤ) : aeval s g ^ p = aeval (fun i => s i ^ p) g := by
  haveI : ExpChar S p := ExpChar.prime hp.out
  induction g using MvPolynomial.induction_on
  · rename_i c
    rw [aeval_C, aeval_C]
    change (Int.castRingHom S c) ^ p = Int.castRingHom S c
    rw [eq_intCast, ← frobenius_def, map_intCast]
  · rename_i f g hf hg
    rw [map_add, map_add, add_pow_char, hf, hg]
  · rename_i f i hf
    rw [map_mul, map_mul, mul_pow, hf, aeval_X, aeval_X]

theorem coeff_of_mvpoly_prime_lem (p : ℕ) [Fact p.Prime] (Φ : MvPolynomial (Fin 2) ℤ)
    (m : Fin 2 →₀ ℕ) : (p : ℤ) ∣ (expand p Φ - Φ ^ p).coeff m := by
  have h : map (Int.castRingHom (ZMod p)) (expand p Φ - Φ ^ p) = 0 := by
    rw [map_sub, map_pow, map_expand, MvPolynomial.expand_zmod, sub_self]
  have hm : (Int.castRingHom (ZMod p)) ((expand p Φ - Φ ^ p).coeff m) = 0 := by
    rw [← MvPolynomial.coeff_map, h]
    rfl
  exact (CharP.intCast_eq_zero_iff (ZMod p) p _).1 hm

theorem eq_of_mvpoly_prime_lem (p : ℕ) [Fact p.Prime] (Φ : MvPolynomial (Fin 2) ℤ) :
    C (p : ℤ) * mvpolyCoeffSumDef_31 p Φ = expand p Φ - Φ ^ p := by
  conv_rhs => rw [as_sum (expand p Φ - Φ ^ p)]
  rw [mvpolyCoeffSumDef_31, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [C_mul_monomial, Int.mul_ediv_cancel' (coeff_of_mvpoly_prime_lem p Φ m)]

theorem aeval_eq_of_mvpoly_prime_lem_2 (p : ℕ) [Fact p.Prime] (g : MvPolynomial (Fin 2) ℤ) :
    lo p (map (Int.castRingHom (aux_sym_7328 p)) g) = aeval (fun i => (X (aux_sym_3836 i 0) : AuxStruct4 (aux_sym_7328 p) aux_decl_560)) g := by
  induction g using MvPolynomial.induction_on
  · rename_i c
    simp [lo]
  · rename_i f g hf hg
    rw [map_add, map_add, map_add, hf, hg]
  · rename_i f i hf
    rw [map_mul, map_mul, map_mul, hf, map_X, aeval_X]
    simp [lo]

theorem witt_coeff_eq_of_prime_lem_5 (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] (w : WittVector p A) :
    WittVector.ghostComponent 0 w = w.coeff 0 := by
  simp [WittVector.ghostComponent_apply, aeval_wittPolynomial]

theorem witt_coeff_eq_lem_6 (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] (w : WittVector p A) :
    WittVector.ghostComponent 1 w = w.coeff 0 ^ p + (p : A) * w.coeff 1 := by
  simp [WittVector.ghostComponent_apply, aeval_wittPolynomial, Finset.sum_range_succ] <;> ring

theorem coeff_eq_of_prime_lem_3 (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] (i : Fin 2) :
    (aux_sym_3790 p aux_decl_560 K i).coeff 0 = X (aux_sym_3836 i 0) ∧ (aux_sym_3790 p aux_decl_560 K i).coeff 1 = X (aux_sym_3836 i 1) := by
  constructor <;> simp [aux_sym_3790, aux_sym_3836, aux_decl_560]

theorem witt_lem_55 (p : ℕ) [Fact p.Prime] {K L : Type} [CommRing K] [CommRing L] (φ : K →+* L) (i : Fin 2) :
    WittVector.map (map φ : AuxStruct4 K aux_decl_560 →+* AuxStruct4 L aux_decl_560) (aux_sym_3790 p aux_decl_560 K i) = aux_sym_3790 p aux_decl_560 L i := by
  ext j : 1
  rw [WittVector.map_coeff]
  simp only [aux_sym_3790, WittVector.coeff_mk]
  split_ifs
  · exact map_X φ _
  · exact map_zero (map φ)

theorem mvpoly_coeff_eq_of_prime_lem_2 (p : ℕ) [hp : Fact p.Prime] (Φ : MvPolynomial (Fin 2) ℤ) :
    (wittMvpolyPrimeDef_39 p Φ).coeff 1 = lo p (pderiv 0 (mvpolyDef_159 p Φ)) ^ p * X (aux_sym_3836 0 1) +
      lo p (pderiv 1 (mvpolyDef_159 p Φ)) ^ p * X (aux_sym_3836 1 1) + lo p (mvpolyDef_50 p Φ) := by
  have huni : (fun i => WittVector.map (map (Int.castRingHom (aux_sym_7328 p)) : AuxStruct4 ℤ aux_decl_560 →+* AuxStruct4 (aux_sym_7328 p) aux_decl_560)
      (aux_sym_3790 p aux_decl_560 ℤ i)) = aux_sym_3790 p aux_decl_560 (aux_sym_7328 p) := by
    funext i
    exact witt_lem_55 p _ i
  rw [show wittMvpolyPrimeDef_39 p Φ = aeval (aux_sym_3790 p aux_decl_560 (aux_sym_7328 p)) Φ from rfl, ← huni, ← aeval_eq_of_mvpoly_ring_hom_lem_11 (WittVector.map (map (Int.castRingHom (aux_sym_7328 p)) : AuxStruct4 ℤ aux_decl_560 →+* AuxStruct4 (aux_sym_7328 p) aux_decl_560))
    (aux_sym_3790 p aux_decl_560 ℤ) Φ, WittVector.map_coeff]
  have hg0 : (aeval (aux_sym_3790 p aux_decl_560 ℤ) Φ).coeff 0 = aeval (fun i => (X (aux_sym_3836 i 0) : AuxStruct4 ℤ aux_decl_560)) Φ := by
    rw [← witt_coeff_eq_of_prime_lem_5 p, aeval_eq_of_mvpoly_ring_hom_lem_11]
    simp only [witt_coeff_eq_of_prime_lem_5, (coeff_eq_of_prime_lem_3 p _).1]
  have hg1 : (aeval (aux_sym_3790 p aux_decl_560 ℤ) Φ).coeff 0 ^ p + (p : AuxStruct4 ℤ aux_decl_560) * (aeval (aux_sym_3790 p aux_decl_560 ℤ) Φ).coeff 1 =
      aeval ((fun i => (X (aux_sym_3836 i 0) : AuxStruct4 ℤ aux_decl_560) ^ p) + (p : AuxStruct4 ℤ aux_decl_560) • fun i => X (aux_sym_3836 i 1)) Φ := by
    rw [← witt_coeff_eq_lem_6 p, aeval_eq_of_mvpoly_ring_hom_lem_11]
    refine congrArg (fun F => aeval F Φ) ?_
    funext i
    simp only [witt_coeff_eq_lem_6, (coeff_eq_of_prime_lem_3 p _).1, (coeff_eq_of_prime_lem_3 p _).2, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
  rw [hg0] at hg1
  obtain ⟨r, hr⟩ := mvpoly_aeval_lem_56 (fun i => (X (aux_sym_3836 i 0) : AuxStruct4 ℤ aux_decl_560) ^ p) (fun i => X (aux_sym_3836 i 1))
    (p : AuxStruct4 ℤ aux_decl_560) Φ
  have aux_sym_4200 := aeval_eq_of_mvpoly_lem_204 p (fun i => (X (aux_sym_3836 i 0) : AuxStruct4 ℤ aux_decl_560)) Φ
  have hc := congrArg (aeval (fun i => (X (aux_sym_3836 i 0) : AuxStruct4 ℤ aux_decl_560))) (eq_of_mvpoly_prime_lem p Φ)
  rw [map_mul, aeval_C, map_sub, map_pow] at hc
  simp only [algebraMap_int_eq, eq_intCast, Int.cast_natCast] at hc
  have hq : (p : AuxStruct4 ℤ aux_decl_560) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have key : (aeval (aux_sym_3790 p aux_decl_560 ℤ) Φ).coeff 1 = aeval (fun i => (X (aux_sym_3836 i 0) : AuxStruct4 ℤ aux_decl_560)) (mvpolyCoeffSumDef_31 p Φ) +
      (X (aux_sym_3836 0 1) * aeval (fun i => (X (aux_sym_3836 i 0) : AuxStruct4 ℤ aux_decl_560) ^ p) (pderiv 0 Φ) +
        X (aux_sym_3836 1 1) * aeval (fun i => (X (aux_sym_3836 i 0) : AuxStruct4 ℤ aux_decl_560) ^ p) (pderiv 1 Φ)) + (p : AuxStruct4 ℤ aux_decl_560) * r := by
    refine mul_left_cancel₀ hq ?_
    linear_combination hg1 + hr - aux_sym_4200 - hc
  rw [key]
  simp only [map_add, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul, add_zero, aeval_eq_of_mvpoly_ring_hom_lem_11,
    map_X, map_pow]
  rw [mvpolyDef_50, aeval_eq_of_mvpoly_prime_lem_2, mvpolyDef_159, pderiv_map, pderiv_map, aeval_eq_of_mvpoly_prime_lem_2, aeval_eq_of_mvpoly_prime_lem_2, aeval_eq_of_mvpoly_prime_lem_3 p,
    aeval_eq_of_mvpoly_prime_lem_3 p]
  ring

theorem aux_lem_6407 (h_step_38021 : mvpolyPrimeCoeffDef_11) : mvpolyPrimeCoeffDef_4 := by
  intro p _ Φ
  exact mvpoly_coeff_eq_of_prime_lem_2 p Φ

end aux_sym_5167.AuxNs191.aux_sym_9507
