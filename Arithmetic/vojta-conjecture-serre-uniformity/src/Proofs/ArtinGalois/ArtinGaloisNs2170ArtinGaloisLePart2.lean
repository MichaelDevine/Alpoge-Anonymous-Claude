module
public import Proofs.ArtinGalois.ArtinGaloisNs2170ArtinGaloisEqPart11
public import Proofs.ArtinGalois.ArtinGaloisNs2170MvpolyPolyPrime
public import Proofs.ArtinGalois.ArtinGaloisNs2170ArtinGaloisEqPart13
public import Proofs.ArtinGalois.ArtinGaloisNs2170SumProdMem
public import Proofs.ArtinGalois.ArtinGaloisNs2170ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinGaloisNs2170ArtinGaloisSum

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V IntermediateField
open scoped WithZero

namespace ArtinGaloisNs2170

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [CoreArithmeticNs2252 k F]

theorem artin_galois_le_of_prime_lem (p : ℕ) [Fact p.Prime] [CharP F p] {w : F} (hw : IsDerivCoeffExistsPred2 k w)
    (Q : CoreArithmeticNs226 k F) {h : F} {M : ℕ} (hM : 2 ≤ M)
    (hh : Q.1 (h * matrixLinearDef_196 k Q.u w) ≤ WithZero.exp (M : ℤ)) :
    Q.1 (primeDef_122 p w h * matrixLinearDef_196 k Q.u w) ≤ WithZero.exp ((M : ℤ) - 1) := by
  have hd : matrixLinearDef_196 k Q.u w ≠ 0 := (artin_galois_iff_lem_552 (artin_galois_exists_lem_894 Q)).1 hw
  have hp := (Fact.out : p.Prime).two_le
  by_cases h0 : h = 0
  · have : primeDef_122 p w h = 0 := by
      have e := artin_galois_eq_lem_3228 p hw 0 0
      rw [add_zero] at e
      rw [h0]
      linear_combination -e
    rw [this, zero_mul, map_zero]
    exact zero_le
  by_cases hc : primeDef_122 p w h = 0
  · rw [hc, zero_mul, map_zero]
    exact zero_le
  have key := artin_galois_le_lem_3562 p hw Q h0 hc
  rw [artinGaloisDef_216] at key
  rw [Q.sum_eq_zero_lem_206 (mul_ne_zero h0 hd), Q.artin_galois_ne_zero_lem_4 h0 hd] at hh
  rw [Q.sum_eq_zero_lem_206 (mul_ne_zero hc hd), Q.artin_galois_ne_zero_lem_4 hc hd, WithZero.exp_le_exp]
  rw [WithZero.exp_le_exp] at hh
  have hp0 : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have e1 : (-(M : ℤ)) / p ≤ (Q.nat_deg_exists_lem h + Q.nat_deg_exists_lem (matrixLinearDef_196 k Q.u w)) / p := Int.ediv_le_ediv hp0 (by omega)
  have e2 : -((M : ℤ) - 1) ≤ (-(M : ℤ)) / p := by
    rw [Int.le_ediv_iff_mul_le hp0]
    have : (2 : ℤ) ≤ M := by exact_mod_cast hM
    have : (2 : ℤ) ≤ p := by exact_mod_cast hp
    nlinarith
  omega

section IsFinrankCoeffValExistsPred

variable {x : F} [CoreArithmeticNs2252 k k⟮x⟯] {w : k⟮x⟯} (hwK : IsDerivCoeffExistsPred2 k w) (h_step_hyp_40286 : IsDerivCoeffExistsPred2 k (w : F))
  (b : CoreArithmeticNs226 k k⟮x⟯)

def artinGaloisDef_924 : F →ₗ[k] k where
  toFun h := ∑ Q ∈ ((ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 (IntermediateField.val k⟮x⟯)).abs_eq_lem_744 b).toFinset,
      combinatoricsGraphDef_30 k (w : F) Q h - combinatoricsGraphDef_30 k w b (Algebra.trace k⟮x⟯ F h)
  map_add' h h' := by
    simp only [polynomial_rings_eq_lem_3710 h_step_hyp_40286, Finset.sum_add_distrib, map_add, polynomial_rings_eq_lem_3710 hwK]
    ring
  map_smul' a h := by
    rw [← algebraMap_smul k⟮x⟯ a h, map_smul, smul_eq_mul, artin_galois_mem_lem_782 hwK, algebraMap_smul,
      Algebra.smul_def]
    simp only [artin_galois_mem_lem_782 h_step_hyp_40286, ← Finset.mul_sum, RingHom.id_apply, smul_eq_mul]
    ring

theorem sum_mem_lem_1378 (h : F) : artinGaloisDef_924 hwK h_step_hyp_40286 b h =
    ∑ Q ∈ ((ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 (IntermediateField.val k⟮x⟯)).abs_eq_lem_744 b).toFinset,
      combinatoricsGraphDef_30 k (w : F) Q h - combinatoricsGraphDef_30 k w b (Algebra.trace k⟮x⟯ F h) := rfl

theorem artin_galois_eq_zero_lem_44 (hb : b.nat_deg_exists_lem w = 1) {h : F}
    (hh : ∀ Q : CoreArithmeticNs226 k F, (ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 (IntermediateField.val k⟮x⟯)).tensor_liouville_le_lem_2 Q = b →
      Q.1 (h * matrixLinearDef_196 k Q.u (w : F)) ≤ 1) : artinGaloisDef_924 hwK h_step_hyp_40286 b h = 0 := by
  rw [sum_mem_lem_1378]
  rw [Finset.sum_eq_zero fun Q hQ => artin_galois_eq_zero_lem_690 h_step_hyp_40286 Q
    (hh Q ((ArtinGaloisNs82.abs_eq_lem_744 _ b).mem_toFinset.1 hQ)), zero_sub, neg_eq_zero]
  refine artin_galois_eq_zero_lem_690 hwK b ?_
  rw [map_mul]
  exact mul_le_one' (artin_galois_le_lem_794 w hwK h_step_hyp_40286 b hb h hh)
    (artin_galois_le_lem_686 b ((b.val_eq_zero_lem_16 w).1 (by omega)))

theorem artin_galois_ne_zero_lem_630 (G : F) : artinGaloisDef_924 hwK h_step_hyp_40286 b (matrixLinearDef_196 k (w : F) G) = 0 := by
  rw [sum_mem_lem_1378]
  rw [Finset.sum_eq_zero fun Q _ => artin_galois_eq_zero_lem_186 h_step_hyp_40286 Q G, artin_galois_eq_lem_7308 w hwK h_step_hyp_40286,
    artin_galois_eq_zero_lem_186 hwK, sub_zero]

theorem artin_galois_eq_zero_lem_992 {f : F} (hf : f ≠ 0) :
    artinGaloisDef_924 hwK h_step_hyp_40286 b (matrixLinearDef_196 k (w : F) f / f) = 0 := by
  rw [sum_mem_lem_1378]
  have hN : Algebra.norm k⟮x⟯ f ≠ 0 := artin_galois_ne_zero_lem_284 (ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 (IntermediateField.val k⟮x⟯)) hf
  have core_arithmetic_eq_lem_15176 : b.nat_deg_exists_lem (Algebra.norm k⟮x⟯ f) = _ := sum_mem_lem_380 (ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 (IntermediateField.val k⟮x⟯)) b f
  rw [Finset.sum_congr rfl fun Q _ => artin_galois_eq_lem_4556 h_step_hyp_40286 Q hf, artin_galois_eq_lem_7984 w hwK h_step_hyp_40286 hf,
    artin_galois_eq_lem_4556 hwK b hN, sub_eq_zero, core_arithmetic_eq_lem_15176]
  push_cast
  rfl

theorem artin_galois_eq_of_prime_lem_28 (p : ℕ) [Fact p.Prime] [CharP F p] (hx : IsDerivCoeffExistsPred2 k x) (h : F) :
    artinGaloisDef_924 hwK h_step_hyp_40286 b h = artinGaloisDef_924 hwK h_step_hyp_40286 b (primeDef_122 p (w : F) h) ^ p := by
  have : CharP k⟮x⟯ p := (algebraMap k⟮x⟯ F).charP (algebraMap k⟮x⟯ F).injective p
  have : CharP k p := (algebraMap k F).charP (algebraMap k F).injective p
  rw [sum_mem_lem_1378, sum_mem_lem_1378]
  rw [sub_pow_char, sum_pow_char, artin_galois_eq_lem_8344 p hx w hwK h_step_hyp_40286,
    artin_galois_eq_lem_8350 p hwK]
  simp only [artin_galois_eq_lem_8350 p h_step_hyp_40286]

theorem abs_eq_zero_lem_100 (hx : IsDerivCoeffExistsPred2 k x) (hb : b.nat_deg_exists_lem w = 1) :
    ∀ (M : ℕ) (h : F), (∀ Q : CoreArithmeticNs226 k F, (ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 (IntermediateField.val k⟮x⟯)).tensor_liouville_le_lem_2 Q = b →
      Q.1 (h * matrixLinearDef_196 k Q.u (w : F)) ≤ WithZero.exp (M : ℤ)) → artinGaloisDef_924 hwK h_step_hyp_40286 b h = 0
  | 0, h, hh => artin_galois_eq_zero_lem_44 hwK h_step_hyp_40286 b hb fun Q hQ => by
      simpa using hh Q hQ
  | 1, h, hh => by
      have hS := fun Q => ((ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 (IntermediateField.val k⟮x⟯)).abs_eq_lem_744 b).mem_toFinset (a := Q)
      obtain ⟨f, a, hf, hreg⟩ := sum_exists_lem_82 h_step_hyp_40286
        ((ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 (IntermediateField.val k⟮x⟯)).abs_eq_lem_744 b).toFinset (h := h) fun Q hQ => by
          simpa using hh Q ((hS Q).1 hQ)
      have := artin_galois_eq_zero_lem_44 hwK h_step_hyp_40286 b hb fun Q hQ => hreg Q ((hS Q).2 hQ)
      rw [map_sub, map_sum, sub_eq_zero] at this
      rw [this]
      refine Finset.sum_eq_zero fun Q hQ => ?_
      rw [← Algebra.smul_def, map_smul, artin_galois_eq_zero_lem_992 hwK h_step_hyp_40286 b (hf Q hQ), smul_zero]
  | M + 2, h, hh => by
      have hS := fun Q => ((ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 (IntermediateField.val k⟮x⟯)).abs_eq_lem_744 b).mem_toFinset (a := Q)
      have e : ((M + 2 : ℕ) : ℤ) - 1 = ((M + 1 : ℕ) : ℤ) := by push_cast; ring
      by_cases hk : ((M + 2 - 1 : ℕ) : k) ≠ 0
      · obtain ⟨G, hG⟩ := artin_galois_le_lem_2528 h_step_hyp_40286
          ((ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 (IntermediateField.val k⟮x⟯)).abs_eq_lem_744 b).toFinset (M := M + 2) (by omega)
          hk fun Q hQ => hh Q ((hS Q).1 hQ)
        have := abs_eq_zero_lem_100 hx hb (M + 1) (h - matrixLinearDef_196 k (w : F) G)
          fun Q hQ => e ▸ hG Q ((hS Q).2 hQ)
        rwa [map_sub, artin_galois_ne_zero_lem_630, sub_zero] at this
      · push Not at hk
        have hp0 : ringChar k ≠ 0 := fun e0 => by
          have := (CharP.cast_eq_zero_iff k (ringChar k) (M + 2 - 1)).1 hk
          rw [e0, zero_dvd_iff] at this
          omega
        have hpp : (ringChar k).Prime := (CharP.char_is_prime_or_zero k _).resolve_right hp0
        have : Fact (ringChar k).Prime := ⟨hpp⟩
        have : CharP F (ringChar k) := charP_of_injective_algebraMap (algebraMap k F).injective _
        rw [artin_galois_eq_of_prime_lem_28 hwK h_step_hyp_40286 b (ringChar k) hx h,
          abs_eq_zero_lem_100 hx hb (M + 1) _ fun Q hQ =>
            e ▸ artin_galois_le_of_prime_lem (ringChar k) h_step_hyp_40286 Q (M := M + 2) (by omega) (hh Q hQ),
          zero_pow hpp.ne_zero]

end IsFinrankCoeffValExistsPred

theorem sum_eq_lem_2414 {x : F} (hx : IsDerivCoeffExistsPred2 k x)
    [CoreArithmeticNs2252 k k⟮x⟯] (w : k⟮x⟯) (hwK : IsDerivCoeffExistsPred2 k w) (h_step_hyp_40286 : IsDerivCoeffExistsPred2 k (w : F)) (b : CoreArithmeticNs226 k k⟮x⟯)
    (hb : b.nat_deg_exists_lem w = 1) (h : F) :
    ∑ᶠ (Q : CoreArithmeticNs226 k F) (_ : (ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 (IntermediateField.val k⟮x⟯)).tensor_liouville_le_lem_2 Q = b),
      combinatoricsGraphDef_30 k (w : F) Q h = combinatoricsGraphDef_30 k w b (Algebra.trace k⟮x⟯ F h) := by
  rw [sum_mem_lem_822 (ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 (IntermediateField.val k⟮x⟯)) b fun Q => combinatoricsGraphDef_30 k (w : F) Q h]
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ Q ∈ ((ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 (IntermediateField.val k⟮x⟯)).abs_eq_lem_744 b).toFinset,
      Q.1 (h * matrixLinearDef_196 k Q.u (w : F)) ≤ WithZero.exp (M : ℤ) := by
    refine ⟨((ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 (IntermediateField.val k⟮x⟯)).abs_eq_lem_744 b).toFinset.sup
      fun Q => (-Q.nat_deg_exists_lem (h * matrixLinearDef_196 k Q.u (w : F))).toNat, fun Q hQ => ?_⟩
    by_cases h0 : h * matrixLinearDef_196 k Q.u (w : F) = 0
    · rw [h0, map_zero]
      exact zero_le
    rw [Q.sum_eq_zero_lem_206 h0, WithZero.exp_le_exp]
    have h1 := Finset.le_sup (f := fun Q : CoreArithmeticNs226 k F => (-Q.nat_deg_exists_lem (h * matrixLinearDef_196 k Q.u (w : F))).toNat) hQ
    have h2 := Int.self_le_toNat (-Q.nat_deg_exists_lem (h * matrixLinearDef_196 k Q.u (w : F)))
    omega
  have := abs_eq_zero_lem_100 hwK h_step_hyp_40286 b hx hb M h fun Q hQ =>
    hM Q (((ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 (IntermediateField.val k⟮x⟯)).abs_eq_lem_744 b).mem_toFinset.2 hQ)
  rwa [sum_mem_lem_1378, sub_eq_zero] at this

end ArtinGaloisNs2170
