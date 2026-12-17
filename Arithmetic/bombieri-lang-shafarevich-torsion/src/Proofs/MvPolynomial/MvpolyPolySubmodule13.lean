import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixIdeal20
set_option autoImplicit false

namespace aux_sym_9078.aux_sym_5475

open MvPolynomial

theorem aux_lem_5105 : aux_sym_5369 := by
  intro m d _ _ Z i Q hind aux_sym_5944 w hw
  classical
  let ev : MvPolynomial d ℂ →+* (Z → ℂ) := RingHom.pi fun z => eval ((z : m → ℂ) ∘ i)
  let Φ : MvPolynomial m ℂ →+* (Z → ℂ) := RingHom.pi fun z => eval (z : m → ℂ)
  let _ : Algebra (MvPolynomial d ℂ) (Z → ℂ) := ev.toAlgebra
  have aux_sym_398 : ∀ r z, algebraMap (MvPolynomial d ℂ) (Z → ℂ) r z = eval ((z : m → ℂ) ∘ i) r :=
    fun _ _ => rfl
  have hΦ : ∀ f z, Φ f z = eval (z : m → ℂ) f := fun _ _ => rfl
  have h_step_55918 : ∀ r, Φ (rename i r) = algebraMap (MvPolynomial d ℂ) (Z → ℂ) r := by
    intro r; funext z; rw [hΦ, aux_sym_398, eval_rename]
  have hinj : Function.Injective (algebraMap (MvPolynomial d ℂ) (Z → ℂ)) := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    exact hind r fun z hz => by simpa [aux_sym_398] using congrFun hr ⟨z, hz⟩
  let C := integralClosure (MvPolynomial d ℂ) (Z → ℂ)
  have h_step_45528 : algebraMap (MvPolynomial d ℂ) (Z → ℂ) Q.h ∈ C := Subalgebra.algebraMap_mem _ _
  have hint : ∀ j, algebraMap (MvPolynomial d ℂ) (Z → ℂ) Q.h * Φ (X j) ∈ C := by
    intro j
    obtain ⟨c, hc⟩ := Q.lc j
    have h0 : Polynomial.aeval (Φ (X j)) (Q.P j) = 0 := by
      funext z
      rw [Pi.zero_apply, ← aux_sym_5944 z.1 z.2 j, aux_sym_7206, Polynomial.eval_map, Polynomial.aeval_def]
      change Pi.evalRingHom (fun _ : Z => ℂ) z _ = _
      rw [Polynomial.hom_eval₂]
      exact congrArg₂ (fun f x => Polynomial.eval₂ f x (Q.P j)) (RingHom.ext fun r => rfl)
        (by simp [hΦ])
    have e : algebraMap (MvPolynomial d ℂ) (Z → ℂ) Q.h * Φ (X j) =
        algebraMap _ _ c * ((Q.P j).leadingCoeff • Φ (X j)) := by
      rw [Algebra.smul_def, hc, map_mul]; ring
    rw [e]
    exact isIntegral_algebraMap.mul (isIntegral_leadingCoeff_smul _ _ h0)
  have hgen : ∀ f : MvPolynomial m ℂ,
      ∃ N : ℕ, algebraMap (MvPolynomial d ℂ) (Z → ℂ) Q.h ^ N * Φ f ∈ C := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a =>
      refine ⟨0, ?_⟩
      have := h_step_55918 (MvPolynomial.C a)
      rw [rename_C] at this
      rw [pow_zero, one_mul, this]
      exact Subalgebra.algebraMap_mem _ _
    | add p q hp hq =>
      obtain ⟨N, hN⟩ := hp
      obtain ⟨M, hM⟩ := hq
      refine ⟨N + M, ?_⟩
      have e : algebraMap (MvPolynomial d ℂ) (Z → ℂ) Q.h ^ (N + M) * Φ (p + q) =
          algebraMap (MvPolynomial d ℂ) (Z → ℂ) Q.h ^ M *
              (algebraMap (MvPolynomial d ℂ) (Z → ℂ) Q.h ^ N * Φ p) +
            algebraMap (MvPolynomial d ℂ) (Z → ℂ) Q.h ^ N *
              (algebraMap (MvPolynomial d ℂ) (Z → ℂ) Q.h ^ M * Φ q) := by
        rw [map_add]; ring
      rw [e]
      exact add_mem (mul_mem (pow_mem h_step_45528 _) hN) (mul_mem (pow_mem h_step_45528 _) hM)
    | mul_X p j hp =>
      obtain ⟨N, hN⟩ := hp
      refine ⟨N + 1, ?_⟩
      have e : algebraMap (MvPolynomial d ℂ) (Z → ℂ) Q.h ^ (N + 1) * Φ (p * X j) =
          (algebraMap (MvPolynomial d ℂ) (Z → ℂ) Q.h ^ N * Φ p) *
            (algebraMap (MvPolynomial d ℂ) (Z → ℂ) Q.h * Φ (X j)) := by
        rw [map_mul]; ring
      rw [e]
      exact mul_mem hN (hint j)
  let aux_sym_4542 := RingHom.ker (eval w : MvPolynomial d ℂ →+* ℂ)
  have : aux_sym_4542.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ fun c => ⟨MvPolynomial.C c, eval_C c⟩
  have h_step_38312 : Function.Injective (algebraMap (MvPolynomial d ℂ) C) :=
    fun a b hab => hinj (congrArg Subtype.val hab :)
  obtain ⟨aux_sym_10966, -, hQ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := C) aux_sym_4542
    (((RingHom.injective_iff_ker_eq_bot _).1 h_step_38312).symm ▸ bot_le)
  have aux_sym_5060 : ∀ t ∈ Ideal.map (rename i) aux_sym_4542, ∃ N : ℕ, ∃ c ∈ aux_sym_10966,
      (c : Z → ℂ) = algebraMap (MvPolynomial d ℂ) (Z → ℂ) Q.h ^ N * Φ t := by
    intro t ht
    change t ∈ Submodule.span _ _ at ht
    induction ht using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨r, hr, rfl⟩ := hx
      refine ⟨0, algebraMap _ C r, ?_, ?_⟩
      · have : r ∈ aux_sym_10966.under (MvPolynomial d ℂ) := hQ ▸ hr
        exact this
      · rw [pow_zero, one_mul, h_step_55918]; rfl
    | zero => exact ⟨0, 0, aux_sym_10966.zero_mem, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨N, a, ha, hae⟩ := hx
      obtain ⟨M, b, hb, hbe⟩ := hy
      refine ⟨N + M, algebraMap _ C Q.h ^ M * a + algebraMap _ C Q.h ^ N * b,
        aux_sym_10966.add_mem (aux_sym_10966.mul_mem_left _ ha) (aux_sym_10966.mul_mem_left _ hb), ?_⟩
      simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_pow,
        Subalgebra.coe_algebraMap, hae, hbe, map_add]
      ring
    | smul a x _ hx =>
      obtain ⟨N, c, hc, hce⟩ := hx
      obtain ⟨K, hK⟩ := hgen a
      refine ⟨K + N, ⟨_, hK⟩ * c, aux_sym_10966.mul_mem_left _ hc, ?_⟩
      simp only [Subalgebra.coe_mul, hce, smul_eq_mul, map_mul]
      ring
  have aux_sym_8036 : vanishingIdeal ℂ Z ⊔ Ideal.map (rename i) aux_sym_4542 ≠ ⊤ := by
    intro htop
    obtain ⟨y, hy, t, ht, aux_sym_5826⟩ :=
      Submodule.mem_sup.1 (htop ▸ Submodule.mem_top : (1 : MvPolynomial m ℂ) ∈ _)
    have h_step_23270 : Φ y = 0 := by
      funext z
      rw [hΦ, Pi.zero_apply]
      simpa [coe_aeval_eq_eval] using (mem_vanishingIdeal_iff.1 hy) z.1 z.2
    obtain ⟨N, c, hc, hce⟩ := aux_sym_5060 t ht
    have h1 : Φ t = 1 := by rw [← map_one Φ, ← aux_sym_5826, map_add, h_step_23270, zero_add]
    have h_step_7475 : c = algebraMap _ C Q.h ^ N :=
      Subtype.ext (by rw [hce, h1, mul_one]; simp)
    have hN : Q.h ^ N ∈ aux_sym_4542 := by
      rw [← hQ, Ideal.under, Ideal.mem_comap, map_pow, ← h_step_7475]
      exact hc
    rw [RingHom.mem_ker, map_pow] at hN
    exact hw (eq_zero_of_pow_eq_zero hN)
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ aux_sym_8036
  obtain ⟨z, rfl⟩ := eq_vanishingIdeal_singleton_of_isMaximal ℂ hM
  refine ⟨z, ?_, ?_⟩
  · rw [mem_zeroLocus_iff]
    intro p hp
    exact (mem_vanishingIdeal_iff.1 (hle (le_sup_left (a := vanishingIdeal ℂ Z) hp))) z rfl
  · funext k
    have hk : X k - MvPolynomial.C (w k) ∈ aux_sym_4542 := by rw [RingHom.mem_ker]; simp
    have := (mem_vanishingIdeal_iff.1 (hle ((le_sup_right : Ideal.map (rename i) aux_sym_4542 ≤ _) (Ideal.mem_map_of_mem _ hk)))) z rfl
    simpa [sub_eq_zero] using this

end aux_sym_9078.aux_sym_5475
