import Proofs.WittVector.WittMvpolyPrime6

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.aux_sym_10058
open aux_sym_5167.AuxNs477.aux_sym_9507 (aux_decl_96)

namespace AuxNs4567

theorem witt_ring_hom_of_mvpoly_lem_3 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m : ℕ)
    (f : MvPolynomial (AuxNs4792 r) (WittVector p K)) :
    aux_sym_2528 p (auxDef_994 r m) K (map (aux_decl_96 p K m) f) =
      (eval₂ (WittVector.map (C : K →+* AuxStruct4 K (auxDef_994 r m))) (aux_sym_3790 p (auxDef_994 r m) K) f).coeff 0 ^ p ^ m := by
  have : CharP (AuxStruct4 K (auxDef_994 r m)) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  have : ExpChar (AuxStruct4 K (auxDef_994 r m)) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (aux_sym_2528 p (auxDef_994 r m) K).toRingHom.comp (map (aux_decl_96 p K m)) =
      (iterateFrobenius (AuxStruct4 K (auxDef_994 r m)) p m).comp
        ((WittVector.constantCoeff (p := p)).comp
          (eval₂Hom (WittVector.map (C : K →+* AuxStruct4 K (auxDef_994 r m))) (aux_sym_3790 p (auxDef_994 r m) K))) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun y => ?_)
    · simp [aux_decl_96, iterateFrobenius_def, WittVector.constantCoeff_apply, WittVector.map_coeff,
        MvPolynomial.algebraMap_eq]
    · simp [aux_sym_2528, iterateFrobenius_def, WittVector.constantCoeff_apply, auxDef_994]
  have := RingHom.congr_fun h f
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, coe_eval₂Hom,
    iterateFrobenius_def, WittVector.constantCoeff_apply] at this
  exact this

theorem finsupp_eq_lem_4 (p : ℕ) [Fact p.Prime] {ι : Type} (m : ℕ) (v : aux_sym_384 (fun _ : ι => m + 1))
    (aux_sym_6589 : v.1.2 = 0) : aux_sym_377 p (1 : ι → ℝ) (Finsupp.single v (p ^ m)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [aux_sym_377, Finsupp.weight_apply, Pi.one_apply, one_mul]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [aux_sym_3308, nsmul_eq_mul, Nat.cast_pow, aux_sym_6589, zero_add]
  field_simp
  ring

end AuxNs4567

open AuxNs4567 in
theorem aux_lem_3763 : AuxNs4567 := by
  intro p _ K _ _ r m k ρ j hk
  let v : aux_sym_384 (fun _ : Fin 5 => m + 1) := ⟨(j, 0), Nat.succ_pos m⟩
  have hsupp : (X v ^ p ^ m : AuxStruct4 K (fun _ : Fin 5 => m + 1)).support = {Finsupp.single v (p ^ m)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have aux_sym_8921 := finsupp_eq_lem_4 p m v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ m, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (aux_iff_lem_1923 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact aux_sym_8921.ge
  · refine (aux_sym_6919 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [aux_sym_8921]
    exact_mod_cast hk
  · rw [witt_ring_hom_of_mvpoly_lem_3]
    simp only [AlgHom.toLinearMap_apply, map_pow, aux_lem_23598]
    rfl

end aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507
