import Proofs.MvPolynomial.MvpolySubmodulePrime10

noncomputable section
namespace aux_sym_5167.A
open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349

theorem coeff_aeval_of_mvpoly_lem_5 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m : ℕ)
    (f : MvPolynomial (AuxStruct24 r) ℤ) :
    aux_sym_2528 p (auxDef_994 r m) K (map (Int.castRingHom K) f) =
      ((aeval (aux_sym_3790 p (auxDef_994 r m) K) f).coeff 0) ^ p ^ m := by
  haveI : CharP (AuxStruct4 K (auxDef_994 r m)) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  haveI : ExpChar (AuxStruct4 K (auxDef_994 r m)) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (aux_sym_2528 p (auxDef_994 r m) K).toRingHom.comp (map (Int.castRingHom K)) =
      (iterateFrobenius (AuxStruct4 K (auxDef_994 r m)) p m).comp
        ((WittVector.constantCoeff (p := p)).comp (aeval (aux_sym_3790 p (auxDef_994 r m) K)).toRingHom) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun l => ?_)
    · exact RingHom.congr_fun (RingHom.ext_int (((aux_sym_2528 p (auxDef_994 r m) K).toRingHom.comp
        (map (Int.castRingHom K))).comp C) (((iterateFrobenius (AuxStruct4 K (auxDef_994 r m)) p m).comp
        ((WittVector.constantCoeff (p := p)).comp (aeval (aux_sym_3790 p (auxDef_994 r m) K)).toRingHom)).comp C)) a
    · simp only [RingHom.coe_comp, Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_X, iterateFrobenius_def, aux_sym_2528, auxDef_994, Nat.add_sub_cancel]
      rfl
  have := RingHom.congr_fun h f
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    iterateFrobenius_def] at this
  exact this

def aux_decl_228 (m : ℕ) (j : Fin 7) : aux_sym_384 (fun _ : Fin 7 => m + 1) := ⟨(j, 0), Nat.succ_pos m⟩

theorem finsupp_eq_of_prime_lem_9 (p : ℕ) [Fact p.Prime] (m : ℕ) (j : Fin 7) :
    aux_sym_377 p (1 : Fin 7 → ℝ) (Finsupp.single (aux_decl_228 m j) (p ^ m)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [aux_sym_377, Finsupp.weight_apply, Pi.one_apply, one_mul]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [aux_sym_3308, aux_decl_228, nsmul_eq_mul, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp

theorem aux_lem_3763 : AuxNs4567 := by
  intro p _ r m k j hk
  haveI : CharP (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p)).injective p
  let v := aux_decl_228 m j
  have hsupp : (X v ^ p ^ m : AuxStruct4 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (fun _ : Fin 7 => m + 1)).support =
      {Finsupp.single v (p ^ m)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have aux_sym_8921 := finsupp_eq_of_prime_lem_9 p m j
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
  · rw [coeff_aeval_of_mvpoly_lem_5]
    simp only [AlgHom.toLinearMap_apply, map_pow, aux_lem_23598]
    rfl

end aux_sym_5167.A
