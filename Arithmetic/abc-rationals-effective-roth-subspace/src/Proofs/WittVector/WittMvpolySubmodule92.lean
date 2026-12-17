import Proofs.WittVector.WittMvpolyMatrix60

noncomputable section
namespace aux_sym_4781.AuxNs4098.AuxNs2724
open aux_sym_5167 aux_sym_5167.AuxNs191 aux_sym_5167.AuxNs191.AuxNs380
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167

theorem witt_of_ring_hom_prime_lem {p : ℕ} [Fact p.Prime] {S S' : Type} [CommRing S] [CommRing S']
    (f : S →+* S')
    (w : WittVector p S) : WittVector.constantCoeff (WittVector.map f w) =
        f (WittVector.constantCoeff w) :=
  WittVector.map_coeff f w 0

def auxDef_4545 {κ : Type} (m : ℕ) (l : κ) : aux_sym_384 fun _ : κ => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩

theorem finsupp_eq_of_prime_lem_4 (p : ℕ) [Fact p.Prime] {κ : Type} (m : ℕ) (l : κ) :
    aux_sym_377 p (1 : κ → ℝ) (Finsupp.single (auxDef_4545 m l) (p ^ m)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [aux_sym_377, Finsupp.weight_apply, Pi.one_apply, one_mul]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [aux_sym_3308, auxDef_4545, nsmul_eq_mul, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp

theorem witt_eval_of_mvpoly_lem_2 (p : ℕ) [Fact p.Prime] (m : ℕ) (R : Type) [CommRing R]
    (σ : R →+* WittVector p (aux_sym_1256.aux_sym_7932 p)) {ι κ : Type} (i : κ) (f : MvPolynomial ι R) :
    aux_sym_2528 p (fun _ : ι × κ => m + 1) (aux_sym_1256.aux_sym_7932 p)
            (map ((iterateFrobenius (aux_sym_1256.aux_sym_7932 p) p m).comp ((WittVector.constantCoeff).comp σ))
              (rename (fun l => (l, i)) f)) =
      (WittVector.constantCoeff (eval₂ ((WittVector.map C).comp σ)
        (fun l => aux_sym_3790 p (fun _ : ι × κ => m + 1) (aux_sym_1256.aux_sym_7932 p) (l, i)) f)) ^ p ^ m := by
  haveI : CharP (aux_sym_1256.aux_sym_7932 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (aux_sym_1256.aux_sym_7932 p)).injective p
  haveI : CharP (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι × κ => m + 1) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ _) p
  haveI : ExpChar (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι × κ => m + 1) p :=
      ExpChar.prime (Fact.out : p.Prime)
  have h : (aux_sym_2528 p (fun _ : ι × κ => m + 1) (aux_sym_1256.aux_sym_7932 p)).toRingHom.comp
      ((map ((iterateFrobenius (aux_sym_1256.aux_sym_7932 p) p m).comp ((WittVector.constantCoeff).comp σ))).comp
        (rename (fun l => (l, i))).toRingHom) =
      (iterateFrobenius (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι × κ => m + 1) p m).comp
        ((WittVector.constantCoeff).comp (eval₂Hom ((WittVector.map C).comp σ)
          (fun l => aux_sym_3790 p (fun _ : ι × κ => m + 1) (aux_sym_1256.aux_sym_7932 p) (l, i)))) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun l => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
          AlgHom.coe_toRingHom,
        rename_C, map_C, eval₂Hom_C, witt_of_ring_hom_prime_lem, iterateFrobenius_def, aux_sym_2528, aeval_C,
        MvPolynomial.algebraMap_eq, map_pow]
    · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
          AlgHom.coe_toRingHom,
        rename_X, map_X, eval₂Hom_X', iterateFrobenius_def, aux_sym_2528, aeval_X, Nat.add_sub_cancel]
      rfl
  have := RingHom.congr_fun h f
  simpa only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    iterateFrobenius_def, coe_eval₂Hom] using this

theorem aux_lem_28728 : wittMatrixRingHomDef_6 := by
  intro N q d t u p _ R _ σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ x i hk
  let v := auxDef_4545 (aux_sym_4757 N q t) (x, i)
  have hsupp : (X v ^ p ^ aux_sym_4757 N q t :
      AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : auxDef_4446 N q d × Fin d => aux_sym_4757 N q t + 1).support =
      {Finsupp.single v (p ^ aux_sym_4757 N q t)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have aux_sym_8921 := finsupp_eq_of_prime_lem_4 p (aux_sym_4757 N q t) (x, i)
  refine Submodule.mem_map.2 ⟨X v ^ p ^ aux_sym_4757 N q t, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (aux_iff_lem_1923 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact aux_sym_8921.ge
  · refine (aux_sym_6919 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [aux_sym_8921]
    exact_mod_cast hk
  · rw [witt_eval_of_mvpoly_lem_2]
    simp only [AlgHom.toLinearMap_apply, map_pow, aux_lem_23598]
    rfl

end aux_sym_4781.AuxNs4098.AuxNs2724
