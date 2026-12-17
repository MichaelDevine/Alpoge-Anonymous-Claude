import Proofs.WittVector.WittMvpolySubmodule26

noncomputable section
namespace aux_sym_5167.E.AuxNs5223
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

theorem coeff_aeval_of_mvpoly_lem_10 {σ : Type} [Fintype σ] (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (n : ℕ) (P : MvPolynomial σ ℤ) :
    ((aeval (aux_sym_3790 p (fun _ : σ => n) K) P).coeff 0) ^ p ^ (n - 1) =
      aux_sym_2528 p (fun _ : σ => n) K (map (Int.castRingHom K) P) := by
  classical
  haveI : CharP (AuxStruct4 K (fun _ : σ => n)) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  haveI : ExpChar (AuxStruct4 K (fun _ : σ => n)) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (aux_sym_2528 p (fun _ : σ => n) K).toRingHom.comp (map (Int.castRingHom K)) =
      (iterateFrobenius (AuxStruct4 K (fun _ : σ => n)) p (n - 1)).comp
        ((WittVector.constantCoeff (p := p)).comp (aeval (aux_sym_3790 p (fun _ : σ => n) K)).toRingHom) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun l => ?_)
    · exact RingHom.congr_fun (RingHom.ext_int (((aux_sym_2528 p (fun _ : σ => n) K).toRingHom.comp
        (map (Int.castRingHom K))).comp C) (((iterateFrobenius (AuxStruct4 K (fun _ : σ => n)) p (n - 1)).comp
        ((WittVector.constantCoeff (p := p)).comp (aeval (aux_sym_3790 p (fun _ : σ => n) K)).toRingHom)).comp C)) a
    · simp only [RingHom.coe_comp, Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_X, iterateFrobenius_def, aux_sym_2528]
      rfl
  have := RingHom.congr_fun h P
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    iterateFrobenius_def] at this
  exact this.symm

theorem finsupp_eq_of_prime_lem_2 {σ : Type} (p : ℕ) [Fact p.Prime] (m : ℕ) (v : aux_sym_384 (fun _ : σ => m + 1))
    (aux_sym_6589 : v.1.2 = 0) : aux_sym_377 p (1 : σ → ℝ) (Finsupp.single v (p ^ m)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [aux_sym_377, Finsupp.weight_apply, Pi.one_apply, one_mul]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [aux_sym_3308, aux_sym_6589, nsmul_eq_mul, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp

theorem aux_lem_20942 : mvpolyPrimeCoeffDef_2 := by
  intro ι κ φ _ _ _ n s k hn hk τ ρ u p _ i
  haveI : CharP (aux_sym_1256.aux_sym_7932 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (aux_sym_1256.aux_sym_7932 p)).injective p
  have h_step_36098 := coeff_aeval_of_mvpoly_lem_10 p (aux_sym_1256.aux_sym_7932 p) n (mvpolyDef_326 (s := s) n k τ ρ u i)
  refine ⟨h_step_36098, ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h_step_6777 : 1 ≤ aux_sym_1369 k := by
    have h_step_21241 := Nat.one_le_pow 8 k hk
    unfold aux_sym_1369
    omega
  let v : aux_sym_384 (fun _ : auxDef_12142 κ φ s => m + 1) := ⟨(i, 0), Nat.succ_pos m⟩
  have hsupp : (X v ^ p ^ m : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : auxDef_12142 κ φ s => m + 1)).support =
      {Finsupp.single v (p ^ m)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have aux_sym_8921 := finsupp_eq_of_prime_lem_2 (σ := auxDef_12142 κ φ s) p m v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ m, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (aux_iff_lem_1923 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact aux_sym_8921.ge
  · refine (aux_sym_6919 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [aux_sym_8921]
    exact_mod_cast h_step_6777
  · simp only [AlgHom.toLinearMap_apply, map_pow, aux_lem_23598, Nat.add_sub_cancel]
    rfl

end aux_sym_5167.E.AuxNs5223
