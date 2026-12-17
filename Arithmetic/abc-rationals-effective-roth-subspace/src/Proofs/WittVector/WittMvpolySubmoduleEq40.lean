import Proofs.MvPolynomial.MvpolySubmoduleAlgHom13
import Proofs.MvPolynomial.MvpolySubmoduleAlgHomEq4
import Proofs.WittVector.WittMvpolyAlgHom5

section

noncomputable section

namespace aux_sym_4781.AuxNs2318

open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_4781.aux_sym_9450
open aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2270 (aux_decl_674 aux_lem_6972 witt_alg_hom_lem aux_mem_lem_1915
  aux_eq_lem_12973 finsupp_eq_lem_38)
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

section Renaming

variable {p : ℕ} {ι κ : Type} {dep : ι → ℕ} {h_step_5712 : κ → ℕ} {K : Type} [CommRing K]
  {S : Type} [CommRing S] [Algebra K S]

private theorem aux_eq_lem_11070 (φ : κ → ι) (h : ∀ k, h_step_5712 k = dep (φ k)) (z : aux_sym_3628 p ι S) :
    ev K h_step_5712 (fun k => z (φ k)) = (ev K dep z).comp (rename (aux_decl_674 φ h)) :=
  MvPolynomial.algHom_ext fun _ => by simp only [AlgHom.comp_apply, rename_X, aux_lem_23598]; rfl

private theorem aux_mem_lem_1543 (φ : κ → ι) (h : ∀ k, h_step_5712 k = dep (φ k)) {ω : ι → ℝ} {γ : ℝ}
    {Q : AuxStruct4 K h_step_5712} (hQ : Q ∈ submoduleDef_52 p h_step_5712 K (fun k => ω (φ k)) γ) :
    rename (aux_decl_674 φ h) Q ∈ submoduleDef_52 p dep K ω γ := by
  classical
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  change γ ≤ aux_sym_377 p ω _
  rw [aux_eq_lem_12973]
  exact hQ (mem_support_iff.2 hb)

end Renaming

private theorem coeff_aeval_of_mvpoly_lem_5 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m : ℕ)
    (f : MvPolynomial (aux_sym_5167.aux_sym_349.AuxStruct24 r) ℤ) :
    aux_sym_2528 p (auxDef_10575 r m) K (map (Int.castRingHom K) f) =
      (aeval (aux_sym_3790 p (auxDef_10575 r m) K) f).coeff 0 ^ p ^ m := by
  have : CharP (AuxStruct4 K (auxDef_10575 r m)) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  have : ExpChar (AuxStruct4 K (auxDef_10575 r m)) p := ExpChar.prime Fact.out
  have h : (aux_sym_2528 p (auxDef_10575 r m) K).toRingHom.comp (map (Int.castRingHom K)) =
      (iterateFrobenius (AuxStruct4 K (auxDef_10575 r m)) p m).comp
        (WittVector.constantCoeff.comp (aeval (aux_sym_3790 p (auxDef_10575 r m) K)).toRingHom) :=
    MvPolynomial.ringHom_ext (fun a => by rw [eq_intCast C a, map_intCast, map_intCast]) fun l => by
      simp only [RingHom.coe_comp, Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_X, iterateFrobenius_def, aux_sym_2528, Nat.add_sub_cancel]
      rfl
  have := RingHom.congr_fun h f
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, iterateFrobenius_def] at this
  exact this

theorem mem_of_prime_lem_2 (p : ℕ) [Fact p.Prime] (r m k : ℕ) (j : Fin 7) (hk : 1 ≤ k) :
    aux_sym_2528 p (auxDef_10575 r m) (aux_sym_7932 p) (map (Int.castRingHom _) (aux_sym_5167.aux_sym_349.rel r j)) ∈
      submoduleDef_66 p (aux_sym_7932 p) r m k := by
  have : CharP (aux_sym_7932 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (aux_sym_7932 p)).injective p
  let v : aux_sym_384 fun _ : Fin 7 => m + 1 := ⟨(j, 0), Nat.succ_pos m⟩
  have hsupp : (X v ^ p ^ m : AuxStruct4 (aux_sym_7932 p) fun _ : Fin 7 => m + 1).support =
      {Finsupp.single v (p ^ m)} :=
    support_X_pow v _
  have aux_sym_8921 : aux_sym_377 p 1 (Finsupp.single v (p ^ m)) = 1 := by
    have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    rw [finsupp_eq_lem_38, aux_sym_3308]
    simp [v, pow_succ]
    field_simp
  refine Submodule.mem_map.2 ⟨X v ^ p ^ m, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (aux_iff_lem_1923 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    rw [ha, aux_sym_8921]
  · refine (aux_sym_6919 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    rw [ha, aux_sym_8921]
    exact_mod_cast hk
  · rw [coeff_aeval_of_mvpoly_lem_5, AlgHom.toLinearMap_apply, map_pow, aux_lem_23598]
    rfl

section Copy

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ) (i : Fin d)

omit [Fact p.Prime] in
private theorem aux_lem_1553 :
    auxDef_2077 p K d r m i = rename (aux_decl_674 (fun y : aux_sym_5167.aux_sym_349.AuxStruct24 r => (y, i)) (h_step_5712 := auxDef_10575 r m)
      (dep := auxDef_6823 d r m) fun _ => rfl) :=
  aux_lem_6972 (p := p) _

private theorem witt_lem_9 (y : aux_sym_5167.aux_sym_349.AuxStruct24 r) :
    WittVector.map (auxDef_2077 p K d r m i).toRingHom (aux_sym_3790 p (auxDef_10575 r m) K y) =
      aux_sym_3790 p (auxDef_6823 d r m) K (y, i) := by
  rw [aux_lem_1553]
  exact witt_alg_hom_lem _ y

private theorem ring_hom_eq_lem_47 :
    aux_sym_3628.map (auxDef_2077 p K d r m i : AuxStruct4 K (auxDef_10575 r m) →+* AuxStruct4 K (auxDef_6823 d r m))
      (aevalDef_23 p K r m) = fun j => aevalDef_15 p K d r m (j, i) := by
  funext j
  unfold aux_sym_3628.map aevalDef_23 aevalDef_15
  rw [aeval_def, aeval_def, eval₂_comp_left,
    RingHom.ext_int ((WittVector.map _).comp (algebraMap ℤ _)) (algebraMap ℤ _)]
  congr 1
  funext y
  exact witt_lem_9 p K d r m i y

end Copy

theorem le_of_prime_lem_31 (p : ℕ) [Fact p.Prime] (d r m k : ℕ) (i : Fin d) :
    (submoduleDef_66 p (aux_sym_7932 p) r m k).map (auxDef_2077 p (aux_sym_7932 p) d r m i).toLinearMap ≤
      submoduleDef_135 p (aux_sym_7932 p) d r m k := by
  rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩
  let φ := aux_decl_674 (fun j : Fin 7 => (j, i)) (h_step_5712 := fun _ : Fin 7 => m + 1)
    (dep := fun _ : Fin 7 × Fin d => m + 1) fun _ => rfl
  refine ⟨rename φ A, ⟨aux_mem_lem_1543 (ω := 1) _ _ hA.1, aux_mem_lem_1915 (ω := 1) _ hA.2⟩, ?_⟩
  rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, aux_eq_lem_16167,
    ring_hom_eq_lem_47, aux_eq_lem_11070 (h_step_5712 := fun _ : Fin 7 => m + 1)
    (dep := fun _ : Fin 7 × Fin d => m + 1) (fun j : Fin 7 => (j, i)) (fun _ => rfl),
    AlgHom.comp_apply]

theorem of_mvpoly_lem_98 (p : ℕ) [Fact p.Prime] (d r m : ℕ) (i : Fin d)
    (f : MvPolynomial (aux_sym_5167.aux_sym_349.AuxStruct24 r) (aux_sym_7932 p)) :
    auxDef_2077 p _ d r m i (aux_sym_2528 p (auxDef_10575 r m) _ f) =
      aux_sym_2528 p (auxDef_6823 d r m) _ (rename (fun y => (y, i)) f) := by
  have key : (auxDef_2077 p (aux_sym_7932 p) d r m i).comp (aux_sym_2528 p (auxDef_10575 r m) _) =
      (aux_sym_2528 p (auxDef_6823 d r m) _).comp (rename fun y => (y, i)) := by
    refine MvPolynomial.algHom_ext fun y => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, aux_sym_2528, aux_sym_2528, aeval_X, aeval_X, map_pow,
      ← witt_lem_9 p _ d r m i y, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key f

theorem aux_sym_2399 (p : ℕ) [Fact p.Prime] (d r m : ℕ) (i : Fin d) (τ : aux_sym_5167.aux_sym_349.AuxStruct24 r → ℝ) (x :
    ℝ)
    (Q : AuxStruct4 (aux_sym_7932 p) (auxDef_10575 r m)) (hQ : Q ∈ submoduleDef_45 p (auxDef_10575 r m) _ τ x) :
    auxDef_2077 p _ d r m i Q ∈ submoduleDef_45 p (auxDef_6823 d r m) _ (fun y => τ y.1) x := by
  rw [aux_lem_1553]
  exact aux_mem_lem_1915 (ω := fun y : aux_sym_5167.aux_sym_349.AuxStruct24 r × Fin d => τ y.1) _ hQ

end aux_sym_4781.AuxNs2318
