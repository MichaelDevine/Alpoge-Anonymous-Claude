import Proofs.MvPolynomial.MvpolySubmodulePrime10
import Proofs.WittVector.WittMvpolyAlgHom12

noncomputable section
namespace aux_sym_5167.A
open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349
open aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2270 (aux_decl_674 aux_lem_6972 witt_alg_hom_lem aux_mem_lem_1915 aux_eq_lem_12973)

section aux_sym_2811
variable {p : ℕ} {ι κ : Type} {dep : ι → ℕ} {h_step_5712 : κ → ℕ} {K : Type} [CommRing K]
  {S : Type} [CommRing S] [Algebra K S]

theorem aux_eq_lem_11070 (φ : κ → ι) (h : ∀ k, h_step_5712 k = dep (φ k)) (z : aux_sym_3628 p ι S) :
    ev K h_step_5712 (fun k => z (φ k)) = (ev K dep z).comp (rename (aux_decl_674 φ h)) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, rename_X, aux_lem_23598, aux_lem_23598]
  rfl

theorem aux_mem_lem_1238 (φ : κ → ι) (h : ∀ k, h_step_5712 k = dep (φ k)) {ω : ι → ℝ} {γ : ℝ} {Q : AuxStruct4 K h_step_5712}
    (hQ : Q ∈ submoduleDef_52 p h_step_5712 K (fun k => ω (φ k)) γ) : rename (aux_decl_674 φ h) Q ∈ submoduleDef_52 p dep K ω γ := by
  classical
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  show γ ≤ aux_sym_377 p ω _
  rw [aux_eq_lem_12973]
  exact hQ (mem_support_iff.2 hb)

end aux_sym_2811

section copy
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ) (i : Fin d)

theorem aux_eq_lem_10117 :
    auxDef_2077 p K d r m i = rename (aux_decl_674 (fun y : AuxStruct24 r => (y, i)) (h_step_5712 := auxDef_994 r m) (dep := auxDef_3531 d r m) fun _ => rfl) :=
  aux_lem_6972 (p := p) _

theorem witt_eq_lem_22 (y : AuxStruct24 r) :
    WittVector.map (auxDef_2077 p K d r m i).toRingHom (aux_sym_3790 p (auxDef_994 r m) K y) = aux_sym_3790 p (auxDef_3531 d r m) K (y, i) := by
  rw [aux_eq_lem_10117]
  exact witt_alg_hom_lem _ y

theorem ring_hom_eq_lem_87 :
    aux_sym_3628.map (auxDef_2077 p K d r m i : AuxStruct4 K (auxDef_994 r m) →+* AuxStruct4 K (auxDef_3531 d r m)) (auxDef_7047 p K r m) = fun j => aevalDef_32 p K d r m (j, i) := by
  funext j
  simp only [aux_sym_3628.map, auxDef_7047, aevalDef_32]
  rw [aeval_def, aeval_def, eval₂_comp_left,
    RingHom.ext_int ((WittVector.map _).comp (algebraMap ℤ _)) (algebraMap ℤ _)]
  congr 1
  funext y
  exact witt_eq_lem_22 p K d r m i y

theorem aux_le_lem_884 (k : ℕ) : (submoduleDef_98 p K r m k).map (auxDef_2077 p K d r m i).toLinearMap ≤ submoduleDef_59 p K d r m k := by
  intro Q hQ
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hQ
  obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hP
  have hA' := Submodule.mem_inf.1 hA
  refine Submodule.mem_map.2 ⟨rename (aux_decl_674 (fun j : Fin 7 => (j, i))
    (h_step_5712 := fun _ : Fin 7 => m + 1) (dep := fun _ : Fin 7 × Fin d => m + 1) fun _ => rfl) A,
    Submodule.mem_inf.2 ⟨aux_mem_lem_1238 (ω := 1) _ _ hA'.1, aux_mem_lem_1915 (ω := 1) _ hA'.2⟩, ?_⟩
  simp only [AlgHom.toLinearMap_apply]
  rw [aux_eq_lem_16167, ring_hom_eq_lem_87, aux_eq_lem_11070 (h_step_5712 := fun _ : Fin 7 => m + 1)
    (dep := fun _ : Fin 7 × Fin d => m + 1) (fun j : Fin 7 => (j, i)) (fun _ => rfl) (aevalDef_32 p K d r m),
    AlgHom.comp_apply]

theorem eq_of_mvpoly_lem_122 (f : MvPolynomial (AuxStruct24 r) K) :
    auxDef_2077 p K d r m i (aux_sym_2528 p (auxDef_994 r m) K f) = aux_sym_2528 p (auxDef_3531 d r m) K (rename (fun y => (y, i)) f) := by
  have key : (auxDef_2077 p K d r m i).comp (aux_sym_2528 p (auxDef_994 r m) K) = (aux_sym_2528 p (auxDef_3531 d r m) K).comp (rename fun y => (y, i)) := by
    refine MvPolynomial.algHom_ext fun y => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, aux_sym_2528, aux_sym_2528, aeval_X, aeval_X, map_pow,
      ← witt_eq_lem_22 p K d r m i y, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key f

theorem aux_mem_lem_1026 (τ : AuxStruct24 r → ℝ) (x : ℝ) (Q : AuxStruct4 K (auxDef_994 r m)) (hQ : Q ∈ submoduleDef_45 p (auxDef_994 r m) K τ x) :
    auxDef_2077 p K d r m i Q ∈ submoduleDef_45 p (auxDef_3531 d r m) K (fun y => τ y.1) x := by
  rw [aux_eq_lem_10117]
  exact aux_mem_lem_1915 (ω := fun y : AuxStruct24 r × Fin d => τ y.1) _ hQ

end copy

theorem aux_lem_19575 : AuxNs6052 := fun p _ d r m k i =>
  ⟨aux_le_lem_884 p _ d r m i k, eq_of_mvpoly_lem_122 p _ d r m i, fun τ x Q hQ => aux_mem_lem_1026 p _ d r m i τ x Q hQ⟩

end aux_sym_5167.A
