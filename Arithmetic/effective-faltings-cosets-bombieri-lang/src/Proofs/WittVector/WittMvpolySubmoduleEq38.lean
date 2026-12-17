module
public import Proofs.WittVector.WittMvpolyPrime14
public import Proofs.WittVector.WittMvpolyAlgHom5

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs477.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.AuxNs477
open aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2270 (aux_decl_674 aux_lem_6972 witt_alg_hom_lem aux_mem_lem_1915 aux_eq_lem_12973)

namespace AuxNs6052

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

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ) (i : Fin d)

omit [Fact p.Prime] in
theorem aux_lem_1553 :
    auxDef_2077 p K d r m i =
      rename (aux_decl_674 (fun y : AuxNs4792 r => (y, i)) (h_step_5712 := auxDef_994 r m) (dep := auxDef_654 d r m) fun _ => rfl) :=
  aux_lem_6972 (p := p) _

theorem witt_lem_9 (y : AuxNs4792 r) :
    WittVector.map (auxDef_2077 p K d r m i).toRingHom (aux_sym_3790 p (auxDef_994 r m) K y) = aux_sym_3790 p (auxDef_654 d r m) K (y, i) := by
  rw [aux_lem_1553]
  exact witt_alg_hom_lem _ y

theorem witt_ring_hom_lem_19 :
    (WittVector.map (p := p) (auxDef_2077 p K d r m i).toRingHom).comp (WittVector.map (p := p) (C : K →+* AuxStruct4 K (auxDef_994 r m))) =
      WittVector.map (p := p) (C : K →+* AuxStruct4 K (auxDef_654 d r m)) := by
  refine RingHom.ext fun x => WittVector.ext fun n => ?_
  rw [RingHom.comp_apply, WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact (auxDef_2077 p K d r m i).commutes (x.coeff n)

theorem ring_hom_of_witt_mvpoly_lem (ρ : Fin d → Fin 5 → MvPolynomial (AuxNs4792 r) (WittVector p K)) :
    aux_sym_3628.map (auxDef_2077 p K d r m i : AuxStruct4 K (auxDef_994 r m) →+* AuxStruct4 K (auxDef_654 d r m)) (auxDef_7047 p K r m (ρ i)) =
      fun j => wittMvpolyRingHomDef_3 p K d r m ρ (j, i) := by
  funext j
  simp only [aux_sym_3628.map, auxDef_7047, wittMvpolyRingHomDef_3]
  rw [eval₂_comp_left]
  have h := witt_ring_hom_lem_19 p K d r m i
  simp only [AlgHom.toRingHom_eq_coe] at h
  rw [h]
  congr 1
  funext y
  exact witt_lem_9 p K d r m i y

theorem le_of_witt_mvpoly_lem_5 (k : ℕ) (ρ : Fin d → Fin 5 → MvPolynomial (AuxNs4792 r) (WittVector p K)) :
    (submoduleDef_98 p K r m k (ρ i)).map (auxDef_2077 p K d r m i).toLinearMap ≤ submoduleDef_59 p K d r m k ρ := by
  intro Q hQ
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hQ
  obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hP
  have hA' := Submodule.mem_inf.1 hA
  refine Submodule.mem_map.2 ⟨rename (aux_decl_674 (fun j : Fin 5 => (j, i))
    (h_step_5712 := fun _ : Fin 5 => m + 1) (dep := fun _ : Fin 5 × Fin d => m + 1) fun _ => rfl) A,
    Submodule.mem_inf.2 ⟨aux_mem_lem_1238 (ω := 1) _ _ hA'.1, aux_mem_lem_1915 (ω := 1) _ hA'.2⟩, ?_⟩
  simp only [AlgHom.toLinearMap_apply]
  rw [aux_eq_lem_16167, ring_hom_of_witt_mvpoly_lem, aux_eq_lem_11070 (h_step_5712 := fun _ : Fin 5 => m + 1)
    (dep := fun _ : Fin 5 × Fin d => m + 1) (fun j : Fin 5 => (j, i)) (fun _ => rfl) (wittMvpolyRingHomDef_3 p K d r m ρ),
    AlgHom.comp_apply]

theorem of_mvpoly_lem_98 (f : MvPolynomial (AuxNs4792 r) K) :
    auxDef_2077 p K d r m i (aux_sym_2528 p (auxDef_994 r m) K f) = aux_sym_2528 p (auxDef_654 d r m) K (rename (fun y => (y, i)) f) := by
  have key : (auxDef_2077 p K d r m i).comp (aux_sym_2528 p (auxDef_994 r m) K) =
      (aux_sym_2528 p (auxDef_654 d r m) K).comp (rename fun y => (y, i)) := by
    refine MvPolynomial.algHom_ext fun y => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, aux_sym_2528, aux_sym_2528, aeval_X, aeval_X, map_pow,
      ← witt_lem_9 p K d r m i y, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key f

omit [Fact p.Prime] in
theorem aux_mem_lem_433 (τ : AuxNs4792 r → ℝ) (x : ℝ) (Q : AuxStruct4 K (auxDef_994 r m)) (hQ : Q ∈ submoduleDef_45 p (auxDef_994 r m) K τ x) :
    auxDef_2077 p K d r m i Q ∈ submoduleDef_45 p (auxDef_654 d r m) K (fun y => τ y.1) x := by
  rw [aux_lem_1553]
  exact aux_mem_lem_1915 (ω := fun y : AuxNs4792 r × Fin d => τ y.1) _ hQ

end AuxNs6052

open AuxNs6052 in
theorem aux_lem_19575 : AuxNs6052 := fun p _ K _ d r m k ρ i =>
  ⟨le_of_witt_mvpoly_lem_5 p K d r m i k ρ, of_mvpoly_lem_98 p K d r m i,
    fun τ x Q hQ => aux_mem_lem_433 p K d r m i τ x Q hQ⟩

end aux_sym_5167.AuxNs477.aux_sym_9507
