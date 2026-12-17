module
public import Proofs.WittVector.WittMvpolyRingHom7

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs5079
open MvPolynomial aux_sym_6310

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

def aux_sym_277 (u : aux_sym_384 dep) : Set (aux_sym_384 dep) := {t | t.1.1 = u.1.1 ∧ t.1.2 < u.1.2}

variable (p K) in
def aux_decl_454 (u : aux_sym_384 dep) : AuxStruct4 (AuxStruct4 K dep) dep := aux_sym_1175 p dep K (X u) - C (X u) - X u

theorem mvpoly_mem_lem_8 {σ R : Type*} [CommRing R] {T : Set σ} {t : σ} (ht : t ∈ T) :
    (X t : MvPolynomial σ R) ∈ supported R T :=
  Algebra.subset_adjoin ⟨t, ht, rfl⟩

theorem mem_of_subring_lem_14 (u : aux_sym_384 dep) (A : Subring (AuxStruct4 (AuxStruct4 K dep) dep))
    (hw : ∀ t ∈ aux_sym_277 u, C (X t) ∈ A) (he : ∀ t ∈ aux_sym_277 u, X t ∈ A) : aux_decl_454 p K u ∈ A := by
  have h := aux_mem_lem_1764 (a := WittVector.map (C : AuxStruct4 K dep →+* AuxStruct4 (AuxStruct4 K dep) dep) (aux_sym_3790 p dep K u.1.1))
    (b := aux_sym_3790 p dep (AuxStruct4 K dep) u.1.1) A u.1.2 (fun i hi => ?_) (fun i hi => ?_)
  · rwa [WittVector.map_coeff, coeff_lem_88, coeff_lem_88, ← witt_ring_hom_lem_10] at h
  · rw [WittVector.map_coeff, coeff_eq_lem_45 (hi.trans u.2)]
    exact hw _ ⟨rfl, hi⟩
  · rw [coeff_eq_lem_45 (hi.trans u.2)]
    exact he _ ⟨rfl, hi⟩

theorem coeff_finsupp_eq_zero_lem_2 {u v : aux_sym_384 dep} (aux_sym_6589 : v ∉ aux_sym_277 u) :
    (aux_decl_454 p K u).coeff (Finsupp.single v 1) = 0 := by
  have h : aux_decl_454 p K u ∈ supported (AuxStruct4 K dep) (aux_sym_277 u) :=
    mem_of_subring_lem_14 u (supported (AuxStruct4 K dep) (aux_sym_277 u)).toSubring
      (fun t _ => Subalgebra.algebraMap_mem _ _) fun t ht => mvpoly_mem_lem_8 ht
  by_contra h0
  exact aux_sym_6589 (mem_supported.1 h ((mem_vars_iff_mem_support v).2 ⟨_, mem_support_iff.2 h0, by simp⟩))

theorem coeff_mem_lem_12 (u : aux_sym_384 dep) (I : aux_sym_87 dep) : (aux_decl_454 p K u).coeff I ∈ supported K (aux_sym_277 u) := by
  obtain ⟨G, hG⟩ := mem_of_subring_lem_14 (p := p) u
    (MvPolynomial.map (σ := aux_sym_384 dep) (supported K (aux_sym_277 u)).toSubring.subtype).range
    (fun t ht => ⟨C ⟨X t, mvpoly_mem_lem_8 ht⟩, map_C _ _⟩) fun t _ => ⟨X t, map_X _ _⟩
  rw [← hG, coeff_map]
  exact (G.coeff I).2

theorem coeff_finsupp_eq_lem_13 [DecidableEq ι] (u v : aux_sym_384 dep) :
    (aux_sym_1175 p dep K (X u)).coeff (Finsupp.single v 1) =
      (if u = v then 1 else 0) + (aux_decl_454 p K u).coeff (Finsupp.single v 1) := by
  have h0 : (0 : aux_sym_87 dep) ≠ Finsupp.single v 1 := (Finsupp.single_ne_zero.2 one_ne_zero).symm
  rw [aux_decl_454, MvPolynomial.coeff_sub, MvPolynomial.coeff_sub, coeff_C, ite_eq_right h0, coeff_X]
  simp only [Finsupp.single_left_inj one_ne_zero]
  ring

end aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs5079
