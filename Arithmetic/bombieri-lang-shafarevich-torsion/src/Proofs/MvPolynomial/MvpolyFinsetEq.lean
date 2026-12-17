import Proofs.MvPolynomial.MvpolyDetCard

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 AuxNs3991
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)

namespace AuxNs2105

variable {s r : ℕ} {φ γ F : Type} [Field F]

theorem aux_eq_lem_16643 (c : γ → F) (z : AuxNs117 s r φ F) (l : Fin s ⊕ Fin r) :
    aux_sym_636 c (auxDef_6660 z) (aux_sym_271 (γ := γ) (φ := φ) l) = z.x l := by
  simp [aux_sym_636, aux_sym_271, auxDef_6660]

theorem aux_eq_lem_3886 (c : γ → F) (z : AuxNs117 s r φ F) (l : Fin s ⊕ Fin r) (k : Fin s) :
    aux_sym_636 c (auxDef_6660 z) (aux_sym_7892 (γ := γ) (φ := φ) l k) = z.ν l k := by
  simp [aux_sym_636, aux_sym_7892, auxDef_6660]

theorem aux_eq_lem_13916 (c : γ → F) (z : AuxNs117 s r φ F) (a : Bool) :
    aux_sym_636 c (auxDef_6660 z) (aux_sym_4795 (γ := γ) (s := s) (r := r) (φ := φ) a) = z.u a := by
  simp [aux_sym_636, aux_sym_4795, auxDef_6660]

theorem aux_eq_lem_7320 (c : γ → F) (z : AuxNs117 s r φ F) :
    aux_sym_636 c (auxDef_6660 z) (size (γ := γ) (s := s) (r := r) (φ := φ) true) = z.v true := by
  simp [aux_sym_636, size, auxDef_6660]

theorem aux_eq_lem_578 (c : γ → F) (z : AuxNs117 s r φ F) (j : Fin (s + 1)) (f : φ) (i : Fin (s + r)) :
    aux_sym_636 c (auxDef_6660 z) (aux_sym_10066 (γ := γ) j f (i, i)) = z.b j f (i, i) := by
  simp [aux_sym_636, aux_sym_10066, auxDef_6660]

end AuxNs2105

open AuxNs2105 in
theorem aux_lem_22463 : AuxNs2105 := by
  intro hF aux_sym_5952 s r D W T θ e t g φ _ _ P 𝓛 _ F _ c z hU h_step_4656
  rw [aux_decl_360, map_prod, Finset.prod_ne_zero_iff]
  intro i _
  rw [map_pow]
  apply pow_ne_zero
  rcases i with l | a | u | j | ⟨j, f, i⟩ | u
  · rw [show auxDef_3914 P 𝓛 (.inl l) = aux_sym_271 l from rfl, aux_eq_lem_16643]
    exact hU.1 l
  · rw [show auxDef_3914 P 𝓛 (.inr (.inl a)) = aux_sym_4795 a from rfl, aux_eq_lem_13916]
    exact (hU.2.1 a).1
  · rw [show auxDef_3914 P 𝓛 (.inr (.inr (.inl u))) = size true from rfl, aux_eq_lem_7320]
    exact (hU.2.1 true).2
  · rw [show auxDef_3914 P 𝓛 (.inr (.inr (.inr (.inl j)))) = detDef_24 P j from rfl,
      (hF s r φ 𝓛.γ F P c (auxDef_6660 z) z fun l k => (aux_eq_lem_3886 c z l k).symm).2]
    exact (hU.2.2 j).1
  · rw [show auxDef_3914 P 𝓛 (.inr (.inr (.inr (.inr (.inl (j, f, i)))))) =
      aux_sym_10066 j f (i, i) from rfl, aux_eq_lem_578]
    exact (hU.2.2 j).2 f i
  · rw [show auxDef_3914 P 𝓛 (.inr (.inr (.inr (.inr (.inr u))))) = auxDef_3176 𝓛 from rfl,
      ← aux_sym_5952 s r φ F 𝓛 c (auxDef_6660 z)]
    simpa only [aux_eq_lem_16643] using h_step_4656

end aux_sym_5167.AuxNs1036
