module
public import Proofs.MvPolynomial.MvpolyPolyRingHomEq20

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs1476
open MvPolynomial aux_sym_5167.V.aux_sym_7037

variable (S : AuxNs1802)

private theorem eq_of_finset_lem_251 {e : ℕ} {Ω : Type} [Field Ω] [Algebra S.E Ω] {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω} {T : Finset (Fin (S.r + 1))} {w : Fin (S.r + 1) → S.E} (hξ : ξ o = 1)
    (hgen : AuxNs1889 e ξ T w) : w o = 1 := by
  have h := hgen.1 (X o - 1) (by simp [hξ])
  simpa [sub_eq_zero] using h

theorem mem_of_finset_lem_64 {g e : ℕ} {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    {P : S.G.AuxStruct13 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    {T : Finset (Fin (S.r + 1))} (hP : S.AuxNs3565 g P o ξ T) {x : S.G.AuxStruct13 S.E}
    {w : Fin (S.r + 1) → S.E}
    (hx : x.AuxNs346 w) (hgen : AuxNs1889 e ξ T w) : x ∈ S.aux_sym_2671 P := by
  have hξ : ξ o = 1 := hP.1.2.1
  have hw : w o = 1 := eq_of_finset_lem_251 S hξ hgen
  exact (AuxNs3590.AuxStruct13.mvpoly_aeval_iff_lem_9 hP.2.1 hx hξ hw).2 hgen.1

theorem of_alg_hom_finset_lem_10 {g e : ℕ} {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    {P : S.G.AuxStruct13 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} {T : Finset (Fin (S.r + 1))}
    (hP : S.AuxNs3565 g P o ξ T) {τ : S.E ≃ₐ[S.k] S.E}
    (hloc : ∀ x, x ∈ S.aux_sym_2671 P ↔ S.aux_sym_47 τ x ∈ S.aux_sym_2671 P)
    {x : S.G.AuxStruct13 S.E} {w : Fin (S.r + 1) → S.E} (hx : x.AuxNs346 w) (hgen : AuxNs1889 e ξ T w) :
    (S.aux_sym_47 τ x).AuxNs346 (fun l => τ (w l)) ∧ AuxNs1889 e ξ T (fun l => τ (w l)) := by
  have hξ : ξ o = 1 := hP.1.2.1
  have hw : w o = 1 := eq_of_finset_lem_251 S hξ hgen
  have h_step_2274 : (S.aux_sym_47 τ x).AuxNs346 (fun l => τ (w l)) :=
    S.G.aux_lem_17408 S.homogeneous (τ : S.E →ₐ[S.k] S.E) hx
  refine ⟨h_step_2274, ?_, ?_⟩
  · have hmem := (hloc x).1 (mem_of_finset_lem_64 S hP hx hgen)
    exact (AuxNs3590.AuxStruct13.mvpoly_aeval_iff_lem_9 hP.2.1 h_step_2274 hξ (by rw [hw, map_one])).1 hmem
  · rintro ⟨H, h_step_8519, h_step_53716, hH⟩
    refine hgen.2 ⟨H, h_step_8519, h_step_53716, ?_⟩
    have aux_sym_5060 : aeval (fun t : T => τ (w t)) H = τ (aeval (fun t : T => w t) H) :=
      (AlgHom.congr_fun (comp_aeval (R := ℤ) (fun t : T => w t)
        (τ : S.E →+* S.E).toIntAlgHom) H).symm
    rw [aux_sym_5060, map_eq_zero_iff _ τ.injective] at hH
    exact hH

end AuxNs3019.AuxNs3294.AuxNs1476
