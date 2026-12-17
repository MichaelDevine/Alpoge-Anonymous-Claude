module
public import Proofs.Weierstrass.WeierstrassPrime3

@[expose] public section

namespace AuxNs3019.AuxNs531

open AuxNs3019.AuxNs2509 WeierstrassCurve

private lemma aux_eq_lem_15734 (A B : ℤ) : (weierstrassDef_71 A B).Δ = -16 * (aux_sym_2112 A B : ℚ) := by
  simp only [weierstrassDef_71, aux_sym_2112, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  push_cast
  ring

private lemma eq_of_weierstrass_lem_79 (hinv : weierstrassDef_72)
    {E E' : WeierstrassCurve ℚ} (h : weierstrassDef_54 E = weierstrassDef_54 E') :
    aux_decl_261 E = aux_decl_261 E' := by
  obtain ⟨C, hC⟩ := Quotient.exact h
  rw [← hC, hinv]

theorem aux_lem_14129 : auxDef_8323 := by
  intro hex huniq hinv hfac X
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨A, B⟩ ⟨h_step_23599, hD, hX⟩
    refine ⟨weierstrassDef_71 A B, rfl, ?_, ?_⟩
    · rw [aux_eq_lem_15734]
      exact mul_ne_zero (by norm_num) (by exact_mod_cast hD)
    · rwa [hfac A B h_step_23599 hD]
  · rintro ⟨A, B⟩ ⟨h_step_23599, -, -⟩ ⟨A', B'⟩ ⟨h_step_30032, -, -⟩ h
    obtain ⟨rfl, rfl⟩ := huniq A B A' B' h_step_23599 h_step_30032 h
    rfl
  · rintro _ ⟨E, rfl, hE, hX⟩
    obtain ⟨A, B, h_step_23599, hD, aux_sym_446⟩ := hex E hE
    refine ⟨(A, B), ⟨h_step_23599, hD, ?_⟩, aux_sym_446⟩
    rwa [← hfac A B h_step_23599 hD, eq_of_weierstrass_lem_79 hinv aux_sym_446]

end AuxNs3019.AuxNs531
