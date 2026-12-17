import Proofs.Matrix.MatrixIdealRingHomMem
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixRingHomPrime2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.A
open Matrix AuxStruct54 K
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 aux_sym_5458 auxDef_8790 AuxStruct121)
section
variable {n l m : ℕ} {H : aux_sym_7836.AuxNs4060 n l} {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
end
variable {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ} [Fact p.Prime] {e : aux_sym_6649 D C p} {P Q P' Q' : aux_sym_3628 e} {y y' : aux_sym_3583 D.n ℝ}
  {a u η : aux_sym_5046 D.n (aux_sym_1633 p)} {c : AuxStruct121 e.w C e.s 3} {h : aux_sym_5046 e.s.N ℂ} {τ τ₂ : ℂ ≃+* ℂ} {τ' τ₂' : e.w.V →+* e.w.V}
variable (h3 : 3 < p) (fn : auxDef_5492) (G : AuxStruct77 e τ τ')
include h3 fn G
omit h3 fn G
theorem aux_lem_17122 (grp : coprimeDef_27) (fn : auxDef_5492) : ringHomDef_84 := fun D C g aux_sym_10991 => by
  obtain ⟨c1, -, grp⟩ := grp D C g aux_sym_10991
  refine ⟨c1 + 3, by omega, fun p _ e he hc f P => ?_⟩
  obtain ⟨-, G2, aux_sym_8878, aux_sym_2249, -⟩ := grp p e he (by omega)
  have h3 : 3 < p := by omega
  obtain ⟨⟨_, G'⟩, G⟩ := aux_lem_33386 h3 fn aux_sym_2249
  obtain ⟨τ', G⟩ := G f
  have co : ∀ (f : ℕ) a, ((e.σ ^ f : e.K ≃+* e.K) a : ℂ) = (e.v.σ ^ f : ℂ ≃+* ℂ) a := fun f a => by
    induction f with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ f ih => rw [pow_succ', pow_succ']; exact (e.hK.1 _).trans (congrArg e.v.σ ih)
  exact ⟨fun c x h u => (aux_exists_lem_379 h3 fn G u).imp fun _ t => t.1, fun P' s => ⟨fun Q Q' s' =>
    ⟨aux_lem_21718 h3 fn G s s', aux_lem_31481 h3 fn G s s', aux_lem_3072 h3 fn G s s'⟩, fun η g => aux_lem_8213 h3 fn G (of_coprime_lem_7 aux_sym_8878) s (G2 g),
    of_ring_hom_complex_lem_81 s _ (co f), fun P'' s' => by rw [pow_succ']; exact aux_lem_2996 h3 fn G G' s s', fun h b => of_ring_hom_complex_lem_27 h3 fn G s _ (co f) fun a =>
      RingEquiv.congr_fun ((pow_succ e.σ f).symm.trans (pow_succ' e.σ f)) a⟩⟩
end aux_sym_6671.aux_sym_4504.A
