import Proofs.Measure.MeasureIntermediateFieldDerivationDefs
import Proofs.Measure.MeasureMvpolyFinrank3

set_option autoImplicit false
noncomputable section
namespace aux_sym_10601.W
open MvPolynomial aux_sym_10583 AuxNs5946

def auxDef_6783 (H : aux_sym_10576) : Prop := ∀ (W : aux_sym_7815) (K : W.F), H W K → ∃ (M b : ℕ) (θ : AuxNs1847 ℂ M (W.d ^ b)) (B : Set (Fin (M + 1) → ℂ)) (U : AuxNs70 θ B)
  (c : Fin (M + 1) → W.Ω) (a : W.Ω), 0 < b ∧ A.Std U ∧ A.aux_sym_6157 U ∧ aux_decl_224 (aux_sym_138 c) = K ∧ ((W.s ^ b) ∘ c = a • fun i => aeval c (θ.F i)) ∧
    ∀ (e : ℕ) (P : MvPolynomial (Fin (M + 1)) ℂ), P.IsHomogeneous e → (aeval c P = 0 ↔ ∀ x ∈ B, eval x P = 0)
def auxDef_168 (A : A.aux_sym_6599) : aux_sym_4554 := fun _ _ x => A.h x
def auxDef_6731 (H : aux_sym_10576) : Prop := ∀ (W : aux_sym_7815) (T : W.F) (τ : ℂ ≃+* ℂ), AuxStruct325 T → ∃ (W' : aux_sym_7815) (e : W'.Ω →+* W.Ω), W'.d ∈ Submonoid.powers W.d ∧ Set.range e = T ∧
  (∀ c, e (algebraMap ℂ _ (τ c)) = algebraMap ℂ _ c) ∧ ∀ (K K₁ : W.F) (K' K₁' : W'.F), e '' K' = K → e '' K₁' = K₁ →
    (AuxStruct325 K ↔ AuxStruct325 K') ∧ aux_sym_7125 K = aux_sym_7125 K' ∧ (H W K ↔ H W' K') ∧ (AuxStruct325 K₁ → (auxDef_1317 K K₁ ↔ auxDef_1317 K' K₁') ∧ (aux_sym_1905 K K₁ ↔ aux_sym_1905 K' K₁')) ∧ ∀ O, AuxNs235 O →
      AuxNs235 (W := W') (O.comap e) ∧ (AuxStruct325 K → ∀ j, aux_sym_9049 O K j ↔ aux_sym_9049 (O.comap e) K' j) ∧ ∀ A A' : aux_sym_10601.A.aux_sym_6599, (∀ n (x : Fin n → ℂ), A'.h (τ ∘ x) = A.h x) →
        aux_sym_270 (auxDef_168 A) O → aux_sym_270 (W := W') (auxDef_168 A') (O.comap e)
def auxDef_9893 (H : aux_sym_10576) : Prop := (∀ A n, auxDef_2880 H (auxDef_168 A) n) → auxDef_12987 H → auxDef_6783 H → A.aux_sym_8411

theorem top (H : aux_sym_10576) (aux_sym_5846 : auxDef_12031) (aux_sym_5035 : auxDef_12987 H) (aux_sym_8248 : auxDef_4486 H) (g : auxDef_14198 H) (aux_sym_10581 : ∀ A, AuxNs6134 (auxDef_168 A)) (h_step_40029 : ∀ A, aux_sym_5329 H (auxDef_168 A))
    (aux_sym_6786 : ∀ A, auxDef_312 H (auxDef_168 A)) (aux_sym_1319 : aux_sym_349) (e : auxDef_8263) (aux_sym_6944 : auxDef_12274) (aux_sym_843 : auxDef_4007) (aux_sym_1843 : auxDef_9389) (u : auxDef_6783 H) (aux_sym_8806 : auxDef_9893 H)
    (aux_sym_5902 : A.complexDef_108) (hh : A.aux_decl_241) (aux_sym_3836 : A.complexDef_333) (t : A.auxDef_6280) : auxDef_11933 ∧ AuxNs4944 :=
  t aux_sym_5902 hh (aux_sym_8806 (fun A => aux_decl_21 H _ aux_sym_5846 aux_sym_5035 aux_sym_8248 g (aux_sym_302 (aux_sym_6786 A) aux_sym_1319 e aux_sym_6944 aux_sym_843 aux_sym_1843) (aux_sym_10581 A) (h_step_40029 A)) aux_sym_5035 u) aux_sym_3836

end aux_sym_10601.W
