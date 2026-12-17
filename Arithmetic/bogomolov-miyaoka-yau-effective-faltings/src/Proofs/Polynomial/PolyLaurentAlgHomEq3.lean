import Proofs.Polynomial.PolyLaurentMatrixEq3

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs5282
open AuxNs3968

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {b : Fin k → A} {u : AuxNs1909 k d}

theorem subalgebra_eventually_eq_of_laurent_lem (hF : polyLaurentSubalgebraDef_2) {B : Subalgebra ℂ ℂ⸨X⸩} {γ' : ℕ} (i : A ≤ B) (hA : AuxNs923 A γ)
    (hB : AuxNs923 B γ') (hk : 0 < k) (hφ : AuxNs2916 k φ.1) (hf : AuxNs2916 (k + 1) f.1) (h : Fin k → A) :
    ∀ᶠ T in cofinite, aux_decl_156 (Subalgebra.inclusion i φ) (fun a => Subalgebra.inclusion i (h a)) T = aux_decl_156 φ h T := by
  obtain ⟨-, ⟨c, hc, -⟩, -, hu⟩ := hF A γ k φ f hA hk hφ hf
  obtain ⟨-, -, -, hu'⟩ := hF B γ' k (Subalgebra.inclusion i φ) (Subalgebra.inclusion i f) hB hk hφ hf
  have hc' : aux_decl_124 c (Subalgebra.inclusion i φ) (Subalgebra.inclusion i f) = 0 :=
    Subtype.ext ((laurent_sum_of_subalgebra_lem c _ _).trans ((laurent_sum_of_subalgebra_lem c φ f).symm.trans (congrArg Subtype.val hc)))
  obtain ⟨hsep, hT⟩ := hu 0 (c, Fin.elim0) hc
  refine hsep.mono fun T hs => ?_
  have h₁ := (hT T).2.2 hs
  have h₂ := ((hu' 0 (c, Fin.elim0) hc').2 T).2.2 hs
  have hr : BijOn (fun w : B →ₐ[ℂ] ℂ => w.comp (Subalgebra.inclusion i)) (aux_sym_8060 (Subalgebra.inclusion i φ) T)
      (aux_sym_8060 φ T) := by
    refine ⟨fun _ hw => hw, fun w hw w' hw' e => h₂.injOn hw hw' (DFunLike.congr_fun e f), fun x hx => ?_⟩
    obtain ⟨w, hw, e⟩ := h₂.surjOn (h₁.mapsTo hx)
    exact ⟨w, hw, h₁.injOn hw hx e⟩
  unfold aux_decl_156
  congr 1
  ext a a'
  exact finsum_mem_eq_of_bijOn _ hr fun _ _ => rfl

end aux_sym_5167.aux_sym_7962.AuxNs5282
