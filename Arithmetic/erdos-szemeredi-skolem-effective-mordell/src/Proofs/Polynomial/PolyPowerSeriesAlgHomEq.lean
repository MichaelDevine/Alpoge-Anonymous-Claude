module

public import Proofs.IntermediateField.IntermediateFieldPolyMatrixEq5
public import Proofs.Derivation.DerivationPolyPowerSeries

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
namespace PolyPowerSeriesNs2

open Polynomial IntermediateFieldPolyNs22

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : AuxNs143 k K} {ι : Type} [DecidableEq ι]
  {P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ ι)} (Y : AuxNs447 P)
  {A : Type} [CommRing A] [Algebra k A] [Algebra P.L A] [IsScalarTower k P.L A] (φ : K →ₐ[k] A)

theorem aux_eq_lem_7817 (f g : auxDef_10237 Y) : aux_sym_313 Y (f * g) = polySumDef_19 𝓑 (aux_sym_313 Y f) (aux_sym_313 Y g) :=
  aux_eq_lem_1202 Y (by rw [← aux_eq_lem_5460, aux_eq_lem_9371, aux_eq_lem_9371]; rfl)

theorem aux_lem_3274 (f g : auxDef_10237 Y) : aux_sym_313 Y (f + g) = aux_sym_313 Y f + aux_sym_313 Y g :=
  aux_eq_lem_1202 Y (by rw [aux_sym_10549, aux_eq_lem_9371, aux_eq_lem_9371]; rfl)

theorem alg_hom_eq_zero_lem_32 (c : P.L) :
    aux_sym_313 Y (algebraMap P.L (auxDef_10237 Y) c) = fun l => if l = 0 then C c else 0 :=
  aux_eq_lem_1202 Y (by rw [alg_hom_eq_zero_lem_10]; rfl)

def aux_sym_6692 : auxDef_10237 Y →ₐ[P.L] A where
  toFun f := aux_sym_113 𝓑 φ (aux_sym_313 Y f)
  map_one' := by
    rw [← map_one (algebraMap P.L (auxDef_10237 Y)), alg_hom_eq_zero_lem_32, alg_hom_eq_zero_lem_10, map_one]
  map_mul' f g := by rw [aux_eq_lem_7817, aux_eq_lem_5460]
  map_zero' := by
    rw [← map_zero (algebraMap P.L (auxDef_10237 Y)), alg_hom_eq_zero_lem_32, alg_hom_eq_zero_lem_10, map_zero]
  map_add' f g := by rw [aux_lem_3274, aux_sym_10549]
  commutes' c := by rw [alg_hom_eq_zero_lem_32, alg_hom_eq_zero_lem_10]

theorem eq_of_poly_lem_238 (a : Fin (𝓑.m + 1) → P.L[X]) (h : aux_sym_113 𝓑 Y.y a ∈ auxDef_10237 Y) :
    aux_sym_6692 Y φ ⟨_, h⟩ = aux_sym_113 𝓑 φ a := by
  change aux_sym_113 𝓑 φ (aux_sym_313 Y ⟨_, h⟩) = _
  rw [aux_eq_lem_1202 Y rfl]

theorem aux_eq_lem_3029 (l : Fin (𝓑.m + 1)) : aux_sym_6692 Y φ ⟨_, aux_mem_lem_505 Y l⟩ = φ (𝓑.ω l) := by
  have h : aux_sym_113 𝓑 Y.y (fun j => if j = l then (1 : P.L[X]) else 0) = Y.y (𝓑.ω l) := by
    rw [aux_sym_113, Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (by simp)]; simp
  have h' : aux_sym_113 𝓑 φ (fun j => if j = l then (1 : P.L[X]) else 0) = φ (𝓑.ω l) := by
    rw [aux_sym_113, Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (by simp)]; simp
  rw [← h', ← eq_of_poly_lem_238 Y φ _ (h ▸ aux_mem_lem_505 Y l)]
  congr 1
  exact Subtype.ext h.symm

theorem aeval_eq_of_poly_lem_61 (q : P.L[X]) : aux_sym_6692 Y φ ⟨_, aux_sym_8037 Y q⟩ = aeval (φ 𝓑.t) q := by
  rw [← aux_lem_3686 𝓑 φ q, ← eq_of_poly_lem_238 Y φ _ ((aux_lem_3686 𝓑 Y.y q).symm ▸ aux_sym_8037 Y q)]
  congr 1
  exact Subtype.ext (aux_lem_3686 𝓑 Y.y q).symm

theorem eq_of_alg_hom_lem_130 {A' : Type} [CommRing A'] [Algebra k A'] [Algebra P.L A'] [IsScalarTower k P.L A']
    (ψ : A →ₐ[P.L] A') (φ' : K →ₐ[k] A') (h : ∀ f, ψ (φ f) = φ' f) (f : auxDef_10237 Y) :
    ψ (aux_sym_6692 Y φ f) = aux_sym_6692 Y φ' f := by
  change ψ (aux_sym_113 𝓑 φ _) = aux_sym_113 𝓑 φ' _
  simp only [aux_sym_113, map_sum, map_mul, h]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← aeval_algHom_apply, h]

def aux_sym_42 (p : 𝓑.AuxNs73 ⊕ ι) : auxDef_10237 Y →ₐ[P.L] P.L := aux_sym_6692 Y (P.x p)

def aux_decl_174 (p : 𝓑.AuxNs73 ⊕ ι) : auxDef_10237 Y →ₐ[P.L] PowerSeries P.L := aux_sym_6692 Y (DerivationPolyNs.powerSeriesDef_23 𝓑.D (P.x p))

theorem power_series_eq_lem_33 (p : 𝓑.AuxNs73 ⊕ ι) (f : auxDef_10237 Y) :
    PowerSeries.constantCoeff (aux_decl_174 Y p f) = aux_sym_42 Y p f := by
  let ψ : PowerSeries P.L →ₐ[P.L] P.L :=
    { PowerSeries.constantCoeff with commutes' := fun c => by simp }
  exact eq_of_alg_hom_lem_130 Y (DerivationPolyNs.powerSeriesDef_23 𝓑.D (P.x p)) ψ (P.x p)
    (fun g => by
      change PowerSeries.constantCoeff _ = _
      simp [DerivationPolyNs.aux_eq_lem_8549, DerivationPolyNs.aux_sym_2409]) f

end PolyPowerSeriesNs2
end AuxNs3019.AuxNs6255
