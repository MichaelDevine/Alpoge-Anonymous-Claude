module
public import Proofs.General.AuxLemmas259

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual
open KaehlerDifferential

namespace AuxNs2730

variable {g : ℕ} {L K L' K' : Type} [Field L] [Field K] [Algebra L K] [Field L'] [Field K']
  [Algebra L L'] [Algebra L' K'] [Algebra K K'] [Algebra L K'] [IsScalarTower L L' K']
  [IsScalarTower L K K']

private lemma aux_lem_33312 : SMulCommClass L' K K' :=
  ⟨fun a b x => by simp only [Algebra.smul_def]; ring⟩

attribute [local instance] aux_lem_33312

variable (g L K L' K') in
private def kaehlerLinearMapDef_4 : Ω[K⁄L] [⋀^Fin g]→ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  { ((exteriorPower.ιMulti K' g).toMultilinearMap.restrictScalars K).compLinearMap
      fun _ => (KaehlerDifferential.map L L' K K').restrictScalars K with
    map_eq_zero_of_eq' := fun v i j aux_sym_6589 hij =>
      (exteriorPower.ιMulti K' g).map_eq_zero_of_eq
        (fun k => KaehlerDifferential.map L L' K K' (v k)) (by simp only [aux_sym_6589]) hij }

variable (g L K L' K') in
private def linearMapDef_54 : ⋀[K]^g Ω[K⁄L] →ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  exteriorPower.alternatingMapLinearEquiv (kaehlerLinearMapDef_4 g L K L' K')

private lemma alg_hom_lem_115 (c : K) (x : Fin g → K) :
    linearMapDef_54 g L K L' K' (c • exteriorPower.ιMulti K g fun j => D L K (x j)) =
      algebraMap K K' c • exteriorPower.ιMulti K' g fun j => D L' K' (algebraMap K K' (x j)) := by
  rw [LinearMap.map_smul, linearMapDef_54, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    algebraMap_smul]
  simp [kaehlerLinearMapDef_4]

private lemma alg_hom_eq_lem_35 (φ : K) (x : Fin g → K) :
    linearMapDef_54 g L K L' K' (aux_sym_198 L φ x) = aux_sym_198 L' (algebraMap K K' φ) (algebraMap K K' ∘ x) :=
  alg_hom_lem_115 φ x

theorem sum_lem {n : ℕ} (φ : Fin n → K) (x : Fin n → Fin g → K) (h : ∑ j, aux_sym_198 L (φ j) (x j) = 0) :
    ∑ j, aux_sym_198 L' (algebraMap K K' (φ j)) (algebraMap K K' ∘ x j) = 0 := by
  have := congrArg (linearMapDef_54 g L K L' K') h
  simpa [map_sum, alg_hom_eq_lem_35] using this

end AuxNs2730

public theorem aux_lem_13925 : auxDef_8570 := by
  intro hB L F L' F' _ _ _ _ _ _ _ a ψ g n φ x hψ
  letI : Algebra L L' := a.toAlgebra
  letI : Algebra F F' := ψ.toAlgebra
  letI : Algebra L F' := ((algebraMap L' F').comp a).toAlgebra
  haveI : IsScalarTower L L' F' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower L F F' := IsScalarTower.of_algebraMap_eq fun r => (RingHom.congr_fun hψ r).symm
  have fwd : ∀ {n : ℕ} (φ : Fin n → F) (x : Fin n → Fin g → F), ∑ j, aux_sym_198 L (φ j) (x j) = 0 →
      ∑ j, aux_sym_198 L' (ψ (φ j)) (ψ ∘ x j) = 0 := fun φ x h => AuxNs2730.sum_lem (L := L) (L' := L') φ x h
  refine ⟨fwd φ x, fun _ ⟨T, hT⟩ h => ?_⟩
  obtain ⟨c, hc, -⟩ := ((hB L F g T).2.2 hT).1 (∑ j, aux_sym_198 L (φ j) (x j))
  have h2 : ∑ j : Fin (n + 1), aux_sym_198 L ((Fin.cons (-c) φ : Fin (n + 1) → F) j)
      ((Fin.cons T x : Fin (n + 1) → Fin g → F) j) = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hc]
    simp only [aux_sym_198, neg_smul, neg_add_cancel]
  have h3 := fwd _ _ h2
  rw [Fin.sum_univ_succ] at h3
  simp only [Fin.cons_zero, Fin.cons_succ] at h3
  rw [h, add_zero] at h3
  haveI : CharZero L' := charZero_of_injective_algebraMap a.injective
  have hind : AlgebraicIndependent L' (ψ ∘ T) :=
    (hT.1.map' (f := IsScalarTower.toAlgHom L F F') ψ.injective).extendScalars L'
  have aux_sym_8036 := ((hB L' F' g (ψ ∘ T)).2.1).mp hind
  have aux_sym_4595 : aux_sym_198 L' (ψ (-c)) (ψ ∘ T) = ψ (-c) • aux_sym_198 L' 1 (ψ ∘ T) := by simp [aux_sym_198, smul_smul]
  rw [aux_sym_4595] at h3
  have hc0 : c = 0 := by simpa using (smul_eq_zero.mp h3).resolve_right aux_sym_8036
  rw [hc, hc0]
  simp [aux_sym_198]

end aux_sym_5167.aux_sym_6953.Dual
