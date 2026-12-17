module
public import Proofs.Derivation.DerivationMvpolyFinset6
public import Proofs.NumberField.NumberFieldMvpolyMatrix86
public import Proofs.MvPolynomial.MvpolyAlgHomOptionEq
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq42

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389.AuxNs5173
open NumberField MvPolynomial aux_sym_5167.V.aux_sym_7037

variable {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {r : ℕ} {h_step_17734 : Type} [Fintype h_step_17734]
  {ρ : h_step_17734 → MvPolynomial (Fin (r + 1)) k} {ω : AuxNs2798 ρ} {F : Type} [Field F] [Algebra k F]
  {ι T : Type} {x : ι → F} {w : ι → MvPowerSeries T F} {J : MvPolynomial ι ℤ}
  {aux_sym_6867 : T → ι → MvPolynomial ι ℤ} {m aux_sym_879 : ℕ}

theorem aux_sym_3850 (hD : AuxNs4373 g θ ρ ω) (hgm : g ≤ m) (o : Fin (r + 1))
    (aux_sym_10735 : Fin (r + 1) → ι) (h_step_10021 : ι) (h_step_15263 : x h_step_10021 = algebraMap k F θ)
    (h_step_9057 : w h_step_10021 = algebraMap F (MvPowerSeries T F) (x h_step_10021)) (h_step_46571 : ∀ t l, aux_sym_388 aux_sym_879 (aux_sym_6867 t l))
    (h_step_10580 : ∀ t l, aeval w J * MvPowerSeries.pderiv t (w l) = aeval w (aux_sym_6867 t l)) (a : Fin ω.g)
    (t : T) : AuxNs302 w J 1 (2 * m + aux_sym_879) (aux_sym_7259 ω o w aux_sym_10735 a t) := by
  have hr := hD.aux_le_lem_9187
  have hc := hD.aux_eq_lem_12386
  have h_step_36023 : ∀ l, AuxNs302 w J 0 g (aeval (fun l ↦ w (aux_sym_10735 l)) (ω.c a o l)) := by
    intro l
    obtain ⟨q, hq, hs⟩ := hc a o l
    set y : Option (Fin (r + 1)) → MvPowerSeries T F := fun o' ↦ o'.elim (w h_step_10021) (w ∘ aux_sym_10735)
    have hy : y none = algebraMap k (MvPowerSeries T F) θ := by
      simp only [y, Option.elim_none, h_step_9057, h_step_15263, ← IsScalarTower.algebraMap_apply]
    have hspec := aeval_eq_of_mvpoly_alg_hom_lem_7 (L := MvPowerSeries T F) θ q y hy
    rw [hs] at hspec
    have h_step_19652 : aeval y q = aeval w (rename (fun o' ↦ o'.elim h_step_10021 aux_sym_10735) q) := by
      rw [aeval_rename]
      exact congrArg (fun z ↦ aeval z q) (funext fun o' ↦ by cases o' <;> rfl)
    have h_step_38277 : aeval (fun l ↦ w (aux_sym_10735 l)) (ω.c a o l) =
        aeval w (rename (fun o' ↦ o'.elim h_step_10021 aux_sym_10735) q) := by
      rw [← h_step_19652]
      simp only [MvPolynomial.aeval_def, algebraMap_int_eq] at hspec ⊢
      rw [RingHom.ext_int (algebraMap ℤ (MvPowerSeries T F)) (Int.castRingHom _)]
      exact hspec.symm
    rw [h_step_38277]
    exact aeval_of_mvpoly_lem_60 (aux_sym_388.rename _ hq)
  have h_step_12338 : ∀ l ∈ (Finset.univ : Finset (Fin (r + 1))), AuxNs302 w J 1 (g + aux_sym_879)
      (aeval (fun l ↦ w (aux_sym_10735 l)) (ω.c a o l) * MvPowerSeries.pderiv t (w (aux_sym_10735 l))) := by
    intro l _
    simpa using (h_step_36023 l).mul (mvpoly_of_aeval_lem h_step_46571 h_step_10580 t (aux_sym_10735 l))
  have hsum := AuxNs302.aux_sym_39 Finset.univ h_step_12338
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  exact hsum.mono (by omega)

theorem of_mvpoly_alg_hom_lem_22 (hD : AuxNs4373 g θ ρ ω) (hgm : g ≤ m) (o : Fin (r + 1))
    (aux_sym_10735 : Fin (r + 1) → ι) (h_step_10021 : ι) (h_step_15263 : x h_step_10021 = algebraMap k F θ)
    (h_step_9057 : w h_step_10021 = algebraMap F (MvPowerSeries T F) (x h_step_10021)) (h_step_46571 : ∀ t l, aux_sym_388 aux_sym_879 (aux_sym_6867 t l))
    (h_step_10580 : ∀ t l, aeval w J * MvPowerSeries.pderiv t (w l) = aeval w (aux_sym_6867 t l)) {n : ℕ}
    (ν : Fin n ≃ T) (I : Fin n → Fin ω.g) :
    AuxNs302 w J n (n * (2 * m + aux_sym_879 + n)) (matrixDetDef_3 ω o w aux_sym_10735 ν I) := by
  have h := AuxNs302.det (M := Matrix.of fun i j ↦ aux_sym_7259 ω o w aux_sym_10735 (I i) (ν j))
    (fun i j ↦ aux_sym_3850 hD hgm o aux_sym_10735 h_step_10021 h_step_15263 h_step_9057 h_step_46571 h_step_10580 (I i) (ν j))
  simpa [matrixDetDef_3, Fintype.card_fin] using h

end AuxNs3019.AuxNs4389.AuxNs5173
