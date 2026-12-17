import Proofs.Topology.ZmodPrimeFilter11
import Proofs.Measure.MeasureTendstoEventuallyEq

open scoped NNReal
noncomputable section
namespace aux_sym_5167.G
open aux_sym_4249 aux_sym_4249.AuxNs1028

section Frames
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

def auxDef_2897 {A : Type} [CommRing A] (y : ι → A) : (AuxStruct196 dep → A) →+ (AuxStruct196 dep → A) where
  toFun := aux_sym_53 dep y
  map_zero' := by
    funext ⟨β, b⟩
    cases b <;> simp [aux_sym_53]
  map_add' v w := by
    funext ⟨β, b⟩
    cases b
    · simp only [aux_sym_53, Pi.add_apply, smul_eq_mul]
      ring
    · rfl

theorem aux_surjective_lem_70 {A : Type} [CommRing A] (y : ι → A) :
    Function.Surjective (auxDef_2897 (dep := dep) y) := fun v =>
  ⟨aux_sym_53 dep (-y) v, by
    funext ⟨β, b⟩
    cases b <;> simp [auxDef_2897, aux_sym_53]⟩

end Frames

section Weights
variable {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {n : ℕ}

theorem aux_lt_lem_1127 (hd : ∀ l, dep l ≤ n) (β : aux_sym_788 dep) : aux_sym_788.aux_decl_404 β < n := lt_of_lt_of_le β.2 (hd _)

end Weights

end aux_sym_5167.G
