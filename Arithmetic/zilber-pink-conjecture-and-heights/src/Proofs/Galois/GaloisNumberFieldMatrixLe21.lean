module
public import Proofs.Integration.IntegralGaloisNumberField4
public import Proofs.Galois.GaloisNumberFieldMatrix46
public import Proofs.Measure.MeasureIntegralGalois22
public import Proofs.Measure.MeasureIntegrableGalois3
public import Proofs.Metric.ZmodPrimeDistEqZero2
import Proofs.Measure.MeasureZmodFinsetLe5
import Proofs.Measure.MeasureZmodDistLe79

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace aux_sym_9833.Field.AuxNs305.AuxNs4686
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace aux_sym_2705

theorem aux_le_lem_6576 {A B C : aux_sym_1797 → Prop} {a c : ℝ} (h : ∀ o, A o → B o ∨ C o) (hB : aux_sym_297 B ≤ a)
    (hC : aux_sym_297 C ≤ c) : aux_sym_297 A ≤ a + c :=
  (aux_sym_9833.aux_le_lem_6681 h).trans ((aux_sym_9833.AuxNs5438.aux_le_lem_7950 B C).trans (add_le_add hB hC))

theorem aux_le_lem_4090 (c : ℤ) (i l : Fin 2) :
    ∃ x : ℤ, auxDef_653 ((c : ℤ) : 𝓞 L) i l = (x : 𝓞 L) ∧ x.natAbs ≤ c.natAbs + 1 := by
  fin_cases i <;> fin_cases l
  · exact ⟨1, by simp [auxDef_653], by omega⟩
  · exact ⟨-c, by simp [auxDef_653], by simp⟩
  · exact ⟨0, by simp [auxDef_653], by omega⟩
  · exact ⟨1, by simp [auxDef_653], by omega⟩

theorem number_field_eq_lem_7 (x : ℤ) : NumberField.house (((x : 𝓞 L) : L)) = ((x.natAbs : ℕ) : ℝ) := by
  rw [Nat.cast_natAbs, ← NumberField.house_intCast (K := L) x]
  congr 1

def matrixFinsetSumDef_3 (w : AuxNs1686 L) {k : ℕ} (cN : Fin k → ℤ) (D : aux_sym_10033.AuxStruct29 w.W.M k)
    (hg : ∀ v, D.g v = toF (auxDef_653 ((cN v : ℤ) : 𝓞 L))) (hfin : ∀ v, w.AuxNs1526 (D.z v)) (hk : 1 ≤ k) :
    w.AuxNs4061 k where
  toAuxStruct29 := D
  aux_sym_9587 v := auxDef_653 ((cN v : ℤ) : 𝓞 L)
  cast := hg
  one v := by simp [auxDef_653, Matrix.det_fin_two]
  fin := hfin
  H := ∑ v, ((cN v).natAbs + 1)
  one_le := le_trans (by omega) (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin k)))
  bound v i l := by
    obtain ⟨x, hx, hxc⟩ := aux_le_lem_4090 (L := L) (cN v) i l
    rw [hx, number_field_eq_lem_7]
    have h1 : x.natAbs ≤ ∑ v, ((cN v).natAbs + 1) := hxc.trans
      (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
    exact_mod_cast h1

theorem eq_of_zmod_prime_lem_20 (w : AuxNs1686 L) (P : Nat.Primes) [Fact (P : ℕ).Prime] (C : Finset (OnePoint (ZMod P)))
    (Z : OnePoint (ZMod P) → (w.core P).W'.M.F) (r : OnePoint (ZMod P)) :
    aux_sym_2804 (aux_sym_312 (P : ℕ) C Z r) = aux_sym_2804 (aux_sym_10283 (P : ℕ) (C.map (aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ)))
      (fun s => (w.core P).aux_decl_62 (Z (Function.invFun (aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ)) s))) (aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ) r)) := by
  rw [← ((w.core P).aux_eq_lem_14581 (aux_sym_312 (P : ℕ) C Z r) 0).2]
  unfold aux_sym_312 Core.aux_decl_62
  rw [aux_eq_lem_12801]

open Classical in
theorem aux_sym_603 {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁] {A₀ : Finset (σ₀ ⊕ σ₁)} {j : σ₁} {aux_sym_5829 : L ≃ₐ[ℚ] L}
    {α : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)} (h : α ∈ algHomFinsetOptionDef A₀ j aux_sym_5829) :
    (∃ γ ∈ A₀, α.1 = some γ) ∨ (α.1 = some (.inr j) ∧ α.2 ≠ aux_sym_5829) := by
  unfold algHomFinsetOptionDef at h
  rcases Finset.mem_union.1 h with h | h
  · obtain ⟨γ, hγ, he⟩ := Finset.mem_image.1 (Finset.mem_product.1 h).1
    exact Or.inl ⟨γ, hγ, he.symm⟩
  · obtain ⟨τ₂, hτ₂, rfl⟩ := Finset.mem_image.1 h
    exact Or.inr ⟨rfl, (Finset.mem_filter.1 hτ₂).2⟩

theorem option_of_alg_hom_finset_lem {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁] (A₀ : Finset (σ₀ ⊕ σ₁)) (j : σ₁)
    (aux_sym_5829 : L ≃ₐ[ℚ] L) : ((none : Option (σ₀ ⊕ σ₁)), aux_sym_5829) ∉ algHomFinsetOptionDef A₀ j aux_sym_5829 := fun h => by
  rcases aux_sym_603 h with ⟨γ, -, he⟩ | ⟨he, -⟩ <;> simp at he

theorem option_of_alg_hom_finset_lem_2 {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁] {A₀ : Finset (σ₀ ⊕ σ₁)} {j : σ₁}
    (h_step_14430 : .inr j ∉ A₀) (aux_sym_5829 : L ≃ₐ[ℚ] L) :
    ((some (.inr j) : Option (σ₀ ⊕ σ₁)), aux_sym_5829) ∉ algHomFinsetOptionDef A₀ j aux_sym_5829 := fun h => by
  rcases aux_sym_603 h with ⟨γ, hγ, he⟩ | ⟨-, hl⟩
  · exact h_step_14430 (Option.some_injective _ he ▸ hγ)
  · exact hl rfl

end aux_sym_2705

end aux_sym_9833.Field.AuxNs305.AuxNs4686
