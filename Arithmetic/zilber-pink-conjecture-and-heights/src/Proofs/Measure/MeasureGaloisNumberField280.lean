module
public import Proofs.Galois.GaloisNumberFieldAlgHom37
public import Proofs.ZMod.ZmodPrimeNnrealEq15
public import Proofs.Measure.MeasureZmodNnreal36
public import Proofs.ZMod.ZmodPrimeNnreal45

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal NumberField
namespace aux_sym_9833.Field.AuxNs305.AuxNs6897
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {c : ℕ}
  {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
  {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495]
  {N : ℕ} [NeZero N] {aux_sym_4014 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] (aux_sym_7877 : AuxNs4655 w sc g c σ₀ σ₁ h_step_41925 h_step_39495 N aux_sym_4014)

open Classical in
theorem of_alg_hom_zmod_lem_15 (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) (n : ℕ) (hb : ∀ i, AuxNs5949 n (aux_sym_7877.b i))
    (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) (hE : AuxNs2909 fun o i => E i o)
    (s : ZMod ((P : ℕ) ^ n)) :
    w.aux_sym_345.aux_decl_413 P n aux_sym_7877.b (algHomZmodOptionDef aux_sym_7877 E s) =
      w.aux_sym_345.aux_decl_413 P n aux_sym_7877.b (zmodDef_11 E (none, aux_sym_7877.τ) (some (.inr aux_sym_7877.j), aux_sym_7877.τ) s) := by
  rw [AuxNs1686.eq_of_zmod_nnreal_lem_18 _ P hP, AuxNs1686.eq_of_zmod_nnreal_lem_18 _ P hP]
  congr 1
  let H : Finset (L ≃ₐ[ℚ] L) → Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n) :=
    fun T i o => if i.1 = none ∧ i.2 ∈ T then E i o + s * E (some (.inr aux_sym_7877.j), i.2) o else E i o
  have aux_sym_8036 : ∀ τ' : L ≃ₐ[ℚ] L,
      ((none, τ') : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ≠ (some (.inr aux_sym_7877.j), τ') := by
    intro τ' h
    simp at h
  have h1 : H {aux_sym_7877.τ} = zmodDef_11 E (none, aux_sym_7877.τ) (some (.inr aux_sym_7877.j), aux_sym_7877.τ) s := by
    funext i o
    rcases i with ⟨_ | γ, τ'⟩
    · by_cases h : τ' = aux_sym_7877.τ
      · subst h; simp [H, zmodDef_11]
      · simp [H, zmodDef_11, Function.update_apply, h]
    · simp [H, zmodDef_11, Function.update_apply]
  have step : ∀ (T : Finset (L ≃ₐ[ℚ] L)) (a : L ≃ₐ[ℚ] L), a ∉ T → a ≠ aux_sym_7877.τ →
      H (insert aux_sym_7877.τ (insert a T)) = zmodDef_11 (H (insert aux_sym_7877.τ T)) (none, a) (some (.inr aux_sym_7877.j), a) s := by
    intro T a h_step_22780 h_step_16164
    funext i o
    rcases i with ⟨_ | γ, τ'⟩
    · by_cases h : τ' = a
      · subst h; simp [H, zmodDef_11, h_step_22780, h_step_16164]
      · simp [H, zmodDef_11, Function.update_apply, h]
    · simp [H, zmodDef_11, Function.update_apply]
  have key : ∀ T : Finset (L ≃ₐ[ℚ] L), aux_sym_7877.τ ∉ T →
      (AuxNs2909 fun o i => H (insert aux_sym_7877.τ T) i o) ∧
        Cone.aux_decl_413 (w.aux_sym_345.sys P hP) n aux_sym_7877.b (fun o i => H (insert aux_sym_7877.τ T) i o) =
          Cone.aux_decl_413 (w.aux_sym_345.sys P hP) n aux_sym_7877.b (fun o i => H {aux_sym_7877.τ} i o) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨?_, rfl⟩
      simp only [insert_empty_eq, h1]
      exact aux_sym_9833.AuxNs4172.aux_lem_15142 hE (aux_sym_8036 aux_sym_7877.τ) s
    | @insert a T h_step_22780 ih =>
      intro hτ
      have h_step_16164 : a ≠ aux_sym_7877.τ := fun h => hτ (h ▸ Finset.mem_insert_self a T)
      have ih' := ih fun h => hτ (Finset.mem_insert_of_mem h)
      rw [step T a h_step_22780 h_step_16164]
      refine ⟨aux_sym_9833.AuxNs4172.aux_lem_15142 ih'.1 (aux_sym_8036 a) s, ?_⟩
      rw [← ih'.2]
      have h_step_28198 : ∀ m, ∀ μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 (P : ℕ),
          aux_sym_7877.b (none, a) (m + ((0 : Fin 2) : ℕ)) μ ≤ aux_sym_7877.b (some (.inr aux_sym_7877.j), a) m μ := by
        intro m μ _
        simp [AuxNs4655.b, aux_sym_7877.eq a h_step_16164]
      have h_step_45126 := Cone.zmod_lem_109 (w.aux_sym_345.sys P hP) hb (aux_sym_8036 a) (0 : Fin 2) h_step_28198 1 s ih'.1
      rw [← h_step_45126]
      congr 1
      funext o i
      by_cases hi : i = (none, a)
      · subst hi; simp [zmodDef_11]
      · simp [zmodDef_11, Function.update_apply, hi]
  have aux_sym_3246 : algHomZmodOptionDef aux_sym_7877 E s = H (insert aux_sym_7877.τ (Finset.univ.erase aux_sym_7877.τ)) := by
    funext i o
    rcases i with ⟨_ | γ, τ'⟩
    · simp [H, algHomZmodOptionDef]
    · simp [H, algHomZmodOptionDef]
  rw [aux_sym_3246, (key _ (Finset.notMem_erase _ _)).2, h1]

open Classical in
theorem of_alg_hom_zmod_lem_11 (P : Nat.Primes) (hP : 7 ≤ (P : ℕ))
    (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n)) (hE : AuxNs2909 fun o i => E i o)
    (s : ZMod ((P : ℕ) ^ sc.n)) :
    w.aux_sym_345.aux_decl_413 P sc.n aux_sym_7877.b (algHomZmodOptionDef aux_sym_7877 E s) =
      w.aux_sym_345.aux_decl_413 P sc.n aux_sym_7877.b (zmodDef_11 E (none, aux_sym_7877.τ) (some (.inr aux_sym_7877.j), aux_sym_7877.τ) s) := by
  have hb : ∀ i, AuxNs5949 sc.n (aux_sym_7877.b i) := by
    intro i
    obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := aux_sym_7877.aux_sym_3831 i
    refine ⟨fun m => ?_, ⟨aux_sym_7877.aux_sym_998.toNNReal * B, fun m μ => mul_le_mul_of_nonneg_left (hB m μ) (zero_le)⟩,
      fun m μ => mul_le_mul_of_nonneg_left (hd m μ) (zero_le), fun m hm' => ?_⟩
    · exact (hm m).const_mul _
    · funext μ
      simp [AuxNs4655.b, hz m hm']
  exact of_alg_hom_zmod_lem_15 aux_sym_7877 P hP sc.n hb E hE s

end aux_sym_9833.Field.AuxNs305.AuxNs6897
