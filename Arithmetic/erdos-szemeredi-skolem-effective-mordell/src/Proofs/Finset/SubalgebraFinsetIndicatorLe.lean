module

public import Proofs.Measure.MeasureIntegrablePoly

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open AuxStruct26
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem aux_le_lem_8326 (c : K) (f : M.toAuxStruct26.subalgebraDef_25) : aux_decl_375 (c • f) ≤ aux_decl_375 f := Sub.aux_le_lem_2718 c f ⊤

theorem aux_eq_lem_16034 : aux_decl_375 (0 : M.toAuxStruct26.subalgebraDef_25) = ⊥ := Sub.aux_sym_7480 ⊤

namespace Stab
variable {S : M.Sub Unit}

theorem top (f : M.toAuxStruct26.subalgebraDef_25) : Stab f ⊤ := le_top

theorem aux_decl_417 (f : M.toAuxStruct26.subalgebraDef_25) : Stab f ⊥ := (Sub.aux_eq_lem_4588 f).le

theorem aux_eq_lem_261 {u : M.toAuxStruct26.subalgebraDef_25ˣ} (h : Stab u.1 S) : S.linearMapDef_4 u.1 = S :=
  aux_sym_3844.aux_eq_lem_8229 h (aux_eq_lem_3998 u S).ge

theorem aux_decl_130 {u : M.toAuxStruct26.subalgebraDef_25ˣ} (h : Stab u.1 S) : Stab (u⁻¹).1 S := by
  unfold Stab
  nth_rw 1 [← h.aux_eq_lem_261]
  rw [← Sub.aux_eq_lem_2636, Units.inv_mul, Sub.aux_eq_lem_13938]
end Stab

def subalgebraDef_32 (S : M.Sub Unit) : Subalgebra K M.toAuxStruct26.subalgebraDef_25 where
  carrier := {f | Stab f S}
  mul_mem' := Stab.mul
  add_mem' := Stab.add
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Stab.aux_sym_62 S).smul c

namespace AuxStruct56
variable (G : AuxStruct56 M) {f g : M.toAuxStruct26.subalgebraDef_25}

theorem aux_eq_lem_14838 (h : ∀ a b, G.π a * f * G.π b = G.π a * g * G.π b) : f = g :=
  G.aux_eq_lem_1455 fun a => G.aux_eq_lem_1357 (h a)

theorem aux_eq_lem_3364 (φ : ℤ → K) (f : M.toAuxStruct26.subalgebraDef_25) (a b : ℤ) :
    G.π a * (G.aux_sym_262 φ * f) * G.π b = φ a • (G.π a * f * G.π b) := by
  rw [← mul_assoc, G.aux_eq_lem_7838, smul_mul_assoc, smul_mul_assoc]

theorem aux_eq_lem_1048 (φ : ℤ → K) (f : M.toAuxStruct26.subalgebraDef_25) (a b : ℤ) :
    G.π a * (f * G.aux_sym_262 φ) * G.π b = φ b • (G.π a * f * G.π b) := by
  rw [mul_assoc, mul_assoc, G.aux_eq_lem_16435, mul_smul_comm, mul_smul_comm, mul_assoc]

theorem aux_sym_684 (s : Finset ℤ) (h : ∀ m ∉ s, f * G.π m = 0 ∨ G.π m * g = 0) :
    f * g = ∑ m ∈ s, f * G.π m * g := by
  classical
  let χ : ℤ → K := fun m => if f * G.π m = 0 then 0 else 1
  have hχ : ∀ m, χ m • (f * G.π m) = f * G.π m := fun m => by
    by_cases hm : f * G.π m = 0 <;> simp [χ, hm]
  have h₁ : f = f * G.aux_sym_262 χ := G.aux_eq_lem_1357 fun m => by rw [mul_assoc, G.aux_eq_lem_16435, mul_smul_comm, hχ]
  have h₂ : G.aux_sym_262 χ * g = ∑ m ∈ s, χ m • (G.π m * g) := G.aux_eq_lem_1455 fun k => by
    simp only [← mul_assoc, G.aux_eq_lem_7838, Finset.mul_sum, mul_smul_comm, G.aux_eq_lem_7251, smul_mul_assoc, ite_mul,
      zero_mul, smul_ite, smul_zero, Finset.sum_ite_eq]
    split_ifs with hk
    · rfl
    · rcases h k hk with h₀ | h₀ <;> simp [χ, h₀]
  calc f * g = f * (G.aux_sym_262 χ * g) := by rw [← mul_assoc, ← h₁]
    _ = _ := by
      rw [h₂, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m      _ => by rw [mul_smul_comm, ← mul_assoc, ← smul_mul_assoc, hχ]

theorem aux_eq_lem_2596 {σ : ℤ → ℤ} (h : ∀ a b, a ≠ σ b → G.π a * f * G.π b = 0) (hσ : Function.Injective σ)
    (b : ℤ) : f * G.π b = G.π (σ b) * f := by
  refine G.aux_eq_lem_14838 fun a c => ?_
  rw [mul_assoc, mul_assoc, G.aux_eq_lem_7251, ← mul_assoc (G.π a) (G.π (σ b)), G.aux_eq_lem_7251]
  by_cases hb : b = c
  · subst hb
    by_cases ha : a = σ b
    · simp [ha, mul_assoc]
    · simp [ha, ← mul_assoc, h a b ha]
  · by_cases ha : a = σ b
    · simp [ha, hb, h _ c (hσ.ne hb)]
    · simp [ha, hb]

def aux_decl_164 (s : Set ℤ) : M.Sub Unit := ⨆ l ∈ s, aux_decl_375 (G.π l)

theorem aux_eq_lem_4787 (i : ℤ) : G.aux_decl_218 i = G.aux_decl_164 (Set.Ici i) := rfl

theorem aux_eq_lem_1936 (i : ℤ) : G.aux_sym_117 i = G.aux_decl_164 (Set.Iio i) := rfl

theorem i_sup_eq_lem_20 (f : M.toAuxStruct26.subalgebraDef_25) (s : Set ℤ) : (G.aux_decl_164 s).linearMapDef_4 f = ⨆ l ∈ s, aux_decl_375 (f * G.π l) := by
  simp only [aux_decl_164, aux_sym_3844.i_sup_eq_lem_75, aux_eq_lem_10447]

theorem aux_le_lem_5820 {s : Set ℤ} {l : ℤ} (h : l ∈ s) : aux_decl_375 (G.π l) ≤ G.aux_decl_164 s :=
  le_iSup₂ (f := fun l (_ : l ∈ s) => aux_decl_375 (G.π l)) l h

theorem aux_iff_lem_1859 {s : Set ℤ} : aux_decl_375 f ≤ G.aux_decl_164 s ↔ ∀ a ∉ s, G.π a * f = 0 := by
  have aux_sym_7739 : ∀ a, G.π a * (G.aux_sym_297 s * f) = s.indicator (1 : ℤ → K) a • (G.π a * f) := fun a => by
    rw [← mul_assoc, aux_sym_297, G.aux_eq_lem_7838, smul_mul_assoc]
  rw [aux_decl_164, ← G.aux_eq_lem_16413, aux_iff_lem_514 (G.aux_sym_617 s)]
  refine ⟨fun h a ha => ?_, fun h => G.aux_eq_lem_1455 fun a => ?_⟩
  · rw [← h, aux_sym_7739, Set.indicator_of_notMem ha, zero_smul]
  · by_cases ha : a ∈ s <;> simp [aux_sym_7739, ha, h a]

theorem aux_iff_lem_930 {s t : Set ℤ} :
    (G.aux_decl_164 s).linearMapDef_4 f ≤ G.aux_decl_164 t ↔ ∀ a ∉ t, ∀ b ∈ s, G.π a * f * G.π b = 0 := by
  simp only [G.i_sup_eq_lem_20, iSup_le_iff, G.aux_iff_lem_1859, mul_assoc]
  exact ⟨fun h a ha b hb => h b hb a ha, fun h b hb a ha => h a ha b hb⟩

theorem aux_iff_lem_1525 {i j : ℤ} :
    (G.aux_decl_218 i).linearMapDef_4 f ≤ G.aux_decl_218 j ↔ ∀ a < j, ∀ b ≥ i, G.π a * f * G.π b = 0 := by
  simp only [aux_eq_lem_4787, aux_iff_lem_930, Set.mem_Ici, not_le, ge_iff_le]

theorem aux_iff_lem_189 {i j : ℤ} :
    (G.aux_sym_117 i).linearMapDef_4 f ≤ G.aux_sym_117 j ↔ ∀ a ≥ j, ∀ b < i, G.π a * f * G.π b = 0 := by
  simp only [aux_eq_lem_1936, aux_iff_lem_930, Set.mem_Iio, not_lt, ge_iff_le]

theorem aux_lem_27254 (φ : ℤ → K) (s : Set ℤ) : Stab (G.aux_sym_262 φ) (G.aux_decl_164 s) :=
  G.aux_iff_lem_930.2 fun a ha b hb => by
    rw [G.aux_eq_lem_7838, smul_mul_assoc, G.aux_sym_8686 a b (by rintro rfl; exact ha hb), smul_zero]

def AuxNs882 (g : M.toAuxStruct26.subalgebraDef_25) : Prop := ∀ a b, a ≤ b → G.π a * g * G.π b = G.π a * G.π b

variable {G}

theorem aux_iff_lem_773 : G.AuxNs882 g ↔ ∀ i, (G.aux_decl_218 i).linearMapDef_4 (g - 1) ≤ G.aux_decl_218 (i + 1) := by
  simp only [aux_iff_lem_1525, mul_sub, sub_mul, mul_one, sub_eq_zero]
  exact ⟨fun h i a ha b hb => h a b (by omega), fun h a b hab => h b a (by omega) b le_rfl⟩

theorem AuxNs882.aux_sym_472 (h : G.AuxNs882 g) (i : ℤ) : Stab g (G.aux_decl_218 i) :=
  G.aux_iff_lem_1525.2 fun a ha b hb => by rw [h a b (by omega), G.aux_sym_8686 a b (by omega)]

theorem AuxNs882.mul (hf : G.AuxNs882 f) (hg : G.AuxNs882 g) : G.AuxNs882 (f * g) := by
  refine aux_iff_lem_773.2 fun i => ?_
  rw [show f * g - 1 = (f - 1) * g + (g - 1) by noncomm_ring]
  refine (Sub.aux_le_lem_6401 _ _ _).trans (sup_le ?_ (aux_iff_lem_773.1 hg i))
  rw [Sub.aux_eq_lem_2636]
  exact (Sub.aux_le_lem_3456 _ (hg.aux_sym_472 i)).trans (aux_iff_lem_773.1 hf i)

theorem AuxNs882.aux_eq_lem_43 (h : G.AuxNs882 g) (h' : ∀ i, Stab g (G.aux_sym_117 i)) : g = 1 := by
  refine G.aux_eq_lem_14838 fun a b => ?_
  rw [mul_one]
  rcases le_or_gt a b with hab | hab
  · exact h a b hab
  · rw [G.aux_iff_lem_189.1 (h' a) a le_rfl b hab, G.aux_sym_8686 a b hab.ne']
end AuxStruct56
end aux_sym_4249.aux_sym_1256
