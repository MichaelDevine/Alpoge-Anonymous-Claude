module
public import Proofs.Measure.MeasureIntegrablePoly4

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open AuxStruct26
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem aux_le_lem_8326 (c : K) (f : M.toAuxStruct26.subalgebraDef_25) : aux_decl_375 (c • f) ≤ aux_decl_375 f := AuxStruct26.Sub.aux_le_lem_2718 c f ⊤
theorem aux_eq_lem_16034 : aux_decl_375 (0 : M.toAuxStruct26.subalgebraDef_25) = ⊥ := aux_iff_lem_715.2 rfl

namespace Stab
variable {S : M.Sub Unit}

theorem top (f : M.toAuxStruct26.subalgebraDef_25) : Stab f ⊤ := le_top
theorem aux_decl_417 (f : M.toAuxStruct26.subalgebraDef_25) : Stab f ⊥ := (AuxStruct26.Sub.aux_eq_lem_4588 f).le

theorem aux_eq_lem_261 {u : M.toAuxStruct26.subalgebraDef_25ˣ} (h : Stab u.1 S) : S.linearMapDef_4 u.1 = S :=
  aux_sym_3844.aux_eq_lem_8229 h (aux_eq_lem_3998 u S).ge

theorem aux_decl_130 {u : M.toAuxStruct26.subalgebraDef_25ˣ} (h : Stab u.1 S) : Stab (u⁻¹).1 S :=
  ((congrArg (fun T => T.linearMapDef_4 (u⁻¹).1) (aux_eq_lem_261 h)).symm.trans (AuxStruct26.Sub.aux_eq_lem_8641 u S)).le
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
  G.aux_eq_lem_1455 fun a => G.aux_eq_lem_1357 fun b => h a b

theorem aux_eq_lem_3364 (φ : ℤ → K) (f : M.toAuxStruct26.subalgebraDef_25) (a b : ℤ) :
    G.π a * (G.aux_sym_262 φ * f) * G.π b = φ a • (G.π a * f * G.π b) := by
  rw [← mul_assoc, G.aux_eq_lem_7838, smul_mul_assoc, smul_mul_assoc]

theorem aux_eq_lem_1048 (φ : ℤ → K) (f : M.toAuxStruct26.subalgebraDef_25) (a b : ℤ) :
    G.π a * (f * G.aux_sym_262 φ) * G.π b = φ b • (G.π a * f * G.π b) := by
  rw [← mul_assoc, mul_assoc _ (G.aux_sym_262 φ), G.aux_eq_lem_16435, mul_smul_comm]

theorem aux_sym_684 (s : Finset ℤ) (h : ∀ m ∉ s, f * G.π m = 0 ∨ G.π m * g = 0) :
    f * g = ∑ m ∈ s, f * G.π m * g := by
  have zero : ∀ m ∉ s, f * G.π m * g = 0 := fun m hm =>
    (h m hm).elim (fun h => by rw [h, zero_mul]) fun h => by rw [mul_assoc, h, mul_zero]
  rw [← sub_eq_zero]
  refine eq_zero_of_tendsto_eventually_lem_2 G.tendsto_nhds_mem_lem_8 ((Filter.eventually_ge_atTop s).mono fun t ht => ?_)
  have : f * g - ∑ m ∈ s, f * G.π m * g = f * (1 - ∑ i ∈ t, G.π i) * g := by
    rw [Finset.sum_subset ht fun m _ hm => zero m hm, mul_sub, sub_mul, mul_one, Finset.mul_sum, Finset.sum_mul]
  exact this ▸ (aux_sym_3844.aux_le_lem_6613 _ _).1.trans (aux_sym_3844.aux_le_lem_6613 _ _).2

theorem aux_eq_lem_2596 {σ : ℤ → ℤ} (h : ∀ a b, a ≠ σ b → G.π a * f * G.π b = 0) (hσ : Function.Injective σ)
    (b : ℤ) : f * G.π b = G.π (σ b) * f := G.aux_eq_lem_1455 fun a => by
  rw [← mul_assoc, ← mul_assoc, G.aux_eq_lem_7251]
  split_ifs with ha
  · subst ha
    refine G.aux_eq_lem_1357 fun c => ?_
    by_cases hc : c = b
    · rw [hc, mul_assoc _ (G.π b), G.idem]
    · rw [mul_assoc _ (G.π b), G.aux_sym_8686 b c (Ne.symm hc), mul_zero, h (σ b) c fun e => hc (hσ e).symm]
  · rw [zero_mul]
    exact h a b ha

def aux_decl_164 (s : Set ℤ) : M.Sub Unit := ⨆ l ∈ s, aux_decl_375 (G.π l)
theorem aux_eq_lem_4787 (i : ℤ) : G.aux_decl_218 i = G.aux_decl_164 (Set.Ici i) := rfl
theorem aux_eq_lem_1936 (i : ℤ) : G.aux_sym_117 i = G.aux_decl_164 (Set.Iio i) := rfl
theorem i_sup_eq_lem_20 (f : M.toAuxStruct26.subalgebraDef_25) (s : Set ℤ) : (G.aux_decl_164 s).linearMapDef_4 f = ⨆ l ∈ s, aux_decl_375 (f * G.π l) := by
  rw [aux_decl_164, ← G.aux_eq_lem_16413, G.i_sup_eq_lem_46]

theorem aux_le_lem_5820 {s : Set ℤ} {l : ℤ} (h : l ∈ s) : aux_decl_375 (G.π l) ≤ G.aux_decl_164 s := le_iSup₂_of_le l h le_rfl
theorem aux_iff_lem_1859 {s : Set ℤ} : aux_decl_375 f ≤ G.aux_decl_164 s ↔ ∀ a ∉ s, G.π a * f = 0 := by
  refine ⟨fun h a ha => ?_, fun h => ?_⟩
  · rw [← aux_iff_lem_715, aux_eq_lem_10447, ← le_bot_iff]
    refine (AuxStruct26.Sub.aux_le_lem_3456 _ h).trans ?_
    rw [G.i_sup_eq_lem_20]
    exact iSup₂_le fun l hl => le_of_eq (by rw [G.aux_sym_8686 a l (ne_of_mem_of_not_mem hl ha).symm, aux_eq_lem_16034])
  · rw [aux_decl_164, ← G.aux_eq_lem_16413, aux_iff_lem_514 (G.aux_sym_617 s)]
    refine G.aux_eq_lem_1455 fun a => ?_
    rw [← mul_assoc, aux_sym_297, aux_eq_lem_7838]
    by_cases ha : a ∈ s
    · rw [Set.indicator_of_mem ha, Pi.one_apply, one_smul]
    · rw [Set.indicator_of_notMem ha, zero_smul, zero_mul, h a ha]

theorem aux_iff_lem_930 {s t : Set ℤ} :
    (G.aux_decl_164 s).linearMapDef_4 f ≤ G.aux_decl_164 t ↔ ∀ a ∉ t, ∀ b ∈ s, G.π a * f * G.π b = 0 := by
  rw [G.i_sup_eq_lem_20, iSup₂_le_iff]
  simp only [G.aux_iff_lem_1859, ← mul_assoc]
  exact ⟨fun h a ha b hb => h b hb a ha, fun h b hb a ha => h a ha b hb⟩

theorem aux_iff_lem_1525 {i j : ℤ} :
    (G.aux_decl_218 i).linearMapDef_4 f ≤ G.aux_decl_218 j ↔ ∀ a < j, ∀ b ≥ i, G.π a * f * G.π b = 0 := by
  rw [G.aux_eq_lem_4787 i, G.aux_eq_lem_4787 j, aux_iff_lem_930]
  simp only [Set.mem_Ici, not_le, ge_iff_le]

theorem aux_iff_lem_189 {i j : ℤ} :
    (G.aux_sym_117 i).linearMapDef_4 f ≤ G.aux_sym_117 j ↔ ∀ a ≥ j, ∀ b < i, G.π a * f * G.π b = 0 := by
  rw [G.aux_eq_lem_1936 i, G.aux_eq_lem_1936 j, aux_iff_lem_930]
  simp only [Set.mem_Iio, not_lt, ge_iff_le]

theorem aux_lem_27254 (φ : ℤ → K) (s : Set ℤ) : Stab (G.aux_sym_262 φ) (G.aux_decl_164 s) := by
  refine G.aux_lem_17870 (fun i => ?_) φ
  rw [Stab, G.i_sup_eq_lem_20]
  refine iSup₂_le fun l hl => ?_
  rw [G.aux_eq_lem_7251]
  split_ifs with h
  · exact G.aux_le_lem_5820 (by rwa [h])
  · rw [aux_eq_lem_16034]
    exact bot_le

def AuxNs882 (g : M.toAuxStruct26.subalgebraDef_25) : Prop := ∀ a b, a ≤ b → G.π a * g * G.π b = G.π a * G.π b

variable {G}

theorem aux_iff_lem_773 : G.AuxNs882 g ↔ ∀ i, (G.aux_decl_218 i).linearMapDef_4 (g - 1) ≤ G.aux_decl_218 (i + 1) := by
  simp only [AuxNs882, aux_iff_lem_1525, mul_sub, sub_mul, mul_one, sub_eq_zero]
  exact ⟨fun h i a ha b hb => h a b (by omega), fun h a b hab => h b a (by omega) b le_rfl⟩

theorem AuxNs882.aux_sym_472 (h : G.AuxNs882 g) (i : ℤ) : Stab g (G.aux_decl_218 i) :=
  G.aux_iff_lem_1525.2 fun a ha b hb => by rw [h a b (by omega), G.aux_sym_8686 a b (by omega)]

theorem AuxNs882.mul (hf : G.AuxNs882 f) (hg : G.AuxNs882 g) : G.AuxNs882 (f * g) := by
  intro a b hab
  have key : G.π a * (f * g) * G.π b = ∑ m ∈ Finset.Icc b a, G.π a * f * G.π m * (g * G.π b) := by
    rw [← mul_assoc, mul_assoc _ g]
    refine G.aux_sym_684 _ fun m hm => ?_
    simp only [Finset.mem_Icc, not_and_or, not_le] at hm
    rcases hm with hm | hm
    · exact .inr (by rw [← mul_assoc, hg m b (by omega), G.aux_sym_8686 m b (by omega)])
    · exact .inl (by rw [hf a m (by omega), G.aux_sym_8686 a m (by omega)])
  rw [key]
  rcases hab.lt_or_eq with hab | rfl
  · rw [Finset.Icc_eq_empty_of_lt hab, Finset.sum_empty, G.aux_sym_8686 a b hab.ne]
  · rw [Finset.Icc_self, Finset.sum_singleton, hf a a le_rfl, G.idem, ← mul_assoc, hg a a le_rfl, G.idem]

theorem AuxNs882.aux_eq_lem_43 (h : G.AuxNs882 g) (h' : ∀ i, Stab g (G.aux_sym_117 i)) : g = 1 := G.aux_eq_lem_14838 fun a b => by
  rw [mul_one]
  rcases le_or_gt a b with hab | hab
  · exact h a b hab
  · rw [G.aux_iff_lem_189.1 (h' a) a le_rfl b hab, G.aux_sym_8686 a b hab.ne']
end AuxStruct56
end aux_sym_4249.aux_sym_1256
