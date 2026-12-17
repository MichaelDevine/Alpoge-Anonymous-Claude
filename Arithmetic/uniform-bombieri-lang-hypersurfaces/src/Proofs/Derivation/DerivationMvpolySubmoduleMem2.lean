import Proofs.MvPolynomial.MvpolySubmoduleAevalDefs

noncomputable section

open MvPolynomial aux_sym_5167.V.aux_sym_956

namespace aux_sym_5167.AuxNs5459.AuxNs376.AuxNs2712

variable {k K : Type} [Field k] [Field K] [Algebra k K] {Y : AuxNs400 k K} {b : Fin (Y.M + 1)}
  {q : PrimeSpectrum (Y.aux_sym_7565 b)}

theorem aux_mem_lem_2116 {u w : K} (hu : u ∈ Y.aux_sym_5398 b q) (hw : w ∈ Y.aux_sym_5398 b q) :
    u + w ∈ Y.aux_sym_5398 b q :=
  (subringDef_35 Y b q).add_mem hu hw

theorem aux_mem_lem_2430 {u w : K} (hu : u ∈ Y.aux_sym_5398 b q) (hw : w ∈ Y.aux_sym_5398 b q) :
    u * w ∈ Y.aux_sym_5398 b q :=
  (subringDef_35 Y b q).mul_mem hu hw

theorem aux_mem_lem_103 : (1 : K) ∈ Y.aux_sym_5398 b q :=
  (subringDef_35 Y b q).one_mem

theorem aux_mem_lem_1965 : (0 : K) ∈ Y.aux_sym_5398 b q :=
  (subringDef_35 Y b q).zero_mem

theorem sum_mem_of_finset_lem_23 {ι : Type} (s : Finset ι) {f : ι → K} (hf : ∀ i ∈ s, f i ∈ Y.aux_sym_5398 b q) :
    ∑ i ∈ s, f i ∈ Y.aux_sym_5398 b q :=
  (subringDef_35 Y b q).sum_mem hf

theorem prod_mem_of_finset_lem_30 {ι : Type} (s : Finset ι) {f : ι → K} (hf : ∀ i ∈ s, f i ∈ Y.aux_sym_5398 b q) :
    ∏ i ∈ s, f i ∈ Y.aux_sym_5398 b q :=
  (subringDef_35 Y b q).prod_mem hf

theorem aux_mem_lem_1472 {u : K} (hu : u ∈ Y.aux_sym_5398 b q) (m : ℕ) : u ^ m ∈ Y.aux_sym_5398 b q :=
  (subringDef_35 Y b q).pow_mem hu m

open Classical in
def ringHomComplexDef_21 (ψ : subringDef_35 Y b q →+* ℂ) (w : K) : ℂ :=
  if h : w ∈ Y.aux_sym_5398 b q then ψ ⟨w, h⟩ else 0

variable (ψ : subringDef_35 Y b q →+* ℂ)

theorem aux_eq_lem_5165 {w : K} (h : w ∈ Y.aux_sym_5398 b q) : ringHomComplexDef_21 ψ w = ψ ⟨w, h⟩ := by
  classical
  simp only [ringHomComplexDef_21]
  exact dite_eq_left h

theorem aux_eq_lem_15834 {u w : K} (hu : u ∈ Y.aux_sym_5398 b q) (hw : w ∈ Y.aux_sym_5398 b q) :
    ringHomComplexDef_21 ψ (u + w) = ringHomComplexDef_21 ψ u + ringHomComplexDef_21 ψ w := by
  rw [aux_eq_lem_5165 ψ (aux_mem_lem_2116 hu hw), aux_eq_lem_5165 ψ hu, aux_eq_lem_5165 ψ hw, ← map_add]
  rfl

theorem aux_eq_lem_11965 {u w : K} (hu : u ∈ Y.aux_sym_5398 b q) (hw : w ∈ Y.aux_sym_5398 b q) :
    ringHomComplexDef_21 ψ (u * w) = ringHomComplexDef_21 ψ u * ringHomComplexDef_21 ψ w := by
  rw [aux_eq_lem_5165 ψ (aux_mem_lem_2430 hu hw), aux_eq_lem_5165 ψ hu, aux_eq_lem_5165 ψ hw, ← map_mul]
  rfl

theorem aux_eq_lem_10472 : ringHomComplexDef_21 ψ 1 = 1 := by
  rw [aux_eq_lem_5165 ψ aux_mem_lem_103, ← map_one ψ]
  rfl

theorem aux_eq_zero_lem_1777 : ringHomComplexDef_21 ψ 0 = 0 := by
  rw [aux_eq_lem_5165 ψ aux_mem_lem_1965, ← map_zero ψ]
  rfl

theorem sum_eq_of_finset_lem_135 {ι : Type} (s : Finset ι) {f : ι → K} (hf : ∀ i ∈ s, f i ∈ Y.aux_sym_5398 b q) :
    ringHomComplexDef_21 ψ (∑ i ∈ s, f i) = ∑ i ∈ s, ringHomComplexDef_21 ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_eq_zero_lem_1777 ψ
  | insert j s hj ih =>
    have hs : ∀ i ∈ s, f i ∈ Y.aux_sym_5398 b q := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      aux_eq_lem_15834 ψ (hf j (Finset.mem_insert_self j s)) (sum_mem_of_finset_lem_23 s hs), ih hs]

theorem prod_eq_of_finset_lem_7 {ι : Type} (s : Finset ι) {f : ι → K} (hf : ∀ i ∈ s, f i ∈ Y.aux_sym_5398 b q) :
    ringHomComplexDef_21 ψ (∏ i ∈ s, f i) = ∏ i ∈ s, ringHomComplexDef_21 ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_eq_lem_10472 ψ
  | insert j s hj ih =>
    have hs : ∀ i ∈ s, f i ∈ Y.aux_sym_5398 b q := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hj, Finset.prod_insert hj,
      aux_eq_lem_11965 ψ (hf j (Finset.mem_insert_self j s)) (prod_mem_of_finset_lem_30 s hs), ih hs]

theorem aux_eq_lem_3556 {u : K} (hu : u ∈ Y.aux_sym_5398 b q) (m : ℕ) :
    ringHomComplexDef_21 ψ (u ^ m) = ringHomComplexDef_21 ψ u ^ m := by
  rw [aux_eq_lem_5165 ψ (aux_mem_lem_1472 hu m), aux_eq_lem_5165 ψ hu, ← map_pow]
  rfl

theorem eq_of_alg_hom_complex_lem_6 [Algebra k ℂ] {φ : Y.aux_sym_7565 b →ₐ[k] ℂ}
    (hψ : ∀ w : Y.aux_sym_7565 b, ψ ⟨w, aux_mem_lem_524 Y b q w.2⟩ = φ w) (w : Y.aux_sym_7565 b) :
    ringHomComplexDef_21 ψ w = φ w := by
  rw [aux_eq_lem_5165 ψ (aux_mem_lem_524 Y b q w.2), hψ]

def derivationLinearMapRingHomDef_14 (y : K) : derivationDef_118 k K →ₗ[K] K where
  toFun w := auxDef_1229 w y
  map_add' u w := by
    simp only [auxDef_1229, Prod.fst_add, Prod.snd_add, Derivation.add_apply]
    ring
  map_smul' c w := by
    simp only [auxDef_1229, Prod.smul_fst, Prod.smul_snd, Derivation.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    ring

theorem aux_eq_lem_14423 (y : K) (w : derivationDef_118 k K) : derivationLinearMapRingHomDef_14 y w = auxDef_1229 w y := rfl

theorem iff_of_submodule_lem_15 {J : Submodule (Y.aux_sym_7565 b) K} {w : derivationDef_118 k K} :
    w ∈ aux_sym_8051 Y b J ↔ (∀ a ∈ Y.aux_sym_7565 b, w.1 a ∈ Y.aux_sym_7565 b) ∧ (∀ h ∈ J, w.1 h ∈ J) ∧
      w.2 + w.1 (Y.x b) / Y.x b ∈ Y.aux_sym_7565 b :=
  Iff.rfl

theorem iff_of_submodule_lem_13 {N : Submodule (Y.aux_sym_7565 b) (derivationDef_118 k K)}
    {ω : Module.Dual K (derivationDef_118 k K)} : ω ∈ aux_decl_939 Y b N ↔ ∀ w ∈ N, ω w ∈ Y.aux_sym_7565 b :=
  Iff.rfl

theorem mem_of_submodule_lem_8 {J : Submodule (Y.aux_sym_7565 b) K} {w : derivationDef_118 k K}
    (hw : w ∈ aux_sym_8051 Y b J) (l : Fin (Y.M + 1)) : auxDef_1229 w (Y.x l) / Y.x b ∈ Y.aux_sym_7565 b := by
  obtain ⟨h1, -, h3⟩ := iff_of_submodule_lem_15.mp hw
  have hb := Y.x_ne b
  have key : auxDef_1229 w (Y.x l) / Y.x b =
      w.1 (Y.x l / Y.x b) + Y.x l / Y.x b * (w.2 + w.1 (Y.x b) / Y.x b) := by
    rw [Derivation.leibniz_div]
    simp only [auxDef_1229, smul_eq_mul]
    field_simp
    ring
  rw [key]
  exact add_mem (h1 _ (aux_mem_lem_2352 Y b l)) (mul_mem (aux_mem_lem_2352 Y b l) h3)

theorem sum_eq_of_submodule_lem_3 {s : ℕ} {f : Fin s → K} {u : K}
    (hu : u ∈ Submodule.span (Y.aux_sym_7565 b) (Set.range f)) :
    ∃ r : Fin s → Y.aux_sym_7565 b, u = ∑ j, (r j : K) * f j := by
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun (Y.aux_sym_7565 b)).mp hu
  exact ⟨r, by rw [← hr]; rfl⟩

theorem eq_zero_of_submodule_lem_12 {s : ℕ} {f : Fin s → K} (hf : ∀ j, f j ∈ Y.aux_sym_7565 b)
    (h0 : ∀ j, ringHomComplexDef_21 ψ (f j) = 0) {u : K} (hu : u ∈ Submodule.span (Y.aux_sym_7565 b) (Set.range f)) :
    ringHomComplexDef_21 ψ u = 0 := by
  obtain ⟨r, rfl⟩ := sum_eq_of_submodule_lem_3 hu
  have hm : ∀ j, (r j : K) ∈ Y.aux_sym_5398 b q := fun j => aux_mem_lem_524 Y b q (r j).2
  have hf' : ∀ j, f j ∈ Y.aux_sym_5398 b q := fun j => aux_mem_lem_524 Y b q (hf j)
  rw [sum_eq_of_finset_lem_135 ψ _ fun j _ => aux_mem_lem_2430 (hm j) (hf' j)]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [aux_eq_lem_11965 ψ (hm j) (hf' j), h0 j, mul_zero]

end aux_sym_5167.AuxNs5459.AuxNs376.AuxNs2712
