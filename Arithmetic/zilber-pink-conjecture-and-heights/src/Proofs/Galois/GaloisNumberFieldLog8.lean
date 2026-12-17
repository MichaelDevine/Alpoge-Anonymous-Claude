module
public import Proofs.Measure.MeasureIntegrableGalois3
public import Proofs.Measure.MeasureGaloisNumberFieldExists22
public import Proofs.Galois.GaloisNumberFieldMatrix34
public import Proofs.Galois.GaloisNumberFieldNnreal22
import Proofs.Measure.MeasureIntegralFilterIff2
import Proofs.Measure.MeasureSubgroupTendstoDefs2
import Proofs.Measure.MeasureSubgroupFinsetEq
import Proofs.Measure.MeasureFilterContinuousEq3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal

namespace aux_sym_9833.Field.GaloisNumberFieldNs37
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def aux_sym_1249 (h : AuxStruct6 L) : h.AuxNs3 := ⟨∅, fun _ => AuxNs423.o, fun p => (h.aux_sym_195 p).aux_eq_zero_lem_1065⟩

theorem aux_eq_lem_7248 (h : AuxStruct6 L) (y : h.W.M.F) : h.aux_sym_7532 (aux_sym_1249 h) y = h.aux_decl_136 y := by
  simp [AuxStruct6.aux_sym_7532, aux_sym_1249]

theorem aux_lem_20265 {M : Type} [aux_sym_7861 M] {y : aux_sym_6440 M} {δ R : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 1 ≤ n)
    (h : AuxNs3783 y (n * δ) R) : AuxNs3783 y δ R := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun a => ?_, h2, h3⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnd : 0 < (n : ℝ) * δ := mul_pos hn' hδ
  have aux_sym_4613 : a ≤ δ * ⌈a / δ⌉ := by
    have := Int.le_ceil (a / δ)
    rwa [div_le_iff₀ hδ, mul_comm] at this
  have aux_sym_9722 : δ * ⌈a / δ⌉ ≤ (n * δ) * ⌈a / (n * δ)⌉ := by
    have hc : a / (n * δ) ≤ ⌈a / (n * δ)⌉ := Int.le_ceil _
    have hc' : a / δ ≤ ((n * ⌈a / (n * δ)⌉ : ℤ) : ℝ) := by
      push_cast
      rw [div_le_iff₀ hnd] at hc
      rw [div_le_iff₀ hδ]
      nlinarith
    have := Int.ceil_le.2 hc'
    have h' : ((⌈a / δ⌉ : ℤ) : ℝ) ≤ ((n * ⌈a / (n * δ)⌉ : ℤ) : ℝ) := by exact_mod_cast this
    push_cast at h'
    nlinarith
  apply le_antisymm
  · rw [h1 a]
    exact y.anti aux_sym_9722
  · exact y.anti aux_sym_4613

theorem aux_lem_11315 {M : Type} [aux_sym_7861 M] {y : aux_sym_6440 M} {δ R : ℝ} (h : AuxNs3783 y δ R) {t : ℝ≥0} (ht : 0 < t) :
    AuxNs3783 (t • y) (t * δ) (t * R) := by
  obtain ⟨h1, h2, h3⟩ := h
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have aux_sym_9449 : t ≠ 0 := ht.ne'
  have htp : (0 : ℝ) < t := by exact_mod_cast ht
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [aux_sym_6440.aux_sym_10291 aux_sym_9449, aux_sym_6440.aux_sym_10291 aux_sym_9449, h1 (a / t), div_div, mul_assoc, mul_div_cancel_left₀ _ ht']
  · rw [aux_sym_6440.aux_sym_10291 aux_sym_9449, neg_div, mul_div_cancel_left₀ _ ht', h2]
  · rw [aux_sym_6440.aux_sym_10291 aux_sym_9449]
    apply h3
    rw [gt_iff_lt, lt_div_iff₀ htp, mul_comm]
    exact ha

theorem aux_lem_4672 (h : Ext L) (g : aux_sym_4202 aux_sym_247) {y : h.W.M.F} {δ R : ℝ} (hy : AuxNs3783 y δ R) :
    AuxNs3783 (h.W.aux_sym_192 g y) δ R := by
  obtain ⟨h1, h2, h3⟩ := hy
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [AuxStruct53.aux_sym_4406, AuxStruct53.aux_sym_4406, ← h1 a]
  · rw [AuxStruct53.aux_sym_4406, h2]; simp
  · rw [AuxStruct53.aux_sym_4406, h3 a ha]; simp

theorem of_finset_lem_220 {h : Ext L} {K K' : Finset aux_sym_247} {x x' : h.W.M.F} (hx : AuxNs6681 K x)
    (hx' : AuxNs6681 K' x') : AuxNs6681 (K ∪ K') (x ⊞₂ x') := by
  intro g I' hg hd
  have e := hx.mono Finset.subset_union_left g I' hg hd
  have e' := hx'.mono Finset.subset_union_right g I' hg hd
  rw [AuxStruct53.aux_eq_lem_22] at e e' ⊢
  rw [AuxStruct53.aux_eq_lem_10995, e, e']

theorem of_nnreal_finset_lem_9 {h : Ext L} {K : Finset aux_sym_247} {x : h.W.M.F} (hx : AuxNs6681 K x) (c : ℝ≥0) :
    AuxNs6681 K (c • x) := by
  intro g I' hg hd
  have e := hx g I' hg hd
  rw [AuxStruct53.aux_eq_lem_22] at e ⊢
  rw [AuxStruct53.eq_of_nnreal_lem_290, e]

theorem nnreal_eq_lem_29 {h : Ext L} (x : h.W.M.F) : (1 / 2 : ℝ≥0) • (x ⊞₂ x) = x := by
  rw [aux_sym_7451, aux_sym_2792]
  norm_num

theorem aux_sym_8760 {h : Ext L} (x : h.W.M.F) : (2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • x) = x := by
  rw [smul_smul]
  norm_num

theorem aux_sym_3554 {h : Ext L} (x : h.W.M.F) : x ⊞₂ x = (2 : ℝ≥0) • x := by
  have e := aux_sym_2792 (1 : ℝ≥0) 1 x
  rw [one_smul] at e
  rw [e]
  norm_num

end aux_sym_9833.Field.GaloisNumberFieldNs37

namespace aux_sym_9833.Field.AuxNs2229
open aux_sym_4249 aux_sym_10020 AuxNs355

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

theorem aux_sym_4168 : ∃ C : ℝ, ∀ (aux_sym_4990 v : h.W.M.F) (R₁ R₂ δ δ' : ℝ) (m : ℕ) (J' K I' : Finset aux_sym_247),
    h.AuxNs1526 aux_sym_4990 → AuxNs3783 aux_sym_4990 δ R₁ → aux_sym_1256.AuxNs6681 J' aux_sym_4990 → h.AuxNs1526 v → AuxNs3783 v δ' R₂ →
    aux_sym_1256.AuxNs6681 K v → Disjoint K (J' ∪ I') → 1 ≤ m → δ = m * δ' → 0 < δ' → δ ≤ 1 → 1 ≤ R₁ → 1 ≤ R₂ →
    ∃ (v' : h.W.M.F) (K' : Finset aux_sym_247), h.AuxNs1526 v' ∧ AuxNs3783 v' (δ' / 2) R₂ ∧ aux_sym_1256.AuxNs6681 K' v' ∧
      Disjoint K' (J' ∪ I') ∧ aux_sym_1256.aux_sym_10645 v' = aux_sym_1256.aux_sym_10645 v ∧
      aux_sym_2804 v' ^ 2 = (aux_sym_2804 v ^ 2 + aux_sym_2804 (aux_sym_1256.aux_sym_10645 v) ^ 2) / 2 ∧
      h.aux_decl_136 (aux_sym_4990 ⊞₂ v') ≤ h.aux_decl_136 (aux_sym_4990 ⊞₂ v) + C * (R₁ + R₂) * Real.log (2 * (R₁ + R₂) / δ') := by
  classical
  obtain ⟨aux_sym_519, h_step_30259⟩ := h.aux_decl_805
  set aux_sym_3389 := max aux_sym_519 0 with h_step_33266
  have hB0 : h.logDef_47 aux_sym_3389 := h_step_30259 aux_sym_3389 (le_max_left _ _)
  refine ⟨aux_sym_3389 / 2, ?_⟩
  intro aux_sym_4990 v R₁ R₂ δ δ' m J' K I' h_step_54772 h_step_15499 h_step_17649 h_step_28090 h_step_12914 h_step_6579 hdisj hm hδ aux_sym_5513 hδ1 hR₁ hR₂
  obtain ⟨g, K₂, hK₂, hex⟩ := aux_sym_1256.finset_exists_lem_3 K (J' ∪ I')
  have h_step_55918 := (aux_sym_1256.AuxNs4454.renaming hex).1
  set w := g • v with h_step_21501
  have h_step_37547 : w = h.W.aux_sym_192 g v := AuxStruct53.aux_eq_lem_22 h.W g v
  have h_step_35565 : h.AuxNs1526 w := h_step_37547 ▸ h.aux_lem_31271 g h_step_28090
  have h_step_43837 : AuxNs3783 w δ' R₂ := h_step_37547 ▸ GaloisNumberFieldNs37.aux_lem_4672 h.toExt g h_step_12914
  have hwK : aux_sym_1256.AuxNs6681 K₂ w := by
    have e := aux_sym_1256.AuxNs6681.aux_sym_8974 (I := ∅) (by simpa using h_step_6579) hex (by simp)
    simpa using e
  have h_step_55151 : Disjoint K K₂ := (hK₂.mono_right Finset.subset_union_left).symm
  have h_step_11957 : Disjoint J' (K ∪ K₂) := by
    refine Finset.disjoint_union_right.2 ⟨?_, ?_⟩
    · exact (hdisj.mono_right Finset.subset_union_left).symm
    · exact (hK₂.mono_right (fun x hx => Finset.mem_union_right _ (Finset.mem_union_left _ hx))).symm
  set v' := (1 / 2 : ℝ≥0) • (v ⊞₂ w) with h_step_28695
  have hvw : v ⊞₂ w = (2 : ℝ≥0) • v' := (GaloisNumberFieldNs37.aux_sym_8760 (v ⊞₂ w)).symm
  have h_step_4482 : h.AuxNs1526 v' := by
    have e := h.aux_lem_6378 (1 / 2 : ℝ≥0) 0 (h.aux_lem_31526 h_step_28090 h_step_35565)
    simp only [aux_sym_6440.aux_eq_lem_6083] at e
    exact e
  have h_step_1898 : aux_sym_1256.AuxNs6681 (K ∪ K₂) v' := GaloisNumberFieldNs37.of_nnreal_finset_lem_9 (GaloisNumberFieldNs37.of_finset_lem_220 h_step_6579 hwK) _
  have hp := h.toExt.eq_of_nnreal_lem_22 v w (1 / 2) g
  have h_step_38512 : aux_sym_1256.aux_sym_10645 w = aux_sym_1256.aux_sym_10645 v := (h.toExt.eq_of_nnreal_lem_22 v v 0 g).2.2.2
  have h_step_30694 : aux_sym_1256.aux_sym_10645 v' = aux_sym_1256.aux_sym_10645 v := by
    rw [h_step_28695, (h.toExt.eq_of_nnreal_lem_22 (v ⊞₂ w) v (1 / 2) g).2.2.1, (h.toExt.eq_of_nnreal_lem_22 v w 0 g).2.1, h_step_38512,
      GaloisNumberFieldNs37.nnreal_eq_lem_29]
  have aux_sym_8200 := h.toExt.aux_decl_263 K K₂ h_step_55151 v v w w h_step_6579 h_step_6579 hwK hwK
  have h_step_36821 : aux_sym_2804 w ^ 2 = aux_sym_2804 v ^ 2 := by
    rw [← aux_sym_2604, ← aux_sym_2604, h_step_37547, AuxStruct53.aux_eq_lem_13580]
  have hip : aux_sym_6129 v w = aux_sym_2804 (aux_sym_1256.aux_sym_10645 v) ^ 2 := by
    rw [aux_sym_8200.2.1, h_step_38512, aux_sym_2604]
  refine ⟨v', K ∪ K₂, h_step_4482, ?_, h_step_1898, ?_, h_step_30694, ?_, ?_⟩
  ·
    have e := GaloisNumberFieldNs37.aux_lem_11315 (AuxNs3783.box aux_sym_5513 h_step_12914 h_step_43837) (t := (1 / 2 : ℝ≥0)) (by norm_num)
    convert e using 2
    · push_cast; ring
    · push_cast; ring
  · exact Finset.disjoint_union_left.2 ⟨hdisj, hK₂.mono_right Finset.subset_union_right⟩
  ·
    rw [h_step_28695, aux_eq_lem_14871, mul_pow, aux_eq_lem_15214, h_step_36821, hip]
    push_cast
    ring
  ·
    have h_step_2469 : g • aux_sym_4990 = aux_sym_4990 := h_step_17649 g (K ∪ K₂) h_step_55918 h_step_11957
    set a := aux_sym_4990 ⊞₂ v with h_step_39045
    have haF : h.AuxNs1526 a := h.aux_lem_31526 h_step_54772 h_step_28090
    have hga : g • a = aux_sym_4990 ⊞₂ w := by
      rw [h_step_39045, AuxStruct53.aux_eq_lem_22, AuxStruct53.aux_eq_lem_10995, ← AuxStruct53.aux_eq_lem_22, ← AuxStruct53.aux_eq_lem_22, h_step_2469]
    have h_step_17111 : h.AuxNs1526 (g • a) := by rw [AuxStruct53.aux_eq_lem_22]; exact h.aux_lem_31271 g haF
    have h_step_49836 : δ' ≤ δ := by
      rw [hδ]; have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
    have h_step_55595 : AuxNs3783 aux_sym_4990 δ' R₁ := GaloisNumberFieldNs37.aux_lem_20265 aux_sym_5513 hm (hδ ▸ h_step_15499)
    have haM : AuxNs3783 a δ' (R₁ + R₂) := AuxNs3783.box aux_sym_5513 h_step_55595 h_step_12914
    have h_step_28531 : AuxNs3783 (g • a) δ' (R₁ + R₂) := by
      rw [AuxStruct53.aux_eq_lem_22]; exact GaloisNumberFieldNs37.aux_lem_4672 h.toExt g haM
    have aux_sym_903 := hB0 a (g • a) δ' (R₁ + R₂) aux_sym_5513 (by linarith) haF h_step_17111 haM h_step_28531 (GaloisNumberFieldNs37.aux_sym_1249 h) ∅
      (by simp)
    simp only [Finset.sum_empty, add_zero, GaloisNumberFieldNs37.aux_eq_lem_7248] at aux_sym_903
    have h_step_8361 : h.aux_decl_136 (g • a) = h.aux_decl_136 a := by rw [AuxStruct53.aux_eq_lem_22]; exact h.aux_eq_lem_13898 g haF
    have hvw' : aux_sym_1256.AuxNs6681 (K ∪ K₂) v := h_step_6579.mono Finset.subset_union_left
    have hww' : aux_sym_1256.AuxNs6681 (K ∪ K₂) w := hwK.mono Finset.subset_union_right
    have aux_sym_8919 : a ⊞₂ g • a = (2 : ℝ≥0) • (aux_sym_4990 ⊞₂ v') := by
      rw [hga, h_step_39045, (h.toExt.aux_decl_263 J' (K ∪ K₂) h_step_11957 aux_sym_4990 aux_sym_4990 v w h_step_17649 h_step_17649 hvw' hww').1, hvw,
        GaloisNumberFieldNs37.aux_sym_3554, ← aux_sym_7451]
    have h2 : h.aux_decl_136 (a ⊞₂ g • a) = 2 * h.aux_decl_136 (aux_sym_4990 ⊞₂ v') := by
      rw [aux_sym_8919]
      have e := h.eq_of_nnreal_lem_178 (2 : ℝ≥0) 0 (aux_sym_4990 ⊞₂ v')
      simp only [aux_sym_6440.aux_eq_lem_6083] at e
      exact_mod_cast e
    rw [h2, h_step_8361] at aux_sym_903
    have e : aux_sym_3389 / 2 * (R₁ + R₂) * Real.log (2 * (R₁ + R₂) / δ') =
        aux_sym_3389 * (R₁ + R₂) * Real.log (2 * (R₁ + R₂) / δ') / 2 := by ring
    rw [e]
    linarith

end aux_sym_9833.Field.AuxNs2229
