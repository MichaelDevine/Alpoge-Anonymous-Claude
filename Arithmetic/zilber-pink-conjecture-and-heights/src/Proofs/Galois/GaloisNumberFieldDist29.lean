module
public import Proofs.Galois.GaloisNumberFieldNnrealEqZero5
public import Proofs.Galois.GaloisNumberFieldDistLe47
public import Proofs.Measure.MeasureFilterDist28
public import Proofs.Galois.GaloisNumberFieldDist30
public import Proofs.Measure.MeasureFilterDistEq13
public import Proofs.Measure.MeasureFilterDistLe15

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field


namespace GaloisNumberFieldNs7

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lem_7462 {R : Type} [CommRing R] {M : AuxStruct26 R} {𝒰 𝒱 : Set (M.Sub Unit)} (h𝒰 : 𝒰 ⊆ 𝒱) {ι : Type}
    [Fintype ι] {S : M.Sub ι} (hS : AuxStruct26.AuxNs457 𝒰 ι S) : AuxStruct26.AuxNs457 𝒱 ι S := by
  induction hS with
  | gen hU => exact .gen (h𝒰 hU)
  | bot ι => exact .bot ι
  | inf _ _ ih1 ih2 => exact .inf ih1 ih2
  | sup _ _ ih1 ih2 => exact .sup ih1 ih2
  | map t _ ih => exact .map t ih
  | comap t _ ih => exact .comap t ih

theorem finset_exists_lem_7 (h : Ext L) {y : h.W.M.F} (hy : h.AuxNs1526 y) : ∃ I : Finset aux_sym_247, AuxNs6681 I y := by
  classical
  let f : h.W.M.Sub Unit → Finset aux_sym_247 := fun S =>
    if hS : h.W.AuxNs457 S then (aux_exists_lem_524 (W := h.W) hS).choose else ∅
  refine ⟨hy.1.toFinset.biUnion f, of_finset_lem_191 fun t => aux_sym_3844.aux_sym_7752 ?_⟩
  have hw : h.W.AuxNs457 (y.step t) := hy.2 t
  have hf : AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 h.W.F (f (y.step t))) Unit (y.step t) := by
    simp only [f, hw, ↓reduceDIte]; exact (aux_exists_lem_524 (W := h.W) hw).choose_spec
  exact aux_lem_7462 (subset_of_finset_lem_5 (W := h.W) (Finset.subset_biUnion_of_mem f
    (hy.1.mem_toFinset.mpr ⟨t, rfl⟩))) hf

theorem dist_log_le_lem_28 (w : AuxNs1686 L) {x : w.W.M.F} (hx : AuxNs3846 x) {R D ε' δ : ℝ}
    (hy : ∃ y₀, w.IsRat y₀ R D ∧ dist y₀ x ≤ ε') (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ y₁, w.IsRat y₁ (w.aux_sym_9065 * R) (D + w.aux_sym_9065 * R * Real.log (2 * R / δ)) ∧
      dist y₁ x ≤ (w.aux_sym_9065 + 1) * ε' + δ ∧ aux_sym_2804 (aux_sym_10645 y₁) ≤ δ := by
  obtain ⟨y₀, hyR, h_step_33282⟩ := hy
  obtain ⟨I, hI⟩ := finset_exists_lem_7 w.toExt hyR.fin
  obtain ⟨y₁, J, -, -, h_step_55855, h_step_26893, h_step_46913, -⟩ := w.fld_2853.fld_834 y₀ R D δ I ∅ hyR hI hR hδ hδ1
  refine ⟨y₁, h_step_55855, ?_, h_step_46913⟩
  have hc : (0 : ℝ) ≤ w.aux_sym_9065 := by linarith [w.fld_2853.hundred]
  have hx0 : aux_sym_10645 x = 0 := (aux_sym_4249.aux_sym_1256.aux_iff_lem_2107 x).1 hx
  have hp : aux_sym_2804 (aux_sym_10645 y₀) ≤ ε' := by
    have h0 := AuxNs5947.aux_le_lem_2125 y₀ x
    rw [hx0, aux_eq_zero_lem_2150, zero_add] at h0
    exact h0.trans h_step_33282
  calc dist y₁ x ≤ dist y₁ y₀ + dist y₀ x := dist_triangle _ _ _
    _ ≤ (w.aux_sym_9065 * aux_sym_2804 (aux_sym_10645 y₀) + δ) + ε' := add_le_add h_step_26893 h_step_33282
    _ ≤ (w.aux_sym_9065 + 1) * ε' + δ := by nlinarith [mul_le_mul_of_nonneg_left hp hc]

def auxDef_5567 (h : AuxStruct6 L) (ν : h.AuxNs3) (g : aux_sym_4202 aux_sym_247) : h.AuxNs3 :=
  ⟨ν.supp, fun p => (h.aux_sym_2198 p).aux_decl_812 g (ν.n p), fun p => ((h.aux_sym_2198 p).aux_sym_10069 g (ν.n p).pt.2).trans (ν.aux_sym_10069 p)⟩

theorem aux_eq_lem_7137 (h : AuxStruct6 L) (ν : h.AuxNs3) (g : aux_sym_4202 aux_sym_247) {y : h.W.M.F} (hy : h.AuxNs1526 y) :
    h.aux_sym_7532 (auxDef_5567 h ν g) (h.W.aux_sym_192 g y) = h.aux_sym_7532 ν y := by
  unfold AuxStruct6.aux_sym_7532
  rw [Ext.aux_eq_lem_13898 h.toExt g hy]
  refine congrArg (h.aux_decl_136 y - ·) (Finset.sum_congr rfl fun p _ => ?_)
  exact congrArg (h.logCardDef_9 p * ·) (AuxStruct6.aux_sym_1591 h p g y (ν.n p))

end GaloisNumberFieldNs7

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

theorem aux_sym_182 (hI : distDef_18 w.toAuxStruct6) {Γ h_step_1941 : Type} [Fintype Γ] [Fintype h_step_1941] (Θ : aux_sym_360 L → Type)
    [∀ p, Fintype (Θ p)] [∀ p, Nonempty (Θ p)] (Ps : Finset (aux_sym_360 L))
    (aux_sym_7616 : (aux_sym_1797 → Γ) → w.W.M.F) (h_step_51467 : Eqv aux_sym_7616) (h_step_34274 : ∀ X, AuxNs2909 X → AuxNs3846 (aux_sym_7616 X))
    {R D ε' ζ δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hy₀ : ∀ X, AuxNs2909 X → ∃ y₀, w.IsRat y₀ R D ∧ dist y₀ (aux_sym_7616 X) ≤ ε') (hζ : ∀ X, AuxNs2909 X → aux_sym_2804 (aux_sym_7616 X) ≤ ζ)
    (t : aux_sym_360 L → (aux_sym_1797 → Γ × h_step_1941) → w.W.M.F) (ht : ∀ p, AuxStruct273 (t p))
    (htp : ∀ p E, AuxNs2909 E → AuxNs6591 w.toAuxStruct6 (t p E))
    (r : (p : aux_sym_360 L) → (aux_sym_1797 → Θ p) → w.W.M.F) (hr : ∀ p, Eqv (r p))
    (hr0 : ∀ p G, AuxNs2909 G → AuxNs3846 (r p G)) (γ ϱ : aux_sym_360 L → ℝ)
    (hγ : ∀ p ∈ Ps, ∀ (X : aux_sym_1797 → Γ) (Rx : aux_sym_1797 → h_step_1941) (G : aux_sym_1797 → Θ p), AuxNs2909 (aux_sym_352 (aux_sym_352 X Rx) G) →
      γ p ≤ (w.aux_sym_195 p).b (aux_sym_7616 X) ((w.aux_sym_195 p).aux_sym_344 (t p (aux_sym_352 X Rx) ⊞₂ r p G)))
    (h_step_2350 : ∀ p ∈ Ps, ∀ (X : aux_sym_1797 → Γ) (Rx : aux_sym_1797 → h_step_1941) (G : aux_sym_1797 → Θ p), AuxNs2909 (aux_sym_352 (aux_sym_352 X Rx) G) →
      aux_sym_2804 (t p (aux_sym_352 X Rx) ⊞₂ r p G) ≤ ϱ p ∧ aux_sym_2804 (r p G) ≤ ϱ p)
    {N : ℕ} (hN : 1 ≤ N) (aux_sym_2741 : Fin N → aux_sym_1797 → Γ) (h_step_16142 : Fin N → aux_sym_1797 → h_step_1941)
    (hU : AuxNs2909 fun ω i => (aux_sym_2741 i ω, h_step_16142 i ω)) (ν : w.AuxNs3) (hν : ν.supp = Ps)
    (h_step_47822 : ∀ p ∈ Ps, ν.n p = (w.aux_sym_195 p).aux_sym_344 (aux_sym_4518 Finset.univ fun i => t p (aux_sym_352 (aux_sym_2741 i) (h_step_16142 i)))) :
    let ε'' : ℝ := (w.aux_sym_9065 + 1) * ε' + δ
    let S : ℝ := N * (w.aux_sym_9065 * R + 2)
    let aux_sym_2476 : ℝ := 2 * N * w.aux_sym_9065 * S * Real.log (2 * S / δ)
    ∃ y : w.W.M.F, w.IsRat y (2 * S) (N * D + aux_sym_2476) ∧
      dist y (aux_sym_4518 Finset.univ fun i => aux_sym_7616 (aux_sym_2741 i)) ≤ √N * ε'' + 5 * N * δ ∧
      w.aux_sym_7532 ν y ≤ N * D - ∑ p ∈ Ps, w.logCardDef_9 p *
        (N * (γ p - ε'' * ϱ p) - (√N * (ζ + ε'') + 32 * N ^ 2 * δ) * ϱ p) + aux_sym_2476 := by
  intro ε'' S aux_sym_2476
  have hc : (100 : ℝ) ≤ w.aux_sym_9065 := w.fld_2853.hundred
  have hR₁ : 1 ≤ w.aux_sym_9065 * R := by nlinarith
  have hy₁ : ∀ X, AuxNs2909 X → ∃ y₁, w.IsRat y₁ (w.aux_sym_9065 * R) (D + w.aux_sym_9065 * R * Real.log (2 * R / δ)) ∧
      dist y₁ (aux_sym_7616 X) ≤ ε'' ∧ aux_sym_2804 (aux_sym_10645 y₁) ≤ δ :=
    fun X hX => GaloisNumberFieldNs7.dist_log_le_lem_28 w (h_step_34274 X hX) (hy₀ X hX) hR hδ hδ1
  obtain ⟨h_step_54534, h_step_21675⟩ := (aux_iff_lem_1763 (E := fun i => aux_sym_352 (aux_sym_2741 i) (h_step_16142 i))).mp hU
  obtain ⟨g, I, hId, hIn⟩ := h_step_21675.aux_lem_24768
  have hU' : AuxNs2909 fun ω i => (aux_decl_574 g (aux_sym_2741 i) ω, aux_decl_574 g (h_step_16142 i) ω) := hU.aux_decl_574 g
  have h_step_53178 : ∀ p ∈ Ps, (GaloisNumberFieldNs7.auxDef_5567 w.toAuxStruct6 ν g).n p =
      (w.aux_sym_195 p).aux_sym_344 (aux_sym_4518 Finset.univ fun i => t p (aux_sym_352 (aux_decl_574 g (aux_sym_2741 i)) (aux_decl_574 g (h_step_16142 i)))) := by
    intro p hp
    show (w.aux_sym_2198 p).aux_decl_812 g (ν.n p) = _
    rw [h_step_47822 p hp, ← AuxStruct6.aux_sym_3378, ← AuxStruct53.aux_eq_lem_22, eq_of_finset_lem_52]
    congr 2
    funext i
    exact (ht p).eqv g _ (h_step_54534 i)
  obtain ⟨y', h_step_51108, h_step_34623, h_step_41342⟩ := of_dist_finset_lem_2 w hI Θ Ps aux_sym_7616 h_step_51467 h_step_34274 hR₁ hδ hδ1 hy₁ hζ t ht htp r hr hr0 γ ϱ
    hγ h_step_2350 hN (fun i => aux_decl_574 g (aux_sym_2741 i)) (fun i => aux_decl_574 g (h_step_16142 i)) hU' I hIn hId (GaloisNumberFieldNs7.auxDef_5567 w.toAuxStruct6 ν g) hν h_step_53178
  have aux_sym_6804 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hS : S = N * (w.aux_sym_9065 * R + 2) := rfl
  have hRS : R ≤ S := by rw [hS]; nlinarith
  have h_step_46413 : 0 ≤ Real.log (2 * R / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have aux_sym_5417 : Real.log (2 * R / δ) ≤ Real.log (2 * S / δ) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hδ.le)
  have aux_sym_4717 : N * (w.aux_sym_9065 * R * Real.log (2 * R / δ)) ≤ N * w.aux_sym_9065 * S * Real.log (2 * S / δ) := by
    have h1 : w.aux_sym_9065 * R * Real.log (2 * R / δ) ≤ w.aux_sym_9065 * S * Real.log (2 * S / δ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hRS (by linarith)) aux_sym_5417 h_step_46413 (by nlinarith)
    nlinarith
  have aux_sym_6613 : aux_sym_2476 = 2 * (N * w.aux_sym_9065 * S * Real.log (2 * S / δ)) := by
    show 2 * N * w.aux_sym_9065 * S * Real.log (2 * S / δ) = _; ring
  rw [hS] at aux_sym_4717 aux_sym_6613
  have h_step_11935 : w.IsRat y' (2 * S) (N * D + aux_sym_2476) := h_step_51108.mono le_rfl (by rw [aux_sym_6613]; linarith)
  refine ⟨g⁻¹ • y', by rw [AuxStruct53.aux_eq_lem_22]; exact h_step_11935.aux_sym_192 g⁻¹, ?_, ?_⟩
  · have hB : g • aux_sym_4518 Finset.univ (fun i => aux_sym_7616 (aux_sym_2741 i)) = aux_sym_4518 Finset.univ fun i => aux_sym_7616 (aux_decl_574 g (aux_sym_2741 i)) := by
      rw [eq_of_finset_lem_52]
      congr 1
      funext i
      exact h_step_51467 g (aux_sym_2741 i) (aux_sym_3104.mp (h_step_54534 i)).1
    rw [← dist_smul g, smul_inv_smul, hB]
    exact h_step_34623
  · have hfin : w.AuxNs1526 (g⁻¹ • y') := by rw [AuxStruct53.aux_eq_lem_22]; exact (h_step_51108.aux_sym_192 g⁻¹).fin
    have he := GaloisNumberFieldNs7.aux_eq_lem_7137              w.toAuxStruct6 ν g hfin
    rw [← AuxStruct53.aux_eq_lem_22, smul_inv_smul]   at he
    change w.toAuxStruct6.aux_sym_7532 ν (g⁻¹ • y') ≤ _
    rw [← he]
    rw [aux_sym_6613]
    linarith

end aux_sym_9833.Field.AuxNs305
