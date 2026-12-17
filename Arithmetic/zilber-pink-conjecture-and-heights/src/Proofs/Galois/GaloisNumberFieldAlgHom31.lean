module
public import Proofs.Galois.GaloisNumberFieldAlgHomEq29
public import Proofs.Finset.FinsetEq12
public import Proofs.Measure.MeasureFilterDist24
public import Proofs.Measure.MeasureIntegrableIntegralLe42
public import Proofs.Measure.MeasurableMeasureIntegrableDefs4
public import Proofs.Measure.MeasureFilterContinuousEq3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs2043
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

namespace GaloisNumberFieldNs30

theorem aux_lem_10155 {R : Type} [CommRing R] {M : AuxStruct26 R} {U V : Set (M.Sub Unit)} (hUV : U ⊆ V) {ι : Type}
    [Fintype ι] {S : M.Sub ι} (hS : AuxStruct26.AuxNs457 U ι S) : AuxStruct26.AuxNs457 V ι S := by
  induction hS with
  | gen hU => exact .gen (hUV hU)
  | bot ι => exact .bot ι
  | inf _ _ ha hb => exact .inf ha hb
  | sup _ _ ha hb => exact .sup ha hb
  | map t _ ha => exact .map t ha
  | comap t _ hb => exact .comap t hb

theorem aux_lem_2783 {R : Type} [CommRing R] {M N : AuxStruct26 R} (φ : M.Hom N) {U : Set (M.Sub Unit)}
    {V : Set (N.Sub Unit)} (hUV : ∀ S ∈ U, φ.app Unit S ∈ V) {ι : Type} [Fintype ι] {S : M.Sub ι}
    (hS : AuxStruct26.AuxNs457 U ι S) : AuxStruct26.AuxNs457 V ι (φ.app ι S) := by
  induction hS with
  | gen hU => exact .gen (hUV _ hU)
  | bot ι => rw [map_bot]; exact .bot ι
  | inf _ _ ha hb => rw [map_inf]; exact .inf ha hb
  | sup _ _ ha hb => rw [map_sup]; exact .sup ha hb
  | map t _ ha => rw [φ.aux_sym_2216]; exact .map t ha
  | comap t _ hb => rw [φ.matrix_fld_24]; exact .comap t hb

end GaloisNumberFieldNs30

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem dist_finset_lt_lem (y : h.W.M.F) {ε : ℝ} (hε : 0 < ε) :
    ∃ (I : Finset aux_sym_247) (y' : h.W.M.F), dist y y' < ε ∧ h.AuxNs1526 y' ∧
      ∀ a, AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 h.W.F I) Unit (y'.step a) := by
  classical
  have hD := aux_sym_6440.aux_mem_lem_1588 (L := h.W.M.Sub Unit) (𝒟 := {S | h.W.AuxNs457 S})
    (AuxStruct26.AuxNs457.gen h.W.aux_mem_lem_1565) (AuxStruct26.AuxNs457.bot Unit) (fun _ ha _ hb => AuxStruct26.AuxNs457.sup ha hb)
    (fun a ε hε => by
      obtain ⟨b, hb, hd⟩ := h.dense Unit a ε hε
      exact ⟨b, hb, hd⟩)
  obtain ⟨y', ⟨hfin, hw⟩, hd⟩ := hD.exists_dist_lt y hε
  haveI := hfin.fintype
  have hon : ∀ S : Set.range y'.step, ∃ I, AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 h.W.F I) Unit S.1 := fun S => by
    obtain ⟨a, ha⟩ := S.2
    exact aux_exists_lem_524 (W := h.W) (ha ▸ hw a)
  choose J aux_sym_5952 using hon
  refine ⟨Finset.univ.biUnion J, y', hd, ⟨hfin, hw⟩, fun a => ?_⟩
  exact GaloisNumberFieldNs30.aux_lem_10155
    (subset_of_finset_lem_5 (Finset.subset_biUnion_of_mem J (Finset.mem_univ ⟨y'.step a, a, rfl⟩)))
    (aux_sym_5952 ⟨y'.step a, a, rfl⟩)

theorem alg_hom_card_eq_of_finset_lem_3
    (hip : ∀ (I J : Finset aux_sym_247), Disjoint I J → ∀ (y u : h.W.M.F), h.AuxNs1526 y → h.AuxNs1526 u →
      (∀ a, AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 h.W.F I) Unit (y.step a)) →
      (∀ a, AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 h.W.F J) Unit (u.step a)) →
      ∑ᶠ σ : L ≃ₐ[ℚ] L, aux_sym_6129 y (h.alg_hom_aux_3 σ u) = Fintype.card h.D * y.aux_sym_181 * u.aux_sym_181)
    (p : h.W.M.F) (hp : aux_sym_6945 p) (y : h.W.M.F) :
    ∑ᶠ σ : L ≃ₐ[ℚ] L, aux_sym_6129 y (h.alg_hom_aux_3 σ p) = Fintype.card h.D * y.aux_sym_181 * p.aux_sym_181 := by
  classical
  let Φ : h.W.M.F × h.W.M.F → ℝ := fun q =>
    ∑ σ : L ≃ₐ[ℚ] L, aux_sym_6129 q.1 (h.alg_hom_aux_3 σ q.2) - Fintype.card h.D * q.1.aux_sym_181 * q.2.aux_sym_181
  have hΦ : Continuous Φ := by
    refine (continuous_finset_sum _ fun σ _ => ?_).sub ?_
    · exact aux_sym_10020.continuous_lem_125.comp
        (continuous_fst.prodMk ((Isometry.of_dist_eq (h.dist_eq_of_alg_hom_lem σ)).continuous.comp continuous_snd))
    · exact (continuous_const.mul (aux_sym_6440.continuous_lem_94.comp continuous_fst)).mul
        (aux_sym_6440.continuous_lem_94.comp continuous_snd)
  have hmem : (y, p) ∈ closure (Φ ⁻¹' {0}) := by
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨I, y', hyy', h_step_48462, h_step_24548⟩ := dist_finset_lt_lem h y hε
    obtain ⟨J, q, hpq, h_step_37999, h_step_43330⟩ := dist_finset_lt_lem h p hε
    obtain ⟨I', g, hdisj, -, hf, ho⟩ := aux_sym_4249.FinsetNs4.finset_eq_lem_107 (I ∪ J)
    have h_step_2937 : ∀ a, AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 h.W.F I') Unit ((g • q).step a) := fun a => by
      rw [aux_eq_lem_12783]
      exact GaloisNumberFieldNs30.aux_lem_2783 _ (fun S hS => mem_of_finset_lem_21 hf ho hS)
        (GaloisNumberFieldNs30.aux_lem_10155 (subset_of_finset_lem_5 Finset.subset_union_right) (h_step_43330 a))
    have huF : h.AuxNs1526 (g • q) := by
      refine ⟨(h_step_37999.1.image ((h.W.act.hom g).app Unit)).subset ?_, fun a => ?_⟩
      · rintro _ ⟨a, rfl⟩
        exact ⟨q.step a, ⟨a, rfl⟩, (aux_eq_lem_12783 g q a).symm⟩
      · rw [aux_eq_lem_12783]
        exact (h_step_37999.2 a).aux_sym_47 g
    have h_step_336 : Disjoint I I' := Finset.disjoint_of_subset_left Finset.subset_union_left hdisj
    have hz := hip I I' h_step_336 y' (g • q) h_step_48462 huF h_step_24548 h_step_2937
    rw [finsum_eq_sum_of_fintype] at hz
    refine ⟨(y', g • q), ?_, ?_⟩
    · simp only [Φ, Set.mem_preimage, Set.mem_singleton_iff]
      rw [hz]
      ring
    · have hpu : dist p (g • q) = dist p q := by
        conv_lhs => rw [← hp g]
        exact dist_smul g p q
      rw [Prod.dist_eq]
      exact max_lt hyy' (hpu ▸ hpq)
  rw [(isClosed_singleton.preimage hΦ).closure_eq] at hmem
  simp only [Φ, Set.mem_preimage, Set.mem_singleton_iff] at hmem
  rw [finsum_eq_sum_of_fintype]
  linarith

end aux_sym_9833.Field.AuxNs2043
