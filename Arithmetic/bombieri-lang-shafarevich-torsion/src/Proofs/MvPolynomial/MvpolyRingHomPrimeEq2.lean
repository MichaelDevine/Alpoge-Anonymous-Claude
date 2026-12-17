module

public import Proofs.MvPolynomial.MvpolyRingHomAlgHom10

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs60

open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [Infinite k] {𝒮 : AuxNs1802 k}
  (𝒜 : AuxStruct20 𝒮)

private theorem eq_of_mvpoly_lem_184 (hu : mvpolyRingHomAlgHomDef_15) (aux_sym_6589 : auxDef_196)
    {a : 𝒜.Index} {aux_sym_6463 : 𝒮.AuxNs214 → 𝒮.Frame → MvPolynomial 𝒮.Coord (𝒜.Loc a)}
    {P : 𝒮.AuxNs214 → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒜.Gen} (ha : (𝒜.loc a).mvpolyDef_317 p aux_sym_6463)
    (hP : 𝒜.gen.mvpolyDef_317 p P) (l : 𝒮.AuxNs214) (f : 𝒮.Frame) :
    map (𝒜.res a).aux_sym_9295 (aux_sym_6463 l f) = P l f := by
  have : Nontrivial (𝒜.Loc a) := (𝒜.res a).aux_sym_9295.domain_nontrivial
  have : CharP (𝒜.Loc a) p := charP_of_injective_algebraMap' k p
  have : CharP 𝒜.Gen p := charP_of_injective_algebraMap' k p
  have : CharP 𝒜.gen.Total p := charP_of_injective_algebraMap 𝒜.gen.aux_sym_3970.injective p
  obtain ⟨h_step_7508, h_step_16134, ϖ, h_step_48822, hϖ, hPa⟩ := ha
  have hbase : 𝒜.gen.aux_sym_3970.base.comp (𝒜.res a).onBase =
      (𝒜.res a).aux_sym_9295.comp (𝒜.loc a).aux_sym_3970.base :=
    RingHom.ext (𝒜.res a).toAuxStruct150.aux_eq_lem_3021
  rw [hu p k 𝒮 𝒜.Gen 𝒜.gen P l f (map (𝒜.res a).aux_sym_9295 (aux_sym_6463 l f)) 1 hP (𝒜.fld_2763 f)
    fun δ h_step_43885 hδ h_step_615 => ?_, C_1, one_mul]
  have := aux_sym_6589 p 𝒮.dim 𝒮.order 𝒮.aux_sym_10907 𝒮.rank 𝒮.AuxStruct121 (𝒜.loc a).fld_850 (𝒜.loc a).Lift
    (𝒜.Loc a) (𝒜.loc a).Total 𝒜.gen.fld_850 𝒜.gen.Lift 𝒜.Gen 𝒜.gen.Total 𝒮.Func 𝒮.AuxNs781
    𝒮.Coord (𝒜.loc a).aux_sym_3970 𝒜.gen.aux_sym_3970 (𝒜.res a).toAuxStruct202 (𝒜.loc a).aux_sym_9223 𝒜.gen.aux_sym_9223 1 1
    _ _ ((𝒜.loc a).aux_sym_9004 f) h_step_7508 (h_step_16134 f) (ϖ f) (fun b => δ ((𝒜.res a).onBase b)) h_step_43885 l.1 l.2
    𝒜.gen.aux_sym_10019 (𝒜.res a).compatible h_step_48822 (hϖ f) (hbase ▸ hδ.comp (𝒜.res a).onBase)
    (h_step_615.aux_sym_254 (𝒜.res a).toAuxStruct150)
  simp only [(𝒜.res a).alg_hom_fld_11, (𝒜.res a).det_fld_2, (𝒜.loc a).alg_hom_fld_30,
    (𝒜.res a).fld_1938, one_pow, one_mul] at this
  rw [eval_map, hPa, this, one_mul]

theorem aux_lem_5804 : AuxNs4548 := by
  intro he hu aux_sym_6589 p _ k _ _ _ 𝒮 𝒜
  obtain ⟨P, hP⟩ := he p k 𝒮 𝒜.Gen 𝒜.gen
  have hloc : ∀ a, ∃ aux_sym_6463, (𝒜.loc a).mvpolyDef_317 p aux_sym_6463 := fun a =>
    have : Nontrivial (𝒜.Loc a) := (𝒜.res a).aux_sym_9295.domain_nontrivial
    he p k 𝒮 _ (𝒜.loc a)
  choose aux_sym_6463 ha using hloc
  have aux_sym_5060 a := eq_of_mvpoly_lem_184 𝒜 hu aux_sym_6589 (ha a) hP
  have hrange l f : P l f ∈ Set.range (map (𝒜.gen.coord : 𝒮.Red →+* 𝒜.Gen)) :=
    mem_range_map_iff_coeffs_subset.2 fun z hz => 𝒜.aux_sym_7249 z fun a => by
      rw [← aux_sym_5060 a l f] at hz
      obtain ⟨w, -, hw⟩ := coe_coeffs_map _ _ hz
      exact ⟨w, hw⟩
  choose Q hQ using hrange
  refine ⟨Q, by simpa only [hQ] using hP, fun a => ?_⟩
  have hcomp : (𝒜.res a).aux_sym_9295.comp ((𝒜.loc a).coord : 𝒮.Red →+* 𝒜.Loc a) = 𝒜.gen.coord :=
    RingHom.ext (𝒜.res a).fld_1938
  have hQa l f : map ((𝒜.loc a).coord : 𝒮.Red →+* 𝒜.Loc a) (Q l f) = aux_sym_6463 a l f :=
    map_injective _ (𝒜.res a).fld_2922 (by rw [map_map, hcomp, hQ, aux_sym_5060])
  simpa only [hQa] using ha a

end aux_sym_5167.aux_sym_6953.AuxNs60
