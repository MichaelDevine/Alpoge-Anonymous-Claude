module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly103

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157

private lemma aux_eq_lem_16169 {L F : Type} [Field L] [Field F] (z : AuxStruct13 L F) (a : z.A) :
    z.val a = z.φ a := by
  unfold AuxStruct13.val
  split_ifs with h
  · rfl
  · exact absurd a.2 h

private lemma mvpoly_alg_hom_lem_2 {F L E σ : Type} [Field F] [Field L] [Field E]
    [Algebra F E] (z : AuxStruct13 L F) (v : σ → E) (p : MvPolynomial σ z.A) :
    MvPolynomial.aeval v (auxDef_13650 z (MvPolynomial.map z.A.subtype p)) =
      MvPolynomial.eval₂ ((algebraMap F E).comp z.φ) v p := by
  rw [auxDef_13650, MvPolynomial.support_map_of_injective _ Subtype.val_injective, map_sum,
    MvPolynomial.eval₂_eq]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.coeff_map]
  erw [aux_eq_lem_16169 z]
  rfl

private lemma of_ring_hom_lem_76 {R R' : Type} [CommSemiring R] [CommSemiring R'] (φ : R →+* R')
    (g : PowerSeries R) :
    PowerSeries.map φ (PowerSeries.derivative (R := R) g) =
      PowerSeries.derivative (R := R') (PowerSeries.map φ g) := by
  ext n
  simp [PowerSeries.coeff_derivative, PowerSeries.coeff_map]

private lemma sum_eq_of_derivation_lem_32 {k L ι : Type} [Field k] [Field L] [Algebra k L]
    (d : ι → Derivation k L L) (s : Finset ι) (f : L) :
    (∑ j ∈ s, d j) f = ∑ j ∈ s, d j f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, Derivation.add_apply, ih]

section Flow
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {𝓑 : AuxNs143 F K}
  {y : K} {H : ℝ} {q : 𝓑.AuxNs73 → aux_decl_252 F K} {P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ Empty)}
  {z : AuxStruct13 P.L F}

private lemma aux_mem_lem_2601 {j : 𝓑.AuxNs73} (hq : AuxNs5089 𝓑 y H (q j)) (b : 𝓑.AuxNs73) :
    𝓑.s b ∈ (q j).1 := by
  have ht := (hq.2.2 𝓑.t (Or.inl rfl)).1
  have hd := (hq.2.2 (𝓑.dual b.1) (Or.inr (Or.inr (Or.inr ⟨b.1, rfl⟩)))).1
  exact mul_mem (pow_mem ht _) hd

private lemma aux_mem_lem_1348 (hq : ∀ j, AuxNs5089 𝓑 y H (q j)) (hn : AuxNs2745 𝓑 q)
    (hz : DerivationAlgHomStruct2 P z (Sum.elim q Empty.elim)) (a : 𝓑.AuxNs73) {f : P.L} (hf : f ∈ z.A) :
    aux_decl_104 P a f ∈ z.A := by
  have hmem : ∀ j b, P.x (.inl j) (𝓑.s b) ∈ z.A ∧
      z.val (P.x (.inl j) (𝓑.s b)) = aux_sym_42 (q j) (𝓑.s b) :=
    fun j b => hz.mem (.inl j) _ (aux_mem_lem_2601 (hq j) b)
  let aux_sym_10643 : Matrix 𝓑.AuxNs73 𝓑.AuxNs73 z.A := Matrix.of fun j b => ⟨_, (hmem j b).1⟩
  have hM : (Matrix.of fun j b => aux_sym_317 P (.inl j) b) = z.A.subtype.mapMatrix aux_sym_10643 := by
    ext j b
    rfl
  have aux_sym_6395 : (Matrix.of fun j b => aux_sym_317 P (.inl j) b).det = (aux_sym_10643.det : P.L) := by
    rw [hM, ← RingHom.map_det]
    rfl
  have aux_sym_1515 : z.val (aux_sym_10643.det : P.L) ≠ 0 := by
    rw [aux_eq_lem_16169, RingHom.map_det]
    convert hn.2.2 using 2
    ext j b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aux_sym_10643]
    rw [← aux_eq_lem_16169 z]
    exact (hmem j b).2
  have hinv : ((aux_sym_10643.det : P.L))⁻¹ ∈ z.A := hz.inv _ aux_sym_10643.det.2 aux_sym_1515
  have hentry : ∀ a' j, (Matrix.of fun j b => aux_sym_317 P (.inl j) b)⁻¹ a' j ∈ z.A := by
    intro a' j
    rw [Matrix.inv_def, aux_sym_6395, Ring.inverse_eq_inv', hM, ← RingHom.map_adjugate]
    exact mul_mem hinv (aux_sym_10643.adjugate a' j).2
  rw [aux_decl_104, sum_eq_of_derivation_lem_32]
  refine sum_mem fun j _ => ?_
  rw [Derivation.smul_apply, smul_eq_mul]
  exact mul_mem (hentry a j) (hz.aux_sym_940 _ f hf)

private abbrev mvpolySubringDef_3 (z : AuxStruct13 P.L F) : Subring (MvPolynomial 𝓑.AuxNs73 P.L) :=
  (MvPolynomial.map (σ := 𝓑.AuxNs73) z.A.subtype).range

omit [NumberField F] in
private lemma coeff_mem_of_mvpoly_lem_8 {p : MvPolynomial 𝓑.AuxNs73 P.L} (hp : p ∈ mvpolySubringDef_3 z)
    (β : 𝓑.AuxNs73 →₀ ℕ) : p.coeff β ∈ z.A := by
  obtain ⟨r, rfl⟩ := hp
  rw [MvPolynomial.coeff_map]
  exact (r.coeff β).2

omit [NumberField F] in
private lemma mvpoly_mem_lem_26 {c : P.L} (hc : c ∈ z.A) :
    (MvPolynomial.C c : MvPolynomial 𝓑.AuxNs73 P.L) ∈ mvpolySubringDef_3 z :=
  ⟨MvPolynomial.C ⟨c, hc⟩, by rw [MvPolynomial.map_C]; rfl⟩

private lemma mem_of_mvpoly_lem_100 (hq : ∀ j, AuxNs5089 𝓑 y H (q j)) (hn : AuxNs2745 𝓑 q)
    (hz : DerivationAlgHomStruct2 P z (Sum.elim q Empty.elim)) {p : MvPolynomial 𝓑.AuxNs73 P.L}
    (hp : p ∈ mvpolySubringDef_3 z) : mvpolyCoeffSumDef_7 P p ∈ mvpolySubringDef_3 z := by
  rw [mvpolyCoeffSumDef_7]
  refine sum_mem fun a _ => mul_mem ⟨MvPolynomial.X a, MvPolynomial.map_X _ _⟩ ?_
  refine sum_mem fun β _ => ?_
  have hc := aux_mem_lem_1348 hq hn hz a (coeff_mem_of_mvpoly_lem_8 hp β)
  exact ⟨MvPolynomial.monomial β ⟨_, hc⟩, by rw [MvPolynomial.map_monomial]; rfl⟩

private lemma aux_mem_lem_144 (hq : ∀ j, AuxNs5089 𝓑 y H (q j)) (hn : AuxNs2745 𝓑 q)
    (hz : DerivationAlgHomStruct2 P z (Sum.elim q Empty.elim)) {f : P.L} (hf : f ∈ z.A) (m : ℕ) :
    auxDef_8631 P f m ∈ mvpolySubringDef_3 z := by
  have h_step_25556 : ∀ n, (mvpolyCoeffSumDef_7 P)^[n] (MvPolynomial.C f) ∈ mvpolySubringDef_3 z := by
    intro n
    induction n with
    | zero => exact mvpoly_mem_lem_26 hf
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact mem_of_mvpoly_lem_100 hq hn hz ih
  have hfac : ((m.factorial : P.L))⁻¹ ∈ z.A := by
    have h := (hz.const ((m.factorial : F))⁻¹).1
    rwa [map_inv₀, map_natCast] at h
  rw [auxDef_8631, MvPolynomial.smul_eq_C_mul]
  exact mul_mem (mvpoly_mem_lem_26 hfac) (h_step_25556 m)

private lemma aux_lem_17797 (hq : ∀ j, AuxNs5089 𝓑 y H (q j)) (hn : AuxNs2745 𝓑 q)
    (hz : DerivationAlgHomStruct2 P z (Sum.elim q Empty.elim))
    (T : P.L →+* PowerSeries (MvPolynomial 𝓑.AuxNs73 P.L))
    (hT : ∀ f m, PowerSeries.coeff m (T f) = auxDef_8631 P f m) :
    ∃ T' : z.A →+* PowerSeries (MvPolynomial 𝓑.AuxNs73 z.A), ∀ f : z.A,
      PowerSeries.map (MvPolynomial.map z.A.subtype) (T' f) = T f := by
  classical
  set Φ : PowerSeries (MvPolynomial 𝓑.AuxNs73 z.A) →+* PowerSeries (MvPolynomial 𝓑.AuxNs73 P.L) :=
    PowerSeries.map (MvPolynomial.map z.A.subtype)
  have hinj : Function.Injective Φ :=
    PowerSeries.map_injective _ (MvPolynomial.map_injective _ Subtype.val_injective)
  have hrange : ∀ f : z.A, (T.comp z.A.subtype) f ∈ Φ.range := by
    intro f
    have hm : ∀ m, auxDef_8631 P f m ∈ mvpolySubringDef_3 z := aux_mem_lem_144 hq hn hz f.2
    refine ⟨PowerSeries.mk fun m => (hm m).choose, ?_⟩
    ext m : 1
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, (hm m).choose_spec]
    exact (hT f m).symm
  let e := RingEquiv.ofLeftInverse (Function.leftInverse_invFun hinj)
  refine ⟨e.symm.toRingHom.comp ((T.comp z.A.subtype).codRestrict Φ.range hrange), fun f => ?_⟩
  have h := congrArg Subtype.val (e.apply_symm_apply ⟨_, hrange f⟩)
  rw [RingEquiv.ofLeftInverse_apply] at h
  exact h

end Flow

theorem aux_lem_25732 : numberFieldMvpolyPowerSeriesDef := by
  intro hT F K _ _ _ _ 𝓑 y H q P z hq hn hz v
  obtain ⟨⟨T, h_step_13241, h_step_23456⟩, -⟩ := hT F K 𝓑 Empty P
  obtain ⟨T', hT'⟩ := aux_lem_17797 hq hn hz T h_step_13241
  set ev : MvPolynomial 𝓑.AuxNs73 z.A →+* AlgebraicClosure F :=
    MvPolynomial.eval₂Hom ((algebraMap F (AlgebraicClosure F)).comp z.φ) v
  refine ⟨(PowerSeries.map ev).comp T', fun f m => ?_, fun f => ?_⟩
  · rw [RingHom.comp_apply, PowerSeries.coeff_map, ← h_step_13241, ← hT', PowerSeries.coeff_map,
      mvpoly_alg_hom_lem_2]
    rfl
  · have hfl : ∀ a, aux_decl_104 P a (f : P.L) ∈ z.A := fun a => aux_mem_lem_1348 hq hn hz a f.2
    refine ⟨hfl, ?_⟩
    have h_step_50405 : ∀ g, PowerSeries.derivative (R := MvPolynomial 𝓑.AuxNs73 P.L) (T g) =
        ∑ a, PowerSeries.C (MvPolynomial.X a) * T (aux_decl_104 P a g) := h_step_23456
    have hinj : Function.Injective (PowerSeries.map
        (MvPolynomial.map (σ := 𝓑.AuxNs73) z.A.subtype)) :=
      PowerSeries.map_injective _ (MvPolynomial.map_injective _ Subtype.val_injective)
    have hpre : PowerSeries.derivative (R := MvPolynomial 𝓑.AuxNs73 z.A) (T' f) =
        ∑ a, PowerSeries.C (MvPolynomial.X a) * T' ⟨_, hfl a⟩ := by
      apply hinj
      rw [of_ring_hom_lem_76, hT', h_step_50405, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, PowerSeries.map_C, MvPolynomial.map_X, hT']
    rw [RingHom.comp_apply, ← of_ring_hom_lem_76, hpre, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, PowerSeries.map_C, RingHom.comp_apply]
    simp [ev]

end AuxNs3019.AuxNs6255
