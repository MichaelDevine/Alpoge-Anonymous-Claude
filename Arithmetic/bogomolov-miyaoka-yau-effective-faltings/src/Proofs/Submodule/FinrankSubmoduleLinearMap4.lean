import Proofs.General.AuxDefs38

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs1538

open Module IsLocalRing

variable {F K : Type} [Field F] [Field K] [Algebra F K]

def aux_sym_362 (B : Subalgebra F K) (W : ValuationSubring K) (h : ∀ b : B, b.1 ∈ W) : B →+* W where
  toFun b := ⟨b.1, h b⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem aux_sym_195 (B : Subalgebra F K) (hB : SubalgebraStruct2 B) (W : ValuationSubring K) (htop : W ≠ ⊤)
    (h : ∀ b : B, b.1 ∈ W) (happ : ∀ f ∈ W, ∃ s ∈ B, W.valuation s = 1 ∧ s * f ∈ B) :
    Function.Surjective ((residue W).comp (aux_sym_362 B W h)) ∧
      (RingHom.ker ((residue W).comp (aux_sym_362 B W h))).IsMaximal ∧
      RingHom.ker ((residue W).comp (aux_sym_362 B W h)) ≠ ⊥ ∧
      ∀ b, b ∈ RingHom.ker ((residue W).comp (aux_sym_362 B W h)) ↔ W.valuation b.1 < 1 := by
  have := hB.fld_1644
  set q := (residue W).comp (aux_sym_362 B W h) with hq
  have hmem : ∀ b, b ∈ RingHom.ker q ↔ W.valuation b.1 < 1 := by
    intro b
    rw [RingHom.mem_ker, hq, RingHom.comp_apply, residue_eq_zero_iff,
      ValuationSubring.valuation_lt_one_iff]
    rfl
  have hprime : (RingHom.ker q).IsPrime := RingHom.ker_isPrime q
  have aux_sym_8036 : RingHom.ker q ≠ ⊥ := by
    intro hbot
    apply htop
    rw [eq_top_iff]
    intro z _
    have := hB.fraction
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := B) z
    have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
    have hy1 : W.valuation y.1 = 1 := by
      refine le_antisymm ((W.valuation_le_one_iff _).2 (h y)) ?_
      refine not_lt.1 fun hlt => hy0 ?_
      have : y ∈ RingHom.ker q := (hmem y).2 hlt
      rw [hbot] at this
      exact (Submodule.mem_bot _).1 this
    rw [← W.valuation_le_one_iff, map_div₀]
    change W.valuation x.1 / W.valuation y.1 ≤ 1
    rw [hy1, div_one]
    exact (W.valuation_le_one_iff _).2 (h x)
  have hmax : (RingHom.ker q).IsMaximal := hprime.isMaximal aux_sym_8036
  refine ⟨?_, hmax, aux_sym_8036, hmem⟩
  intro r
  obtain ⟨w, rfl⟩ := residue_surjective r
  obtain ⟨s, hsB, hs1, aux_sym_9274⟩ := happ w.1 w.2
  have hs : (⟨s, hsB⟩ : B) ∉ RingHom.ker q := fun hk => by
    have := (hmem _).1 hk
    change W.valuation s < 1 at this
    rw [hs1] at this
    exact lt_irrefl _ this
  obtain ⟨y, i, hi, hyi⟩ := hmax.exists_inv hs
  refine ⟨y * ⟨s * w.1, aux_sym_9274⟩, ?_⟩
  have h_step_42409 : q i = 0 := hi
  have h1 : q y * q ⟨s, hsB⟩ = 1 := by
    have := congrArg q hyi
    rw [map_add, map_mul, h_step_42409, add_zero, map_one] at this
    exact this
  have h2 : q ⟨s * w.1, aux_sym_9274⟩ = q ⟨s, hsB⟩ * residue W w := by
    rw [hq, RingHom.comp_apply, RingHom.comp_apply, ← map_mul]
    rfl
  rw [map_mul, h2, ← mul_assoc, h1, one_mul]

theorem le_of_subalgebra_lem_7 (B : Subalgebra F K) (W W' : ValuationSubring K)
    (h' : ∀ b : B, b.1 ∈ W') (happ : ∀ f ∈ W, ∃ s ∈ B, W.valuation s = 1 ∧ s * f ∈ B)
    (aux_sym_5181 : ∀ b : B, W.valuation b.1 < 1 ↔ W'.valuation b.1 < 1) : W ≤ W' := by
  intro f hf
  obtain ⟨s, hsB, hs1, aux_sym_9274⟩ := happ f hf
  have hs' : W'.valuation s = 1 := by
    refine le_antisymm ((W'.valuation_le_one_iff _).2 (h' ⟨s, hsB⟩)) (not_lt.1 fun hlt => ?_)
    have := (aux_sym_5181 ⟨s, hsB⟩).2 hlt
    change W.valuation s < 1 at this
    rw [hs1] at this
    exact lt_irrefl _ this
  rw [← W'.valuation_le_one_iff]
  have := (W'.valuation_le_one_iff _).2 (h' ⟨s * f, aux_sym_9274⟩)
  change W'.valuation (s * f) ≤ 1 at this
  rwa [map_mul, hs', one_mul] at this

theorem aux_decl_323 (B : Subalgebra F K) (hB : SubalgebraStruct2 B) {ι : Type} [Fintype ι]
    (W : ι → ValuationSubring K) (hinj : Function.Injective W) (htop : ∀ i, W i ≠ ⊤)
    (h : ∀ i (b : B), b.1 ∈ W i)
    (happ : ∀ i, ∀ f ∈ W i, ∃ s ∈ B, (W i).valuation s = 1 ∧ s * f ∈ B) :
    ∃ (I : Ideal B) (p : ι → Ideal B) (_ : ∀ i, (p i).IsMaximal),
      (∀ b, b ∈ I ↔ ∀ i, (W i).valuation b.1 < 1) ∧ I ≠ ⊥ ∧ I.IsRadical ∧
      finrank F (B ⧸ I) = ∑ i, finrank F (B ⧸ p i) ∧
      ∀ i, ∃ ρ : W i →+* B ⧸ p i, Function.Surjective ρ ∧
        ∀ (b : B) (w : W i), w.1 = b.1 → ρ w = Ideal.Quotient.mk (p i) b := by
  have := hB.fld_1644
  have := hB.finiteType
  let q : ∀ i, B →+* ResidueField (W i) := fun i => (residue (W i)).comp (aux_sym_362 B (W i) (h i))
  have hq := fun i => aux_sym_195 B hB (W i) (htop i) (h i) (happ i)
  let p : ι → Ideal B := fun i => RingHom.ker (q i)
  have hmax : ∀ i, (p i).IsMaximal := fun i => (hq i).2.1
  have aux_sym_8036 : ∀ i, p i ≠ ⊥ := fun i => (hq i).2.2.1
  have hmem : ∀ i b, b ∈ p i ↔ (W i).valuation b.1 < 1 := fun i => (hq i).2.2.2
  have hcop : Pairwise (Function.onFun IsCoprime p) := by
    intro i i' hii
    rw [Function.onFun, Ideal.isCoprime_iff_sup_eq]
    refine (hmax i).coprime_of_ne (hmax i') fun hp => hii (hinj (le_antisymm ?_ ?_))
    · exact le_of_subalgebra_lem_7 B _ _ (h i') (happ i) fun b => by rw [← hmem, ← hmem, hp]
    · exact le_of_subalgebra_lem_7 B _ _ (h i) (happ i') fun b => by rw [← hmem, ← hmem, hp]
  refine ⟨⨅ i, p i, p, hmax, ?_, ?_, ?_, ?_, ?_⟩
  · intro b
    simp only [Ideal.mem_iInf, hmem]
  · choose a ha ha0 using fun i => Submodule.exists_mem_ne_zero_of_ne_bot (aux_sym_8036 i)
    intro hbot
    have hc : ∏ i, a i ∈ ⨅ i, p i := by
      rw [Ideal.mem_iInf]
      intro i
      obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem a (Finset.mem_univ i)
      rw [hd]
      exact Ideal.mul_mem_right _ _ (ha i)
    rw [hbot, Ideal.mem_bot] at hc
    exact Finset.prod_ne_zero_iff.2 (fun i _ => ha0 i) hc
  · exact Ideal.isRadical_iInf _ fun i => (hmax i).isPrime.isRadical
  · have e : (B ⧸ ⨅ i, p i) ≃ₐ[F] ∀ i, B ⧸ p i :=
      AlgEquiv.ofRingEquiv (f := Ideal.quotientInfRingEquivPiQuotient p hcop) fun r => by
        rw [← Ideal.Quotient.mk_algebraMap]
        funext i
        exact (Ideal.quotientInfToPiQuotient_mk' p _ i).trans
          (Ideal.Quotient.mk_algebraMap F (p i) r)
    have : ∀ i, Module.Finite F (B ⧸ p i) := fun i => by
      have := hmax i
      let := Ideal.Quotient.field (p i)
      have : Algebra.FiniteType F (B ⧸ p i) :=
        Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ F (p i))
          (Ideal.Quotient.mkₐ_surjective F (p i))
      exact finite_of_finite_type_of_isJacobsonRing F (B ⧸ p i)
    have : ∀ i, Module.Free F (B ⧸ p i) := fun i => Module.Free.of_divisionRing F _
    rw [e.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
  · intro i
    let e := RingHom.quotientKerEquivOfSurjective (hq i).1
    refine ⟨e.symm.toRingHom.comp (residue (W i)), e.symm.surjective.comp residue_surjective, ?_⟩
    intro b w hw
    have hw' : residue (W i) w = q i b := by
      show residue (W i) w = residue (W i) (aux_sym_362 B (W i) (h i) b)
      congr 1
      exact Subtype.ext hw
    show e.symm (residue (W i) w) = _
    rw [hw']
    exact RingHom.quotientKerEquivOfSurjective_symm_apply (hq i).1 b

end AuxNs1538

theorem AuxNs1538 : auxDef_3445 := by
  intro b h_step_49945 hV F _ _ P j hj
  obtain ⟨h_step_36822, -, hG, -⟩ := b.words' F P.C
  have h_step_28077 : auxDef_145 F P.C.field := h_step_36822.1
  obtain ⟨φ, h_step_11916, h_step_15326⟩ := b.aux_sym_4383 F P.C.field P.C.aux_sym_2928 j hG hj.1
  obtain ⟨h_step_45455, -, h_step_13224⟩ := h_step_49945 F P.C.field P.C.aux_sym_2928 j hG hj.1 φ (-(j φ).order).toNat h_step_11916
    (by omega) (by omega)
  have hB : SubalgebraStruct2 (aux_sym_354 F φ) := (b.aux_sym_2939 F P.C.field h_step_28077 φ h_step_45455).1.1
  have aux_sym_4595 : Algebra.Smooth F (aux_sym_354 F φ) := (b.aux_sym_10598 F P.C.field h_step_28077 _ hB).1
  obtain ⟨hreg, h_step_25479⟩ := b.aux_sym_2113 F P.C.field P.C.aux_sym_2928 j hG hj.1
  have aux_sym_5060 : (aux_sym_354 F φ).map j = regularOff_2 j := by
    ext y
    rw [Subalgebra.mem_map, hreg]
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨f, (h_step_13224 f).1 hf, rfl⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨f, (h_step_13224 f).2 hf, rfl⟩
  have h_step_14177 : Function.Injective j := j.toRingHom.injective
  let eB : aux_sym_354 F φ ≃ₐ[F] regularOff_2 j :=
    ((aux_sym_354 F φ).equivMapOfInjective j h_step_14177).trans (Subalgebra.equivOfEq _ _ aux_sym_5060)
  have heB : ∀ c, ((eB c : regularOff_2 j) : _) = j c.1 := fun c => rfl
  obtain ⟨⟨h_step_26621, aux_sym_3898⟩, -⟩ := b.aux_sym_7455 F P.C.field P.C.aux_sym_2928 j hG hj.1
  refine ⟨⟨Algebra.Smooth.of_equiv eB, h_step_26621, aux_sym_3898⟩, ?_⟩
  obtain ⟨-, eL, h_step_47537⟩ := b.aux_sym_9771 F P.C
  let W : P.Δ → ValuationSubring P.C.field := fun y => (eL y.1).1
  have hW : ∀ y : P.Δ, (W y).toSubring = aux_sym_5398 y.1 := fun y => (h_step_47537 y.1).1
  have h_step_56021 : Function.Injective W := fun y y' h_step_17688 =>
    Subtype.ext (eL.injective (Subtype.ext h_step_17688))
  have h_step_40230 : ∀ y : P.Δ, W y ≠ ⊤ := fun y =>
    ((hV F P.C y.1 (W y) (hW y)).2.1).1 (P.closed y.1 y.2)
  have hsub : ∀ (y : P.Δ) (c : aux_sym_354 F φ), c.1 ∈ W y := by
    intro y c
    refine (h_step_13224 c.1).1 c.2 (W y) (eL y.1).2 ?_
    by_contra aux_sym_8036
    simp only [not_exists, not_and, not_lt] at aux_sym_8036
    have hx : W y = (eL P.x.aux_decl_415).1 := by
      apply ValuationSubring.toSubring_injective
      rw [(h_step_47537 P.x.aux_decl_415).1]
      ext z
      change z ∈ W y ↔ z ∈ aux_sym_5398 P.x.aux_decl_415
      rw [← hj.2 z]
      exact ⟨aux_sym_8036 z, h_step_25479 (W y) (eL y.1).2 aux_sym_8036 z⟩
    have hyx : y.1 = P.x.aux_decl_415 := eL.injective (Subtype.ext hx)
    exact P.off (hyx ▸ y.2)
  have happ : ∀ (y : P.Δ), ∀ f ∈ W y,
      ∃ s ∈ aux_sym_354 F φ, (W y).valuation s = 1 ∧ s * f ∈ aux_sym_354 F φ := by
    intro y
    have hO := b.aux_sym_4512 P.C.field (aux_sym_354 F φ).toSubring hB.fld_1644 hB.fraction
    exact (hO.2.2 (W y) fun f hf => hsub y ⟨f, hf⟩).1
  obtain ⟨I₀, p, h_step_15199, hI₀, aux_sym_8036, h_step_3470, hfin, hρ⟩ :=
    AuxNs1538.aux_decl_323 (aux_sym_354 F φ) hB W h_step_56021 h_step_40230 hsub happ
  let I : Ideal (regularOff_2 j) := Ideal.comap (eB.symm : regularOff_2 j →+* aux_sym_354 F φ) I₀
  have h_step_20378 : ∀ a, a ∈ I ↔ eB.symm a ∈ I₀ := fun a => Ideal.mem_comap
  have h_step_21403 : I = Ideal.map (eB : aux_sym_354 F φ →+* regularOff_2 j) I₀ := by
    refine le_antisymm (fun a ha => ?_) (Ideal.map_le_iff_le_comap.2 fun c hc => ?_)
    · have := Ideal.mem_map_of_mem (eB : aux_sym_354 F φ →+* regularOff_2 j) ((h_step_20378 a).1 ha)
      simpa using this
    · rw [Ideal.mem_comap, h_step_20378]
      simpa using hc
  refine ⟨I, ?_, ?_, ?_, ?_⟩
  · intro f a aux_sym_8343
    have hpre : (eB.symm a).1 = f := h_step_14177 (by rw [← heB, AlgEquiv.apply_symm_apply, aux_sym_8343])
    rw [h_step_20378, hI₀, hpre]
    constructor
    · intro H y hy
      exact ((hV F P.C y _ (hW ⟨y, hy⟩)).1 f).2 (H ⟨y, hy⟩)
    · intro H y
      exact ((hV F P.C y.1 _ (hW y)).1 f).1 (H y.1 y.2)
  · intro hbot
    apply aux_sym_8036
    rw [eq_bot_iff]
    intro c hc
    have h_step_51065 : eB c ∈ I := by
      rw [h_step_20378, AlgEquiv.symm_apply_apply]
      exact hc
    rw [hbot, Ideal.mem_bot] at h_step_51065
    rw [Ideal.mem_bot]
    exact eB.injective (h_step_51065.trans (map_zero eB).symm)
  · exact h_step_3470.comap _
  · rw [LinearEquiv.finrank_eq (Ideal.quotientEquivAlg I₀ I eB h_step_21403).symm.toLinearEquiv, hfin,
      Pair.aux_sym_327, ← Finset.sum_coe_sort P.Δ]
    refine Finset.sum_congr rfl fun y _ => ?_
    obtain ⟨ρ, h_step_38953, h_step_46986⟩ := hρ y
    have := h_step_15199 y
    let := Ideal.Quotient.field (p y)
    refine ((hV F P.C y.1 (W y) (hW y)).2.2 (aux_sym_354 F φ ⧸ p y) ρ h_step_38953 fun a w hw => ?_).symm
    rw [h_step_46986 (algebraMap F (aux_sym_354 F φ) a) w hw, Ideal.Quotient.mk_algebraMap]

end aux_sym_5167.AuxNs2369
