import Proofs.General.AuxDefs10
import Proofs.Galois.GaloisIntermediateFieldNumberFieldMem3
import Proofs.IntermediateField.IntermediateFieldMvpolyIdealNonempty
import Proofs.IntermediateField.IntermediateFieldMod7
import Proofs.MvPolynomial.MvpolyIdealAlgHom2
set_option autoImplicit false
noncomputable section
namespace aux_sym_7646.D
open MvPolynomial IntermediateField Set Matrix aux_sym_4033 aux_sym_7646.B aux_sym_7646.B.aux_sym_9099 BirationalCaseInternal
namespace AuxNs81
variable {K Ω R : Type} [Field K] [Field Ω] [Field R] [Algebra K Ω] [Algebra Ω R] {N n d : ℕ}
theorem aux_decl_19 (h : Algebra.trdeg Ω R = n) : ∃ w : Fin n → R, IsTranscendenceBasis Ω w := by
  obtain ⟨s, b⟩ := exists_isTranscendenceBasis Ω R
  obtain ⟨e⟩ : Nonempty (Fin n ≃ s) := Cardinal.eq.1 ((Cardinal.mk_fin n).trans (b.cardinalMk_eq_trdeg.trans h).symm)
  exact ⟨_, (isTranscendenceBasis_equiv e).2 b⟩
theorem aux_sym_8427 (aux_sym_9404 : matrixIdealRingHomDef_3) (aux_sym_9701 : matrixIdealRingHomDef_2) (lw : W.AuxNs263) {T : Finset K} {I : Ideal (aux_sym_123 N K)} (aux_sym_1573 : AuxNs6701.AuxNs168 n d T I) {O : ValuationSubring K} (hT : ∀ t ∈ T, t ∈ O)
    {x : Fin N → R} (f : auxDef_3164 (I.map (MvPolynomial.map (algebraMap K Ω))) x)
    {α : R ≃+* R} (h : ∀ c, α (algebraMap Ω R (algebraMap K Ω c)) = algebraMap Ω R (algebraMap K Ω c)) (k : ∀ i j, α (x i / x j) = x i / x j) :
    ∃ (J : Ideal (aux_sym_123 N K)) (z : Fin N → R) (l : Fin N), AuxNs6188 n d 0 0 J ∧ SmoothCaseInternal.aux_decl_873 n (J.comap (MvPolynomial.map O.subtype)) ∧
      (∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R), auxDef_3164 J x → GT.auxDef_13048 K R) ∧ z l = 1 ∧ (∀ i, α (z i) = z i) ∧ adjoin Ω (range z) = ⊤ ∧
        ∀ f m, f.IsHomogeneous m → (f ∈ J.map (MvPolynomial.map (algebraMap K Ω)) ↔ aeval z f = 0) := by
  obtain ⟨g, aux_sym_10448⟩ := aux_sym_1573.2.2.2 O hT
  have m := (aux_sym_9701 N n 0 0 K I g).2 d ⟨aux_sym_1573.2.1, aux_sym_1573.1.integral, 0, fun _ _ => 1, fun _ _ => by simpa using isHomogeneous_one _ _, fun k _ φ x a b =>
    (aux_sym_1573.1.smooth k φ x a b).imp fun w c => ⟨1, c.1, c.2, one_ne_zero, by simp⟩⟩
  rw [← (aux_sym_9404 N K I g).1, ← mul_inv_cancel g, ← (aux_sym_9404 N K I g).2.2.1, (aux_sym_9404 N K _ g⁻¹).2.2.2.2.2.1] at f
  replace f := aux_sym_192 aux_sym_9404 f
  replace k := aux_sym_138 (RingHom.eqLocusField (α : R →+* R) (RingHom.id R)) (M := (GeneralLinearGroup.map (algebraMap K Ω) g⁻¹).val.map (algebraMap Ω R)) (fun i j => h _) k
  generalize _ *ᵥ x = y at f k
  have l : Fin N := ⟨0, (Nat.succ_pos n).trans_le (((lw N n K I).2 aux_sym_1573.1).2.2 inferInstance)⟩
  have aux_sym_3129 : y l ≠ 0 := fun z => by
    obtain ⟨P, -, a, b⟩ := m.integral Ω (algebraMap K Ω)
    exact X_ne_zero l (b _ ((a _).2 fun _ => ⟨0, Ideal.mul_mem_left _ _ ((f.1 _ 1 (isHomogeneous_X _ l)).2 ((aeval_X _ _).trans z))⟩) (isHomogeneous_X _ l))
  have e : ∀ i, ((y l)⁻¹ • y) i = y i / y l := fun i => (div_eq_inv_mul _ _).symm
  refine ⟨_, (y l)⁻¹ • y, l, m, aux_sym_10448, fun R _ _ x f => aux_sym_1573.2.2.1 R _ (aux_sym_192 aux_sym_9404 f), inv_mul_cancel₀ aux_sym_3129, fun i => e i ▸ k i l, top_unique (f.2.ge.trans (adjoin_le_iff.2 ?_)),
    fun p r hp => (f.1 p r hp).trans (by rw [aux_sym_8725.aux_sym_5205 hp, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero aux_sym_3129))])⟩
  rintro _ ⟨i, j, rfl⟩
  rw [← div_div_div_cancel_right₀ aux_sym_3129]
  exact div_mem (subset_adjoin Ω _ ⟨i, e i⟩) (subset_adjoin Ω _ ⟨j, e j⟩)
theorem aux_sym_3533 {O : ValuationSubring Ω} {J : Ideal (aux_sym_123 N O)} {y : Fin N → R} {V : ValuationSubring R} (g : idealAlgHomComapDef J y V) {l : Fin N} (one : y l = 1)
    {σ : Ω → Ω} (i : auxDef_11916 O σ) {α : R ≃+* R} (hy : ∀ i, α (y i) = y i) (h : ∀ c, α (algebraMap Ω R c) = algebraMap Ω R (σ c)) :
    (∀ w, ∃ c, V.valuation w = V.valuation (algebraMap Ω R c)) ∧ ∀ w ∈ V, V.valuation (α w - w) < 1 := by
  obtain ⟨e, a, b⟩ := g
  have m : ∀ c, algebraMap Ω R c ∈ V ↔ c ∈ O := fun c => by rw [← e]; rfl
  replace a := fun f r hf => a f r l hf
  simp only [one, one_pow, div_one] at a
  have u : ∀ (f : aux_sym_123 N O) r, f.IsHomogeneous r → f ∉ aux_sym_2069 J → V.valuation (aeval y (MvPolynomial.map O.subtype f)) = 1 := fun f r p q =>
    ((V.valuation_le_one_iff _).2 (a f r p).1).eq_of_not_lt fun s => q ((a f r p).2.1 s)
  refine ⟨fun w => ?_, aux_sym_10690 hy (fun c hc => ?_) a fun w hw => ?_⟩
  · obtain ⟨c, f, g, r, p, q, p', q', rfl⟩ := b w
    exact ⟨c, by rw [map_mul, map_div₀, u f r p p', u g r q q', div_one, mul_one]⟩
  · have s := i c hc
    rw [h, ← map_sub]
    refine ((V.valuation_le_one_iff _).2 ((m _).2 ((O.valuation_le_one_iff _).1 s.le))).lt_of_ne fun z => s.ne ?_
    obtain ⟨z0, aux_sym_7014, aux_sym_619⟩ := (aux_sym_303 V).1 z
    rw [← map_inv₀] at aux_sym_619
    exact (aux_sym_303 O).2 ⟨fun t => z0 (by rw [t, map_zero]), (m _).1 aux_sym_7014, (m _).1 aux_sym_619⟩
  obtain ⟨c, f, g, r, p, q, p', q', rfl⟩ := b w
  rw [← V.valuation_le_one_iff, map_mul, map_div₀, u f r p p', u g r q q', div_one, mul_one, V.valuation_le_one_iff, m] at hw
  refine ⟨C ⟨c, hw⟩ * f, g, r, p.C_mul _, q, q', ?_⟩
  rw [map_mul, map_mul, map_C, aeval_C, mul_div_assoc]
  rfl
end AuxNs81
open AuxNs81 in
theorem aux_lem_13863 : AuxStruct94 → auxDef_5131 → derivationDef_112 → derivationAlgHomComapDef → algHomDef_94 → idealRingHomAlgHomDef := by
  intro o ga aux_sym_741 aux_sym_692 tt N n d K Ω R _ _ _ _ _ _ _ _ T I I' x x' O σ α β aux_sym_1573 aux_sym_8178 f f' hT u i h k
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  obtain ⟨J, z, l, m, aux_sym_10448, h_step_3795, one, fx, t, hz⟩ := aux_sym_8427 o.move o.fld_939 o.aux_sym_8186 aux_sym_1573 (O := O.comap (algebraMap K Ω)) hT f (α := α)
    (fun c => (h _).1.trans (congrArg _ (σ.commutes c))) fun a b => (k a b).1
  obtain ⟨J', z', l', m', aux_sym_8008, -, one', fx', t', hz'⟩ := aux_sym_8427 o.move o.fld_939 o.aux_sym_8186 aux_sym_8178 (O := O.comap (algebraMap K Ω)) hT f' (α := β)
    (fun c => (h _).2.trans (congrArg _ (σ.commutes c))) fun a b => (k a b).2
  obtain ⟨a1, a2, a3⟩ := aux_decl_44 (L := Ω) (Ω := Ω) (j := RingHom.id R) o.sat o.field o.closure o.aux_sym_8186 (fun _ => rfl) O m aux_sym_10448 one t hz
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := aux_decl_44 (L := Ω) (Ω := Ω) (j := RingHom.id R) o.sat o.field o.closure o.aux_sym_8186 (fun _ => rfl) O m' aux_sym_8008 one' t' hz'
  rw [show O.comap (algebraMap Ω Ω) = O from ValuationSubring.ext _ _ fun _ => Iff.rfl] at a2 aux_sym_6691
  obtain ⟨aux_sym_7125, h_step_20446⟩ := aux_sym_9099.aux_decl_425 o.gen o.field (aux_lem_12111 o.toAuxStruct3 o.toAuxStruct32 o.fld_2260) (aux_lem_16985 o.toAuxStruct3 o.toAuxStruct32) o.fld_2073 m h_step_3795
    (Function.ne_iff.2 ⟨l, one.trans_ne one_ne_zero⟩) a3
  obtain ⟨w, hw⟩ := aux_decl_19 aux_sym_7125
  obtain ⟨D, hD⟩ := (o.aux_sym_7649 Ω R (aux_sym_8725.aux_lem_433 a3.2) (Fin n) w hw).1.exists
  obtain ⟨V, g⟩ := ga N n d 0 0 Ω O _ a1 a2 R z a3
  obtain ⟨V', g'⟩ := ga N n d 0 0 Ω O _ aux_sym_8407 aux_sym_6691 R z' aux_sym_5404
  obtain ⟨v, iA⟩ := aux_sym_3533 g one i fx fun c => (h c).1
  obtain ⟨v', aux_sym_6562⟩ := aux_sym_3533 g' one' i fx' fun c => (h c).2
  obtain rfl : V = V' := aux_sym_692 n Ω R O (fun b => cond b V V') w D hD h_step_20446 fun b => by
    cases b
    exacts [⟨g'.1, aux_sym_741 N n d 0 0 Ω O _ aux_sym_8407 aux_sym_6691 R z' V' w D aux_sym_5404 g' hD, v'⟩, ⟨g.1, aux_sym_741 N n d 0 0 Ω O _ a1 a2 R z V w D a3 g hD, v⟩]
  obtain ⟨u0, -, aux_sym_8753⟩ := (aux_sym_303 O).1 u
  have e := tt Ω R V (AlgEquiv.ofRingEquiv (f := β.trans α.symm) fun c => α.symm_apply_eq.2 ((h c).2.trans (h c).1.symm)) _ v (aux_sym_10745 iA aux_sym_6562) pow_card_eq_one' (by
    rw [← map_natCast (algebraMap Ω R)]
    refine (aux_sym_303 V).2 ⟨(map_ne_zero _).2 u0, by rw [map_natCast]; exact natCast_mem _ _, ?_⟩
    rw [← map_inv₀]
    exact g.1.ge aux_sym_8753)
  exact RingEquiv.ext fun a => (α.symm_apply_eq.1 (AlgEquiv.congr_fun e a)).symm
end aux_sym_7646.D
