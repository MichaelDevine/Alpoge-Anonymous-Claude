import Proofs.Valuation.ValuationPolyFinrankIff
import Proofs.IntermediateField.IntermediateFieldPolyTrace9

namespace aux_sym_5167.AuxNs99.AuxNs4107
open IsLocalRing Polynomial Module IntermediateField
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L}

theorem aux_nonempty_lem_75 (hz : finsetDef_181) (W : ValuationSubring K) (hf : Transcendental K f) : (aux_decl_481 W f).Nonempty := by
  let φ : W[X] →+* L := (aeval (R := K) f).toRingHom.comp (mapRingHom W.subtype)
  have inj : Function.Injective φ :=
    (transcendental_iff_injective.1 hf).comp (map_injective W.subtype Subtype.val_injective)
  let e : W[X] ≃+* φ.range := .ofBijective φ.rangeRestrict
    ⟨fun a b h => inj (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩
  let Ω := AlgebraicClosure (FractionRing (ResidueField W)[X])
  let ψ : W[X] →+* Ω := ((algebraMap (FractionRing (ResidueField W)[X]) Ω).comp
    (algebraMap (ResidueField W)[X] (FractionRing (ResidueField W)[X]))).comp (mapRingHom (residue W))
  have hψ : ∀ p, ψ p = 0 ↔ p.map (residue W) = 0 := fun p => by
    simp only [ψ, RingHom.comp_apply, map_eq_zero, coe_mapRingHom, IsFractionRing.to_map_eq_zero_iff]
  obtain ⟨V, h, ψ', h1, h2⟩ := (hz L).1 φ.range Ω (ψ.comp e.symm.toRingHom)
  have mem : ∀ p, φ p ∈ V := fun p => h ⟨p, rfl⟩
  have key : ∀ p, V.valuation (φ p) < 1 ↔ p.map (residue W) = 0 := fun p => by
    rw [← hψ, ← h2 ⟨φ p, mem p⟩]
    have := h1 (e p)
    rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, e.symm_apply_apply] at this
    rw [← this]
    rfl
  have hC : ∀ a : W, φ (C a) = algebraMap K L a := fun a => by simp [φ]
  have hX : φ X = f := by simp [φ]
  have aux_sym_1303 : AuxNs4698 W V := of_alg_hom_lem_225 (fun a ha => hC ⟨a, ha⟩ ▸ mem _) fun a ha => by
    have ha' := (W.valuation_le_one_iff a).1 ha.le
    rw [← hC ⟨a, ha'⟩, key, map_C, (residue_eq_zero_iff _).2 ((W.valuation_lt_one_iff ⟨a, ha'⟩).2 ha), C_0]
  have mv : AuxNs3684 K V f := ⟨hX ▸ mem _, fun a => not_lt.1 fun c => by
    have ha : a ∈ W := (aux_sym_1303 a).1 (by
      have := sub_mem (hX ▸ mem X) ((V.valuation_le_one_iff _).1 c.le)
      rwa [sub_sub_cancel] at this)
    rw [← hC ⟨a, ha⟩, ← hX, ← map_sub, key, Polynomial.map_sub, map_X, map_C] at c
    exact X_sub_C_ne_zero _ c⟩
  exact ⟨⟨V, aux_sym_1303, f, mv⟩, mv⟩

variable (W f) in
def polyAlgHomCoeffDef_3 : Prop := ∀ V ∈ aux_decl_481 W f, (∀ x, ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a)) ∧
  ∀ p : K[X], aeval f p ∈ V.V ↔ ∀ n, p.coeff n ∈ W

theorem aeval_eq_of_poly_coeff_lem_4 (hf : Transcendental K f) (g : polyAlgHomCoeffDef_3 W f) {p : K[X]} (h : ∀ i, p.coeff i ∈ W) {i : ℕ}
    (hi : p.coeff i = 1) {V : AuxNs5 L W} (hV : V ∈ aux_decl_481 W f) : V.V.valuation (aeval f p) = 1 := by
  obtain ⟨a, ha⟩ := (g V hV).1 (aeval f p)
  have p0 : aeval f p ≠ 0 := fun e => by
    rw [transcendental_iff.1 hf p e] at hi
    simp at hi
  have v0 : V.V.valuation (aeval f p) ≠ 0 := by simpa using p0
  refine le_antisymm ((V.V.valuation_le_one_iff _).2 (((g V hV).2 p).2 h)) ?_
  have h1 : aeval f (C a⁻¹ * p) ∈ V.V := by
    rw [← V.V.valuation_le_one_iff, map_mul, aeval_C, map_mul, map_inv₀, map_inv₀, ← ha, inv_mul_cancel₀ v0]
  have h2 := ((g V hV).2 _).1 h1 i
  rw [coeff_C_mul, hi, mul_one, ← V.above, ← V.V.valuation_le_one_iff, map_inv₀, map_inv₀, ← ha] at h2
  exact (inv_le_one₀ (zero_lt_iff.2 v0)).1 h2

theorem aux_lem_4866 (hf : Transcendental K f) (g : polyAlgHomCoeffDef_3 W f) {p : K[X]} (hp : p ≠ 0) :
    ∃ c : K, ∀ V ∈ aux_decl_481 W f, V.V.valuation (aeval f (C c * p)) = 1 := by
  obtain ⟨c, h, i, hi⟩ := aux_lem_10096 W hp
  exact ⟨c, fun V hV => aeval_eq_of_poly_coeff_lem_4 hf g h hi hV⟩

theorem aux_lem_21016 {U : ValuationSubring L} {s x : L} (h : U.valuation s = 1) : s * x ∈ U ↔ x ∈ U := by
  rw [← U.valuation_le_one_iff, ← U.valuation_le_one_iff, map_mul, h, one_mul]

theorem aux_iff_lem_12 (hf : Transcendental K f) (g : polyAlgHomCoeffDef_3 W f) {V V' : AuxNs5 L W} (hV : V ∈ aux_decl_481 W f)
    (hV' : V' ∈ aux_decl_481 W f) {x : L} (hx : x ∈ K⟮f⟯) : x ∈ V.V ↔ x ∈ V'.V := by
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff _ _).1 hx
  obtain rfl | q0 := eq_or_ne q 0
  · simp
  obtain ⟨c, hc⟩ := aux_lem_4866 hf g q0
  have aux_sym_1323 : aeval f q ≠ 0 := fun e => q0 (transcendental_iff.1 hf q e)
  have e : aeval f (C c * q) * (aeval f p / aeval f q) = aeval f (C c * p) := by
    rw [map_mul, map_mul, mul_assoc, mul_div_cancel₀ _ aux_sym_1323]
  rw [← aux_lem_21016 (hc V hV), ← aux_lem_21016 (hc V' hV'), e, (g V hV).2, (g V' hV').2]

theorem aux_lem_26219 (hf : Transcendental K f) (g : polyAlgHomCoeffDef_3 W f) (ne : (aux_decl_481 W f).Nonempty) :
    ∃ R : ValuationSubring K⟮f⟯, ∀ U : ValuationSubring L, AuxNs4698 R U ↔ ∃ V ∈ aux_decl_481 W f, V.V = U := by
  obtain ⟨V, hV⟩ := ne
  have h0 : AuxNs4698 (V.V.comap (algebraMap K⟮f⟯ L)) V.V := fun _ => Iff.rfl
  refine ⟨V.V.comap (algebraMap K⟮f⟯ L), fun U => ⟨fun h => ?_, ?_⟩⟩
  · have aux_sym_1303 : AuxNs4698 W U := fun a => ((h (algebraMap K _ a)).trans (h0 _).symm).trans (V.above a)
    have mv : AuxNs3684 K U f := ⟨(h (AdjoinSimple.gen K f)).2 ((h0 _).1 hV.1), fun a => not_lt.1 fun c =>
      (hV.2 a).not_gt ((alg_hom_lem_212 h0 (AdjoinSimple.gen K f - algebraMap K _ a)).2
        ((alg_hom_lem_212 h (AdjoinSimple.gen K f - algebraMap K _ a)).1 c))⟩
    exact ⟨⟨U, aux_sym_1303, f, mv⟩, mv, rfl⟩
  · rintro ⟨V', hV', rfl⟩ a
    exact aux_iff_lem_12 hf g hV' hV a.2

section
variable {F : Type} [Field F] [Algebra F L] [FiniteDimensional F L] {R : ValuationSubring F} {S : Set (AuxNs5 L W)}
  (hR : ∀ U : ValuationSubring L, AuxNs4698 R U ↔ ∃ V ∈ S, V.V = U)
include hR

theorem aux_lem_4370 : S.Finite :=
  ((aux_lem_22786 (L := L) R).preimage (f := AuxNs5.V) fun _ _ _ _ e => AuxNs5.ext e).subset fun V hV =>
    (hR _).2 ⟨V, hV, rfl⟩

omit [FiniteDimensional F L] in
theorem aux_iff_lem_1516 {x : L} : IsIntegral R x ↔ ∀ V ∈ S, x ∈ V.V :=
  aux_iff_lem_1041.trans ⟨fun h V hV => h _ ((hR _).2 ⟨V, hV, rfl⟩), fun h U hU => by
    obtain ⟨V, hV, rfl⟩ := (hR _).1 hU
    exact h V hV⟩

theorem aux_lem_19153 (y : ∀ V : AuxNs5 L W, V.auxDef_206) : ∃ x, ∀ V ∈ S, x ∈ V.V ∧ V.aux_sym_27 x = y V := by
  have := (aux_lem_4370 hR).to_subtype
  choose z hz hz' using fun V : AuxNs5 L W => V.aux_eq_lem_833 (y V)
  obtain ⟨x, hx, h⟩ := approx (R := R) (fun V : S => V.1.V) (fun _ _ e => Subtype.ext (AuxNs5.ext e))
    (fun V => (hR _).2 ⟨V.1, V.2, rfl⟩) (fun V => z V.1) fun V => hz V.1
  refine ⟨x, fun V hV => ?_⟩
  have hx' := (aux_iff_lem_1516 hR).1 hx V hV
  refine ⟨hx', ?_⟩
  rw [← hz', ← sub_eq_zero, ← V.aux_eq_lem_5028 hx' (hz V), V.aux_lem_5454 (sub_mem hx' (hz V))]
  exact h ⟨V, hV⟩

theorem aux_eq_lem_8017 {V : AuxNs5 L W} (hV : V ∈ S) {x : L} (hx : x ∈ V.V) :
    ∃ s, V.V.valuation s = 1 ∧ (∀ V ∈ S, s ∈ V.V) ∧ ∀ V ∈ S, s * x ∈ V.V := by
  obtain ⟨s, h1, h2, h3⟩ := aux_lem_31946 ((hR _).2 ⟨V, hV, rfl⟩) hx
  exact ⟨s, h1, (aux_iff_lem_1516 hR).1 h2, (aux_iff_lem_1516 hR).1 h3⟩

end

theorem aeval_mem_of_poly_coeff_lem_2 {p : K[X]} (h : ∀ n, p.coeff n ∈ W) : aeval f p ∈ aux_sym_2147 W.toSubring f := by
  have : aeval f p ∈ gen W.toSubring {f} := aeval_mem_of_poly_subring_lem_2 (R := W.toSubring) h
  exact iff_of_subring_lem_4.2 (isIntegral_algebraMap (x := (⟨_, this⟩ : gen W.toSubring {f})))

theorem eq_of_poly_aeval_lem_7 (g : polyAlgHomCoeffDef_3 W f) (h : ∀ x, (∀ V ∈ aux_decl_481 W f, x ∈ V.V) → ∃ p : K[X],
    (∀ V ∈ aux_decl_481 W f, V.V.valuation (aeval f p) = 1) ∧ aeval f p * x ∈ aux_sym_2147 W.toSubring f) {V : AuxNs5 L W}
    (hV : V ∈ aux_decl_481 W f) {x s : L} (h1 : V.V.valuation s = 1) (h2 : ∀ V ∈ aux_decl_481 W f, s ∈ V.V)
    (h3 : ∀ V ∈ aux_decl_481 W f, s * x ∈ V.V) :
    ∃ s ∈ aux_sym_2147 W.toSubring f, V.V.valuation s = 1 ∧ s * x ∈ aux_sym_2147 W.toSubring f := by
  obtain ⟨p, hp, hp'⟩ := h _ h2
  obtain ⟨q, hq, hq'⟩ := h _ h3
  have m : ∀ r : K[X], V.V.valuation (aeval f r) = 1 → aeval f r ∈ aux_sym_2147 W.toSubring f := fun r hr =>
    aeval_mem_of_poly_coeff_lem_2 (((g V hV).2 r).1 ((V.V.valuation_le_one_iff _).1 hr.le))
  refine ⟨aeval f q * (aeval f p * s), mul_mem (m q (hq V hV)) hp', ?_, ?_⟩
  · rw [map_mul, map_mul, hp V hV, hq V hV, h1, one_mul, one_mul]
  · rw [show aeval f q * (aeval f p * s) * x = aeval f p * (aeval f q * (s * x)) by ring]
    exact mul_mem (m p (hp V hV)) hq'

end aux_sym_5167.AuxNs99.AuxNs4107
