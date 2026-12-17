import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace75
import Proofs.Scheme.SchemeIntermediateFieldFinrankIff
import Proofs.IntermediateField.IntermediateFieldValuationDerivationEq30

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs4949
open aux_sym_6463.V Module IntermediateField CategoryTheory AlgebraicGeometry WithZero
open AuxNs2369 AuxNs2369.AuxNs409 AuxNs2369.aux_sym_126 aux_sym_5586 AuxNs2691

namespace IntermediateFieldNumberFieldNs35

section
variable {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [aux_sym_6047 K L]

theorem aux_sym_1586 (d : Derivation K L L) (P : aux_sym_360 K L) (v : L) : P.1 (d v / v) ≤ P.1 (d P.u / P.u) := by
  by_cases v0 : v = 0
  · simp [v0]
  obtain ⟨u1, -, u0⟩ := P.exp_ne_zero_lem_2
  obtain ⟨w, n, hw, rfl⟩ : ∃ (w : L) (n : ℤ), P.1 w = 1 ∧ v = w * P.u ^ n := by
    refine ⟨v / P.u ^ P.aux_sym_61 v, P.aux_sym_61 v, ?_, (div_mul_cancel₀ _ (zpow_ne_zero _ u0)).symm⟩
    rw [map_div₀, map_zpow₀, u1, P.aux_eq_lem_12141 v0, ← exp_zsmul]
    simp
  have aux_sym_6643 : w ≠ 0 := left_ne_zero_of_mul v0
  have e : d (w * P.u ^ n) / (w * P.u ^ n) = algebraMap K L n * (d P.u / P.u) + d w / w := by
    rw [d.leibniz, d.leibniz_zpow, zpow_sub_one₀ u0]
    simp only [smul_eq_mul, zsmul_eq_mul, map_intCast]
    field_simp
  rw [e]
  refine P.1.map_add_le ?_ ?_
  · rw [map_mul]
    exact mul_le_of_le_one_left' (alg_hom_le_lem_19 P _)
  · rw [map_div₀, hw, div_one, map_div₀, le_div_iff₀ ((P.1.pos_iff).2 u0)]
    exact (mul_le_of_le_one_right' (aux_lt_lem_1171 P).le).trans (aux_sym_10098 d P hw.le)

theorem aux_decl_373 {d : Derivation K L L} (hd : d ≠ 0) (P : aux_sym_360 K L) {κ a : L} (aux_sym_5270 : κ / a ≠ 0)
    (m : a ∈ P.1.valuationSubring)
    (h₁ : ∀ f ∈ P.1.valuationSubring, P.1.valuationSubring.valuation (d f) ≤ P.1.valuationSubring.valuation κ)
    (h₂ : ∃ f ∈ P.1.valuationSubring, P.1.valuationSubring.valuation (d f) = P.1.valuationSubring.valuation κ) :
    (∀ v, P.1 v ≤ 1 → P.1 (d v) ≤ P.1 (κ / a)) ∧ (P.1 a < 1 → ∀ v, P.1 (d v / v) ≤ P.1 (κ / a)) ∧
      (¬ P.1 a < 1 → ∀ τ, P.aux_sym_61 τ = 1 → P.1 (d τ) = P.1 (κ / a)) := by
  have q := P.1.isEquiv_valuation_valuationSubring
  obtain ⟨f, hf, e⟩ := h₂
  have aux_sym_6527 : P.1 κ = P.1 (d P.u) :=
    le_antisymm (((q _ _).2 e.ge).trans (aux_sym_10098 d P hf)) ((q _ _).2 (h₁ _ (aux_lt_lem_1171 P).le))
  have pa : 0 < P.1 a := (P.1.pos_iff).2 (div_ne_zero_iff.1 aux_sym_5270).2
  have m' : P.1 a ≤ 1 := m
  rw [map_div₀, aux_sym_6527]
  refine ⟨fun v aux_sym_6589 => ?_, fun c v => (aux_sym_1586 d P v).trans ?_, fun c τ hτ => ?_⟩
  · rw [le_div_iff₀ pa]
    exact (mul_le_of_le_one_right' m').trans (aux_sym_10098 d P aux_sym_6589)
  · rw [map_div₀]
    refine div_le_div_of_nonneg_left zero_le pa ?_
    rw [P.exp_ne_zero_lem_2.1, P.aux_eq_lem_12141 (div_ne_zero_iff.1 aux_sym_5270).2, exp_le_exp, neg_le_neg_iff]
    exact (P.aux_lem_281 (div_ne_zero_iff.1 aux_sym_5270).2).2 c
  · rw [m'.antisymm (not_lt.1 c), div_one, (ne_zero_of_derivation_lem_38 hd P hτ).2]

end

theorem split {F E : Type} (K : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [Field K]
    [IsAlgClosed K] [Algebra F K] [Algebra.IsAlgebraic F K] {P : Pair F} {m : ℕ} (σ : P.AuxStruct11 E m) :
    Nonempty (P.AuxStruct11 K m) := by
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  let ψ : E →ₐ[F] K := IsAlgClosed.lift
  let : Algebra E K := ψ.toRingHom.toAlgebra
  have : IsScalarTower F E K := .of_algebraMap_eq fun a => (ψ.commutes a).symm
  have : Algebra.IsAlgebraic E K := .tower_top (K := F) E
  obtain ⟨C, p, -, e, hp, -, -, -, he, -⟩ := aux_lem_1217 (E' := K) σ.C
  exact ⟨schemeDef_224 σ e hp he⟩

end IntermediateFieldNumberFieldNs35
open IntermediateFieldNumberFieldNs35

theorem aux_lem_9410 (h : AuxStruct272) : AuxNs4949.AuxNs1802 := by
  intro Φ m F K _ _ _ _ _ _ P w hw
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨hm, ⟨τ⟩⟩ : m = P.aux_sym_327 ∧ Nonempty (P.AuxStruct11 K m) := by
    obtain ⟨E, _, _, _, σ, -⟩ := hw
    exact ⟨(aux_decl_780 F P E).1 m σ, split K σ⟩
  obtain ⟨C, p, x, y, hp, hx, inj, hy⟩ := τ
  have : aux_sym_6047 K C.field := ⟨(aux_sym_6007.aux_sym_9771 K C).1⟩
  obtain ⟨t, i, hi, aux_sym_5944, E, _, _, σ, a, b, ha, hb, rfl⟩ := h.fld_2076 Φ m F K P w C p x hw hp hx
  obtain ⟨d, hd⟩ := AuxNs3218.derivation_aux_2 C
  have off : x.aux_decl_415 ∉ p ⁻¹' P.Δ := fun e => P.off (hx ▸ e)
  have on : ∀ j, (y j).aux_decl_415 ∈ p ⁻¹' P.Δ := fun j => hy.ge ⟨j, rfl⟩
  obtain ⟨S, hq, hS⟩ := h.fld_2751 Φ K ⟨C, t, i, hi⟩ x d hd (fun e => off (aux_sym_5944 ▸ e))
  obtain ⟨π, πi, hπ⟩ := aux_lem_24376 C
  obtain ⟨ι, h1, h2, h3⟩ := aux_lem_2201.fld_113 F K P.C C p hp
  obtain ⟨r₁, r₂⟩ := h.fld_1810 Φ K ⟨C, t, i, hi⟩ x d S _ _ _ hq (hπ x) ha hb
  have q := fun Q : aux_sym_360 K C.field => Q.1.isEquiv_valuation_valuationSubring
  refine ⟨C.field, inferInstance, inferInstance, inferInstance, ι, π x, fun j => π (y j), d, S, E, inferInstance,
    inferInstance, σ, a, b, ⟨h1, h2, ?_, hm, ⟨?_, πi.comp inj⟩, fun f => ?_, fun f hf j => ?_⟩,
    hq ▸ (AuxNs6699 aux_sym_6007 _ K ⟨C, t, i, hi⟩).1.2.1, ⟨fun Q v aux_sym_6589 => ?_, fun j v => ?_⟩, fun τ hτ => ?_,
    r₁, r₂, rfl⟩
  · rw [aux_sym_9579 h.closure (aux_sym_4681 K C).2.2.1, ((aux_sym_6007.aux_sym_9413 F K P.C).2 C p hp).1]
  · rintro ⟨j, e⟩
    exact off (πi e ▸ on j)
  · rw [← hx, ← (h3 _ f).1, ← hπ]
    exact Iff.rfl
  · exact (q _).lt_one_iff_lt_one.2 (((aux_lem_2201.aux_sym_597 K C _ _ (hπ (y j))).1 _).1 ((h3 _ f).2.2 (hf _ (on j))))
  · obtain ⟨-, e, he⟩ := aux_sym_6007.aux_sym_9771 K C
    obtain ⟨z, hz⟩ := e.surjective ⟨Q.1.valuationSubring, alg_hom_le_lem_19 Q⟩
    obtain ⟨κ, α, m₁, s, h₁, h₂, -⟩ := hS z Q.1.valuationSubring (by rw [← (he z).1, hz])
    exact (h.fld_1007 K _ Φ d S _ _ _ s).2 ((q _ _ _).1 ((aux_decl_373 hd Q s.1 m₁ h₁ h₂).1 v aux_sym_6589))
  · obtain ⟨κ, α, m₁, s, h₁, h₂, -, h₄⟩ := hS _ _ (hπ (y j))
    exact (h.fld_1007 K _ Φ d S _ _ _ s).2 ((q _ _ _).1 ((aux_decl_373 hd _ s.1 m₁ h₁ h₂).2.1
      ((q _).lt_one_iff_lt_one.2 (h₄.2 (aux_sym_5944.ge (on j)))) v))
  · obtain ⟨κ, α, m₁, s, h₁, h₂, -, h₄⟩ := hS _ _ (hπ x)
    have e := (aux_decl_373 hd _ s.1 m₁ h₁ h₂).2.2 (fun c => off (aux_sym_5944.le (h₄.1 ((q _).lt_one_iff_lt_one.1 c)))) τ hτ
    refine ⟨(ne_zero_of_derivation_lem_38 hd _ hτ).1, ?_⟩
    rw [le_antisymm ((q _ _ _).1 e.le) ((q _ _ _).1 e.ge)]
    exact s.2

end aux_sym_5167.AuxNs99.AuxNs4949
