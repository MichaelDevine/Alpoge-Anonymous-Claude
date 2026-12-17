import Proofs.Scheme.SchemeIntermediateFieldKaehler

noncomputable section
namespace aux_sym_5167.AuxNs99.aux_sym_5586
open CategoryTheory AlgebraicGeometry Module IntermediateField KaehlerDifferential
open AuxNs2369 AuxNs2369.AuxNs409 AuxNs2369.aux_sym_126
open AuxNs5503

namespace SchemeIntermediateFieldNs3

theorem aux_sym_5199 {X : Scheme.{0}} [IsIntegral X] {K : Type} [Field K] {C : AuxNs2369 K} (i : C.X ⟶ X) (x : C.AuxStruct13)
    {O : ValuationSubring C.field} (hO : O.toSubring = aux_sym_5398 x.aux_decl_415) {n' : ℕ} {s : Fin n' → X.functionField}
    {a : Fin n' → K} {A A₀ : Fin n' → C.field} (ha : auxDef_197 (x.1 ≫ i) s a) (h₀ : auxDef_197 (schemeDef_143 C.X ≫ i) s A₀)
    (c : C.field) (hc : ∀ j, A₀ j = c * A j) : aux_decl_898 O A a := by
  obtain ⟨a0, u, hu⟩ := ha
  have ex : ∀ j, ∃ α : C.field, algHomDef_4 (schemeDef_143 C.X ≫ i) (u * s j) α ∧ algHomDef_4 x.1 α (a j) := fun j => by
    have e : aux_sym_234 (x.1 ≫ i) = i x.aux_decl_415 := Scheme.Hom.comp_apply _ _ _
    have m : u * s j ∈ aux_sym_5398 (i x.aux_decl_415) := e ▸ aux_sym_208 (q := x.1 ≫ i) (hu j)
    obtain ⟨α, h1, -, -, h2⟩ := (aux_sym_6007.fld_1574 C.X X i).2 x.aux_decl_415 _ m
    exact ⟨α, h1, (h2 K x.1 _ rfl).1 (hu j)⟩
  choose α hα aux_sym_6589 using ex
  obtain ⟨j₀, hj⟩ := Function.ne_iff.1 a0
  have n : α j₀ ≠ 0 := ((aux_iff_lem_6 (aux_sym_6589 j₀)).1 hj).1
  obtain ⟨l, hl⟩ := (aux_sym_6007.fld_1164 X C.field n' _ s).2 A₀ α h₀ ⟨Function.ne_iff.2 ⟨j₀, n⟩, u, hα⟩
  refine ⟨a0, l.1 * c, fun j => ?_⟩
  have e : l.1 * c * A j = α j := by rw [hl, mul_assoc, ← hc, Pi.smul_apply, Units.smul_def, smul_eq_mul]
  rw [e]
  exact ((aux_sym_6007.aux_sym_597 K C _ O hO).1 _).1 (((aux_sym_6007.fld_667 K C).2.2 x _ _).1 (aux_sym_6589 j))

theorem aux_sym_389 {K L : Type} [Field K] [Field L] [Algebra K L] {Φ : AuxStruct308} {d : Derivation K L L} (S : AuxNs421 Φ d) :
    (∃ A₀ c, auxDef_197 S.q Φ.s A₀ ∧ ∀ i, A₀ i = c * S.A i) ∧ ∃ B₀ c, auxDef_197 S.q Φ.r B₀ ∧ ∀ j, B₀ j = c * S.B j := by
  obtain ⟨f, hf, e, he, aux_sym_538⟩ := S.smooth
  obtain ⟨u, hs, hr⟩ := Φ.presentation (aux_sym_234 S.q)
  obtain ⟨α, hα, i₀, hi⟩ := aux_sym_288 hs
  obtain ⟨β, hβ, j₀, hj⟩ := aux_sym_288 hr
  obtain ⟨f', hf'⟩ := ex hf
  obtain ⟨e', aux_sym_7719⟩ := ex aux_sym_538.2.1
  have aux_sym_9835 := ((AuxNs2287 aux_sym_6007 Φ.toAuxStruct323).2.2 _).2.2 S.off
  obtain ⟨g', hg'⟩ := ex aux_sym_9835.2.1
  have e0 := (aux_iff_lem_6 aux_sym_7719).2 aux_sym_538
  have aux_sym_6713 := (aux_iff_lem_6 hg').2 aux_sym_9835
  have key : ∀ i j, S.A i * ((e' * g') ^ Φ.k * β j) = d f' ^ Φ.k * α i * S.B j := fun i j => by
    refine S.cross u f _ f' _ _ i j he hf' (hα i) ?_
    convert mul (pow (mul aux_sym_7719 hg') Φ.k) (hβ j) using 1
    have := aux_sym_9835.1
    simp only [AuxStruct323.aux_decl_95, mul_pow, div_pow]
    field_simp
  obtain ⟨i₁, hi₁⟩ := Function.ne_iff.1 S.fld_1149
  replace hi₁ : S.A i₁ ≠ 0 := hi₁
  have n : d f' ^ Φ.k * α i₁ * S.B j₀ ≠ 0 :=
    key i₁ j₀ ▸ mul_ne_zero hi₁ (mul_ne_zero (pow_ne_zero _ (mul_ne_zero e0 aux_sym_6713)) hj)
  have n1 := left_ne_zero_of_mul (left_ne_zero_of_mul n)
  have aux_sym_6544 := right_ne_zero_of_mul n
  refine ⟨⟨α, (e' * g') ^ Φ.k * β j₀ / (d f' ^ Φ.k * S.B j₀), ⟨Function.ne_iff.2 ⟨i₀, hi⟩, u, hα⟩, fun i => ?_⟩,
    β, d f' ^ Φ.k * α i₁ / (S.A i₁ * (e' * g') ^ Φ.k), ⟨Function.ne_iff.2 ⟨j₀, hj⟩, _, hβ⟩, fun j => ?_⟩
  · rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero n1 aux_sym_6544)]
    linear_combination (key i j₀).symm
  · rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hi₁ (pow_ne_zero _ (mul_ne_zero e0 aux_sym_6713)))]
    linear_combination key i₁ j

end SchemeIntermediateFieldNs3
open SchemeIntermediateFieldNs3

theorem aux_lem_23958 (_h : AuxStruct42) : derivationDef_2 := by
  intro Φ K _ _ φ x d S O a b hq hO ha hb
  obtain ⟨⟨A₀, c, h1, h2⟩, B₀, c', h3, h4⟩ := aux_sym_389 S
  rw [hq] at h1 h3
  exact ⟨aux_sym_5199 φ.i x hO ha h1 c h2, aux_sym_5199 φ.i x hO hb h3 c' h4⟩

end aux_sym_5167.AuxNs99.aux_sym_5586
