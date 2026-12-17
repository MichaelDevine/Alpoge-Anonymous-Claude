import Proofs.Scheme.SchemeIntermediateFieldNumberField34

noncomputable section
namespace aux_sym_5167.AuxNs99.aux_sym_5586
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential IsLocalRing
open AuxNs2369 AuxNs2369.AuxNs409 AuxNs2369.aux_sym_126

namespace AuxNs6399
variable {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] {q : Spec (.of L) ⟶ X} {f g : X.functionField} {a b : L}
  {x y : X} {U : ValuationSubring L}

theorem aux_lem_361 (h : algHomDef_4 q f a) (h' : algHomDef_4 q f b) : a = b := by
  obtain ⟨φ, e, -⟩ := (aux_sym_6007.fld_782 X L q).1
  obtain ⟨_, rfl⟩ := (e _ _).1 h
  obtain ⟨_, rfl⟩ := (e _ _).1 h'
  rfl

theorem ex (h : f ∈ aux_sym_5398 (aux_sym_234 q)) : ∃ a, algHomDef_4 q f a := by
  obtain ⟨s, rfl⟩ := h
  exact ⟨_, s, rfl, rfl⟩

theorem mul (h : algHomDef_4 q f a) (h' : algHomDef_4 q g b) : algHomDef_4 q (f * g) (a * b) := by
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  exact ⟨s * t, map_mul _ _ _, map_mul _ _ _⟩

theorem pow (h : algHomDef_4 q f a) (n : ℕ) : algHomDef_4 q (f ^ n) (a ^ n) := by
  obtain ⟨s, rfl, rfl⟩ := h
  exact ⟨s ^ n, map_pow _ _ _, map_pow _ _ _⟩

theorem aux_sym_62 : algHomDef_4 q 1 1 := ⟨1, map_one _, map_one _⟩

theorem aux_iff_lem_6 (h : algHomDef_4 q f a) : a ≠ 0 ↔ AuxNs5534 (aux_sym_234 q) f := by
  obtain ⟨φ, e, u⟩ := (aux_sym_6007.fld_782 X L q).1
  obtain ⟨_, rfl⟩ := (e _ _).1 h
  exact u _

theorem aux_decl_130 (h : algHomDef_4 q f a) (h0 : a ≠ 0) : algHomDef_4 q f⁻¹ a⁻¹ := by
  have u := (aux_iff_lem_6 h).1 h0
  obtain ⟨b, hb⟩ := ex u.2.2
  have := mul h hb
  rw [mul_inv_cancel₀ u.1] at this
  rwa [← eq_inv_of_mul_eq_one_right (aux_lem_361 this aux_sym_62)]

theorem le (h : x ⤳ y) : aux_sym_5398 y ≤ aux_sym_5398 x := (aux_sym_6007.fld_1671 X).2.1 y x h

theorem aux_sym_9398 (h : x ⤳ y) (u : AuxNs5534 y f) : AuxNs5534 x f := ⟨u.1, le h u.2.1, le h u.2.2⟩

theorem aux_lem_133 (h : AuxNs5534 y f) (h' : AuxNs5534 y g) : AuxNs5534 y (f * g) :=
  ⟨mul_ne_zero h.1 h'.1, mul_mem h.2.1 h'.2.1, by rw [mul_inv]; exact mul_mem h.2.2 h'.2.2⟩

theorem aux_lem_15727 (h : AuxNs5534 y f) : AuxNs5534 y f⁻¹ := ⟨inv_ne_zero h.1, h.2.2, by rw [inv_inv]; exact h.2.1⟩

theorem aux_lem_122 {c : X → X.functionField} (h : auxDef_7880 c) (s : x ⤳ y) : AuxNs5534 x (c y / c x) :=
  (Filter.Eventually.filter_mono s (h y)).self_of_nhds

theorem aux_ne_zero_lem_300 {c : X → X.functionField} (h : auxDef_7880 c) (y : X) : c y ≠ 0 :=
  fun e => (h y).self_of_nhds.1 (by simp [e])

theorem aux_lem_319 (h : a ≠ 0) (m : a ∈ U) (m' : a⁻¹ ∈ U) : U.valuation a = 1 := by
  have := (U.valuation_le_one_iff _).2 m'
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 (by simpa using h))] at this
  exact le_antisymm ((U.valuation_le_one_iff _).2 m) this

theorem aux_lem_40 (h : ∃ z ∈ U, algHomDef_4 q f z) (v : algHomDef_4 q f a) : a ∈ U := by
  obtain ⟨z, m, e⟩ := h
  exact aux_lem_361 e v ▸ m

theorem aux_lem_13841 (n : aux_sym_7087 q U y) (u : AuxNs5534 y f) (v : algHomDef_4 q f a) : U.valuation a = 1 :=
  have h := (aux_iff_lem_6 v).2 (aux_sym_9398 n.1 u)
  aux_lem_319 h (aux_lem_40 (n.2 _ u.2.1) v) (aux_lem_40 (n.2 _ u.2.2) (aux_decl_130 v h))

theorem hom (O : X.Opens) (g : genericPoint X ∈ O) (h : aux_sym_234 q ∈ O) :
    ∃ ρ : Γ(X, O) →+* L, ∀ s, algHomDef_4 q (X.presheaf.germ O _ g s) (ρ s) := by
  obtain ⟨ρ, e⟩ := ((aux_sym_6007.fld_1992 X O L).1 q).1 h
  exact ⟨ρ, fun s => ((aux_sym_6007.fld_782 X L q).2.1 O g s _ h).2 (((e s).1 _).2 rfl)⟩

theorem aux_sym_8186 : auxDef_1580 := AuxNs2287 aux_sym_6007

variable {K : Type} [Field K] [Algebra K L] {Φ : AuxStruct308} {d : Derivation K L L} (S : AuxNs421 Φ d)

theorem aux_decl_415 (h : AuxNs243 U) : ∃ y, aux_sym_7087 S.q U y :=
  aux_sym_6007.fld_2863 Φ.X (Φ.π ≫ Φ.b) L S.q U fun n => by
    have := h ((n : ℚ)⁻¹)
    rwa [Rat.cast_inv_nat] at this

theorem aux_lem_310 : ∃ f ∈ aux_sym_5398 (aux_sym_234 S.q), ∃ e, Φ.AuxNs215 (Φ.aux_decl_95 (aux_sym_234 S.q)) f e ∧ AuxNs5534 (aux_sym_234 S.q) e := by
  obtain ⟨f, m, e, s, u⟩ := S.smooth
  have v := ((aux_sym_8186 Φ.toAuxStruct323).2.2 _).2.2 S.off
  refine ⟨f, m, e * Φ.f (aux_sym_234 S.q), s.trans ?_, aux_lem_133 u v⟩
  rw [AuxStruct323.aux_decl_95, mul_assoc, mul_div_cancel₀ _ v.1]

variable {S} {γ : Φ.X → L} {y : Φ.X}

theorem size (g : S.auxDef_704 γ) (n : aux_sym_7087 S.q U y) : S.AuxNs32 U (γ y) := by
  obtain ⟨T, m, s⟩ := (g y n.1).2.2.2
  exact s U fun f h => n.2 f (m f h)

theorem AuxNs336 (g : S.auxDef_704 γ) (n : aux_sym_234 S.q ⤳ y) {f e : Φ.K} (s : Φ.AuxNs215 (Φ.aux_decl_95 y) f e) (h : algHomDef_4 S.q f a)
    (h' : algHomDef_4 S.q e b) (U : ValuationSubring L) : U.valuation (d a) = U.valuation b * U.valuation (γ y) := by
  have := congrArg U.valuation ((g y n).2.2.1 f e a b s h h')
  rwa [map_pow, map_pow, pow_left_inj₀ zero_le zero_le Φ.pos.ne', map_mul] at this

end AuxNs6399
end aux_sym_5167.AuxNs99.aux_sym_5586
