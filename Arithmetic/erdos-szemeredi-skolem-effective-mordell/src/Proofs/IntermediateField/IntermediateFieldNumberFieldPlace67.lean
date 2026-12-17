module
public import Proofs.Polynomial.PolyRingHomFinset7
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceDefs7

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

def auxDef_12258 {F : Type} [Field F] (x u : F) (m n : ℕ) : F := x * u ^ m / u ^ n

def aux_sym_10194 {F ι : Type} [Field F] (w : AbsoluteValue F ℝ) (u : F) (a : ι → F) (m n : ι → ι → ℕ) : Prop :=
  ∀ i j, i ≠ j → w (auxDef_12258 (a j - a i) u (m i j) (n i j)) ≤ 1 ∧
    w (u / auxDef_12258 (a j - a i) u (m i j) (n i j)) ≤ 1

variable {s : AuxNs1294} {d : ℕ} {la : s.σ.Γ → aux_sym_6503 s.σ.g d} {X : aux_sym_2482 s.σ.g d}
  {e : Fin (aux_sym_8316 s.σ.g d) → X.K} {ψ φ : Type}

open Classical in
def AuxNs4972.aux_sym_226 (c : AuxNs4972 s ψ φ) {R : Type} [CommRing R] (q aux_sym_4614 : R) (f : φ) : auxDef_12251 s.σ.g → R
  | .inl i => if i = c.auxDef_4502 then q ^ (8 * (8 * s.σ.g - 8) * c.ε f) else aux_sym_4614 ^ (c.A * c.ε f)
  | .inr true => 1
  | .inr false => 0

def AuxNs1294.cardDef_140 (s : AuxNs1294) : ℝ :=
  normFinsetCoeffDef s.aux_sym_4591 * 2 ^ (s.σ.auxDef_1669 * s.β.d) *
    (((s.β.r : ℝ) + 2) ^ s.β.r) ^ (s.σ.auxDef_1669 * s.β.d + Fintype.card (auxDef_12251 s.σ.g) * s.auxDef_3911) + (s.β.r + 2)

namespace AuxNs3311

variable (C : AuxNs3311 la X e)

structure AuxNs4576 (lam : auxDef_13761 s.σ.g → ℝ) (B : ℝ) (R A U q : ℕ) : Prop where
  aux_sym_8324 : 2 ≤ U
  aux_sym_2305 : 2 ≤ q
  small : ∀ l ∈ X.S, FinitePlace.mk l (U : X.F) < 1 ∧ ∀ i j, i ≠ j →
    |Real.log (FinitePlace.mk l (C.a j - C.a i))| ≤ R * |Real.log (FinitePlace.mk l (U : X.F))|
  aux_sym_9646 : ∀ (v : InfinitePlace X.F) i j, i ≠ j → |Real.log (v (C.a j - C.a i))| ≤ R * Real.log U
  pow_le : (q : ℝ) ^ (8 * (8 * s.σ.g - 8)) ≤ Real.exp B
  aux_sym_1290 : ∀ i, lam i ≤ (q : ℝ) ^ A
  aux_sym_5421 : B / (32 * (8 * s.σ.g - 8 : ℕ)) ≤ Real.log q - 2 * Real.log U

structure AuxNs6870 (c : AuxNs4972 s ψ φ) (lam : auxDef_13761 s.σ.g → ℝ) (B : ℝ) where
  U : ℕ
  q : ℕ
  fld_1175 : HeightOneSpectrum (𝓞 X.F) → ψ ⊕ φ
  place_fld_3 : InfinitePlace X.F → φ
  aux_sym_8324 : 2 ≤ U
  aux_sym_2305 : 2 ≤ q
  pow_le : (q : ℝ) ^ (8 * (8 * s.σ.g - 8)) ≤ Real.exp B
  aux_sym_1290 : ∀ i, lam i ≤ (q : ℝ) ^ c.A
  aux_sym_5421 : B / (32 * (8 * s.σ.g - 8 : ℕ)) ≤ Real.log q - 2 * Real.log U
  exp_fld_18 : lam c.auxDef_4502 ≤ Real.exp (-B)
  good : ∀ l ∉ X.S, ∃ p, fld_1175 l = .inl p ∧ C.pair l = (c.first p, c.second p)
  used : ∀ p, ∃ l ∉ X.S, C.pair l = (c.first p, c.second p)
  aux_sym_8494 : ∀ l ∈ X.S, ∃ f, fld_1175 l = .inr f ∧ c.ε f = 0 ∧ c.fld_391 f = C.placeDef_8 l ∧
    aux_sym_10194 (FinitePlace.mk l).1 (U : X.F) C.a (c.raise f) (c.lower f)
  infinite : ∀ v, c.ε (place_fld_3 v) = 1 ∧ c.fld_391 (place_fld_3 v) = C.placeCardDef v ∧
    aux_sym_10194 v.1 (U : X.F)⁻¹ C.a (c.raise (place_fld_3 v)) (c.lower (place_fld_3 v))

structure AuxNs6 (c : AuxNs4972 s ψ φ) (f : auxDef_13761 s.σ.g → X.K) (U q : ℕ) (t : AuxNs4206 s ψ φ X.F) : Prop where
  aux_sym_4495 : C.AuxNs1843 f t.base
  U_eq : t.base.U = U
  fld_1335 : t.base.aux_sym_7085 = (U : X.F)⁻¹
  aux_sym_1750 : t.base.q = q
  fld_2010 : t.base.aux_sym_4614 = (q : X.F)⁻¹
  canonical : ∀ i η, (t.classes.table i η).AuxNs3658 (C.aux_sym_288 η)
    fun j => c.aux_sym_226 (q : X.F) (q : X.F)⁻¹ i j • C.aux_decl_524 f η j
  aux_sym_760 : ∀ i j k, t.part i j k = auxDef_12258 (C.a k - C.a j) (t.small c i) (c.raise i j k) (c.lower i j k)
  fld_1912 : ∀ i j k, t.fld_1917 i j k = t.small c i / t.part i j k
  pair : ∀ p, ∀ l ∉ X.S, C.pair l = (c.first p, c.second p) → ∀ z ∈ t.aux_sym_69 c (.inl p), FinitePlace.mk l z ≤ 1

end AuxNs3311

end aux_sym_5167.aux_sym_3096
