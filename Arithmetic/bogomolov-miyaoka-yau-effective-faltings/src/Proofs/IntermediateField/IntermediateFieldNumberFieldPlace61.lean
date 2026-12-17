module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe20
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe37

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

abbrev auxDef_12106 (r R : ℕ) : Type :=
  Bool × Set (aux_sym_5642 (Fin r)) × (Fin r → Fin r → Fin (R + 1)) × (Fin r → Fin r → Fin (R + 1))

abbrev AuxNs1325 (s : AuxNs1294) (R : ℕ) : Type :=
  Fin (auxDef_6044 s.σ.g (4 * (8 * s.σ.g - 8))) × Set (s.σ.Γ × s.σ.Γ) × Set (auxDef_12106 s.β.r R)

variable {s : AuxNs1294} {R : ℕ}

def AuxNs1325.AuxNs627 (τ : AuxNs1325 s R) (root : Fin s.β.r) : Prop :=
  ∀ f ∈ τ.2.2, AuxNs150.AuxNs5212 f.2.1 Finset.univ root ∧ ∀ q ∈ f.2.1, q.2.2.1 ≠ q.2.2.2

def AuxNs1325.aux_sym_16 (τ : AuxNs1325 s R) (A : ℕ) (root : Fin s.β.r) (h : τ.AuxNs627 root) : AuxNs4972 s τ.2.1 τ.2.2 where
  lines f := AuxNs3311.auxDef_6876 f.1.2.1
  ε f := if f.1.1 then 1 else 0
  aux_sym_4997 f := by split_ifs <;> simp
  A := A
  pivot := τ.1
  first p := p.1.1
  second p := p.1.2
  power := s.auxDef_6500
  power_pos := by
    have := s.σ.aux_le_lem_2594
    unfold AuxNs1294.auxDef_6500
    positivity
  fld_391 f := f.1.2.1
  root := root
  aux_sym_939 f := (h f.1 f.2).1
  ne_of_mem f := (h f.1 f.2).2
  fld_2657 f v aux_sym_6589 := ⟨v, aux_sym_6589, rfl⟩
  raise f i j := f.1.2.2.1 i j
  lower f i j := f.1.2.2.2 i j

theorem AuxNs3311.AuxNs4576.aux_lem_12647 (hT : AuxStruct81) {d : ℕ} {la : s.σ.Γ → aux_sym_6503 s.σ.g d} {X : aux_sym_2482 s.σ.g d}
    {e : Fin (aux_sym_8316 s.σ.g d) → X.K} {C : AuxNs3311 la X e} {lam : auxDef_13761 s.σ.g → ℝ} {B : ℝ} {A U q : ℕ}
    (h : C.AuxNs4576 lam B R A U q) {a : Fin (auxDef_6044 s.σ.g (4 * (8 * s.σ.g - 8)))}
    (ha : lam ⟨AuxNs175.aux_decl_225 s.σ.g s.σ.two_le, a⟩ ≤ Real.exp (-B)) (root : Fin s.β.r) :
    ∃ (τ : AuxNs1325 s R) (hτ : τ.AuxNs627 root), Nonempty (C.AuxNs6870 (τ.aux_sym_16 A root hτ) lam B) := by
  classical
  have hfin : ∀ l ∈ X.S, ∃ m n : Fin s.β.r → Fin s.β.r → Fin (R + 1),
      aux_sym_10194 (FinitePlace.mk l).1 (U : X.F) C.a (fun i j => m i j) fun i j => n i j := by
    intro l hl
    have h_step_23455 : (U : X.F) ≠ 0 := Nat.cast_ne_zero.2 (by have := h.aux_sym_8324; omega)
    exact exists_of_log_lem_2 hT _ h_step_23455 (h.small l hl).1 C.injective (h.small l hl).2
  have hinf : ∀ v : InfinitePlace X.F, ∃ m n : Fin s.β.r → Fin s.β.r → Fin (R + 1),
      aux_sym_10194 v.1 (U : X.F)⁻¹ C.a (fun i j => m i j) fun i j => n i j := by
    intro v
    have hU : (2 : ℝ) ≤ U := by exact_mod_cast h.aux_sym_8324
    have hvU : v.1 (U : X.F) = U := InfinitePlace.map_natCast v U
    have hw : v.1 (U : X.F)⁻¹ = (U : ℝ)⁻¹ := by rw [map_inv₀, hvU]
    have h_step_23455 : (U : X.F)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 (by have := h.aux_sym_8324; omega))
    refine exists_of_log_lem_2 hT _ h_step_23455 ?_ C.injective fun i j hij => ?_
    · rw [hw]
      exact inv_lt_one_of_one_lt₀ (by linarith)
    · rw [hw, Real.log_inv, abs_neg, abs_of_nonneg (Real.log_nonneg (by linarith : (1 : ℝ) ≤ U))]
      exact h.aux_sym_9646 v i j hij
  choose aux_sym_2417 aux_sym_1319 hmf using hfin
  choose aux_sym_3 aux_sym_7974 hmi using hinf
  let h_step_22930 : ∀ l, l ∈ X.S → auxDef_12106 s.β.r R := fun l hl => (false, C.placeDef_8 l, aux_sym_2417 l hl, aux_sym_1319 l hl)
  let h_step_44730 : InfinitePlace X.F → auxDef_12106 s.β.r R := fun v => (true, C.placeCardDef v, aux_sym_3 v, aux_sym_7974 v)
  let τ : AuxNs1325 s R := (a, {p | ∃ l ∉ X.S, C.pair l = p},
    {f | (∃ l, ∃ hl : l ∈ X.S, h_step_22930 l hl = f) ∨ ∃ v, h_step_44730 v = f})
  have hτ : τ.AuxNs627 root := by
    rintro f (⟨l, hl, rfl⟩ | ⟨v, rfl⟩)
    · exact ⟨C.finset_lem_66 hT l root, fun q hq => hq.1⟩
    · exact ⟨C.finset_of_place_lem hT v root, fun q hq => hq.1⟩
  refine ⟨τ, hτ, ⟨{
    U := U
    q := q
    fld_1175 := fun l => if hl : l ∈ X.S then .inr ⟨h_step_22930 l hl, Or.inl ⟨l, hl, rfl⟩⟩
      else .inl ⟨C.pair l, l, hl, rfl⟩
    place_fld_3 := fun v => ⟨h_step_44730 v, Or.inr ⟨v, rfl⟩⟩
    aux_sym_8324 := h.aux_sym_8324
    aux_sym_2305 := h.aux_sym_2305
    pow_le := h.pow_le
    aux_sym_1290 := h.aux_sym_1290
    aux_sym_5421 := h.aux_sym_5421
    exp_fld_18 := ha
    good := fun l hl => ⟨⟨C.pair l, l, hl, rfl⟩, by simp [hl], rfl⟩
    used := fun p => by
      obtain ⟨l, hl, hp⟩ := p.2
      exact ⟨l, hl, hp⟩
    aux_sym_8494 := fun l hl => ⟨⟨h_step_22930 l hl, Or.inl ⟨l, hl, rfl⟩⟩, by simp [hl], rfl, rfl, hmf l hl⟩
    infinite := fun v => ⟨rfl, rfl, hmi v⟩ }⟩⟩

end aux_sym_5167.aux_sym_3096
