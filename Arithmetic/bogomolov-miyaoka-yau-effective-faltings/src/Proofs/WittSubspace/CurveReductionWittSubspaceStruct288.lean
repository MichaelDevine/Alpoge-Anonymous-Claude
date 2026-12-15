module
public import Proofs.WittSubspace.CurveReductionWittSubspace1030
public import Proofs.ArtinGalois.CurveReductionMatrixLinearNonempty

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

abbrev WittSubspaceStruct288 (r R : ℕ) : Type :=
  Bool × Set (CoreArithmeticNs2110 (Fin r)) × (Fin r → Fin r → Fin (R + 1)) × (Fin r → Fin r → Fin (R + 1))

abbrev ArtinGaloisNs520 (s : ArtinGaloisNs502) (R : ℕ) : Type :=
  Fin (coreArithmeticDef_1262 s.σ.g (4 * (8 * s.σ.g - 8))) × Set (s.σ.Γ × s.σ.Γ) × Set (WittSubspaceStruct288 s.β.r R)

variable {s : ArtinGaloisNs502} {R : ℕ}

def ArtinGaloisNs520.ConvexMeasureAlgebraNs (τ : ArtinGaloisNs520 s R) (root : Fin s.β.r) : Prop :=
  ∀ f ∈ τ.2.2, WittSubspaceNs32.ArtinGaloisNs2378 f.2.1 Finset.univ root ∧ ∀ q ∈ f.2.1, q.2.2.1 ≠ q.2.2.2

def ArtinGaloisNs520.combinatoricsGraphDef (τ : ArtinGaloisNs520 s R) (A : ℕ) (root : Fin s.β.r) (h : τ.ConvexMeasureAlgebraNs root) : CoreArithmeticNs2900 s τ.2.1 τ.2.2 where
  lines f := ArtinGaloisNs1470.primeSpectrumAbsDef f.1.2.1
  ε f := if f.1.1 then 1 else 0
  card_le_lem_534 f := by split_ifs <;> simp
  A := A
  pivot := τ.1
  first p := p.1.1
  second p := p.1.2
  power := s.artinGaloisDef_754
  power_pos := by
    have := s.σ.polynomial_rings_le_lem_472
    unfold ArtinGaloisNs502.artinGaloisDef_754
    positivity
  val_fld_848 f := f.1.2.1
  root := root
  core_arithmetic_prop_of_prime_lem_8 f := (h f.1 f.2).1
  ne_of_mem f := (h f.1 f.2).2
  prop_fld_2130 f v core_arithmetic_eq_lem_15176 := ⟨v, core_arithmetic_eq_lem_15176, rfl⟩
  raise f i j := f.1.2.2.1 i j
  lower f i j := f.1.2.2.2 i j

theorem ArtinGaloisNs1470.WittSubspaceNs784.matrix_linear_ne_of_prime_inj_lem (hT : CoreArithmeticStruct80) {d : ℕ} {la : s.σ.Γ → CoreArithmeticNs2422 s.σ.g d} {X : SchemesCurvesNs262 s.σ.g d}
    {e : Fin (abelianHeightsDef_646 s.σ.g d) → X.K} {C : ArtinGaloisNs1470 la X e} {lam : CoreArithmeticStruct508 s.σ.g → ℝ} {B : ℝ} {A U q : ℕ}
    (h : C.WittSubspaceNs784 lam B R A U q) {a : Fin (coreArithmeticDef_1262 s.σ.g (4 * (8 * s.σ.g - 8)))}
    (ha : lam ⟨CoreArithmeticNs88.mvpoly_poly_nat_deg_le_lem s.σ.g s.σ.two_le, a⟩ ≤ Real.exp (-B)) (root : Fin s.β.r) :
    ∃ (τ : ArtinGaloisNs520 s R) (hτ : τ.ConvexMeasureAlgebraNs root), Nonempty (C.ArtinGaloisNs3190 (τ.combinatoricsGraphDef A root hτ) lam B) := by
  classical
  have hfin : ∀ l ∈ X.S, ∃ m n : Fin s.β.r → Fin s.β.r → Fin (R + 1),
      IsAbsNePred26 (FinitePlace.mk l).1 (U : X.F) C.a (fun i j => m i j) fun i j => n i j := by
    intro l hl
    have h_le_hyp_6554 : (U : X.F) ≠ 0 := Nat.cast_ne_zero.2 (by have := h.core_arithmetic_le_lem_5134; omega)
    exact witt_subspace_eq_of_log_inj_lem hT _ h_le_hyp_6554 (h.small l hl).1 C.injective (h.small l hl).2
  have hinf : ∀ v : InfinitePlace X.F, ∃ m n : Fin s.β.r → Fin s.β.r → Fin (R + 1),
      IsAbsNePred26 v.1 (U : X.F)⁻¹ C.a (fun i j => m i j) fun i j => n i j := by
    intro v
    have hU : (2 : ℝ) ≤ U := by exact_mod_cast h.core_arithmetic_le_lem_5134
    have hvU : v.1 (U : X.F) = U := InfinitePlace.map_natCast v U
    have hw : v.1 (U : X.F)⁻¹ = (U : ℝ)⁻¹ := by rw [map_inv₀, hvU]
    have h_le_hyp_6554 : (U : X.F)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 (by have := h.core_arithmetic_le_lem_5134; omega))
    refine witt_subspace_eq_of_log_inj_lem hT _ h_le_hyp_6554 ?_ C.injective fun i j hij => ?_
    · rw [hw]
      exact inv_lt_one_of_one_lt₀ (by linarith)
    · rw [hw, Real.log_inv, abs_neg, abs_of_nonneg (Real.log_nonneg (by linarith : (1 : ℝ) ≤ U))]
      exact h.abs_le_lem_2164 v i j hij
  choose supp_coeff_eq_lem_2 sum_exists_of_lin_indep_lem hmf using hfin
  choose polynomial_rings_eq_lem core_arithmetic_eq_lem_18448 hmi using hinf
  let h_mem_hyp_1814 : ∀ l, l ∈ X.S → WittSubspaceStruct288 s.β.r R := fun l hl => (false, C.infPlaceFinPlacePrimeSpectrumDef l, supp_coeff_eq_lem_2 l hl, sum_exists_of_lin_indep_lem l hl)
  let h_inf_place_hyp : InfinitePlace X.F → WittSubspaceStruct288 s.β.r R := fun v => (true, C.cardInfPlaceDef v, polynomial_rings_eq_lem v, core_arithmetic_eq_lem_18448 v)
  let τ : ArtinGaloisNs520 s R := (a, {p | ∃ l ∉ X.S, C.pair l = p},
    {f | (∃ l, ∃ hl : l ∈ X.S, h_mem_hyp_1814 l hl = f) ∨ ∃ v, h_inf_place_hyp v = f})
  have hτ : τ.ConvexMeasureAlgebraNs root := by
    rintro f (⟨l, hl, rfl⟩ | ⟨v, rfl⟩)
    · exact ⟨C.witt_subspace_prop_of_prime_spectrum_lem_4 hT l root, fun q hq => hq.1⟩
    · exact ⟨C.witt_subspace_prop_of_inf_place_lem hT v root, fun q hq => hq.1⟩
  refine ⟨τ, hτ, ⟨{
    U := U
    q := q
    prime_spectrum_fld := fun l => if hl : l ∈ X.S then .inr ⟨h_mem_hyp_1814 l hl, Or.inl ⟨l, hl, rfl⟩⟩
      else .inl ⟨C.pair l, l, hl, rfl⟩
    inf_place_fld_6 := fun v => ⟨h_inf_place_hyp v, Or.inr ⟨v, rfl⟩⟩
    core_arithmetic_le_lem_5134 := h.core_arithmetic_le_lem_5134
    prime_zmod_le_lem_6 := h.prime_zmod_le_lem_6
    pow_le := h.pow_le
    exp_le_lem_62 := h.exp_le_lem_62
    wittSubspaceDef_534 := h.wittSubspaceDef_534
    exp_le_fld_18 := ha
    good := fun l hl => ⟨⟨C.pair l, l, hl, rfl⟩, by simp [hl], rfl⟩
    used := fun p => by
      obtain ⟨l, hl, hp⟩ := p.2
      exact ⟨l, hl, hp⟩
    schemes_curves_prop_lem_1272 := fun l hl => ⟨⟨h_mem_hyp_1814 l hl, Or.inl ⟨l, hl, rfl⟩⟩, by simp [hl], rfl, rfl, hmf l hl⟩
    infinite := fun v => ⟨rfl, rfl, hmi v⟩ }⟩⟩

end Arithmetic2.CurveReduction
