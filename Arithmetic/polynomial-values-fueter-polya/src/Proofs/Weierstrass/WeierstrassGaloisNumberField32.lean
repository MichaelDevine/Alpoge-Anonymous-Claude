module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix23
public import Proofs.Weierstrass.WeierstrassValuationMvpoly2
public import Proofs.NumberField.NumberFieldMvpolyPoly74
import Proofs.MvPolynomial.MvpolySubmoduleIdeal31
import Proofs.NumberField.NumberFieldValuationExpLe
import Proofs.MvPolynomial.MvpolyPolyPowerSeries8
import Proofs.MvPolynomial.MvpolyPolyPowerSeriesEq7
import Proofs.NumberField.NumberFieldPlaceMatrixEq15
import Proofs.Weierstrass.WeierstrassNumberFieldMatrix7
import Proofs.Topology.ComplexFilter
import Proofs.PowerSeries.PowerSeriesComplexDeriv2

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

@[instance_reducible]
private noncomputable def auxDef_12444 (p : ℕ) : MulAction SL(2, ℤ) (Fin 3 × (Fin 2 → ZMod p)) where
  smul g i := (i.1, (g.1.map ((↑) : ℤ → ZMod p)).mulVec i.2)
  one_smul i := by
    change (i.1, ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec i.2) = i
    simp
  mul_smul g h i := by
    change (i.1, ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec i.2) =
      (i.1, (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec i.2))
    rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
    exact congrArg (fun M => (i.1, M *ᵥ i.2)) (Matrix.map_mul (f := Int.castRingHom (ZMod p)))

private lemma matrix_zmod_ne_zero_lem_5 {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠ 0 := by
  intro h
  have aux_sym_6395 : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    rw [show g.1.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix g.1 from rfl,
      ← RingHom.map_det, Matrix.SpecialLinearGroup.det_coe, map_one]
  apply hb
  have := congrArg (Matrix.mulVec (g.1.map ((↑) : ℤ → ZMod p)).adjugate) h
  rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, aux_sym_6395, one_smul, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this

private lemma mvpoly_eq_of_ring_hom_finset_lem_4 {ι R S : Type} [Fintype ι] [CommRing R] [CommRing S] (f : R →+* S)
    (E : Finset (Equiv.Perm ι)) (y : ι → R) :
    MvPolynomial.map f (mvpolyFinsetOptionDef E y) = mvpolyFinsetOptionDef E (f ∘ y) := by
  simp [mvpolyFinsetOptionDef, map_prod, map_sub, map_sum, map_mul]

private lemma aux_eq_zero_lem_1152 {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ))
    {p : ℕ} (hp : 0 < p) {ω : Ω} (hω : ω ^ p = 1) : ν ω = 0 := by
  have h_step_2164 : ω ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne'] at hω
    exact zero_ne_one hω
  obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.ne_top_iff ν).2 h_step_2164)
  have h := congrArg ν hω
  rw [AddValuation.map_pow, AddValuation.map_one, ← hc, ← WithTop.coe_nsmul] at h
  have h' : (p : ℝ) * c = 0 := by
    rw [← nsmul_eq_mul]
    exact_mod_cast h
  rw [← hc, (mul_eq_zero.1 h').resolve_left (by exact_mod_cast hp.ne'), WithTop.coe_zero]

private lemma le_of_ring_hom_prime_lem_2 {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ))
    {p : ℕ} [Fact p.Prime] (κ : aux_sym_540 p →+* Ω) (z : aux_sym_540 p) : 0 ≤ ν (κ z) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨z, hz⟩ := z
  induction hz using Subring.closure_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    refine le_of_eq (aux_eq_zero_lem_1152 ν hp0 ?_).symm
    rw [← map_pow]
    have h1 : (⟨(ZMod.stdAddChar (1 : ZMod p) : ℂ), Subring.subset_closure rfl⟩ : aux_sym_540 p) ^ p
        = 1 := Subtype.ext (by
      change ((ZMod.stdAddChar (1 : ZMod p) : ℂ)) ^ p = 1
      rw [← AddChar.map_nsmul_eq_pow]
      simp)
    rw [h1, map_one]
  | zero =>
    have h : (⟨0, Subring.zero_mem _⟩ : aux_sym_540 p) = 0 := rfl
    rw [h, map_zero, AddValuation.map_zero]
    exact le_top
  | one =>
    have h : (⟨1, Subring.one_mem _⟩ : aux_sym_540 p) = 1 := rfl
    rw [h, map_one, AddValuation.map_one]
  | add x y hx hy ihx ihy =>
    have h : (⟨x + y, Subring.add_mem _ hx hy⟩ : aux_sym_540 p) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [h, map_add]
    exact le_trans (le_min ihx ihy) (AddValuation.map_add _ _ _)
  | neg x hx ih =>
    have h : (⟨-x, Subring.neg_mem _ hx⟩ : aux_sym_540 p) = -⟨x, hx⟩ := rfl
    rw [h, map_neg, AddValuation.map_neg]
    exact ih
  | mul x y hx hy ihx ihy =>
    have h : (⟨x * y, Subring.mul_mem _ hx hy⟩ : aux_sym_540 p) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    rw [h, map_mul, AddValuation.map_mul]
    exact add_nonneg ihx ihy

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem alg_hom_eq_of_weierstrass_ring_hom_lem_2
    (h_step_8035 : matrixZmodDef_19) (h_step_25124 : zmodComplexDef_3) (h_step_30533 : ringHomZmodComplexDef) (aux_sym_7253 : zmodDef_293)
    (h_step_18403 : zmodComplexDef_18) (h_step_19722 : mvpolyPolyRingHomDef) (h_step_8352 : matrixZmodFinsetDef) (h_step_40867 : complexDef_569)
    (h_step_23508 : complexDef_539) (aux_sym_5952 : auxDef_3268) (h_step_23143 : valuationMvpolyPolyDef_2) (h_step_8187 : polyIdealAlgHomDef_3)
    (h_step_22712 : polyIdealAlgHomDef) (h_step_21208 : mvpolyIdealAlgHomDef_6)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ}
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P : aux_decl_720 F L W p ι ζ)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)} (hwv : algHomComapDef_4 w v)
    (h_step_35262 : aux_sym_7900 v (6 * p : F) = 0) (aux_sym_6589 : 0 < -aux_sym_7900 v (aux_sym_4971 W) ∧ -aux_sym_7900 v (aux_sym_4971 W) < p)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra L Ω] (ν : AddValuation Ω (WithTop ℝ))
    (hν : ∀ y : L, y ≠ 0 → ν (algebraMap L Ω y) = ((aux_sym_7900 w y : ℝ) : WithTop ℝ))
    (κ : aux_sym_540 p →+* L) (hκ : ∀ z, ι (κ z) = z) (Λ : ℝ) :
    ∃ (q : F) (x : Ω) (g : SL(2, ℤ)), aux_sym_7900 v q = -aux_sym_7900 v (aux_sym_4971 W) ∧
      x ^ p = algebraMap L Ω (algebraMap F L q) ∧
      ν x = (((auxDef_3039 (F := F) w : ℝ) * (-aux_sym_7900 v (aux_sym_4971 W) : ℤ) / p : ℝ) :
        WithTop ℝ) ∧
      AuxNs1099 P.e ν κ x g Λ := by
  have hpP : p.Prime := Fact.out
  have hp0 : 0 < p := hpP.pos
  let := auxDef_12444 p
  let Ξ : Fin 3 × (Fin 2 → ZMod p) → ℍ → ℂ := fun i τ =>
    if i.2 = 0 then 0 else (aux_sym_3180 i.1 p : ℂ) * zmodComplexDef_17 i.1 p i.2 τ
  have aux_sym_4200 : ∀ i, ∃ β : ℕ → ℂ, (∀ n, β n ∈ aux_sym_540 p) ∧ AuxNs6518 p p (Ξ i) β := by
    intro i
    by_cases hb : i.2 = 0
    · have h0 : Ξ i = fun _ => 0 := funext fun τ => by simp [Ξ, hb]
      refine ⟨0, fun _ => zero_mem _, ?_⟩
      rw [h0]
      exact ⟨mdifferentiable_const, fun τ => by simp [hasSum_zero]⟩
    · obtain ⟨β, hβ, hE⟩ := h_step_25124 i.1 p i.2 hb
      have h1 : Ξ i = fun τ => (aux_sym_3180 i.1 p : ℂ) * zmodComplexDef_17 i.1 p i.2 τ :=
        funext fun τ => by simp [Ξ, hb]
      exact ⟨β, hβ, h1 ▸ hE⟩
  have hinv : ∀ (g : SL(2, ℤ)) i τ, Ξ (g • i) (g • τ) = Ξ i τ := by
    intro g i τ
    change Ξ (i.1, (g.1.map ((↑) : ℤ → ZMod p)).mulVec i.2) (g • τ) = Ξ i τ
    by_cases hb : i.2 = 0
    · simp [Ξ, hb]
    · simp only [Ξ, hb, matrix_zmod_ne_zero_lem_5 g hb, ↓reduceIte]
      rw [h_step_8035 i.1 p g i.2 τ]
  obtain ⟨H, hH⟩ := h_step_19722 (aux_sym_540 p) (Fin 3 × (Fin 2 → ZMod p)) p p Ξ hp0 aux_sym_4200 hinv
  obtain ⟨E, h_step_6029, aux_sym_4735, h_step_47210⟩ : ∃ E : Finset (Equiv.Perm (Fin 3 × (Fin 2 → ZMod p))),
      (∀ e ∈ E, ∃ g : SL(2, ℤ), ∀ b, g • b = e b) ∧ 1 ∈ E ∧ ∀ τ : ℍ,
        mvpolyFinsetOptionDef E (fun i => Ξ i τ) =
          MvPolynomial.map (Polynomial.eval₂RingHom (aux_sym_540 p).subtype (aux_sym_10519 τ)) H := by
    refine ⟨_, ?_, ?_, hH⟩
    · intro e he
      exact (Finset.mem_filter.1 he).2
    · exact Finset.mem_filter.2 ⟨by convert Finset.mem_univ _, 1, fun b => one_smul _ b⟩
  choose β h_step_22145 h_step_8540 using aux_sym_4200
  let S : Fin 3 × (Fin 2 → ZMod p) → PowerSeries (aux_sym_540 p) :=
    fun i => PowerSeries.mk fun r => ⟨β i r, h_step_22145 i r⟩
  have hS : ∀ i, AuxNs1619 p p (Ξ i) ((S i).map (aux_sym_540 p).subtype) := by
    intro i τ
    simpa [S, PowerSeries.coeff_map] using (h_step_8540 i).2 τ
  obtain ⟨c, hc0, hc⟩ := aux_lem_18593
  have aux_sym_4336 := poly_power_series_le_of_mvpoly_lem hp0 E Ξ S hS H h_step_47210 c hc0 hc
  let aux_sym_10031 : Fin 3 × (Fin 2 → ZMod p) → L := fun i =>
    if i.2 = 0 then 0 else (aux_sym_3180 i.1 p : L) * weierstrassAlgHomZmodDef_6 P.e i.1 i.2
  have h_step_34390 : aux_sym_10519 P.τ = ι (algebraMap F L (aux_sym_4971 W)) := by
    obtain ⟨Λ₀, h_step_46987, hτ, -⟩ := P.lattice
    have h_step_49070 : (W.map (ι.comp (algebraMap F L))).Δ ≠ 0 := by
      rw [WeierstrassCurve.map_Δ]
      exact (map_ne_zero _).2 hΔ
    rw [eq_of_weierstrass_complex_lem_7 aux_sym_5952 _ h_step_49070 Λ₀ h_step_46987 P.τ hτ]
    simp [aux_sym_4971, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
  have h_step_17158 : ι.comp κ = (aux_sym_540 p).subtype := RingHom.ext hκ
  have hyL : mvpolyFinsetOptionDef E aux_sym_10031 =
      MvPolynomial.map (Polynomial.eval₂RingHom κ (algebraMap F L (aux_sym_4971 W))) H := by
    apply MvPolynomial.map_injective ι ι.injective
    rw [mvpoly_eq_of_ring_hom_finset_lem_4, MvPolynomial.map_map]
    have e1 : ι.comp (Polynomial.eval₂RingHom κ (algebraMap F L (aux_sym_4971 W))) =
        Polynomial.eval₂RingHom (aux_sym_540 p).subtype (aux_sym_10519 P.τ) :=
      Polynomial.ringHom_ext (fun a => by simp [← h_step_17158]) (by simp [h_step_34390])
    have e2 : ⇑ι ∘ aux_sym_10031 = fun i => Ξ i P.τ := by
      funext i
      by_cases hb : i.2 = 0
      · simp [aux_sym_10031, Ξ, hb]
      · simp [aux_sym_10031, Ξ, hb, eq_of_weierstrass_ring_hom_lem_19 hΔ P i.1 hb]
    rw [e1, e2, h_step_47210]
  let h_step_26755 : aux_sym_540 p →+* Ω := (algebraMap L Ω).comp κ
  let J₀ : Ω := algebraMap L Ω (algebraMap F L (aux_sym_4971 W))
  let y : Fin 3 × (Fin 2 → ZMod p) → Ω := fun i => algebraMap L Ω (aux_sym_10031 i)
  have hy : mvpolyFinsetOptionDef E y = MvPolynomial.map (Polynomial.eval₂RingHom h_step_26755 J₀) H := by
    have h := congrArg (MvPolynomial.map (algebraMap L Ω)) hyL
    rw [mvpoly_eq_of_ring_hom_finset_lem_4, MvPolynomial.map_map] at h
    have aux_sym_7858 : (algebraMap L Ω).comp (Polynomial.eval₂RingHom κ (algebraMap F L (aux_sym_4971 W))) =
        Polynomial.eval₂RingHom h_step_26755 J₀ :=
      Polynomial.ringHom_ext (fun a => by
        simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        rfl) (by
        simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
        rfl)
    rw [show y = (algebraMap L Ω) ∘ aux_sym_10031 from rfl, h, aux_sym_7858]
  have hκν : ∀ z, 0 ≤ ν (h_step_26755 z) := le_of_ring_hom_prime_lem_2 ν h_step_26755
  have he : 0 < auxDef_3039 (F := F) w := by
    unfold auxDef_3039
    exact Ideal.ramificationIdx_pos _ _
  have h_step_40144 : ∀ z : F, z ≠ 0 → ν (algebraMap L Ω (algebraMap F L z)) =
      (((auxDef_3039 (F := F) w * aux_sym_7900 v z : ℤ) : ℝ) : WithTop ℝ) := by
    intro z hz
    rw [hν _ ((map_ne_zero _).2 hz), alg_hom_eq_lem_345 hwv]
  set Λ₀ : ℝ := max Λ 0 with h_step_46987
  have h_step_1126 : 0 ≤ Λ₀ := le_max_right _ _
  have h_step_7328 : (0 : ℝ) < E.card := by exact_mod_cast Finset.card_pos.2 ⟨1, aux_sym_4735⟩
  set Λ₁ : ℝ := E.card * Λ₀ with h_step_23900
  have h_step_991 : 0 ≤ Λ₁ := mul_nonneg h_step_7328.le h_step_1126
  obtain ⟨q, hq, h_step_8770, h_step_45902⟩ := finset_sum_eq_zero_lem_4 v aux_sym_6589.1 c hc0 (⌈Λ₁⌉₊ : ℤ)
  have aux_sym_2439 : q ≠ 0 := by
    rintro rfl
    have h0 : aux_sym_7900 v (0 : F) = 0 := by simp [aux_sym_7900]
    have := aux_sym_6589.1
    rw [h0] at hq
    omega
  have h_step_2030 : ∀ d : F, d ≠ 0 → ((⌈Λ₁⌉₊ : ℕ) : ℤ) ≤ aux_sym_7900 v d →
      ((Λ₁ : ℝ) : WithTop ℝ) ≤ ν (algebraMap L Ω (algebraMap F L d)) := by
    intro d hd h
    rw [h_step_40144 d hd, WithTop.coe_le_coe]
    push_cast
    have h_step_26621 : (⌈Λ₁⌉₊ : ℝ) ≤ (aux_sym_7900 v d : ℝ) := by exact_mod_cast h
    have he1 : (1 : ℝ) ≤ (auxDef_3039 (F := F) w : ℝ) := by exact_mod_cast he
    have hnn : 0 ≤ (aux_sym_7900 v d : ℝ) := le_trans (Nat.cast_nonneg _) h_step_26621
    nlinarith [Nat.le_ceil Λ₁]
  have h_step_27023 : algebraMap L Ω (algebraMap F L q) ≠ 0 :=
    (map_ne_zero _).2 ((map_ne_zero _).2 aux_sym_2439)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap L Ω (algebraMap F L q)) hp0
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_pow hp0.ne'] at hx
    exact h_step_27023 hx.symm
  set ℓ : ℝ := (auxDef_3039 (F := F) w : ℝ) * (-aux_sym_7900 v (aux_sym_4971 W) : ℤ) / p with hℓ
  have h_step_6812 : 0 < ℓ := by
    rw [hℓ]
    have h1 : (0 : ℝ) < ((-aux_sym_7900 v (aux_sym_4971 W) : ℤ) : ℝ) := by exact_mod_cast aux_sym_6589.1
    have h2 : (0 : ℝ) < (auxDef_3039 (F := F) w : ℝ) := by exact_mod_cast he
    have h3 : (0 : ℝ) < p := by exact_mod_cast hp0
    positivity
  have h_step_1947 : ν x = ((ℓ : ℝ) : WithTop ℝ) := by
    have h1 := congrArg ν hx
    rw [AddValuation.map_pow, h_step_40144 q aux_sym_2439, hq] at h1
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.ne_top_iff ν).2 hx0)
    rw [← ht] at h1 ⊢
    rw [← WithTop.coe_nsmul, WithTop.coe_eq_coe, nsmul_eq_mul] at h1
    rw [WithTop.coe_eq_coe, hℓ, eq_div_iff (by exact_mod_cast hp0.ne')]
    push_cast at h1 ⊢
    linarith
  have hxpos : 0 < ν x := by
    rw [h_step_1947]
    exact_mod_cast h_step_6812
  have aux_sym_5952 : ∃ D₀ : ℕ, ∀ D, D₀ ≤ D → ((Λ₁ : ℝ) : WithTop ℝ) ≤
      ν (x ^ p * J₀ - ∑ i ∈ Finset.range (D + 1), (c i : Ω) * x ^ (p * i)) := by
    refine ⟨h_step_8770, fun D hD => ?_⟩
    have e1 : x ^ p * J₀ - ∑ i ∈ Finset.range (D + 1), (c i : Ω) * x ^ (p * i) =
        algebraMap L Ω (algebraMap F L
          (q * aux_sym_4971 W - ∑ i ∈ Finset.range (D + 1), (c i : F) * q ^ i)) := by
      simp only [map_sub, map_mul, map_sum, map_pow, map_intCast, pow_mul, hx, J₀]
    rw [e1]
    by_cases h0 : q * aux_sym_4971 W - ∑ i ∈ Finset.range (D + 1), (c i : F) * q ^ i = 0
    · rw [h0, map_zero, map_zero, AddValuation.map_zero]
      exact le_top
    · exact h_step_2030 _ h0 ((h_step_45902 D hD).resolve_left h0)
  obtain ⟨D₀, h_step_19176⟩ := power_series_finset_le_of_mvpoly_lem ν h_step_26755 hκν E H S hp0 c aux_sym_4336 hxpos hy h_step_991 aux_sym_5952
  set D₁ : ℕ := max D₀ ⌈Λ₀ / ℓ⌉₊ with h_step_41229
  have htail : Λ₀ ≤ ((D₁ + 1 : ℕ) : ℝ) * ℓ := by
    have h1 : Λ₀ / ℓ ≤ (D₁ : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right _ _)
    rw [div_le_iff₀ h_step_6812] at h1
    push_cast
    nlinarith
  have h_step_12338 : ∀ (a : aux_sym_540 p) (r : ℕ), (((r * ℓ : ℝ)) : WithTop ℝ) ≤ ν (h_step_26755 a * x ^ r) := by
    intro a r
    rw [AddValuation.map_mul, AddValuation.map_pow, h_step_1947, ← WithTop.coe_nsmul, nsmul_eq_mul]
    exact le_add_of_nonneg_left (hκν a)
  let z : Fin 3 × (Fin 2 → ZMod p) → Ω := fun i =>
    ∑ r ∈ Finset.range (D₁ + 1), h_step_26755 (PowerSeries.coeff r (S i)) * x ^ r
  have hz : ∀ i, 0 ≤ ν (z i) := fun i => AddValuation.map_le_sum ν fun r _ =>
    le_trans (WithTop.coe_nonneg.2 (mul_nonneg (Nat.cast_nonneg r) h_step_6812.le)) (h_step_12338 _ r)
  obtain ⟨e, heE, h_step_8903⟩ := card_le_of_finset_coeff_lem_2 ν aux_sym_4735 (y := fun i => x ^ p * y i)
    (z := z) hz h_step_991 (h_step_19176 D₁ (le_max_left _ _))
  have h_step_20336 : Λ₁ / E.card = Λ₀ := by
    rw [h_step_23900]
    field_simp
  obtain ⟨g, hg⟩ := h_step_6029 e heE
  refine ⟨q, x, g, hq, hx, h_step_1947, ?_⟩
  intro k a β' ha hβ'
  refine ⟨D₁, fun D hD => ?_⟩
  refine le_trans (WithTop.coe_le_coe.2 (le_max_left Λ 0)) ?_
  set b := (g.1.map ((↑) : ℤ → ZMod p)).mulVec a with hb
  have aux_sym_989 : b ≠ 0 := matrix_zmod_ne_zero_lem_5 g ha
  have aux_sym_5070 : e (k, a) = (k, b) := (hg (k, a)).symm
  have h_step_36023 : ∀ r, PowerSeries.coeff r (S (k, b)) = β' r := by
    have h1 : AuxNs1619 p p (Ξ (k, b)) (PowerSeries.mk fun r => (β' r : ℂ)) := by
      have e1 : Ξ (k, b) = fun τ => (aux_sym_3180 k p : ℂ) * zmodComplexDef_17 k p b τ :=
        funext fun τ => by simp [Ξ, aux_sym_989]
      intro τ
      rw [e1]
      simpa using hβ'.2 τ
    have h2 := AuxNs1619.aux_lem_392 hp0 (hS (k, b)) h1
    intro r
    apply Subtype.ext
    have h3 := congrArg (PowerSeries.coeff r) h2
    simpa [PowerSeries.coeff_map] using h3
  have hm := h_step_8903 (k, a)
  rw [h_step_20336, aux_sym_5070] at hm
  have h_step_40782 : y (k, a) = algebraMap L Ω ((aux_sym_3180 k p : L) * weierstrassAlgHomZmodDef_6 P.e k a) := by
    simp [y, aux_sym_10031, ha]
  have hz' : z (k, b) = ∑ r ∈ Finset.range (D₁ + 1), h_step_26755 (β' r) * x ^ r := by
    simp [z, h_step_36023]
  have hsplit : algebraMap L Ω ((aux_sym_3180 k p : L) * weierstrassAlgHomZmodDef_6 P.e k a) * x ^ p -
      ∑ i ∈ Finset.range (D + 1), algebraMap L Ω (κ (β' i)) * x ^ i =
      (x ^ p * y (k, a) - z (k, b)) - ∑ i ∈ Finset.Ico (D₁ + 1) (D + 1), h_step_26755 (β' i) * x ^ i := by
    rw [h_step_40782, hz', ← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hD)]
    simp only [h_step_26755, RingHom.comp_apply]
    ring
  rw [hsplit]
  refine le_trans (le_min hm ?_) (AddValuation.map_sub _ _ _)
  refine AddValuation.map_le_sum ν fun i hi => le_trans ?_ (h_step_12338 _ i)
  have hi' : D₁ + 1 ≤ i := (Finset.mem_Ico.1 hi).1
  have h4 : ((D₁ + 1 : ℕ) : ℝ) * ℓ ≤ (i : ℝ) * ℓ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hi') h_step_6812.le
  exact WithTop.coe_le_coe.2 (le_trans htail h4)


end AuxNs3019
