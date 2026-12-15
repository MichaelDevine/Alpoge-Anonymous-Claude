module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNs718
public import Proofs.ArtinGalois.CombinatoricsGraphNs618GaloisPrime
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmetic2752
public import Proofs.CoreArithmetic.FieldRingArtinGaloisEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

theorem artin_galois_eq_lem_7888 (L : Type) [Field L] [NumberField L] : Nonempty (𝓞 L ↪ ℤ) := by
  haveI : Countable (𝓞 L) := (NumberField.RingOfIntegers.basis L).equivFun.injective.countable
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat (𝓞 L)
  exact ⟨⟨fun x => (f x : ℤ), fun a b h => hf (Nat.cast_injective h)⟩⟩

def galoisDef (L : Type) [Field L] [NumberField L] : 𝓞 L ↪ ℤ := Classical.choice (artin_galois_eq_lem_7888 L)

namespace CombinatoricsGraphNs232
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

def cardDef_120 (Y : ℕ) : ℝ := (Y : ℝ) ^ ((1 : ℝ) / Fintype.card w.D)

def cardDef_12 (Y N' : ℕ) : ℕ := (Y * N') ^ Fintype.card w.D / Y

def artinGaloisDef_768 (Y N' : ℕ) : Finset CombinatoricsGraphNs16 := AnalyticZeroFree.coreArithmeticDef_112 Y (w.cardDef_12 Y N')

structure ArtinGaloisNs2816 (ω : ConvexMeasureNs10) (Y : ℕ) (ζ : ℝ) where
  m₀ : ℕ
  H : 𝓞 L
  𝔞 : Ideal (𝓞 L)
  u : Nat.Primes → 𝓞 L
  val_fld_2620 : 0 < m₀
  prop_fld_100 : (m₀ : ℝ) ≤ w.artinGaloisDef_1328
  absNorm_eq : Ideal.absNorm 𝔞 = Y
  dvd : ∀ x ∈ 𝔞, H ∣ (m₀ : 𝓞 L) * x
  emb : ∀ φ : L →+* ℂ, w.cardDef_120 Y ≤ w.artinGaloisDef_1328 * ‖φ (H : L)‖ ∧ ‖φ (H : L)‖ ≤ w.artinGaloisDef_1328 * w.cardDef_120 Y
  unit : ∀ P ∈ ω.S, w.matrix_linear_exists_lem_470 P 1 H ≠ 0
  prop_fld_808 : ∀ P ∈ ω.S, NumberField.house (u P : L) ≤ ζ * w.cardDef_120 Y
  matrix_eq_lem_774 : ∀ P ∈ ω.S, w.matrix_linear_exists_lem_470 P 1 (H + (m₀ : 𝓞 L) * u P) = 0
  matrix_linear_eq_zero_of_deriv_deg_lem : ∀ P ∈ ω.S, w.matrix_linear_exists_lem_470 P 2 (H + (m₀ : 𝓞 L) * u P) ≠ 0

theorem ArtinGaloisNs718.artin_galois_nonempty_lem_6 {ω : ConvexMeasureNs10} {Y : ℕ} {ζ : ℝ} (h : w.ArtinGaloisNs718 ω Y ζ) :
    Nonempty (w.ArtinGaloisNs2816 ω Y ζ) := by
  classical
  obtain ⟨-, -, m₀, H, 𝔞, h0, hm, hN, hdvd, h_eq_hyp_2418, hP⟩ := h
  refine ⟨⟨m₀, H, 𝔞, fun P => if hP' : P ∈ ω.S then (hP P hP').2.choose else 0, h0, hm, hN, hdvd, h_eq_hyp_2418,
    fun P hP' => (hP P hP').1, ?_, ?_, ?_⟩⟩
  · intro P hP'
    simp only [dif_pos hP']
    exact (hP P hP').2.choose_spec.1
  · intro P hP'
    simp only [dif_pos hP']
    exact (hP P hP').2.choose_spec.2.1
  · intro P hP'
    simp only [dif_pos hP']
    exact (hP P hP').2.choose_spec.2.2

def ArtinGaloisNs718.matrixLinearDef_14 {ω : ConvexMeasureNs10} {Y : ℕ} {ζ : ℝ} (h : w.ArtinGaloisNs718 ω Y ζ) : w.ArtinGaloisNs2816 ω Y ζ :=
  Classical.choice (ArtinGaloisNs718.artin_galois_nonempty_lem_6 w h)

namespace ArtinGaloisNs2816
variable {w} {ω : ConvexMeasureNs10} {Y : ℕ} {ζ : ℝ} (T : w.ArtinGaloisNs2816 ω Y ζ)

theorem mvpoly_poly_prop_of_scheme_lem_2 (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] :
    ∃ ψ : ZMod Y × ZMod (w.cardDef_12 Y N') ≃ convexMeasureDef_696 w.D (Y * N'), ∀ a a' x x',
      core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (ψ (a, x)) - core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (ψ (a', x')) ∈ T.𝔞 ↔ a = a' := by
  classical
  haveI : NeZero (Y * N') := ⟨Nat.mul_ne_zero (NeZero.ne Y) (NeZero.ne N')⟩
  set b := w.matrix_linear_eq_of_mvpoly_poly_lem β
  let f : convexMeasureDef_696 w.D (Y * N') → 𝓞 L ⧸ T.𝔞 := fun x => Ideal.Quotient.mk T.𝔞 (core_arithmetic_iff_lem_206 b x)
  have hqa : Ideal.span {(((Y * N' : ℕ)) : 𝓞 L)} ≤ T.𝔞 := by
    rw [Ideal.span_singleton_le_iff_mem, Nat.cast_mul]
    have h := Ideal.absNorm_mem T.𝔞
    rw [T.absNorm_eq] at h
    exact T.𝔞.mul_mem_right _ h
  have absDef_164 : ∀ s t : 𝓞 L, zmodDef_370 b (Y * N') s = zmodDef_370 b (Y * N') t →
      Ideal.Quotient.mk T.𝔞 s = Ideal.Quotient.mk T.𝔞 t := by
    intro s t h
    rw [Ideal.Quotient.eq]
    apply hqa
    rw [← combinatorics_graph_eq_lem_5302 b, ← ideal_iff_lem_4, map_sub, ideal_iff_lem_4, ideal_iff_lem_4, h, sub_self]
  have matrix_linear_le_lem_250 : ∀ x y, f (x + y) = f x + f y := by
    intro x y
    show Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _ + Ideal.Quotient.mk _ _
    rw [← map_add]
    apply absDef_164
    rw [combinatorics_graph_eq_lem_3650, zmod_eq_lem_198, zmod_eq_lem_198, zmod_eq_lem_198]
  have hsurj : ∀ c, ∃ x, f x = c := by
    intro c
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact ⟨zmodDef_370 b (Y * N') t, absDef_164 _ _ (zmod_eq_lem_198 b _)⟩
  let s : 𝓞 L ⧸ T.𝔞 → convexMeasureDef_696 w.D (Y * N') := fun c => (hsurj c).choose
  have hs : ∀ c, f (s c) = c := fun c => (hsurj c).choose_spec
  have hsub : ∀ x y, f (x - y) = f x - f y := by
    intro x y
    rw [eq_sub_iff_add_eq, ← matrix_linear_le_lem_250, sub_add_cancel]
  have h0 : f 0 = 0 := by
    have h := hsub 0 0
    rwa [sub_self, sub_self] at h
  let K := {x : convexMeasureDef_696 w.D (Y * N') // f x = 0}
  have hG : ∀ (c : 𝓞 L ⧸ T.𝔞) (k : K), f (s c + k.1) = c := by
    intro c k
    rw [matrix_linear_le_lem_250, hs, k.2, add_zero]
  let G : (𝓞 L ⧸ T.𝔞) × K ≃ convexMeasureDef_696 w.D (Y * N') :=
    { toFun := fun p => s p.1 + p.2.1
      invFun := fun x => (f x, ⟨x - s (f x), by rw [hsub, hs, sub_self]⟩)
      left_inv := by
        rintro ⟨c, k⟩
        refine Prod.ext (hG c k) (Subtype.ext ?_)
        show s c + k.1 - s (f (s c + k.1)) = k.1
        rw [hG c k, add_sub_cancel_left]
      right_inv := by
        intro x
        show s (f x) + (x - s (f x)) = x
        rw [add_sub_cancel] }
  have h_abs_ne_zero_hyp : Nat.card (𝓞 L ⧸ T.𝔞) = Y := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, T.absNorm_eq]
  haveI : Finite (𝓞 L ⧸ T.𝔞) := Nat.finite_of_card_ne_zero (by rw [h_abs_ne_zero_hyp]; exact NeZero.ne Y)
  haveI : Finite K := Subtype.finite
  haveI : Nonempty K := ⟨⟨0, h0⟩⟩
  have h_step_hyp_36490 : Nat.card (convexMeasureDef_696 w.D (Y * N')) = (Y * N') ^ Fintype.card w.D := by
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card]
  have hK : Nat.card K = w.cardDef_12 Y N' := by
    have h := Nat.card_congr G
    rw [Nat.card_prod, h_abs_ne_zero_hyp, h_step_hyp_36490] at h
    unfold cardDef_12
    rw [← h, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (NeZero.ne Y))]
  haveI : NeZero (w.cardDef_12 Y N') := ⟨by rw [← hK]; exact Nat.card_pos.ne'⟩
  haveI := Fintype.ofFinite (𝓞 L ⧸ T.𝔞)
  haveI := Fintype.ofFinite K
  let zmodDef_270 : 𝓞 L ⧸ T.𝔞 ≃ ZMod Y :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_eq_nat_card, h_abs_ne_zero_hyp, Nat.card_zmod])
  let core_arithmetic_le_lem_5014 : K ≃ ZMod (w.cardDef_12 Y N') :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_eq_nat_card, hK, Nat.card_zmod])
  refine ⟨(zmodDef_270.prodCongr core_arithmetic_le_lem_5014).symm.trans G, ?_⟩
  intro a a' x x'
  rw [← Ideal.Quotient.eq]
  change f (s (zmodDef_270.symm a) + (core_arithmetic_le_lem_5014.symm x).1) = f (s (zmodDef_270.symm a') + (core_arithmetic_le_lem_5014.symm x').1) ↔ a = a'
  rw [hG, hG, Equiv.apply_eq_iff_eq]

def IsSuppAbsLePred (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] :
    ZMod Y × ZMod (w.cardDef_12 Y N') ≃ convexMeasureDef_696 w.D (Y * N') :=
  (T.mvpoly_poly_prop_of_scheme_lem_2 β N').choose

def artinGaloisDef_634 (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] : towerBound → convexMeasureDef_696 w.D (Y * N') :=
  fun o => T.IsSuppAbsLePred β N' (artinGaloisDef_50 Y 0 o, artinGaloisDef_50 (w.cardDef_12 Y N') 1 o)

def artinGaloisDef_460 (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] : towerBound → convexMeasureDef_696 w.D (Y * N') :=
  fun o => T.IsSuppAbsLePred β N' (artinGaloisDef_50 Y 0 o, artinGaloisDef_50 (w.cardDef_12 Y N') 2 o)

def U (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] : towerBound → 𝓞 L := w.artinGaloisDef_1058 β (T.artinGaloisDef_634 β N')

def U' (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] : towerBound → 𝓞 L := w.artinGaloisDef_1058 β (T.artinGaloisDef_460 β N')

open Classical in
def IsArtinGaloisLtPred22 (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] : towerBound → 𝓞 L := fun o =>
  if h : T.H ∣ (T.m₀ : 𝓞 L) * (T.U' β N' o - T.U β N' o) then h.choose else 0

def coreArithmeticDef_22 (l : Bool × 𝓞 L) : 𝓞 L := if l.1 then T.H + (T.m₀ : 𝓞 L) * l.2 else (T.m₀ : 𝓞 L) * l.2

def IsFinrankExistsPred28 (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (l : Bool × 𝓞 L) : towerBound → 𝓞 L := fun o =>
  (if l.1 then T.U' β N' o else T.U β N' o) + l.2 * T.IsArtinGaloisLtPred22 β N' o

def ConvexMeasureSitesNs (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (l : Bool × 𝓞 L) : towerBound → ℤ := fun o =>
  galoisDef L (T.IsFinrankExistsPred28 β N' l o)

def V (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] : Fin 2 → towerBound → 𝓞 L :=
  ![T.U β N', fun o => T.U' β N' o - T.U β N' o]

end ArtinGaloisNs2816

end CombinatoricsGraphNs232

end AnalyticZeroFree.Field.Quantitative
