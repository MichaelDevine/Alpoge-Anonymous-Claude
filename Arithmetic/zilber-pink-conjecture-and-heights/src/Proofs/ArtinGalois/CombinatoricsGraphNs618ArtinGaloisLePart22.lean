module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618PrimeZmodPrime
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois842
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureCard
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1760
public import Proofs.ArtinGalois.CombinatoricsGraphNs618WittSubspace102
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNePart4
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart29
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisMemPart6
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureLePart5
public import Proofs.CoreArithmetic.FieldRingArtinGaloisEq
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart45

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1608
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

theorem artin_galois_le_lem_270 {A B : towerBound → Prop} (h : ∀ o, A o → B o) : card_abs_prod_le_lem A ≤ card_abs_prod_le_lem B := by
  unfold card_abs_prod_le_lem
  exact measureReal_mono (fun o ho => h o ho)

theorem abs_le_lem_406 {A B C : towerBound → Prop} (h : ∀ o, A o → B o ∨ C o) : card_abs_prod_le_lem A ≤ card_abs_prod_le_lem B + card_abs_prod_le_lem C := by
  unfold card_abs_prod_le_lem
  calc CoreArithmeticInjNs2.real {o | A o} ≤ CoreArithmeticInjNs2.real ({o | B o} ∪ {o | C o}) := measureReal_mono (fun o ho => h o ho)
    _ ≤ CoreArithmeticInjNs2.real {o | B o} + CoreArithmeticInjNs2.real {o | C o} := measureReal_union_le _ _

def primeZmodDef_36 {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {n : ℕ} {v : ℤ} {h_step_hyp_41600 h_zmod_hyp_8 : towerBound → ZMod (p ^ n)}
    {I₀ : Finset CombinatoricsGraphNs16} {L L' : towerBound → ℤ} {η η' : ℝ} (M : ConvexMeasureNs1686 W n v h_step_hyp_41600 h_zmod_hyp_8 I₀ L L' η) (h : η ≤ η') :
    ConvexMeasureNs1686 W n v h_step_hyp_41600 h_zmod_hyp_8 I₀ L L' η' :=
  { M with sum_ne_zero_of_abs_lem := M.sum_ne_zero_of_abs_lem.trans h, mvpoly_poly_val_iff_lem_2 := M.mvpoly_poly_val_iff_lem_2.trans h, val_fld_1936 := M.val_fld_1936.trans h }

theorem zmod_eq_lem_898 (p n : ℕ) [NeZero p] (y : ZMod (p ^ (n + 1))) :
    (p : ZMod (p ^ (n + 1))) * ((((y.val : ℕ) : ZMod (p ^ n)).val : ℕ) : ZMod (p ^ (n + 1))) =
      (p : ZMod (p ^ (n + 1))) * y := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← ZMod.natCast_zmod_val y, ← Nat.mod_add_div y.val (p ^ n)]
  have h0 : (p : ZMod (p ^ (n + 1))) * ((p ^ n : ℕ) : ZMod (p ^ (n + 1))) = 0 := by
    rw [← Nat.cast_mul, ← pow_succ', ZMod.natCast_self]
  rw [Nat.cast_add, Nat.cast_mul, mul_add, ← mul_assoc, h0, zero_mul, add_zero]

theorem zmod_eq_lem_352 (p n : ℕ) [NeZero p] (a y : ZMod (p ^ (n + 1))) (v : ℤ) :
    (((a + (v : ZMod (p ^ (n + 1))) * y).val : ℕ) : ZMod (p ^ n)) - (v : ZMod (p ^ n)) * ((y.val : ℕ) : ZMod (p ^ n)) =
      ((a.val : ℕ) : ZMod (p ^ n)) := by
  have hd : p ^ n ∣ p ^ (n + 1) := pow_dvd_pow p (Nat.le_succ n)
  simp only [ZMod.natCast_val]
  rw [ZMod.cast_add hd, ZMod.cast_mul hd, ZMod.cast_intCast hd]
  ring

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1608

namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 AnalyticZeroFree.Field

namespace CombinatoricsGraphNs232.ArtinGaloisNs2816
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {Y : ℕ} {ζ : ℝ}
  (T : w.ArtinGaloisNs2816 ω Y ζ)


theorem artin_galois_prop_of_prime_zmod_lem_24 (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] {S : ℝ} {P : Nat.Primes} {n : ℕ}
    (hIn : w.ArtinGaloisNs846 ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) (hY : 2 ≤ Y) (hN : 2 ≤ N') (h_step_hyp_31808 : Y < (P : ℕ))
    (h_step_hyp_49020 : (P : ℕ) ≤ 2 * Y) (hQ : (P : ℕ) ^ (n + 1) ≤ Y * N') (hS : 100 ≤ S) (hc : w.artinGaloisDef_1328 ^ 10 ≤ S)
    (hζ : ζ ≤ S⁻¹ ^ 300) {E : Fin 2 → towerBound → ZMod ((P : ℕ) ^ n)}
    (hE : w.CombinatoricsGraphNs150 P n (CoreArithmeticNs2884.IsPrimeSumPrimeLePred P n N') E (T.V β N')) (hτ : w.cardDef_68 S P n Y N' ≤ 1) {u : 𝓞 L}
    (hu : NumberField.house (u : L) ≤ 3 * w.artinGaloisDef_1328 ^ 2 * w.artinGaloisDef_842 Y S) :
    Nonempty (ConvexMeasureNs1686 (w.core P).W' n (T.idealIdealDef P n (false, u)) (E 0) (T.primeZmodPrimeDef_2 P n (E 1)) (w.artinGaloisDef_768 Y N')
      (T.ConvexMeasureSitesNs β N' (false, u)) (T.ConvexMeasureSitesNs β N' (true, u + T.u P)) (w.logDef_14 S P n Y N')) := by
  classical
  have h_step_hyp_36616 : P ∈ w.IsMultiplicativeSpectrumPoint := hIn hP
  have hP0 : 0 < (P : ℕ) := P.2.pos
  haveI : NeZero (P : ℕ) := ⟨hP0.ne'⟩
  have h_lt_hyp_742 : 0 < (P : ℕ) ^ (n + 1) := pow_pos hP0 _
  have h_le_hyp_11368 : 1 ≤ Y := by omega
  obtain ⟨c₁, hc₁⟩ : ∃ c, c = Y * N' / (P : ℕ) ^ (n + 1) := ⟨_, rfl⟩
  have h_lt_hyp_76 : 0 < c₁ := hc₁ ▸ Nat.div_pos hQ h_lt_hyp_742
  haveI : NeZero c₁ := ⟨h_lt_hyp_76.ne'⟩
  have hcle : c₁ * (P : ℕ) ^ (n + 1) ≤ Y * N' := hc₁ ▸ Nat.div_mul_le_self _ _
  have hd : 1 ≤ Fintype.card w.D := Fintype.card_pos_iff.mpr (w.matrix_linear_eq_of_mvpoly_poly_lem β).index_nonempty
  obtain ⟨ρ', h_step_hyp_48996, tensorLiouvilleDef_188, iN, matrix_linear_eq_zero_lem_1628, h_step_hyp_51786⟩ := ArtinGaloisNs722.supp_abs_exists_lem w β h_step_hyp_36616 n c₁
  obtain ⟨SchemesCurvesNs922, h_step_hyp_39566⟩ : ∃ f : towerBound → 𝓞 L, f = T.IsFinrankExistsPred28 β N' (false, u) := ⟨_, rfl⟩
  obtain ⟨Lt, h_le_hyp_12380⟩ : ∃ f : towerBound → 𝓞 L, f = T.IsFinrankExistsPred28 β N' (true, u + T.u P) := ⟨_, rfl⟩
  have h_step_hyp_51636 : ∀ (l : Bool × 𝓞 L) (o : towerBound),
      T.IsFinrankExistsPred28 β N' l (extend_2 (w.artinGaloisDef_768 Y N') (IsPrimeLePred116 (w.artinGaloisDef_768 Y N') o)) = T.IsFinrankExistsPred28 β N' l o := by
    intro l o
    exact (galoisDef L).injective (T.artin_galois_prop_lem_3050 β hY hN l _ o (convex_measure_eq_lem_3582 _ _))
  obtain ⟨finrankDef_12, h_finrank_le_hyp_74⟩ : ∃ f : 𝓞 L → convexMeasureDef_696 w.D (c₁ * (P : ℕ) ^ (n + 1)),
      f = zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (c₁ * (P : ℕ) ^ (n + 1)) := ⟨_, rfl⟩
  have hiv : ∀ z : 𝓞 L, (∀ j, 0 ≤ (w.matrix_linear_eq_of_mvpoly_poly_lem β).repr z j ∧
      (w.matrix_linear_eq_of_mvpoly_poly_lem β).repr z j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) → core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (finrankDef_12 z) = z := by
    intro z hz
    refine (w.matrix_linear_eq_of_mvpoly_poly_lem β).ext_elem fun j => ?_
    rw [AnalyticZeroFree.Field.artin_galois_eq_lem_6138, h_finrank_le_hyp_74]
    simp only [zmodDef_370]
    rw [ZMod.val_intCast]
    exact Int.emod_eq_of_lt (hz j).1 (hz j).2
  obtain ⟨ArtinGaloisNs912, h_norm_le_hyp_36⟩ : ∃ f : 𝓞 L → ρ', f = fun z => (matrix_linear_eq_zero_lem_1628.symm (finrankDef_12 z)).2 := ⟨_, rfl⟩
  have h_exp_eq_hyp_4 : ∀ z : 𝓞 L, (∀ j, 0 ≤ (w.matrix_linear_eq_of_mvpoly_poly_lem β).repr z j ∧
      (w.matrix_linear_eq_of_mvpoly_poly_lem β).repr z j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) → matrix_linear_eq_zero_lem_1628 (w.matrix_linear_exists_lem_470 P (n + 1) z, ArtinGaloisNs912 z) = finrankDef_12 z := by
    intro z hz
    have h := h_step_hyp_51786 (matrix_linear_eq_zero_lem_1628.symm (finrankDef_12 z)).1 (matrix_linear_eq_zero_lem_1628.symm (finrankDef_12 z)).2
    rw [Prod.mk.eta, Equiv.apply_symm_apply, hiv z hz] at h
    rw [h, h_norm_le_hyp_36]
    exact Equiv.apply_symm_apply matrix_linear_eq_zero_lem_1628 (finrankDef_12 z)
  obtain ⟨dec, h_step_hyp_3010⟩ : ∃ f : ZMod ((P : ℕ) ^ (n + 1)) × ρ' → ℤ,
      f = fun ar => galoisDef L (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (matrix_linear_eq_zero_lem_1628 ar)) := ⟨_, rfl⟩
  have h_step_hyp_29558 : ∀ z : 𝓞 L, (∀ j, 0 ≤ (w.matrix_linear_eq_of_mvpoly_poly_lem β).repr z j ∧
      (w.matrix_linear_eq_of_mvpoly_poly_lem β).repr z j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) → dec (w.matrix_linear_exists_lem_470 P (n + 1) z, ArtinGaloisNs912 z) = galoisDef L z := by
    intro z hz
    rw [h_step_hyp_3010]
    simp only
    rw [h_exp_eq_hyp_4 z hz, hiv z hz]
  have h_exists_hyp_268 : Function.Injective dec := by
    intro a b h
    rw [h_step_hyp_3010] at h
    exact matrix_linear_eq_zero_lem_1628.injective (AnalyticZeroFree.Field.inj_eq_lem_170 (w.matrix_linear_eq_of_mvpoly_poly_lem β) ((galoisDef L).injective h))
  have h_step_hyp_9048 : ∀ o, w.matrix_linear_exists_lem_470 P (n + 1) (Lt o) = w.matrix_linear_exists_lem_470 P (n + 1) (SchemesCurvesNs922 o) +
      ((P : ℕ) : ZMod ((P : ℕ) ^ (n + 1))) *
        ((((T.mvpolyPolyIdealDef_200 β N' P n o).val : ℕ) : ZMod ((P : ℕ) ^ n)).val : ZMod ((P : ℕ) ^ (n + 1))) := by
    intro o
    rw [ArtinGaloisNs1608.zmod_eq_lem_898, h_le_hyp_12380, h_step_hyp_39566, T.zmod_eq_lem_228 β hIn hP hn, T.zmod_eq_lem_228 β hIn hP hn, T.zmod_eq_lem_774 hIn hP hn]
    ring
  obtain ⟨good, h_step_hyp_58940⟩ : ∃ g : towerBound → Prop, g = fun o => ∀ j,
      (0 ≤ (w.matrix_linear_eq_of_mvpoly_poly_lem β).repr (SchemesCurvesNs922 o) j ∧ (w.matrix_linear_eq_of_mvpoly_poly_lem β).repr (SchemesCurvesNs922 o) j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) ∧
      (0 ≤ (w.matrix_linear_eq_of_mvpoly_poly_lem β).repr (Lt o) j ∧ (w.matrix_linear_eq_of_mvpoly_poly_lem β).repr (Lt o) j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) :=
    ⟨_, rfl⟩
  obtain ⟨φ, h_step_hyp_7710⟩ : ∃ f : ((m : w.artinGaloisDef_768 Y N') → Fin (ConvexMeasureTypeclass.size (m : CombinatoricsGraphNs16))) →
      ZMod ((P : ℕ) ^ (n + 1)) × ZMod ((P : ℕ) ^ n) × ρ' × ρ',
      f = fun x => (w.matrix_linear_exists_lem_470 P (n + 1) (SchemesCurvesNs922 (extend_2 _ x)),
        (((T.mvpolyPolyIdealDef_200 β N' P n (extend_2 _ x)).val : ℕ) : ZMod ((P : ℕ) ^ n)),
        ArtinGaloisNs912 (SchemesCurvesNs922 (extend_2 _ x)), ArtinGaloisNs912 (Lt (extend_2 _ x))) := ⟨_, rfl⟩
  obtain ⟨ArtinGaloisNs636, h_eq_hyp_7670⟩ : ∃ G : Set ((m : w.artinGaloisDef_768 Y N') → Fin (ConvexMeasureTypeclass.size (m : CombinatoricsGraphNs16))),
      G = {x | good (extend_2 _ x)} := ⟨_, rfl⟩
  have h_mem_hyp_2360 : ∀ x ∈ ArtinGaloisNs636, ∀ j,
      (0 ≤ (w.matrix_linear_eq_of_mvpoly_poly_lem β).repr (SchemesCurvesNs922 (extend_2 _ x)) j ∧
        (w.matrix_linear_eq_of_mvpoly_poly_lem β).repr (SchemesCurvesNs922 (extend_2 _ x)) j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) ∧
      (0 ≤ (w.matrix_linear_eq_of_mvpoly_poly_lem β).repr (Lt (extend_2 _ x)) j ∧
        (w.matrix_linear_eq_of_mvpoly_poly_lem β).repr (Lt (extend_2 _ x)) j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) := by
    intro x hx
    rw [h_eq_hyp_7670, Set.mem_setOf_eq, h_step_hyp_58940] at hx
    exact hx
  have hφ : Set.InjOn φ ArtinGaloisNs636 := by
    intro x hx x' hx' h
    have hx1 := h_mem_hyp_2360 x hx
    have hx2 := h_mem_hyp_2360 x' hx'
    rw [h_step_hyp_7710] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have h_step_hyp_7362 : SchemesCurvesNs922 (extend_2 _ x) = SchemesCurvesNs922 (extend_2 _ x') := by
      apply (galoisDef L).injective
      rw [← h_step_hyp_29558 _ (fun j => (hx1 j).1), ← h_step_hyp_29558 _ (fun j => (hx2 j).1), h1, h3]
    have h_step_hyp_33410 : Lt (extend_2 _ x) = Lt (extend_2 _ x') := by
      apply (galoisDef L).injective
      rw [← h_step_hyp_29558 _ (fun j => (hx1 j).2), ← h_step_hyp_29558 _ (fun j => (hx2 j).2), h_step_hyp_9048, h_step_hyp_9048, h1, h2, h4]
    rw [h_step_hyp_39566] at h_step_hyp_7362
    rw [h_le_hyp_12380] at h_step_hyp_33410
    have := ArtinGaloisNs478.artin_galois_eq_of_prime_lem_100 T β hY hN hP u h_step_hyp_7362 h_step_hyp_33410
    rwa [convex_measure_eq_lem_3582, convex_measure_eq_lem_3582] at this
  obtain ⟨ℓ, h_step_hyp_52982⟩ : ∃ f : ((m : w.artinGaloisDef_768 Y N') → Fin (ConvexMeasureTypeclass.size (m : CombinatoricsGraphNs16))) → ℤ,
      f = fun x => galoisDef L (SchemesCurvesNs922 (extend_2 _ x)) := ⟨_, rfl⟩
  obtain ⟨val_fld_2370, h_step_hyp_61264⟩ : ∃ f : ((m : w.artinGaloisDef_768 Y N') → Fin (ConvexMeasureTypeclass.size (m : CombinatoricsGraphNs16))) → ℤ,
      f = fun x => galoisDef L (Lt (extend_2 _ x)) := ⟨_, rfl⟩
  have hℓ : ∀ x ∈ ArtinGaloisNs636, ℓ x = dec ((φ x).1, (φ x).2.2.1) := by
    intro x hx
    rw [h_step_hyp_52982, h_step_hyp_7710]
    exact (h_step_hyp_29558 _ fun j => (h_mem_hyp_2360 x hx j).1).symm
  have h_le_hyp_8414 : ∀ x ∈ ArtinGaloisNs636, val_fld_2370 x = dec ((φ x).1 + ((P : ℕ) : ZMod ((P : ℕ) ^ (n + 1))) *
      (((φ x).2.1.val : ℕ) : ZMod ((P : ℕ) ^ (n + 1))), (φ x).2.2.2) := by
    intro x hx
    rw [h_step_hyp_61264, h_step_hyp_7710]
    simp only
    rw [← h_step_hyp_9048]
    exact (h_step_hyp_29558 _ fun j => (h_mem_hyp_2360 x hx j).2).symm
  have h_eq_hyp_8436 := ArtinGaloisNs1462.card_eq_of_galois_lem w hY hN
  have hcard : Fintype.card (ZMod ((P : ℕ) ^ (n + 1)) × ZMod ((P : ℕ) ^ n) × ρ' × ρ') ≤
      Fintype.card ((m : w.artinGaloisDef_768 Y N') → Fin (ConvexMeasureTypeclass.size (m : CombinatoricsGraphNs16))) := by
    have hr : Fintype.card ρ' * (P : ℕ) ^ (n + 1) = (c₁ * (P : ℕ) ^ (n + 1)) ^ Fintype.card w.D := by
      have h := Fintype.card_congr matrix_linear_eq_zero_lem_1628
      rw [Fintype.card_prod, ZMod.card, CombinatoricsGraphNs232.card_le_lem_32] at h
      rw [mul_comm]
      exact h
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card, h_eq_hyp_8436]
    exact ArtinGaloisNs1462.artin_galois_le_lem_2628 hd h_le_hyp_11368 h_step_hyp_31808 hr hcle
  have ArtinGaloisNs3144 := T.artin_galois_prop_of_zmod_lem β hIn hP hn hE
  have h_step_hyp_59994 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (E 0) (T.primeZmodPrimeDef_2 P n (E 1))) := by
    have := convex_measure_eq_lem_4042 ArtinGaloisNs3144.1 (piFinTwoEquiv fun _ => ZMod ((P : ℕ) ^ n))
    exact this
  have h_step_hyp_3664 : ∀ (i : Fin 2) (o : towerBound),
      T.IsPrimePrimeLePred β N' P n i (extend_2 (w.artinGaloisDef_768 Y N') (IsPrimeLePred116 (w.artinGaloisDef_768 Y N') o)) = T.IsPrimePrimeLePred β N' P n i o :=
    fun i o => convex_measure_eq_lem_7540 (T.artin_galois_prop_lem_92 β hY hN i) o
  have h_eq_hyp_4374 : card_abs_prod_le_lem (fun o => (E 0 o, T.primeZmodPrimeDef_2 P n (E 1) o) ≠
      ((((φ (IsPrimeLePred116 (w.artinGaloisDef_768 Y N') o)).1.val : ℕ) : ZMod ((P : ℕ) ^ n)) -
        ((T.idealIdealDef P n (false, u) : ℤ) : ZMod ((P : ℕ) ^ n)) * (φ (IsPrimeLePred116 (w.artinGaloisDef_768 Y N') o)).2.1,
        (φ (IsPrimeLePred116 (w.artinGaloisDef_768 Y N') o)).2.1)) ≤ 2 * CoreArithmeticNs2884.IsPrimeSumPrimeLePred P n N' := by
    have h0 := ArtinGaloisNs3144.2 0
    have h1 := ArtinGaloisNs3144.2 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h0 h1
    calc _ ≤ card_abs_prod_le_lem (fun o => E 0 o ≠ matrixLinearDef_666 ((P : ℕ) ^ n) (T.IsPrimePrimeLePred β N' P n 0) o) +
          card_abs_prod_le_lem (fun o => T.primeZmodPrimeDef_2 P n (E 1) o ≠ matrixLinearDef_666 ((P : ℕ) ^ n) (T.IsPrimePrimeLePred β N' P n 1) o) := by
          apply ArtinGaloisNs1608.abs_le_lem_406
          intro o ho
          by_contra coeff_ne_zero_of_val_lem
          push_neg at coeff_ne_zero_of_val_lem
          apply ho
          rw [coeff_ne_zero_of_val_lem.1, coeff_ne_zero_of_val_lem.2, h_step_hyp_7710]
          simp only [matrixLinearDef_666]
          rw [← h_step_hyp_3664 0 o, ← h_step_hyp_3664 1 o]
          simp only [CombinatoricsGraphNs232.ArtinGaloisNs2816.IsPrimePrimeLePred, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Int.cast_natCast]
          rw [h_step_hyp_39566, T.zmod_eq_lem_228 β hIn hP hn, ArtinGaloisNs1608.zmod_eq_lem_352]
      _ ≤ CoreArithmeticNs2884.IsPrimeSumPrimeLePred P n N' + CoreArithmeticNs2884.IsPrimeSumPrimeLePred P n N' := add_le_add h0 h1
      _ = 2 * CoreArithmeticNs2884.IsPrimeSumPrimeLePred P n N' := by ring
  have h_eq_hyp_2926 : card_abs_prod_le_lem (fun o => IsPrimeLePred116 (w.artinGaloisDef_768 Y N') o ∉ ArtinGaloisNs636) ≤
      2 * Fintype.card w.D * (2 * (4 * w.artinGaloisDef_1328 ^ 7 * S⁻¹ ^ 200) + ((P : ℕ) ^ (n + 1) : ℕ) / ((Y : ℝ) * N')) := by
    have hb := ArtinGaloisNs3164.artin_galois_le_of_abs_lem_4 T β hY hN h_lt_hyp_742 hQ (t := 4 * w.artinGaloisDef_1328 ^ 7 * S⁻¹ ^ 200) (u := u)
      (u' := u + T.u P) (fun o j => ArtinGaloisNs1616.abs_le_of_prime_lem_6 T β hP hY hN hS hζ hu o j)
    rw [← hc₁] at hb
    refine le_trans (ArtinGaloisNs1608.artin_galois_le_lem_270 ?_) hb
    intro o ho hg
    apply ho
    rw [h_eq_hyp_7670, Set.mem_setOf_eq, h_step_hyp_58940, h_step_hyp_39566, h_le_hyp_12380]
    beta_reduce
    rw [h_step_hyp_51636, h_step_hyp_51636]
    exact hg
  have h_step_hyp_15398 : 0 ≤ CoreArithmeticNs2884.IsPrimeSumPrimeLePred P n N' := by unfold CoreArithmeticNs2884.IsPrimeSumPrimeLePred; positivity
  have h_le_hyp_3706 : 4 * CoreArithmeticNs2884.IsPrimeSumPrimeLePred P n N' + 2 * card_abs_prod_le_lem (fun o => IsPrimeLePred116 (w.artinGaloisDef_768 Y N') o ∉ ArtinGaloisNs636) ≤ w.cardDef_68 S P n Y N' := by
    unfold CombinatoricsGraphNs232.cardDef_68
    push_cast at h_eq_hyp_2926 ⊢
    nlinarith [h_eq_hyp_2926]
  have hτ' : 4 * CoreArithmeticNs2884.IsPrimeSumPrimeLePred P n N' + 2 * card_abs_prod_le_lem (fun o => IsPrimeLePred116 (w.artinGaloisDef_768 Y N') o ∉ ArtinGaloisNs636) ≤ 1 := h_le_hyp_3706.trans hτ
  obtain ⟨M⟩ := GeneralPosition.convex_measure_prop_of_card_zmod_lem_40 (w.core P).W' h_step_hyp_59994 φ hφ hcard ℓ val_fld_2370 dec h_exists_hyp_268 hℓ h_le_hyp_8414 (T.idealIdealDef P n (false, u)) h_step_hyp_15398 h_eq_hyp_4374 hτ'
  have hf1 : (fun o => ℓ (IsPrimeLePred116 (w.artinGaloisDef_768 Y N') o)) = T.ConvexMeasureSitesNs β N' (false, u) := by
    funext o
    rw [h_step_hyp_52982, h_step_hyp_39566]
    beta_reduce
    rw [h_step_hyp_51636]
    rfl
  have hf2 : (fun o => val_fld_2370 (IsPrimeLePred116 (w.artinGaloisDef_768 Y N') o)) = T.ConvexMeasureSitesNs β N' (true, u + T.u P) := by
    funext o
    rw [h_step_hyp_61264, h_le_hyp_12380]
    beta_reduce
    rw [h_step_hyp_51636]
    rfl
  rw [hf1, hf2] at M
  refine ⟨ArtinGaloisNs1608.primeZmodDef_36 M ?_⟩
  have hM1 : 1 ≤ w.cardDef_12 Y N' := by
    unfold CombinatoricsGraphNs232.cardDef_12
    rw [Nat.one_le_div_iff (by omega)]
    calc Y ≤ Y * N' := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ (Y * N') ^ Fintype.card w.D := Nat.le_self_pow (by omega) _
  unfold CombinatoricsGraphNs232.logDef_14
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply ArtinGaloisNs1462.convex_measure_le_lem_802 (by have := convex_measure_le_lem_3616 (fun o => IsPrimeLePred116 (w.artinGaloisDef_768 Y N') o ∉ ArtinGaloisNs636); positivity) h_le_hyp_3706
  · have := Real.log_natCast_nonneg (Fintype.card ((m : w.artinGaloisDef_768 Y N') → Fin (ConvexMeasureTypeclass.size (m : CombinatoricsGraphNs16))))
    linarith
  · rw [h_eq_hyp_8436]
    linarith [ArtinGaloisNs1462.log_card_le_lem_154 h_le_hyp_11368 hM1]

end CombinatoricsGraphNs232.ArtinGaloisNs2816

end AnalyticZeroFree.Field.Quantitative
