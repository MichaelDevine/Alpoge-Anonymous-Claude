module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace53
public import Proofs.MvPolynomial.MvpolyFinsetCardLe8
public import Proofs.MvPolynomial.MvpolyFinsetCardNeZero
public import Proofs.MvPolynomial.MvpolyMatrixDetEq36
import Proofs.MvPolynomial.MvpolyMatrixDet143
import Proofs.Norm.NormMod3

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial aux_sym_5167.V.aux_sym_7037

namespace AuxNs2489

private theorem aeval_eq_of_mvpoly_ring_hom_lem_22 {R A B σ : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (φ : A →+* B) (hφ : ∀ r, φ (algebraMap R A r) = algebraMap R B r)
    (g : σ → A) (P : MvPolynomial σ R) : φ (aeval g P) = aeval (fun s => φ (g s)) P := by
  rw [map_aeval, show φ.comp (algebraMap R A) = algebraMap R B from RingHom.ext hφ]
  rfl

theorem localization_alg_hom_of_finset_lem {ι F : Type} [Field F] (T : Finset ι) (x : ι → F)
    (w : ι → MvPowerSeries T F)
    (h_step_41654 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t) :
    AlgebraicIndependent F (fun t : T => algebraMap _ (FractionRing (MvPowerSeries T F)) (w t)) := by
  set K := FractionRing (MvPowerSeries T F)
  have hinj : Function.Injective (algebraMap (MvPowerSeries T F) K) := IsFractionRing.injective _ _
  rw [algebraicIndependent_iff]
  intro P hP
  have aux_sym_5060 : aeval (fun t : T => algebraMap _ K (w t)) P = algebraMap _ K (aeval (fun t : T => w t) P) :=
    (aeval_eq_of_mvpoly_ring_hom_lem_22 (algebraMap _ K) (fun r => (IsScalarTower.algebraMap_apply F _ K r).symm) _ P).symm
  rw [aux_sym_5060, map_eq_zero_iff _ hinj] at hP
  simp only [h_step_41654] at hP
  set Q : MvPolynomial T F := aeval (fun t : T => C (x t) + X t) P with h_step_49587
  have hQ : MvPolynomial.coeToMvPowerSeries.ringHom Q =
      aeval (fun t : T => algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t) P := by
    rw [h_step_49587, aeval_eq_of_mvpoly_ring_hom_lem_22 _ (fun r => by simp [MvPowerSeries.algebraMap_apply])]
    refine congrArg (fun g => aeval g P) (funext fun t => ?_)
    simp [MvPowerSeries.algebraMap_apply]
  rw [hP, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_eq_zero_iff] at hQ
  have hshift := aeval_eq_of_mvpoly_ring_hom_lem_22 (R := F)
    (aeval (fun t : T => (X t - C (x t) : MvPolynomial T F))).toRingHom
    (fun r => by simp) (fun t : T => (C (x t) + X t : MvPolynomial T F)) P
  rw [← h_step_49587, hQ, map_zero] at hshift
  simpa using hshift.symm

theorem aux_sym_6781 {E K τ : Type} [Field E] [CharZero E] [Field K] [Algebra E K] {y : τ → K}
    (hy : AlgebraicIndependent E y) {g : ℕ} {x : K} (hx : aux_sym_9536 g y x) :
    IsAlgebraic (Algebra.adjoin E (Set.range y)) x := by
  obtain ⟨H, h_step_8519, -, hH⟩ := hx
  refine not_not.mp fun h => h_step_8519 ?_
  have hind := (hy.option_iff_transcendental x).mpr h
  refine MvPolynomial.map_injective (algebraMap ℤ E) (RingHom.injective_int _) (hind ?_)
  rw [aeval_map_algebraMap, map_zero, map_zero]
  exact hH

private theorem aux_le_lem_2899 (w : ℕ → ℕ) (j m : ℕ) :
    m ≤ (AuxNs4389.aux_sym_7037.auxDef_10971 w)^[j] m :=
  Function.id_le_iterate_of_id_le (fun m => le_max_left m _) j m

theorem aux_le_lem_2123 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b + 2 ≤ G b :=
  le_trans (Nat.le_self_pow (by omega) (b + 2)) (hG.2 b)

theorem aux_lem_22474 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b ≤ G b :=
  le_trans (by omega) (aux_le_lem_2123 hG b)

theorem aux_le_lem_532 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (j b : ℕ) :
    (AuxNs4389.aux_sym_7037.auxDef_10971 fun M => G (max (G^[51] M) (G (G^[51] M))))^[j] b ≤ G^[54 * j] b := by
  have aux_sym_8526 := aux_lem_22474 hG
  have aux_sym_5406 : ∀ b, (b + 1) ^ (b + 1) ≤ G b := fun b =>
    le_trans (le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) (by omega))) (hG.2 b)
  have hS : ∀ n b, G (G^[n] b) = G^[n + 1] b := fun n b => (Function.iterate_succ_apply' G n b).symm
  have h_step_43166 : ∀ M, AuxNs4389.aux_sym_7037.auxDef_10971 (fun M => G (max (G^[51] M) (G (G^[51] M)))) M ≤
      G^[54] M := by
    intro M
    have hw : G (max (G^[51] M) (G (G^[51] M))) = G^[53] M := by
      rw [max_eq_right (aux_sym_8526 _), hS, hS]
    simp only [AuxNs4389.aux_sym_7037.auxDef_10971, AuxNs4389.aux_sym_7037.auxDef_7396, hw]
    refine max_le (Function.id_le_iterate_of_id_le aux_sym_8526 54 M) ?_
    exact (aux_sym_5406 _).trans (hS 53 M).le
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', show 54 * (j + 1) = 54 + 54 * j by ring, Function.iterate_add_apply]
    exact (h_step_43166 _).trans ((hG.1.iterate 54) ih)

theorem aux_le_lem_3513 {G G' : ℕ → ℕ} (aux_sym_5952 : AuxNs156 1 G G') (g j : ℕ) (hj : j ≤ g + 1) :
    G^[50] (G ((AuxNs4389.aux_sym_7037.auxDef_10971 fun M => G (max (G^[51] M) (G (G^[51] M))))^[j] (g + 1))) ≤
      G' g := by
  have hG := aux_sym_5952.1
  have aux_sym_8526 := aux_lem_22474 hG
  have h_step_34109 : aux_sym_1727 G g ≤ G' g := by simpa using aux_sym_5952.2 g
  refine le_trans ?_ h_step_34109
  have hmono := fun n => hG.1.iterate n
  have h_step_40890 : 52 + 54 * j ≤ G^[99] g := by
    have hy : g + 2 ≤ G g := aux_le_lem_2123 hG g
    have h4 : (G g + 2) ^ 4 ≤ G (G g) :=
      le_trans (Nat.pow_le_pow_right (by omega) (by omega)) (hG.2 (G g))
    have h_step_504 : 64 ≤ (G g + 2) ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 4 ≤ G g + 2 by omega) 3)
    have he : (G g + 2) ^ 4 = (G g + 2) ^ 3 * (G g + 2) := pow_succ _ _
    have h_step_46925 : G^[2] g ≤ G^[99] g := Function.monotone_iterate_of_id_le aux_sym_8526 (by norm_num : 2 ≤ 99) g
    have h2 : G^[2] g = G (G g) := rfl
    have hm := Nat.mul_le_mul_right (G g + 2) h_step_504
    nlinarith
  calc G^[50] (G ((AuxNs4389.aux_sym_7037.auxDef_10971 fun M => G (max (G^[51] M) (G (G^[51] M))))^[j] (g + 1)))
      = G^[51] ((AuxNs4389.aux_sym_7037.auxDef_10971 fun M => G (max (G^[51] M) (G (G^[51] M))))^[j] (g + 1)) :=
        (Function.iterate_succ_apply G 50 _).symm
    _ ≤ G^[51] (G^[54 * j] (g + 1)) := hmono 51 (aux_le_lem_532 hG j _)
    _ ≤ G^[51] (G^[54 * j] (G g)) := hmono 51 (hmono _ (le_trans (by omega) (aux_le_lem_2123 hG g)))
    _ = G^[51 + 54 * j + 1] g := by rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one]
    _ ≤ G^[G^[99] g] g := Function.monotone_iterate_of_id_le aux_sym_8526 (by omega) g

theorem aeval_iff_of_mvpoly_alg_hom_lem_4 {R A B σ : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A]
    [Algebra R B] (f : A →ₐ[R] B) (hf : Function.Injective f) (v : σ → A) (q : MvPolynomial σ R) :
    aeval (fun i => f (v i)) q = 0 ↔ aeval v q = 0 := by
  rw [← comp_aeval_apply, map_eq_zero_iff f hf]

theorem aeval_eq_of_mvpoly_lem_9 {σ E B : Type*} [CommRing E] [CommRing B] [Algebra E B] (v : σ → B)
    (f : MvPolynomial σ ℤ) : aeval v (map (algebraMap ℤ E) f) = aeval v f :=
  aeval_map_algebraMap E v f

theorem aeval_eq_of_mvpoly_lem_30 {σ B : Type*} [CommRing B] (P Q : Algebra ℤ B) (v : σ → B) (f : MvPolynomial σ ℤ) :
    @aeval ℤ B σ _ _ P v f = @aeval ℤ B σ _ _ Q v f := by
  have : P = Q := Algebra.algebra_ext P Q fun r =>
    (eq_intCast (@algebraMap ℤ B _ _ P) r).trans (eq_intCast (@algebraMap ℤ B _ _ Q) r).symm
  subst this
  rfl

def intermediateFieldDef_14 (E : Type) {K ι : Type} [Field E] [Field K] [Algebra E K] (w : ι → K) :
    ι → AlgebraicClosure (IntermediateField.adjoin E (Set.range w)) :=
  fun l => IsScalarTower.toAlgHom E (IntermediateField.adjoin E (Set.range w))
    (AlgebraicClosure (IntermediateField.adjoin E (Set.range w)))
    ⟨w l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩

theorem aeval_iff_of_mvpoly_lem_21 {E K ι : Type} [Field E] [Field K] [Algebra E K] (w : ι → K)
    (q : MvPolynomial ι E) : aeval (intermediateFieldDef_14 E w) q = 0 ↔ aeval w q = 0 := by
  let L := IntermediateField.adjoin E (Set.range w)
  let aux_sym_2901 : ι → L := fun l => ⟨w l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩
  exact (aeval_iff_of_mvpoly_alg_hom_lem_4 (IsScalarTower.toAlgHom E L (AlgebraicClosure L)) (algebraMap L _).injective aux_sym_2901 q).trans
    (aeval_iff_of_mvpoly_alg_hom_lem_4 L.val Subtype.val_injective aux_sym_2901 q).symm

theorem of_finset_lem_123 {E K ι : Type} [Field E] [Field K] [Algebra E K] (w : ι → K)
    (T : Finset ι) (hind : AlgebraicIndependent E fun t : T => intermediateFieldDef_14 E w t)
    (halg : ∀ l, IsAlgebraic (Algebra.adjoin E (Set.range fun t : T => intermediateFieldDef_14 E w t)) (intermediateFieldDef_14 E w l)) :
    IsTranscendenceBasis E fun t : T => intermediateFieldDef_14 E w t := by
  let L := IntermediateField.adjoin E (Set.range w)
  let Ω := AlgebraicClosure L
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic, ← IntermediateField.isAlgebraic_adjoin_iff_top]
  refine ⟨hind, ?_⟩
  set aux_sym_4831 := IntermediateField.adjoin E (Set.range fun t : T => intermediateFieldDef_14 E w t)
  have h_step_29748 : ∀ l, IsIntegral aux_sym_4831 (intermediateFieldDef_14 E w l) := fun l =>
    (IntermediateField.isAlgebraic_adjoin_iff.2 (halg l)).isIntegral
  set N := IntermediateField.adjoin aux_sym_4831 (Set.range (intermediateFieldDef_14 E w))
  haveI hN : Algebra.IsAlgebraic aux_sym_4831 N :=
    IntermediateField.isAlgebraic_adjoin (by rintro _ ⟨l, rfl⟩; exact h_step_29748 l)
  have hψ : ∀ y : L, algebraMap L Ω y ∈ N := by
    rintro ⟨y, hy⟩
    refine IntermediateField.adjoin_induction (F := E) (s := Set.range w)
      (p := fun y hy => algebraMap L Ω ⟨y, hy⟩ ∈ N) ?_ ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨l, rfl⟩
      exact IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩
    · intro r
      show algebraMap L Ω (algebraMap E L r) ∈ N
      rw [← IsScalarTower.algebraMap_apply]
      exact N.algebraMap_mem ⟨algebraMap E Ω r, aux_sym_4831.algebraMap_mem r⟩
    · intro y z hy hz h1 h2
      have e : (⟨y + z, add_mem hy hz⟩ : L) = ⟨y, hy⟩ + ⟨z, hz⟩ := rfl
      rw [e, map_add]
      exact add_mem h1 h2
    · intro y hy h1
      have e : (⟨y⁻¹, inv_mem hy⟩ : L) = (⟨y, hy⟩ : L)⁻¹ := rfl
      rw [e, map_inv₀]
      exact inv_mem h1
    · intro y z hy hz h1 h2
      have e : (⟨y * z, mul_mem hy hz⟩ : L) = ⟨y, hy⟩ * ⟨z, hz⟩ := rfl
      rw [e, map_mul]
      exact mul_mem h1 h2
  have h_step_37179 : ∀ z : Ω, IsAlgebraic N z := by
    intro z
    letI : Algebra L N := ((algebraMap L Ω).codRestrict N hψ).toAlgebra
    haveI : IsScalarTower L N Ω := IsScalarTower.of_algebraMap_eq fun y => rfl
    exact (Algebra.IsAlgebraic.isAlgebraic (R := L) z).extendScalars (RingHom.injective _)
  haveI : Algebra.IsAlgebraic N Ω := ⟨h_step_37179⟩
  exact Algebra.IsAlgebraic.trans aux_sym_4831 N Ω

end AuxNs2489

theorem aux_lem_14081 : auxDef_5100 := by
  classical
  intro G G' aux_sym_5952 hT g ι E _ _ _ x hcard
  have hG : aux_sym_8606 G := aux_sym_5952.1
  have hL : AuxNs32.AuxNs263 G := hT.1
  have h_step_52749 : Field.AuxNs6622 := hT.2.1
  have h_step_17902 : mvpolyFinsetAevalDef_14 (Finset.univ : Finset ι) (fun _ => (0 : MvPolynomial ι ℤ)) x :=
    ⟨fun i hi => absurd (Finset.mem_univ i) hi, fun v aux_sym_6589 _ => funext fun l => aux_sym_6589 l (Finset.mem_univ l)⟩
  obtain ⟨j, T, ρ, hj, -, hxs, hbs, -, hex⟩ :=
    AuxNs4389.aux_sym_7037.mvpoly_finset_le_lem_3 (m₀ := g + 1) h_step_17902
      (fun i hi => absurd (Finset.mem_univ i) hi) (fun M => G (max (G^[51] M) (G (G^[51] M))))
  set M := (AuxNs4389.aux_sym_7037.auxDef_10971 fun M => G (max (G^[51] M) (G (G^[51] M))))^[j] (g + 1)
  have h_step_56129 : g + 1 ≤ M := AuxNs2489.aux_le_lem_2899 _ _ _
  have h_step_36895 : Fintype.card ι ≤ M := hcard.trans h_step_56129
  have h_step_11737 : M ≤ G^[51] M := Function.id_le_iterate_of_id_le (AuxNs2489.aux_lem_22474 hG) _ _
  have hjc : j ≤ g + 1 := hj.trans ((Finset.card_le_univ _).trans hcard)
  obtain ⟨b, aux_sym_989, h_step_6004, hb⟩ := AuxNs4389.aux_lem_17129 T ρ x hxs
  let K := FractionRing (MvPowerSeries T E)
  let w' : ι → K := fun l => algebraMap _ K (b l)
  have h_step_36024 : AlgebraicIndependent E (fun t : T => w' t) :=
    AuxNs2489.localization_alg_hom_of_finset_lem T x b h_step_6004
  let Ω := AlgebraicClosure (IntermediateField.adjoin E (Set.range w'))
  let W : ι → Ω := AuxNs2489.intermediateFieldDef_14 E w'
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap E Ω).injective
  have h_step_2030 : ∀ q : MvPolynomial ι E, aeval W q = 0 ↔ aeval b q = 0 := fun q =>
    (AuxNs2489.aeval_iff_of_mvpoly_lem_21 w' q).trans
      (AuxNs2489.aeval_iff_of_mvpoly_alg_hom_lem_4 (IsScalarTower.toAlgHom E (MvPowerSeries T E) K)
        (IsFractionRing.injective (MvPowerSeries T E) K) b q)
  have h_step_23574 : AuxNs2546 E W x := by
    intro q hq
    have h := AuxNs2489.aeval_eq_of_mvpoly_ring_hom_lem_22 (R := E)
      (MvPowerSeries.constantCoeff : MvPowerSeries T E →+* E) (fun r => by simp [MvPowerSeries.algebraMap_apply]) b q
    rw [(h_step_2030 q).1 hq, map_zero, show (fun s => MvPowerSeries.constantCoeff (b s)) = x from funext aux_sym_989] at h
    exact h.symm
  have hspec : AuxNs3351 W x := by
    intro f hf
    have h := h_step_23574 (map (algebraMap ℤ E) f) ((AuxNs2489.aeval_eq_of_mvpoly_lem_9 W f).trans hf)
    rwa [AuxNs2489.aeval_eq_of_mvpoly_lem_9] at h
  have h_step_17308 := fun i (hi : i ∉ T) => (AuxNs2489.aeval_eq_of_mvpoly_lem_9 W (ρ i)).symm.trans
    ((h_step_2030 _).2 ((AuxNs2489.aeval_eq_of_mvpoly_lem_9 b (ρ i)).trans
      ((AuxNs2489.aeval_eq_of_mvpoly_lem_30 _ _ b (ρ i)).trans (hb i hi))))
  have h_step_15053 : AlgebraicIndependent E (fun t : T => W t) := by
    let L := IntermediateField.adjoin E (Set.range w')
    have hL' : AlgebraicIndependent E
        (fun t : T => (⟨w' t, IntermediateField.subset_adjoin _ _ ⟨t, rfl⟩⟩ : L)) :=
      AlgebraicIndependent.of_comp L.val h_step_36024
    exact hL'.map' (f := IsScalarTower.toAlgHom E L Ω) (algebraMap L Ω).injective
  have h_step_36468 : AlgebraicIndependent ℚ (fun t : T => W t) := h_step_15053.restrictScalars (algebraMap ℚ E).injective
  have h_step_30787 := h_step_52749 ι Ω E T ρ W x hspec h_step_17308 hxs
  have hsize : ∀ l, aux_sym_9536 (G M) (fun t : T => W t) (W l) := hL.aux_lem_316 M ι Ω T ρ W h_step_36895 hbs h_step_30787
  refine ⟨G M, Ω, inferInstance, inferInstance, inferInstance, W, T, ?_, ?_, h_step_23574, ?_, hsize, ?_⟩
  · exact le_trans (by omega) (h_step_56129.trans (AuxNs2489.aux_lem_22474 hG M))
  · exact AuxNs2489.aux_le_lem_3513 aux_sym_5952 g j hjc
  · exact AuxNs2489.of_finset_lem_123 w' T h_step_15053 fun l =>
      AuxNs2489.aux_sym_6781 h_step_15053 (hsize l)
  · intro h hh aux_sym_8036
    exact AuxNs4389.aux_sym_7037.aeval_ne_zero_of_mvpoly_finset_lem hL.norm hL.aux_lem_316 h_step_52749 hxs
      (fun i hi => (hbs i hi).mono h_step_11737) (h_step_36895.trans h_step_11737) W hspec h_step_17308 h_step_36468 hex h hh aux_sym_8036

end AuxNs3019.AuxNs3294
