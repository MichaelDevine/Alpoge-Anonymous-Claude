import Proofs.SchemesCurves.CoreArithmeticNs2522MatrixLinearNs726
import Proofs.CombinatoricsGraph.CoreArithmeticNs2522SumIff92
import Proofs.ArtinGalois.ArtinGaloisNs2628ArtinGaloisIff
import Proofs.ArtinGalois.ArtinGaloisNs2628DiscrLeFinrank
import Proofs.WittSubspace.LinearRecurrenceNs142FinPlaceNorm

namespace CoreArithmeticNs2522

open SchemesCurvesGaloisNs4 NumberField Module Height ArtinGaloisNs2628
open scoped IntermediateField

def artinGaloisDef_1252 (n : ℕ) : ℕ := (2 ^ n).factorial * n

def IsFinrankCardExistsPred4 (n : ℕ) : ℕ := artinGaloisDef_1252 n + (n.factorial ^ ((artinGaloisDef_1252 n ^ artinGaloisDef_1252 n + 1) *
  (2 * (artinGaloisDef_1252 n ^ artinGaloisDef_1252 n) ^ 2)) * 2 ^ artinGaloisDef_1252 n + 2) ^ artinGaloisDef_1252 n

variable {n : ℕ} {K : AlgClosureLoc10} [NumberField K] {G : Type} [Monoid G] [Fintype G] {ρ : CoreArithmeticNs92 K →* G}

theorem artin_galois_iff_of_finrank_card_lem (hK : finrank ℚ K ≤ n) (hG : Fintype.card G ≤ n)
    (h : ∃ Z : Finset AlgebraicNumbers, ∀ s : CoreArithmeticNs92 K, (∀ z ∈ Z, s.1 z = z) → ρ s = 1) :
    ∃ (L : AlgClosureLoc10) (_ : NumberField L), finrank ℚ L ≤ artinGaloisDef_1252 n ∧ ∀ s : CoreArithmeticNs92 K, (∀ z ∈ L, s.1 z = z) ↔ ρ s = 1 := by
  classical
  let w : CoreArithmeticNs92 K →* AddMonoid.End (G → ZMod 2) :=
    { toFun := fun s => (LinearMap.funLeft ℤ (ZMod 2) (· * ρ s)).toAddMonoidHom
      map_one' := AddMonoidHom.ext fun y => funext fun x => congrArg y (by simp)
      map_mul' := fun s t => AddMonoidHom.ext fun y => funext fun x => congrArg y (by simp [mul_assoc]) }
  have one (s : CoreArithmeticNs92 K) (e : ρ s = 1) (y : G → ZMod 2) : w s y = y :=
    funext fun x => congrArg y (by simp [e])
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ := h
  obtain ⟨L, _, -, d, k⟩ := artin_galois_iff_of_finrank_ncard_lem (K := K) w (N := 0) (c := 2 ^ n) (Set.toFinite _)
    ((Set.ncard_le_card _).trans (by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]
      exact Nat.pow_le_pow_right two_pos hG)) ⟨Z, fun s e y _ => one s (IsConvexMeasureExistsPred82 s e) y⟩
  refine ⟨L, inferInstance, d.trans (Nat.mul_le_mul_left _ hK), fun s => (k s).trans
    ⟨fun e => by_contra fun o => ?_, fun e y _ => one s e y⟩⟩
  have : (Pi.single 1 1 : G → ZMod 2) (1 * ρ s) = (Pi.single 1 1 : G → ZMod 2) 1 :=
    congrFun (e (Pi.single 1 1) (zero_smul _ _)) 1
  rw [one_mul, Pi.single_eq_of_ne o, Pi.single_eq_same] at this
  exact zero_ne_one this

theorem artin_galois_eq_of_discr_finrank_lem_2 (hK : finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n) (hG : Fintype.card G ≤ n)
    (h : ∃ Z : Finset AlgebraicNumbers, ∀ s : CoreArithmeticNs92 K, (∀ z ∈ Z, s.1 z = z) → ρ s = 1)
    (u : ∀ (w : ArtinGaloisNs2550 K) (E : CoreArithmeticNs40 w) (s : CoreArithmeticNs92 K), n < E.p → IsNormAbsPrimeLePred E.e 1 s.1 → ρ s = 1) :
    ∃ (L : AlgClosureLoc10) (_ : NumberField L) (a : L), finrank ℚ L ≤ IsFinrankCardExistsPred4 n ∧ mulHeight₁ a ≤ IsFinrankCardExistsPred4 n ∧
      ∀ s t : CoreArithmeticNs92 K, s.1 a = t.1 a → ρ s = ρ t := by
  obtain ⟨L, _, d, k⟩ := artin_galois_iff_of_finrank_card_lem hK.1 hG h
  have D := discr_le_of_finrank_lem_4 d n.factorial_ne_zero fun p hp m => hp.dvd_factorial.2 (not_lt.1 fun l => by
    have := Fact.mk hp
    refine discr_dvd_of_prime_lem (K := K) (fun o => ?_) (fun w hw g ⟨E, e⟩ => (k g).2 (u w E g ?_ e)) m
    · exact (l.trans_le ((Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero K)) o).trans hK.2)).false
    · have := (E.above _).1 hw
      rw [Int.cast_natCast, show (((p : 𝓞 K) : K) : AlgebraicNumbers) = p by simp, map_natCast, ArtinGaloisNs790.ArtinGaloisNs2322.norm_iff_lem_72] at this
      rwa [(Nat.prime_dvd_prime_iff_eq E.prime.out hp).1 this])
  obtain ⟨a, i, g, c⟩ := LinearRecurrenceNs142.ArtinGaloisNs1524.artin_galois_mem_of_mvpoly_poly_lem d D
  refine ⟨L, inferInstance, a, d.trans (Nat.le_add_right _ _),
    (LinearRecurrenceNs142.finrank_le_of_norm_lem_6 i (by exact_mod_cast Nat.succ_pos _) c).trans ?_, fun s t e => ?_⟩
  · exact_mod_cast (Nat.pow_le_pow_right (Nat.succ_pos _) d).trans (Nat.le_add_left _ _)
  have : ((t⁻¹ * s).1.toRingHom.comp (algebraMap L AlgebraicNumbers)).toRatAlgHom = (algebraMap L AlgebraicNumbers).toRatAlgHom := by
    refine AlgHom.ext_of_adjoin_eq_top (s := {a}) ?_ ?_
    · rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic a), g]
      rfl
    · rintro _ rfl
      exact (t.1.symm_apply_eq).2 e
  rw [← mul_inv_cancel_left t s, map_mul, (k (t⁻¹ * s)).1 fun z m => DFunLike.congr_fun this ⟨z, m⟩, mul_one]

theorem computable_exists_lem_8 : IsDiscrFinrankComputableExistsPred14 := by
  classical
  obtain ⟨W, hW, e⟩ : ∃ W : ℕ → ℕ, Computable W ∧ ∀ H, W H =
      ((IsWittSubspaceLePred60 ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum :=
    ⟨_, ArtinGaloisNs790.LinearRecurrenceNatNs8.computable_eq_lem_1308 (ArtinGaloisNs790.LinearRecurrenceNatNs8.map computable_eq_lem_1242 (ArtinGaloisNs790.LinearRecurrenceNatNs8.computable_eq_lem_26 .snd)), fun _ => rfl⟩
  have hD : Computable artinGaloisDef_1252 := by
    unfold artinGaloisDef_1252
    fun_prop
  have hH : Computable IsFinrankCardExistsPred4 := by
    unfold IsFinrankCardExistsPred4
    fun_prop
  refine ⟨fun n => W (IsFinrankCardExistsPred4 n) * n ^ W (IsFinrankCardExistsPred4 n), by fun_prop, fun n K _ G _ _ hK hG => ?_⟩
  obtain ⟨Z, c, m⟩ := sum_iff_lem_92 (IsWittSubspaceLePred60 ((IsFinrankCardExistsPred4 n * IsFinrankCardExistsPred4 n) ^ IsFinrankCardExistsPred4 n *
    2 ^ IsFinrankCardExistsPred4 n * IsFinrankCardExistsPred4 n ^ IsFinrankCardExistsPred4 n) (IsFinrankCardExistsPred4 n + 1))
  rw [← e] at c
  let ι : AlgebraicNumbers →+* ℂ := (IsAlgClosed.lift : AlgebraicNumbers →ₐ[ℚ] ℂ)
  let P (x : ℂ × (Z → G)) (ρ : CoreArithmeticNs92 K →* G) : Prop :=
    ∃ a, ι a = x.1 ∧ ∀ s : CoreArithmeticNs92 K, ∃ z : Z, ι (s.1 a) = z ∧ ρ s = x.2 z
  refine ⟨(Z ×ˢ Finset.univ).image fun x => if h : ∃ ρ, P x ρ then h.choose else 1,
    Finset.card_image_le.trans ?_, fun ρ h u => ?_⟩
  · rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_coe]
    exact Nat.mul_le_mul c ((Nat.pow_le_pow_left hG _).trans (Nat.pow_le_pow_right (finrank_pos.trans_le hK.1) c))
  obtain ⟨L, _, a, d, l, k⟩ := artin_galois_eq_of_discr_finrank_lem_2 hK hG h u
  have mem (s : CoreArithmeticNs92 K) : ι (s.1 a) ∈ Z := by
    obtain ⟨q, p, o, r⟩ := witt_subspace_exists_of_finrank_lem_2 (ι.comp (s.1.toRingHom.comp (algebraMap L AlgebraicNumbers))) d l
    exact m _ q p o r
  have p : P (ι a, fun z => if h : ∃ s : CoreArithmeticNs92 K, ι (s.1 a) = z then ρ h.choose else 1) ρ :=
    ⟨a, rfl, fun s => ⟨⟨_, mem s⟩, rfl, by
      have h : ∃ t : CoreArithmeticNs92 K, ι (t.1 a) = ι (s.1 a) := ⟨s, rfl⟩
      dsimp only
      rw [dite_eq_left h]
      exact k _ _ (ι.injective h.choose_spec).symm⟩⟩
  refine Finset.mem_image.2 ⟨_, Finset.mem_product.2 ⟨mem 1, Finset.mem_univ _⟩,
    (dite_eq_left ⟨ρ, p⟩).trans (MonoidHom.ext fun s => ?_)⟩
  obtain ⟨b, hb, q⟩ := (⟨ρ, p⟩ : ∃ ρ, P _ ρ).choose_spec
  obtain ⟨b', hb', q'⟩ := p
  obtain ⟨z, z₁, z₂⟩ := q s
  obtain ⟨z', z₃, h_le_hyp_1426⟩ := q' s
  rw [z₂, h_le_hyp_1426, Subtype.ext (z₁.symm.trans ((ι.injective (hb.trans hb'.symm) ▸ rfl : ι (s.1 b) = ι (s.1 b')).trans z₃))]

end CoreArithmeticNs2522
