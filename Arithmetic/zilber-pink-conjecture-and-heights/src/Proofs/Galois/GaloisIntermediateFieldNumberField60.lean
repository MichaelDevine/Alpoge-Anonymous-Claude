import Proofs.Galois.GaloisIntermediateFieldPoly5
import Proofs.MvPolynomial.MvpolyPolyMatrix254
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly29
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix10
import Proofs.IntermediateField.IntermediateFieldMatrixTrace2
import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq16

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10271
open Module IntermediateField NumberField
open aux_sym_7836 (AuxNs5604)
open AuxNs5964 (One aux_sym_5908)
open Top (aux_sym_6424)
variable {Y : Set ℂ} {M : ℕ}

theorem ext' (K : aux_sym_6424) [FiniteDimensional ℚ K] (ι : K →ₐ[ℚ] ℂ) : ∃ σ : aux_sym_5908, ∀ a : K, σ a = ι a :=
  (aux_sym_9078.F.aux_lem_3728 K.toSubfield (finBasis ℚ K).equivFun.injective.countable).1 ι.toRingHom
def AuxNs3073 (Y : Set ℂ) : Prop := ∀ σ : aux_sym_5908, ∀ a ∈ Y, σ a ∈ Y
def AuxNs4222 (Y : Set ℂ) (M : ℕ) : Prop := 0 < M ∧ ∀ (l : ℕ) (O : ValuationSubring ℂ) σ, l.Prime → O.valuation l < 1 → aux_sym_9078.aux_sym_6091.AuxNs3849 O σ →
  ¬ l ∣ M → ∀ a ∈ Y, σ a = a
theorem aux_sym_8025 {O σ} (h : aux_sym_9078.aux_sym_6091.AuxNs3849 O σ) {a : ℂ} (i : IsIntegral ℤ a) : O.valuation (σ a - a) < 1 :=
  h a (i.tower_top (A := ℚ)).isAlgebraic (aux_mem_lem_276 O i)
theorem aux_lem_25419 (f : Y.Finite) (s : AuxNs3073 Y) (h : ∀ a ∈ Y, IsAlgebraic ℚ a) : ∃ M, AuxNs4222 Y M :=
  (aux_lem_6436 f h).imp fun M e => ⟨e.1, fun l O σ p v i d a m => ((e.2 a m).2 _ (s σ a m) O (by
    simpa using aux_sym_8025 i (e.2 a m).1)).resolve_left fun t => d (p.dvd_of_dvd_pow (Int.natCast_dvd_natCast.1 (aux_lem_319 O p v t)))⟩
theorem aux_sym_9828 (f1 : aux_sym_2859.aux_sym_5369) (aux_sym_4711 : aux_sym_9078.aux_sym_6091.auxDef_2625) (aux_sym_5985 : aux_sym_9078.aux_sym_6091.auxDef_3853) (ch : E.aux_sym_8136) (pl : AuxNs2424.auxDef_6416) (m : ℕ) : ∃ c : ℕ, ∀ Y M, Y.Finite →
    Y.ncard ≤ m → AuxNs3073 Y → AuxNs4222 Y M → FiniteDimensional ℚ (adjoin ℚ Y) ∧ IsGalois ℚ (adjoin ℚ Y) ∧ ∀ r, 0 < r → ∃ p,
      (¬ p ∣ M ∧ ∃ v : AuxNs5604 p, One v (adjoin ℚ Y)) ∧ 0 < p ∧ ¬ p ∣ r ∧ (p : ℝ) ≤ (Real.log M + Real.log r + 2) ^ c := by
  classical
  obtain ⟨c, ch⟩ := ch
  obtain ⟨c', aux_sym_4711⟩ := aux_sym_4711
  refine ⟨((m + 1) ^ m + ((m + 1) ^ m) ^ c' + 1 + 1) * c, fun Y M f hm s ⟨M0, u⟩ => ?_⟩
  have := f.fintype
  obtain ⟨k, _, -, aux_sym_5336, aux_sym_5555⟩ := f1 ⊥ Y Subtype.val (Fintype.piFinset fun _ => Y.toFinset) fun σ _ =>
    Fintype.mem_piFinset.2 fun a => Set.mem_toFinset.2 (s σ a a.2)
  have le : adjoin ℚ Y ≤ k := adjoin_le_iff.2 fun a m => aux_sym_5555 ⟨a, m⟩
  have : FiniteDimensional ℚ (adjoin ℚ Y) := .of_injective (inclusion le).toLinearMap (inclusion_injective le)
  have dg : (finrank ℚ (adjoin ℚ Y) : ℝ) ≤ ((m + 1) ^ m : ℕ) := Nat.cast_le.2 ((finrank_le_of_le_right le).trans (aux_sym_5336.trans (by
    rw [IntermediateField.finrank_bot, one_mul, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Set.toFinset_card,
      Set.fintypeCard_eq_ncard]
    exact (Nat.pow_le_pow_left (Nat.le_succ_of_le hm) _).trans (Nat.pow_le_pow_right m.succ_pos hm))))
  refine ⟨this, galois_of_intermediate_field_alg_hom_lem _ fun ι a => ?_, fun r aux_sym_6612 => ?_⟩
  · obtain ⟨σ, e⟩ := ext' _ ι
    exact e a ▸ adjoin_le_iff (T := (adjoin ℚ Y).comap σ.toRingHom.toRatAlgHom).2 (fun b m => subset_adjoin ℚ Y (s σ b m)) a.2
  have : NumberField (adjoin ℚ Y) := {}
  have aux_sym_3308 : ∀ l : ℕ, l.Prime → (l : ℤ) ∣ discr (adjoin ℚ Y) → l ∣ M := fun l p d => by_contra fun z =>
    let ⟨O, σ, a, b, x, x1, aux_sym_9368⟩ := aux_sym_5985 _ l p d
    aux_sym_9368 (adjoin_le_iff (T := ((σ.toRingHom.eqLocusField (RingHom.id ℂ)).toIntermediateField fun q => map_ratCast σ q)).2
      (u l O σ p a b z) x1)
  generalize adjoin ℚ Y = L at *
  obtain ⟨p, Q, p1, p2, aux_sym_1323, aux_sym_1492, aux_sym_4257, aux_sym_838⟩ := ch L L 1 (M * r) (mul_pos M0 aux_sym_6612)
  obtain ⟨v, v1, -, -, v2⟩ := pl L L (algebraMap L ℂ) 1 p Q p1 (fun z => p2 ((aux_sym_3308 p p1 z).mul_right r)) aux_sym_1323 aux_sym_1492 aux_sym_4257
  refine ⟨p, ⟨fun z => p2 (z.mul_right r), v, v1, fun a m => v2 ⟨a, m⟩⟩, p1.pos, fun z => p2 (z.mul_left M), aux_sym_838.trans ?_⟩
  have d1 := aux_sym_4711 L
  rw [← Real.log_prod fun l a => Nat.cast_ne_zero.2 (Nat.pos_of_mem_primeFactors a).ne', ← Nat.cast_prod] at d1
  have d2 := d1.trans (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) dg c') (Real.log_le_log (Nat.cast_pos.2 (Finset.prod_pos
    fun l a => Nat.pos_of_mem_primeFactors a)) (Nat.cast_le.2 (Nat.le_of_dvd M0 (Finset.prod_primes_dvd M
      (fun l a => (Nat.prime_of_mem_primeFactors a).prime) fun l a => aux_sym_3308 l (Nat.prime_of_mem_primeFactors a)
        (Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors a)))))) (Real.log_natCast_nonneg _) (by positivity))
  have d3 : 0 ≤ Real.log |(discr L : ℝ)| := by rw [Real.log_abs]; exact Real.log_intCast_nonneg _
  have l1 := Real.log_natCast_nonneg M
  have aux_sym_1247 := Real.log_natCast_nonneg r
  rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 M0.ne') (Nat.cast_ne_zero.2 aux_sym_6612.ne'), pow_mul, pow_succ _ (_ + 1)]
  refine pow_le_pow_left₀ (by positivity) (le_trans ?_ (mul_le_mul_of_nonneg_right (aux_sym_10746 (by linarith) _) (by linarith))) c
  generalize (m + 1) ^ m = e at *
  push_cast
  have : (0 : ℝ) ≤ e := e.cast_nonneg
  have : (0 : ℝ) ≤ e ^ c' := by positivity
  nlinarith
theorem aux_sym_105 (aux_sym_712 : aux_sym_9078.aux_sym_7320.AuxNs1892) (f1 : aux_sym_2859.aux_sym_5369) (aux_sym_4711 : aux_sym_9078.aux_sym_6091.auxDef_2625) (aux_sym_5985 : aux_sym_9078.aux_sym_6091.auxDef_3853) (ch : E.aux_sym_8136) (pl : AuxNs2424.auxDef_6416) (m : ℕ) : ∃ c : ℕ, ∀ Y M,
    Y.Finite → Y.ncard ≤ m → AuxNs3073 Y → AuxNs4222 Y M → FiniteDimensional ℚ (adjoin ℚ Y) ∧ IsGalois ℚ (adjoin ℚ Y) ∧ ∀ k : aux_sym_6424,
      FiniteDimensional ℚ k → ∃ (p p' : ℕ) (v : AuxNs5604 p) (v' : AuxNs5604 p'), p ≠ p' ∧ (¬ p ∣ M ∧ One v (adjoin ℚ Y)) ∧
        (¬ p' ∣ M ∧ One v' (adjoin ℚ Y)) ∧ (∀ a ∈ k, v.σ a = v'.σ a) ∧ p * p' ≤ (⌈Real.log M⌉₊ + finrank ℚ k + 2) ^ c := by
  obtain ⟨c, h⟩ := aux_sym_9828 f1 aux_sym_4711 aux_sym_5985 ch pl m
  obtain ⟨b, g⟩ := aux_sym_712.2 c
  refine ⟨b + b, fun Y M f hm s u => (h Y M f hm s u).imp_right (.imp_right fun h k _ => ?_)⟩
  obtain ⟨t, t1, t2⟩ := aux_decl_413 g (Real.log_natCast_nonneg M) h _ (le_refl (finrank ℚ k + 1))
  choose v aux_sym_6589 using fun p : t => (t2 p p.2).1.2
  obtain ⟨p, p', d, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun p : t => (v p).σ.toRingHom.toRatAlgHom.comp k.val)
    (by rw [AlgHom.card, Fintype.card_coe, t1]; exact Nat.lt_succ_self _)
  exact ⟨p, p', v p, v p', Subtype.coe_ne_coe.2 d, ⟨(t2 p p.2).1.1, aux_sym_6589 p⟩, ⟨(t2 p' p'.2).1.1, aux_sym_6589 p'⟩,
    fun a m => AlgHom.congr_fun e ⟨a, m⟩, (Nat.mul_le_mul (t2 p p.2).2.2 (t2 p' p'.2).2.2).trans_eq (pow_add _ _ _).symm⟩
end aux_sym_6671.aux_sym_10271
