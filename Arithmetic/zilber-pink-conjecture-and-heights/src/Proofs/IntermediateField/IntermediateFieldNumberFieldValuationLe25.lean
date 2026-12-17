import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationEq19
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixFinsetCard15
import Proofs.Galois.GaloisNumberFieldMatrix32
import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyIff7
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.A
open Matrix Finset Polynomial aux_sym_6671.L Module NumberField H IntermediateField
open Real (log log_le_log log_pow log_mul log_le_self log_le_sub_one_of_pos log_natCast_nonneg log_intCast_nonneg log_abs log_prod
  log_nonneg)
section
variable {F Γ : Type} [Field F] [CharZero F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)
end
theorem aux_le_lem_10190 (m e n W c : ℕ) : aux_sym_4729.Y.aux_sym_2678 ((aux_sym_4729.Y.aux_sym_10453 m).aux_decl_400 ((aux_sym_4729.Y.aux_sym_10453 e).aux_decl_400 ((aux_sym_4729.Y.aux_sym_10453 n).aux_decl_400 ((aux_sym_4729.Y.aux_sym_10453 W).aux_decl_400 (aux_sym_4729.Y.aux_sym_10453 c))))) (aux_sym_4729.Y.aux_sym_326 1) aux_sym_4729.Y.aux_sym_10453 fun (K : ℕ) => ∀ a b d l t q : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ t → 0 ≤ d + l → d ≤ m → t ≤ (n + 1 : ℕ) * a + n + W →
    l ≤ (m ^ e : ℕ) * t → q ≤ (d + l + (b + t) + 2) ^ c → q ≤ (a + b + 2) ^ K :=
  ⟨_, fun a b d l t q a0 aux_sym_3389 t0 d0 hd ht hl hq =>
    have z : 2 ≤ a + b + 2 := by linarith
    have T := ((((Le.c z (n + 1)).mul (j := 1) ⟨z, a0, by linarith⟩).add (Le.c z n)).add (Le.c z W)).aux_decl_157 t0 ht
    hq.trans ((((((Le.c z m).add ((Le.c z (m ^ e)).mul T)).add (Le.add (i := 1) ⟨z, aux_sym_3389, by linarith⟩ T)).add (Le.c z 2)).aux_decl_157
      (b := d + l + (b + t) + 2) (by linarith) (by rw [Nat.cast_two]; linarith)).pow c).2.2⟩
theorem aux_sym_923 (wr : polyFinrankDef_3) (aux_sym_1524 : AuxNs5964.detNormAevalDef) (f1 : aux_sym_2859.aux_sym_5369) (aux_sym_5212 : aux_sym_9078.aux_sym_6091.auxDef_3853) (aux_sym_6495 : aux_sym_4729.AuxNs5718.AuxNs242) (ch : E.galoisNumberFieldFinrankDef_5) (D : AuxStruct54) : aux_sym_4729.Y.aux_sym_2678 (aux_sym_4729.Y.aux_sym_10453 D) (aux_sym_4729.Y.aux_sym_326 3) aux_sym_4729.Y.aux_sym_10453 fun (c : ℕ) => aux_sym_4729.Y.aux_sym_2678 (aux_sym_4729.Y.aux_sym_10453 D) (aux_sym_4729.Y.aux_sym_326 3) aux_sym_4729.Y.aux_sym_10453 fun (c' : ℕ) =>
    ∀ 𝔱 x δ (N j : ℕ), AuxNs6081 D 𝔱 x → AuxNs742 D 𝔱 δ → (∀ z, δ *ᵥ z = z → z ∈ 𝔱) → 0 < N → IsIntegral ℤ ((N : ℚ) • δ) → aux_sym_7836.aux_sym_10647 (N ^ j) δ →
      ∃ π, aux_sym_1158 𝔱 π ∧ ∀ r : ℕ, 0 < r → ∃ q, AuxNs4126 D c π q ∧ ¬ q ∣ r ∧ (q : ℝ) ≤ (log N + log r + 2) ^ c' := by
  classical
  obtain ⟨c, hc⟩ := complex_eq_lem_107 wr D
  obtain ⟨e, he⟩ := aux_sym_6495
  obtain ⟨cH, ch⟩ := ch
  have aux_sym_5737 : 0 < (2 * c).factorial * (aux_sym_9261 D.L ℤ).det.natAbs := mul_pos (Nat.factorial_pos _) (Int.natAbs_pos.2 fun z =>
    det_ne_zero_lem_7 (R := ℚ) D.mem ((Int.cast_det (aux_sym_9261 D.L ℤ)).symm.trans (by rw [z, Int.cast_zero])))
  have := aux_sym_4729.Y.aux_sym_6738.aux_sym_3724 (show Fintype.card (I c) ≤ 2 * c + 1 by rw [Fintype.card_coe, Int.card_Icc]; omega)
  refine ⟨c, (aux_le_lem_10190 (Fintype.card (I c → I c)) e D.n ((2 * c).factorial * (aux_sym_9261 D.L ℤ).det.natAbs) cH).aux_lem_508
    fun K hK 𝔱 x δ N j mt i f aux_sym_3759 g aux_sym_9054 => ?_⟩
  obtain ⟨π, R, ν, pj, aux_sym_7579, aux_sym_3505, t⟩ := proj aux_sym_1524 mt i f aux_sym_3759 g
  obtain ⟨h, E, H, e0⟩ := hc 𝔱 x π mt pj
  refine ⟨π, pj, fun r aux_sym_6612 => ?_⟩
  have Hσ := fun σ : ℂ ≃+* ℂ => (iff_of_ring_hom_lem_29 σ.toRingHom).2 H
  have h_step_5853 : ∀ σ : ℂ ≃+* ℂ, σ.toRingHom.mapMatrix (E 0) = E 0 := fun σ => e0 ▸ Matrix.ext fun a b => map_ratCast σ _
  choose u h_step_25668 hu using fun σ => H.aux_sym_7837 (Hσ σ) (h_step_5853 σ)
  obtain ⟨k, _, -, aux_sym_5336, aux_sym_5555⟩ := f1 ⊥ _ h (univ.image fun w : I c → I c => Function.invFun (ad D.L ℂ) (∑ i, (w i : ℤ) • E i))
    fun σ _ => mem_image.2 ⟨fun i => ⟨u σ i, h_step_25668 σ i⟩, mem_univ _, (congrArg _ (by
      rw [← mul_one (ad _ _ _), ← H.sum, mul_sum, ← sum_coe_sort (I c)]
      exact sum_congr rfl fun i _ => ((hu σ i.1).trans (Int.cast_smul_eq_zsmul _ _ _)).symm)).trans
        (Function.leftInverse_invFun (aux_injective_lem_139 D.mem) _)⟩
  have le : adjoin ℚ (Set.range h) ≤ k := adjoin_le_iff.2 (Set.range_subset_iff.2 aux_sym_5555)
  haveI := FiniteDimensional.of_injective (inclusion le).toLinearMap (inclusion le).injective
  have dg := (LinearMap.finrank_le_finrank_of_injective (f := (inclusion le).toLinearMap) (inclusion le).injective).trans
    (aux_sym_5336.trans (Nat.mul_le_mul IntermediateField.finrank_bot.le card_image_le))
  have aux_sym_442 : ∀ a, h a ∈ adjoin ℚ (Set.range h) := fun a => subset_adjoin _ _ ⟨a, rfl⟩
  have fx : ∀ σ : ℂ ≃+* ℂ, σ.toRingHom ∘ h = h → ∀ b ∈ adjoin ℚ (Set.range h), σ b = b := fun σ s b m =>
    adjoin_le_subfield ℚ _ (K := σ.toRingHom.eqLocusField (.id ℂ)) (Set.range_subset_iff.2 fun a => map_ratCast σ a)
      (Set.range_subset_iff.2 (congrFun s)) m
  generalize adjoin ℚ (Set.range h) = L at this dg aux_sym_442 fx
  haveI : NumberField L := {}
  have aux_sym_6736 := Int.natAbs_pos.2 aux_sym_7579
  have aux_sym_1573 := fun (F Γ : Type) [Field F] [CharZero F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) h E
    (H : aux_sym_4159 D.L c h E) e => aux_decl_173 v H e aux_sym_9054 t
  have lt : log (N * R.natAbs * ((2 * c).factorial * (aux_sym_9261 D.L ℤ).det.natAbs) : ℕ) ≤ (D.n + 1 : ℕ) * log N + D.n +
      ((2 * c).factorial * (aux_sym_9261 D.L ℤ).det.natAbs : ℕ) := by
    have := log_le_log (Nat.cast_pos.2 aux_sym_6736) (Nat.cast_le.2 aux_sym_3505)
    have aux_sym_1247 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos two_pos) (D.n.cast_nonneg (α := ℝ))
    generalize (2 * c).factorial * _ = W at aux_sym_5737
    rw [Nat.cast_pow, log_pow, Nat.cast_mul, Nat.cast_two, log_mul two_ne_zero (by positivity)] at this
    rw [Nat.cast_mul, Nat.cast_mul, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), Nat.cast_succ]
    linarith [log_le_self (W.cast_nonneg (α := ℝ))]
  have r1 := mul_pos (mul_pos aux_sym_3759 aux_sym_6736) aux_sym_5737
  generalize N * R.natAbs * _ = r₁ at aux_sym_1573 lt r1
  have un : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ discr L → q ∣ r₁ := fun q qp d => by_contra fun nd => by
    obtain ⟨O, σ, v, aux_sym_8025, b, aux_sym_8407, aux_sym_6691⟩ := aux_sym_5212 _ q qp d
    obtain ⟨g1, -, g2⟩ := aux_sym_1573 _ _ O.valuation h E H e0 (aux_sym_1604 _ qp v nd)
    exact aux_sym_6691 (fx σ (aux_injective_lem_139 D.mem (H.aux_sym_6944 _ (Hσ σ) (h_step_5853 σ) g2 fun a => aux_sym_8025 _
      (isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (⟨_, aux_sym_442 a⟩ : L))) ((O.valuation_le_one_iff _).1 (g1 a)))) b aux_sym_8407)
  obtain ⟨q, Q, qp, nd, hQ, hn, -, l⟩ := ch L L 1 (r * r₁) (mul_pos aux_sym_6612 r1)
  haveI := Fact.mk qp
  have n1 : ¬ q ∣ r₁ := fun z => nd (z.mul_left r)
  obtain ⟨ι⟩ := aux_sym_240 (fun d => n1 (un q qp d)) (Ideal.IsMaximal.under _ Q) hn
  have aux_sym_6829 := H.aux_sym_208 (S := L.toSubfield.toSubring) (fun k _ => L.inv_mem (intCast_mem L k)) aux_sym_442
  have H' := (iff_of_ring_hom_lem_29 ι).2 ((iff_of_ring_hom_lem_29 (algebraMap L ℂ) (h := fun a => ⟨_, aux_sym_442 a⟩) (E := fun i => of fun a b => ⟨_, aux_sym_6829 i a b⟩)).1 H)
  have e1 : ι.mapMatrix (of fun a b => (⟨_, aux_sym_6829 0 a b⟩ : L)) = aux_sym_8633 ℚ_[q] π := Matrix.ext fun a b =>
    (congrArg ι (Subtype.ext ((congrFun₂ e0 a b).trans (map_ratCast (algebraMap L ℂ) _).symm))).trans (map_ratCast ι (π a b))
  have aux_sym_6360 : ∀ q : ℕ, 0 ≤ log q := log_natCast_nonneg
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity)] at l
  refine ⟨q, ⟨_, _, _, H', e1, (aux_sym_1573 _ _ NormedField.valuation _ _ H' e1 (aux_sym_1604 _ qp (Padic.norm_p_lt_one (p := q)) n1)).2.1⟩,
    fun z => nd (z.mul_right _), hK _ _ _ _ _ _ (aux_sym_6360 _) (aux_sym_6360 _) (aux_sym_6360 _) (add_nonneg (Nat.cast_nonneg _) (by
      rw [log_abs]; exact log_intCast_nonneg _)) (by exact_mod_cast dg.trans_eq (one_mul _)) lt ((he L).trans (mul_le_mul
        (by exact_mod_cast Nat.pow_le_pow_left (dg.trans_eq (one_mul _)) e) ?_ (sum_nonneg fun q _ => aux_sym_6360 q) (Nat.cast_nonneg _))) l⟩
  refine (sum_le_sum_of_subset_of_nonneg (fun q m => Nat.mem_primeFactors.2 ⟨Nat.prime_of_mem_primeFactors m, un q
    (Nat.prime_of_mem_primeFactors m) (Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors m)), r1.ne'⟩) fun q _ _ => aux_sym_6360 q).trans ?_
  have p0 := fun q (m : q ∈ r₁.primeFactors) => Nat.pos_of_mem_primeFactors m
  rw [← log_prod fun q m => Nat.cast_ne_zero.2 (p0 q m).ne', ← Nat.cast_prod]
  exact log_le_log (Nat.cast_pos.2 (prod_pos p0)) (Nat.cast_le.2 (Nat.le_of_dvd r1 r₁.prod_primeFactors_dvd))
end aux_sym_6671.aux_sym_4504.A
