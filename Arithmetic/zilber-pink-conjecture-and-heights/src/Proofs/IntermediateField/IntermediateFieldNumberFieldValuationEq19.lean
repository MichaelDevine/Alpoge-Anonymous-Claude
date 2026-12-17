import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyIff5

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.A
open Matrix Finset Polynomial aux_sym_6671.L Module NumberField H IntermediateField
open Real (log log_le_log log_pow log_mul log_le_self log_le_sub_one_of_pos log_natCast_nonneg log_intCast_nonneg log_abs log_prod
  log_nonneg)
section
variable {F Γ : Type} [Field F] [CharZero F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)
theorem aux_sym_1604 {q r : ℕ} (h : q.Prime) (l : v q < 1) (nd : ¬ q ∣ r) (k : ℤ) (d : k ∣ r) : v k = 1 := by
  refine (show v k ≤ 1 from intCast_mem v.integer k).eq_or_lt.resolve_right fun w => ?_
  obtain ⟨a, b, e⟩ := (Nat.isCoprime_iff_coprime.2 (h.coprime_iff_not_dvd.2 nd)).of_isCoprime_of_dvd_right d
  have i : ∀ (a : ℤ) (u : F), v u < 1 → v (a * u) < 1 := fun a u s => (map_mul _ _ _).trans_lt
    ((mul_le_of_le_one_left' (show v a ≤ 1 from intCast_mem v.integer a)).trans_lt s)
  refine (v.map_add_lt (i a _ l) (i b _ w)).ne ?_
  rw [show (a : F) * q + b * k = 1 by exact_mod_cast e, map_one]
theorem aux_decl_173 {n c N j : ℕ} {L : MatrixSumStruct n} {h : aux_sym_3583 n F} {E} {π δ : aux_sym_5046 n ℚ} {R : ℤ} {ν : ℤ[X]} (H : aux_sym_4159 L c h E) (e : E 0 = aux_sym_8633 F π)
    (d : aux_sym_7836.aux_sym_10647 (N ^ j) δ) (t : aeval ((N : ℚ) • δ) ν = (R : ℚ) • π)
    (u : ∀ k : ℤ, k ∣ (N * R.natAbs * ((2 * c).factorial * (aux_sym_9261 L ℤ).det.natAbs) : ℕ) → v k = 1) :
    (∀ a, h a ∈ v.integer) ∧ (∀ i, AuxStruct101 v.integer (E i)) ∧ ∀ k : ℤ, k ∣ ((2 * c).factorial : ℕ) → v k = 1 := by
  obtain ⟨-, -, A, -, hA, -⟩ := d
  have s : ∀ (k : ℚ) (Y : aux_sym_5046 n ℚ), v k = 1 → (AuxStruct101 v.integer (aux_sym_8633 F (k • Y)) ↔ AuxStruct101 v.integer (aux_sym_8633 F Y)) := fun k Y w =>
    forall₂_congr fun a b => by
      rw [map_smul, Matrix.smul_apply, Rat.smul_def, Valuation.mem_integer_iff, map_mul, w, one_mul, Valuation.mem_integer_iff]
  have aux_sym_10678 := u N (Int.natCast_dvd_natCast.2 ((Dvd.intro _ rfl).mul_right _))
  rw [Int.cast_natCast] at aux_sym_10678
  have i0 : AuxStruct101 v.integer (aux_sym_8633 F (aux_sym_7836.aux_sym_3395 A)) := fun a b =>
    Set.mem_of_eq_of_mem (map_intCast (algebraMap ℚ F) (A a b)) (intCast_mem v.integer _)
  rw [hA, s _ δ (by rw [Rat.cast_natCast, Nat.cast_pow, map_pow, aux_sym_10678, one_pow]), ← s N δ (by rwa [Rat.cast_natCast])] at i0
  have aux_sym_7635 := i0.aux_sym_5461 ν
  rw [show aeval (aux_sym_8633 F ((N : ℚ) • δ)) ν = aux_sym_8633 F (aeval ((N : ℚ) • δ) ν) from aeval_algHom_apply (aux_sym_8633 F).toRingHom.toIntAlgHom _ ν, t,
    s R π (by rw [Rat.cast_intCast]; exact u R (Int.dvd_natCast.2 ((Dvd.intro_left _ rfl).mul_right _))), ← e] at aux_sym_7635
  have aux_sym_4725 := H.int v (u _ (Int.dvd_natCast.2 ((Dvd.intro_left _ rfl).mul_left _))) aux_sym_7635
  have u' := fun (k : ℤ) (w : k ∣ ((2 * c).factorial : ℕ)) => u k (w.trans (Int.natCast_dvd_natCast.2 ((Dvd.intro _ rfl).mul_left _)))
  exact ⟨aux_sym_4725, H.aux_sym_208 (fun k w => by rw [Valuation.mem_integer_iff, map_inv₀, u' k w, inv_one]) aux_sym_4725, u'⟩
end
theorem aux_sym_373 (m e n W c : ℕ) : ∃ K : ℕ, ∀ a b d l t q : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ t → 0 ≤ d + l → d ≤ m → t ≤ (n + 1 : ℕ) * a + n + W →
    l ≤ (m ^ e : ℕ) * t → q ≤ (d + l + (b + t) + 2) ^ c → q ≤ (a + b + 2) ^ K :=
  ⟨_, fun a b d l t q a0 aux_sym_3389 t0 d0 hd ht hl hq =>
    have z : 2 ≤ a + b + 2 := by linarith
    have T := ((((Le.c z (n + 1)).mul (j := 1) ⟨z, a0, by linarith⟩).add (Le.c z n)).add (Le.c z W)).aux_decl_157 t0 ht
    hq.trans ((((((Le.c z m).add ((Le.c z (m ^ e)).mul T)).add (Le.add (i := 1) ⟨z, aux_sym_3389, by linarith⟩ T)).add (Le.c z 2)).aux_decl_157
      (b := d + l + (b + t) + 2) (by linarith) (by rw [Nat.cast_two]; linarith)).pow c).2.2⟩
def AuxNs4126 (D : AuxStruct54) (c : ℕ) (π : aux_sym_5046 D.n ℚ) (q : ℕ) : Prop := ∃ (_ : Fact q.Prime) (h : aux_sym_3583 D.n ℚ_[q]) (E : ℤ → aux_sym_5046 D.n ℚ_[q]),
  aux_sym_4159 D.L c h E ∧ E 0 = aux_sym_8633 _ π ∧ ∀ i a b, ‖E i a b‖ ≤ 1
theorem aux_sym_2003 (wr : polyFinrankDef_3) (aux_sym_1524 : AuxNs5964.detNormAevalDef) (f1 : aux_sym_2859.aux_sym_5369) (aux_sym_5212 : aux_sym_9078.aux_sym_6091.auxDef_3853) (aux_sym_6495 : aux_sym_9078.aux_sym_6091.auxDef_2625) (ch : E.aux_sym_8136) (D : AuxStruct54) : ∃ c c' : ℕ,
    ∀ 𝔱 x δ (N j : ℕ), AuxNs6081 D 𝔱 x → AuxNs742 D 𝔱 δ → (∀ z, δ *ᵥ z = z → z ∈ 𝔱) → 0 < N → IsIntegral ℤ ((N : ℚ) • δ) → aux_sym_7836.aux_sym_10647 (N ^ j) δ →
      ∃ π, aux_sym_1158 𝔱 π ∧ ∀ r : ℕ, 0 < r → ∃ q, AuxNs4126 D c π q ∧ ¬ q ∣ r ∧ (q : ℝ) ≤ (log N + log r + 2) ^ c' := by
  classical
  obtain ⟨c, hc⟩ := complex_eq_lem_533 wr D
  obtain ⟨e, he⟩ := aux_sym_6495
  obtain ⟨cH, ch⟩ := ch
  have aux_sym_5737 : 0 < (2 * c).factorial * (aux_sym_9261 D.L ℤ).det.natAbs := mul_pos (Nat.factorial_pos _) (Int.natAbs_pos.2 fun z =>
    det_ne_zero_lem_7 (R := ℚ) D.mem ((Int.cast_det (aux_sym_9261 D.L ℤ)).symm.trans (by rw [z, Int.cast_zero])))
  refine ⟨c, (aux_sym_373 (Fintype.card (I c → I c)) e D.n ((2 * c).factorial * (aux_sym_9261 D.L ℤ).det.natAbs) cH).imp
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
theorem aux_decl_413 {Q : ℕ → Prop} {a Y : ℝ} {c A p : ℕ} (aux_sym_9284 : ∀ q, Q q → 0 < q) (p0 : 0 < p) (a0 : 0 ≤ a) (aux_sym_6754 : 1 ≤ Y)
    (h : ∀ r : ℕ, 0 < r → ∃ q, Q q ∧ ¬ q ∣ r ∧ (q : ℝ) ≤ (a + log r + 2) ^ c) (l : (a + (p + A * log Y) + 2) ^ c ≤ Y) :
    ∀ i ≤ A, ∃ s : Finset ℕ, s.card = i ∧ ∀ q ∈ s, Q q ∧ q ≠ p ∧ (q : ℝ) ≤ Y := fun i => by
  induction i with
  | zero => exact fun _ => ⟨∅, rfl, by simp⟩
  | succ i ih =>
    intro m
    obtain ⟨s, rfl, t⟩ := ih (by omega)
    have s0 := fun q (m : q ∈ s) => Nat.cast_pos (α := ℝ).2 (aux_sym_9284 q (t q m).1)
    obtain ⟨q, u, nd, w⟩ := h (p * ∏ q ∈ s, q) (mul_pos p0 (prod_pos fun q m => aux_sym_9284 q (t q m).1))
    refine ⟨insert q s, card_insert_of_notMem fun z => nd ((dvd_prod_of_mem _ z).mul_left p), forall_mem_insert _ _ _ |>.2
      ⟨⟨u, fun z => nd (z ▸ Dvd.intro _ rfl), w.trans ((pow_le_pow_left₀ (by linarith [log_natCast_nonneg (p * ∏ q ∈ s, q)]) ?_ c).trans l)⟩, t⟩⟩
    have := sum_le_card_nsmul s (fun q : ℕ => log q) _ fun q m => log_le_log (s0 q m) (t q m).2.2
    rw [Nat.cast_mul, Nat.cast_prod, log_mul (by positivity) (prod_pos s0).ne', log_prod fun q m => (s0 q m).ne']
    rw [nsmul_eq_mul] at this
    linarith [log_le_self (p.cast_nonneg (α := ℝ)), mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 (show s.card ≤ A by omega))
      (log_nonneg aux_sym_6754)]

end aux_sym_6671.aux_sym_4504.A
