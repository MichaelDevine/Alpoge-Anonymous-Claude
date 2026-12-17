module
public import Proofs.Valuation.ValuationMvpolyPolyLe13
public import Proofs.Galois.GaloisIntermediateFieldNumberFieldNeZero
public import Proofs.NumberField.NumberFieldMatrixLogLe5
public import Proofs.NumberField.NumberFieldFinrankIdeal22
public import Proofs.NumberField.NumberFieldNeZero
public import Proofs.NumberField.NumberFieldPlaceMatrixEq14

@[expose] public section

open AuxNs3019 aux_sym_4157 UpperHalfPlane Matrix Finset Real Module NumberField IsDedekindDomain
open scoped MatrixGroups Classical

namespace AuxNs3512.I
open H A
noncomputable section
variable {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [NumberField L]

def aux_sym_4529 (p : ℕ) (τ : ℍ) : Set ℂ := {z | z ^ 3 = aux_sym_10519 τ} ∪ {z | z ^ 2 = aux_sym_10519 τ - 1728} ∪ (aux_sym_6141 p · τ) '' {a | a ≠ 0}

theorem aux_lem_31358 (τ : ℍ) : (aux_sym_4529 p τ).Finite :=
  have h : ∀ (n : ℕ) (t : ℂ), {z | z ^ (n + 1) = t}.Finite := fun n t =>
    (Polynomial.nthRoots (n + 1) t).finite_toSet.subset fun _ => (Polynomial.mem_nthRoots n.succ_pos).2
  ((h 2 _).union (h 1 _)).union (Set.toFinite _)

theorem aux_mem_lem_1957 {τ : ℍ} (h : IsIntegral ℚ (aux_sym_10519 τ)) : ∀ z ∈ aux_sym_4529 p τ, IsIntegral ℚ z := fun z hz => aux_lem_11204 fun O o => by
  rcases hz with (e | e) | ⟨a, ha, rfl⟩
  · exact aux_sym_1474 (n := 3) (by simp) (e.out ▸ o _ h)
  · exact aux_sym_1474 (n := 2) (by simp) (e.out ▸ sub_mem (o _ h) (natCast_mem O 1728))
  · exact mem_of_zmod_complex_lem_2 (o _ (by simpa using isIntegral_algebraMap (R := ℚ) (A := ℂ) (x := (6 * p)⁻¹))) (o _ h) ha

theorem aux_sym_5923 {F : Subfield ℂ} {τ : ℍ} (h : aux_sym_4529 p τ ⊆ F) {Q : aux_sym_2504} (c : auxDef_3070 Q.τ) (e : aux_sym_10519 Q.τ = aux_sym_10519 τ) :
    Q.c₄ ∈ F ∧ Q.c₆ ∈ F ∧ aux_sym_10519 τ ∈ F ∧ ∀ a b, b ≠ 0 → aux_sym_6141 p a Q.τ = aux_sym_6141 p b τ → Q.x p a ∈ F := by
  have aux_sym_6438 : Q.c₄ ∈ F := h (.inl (.inl ((aux_sym_3718 Q).symm.trans e)))
  have aux_sym_1912 : Q.c₆ ∈ F := h (.inl (.inr (e ▸ (aux_eq_lem_540 Q).symm)))
  refine ⟨aux_sym_6438, aux_sym_1912, e ▸ aux_sym_3718 Q ▸ pow_mem aux_sym_6438 3, fun a b hb x => ?_⟩
  have aux_sym_9071 : Q.c₄ ≠ 0 := fun z => (aux_ne_zero_lem_550 c).1 (by simp [aux_sym_3718, z])
  have aux_sym_6223 : Q.c₆ ≠ 0 := fun z => (aux_ne_zero_lem_550 c).2 (sub_eq_zero.1 (by simp [aux_eq_lem_540, z]))
  have := aux_sym_5446 (N := p)
  convert div_mem (h (.inr ⟨b, hb, x.symm⟩)) (mul_mem (mul_mem (natCast_mem F (12 * p)) aux_sym_6438) aux_sym_1912) using 1
  rw [aux_eq_lem_5414]; push_cast; field_simp

theorem zeta {O : ValuationSubring ℂ} (h : O.valuation p = 1) {a b : ZMod p}
    (n : O.valuation (ZMod.stdAddChar a - ZMod.stdAddChar b) < 1) : a = b := by
  by_contra c
  have m : ∀ x : ZMod p, O.valuation (ZMod.stdAddChar x) ≤ 1 := fun x => aux_sym_4613 (aux_sym_1474 (Fact.out : p.Prime).ne_zero (by
    rw [← AddChar.map_nsmul_eq_pow]; simp [one_mem]))
  have k : ∀ i : ℕ, O.valuation (ZMod.stdAddChar ((i : ZMod p) * (a - b)) - 1) < 1 := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      have := aux_lem_16449 ((map_mul _ _ _).trans_le (mul_le_one' (m _) (m _))) (m (-b)) (aux_lem_16449 (m _) (m b) ih n)
        (show O.valuation (ZMod.stdAddChar (-b) - _) < 1 by simp)
      simp only [one_mul, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one] at this
      convert this using 4
      push_cast; ring
  have := Valuation.map_sum_lt O.valuation one_ne_zero fun (x : ZMod p) (_ : x ∈ univ) => k x.val
  simp [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), sub_eq_zero, c, h] at this

theorem aux_sym_210 {w : HeightOneSpectrum (𝓞 L)} {x : L} (h : x ≠ 0) : w.valuation L x = WithZero.exp (-aux_sym_7900 w x) := by
  rw [aux_sym_7900, neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).2 h)]

theorem aux_lem_26944 (w : HeightOneSpectrum (𝓞 L)) {n : ℕ} (h : ¬F.aux_sym_267 w ∣ n) : w.valuation L n = 1 := by
  simpa using F.aux_lem_65 w (mt (F.aux_lem_297 w n).1 h)

abbrev AuxNs149 (p : ℕ) (ι : L →+* ℂ) (j j' : L) (P : aux_sym_2504) (w : HeightOneSpectrum (𝓞 L)) (s : Finset aux_sym_2504) (k : aux_sym_2504 → ℕ) : Prop :=
  P ∉ s ∧ Set.InjOn (fun Q : aux_sym_2504 => (Q.c₄, Q.c₆)) (insert P s : Finset aux_sym_2504) ∧ ∀ Q ∈ s,
    aux_sym_7900 w (6 * p : L) = 0 ∧ 0 ≤ aux_sym_7900 w j ∧ 0 ≤ aux_sym_7900 w j' ∧ 1 ≤ k Q ∧ AuxNs1940 ι w (k Q) Q.c₄ P.c₄ ∧
      AuxNs1940 ι w (k Q) Q.c₆ P.c₆ ∧ ∀ a, a ≠ 0 → AuxNs1940 ι w 1 (Q.x p a) (P.x p a)

theorem aux_sym_195 [IsGalois ℚ L] (hW : AuxNs6595) (hE : Ext) (hC : AuxNs39) (Φ : AuxNs3026) (hp : 37 ≤ p) (ι : L →+* ℂ) {τ : ℍ} (c : auxDef_3070 τ)
    {j : L} (hj : ι j = aux_sym_10519 τ) {T : Type} {Q : T → aux_sym_2504} {U : T → Sub p} {j' : T → L} (hj' : ∀ t, ι (j' t) = aux_sym_10519 (Q t).τ)
    (aux_sym_5928 : ∀ ρ : ℂ ≃+* ℂ, ∃ t N, N ∈ U t ∧ ρ (aux_sym_10519 τ) = aux_sym_10519 (Q t).τ ∧
      (∀ a, a ≠ 0 → ρ (aux_sym_6141 p a τ) = aux_sym_6141 p (N *ᵥ a) (Q t).τ) ∧ ρ (zmodComplexDef_20 p) = zmodComplexDef_20 p ^ N.det.val)
    (w : HeightOneSpectrum (𝓞 L)) {y : ℕ} (ly : F.aux_sym_267 w ^ 2 ≤ y) (aux_sym_10106 : ¬F.aux_sym_267 w ∣ 6 * p)
    (aux_sym_6612 : zmodComplexDef_20 p ∈ ι.fieldRange) (r1 : aux_sym_4529 p τ ⊆ ι.fieldRange) (r2 : ∀ t, aux_sym_4529 p (Q t).τ ⊆ ι.fieldRange)
    (aux_sym_1252 : ∀ B, aux_sym_4529 p (aux_sym_10341 (F.aux_sym_267 w) B τ) ⊆ ι.fieldRange) (ex : ∀ t X, aux_sym_9908 X τ (Q t).τ → X.det ≠ F.aux_sym_267 w)
    (fx : ∀ ρ, auxDef_11916 w ρ → ρ j = j) (v0 : w.valuation L j = 1) (v1 : w.valuation L (j - 1728) = 1) :
    ∃ t s k, AuxNs149 p ι j (j' t) (Q t) w s k ∧ (aux_sym_8790 w : ℝ) ≤ ∑ R ∈ s, (lo y (U t) τ R.τ * k R : ℝ) := by
  have hl := F.prime_lem_30 w
  obtain ⟨O, o⟩ := (hW L).2.2.2 ι w
  have lt : ∀ x, O.valuation (ι x) < 1 ↔ w.valuation L x < 1 := fun x => O.mem_nonunits_iff.symm.trans (o x).2
  have le : ∀ x z, z ≠ 0 → (O.valuation (ι x) ≤ O.valuation (ι z) ↔ w.valuation L x ≤ w.valuation L z) := fun x z h => by
    rw [← div_le_one₀ (by simpa [zero_lt_iff] using h), ← div_le_one₀ (b := w.valuation L z) (by simpa [zero_lt_iff] using h),
      ← map_div₀, ← map_div₀, ← map_div₀, O.valuation_le_one_iff, (o _).1]
  have eq : ∀ x, w.valuation L x = 1 → O.valuation (ι x) = 1 := fun x h =>
    le_antisymm (aux_sym_4613 ((o x).1.2 h.le)) (not_lt.1 (mt (lt x).1 h.not_lt))
  obtain ⟨σ, f1, f2⟩ := aux_decl_111 w
  obtain ⟨ρ, hρ⟩ := (hE L ι).1 (ι.comp σ.toRingEquiv.toRingHom)
  have fr : ∀ z ∈ ι.fieldRange, z ∈ O → O.valuation (ρ z - z ^ F.aux_sym_267 w) < 1 := by
    rintro _ ⟨x, rfl⟩ h
    simpa [hρ] using (lt _).2 (f1 x ((o x).1.1 h))
  obtain ⟨t, N, hN, e, ex', ζ⟩ := aux_sym_5928 ρ
  obtain ⟨P, rfl⟩ := aux_eq_lem_2406 τ
  have v6 := aux_lem_26944 w aux_sym_10106
  have h : (6 * p : ℂ)⁻¹ ∈ O := by simpa [map_ofNat] using (o (6 * p : ℕ)⁻¹).1.2 (by rw [map_inv₀, v6, inv_one])
  have u0 := eq _ v0
  have u1 := eq _ v1
  have aux_sym_8753 := aux_eq_lem_8569 (by rw [map_pow, u0, one_pow]) (fr _ ⟨_, rfl⟩ (aux_sym_5023 u0.le))
  have aux_sym_10939 := aux_eq_lem_8569 (by rw [map_pow, u1, one_pow]) (fr _ ⟨_, rfl⟩ (aux_sym_5023 u1.le))
  simp only [map_sub, map_ofNat, hj, e] at u0 u1 aux_sym_8753 aux_sym_10939
  have h_step_21965 := aux_sym_5023 u0.le
  have aux_sym_10603 : w.valuation L (j' t) = 1 := le_antisymm ((o _).1.1 (aux_sym_5023 (hj' t ▸ aux_sym_8753.le))) (not_lt.1 fun z =>
    aux_sym_8753.not_lt (hj' t ▸ (lt _).2 z))
  rw [aux_sym_3718, map_pow, pow_eq_one_iff_left (by simp)] at u0 aux_sym_8753
  rw [aux_eq_lem_540, map_pow, pow_eq_one_iff_left (by simp)] at u1 aux_sym_10939
  have aux_sym_7933 : (F.aux_sym_267 w : L) ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
  have aux_sym_2809 : N.det = F.aux_sym_267 w := zeta (aux_sym_112 h).2.2 (by
    have := fr _ aux_sym_6612 (mem_of_complex_lem_105 (N := p) (Subring.subset_closure rfl))
    rwa [ζ, zmodComplexDef_20, ← AddChar.map_nsmul_eq_pow, ← AddChar.map_nsmul_eq_pow, nsmul_one, nsmul_one,
      ZMod.natCast_zmod_val] at this)
  obtain ⟨S, s1, s2⟩ := aux_decl_367 Φ hl aux_sym_10106 (by simpa using (lt _).2 (F.aux_lt_lem_498 w)) h u0 u1 aux_sym_8753 aux_sym_10939 aux_sym_2809
    (fun a ha => ex' a ha ▸ fr _ (r1 (.inr ⟨a, ha, rfl⟩)) (mem_of_zmod_complex_lem_2 h h_step_21965 ha))
    (by simpa [← e, ← hj, hρ] using (le _ _ aux_sym_7933).2 (f2 j v0.le fx))
  have : Nonempty aux_sym_2504 := ⟨P⟩
  choose! R X x1 aux_sym_9368 aux_sym_9616 aux_sym_647 aux_sym_3929 aux_sym_3541 aux_sym_3114 using fun B b => (s2 B b).2
  have ne : ∀ B ∈ S, aux_sym_10519 (R B).τ ≠ aux_sym_10519 (Q t).τ := fun B b z => by
    obtain ⟨g, z⟩ := (aux_lem_26786.1.2 _ _).1 z
    exact ex t _ (z ▸ aux_lem_18088 (aux_lem_30797 g _) (x1 B b)) (by rw [det_mul, g.2, one_mul, aux_sym_9368 B b])
  have inj : ∀ B ∈ S, ∀ B' ∈ S, aux_sym_10519 (R B).τ = aux_sym_10519 (R B').τ → B = B' := fun B b B' b' z =>
    injective_of_prime_lem_3 hl c ((aux_sym_647 B b).symm.trans (z.trans (aux_sym_647 B' b')))
  have g1 := fun B b => aux_sym_5923 (aux_sym_1252 B) (D.aux_sym_7545 c (x1 B b)) (aux_sym_647 B b)
  have g2 := aux_sym_5923 (r2 t) (D.aux_sym_5766 hC c e) rfl
  obtain ⟨d, hd⟩ : ∃ d : aux_sym_2504 → L, ∀ B ∈ S, ι (d (R B)) = aux_sym_10519 (R B).τ - aux_sym_10519 (Q t).τ :=
    ⟨fun R => Function.invFun ι (aux_sym_10519 R.τ - aux_sym_10519 (Q t).τ), fun B b =>
      Function.invFun_eq (sub_mem (aux_sym_647 B b ▸ (g1 B b).2.2.1) g2.2.2.1)⟩
  have d0 : ∀ B ∈ S, d (R B) ≠ 0 := fun B b z => ne B b (sub_eq_zero.1 (by rw [← hd B b, z, map_zero]))
  have d1 : ∀ B ∈ S, 0 < aux_sym_7900 w (d (R B)) := fun B b => by
    have := (lt _).1 (hd B b ▸ aux_sym_647 B b ▸ (s2 B b).1)
    rwa [aux_sym_210 (d0 B b), ← WithZero.exp_zero, WithZero.exp_lt_exp, neg_lt_zero] at this
  have cg : ∀ B ∈ S, ∀ z z', z - z' ∈ ι.fieldRange → O.valuation (z - z') = O.valuation (aux_sym_10519 (R B).τ - aux_sym_10519 (Q t).τ) →
      AuxNs1940 ι w (aux_sym_7900 w (d (R B))).toNat z z' := fun B b z z' ⟨a, ha⟩ k => ⟨a, ha, by
    rw [Int.toNat_of_nonneg (d1 B b).le, ← aux_sym_210 (d0 B b), ← le _ _ (d0 B b), hd B b, ← k]
    exact (congrArg _ ha).le⟩
  refine ⟨t, S.image R, fun R => (aux_sym_7900 w (d R)).toNat, ⟨fun z => ?_, fun a ha b hb z => ?_, fun a ha => ?_⟩, ?_⟩
  · obtain ⟨B, b, z⟩ := mem_image.1 z
    exact ne B b (by rw [z])
  · have z : aux_sym_10519 a.τ = aux_sym_10519 b.τ := by rw [aux_sym_3718, aux_sym_3718, (Prod.mk.inj z).1]
    simp only [coe_insert, coe_image, Set.mem_insert_iff, Set.mem_image, mem_coe] at ha hb
    rcases ha with rfl | ⟨B, x, rfl⟩ <;>      rcases hb with rfl | ⟨B', x', rfl⟩
    exacts [rfl, absurd z.symm (ne _ x'),     absurd z (ne _ x), congrArg R (inj _ x _ x' z)]
  · obtain ⟨B, b, rfl⟩ := mem_image.1 ha
    refine ⟨by simpa [aux_sym_7900] using congrArg WithZero.log v6, by simp [aux_sym_7900, v0], by simp [aux_sym_7900, aux_sym_10603],
      Int.lt_toNat.2 (d1 B b), cg B b _ _ (sub_mem (g1 B b).1 g2.1) (aux_sym_3929 B b),
      cg B b _ _ (sub_mem (g1 B b).2.1 g2.2.1) (aux_sym_3541 B b), fun a ha => ?_⟩
    obtain ⟨k, a', n, z⟩ := aux_sym_3114 B b a ha
    obtain ⟨x, hx⟩ := sub_mem ((g1 B b).2.2.2 a a' n z) (g2.2.2.2 a a ha rfl)
    refine ⟨x, hx, ?_⟩
    rcases eq_or_ne x 0 with rfl | x0
    · simp
    have := (lt x).1 (hx ▸ k)
    rw [aux_sym_210 x0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at this
    rw [aux_sym_210 x0, WithZero.exp_le_exp]; omega
  · rw [prod_congr rfl fun B b => by rw [← aux_sym_647 B b, ← hd B b], ← map_prod, ← map_prod, ← map_natCast ι, le _ _ aux_sym_7933,
      aux_sym_210 aux_sym_7933, aux_sym_210 (prod_ne_zero_iff.2 d0), WithZero.exp_le_exp, neg_le_neg_iff, F.sum_prod_eq_of_finset_lem_10 _ _ _ d0] at s1
    rw [sum_image fun B b B' b' z => inj B b B' b' (by rw [z])]
    refine (Int.cast_le.2 s1).trans ?_
    push_cast
    refine sum_le_sum fun B b => ?_
    rw [← Int.cast_natCast (Int.toNat _), Int.toNat_of_nonneg (d1 B b).le]
    refine le_mul_of_one_le_left (Int.cast_nonneg (d1 B b).le) (Nat.one_le_cast.2 (le_of_det_lem_12 c (x1 B b) (fun z => aux_sym_10106 ?_)
      (aux_sym_9616 B b ▸ hN) (by omega) (by rw [aux_sym_9368 B b]; exact_mod_cast (by simpa using ly))))
    rw [← aux_sym_9616 B b, z, det_zero, eq_comm, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq Fact.out hl] at aux_sym_2809
    exact aux_sym_2809 ▸ dvd_mul_left _ _

theorem sum_eq_of_finset_lem_138 {ι : Type} (s : Finset ι) (b : ι → HeightOneSpectrum (𝓞 L) → ℝ) (h : ∀ i ∈ s, (b i).support.Finite) :
    aux_decl_264 (∑ i ∈ s, b i) = ∑ i ∈ s, aux_decl_264 (b i) := by
  simp only [aux_decl_264, Finset.sum_apply, sum_mul, ← sum_div]
  rw [finsum_sum_comm]
  exact fun i hi => (h i hi).subset fun w => left_ne_zero_of_mul

theorem aux_le_lem_7853 (x : L) : aux_decl_264 (fun w => max 0 (aux_sym_7900 w x : ℝ)) ≤ ht x := by
  rw [aux_decl_264, div_le_iff₀' (Nat.cast_pos.2 finrank_pos), show ht x = ht x⁻¹ by rw [ht, ht, Height.logHeight₁_inv],
    finrank_lem_9]
  refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => posLog_nonneg) (le_of_eq ?_)
  simp [aux_sym_7900]

end
end AuxNs3512.I
