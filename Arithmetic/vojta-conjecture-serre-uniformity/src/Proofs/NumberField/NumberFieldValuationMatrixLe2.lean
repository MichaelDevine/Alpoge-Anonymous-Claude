module
public import Proofs.Galois.GaloisNumberFieldValuation4

@[expose] public section

open AuxNs3019 aux_sym_4157 UpperHalfPlane Matrix Finset Real Module NumberField IsDedekindDomain
open scoped MatrixGroups Classical

namespace AuxNs3512.I
open H A
noncomputable section

theorem aux_sym_5528 {p : ℕ} (hp : 37 ≤ p) {q : ℝ} (aux_sym_1323 : 1 ≤ q) (qp : q ^ 2 ≤ p) (E : Finset ℕ) :
    q ^ 2 ≤ 2 * ∑ l ∈ ((Ioc 0 ⌊q ^ 2⌋₊).filter Nat.Prime) \ E, log l + (2 * E.card + 10 * q) * log p := by
  have x1 : 1 ≤ q ^ 2 := one_le_pow₀ aux_sym_1323
  have h_step_50943 : (37 : ℝ) ≤ p := by exact_mod_cast hp
  have t := Chebyshev.theta_ge' x1
  have l1 : 1 ≤ log p := by rw [le_log_iff_exp_le (by positivity)]; linarith [exp_one_lt_d9]
  have a : log (q ^ 2) ≤ log p := log_le_log (by positivity) qp
  have b : log (q ^ 2 + 2) ≤ 2 * log p := by
    rw [show 2 * log p = log (p ^ 2) by simp]; exact log_le_log (by positivity) (by nlinarith)
  rw [sqrt_sq (by positivity), Chebyshev.theta, ← sum_inter_add_sum_sdiff _ E] at t
  have c := sum_le_card_nsmul (((Ioc 0 ⌊q ^ 2⌋₊).filter Nat.Prime) ∩ E) (fun l => log l) (log p) fun l hl => by
    have := mem_Ioc.1 (mem_filter.1 (mem_inter.1 hl).1).1
    exact log_le_log (Nat.cast_pos.2 this.1) (((Nat.le_floor_iff (by positivity)).1 this.2).trans qp)
  have d := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 (card_le_card
    (inter_subset_right (s₁ := (Ioc 0 ⌊q ^ 2⌋₊).filter Nat.Prime) (s₂ := E)))) (zero_le_one.trans l1)
  rw [nsmul_eq_mul] at c
  nlinarith [log_two_gt_d9, mul_le_mul_of_nonneg_left a (zero_le_one.trans aux_sym_1323), mul_le_mul aux_sym_1323 l1 zero_le_one (by positivity),
    mul_le_mul_of_nonneg_right aux_sym_1323 (zero_le_one.trans l1)]

theorem aux_lem_5131 (hW : AuxNs6595) (hE : Ext) (hC : AuxNs39) (hI : detRingHomComplexDef_2) (Φ : AuxNs3026) (hR : auxDef_1317) (hG : AuxNs6593) : aux_sym_340 := by
  intro p _ K _ _ ι τ φ j hp hj S ce
  obtain ⟨T, _, Q, U, aux_sym_10075, hU, aux_sym_5928, hm⟩ := aux_decl_356 hE hC hI hp hj S ce
  obtain ⟨aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := det_eq_zero_lem_2 φ
  have qp : aux_sym_8905 φ ^ 2 ≤ p := by rw [aux_sym_4257]; exact pow_le_pow_right₀ aux_sym_1323 (by split_ifs <;> simp)
  have p0 := (Fact.out : p.Prime).pos
  choose cl σ hσ using hU
  have int : ∀ (κ : K →+* ℂ) x, IsIntegral ℚ (κ x) := fun κ x => (Algebra.IsIntegral.isIntegral x).map κ.toRatAlgHom
  have aux_sym_9412 : IsIntegral ℚ (aux_sym_10519 τ) := hj ▸ int ι j
  let bs := finBasis ℚ K
  obtain ⟨L, _, _, hL⟩ := field (Z := (⋃ κ : K →+* ℂ, Set.range (κ ∘ bs)) ∪ {zmodComplexDef_20 p} ∪ aux_sym_4529 p τ ∪ (⋃ t, aux_sym_4529 p (Q t).τ) ∪
      ⋃ l ∈ {l ≤ p | l.Prime}, ⋃ B, aux_sym_4529 p (aux_sym_10341 l B τ))
    (((((Set.finite_iUnion fun _ => Set.finite_range _).union (Set.finite_singleton _)).union (aux_lem_31358 _)).union
      (Set.finite_iUnion fun _ => aux_lem_31358 _)).union (((Set.finite_le_nat p).subset fun _ h => h.1).biUnion
        fun _ _ => Set.finite_iUnion fun _ => aux_lem_31358 _)) (by
    simp only [Set.mem_union, Set.mem_iUnion]
    rintro z ((((⟨κ, i, rfl⟩ | rfl) | h) | ⟨t, h⟩) | ⟨l, hl, B, h⟩)
    · exact int _ _
    · exact aux_lem_11204 fun O _ => mem_of_complex_lem_105 (N := p) (Subring.subset_closure rfl)
    · exact aux_mem_lem_1957 aux_sym_9412 z h
    · exact aux_mem_lem_1957 (hσ t ▸ hj ▸ int ((σ t).toRingHom.comp ι) j) z h
    · exact aux_mem_lem_1957 (aux_lem_11204 fun O o => mem_of_prime_lem_48 Φ hl.2 (o _ aux_sym_9412) B) z h)
  have : NumberField L := {}
  let h_step_39398 := algebraMap L ℂ
  have hL := hL.trans (show (L : Set ℂ) ⊆ h_step_39398.fieldRange from fun z hz => ⟨⟨z, hz⟩, rfl⟩)
  simp only [Set.union_subset_iff, Set.iUnion_subset_iff, Set.singleton_subset_iff] at hL
  obtain ⟨⟨⟨⟨h_step_34346, aux_sym_6612⟩, r1⟩, r2⟩, aux_sym_1252⟩ := hL
  have em : ∀ κ : K →+* ℂ, ∃ f : K →+* L, ∀ x, h_step_39398 (f x) = κ x := fun κ => ⟨κ.codRestrict L fun x => by
    rw [← bs.sum_repr x, map_sum]
    refine sum_mem fun i _ => ?_
    obtain ⟨y, e⟩ := h_step_34346 κ ⟨i, rfl⟩
    rw [map_rat_smul]
    exact L.smul_mem ((show (y : ℂ) = κ (bs i) from e) ▸ y.2), fun _ => rfl⟩
  clear_value h_step_39398
  obtain ⟨f, hf⟩ := em ι
  choose g hg using fun t => em ((σ t).toRingHom.comp ι)
  have hj' : ∀ t, h_step_39398 (g t j) = aux_sym_10519 (Q t).τ := fun t => by rw [hg, ← hσ, ← hj]; rfl
  have hh : ∀ (f : K →+* L) x, ht (f x) = ht x := fun f x => let _ := f.toAlgebra; alg_hom_eq_of_number_field_lem_3 x
  obtain ⟨e1, aux_sym_7835, pl, -⟩ := hW L
  have e0 : ∀ w : HeightOneSpectrum (𝓞 L), (0 : ℝ) ≤ aux_sym_8790 w := fun w => Int.cast_nonneg (by linarith [(e1 w).1])
  let _ := f.toAlgebra
  obtain ⟨aux_sym_4494, aux_sym_5026⟩ := hR L K
  obtain ⟨E, aux_sym_9789, h_step_42058⟩ : ∃ E : Finset ℕ, E.card ≤ 5 * finrank ℚ K ∧ ∀ l ∉ E, l.Prime → ¬l ∣ 6 * p ∧
      ∀ t X, aux_sym_9908 X τ (Q t).τ → X.det ≠ l := by
    have : ∀ t, ∃ n : ℕ, ∀ (l : ℕ) X, l.Prime → aux_sym_9908 X τ (Q t).τ → X.det = l → l = n := fun t => by
      by_cases h : ∃ (l : ℕ) (X : aux_sym_10380), l.Prime ∧ aux_sym_9908 X τ (Q t).τ ∧ X.det = l
      · obtain ⟨n, Y, a, b, c⟩ := h
        refine ⟨n, fun l X x y z => (Nat.prime_dvd_prime_iff_eq x a).1 (Int.natCast_dvd_natCast.1 ?_)⟩
        exact z ▸ c ▸ D.det_lem_2 S.cm (D.aux_sym_2612 (z ▸ (Nat.prime_iff_prime_int.1 x).squarefree)) y b
      · exact ⟨0, fun l X x y z => absurd ⟨l, X, x, y, z⟩ h⟩
    choose n hn using this
    refine ⟨{2, 3, p} ∪ univ.image n, (card_union_le _ _).trans ((add_le_add card_le_three
      (card_image_le.trans aux_sym_10075)).trans (by have := finrank_pos (R := ℚ) (M := K); omega)), fun l h hl => ?_⟩
    simp only [mem_union, mem_insert, mem_singleton, mem_image, mem_univ, true_and, not_or, not_exists] at h
    refine ⟨?_, fun t X a b => h.2 t (hn t l X hl a b).symm⟩
    rw [show 6 = 2 * 3 from rfl, hl.dvd_mul, hl.dvd_mul, Nat.prime_dvd_prime_iff_eq hl Fact.out,
      Nat.prime_dvd_prime_iff_eq hl Fact.out, Nat.prime_dvd_prime_iff_eq hl Fact.out]
    tauto
  have pr := aux_sym_5528 hp aux_sym_1323 qp E
  set Ps := ((Ioc 0 ⌊aux_sym_8905 φ ^ 2⌋₊).filter Nat.Prime) \ E with hPs
  set y := p ^ (4 - if φ.det = 0 then 3 else 2) with hy
  have aux_sym_8069 : ∀ l ∈ Ps, l.Prime ∧ l ∉ E ∧ l ≤ p ∧ l ^ 2 ≤ y := fun l h => by
    obtain ⟨a, b⟩ := mem_sdiff.1 h
    have c := (Nat.le_floor_iff (by positivity)).1 (mem_Ioc.1 (mem_filter.1 a).1).2
    exact ⟨(mem_filter.1 a).2, b, Nat.cast_le.1 (c.trans qp), by
      exact_mod_cast (le_sqrt (by positivity) (by positivity)).1 (aux_sym_1492 ▸ c)⟩
  have aux_sym_6520 : {w : HeightOneSpectrum (𝓞 L) | F.aux_sym_267 w ∈ Ps}.Finite := (Ps.finite_toSet.biUnion fun l _ =>
    ne_zero_of_number_field_lem_9 (l : L)).subset fun w h => Set.mem_biUnion h (show aux_sym_8790 w ≠ 0 by linarith [(e1 w).1])
  have key : ∀ w : HeightOneSpectrum (𝓞 L), ∃ (s : T → Finset aux_sym_2504) (k : aux_sym_2504 → ℕ),
      (∀ t, AuxNs149 p h_step_39398 (f j) (g t j) (Q t) w (s t) k ∧ (F.aux_sym_267 w ∉ Ps → s t = ∅)) ∧ (F.aux_sym_267 w ∈ Ps ∧
      (∀ ρ, auxDef_11916 w ρ → ρ (f j) = f j) ∧ w.valuation L (f j) = 1 ∧ w.valuation L (f j - 1728) = 1 →
      (aux_sym_8790 w : ℝ) ≤ ∑ t, ∑ R ∈ s t, (lo y (U t) τ R.τ * k R : ℝ)) := fun w => by
    refine (em' _).elim (fun h => ⟨fun _ => ∅, 0, fun t => by simp [AuxNs149], fun z => absurd z h⟩) fun ⟨a, b, c, d⟩ => ?_
    obtain ⟨m1, aux_sym_1112, aux_sym_9946, aux_sym_3185⟩ := aux_sym_8069 _ a
    obtain ⟨t, s, k, ok, le⟩ := aux_sym_195 hW hE hC Φ hp h_step_39398 S.cm ((hf j).trans hj) hj' aux_sym_5928 w aux_sym_3185 (h_step_42058 _ aux_sym_1112 m1).1 aux_sym_6612 r1 r2
      (aux_sym_1252 _ ⟨aux_sym_9946, m1⟩) (h_step_42058 _ aux_sym_1112 m1).2 b c d
    refine ⟨Function.update (fun _ => ∅) t s, k, fun t' => ⟨?_, fun z => absurd a z⟩, fun _ => le.trans
      (le_of_eq_of_le ?_ (single_le_sum (fun _ _ => by positivity) (mem_univ t)))⟩
    · rcases eq_or_ne t' t with rfl | n
      · rwa [Function.update_self]
      · simp [n, AuxNs149]
    · rw [Function.update_self]
  choose s k ok le using key
  have G := fun t => hG p _ y (U t) hp (Nat.one_le_pow _ _ p0) le_rfl (cl t) L h_step_39398 τ (Q t) _ _ ((hf j).trans hj) (hj' t) S.cm
    (D.aux_sym_5766 hC S.cm (hσ t)) (fun w => s w t) k fun w => (ok w t).1
  have aux_sym_6904 : ∀ t, (fun w => ∑ R ∈ s w t, (lo y (U t) τ R.τ * k w R : ℝ)).support.Finite := fun t =>
    aux_sym_6520.subset fun w h => by_contra fun z => h (by simp [(ok w t).2 z])
  let b : Fin 5 → HeightOneSpectrum (𝓞 L) → ℝ := ![∑ t, fun w => ∑ R ∈ s w t, (lo y (U t) τ R.τ * k w R : ℝ),
    fun w => if ∃ σ, auxDef_11916 w σ ∧ ∃ x : K, σ (algebraMap K L x) ≠ algebraMap K L x then aux_sym_8790 w else 0,
    fun w => if aux_sym_7900 w (f j) < 0 ∧ aux_sym_7900 w (6 * p : L) = 0 then aux_sym_8790 w else 0,
    fun w => max 0 (aux_sym_7900 w (f j) : ℝ), fun w => max 0 (aux_sym_7900 w (f (j - 1728)) : ℝ)]
  have fb : ∀ i ∈ univ, (b i).support.Finite := fun i _ => by
    fin_cases i
    · exact aux_sym_6520.subset fun w h => by_contra fun z => h (by simp [b, fun t => (ok w t).2 z])
    · exact aux_sym_4494.subset fun w h => by_contra fun z => h (ite_eq_right fun ⟨σ, a, x, c⟩ => z ⟨σ, a, fun e => c (by simp [e])⟩)
    · exact (ne_zero_of_number_field_lem_9 (f j)).subset fun w h z => h (ite_eq_right fun c => c.1.ne z)
    · exact (ne_zero_of_number_field_lem_9 (f j)).subset fun w h z => h (by simp [b, z])
    · exact (ne_zero_of_number_field_lem_9 (f (j - 1728))).subset fun w h z => h (by simp [b, z, -map_sub])
  have aux_sym_3389 : ∀ w i, 0 ≤ b i w := fun w i => by
    have := e0 w
    fin_cases i <;> simp only [b, Fin.reduceFinMk, Matrix.cons_val, Finset.sum_apply] <;> positivity
  have main := F.aux_le_lem_6359 (a := ∑ l ∈ Ps, fun w => if aux_sym_7900 w (l : L) = 0 then 0 else (aux_sym_8790 w : ℝ)) (b := ∑ i, b i)
    (fun w => by have := e0 w; rw [Finset.sum_apply]; positivity) (fun w => ?_)
    ((Set.finite_iUnion fun i => fb i (mem_univ i)).subset fun w h => by
      obtain ⟨i, -, h⟩ := exists_ne_zero_of_sum_ne_zero ((Finset.sum_apply w univ b).symm.trans_ne h)
      exact Set.mem_iUnion.2 ⟨i, h⟩)
  · rw [sum_eq_of_finset_lem_138 _ _ fb, sum_eq_of_finset_lem_138 Ps _ fun l _ => (ne_zero_of_number_field_lem_9 (l : L)).subset fun w h z => h (ite_eq_left z),
      sum_congr rfl fun l h => aux_sym_7835 l (aux_sym_8069 l h).1, Fin.sum_univ_five] at main
    simp only [b, Matrix.cons_val, sum_eq_of_finset_lem_138 _ _ fun t _ => aux_sym_6904 t] at main
    have a1 := (aux_le_lem_7853 (f j)).trans_eq (hh f j)
    have a2 := ((aux_le_lem_7853 (f (j - 1728))).trans_eq (hh f _)).trans (log_le_of_number_field_lem_38 j)
    have a3 := pl K f p j
    have aux_sym_6438 := sum_le_sum fun t (_ : t ∈ univ) => G t
    simp only [hh, pl, ← sum_mul, ← mul_sum] at aux_sym_6438
    have n1 : 0 ≤ ht j := div_nonneg (Height.zero_le_logHeight₁ j) (Nat.cast_nonneg _)
    have aux_sym_6544 : 0 ≤ aux_sym_5331 p j := div_nonneg (finsum_nonneg fun w => mul_nonneg (by
      have : (0 : ℝ) ≤ aux_sym_8790 w := Int.cast_nonneg (by linarith [((hW K).1 w).1])
      beta_reduce; positivity) (log_natCast_nonneg _)) (Nat.cast_nonneg _)
    have aux_sym_1186 : 0 ≤ finrankLogDef_3 K := div_nonneg (by rw [log_abs]; exact log_intCast_nonneg _) (Nat.cast_nonneg _)
    have l1 : 1 ≤ log p := by
      have : (37 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.2 hp
      exact (le_log_iff_exp_le (by positivity)).2 (exp_one_lt_d9.le.trans (le_trans (by norm_num) this))
    have aux_sym_2187 : log p ≤ log p ^ 3 := le_self_pow₀ l1 (by simp)
    have d1 : (1 : ℝ) ≤ finrank ℚ K := Nat.one_le_cast.2 finrank_pos
    have d2 : aux_sym_8905 φ ≤ aux_sym_8905 φ * √(finrank ℚ K) := le_mul_of_one_le_right (by positivity) (one_le_sqrt.2 d1)
    have d3 : (E.card : ℝ) ≤ 5 * finrank ℚ K := by exact_mod_cast aux_sym_9789
    have aux_sym_3490 := log_le_sub_one_of_pos (show (0 : ℝ) < 3456 by norm_num)
    rw [aux_sym_5331] at a3
    rw [mul_assoc]
    have c1 := mul_le_mul hm (show ht j + ht j + log p ^ 3 + aux_sym_5331 p j + aux_sym_5331 p j ≤ 2 * (ht j + log p ^ 3 + aux_sym_5331 p j) by
      linarith) (by linarith) (by linarith)
    have c2 := mul_le_mul (show 2 * E.card + 10 * aux_sym_8905 φ ≤ 10 * (finrank ℚ K + aux_sym_8905 φ * √(finrank ℚ K)) by linarith)
      (show log p ≤ ht j + log p ^ 3 + aux_sym_5331 p j by linarith) (by linarith) (by linarith)
    have aux_sym_10146 := le_mul_of_one_le_left (show 0 ≤ ht j + log p ^ 3 + aux_sym_5331 p j by linarith)
      (show 1 ≤ finrank ℚ K + aux_sym_8905 φ * √(finrank ℚ K) by linarith)
    rw [mul_assoc] at aux_sym_6438 c2
    rw [mul_mul_mul_comm] at c1
    generalize (finrank ℚ K + aux_sym_8905 φ * √(finrank ℚ K)) * (ht j + log p ^ 3 + aux_sym_5331 p j) = Z at *
    linarith
  rw [Finset.sum_apply, Finset.sum_apply]
  have z : ∀ l ∈ Ps, l ≠ F.aux_sym_267 w → (if aux_sym_7900 w (l : L) = 0 then 0 else (aux_sym_8790 w : ℝ)) = 0 := fun l h n => ite_eq_left (by
    simp [aux_sym_7900, aux_lem_26944 w fun d => n ((Nat.prime_dvd_prime_iff_eq (F.prime_lem_30 w) (aux_sym_8069 l h).1).1 d).symm])
  by_cases a : F.aux_sym_267 w ∈ Ps
  swap
  · exact (sum_eq_zero fun l h => z l h fun e => a (e ▸ h)).trans_le (sum_nonneg fun i _ => aux_sym_3389 w i)
  rw [sum_eq_single_of_mem _ a z]
  suffices h : ∃ i, aux_sym_8790 w ≤ b i w from h.elim fun i h => le_trans (by split_ifs; exacts [e0 w, le_rfl])
    (h.trans (single_le_sum (fun i _ => aux_sym_3389 w i) (mem_univ i)))
  by_cases c : ∃ σ, auxDef_11916 w σ ∧ ∃ x : K, σ (algebraMap K L x) ≠ algebraMap K L x
  · exact ⟨1, (ite_eq_left c).ge⟩
  push Not at c
  have u : ∀ x : K, x ≠ 0 → w.valuation L (f x) < 1 → (aux_sym_8790 w : ℝ) ≤ max 0 (aux_sym_7900 w (f x) : ℝ) := fun x n h => by
    have := aux_sym_4975 w (fun σ a => c σ a x) h
    rw [aux_sym_210 ((map_ne_zero _).2 n), aux_sym_210 (Nat.cast_ne_zero.2 (F.prime_lem_30 w).ne_zero), WithZero.exp_le_exp,
      neg_le_neg_iff] at this
    exact le_max_of_le_right (Int.cast_le.2 this)
  have aux_sym_3336 : j ≠ 0 := fun e => (aux_ne_zero_lem_550 S.cm).1 (by rw [← hj, e, map_zero])
  have aux_sym_7167 : j - 1728 ≠ 0 := fun e => (aux_ne_zero_lem_550 S.cm).2 (by rw [← hj, sub_eq_zero.1 e, map_ofNat])
  rcases lt_trichotomy (w.valuation L (f j)) 1 with h | h | h
  · exact ⟨3, u j aux_sym_3336 h⟩
  · have e : f (j - 1728) = f j - 1728 := by rw [map_sub, map_ofNat]
    rcases (Valuation.map_sub_le _ h.le (show w.valuation L 1728 ≤ 1 from w.valuation_le_one 1728)).lt_or_eq with h' | h'
    · exact ⟨4, u _ aux_sym_7167 (e ▸ h')⟩
    · exact ⟨0, (le w ⟨a, fun σ a => c σ a j, h, h'⟩).trans_eq (by simp only [b, Matrix.cons_val, Finset.sum_apply])⟩
  · refine ⟨2, (ite_eq_left ⟨?_, by simpa [aux_sym_7900] using congrArg WithZero.log (aux_lem_26944 w (h_step_42058 _ (aux_sym_8069 _ a).2.1 (aux_sym_8069 _ a).1).1)⟩).ge⟩
    rwa [aux_sym_210 ((map_ne_zero _).2 aux_sym_3336), ← WithZero.exp_zero, WithZero.exp_lt_exp, neg_pos] at h

end
end AuxNs3512.I
