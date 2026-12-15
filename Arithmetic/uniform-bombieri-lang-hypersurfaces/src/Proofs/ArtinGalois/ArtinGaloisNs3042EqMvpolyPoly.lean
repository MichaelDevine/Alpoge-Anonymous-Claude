import Proofs.MatrixLinear.ArtinGaloisNs3042ArtinGaloisNs3144
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs3042
open MvPolynomial IntermediateField Filter PolynomialRingsNs ENNReal
noncomputable section

theorem CoreArithmeticNs3364.val_eq_of_mvpoly_poly_lem_10 (σ : CoreArithmeticNs3364) {t : ℕ} (s : Fin (t + 1) → σ.Q) (hs : ∀ a ∈ linear_recurrence_le_lem s, σ.ConvexMeasurePermNs a) (h0 : s 0 ≠ 0) :
    ∃ y : Fin (t + 1) → σ.Q, y 0 = 1 ∧ (∀ a ∈ linear_recurrence_le_lem y, σ.ConvexMeasurePermNs a) ∧ σ.artinGaloisDef_1432 y = σ.artinGaloisDef_1432 s ∧
      (∀ (P : MvPolynomial (Fin (t + 1)) ArtinGaloisStruct462) m, P.IsHomogeneous m → aeval s P = aeval y P * s 0 ^ m) ∧
      ∀ O : ValuationSubring σ.Q, (∀ a, O.valuation (y a) = 1) → valDef_34 O s = O.valuation (s 0) := by
  refine ⟨(s 0)⁻¹ • s, inv_mul_cancel₀ h0, ?_, σ.artin_galois_ne_zero_lem_64 s (inv_ne_zero h0), fun P m h => ?_, fun O h => ?_⟩
  · rintro _ ⟨i, j, rfl⟩
    exact hs _ ⟨i, j, mul_div_mul_left _ _ (inv_ne_zero h0)⟩
  · rw [PolynomialRingsNs.matrix_linear_eq_lem_5798 h, mul_right_comm, ← mul_pow, inv_mul_cancel₀ h0, one_pow, one_mul]
  · refine le_antisymm (Finset.sup_le fun a _ => ?_) (Finset.le_sup (f := fun a => O.valuation (s a)) (Finset.mem_univ 0))
    rw [← mul_inv_cancel_left₀ h0 (s a), map_mul]
    exact (congrArg _ (h a)).trans_le (mul_one _).le
theorem mvpoly_poly_prime_exists_lem (hV : ArtinGaloisNs3144) (t : ℕ) : ∃ C : ℕ, ∀ A : Set (MvPolynomial (Fin (t + 1)) ArtinGaloisStruct462), (∀ P ∈ A, ∃ m, P.IsHomogeneous m) →
    (∀ β, Prime β → ∃ P ∈ A, ¬ β ∣ P) → (∃ P ∈ A, P ≠ 0) → 0 < t → ∃ (G : MvPolynomial (Fin (t + 1)) ArtinGaloisStruct462) (e : ℕ), G ≠ 0 ∧
    G.IsHomogeneous e ∧ ∀ (σ : CoreArithmeticNs3364) (s : Fin (t + 1) → σ.Q), (∀ a ∈ linear_recurrence_le_lem s, σ.ConvexMeasurePermNs a) → aeval s G ≠ 0 →
      σ.coreArithmeticDef_72.mass {q | ∀ P ∈ A, (σ.coreArithmeticDef_72.O q).valuation (aeval s P) < valDef_34 (σ.coreArithmeticDef_72.O q) s ^ P.totalDegree} ≤ C * σ.artinGaloisDef_1432 s := by
  refine ⟨2 * t + 3, fun A h1 h2 _ _ => ?_⟩
  obtain ⟨G, e, a1, a2, a3⟩ := mvpoly_poly_val_exists_lem_2 hV A h1 h2
  refine ⟨X 0 * G, 1 + e, mul_ne_zero (X_ne_zero _) a1, (isHomogeneous_X _ _).mul a2, fun σ s hs h => ?_⟩
  rw [map_mul, aeval_X, mul_ne_zero_iff] at h
  obtain ⟨y, sumDef_200, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := σ.val_eq_of_mvpoly_poly_lem_10 s hs h.1
  rw [← polynomial_rings_eq_lem_4406]
  refine le_trans ?_ (a3 σ y sumDef_200 mvpoly_poly_eq_lem_1986 (left_ne_zero_of_mul (polynomial_rings_eq_lem_3516 G e a2 ▸ h.2)))
  refine σ.artin_galois_le_lem_1688 _ _ fun q hq hu P hP => ?_
  rcases eq_or_ne P 0 with rfl | P0
  · simp
  obtain ⟨m, hm⟩ := h1 P hP
  have : (σ.artinGaloisDef_1218 q).valuation (aeval s P) < valDef_34 (σ.artinGaloisDef_1218 q) s ^ P.totalDegree := hq P hP
  rwa [polynomial_rings_eq_lem_3516 P m hm, hm.totalDegree P0, polynomial_rings_exists_lem_690 _ hu, map_mul, map_pow,
    mul_lt_iff_lt_one_left (pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 h.1)) _)] at this
theorem cont_measurable_norm_eq_lem (hV : ArtinGaloisNs3144) (t : ℕ) : ∃ C : ℕ, ∀ (H : MvPolynomial (Fin (t + 1)) ArtinGaloisStruct462) (m : ℕ), H.IsHomogeneous m → Squarefree H →
    ∀ (σ : CoreArithmeticNs3364) (s : Fin (t + 1) → σ.Q), (∀ a ∈ linear_recurrence_le_lem s, σ.ConvexMeasurePermNs a) → mvpoly_poly_eq_lem_4 ArtinGaloisStruct462 (linear_recurrence_le_lem s) = t → s ≠ 0 →
      σ.coreArithmeticDef_72.mass {q | (σ.coreArithmeticDef_72.O q).valuation (aeval s H) ≤
        (σ.coreArithmeticDef_72.O q).valuation (σ.coreArithmeticDef_72.ϖ q) ^ 2 * valDef_34 (σ.coreArithmeticDef_72.O q) s ^ m} ≤ C * σ.artinGaloisDef_1432 s := by
  classical
  refine ⟨2 * t + 3 + (2 * t + 3), fun H m hH hq σ s hs ht s0 => ?_⟩
  obtain ⟨G, e, a1, a2, a3⟩ := mvpoly_poly_val_exists_lem_2 hV (insert H (Set.range fun i => pderiv i H)) (by
    rintro _ (rfl | ⟨i, rfl⟩)
    exacts [⟨m, hH⟩, ⟨_, hH.pderiv⟩]) fun β hβ => by
      by_cases h : β ∣ H
      exacts [(deriv_exists_of_mvpoly_poly_lem hβ hq h).elim fun i h => ⟨_, .inr ⟨i, rfl⟩, h⟩, ⟨H, .inl rfl, h⟩]
  obtain ⟨G', e', c1, c2, matrix_linear_eq_lem_12938⟩ := mvpoly_poly_val_exists_lem_8 hV (Finset.univ.image fun i : Fin t => Function.update (fun a => X a.succ) i H)
  have h0 : s 0 ≠ 0 := by simpa using polynomial_rings_ne_zero_of_mvpoly_poly_lem_116 ht s0 (isHomogeneous_X ArtinGaloisStruct462 0) (X_ne_zero _)
  obtain ⟨y, sumDef_200, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := σ.val_eq_of_mvpoly_poly_lem_10 s hs h0
  rw [← polynomial_rings_eq_lem_4406, Nat.cast_add, add_mul]
  refine (σ.artin_galois_le_lem_1688 _ _ fun q hq => or_iff_not_imp_right.2 fun h hu => ?_).trans ((σ.abs_le_lem_1060 _ _).trans (add_le_add
    (a3 σ y sumDef_200 mvpoly_poly_eq_lem_1986 (left_ne_zero_of_mul (polynomial_rings_eq_lem_3516 G e a2 ▸ polynomial_rings_ne_zero_of_mvpoly_poly_lem_116 ht s0 a2 a1)))
    (matrix_linear_eq_lem_12938 σ y sumDef_200 mvpoly_poly_eq_lem_1986 (left_ne_zero_of_mul (polynomial_rings_eq_lem_3516 G' e' c2 ▸ polynomial_rings_ne_zero_of_mvpoly_poly_lem_116 ht s0 c2 c1)))))
  have l : (σ.artinGaloisDef_1218 q).valuation (aeval s H) ≤ (σ.artinGaloisDef_1218 q).valuation (σ.IsArtinGaloisIffPred10 q) ^ 2 * valDef_34 (σ.artinGaloisDef_1218 q) s ^ m := hq
  rw [polynomial_rings_eq_lem_3516 H m hH, polynomial_rings_exists_lem_690 _ hu, map_mul, map_pow,
    mul_le_mul_iff_left₀ (pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 h0)) _)] at l
  obtain ⟨p, hp, hp'⟩ := (σ.val_iff_lem_408 q).mvpoly_poly_ideal_iff_lem_2 fun a => ((σ.artinGaloisDef_1218 q).valuation_le_one_iff _).1 (hu a).le
  have d0 : H ∈ p := (hp' H).2.1.2 (l.trans_lt (pow_lt_one₀ zero_le (σ.val_ne_zero_lem_100 q).2.1 two_ne_zero))
  have d1 : ∀ i : Fin t, pderiv i.succ H ∈ p := fun i => by_contra fun e => h fun _ =>
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i), (deriv_eq_zero_of_mvpoly_poly_lem_64 i i H H).1.symm ▸ (hp' _).2.2.1 e, by
      rw [map_prod]
      exact (Finset.prod_le_prod_of_subset_of_le_one' (Finset.subset_univ {i}) fun a _ _ => (hp' _).1).trans
        (by simpa using l)⟩
  have d2 : pderiv 0 H ∈ p := (hp.mem_or_mem (x := X 0) (by
    have := hH.sum_X_mul_pderiv
    rw [Fin.sum_univ_succ, ← eq_sub_iff_add_eq] at this
    exact this ▸ sub_mem (nsmul_mem d0 m) (sum_mem fun i _ => p.mul_mem_left _ (d1 i)))).resolve_left
      ((hp' _).2.2.2 (by simp [sumDef_200]))
  rintro _ (rfl | ⟨i, rfl⟩)
  exacts [(hp' _).2.1.1 d0, (hp' _).2.1.1 (Fin.cases d2 d1 i)]
theorem mvpoly_poly_coeff_exists_lem_14 (hV : ArtinGaloisNs3144) (t : ℕ) : ∃ C : ℕ, ∀ (β : MvPolynomial (Fin (t + 1)) ArtinGaloisStruct462) (m : ℕ), β.IsHomogeneous m →
    (∀ i, β.coeff (Finsupp.single i m) ≠ 0) → ∀ (σ : CoreArithmeticNs3364) (s : Fin (t + 1) → σ.Q), (∀ a ∈ linear_recurrence_le_lem s, σ.ConvexMeasurePermNs a) →
    mvpoly_poly_eq_lem_4 ArtinGaloisStruct462 (linear_recurrence_le_lem s) = t → s ≠ 0 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (a : ι → σ.Q) (g : κ → σ.Q) (e e' r : ℕ), a ≠ 0 →
    (∀ O : ValuationSubring σ.Q, Over ArtinGaloisStruct462 O → valDef_34 O g * valDef_34 O a ≤ valDef_34 O s ^ (e + e') ∧ (valDef_34 O a ≤ valDef_34 O s ^ e ∨
      ∃ i δ, aeval (Function.update s i (s i - δ)) β = 0 ∧ valDef_34 O a * O.valuation δ ^ r ≤ valDef_34 O s ^ (e + r))) →
    σ.artinGaloisDef_1432 a ≤ (e + C * r) * σ.artinGaloisDef_1432 s + C * r * σ.coreArithmeticDef_72.mass {q | valDef_34 (σ.coreArithmeticDef_72.O q) g < valDef_34 (σ.coreArithmeticDef_72.O q) s ^ e'} := by
  refine ⟨2 * (t + 1), fun β m hβ hc σ s hs ht s0 ι κ _ _ a g e e' r ha h => ?_⟩
  obtain ⟨Ω, _, _, c, z, hz, rfl⟩ := MatrixLinearStruct226 σ s hs ht s0
  have hO : ∀ i, c.s i ∈ z.O := fun i => (z.O.valuation_le_one_iff _).1 (hz.unit i).le
  have h_ne_zero_hyp_1158 := polynomial_rings_ne_zero_of_mvpoly_poly_lem_116 ht s0 hβ fun e => hc 0 (by rw [e]; rfl)
  have h0 : z.val (c.s 0) ≠ 0 := (z.val_mem_lem_42 (hO 0) (hO 0) 0).2.2.2.1.2 (hz.unit 0)
  have hd : ∀ i n, deriv_sum_eq_of_coeff_lem c.D (List.replicate n i) (aeval c.s β) = aeval c.s ((pderiv i)^[n] β) := fun i n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine (congrArg (c.D i) ih).trans ?_
      simp [deriv_eq_lem_508, c.dual]
  obtain ⟨B, _, j, u, hb, hf⟩ := c.frames hV hz (fun _ : Unit => aeval c.s β) (fun _ => m) (fun _ => by
    rw [zpow_natCast, div_eq_inv_mul, ← inv_pow, ← PolynomialRingsNs.matrix_linear_eq_lem_5798 hβ]
    exact matrix_linear_mem_of_mvpoly_poly_lem_80 _ (fun i => c.witt_subspace_le_of_padic_norm_prime_lem ⟨i, 0, (div_eq_inv_mul _ _).symm⟩) β) β.totalDegree
  have pos : ∀ O : ValuationSubring σ.Q, 0 < O.valuation (z.val (c.s 0)) ∧ 0 < valDef_34 O (z.val ∘ c.s) := fun O =>
    have p := zero_lt_iff.2 ((map_ne_zero O.valuation).2 h0)
    ⟨p, p.trans_le (Finset.le_sup (f := fun i => O.valuation (z.val (c.s i))) (Finset.mem_univ 0))⟩
  have fin : ∀ (O : ValuationSubring σ.Q) b, valDef_34 O a ≤ (O.valuation (j b) * (valDef_34 O (z.val ∘ c.s) /
      O.valuation (z.val (c.s 0))) ^ (t + 1)) ^ (2 * r) * valDef_34 O (z.val ∘ c.s) ^ e →
      O.valuation (z.val (c.s 0) ^ ((t + 1) * (2 * r))) * valDef_34 O a ≤
        O.valuation (j b) ^ (2 * r) * valDef_34 O (z.val ∘ c.s) ^ (e + (t + 1) * (2 * r)) := fun O b l => by
    refine (mul_le_mul_right l _).trans_eq ?_
    have := (pos O).1.ne'
    rw [map_pow, mul_pow, ← pow_mul, div_pow, pow_add _ e]
    field_simp
  have plain := fun O hO (l : valDef_34 O a ≤ valDef_34 O (z.val ∘ c.s) ^ e) => (hf O hO _ _ rfl fun _ => rfl).1.imp fun b q =>
    And.intro q.1 (fin O b (l.trans (le_mul_of_one_le_left' (one_le_pow₀ q.2.1))))
  have m1 := σ.artin_galois_prop_of_val_lem_30 (z.val ∘ c.s) ha hb (2 * r) 0 _ (pow_ne_zero _ h0) ∅
    {q | valDef_34 (σ.artinGaloisDef_1218 q) g < valDef_34 (σ.artinGaloisDef_1218 q) (z.val ∘ c.s) ^ e'} (fun O h_eq_hyp_4800 => ?_) (fun q hq => plain _ (σ.val_iff_lem_408 q) ?_)
    fun _ h => h.elim
  · rw [Nat.cast_zero, zero_mul, add_zero, mul_zero, add_zero] at m1
    refine m1.trans (add_le_add (le_of_eq ?_) (mul_le_mul_left ?_ _))
    · push_cast; ring
    · exact_mod_cast Nat.mul_le_mul_right r (by omega)
  · obtain l | ⟨i, δ, e1, l⟩ := (h O h_eq_hyp_4800).2
    · exact (plain O h_eq_hyp_4800 l).imp fun _ q => q.2
    obtain ⟨b, q⟩ := (hf O h_eq_hyp_4800 _ _ rfl fun _ => rfl).2 () fun e => h_ne_zero_hyp_1158 (by
      rw [← (z.mvpoly_poly_mem_lem_304 hO β).2, show aeval c.s β = 0 from e]; exact (z.matrix_linear_eq_lem_10 0).trans (map_zero _))
    obtain ⟨n, n0, n1, l1⟩ := deriv_tot_deg_exists_of_mvpoly_poly_lem O h_eq_hyp_4800 β _ i δ e1 h_ne_zero_hyp_1158
    have sqrtNormIntegralDef := q (List.replicate n i) (by simpa using n1)
    rw [hd, (z.mvpoly_poly_mem_lem_304 hO _).2, (z.mvpoly_poly_mem_lem_304 hO _).2, List.length_replicate, pow_mul] at sqrtNormIntegralDef
    refine ⟨b, fin O b ?_⟩
    rw [pow_mul]
    generalize (O.valuation (j b) * (valDef_34 O (z.val ∘ c.s) / O.valuation (z.val (c.s 0))) ^ (t + 1)) ^ 2 = ρ at sqrtNormIntegralDef ⊢
    have core_arithmetic_le_lem_1308 : valDef_34 O (z.val ∘ c.s) ≤ O.valuation δ * ρ := le_of_pow_le_pow_left₀ n0.ne' zero_le (le_of_mul_le_mul_left
      ((mul_le_mul_left l1 _).trans ((mul_assoc _ _ _).trans_le ((mul_le_mul_right sqrtNormIntegralDef _).trans_eq (by
        rw [mul_pow]; ac_rfl)))) (zero_lt_iff.2 ((map_ne_zero _).2 h_ne_zero_hyp_1158)))
    refine le_of_mul_le_mul_right ((mul_le_mul_right (pow_le_pow_left' core_arithmetic_le_lem_1308 r) _).trans ?_) (pow_pos (pos O).2 r)
    rw [mul_pow, ← mul_assoc, mul_assoc (ρ ^ r), ← pow_add, mul_comm (ρ ^ r)]
    exact mul_le_mul_left l _
  · refine le_of_mul_le_mul_left ((mul_le_mul_left (not_lt.1 hq) _).trans ((h _ (σ.val_iff_lem_408 q)).1.trans_eq ?_))
      (pow_pos (pos _).2 e')
    rw [pow_add, mul_comm]

end
end ArtinGaloisNs3042
