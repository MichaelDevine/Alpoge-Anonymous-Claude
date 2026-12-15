import Proofs.ArtinGalois.ArtinGaloisNs858CoreArithmeticNs104

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs858
open ArtinGaloisNs1868.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false
open scoped WithZero

theorem abelian_heights_exists_lem_152 {w : ℤᵐ⁰} (h : w ≠ 0) : ∃ n : ℕ, WithZero.exp (-(n : ℤ)) < w := by
  refine ⟨(WithZero.log w).natAbs + 1, ?_⟩
  conv_rhs => rw [← WithZero.exp_log h]
  rw [WithZero.exp_lt_exp]
  omega

theorem artin_galois_exists_lem_322 (h : ConvexMeasureNs280) {k F : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F] [CoreArithmeticNs2252 k F]
    {t : F} (ht : Transcendental k t) {S : Set (CoreArithmeticNs226 k F)} (hS : S.Finite) (α : CoreArithmeticNs226 k F → F) (w : CoreArithmeticNs226 k F → ℤᵐ⁰)
    (hα : ∀ P ∈ S, P.1 t ≤ 1 ∧ P.1 (α P) ≤ 1 ∧ w P ≠ 0) :
    ∃ y, (∀ P : CoreArithmeticNs226 k F, P.1 t ≤ 1 → P.1 y ≤ 1) ∧ ∀ P ∈ S, P.1 (y - α P) < w P := by
  lift S to Finset (CoreArithmeticNs226 k F) using hS
  choose! n hn using fun P (hP : P ∈ S) => abelian_heights_exists_lem_152 (hα P hP).2.2
  set M : CoreArithmeticNs1746 k F := ∑ P ∈ S, Finsupp.single P (n P : ℤ) with hM
  have M0 : 0 ≤ M := Finset.sum_nonneg fun P _ => Finsupp.single_nonneg.2 (Int.natCast_nonneg _)
  have MatrixLinearNs328 (P) (hP : P ∈ S) : M P = n P := by
    simp [hM, Finsupp.finset_sum_apply, Finsupp.single_apply, hP]
  obtain ⟨r, hr⟩ : ∃ r : ℕ, 2 * (genus k F : ℤ) + M.degree ≤ r := ⟨_, Int.le_natAbs⟩
  have CoreArithmeticNs646 (P : CoreArithmeticNs226 k F) (hP : P.1 t ≤ 1) : (r • (val_iff_lem_160 k t)⁻) P = 0 := by
    have : (val_iff_lem_160 k t)⁻ P = 0 := by
      change (-val_iff_lem_160 k t ⊔ 0) P = 0
      simpa [supp_eq_lem_4] using (P.val_eq_zero_lem_16 t).2 hP
    simp [this]
  have := separable_exists_lem_6 ht
  have p : (1 : ℤ) ≤ finrank k⟮t⟯ F := Int.ofNat_le.2 finrank_pos
  obtain ⟨y, h1, h2⟩ := (h k F).2 (r • (val_iff_lem_160 k t)⁻) (r • (val_iff_lem_160 k t)⁻ - M) (sub_le_self _ M0) (by
    rw [map_sub, map_nsmul, finrank_deg_eq_lem_2 ht, nsmul_eq_mul]; nlinarith) (fun P => if P ∈ S then α P else 0) (fun P => by
    by_cases hP : P ∈ S
    · simpa [hP, CoreArithmeticNs646 P (hα P hP).1, -Finsupp.coe_nsmul] using (hα P hP).2.1
    · simp [hP])
  refine ⟨y, fun P hP => by simpa [CoreArithmeticNs646 P hP, -Finsupp.coe_nsmul] using artin_galois_iff_lem_392.1 h1 P, fun P hP => ?_⟩
  have hP' : P ∈ S := hP
  have := h2 P
  rw [Finsupp.sub_apply, CoreArithmeticNs646 P (hα P hP).1, MatrixLinearNs328 P hP, zero_sub, Pi.sub_apply, if_pos hP', P.1.map_sub_swap] at this
  exact this.trans_lt (hn P hP)

theorem combinatorics_graph_eq_of_supp_zmod_lem_2 {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [CoreArithmeticNs2252 k F] (P : CoreArithmeticNs226 k F) {x y : F}
    (hy : P.1 y ≤ 1) (h : P.1 (x - y) < 1) : P.ev x = P.ev y := P.mvpoly_poly_eq_lem_994 (by
  simpa using P.1.map_add_lt h (P.schemes_curves_le_lem_178 hy))

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [CoreArithmeticNs2252 K L]
  {W : ValuationSubring K} [H : CoreArithmeticNs104 W] {f x y z : L} {U U' : ValuationSubring L} {b b' : MatrixLinearNs118 L W} {V : Comp2 L W}
  {m : ℕ} {Q : Fin m → CoreArithmeticNs226 K L} (ν : ArtinGaloisNs3152 W f Q)

theorem mvpoly_poly_ideal_eq_zero_lem_10 {S : Set (MatrixLinearNs118 L W)} (hS : S.Finite) (α : ∀ b : MatrixLinearNs118 L W, b.1.PolynomialRingsStruct14) (w : MatrixLinearNs118 L W → ℤᵐ⁰)
    (hα : ∀ b, b.1 ∈ tot_deg_sum_prod_exists_lem W f → f ∈ b.ring → b.2.1 (α b) ≤ 1 ∧ w b ≠ 0)
    (glue : ∀ b ∈ ν.N, ∀ b' ∈ ν.N, f ∈ b.ring → b.core_arithmetic_eq_lem_236 f = b'.core_arithmetic_eq_lem_236 f → b.2.ev (α b) = b'.2.ev (α b')) :
    ∃ x ∈ tendsto_eq_lem_112 W.toSubring f, ∀ b ∈ S, b.1 ∈ tot_deg_sum_prod_exists_lem W f → f ∈ b.ring → b.2.1 (b.1.zmodZmodDef x - α b) < w b := by
  have key (V : Comp2 L W) : ∃ y : V.PolynomialRingsStruct14, V ∈ tot_deg_sum_prod_exists_lem W f → (∀ P : CoreArithmeticNs226 (ResidueField W) V.PolynomialRingsStruct14, P.1 (V.zmodZmodDef f) ≤ 1 → P.1 y ≤ 1) ∧
      ∀ P, (⟨V, P⟩ : MatrixLinearNs118 L W) ∈ S ∪ ν.N → f ∈ MatrixLinearNs118.ring ⟨V, P⟩ → P.1 (y - α ⟨V, P⟩) < min (w ⟨V, P⟩) 1 := by
    by_cases hV : V ∈ tot_deg_sum_prod_exists_lem W f
    · obtain ⟨y, h1, h2⟩ := artin_galois_exists_lem_322 H.h.IsAbsExistsPred204 (artin_galois_eq_lem_6438 hV)
        (S := {P | (⟨V, P⟩ : MatrixLinearNs118 L W) ∈ S ∪ ν.N ∧ f ∈ MatrixLinearNs118.ring ⟨V, P⟩})
        (((hS.union ν.N.finite_toSet).preimage sigma_mk_injective.injOn).subset fun _ h => h.1) (fun P => α ⟨V, P⟩)
        (fun P => min (w ⟨V, P⟩) 1) fun P hP => ⟨(schemes_curves_iff_lem_180.1 hP.2).2, (hα ⟨V, P⟩ hV hP.2).1,
          (lt_min (zero_lt_iff.2 (hα ⟨V, P⟩ hV hP.2).2) zero_lt_one).ne'⟩
      exact ⟨y, fun _ => ⟨h1, fun P a b => h2 P ⟨a, b⟩⟩⟩
    · exact ⟨0, fun c => (hV c).elim⟩
  choose y hy using key
  have ev (b) (hb : b ∈ ν.N) (h : f ∈ b.ring) : b.2.ev (y b.1) = b.2.ev (α b) := combinatorics_graph_eq_of_supp_zmod_lem_2 _ (hα b (ν.on b hb) h).1
    (((hy b.1 (ν.on b hb)).2 b.2 (.inr hb) h).trans_le (min_le_right _ _))
  obtain ⟨x, hx, e⟩ := (H.h.combinatorics_graph_eq_lem_462 K L W H.rat f m Q ν).1 y (fun b hb h => (hy b.1 hb).1 _ (schemes_curves_iff_lem_180.1 h).2)
    fun b hb b' hb' h e => by
      rw [ev b hb h, ev b' hb' (artin_galois_le_lem_2730 ν.tr (artin_galois_eq_lem_3492 b) (artin_galois_eq_lem_3492 b') e h), glue b hb b' hb' h e]
  exact ⟨x, hx, fun b hb hc h => e _ hc ▸ ((hy b.1 hc).2 b.2 (.inl hb) h).trans_le (min_le_left _ _)⟩

theorem artin_galois_ne_zero_lem_744 (a : W) : f - algebraMap K L a ∈ tendsto_eq_lem_112 W.toSubring f := sub_mem core_arithmetic_mem_lem_604 (core_arithmetic_mem_lem_386 a.2)

theorem val_ne_zero_lem_12 (hV : V ∈ tot_deg_sum_prod_exists_lem W f) (a : W) : V.zmodZmodDef (f - algebraMap K L a) ≠ 0 :=
  V.val_iff_lem_198.2 ((val_iff_lem.2 (sub_mem hV.1 ((V.above _).2 a.2))).antisymm (hV.2 a))

theorem artin_galois_mem_lem_850 {a : W} (h : b.ring.valuation (f - algebraMap K L a) < 1) : f ∈ b.ring := by
  simpa using add_mem (val_iff_lem.1 h.le) (((artin_galois_eq_lem_3492 b) _).2 a.2)

theorem abs_eq_zero_of_mvpoly_poly_lem_12 (hf : Transcendental K f) (a : W) :
    {b : MatrixLinearNs118 L W | b.1 ∈ tot_deg_sum_prod_exists_lem W f ∧ b.ring.valuation (f - algebraMap K L a) < 1}.Finite := by
  refine ((artin_galois_iff_lem_62 (W := W) hf).biUnion fun V hV => (convex_measure_lt_lem_4 (k := ResidueField W) (val_ne_zero_lem_12 hV a)).image
    (Sigma.mk V)).subset fun b hb => Set.mem_biUnion hb.1 ⟨b.2, (val_iff_lem_170.1 hb.2).2.ne, rfl⟩

include ν in
theorem WittSubspaceNs356 (a : W) (hy : y ∈ tendsto_eq_lem_112 W.toSubring f) (h : ∀ b : MatrixLinearNs118 L W, b.1 ∈ tot_deg_sum_prod_exists_lem W f →
    b.ring.valuation (f - algebraMap K L a) < 1 → b.2.1 (b.1.zmodZmodDef y) < b.2.1 (b.1.zmodZmodDef (f - algebraMap K L a))) :
    ∃ u ∈ tendsto_eq_lem_112 W.toSubring f, ∃ μ : W, W.valuation (μ : K) < 1 ∧ ∃ r ∈ tendsto_eq_lem_112 W.toSubring f,
      y = (f - algebraMap K L a) * u + algebraMap K L μ * r := by
  have ht := artin_galois_ne_zero_lem_744 (f := f) a
  set t := f - algebraMap K L a
  have lt (b : MatrixLinearNs118 L W) (hb : b.1 ∈ tot_deg_sum_prod_exists_lem W f) (c : b.ring.valuation t < 1) :
      b.2.1 (b.1.zmodZmodDef y / b.1.zmodZmodDef t) < 1 := by
    rw [map_div₀, div_lt_one₀ (zero_le.trans_lt (h b hb c))]; exact h b hb c
  have eq (b : MatrixLinearNs118 L W) (hb : b.1 ∈ tot_deg_sum_prod_exists_lem W f) (hr : f ∈ b.ring) (c : ¬ b.ring.valuation t < 1) :
      b.2.1 (b.1.zmodZmodDef t) = 1 := (artin_galois_le_lem_3622 ν.tr hr ht).antisymm (not_lt.1 fun e => c (val_iff_lem_170.2 ⟨val_iff_lem_46 ν.tr hb ht, e⟩))
  obtain ⟨u, hu, e⟩ := (H.h.combinatorics_graph_eq_lem_462 K L W H.rat f m Q ν).1 (fun V => V.zmodZmodDef y / V.zmodZmodDef t) (fun b hb hr => by
    by_cases c : b.ring.valuation t < 1
    · exact (lt b hb c).le
    · rw [map_div₀, eq b hb hr c, div_one]; exact artin_galois_le_lem_3622 ν.tr hr hy) fun b hb b' hb' hr e => by
    by_cases c : b.ring.valuation t < 1
    · have h1 := lt b (ν.on b hb) c
      have h2 := lt b' (ν.on b' hb') (artin_galois_lt_lem_514 ν.tr (artin_galois_eq_lem_3492 b) (artin_galois_eq_lem_3492 b') e
        (artin_galois_le_lem_180 ν.tr (artin_galois_eq_lem_3492 b) hr ht) c)
      rw [(b.2.artin_galois_iff_lem_356 h1.le).2 h1, (b'.2.artin_galois_iff_lem_356 h2.le).2 h2]
    · exact matrix_linear_ne_zero_of_val_lem ν.tr hr e hy ht (eq b (ν.on b hb) hr c)
  obtain ⟨μ, hμ, r, hr, e'⟩ := artin_galois_lt_of_card_lem ν.tr (sub_mem hy (mul_mem ht hu)) fun V hV => by
    rw [V.core_arithmetic_eq_lem_7778 (val_iff_lem_46 ν.tr hV hy) (val_iff_lem_46 ν.tr hV (mul_mem ht hu)), V.zmod_le_lem_74 (val_iff_lem_46 ν.tr hV ht) (val_iff_lem_46 ν.tr hV hu),
      e V hV, mul_div_cancel₀ _ (val_ne_zero_lem_12 hV a), sub_self]
  exact ⟨u, hu, μ, hμ, r, hr, by rw [← e']; ring⟩

end Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs858
