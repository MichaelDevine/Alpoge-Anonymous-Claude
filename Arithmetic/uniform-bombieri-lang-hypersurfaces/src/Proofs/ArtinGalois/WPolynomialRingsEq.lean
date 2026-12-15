import Proofs.PolynomialRings.WArtinGaloisNs2734
import Proofs.PolynomialRings.WMatrixLinearNe
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.PolynomialRingsNs1966.W
open Set IntermediateField UniformBounds UniformPoints2.W
open ArtinGaloisNs3042 (Over)
open scoped Classical
variable {k F K : Type} [Field k] [Field F] [Field K] [Algebra k K]

theorem polynomial_rings_eq_lem_944 {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {T : Set K} {A : Finset K} {β : K} {h : σ → K} (c : CoreArithmeticNs3552 k T A β h) (ε : τ ≃ σ) :
    CoreArithmeticNs3552 k T A β (h ∘ ε) :=
  ⟨⟨c.mem.1, c.mem.2.1, fun i => c.mem.2.2 (ε i)⟩, fun O o m b x p => c.unit O o m b x (p.imp_right fun ⟨i, e⟩ => ⟨ε i, e⟩),
    c.deriv_sum_eq_of_coeff_lem.elim fun D d => ⟨D ∘ ε, polynomial_rings_mem_lem_178 d.1 ε, fun i => d.2 (ε i)⟩⟩

variable [CharZero k] [Algebra k F] [Algebra F K] [IsScalarTower k F K]
theorem artin_galois_ne_zero_lem_226 {O : ValuationSubring K} (o : Over k O) : Over k (O.comap (algebraMap F K)) := fun c => by
  rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
  exact o c

theorem artin_galois_eq_lem_7100 (polynomial_rings_eq_lem_2624 : IsPolynomialRingsMemPred22) (artin_galois_eq_lem_4852 : MatrixLinearStruct122) (polynomial_rings_eq_lem_5734 : IsValLePred8) (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) {n : ℕ} {u w : K} {S T : Set F} {A : Finset F} {β : F} {h : Fin n → F} {A' : Finset K}
    (absDef_436 : Transcendental F w) (top : adjoin F {w} = ⊤) (zmodZmodDef_172 : u = w ∨ u = w⁻¹) (hS : ∀ b ∈ S, b ≠ 0 → b ∈ T) (matrix_linear_le_lem_368 : CoreArithmeticNs3552 k T A β h)
    (hA : ∀ y, y ∈ A' ↔ y = w ∨ y = algebraMap F K β * w ∨ (∃ c ∈ A, algebraMap F K c = y) ∨ ∃ b ∈ S, u / (u - algebraMap F K b) = y) :
    CoreArithmeticNs3552 k (algebraMap F K '' T ∪ (fun b => u - algebraMap F K b) '' S) A' (algebraMap F K β * w) (Sum.elim (algebraMap F K ∘ h) fun _ : Fin 1 => w) := by
  have polynomial_rings_lt_lem_158 : w ≠ 0 := fun e => absDef_436 (e ▸ isAlgebraic_zero)
  have core_arithmetic_eq_lem_19620 : Transcendental F u := by
    rcases zmodZmodDef_172 with rfl | rfl
    exacts [absDef_436, fun a => absDef_436 (IsAlgebraic.inv_iff.1 a)]
  have ub : ∀ b, u - algebraMap F K b ≠ 0 := fun b e => core_arithmetic_eq_lem_19620 (sub_eq_zero.1 e ▸ isAlgebraic_algebraMap b)
  have h_ne_zero_hyp_1158 : algebraMap F K β ≠ 0 := (map_ne_zero _).2 matrix_linear_le_lem_368.mem.2.1
  have m1 : w ∈ A' := (hA _).2 (.inl rfl)
  have abelian_heights_eq_lem_2914 : ∀ c ∈ A, algebraMap F K c ∈ A' := fun c m => (hA _).2 (.inr (.inr (.inl ⟨c, m, rfl⟩)))
  have val_fld_1812 : ∀ b ∈ S, u / (u - algebraMap F K b) ∈ A' := fun b m => (hA _).2 (.inr (.inr (.inr ⟨b, m, rfl⟩)))
  have log_height_discr_finrank_exists_lem : ∀ i, Sum.elim (algebraMap F K ∘ h) (fun _ : Fin 1 => w) i ∈ A' := fun i => by
    cases i with
    | inl i => exact abelian_heights_eq_lem_2914 _ (matrix_linear_le_lem_368.mem.2.2 i)
    | inr i => exact m1
  have up : ∀ c, ArtinGaloisNs846 k A c → ArtinGaloisNs846 k A' (algebraMap F K c) := fun c p O o m => p (O.comap (algebraMap F K)) (artin_galois_ne_zero_lem_226 o) fun b q => m _ (abelian_heights_eq_lem_2914 b q)
  refine ⟨⟨(hA _).2 (.inr (.inl rfl)), mul_ne_zero h_ne_zero_hyp_1158 polynomial_rings_lt_lem_158, log_height_discr_finrank_exists_lem⟩, fun O o m b => ?_, ?_⟩
  · have matrixDetDef_36 : O.valuation w = 1 := polynomial_rings_eq_lem_7108 (m _ m1) (m _ (abelian_heights_eq_lem_2914 _ matrix_linear_le_lem_368.mem.1)) (by rw [mul_comm]; exact b)
    have h_mem_hyp_2272 : ∀ τ ∈ T ∪ range h, O.valuation (algebraMap F K τ) = 1 := fun τ p => (polynomialRingsDef_562 _).1
      (matrix_linear_le_lem_368.unit (O.comap (algebraMap F K)) (artin_galois_ne_zero_lem_226 o) (fun c q => m _ (abelian_heights_eq_lem_2914 c q)) ((polynomialRingsDef_562 _).2 (polynomial_rings_eq_lem_7108 (m _ (abelian_heights_eq_lem_2914 _ matrix_linear_le_lem_368.mem.1)) (m _ m1) b)) τ p)
    have val_iff_lem_340 : O.valuation u = 1 := by
      rcases zmodZmodDef_172 with e | e
      · rw [e, matrixDetDef_36]
      · rw [e, map_inv₀, matrixDetDef_36, inv_one]
    rintro _ ((⟨τ, p, rfl⟩ | ⟨c, p, rfl⟩) | ⟨i | i, rfl⟩)
    · exact h_mem_hyp_2272 τ (.inl p)
    · have h_mem_hyp_3274 : algebraMap F K c ∈ O := by
        by_cases z : c = 0
        · rw [z, map_zero]
          exact zero_mem _
        · exact (matrix_linear_ne_zero_lem_16.1 (h_mem_hyp_2272 c (.inl (hS c p z)))).2.1
      exact polynomial_rings_eq_lem_7108 (sub_mem (matrix_linear_ne_zero_lem_16.1 val_iff_lem_340).2.1 h_mem_hyp_3274) (m _ (val_fld_1812 c p)) (by rw [mul_div_cancel₀ _ (ub c)]; exact val_iff_lem_340)
    · exact h_mem_hyp_2272 _ (.inr ⟨i, rfl⟩)
    · exact matrixDetDef_36
  obtain ⟨D, mvpolyPolyDerivDef_68, hD⟩ := matrix_linear_le_lem_368.deriv_sum_eq_of_coeff_lem
  have fg : ArtinGaloisNs k K := ArtinGaloisNs.trans mvpolyPolyDerivDef_68.fg ⟨{w}, by rw [Finset.coe_singleton]; exact top⟩
  obtain ⟨D', h_step_hyp_38776, -⟩ := (matrixLinearDef_1116 k K fg _ _ (artin_galois_prop_lem_1352 mvpolyPolyDerivDef_68.tb (polynomial_rings_mem_lem_92 absDef_436 top))).1
  obtain ⟨s, hs⟩ : ∃ s : Set K, ∀ y, y ∈ s ↔ y = w ∨ (∃ c, ArtinGaloisNs846 k A c ∧ algebraMap F K c = y) ∨ ∃ b ∈ S, u / (u - algebraMap F K b) = y := ⟨_, fun _ => Iff.rfl⟩
  have r1 : w ∈ Algebra.adjoin k s := Algebra.subset_adjoin ((hs _).2 (.inl rfl))
  have r2 : ∀ c, ArtinGaloisNs846 k A c → algebraMap F K c ∈ Algebra.adjoin k s := fun c p => Algebra.subset_adjoin ((hs _).2 (.inr (.inl ⟨c, p, rfl⟩)))
  have matrix_linear_le_lem_238 : ∀ b ∈ S, u / (u - algebraMap F K b) ∈ Algebra.adjoin k s := fun b p => Algebra.subset_adjoin ((hs _).2 (.inr (.inr ⟨b, p, rfl⟩)))
  have submoduleDef_132 : ∀ y ∈ A', y ∈ Algebra.adjoin k s := fun y p => by
    rcases (hA y).1 p with rfl | rfl | ⟨c, q, rfl⟩ | ⟨b, q, rfl⟩
    exacts [r1, mul_mem (r2 β fun _ _ m => m β matrix_linear_le_lem_368.mem.1) r1, r2 c fun _ _ m => m c q, matrix_linear_le_lem_238 b q]
  have h_le_hyp_4554 : adjoin k (Algebra.adjoin k s : Set K) = ⊤ := matrix_linear_prop_lem_2282 top _ (fun c => by
    obtain ⟨d, d0, p⟩ := den mvpolyPolyDerivDef_68.tb.isAlgebraic c
    have q : ∀ O : ValuationSubring F, (∀ b ∈ A, b ∈ O) → ∀ a ∈ range h, a ∈ O := fun O m _ ⟨i, e⟩ => e ▸ m _ (matrix_linear_le_lem_368.mem.2.2 i)
    have := div_mem (subset_adjoin k _ (r2 (d * c) fun O o m => (p O o (q O m)).2)) (subset_adjoin k _ (r2 d fun O o m => (p O o (q O m)).1))
    rwa [← map_div₀, mul_div_cancel_left₀ _ d0] at this) (subset_adjoin k _ r1)
  have key : ∀ δ : Derivation k K K, (δ w = w ∨ δ w = 0) → (∀ c, ∃ c', δ (algebraMap F K c) = algebraMap F K c' ∧ (ArtinGaloisNs846 k A c → ArtinGaloisNs846 k A c') ∧ (c = β ∨ c ∈ T → ArtinGaloisNs846 k A (c' / c))) →
      ArtinGaloisNs846 k A' (δ (algebraMap F K β * w) / (algebraMap F K β * w)) ∧ ∀ a, ArtinGaloisNs846 k A' a → ArtinGaloisNs846 k A' (δ a) := fun δ p1 p2 => by
    refine ⟨fun O o m => ?_, fun a ia => polynomial_rings_eq_lem_2624 k K fg _ _ D' h_step_hyp_38776 A' (polynomial_rings_eq_lem_3648 (range_subset_iff.2 log_height_discr_finrank_exists_lem) h_step_hyp_38776.tb.isAlgebraic_field) _ fun O pa => ?_⟩
    · obtain ⟨c', e, -, q⟩ := p2 β
      have : δ (algebraMap F K β * w) / (algebraMap F K β * w) = δ w / w + algebraMap F K (c' / β) := by
        rw [δ.leibniz, e, map_div₀, smul_eq_mul, smul_eq_mul]
        field_simp
      rw [this]
      refine add_mem ?_ (up _ (q (.inl rfl)) O o m)
      rcases p1 with p | p
      · rw [p, div_self polynomial_rings_lt_lem_158]
        exact one_mem _
      · rw [p, zero_div]
        exact zero_mem _
    have o : Over k O := pa.2.elim fun _ q => q.elim fun _ q => matrix_linear_mem_lem_1994 q.1
    obtain ⟨e, he⟩ := abs_lt_lem_58 δ polynomial_rings_lt_lem_158 zmodZmodDef_172 p1
    refine (artin_galois_eq_lem_4852 k K fg _ A' O δ pa).1 (Algebra.adjoin k s) submoduleDef_132 h_le_hyp_4554 (fun x m => ⟨core_arithmetic_prop_lem_12 o (fun y artinGaloisDef_1116 => ?_) m, artin_galois_exists_of_submodule_lem δ (fun y artinGaloisDef_1116 => ?_) m⟩) a trivial (ia O o pa.1)
    · rcases (hs y).1 artinGaloisDef_1116 with rfl | ⟨c, q, rfl⟩ | ⟨b, q, rfl⟩
      exacts [pa.1 _ m1, up c q O o pa.1, pa.1 _ (val_fld_1812 b q)]
    rcases (hs y).1 artinGaloisDef_1116 with e' | ⟨c, q, rfl⟩ | ⟨b, q, rfl⟩
    · rw [e']
      rcases p1 with p | p
      · rw [p]
        exact r1
      · rw [p]
        exact zero_mem _
    · obtain ⟨c', e, r, -⟩ := p2 c
      rw [e]
      exact r2 _ (r q)
    obtain ⟨l, l1, sqrtNormIntegralDef⟩ : ∃ l ∈ Algebra.adjoin k s, δ (algebraMap F K b) = l * algebraMap F K b := by
      by_cases z : b = 0
      · exact ⟨0, zero_mem _, by rw [z, map_zero, map_zero, mul_zero]⟩
      · obtain ⟨c', e, -, r⟩ := p2 b
        exact ⟨_, r2 _ (r (.inr (hS b q z))), by rw [e, ← map_mul, div_mul_cancel₀ _ z]⟩
    rw [derivDef_10 δ (ub b) he sqrtNormIntegralDef]
    exact mul_mem (mul_mem (matrix_linear_le_lem_238 b q) (sub_mem (matrix_linear_le_lem_238 b q) (one_mem _))) (sub_mem l1 (intCast_mem _ e))
  refine ⟨D', h_step_hyp_38776, fun i => ?_⟩
  have du := h_step_hyp_38776.dual i (.inr 0)
  cases i with
  | inl i =>
    refine key (algebraMap F K (h i) • D' (.inl i)) (.inr ?_) fun c => ⟨h i * D i c, ?_, (hD i).2 c, ?_⟩
    · exact (congrArg (algebraMap F K (h i) * ·) (du.trans (if_neg Sum.inl_ne_inr))).trans (mul_zero _)
    · exact (congrArg (algebraMap F K (h i) * ·) ((mvpolyPolyDerivDef_68.ArtinGaloisStruct12 h_step_hyp_38776 c).1 i)).trans (map_mul _ _ _).symm
    · rintro (rfl | m)
      exacts [(hD i).1, (polynomial_rings_eq_lem_5734 k F mvpolyPolyDerivDef_68.fg _ h D mvpolyPolyDerivDef_68 T A β matrix_linear_le_lem_368).1 i c m]
  | inr i =>
    refine key (w • D' (.inr i)) (.inl ?_) fun c => ⟨0, ?_, fun _ O _ _ => zero_mem O, fun _ O _ _ => by rw [zero_div]; exact zero_mem O⟩
    · exact (congrArg (w * ·) (du.trans (if_pos (congrArg _ (Subsingleton.elim _ _))))).trans (mul_one _)
    · exact (congrArg (w * ·) ((mvpolyPolyDerivDef_68.ArtinGaloisStruct12 h_step_hyp_38776 c).2 i)).trans ((mul_zero _).trans (map_zero _).symm)

theorem artin_galois_eq_lem_1482 (polynomial_rings_eq_lem_2624 : UniformPoints2.W.IsPolynomialRingsMemPred22) (artin_galois_eq_lem_4852 : UniformPoints2.W.MatrixLinearStruct122) (polynomial_rings_eq_lem_5734 : UniformPoints2.W.IsValLePred8) (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) : UniformPoints2.W.IsPolynomialRingsEventuallyPred26 := by
  intro k F K _ _ _ _ _ _ _ _ n t S T Ξ tt top ne hS IsNormLePred22 j G O o
  obtain ⟨A, β, h, h_step_hyp_37994, LinearRecurrenceNs164, matrix_linear_le_lem_368⟩ := IsNormLePred22 (O.comap (algebraMap F K)) (artin_galois_ne_zero_lem_226 o)
  obtain ⟨a₀, m₀, mvpolyPolySumDef_62⟩ := S.exists_min_image (fun a => O.valuation (t - algebraMap F K a)) ne
  obtain ⟨u, hu⟩ : ∃ u, u = t - algebraMap F K a₀ := ⟨_, rfl⟩
  have norm_sum_le_lem_4 : ∀ a, u - algebraMap F K (a - a₀) = t - algebraMap F K a := fun a => by rw [hu, map_sub]; ring
  have core_arithmetic_eq_lem_19620 : Transcendental F u := fun a => tt (by
    have := a.add (isAlgebraic_algebraMap a₀)
    rwa [hu, sub_add_cancel] at this)
  have h_mem_hyp_1778 : u ∈ G := .inr (.inl ⟨a₀, m₀, hu.symm⟩)
  obtain ⟨w, h_mem_hyp_434, zmodZmodDef_172, wittMvpolyDef_14⟩ : ∃ w ∈ O, (u = w ∨ u = w⁻¹) ∧ ∃ p ∈ G, ∃ q ∈ G, w = p / q := by
    rcases O.mem_or_inv_mem u with m | m
    · exact ⟨u, m, .inl rfl, u, h_mem_hyp_1778, 1, .inl rfl, (div_one u).symm⟩
    · exact ⟨u⁻¹, m, .inr (inv_inv u).symm, 1, .inl rfl, u, h_mem_hyp_1778, (one_div u).symm⟩
  have absDef_436 : Transcendental F w := fun a => core_arithmetic_eq_lem_19620 (by
    rcases zmodZmodDef_172 with e | e
    · exact e ▸ a
    · exact e ▸ a.inv)
  have top' : adjoin F {w} = ⊤ := top_unique (top.ge.trans (adjoin_simple_le_iff.2 (by
    have m : u ∈ adjoin F {w} := by
      rcases zmodZmodDef_172 with e | e
      · exact e ▸ mem_adjoin_simple_self F _
      · rw [e]
        exact inv_mem (mem_adjoin_simple_self F w)
    have := add_mem m (IntermediateField.algebraMap_mem _ a₀)
    rwa [hu, sub_add_cancel] at this)))
  obtain ⟨A', hA⟩ : ∃ A' : Finset K, ∀ y, y ∈ A' ↔ y = w ∨ y = algebraMap F K β * w ∨ (∃ c ∈ A, algebraMap F K c = y) ∨
      ∃ b ∈ (· - a₀) '' (S : Set F), u / (u - algebraMap F K b) = y :=
    ⟨insert w (insert (algebraMap F K β * w) (A.image (algebraMap F K) ∪ (S.image (· - a₀)).image fun b => u / (u - algebraMap F K b))), fun y => by
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, mem_image, Finset.mem_coe]⟩
  have c := polynomial_rings_eq_lem_944 (artin_galois_eq_lem_7100 polynomial_rings_eq_lem_2624 artin_galois_eq_lem_4852 polynomial_rings_eq_lem_5734 matrixLinearDef_1116 absDef_436 top' zmodZmodDef_172 (T := T) (by
    rintro _ ⟨a, m, rfl⟩ z
    exact hS a m a₀ m₀ (sub_ne_zero.1 z)) matrix_linear_le_lem_368 hA) (finSumFinEquiv (m := n) (n := 1)).symm
  rw [image_image, funext norm_sum_le_lem_4] at c
  obtain ⟨p, mvpoly_poly_eq_lem_222, q, h_le_hyp_976, e⟩ := wittMvpolyDef_14
  refine ⟨A', _, _, fun y m => ?_, fun y m => ?_, c⟩
  · rcases (hA y).1 m with rfl | rfl | ⟨x, r, rfl⟩ | ⟨_, ⟨a, r, rfl⟩, rfl⟩
    · exact ⟨1, .inl rfl, p, mvpoly_poly_eq_lem_222, q, h_le_hyp_976, by rw [map_one, one_mul]; exact e⟩
    · exact ⟨β, .inr (h_step_hyp_37994 matrix_linear_le_lem_368.mem.1), p, mvpoly_poly_eq_lem_222, q, h_le_hyp_976, by rw [e, mul_div_assoc]⟩
    · exact ⟨x, .inr (h_step_hyp_37994 r), 1, .inl rfl, 1, .inl rfl, by rw [mul_one, div_one]⟩
    · exact ⟨1, .inl rfl, u, h_mem_hyp_1778, _, .inr (.inl ⟨a, r, (norm_sum_le_lem_4 a).symm⟩), by rw [map_one, one_mul]⟩
  · rcases (hA y).1 m with rfl | rfl | ⟨x, r, rfl⟩ | ⟨_, ⟨a, r, rfl⟩, rfl⟩
    · exact h_mem_hyp_434
    · exact mul_mem (LinearRecurrenceNs164 β matrix_linear_le_lem_368.mem.1) h_mem_hyp_434
    · exact LinearRecurrenceNs164 x r
    · beta_reduce
      rw [norm_sum_le_lem_4, ← O.valuation_le_one_iff, map_div₀, hu]
      exact div_le_one_of_le₀ (mvpolyPolySumDef_62 a r) zero_le

end UniformPoints2.PolynomialRingsNs1966.W
