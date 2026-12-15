import Proofs.ArtinGalois.ArtinGaloisNs1314SuppIff4
import Proofs.MatrixLinear.ArtinGaloisNs2MapsSubmoduleMem406
import Proofs.MatrixLinear.ArtinGaloisNs2SpanSubmoduleEq90
import Proofs.MatrixLinear.WittSubspaceSystemNsMatrixLinearLt

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2.ArtinGaloisNs1314

open Module CoreArithmeticNs3662 IntermediateField CoreArithmeticNs12
open scoped NNReal Classical Matrix

theorem artin_galois_eq_of_submodule_lem_4 {F W : Type} [Field F] [AddCommGroup W] [Module F W] {V : ValuationSubring F} {S S' : Set W} {a : F}
    (h : Submodule.span V S = coreArithmeticDef_62 V a S') (c : F) : coreArithmeticDef_62 V c S = coreArithmeticDef_62 V (c * a) S' :=
  le_antisymm (matrix_linear_le_of_card_lem_2 fun _ hs => artin_galois_mem_of_submodule_lem_4 c (fun _ h => supp_iff_lem_4 _ h) (h ▸ Submodule.subset_span hs))
    (matrix_linear_le_of_card_lem_2 fun s hs => mul_smul c a s ▸ submodule_mem_lem_40 c (fun _ h => supp_iff_lem_4 _ h) (h ▸ supp_iff_lem_4 a hs))

theorem artin_galois_mem_lem_650 {F : Type} [Field F] {V : ValuationSubring F} {a : F} {n : ℕ} (hn : 0 < n) (h : a ^ n ∈ V) :
    a ∈ V := by
  rwa [← V.valuation_le_one_iff, map_pow, pow_le_one_iff_of_nonneg zero_le hn.ne', V.valuation_le_one_iff] at h

section

variable {Ω K : Type} [Field Ω] [Field K] [Algebra Ω K] {ρ N : ℕ} {V : ValuationSubring K} {κ : Fin ρ → Ω}
  {E G G' : Set (IsMultiplicativeSpectrumPoint K ρ)} {Λ : Set (K × K)} {p l : IsMultiplicativeSpectrumPoint K ρ} {u x z m a θ : K}
  (h : Loc V N κ E G G' Λ p l u (x ^ N) z m) (hN : 0 < N) (hu : u ≠ 0) (hx : x ≠ 0) (ha : a ≠ 0)
include h hN hu hx ha

theorem Loc.low : coreArithmeticDef_62 V a E ⊔ coreArithmeticDef_62 V (a / (u * x)) G' = coreArithmeticDef_62 V a (insert (x⁻¹ • p) E) := by
  have e : ∀ y ∈ coreArithmeticDef_62 V (u * x ^ N) E, (a / (u * x)) • y ∈ coreArithmeticDef_62 V a E := fun y =>
    artin_galois_mem_of_submodule_lem_4 _ fun s => submodule_le_lem_218 ha <| by
      obtain ⟨N, rfl⟩ := Nat.exists_eq_add_one.2 hN
      convert pow_mem (artin_galois_mem_lem_650 hN h.IsMvpolyPolyMvpolyLePred2) N using 1
      field_simp
      ring
  have e' : a • x⁻¹ • p = (a / (u * x) * u) • p := by
    rw [smul_smul]
    congr 1
    field_simp
  refine le_antisymm (sup_le (abelian_heights_le_lem_1046 (Set.subset_insert _ _)) (matrix_linear_le_of_card_lem_2 fun v core_arithmetic_eq_lem_15176 => ?_)) (matrix_linear_le_of_card_lem_2 ?_)
  · obtain ⟨y, hy, y', hy', rfl⟩ := Submodule.mem_sup.1 (h.sub v core_arithmetic_eq_lem_15176)
    rw [smul_add]
    refine add_mem (artin_galois_mem_of_submodule_lem_4 _ ?_ hy) (abelian_heights_le_lem_1046 (Set.subset_insert _ _) (e _ hy'))
    rintro _ rfl
    exact e' ▸ supp_iff_lem_4 a (Set.mem_insert _ _)
  · rintro _ (rfl | hs)
    · obtain ⟨y, hy, y', hy', e1⟩ := Submodule.mem_sup.1 h.gen
      rw [e', mul_smul, ← e1, smul_add, add_comm]
      exact Submodule.add_mem_sup (e _ hy') (submodule_mem_lem_40 _ (fun _ => supp_iff_lem_4 _) hy)
    · exact Submodule.mem_sup_left (supp_iff_lem_4 a hs)

theorem Loc.high (hθ : θ ≠ 0) (h1 : ∀ g ∈ G, g.2 / (u * θ * x ^ N) ∈ V)
    (h2 : ∃ g ∈ G, g.2 ≠ 0 ∧ u * θ * x ^ N / g.2 ∈ V) : coreArithmeticDef_62 V a (insert (x⁻¹ • p) E) ⊔ coreArithmeticDef_62 V (a / (u * x ^ N / x)) G =
      coreArithmeticDef_62 V a (insert ((θ * x) • l) (insert (x⁻¹ • p) E)) := by
  have key : ∀ g ∈ G, (a / (u * x ^ N / x)) • (g - g.2 • l) ∈ coreArithmeticDef_62 V a (insert (x⁻¹ • p) E) := fun g hg => by
    refine artin_galois_mem_of_submodule_lem_4 _ ?_ (h.sec g hg)
    rintro _ (rfl | hs)
    · have : z * x ^ 2 ∈ V := artin_galois_mem_lem_650 hN (by convert h.submoduleDef_176 using 1; ring)
      convert matrix_linear_mem_lem_2108 this (supp_iff_lem_4 a (Set.mem_insert (x⁻¹ • p) E)) using 1
      simp only [smul_smul]
      congr 1
      field_simp
    · exact submodule_le_lem_218 ha (by convert artin_galois_mem_lem_650 hN h.IsMvpolyPolyMvpolyLePred2 using 1; field_simp) (Or.inr hs)
  refine le_antisymm (sup_le (abelian_heights_le_lem_1046 (Set.subset_insert _ _)) (matrix_linear_le_of_card_lem_2 fun g hg => ?_)) (matrix_linear_le_of_card_lem_2 ?_)
  · rw [← sub_add_cancel g (g.2 • l), smul_add]
    refine add_mem (abelian_heights_le_lem_1046 (Set.subset_insert _ _) (key g hg)) ?_
    convert matrix_linear_mem_lem_2108 (h1 g hg) (supp_iff_lem_4 a (Set.mem_insert ((θ * x) • l) _)) using 1
    simp only [smul_smul]
    congr 1
    field_simp
  · rintro _ (rfl | hs)
    · obtain ⟨g, hg, matrixLinearDef_936, g1⟩ := h2
      convert matrix_linear_mem_lem_2108 g1 (Submodule.add_mem_sup (neg_mem (key g hg)) (supp_iff_lem_4 (a / (u * x ^ N / x)) hg)) using 1
      rw [smul_sub, neg_sub, sub_add_cancel]
      simp only [smul_smul]
      congr 1
      field_simp
    · exact Submodule.mem_sup_left (supp_iff_lem_4 a hs)

end

open ArtinGaloisNs2.MatrixLinearMapsNs2 MatrixLinearNs1896 in
theorem artin_galois_eq_lem_2726 : IsArtinGaloisEqPred354 := by
  intro o hR hS L Ω K _ _ _ _ _ t x₀ hb hK A A' hA r κ ν P G G' Ψ N D PolynomialRingsNs2010 PolynomialRingsNs1076 Q h witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182
  have := hK.closed
  have ht : ∀ c : L, t - algebraMap L Ω c ≠ 0 := fun c e => by
    have := hA.mvpolyPolyDerivDef_50
    rw [sub_eq_zero.1 e, show algebraMap Ω K (algebraMap L Ω c) = IsAbelianHeightsLePred24 Ω c from rfl, hA.const] at this
    exact zero_ne_one this
  have t0 : t ≠ 0 := by simpa using ht 0
  obtain ⟨r1, r2, matrix_linear_le_lem_238, matrix_linear_le_lem_1950⟩ := hR K
  obtain ⟨k, hk⟩ := o.abs_exists_lem_148.val_fld_6410 L Ω t hb _ ν ⊤ h.val_fld_1726
  obtain ⟨Y, hY⟩ := hk k le_rfl
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ := h.prop_fld_1032
  set D₁ := D - PolynomialRingsNs1076 + Q + (k : ℚ) • convex_measure_eq_lem_120 K t with h_le_hyp_11480
  obtain ⟨H', h_lt_hyp_1960⟩ := hS K _ (Y.image (up K)) G' D₁ ((k : ℚ) • convex_measure_eq_lem_120 K t) (D + -PolynomialRingsNs1076) (by simpa [h_le_hyp_11480] using core_arithmetic_exists_lem_182)
    (by convert r2 _ _ witt_subspace_eq_lem_336 (matrix_linear_le_lem_238 k (convex_measure_eq_lem_120 K t) (by positivity) (r1 _ _)) using 1; rw [h_le_hyp_11480]; abel)
  obtain ⟨R, s1, s2⟩ := matrix_linear_le_lem_1950 (D + (N : ℚ) • -PolynomialRingsNs1076 - -PolynomialRingsNs1076 - D₁)
  obtain ⟨H, hH⟩ := hS K _ H' G (D₁ + R) D₁ (D + (N : ℚ) • -PolynomialRingsNs1076 - -PolynomialRingsNs1076) (by simpa using s1)
    (by convert s2 using 1; abel)
  have key : ∀ b V, Parshin.MatrixLinearNs622 b.1 V → ∃ θ x p, ∃ l : IsMultiplicativeSpectrumPoint K r, GeneralPosition PolynomialRingsNs2010 V θ ∧ GeneralPosition (-PolynomialRingsNs1076) V x ∧ x ∈ V ∧ ν b p ≤ 1 ∧
      (∃ c : Ω, ∃ p₀ ∈ P, p = c • p₀) ∧ l.2 = 1 ∧
      (∀ a, GeneralPosition D₁ V a → polynomial_rings_ne_zero_of_matrix_abs_lem H' V = coreArithmeticDef_62 V a (insert (x⁻¹ • up K p) (up K '' {v | ν b v ≤ 1}))) ∧
      ∀ a, GeneralPosition (D₁ + R) V a → polynomial_rings_ne_zero_of_matrix_abs_lem H V = coreArithmeticDef_62 V a (insert ((θ * x) • l) (insert (x⁻¹ • up K p) (up K '' {v | ν b v ≤ 1}))) ∧
        ∀ g ∈ H, rho κ g ∈ coreArithmeticDef_62 V a (matrixDef_2 A A' '' ↑(Ψ ∪ Z.image fun c => algebraMap Ω K (t - algebraMap L Ω c))) := by
    intro b V hV
    obtain ⟨u, θ, x, z, m, p, l, det_eq_lem_344, convexMeasureDef_216, convexMeasureDef_464, hp, hp', top, hl⟩ := h.loc b V hV
    obtain ⟨-, g1, g2, -⟩ := o.gen K V
    obtain ⟨h_step_hyp_7500, -, -, h_lt_hyp_930⟩ := matrix_linear_ne_zero_lem_26 o.gen t0 b V ((o.abs_exists_lem_148.under L Ω t hb K V).2 b hV) k
    have u0 := artin_galois_ne_zero_lem_104 det_eq_lem_344
    have x0 := artin_galois_ne_zero_lem_104 convexMeasureDef_464
    have xV := artin_galois_mem_lem_650 h.pos hl.IsMvpolyPolyMvpolyLePred2
    have low : ∀ a, GeneralPosition D₁ V a → polynomial_rings_ne_zero_of_matrix_abs_lem H' V = coreArithmeticDef_62 V a (insert (x⁻¹ • up K p) (up K '' {v | ν b v ≤ 1})) := fun a ga => by
      rw [h_lt_hyp_1960 V a _ _ ga ((g2 _ _ k).1 h_step_hyp_7500) (artin_galois_eq_lem_8836 det_eq_lem_344 convexMeasureDef_464), ← hl.low h.pos u0 x0 (artin_galois_ne_zero_lem_104 ga), Finset.coe_image]
      congr 1
      refine le_antisymm (matrix_linear_le_of_card_lem_2 ?_) (matrix_linear_le_of_card_lem_2 ?_)
      · rintro _ ⟨q, hq, rfl⟩
        rw [← matrix_linear_eq_lem_10592 t0 b k, div_mul_cancel₀ _ (pow_ne_zero _ h_lt_hyp_930)]
        exact supp_iff_lem_4 a ⟨_, matrix_linear_le_of_submodule_lem_56 h.val_fld_1726 b ((hY b).1 q hq).2, rfl⟩
      · rintro _ ⟨e, he, rfl⟩
        obtain ⟨c, hc, e1⟩ := (hY b).2 _ trivial (matrix_linear_eq_lem_11712 h.val_fld_1726 b k he)
        rw [show a • up K e = (a / algebraMap Ω K (MatrixLinearMapsNs2.artin_galois_exists_lem_16 b) ^ k) • up K (MatrixLinearMapsNs2.artin_galois_exists_lem_16 b ^ k • e) by
          rw [matrix_lt_lem_112, smul_smul, map_pow, div_mul_cancel₀ _ (pow_ne_zero k h_lt_hyp_930)], e1, sum_eq_lem_2080, Finset.smul_sum]
        exact sum_mem fun q hq => by
          rw [smul_comm]
          exact matrix_linear_mem_lem_2108 (hV _ (hc q)) (supp_iff_lem_4 _ (Set.mem_image_of_mem _ hq))
    refine ⟨θ, x, p, l, convexMeasureDef_216, convexMeasureDef_464, xV, hp, hp', hl.one, low, fun a ga => ?_⟩
    obtain ⟨a', core_arithmetic_mem_lem_514⟩ := prod_eq_zero_of_coeff_lem D₁ V
    have a0 := artin_galois_ne_zero_lem_104 ga
    have n0 : u * θ * x ^ N ≠ 0 := mul_ne_zero (mul_ne_zero u0 (artin_galois_ne_zero_lem_104 convexMeasureDef_216)) (pow_ne_zero _ x0)
    have e1 := hH V a a' _ ga core_arithmetic_mem_lem_514 ((g1 _ _ (artin_galois_eq_lem_8836 det_eq_lem_344 ((g2 _ _ N).1 convexMeasureDef_464))).2.2.2 _ _ convexMeasureDef_464).2
    rw [artin_galois_eq_of_submodule_lem_4 (low a' core_arithmetic_mem_lem_514), div_mul_cancel₀ _ (artin_galois_ne_zero_lem_104 core_arithmetic_mem_lem_514)] at e1
    refine ⟨e1.trans (hl.high h.pos u0 x0 a0 (artin_galois_ne_zero_lem_104 convexMeasureDef_216) (fun g hg => (val_le_lem_4 V n0).1
      (top ▸ Finset.le_sup (f := fun g : IsMultiplicativeSpectrumPoint K r => V.valuation g.2) hg)) ?_), fun g hg => ?_⟩
    · obtain ⟨g, hg, e⟩ := G.exists_mem_eq_sup (Finset.nonempty_iff_ne_empty.2 fun e => n0 <| by
        rw [e, Finset.sup_empty, bot_eq_zero] at top
        exact (map_eq_zero _).1 top.symm) fun g => V.valuation g.2
      have matrixLinearDef_936 : g.2 ≠ 0 := fun e' => n0 ((map_eq_zero V.valuation).1 (by rw [← top, e, e', map_zero]))
      exact ⟨g, hg, matrixLinearDef_936, (val_le_lem_4 V matrixLinearDef_936).1 (top.symm.trans e).le⟩
    have sub : matrixDef_2 A A' '' Ψ ⊆ matrixDef_2 A A' '' ↑(Ψ ∪ Z.image fun c => algebraMap Ω K (t - algebraMap L Ω c)) :=
      Set.image_mono (by simp)
    obtain ⟨y, hy, y', hy', rfl⟩ := Submodule.mem_sup.1 (e1.le (Submodule.subset_span hg))
    rw [← artin_galois_eq_lem_6238, map_add]
    refine add_mem (artin_galois_mem_of_submodule_lem_20 _ ?_ hy) (artin_galois_mem_of_submodule_lem_20 _ (fun g hg => artin_galois_mem_of_submodule_lem_4 _ (fun s hs => submodule_le_lem_218 a0 ?_ (sub hs))
      (hl.log g hg)) hy')
    · rintro _ (rfl | ⟨e, he, rfl⟩)
      · rw [map_smul, smul_smul]
        refine artin_galois_mem_of_submodule_lem_4 _ (fun s hs => submodule_le_lem_218 a0 (artin_galois_mem_lem_650 h.pos ?_) (sub hs)) hl.log_fld_4
        convert hl.mm using 1
        rw [← div_pow]
        congr 1
        field_simp
      · obtain ⟨c, hc, e2⟩ := IsConvexMeasureExistsPred82 b
        have := matrix_linear_eq_lem_6138 hA c (ht c) one_ne_zero 0 κ a0 a e
        rw [← map_smul, artin_galois_eq_lem_6238, this]
        refine matrix_linear_mem_lem_2108 (by simpa [a0] using hV _ (e2 e he)) ?_
        rw [pow_zero, mul_one]
        exact supp_iff_lem_4 a ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc), rfl⟩
    · convert xV using 1
      field_simp
  refine ⟨H, H', D₁ + R, k, ⟨h.val_fld_1726, fun b V hV => ?_, h.flat,
    Ψ ∪ Z.image fun c => algebraMap Ω K (t - algebraMap L Ω c), fun V hV a ga g hg => ?_⟩, fun V hV a a' ga core_arithmetic_mem_lem_514 w => ?_⟩
  · obtain ⟨θ, x, p, l, convexMeasureDef_216, convexMeasureDef_464, xV, hp, hp', l1, -, e⟩ := key b V hV
    obtain ⟨a, ga⟩ := prod_eq_zero_of_coeff_lem (D₁ + R) V
    refine ⟨a, θ, x, ga, convexMeasureDef_216, convexMeasureDef_464, xV, p, hp, hp', (a * θ * x) • l.1, (e a ga).1.trans ?_⟩
    rw [coreArithmeticDef_62, Set.image_insert_eq, Set.image_insert_eq, Set.image_image, Set.union_insert, Set.union_singleton,
      Set.insert_comm, smul_smul, smul_smul, div_eq_mul_inv, ← mul_assoc]
    congr 3
    exact Prod.ext rfl (by simp [l1])
  · obtain ⟨b, hV⟩ := (o.abs_exists_lem_148.under L Ω t hb K V).1.1 hV
    obtain ⟨θ, x, p, l, -, -, -, -, -, -, -, e⟩ := key b V hV
    have := (e a ga).2 g hg
    rwa [coreArithmeticDef_62, Set.image_image] at this
  · obtain ⟨b, hV⟩ := (o.abs_exists_lem_148.under L Ω t hb K V).1.1 hV
    obtain ⟨θ, x, p, l, convexMeasureDef_216, convexMeasureDef_464, -, -, -, l1, e', e⟩ := key b V hV
    have z : ∀ y ∈ Submodule.span V (insert (x⁻¹ • up K p) (up K '' {v | ν b v ≤ 1})), y.2 = 0 := fun y hy =>
      convex_measure_mem_lem_322 (LinearMap.snd K _ _) (U := ⊥) (by rintro _ (rfl | ⟨e, -, rfl⟩) <;> simp [up]) hy
    rw [e' a' core_arithmetic_mem_lem_514, (e a ga).1, coreArithmeticDef_62, coreArithmeticDef_62, CoreArithmeticNs3364.submodule_iff_lem_154 (artin_galois_ne_zero_lem_104 core_arithmetic_mem_lem_514), CoreArithmeticNs3364.submodule_iff_lem_154 (artin_galois_ne_zero_lem_104 ga),
      inv_smul_smul₀ (artin_galois_ne_zero_lem_104 core_arithmetic_mem_lem_514), inv_smul_smul₀ (artin_galois_ne_zero_lem_104 ga)]
    refine ⟨fun hw => ⟨z w hw, Submodule.span_mono (Set.subset_insert _ _) hw⟩, fun ⟨h0, hw⟩ => ?_⟩
    obtain ⟨c, y, hy, rfl⟩ := Submodule.mem_span_insert.1 hw
    have : (c : K) = 0 := by simpa [submodule_mem_lem_406, z y hy, l1, artin_galois_ne_zero_lem_104 convexMeasureDef_216, artin_galois_ne_zero_lem_104 convexMeasureDef_464] using h0
    rwa [submodule_mem_lem_406, this, zero_smul, zero_add]

end Arithmetic2.Parshin.ArtinGaloisNs2.ArtinGaloisNs1314
