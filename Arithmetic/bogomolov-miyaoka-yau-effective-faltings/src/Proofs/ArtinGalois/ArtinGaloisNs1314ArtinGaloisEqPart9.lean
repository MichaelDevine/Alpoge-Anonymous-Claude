import Proofs.ArtinGalois.ArtinGaloisNs1314SuppIff4
import Proofs.MatrixLinear.ArtinGaloisNs2SpanSubmoduleEq90

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2.ArtinGaloisNs1314

open Module CoreArithmeticNs3662 IntermediateField CoreArithmeticNs12
open scoped NNReal Classical Matrix

open MatrixLinearNs1896 in
theorem artin_galois_eq_lem_5906 : IsArtinGaloisEqPred1078 := by
  intro K _ _
  have h0 : AbelianHeightsNs130 (0 : ArtinGaloisNs28 K) := ⟨{1}, fun V => by simp [artin_galois_eq_lem_4268]⟩
  have h1 : ∀ D D' : ArtinGaloisNs28 K, AbelianHeightsNs130 D → AbelianHeightsNs130 D' → AbelianHeightsNs130 (D + D') := fun D D' ⟨S, h⟩ ⟨S', h'⟩ =>
    ⟨(S ×ˢ S').image fun p => p.1 * p.2, fun V => by
      rw [core_arithmetic_le_lem_6606, h, h', Finset.sup_image, Finset.sup_product_left, mul_comm, ← CoreArithmeticNs3364.norm_eq_lem]
      exact Finset.sup_congr rfl fun a _ => by simp [mul_comm (S'.sup _), ← CoreArithmeticNs3364.norm_eq_lem]⟩
  have h2 : ∀ (q : ℚ) (D : ArtinGaloisNs28 K), 0 ≤ q → AbelianHeightsNs130 D → AbelianHeightsNs130 (q • D) := fun q D hq ⟨S, h⟩ => by
    choose f hf using fun s : K => IsAlgClosed.exists_pow_nat_eq (s ^ q.num.toNat) q.den_pos
    refine ⟨S.image f, fun V => artin_galois_iff_lem_14 q.den_ne_zero ?_⟩
    obtain ⟨s, hs, e⟩ := S.exists_mem_eq_sup (Finset.nonempty_iff_ne_empty.2 fun e => artin_galois_ne_zero_lem_692 D V (by
      simp [h, e, bot_eq_zero])) V.valuation
    have : (S.image f).sup V.valuation = V.valuation (f s) :=
      le_antisymm (Finset.sup_le fun a ha => by
        obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
        rw [← artin_galois_iff_lem q.den_ne_zero, ← map_pow, ← map_pow, hf, hf, map_pow, map_pow]
        exact pow_le_pow_left₀ zero_le (e ▸ Finset.le_sup ha') _) (Finset.le_sup (Finset.mem_image_of_mem _ hs))
    rw [this, ← map_pow, hf, map_pow, ← e, ← h, ← abs_sum_prod_mem_lem_12, ← abs_sum_prod_mem_lem_12, smul_smul, Rat.den_mul_eq_num,
      ← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.2 hq)]
  refine ⟨fun ι _ s => ?_, h1, h2, fun D => ?_⟩
  · rw [IsSubmoduleIffPred]
    split_ifs
    · exact ⟨_, val_eq_lem_14 _⟩
    · exact h0
  induction D using Finsupp.induction_linear with
  | zero => exact ⟨0, h0, by simpa using h0⟩
  | add f g hf hg =>
    obtain ⟨⟨D, a, b⟩, D', a', b'⟩ := And.intro hf hg
    exact ⟨D + D', h1 _ _ a a', by convert h1 _ _ b b' using 1; abel⟩
  | single S q =>
    refine ⟨|q| • Finsupp.single S 1, h2 _ _ (abs_nonneg q) ⟨_, val_eq_lem_14 S⟩, ?_⟩
    convert h2 _ _ (sub_nonneg.2 (le_abs_self q)) ⟨_, val_eq_lem_14 S⟩ using 1
    simp [sub_smul]

theorem prod_eq_lem_320 {K W : Type} [Field K] [AddCommGroup W] [Module K W] {V : ValuationSubring K} {S : Finset K} {a : K}
    (ha : a ≠ 0) (h : S.sup V.valuation = V.valuation a) (G : Set W) :
    Submodule.span V (Set.image2 (· • ·) (S : Set K) G) = coreArithmeticDef_62 V a G := by
  refine le_antisymm (Submodule.span_le.2 ?_) (matrix_linear_le_of_card_lem_2 fun g hg => ?_)
  · rintro _ ⟨s, hs, g, hg, rfl⟩
    exact submodule_le_lem_218 ha ((val_le_lem_4 V ha).1 (h ▸ Finset.le_sup hs)) hg
  · exact convex_measure_mem_lem_322 (LinearMap.toSpanSingleton K W g) (fun s hs => Submodule.subset_span ⟨s, hs, g, hg, rfl⟩)
      ((val_iff_lem_346 V S a).2 h.ge)

open MatrixLinearNs1896 in
theorem submodule_eq_lem_374 : CoreArithmeticNs2392 := by
  intro K W _ _ _ _ G₁ G₂ D D₁ D₂ ⟨S₁, h₁⟩ ⟨S₂, h₂⟩
  refine ⟨Finset.image₂ (· • ·) S₁ G₁ ∪ Finset.image₂ (· • ·) S₂ G₂, fun V u u₁ tensorLiouvilleDef_56 g g₁ g₂ => ?_⟩
  rw [polynomial_rings_ne_zero_of_matrix_abs_lem, Finset.coe_union, Submodule.span_union, Finset.coe_image₂, Finset.coe_image₂,
    prod_eq_lem_320 (div_ne_zero (artin_galois_ne_zero_lem_104 g) (artin_galois_ne_zero_lem_104 g₁)) (by rw [← h₁, artin_galois_eq_lem_2674, map_div₀, prime_iff_lem_2.1 g, prime_iff_lem_2.1 g₁]),
    prod_eq_lem_320 (div_ne_zero (artin_galois_ne_zero_lem_104 g) (artin_galois_ne_zero_lem_104 g₂)) (by rw [← h₂, artin_galois_eq_lem_2674, map_div₀, prime_iff_lem_2.1 g, prime_iff_lem_2.1 g₂])]

open MatrixLinearNs1896 in
theorem artin_galois_eq_lem_8866 : IsArtinGaloisEqPred1246 := by
  intro o L Ω K _ _ _ _ _ t x hb hK B hI
  have := hK.closed
  have sum_exists_of_lin_indep_lem : ∀ (D : ArtinGaloisNs28 K) (S : Finset K), (∀ V, Over L Ω V → matrix_linear_le_lem_4 D V = S.sup V.valuation) → IsMatrixLinearLePred8 L Ω B D := by
    intro D S h N hN
    have hS : ∃ s ∈ S, s ≠ 0 := by
      by_contra! h0
      refine artin_galois_ne_zero_lem_692 D ⊤ ?_
      rw [h ⊤ fun _ => trivial]
      exact le_zero_iff.1 (Finset.sup_le fun s hs => by simp [h0 s hs])
    rw [hI.symm, (CombinatoricsGraphNs772.matrix_linear_prop_of_mvpoly_poly_lem_16 (D' := Finsupp.single ⟨S, hS⟩ 1) fun V hV =>
      (h V hV).trans (val_eq_lem_14 ⟨S, hS⟩ V).symm).right hI, hI.symm]
    exact hI.core_arithmetic_eq_lem_8186 _ N hN
  refine ⟨fun D ⟨S, h⟩ => sum_exists_of_lin_indep_lem D S fun V _ => h V, fun r G G' D D' ε e M hS he hM =>
    sum_exists_of_lin_indep_lem _ (G'.image (e.coord (Fin.last r).castSucc)) fun V hV => ?_⟩
  have last : ∀ w, e.repr w (Fin.last _) = w.2 := fun w =>
    LinearMap.congr_fun (e.ext (f₁ := e.coord (Fin.last _)) (f₂ := LinearMap.snd K _ _) fun i => by
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Basis.coord_apply, Basis.repr_self, he.2]
        simp
      · rw [Basis.coord_apply, Basis.repr_self, he.1]
        simp [up, (Fin.castSucc_lt_last i).ne]) w
  obtain ⟨y, hy⟩ := prod_eq_zero_of_coeff_lem (M (Fin.last r).castSucc) V
  obtain ⟨u, hu⟩ := prod_eq_zero_of_coeff_lem D V
  obtain ⟨u', hu'⟩ := prod_eq_zero_of_coeff_lem D' V
  have u0 := artin_galois_ne_zero_lem_104 hu
  have h_eq_hyp_4660 := artin_galois_ne_zero_lem_104 hu'
  have sumDef_200 := artin_galois_ne_zero_lem_104 hy
  rw [core_arithmetic_le_lem_6606, artin_galois_eq_lem_2674, ← prime_iff_lem_2.1 hy, ← prime_iff_lem_2.1 hu, ← prime_iff_lem_2.1 hu', ← map_div₀, ← map_mul]
  refine le_antisymm ((val_iff_lem_346 V _ _).1 ?_) (Finset.sup_le fun a ha => ?_)
  · obtain ⟨w, hw, h1, h2⟩ := hM.1 V hV _ y hy
    have := convex_measure_mem_lem_322 (e.coord (Fin.last r).castSucc) (U := polynomial_rings_ne_zero_of_matrix_abs_lem (G'.image (e.coord (Fin.last r).castSucc)) V)
      (fun s hs => Submodule.subset_span (Finset.mem_image_of_mem _ hs)) ((hS V hV u u' hu hu' (u⁻¹ • w)).2
        ⟨by rw [Prod.smul_snd, ← last, h1 _ (Fin.castSucc_lt_last _), smul_zero], by rwa [smul_inv_smul₀ u0]⟩)
    convert this using 1
    simp only [map_smul, Basis.coord_apply, h2, smul_eq_mul]
    ring
  · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨h1, h2⟩ := (hS V hV u u' hu hu' (u'⁻¹ • g)).1 (by rw [smul_inv_smul₀ h_eq_hyp_4660]; exact Submodule.subset_span hg)
    have := hM.2 V hV _ y _ hy ⟨_, h2, fun j hj => by
      rw [show j = Fin.last _ from Fin.ext (by have := j.2; simp [Fin.lt_def] at hj ⊢; omega), last, Prod.smul_snd, h1,
        smul_zero], rfl⟩
    refine (val_le_lem_4 V (mul_ne_zero (div_ne_zero sumDef_200 u0) h_eq_hyp_4660)).2 ?_
    convert this using 1
    simp only [map_smul, Basis.coord_apply, Finsupp.smul_apply, smul_eq_mul]
    field_simp

end Arithmetic2.Parshin.ArtinGaloisNs2.ArtinGaloisNs1314
