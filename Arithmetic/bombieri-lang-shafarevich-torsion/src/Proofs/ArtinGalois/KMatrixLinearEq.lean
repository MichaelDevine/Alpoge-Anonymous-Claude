import Proofs.CoreArithmetic.KCoreArithmeticStruct478
import Proofs.ArtinGalois.CoreArithmeticNs2394OrdArtinGaloisOrd

noncomputable section

open Matrix IntermediateField Set UniformBounds MatrixLinearNs2160.MatrixLinearNs718.J

namespace ProjectiveVarieties.K

open CoreArithmeticNs2394 in
theorem matrix_linear_eq_lem_3636 : CoreArithmeticStruct478 → MatrixLinearNs52 → MatrixLinearStruct374 → ExpValStruct → Germ → WittSubspaceStruct246 := by
  intro o core_arithmetic_eq_lem_4136 separable_eq_lem_16 artinGaloisDef_260 artinGaloisDef_1108 k E _ _ _ _ n q z D y μ a abelian_heights_le_lem_94 l x al
  obtain ⟨𝒜, h1, h2, h3, h4⟩ := core_arithmetic_eq_lem_4136 k E n q z D y μ a abelian_heights_le_lem_94
  choose u i hd using fun p : 𝒜 => h1 p.1 p.2
  have artin_galois_mem_lem_526 : ∀ {S : ValuationSubring E → Prop}, {O ∈ 𝒜 | S O}.Finite → {p : 𝒜 | S p.1}.Finite := fun h =>
    (h.preimage Subtype.val_injective.injOn).subset fun p hp => ⟨p.2, hp⟩
  have hf : ∀ f, {p : 𝒜 | f ∉ p.1}.Finite := fun f => artin_galois_mem_lem_526 (h2 f)
  have fa : ∀ {m : ℕ} (y : Fin m → E), {p : 𝒜 | ¬ ∀ j, y j ∈ p.1}.Finite := fun y =>
    (finite_iUnion fun j => hf (y j)).subset fun p hp => by simpa using hp
  obtain ⟨ord, t, Γ, H, K, ho, ht', hΓ, hH, hK, H0, un, abs_lt_lem_418⟩ := matrixLinearDef_14 o.matrixLinearDef_1116 o.val_abs_ne_zero_lem_4 o.val_exists_lem_172 o.core_arithmetic_eq_of_matrix_lem_476 a (fun p : 𝒜 => p.1) u i hd hf (artin_galois_mem_lem_526 h3)
    (fun p => μ p.1) ((fa y).subset fun p hp hn => hp (abelian_heights_le_lem_94.2.1 _ hn)) x al
  rcases separable_eq_lem_16 𝒜 Γ H K H0 un with ⟨N, MatrixLinearNs996, γ, m, le⟩ | ⟨w, polynomial_rings_lt_lem_158, h_mem_hyp_2766, coreArithmeticDef_1960, wK⟩
  · obtain ⟨g, matrixLinearDef_936, hg⟩ := abs_lt_lem_418 N γ m le
    exact .inl ⟨N, MatrixLinearNs996, g, matrixLinearDef_936, matrix_linear_mem_of_mvpoly_poly_lem_134 fun j => h4 N _ fun O hO π hπ => hg j ⟨O, hO⟩ π hπ⟩
  refine .inr ?_
  have val_iff_lem_160 := fun p : 𝒜 => o.val_abs_ne_zero_lem_4 k E a.fg _ p.1 (u p) (i p) (hd p).1
  choose v sum_le_lem_288 hπ core_arithmetic_eq_lem_15176 using fun p : {p : 𝒜 // 0 < w p} =>
    artinGaloisDef_260 E (AlgebraicClosure E) p.1.1 (u p.1 (i p.1)) (w p.1) (val_iff_lem_160 p.1).1.1 (hd p.1).2 p.2
  choose F ξ hg using fun p : {p : 𝒜 // 0 < w p} =>
    artinGaloisDef_1108 k E (AlgebraicClosure E) n (μ p.1.1) p.1.1 (u p.1) (i p.1) (v p) a.fg (hd p.1).1 (hd p.1).2 (sum_le_lem_288 p) (core_arithmetic_eq_lem_15176 p)
  have witt_subspace_le_of_fin_place_ideal_lem_2 : ∀ p, ∀ b ∈ p.1.1, v p (algebraMap E (AlgebraicClosure E) b) ≤ 1 := fun p b hb => by
    have := (core_arithmetic_eq_lem_15176 p b 1).2 (by rw [map_one]; exact (p.1.1.valuation_le_one_iff _).2 hb)
    rwa [map_one, map_one] at this
  have h_submodule_eq_hyp_18 : ∀ {S : 𝒜 → Prop}, {p | S p}.Finite → {p : {p : 𝒜 // 0 < w p} | S p.1}.Finite := fun h =>
    h.preimage Subtype.val_injective.injOn
  let A : LogSumAbsStruct E (AlgebraicClosure E) :=
    { P := {p : 𝒜 // 0 < w p}
      e := fun _ => algebraMap E _
      v := v
      sum_le_lem_288 := sum_le_lem_288
      nat := fun p c c0 => by
        have h_ne_zero_hyp_170 : (c : k) ≠ 0 := Nat.cast_ne_zero.2 c0
        have e : p.1.1.valuation (algebraMap k E c) = p.1.1.valuation 1 := by
          rw [map_one]
          exact tensor_liouville_eq_zero_lem_2 ((map_ne_zero _).2 h_ne_zero_hyp_170) ((val_iff_lem_160 p.1).1.2 _) (by rw [← map_inv₀]; exact (val_iff_lem_160 p.1).1.2 _)
        have := le_antisymm ((core_arithmetic_eq_lem_15176 p _ _).2 e.le) ((core_arithmetic_eq_lem_15176 p _ _).2 e.ge)
        rwa [map_natCast, map_natCast, map_one, map_one] at this
      fin := fun b => (h_submodule_eq_hyp_18 (hf b)).subset fun p hp hb => absurd (witt_subspace_le_of_fin_place_ideal_lem_2 p b hb) (not_le.2 hp)
      prod := fun b matrix_linear_eq_lem_4104 => by
        obtain ⟨γ, m, hγ⟩ := hΓ b matrix_linear_eq_lem_4104
        have e : ∀ p : {p : 𝒜 // 0 < w p}, Real.log (v p (algebraMap E (AlgebraicClosure E) b)) = -(w p.1 * γ p.1) := fun p => by
          rw [(ho p.1).log_eq_lem_2 (hπ p) (core_arithmetic_eq_lem_15176 p) matrix_linear_eq_lem_4104, hγ, Rat.cast_intCast]
        rw [finsum_congr e, finsum_neg_distrib, artin_galois_lt_of_sum_lem w polynomial_rings_lt_lem_158, h_mem_hyp_2766 γ m, neg_zero] }
  let X : MatrixLinearDefsNs k (AlgebraicClosure E) n μ := ⟨A, fun p => p.1.1, F, ξ, fun _ => rfl, hg⟩
  have dl : ∀ p : {p : 𝒜 // 0 < w p}, (X.co z p).det ≠ 0 ∧ Real.log (v p (X.co z p).det) = -(w p.1 * K p.1) := fun p => by
    obtain ⟨u', i', D', s, d', h', a', hA, -, hs⟩ := (hg p).frame
    have := artin_galois_prop_of_matrix_exp_lem o.matrixLinearDef_1116 o.val_abs_ne_zero_lem_4 o.val_exists_lem_172 a (hd p.1).1 (ho p.1) (hπ p) (core_arithmetic_eq_lem_15176 p) d' h' a' (A := X.co z p) (fun j b => hA j (z b)) hs
    refine ⟨this.1, this.2.trans ?_⟩
    rw [hK]; push_cast; rfl
  refine ⟨X, ⟨fun p => (dl p).1, (h_submodule_eq_hyp_18 ((fa z).union K.support.finite_toSet)).subset fun p hp => ?_⟩, ?_, ?_⟩
  · by_contra hn
    have n1 : ∀ j, z j ∈ p.1.1 := not_not.1 fun h => hn (.inl h)
    have polynomial_rings_not_lem_24 : K p.1 = 0 := Finsupp.notMem_support_iff.1 fun h => hn (.inr h)
    refine hp ⟨fun j b => ((hg p).keep j _ ((hg p).sub (z b))).2 (witt_subspace_le_of_fin_place_ideal_lem_2 p _ (n1 b)), ?_⟩
    have e := (dl p).2
    rw [polynomial_rings_not_lem_24, Rat.cast_zero, mul_zero, neg_zero] at e
    exact Real.eq_one_of_pos_of_log_eq_zero ((v p).pos (dl p).1) e
  · have e : ∀ p : {p : 𝒜 // 0 < w p}, Real.log (⨆ j, v p (algebraMap E (AlgebraicClosure E) (SmoothHypersurfaces.mvpoly_poly_eq_lem x j))) = w p.1 * H p.1 :=
      fun p => by
        rw [artin_galois_eq_of_val_lem_22 (ht' p.1) (core_arithmetic_eq_lem_15176 p), (ho p.1).log_eq_lem_2 (hπ p) (core_arithmetic_eq_lem_15176 p) (tot_deg_ne_zero_of_mvpoly_poly_lem_14 (ht' p.1)), hH]
        push_cast; ring
    exact (finsum_congr e).trans ((artin_galois_lt_of_sum_lem w polynomial_rings_lt_lem_158 H).trans coreArithmeticDef_1960)
  · have e : ∀ p : {p : 𝒜 // 0 < w p}, Real.log (norm_integral_eq_of_measurable_lem (v p) (X.co z p * (1 : Matrix (Fin n) (Fin n) E).map
        (algebraMap E (AlgebraicClosure E)))) = -(w p.1 * K p.1) := fun p => by
      rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one,
        ((o.loc _ (Fin n) (Fin n) Unit (v p) (sum_le_lem_288 p)).1 1 (X.co z p) 1).2.2.2 id (fun j hj => absurd ⟨j, rfl⟩ hj), submatrix_id_id]
      exact (dl p).2
    refine le_trans (le_of_eq ?_) wK
    refine (congrArg Neg.neg (finsum_congr e)).trans ?_
    rw [finsum_neg_distrib, neg_neg, artin_galois_lt_of_sum_lem w polynomial_rings_lt_lem_158]

end ProjectiveVarieties.K
