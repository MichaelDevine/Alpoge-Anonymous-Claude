import Proofs.MatrixLinear.MatrixLinearNs334CoreArithmeticEq

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50
open ArtinGaloisNs1868.V Module IsLocalRing MatrixLinearNs2840 Filter
open scoped Classical

namespace MatrixLinearNs334
variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [CoreArithmeticNs2252 K L]
  {W : ValuationSubring K} {f : L} {m : ℕ} {Q₀ : Fin m → CoreArithmeticNs226 K L}

theorem matrix_linear_eq_lem_78 (h : CoreArithmeticStruct200) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : ArtinGaloisNs3152 W f Q₀) (y : ∀ V : Comp2 L W, V.PolynomialRingsStruct14)
    (h1 : ∀ b : MatrixLinearNs118 L W, b.1 ∈ tot_deg_sum_prod_exists_lem W f → f ∈ b.ring → b.2.1 (y b.1) ≤ 1)
    (h2 : ∀ b ∈ ν.N, ∀ b' ∈ ν.N, f ∈ b.ring → b.core_arithmetic_eq_lem_236 f = b'.core_arithmetic_eq_lem_236 f → b.2.ev (y b.1) = b'.2.ev (y b'.1)) :
    ∃ x ∈ tendsto_eq_lem_112 W.toSubring f, ∀ V ∈ tot_deg_sum_prod_exists_lem W f, V.zmodZmodDef x = y V := by
  obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, hV, hb, -⟩ := h.basic K L W hW
  have core_arithmetic_le_lem_3670 : ∀ V : Comp2 L W, CoreArithmeticNs2252 (ResidueField W) V.PolynomialRingsStruct14 := fun V => (hV V).1
  obtain ⟨hfin, -, -, log_height_finrank_ne_zero_lem_6, log_height_finrank_exists_lem_10, -⟩ := h.closure K L W hW f ν.tr
  obtain ⟨-, huniq, -, -⟩ := h.exact K L W hW f m Q₀ ν
  obtain ⟨-, ⟨c₀, t₀, D₀, E₀⟩, matrix_linear_le_lem_250⟩ := h.sections K L W hW f ν.tr
  have ring : ∀ b : MatrixLinearNs118 L W, b.1 ∈ tot_deg_sum_prod_exists_lem W f → b.2.1 (b.1.zmodZmodDef f) ≤ 1 → f ∈ b.ring := fun b on e =>
    ((hb b).2 f).2.1.2 ⟨on.1, e⟩
  obtain ⟨n, hn⟩ := ((eventually_all_finite hfin).2 fun V on =>
    (cont_mem_lem (φ := V.zmodZmodDef f) (y := y V) fun P e => h1 ⟨V, P⟩ on (ring ⟨V, P⟩ on e)).and
      (deg_le_lem_32 (((hV V).2.2.1 f).1 on) (2 * V.g - 1 + ν.convexMeasureDef_14 V))).exists
  obtain ⟨c, matrix_linear_le_lem_368, cont_deriv_norm_eq_lem_4, IsSumEqPred54⟩ := matrix_linear_le_lem_250 c₀ c₀ n
  have pole : ∀ b : MatrixLinearNs118 L W, b.1 ∈ tot_deg_sum_prod_exists_lem W f → f ∉ b.core_arithmetic_eq_lem_236 f →
      b.2.ev (y b.1 / b.1.zmodZmodDef (c.t (b.core_arithmetic_eq_lem_236 f))) = 0 := fun b on e => by
    have := matrix_linear_le_lem_100 fun s => e (matrix_linear_mem_lem_400 (.inl rfl) (ring b on s) (witt_subspace_mem_lem_370 rfl))
    refine b.2.mvpoly_poly_eq_lem_994 ?_
    rw [map_zero, sub_zero]
    refine matrix_linear_lt_lem_412 (b.1.val_iff_lem_198.2 (c.unit b on)) ?_ (artin_galois_iff_lem_392.1 (hn _ on).1 b.2)
    rw [← c.closed b on, IsSumEqPred54, E₀ _ on, Finsupp.add_apply]
    omega
  obtain ⟨x, hx, hx'⟩ := h.lift K L W hW f m Q₀ ν c ∅ (fun _ e => e.elim) (fun _ _ _ _ e => e.elim)
    (fun V on _ => by rw [IsSumEqPred54, E₀ _ on]; exact (hn V on).2) y ⟨fun V on => by
      rw [IsSumEqPred54, E₀ _ on]
      exact artin_galois_le_lem_3462 (le_add_of_nonneg_left (negPart_nonneg _)) (hn V on).1, fun b b' on val_fld_6358 e => by
      by_cases s : f ∈ b.core_arithmetic_eq_lem_236 f
      · by_cases ne : b = b'
        · rw [ne]
        have t1 : c.t (b.core_arithmetic_eq_lem_236 f) = 1 := by rw [matrix_linear_le_lem_368, t₀, ite_eq_left s, one_zpow, mul_one]
        rw [← e, t1, Comp2.ideal_iff_lem_106, Comp2.ideal_iff_lem_106, div_one, div_one]
        exact h2 b (huniq b b' on val_fld_6358 e ne).1 b' (huniq b' b val_fld_6358 on e.symm (Ne.symm ne)).1
          ((h.val_fld_5898 K L W hW f ν.tr _ (hb b).1).2.2.1 s) e
      · rw [pole b on s, pole b' val_fld_6358 (e ▸ s)]⟩
  refine ⟨x, (log_height_finrank_exists_lem_10 x).2 ⟨(log_height_finrank_ne_zero_lem_6 x).2 fun Q e => ?_, fun V on => (hx' V on).1⟩, fun V on => (hx' V on).2⟩
  simpa [cont_deriv_norm_eq_lem_4, D₀, matrix_linear_eq_zero_lem_1106 e] using artin_galois_iff_lem_392.1 hx Q

theorem core_arithmetic_eq_lem_306 (h : CoreArithmeticStruct200) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : ArtinGaloisNs3152 W f Q₀) (b : MatrixLinearNs118 L W)
    (on : b.1 ∈ tot_deg_sum_prod_exists_lem W f) (off : b ∉ ν.N) (Q : CoreArithmeticNs226 K L) (hQ : core_arithmetic_eq_lem_236 W f (SchemesCurvesStruct118 W Q) = b.core_arithmetic_eq_lem_236 f) (u : L)
    (hu : u ∈ b.core_arithmetic_eq_lem_236 f) (o : b.2.nat_deg_exists_lem (b.1.zmodZmodDef u) = 1) (z : Q.1 u < 1) :
    (∃ c : MatrixLinearNs1722 W f, c.D = IsConvexMeasureExistsPred2 Q ∧ c.E b.1 = IsConvexMeasureExistsPred2 b.2 ∧ ∀ V ≠ b.1, c.E V = 0) ∧ Q.nat_deg_exists_lem u = 1 ∧
      ∀ Q' : CoreArithmeticNs226 K L, core_arithmetic_eq_lem_236 W f (SchemesCurvesStruct118 W Q') = b.core_arithmetic_eq_lem_236 f → Q'.1 u < 1 → Q' = Q := by
  obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, hV, hb, hs⟩ := h.basic K L W hW
  have core_arithmetic_le_lem_3670 : ∀ V : Comp2 L W, CoreArithmeticNs2252 (ResidueField W) V.PolynomialRingsStruct14 := fun V => (hV V).1
  obtain ⟨-, huniq, IsPolyCoeffNatDegLePred6, -⟩ := h.exact K L W hW f m Q₀ ν
  have only : ∀ b' : MatrixLinearNs118 L W, b'.1 ∈ tot_deg_sum_prod_exists_lem W f → b'.core_arithmetic_eq_lem_236 f = b.core_arithmetic_eq_lem_236 f → b' = b := fun b' val_fld_6358 e =>
    by_contra fun ne => off (huniq b b' on val_fld_6358 e.symm (Ne.symm ne)).1
  have abelianHeightsDef_526 : b.1.zmodZmodDef u ≠ 0 := fun e => by simp [e, CoreArithmeticNs226.nat_deg_exists_lem] at o
  have v1 := b.1.val_iff_lem_198.1 abelianHeightsDef_526
  have u0 : u ≠ 0 := fun e => abelianHeightsDef_526 (e ▸ b.1.core_arithmetic_eq_zero_lem_196)
  let c : MatrixLinearNs1722 W f :=
    { t := fun O => if O = b.core_arithmetic_eq_lem_236 f then u⁻¹ else 1
      D := (val_iff_lem_160 K u).filter fun Q' => core_arithmetic_eq_lem_236 W f (SchemesCurvesStruct118 W Q') = b.core_arithmetic_eq_lem_236 f
      E := Pi.single b.1 (IsConvexMeasureExistsPred2 b.2)
      unit := fun b' val_fld_6358 => by
        split_ifs with e
        · rw [only b' val_fld_6358 e, map_inv₀, v1, inv_one]
        · exact map_one _
      generic := fun Q' => by
        rw [Finsupp.filter_apply, supp_eq_lem_4]
        split_ifs <;> simp [CoreArithmeticNs226.nat_deg_exists_lem]
      closed := fun b' val_fld_6358 => by
        split_ifs with e
        · rw [only b' val_fld_6358 e, Pi.single_eq_same, Finsupp.single_eq_same, b.1.core_arithmetic_ne_zero_lem_542 v1, ← o]
          simp [CoreArithmeticNs226.nat_deg_exists_lem]
        · rw [Comp2.ideal_iff_lem_106, show b'.2.nat_deg_exists_lem 1 = 0 by simp [CoreArithmeticNs226.nat_deg_exists_lem], neg_zero]
          obtain ⟨V, P⟩ := b
          obtain ⟨V', P'⟩ := b'
          by_cases s : V' = V
          · subst s
            rw [Pi.single_eq_same]
            exact Finsupp.single_eq_of_ne fun e' : P' = P => e (by rw [e'])
          · rw [Pi.single_eq_of_ne s]
            rfl }
  have cont_deriv_norm_eq_lem_4 : ∀ Q', c.D Q' = if core_arithmetic_eq_lem_236 W f (SchemesCurvesStruct118 W Q') = b.core_arithmetic_eq_lem_236 f then Q'.nat_deg_exists_lem u else 0 := fun Q' => by
    rw [← supp_eq_lem_4]; rfl
  have c1 : c.E b.1 = IsConvexMeasureExistsPred2 b.2 := by simp only [c, Pi.single_eq_same]
  have c0 : ∀ V ≠ b.1, c.E V = 0 := fun V ne => Pi.single_eq_of_ne ne _
  have deg : c.D.degree = 1 := by
    rw [IsPolyCoeffNatDegLePred6 c, finsum_eq_single _ b.1 fun V ne => by simp [c0 V ne], c1]
    simp [on]
  have key : ∀ Q' : CoreArithmeticNs226 K L, core_arithmetic_eq_lem_236 W f (SchemesCurvesStruct118 W Q') = b.core_arithmetic_eq_lem_236 f → Q'.1 u < 1 → IsConvexMeasureExistsPred2 Q' = c.D := fun Q' e z' =>
    artin_galois_eq_of_deg_lem_12 (fun R => by
      rw [cont_deriv_norm_eq_lem_4, Finsupp.single_apply]
      split_ifs with e1 e2 e2
      · exact e1 ▸ (Q'.val_lt_lem_2 u0).2 z'
      · exact (e2 (e1 ▸ e)).elim
      · exact (R.val_eq_zero_lem_16 u).2 (((hs R).2 u).2.1.1
          ((h.val_fld_5898 K L W hW f ν.tr _ (hs R).1).2.2.1 (e2 ▸ hu))).1
      · rfl) (by rw [deg, Finsupp.degree_single])
  refine ⟨⟨c, (key Q hQ z).symm, c1, c0⟩, ?_, fun Q' e z' => ?_⟩
  · have := cont_deriv_norm_eq_lem_4 Q
    rwa [← key Q hQ z, Finsupp.single_eq_same, ite_eq_left hQ, eq_comm] at this
  · exact Finsupp.single_left_injective one_ne_zero ((key Q' e z').trans (key Q hQ z).symm)

theorem polynomial_rings_exists_lem_18 (h : CoreArithmeticStruct200) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : ArtinGaloisNs3152 W f Q₀) (b : MatrixLinearNs118 L W)
    (on : b.1 ∈ tot_deg_sum_prod_exists_lem W f) (off : b ∉ ν.N) (Q : CoreArithmeticNs226 K L) (hQ : core_arithmetic_eq_lem_236 W f (SchemesCurvesStruct118 W Q) = b.core_arithmetic_eq_lem_236 f) :
    ∃ u ∈ b.core_arithmetic_eq_lem_236 f, b.2.nat_deg_exists_lem (b.1.zmodZmodDef u) = 1 ∧ Q.1 u < 1 := by
  obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, hV, hb, hs⟩ := h.basic K L W hW
  have core_arithmetic_le_lem_3670 : ∀ V : Comp2 L W, CoreArithmeticNs2252 (ResidueField W) V.PolynomialRingsStruct14 := fun V => (hV V).1
  have hfin := (h.closure K L W hW f ν.tr).1
  obtain ⟨-, huniq, -, -⟩ := h.exact K L W hW f m Q₀ ν
  obtain ⟨h_step_hyp_7254, ⟨c₀, -, -, E₀⟩, matrix_linear_le_lem_250⟩ := h.sections K L W hW f ν.tr
  obtain ⟨n, hn⟩ := ((eventually_all_finite hfin).2 fun V on =>
    deg_le_lem_32 (((hV V).2.2.1 f).1 on) (2 * V.g + 1 + ν.convexMeasureDef_14 V)).exists
  obtain ⟨c, -, -, IsSumEqPred54⟩ := matrix_linear_le_lem_250 c₀ c₀ n
  have hd : ∀ V ∈ tot_deg_sum_prod_exists_lem W f, 2 * V.g + 1 + ν.convexMeasureDef_14 V ≤ (c.E V).degree := fun V on => by
    rw [IsSumEqPred54, E₀ _ on]; exact hn V on
  obtain ⟨y, hy, core_arithmetic_le_lem_1694, sumDef_200⟩ := matrix_linear_exists_of_card_deg_lem h.IsAbsExistsPred204 (c.E b.1) (abs_le_lem_6 ν.N b.1) (P := b.2) (mt sum_iff_lem_32.1 off)
    (le_trans (add_le_add_right (card_eq_of_prime_lem_4 ν b.1) _) (hd _ on))
  have zero : ∀ b' ∈ ν.N, b'.2.ev ((Pi.single b.1 y : ∀ V : Comp2 L W, V.PolynomialRingsStruct14) b'.1 / b'.1.zmodZmodDef (c.t (b'.core_arithmetic_eq_lem_236 f))) = 0 := by
    obtain ⟨V, P⟩ := b
    rintro ⟨V', P'⟩ hN
    by_cases s : V' = V
    · subst s
      rw [Pi.single_eq_same]
      refine P'.mvpoly_poly_eq_lem_994 ?_
      rw [map_zero, sub_zero]
      refine matrix_linear_lt_lem_412 (V'.val_iff_lem_198.2 (c.unit ⟨V', P'⟩ on)) ?_ (sumDef_200 P' (sum_iff_lem_32.2 hN))
      exact (sub_one_lt _).trans_eq (c.closed ⟨V', P'⟩ on)
    · rw [Pi.single_eq_of_ne s]
      exact P'.mvpoly_poly_eq_lem_994 (by simp)
  obtain ⟨x, hx, hx'⟩ := h.lift K L W hW f m Q₀ ν c ∅ (fun _ e => e.elim) (fun _ _ _ _ e => e.elim)
    (fun V on _ => le_trans (by omega) (hd V on)) (Pi.single b.1 y) ⟨fun V _ => by
      by_cases s : V = b.1
      · subst s
        rwa [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne s]
        exact zero_mem _, fun b₁ b₂ h_le_hyp_1852 h_eq_hyp_4378 e => by
      by_cases ne : b₁ = b₂
      · rw [ne]
      · rw [zero _ (huniq _ _ h_le_hyp_1852 h_eq_hyp_4378 e ne).1, zero _ (huniq _ _ h_eq_hyp_4378 h_le_hyp_1852 e.symm (Ne.symm ne)).1]⟩
  have mem : x / c.t (b.core_arithmetic_eq_lem_236 f) ∈ b.core_arithmetic_eq_lem_236 f :=
    ((h_step_hyp_7254 c).2 x hx fun V on => (hx' V on).1).1 _ (hb b).1 ((hb b).2 f).1
  generalize hu : x / c.t (b.core_arithmetic_eq_lem_236 f) = u at mem
  have o : b.2.1 (b.1.zmodZmodDef u) = WithZero.exp (-1) := by
    rw [← hu, b.1.core_arithmetic_eq_lem_23342 (hx' _ on).1 (c.unit b on), (hx' _ on).2, Pi.single_eq_same, map_div₀, core_arithmetic_le_lem_1694,
      b.2.sum_eq_zero_lem_206 (b.1.val_iff_lem_198.2 (c.unit b on)), ← c.closed b on, ← WithZero.exp_sub, sub_sub_cancel_left]
  have lw := h.val_fld_5898 K L W hW f ν.tr _ (hb b).1
  have h_step_hyp_23610 : u ∈ b.1.V := (((hb b).2 u).2.1.1 (lw.2.2.1 mem)).1
  obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := ((hs Q).2 u).2.2.1 (((lw.2.2.2.2.2.2.2.1 _ (hs Q).1).1 hQ.symm u mem).2
    (((hb b).2 u).2.2.2 ⟨h_step_hyp_23610, MatrixLinearNs398.val_lt_of_irred_lem.2 o.le⟩))
  have convexMeasureDef_756 : Q.ev u ∈ W := (W.valuation_le_one_iff _).1 core_arithmetic_exists_lem_182.le
  refine ⟨u - algebraMap K L (Q.ev u), sub_mem mem (matrix_linear_mem_lem_1210 convexMeasureDef_756), ?_, Q.schemes_curves_le_lem_178 witt_subspace_eq_lem_336⟩
  rw [b.1.core_arithmetic_eq_lem_7778 h_step_hyp_23610 ((b.1.above _).2 convexMeasureDef_756), b.1.val_iff_lem_208 ⟨_, convexMeasureDef_756⟩,
    (residue_eq_zero_iff _).2 ((W.valuation_lt_one_iff _).2 core_arithmetic_exists_lem_182), map_zero, sub_zero, matrix_linear_eq_lem_5016 o, neg_neg]

end MatrixLinearNs334

theorem core_arithmetic_eq_lem_25548 (h : CoreArithmeticStruct200) : CoreArithmeticEvalNs := by
  intro K L _ _ _ _ _ _ W hW f m Q₀ ν
  refine ⟨MatrixLinearNs334.matrix_linear_eq_lem_78 h hW ν, fun b on off Q hQ =>
    ⟨?_, fun u hu o z => (MatrixLinearNs334.core_arithmetic_eq_lem_306 h hW ν b on off Q hQ u hu o z).2⟩⟩
  obtain ⟨u, hu, o, z⟩ := MatrixLinearNs334.polynomial_rings_exists_lem_18 h hW ν b on off Q hQ
  exact (MatrixLinearNs334.core_arithmetic_eq_lem_306 h hW ν b on off Q hQ u hu o z).1

end Arithmetic2.CoreArithmeticNs50
