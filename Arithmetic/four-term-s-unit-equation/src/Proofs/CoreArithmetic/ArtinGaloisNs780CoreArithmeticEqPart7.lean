import Proofs.CoreArithmetic.ArtinGaloisNs780AbsNeZero

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304

theorem core_arithmetic_eq_lem_6794 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (e : S.Dir)
    {g : F} (h : IsPolynomialRingsIffPred48 (S.w e g) = 0) : S.w e g = S.polynomial_rings_lt_lem_158 g := by
  rcases eq_or_ne g 0 with rfl | matrixLinearDef_936
  · simp
  · have mvpoly_poly_eq_lem_1986 := (S.w e).ne_zero_iff.2 matrixLinearDef_936
    have polynomial_rings_eq_lem_4406 := S.polynomial_rings_lt_lem_158.ne_zero_iff.2 matrixLinearDef_936
    exact le_antisymm ((artin_galois_le_of_val_lem mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406).2 (Or.inr ⟨S.size _ _, by rw [h, S.prop_fld_810]⟩))
      ((artin_galois_le_of_val_lem polynomial_rings_eq_lem_4406 mvpoly_poly_eq_lem_1986).2 (Or.inr ⟨(S.size _ _).symm, by rw [h, S.prop_fld_810]⟩))

theorem core_arithmetic_exists_lem_206 : CoreArithmeticNs3856.CoreArithmeticNs3170 := by
  rintro K F _ _ _ _ _ D S G MatrixLinearNs1222 ⟨d0⟩
  by_contra h
  have schemes_curves_prop_lem_1272 : ∀ d, ∃ g ∈ G, IsPolynomialRingsIffPred48 (S.w d g) ≠ 0 := fun d => by_contra fun b =>
    h ⟨d, fun g hg => by_contra fun z => b ⟨g, hg, z⟩⟩
  haveI : Finite S.Dir := Set.finite_univ_iff.1 ((G.finite_toSet.biUnion fun g _ => S.fin g).subset fun d _ => by
    obtain ⟨g, hg, b⟩ := schemes_curves_prop_lem_1272 d
    exact Set.mem_biUnion hg b)
  haveI := Fintype.ofFinite S.Dir
  have cc : ∀ d (c : K), S.w d (algebraMap K F c) = S.polynomial_rings_lt_lem_158 (algebraMap K F c) := fun d c => core_arithmetic_eq_lem_6794 S d (S.const d c)
  have core_arithmetic_le_lem_4224 : ∀ f, S.polynomial_rings_lt_lem_158 f = 1 → S.w d0 f ≠ 1 → ∃ d, 1 < S.w d f := fun f f1 f2 => by_contra fun b => by
    obtain ⟨c, hc⟩ := S.regular f fun d => le_of_not_gt fun z => b ⟨d, z⟩
    have c1 : S.w d0 (algebraMap K F c) = 1 := by
      rw [cc, ← f1]; exact S.polynomial_rings_lt_lem_158.map_eq_of_sub_lt (by rwa [Valuation.map_sub_swap, f1])
    exact f2 (((S.w d0).map_eq_of_sub_lt ((core_arithmetic_lt_lem_446 S d0 hc).trans_eq c1.symm)).trans c1)
  obtain ⟨r, r1, r2⟩ : ∃ r, S.polynomial_rings_lt_lem_158 r = 1 ∧ S.w d0 r ≠ 1 := by
    obtain ⟨g, hg, b⟩ := schemes_curves_prop_lem_1272 d0
    obtain ⟨c, hc⟩ := S.scale g
    have c0 : S.polynomial_rings_lt_lem_158 (algebraMap K F c) ≠ 0 := hc ▸ S.polynomial_rings_lt_lem_158.ne_zero_iff.2 fun z => MatrixLinearNs1222 (z ▸ hg)
    refine ⟨g / algebraMap K F c, by rw [map_div₀, hc, div_self c0], fun z => b ?_⟩
    rw [map_div₀, div_eq_one_iff_eq ((cc d0 c).trans_ne c0)] at z
    rw [z, S.const]
  obtain ⟨d1, h1⟩ := core_arithmetic_le_lem_4224 r r1 r2
  obtain ⟨d2, h2⟩ := core_arithmetic_le_lem_4224 r⁻¹ (by rw [map_inv₀, r1, inv_one]) (by rw [map_inv₀]; exact fun z => r2 (inv_eq_one.1 z))
  rw [map_inv₀] at h2
  replace h2 : S.w d2 r ≤ 1 := le_of_not_gt fun z => h2.not_ge (inv_le_one_of_one_le₀ z.le)
  obtain ⟨c, c1, matrix_linear_eq_lem_12938⟩ : ∃ c : S.Dir → K, (∀ d e, S.w e (algebraMap K F (c d)) ≤ 1) ∧
      ∀ d, S.w d r ≤ 1 → S.w d (r - algebraMap K F (c d)) < 1 := by
    have : ∀ d, ∃ c : K, S.polynomial_rings_lt_lem_158 (algebraMap K F c) ≤ 1 ∧ (S.w d r ≤ 1 → S.w d (r - algebraMap K F c) < 1) := fun d => by
      by_cases b : S.w d r ≤ 1
      · obtain ⟨c, hc⟩ := S.value d r b
        refine ⟨c, ?_, fun _ => hc⟩
        have := (S.w d).map_sub_le b hc.le
        rwa [sub_sub_cancel, cc] at this
      · exact ⟨0, by simp, fun z => (b z).elim⟩
    choose c a1 a2 using this
    exact ⟨c, fun d e => (cc e _).trans_le (a1 d), a2⟩
  obtain ⟨P, lo, hi⟩ : ∃ P, (∀ d, S.w d r ≤ 1 → S.w d P < 1) ∧ ∀ d, 1 < S.w d r → 1 < S.w d P := by
    refine ⟨∏ e, (r - algebraMap K F (c e)), fun d b => ?_, fun d b => ?_⟩ <;>
      rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ d)]
    · exact mul_lt_one_of_lt_of_le (matrix_linear_eq_lem_12938 d b) (Finset.prod_le_one' fun e _ => (S.w d).map_sub_le b (c1 e d))
    · have : ∀ e, 1 < S.w d (r - algebraMap K F (c e)) := fun e =>
        b.trans_eq ((S.w d).map_sub_eq_of_lt_left ((c1 e d).trans_lt b)).symm
      exact (this d).trans_le (le_mul_of_one_le_right' (Finset.one_le_prod' fun e _ => (this e).le))
  have lo' : ∀ d, S.w d r ≤ 1 → S.w d (1 + P)⁻¹ = 1 := fun d b => by
    rw [map_inv₀, (S.w d).map_one_add_of_lt (lo d b), inv_one]
  have hi' : ∀ d, 1 < S.w d r → S.w d (1 + P)⁻¹ < 1 := fun d b => by
    rw [map_inv₀, (S.w d).map_add_eq_of_lt_right ((map_one _).trans_lt (hi d b))]
    exact inv_lt_one_of_one_lt₀ (hi d b)
  obtain ⟨k, hk⟩ := S.regular (1 + P)⁻¹ fun d => (le_or_gt (S.w d r) 1).elim (fun b => (lo' d b).le) fun b => (hi' d b).le
  have mvpoly_poly_eq_lem_1986 := (S.w d1).map_sub_lt (hi' d1 h1) (core_arithmetic_lt_lem_446 S d1 hk)
  rw [sub_sub_cancel, cc, ← cc d2] at mvpoly_poly_eq_lem_1986
  have polynomial_rings_eq_lem_4406 := (S.w d2).map_add_lt (core_arithmetic_lt_lem_446 S d2 hk) mvpoly_poly_eq_lem_1986
  rw [sub_add_cancel, lo' d2 h2] at polynomial_rings_eq_lem_4406
  exact polynomial_rings_eq_lem_4406.false

theorem core_arithmetic_eq_lem_14490 {F : Type} [Field F] {w : Valuation F Γ} {a : Fin 4 → F} {ζ : F} (h_eq_hyp_6650 : ζ ^ 8 = -1)
    (core_arithmetic_le_lem_4224 : ∀ q, ¬ ArtinGaloisNs1284.IsCoreArithmeticEqPred w (ArtinGaloisNs1284.complex_analytic_eq_lem_4 a ζ q) < 1) (i j : Fin 4) (h : i ≠ j) : max (w (a i)) (w (a j)) = norm_le_lem w a := by
  have wz : ∀ x, w (ζ * x) = w x := fun x => by
    rw [map_mul, (pow_eq_one_iff_of_nonneg zero_le' (by norm_num : 8 ≠ 0)).1 (show w ζ ^ 8 = 1 by
      rw [← map_pow, h_eq_hyp_6650, Valuation.map_neg, map_one]), one_mul]
  have key : ∀ i j, (∀ k, w (a k) ≤ max (w (a i)) (w (a j))) → max (w (a i)) (w (a j)) = norm_le_lem w a ∧
      max (w (a j)) (w (a i)) = norm_le_lem w a := fun i j b => by
    obtain ⟨k, hk⟩ := core_arithmetic_exists_lem_402 w a
    have := le_antisymm (max_le (core_arithmetic_le_lem_2832 w a i) (core_arithmetic_le_lem_2832 w a j)) (hk ▸ b k)
    exact ⟨this, (max_comm _ _).trans this⟩
  have four : ∀ {P : Fin 4 → Prop}, P 0 → P 1 → P 2 → P 3 → ∀ i, P i := fun a b c d i => by
    fin_cases i
    exacts [a, b, c, d]
  have g := fun q => core_arithmetic_le_lem_414 (core_arithmetic_le_lem_4224 q)
  have h_eq_hyp_1190 := key 0 1 (g (0, false))
  have h_step_hyp_35262 := key 2 3 (four (g (0, true) 2) (g (0, true) 3) (g (0, true) 0) (g (0, true) 1))
  have h_step_hyp_49068 := key 0 2 (four (g (1, false) 0) (g (1, false) 2) (g (1, false) 1) (g (1, false) 3))
  have h_step_hyp_43398 := key 1 3 (four (g (1, true) 2) (g (1, true) 0) (g (1, true) 3) (g (1, true) 1))
  have mvpoly_poly_eq_lem_1986 : w (ζ * a 1) ≤ max (w (a 0)) (w (ζ * a 3)) := g (2, false) 3
  have polynomial_rings_eq_lem_4406 : w (a 2) ≤ max (w (a 0)) (w (ζ * a 3)) := g (2, false) 2
  have polynomial_rings_eq_lem_3516 : w (a 0) ≤ max (w (a 2)) (w (ζ * a 1)) := g (2, true) 2
  have polynomial_rings_exists_lem_690 : w (ζ * a 3) ≤ max (w (a 2)) (w (ζ * a 1)) := g (2, true) 3
  simp only [wz] at mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 polynomial_rings_exists_lem_690
  have h_eq_hyp_420 := key 0 3 (four (le_max_left _ _) mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 (le_max_right _ _))
  have h_ideal_eq_zero_hyp_4 := key 2 1 (four polynomial_rings_eq_lem_3516 (le_max_right _ _) (le_max_left _ _) polynomial_rings_exists_lem_690)
  revert i j
  exact four (four (fun h => (h rfl).elim) (fun _ => h_eq_hyp_1190.1) (fun _ => h_step_hyp_49068.1) fun _ => h_eq_hyp_420.1)
    (four (fun _ => h_eq_hyp_1190.2) (fun h => (h rfl).elim) (fun _ => h_ideal_eq_zero_hyp_4.2) fun _ => h_step_hyp_43398.1)
    (four (fun _ => h_step_hyp_49068.2) (fun _ => h_ideal_eq_zero_hyp_4.1) (fun h => (h rfl).elim) fun _ => h_step_hyp_35262.1)
    (four (fun _ => h_eq_hyp_420.2) (fun _ => h_step_hyp_43398.2) (fun _ => h_step_hyp_35262.2) fun h => (h rfl).elim)

theorem core_arithmetic_eq_lem_4042 (p1 : CoreArithmeticNs3856.PolynomialRingsNs244) (p2 : CoreArithmeticNs3856.BinaryPolynomial) : CoreArithmeticNs3856.NormStruct16 := by
  rintro K F _ _ _ _ _ _ D S a ζ X linear_recurrence_eq_lem_476 h2 hζ hs - hN hd hO hk
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  have h_eq_hyp_6650 : algebraMap K F ζ ^ 8 = -1 := by rw [← map_pow, hζ, map_neg, map_one]
  rcases eq_or_ne (algebraMap K F linear_recurrence_eq_lem_476) 0 with h_ne_zero_hyp_584 | h_ne_zero_hyp_584
  · exact ⟨0, rfl, by simp, by simp, fun i j _ _ => by simp [h_ne_zero_hyp_584], fun d i j _ _ => by simp [h_ne_zero_hyp_584]⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : Fin 4 → F, ∀ i j, la D a i j / algebraMap K F linear_recurrence_eq_lem_476 = θ j - θ i :=
    ⟨fun i => D (a i) / (a i * algebraMap K F linear_recurrence_eq_lem_476), fun i j => by
      have := hs.ne i; have := hs.ne j
      rw [la, mvpoly_poly_coeff_ne_zero_lem]; field_simp⟩
  have up : ∀ d i, S.w d (a i) = norm_le_lem (S.w d) a → S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a := fun d i h => by
    obtain ⟨k, hk⟩ := core_arithmetic_exists_lem_402 S.polynomial_rings_lt_lem_158 a
    exact le_antisymm (core_arithmetic_le_lem_2832 _ _ _) (hk ▸ abs_ne_zero_lem_330 S d (h ▸ core_arithmetic_le_lem_2832 _ _ _))
  have P := fun d => p1 K F D _ _ a _ X (core_arithmetic_lt_lem_446 S d norm_ne_zero_lem_56) h_eq_hyp_6650 hs (hO d)
  have prop_fld_2 : ∀ d m, S.w d (a m) ≠ norm_le_lem (S.w d) a → ∀ i, i ≠ m → S.w d (a i) = norm_le_lem (S.w d) a := fun d m h i hi => by
    have := core_arithmetic_eq_lem_14490 h_eq_hyp_6650 (P d).1 i m hi
    rcases max_choice (S.w d (a i)) (S.w d (a m)) with b | b
    · exact b.symm.trans this
    · exact (h (b.symm.trans this)).elim
  have le : ∀ d i j, S.w d (a i) = norm_le_lem (S.w d) a → S.w d (a j) = norm_le_lem (S.w d) a → S.w d (θ j - θ i) ≤ 1 :=
    fun d i j hi hj => by
      have b := (P d).2
      rw [← hk, ← core_arithmetic_eq_lem_6794 S d (S.const d linear_recurrence_eq_lem_476), pow_le_pow_iff_left₀ zero_le' zero_le' two_ne_zero] at b
      rw [← hθ, map_div₀, div_le_one₀ (zero_lt_iff.2 ((S.w d).ne_zero_iff.2 h_ne_zero_hyp_584)), la, map_div₀, map_mul, hi, hj,
        ← pow_two]
      refine le_trans ?_ b
      rw [tensor_liouville_eq_lem, div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
        (Finset.mem_univ (i, j))) le_rfl
  have reg : ∀ f, (∀ d, S.w d f ≤ 1) → ∃ c : K, ‖c‖ ≤ 1 ∧ S.polynomial_rings_lt_lem_158 (f - algebraMap K F c) < 1 := fun f h => by
    obtain ⟨c, hc⟩ := S.regular f h
    obtain ⟨d⟩ := hd
    have := S.polynomial_rings_lt_lem_158.map_sub_le ((abs_ne_zero_lem_330 S (h := 1) d ((h d).trans (map_one _).ge)).trans (map_one _).le) hc.le
    rw [sub_sub_cancel] at this
    exact ⟨c, by simpa using (hN c 1).1 (by simpa using this), hc⟩
  have fin : ∀ (b : Fin 4) (x y : K), ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → (∀ i, S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a →
      S.polynomial_rings_lt_lem_158 (θ i - θ b - algebraMap K F (![x + y, x, y, 0] i - ![x + y, x, y, 0] b)) < 1) →
      ∃ mvpolyPolyDef_720 : Fin 4 → K, mvpolyPolyDef_720 3 = 0 ∧ mvpolyPolyDef_720 0 = mvpolyPolyDef_720 1 + mvpolyPolyDef_720 2 ∧ (∀ i, ‖mvpolyPolyDef_720 i‖ ≤ 1) ∧ IsCoreArithmeticLtPred D a linear_recurrence_eq_lem_476 mvpolyPolyDef_720 S.polynomial_rings_lt_lem_158 ∧
        ∀ d, IsCoreArithmeticLtPred D a linear_recurrence_eq_lem_476 mvpolyPolyDef_720 (S.w d) := fun b x y hx hy h => by
    have s0 : IsCoreArithmeticLtPred D a linear_recurrence_eq_lem_476 ![x + y, x, y, 0] S.polynomial_rings_lt_lem_158 := fun i j hi hj => by
      rw [hθ]
      convert S.polynomial_rings_lt_lem_158.map_sub_lt (h j hj) (h i hi) using 2
      simp only [map_sub]; ring
    refine ⟨_, rfl, rfl, fun i => ?_, s0, fun d i j hi hj => core_arithmetic_lt_lem_446 S d (s0 i j (up d i hi) (up d j hj))⟩
    fin_cases i
    exacts [(IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy), hx, hy, norm_zero.trans_le zero_le_one]
  have matrix_le_lem_102 : ∀ {x y : K}, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x - y‖ ≤ 1 := fun hx hy => by
    rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx (by rwa [norm_neg]))
  have polynomial_rings_eq_lem_3886 : ∀ m, S.polynomial_rings_lt_lem_158 (a m) ≠ norm_le_lem S.polynomial_rings_lt_lem_158 a → ∀ i j, i ≠ m → j ≠ m →
      ∃ c : K, ‖c‖ ≤ 1 ∧ S.polynomial_rings_lt_lem_158 (θ j - θ i - algebraMap K F c) < 1 := fun m h i j hi hj =>
    reg _ fun d => le d i j (prop_fld_2 d m (fun z => h (up d m z)) i hi) (prop_fld_2 d m (fun z => h (up d m z)) j hj)
  have four : ∀ {P : Fin 4 → Prop}, P 0 → P 1 → P 2 → P 3 → ∀ i, P i := fun a b c d i => by
    fin_cases i
    exacts [a, b, c, d]
  by_cases h0 : S.polynomial_rings_lt_lem_158 (a 0) = norm_le_lem S.polynomial_rings_lt_lem_158 a
  swap
  · obtain ⟨x, hx, e1⟩ := polynomial_rings_eq_lem_3886 0 h0 3 1 (by decide) (by decide)
    obtain ⟨y, hy, e2⟩ := polynomial_rings_eq_lem_3886 0 h0 3 2 (by decide) (by decide)
    exact fin 3 x y hx hy (four (fun z => (h0 z).elim) (fun _ => by simpa using e1) (fun _ => by simpa using e2)
      fun _ => by simp)
  by_cases h1 : S.polynomial_rings_lt_lem_158 (a 1) = norm_le_lem S.polynomial_rings_lt_lem_158 a
  swap
  · obtain ⟨x, hx, e1⟩ := polynomial_rings_eq_lem_3886 1 h1 3 0 (by decide) (by decide)
    obtain ⟨y, hy, e2⟩ := polynomial_rings_eq_lem_3886 1 h1 3 2 (by decide) (by decide)
    exact fin 3 (x - y) y (matrix_le_lem_102 hx hy) hy (four (fun _ => by simpa using e1) (fun z => (h1 z).elim)
      (fun _ => by simpa using e2) fun _ => by simp)
  by_cases h2' : S.polynomial_rings_lt_lem_158 (a 2) = norm_le_lem S.polynomial_rings_lt_lem_158 a
  swap
  · obtain ⟨x, hx, e1⟩ := polynomial_rings_eq_lem_3886 2 h2' 3 0 (by decide) (by decide)
    obtain ⟨y, hy, e2⟩ := polynomial_rings_eq_lem_3886 2 h2' 3 1 (by decide) (by decide)
    exact fin 3 y (x - y) hy (matrix_le_lem_102 hx hy) (four (fun _ => by simpa using e1) (fun _ => by simpa using e2)
      (fun z => (h2' z).elim) fun _ => by simp)
  by_cases h3 : S.polynomial_rings_lt_lem_158 (a 3) = norm_le_lem S.polynomial_rings_lt_lem_158 a
  swap
  · obtain ⟨x, hx, e1⟩ := polynomial_rings_eq_lem_3886 3 h3 0 2 (by decide) (by decide)
    obtain ⟨y, hy, e2⟩ := polynomial_rings_eq_lem_3886 3 h3 0 1 (by decide) (by decide)
    refine fin 0 (-x) (-y) (by rwa [norm_neg]) (by rwa [norm_neg]) (four (fun _ => by simp) (fun _ => ?_) (fun _ => ?_)
      fun z => (h3 z).elim)
    · exact (congrArg (fun c => S.polynomial_rings_lt_lem_158 (θ 1 - θ 0 - algebraMap K F c)) (show -x - (-x + -y) = y by ring)).trans_lt e2
    · exact (congrArg (fun c => S.polynomial_rings_lt_lem_158 (θ 2 - θ 0 - algebraMap K F c)) (show -y - (-x + -y) = x by ring)).trans_lt e1
  have ga : S.polynomial_rings_lt_lem_158 (θ 1 - θ 0 + (θ 3 - θ 2)) < 1 := by
    obtain ⟨e, he⟩ := core_arithmetic_exists_lem_206 K F D S (Finset.univ.image a) (by simpa using hs.ne) hd
    have al : ∀ i, S.w e (a i) = norm_le_lem (S.w e) a := fun i => by
      obtain ⟨k, hk⟩ := core_arithmetic_exists_lem_402 (S.w e) a
      rw [← hk, core_arithmetic_eq_lem_6794 S e (he (a i) (by simp)), core_arithmetic_eq_lem_6794 S e (he (a k) (by simp)),
        four (P := fun i => S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a) h0 h1 h2' h3 i,
        four (P := fun i => S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a) h0 h1 h2' h3 k]
    have b := (p2 K F D _ _ a _ X (core_arithmetic_lt_lem_446 S e norm_ne_zero_lem_56) h_eq_hyp_6650 hs (hO e) al).2.2
    rw [← hk, ← core_arithmetic_eq_lem_6794 S e (S.const e linear_recurrence_eq_lem_476), ← map_pow, ← map_mul] at b
    replace b := abs_ne_zero_lem_330 S e b
    have q := zero_lt_iff.2 (S.polynomial_rings_lt_lem_158.ne_zero_iff.2 (pow_ne_zero 2 h_ne_zero_hyp_584))
    rw [map_mul, ← div_le_iff₀ q, ← map_div₀, ← div_pow, add_div, hθ, hθ, map_pow] at b
    exact (pow_lt_one_iff_of_nonneg zero_le' two_ne_zero).1 (b.trans_lt norm_ne_zero_lem_56)
  have both : ∀ d, S.w d (θ 1 - θ 3) ≤ 1 ∧ S.w d (θ 2 - θ 3) ≤ 1 := fun d => by
    have g := (core_arithmetic_lt_lem_446 S d ga).le
    have h_le_hyp_7558 : S.w d (θ 1 - θ 0) ≤ 1 → S.w d (θ 2 - θ 3) ≤ 1 := fun z =>
      (congrArg (S.w d) (by ring)).trans_le ((S.w d).map_sub_le z g)
    by_cases polynomial_rings_eq_lem_3516 : S.w d (a 3) = norm_le_lem (S.w d) a
    swap
    · have o := prop_fld_2 d 3 polynomial_rings_eq_lem_3516
      have := h_le_hyp_7558 (le d 0 1 (o 0 (by decide)) (o 1 (by decide)))
      exact ⟨(congrArg (S.w d) (by ring)).trans_le
        ((S.w d).map_add_le (le d 2 1 (o 2 (by decide)) (o 1 (by decide))) this), this⟩
    by_cases polynomial_rings_eq_lem_4406 : S.w d (a 2) = norm_le_lem (S.w d) a
    swap
    · have o := prop_fld_2 d 2 polynomial_rings_eq_lem_4406
      exact ⟨le d 3 1 polynomial_rings_eq_lem_3516 (o 1 (by decide)), h_le_hyp_7558 (le d 0 1 (o 0 (by decide)) (o 1 (by decide)))⟩
    refine ⟨?_, le d 3 2 polynomial_rings_eq_lem_3516 polynomial_rings_eq_lem_4406⟩
    by_cases mvpoly_poly_eq_lem_1986 : S.w d (a 1) = norm_le_lem (S.w d) a
    · exact le d 3 1 polynomial_rings_eq_lem_3516 mvpoly_poly_eq_lem_1986
    · exact (congrArg (S.w d) (by ring)).trans_le ((S.w d).map_add_le
        ((S.w d).map_add_le g (le d 3 0 polynomial_rings_eq_lem_3516 (prop_fld_2 d 1 mvpoly_poly_eq_lem_1986 0 (by decide)))) (le d 3 2 polynomial_rings_eq_lem_3516 polynomial_rings_eq_lem_4406))
  obtain ⟨x, hx, e1⟩ := reg _ fun d => (both d).1
  obtain ⟨y, hy, e2⟩ := reg _ fun d => (both d).2
  refine fin 3 x y hx hy (four (fun _ => ?_) (fun _ => by simpa using e1) (fun _ => by simpa using e2) fun _ => by simp)
  have core_arithmetic_le_lem_1694 : S.polynomial_rings_lt_lem_158 (algebraMap K F y) ≤ 1 := by simpa using (hN y 1).2 (by simpa using hy)
  refine (congrArg S.polynomial_rings_lt_lem_158 ?_).trans_lt (S.polynomial_rings_lt_lem_158.map_sub_lt (S.polynomial_rings_lt_lem_158.map_sub_lt (S.polynomial_rings_lt_lem_158.map_sub_lt e1 e2) ga) (combinatorics_graph_iff_lem_358 norm_ne_zero_lem_56 core_arithmetic_le_lem_1694))
  show θ 0 - θ 3 - algebraMap K F (x + y - 0) = _
  rw [sub_zero, map_add]; ring

end Arithmetic2.ArtinGaloisNs780
