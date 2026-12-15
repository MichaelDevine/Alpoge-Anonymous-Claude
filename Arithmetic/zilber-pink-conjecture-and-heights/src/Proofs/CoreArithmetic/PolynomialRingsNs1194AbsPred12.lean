import Proofs.PolynomialRings.PolynomialRingsNs1194AbelianHeightsEq

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs1194
open Matrix PureShimura PureShimura.PolynomialRingsNs280 PolynomialRingsNs120 Filter

theorem IsAbsPropPred12 {c t : ℕ} (B : ContainsSpecialLinear t) (l : c ≤ t) (k : ℕ) : (fun t => A 10 (t + c))^[k] t ≤ A (11 * k) t := by
  induction k with
  | zero => exact le_rfl
  | succ k h =>
    rw [Function.iterate_succ_apply']
    exact (mono_le_lem_88 10 (ArtinGaloisNs2270.ad B h (ArtinGaloisNs2270.IsIdealAbsExistsPred l))).trans_eq (ArtinGaloisNs2270.core_arithmetic_le_lem_2860.trans (congrArg (A · t) (by ring)))
theorem core_arithmetic_le_lem_4290 {c t : ℕ} (B : ContainsSpecialLinear t) (l : c ≤ t) : artinGaloisDef (IsCombinatoricsGraphLePred60 fun t => A 10 (t + c)) t ≤ ack 7 (ack 7 (A 1 t)) := by
  have h : IsCombinatoricsGraphLePred60 _ t ≤ _ := IsAbsPropPred12 B l 99
  unfold artinGaloisDef
  generalize IsCombinatoricsGraphLePred60 (fun t => A 10 (t + c)) t = y at h ⊢
  rw [IsCombinatoricsGraphLePred60, ← Function.iterate_mul]
  refine (IsAbsPropPred12 B l _).trans ((J.polynomial_rings_le_lem_856 6 _ _).trans (J.polynomial_rings_eq_lem_24 7 ?_))
  rw [← mul_assoc]
  exact (ArtinGaloisNs2270.ad B (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl) (ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide)) h)).trans ((J.polynomial_rings_le_lem_856 6 _ _).trans
    (J.polynomial_rings_eq_lem_24 7 (ArtinGaloisNs2270.ad (j := 0) B le_rfl (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide)))))

theorem core_arithmetic_eq_lem_8636 (lv : PureShimura.F.CanonicalHeights) (core_arithmetic_le_lem_6338 : PureShimura.F.MatrixLinearNs992) (F S) : IsPolynomialRingsEqPred1330 F S := fun submoduleDef_184 li ac g core_arithmetic_le_lem_4224 ge sum_eq_lem_2258 re D C M R sd c l => by
  obtain rfl : C = S.C D := c.2.trans (core_arithmetic_le_lem_4224 D).2.symm
  obtain ⟨K, ζ, z, b₀, matrix_linear_eq_lem_4104, i⟩ := sum_eq_lem_2258 D M R sd l
  have r := J.core_arithmetic_le_lem_8 g.toPolynomialRingsNs712
  have B : ContainsSpecialLinear (F R) := sd.1.trans (r R)
  have n1 : D.n ≤ F R := sd.2.1.1.trans (r R)
  have fa : ∀ {j} x, j ≤ 9 → A j x ≤ F x := fun x h => (ArtinGaloisNs2270.core_arithmetic_le_lem_5182 h).trans (g.le x)
  have matrix_linear_eq_zero_lem_944 : ∀ x, ack 7 x ≤ F x := fun x => le_trans (ack_le_ack (by decide) le_rfl) (g.linear_recurrence_eq_lem_96 x)
  obtain ⟨b, hb⟩ : ∃ b, b = A 3 (F R) := ⟨_, rfl⟩
  have mvpoly_poly_eq_lem_1986 : F R ≤ b := hb ▸ ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl
  have polynomial_rings_eq_lem_4406 : b ≤ F (F R) := hb ▸ fa _ (by decide)
  have polynomial_rings_eq_lem_3516 : F b ≤ IsCombinatoricsGraphLePred60 F R := (g.mono polynomial_rings_eq_lem_4406).trans (J.abs_le_of_mono_lem_12 g.toPolynomialRingsNs712 (a := 3) (by decide) R)
  have B' : ContainsSpecialLinear b := B.trans mvpoly_poly_eq_lem_1986
  have p0 : (0 : ℝ) < F R := Nat.cast_pos.2 (J.nat_deg_exists_lem_2 g.toPolynomialRingsNs712 R)
  have artin_galois_le_lem_2234 : ArtinGaloisNs818 D b := have e := (r R).trans mvpoly_poly_eq_lem_1986
    ⟨B', ⟨n1.trans mvpoly_poly_eq_lem_1986, fun i j k => (sd.2.1.2 i j k).trans (Nat.cast_le.2 e)⟩, fun j =>
      let ⟨P, u, v, w, x⟩ := sd.2.2 j; ⟨P, u, v.trans e, fun i => (w i).trans (Nat.cast_le.2 e), x⟩⟩
  obtain ⟨PP, p1, p2⟩ := inj_card_iff_lem D.n b
  refine ⟨J.nat_deg_exists_lem_2 (J.core_arithmetic_eq_lem_8354 g.toPolynomialRingsNs712) R, PP, 1 / b, p1.trans (((ArtinGaloisNs2270.tensorPower B' (ArtinGaloisNs2270.ad B' (ArtinGaloisNs2270.core_arithmetic_le_lem_90 (j := 0) B' (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B' (by decide)) le_rfl)
    (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B' (by decide))) (ArtinGaloisNs2270.core_arithmetic_le_lem_90 B' (ArtinGaloisNs2270.IsIdealAbsExistsPred (n1.trans mvpoly_poly_eq_lem_1986)) (ArtinGaloisNs2270.IsIdealAbsExistsPred (n1.trans mvpoly_poly_eq_lem_1986)))).trans (fa _ (by decide))).trans polynomial_rings_eq_lem_3516),
    fun y m => ?_, fun P m => ⟨fun U y N u v w => ?_, polynomial_rings_prop_lem_860 (submoduleDef_184 D M _ _ _ l.1 l.2.1 ((S.C D).base M l.1 l.2.1).1 1 ![ζ] _ b
      (li 1 _ _ B (le_trans (by decide) B) fun i => by rwa [Subsingleton.elim i 0]) (ge D R b sd mvpoly_poly_eq_lem_1986).1
      (ac D _ K M 1 _ _ b i (hb ▸ mono_le_lem_88 3 matrix_linear_eq_lem_4104)) P ((p2 P).1 m)) (polynomial_rings_le_lem_1792 ?_)⟩⟩
  · obtain ⟨γ, a, P, u, v⟩ := (re D R sd).1 y m
    obtain ⟨t, t1, t2, matrix_linear_le_lem_2088⟩ := ((re D R sd).2.2 M l.1 l.2.2).2 γ (MatrixLinearNs806.core_arithmetic_le_lem_6248 (one_dvd _) a)
    exact ⟨_, matrix_linear_le_lem_2088, _, (p2 _).2 (core_arithmetic_le_lem_308 (matrix_mem_lem_18 (artin_galois_lt_lem_930 t1) u) (hb ▸ ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (ArtinGaloisNs2270.IsIdealAbsExistsPred n1) (ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl) (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl)))),
      WittSubspaceNs26.core_arithmetic_eq_lem_24950 t⁻¹ γ y ▸ polynomial_rings_le_lem_556 (PureShimuraBounds.F.PolynomialRingsNs632.convex_measure_eq_lem_1212 (((lv D 1).1 _).1 (inv_mem t2)).1 v) (one_div_le_one_div_of_le p0 (Nat.cast_le.2 mvpoly_poly_eq_lem_1986))⟩
  · obtain ⟨q, k⟩ := ((core_arithmetic_le_lem_6338 D U y v).2.1 N).1 w
    exact ⟨q, fun i j => le_trans (by exact_mod_cast (re D b artin_galois_le_lem_2234).2.1 U y N q ⟨P, (p2 P).1 m, u⟩ v k i j)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 polynomial_rings_eq_lem_3516) (sq_nonneg _)), k.2⟩
  · exact (core_arithmetic_le_lem_4290 B' mvpoly_poly_eq_lem_1986).trans ((matrix_linear_eq_zero_lem_944 _).trans ((g.mono ((matrix_linear_eq_zero_lem_944 _).trans (g.mono ((fa _ (by decide)).trans (g.mono polynomial_rings_eq_lem_4406))))).trans
      (J.abs_le_of_mono_lem_12 g.toPolynomialRingsNs712 (a := 5) (by decide) R)))

theorem polynomial_rings_eq_lem_6120 : IsComplexAnalyticEqPred220 := fun submoduleDef_184 li ac ge i0 re artin_galois_le_lem_820 D C M M0 LinearRecurrenceNs110 => by
  obtain ⟨K, s, ζ, b₀, i⟩ := i0 D C M M0 LinearRecurrenceNs110
  obtain ⟨F, f⟩ := li s ζ
  obtain ⟨c, PP, c0, r⟩ := re D M M0
  obtain ⟨K', g⟩ := ge D
  have z : ∀ x : ℤ, ∀ᶠ b : ℕ in atTop, x ≤ b := fun x => tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  have y : ∀ x : ℝ, ∀ᶠ b : ℕ in atTop, x ≤ b := fun x => tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  obtain ⟨b, ⟨mvpoly_poly_eq_lem_1986, -⟩, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := (g.and ((eventually_ge_atTop (A 3 b₀)).and ((y (1 / c)).and
    (PP.eventually_all.2 fun P _ => show ∀ᶠ b in atTop, MatrixLinearNs1282 b P from
      eventually_all.2 fun i => eventually_all.2 fun j => (z _).and (z _))))).exists
  have p : (0 : ℝ) < b := (one_div_pos.2 c0).trans_le polynomial_rings_eq_lem_3516
  choose E e using fun P => artin_galois_le_lem_820 D P _ (one_div_pos.2 p)
  refine eventually_atTop.1 (((eventually_gt_atTop 0).and ((eventually_ge_atTop PP.card).and ((eventually_ge_atTop (artinGaloisDef (IsCombinatoricsGraphLePred60 F) b)).and
    (PP.eventually_all.2 fun P _ => y (E P))))).mono fun a ⟨a1, a2, a3, polynomial_rings_le_lem_1128⟩ => ⟨a1, PP, 1 / b, a2, fun x m => ?_, fun P m =>
      ⟨fun U x N u v w => (e P U x N u v w).imp fun q k => ⟨fun i j => (k.1 i j).trans
        (mul_le_mul_of_nonneg_right (polynomial_rings_le_lem_1128 P m) (sq_nonneg _)), k.2⟩,
      polynomial_rings_prop_lem_860 (submoduleDef_184 D M _ _ _ M0 LinearRecurrenceNs110 (C.base M M0 LinearRecurrenceNs110).1 s ζ F b f mvpoly_poly_eq_lem_1986 (ac D C K M s ζ _ b i polynomial_rings_eq_lem_4406) P (polynomial_rings_exists_lem_690 P m)) (polynomial_rings_le_lem_1792 a3)⟩⟩)
  obtain ⟨γ, u, P, v, w⟩ := r x m
  exact ⟨γ, u, P, v, polynomial_rings_le_lem_556 w ((one_div_le p c0).2 polynomial_rings_eq_lem_3516)⟩

end PureShimuraBounds.PolynomialRingsNs1194
