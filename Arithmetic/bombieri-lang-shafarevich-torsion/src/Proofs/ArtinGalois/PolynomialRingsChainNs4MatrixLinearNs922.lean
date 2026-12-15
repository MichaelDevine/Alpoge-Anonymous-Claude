import Proofs.MatrixLinear.KDefsAbsNeZero
import Proofs.PolynomialRings.CoreArithmeticNs2538MvpolyPolyMatrix
import Proofs.PolynomialRings.FHom
import Proofs.MatrixLinear.ArtinGaloisNs122ArtinGaloisEq
import Proofs.ArtinGalois.EIdealPrimeEq
import Proofs.PolynomialRings.ESumEq20
import Proofs.AbelianHeights.AbelianHeightsNs100AbelianHeightsLe
import Proofs.AbelianHeights.WExistsMvpolyPoly

noncomputable section

open MvPolynomial NumberField Module SmoothHypersurfaces SmoothHypersurfaces.EffectiveForm ProjectiveVarieties.E ProjectiveVarieties.E.ArtinGaloisNs122
open Filter hiding map

namespace ProjectiveVarieties.K.PolynomialRingsChainNs4

def MatrixLinearNs922 (D : ArtinGaloisNs2300) (k E : ℕ) : Prop := 0 < D.a ∧ True → D.CoreArithmeticNs1034 k → IsMatrixCoeffSumExistsPred2 (artinGaloisDef_934 D.y) (D.N - (D.n + 1)) D.e (idealMatrixDetDef D.G) →
  ∃ p ≤ k, ∃ τ : Fin p → ℂ, IsArtinGaloisExistsPred86 E k D.y τ ∧ ConvexMeasureNs1152 k (idealMatrixDetDef D.G) D.y τ

def IsDiscrFinrankAbsLtPred : Prop := IsAbelianHeightsLePred76 fun _ c _ N n d _ _ K _ _ F => True → ∀ M : ℕ, 0 < M →
  (MatrixLinearNs2764 M fun O => ArtinGaloisNs3078 (N - (n + 1)) d O F) → IdealFinrankCoeffStruct (c * finrank ℚ K) (IsMvpolyPolyCardExistsPred10 c (finrank ℚ K) (M * |(discr K : ℝ)|)) F

theorem complex_analytic_ne_zero_lem_6 (o : CoreArithmeticNs14) (e : PolynomialRingsStruct458) (subsetLogPrice : IsArtinGaloisSubsetPred) : IsArtinGaloisIffPred82 → E.IsDiscrFinrankCoeffExistsPred → IsFinrankLePred10 → IsLogHeightDiscrFinrankExistsPred8 → PolynomialRingsNs1106 MatrixLinearNs922 → IsDiscrFinrankAbsLtPred := by
  rintro gi ⟨c1, h1, H1⟩ ⟨cm, hm, MatrixLinearNs2814⟩ ⟨E, pE, matrix_linear_eq_lem_12938, h3, MatrixLinearNs1458⟩ fd
  obtain ⟨c2, h2, H2⟩ := fd (fun _ k => E k) (pE.to_comp.comp Computable.snd).to₂
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((e.val_fld_2690 _ _).2 a b).1
  have mu : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ * g σ := fun a b => ((e.val_fld_2690 _ _).2 a b).2.1
  have i0 : Computable fun σ : ℕ => σ := Computable.id
  have cs : ∀ n : ℕ, Computable fun _ : ℕ => n := fun n => Computable.const n
  have matrix_linear_eq_lem_2250 : Computable fun σ => σ + c2 (σ + c1 σ + c1 σ) := ad i0 (h2.comp (ad (ad i0 h1) h1))
  have coreArithmeticDef_1054 : Computable fun u => cm u * (1 + 1) + ((matrix_linear_eq_lem_12938 u + 1) * (1 + 1) + (u.factorial + 0 + 1) + 1) + 1 :=
    ad (ad (mu hm (cs _)) (ad (ad (mu (ad h3 (cs 1)) (cs _)) (ad (ad ((e.val_fld_2690 _ _).2 i0 i0).2.2.2 (cs 0)) (cs 1))) (cs 1))) (cs 1)
  refine ⟨_, coreArithmeticDef_1054.comp matrix_linear_eq_lem_2250, fun σ s N n d a b K _ _ F sz a0 g matrix_linear_eq_lem_4104 M M0 tac_step_4 => ?_⟩
  obtain ⟨H, H0, hH⟩ := ArtinGaloisNs122.matrix_linear_mem_of_mvpoly_poly_lem_134 o.val_fld_6696 F
  obtain ⟨e', le, y, gc, hy⟩ := H1 σ s N n d a b K F sz a0 g M H M0 H0 hH tac_step_4
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  obtain ⟨G, h_le_hyp_10430, derivSumDef_2, ap, gc'⟩ := matrix_linear_eq_lem_14106 o subsetLogPrice gi g φ y gc
  obtain ⟨k, polynomial_rings_eq_lem_418, P⟩ := H2 (σ + c1 σ + c1 σ) ⟨s, N, n, d, a, b, e', c1 σ, G, φ ∘ y, 0⟩ ⟨by dsimp only; omega, fun j => (derivSumDef_2 j).trans (by omega)⟩
  obtain ⟨p, core_arithmetic_ne_zero_lem_632, τ', linear_recurrence_eq_zero_of_submodule_matrix_lem_4, mv⟩ := P ⟨a0, matrix_linear_eq_lem_4104⟩ (fun k _ => ap k) gc'
  obtain ⟨τ, rfl, h_step_hyp_60024⟩ := ((e.transfer _ K ℂ φ (E k) k p y).2 τ').1 linear_recurrence_eq_zero_of_submodule_matrix_lem_4
  obtain ⟨u, hu⟩ : ∃ u, u = σ + c2 (σ + c1 σ + c1 σ) := ⟨_, rfl⟩
  have ht := MatrixLinearNs1458 u k p _ _ K y τ (by omega) core_arithmetic_ne_zero_lem_632 (Nat.mul_pos M0 d.factorial_pos) h_step_hyp_60024 fun O h i => (hy i).2 O h
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  have D1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have PolynomialRingsNs1846 : (1 : ℝ) ≤ M * |(discr K : ℝ)| := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 M0) D1
  simp only [← hu]
  exact artin_galois_eq_lem_2814 (Nat.mul_le_mul_right _ (by omega)) ((e.val_fld_5762 (cm u) _ _ _ 1 _ 1 r1 PolynomialRingsNs1846).2.2.2.2.2.2.1 (one_mul _).ge).1
    (MatrixLinearNs2814 u s N n d a b K F (by omega) a0 g k _ p φ y τ _ (by omega) (by omega) (PolynomialRingsNs1846.trans (e.val_fld_5762 _ 0 _ 0 0 _ 1 r1 PolynomialRingsNs1846).1) (h_le_hyp_10430 ▸ mv) fun i =>
      log_exp_le_lem_176 ((Real.exp_le_exp.2 (ht i)).trans (ArtinGaloisNs122.up e.val_fld_5762 (matrix_linear_eq_lem_12938 u) r1 M0 D1 (u := u) (by omega))) (o.val_fld_6696 K _).1)


theorem computable_eq_lem_998 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsAbelianHeightsLtPred30 → IsDiscrFinrankAbsLtPred → IsDiscrFinrankCoeffExistsPred6 → E.IsDiscrFinrankCoeffExistsPred2 fun _ _ _ => True := by
  rintro - e ⟨c₁, k₁, h₁⟩ ⟨c₂, k₂, h₂⟩ ⟨c₃, k₃, h₃⟩
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((e.val_fld_2690 _ _).2 a b).1
  have mu : ∀ {f : ℕ → ℕ}, Computable f → Computable fun σ => f σ * (1 + 1) := fun a => ((e.val_fld_2690 _ _).2 a (.const _)).2.1
  have ke := ad (ad (mu k₂) (ad (ad k₁ k₁) (.const 1))) (.const 1)
  refine ⟨_, ad (ad (mu (k₃.comp (ad .id k₂))) (ad (ad ke ke) (.const 1))) (.const 1), fun σ s N n d a b K _ _ F l a0 g matrix_linear_eq_lem_4104 M M0 o => ?_⟩
  obtain ⟨p, f⟩ := h₁ σ s N n d a b K F l a0 g
  have r : 1 ≤ finrank ℚ K := finrank_pos
  have D : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have X : (1 : ℝ) ≤ M * |(discr K : ℝ)| := one_le_mul_of_one_le_of_one_le (by exact_mod_cast M0) D
  have X' : (1 : ℝ) ≤ (M * c₁ σ : ℕ) * |(discr K : ℝ)| := one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.mul_pos M0 p) D
  have st : ∀ (c c' : ℕ) (H : ℝ), 1 ≤ H → H ≤ IsMvpolyPolyCardExistsPred10 c' (finrank ℚ K) (M * |(discr K : ℝ)|) →
      IsMvpolyPolyCardExistsPred10 c (finrank ℚ K) (M * |(discr K : ℝ)| * H) ≤ IsMvpolyPolyCardExistsPred10 (c * (1 + 1) + (c' + c' + 1) + 1) (finrank ℚ K) (M * |(discr K : ℝ)|) := fun c c' H H1 h => by
    have t := (e.val_fld_5762 c' c' _ 0 0 _ 0 r X).1
    exact ((e.val_fld_5762 c c _ _ 0 _ _ r (one_le_mul_of_one_le_of_one_le X H1)).2.2.1 le_rfl le_rfl ((mul_le_mul t h (by linarith) (by linarith)).trans
      (e.val_fld_5762 c' c' _ 0 0 _ 0 r X).2.2.2.1)).trans ((e.val_fld_5762 c _ _ _ 1 _ 0 r X).2.2.2.2.2.2.1 (one_mul _).ge).1
  obtain ⟨L, i₁, i₂, i₃, u, hL, hu⟩ := h₂ σ s N n d a b K F l a0 g matrix_linear_eq_lem_4104 (M * c₁ σ) (Nat.mul_pos M0 p) fun O v => by
    rw [Nat.cast_mul, map_mul] at v
    have m := (O.valuation_le_one_iff _).2 (natCast_mem O M)
    have m' := (O.valuation_le_one_iff _).2 (natCast_mem O (c₁ σ))
    exact f O (m'.antisymm (v.ge.trans (mul_le_of_le_one_left' m))) (o O (m.antisymm (v.ge.trans (mul_le_of_le_one_right' m'))))
  have H1 := X'.trans (e.val_fld_5762 (c₂ σ) 0 _ 0 0 _ 0 r X').1
  obtain ⟨w, hw⟩ := h₃ (σ + c₂ σ) s N n d a b K F (l.trans (Nat.le_add_right _ _)) a0 g M _ M0 H1 o
    ⟨L, i₁, i₂, i₃, u, hL.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)), hu⟩
  refine ⟨w, fun α => ⟨(hw α).1, fun ι => ((hw α).2 ι).trans (st _ _ _ H1 ?_)⟩⟩
  rw [Nat.cast_mul, mul_right_comm]
  exact st _ _ _ (by exact_mod_cast p) (e.val_fld_5762 0 0 _ 0 _ _ 0 r X).2.1

open PolynomialRingsNs1080.PolynomialRingsNs918 SmoothHypersurfaces.EffectiveForm.PolynomialRingsNs2192 in
theorem polynomial_rings_eq_lem_4466 (f : PolynomialRingsStruct382) (ge : IsPolynomialRingsEqPred1428) (go : IsPolynomialRingsEqPred1704) (mvpolyPolyDef_182 : IsPolynomialRingsEqPred998) : IsPolynomialRingsEqPred178 MatrixLinearNs922 :=
  PolynomialRingsNs850.sum_eq_lem_20 f.toArtinGaloisNs206 ge go mvpolyPolyDef_182 (fun _ => True) (fun _ _ h => polynomial_rings_eq_lem_78 (norm_le_lem_1184 f.toArtinGaloisNs206 h h) fun _ => by simp)
    (fun _ _ E k y τ => IsArtinGaloisExistsPred86 E k y τ) fun Γ _ E b p y τ hT => f.val_fld_4170 Γ _ (artinGaloisDef_1050 f.toArtinGaloisNs206 hT) E b p y τ

theorem all (o : CoreArithmeticNs14) (e : PolynomialRingsStruct458) (gi : IsArtinGaloisIffPred82) (subsetLogPrice : IsArtinGaloisSubsetPred) (fg : IsPolynomialRingsLtPred40) (fib : IsMatrixLinearExistsPred146) (matrix_linear_eq_zero_of_norm_lem_2 : ValAbsStruct4) :
    E.CompleteVarieties MatrixLinearNs922 := by
  intro D
  rcases D.b.eq_zero_or_pos with matrix_linear_eq_lem_4104 | matrix_linear_eq_lem_4104
  · exact (artin_galois_eq_lem_2398 o e gi subsetLogPrice fg D).imp fun _ h E a => h E ⟨a.1, matrix_linear_eq_lem_4104⟩
  by_cases h : ∀ e, ConvexMeasureNs14 D.n D.d D.a D.b e D.G
  swap
  · obtain ⟨k, hk⟩ := not_forall.1 h
    exact ⟨k, fun _ _ g => (hk (g k le_rfl)).elim⟩
  by_cases c : (0 < D.a ∧ True) ∧ IsMatrixCoeffSumExistsPred2 (artinGaloisDef_934 D.y) (D.N - (D.n + 1)) D.e (idealMatrixDetDef D.G)
  swap
  · exact ⟨0, fun _ a _ b => (c ⟨a, b⟩).elim⟩
  obtain ⟨K, _, _, _, z, F, mvpolyPolyMvpolyDef_202, top, IsArtinGaloisLtPred82, polynomial_rings_eq_lem_2166, mod⟩ := ArtinGaloisNs934.ideal_prime_eq_zero_lem o gi subsetLogPrice D h c.2
  obtain ⟨p, m', τ, π, g, polynomial_rings_eq_lem_3548, h_eq_hyp_8246, ga, scheme_eq_lem_284⟩ := fib _ _ _ _ _ _ K F {Set.range z} c.1.1 matrix_linear_eq_lem_4104 polynomial_rings_eq_lem_2166 (Set.finite_singleton _)
    fun T q O _ l => mod O (Set.mem_singleton_iff.1 q ▸ l)
  obtain ⟨m, f, linear_recurrence_eq_lem_96, fr⟩ := matrix_linear_eq_zero_of_norm_lem_2 K p m' _ τ π (IntermediateField.fg_def.2 ⟨_, Set.finite_range z, top⟩)
    (Set.finite_singleton _) (fun T q => by rw [q]; exact ⟨Set.finite_range z, top⟩) polynomial_rings_eq_lem_3548 h_eq_hyp_8246 scheme_eq_lem_284
  obtain ⟨k, l, u, v⟩ := ((eventually_ge_atTop p).and ((fg.2.2.2 _ K p m z τ f top polynomial_rings_eq_lem_3548 linear_recurrence_eq_lem_96 fun O q => by
    simpa only [Set.mem_singleton_iff, exists_eq_left, Set.range_subset_iff, SetLike.mem_coe] using fr O q).and
      (ArtinGaloisNs934.core_arithmetic_exists_lem_1016 o e.sized top ga))).exists
  refine ⟨k, fun E _ _ _ => ⟨p, l, algebraMap K ℂ ∘ τ, ?_⟩⟩
  rw [mvpolyPolyMvpolyDef_202, IsArtinGaloisLtPred82]
  exact ⟨((e.transfer _ K ℂ _ E k p z).2 _).2 ⟨τ, rfl, u E⟩, v⟩

theorem core_arithmetic_eq_lem_2052 (k : IsComputableEqPred14) (cm : IsComputableMonoExistsPred) (cn : E.IsLogHeightIdealFinrankIffPred) (up : W.IsIdealLePred) (la : W.CoreArithmeticNs134) (sum_le_lem_288 : F.PolynomialRingsNs1922)
    (sz : E.IsPrimeSpectrumLogHeightIdealIffPred fun _ _ _ => True) : CoreArithmeticNs2538.PolynomialRingsNs100 := by
  obtain ⟨c, hc, h⟩ := AbelianHeightsNs100.computable_exists_lem_38 cn sz
  obtain ⟨U, hU, h'⟩ := W.AbelianHeightsNs302.computable_exists_lem_38 up
  obtain ⟨g, x, m, l⟩ := cm (fun σ => c σ + (2 * σ * σ + 4)) ((k _ _).2 hc ((k _ _).2 ((k _ _).2
    ((k _ _).2 (Computable.const 2) Computable.id).2.1 Computable.id).2.1 (Computable.const 4)).1).1
  exact ⟨fun σ => g (σ + U σ) + U σ, ((k _ _).2 (x.comp ((k _ _).2 Computable.id hU).1) hU).1, fun a b a0 =>
    F.polynomial_rings_prop_lem_1880 la sum_le_lem_288 (h' a b _ _ (h a b (fun N d _ => N + d + a + b) _ a0 fun N d r => ⟨le_rfl, trivial, le_rfl⟩)
      fun N d r r1 => ⟨N + d + a + b, by omega, le_add_self.trans (Nat.lt_pow_self (by omega)).le,
        Nat.pow_le_pow_right (by omega) (((l _).trans (m (by omega))).trans le_self_add)⟩)⟩

theorem abelian_heights_eq_lem_2838 (o : CoreArithmeticNs14) (e : PolynomialRingsStruct458) (f : PolynomialRingsStruct382) (q : E.PolynomialRingsStruct118) (h_eq_hyp_8816 : Irred) (h_step_hyp_2060 : ProjectiveVarieties.IsMatrixExistsPred6) (h_step_hyp_37006 : IsSubmoduleIffPred12)
    (fg : IsPolynomialRingsLtPred40) (fib : IsMatrixLinearExistsPred146) (matrix_linear_eq_zero_of_norm_lem_2 : ValAbsStruct4) (ch : IsLogHeightDiscrFinrankExistsPred8) (up : W.IsIdealLePred) (la : W.CoreArithmeticNs134) (sum_le_lem_288 : F.PolynomialRingsNs1922) :
    CoreArithmeticNs2538.PolynomialRingsNs100 :=
  have h_step_hyp_13464 := q.val_fld_3912 o e
  have h_eq_hyp_8622 := q.val_fld_1852 o e
  have h_eq_hyp_6154 := q.conductor o e h_step_hyp_13464 h_eq_hyp_8622
  have h_eq_hyp_8428 := q.level o e h_eq_hyp_6154
  have h_eq_hyp_7460 := q.polynomial_rings_iff_of_mvpoly_poly_lem_10 o e
  have h_eq_hyp_7776 := q.val_fld_1028 o e
  have h_eq_hyp_9268 := q.val_fld_4548 o e
  have h_eq_hyp_8368 := q.val_fld_6398 o e h_eq_hyp_8816 h_eq_hyp_8428 h_eq_hyp_7460 h_eq_hyp_7776 h_eq_hyp_9268
  have h_eq_hyp_1206 := q.val_fld_5150 o e h_step_hyp_13464
  have h_eq_hyp_2420 := q.val_fld_5618 o e
  have h_eq_hyp_60 := q.val_fld_4478 o e
  have h_eq_hyp_4710 := q.val_fld_4344 o e
  have h_eq_hyp_560 := q.val_fld_2000 f
  have h_eq_hyp_7778 := q.val_fld_536 f
  have h_eq_hyp_7890 := q.val_fld_5294 f h_eq_hyp_7778
  have h_eq_hyp_6400 := q.val_fld_452 f h_eq_hyp_560 h_eq_hyp_7778
  have h_eq_hyp_2332 := q.val_fld_1594 f h_eq_hyp_560 h_eq_hyp_7778
  have h_eq_hyp_3032 := q.val_fld_1924 f h_eq_hyp_560 h_eq_hyp_7778 h_eq_hyp_7890 h_eq_hyp_6400 h_eq_hyp_2332
  have h_eq_hyp_2164 := q.val_fld_2998 f h_eq_hyp_560 h_eq_hyp_7778 h_eq_hyp_7890
  have h_eq_hyp_3532 := q.val_fld_3034 f h_eq_hyp_560 h_eq_hyp_7778
  have h_eq_hyp_7990 := q.val_fld_4988 f h_eq_hyp_560 h_eq_hyp_7778 h_eq_hyp_7890
  have h_eq_hyp_8160 := q.search f
  have h_eq_hyp_9828 := q.val_fld_1992 f h_eq_hyp_560 h_eq_hyp_7778 h_eq_hyp_7890
  have h_eq_hyp_3052 := q.val_fld_3028 f h_eq_hyp_560 h_eq_hyp_7778 h_eq_hyp_3032 h_eq_hyp_3532
  have h_eq_hyp_3836 := q.val_fld_394 o e
  have h_eq_hyp_4804 := q.val_fld_1452 o e h_eq_hyp_8368 h_eq_hyp_4710
  have h_eq_hyp_5760 := h_eq_hyp_8160 _ h_eq_hyp_9828 h_eq_hyp_3836
  have h_eq_hyp_8276 := h_eq_hyp_8160 _ h_eq_hyp_3052 h_eq_hyp_4804
  have h_eq_hyp_2698 := q.val_fld_1016 o e
  have h_eq_hyp_660 := q.val_fld_1962 o e h_eq_hyp_2698
  have h_eq_hyp_3728 := q.measurableDef_6 o e
  have h_eq_hyp_6062 := q.val_fld_1394 o e h_eq_hyp_1206 h_eq_hyp_660 h_eq_hyp_3728
  have h_eq_hyp_2678 := q.val_fld_4490 o e
  have h_eq_hyp_7550 := q.val_fld_3510 o e h_step_hyp_2060
  have h_eq_hyp_4434 := q.val_fld_6458 o e h_step_hyp_37006 h_eq_hyp_7550
  have h_eq_hyp_1592 := q.val_fld_4534 o e h_eq_hyp_5760
  have h_eq_hyp_6566 := q.val_fld_4486 o e h_eq_hyp_8368 h_eq_hyp_8276
  have h_eq_hyp_6876 := q.val_fld_842 o e h_eq_hyp_60 h_eq_hyp_6566
  have h_eq_hyp_3678 := q.val_fld_282 o e
  have h_eq_hyp_2016 := q.val_fld_3936 o e h_eq_hyp_1592 h_eq_hyp_6876 h_eq_hyp_3678
  have h_eq_hyp_6778 := q.val_fld_776 o e
  have h_eq_hyp_3414 := q.mono_fld_12 o e h_eq_hyp_6778
  have h_eq_hyp_6078 := q.val_fld_1326 o e
  core_arithmetic_eq_lem_2052 e.val_fld_2690 (q.val_fld_3220 o e) h_eq_hyp_6078 up la sum_le_lem_288 (h_eq_hyp_3414 _ (fun _ _ => monotone_const) (computable_eq_lem_998 o e h_eq_hyp_4434
    (complex_analytic_ne_zero_lem_6 o e h_eq_hyp_2420 h_eq_hyp_8368 h_eq_hyp_6062 h_eq_hyp_2678 ch (h_eq_hyp_8160 _ (polynomial_rings_eq_lem_4466 f h_eq_hyp_3032 h_eq_hyp_2164 h_eq_hyp_7990)
      (all o e h_eq_hyp_8368 h_eq_hyp_2420 fg fib matrix_linear_eq_zero_of_norm_lem_2))) h_eq_hyp_2016))

end ProjectiveVarieties.K.PolynomialRingsChainNs4
