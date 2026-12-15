import Proofs.PolynomialRings.MatrixLinearNs192MatrixLinear486
import Proofs.AbelianHeights.ANcardLe102
import Proofs.ArtinGalois.PolynomialRingsNs58AbsLe336
import Proofs.PolynomialRings.PolynomialRingsNs1114PolynomialRingsMem

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs192
open MatrixLinearNs2372 MvPolynomial Finset ArtinGaloisNs298 CoreArithmeticNs1418 CoreArithmeticNs1418.U.ArtinGaloisNs3128

theorem core_arithmetic_eq_lem_10620 {A κ : Type} {θ : A → κ → ℂ} {w ω : ℕ} {W : Set A} (h : IsMvpolyPolyExistsPred176 θ w ω W) : ArtinGaloisNs3186 θ w ω W := fun c =>
  let ⟨_, P, p1, p2, ⟨⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩, core_arithmetic_ne_zero_lem_70⟩, matrix_linear_le_lem_512⟩ := h c; ⟨P, p2, ⟨⟨k, linear_recurrence_eq_lem_486.trans (Nat.cast_le.1 p1), linear_recurrence_eq_lem_500⟩, core_arithmetic_ne_zero_lem_70⟩, matrix_linear_le_lem_512⟩

theorem top (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (l : coreArithmeticDef_1042) (g r M : ℕ) (lm : MatrixLinearNs2280 g M) : LinearRecurrenceNs128 M (absDef_574 g r) := by
  obtain ⟨τ, hτ⟩ := (l1 g).2.2.2
  obtain ⟨𝔭, -, h⟩ := (l.val_fld_3830 g r).2.1
  obtain ⟨a, b, -⟩ := h _ ((l.val_fld_1226 g r).2.1 τ hτ 0 0 Matrix.isSymm_zero).1
  have s := (lm.polynomial_rings_eq_lem_4332 r 𝔭 _ a).1
  rw [b] at s
  obtain ⟨T, -, e⟩ := s.1
  exact (Set.Subset.antisymm (fun _ m => (e.le m).1) fun p m => ⟨1, one_mem _, p, m, (PolynomialRingsNs1114.polynomial_rings_mem_lem_82 sqrtNormIntegralDef p).symm⟩ :
    abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (absDef_574 g r) = absDef_574 g r) ▸ s

theorem artin_galois_eq_lem_7748 (fx : SchemesCurvesNs450) (l1 : coefficientNorm) (l : coreArithmeticDef_1042) (finrankDef_12 : OptimalSubvarieties.ArtinGaloisStruct8) : ArtinGaloisNs3128 := by
  rintro g r M b f lv hb hn hd f1 linear_recurrence_eq_lem_96 core_arithmetic_ne_zero_lem_632 δ V ⟨𝒢, g1, hV⟩
  obtain ⟨⟨𝒯, hM⟩, -⟩ := finrankDef_12 g r M _ _ lv.good
  have hE := A.card_prop_lem_70 fx hM (top l1 fx.val_fld_4024 l g r M lv) (Nat.add_le_add_right hn 2) (A.ArtinGaloisNs3186.mono hd (Nat.le_add_right b 2))
  have mvpoly_poly_eq_lem_1986 : (b + 2) ^ A.IsCoreArithmeticLePred110 (Fintype.card (tensorLiouvilleDef_74 g r M)) + 1 ≤ E 1 b := matrix_linear_prop_of_surj_lem_4 hb (Le.add (Le.pow (Le.add (.coreArithmeticDef_56 le_rfl) .abelian_heights_le_lem_14)
    (Le.mul (Le.pow .abelian_heights_le_lem_14 (Le.mul (Le.add (.coreArithmeticDef_56 hn) .abelian_heights_le_lem_14) (Le.add (.coreArithmeticDef_56 hn) .abelian_heights_le_lem_14))) (Le.pow (Le.add (.coreArithmeticDef_56 hn) .abelian_heights_le_lem_14) .abelian_heights_le_lem_14))) .abelian_heights_le_lem_14)
  generalize (b + 2) ^ A.IsCoreArithmeticLePred110 (Fintype.card (tensorLiouvilleDef_74 g r M)) = b₀ at hE mvpoly_poly_eq_lem_1986
  have e := Fintype.equivFin (tensorLiouvilleDef_74 g r M)
  generalize Fintype.card (tensorLiouvilleDef_74 g r M) = n at e hn
  have h_log_le_hyp_674 : Monotone fun e => f (E 1 e) := fun _ _ h => f1 (matrix_linear_le_lem_1746 1 h)
  have f2 : ∀ x, x ≤ f (E 1 x) := fun x => (core_arithmetic_le_lem_4468 1 x).trans (linear_recurrence_eq_lem_96 _)
  have polynomial_rings_eq_lem_4406 := core_arithmetic_le_lem_4468 1 b
  have u := abelian_heights_le_lem_14 hb hn h_log_le_hyp_674 f2 (polynomial_rings_eq_lem_4406.trans (Nat.le_add_left _ δ))
  have matrix_linear_eq_lem_4104 : 65536 ≤ b := hb
  have sY : ∀ W, OptimalWithin M V W → W ⊆ absDef_574 g r := fun W h τ t => (hV.le (h.2.1 t)).1
  choose! q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 using fun W (h : OptimalWithin M V W) => cone_2 fx hM e h.1
  have one : ∀ {d p} G, G ∉ p → G.totalDegree ≤ f (E 1 d) → 1 ≤ d → (∀ W, OptimalWithin M V W → p < q W → G ∈ q W) →
      ∃ Fs : Finset (MvPolynomial (Fin n) ℂ), Fs.card ≤ f (E 1 d) ∧ (∀ F ∈ Fs, ArtinGaloisNs1714.ArtinGaloisNs2186 ((⊤ : IntermediateField ℚ ℂ) : Set ℂ) (f (E 1 d))
        Finset.univ F ∧ F ∉ p) ∧ ∀ r ∈ q '' {W | OptimalWithin M V W}, p < r → ∃ F ∈ Fs, F ∈ r := fun {d p} G a1 a2 a3 polynomial_rings_le_lem_1128 =>
    ⟨{G}, (card_singleton G).trans_le (a3.trans (f2 d)), fun F hF => by
      rw [mem_singleton.1 hF]
      exact ⟨⟨fun h => a1 (h ▸ p.zero_mem), a2, subset_univ _, fun _ => IntermediateField.mem_top⟩, a1⟩,
      Set.forall_mem_image.2 fun W h l => ⟨G, mem_singleton_self G, polynomial_rings_le_lem_1128 W h l⟩⟩
  obtain ⟨t1, t2, matrix_linear_le_lem_2088⟩ := ArtinGaloisNs1714.polynomial_rings_eq_lem_3236 (ArtinGaloisNs1714.mvpoly_poly_coeff_exists_lem_8 ArtinGaloisNs1714.ArtinGaloisNs688 ArtinGaloisNs1714.SchemesCurvesNs494) n (δ + E 1 b) ⊤ (fun e => f (E 1 e))
    (q '' {W | OptimalWithin M V W}) (by omega) (by omega) h_log_le_hyp_674 f2 (Set.forall_mem_image.2 witt_subspace_eq_lem_336) fun d p hd hp hR => by
      by_cases ex : ∃ W, OptimalWithin M V W ∧ p < q W
      swap
      · exact ⟨∅, Nat.zero_le _, fun _ h => absurd h (notMem_empty _),
          Set.forall_mem_image.2 fun W h l => absurd ⟨W, h, l⟩ ex⟩
      obtain ⟨W₀, abelianHeightsDef_260, complexAnalyticDef_38⟩ := ex
      obtain ⟨τ, hτ⟩ := abelianHeightsDef_260.1.2.1
      obtain ⟨G, a1, a2, a3⟩ | ⟨V', v1, v2, v3⟩ := coreArithmeticDef_22 fx hM hE (mvpoly_poly_eq_lem_1986.trans ((Nat.le_add_left _ _).trans hd)) e hp hR hτ (sY _ abelianHeightsDef_260 hτ) complexAnalyticDef_38.le
        (matrix_linear_ne_zero_lem_334 _ abelianHeightsDef_260)
      · exact one G a1 (a2.trans (f2 d)) (by omega) fun W h l => a3 _ W (sY W h) (core_arithmetic_exists_lem_182 W h) (matrix_linear_ne_zero_lem_334 W h) l.le
      by_cases c : ∀ P ∈ 𝒢, rename e P ∈ p
      · obtain ⟨Θ, ⟨⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩, -⟩, ⟨σ, s1, s2⟩, witt_subspace_eq_lem_2272⟩ := core_arithmetic_ne_zero_lem_632 _ V' v1 (A.ArtinGaloisNs3186.mono (core_arithmetic_eq_lem_10620 v3) (core_arithmetic_le_lem_4468 1 d))
        refine one (rename e Θ) (fun h => s2 ((v2 Θ k linear_recurrence_eq_lem_500).1 h σ s1)) ((totalDegree_rename_le _ _).trans
          (linear_recurrence_eq_lem_500.totalDegree_le.trans linear_recurrence_eq_lem_486)) (by omega) fun W h l => (matrix_linear_ne_zero_lem_334 W h Θ k linear_recurrence_eq_lem_500).2 ?_
        have c1 : W ⊆ V' := artin_galois_subset_of_mvpoly_poly_lem v1.1 h.1.1 fun Q k a b => (matrix_linear_ne_zero_lem_334 W h Q k a).1 (l.le ((v2 Q k a).2 b))
        refine witt_subspace_eq_lem_2272 W h.1 c1 (h.2.2 V' v1 (c1.ssubset_of_ne fun z => l.not_ge (core_arithmetic_le_lem_5160 (core_arithmetic_exists_lem_182 W h) (matrix_linear_ne_zero_lem_334 W h) (z ▸ v2)))
          fun σ s => hV.ge ⟨by obtain ⟨T, -, rfl⟩ := v1.1; exact s.1, fun P a => ?_⟩)
        obtain ⟨⟨k, -, linear_recurrence_eq_lem_500⟩, -⟩ := g1 P a
        exact (v2 P k linear_recurrence_eq_lem_500).1 (c P a) σ s
      · obtain ⟨P, c⟩ := not_forall.1 c
        obtain ⟨a, c⟩ := Classical.not_imp.1 c
        obtain ⟨⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩, -⟩ := g1 P a
        exact one _ c ((totalDegree_rename_le _ _).trans (linear_recurrence_eq_lem_500.totalDegree_le.trans (le_trans (by omega) (f2 d))))
          (by omega) fun W h _ => (matrix_linear_ne_zero_lem_334 W h P k linear_recurrence_eq_lem_500).2 fun σ s => (hV.le (h.2.1 s)).2 P a
  have eq : ∀ {W W' r}, LinearRecurrenceNs128 M W → LinearRecurrenceNs128 M W' → ConvexMeasureNs74 (co M) e r W → ConvexMeasureNs74 (co M) e r W' → W = W' := fun a b c d =>
    (artin_galois_subset_of_mvpoly_poly_lem b.1 a.1 fun Q k h z => (c Q k h).1 ((d Q k h).2 z)).antisymm
      (artin_galois_subset_of_mvpoly_poly_lem a.1 b.1 fun Q k h z => (d Q k h).1 ((c Q k h).2 z))
  have inj : Set.InjOn q {W | OptimalWithin M V W} := fun W h W' h' z => eq h.1 h'.1 (matrix_linear_ne_zero_lem_334 W h) (z ▸ matrix_linear_ne_zero_lem_334 W' h')
  have core_arithmetic_eq_lem_20322 : δ + E 1 b ≤ (fun e => E 1 (f (E 1 e)))^[b + 2] (δ + E 1 b) :=
    Function.monotone_iterate_of_id_le (f := fun e => E 1 (f (E 1 e)))
    (fun e => (f2 e).trans (core_arithmetic_le_lem_4468 1 _)) (Nat.zero_le (b + 2)) (δ + E 1 b)
  generalize (fun e => E 1 (f (E 1 e)))^[b + 2] (δ + E 1 b) = ω at u core_arithmetic_eq_lem_20322 ⊢
  refine ⟨t1.of_finite_image inj, (inj.ncard_image.ge.trans t2).trans u, fun W h => ?_⟩
  obtain ⟨τ, hτ⟩ := h.1.2.1
  obtain ⟨G, a1, -, a3⟩ | ⟨V', v1, v2, v3⟩ := coreArithmeticDef_22 fx hM hE (mvpoly_poly_eq_lem_1986.trans ((Nat.le_add_left _ _).trans core_arithmetic_eq_lem_20322)) e (witt_subspace_eq_lem_336 W h) (ArtinGaloisNs1714.R.artin_galois_prop_of_mvpoly_poly_lem_350
    ((Nat.le_self_pow (by positivity) _).trans u) (matrix_linear_le_lem_2088 _ ⟨W, h, rfl⟩)) hτ (sY W h hτ) le_rfl (matrix_linear_ne_zero_lem_334 W h)
  · exact absurd (a3 _ W (sY W h) (core_arithmetic_exists_lem_182 W h) (matrix_linear_ne_zero_lem_334 W h) le_rfl) a1
  · obtain rfl := eq h.1 v1 (matrix_linear_ne_zero_lem_334 W h) v2
    exact core_arithmetic_eq_lem_10620 v3

theorem polynomial_rings_eq_lem_952 {A κ κ' : Type} {θ : A → κ → ℂ} {θ' : A → κ' → ℂ} (e : κ' ≃ κ) (h : ∀ p i, θ' p i = θ p (e i)) (K : Set ℂ) :
    F.IsMvpolyPolyCoeffExistsPred32 θ' K = F.IsMvpolyPolyCoeffExistsPred32 θ K := by
  have k : ∀ {κ κ' : Type} {θ : A → κ → ℂ} {θ' : A → κ' → ℂ} (e : κ' ≃ κ), (∀ p i, θ' p i = θ p (e i)) →
      F.IsMvpolyPolyCoeffExistsPred32 θ' K ⊆ F.IsMvpolyPolyCoeffExistsPred32 θ K := by
    rintro κ κ' θ θ' e h _ ⟨k, P, a, b, rfl⟩
    refine ⟨k, rename e P, a.rename_isHomogeneous, fun m => ?_, _root_.funext fun p => by
      rw [eval_rename]; exact congrArg (eval · P) (_root_.funext (h p))⟩
    obtain ⟨m, rfl⟩ := Finsupp.mapDomain_surjective e.surjective m
    rw [coeff_rename_mapDomain _ e.injective]; exact b m
  exact (k e h).antisymm (k e.symm fun p i => by rw [h, e.apply_symm_apply])
theorem artin_galois_prop_lem_2794 {A κ κ' : Type} {θ : A → κ → ℂ} {θ' : A → κ' → ℂ} (e : κ' ≃ κ) (h : ∀ p i, θ' p i = θ p (e i)) {w ω : ℕ}
    {W : Set A} (d : ArtinGaloisNs3186 θ' w ω W) : ArtinGaloisNs3186 θ w ω W := fun c =>
  let ⟨P, a, b, z⟩ := d (e.symm ∘ c)
  ⟨P, a, b, fun p m => (congrArg (eval · P) (_root_.funext fun i => by simp [h])).trans (z p m)⟩
theorem artin_galois_exists_lem_476 (l : coreArithmeticDef_1042) (b : IsFinrankExistsPred178) {g r M R : ℕ} (lm : MatrixLinearNs2280 g M) (h_le_hyp_9428 : ContainsSpecialLinear R) (scheme_eq_lem_284 : CombinatoricsGraphNs938 g r M R) :
    ∃ (D : TensorLiouvilleNs16 g r M ⊥) (e : Fin D.n ≃ tensorLiouvilleDef_74 g r M), ArtinGaloisNs1154 D (E 1 R) ∧ ∀ T i, D.θ T i = co M T (e i) := by
  obtain ⟨⟨𝒯, hM⟩, -⟩ := b.val_fld_2890 g r M _ _ lm.good
  obtain ⟨D, e, d1, d2⟩ := ArtinGaloisNs298.PolynomialRingsNs58.core_arithmetic_prop_of_matrix_norm_lem l.val_fld_3830 (b.val_fld_5832 g r M _ _ lm.good) hM
  refine ⟨D, e, ⟨⟨scheme_eq_lem_284.1.trans (core_arithmetic_le_lem_4468 1 R), scheme_eq_lem_284.2.trans (core_arithmetic_le_lem_4468 1 R)⟩, (ArtinGaloisNs298.PolynomialRingsNs58.artin_galois_le_lem_1444 (δ := 0) h_le_hyp_9428 (Nat.le_of_add_right_le scheme_eq_lem_284.2)
    (Nat.le_of_add_left_le scheme_eq_lem_284.2) ((core_arithmetic_le_lem_4468 95 M).trans scheme_eq_lem_284.1) (Nat.zero_le _) ?_).1,
    fun i => (d1 i).trans_le (le_trans (by norm_num) (h_le_hyp_9428.E 1)), bot_le⟩, d2⟩
  exact ((Fintype.card_fin _).symm.trans (Fintype.card_congr e)).trans_le (ArtinGaloisNs298.PolynomialRingsNs58.mvpoly_poly_card_exists_lem_20 g r M)

theorem box (σ : Type) [Fintype σ] (Z : ℕ) : ∃ s : Finset (MvPolynomial σ ℤ),
    s.card ≤ (2 ^ Z + 1 + 2 ^ Z) ^ (Z + 1) ^ Fintype.card σ ∧ ∀ f, MatrixLinearNs2108 Z f → f ∈ s := by
  classical
  let φ : MvPolynomial σ ℤ → (σ → Fin (Z + 1)) → ℤ := fun f m => f.coeff (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ))
  have inj : Set.InjOn φ {f | MatrixLinearNs2108 Z f} := fun f hf f' hf' h => MvPolynomial.ext _ _ fun m => by
    by_cases z : ∀ i, m i < Z + 1
    · simpa [φ] using congrFun h fun i => ⟨m i, z i⟩
    · obtain ⟨i, hi⟩ := not_forall.1 z
      have : ∀ f : MvPolynomial σ ℤ, MatrixLinearNs2108 Z f → f.coeff m = 0 := fun f h => by_contra fun n => hi (Nat.lt_succ_of_le
        ((monomial_le_degreeOf i (mem_support_iff.2 n)).trans ((degreeOf_le_totalDegree f i).trans h.1)))
      rw [this f hf, this f' hf']
  have mp : ∀ f ∈ {f | MatrixLinearNs2108 Z f}, φ f ∈ ((Fintype.piFinset fun _ => Icc (-2 ^ Z : ℤ) (2 ^ Z) :
      Finset ((σ → Fin (Z + 1)) → ℤ)) : Set ((σ → Fin (Z + 1)) → ℤ)) :=
    fun f h => mem_coe.2 <| Fintype.mem_piFinset.2 fun m => mem_Icc.2 (abs_le.1 (h.2 _))
  have fin := Set.Finite.of_injOn mp inj (finite_toSet _)
  refine ⟨fin.toFinset, ?_, fun f h => fin.mem_toFinset.2 h⟩
  rw [← Set.ncard_eq_toFinset_card _ fin]
  refine (Set.ncard_le_ncard_of_injOn φ mp inj (finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fun, Fintype.card_fin, Int.card_Icc]
  exact Nat.pow_le_pow_left (Int.toNat_le.2 (by push_cast; omega)) _

theorem artin_galois_le_lem_1456 {R w : ℕ} (h_le_hyp_9428 : ContainsSpecialLinear R) (hw : w ≤ R) :
    (R + R * (w + 2)) * (2 ^ R + 1 + 2 ^ R) ^ (R + 1) ^ (w + 2) ≤ E 1 R := by
  have a : ∀ i, Le i R R := fun _ => Le.coreArithmeticDef_56 le_rfl
  have c : ∀ i, Le (i + 1) R (w + 2) := fun _ => Le.add (.coreArithmeticDef_56 hw) .abelian_heights_le_lem_14
  have d : ∀ i, Le (i + 2) R (2 ^ R) := fun i => Le.pow .abelian_heights_le_lem_14 (a i)
  have h : Le 7 R _ := ((a 5).add ((a 4).mul (c 3))).mul
    ((((d 0).add (Le.abelian_heights_le_lem_14 (a := 1))).add (d 1)).pow (((a 1).add (Le.abelian_heights_le_lem_14 (a := 1))).pow (c 1)))
  exact matrix_linear_prop_of_surj_lem_4 h_le_hyp_9428 h.mono

theorem abelianHeightsDef_16 (l : coreArithmeticDef_1042) (b : IsFinrankExistsPred178) (p2 : CurveReduction.BinaryPolynomial) : IsMvpolyPolyIdealEqZeroPred12 := by
  intro z g M lv lm r w R scheme_eq_lem_284 hw
  classical
  have h_le_hyp_9428 : ContainsSpecialLinear R := (lv.absProdDef_2.E 95).mono scheme_eq_lem_284.1
  obtain ⟨D, e, submoduleDef_50, d2⟩ := artin_galois_exists_lem_476 l b lm h_le_hyp_9428 scheme_eq_lem_284
  obtain ⟨s₀, s1, s2⟩ := box (Fin (w + 2)) R
  obtain ⟨s, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180⟩ : ∃ s : Finset (MvPolynomial (Fin (w + 2)) ℤ), s.card ≤ s₀.card ∧
      ∀ f, f ∈ s ↔ f ≠ 0 ∧ MatrixLinearNs2108 R f ∧ ∃ k, f.IsHomogeneous k :=
    ⟨s₀.filter _, card_filter_le _ _, fun f => mem_filter.trans (and_iff_right_of_imp fun h => s2 f h.2.1)⟩
  choose! k hk using fun f (h : f ∈ s) => ((witt_subspace_eq_lem_3180 f).1 h).2.2
  let 𝒢 := Set.range fun c : Fin (w + 2) → tensorLiouvilleDef_74 g r M =>
    (rename (Sum.inr ∘ e.symm ∘ c) (∏ f ∈ s, f) : MvPolynomial (Fin 0 ⊕ Fin D.n) ℤ)
  have pr : CoreArithmeticNs1386 (E 1 R) 𝒢 := by
    rintro _ ⟨c, rfl⟩
    refine ⟨polynomial_rings_eq_lem_1320 (b := (R + R * (w + 2)) * s.card) (fun t ρ r1 r2 => ?_) ((Nat.mul_le_mul_left _ (witt_subspace_eq_lem_2272.trans s1)).trans ?_),
      ∑ f ∈ s, k f, fun m' hm => ?_⟩
    · rw [aeval_rename, map_prod, norm_prod, pow_mul, pow_mul, ← mul_pow, ← prod_const]
      refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun f hf => (p2 _ f R (2 ^ R) ((witt_subspace_eq_lem_3180 f).1 hf).2.1.1
        (fun m => by exact_mod_cast ((witt_subspace_eq_lem_3180 f).1 hf).2.1.2 m) _ ρ r1 fun i => r2 _).trans ?_
      have : (R : ℝ) + 1 ≤ 2 ^ R := by exact_mod_cast Nat.lt_two_pow_self
      rw [Fintype.card_fin, pow_add (2 : ℝ), pow_mul, mul_comm ((2 : ℝ) ^ R)]
      have p : (0 : ℝ) ≤ 2 ^ R := pow_nonneg zero_le_two R
      exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg R) zero_le_one) this _) p)
        (pow_le_pow_right₀ r1 (Nat.le_add_right _ _)) (pow_nonneg (zero_le_one.trans r1) R) (mul_nonneg (pow_nonneg p _) p)
    · rw [Fintype.card_fin]
      exact artin_galois_le_lem_1456 h_le_hyp_9428 hw
    · obtain ⟨m₀, rfl, h₀⟩ := coeff_rename_ne_zero _ _ _ hm
      rw [← IsHomogeneous.prod s (fun f => f) k hk h₀, Finsupp.weight_apply, Finsupp.weight_apply,
        Finsupp.sum_mapDomain_index (by simp) fun _ _ _ => add_smul _ _ _]
      rfl
  have eZ : ∀ a, TensorLiouvilleUltraNs (absDef_574 g r) D.θ 𝒢 a = matrixDef_674 g r M w R := fun a => Set.ext fun T => and_congr_right fun _ => by
    refine Set.forall_mem_range.trans (forall_congr' fun c => ?_)
    rw [aeval_rename, map_prod, prod_eq_zero_iff, show Sum.elim a (D.θ T) ∘ Sum.inr ∘ e.symm ∘ c = co M T ∘ c from
      _root_.funext fun i => by simp [d2]]
    simp only [witt_subspace_eq_lem_3180, and_assoc]
  refine ⟨polynomial_rings_eq_lem_952 e d2 _ ▸ eZ _ ▸ (A.artin_galois_prop_of_mvpoly_poly_lem_344 pr F.AlgebraicNumbers Fin.elim0).submodule_mem_lem_6 subset_rfl, ?_⟩
  obtain ⟨ω, a1, a2, a3, polynomial_rings_le_lem_1128⟩ := z g M lv r ⊥ D _ submoduleDef_50 0 (Nat.zero_le _) 𝒢 pr Fin.elim0 1 0
    ⟨⊥, {}, Fin.elim0, IntermediateField.finrank_bot.le, fun i => i.elim0, by simp [MatrixLinearNs1842.ht]⟩
  rw [eZ, show F.polynomial_rings_iff_lem_218 D.θ = F.polynomial_rings_iff_lem_218 (co M) from polynomial_rings_eq_lem_952 e d2 _] at a2 a3 polynomial_rings_le_lem_1128
  rw [abs_le_lem_1444] at a1
  have h : ω ≤ E (700 * ((g + r) ^ 2 + 3)) R := by
    refine le_trans ?_ ((matrix_linear_eq_lem_192 h_le_hyp_9428 (Le.pow (Le.abelian_heights_le_lem_14 (a := 3)) (Le.coreArithmeticDef_56 (le_refl (E (600 * ((g + r) ^ 2 + 3) + 1) R))))).trans
      (core_arithmetic_le_lem_5820 (by omega) R))
    generalize E (600 * ((g + r) ^ 2 + 3) + 1) R = c at a1
    norm_num at a1
    exact_mod_cast a1
  exact ⟨a2, a3.trans h, fun W m => A.ArtinGaloisNs3186.mono (artin_galois_prop_lem_2794 e d2 (polynomial_rings_le_lem_1128 W m).1) h⟩

end OptimalSubvarieties.MatrixLinearNs192
