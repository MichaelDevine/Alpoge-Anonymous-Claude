import Proofs.MatrixLinear.MatrixLinearNs1878MvpolyPolyEq
import Proofs.PolynomialRings.GMvpolyPolyIdeal
set_option autoImplicit false

namespace MatrixLinearNs2554.MatrixLinearNs1878
open MvPolynomial IntermediateField ArtinGaloisNs3042 ArtinGaloisNs3042.ArtinGaloisNs1668 PolynomialRingsNs MatrixLinearNs2160 MatrixLinearNs2160.ArtinGaloisNs2462 PolynomialRingsNs1172
attribute [local irreducible] PolynomialRingsNs1172.absDef_436

theorem norm_integral_eq_of_measurable_lem (artin_galois_eq_lem_8180 : IsValExistsPred110) (cut : PolynomialRingsNs1500) : MatrixLinearNs2598 := fun M κ δ D k G ok G' hG => by
  obtain ⟨L, _, _, x, hx, h⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra ArtinGaloisStruct462 L) (x : Fin (M + 1) → L),
      polyIdealPrimeDef ArtinGaloisStruct462 x = D.I ∧ Top ArtinGaloisStruct462 x := by
    obtain ⟨L, _, _, x, hx, -⟩ := mvpoly_poly_eq_zero_lem_108 D.I D.prime
    exact ⟨_, _, _, _, ideal_eq_lem_316.trans hx, artin_galois_eq_lem_4580⟩
  obtain ⟨e, he, Δ, h_ne_zero_hyp_52, hΔ, cn⟩ := artin_galois_eq_lem_8180 M κ δ D k G ok
  replace cn : ∀ a ∈ B ArtinGaloisStruct462 x 1, ∃ A : ArtinGaloisNs1316 M ArtinGaloisStruct462, A.IsHomogeneous (e + 1) ∧ aeval x Δ * a = aeval x A := fun a ha =>
    cn L x a hx ((matrix_linear_iff_lem.1 h).ge mem_top) fun O hO => (ha O hO).trans_eq (pow_one _)
  have two := D.two
  have le := ok.le
  have n1 : k + k ≤ G := le_trans (tensorLiouvilleDef_134 1 0 ((Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 0)).add (Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 0)))) hG
  have polynomial_rings_not_lem_24 : ∀ d ≤ G', e + (e + 1) * (d + 1) ≤ G := fun d l => le_trans (tensorLiouvilleDef_134 3 20 ((Le.coreArithmeticDef_56 (core_arithmetic_le_lem_1264 he)).add
    (((Le.coreArithmeticDef_56 (core_arithmetic_le_lem_1264 he)).add Le.abelian_heights_le_lem_14).mul ((Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 20)).add Le.abelian_heights_le_lem_14)))) hG
  have n0 := polynomial_rings_not_lem_24 0 G'.zero_le
  have hh : Hom (polyIdealPrimeDef ArtinGaloisStruct462 x) := hx ▸ D.hom
  have hY : ∀ p ∈ D.P G, polyIdealPrimeDef ArtinGaloisStruct462 x ≤ polyIdealPrimeDef ArtinGaloisStruct462 p := fun p hp => hx.le.trans hp.2.1
  have fx : ∀ p {l}, p ∈ D.P l → ∀ (τ : ArtinGaloisStruct462 ≃+* ArtinGaloisStruct462) i, τ.toRingHom (p i) = p i := fun p _ hp τ i => artin_galois_iff_lem_52.1 (hp.2.2.1 i) τ
  have d0 : aeval x Δ ≠ 0 := fun a => h_ne_zero_hyp_52 (hx.le a)
  have pt : ∀ (b : L) (d n : ℕ) (A : ArtinGaloisNs1316 M ArtinGaloisStruct462), b ≠ 0 → A.IsHomogeneous n → e + n ≤ G → aeval x Δ ^ d * b = aeval x A →
      ∃ p ∈ {p ∈ D.P G | aeval p Δ ≠ 0}, ∀ c, (b, c) ∈ PolynomialRingsNs1928 x p → c ≠ 0 := fun b d n A matrix_linear_eq_lem_4104 hA l q => by
    obtain ⟨p, hp, a⟩ := ok.dense (Δ * A) ⟨fun m => (D.prime.mem_or_mem m).elim h_ne_zero_hyp_52 fun m =>
      mul_ne_zero (pow_ne_zero d d0) matrix_linear_eq_lem_4104 (q.trans (hx.ge m)), _, l, hΔ.mul hA⟩
    rw [map_mul, mul_ne_zero_iff] at a
    refine ⟨p, ⟨hp, a.1⟩, fun c hc c0 => a.2 ?_⟩
    have : (aeval x Δ ^ d * b, aeval p Δ ^ d * c) ∈ PolynomialRingsNs1928 x p := mul_mem (pow_mem (artin_galois_mem_of_mvpoly_poly_lem_72 artin_galois_le_lem_1072 Δ) d) hc
    rw [q, c0, mul_zero] at this
    exact artin_galois_eq_lem_7754 (hY p hp) (artin_galois_mem_of_mvpoly_poly_lem_72 artin_galois_le_lem_1072 A) this
  have val : ∀ p ∈ {p ∈ D.P G | aeval p Δ ≠ 0}, ∀ b ∈ B ArtinGaloisStruct462 x 1, ∃ c, (b, c) ∈ PolynomialRingsNs1928 x p := fun p hp b hb =>
    let ⟨A, _, a⟩ := cn b hb; ⟨aeval p A / aeval p Δ, A, Δ, hp.2, a, mul_div_cancel₀ _ hp.2⟩
  obtain ⟨l, hl⟩ : ∃ l, x l ≠ 0 := by
    obtain ⟨p, hp, -⟩ := ok.dense Δ ⟨h_ne_zero_hyp_52, e, by omega, hΔ⟩
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hp.1
    exact ⟨l, fun h => hl ((aeval_X p l).symm.trans (hY p hp ((aeval_X _ l).trans h)))⟩
  have x0 : x ≠ 0 := Function.ne_iff.2 ⟨l, hl⟩
  have nd : ∀ v : MatrixLinearStruct196 M, polyIdealPrimeDef ArtinGaloisStruct462 x ≤ polyIdealPrimeDef ArtinGaloisStruct462 v → matrix_linear_exists_lem_20 D.F v = 0 → v = 0 := fun v a => D.nd v (hx.ge.trans a)
  have dim : Algebra.trdeg ArtinGaloisStruct462 (ArtinGaloisNs1316 M ArtinGaloisStruct462 ⧸ polyIdealPrimeDef ArtinGaloisStruct462 x) = (κ + 1 : ℕ) := by rw [hx]; exact D.dim
  have core_arithmetic_eq_lem_16174 := artin_galois_exists_lem_16 hh x0 D.artin_galois_eq_lem_1890 nd
  obtain ⟨φ, hφ⟩ := h.artin_galois_eq_lem_8908 (y := matrix_linear_exists_lem_20 D.F x) (artin_galois_eq_of_mvpoly_poly_lem_322 (fun i => IsIntegral.of_pow (by omega) (val_iff_lem_304 (core_arithmetic_eq_lem_16174 i)))
    (fun P hP => (aeval_bind₁ x D.F P).symm.trans (hx.ge (D.maps P (hx.le hP)))) dim)
  obtain ⟨V, v1, v2, v3⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 (B ArtinGaloisStruct462 x 1) φ.toLinearMap δ
  have st : ∀ n (u : Fin n → L), (∀ j, u j ∈ B ArtinGaloisStruct462 x 1) → (∀ j, φ (u j) ∈ Submodule.span ArtinGaloisStruct462 (Set.range u) ^ δ) → ∀ j, u j ∈ V :=
    fun n u a b j => v3 _ (Submodule.span_le.2 (Set.range_subset_iff.2 a)) ((Submodule.map_span_le _ _ _).2 (Set.forall_mem_range.2 b))
      (Submodule.subset_span ⟨j, rfl⟩)
  have xV := st _ x (fun i => submodule_le_lem_14 (Submodule.subset_span ⟨i, rfl⟩)) fun i => mvpoly_poly_eq_of_submodule_lem_4.2 ⟨_, D.artin_galois_eq_lem_1890 i, (hφ i).symm⟩
  obtain ⟨r, hr⟩ := h.gen hh hl
  haveI : Module.Finite ArtinGaloisStruct462 (B ArtinGaloisStruct462 x 1) := Module.Finite.iff_fg.2 (hr _).1
  haveI := Submodule.finiteDimensional_of_le v1
  obtain ⟨N, β, q, hq⟩ := matrixDef_10 V (fun p hp b hb => val p hp b (v1 hb)) fun b hb matrix_linear_eq_lem_4104 =>
    let ⟨A, a, c⟩ := cn b (v1 hb); pt b 1 _ A matrix_linear_eq_lem_4104 a (by omega) (by rw [pow_one, c])
  haveI : Nontrivial V := ⟨⟨⟨_, xV l⟩, 0, fun e => hl (congrArg Subtype.val e)⟩⟩
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos_iff_nonempty.2 β.index_nonempty).ne'
  obtain ⟨w, primeSpectrumIdealPrimeSpectrumDef_10⟩ : ∃ w : Fin (N + 1) → L, w = fun j => (β j : L) := ⟨_, rfl⟩
  have h_mem_hyp_996 : ∀ j, w j ∈ V := fun j => primeSpectrumIdealPrimeSpectrumDef_10 ▸ (β j).2
  have hw : ∀ j, w j ∈ B ArtinGaloisStruct462 x 1 := fun j => v1 (h_mem_hyp_996 j)
  have sp : V ≤ Submodule.span ArtinGaloisStruct462 (Set.range w) := by
    rw [primeSpectrumIdealPrimeSpectrumDef_10, show (Set.range fun j => (β j : L)) = V.subtype '' Set.range β from Set.range_comp _ _,
      ← Submodule.map_span, β.span_eq, Submodule.map_subtype_top]
  have li : LinearIndependent ArtinGaloisStruct462 w := primeSpectrumIdealPrimeSpectrumDef_10 ▸ β.linearIndependent.map' V.subtype (Submodule.ker_subtype _)
  choose g hg eg using fun j => mvpoly_poly_eq_of_submodule_lem_4.1 (pow_le_pow_left' sp δ (v2 ⟨w j, h_mem_hyp_996 j, rfl⟩))
  replace eg : ∀ j, φ (w j) = matrix_linear_exists_lem_20 g w j := fun j => (eg j).symm
  choose A hA eA using fun j => cn _ (hw j)
  have core_arithmetic_le_lem_4728 : ∀ i, IsIntegral (Algebra.adjoin ArtinGaloisStruct462 (Set.range w)) (x i) := fun i => artin_galois_eq_lem_2652 (Algebra.span_le_adjoin ArtinGaloisStruct462 _ (sp (xV i)))
  have step : ∀ (v : MatrixLinearStruct196 M) z, polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim x w) ≤ polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim v z) →
      polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim x w) ≤ polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim (matrix_linear_exists_lem_20 D.F v) (matrix_linear_exists_lem_20 g z)) := fun v z core_arithmetic_eq_lem_15176 => by
    convert artin_galois_le_of_mvpoly_poly_lem_30 core_arithmetic_eq_lem_15176 φ (Sum.elim (fun i => rename Sum.inl (D.F i)) fun j => rename Sum.inr (g j)) (by
      rintro (i | j) <;> simp [aeval_rename, matrix_linear_exists_lem_20, hφ, eg]) using 2
    ext (i | j) <;> simp only [Sum.elim_inl, Sum.elim_inr, aeval_rename, matrix_linear_exists_lem_20, Sum.elim_comp_inl, Sum.elim_comp_inr]
  have scale : ∀ (v : MatrixLinearStruct196 M) z (c : ArtinGaloisStruct462), c ≠ 0 → polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim x w) ≤ polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim v z) →
      polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim x w) ≤ polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim (c • v) (c ^ 1 • z)) := fun v z c hc core_arithmetic_eq_lem_15176 => by
    obtain ⟨s, s1⟩ := h.tensorLiouvilleDef_6 hh hc
    have s2 := fun j => h.artin_galois_eq_lem_2394 hh hl s ((map_ne_zero _).2 hc) s1 (hw j)
    convert artin_galois_le_of_mvpoly_poly_lem_30 core_arithmetic_eq_lem_15176 s (fun i => C c * X i) (by rintro (i | j) <;> simp [s1, s2]) using 2
    ext (i | j) <;> simp
  have fin := abs_le_lem_6 fun j => val_iff_lem_304 (hw j)
  have hψ : ∀ τ : ArtinGaloisStruct462 ≃+* ArtinGaloisStruct462, ∃ ψ : L →+* L, (∀ P, ψ (aeval x P) = aeval x (MvPolynomial.map τ.toRingHom P)) ∧ (∀ j, ψ (w j) = w j) ∧
      ∃ u : ArtinGaloisStruct462, ∀ j, g j - u • MvPolynomial.map τ.toRingHom (g j) ∈ polyIdealPrimeDef ArtinGaloisStruct462 w := fun τ => by
    obtain ⟨ψ, mvpoly_poly_eq_lem_1986⟩ := h.lift ((aeval x : ArtinGaloisNs1316 M ArtinGaloisStruct462 →ₐ[ArtinGaloisStruct462] L).toRingHom.comp (MvPolynomial.map τ.toRingHom)) fun P =>
      ⟨fun a => hx.ge (by
        have := galois_mem_lem_4 ok (by omega) τ.symm (P := MvPolynomial.map τ.toRingHom P) (hx.le a)
        rwa [MvPolynomial.map_map, show τ.symm.toRingHom.comp τ.toRingHom = RingHom.id _ from RingHom.ext τ.symm_apply_apply,
          MvPolynomial.map_id] at this), fun a => hx.ge (galois_mem_lem_4 ok (by omega) τ (hx.le a))⟩
    replace mvpoly_poly_eq_lem_1986 : ∀ P, ψ (aeval x P) = aeval x (MvPolynomial.map τ.toRingHom P) := mvpoly_poly_eq_lem_1986
    have polynomial_rings_eq_lem_3516 : ∀ c, ψ (algebraMap ArtinGaloisStruct462 L c) = algebraMap ArtinGaloisStruct462 L (τ.toRingHom c) := fun c => by simpa using mvpoly_poly_eq_lem_1986 (C c)
    have polynomial_rings_exists_lem_690 : ∀ i, ψ (x i) = x i := fun i => by simpa using mvpoly_poly_eq_lem_1986 (X i)
    obtain ⟨u, hu⟩ := mvpolyPolyDef_18 h hh hl φ _ ψ polynomial_rings_eq_lem_3516 polynomial_rings_exists_lem_690 (fun i O hO => by rw [hφ]; exact val_le_of_mvpoly_poly_lem_4 O hO x (D.artin_galois_eq_lem_1890 i))
      (by rw [funext hφ]; exact core_arithmetic_eq_lem_16174) fun i i' => by
        have c2 := hx.ge (den ok ((((D.artin_galois_eq_lem_1890 i).map τ.toRingHom).mul (D.artin_galois_eq_lem_1890 i')).sub (((D.artin_galois_eq_lem_1890 i').map τ.toRingHom).mul (D.artin_galois_eq_lem_1890 i)))
          (by omega) fun p hp => by
            obtain ⟨c, hc⟩ := ok.artin_galois_exists_of_submodule_lem p (D.norm_sum_le_lem G.zero_le hp)
            refine mul_left_cancel₀ ((map_ne_zero τ.toRingHom).2 (left_ne_zero_of_smul hc.1)) ?_
            have core_arithmetic_le_lem_3474 := fx _ hc τ i
            have combinatorics_graph_eq_lem_3330 := fx _ hc τ i'
            simp only [map_sub, map_mul, ← mvpoly_poly_eq_lem_416 τ.toRingHom τ.toRingHom (fun _ => rfl) (fx p hp τ), matrix_linear_exists_lem_20, Pi.smul_apply,
              smul_eq_mul] at core_arithmetic_le_lem_3474 combinatorics_graph_eq_lem_3330 ⊢
            linear_combination aeval p (D.F i') * core_arithmetic_le_lem_3474 - aeval p (D.F i) * combinatorics_graph_eq_lem_3330)
        rw [prime_iff_lem_40, map_sub, map_mul, map_mul, ← mvpoly_poly_eq_lem_1986, ← mvpoly_poly_eq_lem_1986, sub_eq_zero] at c2
        rw [hφ, hφ]
        exact c2
    have a2 := st _ (fun j => ψ (w j)) (fun j => by
      have := artin_galois_mem_lem_608 ψ (fun c => ⟨_, polynomial_rings_eq_lem_3516 c⟩) x0 (hw j)
      rwa [funext polynomial_rings_exists_lem_690] at this) fun j => by
        rw [hu _ (hw j), eg]
        exact Submodule.smul_mem _ _ (mvpoly_poly_eq_of_submodule_lem_4.2 ⟨_, (hg j).map _, (mvpoly_poly_eq_lem_416 _ ψ polynomial_rings_eq_lem_3516 (fun _ => rfl) _).symm⟩)
    have polynomial_rings_eq_lem_4406 : ∀ j, ψ (w j) = w j := fun j => by
      subst primeSpectrumIdealPrimeSpectrumDef_10
      refine congrArg Subtype.val (β.ext_elem (x := ⟨_, a2 j⟩) (y := β j) fun i => ?_)
      refine (artin_galois_eq_lem_7754 (hY _ (hq i).1.1) ((hq i).2 ⟨_, a2 j⟩) (witt_subspace_eq_lem_746 _ ψ mvpoly_poly_eq_lem_1986 (fx _ (hq i).1.1 τ) ((hq i).2 (β j)))).trans ?_
      rw [β.repr_self, Finsupp.single_apply]
      split_ifs <;> simp
    refine ⟨ψ, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, u, fun j => ?_⟩
    have := hu _ (hw j)
    rw [polynomial_rings_eq_lem_4406, eg] at this
    rw [prime_iff_lem_40, map_sub, map_smul, ← mvpoly_poly_eq_lem_416 _ ψ polynomial_rings_eq_lem_3516 polynomial_rings_eq_lem_4406, sub_eq_zero]
    exact this
  have hw' := matrix_linear_eq_lem_7092 h hh hl (r := 0) hw
  have mp : ∀ P ∈ polyIdealPrimeDef ArtinGaloisStruct462 w, bind₁ g P ∈ polyIdealPrimeDef ArtinGaloisStruct462 w := fun P hP => by
    rw [prime_iff_lem_40, aeval_bind₁, show (fun i => aeval w (g i)) = fun i => φ (w i) from (funext eg).symm, ← comp_aeval_apply,
      prime_iff_lem_40.1 hP, map_zero]
  have matrix_linear_eq_zero_lem_434 : ∀ z : MatrixLinearStruct196 N, polyIdealPrimeDef ArtinGaloisStruct462 w ≤ polyIdealPrimeDef ArtinGaloisStruct462 z → matrix_linear_exists_lem_20 g z = 0 → z = 0 := fun z hz h0 => by
    obtain ⟨u, u1, rfl⟩ := artin_galois_le_lem_696 (Sum.elim x w) Sum.inr (by
      rintro (i | j)
      exacts [core_arithmetic_le_lem_4728 i, artin_galois_eq_lem_2652 (Algebra.subset_adjoin ⟨j, rfl⟩)]) z hz
    rw [← Sum.elim_comp_inl_inr u] at u1
    have a1 := step _ _ u1
    have a2 : u ∘ Sum.inl = 0 := nd _ (fun P hP => by
      have := prime_iff_lem_40.1 (u1 (x := rename Sum.inl P) (prime_iff_lem_40.2 (by rw [aeval_rename]; exact hP)))
      rwa [aeval_rename] at this) (funext fun i => by
        obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ArtinGaloisStruct462).1 (sp (xV i))
        have := prime_iff_lem_40.1 (a1 (x := ∑ j, c j • X (.inr j) - X (.inl i)) (prime_iff_lem_40.2 (by
          simp [-Fintype.sum_sum_type, hc])))
        simpa [-Fintype.sum_sum_type, h0] using this)
    by_contra a3
    refine ((Set.finite_singleton (0 : ArtinGaloisStruct462)).infinite_compl.image (smul_left_injective ArtinGaloisStruct462 a3).injOn) ((fin 0).subset ?_)
    rintro _ ⟨c, hc, rfl⟩
    have := scale _ _ c hc u1
    rwa [a2, smul_zero, pow_one] at this
  have convexMeasureDef_106 : N + 1 ≤ T 23 k := by
    have := card_le_of_matrix_lem_2 (x := x) hA (by
      rw [← funext eA]
      exact li.map' (LinearMap.mulLeft ArtinGaloisStruct462 _) (LinearMap.ker_eq_bot.2 (mul_right_injective₀ d0)))
    rw [Fintype.card_fin, Fintype.card_fin] at this
    exact this.trans (tensorLiouvilleDef_134 3 20 ((Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 20)).pow ((Le.coreArithmeticDef_56 he).add Le.abelian_heights_le_lem_14)))
  refine ⟨N, ⟨two, D.pos, polyIdealPrimeDef ArtinGaloisStruct462 w, RingHom.ker_isPrime _, hw', (le_antisymm (mvpoly_poly_le_lem_284 fun j => val_iff_lem_304 (hw j)) (mvpoly_poly_le_lem_284 core_arithmetic_le_lem_4728)).trans dim,
    g, hg, mp, matrix_linear_eq_zero_lem_434⟩, ⟨tensorLiouvilleDef_134 1 23 ((Le.coreArithmeticDef_56 (Nat.le_of_succ_le convexMeasureDef_106)).add (Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 23))), fun z hz => ?_, fun z hz => ?_,
    fun H ⟨H0, d, ld, hH⟩ => ?_⟩, fun P hP h1 => ?_, fun L' _ _ y φ' W hy ty hφ' abelianHeightsDef_260 complexAnalyticDef_38 a ha => ?_⟩
  · obtain ⟨I, f⟩ := matrix_linear_le_lem_842 (R := T 23 k) (core_arithmetic_le_lem_5026 23) (fun _ m => m.2.trans (core_arithmetic_le_lem_3080 _ _)) (top ok hx) (fun j => (hA j).totalDegree_le.trans
      (tensorLiouvilleDef_134 1 20 ((Le.coreArithmeticDef_56 he).add Le.abelian_heights_le_lem_14))) ((Fintype.card_fin _).trans_le (core_arithmetic_le_lem_5026 23)) ((Fintype.card_fin _).trans_le convexMeasureDef_106)
    have u1 := artin_galois_le_of_mvpoly_poly_lem_74 hw' (fun _ _ h _ => h) (aeval x Δ)
    have core_arithmetic_eq_lem_20322 := artin_galois_le_of_mvpoly_poly_lem_74 (matrix_linear_eq_lem_7092 h hh hl (w := fun j => aeval x (A j)) fun j O hO => val_le_of_mvpoly_poly_lem_4 O hO x (hA j))
      (fun _ _ h _ => h) (aeval x Δ)⁻¹
    rw [funext eA] at u1
    rw [show (fun i => (aeval x Δ)⁻¹ * aeval x (A i)) = w from funext fun j => by rw [← eA, inv_mul_cancel_left₀ d0]] at core_arithmetic_eq_lem_20322
    exact u1.trans (cut ArtinGaloisStruct462 L _ _ _ _ _ f ArtinGaloisStruct462 z fun P m d => hz P (core_arithmetic_eq_lem_20322 m) (d.trans (core_arithmetic_le_lem_1264 (core_arithmetic_le_lem_6424 (core_arithmetic_le_lem_6424 le_rfl)))))
  · have a0 : matrix_linear_exists_lem_20 g z ≠ 0 := fun h => hz.1 (matrix_linear_eq_zero_lem_434 z hz.2.1 h)
    obtain ⟨i, hi⟩ := Function.ne_iff.1 a0
    replace hi : aeval z (g i) ≠ 0 := hi
    refine ⟨_, smul_ne_zero (inv_ne_zero hi) a0, artin_galois_le_of_mvpoly_poly_lem_74 hw' (fun _ P m _ => (aeval_bind₁ z g P).symm.trans (hz.2.1 (mp P m))) _,
      fun j => artin_galois_iff_lem_52.2 fun τ => ?_, PolynomialRingsNs1906.mvpoly_poly_eq_lem_20⟩
    obtain ⟨-, -, -, u, t⟩ := hψ τ
    replace t : ∀ j, aeval z (g j) = u * τ.toRingHom (aeval z (g j)) := fun j => by
      have := prime_iff_lem_40.1 (hz.2.1 (t j))
      rwa [map_sub, map_smul, ← mvpoly_poly_eq_lem_416 τ.toRingHom τ.toRingHom (fun _ => rfl) fun i => artin_galois_iff_lem_52.1 (hz.2.2.1 i) τ, sub_eq_zero] at this
    show τ.toRingHom ((aeval z (g i))⁻¹ * aeval z (g j)) = (aeval z (g i))⁻¹ * aeval z (g j)
    rw [inv_mul_eq_div, map_div₀, div_eq_div_iff ((map_ne_zero _).2 hi) hi]
    linear_combination τ.toRingHom (aeval z (g j)) * t i - τ.toRingHom (aeval z (g i)) * t j
  · have hX := hH.mul (isHomogeneous_X ArtinGaloisStruct462 0)
    obtain ⟨τ, _, c, -, fb⟩ := AbelianHeightsNs384.convex_measure_eq_lem_120 (polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim x w)) one_ne_zero scale (fin 0)
    obtain ⟨C, hC⟩ := MatrixLinearNs2554.G.polynomial_rings_le_of_mvpoly_poly_lem_152 (matrix_linear_eq_lem_7092 h hh hl (r := 0) (w := Sum.elim x w) (Sum.rec (fun i O _ => (TensorLiouvilleTellNs.val_le_lem_162 O x i).trans_eq
      (pow_one _).symm) hw)) Sum.inl fun u m z => by
        rw [← Sum.elim_comp_inl_inr u] at m
        refine funext (Sum.rec (congrFun z) fun j => (map_eq_zero (⊤ : ValuationSubring ArtinGaloisStruct462).valuation).1 (le_zero_iff.1
          ((fb _ _ m ⊤ j).trans ((pow_one _).trans_le (Finset.sup_le fun p _ => ?_)))))
        rw [z, Pi.zero_apply, mul_zero, map_zero]
    obtain ⟨p, hp, a2⟩ := pt (aeval w (H * X 0)) (d + 1) _ (bind₁ A (H * X 0))
      (by rw [map_mul, aeval_X]; exact mul_ne_zero H0 (li.ne_zero 0)) (hX.aeval A hA) (polynomial_rings_not_lem_24 d ld)
      (by rw [aeval_bind₁, ← funext eA, artin_galois_eq_of_mvpoly_poly_lem hX])
    choose z a1 using fun j => val p hp _ (hw j)
    have polynomial_rings_le_lem_1128 := a2 _ (artin_galois_mem_of_mvpoly_poly_lem_72 a1 _)
    rw [map_mul, aeval_X, mul_ne_zero_iff] at polynomial_rings_le_lem_1128
    refine ⟨z, ⟨Function.ne_iff.2 ⟨0, polynomial_rings_le_lem_1128.2⟩, mvpoly_poly_le_lem_130 (hY p hp.1) a1, fun j => artin_galois_iff_lem_52.2 fun τ => ?_, (hp.1.2.2.2.mono ((core_arithmetic_le_lem_5026 60).trans hG)).map step
      (fun v z m => (MatrixLinearNs70.log_height_abs_exists_lem_2 (Sum.elim v z) Sum.inr).trans (hC _ m)) (mvpoly_poly_le_lem_130 (hY p hp.1) (by rintro (i | j); exacts [artin_galois_le_lem_1072 i, a1 j]))⟩, polynomial_rings_le_lem_1128.1⟩
    obtain ⟨ψ, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -⟩ := hψ τ
    exact artin_galois_eq_lem_7754 (hY p hp.1) (polynomial_rings_eq_lem_4406 j ▸ witt_subspace_eq_lem_746 _ ψ mvpoly_poly_eq_lem_1986 (fx p hp.1 τ) (a1 j)) (a1 j)
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ArtinGaloisStruct462).1 (homogeneousSubmodule_one_eq_span_X.le h1)
    have := Fintype.linearIndependent_iff.1 li c (by simpa [prime_iff_lem_40] using hP)
    simp [this]
  · obtain ⟨ρ, hρ⟩ := (matrix_linear_iff_lem.2 ty).artin_galois_eq_lem_8908 (y := w) hy.symm
    have sumDef_200 : y ≠ 0 := fun e => li.ne_zero 0 (by rw [← hρ, e]; exact map_zero ρ)
    have cm : ∀ b, ρ (φ' b) = φ (ρ b) := fun b => by
      obtain ⟨P, Q, -, rfl⟩ := matrix_linear_iff_lem.2 ty b
      have : ∀ i, ρ (φ' (y i)) = φ (ρ (y i)) := fun i => by
        rw [hρ, eg, show φ' (y i) = aeval y (g i) from congrFun hφ' i, comp_aeval_apply, funext hρ]
        rfl
      simp only [map_div₀, comp_aeval_apply, this]
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ArtinGaloisStruct462).1 (sp (v3 (W.map ρ.toLinearMap) (by
      rintro _ ⟨b, hb, rfl⟩
      have := artin_galois_mem_lem_608 ρ.toRingHom (fun c => ⟨c, ρ.commutes c⟩) sumDef_200 (s := b) (j := 1) fun O h => (abelianHeightsDef_260 b hb O h).trans_eq (pow_one _).symm
      rw [show (fun i => ρ.toRingHom (y i)) = w from funext hρ] at this
      exact artin_galois_le_lem_1912 hw this) (by
      rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      rw [← Submodule.map_pow]
      exact ⟨φ' b, complexAnalyticDef_38 ⟨b, hb, rfl⟩, cm b⟩) ⟨a, ha, rfl⟩))
    exact (Submodule.mem_span_range_iff_exists_fun ArtinGaloisStruct462).2 ⟨c, ρ.toRingHom.injective (by
      show ρ _ = ρ a
      simpa [hρ] using hc)⟩
end MatrixLinearNs2554.MatrixLinearNs1878
