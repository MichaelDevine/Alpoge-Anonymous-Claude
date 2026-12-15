import Proofs.MatrixLinear.CMatrixLinear412

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs192.MatrixLinearNs2862
open Matrix Complex MatrixLinearNs2372 Filter Topology MvPolynomial OptimalSubvarieties.C
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))} {𝔥 : Lie (g + r)} {T : ArtinGaloisNs1088 (g + r)}

theorem sum_eq_lem_12 (K : Subfield ℂ) (t : Set ℂ) (hK : Countable K) (ht : t.Countable) :
    ∃ L : Subfield ℂ, K ≤ L ∧ t ⊆ L ∧ Countable L ∧ IsAlgClosed L := by
  have : Countable (Subfield.closure (K ∪ t : Set ℂ)) := Cardinal.mk_le_aleph0_iff.1
    ((Subfield.cardinalMk_closure_le_max _).trans (max_le (Set.Countable.union hK ht).le_aleph0 le_rfl))
  have s : (K ∪ t : Set ℂ) ⊆ (algebraicClosure (Subfield.closure (K ∪ t : Set ℂ)) ℂ).toSubfield := fun x h =>
    IntermediateField.algebraMap_mem _ (⟨x, Subfield.subset_closure h⟩ : Subfield.closure (K ∪ t : Set ℂ))
  exact ⟨_, fun x h => s (.inl h), fun x h => s (.inr h), ((Algebraic.countable (Subfield.closure (K ∪ t : Set ℂ)) ℂ).mono
    fun _ h => mem_algebraicClosure_iff.1 h).to_subtype, (algebraicClosure.isAlgClosure _ ℂ).isAlgClosed⟩

variable (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (k : CoreArithmeticStruct312) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (b : DetStruct g r M 𝒯) (a : ArtinGaloisNs1668 𝔥 T)
include l a in
theorem matrix_linear_mem_of_mvpoly_poly_lem_134 : ∃ 𝔮, ConvexMeasureNs1540 𝔮 T ∧ 𝔥 ≤ 𝔮 ∧ 𝔮 ≤ 𝔥.normalizer :=
  let ⟨_, hp, h⟩ := (l.val_fld_3830 g r).2.1
  ⟨_, (h T a.1).1.tensor_liouville_le_lem_206 l a, le_inf (fun A m => (hp A).2 (a.2.1 A m)) 𝔥.le_normalizer, inf_le_right⟩
include G l a in
theorem artin_galois_mem_lem_92 : ∀ q ∈ absDef_574 g r, q ∈ closure (abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (submoduleAbsDef 𝔥 T)) → q ∈ abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (submoduleAbsDef 𝔥 T) := by
  intro q hq cl
  obtain ⟨𝔮, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 l a
  obtain ⟨m1, log_sum_prod_exists_lem, -, val_fld_1812⟩ := l.val_fld_366 g r g r
  obtain ⟨𝔨, h_step_hyp_46028⟩ := val_fld_1812 𝔮 𝔥 𝔮 witt_subspace_eq_lem_336.2.1 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 le_rfl
  have mvpoly_poly_le_lem_86 : ∀ {s y : ArtinGaloisNs1088 (g + r)}, s ∈ absDef_574 g r → y ∈ absDef_574 g r → zmodDef_96 s y ∈ absDef_574 (g + g) (r + r) := fun u v => (m1 _ _).1.2 ⟨u, v⟩
  have a₂ := (h_step_hyp_46028 _).2 ⟨T, T, rfl, witt_subspace_eq_lem_336, witt_subspace_eq_lem_336, matrix_linear_mem_lem_1500 _ a.1⟩
  let Γ : Subgroup (IsMultiplicativeSpectrumPoint ((g + g) + (r + r))) :=
    { carrier := {δ | MatrixLinearNs1276 δ ∧ ∃ γ ∈ artin_galois_eq_lem_4852 g r M, ∀ s ∈ absDef_574 g r, ∀ y ∈ absDef_574 g r, arithmeticAction δ.1 (zmodDef_96 s y) = zmodDef_96 s (arithmeticAction γ.1 y)}
      mul_mem' := fun ⟨u, γ, v, w⟩ ⟨u', γ', v', w'⟩ => ⟨matrix_linear_eq_lem_10010 l u u', γ * γ', mul_mem v v', fun s hs y hy => by
        rw [core_arithmetic_eq_lem_24950 G l u' u (mvpoly_poly_le_lem_86 hs hy), w' s hs y hy, w s hs _ (polynomial_rings_mem_lem_578 G l (tensor_liouville_eq_lem_816 l v') hy),
          core_arithmetic_eq_lem_24950 G l (tensor_liouville_eq_lem_816 l v') (tensor_liouville_eq_lem_816 l v) hy]⟩
      one_mem' := ⟨fun _ => one_mulVec _, 1, one_mem _, fun s _ y _ => by rw [core_arithmetic_eq_lem_248, core_arithmetic_eq_lem_248]⟩
      inv_mem' := fun ⟨u, γ, v, w⟩ => ⟨matrix_linear_eq_lem_3084 l u, γ⁻¹, inv_mem v, fun s hs y hy => by
        have i := tensor_liouville_eq_lem_816 l (inv_mem v)
        have := matrix_linear_eq_lem_4446 G l u (mvpoly_poly_le_lem_86 hs (polynomial_rings_mem_lem_578 G l i hy))
        rwa [w s hs _ (polynomial_rings_mem_lem_578 G l i hy), ← core_arithmetic_eq_lem_24950 G l i (tensor_liouville_eq_lem_816 l v) hy, mul_inv_cancel, core_arithmetic_eq_lem_248] at this⟩ }
  obtain ⟨δ, ⟨-, γ, v, w⟩, X, hX, e⟩ := (l.val_fld_1900 _ _).2.2 Γ 𝔨 _ (fun _ h => h.1) a₂ _ (mvpoly_poly_le_lem_86 a.1 hq) (map_mem_closure (f := zmodDef_96 T)
    ((Continuous.matrix_fromBlocks continuous_const continuous_const continuous_const continuous_id).matrix_reindex _ _) cl (by
      rintro _ ⟨γ, v, y, hy, rfl⟩
      obtain ⟨δ, u, -, w⟩ := log_sum_prod_exists_lem 1 γ (fun _ => one_mulVec _) (tensor_liouville_eq_lem_816 l v)
      simp only [core_arithmetic_eq_lem_248] at w
      exact ⟨δ, ⟨u, γ, v, w⟩, _, a₂.artin_galois_iff_lem_678.2 ((h_step_hyp_46028 _).2 ⟨T, y, rfl, witt_subspace_eq_lem_336, witt_subspace_eq_lem_336.artin_galois_iff_lem_678.1 (submodule_exists_lem_20 core_arithmetic_exists_lem_182 T hy), hy⟩), (w T a.1 y hy.1).symm⟩))
  obtain ⟨s, y, rfl, a1, a2, a3⟩ := (h_step_hyp_46028 X).1 (a₂.artin_galois_iff_lem_678.1 hX)
  obtain ⟨rfl, -, -, e⟩ := fromBlocks_inj.1 ((reindex _ _).injective (e.trans (w s a1.1 y a2.1)))
  exact ⟨γ, v, y, a3, e⟩

include G l k mvpoly_poly_eq_lem_1986 b a
theorem gen (K : Subfield ℂ) [Countable K] :
    ∃ x ∈ submoduleAbsDef 𝔥 T, finrankDef_12 𝔥 T ≤ artinGaloisDef_56 K (co M x) ∧ submoduleAbsDef 𝔥 T ⊆ F.core_arithmetic_eq_lem_236 (absDef_574 g r) (co M) K x := by
  obtain ⟨D, Φ, Ξ, h⟩ := l.val_fld_3120 g r 𝔥 T a
  obtain ⟨op, IsNormLePred22, z, -, im⟩ := h.op
  have matrix_linear_eq_lem_6810 : ∀ P, AnalyticOnNhd ℂ (fun w => eval (co M (Φ w)) P) D := fun P w hw =>
    mvpoly_poly_eq_lem_680 (matrix_linear_eq_lem_4970 mvpoly_poly_eq_lem_1986 (fun i j => h.matrix_linear_eq_lem_6810 i j w hw) (im.le ⟨w, hw, rfl⟩).1 M) P
  have : Countable (MvPolynomial (tensorLiouvilleDef_74 g r M) K) := Cardinal.mk_le_aleph0_iff.1
    (MvPolynomial.cardinalMk_le_max.trans (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  obtain ⟨w₀, hw₀, gen⟩ := k.val_fld_6564 _ D (Set.range fun Q w => eval (co M (Φ w)) (map K.subtype Q)) op
    (IsNormLePred22.isConnected ⟨0, z⟩) (Set.countable_range _) (by rintro _ ⟨Q, rfl⟩; exact matrix_linear_eq_lem_6810 _)
  have m₀ : Φ w₀ ∈ submoduleAbsDef 𝔥 T := im.le ⟨_, hw₀, rfl⟩
  have sub : submoduleAbsDef 𝔥 T ⊆ F.core_arithmetic_eq_lem_236 (absDef_574 g r) (co M) K (Φ w₀) := fun x hx => ⟨hx.1, by
    rintro _ ⟨n, P, -, o, rfl⟩ e
    obtain ⟨Q, rfl⟩ := schemes_curves_iff_lem.1 o
    obtain ⟨w, hw, rfl⟩ := im.ge hx
    exact gen _ ⟨Q, rfl⟩ e w hw⟩
  have x0 := supp_abs_ne_lem b m₀.1
  refine ⟨_, m₀, ?_, sub⟩
  · obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (supp_abs_ne_lem b a.1)
    obtain ⟨Ψ, ρ, IsCoreArithmeticExistsPred468, -, d, inj, mem⟩ := mvpolyPolyIdealDef_66 l mvpoly_poly_eq_lem_1986 b a hc rfl
    obtain ⟨j, hj⟩ := G.f.val_fld_4236 _ _ Ψ ρ IsCoreArithmeticExistsPred468 d inj
    refine ((k.hRK _ _ K _ _ x0 x0).1 c₀ (tensor_liouville_ne_zero_lem_2 (sub (matrix_linear_mem_lem_1500 _ a.1)) hc).1 _).2
      ⟨j, ideal_iff_of_mvpoly_poly_lem_4.2 fun P o e => hj P fun w hw => ?_⟩
    obtain ⟨y, hy, e'⟩ := mem w hw
    rw [← e']
    exact tensor_liouville_eq_zero_of_mvpoly_poly_lem (sub hy.1) hy.2 j o e

theorem artinGaloisDef_14 (K : Subfield ℂ) [Countable K] (r1 : ∀ x ∈ submoduleAbsDef 𝔥 T, artinGaloisDef_56 K (co M x) ≤ finrankDef_12 𝔥 T) (x : tensorLiouvilleDef_74 g r M → ℂ) (o : MatrixLinearNs2764 𝒯 x)
    (hx : ∀ n (P : MvPolynomial (tensorLiouvilleDef_74 g r M) ℂ), P.IsHomogeneous n → (∀ y ∈ submoduleAbsDef 𝔥 T, eval (co M y) P = 0) → eval x P = 0) :
    ∃ y ∈ submoduleAbsDef 𝔥 T, ConvexMeasureNs1122 (co M y) x := by
  classical
  obtain ⟨⟨U, hU, xU⟩, wittSubspaceDef_382⟩ := o
  obtain ⟨x₀, m₀, -, sub⟩ := gen G l k mvpoly_poly_eq_lem_1986 b a K
  have x0 := supp_abs_ne_lem b m₀.1
  obtain ⟨D, Φ, Ξ, h⟩ := l.val_fld_3120 g r 𝔥 T a
  obtain ⟨op, IsNormLePred22, z, -, im⟩ := h.op
  have matrix_linear_eq_lem_6810 : ∀ P, AnalyticOnNhd ℂ (fun w => eval (co M (Φ w)) P) D := fun P w hw =>
    mvpoly_poly_eq_lem_680 (matrix_linear_eq_lem_4970 mvpoly_poly_eq_lem_1986 (fun i j => h.matrix_linear_eq_lem_6810 i j w hw) (im.le ⟨w, hw, rfl⟩).1 M) P
  choose cc hcc using wittSubspaceDef_382
  obtain ⟨c₀, hc⟩ : ∃ c₀, x c₀ ≠ 0 := ⟨_, hcc none⟩
  let A := F.linear_recurrence_le_lem (co M) c₀ '' {y ∈ submoduleAbsDef 𝔥 T | co M y c₀ ≠ 0}
  have mv : ∀ P, P ∈ vanishingIdeal ℂ A ↔ ∀ y ∈ submoduleAbsDef 𝔥 T, co M y c₀ ≠ 0 → eval (F.linear_recurrence_le_lem (co M) c₀ y) P = 0 := fun P =>
    ⟨fun h y a b => h _ ⟨y, ⟨a, b⟩, rfl⟩, fun h _ ⟨y, a, e⟩ => e ▸ h y a.1 a.2⟩
  have matrixLinearDef_1552 : ∀ P ∈ vanishingIdeal ℂ A, eval (fun i => x i / x c₀) P = 0 := fun P h =>
    let ⟨n, Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := tensor_liouville_iff_of_mvpoly_poly_lem_8 P c₀
    (core_arithmetic_exists_lem_182 x).1 (hx n Q witt_subspace_eq_lem_336 fun y a => (core_arithmetic_exists_lem_182 _).2 ((mv P).1 h y a)) hc
  have pr : (vanishingIdeal ℂ A).IsPrime := ⟨(Ideal.ne_top_iff_one _).2 fun h => by simpa using matrixLinearDef_1552 1 h, fun {P P'} h => by
    obtain ⟨n, Q, -, q⟩ := tensor_liouville_iff_of_mvpoly_poly_lem_8 P c₀
    obtain ⟨n', Q', -, q'⟩ := tensor_liouville_iff_of_mvpoly_poly_lem_8 P' c₀
    refine ((G.f.val_fld_3004 _ D _ op IsNormLePred22 (matrix_linear_eq_lem_6810 Q).differentiableOn).2 _ (matrix_linear_eq_lem_6810 Q').differentiableOn fun w hw => ?_).imp
      (fun e => (mv _).2 fun y a => ?_) fun e => (mv _).2 fun y a => ?_
    · rw [mul_eq_zero, q, q', ← imp_or]
      exact fun n => mul_eq_zero.1 ((map_mul _ _ _).symm.trans ((mv _).1 h _ (im.le ⟨w, hw, rfl⟩) n))
    · obtain ⟨w, hw, rfl⟩ := im.ge a; exact (q _).1 (e w hw)
    · obtain ⟨w, hw, rfl⟩ := im.ge a; exact (q' _).1 (e w hw)⟩
  have hh : ∀ y : tensorLiouvilleDef_74 g r M → ℂ, eval y ((∏ i ∈ U, X (none, i)) * ∏ o, X (o, cc o)) ≠ 0 ↔
      (∀ i ∈ U, y (none, i) ≠ 0) ∧ ∀ o, y (o, cc o) ≠ 0 := fun y => by
    simp only [map_mul, map_prod, eval_X, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ, true_imp_iff]
  obtain ⟨y, hy, e⟩ := G.f.val_fld_3952 _ _ ((∏ i ∈ U, X (none, i)) * ∏ o, X (o, cc o)) (finrankDef_12 𝔥 T) A pr rfl
    (mvpoly_poly_ne_zero_lem_56 pr fun j => by
      by_contra! n
      have c0 : co M x₀ c₀ ≠ 0 := fun e => pr.1 ((Ideal.eq_top_iff_one _).2 ((mv 1).2 fun y a b =>
        ((tensor_liouville_ne_zero_lem_2 (sub a) b).1 e).elim))
      have := ((k.hRK _ _ K _ _ x0 x0).1 c₀ c0 _).2 ⟨j, ideal_iff_of_mvpoly_poly_lem_4.2 fun P o e => by_contra fun p => n P p
        ((mv _).2 fun y a b => (eval_rename j (F.linear_recurrence_le_lem (co M) c₀ y) P).trans (tensor_liouville_eq_zero_of_mvpoly_poly_lem (sub a) b j o e))⟩
      have := r1 _ m₀
      omega)
    (fun y hy h0 => by
      obtain ⟨K, K1, K2, PolynomialRingsNs1298⟩ := local_compact_nhds ((MvPolynomial.continuous_eval _).continuousAt.eventually_ne h0)
      obtain ⟨K', s1, s2, witt_subspace_eq_lem_2272⟩ := b.proper K PolynomialRingsNs1298 fun y h =>
        ⟨⟨U, hU, Finset.prod_ne_zero_iff.2 ((hh y).1 (K2 h)).1⟩, fun o => ⟨_, ((hh y).1 (K2 h)).2 o⟩⟩
      have : ∀ y, ∃ p, y ∈ K ∩ A → p ∈ K' ∧ p ∈ abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (submoduleAbsDef 𝔥 T) ∧ ∀ i, co M p i = y i * co M p c₀ := fun y => by
        by_cases h : y ∈ K ∩ A
        swap
        · exact ⟨T, fun a => (h a).elim⟩
        obtain ⟨h, p, hp, rfl⟩ := h
        obtain ⟨γ, hγ, p', hp', rfl⟩ := witt_subspace_eq_lem_2272 p hp.1.1 (co M p c₀)⁻¹ (by
          convert h using 1; funext i; exact (div_eq_inv_mul _ _).symm)
        obtain ⟨s, s0, sum_eq_lem_1098⟩ := ((b.mem γ).1 hγ).2 p' (s1 hp')
        refine ⟨p', fun _ => ⟨hp', ⟨γ⁻¹, inv_mem hγ, _, hp.1, (matrix_linear_eq_lem_4446 G l (tensor_liouville_eq_lem_816 l hγ) (s1 hp')).symm⟩, fun i => ?_⟩⟩
        rw [F.linear_recurrence_le_lem, mvpoly_poly_iff_lem_160 ⟨s, s0, sum_eq_lem_1098⟩, div_mul_cancel₀ _ (right_ne_zero_of_mul (congrFun sum_eq_lem_1098 c₀ ▸ hp.2))]
      choose p hp using this
      have := mem_closure_iff_nhdsWithin_neBot.1 hy
      have u := Ultrafilter.of_le (𝓝[A] y)
      have ev := Eventually.mono (f := Ultrafilter.of (𝓝[A] y)) (p := (· ∈ K ∩ A))
        (u (inter_mem (nhdsWithin_le_nhds K1) self_mem_nhdsWithin)) hp
      obtain ⟨q, hq, t⟩ := s2.ultrafilter_le_nhds ((Ultrafilter.of (𝓝[A] y)).map p)
        (le_principal_iff.2 (ev.mono fun _ h => h.1))
      have prod_eq_of_matrix_sum_lem := fun i => (cont_abs_ne_zero_lem_6 mvpoly_poly_eq_lem_1986 M i q (s1 hq)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨t, ev.mono fun _ h => s1 h.1⟩)
      have e : ∀ i, co M q i = y i * co M q c₀ := fun i => tendsto_nhds_unique (prod_eq_of_matrix_sum_lem i)
        (((((continuous_apply i).tendsto y).mono_left (u.trans nhdsWithin_le_nhds)).mul (prod_eq_of_matrix_sum_lem c₀)).congr'
          (ev.mono fun _ h => (h.2.2 i).symm))
      have q0 : co M q c₀ ≠ 0 := fun n => supp_abs_ne_lem b (s1 hq) (funext fun i => by rw [e, n, mul_zero]; rfl)
      obtain ⟨γ, hγ, q', hq', rfl⟩ := artin_galois_mem_lem_92 G l a q (s1 hq)
        (mem_closure_of_tendsto t (ev.mono fun _ h => h.2.1))
      obtain ⟨s, s0, sum_eq_lem_1098⟩ := ((b.mem γ).1 hγ).2 q' hq'.1
      exact ⟨q', ⟨hq', right_ne_zero_of_mul (congrFun sum_eq_lem_1098 c₀ ▸ q0)⟩, funext fun i => by
        rw [F.linear_recurrence_le_lem, ← mvpoly_poly_iff_lem_160 ⟨s, s0, sum_eq_lem_1098⟩, e i, mul_div_cancel_right₀ _ q0]⟩)
    (by
      rintro _ ⟨y, hy, rfl⟩ -
      obtain ⟨n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := (l.val_fld_546 g r 𝔥 T a).2.1 y hy.1
      have := mvpolyPolyIdealDef_66 l mvpoly_poly_eq_lem_1986 b n1 hy.2 convexMeasureDef_106
      rwa [polynomial_rings_not_lem_24] at this)
    _ matrixLinearDef_1552 ((hh _).2 ⟨fun i h => div_ne_zero (Finset.prod_ne_zero_iff.1 xU i h) hc, fun o => div_ne_zero (hcc o) hc⟩)
  refine ⟨y, hy.1, x c₀ / co M y c₀, div_ne_zero hc hy.2, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, show co M y i / co M y c₀ = _ from congrFun e i, div_mul_cancel₀ _ hc]


theorem inj_exists_of_matrix_lem (gc : IsComplexAnalyticExistsPred40) (hg : CoreArithmeticNs3170 g M c 𝒯) {𝔮 val_fld_1926 : Lie (g + r)} {𝔲 val_fld_1400 : Sub r} {a' : ArtinGaloisNs1088 (g + r)} (sl : ConvexMeasureNs80 𝔮 𝔥 val_fld_1926 val_fld_1400)
    (u : subsetEqualIndicator g 𝔲 ≤ 𝔥) (q : ConvexMeasureNs1540 𝔮 T) (w : a' ∈ submoduleAbsDef 𝔥 T) (q' : ConvexMeasureNs1540 val_fld_1926 a') {𝒬 : Finset (MvPolynomial (tensorLiouvilleDef_74 g r M × tensorLiouvilleDef_74 g r M) ℂ)}
    (h1 : ∀ P ∈ 𝒬, (∀ m, P.coeff m ∈ F.AlgebraicNumbers) ∧ ∃ n, P.IsHomogeneous n)
    (h2 : ∀ p ∈ absDef_574 g r, ∀ p' ∈ absDef_574 g r, (∀ P ∈ 𝒬, eval (fun i => co M p i.1 * co M p' i.2) P = 0) ↔
      ∃ γ ∈ artin_galois_eq_lem_4852 g r M, ∃ γ' ∈ artin_galois_eq_lem_4852 g r M, ConvexMeasureNs1540 𝔮 (arithmeticAction γ.1 p) ∧ ConvexMeasureNs1540 val_fld_1926 (arithmeticAction γ'.1 p') ∧ arithmeticAction γ'.1 p' ∈ submoduleAbsDef 𝔥 (arithmeticAction γ.1 p)) :
    ∀ x ∈ submoduleAbsDef 𝔥 T, artinGaloisDef_56 (polynomialRingsDef_528 F.AlgebraicNumbers (co M a')) (co M x) ≤ finrankDef_12 𝔥 T := by
  intro x hx
  have x0 := supp_abs_ne_lem b hx.1
  obtain ⟨c₀, hc⟩ := Function.ne_iff.1 x0
  have IsTensorLiouvilleLePred := polynomial_rings_eq_lem_6862 F.AlgebraicNumbers (co M a')
  obtain ⟨j, hj⟩ := ((k.hRK _ _ (polynomialRingsDef_528 F.AlgebraicNumbers (co M a')) _ _ x0 x0).1 c₀ hc _).1 le_rfl
  refine k.val_fld_3522 _ _ _ ((fun δ : IsMultiplicativeSpectrumPoint (g + r) => (fun y i => co M y (j i) / co M y c₀) ''
    {y ∈ submoduleAbsDef 𝔥 (arithmeticAction δ.1 a') | co M y c₀ ≠ 0}) '' {δ | ConvexMeasureNs1540 val_fld_1926 (arithmeticAction δ.1 a')}) IsTensorLiouvilleLePred ((Set.to_countable _).image _) ?_ fun t ht => ?_
  · rintro _ ⟨δ, (z : ConvexMeasureNs1540 val_fld_1926 (arithmeticAction δ.1 a')), rfl⟩
    have matrix_linear_mem_lem_1776 := z.up sl.le.2.2.1 q.2.1
    obtain ⟨D, Φ, Ξ, h⟩ := l.val_fld_3120 g r 𝔥 _ ((((l.val_fld_3830 g r).2.2 _ z.1).2.2.2.1 𝔥 a.2.1).2 ((matrix_linear_mem_lem_1776.matrix_linear_le_lem_1848 l).trans sl.le.2.1))
    have im := h.op.2.2.2.2
    have e1 := (l.val_fld_3704 g r 𝔮 𝔥 val_fld_1926 𝔲 val_fld_1400 _ _ sl u matrix_linear_mem_lem_1776 (matrix_linear_mem_lem_1500 _ z.1) z).2.1
    have e2 := (l.val_fld_3704 g r 𝔮 𝔥 val_fld_1926 𝔲 val_fld_1400 _ _ sl u q w q').2.1
    have matrix_linear_eq_lem_9940 := q.submodule_mem_lem_382 l matrix_linear_mem_lem_1776
    have matrix_linear_eq_lem_662 := q'.submodule_mem_lem_382 l z
    refine ⟨finrankDef_12 𝔥 (arithmeticAction δ.1 a'), by omega, {w ∈ D | co M (Φ w) c₀ ≠ 0}, fun w i => co M (Φ w) (j i) / co M (Φ w) c₀, fun w hw =>
      analyticAt_pi_iff.2 fun i => (matrix_linear_eq_lem_4970 mvpoly_poly_eq_lem_1986 (fun a b => h.matrix_linear_eq_lem_6810 a b w hw.1) (im.le ⟨w, hw.1, rfl⟩).1 M _).div
        (matrix_linear_eq_lem_4970 mvpoly_poly_eq_lem_1986 (fun a b => h.matrix_linear_eq_lem_6810 a b w hw.1) (im.le ⟨w, hw.1, rfl⟩).1 M _) hw.2, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨w, hw, rfl⟩ := im.ge hy.1
      exact ⟨w, ⟨hw, hy.2⟩, rfl⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨_, ⟨im.le ⟨w, hw.1, rfl⟩, hw.2⟩, rfl⟩
  · obtain ⟨σ, fx, hσ⟩ := (G.f.val_fld_6430 _ IsTensorLiouvilleLePred).1 _ _ t hj ht
    have matrixMatrixDef_222 : ∀ t ∈ F.AlgebraicNumbers, σ t = t := fun t h => fx t ((le_sup_left : F.AlgebraicNumbers ≤ _) h)
    obtain ⟨p, -, -, -, hp, par⟩ := gc g r M hg.polynomial_rings_prop_lem_952.1 hg.galois_mem_lem_4 σ (matrixMatrixDef_222 _ (artin_galois_mem_lem_34 hg.polynomial_rings_prop_lem_952.1)) x hx.1
    obtain ⟨γ, hγ, δ, -, a1, a2, a3⟩ := (h2 p hp a' w.1).1 fun P m => by
      have := congrArg σ ((h2 x hx.1 a' w.1).2 ⟨1, one_mem _, 1, one_mem _, by
        simp only [core_arithmetic_eq_lem_248]
        exact ⟨q.artin_galois_iff_lem_678.1 (submodule_exists_lem_20 sl.le.1 T hx), q', ((l.val_fld_546 g r 𝔥 T a).2.1 x hx).2.1.ge w⟩⟩ P m)
      obtain ⟨n, hP⟩ := (h1 P m).2
      obtain ⟨s, -, e⟩ := par
      obtain ⟨s', -, e'⟩ := matrix_linear_eq_lem_3008 (polynomial_rings_eq_lem_1118 (supp_abs_ne_lem b w.1) fx)
      have z : eval (fun i : tensorLiouvilleDef_74 g r M × tensorLiouvilleDef_74 g r M => σ (co M x i.1) * σ (co M a' i.2)) P = 0 := by
        simp only [eval_eq, map_sum, map_mul, map_prod, map_pow, map_zero, matrixMatrixDef_222 _ ((h1 P m).1 _)] at this ⊢
        exact this
      rw [← mul_eq_zero_of_right ((s * s') ^ n) z, ← artin_galois_eq_zero_of_mvpoly_poly_lem_26 hP]
      exact congrArg (eval · P) (funext fun i => (congrArg₂ (· * ·) (congrFun e i.1) (congrFun e' i.2)).trans
        (mul_mul_mul_comm _ _ _ _))
    have pr := matrix_linear_eq_lem_12252 par (((b.mem γ).1 hγ).2 p hp)
    refine ⟨_, ⟨δ, a2, rfl⟩, arithmeticAction γ.1 p, ⟨⟨a1.1, by simpa using neg_mem a3.2⟩, ?_⟩, funext fun i => by
      rw [← hσ, map_div₀]; exact mvpoly_poly_iff_lem_160 pr _ _⟩
    obtain ⟨s, s0, e⟩ := pr
    rw [e]; exact mul_ne_zero s0 ((map_ne_zero σ).2 hc)

end OptimalSubvarieties.MatrixLinearNs192.MatrixLinearNs2862
