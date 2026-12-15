import Proofs.PolynomialRings.MatrixLinearNs192MatrixLinear486
import Proofs.ArtinGalois.MatrixLinearNs2862SumEq12
import Proofs.MatrixLinear.PolynomialRingsNs58MatrixLinearExists
import Proofs.CoreArithmetic.CoreArithmeticNs1604CardEq462

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs192.AbelianHeightsNs112
open MatrixLinearNs2372 Matrix MvPolynomial ArtinGaloisNs298 OptimalSubvarieties.C OptimalSubvarieties.MatrixLinearNs192.MatrixLinearNs2862
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ}

theorem artin_galois_eq_of_mvpoly_poly_lem_174 {σ τ : Type} {K : Subfield ℂ} {P : MvPolynomial σ ℂ} (h : Over K P) (f : σ → τ) : Over K (rename f P) :=
  let ⟨Q, e⟩ := schemes_curves_iff_lem.1 h
  schemes_curves_iff_lem.2 ⟨rename f Q, by rw [map_rename, e]⟩

theorem artin_galois_subset_lem_42 {A κ κ' : Type} {θ : A → κ → ℂ} {θ' : A → κ' → ℂ} (ι : κ → κ') (h : ∀ T k, θ T k = θ' T (ι k))
    (K : Subfield ℂ) : F.IsMvpolyPolyCoeffExistsPred32 θ K ⊆ F.IsMvpolyPolyCoeffExistsPred32 θ' K := by
  rintro _ ⟨n, P, a, b, rfl⟩
  exact ⟨n, rename ι P, a.rename_isHomogeneous, artin_galois_eq_of_mvpoly_poly_lem_174 b ι, funext fun T => by
    rw [eval_rename]; exact congrArg (eval · P) (funext (h T))⟩

theorem artin_galois_prop_lem_86 {E E' : Subfield ℂ} (h : E ≤ E') {t : ℂ} (ht : IsAlgebraic E t) : IsAlgebraic E' t :=
  let ⟨P, a, b⟩ := ht
  ⟨P.map (Subfield.inclusion h), Polynomial.map_ne_zero a, by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact b⟩

theorem artin_galois_eq_of_zmod_lem_14 {κ : Type} (K : Subfield ℂ) (x : κ → ℂ) (c₀ c : κ) : x c / x c₀ ∈ polynomialRingsDef_528 K x :=
  le_sup_right (a := K) (Subfield.subset_closure ⟨c₀, c, rfl⟩)

theorem artin_galois_prop_lem_1224 {κ κ' : Type} {K : Subfield ℂ} {x : κ → ℂ} {y : κ' → ℂ} (h : ∀ c₀ c, ∃ d₀ d, y c / y c₀ = x d / x d₀) :
    IsComplexAnalyticEqPred292 K x y := fun c₀ c => by
  obtain ⟨d₀, d, e⟩ := h c₀ c
  rw [e]
  exact isAlgebraic_algebraMap (⟨_, artin_galois_eq_of_zmod_lem_14 K x d₀ d⟩ : polynomialRingsDef_528 K x)

variable (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (k : CoreArithmeticStruct312) (b : IsFinrankExistsPred178)
include l in
theorem submodule_le_lem_46 (𝔥 : Lie (g + r)) : subsetEqualIndicator g ⊥ ≤ 𝔥 := fun A h => by
  obtain ⟨S, hS, rfl⟩ := ((l.val_fld_388 g r).2.2.1 ⊥ A).1 h
  rw [(Submodule.mem_bot ℚ).1 hS, show linearRecurrenceDef (0 : ℚ) (0 : AbelianHeightsNs14 g ℚ) (0 : MatrixLinearNs2262 g r ℚ) 0 = 0 by simp [linearRecurrenceDef, core_arithmetic_eq_lem_17920]]
  exact 𝔥.zero_mem

include G l k b
theorem artinGaloisDef_58 : CombinatoricsGraphNs392 := by
  intro good alg pr g M lv
  have core_arithmetic_le_lem_4034 := lv.mono (show 6 ≤ 7 by norm_num) le_rfl
  have hg := (good g M core_arithmetic_le_lem_4034).good
  have key : ∀ r, ∃ D : TensorLiouvilleNs16 g r M ⊥, (∀ K : Subfield ℂ, F.IsMvpolyPolyCoeffExistsPred32 (co M) K = F.IsMvpolyPolyCoeffExistsPred32 D.θ K) ∧
      ∀ K, ∀ T ∈ absDef_574 g r, artinGaloisDef_56 K (D.θ T) = artinGaloisDef_56 K (co M T) := fun r => by
    obtain ⟨h_step_hyp_59978, md'⟩ := (b.val_fld_2890 g r M _ _ hg).1
    have coreArithmeticDef_2492 := b.val_fld_5832 g r M _ _ hg
    obtain ⟨D, e, -, d⟩ := ArtinGaloisNs298.PolynomialRingsNs58.core_arithmetic_prop_of_matrix_norm_lem l.val_fld_3830 coreArithmeticDef_2492 md'
    have d' : ∀ T i, co M T i = D.θ T (e.symm i) := fun T i => by rw [d, e.apply_symm_apply]
    exact ⟨D, fun K => (artin_galois_subset_lem_42 _ d' K).antisymm (artin_galois_subset_lem_42 _ d K), fun K T t =>
      (artin_galois_le_lem_2340 k.hRK (supp_abs_ne_lem coreArithmeticDef_2492 t) (D.matrix_linear_ne_zero_of_matrix_lem_2 t) (artin_galois_prop_lem_1224 fun c₀ c => ⟨_, _, by rw [d, d]⟩)).antisymm
        (artin_galois_le_lem_2340 k.hRK (D.matrix_linear_ne_zero_of_matrix_lem_2 t) (supp_abs_ne_lem coreArithmeticDef_2492 t) (artin_galois_prop_lem_1224 fun c₀ c => ⟨_, _, by rw [d', d']⟩))⟩
  refine ⟨⟨hg, fun r 𝔥 T a => ?_, fun r K hK p hp => ?_⟩, fun r 𝔥 T a => ?_⟩
  · obtain ⟨D, e, -⟩ := key r
    have al : D.WittSubspaceNs1056 := alg g M core_arithmetic_le_lem_4034 r ⊥ D
    have s : D.PolynomialRingsNs272 _ := ⟨𝔥, T, a, submodule_le_lem_46 l 𝔥, rfl⟩
    have e1 : F.polynomial_rings_iff_lem_218 (co M) = D.polynomial_rings_iff_lem_218 := e ⊤
    rw [LinearRecurrenceNs128, matrixLinearDef_510, e1, e]
    exact ⟨(al.1.sub _ s).1, by simpa using al.2 𝔥 T a (submodule_le_lem_46 l 𝔥), TensorLiouvilleNs16.tensor_liouville_prop_lem_214 G al.1 s⟩
  · obtain ⟨D, e, coreArithmeticDef_1504⟩ := key r
    have al : D.WittSubspaceNs1056 := alg g M core_arithmetic_le_lem_4034 r ⊥ D
    have e1 : F.polynomial_rings_iff_lem_218 (co M) = D.polynomial_rings_iff_lem_218 := e ⊤
    have e2 : artin_galois_eq_lem_88 M K p = D.core_arithmetic_eq_lem_236 K p := by rw [artin_galois_eq_lem_88, F.core_arithmetic_eq_lem_236, e]; rfl
    have matrix_linear_eq_lem_9940 := TensorLiouvilleNs16.finrank_eq_lem_24 l al hp
    rw [finrank_bot, add_zero, tensorLiouvilleDef_70, sup_eq_left.2 (submodule_le_lem_46 l _)] at matrix_linear_eq_lem_9940
    obtain ⟨d0, q, -⟩ := b.val_fld_6416 g r M _ _ hg ⊥ D
    simp only [LinearRecurrenceNs128, matrixLinearDef_510, polynomial_rings_prop_lem_664, e1, e2, sd, ← matrix_linear_eq_lem_9940, ← coreArithmeticDef_1504 K p hp]
    exact ⟨((G.f.val_fld_3504 _ _ _ D.θ D.𝒯 D.model).2 d0 K hK p hp).1, ((q K).2.2 p hp).2.2.1 hK,
      ((G.f.val_fld_6206 _ _ _ D.θ D.𝒯 _ _ _ _ D.model al.1).2.1 K hK p hp).2⟩
  · have coreArithmeticDef_2492 := b.val_fld_5832 g r M _ _ hg
    obtain ⟨𝔮, s1, s2, witt_subspace_eq_lem_2272⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 l a
    obtain ⟨val_fld_1926, val_fld_1400, -, sl, -⟩ := l.val_fld_5846 g r 𝔮 𝔥 ⊥ T s1 s2 witt_subspace_eq_lem_2272 (submodule_le_lem_46 l 𝔥)
    obtain ⟨a', w, witt_subspace_eq_lem_3180, -⟩ := sl.ex T s1
    obtain ⟨𝒬, h1, h2⟩ := (pr g M lv r 𝔮 𝔥 val_fld_1926 val_fld_1400 T a' sl s1 w witt_subspace_eq_lem_3180).2
    have r1 := inj_exists_of_matrix_lem G l k b.hB1 coreArithmeticDef_2492 a b.val_fld_656 hg sl (submodule_le_lem_46 l 𝔥) s1 w witt_subspace_eq_lem_3180 h1 h2
    have IsTensorLiouvilleLePred := polynomial_rings_eq_lem_6862 F.AlgebraicNumbers (co M a')
    refine ⟨{h ∈ F.polynomial_rings_iff_lem_218 (co M) | ∀ y ∈ submoduleAbsDef 𝔥 T, h y = 0}, fun _ h => h.1, Set.Subset.antisymm ?_ fun y hy => ?_⟩
    · rintro _ ⟨γ, hγ, y, hy, rfl⟩
      exact ⟨polynomial_rings_mem_lem_578 G l (tensor_liouville_eq_lem_816 l hγ) hy.1, fun h m => (convex_measure_eq_zero_lem_1000 m.1 (((coreArithmeticDef_2492.mem γ).1 hγ).2 y hy.1)).2 (m.2 y hy)⟩
    · obtain ⟨z, hz, p⟩ := artinGaloisDef_14 G l k b.hB1 coreArithmeticDef_2492 a _ r1 _ (coreArithmeticDef_2492.off y hy.1) fun n P h z =>
        hy.2 _ ⟨⟨n, P, h, fun _ => trivial, rfl⟩, z⟩
      obtain ⟨γ, hγ, e⟩ := coreArithmeticDef_2492.sep z hz.1 y hy.1 p
      exact ⟨γ, hγ, z, hz, e⟩

omit l in
theorem artin_galois_eq_lem_9344 (matrixLinearDef_486 : MatrixLinearStruct158) : IsPolynomialRingsLePred130 := by
  refine ⟨fun g r M M' L L' d T t c₀ c => ?_, fun g₁ r₁ g r M K L₁ L s hs T t => ?_⟩
  · have M0 := L'.good.polynomial_rings_prop_lem_952.1
    obtain ⟨ι, hι⟩ := (matrixLinearDef_486 g r 0 M).2 M' M0 d
    have coreArithmeticDef_2492 := b.val_fld_5832 g r M _ _ L.good
    refine (G.f.val_fld_6430 _ (polynomial_rings_eq_lem_6862 F.AlgebraicNumbers (co M T))).2.1 _ ((Set.countable_range fun γ : IsMultiplicativeSpectrumPoint (g + r) =>
      co M' (arithmeticAction γ.1 T) c / co M' (arithmeticAction γ.1 T) c₀).mono ?_)
    rintro _ ⟨σ, fx, rfl⟩
    obtain ⟨T', u, -, -, t', p⟩ := b.val_fld_656 g r M' M0 L'.good.galois_mem_lem_4 σ
      (fx _ (le_sup_left (a := F.AlgebraicNumbers) (artin_galois_mem_lem_34 M0))) T t
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (supp_abs_ne_lem coreArithmeticDef_2492 t)
    have h1 : σ (co M T i) ≠ 0 := (map_ne_zero σ).2 hi
    obtain ⟨γ, -, rfl⟩ := coreArithmeticDef_2492.sep T t T' t' (by
      obtain ⟨s, s0, e⟩ := p
      refine ⟨s * (σ (co M T i) / co M T i), mul_ne_zero s0 (div_ne_zero h1 hi), funext fun j => ?_⟩
      have := fx _ (artin_galois_eq_of_zmod_lem_14 F.AlgebraicNumbers (co M T) i j)
      rw [map_div₀, div_eq_iff h1] at this
      rw [hι, e, Pi.smul_apply, Pi.smul_apply, ← hι, this, smul_eq_mul, smul_eq_mul]
      ring)
    exact ⟨γ, (mvpoly_poly_iff_lem_160 p c₀ c).trans (map_div₀ σ _ _).symm⟩
  · obtain ⟨π₁, π₂, e, mvpoly_poly_ideal_mem_lem_34⟩ := (b.hB1 g r).2 g₁ r₁ M
    have m₁ := b.val_fld_5832 g₁ r₁ M _ _ L₁.good
    have m := b.val_fld_5832 g r M _ _ L.good
    obtain ⟨c₁, h₁⟩ := (m₁.off s hs).2 none
    obtain ⟨c₂, h₂⟩ := (m.off T t).2 none
    choose u u1 core_arithmetic_eq_lem_20322 using fun x => mvpoly_poly_ideal_mem_lem_34 x (none, c₂) (Or.inr rfl)
    choose v v1 v2 using fun x => mvpoly_poly_ideal_mem_lem_34 (none, c₁) x (Or.inl rfl)
    have z : co M (zmodDef_96 s T) ≠ 0 := fun z => mul_ne_zero h₁ h₂ (by
      simpa only [e s hs T t, u1, core_arithmetic_eq_lem_20322, Pi.zero_apply] using congrFun z (u (none, c₁)))
    have a1 := (k.hRK _ _ K _ _ (supp_abs_ne_lem m₁ hs) z).2.1
    rw [((k.hRK _ _ K _ _ z (supp_abs_ne_lem m₁ hs)).2.2.1).1 (artin_galois_prop_lem_1224 fun c₀ c => ⟨u c₀, u c, by
      simp only [e s hs T t, u1, core_arithmetic_eq_lem_20322, mul_div_mul_right _ _ h₂]⟩)] at a1
    have a2 := artin_galois_le_lem_2340 k.hRK (K := polynomialRingsDef_528 K (co M s)) z (supp_abs_ne_lem m t) (artin_galois_prop_lem_1224 fun c₀ c => ⟨v c₀, v c, by
      simp only [e s hs T t, v1, v2, mul_div_mul_left _ _ h₁]⟩)
    omega

omit G l k b in
theorem submodule_eq_lem_148 (n : ℕ) : Countable (Lie n) := by
  have : Countable (Submodule ℚ (AbelianHeightsNs14 n ℚ)) := Function.Surjective.countable
    (f := fun s : Finset (AbelianHeightsNs14 n ℚ) => Submodule.span ℚ (s : Set (AbelianHeightsNs14 n ℚ))) fun U => IsNoetherian.noetherian U
  exact LieSubalgebra.toSubmodule_injective.countable

theorem low (hb : MatrixLinearStruct158) (fb : IsMatrixLinearExistsPred388) (matrixLinearDef_184 : IsPolynomialRingsLePred130) : IsMatrixLinearLePred112 := by
  intro g r j M M' V K c₀ I n p L cont_eq_lem_72 L' h_step_hyp_24636 d hV IsTensorLiouvilleLePred h_mvpoly_poly_hyp_122 coreArithmeticDef_800 hn hp ind
  induction j with
  | zero => simp
  | succ j ih =>
    have i0 := ih (Fin.init p) (fun i h => h_step_hyp_24636 i (by omega)) (fun i => hp _)
      (ind.comp (Prod.map Fin.castSucc id) ((Fin.castSucc_injective j).prodMap fun _ _ h => h))
    obtain ⟨ι, hι⟩ := (hb g r 0 M).2 M' L'.good.polynomial_rings_prop_lem_952.1 d
    have coreArithmeticDef_2492 := b.val_fld_5832 g r M _ _ L.good
    have mb' := b.val_fld_5832 g r M' _ _ L'.good
    obtain ⟨𝒯, mvpolyPolyDef_182⟩ := (b.val_fld_2890 g r M _ _ L.good).1
    obtain ⟨h_step_hyp_59978, prop_fld_1252⟩ := (b.val_fld_2890 g r M' _ _ L'.good).1
    obtain ⟨-, -, -, n1, polynomial_rings_not_lem_24⟩ := G.f.val_fld_2810 _ _ _ (G.f.val_fld_4112 _ _ _ _ _ mvpolyPolyDef_182).1
    have sV : V ⊆ absDef_574 g r := by
      obtain ⟨_, -, rfl⟩ := coreArithmeticDef_800
      exact fun _ h => h.1
    have polynomialRingsDef_452 := fun i => sV (hp i).1
    obtain ⟨π, hπ⟩ := (hb g r j M').1
    obtain ⟨hs, sum_eq_lem_1098⟩ := hπ (Fin.init p) fun i => polynomialRingsDef_452 _
    show _ ≤ sd (zmodDef_96 (matrixLinearDef_486 j (Fin.init p)) (p (Fin.last j)))
    generalize matrixLinearDef_486 j (Fin.init p) = s at hs sum_eq_lem_1098 i0
    let y : Fin (j + 1) → Fin (matrixLinearDef_510 M V) → ℂ := fun i a => F.linear_recurrence_le_lem (co M) c₀ (p i) (I a)
    let F₀ := (IntermediateField.adjoin K (Set.range fun x : Fin j × Fin (matrixLinearDef_510 M V) => y x.1.castSucc x.2)).toSubfield
    have IsGaloisExistsPred2 : K ≤ F₀ := fun x h => IntermediateField.algebraMap_mem _ (⟨x, h⟩ : K)
    have cF : Countable F₀ := Cardinal.mk_le_aleph0_iff.1 ((Subfield.cardinalMk_closure_le_max _).trans
      (max_le ((Set.countable_range _).union (Set.countable_range _)).le_aleph0 le_rfl))
    obtain ⟨K₁, e₁⟩ : ∃ K₁, K₁ = (algebraicClosure F₀ ℂ).toSubfield := ⟨_, rfl⟩
    have c₁ : Countable K₁ := e₁ ▸ CoreArithmeticNs1418.CoreArithmeticNs1604.core_arithmetic_prop_lem_3812 F₀
    have a₁ : IsAlgClosed K₁ := e₁ ▸ CoreArithmeticNs1418.CoreArithmeticNs1604.core_arithmetic_prop_lem_2574 F₀
    have k₁ : K ≤ K₁ := e₁ ▸ fun x h => IntermediateField.algebraMap_mem _ (⟨x, IsGaloisExistsPred2 h⟩ : F₀)
    have core_arithmetic_le_lem_4728 : AlgebraicIndependent K₁ (y (Fin.last j)) := by
      rw [e₁]
      refine (IntermediateField.algebraicIndependent_adjoin_iff.2 (AlgebraicIndependent.sumElim_iff.1 ?_).2).algebraicClosure
      convert ind.comp (Sum.elim (fun a => (Fin.last j, a)) (Prod.map Fin.castSucc id))
        (Function.Injective.sumElim (Prod.mk_right_injective _) ((Fin.castSucc_injective j).prodMap fun _ _ h => h)
          fun a x h => (Fin.castSucc_lt_last x.1).ne' (congrArg Prod.fst h)) using 1
      funext x
      cases x <;> rfl
    have m1 : ∀ (i : Fin j) c, co M (p i.castSucc) c / co M (p i.castSucc) c₀ ∈ K₁ := fun i c => by
      rw [e₁]
      refine CoreArithmeticNs1418.CoreArithmeticNs1604.core_arithmetic_mem_lem_456 (y i.castSucc)
        (fun x h => isAlgebraic_algebraMap (⟨x, IsGaloisExistsPred2 h⟩ : F₀)) (fun a => IntermediateField.subset_adjoin _ _ ⟨(i, a), rfl⟩)
        (ind.comp (fun a => (i.castSucc, a)) (Prod.mk_right_injective _)) _ fun h => ?_
      have x0 := supp_abs_ne_lem coreArithmeticDef_2492 (polynomialRingsDef_452 i.castSucc)
      have := ((k.hRK _ _ K _ _ x0 x0).1 c₀ (hp _).2 _).2 ⟨Fin.cons c I, by
        convert h using 1
        funext a
        refine Fin.cases rfl (fun _ => rfl) a⟩
      rw [← (L.gen r K h_mvpoly_poly_hyp_122 _ (polynomialRingsDef_452 _)).2.1] at this
      exact absurd (this.trans (n1 _ _ (abs_eq_lem_836 coreArithmeticDef_800 (hp _).1))) (Nat.not_succ_le_self _)
    have log_sum_prod_exists_lem : ∀ c c', co M' s c / co M' s c' ∈ K₁ := fun c c' => by
      rw [sum_eq_lem_1098, sum_eq_lem_1098, ← Finset.prod_div_distrib]
      refine prod_mem fun i _ => artin_galois_mem_lem_1392 (artin_galois_prop_lem_86 (sup_le (artin_galois_le_lem_1376 K₁) (Subfield.closure_le.2 ?_))
        (matrixLinearDef_184.1 g r M M' L L' d _ (polynomialRingsDef_452 i.castSucc) _ _))
      rintro _ ⟨a, a', rfl⟩
      rw [← div_div_div_cancel_right₀ (hp i.castSucc).2]
      exact div_mem (m1 i a') (m1 i a)
    have t := polynomialRingsDef_452 (Fin.last j)
    have tV := (hp (Fin.last j)).1
    have r1 : matrixLinearDef_510 M V ≤ artinGaloisDef_56 K₁ (co M' (p (Fin.last j))) :=
      (((k.hRK _ _ K₁ _ _ (supp_abs_ne_lem coreArithmeticDef_2492 t) (supp_abs_ne_lem coreArithmeticDef_2492 t)).1 c₀ (hp _).2 _).2 ⟨I, core_arithmetic_le_lem_4728⟩).trans
        (artin_galois_le_lem_2340 k.hRK (supp_abs_ne_lem mb' t) (supp_abs_ne_lem coreArithmeticDef_2492 t) (artin_galois_prop_lem_1224 fun c₀ c => ⟨_, _, by rw [hι, hι]⟩))
    generalize p (Fin.last j) = T at t tV r1
    let Z := fun 𝔥 : Lie (g * j + g + (r * j + r)) => abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) {T' | ConvexMeasureNs1540 𝔥 (zmodDef_96 s T')}
    have : ∀ 𝔥, ∃ u : Finset ℂ, F.Closed2 (absDef_574 g r) (F.polynomial_rings_iff_lem_218 (co M)) (Z 𝔥) →
        F.Closed2 (absDef_574 g r) (F.IsMvpolyPolyCoeffExistsPred32 (co M) (Subfield.closure (u : Set ℂ))) (Z 𝔥) := fun 𝔥 => by
      by_cases h : F.Closed2 (absDef_574 g r) (F.polynomial_rings_iff_lem_218 (co M)) (Z 𝔥)
      · exact ((G.f.val_fld_1230 _ _ _ _).1 _ h).1.imp fun _ x _ => x
      · exact ⟨∅, fun x => absurd x h⟩
    choose u hu using this
    have := submodule_eq_lem_148 (g * j + g + (r * j + r))
    obtain ⟨K', linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := sum_eq_lem_12 K₁ (⋃ 𝔥, (u 𝔥 : Set ℂ)) c₁ (Set.countable_iUnion fun _ => Finset.countable_toSet _)
    obtain ⟨core_arithmetic_le_lem_1694, y2, -⟩ := L'.gen r K₁ a₁ T t
    obtain ⟨T', t1, t2⟩ := (G.f.val_fld_3504 _ _ _ _ _ prop_fld_1252).1 _ K' core_arithmetic_le_lem_1694 linear_recurrence_eq_lem_320
    have matrix_linear_le_lem_2088 : T' ∈ V := abs_eq_lem_836 (polynomial_rings_prop_lem_1004 k₁ coreArithmeticDef_800) tV ⟨t1.1, fun f h => t1.2 f (artin_galois_subset_lem_42 ι hι K₁ h)⟩
    obtain ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, -⟩ := L.gen r K' linear_recurrence_eq_lem_844 T' t1.1
    have r2 : matrixLinearDef_510 M V ≤ matrixLinearDef_510 M (artin_galois_eq_lem_88 M K' T') := by
      rw [matrix_linear_ne_zero_lem_38]
      refine r1.trans (y2.ge.trans (((G.f.val_fld_2810 _ _ _ (G.f.val_fld_4112 _ _ _ _ _ prop_fld_1252).1).2.2.2.1 _ _ t2).trans
        ((L'.gen r K' linear_recurrence_eq_lem_844 T' t1.1).2.1.le.trans (artin_galois_le_lem_2340 k.hRK (supp_abs_ne_lem coreArithmeticDef_2492 t1.1) (supp_abs_ne_lem mb' t1.1) fun c c' =>
          artin_galois_prop_lem_86 (sup_le_sup_right (artin_galois_le_lem_1376 K') _) (matrixLinearDef_184.1 g r M M' L L' d _ t1.1 c c')))))
    have coreArithmeticDef_2818 : artin_galois_eq_lem_88 M K' T' = V := by_contra fun h => absurd ((polynomial_rings_not_lem_24 _ matrix_linear_mem_lem_1776).2 V hV
      ((abs_eq_lem_836 (polynomial_rings_prop_lem_1004 (k₁.trans linear_recurrence_eq_lem_486) coreArithmeticDef_800) matrix_linear_le_lem_2088).ssubset_of_ne h)) (not_lt.2 r2)
    obtain ⟨𝔨, f1, f2, linear_recurrence_eq_lem_228⟩ := fb _ _ g r s hs T' t1.1
    have linear_recurrence_eq_lem_836 := hn 𝔨 T' f1 (coreArithmeticDef_2818.superset.trans (abs_eq_lem_836 (K := K') (by
      rw [f2]
      exact polynomial_rings_prop_lem_1004 (Subfield.closure_le.2 ((Set.subset_iUnion (fun 𝔥 => (u 𝔥 : Set ℂ)) _).trans linear_recurrence_eq_lem_500))
        (hu _ (by have := cont_eq_lem_72 r 𝔨 T' f1; rwa [f2] at this))) (artin_galois_mem_lem_1248 _ (matrix_linear_mem_lem_1500 _ t1.1))))
    have mvpoly_poly_le_lem_86 : ∀ {x : ArtinGaloisNs1088 (g + r)}, x ∈ absDef_574 g r → zmodDef_96 s x ∈ absDef_574 (g * j + g) (r * j + r) := fun h =>
      ((l.val_fld_366 _ _ g r).1 _ _).1.2 ⟨hs, h⟩
    have L2 : MatrixLinearNs2280 (g * j + g) M' := h_step_hyp_24636 (j + 1) le_rfl
    have ad := ((l.val_fld_3830 _ _).2.2 _ (mvpoly_poly_le_lem_86 t)).1
    obtain ⟨-, complexAnalyticDef_38, complexAnalyticDef_128⟩ := L2.polynomial_rings_eq_lem_4332 _ _ _ ad
    obtain ⟨π₁, π₂, e, -⟩ := (b.hB1 g r).2 (g * j) (r * j) M'
    obtain ⟨c, hc⟩ := Function.ne_iff.1 (supp_abs_ne_lem (b.val_fld_5832 _ _ M' _ _ (h_step_hyp_24636 j (Nat.le_succ j)).good) hs)
    have complexAnalyticDef_66 := abs_eq_lem_836 complexAnalyticDef_128 (artin_galois_mem_lem_1248 _ (matrix_linear_mem_lem_1500 _ (mvpoly_poly_le_lem_86 t))) (show zmodDef_96 s T' ∈ _ from ⟨mvpoly_poly_le_lem_86 t1.1, by
      rintro _ ⟨m, P, h1, h2, rfl⟩ z
      have ev : ∀ x ∈ absDef_574 g r, eval (co M' x) (bind₁ (fun i => C (co M' s (π₁ i) / co M' s c) * X (π₂ i)) P) =
          (co M' s c)⁻¹ ^ m * eval (co M' (zmodDef_96 s x)) P := fun x h => by
        rw [matrix_linear_eq_lem_13820, ← artin_galois_eq_zero_of_mvpoly_poly_lem_26 h1]
        refine congrArg (eval · P) (funext fun i => ?_)
        rw [map_mul, eval_C, eval_X, Pi.smul_apply, e s hs x h, smul_eq_mul]
        ring
      have := t1.2 _ ⟨_, _, h1.aeval _ fun i => isHomogeneous_C_mul_X (co M' s (π₁ i) / co M' s c) (π₂ i),
        artin_galois_prop_of_mvpoly_poly_lem_398 (fun a => artin_galois_le_lem_1376 K₁ (h2 a)) _ fun i => (mvpoly_poly_eq_lem_490 (log_sum_prod_exists_lem _ _)).mul (mvpoly_poly_mem_lem_214 _ _), rfl⟩
        ((ev T t).trans (mul_eq_zero_of_right _ z))
      exact (mul_eq_zero.1 ((ev T' t1.1).symm.trans this)).resolve_left (pow_ne_zero _ (inv_ne_zero hc))⟩)
    have h_le_hyp_11112 := (L2.gen _ F.AlgebraicNumbers inferInstance _ (mvpoly_poly_le_lem_86 t1.1)).2.2 {zmodDef_96 s T'} rfl
      (Set.singleton_subset_iff.2 (artin_galois_mem_lem_1320 _ _ (mvpoly_poly_le_lem_86 t1.1)))
    have mvpolyPolyDef_388 := Nat.sInf_le (s := {m | ∃ S, TensorLiouvilleNs24 M' S ∧ {zmodDef_96 s T'} ⊆ S ∧ matrixLinearDef_510 M' S = m}) (m := sd (zmodDef_96 s T))
      ⟨_, ⟨_, _, ad, submodule_le_lem_46 l _, rfl⟩, Set.singleton_subset_iff.2 complexAnalyticDef_66, complexAnalyticDef_38⟩
    rw [polynomial_rings_prop_lem_664, F.defect, sub_left_inj, Nat.cast_inj] at h_le_hyp_11112
    rw [h_le_hyp_11112, linear_recurrence_eq_lem_228] at mvpolyPolyDef_388
    rw [Nat.succ_mul]
    exact (Nat.add_le_add i0 linear_recurrence_eq_lem_836).trans mvpolyPolyDef_388

end OptimalSubvarieties.MatrixLinearNs192.AbelianHeightsNs112
