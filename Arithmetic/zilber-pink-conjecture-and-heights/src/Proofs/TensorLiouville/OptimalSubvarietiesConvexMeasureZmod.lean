import Proofs.TensorLiouville.OptimalSubvarietiesMatrixLinearNs1690

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex MatrixLinearNs2372 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

section
variable {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {K : Subfield ℂ} {𝒰 : Ultrafilter ℕ}
theorem convex_measure_prop_of_zmod_lem_308 (θ : A → κ → ℂ) (c₀ : κ) (a : A) : F.linear_recurrence_le_lem θ c₀ a = (θ a c₀)⁻¹ • θ a := by
  ext c; simp [F.linear_recurrence_le_lem, div_eq_inv_mul]
theorem tensor_liouville_exists_of_mvpoly_poly_lem {𝒯 : Finset (Finset κ)} (hm : F.ArtinGaloisNs80 X θ 𝒯) (hd : F.IsMvpolyPolySubmoduleEqZeroPred θ F.AlgebraicNumbers X) {x : κ → ℂ} {c₀ : κ}
    (h1 : x c₀ = 1) (hT : ∃ T ∈ 𝒯, ∏ i ∈ T, x i ≠ 0) (hr : ∀ k (P : MvPolynomial κ ℂ), P.IsHomogeneous k →
      Over F.AlgebraicNumbers P → (∀ τ ∈ X, eval (θ τ) P = 0) → eval x P = 0) : ∃ q ∈ X, θ q c₀ ≠ 0 ∧ F.linear_recurrence_le_lem θ c₀ q = x := by
  obtain ⟨q, hq, s, hs, e⟩ := hm.image x (fun h => by simp [h] at h1) hT fun k P hP h0 => by
    refine Submodule.span_induction (p := fun Q _ => eval x Q = 0) (fun Q h => hr k Q h.1 h.2.1 h.2.2) (map_zero _)
      (fun _ _ _ _ a b => by rw [map_add, a, b, add_zero]) (fun c _ _ a => by rw [smul_eval, a, mul_zero]) (hd k P hP h0)
  have h2 : s * θ q c₀ = 1 := by rw [← h1, e]; rfl
  refine ⟨q, hq, right_ne_zero_of_mul_eq_one h2, ?_⟩
  rw [convex_measure_prop_of_zmod_lem_308, e, (eq_inv_of_mul_eq_one_left h2)]
theorem mvpoly_poly_prod_iff_lem {σ : Type} (K : Subfield ℂ) (T : Finset σ) : Over K (∏ i ∈ T, MvPolynomial.X i : MvPolynomial σ ℂ) :=
  schemes_curves_iff_lem.2 ⟨∏ i ∈ T, MvPolynomial.X i, by simp⟩
theorem ArtinGaloisNs3122.matrix_linear_ne_zero_of_matrix_lem_2 {x : ℕ → κ → ℂ} {ξ : κ → ℂ} (h : ArtinGaloisNs3122 K 𝒰 x ξ) {P : MvPolynomial κ ℂ} (hP : Over K P) :
    eval ξ P ≠ 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), eval (x m) P ≠ 0 := by
  rw [Ne, h P hP]; exact Ultrafilter.eventually_not.symm
theorem tensor_liouville_exists_of_prod_lem {𝒯 : Finset (Finset κ)} (hm : F.ArtinGaloisNs80 X θ 𝒯) (hd : F.IsMvpolyPolySubmoduleEqZeroPred θ F.AlgebraicNumbers X) (hK : F.AlgebraicNumbers ≤ K) {p : ℕ → A}
    (hp : ∀ m, p m ∈ X) {c₀ : κ} {T : Finset κ} (hT : T ∈ 𝒯)
    (ev : ∀ᶠ m in (𝒰 : Filter ℕ), θ (p m) c₀ ≠ 0 ∧ ∏ i ∈ T, θ (p m) i ≠ 0) {ξ : κ → ℂ}
    (h : ArtinGaloisNs3122 K 𝒰 (fun m => F.linear_recurrence_le_lem θ c₀ (p m)) ξ) : ∃ q ∈ X, θ q c₀ ≠ 0 ∧ F.linear_recurrence_le_lem θ c₀ q = ξ := by
  refine tensor_liouville_exists_of_mvpoly_poly_lem hm hd ?_ ⟨T, hT, ?_⟩ fun k P a b c => (h P fun m => hK (b m)).2 (Eventually.of_forall fun m => ?_)
  · have := (h (MvPolynomial.X c₀ - 1) (schemes_curves_iff_lem.2 ⟨MvPolynomial.X c₀ - 1, by simp⟩)).2
      (ev.mono fun m y => by simp [F.linear_recurrence_le_lem, y.1])
    simpa [sub_eq_zero] using this
  · have := (h.matrix_linear_ne_zero_of_matrix_lem_2 (mvpoly_poly_prod_iff_lem K T)).2 (ev.mono fun m y => by
      simp only [map_prod, eval_X, F.linear_recurrence_le_lem]
      exact Finset.prod_ne_zero_iff.2 fun i hi => div_ne_zero (Finset.prod_ne_zero_iff.1 y.2 i hi) y.1)
    simpa only [map_prod, eval_X] using this
  · simp only [convex_measure_prop_of_zmod_lem_308, artin_galois_eq_zero_of_mvpoly_poly_lem_26 a, c _ (hp m), mul_zero]
theorem prod_eventually_lem [Fintype κ] {𝒯 : Finset (Finset κ)} (hm : F.ArtinGaloisNs80 X θ 𝒯) (𝒰 : Ultrafilter ℕ) {p : ℕ → A} (hp : ∀ m, p m ∈ X) :
    ∃ c₀, ∃ T ∈ 𝒯, ∀ᶠ m in (𝒰 : Filter ℕ), θ (p m) c₀ ≠ 0 ∧ ∏ i ∈ T, θ (p m) i ≠ 0 := by
  obtain ⟨c₀, -, h1⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (P := fun c m => θ (p m) c ≠ 0)
    Set.finite_univ).1 (Eventually.of_forall fun m => (Function.ne_iff.1 (hm.ne _ (hp m))).imp fun _ h => ⟨trivial, h⟩)
  obtain ⟨T, hT, h2⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (P := fun T m => ∏ i ∈ T, θ (p m) i ≠ 0)
    𝒯.finite_toSet).1 (Eventually.of_forall fun m => hm.polynomial_rings_prop_of_mvpoly_poly_lem_412 _ (hp m))
  exact ⟨c₀, T, hT, h1.and h2⟩
theorem tensor_liouville_iff_of_mvpoly_poly_lem_4 {κ' : Type} {p : ℕ → A} {q : A} {c₀ : κ} (h : ArtinGaloisNs3122 K 𝒰 (fun m => F.linear_recurrence_le_lem θ c₀ (p m)) (F.linear_recurrence_le_lem θ c₀ q))
    (h0 : θ q c₀ ≠ 0) {P : MvPolynomial κ' ℂ} {k : ℕ} (hP : P.IsHomogeneous k) (o : Over K P) (π : κ' → κ)
    {t : κ' → ℂ} (ht : ∀ i, t i ∈ K) : eval (fun i => θ q (π i) * t i) P = 0 ↔
      ∀ᶠ m in (𝒰 : Filter ℕ), eval (fun i => θ (p m) (π i) * t i) P = 0 := by
  have e : ∀ a, θ a c₀ ≠ 0 → (eval (fun i => F.linear_recurrence_le_lem θ c₀ a (π i) * t i) P = 0 ↔ eval (fun i => θ a (π i) * t i) P = 0) :=
    fun a ha => by
      have : (fun i => F.linear_recurrence_le_lem θ c₀ a (π i) * t i) = (θ a c₀)⁻¹ • fun i => θ a (π i) * t i := by
        ext i; simp only [F.linear_recurrence_le_lem, Pi.smul_apply, smul_eq_mul]; ring
      rw [this, artin_galois_eq_zero_of_mvpoly_poly_lem_26 hP, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero ha))]
  have ev : ∀ᶠ m in (𝒰 : Filter ℕ), θ (p m) c₀ ≠ 0 :=
    ((h.matrix_linear_ne_zero_of_matrix_lem_2 (mvpoly_poly_mem_lem_214 K c₀)).1 (by simp [F.linear_recurrence_le_lem, h0])).mono fun m y z => by simp [F.linear_recurrence_le_lem, z] at y
  have := h.polynomial_rings_eq_lem_4 (fun i => MvPolynomial.X (π i) * C (t i)) (fun i => (mvpoly_poly_mem_lem_214 K _).mul (mvpoly_poly_eq_lem_490 (ht i))) P o
  simp only [map_mul, eval_X, eval_C] at this
  rw [← e q h0, this]
  exact eventually_congr (ev.mono fun m y => e _ y)
theorem core_arithmetic_exists_lem_676 {𝓕 : Set (A → ℂ)} (hN : F.ArtinGaloisStruct628 X 𝓕) {T : Set (A → ℂ)} (hT : T ⊆ 𝓕) :
    ∃ s ⊆ T, s.Finite ∧ ∀ τ ∈ X, (∀ f ∈ s, f τ = 0) → ∀ f ∈ T, f τ = 0 := by
  obtain ⟨Y, ⟨s, hs, hf, rfl⟩, hm⟩ := hN.wf {Y | ∃ s ⊆ T, s.Finite ∧ Y = {τ ∈ X | ∀ f ∈ s, f τ = 0}}
    ⟨_, ∅, Set.empty_subset _, Set.finite_empty, rfl⟩ (by rintro _ ⟨s, hs, -, rfl⟩; exact ⟨s, hs.trans hT, rfl⟩)
  refine ⟨s, hs, hf, fun τ h h' f hf' => ?_⟩
  have := hm (y := {τ ∈ X | ∀ f' ∈ insert f s, f' τ = 0}) ⟨_, Set.insert_subset hf' hs, hf.insert f, rfl⟩
    fun τ h => ⟨h.1, fun f' h' => h.2 f' (Or.inr h')⟩
  exact (this ⟨h, h'⟩).2 f (Or.inl rfl)
end

theorem tensor_liouville_eq_lem_698 (G : PolynomialRingsStruct232) (k : CoreArithmeticStruct312) (b : IsFinrankExistsPred178) : IsMatrixLinearExistsPred488 := by
  intro g r M c 𝒯 hg K 𝒰 p hK hQ hp
  obtain ⟨⟨h_step_hyp_59978, hm⟩, hd⟩ := b.val_fld_2890 g r M c 𝒯 hg
  refine ⟨fun p' hp' => ?_, fun 𝔲 D => ⟨fun q hq c₀ h0 h => ⟨hq, fun f hf => ?_⟩, fun q h => ⟨?_, fun q' h' => h.artin_galois_eq_lem_1960 h'⟩⟩⟩
  · obtain ⟨c₀, T, hT, ev⟩ := prod_eventually_lem hm 𝒰 hp
    obtain ⟨h_step_hyp_55408, T', hT', matrix_linear_ne_zero_of_mvpoly_poly_lem_16⟩ := prod_eventually_lem hm 𝒰 hp'
    obtain ⟨ξ, hξ⟩ := (k.val_fld_2644 _ K 𝒰 (fun m => Sum.elim (F.linear_recurrence_le_lem (co M) c₀ (p m)) (F.linear_recurrence_le_lem (co M) h_step_hyp_55408 (p' m))) hK).1
    obtain ⟨q, a1, a2, a3⟩ := tensor_liouville_exists_of_prod_lem hm hd hQ hp hT ev (hξ.comp Sum.inl)
    obtain ⟨q', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := tensor_liouville_exists_of_prod_lem hm hd hQ hp' hT' matrix_linear_ne_zero_of_mvpoly_poly_lem_16 (hξ.comp Sum.inr)
    refine ⟨q, a1, q', mvpoly_poly_eq_lem_1986, c₀, h_step_hyp_55408, a2, polynomial_rings_eq_lem_4406, ?_⟩
    rw [a3, polynomial_rings_eq_lem_3516]
    convert hξ using 1
    ext (_ | _) <;> rfl
  · obtain ⟨e, P, h1, h2, rfl⟩ := ((b.val_fld_6416 g r M c 𝒯 hg 𝔲 D).2.1 K).1 hf
    simpa using tensor_liouville_iff_of_mvpoly_poly_lem_4 h h0 h1 h2 id (t := fun _ => 1) fun _ => K.one_mem
  · obtain ⟨s, s1, s2, witt_subspace_eq_lem_2272⟩ := core_arithmetic_exists_lem_676 (D.polynomial_rings_prop_lem_686 G) (T := {f ∈ F.IsMvpolyPolyCoeffExistsPred32 D.θ K | f q = 0})
      fun f hf => artin_galois_subset_lem_62 _ (Set.subset_univ _) hf.1
    exact ((eventually_all_finite s2).2 fun f hf => (h.2 f (s1 hf).1).1 (s1 hf).2).mono fun m y =>
      ⟨hp m, fun f hf h0 => witt_subspace_eq_lem_2272 _ (hp m) y f ⟨hf, h0⟩⟩

theorem tensor_liouville_exists_lem_94 (s : Finset ℂ) : ∃ (n : ℕ) (κ : Fin n → ℂ) (K : Subfield ℂ), AlgebraicIndependent ℚ κ ∧
    IsAlgClosed K ∧ Countable K ∧ (∀ j, κ j ∈ K) ∧ (∀ t ∈ K, IsAlgebraic (Subfield.closure (Set.range κ)) t) ∧
    (s : Set ℂ) ⊆ K := by
  obtain ⟨I, hI⟩ := (AlgebraicIndependent.matroid ℚ ℂ).exists_isBasis (s : Set ℂ) (Set.subset_univ _)
  obtain ⟨h1, h2, h3⟩ := AlgebraicIndependent.matroid_isBasis_iff.1 hI
  have := (s.finite_toSet.subset h2).fintype
  let e := (Fintype.equivFin I).symm
  have hr : Set.range (fun j => (e j : ℂ)) = I := by
    rw [show (fun j => (e j : ℂ)) = Subtype.val ∘ e from rfl, Set.range_comp, e.range_eq_univ]; simp
  have hc : Countable (Subfield.closure I) := by
    rw [← Cardinal.mk_le_aleph0_iff]
    exact (Subfield.cardinalMk_closure_le_max I).trans (max_le Cardinal.mk_le_aleph0 le_rfl)
  have hs : ∀ x ∈ Algebra.adjoin ℚ I, x ∈ Subfield.closure I := fun x hx =>
    Algebra.adjoin_induction (fun x h => Subfield.subset_closure h) (fun q => SubfieldClass.ratCast_mem _ q)
      (fun _ _ _ _ => add_mem) (fun _ _ _ _ => mul_mem) hx
  refine ⟨_, fun j => e j, (algebraicClosure (Subfield.closure I) ℂ).toSubfield, h1.comp e e.injective,
    (algebraicClosure.isAlgClosure _ ℂ).isAlgClosed,
    ((Algebraic.countable (Subfield.closure I) ℂ).mono fun _ h => mem_algebraicClosure_iff.1 h).to_subtype,
    fun j => mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨_, Subfield.subset_closure (e j).2⟩ : Subfield.closure I)),
    fun t ht => by rw [hr]; exact mem_algebraicClosure_iff.1 ht, fun t ht => mem_algebraicClosure_iff.2 ?_⟩
  obtain ⟨P, hP, h⟩ := h3 t ht
  let f : Algebra.adjoin ℚ I →+* Subfield.closure I := (Algebra.adjoin ℚ I).val.toRingHom.codRestrict _ fun x => hs x x.2
  have hf : Function.Injective f := fun a b e => Subtype.ext (congrArg Subtype.val e :)
  exact ⟨P.map f, (Polynomial.map_ne_zero_iff hf).2 hP, by rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact h⟩

theorem tensor_liouville_eq_lem_862 (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (b : IsFinrankExistsPred178) (witt_tendsto_eq_lem : IsMatrixLinearExistsPred488) (em : ArtinGaloisStruct224) : IsMatrixLinearEqPred322 := by
  intro cls st artin_galois_eq_zero_lem_818 g
  refine ConvexMeasureNs412.mono (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (b.val_fld_284 g) (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (b.val_fld_5882 g) (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (b.val_fld_5582 g) (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (em g) (artin_galois_eq_zero_lem_818 g))))) ?_
  rintro M hM ⟨⟨c, 𝒯, hg⟩, mu, al, em, core⟩ r 𝔲 D V hV hc
  by_contra hinf
  have hs : D.Spec := (al r 𝔲 D).1
  obtain ⟨s, norm_sum_le_lem_88⟩ := ((G.f.val_fld_1230 _ _ (absDef_574 g r) D.θ).1 V hV.1).1
  obtain ⟨n, κ, K, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_372, core_arithmetic_le_of_matrix_zmod_lem⟩ := tensor_liouville_exists_lem_94 s
  have coreArithmeticDef_800 : F.Closed2 (absDef_574 g r) (F.IsMvpolyPolyCoeffExistsPred32 D.θ K) V := polynomial_rings_prop_lem_1004 (Subfield.closure_le.2 core_arithmetic_le_of_matrix_zmod_lem) norm_sum_le_lem_88
  have VX : V ⊆ absDef_574 g r := by obtain ⟨T, -, rfl⟩ := coreArithmeticDef_800; exact fun _ h => h.1
  have BinaryPolynomial := G.f.val_fld_3504 _ _ _ D.θ D.𝒯 D.model
  have core_arithmetic_eq_lem_23704 := b.val_fld_6416 g r M c 𝒯 hg
  have sub : ∀ T ∈ absDef_574 g r, F.Subvariety (absDef_574 g r) D.polynomial_rings_iff_lem_218 (D.core_arithmetic_eq_lem_236 K T) := fun T hT => (BinaryPolynomial.2 (core_arithmetic_eq_lem_23704 𝔲 D).1 K linear_recurrence_eq_lem_500 T hT).1
  let W := Set.Infinite.natEmbedding _ hinf
  have opt : ∀ m, ∀ T ∈ V, (W m).1 ⊆ D.core_arithmetic_eq_lem_236 K T → D.tensorLiouvilleDef_90 (D.core_arithmetic_eq_lem_236 K T) ≤ D.tensorLiouvilleDef_90 (W m).1 → (W m).1 = D.core_arithmetic_eq_lem_236 K T :=
    fun m T hT h1 h2 => by
      by_contra coeff_ne_zero_of_val_lem
      exact absurd ((W m).2.2.2 _ (sub T (VX hT)) (h1.ssubset_of_ne coeff_ne_zero_of_val_lem) (abs_eq_lem_836 coreArithmeticDef_800 hT)) (not_lt.2 h2)
  choose p p1 p2 using fun m => BinaryPolynomial.1 (W m).1 K (W m).2.1 (Set.countable_coe_iff.1 linear_recurrence_eq_lem_320)
  have polynomial_rings_eq_lem_934 : ∀ m, p m ∈ V := fun m => (W m).2.2.1 (p1 m)
  have hp : ∀ m, p m ∈ absDef_574 g r := fun m => VX (polynomial_rings_eq_lem_934 m)
  have h_step_hyp_40694 : ∀ m, (W m).1 = D.core_arithmetic_eq_lem_236 K (p m) := fun m => opt m _ (polynomial_rings_eq_lem_934 m) (p2 m) (by
    have e1 : D.tensorLiouvilleDef_90 (W m).1 = D.matrixLinearDef_510 (D.coreArithmeticDef_62 (p m)) - D.matrixLinearDef_510 (W m).1 :=
      ((G.f.val_fld_6206 _ _ _ D.θ D.𝒯 _ _ _ _ D.model hs).2.1 K linear_recurrence_eq_lem_500 _ (hp m)).2 _ (p1 m) (p2 m)
    have e2 : D.matrixLinearDef_510 (W m).1 ≤ D.matrixLinearDef_510 (D.core_arithmetic_eq_lem_236 K (p m)) := D.tensor_liouville_le_lem_152 G (p2 m)
    rw [e1, TensorLiouvilleNs16.artin_galois_eq_of_abs_lem_16 G hs K (hp m)]
    omega)
  have pl := witt_tendsto_eq_lem g r M c 𝒯 hg K (hyperfilter ℕ) p linear_recurrence_eq_lem_320 (artin_galois_le_lem_1376 K) hp
  obtain ⟨q₀, hq₀, h_step_hyp_54818, -, c₀, h_le_hyp_4112, n0, -, h_step_hyp_59436⟩ := pl.1 p hp
  have core_arithmetic_eq_lem_19886 : ArtinGaloisNs3122 K (hyperfilter ℕ) (fun m => F.linear_recurrence_le_lem (co M) c₀ (p m)) (F.linear_recurrence_le_lem (co M) c₀ q₀) := h_step_hyp_59436.comp Sum.inl
  have h_eq_hyp_1686 := ((pl.2 𝔲 D).1 q₀ hq₀ c₀ n0 core_arithmetic_eq_lem_19886).convex_measure_mem_lem_12 coreArithmeticDef_800 (Eventually.of_forall polynomial_rings_eq_lem_934)
  let φ : MatrixLinearNs1734 r ℚ →ₗ[ℚ] MatrixLinearNs1734 (r + n) ℚ :=
    { toFun := fun S => (convex_measure_eq_zero_lem_18 r n)ᵀ * S * convex_measure_eq_zero_lem_18 r n
      map_add' := fun _ _ => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ => by simp }
  have hu : ∀ S', S' ∈ 𝔲.map φ ↔ ∃ S ∈ 𝔲, S' = (convex_measure_eq_zero_lem_18 r n)ᵀ * S * convex_measure_eq_zero_lem_18 r n := fun S' =>
    ⟨fun ⟨S, a, e⟩ => ⟨S, a, e.symm⟩, fun ⟨S, a, e⟩ => ⟨S, a, e.symm⟩⟩
  obtain ⟨𝔮, T₀, a1, a2, a3, polynomial_rings_le_lem_1128⟩ := (st _ _ _ _ _ hc D.symm).2.2.2 n _ hu
  obtain ⟨D'⟩ := mu (r + n) _ (tensor_liouville_mem_lem_50 l a2 a1.2.1)
  obtain ⟨γ, hγ, artin_galois_le_lem_2152⟩ := polynomial_rings_le_lem_1128 q₀ ⟨h_eq_hyp_1686, hq₀⟩
  have hq := polynomial_rings_mem_lem_578 G l (tensor_liouville_eq_lem_816 l hγ) hq₀
  obtain ⟨t, t0, measurableDef_2⟩ := (((b.val_fld_5832 g r M c 𝒯 hg).mem γ).1 hγ).2 q₀ hq₀
  generalize arithmeticAction γ.1 q₀ = q at artin_galois_le_lem_2152 hq measurableDef_2
  have n1 : co M q c₀ ≠ 0 := by rw [measurableDef_2]; exact mul_ne_zero t0 n0
  have coreArithmeticDef_1504 : F.linear_recurrence_le_lem (co M) c₀ q₀ = F.linear_recurrence_le_lem (co M) c₀ q := by
    ext i; simp only [F.linear_recurrence_le_lem, measurableDef_2, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ t0]
  rw [coreArithmeticDef_1504] at core_arithmetic_eq_lem_19886
  have lim := (pl.2 𝔲 D).1 q hq c₀ n1 core_arithmetic_eq_lem_19886
  have hw : ∀ (k : ℕ) j, ∃ w, ex (w / 2) = κ j + k := fun k j => by
    have h0 : κ j + k ≠ 0 := fun h => linear_recurrence_eq_lem_486.transcendental j (by
      rw [eq_neg_of_add_eq_zero_left h]; exact (isAlgebraic_nat k).neg)
    refine ⟨Complex.log (κ j + k) / (Real.pi * I), ?_⟩
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [ex, ← Complex.exp_log h0, Complex.exp_log h0]
    convert Complex.exp_log h0 using 2
    field_simp
  choose w hw using hw
  obtain ⟨e1, e2⟩ := em r 𝔲 D n _ D' κ hu linear_recurrence_eq_lem_486 K w linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_844 linear_recurrence_eq_lem_372 hw
  obtain ⟨k, hk⟩ := (e2 q hq).2
  obtain ⟨π, τ, h_step_hyp_50132, h_step_hyp_3768⟩ := e1 k
  have lim' : D'.MatrixLinearNs2860 F.AlgebraicNumbers (hyperfilter ℕ) (fun m => IsCoreArithmeticEqPred10 (p m) (w k)) (IsCoreArithmeticEqPred10 q (w k)) := ⟨(h_step_hyp_3768 q hq).1, fun f hf => by
    obtain ⟨e, P, h1, h2, rfl⟩ := ((b.val_fld_6416 g (r + n) M c 𝒯 hg _ D').2.1 F.AlgebraicNumbers).1 hf
    have x := tensor_liouville_iff_of_mvpoly_poly_lem_4 core_arithmetic_eq_lem_19886 n1 h1 (fun m => artin_galois_le_lem_1376 K (h2 m)) π h_step_hyp_50132
    simp only [funext (h_step_hyp_3768 q hq).2, fun m => funext (h_step_hyp_3768 _ (hp m)).2]
    exact x⟩
  have cS := TensorLiouvilleNs16.tensor_liouville_prop_lem_214 G (al _ _ D').1 (⟨𝔮, T₀, a1, a2, rfl⟩ : D'.PolynomialRingsNs272 _)
  have key := core _ _ D' _ _ _ (fun m => (h_step_hyp_3768 _ (hp m)).1) lim'
    ((st _ _ _ _ _ a3 D'.symm).1 _ (abs_eq_lem_836 cS (artin_galois_mem_lem_1248 _ (a1.artin_galois_iff_lem_678.2 (artin_galois_le_lem_2152 _)))))
  have IsConvexMeasureLePred102 : ∀ T ∈ absDef_574 g r, D.matrixLinearDef_510 (D.core_arithmetic_eq_lem_236 K T) = artinGaloisDef_56 K (D.θ T) := fun T hT => (((core_arithmetic_eq_lem_23704 𝔲 D).2.1 K).2.2 T hT).2.2.1 linear_recurrence_eq_lem_500
  have fin : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), (W m).1 = D.core_arithmetic_eq_lem_236 K q := by
    filter_upwards [key, ((pl.2 𝔲 D).2 q lim).1] with m x y
    refine opt m q (lim.convex_measure_mem_lem_12 coreArithmeticDef_800 (Eventually.of_forall polynomial_rings_eq_lem_934)) (by rw [h_step_hyp_40694]; exact abs_eq_lem_836 (core_arithmetic_mem_lem_608 _ _ _ _) y) ?_
    rw [finrank_eq_lem_272 G l (al _ _ D') (h_step_hyp_3768 q hq).1, finrank_eq_lem_272 G l (al _ _ D') (h_step_hyp_3768 _ (hp m)).1] at x
    obtain ⟨core_arithmetic_le_lem_1694, -⟩ := (e2 q hq).1 k
    obtain ⟨y2, h_val_hyp_172⟩ := (e2 _ (hp m)).1 k
    have IsWittSubspaceLtPred50 := TensorLiouvilleNs16.finrank_eq_lem_24 l (al r 𝔲 D) hq
    have h_eventually_hyp_96 := TensorLiouvilleNs16.finrank_eq_lem_24 l (al r 𝔲 D) (hp m)
    rw [h_step_hyp_40694, TensorLiouvilleNs16.artin_galois_eq_of_abs_lem_16 G hs K hq, TensorLiouvilleNs16.artin_galois_eq_of_abs_lem_16 G hs K (hp m), IsConvexMeasureLePred102 q hq, IsConvexMeasureLePred102 _ (hp m)]
    omega
  refine Set.Finite.notMem_hyperfilter (Set.Subsingleton.finite fun m hm m' hm' => ?_) fin
  exact W.injective (Subtype.ext (hm.trans hm'.symm))
end OptimalSubvarieties
