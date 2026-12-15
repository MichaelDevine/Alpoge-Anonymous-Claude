import Proofs.WittSubspace.WittSubspaceNs972WeightPrime202

open scoped BigOperators
noncomputable section

namespace ExplicitBounds.WittSubspaceNs972

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

def primeDef_100 {σ ι : Type} (n : ℕ) (e : σ → ι) (v : ConvexMeasureNs106 fun _ : σ => n) : ConvexMeasureNs106 fun _ : ι => n :=
  ⟨(e v.1.1, v.1.2), v.2⟩

private theorem inj_prop_lem_20 {σ ι : Type} {n : ℕ} {e : σ → ι} (he : Function.Injective e) :
    Function.Injective (primeDef_100 n e) := fun v w h => by
  have h₁ := congrArg (fun u : ConvexMeasureNs106 fun _ : ι => n => u.1.1) h
  have h₂ := congrArg (fun u : ConvexMeasureNs106 fun _ : ι => n => u.1.2) h
  exact Subtype.ext (Prod.ext (he h₁) h₂)

theorem witt_subspace_eq_lem_2562 (p : ℕ) {σ ι : Type} {n : ℕ} (e : σ → ι) (ω : ι → ℝ)
    (a : CombinatoricsGraphNs4 fun _ : σ => n) : deg_ne_lem p ω (Finsupp.mapDomain (primeDef_100 n e) a) = deg_ne_lem p (ω ∘ e) a := by
  simp only [deg_ne_lem, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index
    (h := fun (i : ConvexMeasureNs106 fun _ : ι => n) (c : ℕ) => c • (ω i.1.1 * val_iff_lem_160 p i))
    (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  rfl

theorem supp_exists_of_mvpoly_poly_lem_10 {R : Type} [CommRing R] {σ ι : Type} {n : ℕ}
    {e : σ → ι} (he : Function.Injective e) {A : MvPolynomial (ConvexMeasureNs106 fun _ : σ => n) R}
    {b : CombinatoricsGraphNs4 fun _ : ι => n} (hb : b ∈ (rename (primeDef_100 n e) A).support) :
    ∃ a ∈ A.support, b = Finsupp.mapDomain (primeDef_100 n e) a := by
  classical
  rw [support_rename_of_injective (inj_prop_lem_20 he)] at hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
  exact ⟨a, ha, rfl⟩

section

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {n : ℕ} {σ ι : Type}

theorem matrix_linear_mem_lem_1996 {e : σ → ι} (he : Function.Injective e) (ω : ι → ℝ) (γ : ℝ)
    {A : WittSubspaceNs940.WittMvpolyPolyStruct12 K n σ} (hA : A ∈ IsSubmoduleAbsLePred p _ K (ω ∘ e) γ) : rename (primeDef_100 n e) A ∈ IsSubmoduleAbsLePred
        p _ K ω γ := by
  refine supp_iff_lem_50.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := supp_exists_of_mvpoly_poly_lem_10 he hb
  rw [witt_subspace_eq_lem_2562]
  exact supp_iff_lem_50.1 hA a ha

private theorem matrix_linear_mem_lem_1562 {e : σ → ι} (he : Function.Injective e) (ω : ι → ℝ) (γ : ℝ)
    {A : WittSubspaceNs940.WittMvpolyPolyStruct12 K n σ} (hA : A ∈ IsSubmoduleAbsLePred4 p _ K (ω ∘ e) γ) : rename (primeDef_100 n e) A ∈ IsSubmoduleAbsLePred4
        p _ K ω γ := by
  refine supp_iff_lem_72.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := supp_exists_of_mvpoly_poly_lem_10 he hb
  rw [witt_subspace_eq_lem_2562]
  exact supp_iff_lem_72.1 hA a ha

omit [Fact p.Prime] in
private theorem coeff_eq_lem_950 {R : Type} [CommRing R] (e : σ → ι) (s : σ) (j : ℕ) :
    rename (primeDef_100 n e) ((threeSiteGhzOrWittVar p (fun _ : σ => n) R s).coeff j) =
      (threeSiteGhzOrWittVar p (fun _ : ι => n) R (e s)).coeff j := by
  by_cases hj : j < n
  · simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, hj, ↓reduceDIte]
    exact rename_X _ _
  · simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, hj, ↓reduceDIte, map_zero]

omit [Fact p.Prime] in
private theorem mvpoly_poly_coeff_eq_lem_152 {R R' : Type} [CommRing R] [CommRing R'] (g : R →+* R') (s : σ)
    (j : ℕ) : MvPolynomial.map g ((threeSiteGhzOrWittVar p (fun _ : σ => n) R s).coeff j) =
      (threeSiteGhzOrWittVar p (fun _ : σ => n) R' s).coeff j := by
  by_cases hj : j < n
  · simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, hj, ↓reduceDIte]
    exact map_X _ _
  · simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, hj, ↓reduceDIte, map_zero]

omit [Fact p.Prime] in
theorem witt_subspace_lt_lem_122 (e : σ → ι) : WittSubspaceNs940.matrixLinearDef_40 p K n e = rename (primeDef_100 n e) := by
  refine algHom_ext fun v => ?_
  have core_arithmetic_eq_lem_15176 : v.1.2 < n := v.2
  simp only [WittSubspaceNs940.matrixLinearDef_40, ev, aeval_X, rename_X, threeSiteGhzOrWittVar, WittVector.coeff_mk, core_arithmetic_eq_lem_15176, ↓reduceDIte]
  rfl

omit [Fact p.Prime] in
theorem mvpoly_poly_eq_of_prime_lem_14 {S : Type} [CommRing S] [Algebra K S] (e : σ → ι) (x : ArtinGaloisNs1088 p ι S)
    (A : WittSubspaceNs940.WittMvpolyPolyStruct12 K n σ) : ev K _ x (rename (primeDef_100 n e) A) = ev K _ (x ∘ e) A := by
  simp only [ev, aeval_rename]
  rfl

private theorem witt_eq_lem_22 {κ : Type} (e : σ → ι) (r : ArtinGaloisNs1088 p κ (WittSubspaceNs940.WittMvpolyPolyStruct12 K n σ)) (F :
    WittSubspaceNs940.WittMvpolyPolyStruct12 K n κ) :
    WittSubspaceNs940.matrixLinearDef_40 p K n e (ev K _ r F) =
      ev K _ (fun i => WittVector.map (WittSubspaceNs940.matrixLinearDef_40 p K n e).toRingHom (r i)) F := by
  have key : (WittSubspaceNs940.matrixLinearDef_40 p K n e).comp (ev K (fun _ : κ => n) r) =
      ev K (fun _ : κ => n) fun i =>
        WittVector.map (WittSubspaceNs940.matrixLinearDef_40 p K n e).toRingHom (r i) := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, ev, aeval_X, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key F

private def wittSubspaceDef_662 (e : σ → ι) :
    CoreArithmeticNs16 (WittSubspaceNs940.WittMvpolyPolyStruct12 K n σ)
        (fun _ : σ => n) →+* CoreArithmeticNs16 (WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι) (fun _ : ι => n) :=
  (rename (R := WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι) (primeDef_100 n e)).toRingHom.comp
    (MvPolynomial.map (rename (R := K) (primeDef_100 n e)).toRingHom)

private theorem witt_subspace_eq_lem_1616 (e : σ → ι) (A : WittSubspaceNs940.WittMvpolyPolyStruct12 K n σ) :
    core_arithmetic_eq_of_prime_lem_4 p _ K (rename (primeDef_100 n e) A) = wittSubspaceDef_662 K e (core_arithmetic_eq_of_prime_lem_4 p _ K A) := by
  have h₁ (s : σ) : WittVector.map (wittSubspaceDef_662 K e)
      (ArtinGaloisNs1088.map (C : WittSubspaceNs940.WittMvpolyPolyStruct12 K n σ →+* CoreArithmeticNs16 (WittSubspaceNs940.WittMvpolyPolyStruct12 K n σ)
          (fun _ : σ => n)) (threeSiteGhzOrWittVar p (fun _ : σ => n) K) s) =
      ArtinGaloisNs1088.map (C : WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι →+* CoreArithmeticNs16 (WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι)
          (fun _ : ι => n)) (threeSiteGhzOrWittVar p (fun _ : ι => n) K)
        (e s) := by
    ext j
    simp only [ArtinGaloisNs1088.map, WittVector.map_coeff, wittSubspaceDef_662, RingHom.comp_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_C, rename_C, coeff_eq_lem_950]
  have h₂ (s : σ) : WittVector.map (wittSubspaceDef_662 K e) (threeSiteGhzOrWittVar p
      (fun _ : σ => n) (WittSubspaceNs940.WittMvpolyPolyStruct12 K n σ) s) =
      threeSiteGhzOrWittVar p (fun _ : ι => n) (WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι) (e s) := by
    ext j
    simp only [WittVector.map_coeff, wittSubspaceDef_662, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    rw [mvpoly_poly_coeff_eq_lem_152, coeff_eq_lem_950]
  have key : (core_arithmetic_eq_of_prime_lem_4 p (fun _ : ι => n) K).toRingHom.comp (rename (primeDef_100 n e)).toRingHom =
      (wittSubspaceDef_662 K e).comp (core_arithmetic_eq_of_prime_lem_4 p (fun _ : σ => n) K).toRingHom := by
    refine ringHom_ext (fun r => ?_) (fun v => ?_)
    · simp [wittSubspaceDef_662, core_arithmetic_eq_of_prime_lem_4, ev, MvPolynomial.algebraMap_apply]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X, core_arithmetic_eq_of_prime_lem_4, ev,
        aeval_X]
      rw [← WittVector.map_coeff (wittSubspaceDef_662 K e), Pi.add_apply, Pi.add_apply, map_add, h₁, h₂]
      rfl
  exact DFunLike.congr_fun key A

theorem witt_subspace_eq_of_inj_lem_12 {e : σ → ι} (he : Function.Injective e) (I : CombinatoricsGraphNs4 fun _ : σ => n)
    (A : WittSubspaceNs940.WittMvpolyPolyStruct12 K n σ) :
    WittSubspaceNs940.matrixLinearDef_40 p K n e (D p K I A) = D p K (Finsupp.mapDomain (primeDef_100 n e) I)
        (WittSubspaceNs940.matrixLinearDef_40 p K n e A) := by
  rw [witt_subspace_lt_lem_122]
  change rename (primeDef_100 n e) ((core_arithmetic_eq_of_prime_lem_4 p _ K A).coeff I) = (core_arithmetic_eq_of_prime_lem_4 p _ K (rename (primeDef_100 n e) A)).coeff _
  rw [witt_subspace_eq_lem_1616]
  simp only [wittSubspaceDef_662, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [coeff_rename_mapDomain _ (inj_prop_lem_20 he), coeff_map]
  rfl

omit [Fact p.Prime] in
theorem witt_subspace_eq_of_mvpoly_poly_lem_142 (e : σ → ι) (h : MvPolynomial σ K) :
    WittSubspaceNs940.matrixLinearDef_40 p K n e (IsPolynomialRingsExistsPred102 p _ K h) = IsPolynomialRingsExistsPred102 p _ K (rename e h) := by
  rw [witt_subspace_lt_lem_122]
  have key : (rename (primeDef_100 n e)).comp (IsPolynomialRingsExistsPred102 p (fun _ : σ => n) K) =
      (IsPolynomialRingsExistsPred102 p (fun _ : ι => n) K).comp (rename e) := by
    refine algHom_ext fun s => ?_
    simp only [AlgHom.comp_apply, IsPolynomialRingsExistsPred102, aeval_X, rename_X, map_pow, coeff_eq_lem_950]
  exact DFunLike.congr_fun key h

private theorem witt_subspace_le_of_witt_inj_lem {κ κ' : Type} (e : σ → ι) (e' : κ → κ') (r : ArtinGaloisNs1088 p κ
    (WittSubspaceNs940.WittMvpolyPolyStruct12 K n σ))
    (r' : ArtinGaloisNs1088 p κ' (WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι)) (k : ℕ) (matrix_linear_eq_zero_lem_1192 : Function.Injective e')
    (hr : ∀ i, WittSubspaceNs940.IsCoeffWittLtPred n (WittVector.map (WittSubspaceNs940.matrixLinearDef_40 p K n e).toRingHom (r i)) (r'
        (e' i))) :
    (Arithmetic2.submoduleAbsDef_20 p K n k r).map (WittSubspaceNs940.matrixLinearDef_40 p K n e).toLinearMap ≤ Arithmetic2.submoduleAbsDef_20 p
        K n k r' := by
  rintro _ ⟨_, ⟨F, hF, rfl⟩, rfl⟩
  obtain ⟨hF₁, hF₂⟩ := Submodule.mem_inf.1 hF
  refine ⟨rename (primeDef_100 n e') F, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · exact matrix_linear_mem_lem_1562 p K matrix_linear_eq_zero_lem_1192 1 1 (by rwa [Pi.one_comp])
  · exact matrix_linear_mem_lem_1996 p K matrix_linear_eq_zero_lem_1192 1 k (by rwa [Pi.one_comp])
  · simp only [AlgHom.toLinearMap_apply]
    rw [mvpoly_poly_eq_of_prime_lem_14, witt_eq_lem_22]
    exact congrArg (fun f => aeval f F) (funext fun v => (hr v.1.1 v.1.2 v.2).symm)

end

theorem prime_prop_lem_34 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) :
    WittSubspaceNs940.InjStruct38 p K n := by
  intro σ ι _ _ e he
  refine ⟨fun τ γ A hA => ?_, fun I => ⟨Finsupp.mapDomain (primeDef_100 n e) I, ?_, witt_subspace_eq_of_inj_lem_12 p K he I⟩,
    fun S _ _ x A => by rw [witt_subspace_lt_lem_122]; exact mvpoly_poly_eq_of_prime_lem_14 p K e x A, witt_subspace_eq_of_mvpoly_poly_lem_142 p K e,
    fun e' r r' k matrix_linear_eq_zero_lem_1192 hr => witt_subspace_le_of_witt_inj_lem p K e e' r r' k matrix_linear_eq_zero_lem_1192 hr⟩
  · rw [witt_subspace_lt_lem_122]
    exact matrix_linear_mem_lem_1996 p K he τ γ hA
  · rw [witt_subspace_eq_lem_2562, Pi.one_comp]

end ExplicitBounds.WittSubspaceNs972
