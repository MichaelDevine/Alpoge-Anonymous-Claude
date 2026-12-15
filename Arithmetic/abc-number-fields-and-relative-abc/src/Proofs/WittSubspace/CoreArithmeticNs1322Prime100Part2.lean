import Proofs.WittSubspace.CoreCoreArithmeticInjPart2
import Proofs.WittSubspace.CoreArithmeticNs1322WittTeichmullerCoeffPart2
import Proofs.ArtinGalois.ArtinGaloisNs2960SymbolsMvpolyPolySupp

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42

def primeDef_100 {σ ι : Type} (n : ℕ) (e : σ → ι) (v : ConvexMeasureNs106 fun _ : σ => n) : ConvexMeasureNs106 fun _ : ι => n :=
  ⟨(e v.1.1, v.1.2), v.2⟩

theorem inj_prop_lem_20 {σ ι : Type} {n : ℕ} {e : σ → ι} (he : Function.Injective e) :
    Function.Injective (primeDef_100 n e) := by
  intro v w h
  have h₁ := congrArg (fun u : ConvexMeasureNs106 fun _ : ι => n => u.1.1) h
  have h₂ := congrArg (fun u : ConvexMeasureNs106 fun _ : ι => n => u.1.2) h
  exact Subtype.ext (Prod.ext (he h₁) h₂)

theorem witt_subspace_eq_lem_2562 (p : ℕ) {σ ι : Type} {n : ℕ} (e : σ → ι) (ω : ι → ℝ)
    (a : CombinatoricsGraphNs4 fun _ : σ => n) :
    deg_ne_lem p ω (Finsupp.mapDomain (primeDef_100 n e) a) = deg_ne_lem p (ω ∘ e) a := by
  simp only [deg_ne_lem, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (h := fun (i : ConvexMeasureNs106 fun _ : ι => n) (c : ℕ) =>
      c • (ω i.1.1 * val_iff_lem_160 p i))
    (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  rfl

theorem supp_exists_of_mvpoly_poly_lem_10 {R : Type} [CommRing R] {σ ι : Type} {n : ℕ} {e : σ → ι}
    (he : Function.Injective e) {A : MvPolynomial (ConvexMeasureNs106 fun _ : σ => n) R} {b : CombinatoricsGraphNs4 fun _ : ι => n}
    (hb : b ∈ (rename (primeDef_100 n e) A).support) : ∃ a ∈ A.support, b =
        Finsupp.mapDomain (primeDef_100 n e) a := by
  classical
  rw [support_rename_of_injective (inj_prop_lem_20 he)] at hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
  exact ⟨a, ha, rfl⟩

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {n : ℕ} {σ ι : Type}

theorem matrix_linear_mem_lem_1996 {e : σ → ι} (he : Function.Injective e) (ω : ι → ℝ) (γ : ℝ) {A : MatrixLinearNs166 K n σ}
    (hA : A ∈ IsSubmoduleAbsLePred p _ K (ω ∘ e) γ) : rename (primeDef_100 n e) A ∈ IsSubmoduleAbsLePred p _ K ω γ := by
  refine supp_iff_lem_50.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := supp_exists_of_mvpoly_poly_lem_10 he hb
  rw [witt_subspace_eq_lem_2562]
  exact supp_iff_lem_50.1 hA a ha

theorem matrix_linear_mem_lem_1562 {e : σ → ι} (he : Function.Injective e) (ω : ι → ℝ) (γ : ℝ) {A : MatrixLinearNs166 K n σ}
    (hA : A ∈ IsSubmoduleAbsLePred4 p _ K (ω ∘ e) γ) : rename (primeDef_100 n e) A ∈ IsSubmoduleAbsLePred4 p _ K ω γ := by
  refine supp_iff_lem_72.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := supp_exists_of_mvpoly_poly_lem_10 he hb
  rw [witt_subspace_eq_lem_2562]
  exact supp_iff_lem_72.1 hA a ha

omit [Fact p.Prime] in
theorem coeff_eq_lem_950 {R : Type} [CommRing R] (e : σ → ι) (s : σ) (j : ℕ) :
    rename (primeDef_100 n e) ((threeSiteGhzOrWittVar p (fun _ : σ => n) R s).coeff j) =
        (threeSiteGhzOrWittVar p (fun _ : ι => n) R (e s)).coeff j := by
  by_cases hj : j < n
  · simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, hj, ↓reduceDIte]
    exact rename_X _ _
  · simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, hj, ↓reduceDIte, map_zero]

omit [Fact p.Prime] in
theorem mvpoly_poly_coeff_eq_lem_152 {R R' : Type} [CommRing R] [CommRing R'] (g : R →+* R') (s : σ) (j : ℕ) :
    MvPolynomial.map g ((threeSiteGhzOrWittVar p (fun _ : σ => n) R s).coeff j) =
        (threeSiteGhzOrWittVar p (fun _ : σ => n) R' s).coeff j := by
  by_cases hj : j < n
  · simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, hj, ↓reduceDIte]
    exact map_X _ _
  · simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, hj, ↓reduceDIte, map_zero]

omit [Fact p.Prime] in
theorem witt_subspace_lt_lem_122 (e : σ → ι) : pull p K n e = rename (primeDef_100 n e) := by
  refine algHom_ext fun v => ?_
  have core_arithmetic_eq_lem_15176 : v.1.2 < n := v.2
  simp only [pull, ev, aeval_X, rename_X]
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, core_arithmetic_eq_lem_15176, ↓reduceDIte]
  rfl

omit [Fact p.Prime] in
theorem mvpoly_poly_eq_of_prime_lem_14 {S : Type} [CommRing S] [Algebra K S] (e : σ → ι) (x : ArtinGaloisNs1088 p ι S) (A : MatrixLinearNs166 K n σ) :
    ev K _ x (rename (primeDef_100 n e) A) = ev K _ (x ∘ e) A := by
  simp only [ev, aeval_rename]
  rfl

theorem witt_eq_lem_22 {κ : Type} (e : σ → ι) (r : ArtinGaloisNs1088 p κ (MatrixLinearNs166 K n σ)) (F : MatrixLinearNs166 K n κ) :
    pull p K n e (ev K _ r F) = ev K _ (fun i =>
        WittVector.map (pull p K n e).toRingHom (r i)) F := by
  have key : (pull p K n e).comp (ev K (fun _ : κ => n) r) =
      ev K (fun _ : κ => n) fun i => WittVector.map (pull p K n e).toRingHom (r i) := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, ev, aeval_X, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key F

def wittSubspaceDef_662 (e : σ → ι) : CoreArithmeticNs16 (MatrixLinearNs166 K n σ) (fun _ : σ => n) →+* CoreArithmeticNs16 (MatrixLinearNs166 K n ι) (fun _ : ι => n) :=
  (rename (R := MatrixLinearNs166 K n ι) (primeDef_100 n e)).toRingHom.comp
      (MvPolynomial.map (rename (R := K) (primeDef_100 n e)).toRingHom)

theorem witt_subspace_eq_lem_1616 (e : σ → ι) (A : MatrixLinearNs166 K n σ) :
    core_arithmetic_eq_of_prime_lem_4 p _ K (rename (primeDef_100 n e) A) = wittSubspaceDef_662 K e (core_arithmetic_eq_of_prime_lem_4 p _ K A) := by
  have h₁ : ∀ s : σ, WittVector.map (wittSubspaceDef_662 K e)
      (ArtinGaloisNs1088.map (C : MatrixLinearNs166 K n σ →+* CoreArithmeticNs16 (MatrixLinearNs166 K n σ) (fun _ : σ => n))
      (threeSiteGhzOrWittVar p (fun _ : σ => n) K) s) = ArtinGaloisNs1088.map (C : MatrixLinearNs166 K n ι →+* CoreArithmeticNs16 (MatrixLinearNs166 K n ι) (fun _ : ι => n))
      (threeSiteGhzOrWittVar p (fun _ : ι => n) K) (e s) := by
    intro s
    ext j
    simp only [ArtinGaloisNs1088.map, WittVector.map_coeff, wittSubspaceDef_662, RingHom.comp_apply,
        AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, map_C, rename_C, coeff_eq_lem_950]
  have h₂ : ∀ s : σ, WittVector.map (wittSubspaceDef_662 K e) (threeSiteGhzOrWittVar p (fun _ : σ => n) (MatrixLinearNs166 K n σ) s) =
      threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs166 K n ι) (e s) := by
    intro s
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

theorem witt_subspace_eq_of_inj_lem_12 {e : σ → ι} (he : Function.Injective e) (I : CombinatoricsGraphNs4 fun _ : σ => n) (A : MatrixLinearNs166 K n σ) :
    pull p K n e (D p K I A) = D p K (Finsupp.mapDomain (primeDef_100 n e) I) (pull p K n e A) := by
  rw [witt_subspace_lt_lem_122]
  show rename (primeDef_100 n e) ((core_arithmetic_eq_of_prime_lem_4 p _ K A).coeff I) = (core_arithmetic_eq_of_prime_lem_4 p _ K (rename (primeDef_100 n e) A)).coeff _
  rw [witt_subspace_eq_lem_1616]
  simp only [wittSubspaceDef_662, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [coeff_rename_mapDomain _ (inj_prop_lem_20 he), coeff_map]
  rfl

omit [Fact p.Prime] in
theorem witt_subspace_eq_of_mvpoly_poly_lem_142 [Fintype σ] [Fintype ι] (e : σ → ι) (h : MvPolynomial σ K) :
    pull p K n e (IsPolynomialRingsExistsPred102 p _ K h) = IsPolynomialRingsExistsPred102 p _ K (rename e h) := by
  rw [witt_subspace_lt_lem_122]
  have key : (rename (primeDef_100 n e)).comp (IsPolynomialRingsExistsPred102 p (fun _ : σ => n) K) =
      (IsPolynomialRingsExistsPred102 p (fun _ : ι => n) K).comp (rename e) := by
    refine algHom_ext fun s => ?_
    simp only [AlgHom.comp_apply, IsPolynomialRingsExistsPred102, aeval_X, rename_X, map_pow, coeff_eq_lem_950]
  exact DFunLike.congr_fun key h

theorem witt_subspace_le_of_witt_inj_lem {κ κ' : Type} (e : σ → ι) (e' : κ → κ') (r : ArtinGaloisNs1088 p κ (MatrixLinearNs166 K n σ))
    (r' : ArtinGaloisNs1088 p κ' (MatrixLinearNs166 K n ι)) (k : ℕ) (matrix_linear_eq_zero_lem_1192 : Function.Injective e')
    (hr : ∀ i, Arithmetic2.WittSubspaceWeightNs10.Core.PolynomialRingsNs1582 n (WittVector.map (pull p K n e).toRingHom (r i)) (r' (e' i))) :
    (Arithmetic2.submoduleAbsDef_20 p K n k r).map (pull p K n e).toLinearMap ≤ Arithmetic2.submoduleAbsDef_20 p K n k r' := by
  rintro _ ⟨_, ⟨F, hF, rfl⟩, rfl⟩
  have hF' := Submodule.mem_inf.1 hF
  refine ⟨rename (primeDef_100 n e') F, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · exact matrix_linear_mem_lem_1562 p K matrix_linear_eq_zero_lem_1192 1 1 (by rw [Pi.one_comp]; exact hF'.1)
  · exact matrix_linear_mem_lem_1996 p K matrix_linear_eq_zero_lem_1192 1 k (by rw [Pi.one_comp]; exact hF'.2)
  · simp only [AlgHom.toLinearMap_apply]
    rw [mvpoly_poly_eq_of_prime_lem_14, witt_eq_lem_22]
    simp only [ev]
    exact congrArg (fun f => aeval f F) (funext fun v => (hr v.1.1 v.1.2 v.2).symm)

end

end Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322

theorem Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.prime_prop_lem_34 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
    Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42.InjStruct36 p K n := by
  intro p _ K _ _ n σ ι _ _ e he
  refine ⟨fun τ γ A hA => ?_, fun I => ⟨Finsupp.mapDomain (primeDef_100 n e) I, ?_, fun A =>
      witt_subspace_eq_of_inj_lem_12 p K he I A⟩,
    fun S _ _ x A => by rw [witt_subspace_lt_lem_122]; exact mvpoly_poly_eq_of_prime_lem_14 p K e x A, fun h => witt_subspace_eq_of_mvpoly_poly_lem_142 p K e h,
    fun e' r r' k matrix_linear_eq_zero_lem_1192 hr => witt_subspace_le_of_witt_inj_lem p K e e' r r' k matrix_linear_eq_zero_lem_1192 hr⟩
  · rw [witt_subspace_lt_lem_122]
    exact matrix_linear_mem_lem_1996 p K he τ γ hA
  · rw [witt_subspace_eq_lem_2562, Pi.one_comp]

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42

def primeDef_202 (p : ℕ) {ι : Type} {dep : ι → ℕ} (I : CombinatoricsGraphNs4 dep) : ℕ :=
  Finsupp.weight (fun v : ConvexMeasureNs106 dep => p ^ v.1.2) I

def primeDef_20 (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (dep : ι → ℕ) (b : ℝ) : Finset (CombinatoricsGraphNs4 dep) :=
  (abs_le_lem_1396 (p := p) (dep := dep) b).toFinset

def IsPrimePrimeLtPred6 (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (dep : ι → ℕ) (t : ℝ) : Finset (CombinatoricsGraphNs4 dep) :=
  (primeDef_20 p dep t).filter fun I => deg_ne_lem p 1 I < t

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

def primeSuppCoeffDef {ζ : Type} (k : ℕ) (R : MatrixLinearNs166 K n ζ) : MatrixLinearNs166 K n (Option ζ) :=
  ∑ a ∈ R.support, R.coeff a • ((threeSiteGhzOrWittVar p (fun _ : Option ζ => n) K none).coeff
      0 ^ (n * (p ^ (n - 1) * k - primeDef_202 p a)) *
    ev K _ (fun w => threeSiteGhzOrWittVar p (fun _ : Option ζ => n) K (some w) * wittTeichmullerCoeffDef_6 n
        (threeSiteGhzOrWittVar p (fun _ : Option ζ => n) K none))
      (monomial a 1))

end

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

variable {α β : Type} (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K))

end

end Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {α β : Type}

def submodulePrimeDef_6 {ι κ : Type} (w : ℝ) (r : ArtinGaloisNs1088 p κ (MatrixLinearNs166 K n ι)) : Submodule K (MatrixLinearNs166 K n ι) :=
  (submoduleAbsDef_16 p (fun _ : κ => n) K 1 w).map (ev K (fun _ : κ => n) r).toLinearMap

variable (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

def wittDef_72 : WittVector p (MatrixLinearNs166 K n (α ⊕ β)) := wittMvpolyPolyDef_6 p K (fun a => threeSiteGhzOrWittVar p _ K (.inl a)) den

def sumDef_26 : ArtinGaloisNs1088 p (α ⊕ β) (MatrixLinearNs166 K n (α ⊕ β)) :=
  Sum.elim 0 fun l => rel p K n den num l * -wittTeichmullerCoeffDef_6 n (wittDef_72 p K n den)

def norm_le_of_sum_lem [Finite α] [Finite β] (t : ℕ) : MatrixLinearNs166 K n (α ⊕ β) →ₗ[K] MatrixLinearNs166 K n (α ⊕ β) :=
  ∑ I ∈ IsPrimePrimeLtPred6 p (fun _ : α ⊕ β => n) t,
    LinearMap.mulRight K ((wittDef_72 p K n den).coeff 0 ^ (n * (p ^ (n - 1) * t - primeDef_202 p I)) *
      ev K _ (sumDef_26 p K n den num) (monomial I 1)) ∘ₗ D p K I

end

end Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.WittSubspaceWeightNs10.Core

def IsWittTeichmullerPrimeEqPred : Prop := ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p] (n : ℕ)
    (D : WittVector p S),
  PolynomialRingsNs1582 n (D * wittTeichmullerCoeffDef_6 n D) (WittVector.teichmuller p (D.coeff 0) ^ n)

def IsWittPrimeCoeffLtPred2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (ι : Type) (ω : ι → ℝ) (γ : ℝ) (D : WittVector p (MatrixLinearNs166 K n ι)),
  (∀ j < n, D.coeff j ∈ IsSubmoduleAbsLePred p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))) →
  ∀ j < n, (wittTeichmullerCoeffDef_6 n D).coeff j ∈ IsSubmoduleAbsLePred p _ K ω
      (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) ∧
    (-wittTeichmullerCoeffDef_6 n D).coeff j ∈ IsSubmoduleAbsLePred p _ K ω (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def MatrixLinearNs2308 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (α β : Type)
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c : ℕ)
  (τ : α ⊕ β → ℝ) (t₀ : ℝ),
  den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) → 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) →
      ∀ j < n,
    (wittDef_72 p K n (β := β) den).coeff j ∈ IsSubmoduleAbsLePred p _ K τ
        (t₀ * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) ∧
    ∀ l, (rel p K n den num l).coeff j ∈ IsSubmoduleAbsLePred p _ K τ
        (t₀ * (c + 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def IsWittPrimeCoeffLtPred : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (ι κ : Type) (r : ArtinGaloisNs1088 p κ (MatrixLinearNs166 K n ι)) (i : κ)
  (Z : WittVector p (MatrixLinearNs166 K n ι)) (ω : ι → ℝ) (γ : ℝ),
      (∀ j < n, Z.coeff j ∈ IsSubmoduleAbsLePred p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))) →
  ∀ j < n, (r i * Z).coeff j ∈ submodulePrimeDef_6 p K n ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) r * IsSubmoduleAbsLePred p _ K ω
      (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def IsWittMvpolyPolyLePred56 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (α β : Type)
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c : ℕ),
  den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) → ∀ l, ∀ j < n,
    (sumDef_26 p K n den num (.inr l)).coeff j ∈
      submodulePrimeDef_6 p K n ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) (rel p K n den num) * IsSubmoduleAbsLePred p _ K 1
          (((n : ℝ) - 1) * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def IsWittSubspaceEqPred1166 : Prop := IsWittPrimeCoeffLtPred2 → MatrixLinearNs2308 → IsWittPrimeCoeffLtPred → IsWittMvpolyPolyLePred56

def IsWittMvpolyPolyLtPred22 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (b : ℕ)
  (A : MatrixLinearNs166 K n (α ⊕ β)),
  0 < n → coeffDef_64 p K n (β := β) den ≠ 0 → A ∈ IsSubmoduleAbsLePred p _ K 1 b → IsMvpolyPolyNeZeroPred8 p K n den num A →
  ∑ I ∈ primeDef_20 p (fun _ : α ⊕ β => n) b, D p K I A * ((wittDef_72 p K n (β := β) den).coeff 0 ^
    (n * (p ^ (n - 1) * b - primeDef_202 p I)) * ev K _ (sumDef_26 p K n den num)
        (monomial I 1)) = 0

def IsWittSubspaceEqPred332 : Prop := IsWittTeichmullerPrimeEqPred → IsWittMvpolyPolyLtPred22

def IsWittMvpolyPolyEqPred12 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (t : ℕ)
  (N : MatrixLinearNs166 K n α) (A : MatrixLinearNs166 K n (α ⊕ β)),
  norm_le_of_sum_lem p K n den num t (pull p K n .inl N * A) =
      pull p K n .inl N * norm_le_of_sum_lem p K n den num t A

def IsWittMvpolyPolyLtPred20 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (t : ℕ),
      0 < n → 0 < t →
  norm_le_of_sum_lem p K n den num t 1 = coeffDef_64 p K n (β := β) den ^ (n * t)

def IsWittMvpolyPolyLePred36 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c t : ℕ),
      0 < n → den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) →
  ∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ) (A : MatrixLinearNs166 K n (α ⊕ β)), 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) →
      A ∈ IsSubmoduleAbsLePred p _ K τ γ →
    norm_le_of_sum_lem p K n den num t A ∈ IsSubmoduleAbsLePred p _ K τ (γ + t₀ * ((n * c + c + 1) * t : ℕ))

def IsWittSubspaceEqPred1240 : Prop := IsWittPrimeCoeffLtPred2 → MatrixLinearNs2308 → IsWittMvpolyPolyLePred36

def IsWittMvpolyPolyLePred28 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c t : ℕ),
      0 < n → 0 < t → den.totalDegree ≤ c →
  (∀ l, (num l).totalDegree ≤ c) → coeffDef_64 p K n (β := β) den ≠ 0 →
  ∀ (b : ℕ) (A : MatrixLinearNs166 K n (α ⊕ β)), t ≤ b → A ∈ IsSubmoduleAbsLePred p _ K 1 b → IsMvpolyPolyNeZeroPred8 p K n den num A →
    coeffDef_64 p K n (β := β) den ^ (n * (b - t)) * norm_le_of_sum_lem p K n den num t A ∈
      IsConvexMeasureLePred100 p K n t b (rel p K n den num) * IsSubmoduleAbsLePred p _ K 1 (b + n * c * b : ℕ)

def IsWittSubspaceEqPred804 : Prop := IsWittMvpolyPolyLtPred22 → IsWittMvpolyPolyLePred56 → MatrixLinearNs2308 → IsWittMvpolyPolyLePred28

end Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322

end

end

section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.WittSubspaceWeightNs10.Core

theorem witt_mvpoly_poly_prop_lem_6 (hE : IsWittTeichmullerPrimeEqPred) (hD : IsWittPrimeCoeffLtPred2) (hR : MatrixLinearNs2308)
    (hW : IsWittPrimeCoeffLtPred)
    (hC : IsWittSubspaceEqPred1166) (hT : IsWittSubspaceEqPred332) (hP : IsWittMvpolyPolyEqPred12) (h1 : IsWittMvpolyPolyLtPred20)
    (h_step_hyp_34740 : IsWittSubspaceEqPred1240) (hRT : IsWittSubspaceEqPred804) :
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α]
        [Fintype β] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)), ArtinGaloisStruct92 p K n den num := by
  intro p _ K _ _ n α β _ _ den num c t hn ht hden hnum h_step_hyp_40868
  exact ⟨norm_le_of_sum_lem p K n den num t, fun N A => hP p K n α β den num t N A,
      h1 p K n α β den num t hn ht,
    fun τ t₀ γ A h0 hτ hA => h_step_hyp_34740 hD hR p K n α β den num c t hn hden hnum τ t₀ γ A h0 hτ hA,
    fun b A hb hA hV => hRT (hT hE) (hC hD hR hW) hR p K n α β den num c t hn ht hden hnum h_step_hyp_40868 b A
        hb hA hV⟩

theorem witt_subspace_prop_of_witt_mvpoly_lem_78
    (hR : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α]
        [Fintype β] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)), ArtinGaloisStruct92 p K n den num)
    (hT : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), WittMvpolyPolyStruct14 p K n)
    (hB : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), WittMvpolyPolyStruct20 p K n)
    (hP : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), InjStruct36 p K n)
    (hC : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), IsMvpolyPolyLogHeightExistsPred p K n) : PolynomialRingsNs54 :=
  fun p _ K _ _ n => ⟨fun α β _ _ den num => hR p K n α β den num, hT p K n, hB p K n, hP p K n,
      hC p K n⟩

end Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322

end

end

section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.WittSubspaceWeightNs10.Core

theorem core_arithmetic_lt_lem_212 : IsWittSubspaceEqPred1166 := by
  intro hInv core_arithmetic_eq_lem_21646 h_step_hyp_42678 p _ K _ _ n α β den num c hden hnum l j hj
  have hD : ∀ j < n, (wittDef_72 p K n (β := β) den).coeff j ∈
      IsSubmoduleAbsLePred p _ K (1 : α ⊕ β → ℝ) ((c : ℝ) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
    intro j hj
    have h := (core_arithmetic_eq_lem_21646 p K n α β den num c 1 1 hden hnum zero_le_one
      (fun _ => ⟨zero_le_one, le_rfl⟩) j hj).1
    rwa [one_mul] at h
  have IsConvexMeasureExistsPred82 := fun j hj => (hInv p K n (α ⊕ β) 1 c (wittDef_72 p K n (β := β) den) hD j hj).2
  exact h_step_hyp_42678 p K n (α ⊕ β) β (rel p K n den num) l (-wittTeichmullerCoeffDef_6 n (wittDef_72 p K n (β := β) den)) 1
    (((n : ℝ) - 1) * c) IsConvexMeasureExistsPred82 j hj

end Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322

end

end
