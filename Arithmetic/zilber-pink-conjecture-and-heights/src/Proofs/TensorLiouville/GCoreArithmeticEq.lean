import Proofs.TensorLiouville.GHom

set_option autoImplicit false
noncomputable section
namespace MixedShimura.G
open Matrix MvPolynomial Filter Topology Set
open PureShimura.G (IsMatrixLinearExistsPred448 ArtinGaloisNs1688 artin_galois_exists_of_mvpoly_poly_lem_22 core_arithmetic_exists_lem_676 mvpoly_poly_ne_zero_lem_156 artin_galois_eventually_lem_114 hom matrix_linear_eq_lem_7162 poly_eq_of_mvpoly_lem_20 cont_eventually_lem_4 mvpoly_poly_analytic_eq_lem card_ncard_iff_lem)
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218 linear_recurrence_le_lem mvpolyPolyIdealDef_66 IsAbsMvpolyPolyEqZeroPred)
open MatrixLinearNs642.MatrixLinearNs1470 (CombinatoricsGraphNs1064)
variable {N : Type} [Fintype N] [DecidableEq N]

def core_arithmetic_eq_lem_23704 {m : ℕ} (c : Option (Fin m) × Option (Fin m) → Matrix N N ℂ) (η : Fin m → ℂ) : Matrix N N ℂ :=
  ∑ a, (a.1.elim 1 η * a.2.elim 1 η) • c a
theorem tensor_liouville_eq_lem_738 {m : ℕ} (H : Matrix N N ℂ) (l : Option (Fin m) × Option (Fin m) → Matrix N N ℂ) (η : Fin m → ℂ) :
    core_arithmetic_eq_lem_23704 (fun a => H * l a) η = H * core_arithmetic_eq_lem_23704 l η := by simp only [core_arithmetic_eq_lem_23704, Finset.mul_sum, mul_smul_comm]

abbrev MatrixLinearNs1282 (σ N : Type) (m : ℕ) := (σ ⊕ (Option (Fin m) × Option (Fin m)) × N × N) ⊕ Fin m ⊕ N × N
def matrixMatrixDef_106 {σ R : Type} [CommRing R] {m : ℕ} (z : MatrixLinearNs1282 σ N m → R) : Matrix N N R :=
  ∑ a : Option (Fin m) × Option (Fin m), ((a.1.elim 1 fun i => z (.inr (.inl i))) * a.2.elim 1 fun i => z (.inr (.inl i))) •
    of fun p q => z (.inl (.inr (a, p, q)))
def complexAnalyticDef_22 {κ σ : Type} (e : κ → σ) (m : ℕ) (I : Ideal (MvPolynomial κ ℂ)) (π ε : Matrix N N ℂ) : Set (MatrixLinearNs1282 σ N m → ℂ) :=
  {z | z ∘ Sum.inl ∘ Sum.inl ∘ e ∈ zeroLocus ℂ I ∧ ((1 - π) * matrixMatrixDef_106 z = 0 ∧ matrixMatrixDef_106 z * (of fun p q => z (.inr (.inr (p, q)))) = π) ∧
    ε * matrixMatrixDef_106 z = matrixMatrixDef_106 z * ε}
theorem mvpoly_poly_iff_lem_126 {κ σ : Type} (e₀ : κ → σ) (m : ℕ) (I : Ideal (MvPolynomial κ ℂ)) (π ε : Matrix N N ℂ) :
    ∃ 𝓔 : Set (MvPolynomial (MatrixLinearNs1282 σ N m) ℂ), ∀ z, (∀ f ∈ 𝓔, eval z f = 0) ↔ z ∈ complexAnalyticDef_22 e₀ m I π ε := by
  let P := MvPolynomial (MatrixLinearNs1282 σ N m) ℂ
  refine ⟨rename (Sum.inl ∘ Sum.inl ∘ e₀) '' I ∪ (((range fun p : N × N => ((1 - π).map C * matrixMatrixDef_106 X : Matrix N N P) p.1 p.2) ∪
    range fun p : N × N => (matrixMatrixDef_106 X * (of fun p q => X (.inr (.inr (p, q)))) - π.map C : Matrix N N P) p.1 p.2) ∪
    range fun p : N × N => (ε.map C * matrixMatrixDef_106 X - matrixMatrixDef_106 X * ε.map C : Matrix N N P) p.1 p.2), fun z => ?_⟩
  have e : ∀ p q, eval z (matrixMatrixDef_106 X p q) = matrixMatrixDef_106 z p q := fun p q => by
    simp only [matrixMatrixDef_106, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, of_apply, eval_X]
    exact Finset.sum_congr rfl fun ⟨a, a'⟩ _ => by cases a <;> cases a' <;> simp
  simp only [mem_union, or_imp, forall_and, forall_mem_image, forall_mem_range, Prod.forall, eval_rename, Matrix.sub_apply π,
    Matrix.mul_apply, Matrix.sub_apply (_ * _), map_sub, map_sum, map_mul, e, map_apply, eval_C, of_apply, eval_X, sub_eq_zero]
  exact and_congr Iff.rfl (and_congr (and_congr Matrix.ext_iff Matrix.ext_iff) Matrix.ext_iff)

def absDef_232 {κ ν : Type} (x : κ → ℂ) (H : Matrix N N ℂ) (l : ν → Matrix N N ℂ) : κ ⊕ ν × N × N → ℂ :=
  Sum.elim x fun p => (H * l p.1) p.2.1 p.2.2
theorem tensor_liouville_iff_of_mvpoly_poly_lem_2 {κ σ : Type} {e : κ → σ} {m : ℕ} {I : Ideal (MvPolynomial κ ℂ)} {π ε H : Matrix N N ℂ} {x : σ → ℂ} {l}
    {r : Fin m ⊕ N × N → ℂ} : Sum.elim (absDef_232 x H l) r ∈ complexAnalyticDef_22 e m I π ε ↔ x ∘ e ∈ zeroLocus ℂ I ∧
      ((1 - π) * (H * core_arithmetic_eq_lem_23704 l fun i => r (.inl i)) = 0 ∧ (H * core_arithmetic_eq_lem_23704 l fun i => r (.inl i)) * (of fun p q => r (.inr (p, q))) = π) ∧
      ε * (H * core_arithmetic_eq_lem_23704 l fun i => r (.inl i)) = (H * core_arithmetic_eq_lem_23704 l fun i => r (.inl i)) * ε := by
  rw [← tensor_liouville_eq_lem_738]; rfl
theorem IsMatrixLinearLePred76 {H π p : Matrix N N ℂ} (d : H.det ≠ 0) (core_arithmetic_le_lem_5742 : π * H * p = H * p) (core_arithmetic_le_lem_5916 : p * H⁻¹ * π = H⁻¹ * π) (Q u : Matrix N N ℂ) :
    ((1 - π) * (H * Q) = 0 ∧ H * Q * u = π → (1 - p) * Q = 0 ∧ ∃ u, Q * u = p) ∧
      ((1 - p) * Q = 0 ∧ Q * u * p = p → (1 - π) * (H * Q) = 0 ∧ H * Q * (u * H⁻¹ * π) = π) := by
  have cn := fun A : Matrix N N ℂ => nonsing_inv_mul_cancel_left H A d.isUnit
  simp only [sub_mul, one_mul, sub_eq_zero]
  refine ⟨fun ⟨matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ => ⟨?_, u * (H * p), (cn _).symm.trans ?_⟩, fun ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ => ⟨?_, ?_⟩⟩
  · have e : Q = H⁻¹ * π * (H * Q) := by rw [mul_assoc, ← matrix_linear_ne_zero_lem_38, cn]
    calc Q = H⁻¹ * π * (H * Q) := e
      _ = p * (H⁻¹ * π * (H * Q)) := by rw [← mul_assoc p, ← mul_assoc p, core_arithmetic_le_lem_5916]
      _ = p * Q := by rw [← e]
  · rw [show H * (Q * (u * (H * p))) = H * Q * u * H * p by simp only [mul_assoc], matrix_linear_mem_lem_616, core_arithmetic_le_lem_5742, cn]
  · calc H * Q = H * p * Q := by rw [mul_assoc, ← witt_subspace_eq_lem_336]
      _ = π * H * p * Q := by rw [core_arithmetic_le_lem_5742]
      _ = π * (H * Q) := by rw [mul_assoc, ← witt_subspace_eq_lem_336, mul_assoc]
  · calc H * Q * (u * H⁻¹ * π) = H * Q * (u * (p * H⁻¹ * π)) := by rw [core_arithmetic_le_lem_5916, mul_assoc u]
      _ = H * (Q * u * p * H⁻¹ * π) := by simp only [mul_assoc]
      _ = π := by rw [core_arithmetic_exists_lem_182, core_arithmetic_le_lem_5916, mul_nonsing_inv_cancel_left _ _ d.isUnit]

theorem tensor_liouville_prop_of_mvpoly_poly_lem_10 {ι κ μ : Type} (ν : Type) [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] {Ω : Set (ι → ℂ)}
    {x : (ι → ℂ) → κ → ℂ} {H : (ι → ℂ) → Matrix N N ℂ} {absDef_552 : μ → (ι → ℂ) → ι → ℂ} {a : μ → κ → MvPolynomial κ ℂ}
    {B : μ → Matrix N N (MvPolynomial κ ℂ)} (op : IsOpen Ω)
    (on : ∀ z, (∀ f, (∀ v ∈ Ω, eval (x v) f = 0) → eval z f = 0) → ∃ v ∈ Ω, x v = z)
    (g : ∀ v ∈ Ω, (∀ o, AnalyticAt ℂ (fun v => x v o) v) ∧ (H v).det ≠ 0 ∧ (∀ p q, AnalyticAt ℂ (fun v => H v p q) v) ∧
      (∀ z, ∃ r : μ → ℂ, z = ∑ k, r k • absDef_552 k v) ∧ ∀ k, AnalyticAt ℂ (absDef_552 k) v ∧
        (∀ o, fderiv ℂ (fun v => x v o) v (absDef_552 k v) = eval (x v) (a k o)) ∧
        ∀ p q, fderiv ℂ (fun v => H v p q) v (absDef_552 k v) = ((B k).map (eval (x v)) * H v) p q) :
    ∃ a', ArtinGaloisNs1688 Ω (fun (l : ν → Matrix N N ℂ) v => absDef_232 (x v) (H v) l) absDef_552 a' := by
  have matrix_linear_eq_lem_6810 : ∀ l : ν → Matrix N N ℂ, ∀ v ∈ Ω, ∀ i, AnalyticAt ℂ (fun v => absDef_232 (x v) (H v) l i) v := fun l v u => by
    rintro (o | p)
    exacts [(g v u).1 o, CombinatoricsGraphNs1064.mul (g v u).2.2.1 (CombinatoricsGraphNs1064.const _) _ _]
  refine ⟨fun k => Sum.elim (fun o => rename Sum.inl (a k o)) fun p => ∑ r, rename Sum.inl (B k p.2.1 r) * X (.inr (p.1, r, p.2.2)),
    op, ⟨fun l v u => analyticAt_pi_iff.2 (matrix_linear_eq_lem_6810 l v u), fun k v u => ((g v u).2.2.2.2 k).1⟩, fun v u => (g v u).2.2.2.1,
    fun l k v u => ?_, fun z u => ?_⟩
  · obtain ⟨-, -, x1, -, core_arithmetic_le_lem_5742⟩ := g v u
    rw [fderiv_pi fun i => (matrix_linear_eq_lem_6810 l v u i).differentiableAt]
    funext i
    rcases i with o | p
    · exact ((core_arithmetic_le_lem_5742 k).2.1 o).trans (poly_eq_of_mvpoly_lem_20 _ _ _).symm
    · refine (DFunLike.congr_fun (HasFDerivAt.fun_sum (u := Finset.univ) fun r _ =>
        (x1 p.2.1 r).differentiableAt.hasFDerivAt.mul_const (l p.1 r p.2.2)).fderiv (absDef_552 k v)).trans ?_
      simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, (core_arithmetic_le_lem_5742 k).2.2, Sum.elim_inr,
        map_sum, map_mul, absDef_232, poly_eq_of_mvpoly_lem_20, eval_X, mul_comm (l p.1 _ _)]
      exact congrFun (congrFun (Matrix.mul_assoc ((B k).map (eval (x v))) (H v) (l p.1)) p.2.1) p.2.2
  · obtain ⟨v, core_arithmetic_le_lem_1694, h_val_hyp_172⟩ := on (z ∘ Sum.inl) fun f y => (eval_rename Sum.inl z f).symm.trans (u (rename Sum.inl f)
      fun l v m => (poly_eq_of_mvpoly_lem_20 _ _ _).trans (y v m))
    refine ⟨fun a => (H v)⁻¹ * of fun p q => z (.inr (a, p, q)), v, core_arithmetic_le_lem_1694, funext ?_⟩
    rintro (o | p)
    exacts [congrFun h_val_hyp_172 o, congrFun (congrFun (mul_nonsing_inv_cancel_left _ _ (g v core_arithmetic_le_lem_1694).2.1.isUnit) _) _]

def CoreArithmeticNs1836 (p ε Q : Matrix N N ℂ) : Prop := ((1 - p) * Q = 0 ∧ ∃ u, Q * u = p) ∧ ε * Q = Q * ε
def CoreArithmeticNs812 {ι κ : Type} [Fintype ι] (O : Set (ι → ℂ)) (y : (ι → ℂ) → κ → ℂ) (p : (ι → ℂ) → Matrix N N ℂ) (π ε : Matrix N N ℂ) : Prop :=
  IsOpen O ∧ ∃ (σ : Type) (_ : Fintype σ) (e : κ → σ) (x : (ι → ℂ) → σ → ℂ) (H : (ι → ℂ) → Matrix N N ℂ) (absDef_552 : ι → (ι → ℂ) → ι → ℂ)
    (a : ι → σ → MvPolynomial σ ℂ) (B : ι → Matrix N N (MvPolynomial σ ℂ)),
    (∀ z, (∀ f, (∀ v ∈ O, eval (x v) f = 0) → eval z f = 0) → ∃ v ∈ O, x v = z) ∧ ∀ v ∈ O,
    (x v ∘ e = y v ∧ π * H v * p v = H v * p v ∧ p v * (H v)⁻¹ * π = (H v)⁻¹ * π ∧ ε * H v = H v * ε) ∧
      (∀ o, AnalyticAt ℂ (fun v => x v o) v) ∧ (H v).det ≠ 0 ∧ (∀ p q, AnalyticAt ℂ (fun v => H v p q) v) ∧
      (∀ z, ∃ r : ι → ℂ, z = ∑ k, r k • absDef_552 k v) ∧ ∀ k, AnalyticAt ℂ (absDef_552 k) v ∧
        (∀ o, fderiv ℂ (fun v => x v o) v (absDef_552 k v) = eval (x v) (a k o)) ∧
        ∀ p q, fderiv ℂ (fun v => H v p q) v (absDef_552 k v) = ((B k).map (eval (x v)) * H v) p q

set_option maxHeartbeats 800000 in
theorem tensor_liouville_prop_of_matrix_lem_6 (linear_recurrence_eq_lem_486 : MatrixLinearNs2372.F.CoreArithmeticNs124) (linear_recurrence_eq_lem_500 : MatrixLinearNs2372.F.CoreArithmeticNs234) (tensorKronecker : MatrixLinearNs2372.F.ArtinGaloisStruct496) (n1 : MatrixLinearNs2372.F.WittSubspaceWeightNs10) (t1 : MatrixLinearNs2372.MvpolyPolyStruct106) (mvpoly_poly_ideal_eq_lem_148 : IsMatrixLinearExistsPred448) {A κ Λ ι : Type} [Fintype κ]
    [Fintype ι] [Countable Λ] {𝒳 : Set A} {θ : A → κ → ℂ} {𝒯} {CoreArithmeticNs3754 : Set A → Prop} {ArtinGaloisNs1668 : Λ → A → Prop} {ws : Λ → A → Set A}
    {abelian_heights_le_lem_94 : Set A → Set A} {Ω : Set (ι → ℂ)} {pt : (ι → ℂ) → A} {pl : A → Matrix N N ℂ} {π ε : Matrix N N ℂ} {mU : Λ → ℕ}
    (mvpolyPolyDef_182 : MatrixLinearNs2372.F.ArtinGaloisNs80 𝒳 θ 𝒯) (h_step_hyp_20798 : ∀ S, CoreArithmeticNs3754 S ↔ ∃ U y, ArtinGaloisNs1668 U y ∧ S = abelian_heights_le_lem_94 (ws U y)) (s0 : MatrixLinearNs2372.F.IsAbsExistsPred300 𝒳 (polynomial_rings_iff_lem_218 θ) CoreArithmeticNs3754)
    (polynomial_rings_iff_lem_290 : ∀ W (𝒞 : Set (Set A)), MatrixLinearNs2372.F.Subvariety 𝒳 (polynomial_rings_iff_lem_218 θ) W → 𝒞.Countable → (∀ Z ∈ 𝒞, MatrixLinearNs2372.F.Closed2 𝒳 (polynomial_rings_iff_lem_218 θ) Z) → W ⊆ ⋃₀ 𝒞 →
      ∃ Z ∈ 𝒞, W ⊆ Z)
    (alg : ∀ U y, ArtinGaloisNs1668 U y → MatrixLinearNs2372.F.Subvariety 𝒳 (polynomial_rings_iff_lem_218 θ) (abelian_heights_le_lem_94 (ws U y)) ∧ MatrixLinearNs2372.F.dim 𝒳 (polynomial_rings_iff_lem_218 θ) (abelian_heights_le_lem_94 (ws U y)) = mU U)
    (rel : ∀ c₀ U, ∃ 𝓡 : Finset (MvPolynomial (κ ⊕ κ) ℂ), ∀ p ∈ 𝒳, ∀ q ∈ 𝒳, θ p c₀ ≠ 0 → θ q c₀ ≠ 0 →
      ((∀ f ∈ 𝓡, eval (Sum.elim (linear_recurrence_le_lem θ c₀ p) (linear_recurrence_le_lem θ c₀ q)) f = 0) ↔ ∃ y, ArtinGaloisNs1668 U y ∧ p ∈ abelian_heights_le_lem_94 {y} ∧ q ∈ abelian_heights_le_lem_94 (ws U y)))
    (bot : ∃ U, ∀ y ∈ 𝒳, ArtinGaloisNs1668 U y ∧ ∀ z ∈ abelian_heights_le_lem_94 (ws U y), z ∈ 𝒳 ∧ MatrixLinearNs2372.ConvexMeasureNs1122 (θ y) (θ z)) (matrix_linear_le_lem_1054 : ∀ S, S ⊆ abelian_heights_le_lem_94 S)
    (card_le_of_mvpoly_poly_lem_20 : ∀ U p, {y | ArtinGaloisNs1668 U y ∧ p ∈ abelian_heights_le_lem_94 {y}}.Countable) (h_step_hyp_51764 : IsOpen Ω) (mem : ∀ v ∈ Ω, pt v ∈ 𝒳)
    (coreArithmeticDef_2204 : ∀ i, AnalyticOnNhd ℂ (fun v => θ (pt v) i) Ω)
    (artinGaloisDef_1108 : ∀ y₁ ∈ 𝒳, ∃ (c₀ : κ) (k : ℕ) (h : MvPolynomial κ ℂ), h.IsHomogeneous k ∧ eval (θ y₁) h ≠ 0 ∧
      (∀ y ∈ 𝒳, eval (θ y) h ≠ 0 → θ y c₀ ≠ 0) ∧ ∃ 𝒪 : Set (Set (ι → ℂ)), 𝒪.Finite ∧
      (∀ v ∈ Ω, eval (θ (pt v)) h ≠ 0 → ∃ O ∈ 𝒪, v ∈ O) ∧ ∀ O ∈ 𝒪, (∀ v ∈ O, v ∈ Ω ∧ θ (pt v) c₀ ≠ 0) ∧
        CoreArithmeticNs812 O (fun v => linear_recurrence_le_lem θ c₀ (pt v)) (fun v => pl (pt v)) π ε)
    (sec : ∀ W W' c₀ U y, MatrixLinearNs2372.F.Subvariety 𝒳 (polynomial_rings_iff_lem_218 θ) W → MatrixLinearNs2372.F.Closed2 𝒳 (polynomial_rings_iff_lem_218 θ) W' → ¬ W ⊆ W' → (∀ x ∈ 𝒳, x ∉ W' → θ x c₀ ≠ 0) →
      ArtinGaloisNs1668 U y → W ⊆ abelian_heights_le_lem_94 (ws U y) → ∃ (l : Option (Fin (mU U)) × Option (Fin (mU U)) → Matrix N N ℂ) (j : Fin (MatrixLinearNs2372.F.dim 𝒳 (polynomial_rings_iff_lem_218 θ) W) → κ)
      (s : (Fin (MatrixLinearNs2372.F.dim 𝒳 (polynomial_rings_iff_lem_218 θ) W) → ℂ) → ι → ℂ) (η : _ → Fin (mU U) → ℂ) (R : _ → Matrix N N ℂ),
      (∀ x ∈ 𝒳, ∀ z, CoreArithmeticNs1836 (pl x) ε (core_arithmetic_eq_lem_23704 l z) → x ∈ abelian_heights_le_lem_94 (ws U y)) ∧ (AnalyticAt ℂ s 0 ∧ AnalyticAt ℂ η 0 ∧ CombinatoricsGraphNs1064 R 0) ∧ s 0 ∈ Ω ∧
      pt (s 0) ∉ W' ∧ ∀ᶠ τ in 𝓝 0, (pt (s τ) ∈ W ∧ ((1 - pl (pt (s τ))) * core_arithmetic_eq_lem_23704 l (η τ) = 0 ∧ core_arithmetic_eq_lem_23704 l (η τ) * R τ * pl (pt (s τ)) = pl (pt (s τ))) ∧
        ε * core_arithmetic_eq_lem_23704 l (η τ) = core_arithmetic_eq_lem_23704 l (η τ) * ε) ∧ ∀ i, linear_recurrence_le_lem θ c₀ (pt (s τ)) (j i) = linear_recurrence_le_lem θ c₀ (pt (s 0)) (j i) + τ i)
    (as : ∀ c₀ (β : ℂ → ι → ℂ) (Q : ℂ → Matrix N N ℂ) a, MatrixLinearNs2372.ComplexAnalyticNs154 β → MatrixLinearNs2372.ComplexAnalyticNs154 (MatrixLinearNs2372.artinGaloisDef_934 Q) → MatrixLinearNs2372.IsMvpolyPolyMatrixExistsPred142 a (MatrixLinearNs2372.artinGaloisDef_934 Q) →
      (∀ t ∈ Metric.ball (0 : ℂ) 1, (β t ∈ Ω ∧ θ (pt (β t)) c₀ ≠ 0) ∧ CoreArithmeticNs1836 (pl (pt (β t))) ε (Q t)) →
      (∃ t ∈ Metric.ball (0 : ℂ) 1, pt (β t) ≠ pt (β 0)) → ∃ U, ArtinGaloisNs1668 U (pt (β 0)) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, pt (β t) ∈ ws U (pt (β 0))) ∧
        ∀ b, MatrixLinearNs2372.IsMvpolyPolyMatrixExistsPred142 b (fun t => linear_recurrence_le_lem θ c₀ (pt (β t))) → mU U + 1 ≤ a + b)
    {V} (hV : MatrixLinearNs2372.F.Subvariety 𝒳 (polynomial_rings_iff_lem_218 θ) V) : ∃ 𝒰 : Set Λ, 𝒰.Finite ∧ ∀ W, MatrixLinearNs2372.F.Optimal 𝒳 (polynomial_rings_iff_lem_218 θ) CoreArithmeticNs3754 V W → ∃ U ∈ 𝒰, ∃ y, ArtinGaloisNs1668 U y ∧
      IsLeast {S | CoreArithmeticNs3754 S ∧ W ⊆ S} (abelian_heights_le_lem_94 (ws U y)) := by
  classical
  obtain rfl : CoreArithmeticNs3754 = fun S => ∃ U y, ArtinGaloisNs1668 U y ∧ S = abelian_heights_le_lem_94 (ws U y) := _root_.funext fun S => propext (h_step_hyp_20798 S)
  set CoreArithmeticNs3754 := fun S => ∃ U y, ArtinGaloisNs1668 U y ∧ S = abelian_heights_le_lem_94 (ws U y)
  obtain ⟨hN, tensorKronecker⟩ := tensorKronecker _ _ _ _ _ mvpolyPolyDef_182
  obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, core_arithmetic_le_lem_3792, core_arithmetic_le_lem_5312⟩ := n1 _ _ _ hN
  have matrixLinearDef_1608 : ∀ {Z}, MatrixLinearNs2372.F.Closed2 𝒳 (polynomial_rings_iff_lem_218 θ) Z → Z ⊆ 𝒳 := fun ⟨_, _, e⟩ _ u => (e.subset u).1
  have schemesCurvesDef_654 : ∀ {k} {P : MvPolynomial κ ℂ}, P.IsHomogeneous k → MatrixLinearNs2372.F.Closed2 𝒳 (polynomial_rings_iff_lem_218 θ) {y ∈ 𝒳 | eval (θ y) P = 0} :=
    fun {k P} h => ⟨{fun y => eval (θ y) P}, singleton_subset_iff.2 ⟨k, P, h, fun _ => trivial, rfl⟩, by simp⟩
  have polynomial_rings_prop_lem_664 : ∀ {W S}, IsLeast {S | CoreArithmeticNs3754 S ∧ W ⊆ S} S → MatrixLinearNs2372.F.defect 𝒳 (polynomial_rings_iff_lem_218 θ) CoreArithmeticNs3754 W =
      (MatrixLinearNs2372.F.dim 𝒳 (polynomial_rings_iff_lem_218 θ) S : ℤ) - MatrixLinearNs2372.F.dim 𝒳 (polynomial_rings_iff_lem_218 θ) W := fun {W S} h => congrArg (fun k : ℕ => (k : ℤ) - MatrixLinearNs2372.F.dim 𝒳 (polynomial_rings_iff_lem_218 θ) W)
    (IsLeast.csInf_eq ⟨⟨S, h.1.1, h.1.2, rfl⟩, by rintro _ ⟨T, u, v, rfl⟩; exact core_arithmetic_le_lem_3792 _ _ (h.2 ⟨u, v⟩)⟩)
  have dl : ∀ {W S}, CoreArithmeticNs3754 S → W ⊆ S → MatrixLinearNs2372.F.defect 𝒳 (polynomial_rings_iff_lem_218 θ) CoreArithmeticNs3754 W ≤
      (MatrixLinearNs2372.F.dim 𝒳 (polynomial_rings_iff_lem_218 θ) S : ℤ) - MatrixLinearNs2372.F.dim 𝒳 (polynomial_rings_iff_lem_218 θ) W := fun {W S} u v =>
    sub_le_sub_right (Int.ofNat_le.2 (Nat.sInf_le (by exact ⟨S, u, v, rfl⟩))) _
  have h_step_hyp_7860 : ∀ {W S}, MatrixLinearNs2372.F.Subvariety 𝒳 (polynomial_rings_iff_lem_218 θ) W → MatrixLinearNs2372.F.Subvariety 𝒳 (polynomial_rings_iff_lem_218 θ) S → W ⊆ S →
      MatrixLinearNs2372.F.dim 𝒳 (polynomial_rings_iff_lem_218 θ) S ≤ MatrixLinearNs2372.F.dim 𝒳 (polynomial_rings_iff_lem_218 θ) W → W = S := fun {W S} u v x y =>
    by_contra fun n => ((core_arithmetic_le_lem_5312 W u).2 S v (x.ssubset_of_ne n)).not_ge y
  obtain ⟨U₀, bot⟩ := bot
  have : Nonempty Λ := ⟨U₀⟩
  obtain ⟨en, abs_exists_lem_488⟩ := exists_surjective_nat Λ
  by_contra con
  choose W hW using fun n => not_forall.1 fun u => con ⟨en '' Iic n, (finite_Iic n).image en, u⟩
  have op := fun n => (Classical.not_imp.1 (hW n)).1
  choose S hS using fun n => s0.2 _ (op n).1
  suffices ∃ U, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∃ y, ArtinGaloisNs1668 U y ∧ S n = abelian_heights_le_lem_94 (ws U y) by
    obtain ⟨U, h⟩ := this
    obtain ⟨k, rfl⟩ := abs_exists_lem_488 U
    obtain ⟨n, ⟨y, u, v⟩, x⟩ := (h.and ((eventually_ge_atTop k).filter_mono Nat.hyperfilter_le_atTop)).exists
    exact hW n fun _ => ⟨_, ⟨k, x, rfl⟩, y, u, v ▸ hS n⟩
  generalize hyperfilter ℕ = 𝒰
  clear hW con
  obtain ⟨w, hw⟩ := artin_galois_eventually_lem_114 𝒰 (fun n => MatrixLinearNs2372.F.dim 𝒳 (polynomial_rings_iff_lem_218 θ) (W n)) (finite_Iic _) fun n => core_arithmetic_le_lem_3792 _ _ (op n).2.1
  obtain ⟨m, hm⟩ := artin_galois_eventually_lem_114 𝒰 (fun n => MatrixLinearNs2372.F.dim 𝒳 (polynomial_rings_iff_lem_218 θ) (S n)) (finite_Iic _) fun n => core_arithmetic_le_lem_3792 _ _ (matrixLinearDef_1608 (s0.1 _ (hS n).1.1).1)
  rcases w with _ | w
  · refine ⟨U₀, hw.mono fun n u => ?_⟩
    obtain ⟨y, hy⟩ := (op n).1.2.1
    obtain ⟨o, o'⟩ := bot y (matrixLinearDef_1608 (op n).1.1 hy)
    have e := h_step_hyp_7860 (alg U₀ y o).1 (op n).1 (fun x x1 => by
      obtain ⟨IsMatrixLinearLePred76, r, -, e⟩ := o' x x1
      obtain ⟨T, t1, t2⟩ := (op n).1.1
      refine t2.superset ⟨IsMatrixLinearLePred76, fun f v => ?_⟩
      have z := (t2.subset hy).2 f v
      obtain ⟨k, P, p1, -, rfl⟩ := t1 v
      exact (congrArg (eval · P) e).trans ((hom p1 _ _).trans (mul_eq_zero_of_right _ z))) (u.le.trans (Nat.zero_le _))
    exact ⟨y, o, ((hS n).2 ⟨⟨U₀, y, o, rfl⟩, e.superset⟩).antisymm (e.subset.trans (hS n).1.2)⟩
  obtain ⟨Z₁, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := hN.wf {Z | MatrixLinearNs2372.F.Closed2 𝒳 (polynomial_rings_iff_lem_218 θ) Z ∧ ∀ᶠ n in (𝒰 : Filter ℕ), W n ⊆ Z}
    ⟨V, hV.1, .of_forall fun n => (op n).2.1⟩ fun _ u => u.1
  obtain ⟨y₁, hy₁⟩ : Z₁.Nonempty := matrix_linear_mem_lem_1776.2.exists.elim fun n u => (op n).1.2.1.mono u
  obtain ⟨c₀, k, h, g1, g2, h0, 𝒪, artin_galois_eq_lem_10278, artin_galois_eq_lem_1364, artin_galois_eq_lem_4184⟩ := artinGaloisDef_1108 y₁ (matrixLinearDef_1608 matrix_linear_mem_lem_1776.1 hy₁)
  have hh : ∀ᶠ n in (𝒰 : Filter ℕ), ¬ W n ⊆ {y ∈ 𝒳 | eval (θ y) h = 0} := Ultrafilter.eventually_not.2 fun u =>
    g2 (matrix_linear_ne_zero_lem_38 ⟨core_arithmetic_le_lem_4728 _ _ matrix_linear_mem_lem_1776.1 (schemesCurvesDef_654 g1), (matrix_linear_mem_lem_1776.2.and u).mono fun _ v => subset_inter v.1 v.2⟩ inter_subset_left hy₁).2.2
  choose 𝓡 matrix_linear_le_lem_238 using rel c₀
  have val_lt_lem_294 : ∀ {Z}, MatrixLinearNs2372.F.Closed2 𝒳 (polynomial_rings_iff_lem_218 θ) Z → ∀ v ∈ Ω, pt v ∉ Z → ∀ᶠ v' in 𝓝 v, v' ∈ Ω ∧ pt v' ∉ Z :=
    fun ⟨T, t1, t2⟩ v u x => by
      obtain ⟨f, f1, f2⟩ : ∃ f ∈ T, f (pt v) ≠ 0 := by_contra fun n => x (t2.superset ⟨(mem v u), fun f y =>
        by_contra fun z => n ⟨f, y, z⟩⟩)
      obtain ⟨k, P, -, -, rfl⟩ := t1 f1
      exact Eventually.and (h_step_hyp_51764.mem_nhds u) (((mvpoly_poly_analytic_eq_lem (γ := fun v => θ (pt v)) (fun i => coreArithmeticDef_2204 i v u) P).continuousAt.eventually_ne
        f2).mono fun v' y z => y ((t2.subset z).2 _ f1))
  have matrix_linear_eq_zero_lem_172 : ∃ y ∈ V, θ y c₀ ≠ 0 := hh.exists.elim fun n u => (not_subset.1 u).elim fun y v =>
    ⟨y, (op n).2.1 v.1, h0 y (matrixLinearDef_1608 (op n).1.1 v.1) fun x => v.2 ⟨matrixLinearDef_1608 (op n).1.1 v.1, x⟩⟩
  replace linear_recurrence_eq_lem_500 := (linear_recurrence_eq_lem_500 _ _ _ _ _ mvpolyPolyDef_182).2 c₀
  have matrix_linear_iff_lem_784 : ∀ y ∈ 𝒳, θ y c₀ ≠ 0 → linear_recurrence_le_lem θ c₀ y ∈ zeroLocus ℂ (mvpolyPolyIdealDef_66 θ c₀ V) → y ∈ V := fun y u v x =>
    (linear_recurrence_eq_lem_500.1 V hV matrix_linear_eq_zero_lem_172).2.1.subset ⟨u, fun Q q k e => (mul_eq_zero.1 ((hom e _ _).symm.trans ((congrArg (eval · Q)
      (matrix_linear_eq_lem_7162 θ c₀ y).symm).trans (x Q q)))).resolve_left (pow_ne_zero _ (inv_ne_zero v))⟩
  have G : ∀ n, MatrixLinearNs2372.F.dim 𝒳 (polynomial_rings_iff_lem_218 θ) (W n) = w + 1 ∧ MatrixLinearNs2372.F.dim 𝒳 (polynomial_rings_iff_lem_218 θ) (S n) = m ∧
      ¬ W n ⊆ {y ∈ 𝒳 | eval (θ y) h = 0} → ∃ (l : Option (Fin m) × Option (Fin m) → Matrix N N ℂ) (j : Fin (w + 1) → κ)
      (s : (Fin (w + 1) → ℂ) → ι → ℂ) (η : _ → Fin m → ℂ) (R : _ → Matrix N N ℂ) (W' : Set A), MatrixLinearNs2372.F.Closed2 𝒳 (polynomial_rings_iff_lem_218 θ) W' ∧
      (∃ O ∈ 𝒪, s 0 ∈ O) ∧ (∀ y ∈ V, y ∉ W' → ∀ z, CoreArithmeticNs1836 (pl y) ε (core_arithmetic_eq_lem_23704 l z) → y ∈ W n) ∧ (AnalyticAt ℂ s 0 ∧ AnalyticAt ℂ η 0 ∧ CombinatoricsGraphNs1064 R 0) ∧
      ∀ᶠ τ in 𝓝 0, (s τ ∈ Ω ∧ pt (s τ) ∉ W') ∧ (pt (s τ) ∈ W n ∧ ((1 - pl (pt (s τ))) * core_arithmetic_eq_lem_23704 l (η τ) = 0 ∧
        core_arithmetic_eq_lem_23704 l (η τ) * R τ * pl (pt (s τ)) = pl (pt (s τ))) ∧ ε * core_arithmetic_eq_lem_23704 l (η τ) = core_arithmetic_eq_lem_23704 l (η τ) * ε) ∧
        ∀ i, linear_recurrence_le_lem θ c₀ (pt (s τ)) (j i) = linear_recurrence_le_lem θ c₀ (pt (s 0)) (j i) + τ i := fun n ⟨e1, e2, matrix_linear_eq_lem_9940⟩ => by
    obtain ⟨⟨U, y, o, coreArithmeticDef_1410⟩, sub⟩ := (hS n).1
    obtain ⟨f1, f2⟩ := core_arithmetic_le_lem_2850 _ (core_arithmetic_le_lem_4728 _ _ hV.1 (s0.1 _ (hS n).1.1).1)
    obtain ⟨linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836⟩ := core_arithmetic_le_lem_3670 _ ((f1.diff (t := {W n})).insert {y ∈ 𝒳 | eval (θ y) h = 0}) (by
      rintro _ (rfl | u); exacts [schemesCurvesDef_654 g1, u.1.1.1.1])
    have artin_galois_le_lem_2234 := subset_sUnion_of_mem (mem_insert {y ∈ 𝒳 | eval (θ y) h = 0}
      ({Y | Maximal (fun Y => MatrixLinearNs2372.F.Subvariety 𝒳 (polynomial_rings_iff_lem_218 θ) Y ∧ Y ⊆ V ∩ S n) Y} \ {W n}))
    have sc := sec (W n) _ c₀ U y (op n).1 linear_recurrence_eq_lem_228 (fun u => by
      obtain ⟨Y, rfl | ⟨core_arithmetic_le_lem_1694, y2⟩, v⟩ := linear_recurrence_eq_lem_836 _ (op n).1 u
      · exact matrix_linear_eq_lem_9940 v
      have x := v.ssubset_of_ne (Ne.symm y2)
      have x1 := ((op n).2.2 Y core_arithmetic_le_lem_1694.1.1 x (core_arithmetic_le_lem_1694.1.2.trans inter_subset_left)).trans_le (dl (hS n).1.1 (core_arithmetic_le_lem_1694.1.2.trans inter_subset_right))
      have core_arithmetic_le_lem_5742 := (core_arithmetic_le_lem_5312 _ (op n).1).2 Y core_arithmetic_le_lem_1694.1.1 x
      rw [polynomial_rings_prop_lem_664 (hS n)] at x1
      omega) (fun x u v => h0 x u fun z => v (artin_galois_le_lem_2234 ⟨u, z⟩)) o (coreArithmeticDef_1410 ▸ sub)
    rw [e1, ← (alg U y o).2, ← coreArithmeticDef_1410, e2] at sc
    obtain ⟨l, j, s, η, R, c1, a1, a2, a3, polynomial_rings_le_lem_1128⟩ := sc
    refine ⟨l, j, s, η, R, _, linear_recurrence_eq_lem_228, artin_galois_eq_lem_1364 _ a2 fun z => a3 (artin_galois_le_lem_2234 ⟨mem _ a2, z⟩), fun x u v z q => ?_, a1,
      (a1.1.continuousAt.eventually (val_lt_lem_294 linear_recurrence_eq_lem_228 _ a2 a3)).and polynomial_rings_le_lem_1128⟩
    obtain ⟨Y, core_arithmetic_le_lem_1694, y2⟩ := f2.subset ⟨u, c1 x (matrixLinearDef_1608 hV.1 u) z q⟩
    exact by_contra fun nn => v ⟨Y, Or.inr ⟨core_arithmetic_le_lem_1694, fun e => nn (e.subset y2)⟩, y2⟩
  have : Nonempty κ := ⟨c₀⟩
  choose! l j s₀ η R W' CoreArithmeticNs3954 G2 ArtinGaloisNs2546 ArtinGaloisNs678 CoreArithmeticNs2394 using G
  obtain ⟨O, hO, P⟩ := (Ultrafilter.eventually_exists_mem_iff artin_galois_eq_lem_10278).1 ((hw.and (hm.and hh)).mono fun n u =>
    (G2 n u).imp fun O v => And.intro v.1 (And.intro u v.2))
  obtain ⟨matrix_linear_eq_lem_266, h_step_hyp_61580, σ, _, e, x₀, H, absDef_552, a, B, matrix_linear_eq_lem_11610, finrank_eq_lem_10⟩ := artin_galois_eq_lem_4184 O hO
  let φ := fun (l : Option (Fin m) × Option (Fin m) → Matrix N N ℂ) (v : ι → ℂ) => absDef_232 (x₀ v) (H v) l
  obtain ⟨a', F⟩ : ∃ a', ArtinGaloisNs1688 O φ absDef_552 a' := tensor_liouville_prop_of_mvpoly_poly_lem_10 _ h_step_hyp_61580 matrix_linear_eq_lem_11610 fun v u => (finrank_eq_lem_10 v u).2
  replace F := F.ext (ρ := Fin m ⊕ N × N)
  have coreArithmeticDef_1180 : ∀ l (v : ι ⊕ Fin m ⊕ N × N → ℂ), v ∘ Sum.inl ∈ O → Sum.elim (φ l (v ∘ Sum.inl)) (v ∘ Sum.inr) ∘ Sum.inl ∘ Sum.inl ∘ e =
    linear_recurrence_le_lem θ c₀ (pt (v ∘ Sum.inl)) := fun l v u => (finrank_eq_lem_10 _ u).1.1
  have zc : ∀ l (v : ι ⊕ Fin m ⊕ N × N → ℂ), v ∘ Sum.inl ∈ O → Sum.elim (φ l (v ∘ Sum.inl)) (v ∘ Sum.inr) ∈ complexAnalyticDef_22 e m (mvpolyPolyIdealDef_66 θ c₀ V) π ε →
      pt (v ∘ Sum.inl) ∈ V ∧ CoreArithmeticNs1836 (pl (pt (v ∘ Sum.inl))) ε (core_arithmetic_eq_lem_23704 l fun i => v (.inr (.inl i))) := fun l v u z => by
    obtain ⟨⟨x0, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916, core_arithmetic_le_lem_306⟩, -, x1, -⟩ := finrank_eq_lem_10 _ u
    refine (tensor_liouville_iff_of_mvpoly_poly_lem_2.1 z).imp (fun z => matrix_linear_iff_lem_784 _ (mem _ (matrix_linear_eq_lem_266 _ u).1) (matrix_linear_eq_lem_266 _ u).2 ((congrArg (· ∈ _) x0).mp z))
      (And.imp (IsMatrixLinearLePred76 x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916 _ _).1 fun z => ((isUnit_iff_isUnit_det _).2 x1.isUnit).mul_left_cancel ?_)
    rwa [← mul_assoc ε, core_arithmetic_le_lem_306, mul_assoc, mul_assoc] at z
  let s := fun n τ => Sum.elim (s₀ n τ) (Sum.elim (η n τ) fun p : N × N => (R n τ * (H (s₀ n τ))⁻¹ * π) p.1 p.2)
  have MatrixLinearNs628 := fun n u (v : s₀ n 0 ∈ O) => (CoreArithmeticNs2394 n u).and ((ArtinGaloisNs678 n u).1.continuousAt.eventually (h_step_hyp_61580.mem_nhds v))
  obtain ⟨j₀, hj⟩ := artin_galois_eventually_lem_114 𝒰 j finite_univ fun _ => trivial
  obtain ⟨A, hA⟩ := core_arithmetic_exists_lem_676 (mvpolyPolyIdealDef_66 θ c₀ V : Set (MvPolynomial κ ℂ))
  obtain ⟨l₀, β, t₀, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, b, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402⟩ := artin_galois_exists_of_mvpoly_poly_lem_22 mvpoly_poly_ideal_eq_lem_148 F (Sum.inl ∘ Sum.inl ∘ e) j₀ 𝒰 l s (mvpoly_poly_iff_lem_126 e m (mvpolyPolyIdealDef_66 θ c₀ V) π ε)
    ((countable_iUnion fun U => (𝓡 U).countable_toSet).union (A.countable_toSet.image (rename Sum.inr)))
    ((P.and hj).mono fun n u => ⟨analyticAt_pi_iff.2 (by
      obtain ⟨a1, a2, a3⟩ := ArtinGaloisNs678 n u.1.1
      have x := (finrank_eq_lem_10 _ u.1.2).2.2
      rintro (i | i | p)
      exacts [analyticAt_pi_iff.1 a1 i, analyticAt_pi_iff.1 a2 i,
        (CombinatoricsGraphNs1064.mul a3 fun p q => (CombinatoricsGraphNs1064.core_arithmetic_eq_lem_90 x.2.1 x.1 p q).comp a1).mul (CombinatoricsGraphNs1064.const _) p.1 p.2]), u.1.2, (MatrixLinearNs628 n u.1.1 u.1.2).mono fun τ v => by
      obtain ⟨⟨x0, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916, core_arithmetic_le_lem_306⟩, -, x1, -⟩ := finrank_eq_lem_10 _ v.2
      refine ⟨tensor_liouville_iff_of_mvpoly_poly_lem_2.2 ⟨fun f y => y _ ⟨_, ⟨(op n).2.1 v.1.2.1.1, (matrix_linear_eq_lem_266 _ v.2).2⟩, x0.symm⟩, (IsMatrixLinearLePred76 x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916 _ _).2 v.1.2.1.2.1, ?_⟩, fun i =>
        (congrFun x0 _).trans ((u.2 ▸ v.1.2.2 i).trans (congrArg (· + τ i) (congrFun (finrank_eq_lem_10 _ u.1.2).1.1 _).symm))⟩
      exact (mul_assoc _ _ _).symm.trans ((congrArg (· * _) core_arithmetic_le_lem_306).trans ((mul_assoc _ _ _).trans
        ((congrArg _ v.1.2.1.2.2).trans (mul_assoc _ _ _).symm)))⟩)
  have hβ : MatrixLinearNs2372.ComplexAnalyticNs154 β := differentiableOn_pi.1 mvpoly_poly_eq_lem_1986.differentiableOn
  have z0 := Metric.mem_ball_self (x := (0 : ℂ)) one_pos
  have core_arithmetic_exists_lem_50 := fun t u => matrix_linear_eq_lem_266 _ (polynomial_rings_eq_lem_3516 t u).1
  rw [coreArithmeticDef_1180 _ _ (polynomial_rings_eq_lem_3516 0 z0).1, coreArithmeticDef_1180 _ _ (polynomial_rings_eq_lem_3516 t₀ matrix_linear_eq_lem_4104).1] at polynomial_rings_eq_lem_4406 core_arithmetic_le_lem_4402
  have polynomialRingsDef_1072 : ∀ p : N × N, ∃ f : MvPolynomial (Fin m) ℂ, ∀ z, eval z f = core_arithmetic_eq_lem_23704 l₀ z p.1 p.2 := fun p =>
    ⟨∑ a : Option (Fin m) × Option (Fin m), a.1.elim 1 X * a.2.elim 1 X * C (l₀ a p.1 p.2), fun z => by
      simp only [core_arithmetic_eq_lem_23704, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, eval_C]
      exact Finset.sum_congr rfl fun ⟨a, a'⟩ _ => by cases a <;> cases a' <;> simp⟩
  have hq : MatrixLinearNs2372.ComplexAnalyticNs154 (MatrixLinearNs2372.artinGaloisDef_934 fun t => core_arithmetic_eq_lem_23704 l₀ fun i => β t (.inr (.inl i))) := fun p => (polynomialRingsDef_1072 p).elim fun f e =>
    DifferentiableOn.congr (fun t u => (mvpoly_poly_analytic_eq_lem (γ := fun t i => β t (.inr (.inl i)))
      (fun i => analyticAt_pi_iff.1 (mvpoly_poly_eq_lem_1986 t u) _) f).differentiableAt.differentiableWithinAt) fun t _ => (e _).symm
  obtain ⟨U, o, u1, core_arithmetic_eq_lem_20322⟩ := as c₀ (fun t => β t ∘ Sum.inl) _ _ (fun i => hβ _) hq
    ((t1 _ _ _ (fun t i => β t (.inr (.inl i))) _ (fun i => hβ _) hq (card_ncard_iff_lem _)).2 fun p => (polynomialRingsDef_1072 p).elim fun f e =>
      ⟨Polynomial.X - Polynomial.C f, ⟨0, z0, ((Polynomial.monic_X_sub_C f).map _).ne_zero⟩, fun t _ => by simp [e, MatrixLinearNs2372.artinGaloisDef_934]⟩)
    (fun t u => ⟨core_arithmetic_exists_lem_50 t u, (zc l₀ _ (polynomial_rings_eq_lem_3516 t u).1 (polynomial_rings_eq_lem_3516 t u).2).2⟩) ⟨t₀, matrix_linear_eq_lem_4104, fun e => polynomial_rings_eq_lem_4406 (congrArg (linear_recurrence_le_lem θ c₀) e)⟩
  have core_arithmetic_le_lem_226 := core_arithmetic_eq_lem_20322 b fun i => (polynomial_rings_exists_lem_690 i).imp fun f x => ⟨x.1, fun t u => by simpa only [coreArithmeticDef_1180 _ _ (polynomial_rings_eq_lem_3516 t u).1] using x.2 t u⟩
  rw [Fintype.card_fin] at core_arithmetic_le_lem_226
  refine ⟨U, (P.and core_arithmetic_le_lem_4402).mono fun n u => ?_⟩
  obtain ⟨τ, ⟨Y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩, v, wittSubspaceDef_448⟩ := (u.2.and_eventually (MatrixLinearNs628 n u.1.1 u.1.2)).exists
  rw [coreArithmeticDef_1180 _ (s n τ) wittSubspaceDef_448] at y2
  replace u := u.1
  have mvpolyPolyIdealDef_20 : pt (s n τ ∘ Sum.inl) ∈ 𝒳 := mem _ v.1.1
  have p0 : θ (pt (s n τ ∘ Sum.inl)) c₀ ≠ 0 := (matrix_linear_eq_lem_266 _ wittSubspaceDef_448).2
  have h_mem_hyp_2468 : ∀ q ∈ Y, q ∈ zeroLocus ℂ (mvpolyPolyIdealDef_66 θ c₀ V) := fun q x => (hA q).1 fun f y => (cont_eventually_lem_4 _ q f).symm.trans
    ((y2 q x).1 _ (Or.inr ⟨f, y, rfl⟩) ((cont_eventually_lem_4 _ _ f).trans ((hA _).2 (coreArithmeticDef_1180 _ _ (polynomial_rings_eq_lem_3516 t₀ matrix_linear_eq_lem_4104).1 ▸ (polynomial_rings_eq_lem_3516 t₀ matrix_linear_eq_lem_4104).2.1 :) f y)))
  have CoreArithmeticNs2152 : ∃ y ∈ W n, θ y c₀ ≠ 0 := (not_subset.1 u.1.2.2).imp fun y v =>
    ⟨v.1, h0 y (matrixLinearDef_1608 (op n).1.1 v.1) fun x => v.2 ⟨matrixLinearDef_1608 (op n).1.1 v.1, x⟩⟩
  have h_ideal_le_hyp_10 : vanishingIdeal ℂ Y ≤ mvpolyPolyIdealDef_66 θ c₀ (W n) := by_contra fun nn => by
    obtain ⟨g, matrixLinearDef_936, artinGaloisDef_1108⟩ := mvpoly_poly_ne_zero_lem_156 linear_recurrence_eq_lem_486 (linear_recurrence_eq_lem_500.1 _ (op n).1 CoreArithmeticNs2152).1 (left_lt_sup.2 nn) ((tensorKronecker _ c₀ (op n).1 CoreArithmeticNs2152).symm.trans u.1.1).le j₀
    refine matrixLinearDef_936 (h_val_hyp_172 _ ((continuous_pi fun i => continuous_apply (Sum.inl i)).continuousAt.eventually
      ((val_lt_lem_294 (CoreArithmeticNs3954 n u.1) _ v.1.1 v.1.2).and (h_step_hyp_61580.mem_nhds wittSubspaceDef_448))) g fun x matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 core_arithmetic_le_lem_1400 => (congrArg (fun y => eval (y ∘ j₀) g) (coreArithmeticDef_1180 _ x matrix_linear_le_lem_2040.2)).trans
        ((eval_rename j₀ (linear_recurrence_le_lem θ c₀ (pt (x ∘ Sum.inl))) g).symm.trans ?_))
    have z := zc _ x matrix_linear_le_lem_2040.2 polynomial_rings_le_lem_1078
    exact (show mvpolyPolyIdealDef_66 θ c₀ (W n) ⊔ vanishingIdeal ℂ Y ≤ RingHom.ker (eval (linear_recurrence_le_lem θ c₀ (pt (x ∘ Sum.inl)))) from sup_le
      (fun f y => y _ ⟨_, ⟨ArtinGaloisNs2546 n u.1 _ z.1 matrix_linear_le_lem_2040.1.2 _ z.2, (matrix_linear_eq_lem_266 _ matrix_linear_le_lem_2040.2).2⟩, rfl⟩) fun f y => y _ (coreArithmeticDef_1180 _ x matrix_linear_le_lem_2040.2 ▸ core_arithmetic_le_lem_1400)) artinGaloisDef_1108
  generalize pt (s n τ ∘ Sum.inl) = p at mvpolyPolyIdealDef_20 p0 y2
  let 𝒞 := ⋃ y ∈ {y | ArtinGaloisNs1668 U y ∧ p ∈ abelian_heights_le_lem_94 {y}},
    {Y | Maximal (fun Y => MatrixLinearNs2372.F.Subvariety 𝒳 (polynomial_rings_iff_lem_218 θ) Y ∧ Y ⊆ V ∩ abelian_heights_le_lem_94 (ws U y)) Y}
  have mvpoly_poly_coeff_le_lem_92 : 𝒞.Countable := Countable.biUnion (card_le_of_mvpoly_poly_lem_20 U p)
    fun y x => (core_arithmetic_le_lem_2850 _ (core_arithmetic_le_lem_4728 _ _ hV.1 (alg U y x.1).1.1)).1.countable
  have IsNormLePred22 : ∀ E, MatrixLinearNs2372.F.Subvariety 𝒳 (polynomial_rings_iff_lem_218 θ) E → (∃ y ∈ E, θ y c₀ ≠ 0) → ∀ 𝒟 ⊆ 𝒞, (∀ y ∈ E, θ y c₀ ≠ 0 → y ∈ ⋃₀ 𝒟) →
      ∃ C ∈ 𝒟, E ⊆ C := fun E e1 ⟨y, e2, matrix_linear_eq_lem_9940⟩ 𝒟 matrix_linear_eq_lem_662 matrix_linear_eq_lem_8308 => by
    obtain ⟨C, rfl | x, x'⟩ := polynomial_rings_iff_lem_290 E _ e1 ((mvpoly_poly_coeff_le_lem_92.mono matrix_linear_eq_lem_662).insert {y ∈ 𝒳 | eval (θ y) (X c₀) = 0}) (by
      rintro _ (rfl | x)
      exacts [schemesCurvesDef_654 (isHomogeneous_X ℂ c₀), (mem_iUnion₂.1 (matrix_linear_eq_lem_662 x)).elim fun _ z => z.2.1.1.1]) fun y x => by
        rw [sUnion_insert]
        exact or_iff_not_imp_left.2 fun z => matrix_linear_eq_lem_8308 y x fun z' => z ⟨matrixLinearDef_1608 e1.1 x, (eval_X _).trans z'⟩
    exacts [absurd ((eval_X _).symm.trans (x' e2).2) matrix_linear_eq_lem_9940, ⟨C, x, x'⟩]
  obtain ⟨C, ⟨c1, c2⟩, matrix_linear_eq_lem_12938⟩ := IsNormLePred22 _ (op n).1 CoreArithmeticNs2152 {C ∈ 𝒞 | b + w ≤ MatrixLinearNs2372.F.dim 𝒳 (polynomial_rings_iff_lem_218 θ) C} (sep_subset _ _) fun x x1 core_arithmetic_le_lem_5742 => by
    have coreArithmeticDef_942 := matrixLinearDef_1608 (op n).1.1 x1
    obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208⟩ := (y2 (linear_recurrence_le_lem θ c₀ x) (core_arithmetic_le_lem_1694.subset fun f y => h_ideal_le_hyp_10 y _ ⟨x, ⟨x1, core_arithmetic_le_lem_5742⟩, rfl⟩)).2
    obtain ⟨e1, e2⟩ := (linear_recurrence_eq_lem_500.2 Q ((show mvpolyPolyIdealDef_66 θ c₀ 𝒳 ≤ mvpolyPolyIdealDef_66 θ c₀ V from vanishingIdeal_anti_mono (image_mono fun _ z =>
      ⟨matrixLinearDef_1608 hV.1 z.1, z.2⟩)).trans (le_trans (b := vanishingIdeal ℂ (zeroLocus ℂ Q)) (fun f y z z' => h_mem_hyp_2468 z (core_arithmetic_exists_lem_1208 z') f y) (IsPrime.vanishingIdeal_zeroLocus (K := ℂ) Q).le))).2 witt_subspace_eq_lem_336
      ((mvpolyPolyDef_182.polynomial_rings_prop_of_mvpoly_poly_lem_412 x coreArithmeticDef_942).imp fun T t => ⟨t.1, fun y => t.2 (by
        simpa [linear_recurrence_le_lem, Finset.prod_eq_zero_iff, core_arithmetic_le_lem_5742] using matrix_linear_ne_zero_lem_334 _ y)⟩)
    have h_step_hyp_17430 : x ∈ IsAbsMvpolyPolyEqZeroPred 𝒳 θ Q := ⟨coreArithmeticDef_942, fun f y k e => (mul_eq_zero.1 ((hom e _ _).symm.trans ((congrArg (eval · f)
      (matrix_linear_eq_lem_7162 θ c₀ x).symm).trans (matrix_linear_ne_zero_lem_334 f y)))).resolve_left (pow_ne_zero _ (inv_ne_zero core_arithmetic_le_lem_5742))⟩
    obtain ⟨C, c1, c2⟩ := IsNormLePred22 _ e1 ⟨x, h_step_hyp_17430, core_arithmetic_le_lem_5742⟩ 𝒞 subset_rfl fun q matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 => by
      have sumDef_106 := core_arithmetic_exists_lem_1208 (a := linear_recurrence_le_lem θ c₀ q) fun f y => e2.ge y _ ⟨q, ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩, rfl⟩
      obtain ⟨y, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400⟩ := (matrix_linear_le_lem_238 U p mvpolyPolyIdealDef_20 q matrix_linear_mem_lem_1776.1 p0 matrix_linear_ne_zero_lem_38).1 fun f y => (y2 _ sumDef_106).1 f (Or.inl (mem_iUnion.2 ⟨U, y⟩))
        ((matrix_linear_le_lem_238 U _ (mem _ (core_arithmetic_exists_lem_50 0 z0).1) _ (mem _ (core_arithmetic_exists_lem_50 t₀ matrix_linear_eq_lem_4104).1) (core_arithmetic_exists_lem_50 0 z0).2 (core_arithmetic_exists_lem_50 t₀ matrix_linear_eq_lem_4104).2).2 ⟨_, o, matrix_linear_le_lem_1054 _ rfl, matrix_linear_le_lem_1054 _ (u1 t₀ matrix_linear_eq_lem_4104)⟩ f y)
      obtain ⟨C, c1, c2⟩ := (core_arithmetic_le_lem_2850 _ (core_arithmetic_le_lem_4728 _ _ hV.1 (alg U y matrix_linear_le_lem_2040).1.1)).2.subset ⟨matrix_linear_iff_lem_784 q matrix_linear_mem_lem_1776.1 matrix_linear_ne_zero_lem_38 (h_mem_hyp_2468 _ sumDef_106), core_arithmetic_le_lem_1400⟩
      exact ⟨C, mem_iUnion₂.2 ⟨y, ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩, c1⟩, c2⟩
    exact ⟨C, ⟨c1, (core_arithmetic_exists_lem_182.trans ((tensorKronecker _ c₀ e1 ⟨x, h_step_hyp_17430, core_arithmetic_le_lem_5742⟩).trans (congrArg _ e2)).ge).trans (core_arithmetic_le_lem_3792 _ _ c2)⟩, c2 h_step_hyp_17430⟩
  obtain ⟨y, ⟨matrix_linear_le_lem_2040, -⟩, combinatoricsGraphDef_634⟩ := mem_iUnion₂.1 c1
  have d1 := dl ⟨U, y, matrix_linear_le_lem_2040, rfl⟩ (combinatoricsGraphDef_634.1.2.trans inter_subset_right)
  have d2 := (alg U y matrix_linear_le_lem_2040).2
  have d3 := u.1.1
  have core_arithmetic_le_lem_3474 := u.1.2.1
  obtain rfl : W n = C := by_contra fun nn => by
    have := (op n).2.2 C combinatoricsGraphDef_634.1.1 (matrix_linear_eq_lem_12938.ssubset_of_ne nn) (combinatoricsGraphDef_634.1.2.trans inter_subset_left)
    rw [polynomial_rings_prop_lem_664 (hS n)] at this
    omega
  exact ⟨y, matrix_linear_le_lem_2040, h_step_hyp_7860 (s0.1 _ (hS n).1.1) (alg U y matrix_linear_le_lem_2040).1 ((hS n).2 ⟨⟨U, y, matrix_linear_le_lem_2040, rfl⟩, combinatoricsGraphDef_634.1.2.trans inter_subset_right⟩) (by omega)⟩

end MixedShimura.G
