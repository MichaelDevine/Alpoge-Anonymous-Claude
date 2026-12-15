module
public import Proofs.SchemesCurves.AbelianHeightsConeDiffEqMvpoly

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

section Matching

open CategoryTheory AlgebraicGeometry

variable {K : Type} [Field K] {A : AbelianVariety K} {σ : K →+* ℂ} {L : Type} [Field L]
  {i : L →+* ℂ} {τ : Matrix (Fin A.dim) (Fin A.dim) ℂ} [(mvpolyPolyIdealDef_176 L i τ M).IsPrime]
  {ψ : (Fin A.dim → ℂ) → A.points_2 σ}

variable (M A i τ ψ) in
def MatrixLinearMatchingNs (f : A.SchemesCurvesStruct8) (x : MvpolyPolyPrimeStruct36 M L i τ) : Prop :=
  ∀ V₀ : Set (Fin A.dim → ℂ), IsOpen V₀ → V₀.Nonempty → ∃ V ⊆ V₀, IsOpen V ∧ V.Nonempty ∧
    ∃ h : (Fin A.dim → ℂ) → ℂ, A.SchemesCurvesConeNs ψ f h V ∧ SchemesCurvesConeNs2 M i τ x h V

variable {f f' : A.SchemesCurvesStruct8} {x x' : MvpolyPolyPrimeStruct36 M L i τ}

theorem MatrixLinearMatchingNs.eq (h_step_hyp_45128 : IsDiffMatrixEqPred2) (hτ : Siegel τ)
    (hx : MatrixLinearMatchingNs M A i τ ψ f x) (hx' : MatrixLinearMatchingNs M A i τ ψ f x') : x = x' := by
  obtain ⟨V, -, hV, coeff_ne_zero_of_val_lem, h, hf, hc⟩ := hx Set.univ isOpen_univ Set.univ_nonempty
  obtain ⟨V', h_le_hyp_8312, hV', hne', h', hf', hc'⟩ := hx' V hV coeff_ne_zero_of_val_lem
  exact ((hc.mono h_le_hyp_8312).congr ((hf.mono A ψ h_le_hyp_8312).convex_measure_mem_lem_14 A ψ hf')).eq h_step_hyp_45128 hτ hV' hne' hc'

theorem MatrixLinearMatchingNs.add (hx : MatrixLinearMatchingNs M A i τ ψ f x) (hx' : MatrixLinearMatchingNs M A i τ ψ f' x') :
    MatrixLinearMatchingNs M A i τ ψ (f + f') (x + x') := by
  intro V₀ h_step_hyp_53970 h_nonempty_hyp_30
  obtain ⟨V, h_step_hyp_27454, hV, coeff_ne_zero_of_val_lem, h, hf, hc⟩ := hx V₀ h_step_hyp_53970 h_nonempty_hyp_30
  obtain ⟨V', h_le_hyp_8312, hV', hne', h', hf', hc'⟩ := hx' V hV coeff_ne_zero_of_val_lem
  exact ⟨V', h_le_hyp_8312.trans h_step_hyp_27454, hV', hne', h + h', (hf.mono A ψ h_le_hyp_8312).add A ψ hf',
    (hc.mono h_le_hyp_8312).add hne' hc'⟩

theorem MatrixLinearMatchingNs.mul (hx : MatrixLinearMatchingNs M A i τ ψ f x) (hx' : MatrixLinearMatchingNs M A i τ ψ f' x') :
    MatrixLinearMatchingNs M A i τ ψ (f * f') (x * x') := by
  intro V₀ h_step_hyp_53970 h_nonempty_hyp_30
  obtain ⟨V, h_step_hyp_27454, hV, coeff_ne_zero_of_val_lem, h, hf, hc⟩ := hx V₀ h_step_hyp_53970 h_nonempty_hyp_30
  obtain ⟨V', h_le_hyp_8312, hV', hne', h', hf', hc'⟩ := hx' V hV coeff_ne_zero_of_val_lem
  exact ⟨V', h_le_hyp_8312.trans h_step_hyp_27454, hV', hne', h * h', (hf.mono A ψ h_le_hyp_8312).mul A ψ hf',
    (hc.mono h_le_hyp_8312).mul hc'⟩

theorem matrix_linear_prop_lem_804 [Algebra K L] (h_step_hyp_15792 : i.comp (algebraMap K L) = σ) (k : K) :
    MatrixLinearMatchingNs M A i τ ψ (algebraMap K A.SchemesCurvesStruct8 k) (algebraMap L _ (algebraMap K L k)) :=
  fun V₀ h_step_hyp_53970 h_nonempty_hyp_30 => ⟨V₀, subset_rfl, h_step_hyp_53970, h_nonempty_hyp_30, fun _ => σ k, A.schemes_curves_eq_lem_2124 ψ k V₀,
    (schemes_curves_eq_lem_2254 M i τ (algebraMap K L k) V₀).congr fun z _ => by rw [← h_step_hyp_15792]; rfl⟩

theorem MatrixLinearMatchingNs.CoreArithmeticStruct82 : ∀ (m : ℕ) (f : Fin m → A.SchemesCurvesStruct8)
    (x : Fin m → MvpolyPolyPrimeStruct36 M L i τ), (∀ k, MatrixLinearMatchingNs M A i τ ψ (f k) (x k)) →
    ∀ V₀ : Set (Fin A.dim → ℂ), IsOpen V₀ → V₀.Nonempty → ∃ V ⊆ V₀, IsOpen V ∧ V.Nonempty ∧
      ∃ h : Fin m → (Fin A.dim → ℂ) → ℂ,
        ∀ k, A.SchemesCurvesConeNs ψ (f k) (h k) V ∧ SchemesCurvesConeNs2 M i τ (x k) (h k) V := by
  intro m
  induction m with
  | zero =>
    intro f x _ V₀ h_step_hyp_53970 h_nonempty_hyp_30
    exact ⟨V₀, subset_rfl, h_step_hyp_53970, h_nonempty_hyp_30, fun _ _ => 0, fun k => k.elim0⟩
  | succ m ih =>
    intro f x hx V₀ h_step_hyp_53970 h_nonempty_hyp_30
    obtain ⟨V, h_step_hyp_27454, hV, coeff_ne_zero_of_val_lem, h, hh⟩ :=
      ih (fun k => f k.castSucc) (fun k => x k.castSucc) (fun k => hx _) V₀ h_step_hyp_53970 h_nonempty_hyp_30
    obtain ⟨V', h_le_hyp_8312, hV', hne', h', hf', hc'⟩ := hx (Fin.last m) V hV coeff_ne_zero_of_val_lem
    refine ⟨V', h_le_hyp_8312.trans h_step_hyp_27454, hV', hne', Fin.lastCases h' h, fun k => ?_⟩
    induction k using Fin.lastCases with
    | last => simpa only [Fin.lastCases_last] using ⟨hf', hc'⟩
    | cast k =>
      simpa only [Fin.lastCases_castSucc] using ⟨(hh k).1.mono A ψ h_le_hyp_8312, (hh k).2.mono h_le_hyp_8312⟩

variable (M A i τ ψ) in
def MatrixLinearMatchingNs2 (x : MvpolyPolyPrimeStruct36 M L i τ) : Prop :=
  ∃ (n : ℕ) (a : Fin n → L) (f : Fin n → A.SchemesCurvesStruct8),
    ∀ V₀ : Set (Fin A.dim → ℂ), IsOpen V₀ → V₀.Nonempty → ∃ V ⊆ V₀, IsOpen V ∧ V.Nonempty ∧
      ∃ h : Fin n → (Fin A.dim → ℂ) → ℂ, (∀ k, A.SchemesCurvesConeNs ψ (f k) (h k) V) ∧
        SchemesCurvesConeNs2 M i τ x (fun z => ∑ k, i (a k) * h k z) V

theorem matrix_linear_eq_lem_7850 (ℓ : L) : MatrixLinearMatchingNs2 M A i τ ψ (algebraMap L _ ℓ) :=
  ⟨1, fun _ => ℓ, fun _ => 1, fun V₀ h_step_hyp_53970 h_nonempty_hyp_30 => ⟨V₀, subset_rfl, h_step_hyp_53970, h_nonempty_hyp_30, fun _ _ => 1,
    fun _ => by simpa using A.schemes_curves_eq_lem_2124 ψ (1 : K) V₀,
    (schemes_curves_eq_lem_2254 M i τ ℓ V₀).congr fun z _ => by simp⟩⟩

theorem MatrixLinearMatchingNs2.add (hx : MatrixLinearMatchingNs2 M A i τ ψ x) (hx' : MatrixLinearMatchingNs2 M A i τ ψ x') :
    MatrixLinearMatchingNs2 M A i τ ψ (x + x') := by
  obtain ⟨n, a, f, hf⟩ := hx
  obtain ⟨m, a', f', hf'⟩ := hx'
  refine ⟨n + m, Fin.append a a', Fin.append f f', fun V₀ h_step_hyp_53970 h_nonempty_hyp_30 => ?_⟩
  obtain ⟨V, h_step_hyp_27454, hV, coeff_ne_zero_of_val_lem, h, hh, hc⟩ := hf V₀ h_step_hyp_53970 h_nonempty_hyp_30
  obtain ⟨V', h_le_hyp_8312, hV', hne', h', hh', hc'⟩ := hf' V hV coeff_ne_zero_of_val_lem
  refine ⟨V', h_le_hyp_8312.trans h_step_hyp_27454, hV', hne', Fin.append h h', fun k => ?_, ?_⟩
  · induction k using Fin.addCases with
    | left k => simpa using (hh k).mono A ψ h_le_hyp_8312
    | right k => simpa using hh' k
  · refine ((hc.mono h_le_hyp_8312).add hne' hc').congr fun z _ => ?_
    simp [Fin.sum_univ_add]

theorem MatrixLinearMatchingNs2.mul (hx : MatrixLinearMatchingNs2 M A i τ ψ x) (hx' : MatrixLinearMatchingNs2 M A i τ ψ x') :
    MatrixLinearMatchingNs2 M A i τ ψ (x * x') := by
  obtain ⟨n, a, f, hf⟩ := hx
  obtain ⟨m, a', f', hf'⟩ := hx'
  let e : Fin n × Fin m ≃ Fin (n * m) := finProdFinEquiv
  refine ⟨n * m, fun q => a (e.symm q).1 * a' (e.symm q).2,
    fun q => f (e.symm q).1 * f' (e.symm q).2, fun V₀ h_step_hyp_53970 h_nonempty_hyp_30 => ?_⟩
  obtain ⟨V, h_step_hyp_27454, hV, coeff_ne_zero_of_val_lem, h, hh, hc⟩ := hf V₀ h_step_hyp_53970 h_nonempty_hyp_30
  obtain ⟨V', h_le_hyp_8312, hV', hne', h', hh', hc'⟩ := hf' V hV coeff_ne_zero_of_val_lem
  refine ⟨V', h_le_hyp_8312.trans h_step_hyp_27454, hV', hne', fun q z => h (e.symm q).1 z * h' (e.symm q).2 z,
    fun q => ((hh _).mono A ψ h_le_hyp_8312).mul A ψ (hh' _), ?_⟩
  refine ((hc.mono h_le_hyp_8312).mul hc').congr fun z _ => ?_
  show (∑ k, i (a k) * h k z) * (∑ l, i (a' l) * h' l z) =
    ∑ q, i (a (e.symm q).1 * a' (e.symm q).2) * (h (e.symm q).1 z * h' (e.symm q).2 z)
  rw [show (∑ q, i (a (e.symm q).1 * a' (e.symm q).2) * (h (e.symm q).1 z * h' (e.symm q).2 z)) =
      ∑ p : Fin n × Fin m, i (a p.1 * a' p.2) * (h p.1 z * h' p.2 z) from
    e.symm.sum_comp (fun p : Fin n × Fin m => i (a p.1 * a' p.2) * (h p.1 z * h' p.2 z)),
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [map_mul]; ring

theorem matrix_linear_prop_of_mvpoly_poly_lem_330 {r : CoreArithmeticNs3768 A.dim M → MvpolyPolyPrimeStruct36 M L i τ}
    (hr : ∀ c, MatrixLinearMatchingNs2 M A i τ ψ (r c)) (P : MvPolynomial (CoreArithmeticNs3768 A.dim M) L) :
    MatrixLinearMatchingNs2 M A i τ ψ (aeval r P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using matrix_linear_eq_lem_7850 (M := M) (A := A) (i := i) (τ := τ) (ψ := ψ) a
  | add p q hp hq => simpa using hp.add hq
  | mul_X p c hp => simpa using hp.mul (hr c)

omit [(mvpolyPolyIdealDef_176 L i τ M).IsPrime] in
theorem matrix_linear_exists_of_mvpoly_poly_lem_18 (h_step_hyp_45128 : IsDiffMatrixEqPred2) (hτ : Siegel τ)
    {Q : MvPolynomial (CoreArithmeticNs3768 A.dim M) L} (hQ : Q ∉ mvpolyPolyIdealDef_176 L i τ M)
    {V₀ : Set (Fin A.dim → ℂ)} (h_step_hyp_53970 : IsOpen V₀) (h_nonempty_hyp_30 : V₀.Nonempty) :
    ∃ V ⊆ V₀, IsOpen V ∧ V.Nonempty ∧ ∀ z ∈ V, mvpolyPolyDef_142 i τ M Q z ≠ 0 := by
  have hcont : Continuous (mvpolyPolyDef_142 i τ M Q) :=
    (diff_eq_of_mvpoly_poly_lem_4 (fun c z => matrixDef_362 M τ z c)
      (fun c => MatrixLinearAnalyticNs.diff_eq_lem_16 hτ.2 c) (map i Q)).continuous
  refine ⟨V₀ ∩ {z | mvpolyPolyDef_142 i τ M Q z ≠ 0}, Set.inter_subset_left,
    h_step_hyp_53970.inter (isOpen_ne_fun hcont continuous_const), ?_, fun z hz => hz.2⟩
  by_contra hcon
  apply hQ
  refine schemes_curves_mem_of_mvpoly_poly_lem_20 h_step_hyp_45128 i hτ Q h_step_hyp_53970 h_nonempty_hyp_30 fun z hz => ?_
  by_contra hz'
  exact hcon ⟨z, hz, hz'⟩

theorem matrix_linear_prop_of_sum_lem_56 (h_step_hyp_45128 : IsDiffMatrixEqPred2) (hτ : Siegel τ) (hM : 0 < M)
    (h_step_hyp_34084 : X (IsMatrixLinearLtPred38 hM) ∉ mvpolyPolyIdealDef_176 L i τ M) {c : CoreArithmeticNs3768 A.dim M}
    (sumDef_588 : ∃ (n : ℕ) (a : Fin n → L) (f : Fin n → A.SchemesCurvesStruct8),
      ∀ V₀ : Set (Fin A.dim → ℂ), IsOpen V₀ → V₀.Nonempty →
        ∃ (h : Fin n → (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), V ⊆ V₀ ∧ IsOpen V ∧
          V.Nonempty ∧ (∀ k, A.SchemesCurvesConeNs ψ (f k) (h k) V) ∧
          ∀ z ∈ V, matrixDef_540 hM τ c z = ∑ k, i (a k) * h k z) :
    MatrixLinearMatchingNs2 M A i τ ψ
      (mvpolyPolyPrimeDef_18 M L i τ (X c) / mvpolyPolyPrimeDef_18 M L i τ (X (IsMatrixLinearLtPred38 hM))) := by
  obtain ⟨n, a, f, sumDef_588⟩ := sumDef_588
  refine ⟨n, a, f, fun V₀ h_step_hyp_53970 h_nonempty_hyp_30 => ?_⟩
  obtain ⟨W, h_step_hyp_59720, hW, h_step_hyp_41448, h_prod_ne_zero_hyp_6⟩ := matrix_linear_exists_of_mvpoly_poly_lem_18 (A := A) h_step_hyp_45128 hτ h_step_hyp_34084 h_step_hyp_53970 h_nonempty_hyp_30
  obtain ⟨h, V, hVW, hV, coeff_ne_zero_of_val_lem, hf, hrel⟩ := sumDef_588 W hW h_step_hyp_41448
  refine ⟨V, hVW.trans h_step_hyp_59720, hV, coeff_ne_zero_of_val_lem, h, hf, X c, X (IsMatrixLinearLtPred38 hM), rfl,
    fun z hz => ⟨h_prod_ne_zero_hyp_6 z (hVW hz), ?_⟩⟩
  show ∑ k, i (a k) * h k z = _
  rw [← hrel z hz]
  simp [matrixDef_540]

variable (M A i τ ψ) in
def IsSumExistsPred126 {m : ℕ} (x : Fin m → MvpolyPolyPrimeStruct36 M L i τ) : Prop :=
  ∃ (n : ℕ) (a : Fin m → Fin n → L) (f : Fin n → A.SchemesCurvesStruct8),
    ∀ V₀ : Set (Fin A.dim → ℂ), IsOpen V₀ → V₀.Nonempty → ∃ V ⊆ V₀, IsOpen V ∧ V.Nonempty ∧
      ∃ h : Fin n → (Fin A.dim → ℂ) → ℂ, (∀ k, A.SchemesCurvesConeNs ψ (f k) (h k) V) ∧
        ∀ j, SchemesCurvesConeNs2 M i τ (x j) (fun z => ∑ k, i (a j k) * h k z) V

theorem matrix_linear_prop_lem_1074 : ∀ (m : ℕ) (x : Fin m → MvpolyPolyPrimeStruct36 M L i τ),
    (∀ j, MatrixLinearMatchingNs2 M A i τ ψ (x j)) → IsSumExistsPred126 M A i τ ψ x := by
  intro m
  induction m with
  | zero =>
    intro x _
    exact ⟨0, fun j => j.elim0, Fin.elim0, fun V₀ h_step_hyp_53970 h_nonempty_hyp_30 =>
      ⟨V₀, subset_rfl, h_step_hyp_53970, h_nonempty_hyp_30, Fin.elim0, fun k => k.elim0, fun j => j.elim0⟩⟩
  | succ m ih =>
    intro x hx
    obtain ⟨n, a, f, hf⟩ := ih (fun j => x j.castSucc) (fun j => hx _)
    obtain ⟨n', a', f', hf'⟩ := hx (Fin.last m)
    refine ⟨n + n', Fin.lastCases (Fin.append 0 a') (fun j => Fin.append (a j) 0),
      Fin.append f f', fun V₀ h_step_hyp_53970 h_nonempty_hyp_30 => ?_⟩
    obtain ⟨V, h_step_hyp_27454, hV, coeff_ne_zero_of_val_lem, h, hh, hc⟩ := hf V₀ h_step_hyp_53970 h_nonempty_hyp_30
    obtain ⟨V', h_le_hyp_8312, hV', hne', h', hh', hc'⟩ := hf' V hV coeff_ne_zero_of_val_lem
    refine ⟨V', h_le_hyp_8312.trans h_step_hyp_27454, hV', hne', Fin.append h h', fun k => ?_, fun j => ?_⟩
    · induction k using Fin.addCases with
      | left k => simpa using (hh k).mono A ψ h_le_hyp_8312
      | right k => simpa using hh' k
    · induction j using Fin.lastCases with
      | last => exact hc'.congr fun z _ => by simp [Fin.sum_univ_add]
      | cast j => exact ((hc j).mono h_le_hyp_8312).congr fun z _ => by simp [Fin.sum_univ_add]

end Matching

theorem matrix_linear_eq_of_mvpoly_poly_lem_298 {ι R F : Type} [Field R] [Field F] [Algebra R F]
    (ρ : MvPolynomial ι R →ₐ[R] F) {c₀ : ι} (h₀ : ρ (X c₀) ≠ 0) {P : MvPolynomial ι R} {e : ℕ}
    (hP : P.IsHomogeneous e) : ρ P / ρ (X c₀) ^ e = aeval (fun c => ρ (X c) / ρ (X c₀)) P := by
  have hρ : ρ P = aeval (fun c => ρ (X c)) P := by
    conv_lhs => rw [MvPolynomial.aeval_unique ρ]
    rfl
  rw [hρ, aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.sum_div]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ k ∈ d.support, d k = e := by
    have := hP (mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [mul_div_assoc]
  congr 1
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]

theorem mvpoly_poly_exists_lem_238 {ι L : Type} [Field L] (i : L →+* ℂ) (P Q : MvPolynomial ι ℂ) {e : ℕ}
    (hP : P.IsHomogeneous e) (hQ : Q.IsHomogeneous e) :
    ∃ (m : ℕ) (w : Fin m → ℂ) (MatrixLinearNs342 h_mvpoly_poly_hyp_86 : Fin m → MvPolynomial ι L),
      (letI := i.toAlgebra; LinearIndependent L w) ∧ (∀ j, (MatrixLinearNs342 j).IsHomogeneous e) ∧
      (∀ j, (h_mvpoly_poly_hyp_86 j).IsHomogeneous e) ∧ (∀ x : ι → ℂ, eval x P = ∑ j, w j * eval x (map i (MatrixLinearNs342 j))) ∧
      ∀ x : ι → ℂ, eval x Q = ∑ j, w j * eval x (map i (h_mvpoly_poly_hyp_86 j)) := by
  letI := i.toAlgebra
  classical
  let S : Finset ℂ := P.support.image (fun s => P.coeff s) ∪
    Q.support.image (fun s => Q.coeff s)
  let W := Submodule.span L (S : Set ℂ)
  let logFinPlaceDef := Module.finBasis L W
  let cf : ℂ → Fin (Module.finrank L W) → L := fun γ j => if hγ : γ ∈ W then logFinPlaceDef.repr ⟨γ, hγ⟩ j else 0
  have hcf : ∀ γ ∈ W, γ = ∑ j, i (cf γ j) * (logFinPlaceDef j : ℂ) := by
    intro γ hγ
    have := congrArg Subtype.val (logFinPlaceDef.sum_repr ⟨γ, hγ⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Algebra.smul_def,
      RingHom.algebraMap_toAlgebra] at this
    simp only [cf, dif_pos hγ]
    exact this.symm
  let mk : MvPolynomial ι ℂ → Fin (Module.finrank L W) → MvPolynomial ι L :=
    fun R j => ∑ s ∈ R.support, monomial s (cf (R.coeff s) j)
  have artin_galois_eq_lem_782 : ∀ R : MvPolynomial ι ℂ, R.IsHomogeneous e → ∀ j, (mk R j).IsHomogeneous e := by
    intro R hR j
    refine IsHomogeneous.sum _ _ _ fun s hs => ?_
    refine isHomogeneous_monomial _ ?_
    have := hR (mem_support_iff.1 hs)
    have h2 : ∑ k ∈ s.support, s k = e := by simpa [Finsupp.weight_apply, Finsupp.sum] using this
    exact h2
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ R : MvPolynomial ι ℂ, (∀ s ∈ R.support, R.coeff s ∈ W) →
      ∀ x : ι → ℂ, eval x R = ∑ j, (logFinPlaceDef j : ℂ) * eval x (map i (mk R j)) := by
    intro R hR x
    simp only [mk, map_sum, map_monomial, eval_monomial, Finset.mul_sum]
    rw [Finset.sum_comm, eval_eq]
    refine Finset.sum_congr rfl fun s hs => ?_
    nth_rewrite 1 [hcf _ (hR s hs)]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finsupp.prod]
    ring
  refine ⟨_, fun j => logFinPlaceDef j, mk P, mk Q,
    logFinPlaceDef.linearIndependent.map' W.subtype (Submodule.ker_subtype W), artin_galois_eq_lem_782 P hP, artin_galois_eq_lem_782 Q hQ,
    matrix_linear_eq_of_mvpoly_poly_lem_12 P fun s hs => Submodule.subset_span ?_, matrix_linear_eq_of_mvpoly_poly_lem_12 Q fun s hs => Submodule.subset_span ?_⟩
  · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs)
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs)

theorem sum_eq_lem_1214 {K L : Type} [Field K] [Field L] [Algebra K L] {d : ℕ}
    (matrix_det_ne_zero_of_lin_indep_lem_4 : Module.Basis (Fin d) K L) (σ : K →+* ℂ) (i : L →+* ℂ)
    (h_step_hyp_15792 : i.comp (algebraMap K L) = σ) {n : ℕ} (a : Fin n → L) (H : Fin n → ℂ) :
    ∑ l, i (matrix_det_ne_zero_of_lin_indep_lem_4 l) * ∑ k, σ (matrix_det_ne_zero_of_lin_indep_lem_4.repr (a k) l) * H k = ∑ k, i (a k) * H k := by
  have hig : ∀ k, i (a k) = ∑ l, σ (matrix_det_ne_zero_of_lin_indep_lem_4.repr (a k) l) * i (matrix_det_ne_zero_of_lin_indep_lem_4 l) := by
    intro k
    conv_lhs => rw [← matrix_det_ne_zero_of_lin_indep_lem_4.sum_repr (a k)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Algebra.smul_def, map_mul, ← h_step_hyp_15792]
    rfl
  simp only [hig, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem lin_indep_prop_of_sum_lem_2 {R N ι : Type} [Ring R] [AddCommGroup N]
    {_m : Module R N} [Fintype ι] {v : ι → N}
    (h : ∀ g : ι → R, ∑ k, g k • v k = 0 → ∀ k, g k = 0) : LinearIndependent R v :=
  (Fintype.linearIndependent_iff (R := R) (v := v)).2 h


end Arithmetic2.AbelianHeights
