module
public import Proofs.Scheme.SchemeSheafMvpoly

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

variable {g M : ℕ}

section Matching

open CategoryTheory AlgebraicGeometry

variable {K : Type} [Field K] {A : AuxNs6036 K} {σ : K →+* ℂ} {L : Type} [Field L]
  {i : L →+* ℂ} {τ : Matrix (Fin A.dim) (Fin A.dim) ℂ} [(mvpolyMatrixIdealDef_10 L i τ M).IsPrime]
  {ψ : (Fin A.dim → ℂ) → A.aux_decl_252 σ}

variable (M A i τ ψ) in
def AuxNs3987 (f : A.auxDef_212) (x : mvpolyLocalizationDef_5 M L i τ) : Prop :=
  ∀ V₀ : Set (Fin A.dim → ℂ), IsOpen V₀ → V₀.Nonempty → ∃ V ⊆ V₀, IsOpen V ∧ V.Nonempty ∧
    ∃ h : (Fin A.dim → ℂ) → ℂ, A.AuxNs5367 ψ f h V ∧ AuxNs6841 M i τ x h V

variable {f f' : A.auxDef_212} {x x' : mvpolyLocalizationDef_5 M L i τ}

theorem AuxNs3987.eq (h_step_39849 : matrixComplexDerivDef_22) (hτ : AuxNs1421 τ)
    (hx : AuxNs3987 M A i τ ψ f x) (hx' : AuxNs3987 M A i τ ψ f x') : x = x' := by
  obtain ⟨V, -, hV, aux_sym_8036, h, hf, hc⟩ := hx Set.univ isOpen_univ Set.univ_nonempty
  obtain ⟨V', h_step_29783, hV', hne', h', hf', hc'⟩ := hx' V hV aux_sym_8036
  exact ((hc.mono h_step_29783).congr ((hf.mono A ψ h_step_29783).aux_lem_392 A ψ hf')).eq h_step_39849 hτ hV' hne' hc'

theorem AuxNs3987.add (hx : AuxNs3987 M A i τ ψ f x) (hx' : AuxNs3987 M A i τ ψ f' x') :
    AuxNs3987 M A i τ ψ (f + f') (x + x') := by
  intro V₀ h_step_47763 h_step_43780
  obtain ⟨V, h_step_24279, hV, aux_sym_8036, h, hf, hc⟩ := hx V₀ h_step_47763 h_step_43780
  obtain ⟨V', h_step_29783, hV', hne', h', hf', hc'⟩ := hx' V hV aux_sym_8036
  exact ⟨V', h_step_29783.trans h_step_24279, hV', hne', h + h', (hf.mono A ψ h_step_29783).add A ψ hf',
    (hc.mono h_step_29783).add hne' hc'⟩

theorem AuxNs3987.mul (hx : AuxNs3987 M A i τ ψ f x) (hx' : AuxNs3987 M A i τ ψ f' x') :
    AuxNs3987 M A i τ ψ (f * f') (x * x') := by
  intro V₀ h_step_47763 h_step_43780
  obtain ⟨V, h_step_24279, hV, aux_sym_8036, h, hf, hc⟩ := hx V₀ h_step_47763 h_step_43780
  obtain ⟨V', h_step_29783, hV', hne', h', hf', hc'⟩ := hx' V hV aux_sym_8036
  exact ⟨V', h_step_29783.trans h_step_24279, hV', hne', h * h', (hf.mono A ψ h_step_29783).mul A ψ hf',
    (hc.mono h_step_29783).mul hc'⟩

theorem alg_hom_lem_78 [Algebra K L] (h_step_13935 : i.comp (algebraMap K L) = σ) (k : K) :
    AuxNs3987 M A i τ ψ (algebraMap K A.auxDef_212 k) (algebraMap L _ (algebraMap K L k)) :=
  fun V₀ h_step_47763 h_step_43780 => ⟨V₀, subset_rfl, h_step_47763, h_step_43780, fun _ => σ k, A.alg_hom_of_complex_lem ψ k V₀,
    (alg_hom_of_complex_lem_2 M i τ (algebraMap K L k) V₀).congr fun z _ => by rw [← h_step_13935]; rfl⟩

theorem AuxNs3987.aux_lem_6477 : ∀ (m : ℕ) (f : Fin m → A.auxDef_212)
    (x : Fin m → mvpolyLocalizationDef_5 M L i τ), (∀ k, AuxNs3987 M A i τ ψ (f k) (x k)) →
    ∀ V₀ : Set (Fin A.dim → ℂ), IsOpen V₀ → V₀.Nonempty → ∃ V ⊆ V₀, IsOpen V ∧ V.Nonempty ∧
      ∃ h : Fin m → (Fin A.dim → ℂ) → ℂ,
        ∀ k, A.AuxNs5367 ψ (f k) (h k) V ∧ AuxNs6841 M i τ (x k) (h k) V := by
  intro m
  induction m with
  | zero =>
    intro f x _ V₀ h_step_47763 h_step_43780
    exact ⟨V₀, subset_rfl, h_step_47763, h_step_43780, fun _ _ => 0, fun k => k.elim0⟩
  | succ m ih =>
    intro f x hx V₀ h_step_47763 h_step_43780
    obtain ⟨V, h_step_24279, hV, aux_sym_8036, h, hh⟩ :=
      ih (fun k => f k.castSucc) (fun k => x k.castSucc) (fun k => hx _) V₀ h_step_47763 h_step_43780
    obtain ⟨V', h_step_29783, hV', hne', h', hf', hc'⟩ := hx (Fin.last m) V hV aux_sym_8036
    refine ⟨V', h_step_29783.trans h_step_24279, hV', hne', Fin.lastCases h' h, fun k => ?_⟩
    induction k using Fin.lastCases with
    | last => simpa only [Fin.lastCases_last] using ⟨hf', hc'⟩
    | cast k =>
      simpa only [Fin.lastCases_castSucc] using ⟨(hh k).1.mono A ψ h_step_29783, (hh k).2.mono h_step_29783⟩

variable (M A i τ ψ) in
def AuxNs6384 (x : mvpolyLocalizationDef_5 M L i τ) : Prop :=
  ∃ (n : ℕ) (a : Fin n → L) (f : Fin n → A.auxDef_212),
    ∀ V₀ : Set (Fin A.dim → ℂ), IsOpen V₀ → V₀.Nonempty → ∃ V ⊆ V₀, IsOpen V ∧ V.Nonempty ∧
      ∃ h : Fin n → (Fin A.dim → ℂ) → ℂ, (∀ k, A.AuxNs5367 ψ (f k) (h k) V) ∧
        AuxNs6841 M i τ x (fun z => ∑ k, i (a k) * h k z) V

theorem alg_hom_lem_118 (ℓ : L) : AuxNs6384 M A i τ ψ (algebraMap L _ ℓ) :=
  ⟨1, fun _ => ℓ, fun _ => 1, fun V₀ h_step_47763 h_step_43780 => ⟨V₀, subset_rfl, h_step_47763, h_step_43780, fun _ _ => 1,
    fun _ => by simpa using A.alg_hom_of_complex_lem ψ (1 : K) V₀,
    (alg_hom_of_complex_lem_2 M i τ ℓ V₀).congr fun z _ => by simp⟩⟩

theorem AuxNs6384.add (hx : AuxNs6384 M A i τ ψ x) (hx' : AuxNs6384 M A i τ ψ x') :
    AuxNs6384 M A i τ ψ (x + x') := by
  obtain ⟨n, a, f, hf⟩ := hx
  obtain ⟨m, a', f', hf'⟩ := hx'
  refine ⟨n + m, Fin.append a a', Fin.append f f', fun V₀ h_step_47763 h_step_43780 => ?_⟩
  obtain ⟨V, h_step_24279, hV, aux_sym_8036, h, hh, hc⟩ := hf V₀ h_step_47763 h_step_43780
  obtain ⟨V', h_step_29783, hV', hne', h', hh', hc'⟩ := hf' V hV aux_sym_8036
  refine ⟨V', h_step_29783.trans h_step_24279, hV', hne', Fin.append h h', fun k => ?_, ?_⟩
  · induction k using Fin.addCases with
    | left k => simpa using (hh k).mono A ψ h_step_29783
    | right k => simpa using hh' k
  · refine ((hc.mono h_step_29783).add hne' hc').congr fun z _ => ?_
    simp [Fin.sum_univ_add]

theorem AuxNs6384.mul (hx : AuxNs6384 M A i τ ψ x) (hx' : AuxNs6384 M A i τ ψ x') :
    AuxNs6384 M A i τ ψ (x * x') := by
  obtain ⟨n, a, f, hf⟩ := hx
  obtain ⟨m, a', f', hf'⟩ := hx'
  let e : Fin n × Fin m ≃ Fin (n * m) := finProdFinEquiv
  refine ⟨n * m, fun q => a (e.symm q).1 * a' (e.symm q).2,
    fun q => f (e.symm q).1 * f' (e.symm q).2, fun V₀ h_step_47763 h_step_43780 => ?_⟩
  obtain ⟨V, h_step_24279, hV, aux_sym_8036, h, hh, hc⟩ := hf V₀ h_step_47763 h_step_43780
  obtain ⟨V', h_step_29783, hV', hne', h', hh', hc'⟩ := hf' V hV aux_sym_8036
  refine ⟨V', h_step_29783.trans h_step_24279, hV', hne', fun q z => h (e.symm q).1 z * h' (e.symm q).2 z,
    fun q => ((hh _).mono A ψ h_step_29783).mul A ψ (hh' _), ?_⟩
  refine ((hc.mono h_step_29783).mul hc').congr fun z _ => ?_
  show (∑ k, i (a k) * h k z) * (∑ l, i (a' l) * h' l z) =
    ∑ q, i (a (e.symm q).1 * a' (e.symm q).2) * (h (e.symm q).1 z * h' (e.symm q).2 z)
  rw [show (∑ q, i (a (e.symm q).1 * a' (e.symm q).2) * (h (e.symm q).1 z * h' (e.symm q).2 z)) =
      ∑ p : Fin n × Fin m, i (a p.1 * a' p.2) * (h p.1 z * h' p.2 z) from
    e.symm.sum_comp (fun p : Fin n × Fin m => i (a p.1 * a' p.2) * (h p.1 z * h' p.2 z)),
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [map_mul]; ring

theorem aeval_of_mvpoly_lem_59 {r : aux_sym_10374 A.dim M → mvpolyLocalizationDef_5 M L i τ}
    (hr : ∀ c, AuxNs6384 M A i τ ψ (r c)) (P : MvPolynomial (aux_sym_10374 A.dim M) L) :
    AuxNs6384 M A i τ ψ (aeval r P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using alg_hom_lem_118 (M := M) (A := A) (i := i) (τ := τ) (ψ := ψ) a
  | add p q hp hq => simpa using hp.add hq
  | mul_X p c hp => simpa using hp.mul (hr c)

omit [(mvpolyMatrixIdealDef_10 L i τ M).IsPrime] in
theorem ne_zero_of_mvpoly_complex_lem_3 (h_step_39849 : matrixComplexDerivDef_22) (hτ : AuxNs1421 τ)
    {Q : MvPolynomial (aux_sym_10374 A.dim M) L} (hQ : Q ∉ mvpolyMatrixIdealDef_10 L i τ M)
    {V₀ : Set (Fin A.dim → ℂ)} (h_step_47763 : IsOpen V₀) (h_step_43780 : V₀.Nonempty) :
    ∃ V ⊆ V₀, IsOpen V ∧ V.Nonempty ∧ ∀ z ∈ V, mvpolyMatrixRingHomDef_5 i τ M Q z ≠ 0 := by
  have hcont : Continuous (mvpolyMatrixRingHomDef_5 i τ M Q) :=
    (complex_deriv_of_mvpoly_lem_3 (fun c z => aux_sym_3667 M τ z c)
      (fun c => MeasurableMeasureNs59.complex_deriv_lem_25 hτ.2 c) (map i Q)).continuous
  refine ⟨V₀ ∩ {z | mvpolyMatrixRingHomDef_5 i τ M Q z ≠ 0}, Set.inter_subset_left,
    h_step_47763.inter (isOpen_ne_fun hcont continuous_const), ?_, fun z hz => hz.2⟩
  by_contra hcon
  apply hQ
  refine mem_of_mvpoly_matrix_lem_6 h_step_39849 i hτ Q h_step_47763 h_step_43780 fun z hz => ?_
  by_contra hz'
  exact hcon ⟨z, hz, hz'⟩

theorem of_complex_sum_lem_3 (h_step_39849 : matrixComplexDerivDef_22) (hτ : AuxNs1421 τ) (hM : 0 < M)
    (h_step_30039 : X (aux_sym_5276 hM) ∉ mvpolyMatrixIdealDef_10 L i τ M) {c : aux_sym_10374 A.dim M}
    (aux_sym_9871 : ∃ (n : ℕ) (a : Fin n → L) (f : Fin n → A.auxDef_212),
      ∀ V₀ : Set (Fin A.dim → ℂ), IsOpen V₀ → V₀.Nonempty →
        ∃ (h : Fin n → (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), V ⊆ V₀ ∧ IsOpen V ∧
          V.Nonempty ∧ (∀ k, A.AuxNs5367 ψ (f k) (h k) V) ∧
          ∀ z ∈ V, matrixComplexDef_113 hM τ c z = ∑ k, i (a k) * h k z) :
    AuxNs6384 M A i τ ψ
      (mvpolyIdealAlgHomDef_15 M L i τ (X c) / mvpolyIdealAlgHomDef_15 M L i τ (X (aux_sym_5276 hM))) := by
  obtain ⟨n, a, f, aux_sym_9871⟩ := aux_sym_9871
  refine ⟨n, a, f, fun V₀ h_step_47763 h_step_43780 => ?_⟩
  obtain ⟨W, h_step_52845, hW, h_step_36590, h_step_30850⟩ := ne_zero_of_mvpoly_complex_lem_3 (A := A) h_step_39849 hτ h_step_30039 h_step_47763 h_step_43780
  obtain ⟨h, V, hVW, hV, aux_sym_8036, hf, hrel⟩ := aux_sym_9871 W hW h_step_36590
  refine ⟨V, hVW.trans h_step_52845, hV, aux_sym_8036, h, hf, X c, X (aux_sym_5276 hM), rfl,
    fun z hz => ⟨h_step_30850 z (hVW hz), ?_⟩⟩
  show ∑ k, i (a k) * h k z = _
  rw [← hrel z hz]
  simp [matrixComplexDef_113]

variable (M A i τ ψ) in
def complexSumDef_66 {m : ℕ} (x : Fin m → mvpolyLocalizationDef_5 M L i τ) : Prop :=
  ∃ (n : ℕ) (a : Fin m → Fin n → L) (f : Fin n → A.auxDef_212),
    ∀ V₀ : Set (Fin A.dim → ℂ), IsOpen V₀ → V₀.Nonempty → ∃ V ⊆ V₀, IsOpen V ∧ V.Nonempty ∧
      ∃ h : Fin n → (Fin A.dim → ℂ) → ℂ, (∀ k, A.AuxNs5367 ψ (f k) (h k) V) ∧
        ∀ j, AuxNs6841 M i τ (x j) (fun z => ∑ k, i (a j k) * h k z) V

theorem aux_lem_14796 : ∀ (m : ℕ) (x : Fin m → mvpolyLocalizationDef_5 M L i τ),
    (∀ j, AuxNs6384 M A i τ ψ (x j)) → complexSumDef_66 M A i τ ψ x := by
  intro m
  induction m with
  | zero =>
    intro x _
    exact ⟨0, fun j => j.elim0, Fin.elim0, fun V₀ h_step_47763 h_step_43780 =>
      ⟨V₀, subset_rfl, h_step_47763, h_step_43780, Fin.elim0, fun k => k.elim0, fun j => j.elim0⟩⟩
  | succ m ih =>
    intro x hx
    obtain ⟨n, a, f, hf⟩ := ih (fun j => x j.castSucc) (fun j => hx _)
    obtain ⟨n', a', f', hf'⟩ := hx (Fin.last m)
    refine ⟨n + n', Fin.lastCases (Fin.append 0 a') (fun j => Fin.append (a j) 0),
      Fin.append f f', fun V₀ h_step_47763 h_step_43780 => ?_⟩
    obtain ⟨V, h_step_24279, hV, aux_sym_8036, h, hh, hc⟩ := hf V₀ h_step_47763 h_step_43780
    obtain ⟨V', h_step_29783, hV', hne', h', hh', hc'⟩ := hf' V hV aux_sym_8036
    refine ⟨V', h_step_29783.trans h_step_24279, hV', hne', Fin.append h h', fun k => ?_, fun j => ?_⟩
    · induction k using Fin.addCases with
      | left k => simpa using (hh k).mono A ψ h_step_29783
      | right k => simpa using hh' k
    · induction j using Fin.lastCases with
      | last => exact hc'.congr fun z _ => by simp [Fin.sum_univ_add]
      | cast j => exact ((hc j).mono h_step_29783).congr fun z _ => by simp [Fin.sum_univ_add]

end Matching

theorem aeval_eq_of_mvpoly_alg_hom_lem_12 {ι R F : Type} [Field R] [Field F] [Algebra R F]
    (ρ : MvPolynomial ι R →ₐ[R] F) {c₀ : ι} (h₀ : ρ (X c₀) ≠ 0) {P : MvPolynomial ι R} {e : ℕ}
    (hP : P.IsHomogeneous e) : ρ P / ρ (X c₀) ^ e = aeval (fun c => ρ (X c) / ρ (X c₀)) P := by
  have hρ : ρ P = aeval (fun c => ρ (X c)) P := by
    conv_lhs => rw [MvPolynomial.aeval_unique ρ]
    rfl
  rw [hρ, aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.sum_div]
  refine Finset.sum_congr rfl fun d hd => ?_
  have aux_sym_8921 : ∑ k ∈ d.support, d k = e := by
    have := hP (mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [mul_div_assoc]
  congr 1
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, aux_sym_8921]

theorem mvpoly_lin_indep_eq_of_ring_hom_lem {ι L : Type} [Field L] (i : L →+* ℂ) (P Q : MvPolynomial ι ℂ) {e : ℕ}
    (hP : P.IsHomogeneous e) (hQ : Q.IsHomogeneous e) :
    ∃ (m : ℕ) (w : Fin m → ℂ) (aux_sym_1158 h_step_32476 : Fin m → MvPolynomial ι L),
      (letI := i.toAlgebra; LinearIndependent L w) ∧ (∀ j, (aux_sym_1158 j).IsHomogeneous e) ∧
      (∀ j, (h_step_32476 j).IsHomogeneous e) ∧ (∀ x : ι → ℂ, eval x P = ∑ j, w j * eval x (map i (aux_sym_1158 j))) ∧
      ∀ x : ι → ℂ, eval x Q = ∑ j, w j * eval x (map i (h_step_32476 j)) := by
  letI := i.toAlgebra
  classical
  let S : Finset ℂ := P.support.image (fun s => P.coeff s) ∪
    Q.support.image (fun s => Q.coeff s)
  let W := Submodule.span L (S : Set ℂ)
  let aux_sym_2567 := Module.finBasis L W
  let cf : ℂ → Fin (Module.finrank L W) → L := fun γ j => if hγ : γ ∈ W then aux_sym_2567.repr ⟨γ, hγ⟩ j else 0
  have hcf : ∀ γ ∈ W, γ = ∑ j, i (cf γ j) * (aux_sym_2567 j : ℂ) := by
    intro γ hγ
    have := congrArg Subtype.val (aux_sym_2567.sum_repr ⟨γ, hγ⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Algebra.smul_def,
      RingHom.algebraMap_toAlgebra] at this
    simp only [cf, dif_pos hγ]
    exact this.symm
  let mk : MvPolynomial ι ℂ → Fin (Module.finrank L W) → MvPolynomial ι L :=
    fun R j => ∑ s ∈ R.support, monomial s (cf (R.coeff s) j)
  have aux_sym_1068 : ∀ R : MvPolynomial ι ℂ, R.IsHomogeneous e → ∀ j, (mk R j).IsHomogeneous e := by
    intro R hR j
    refine IsHomogeneous.sum _ _ _ fun s hs => ?_
    refine isHomogeneous_monomial _ ?_
    have := hR (mem_support_iff.1 hs)
    have h2 : ∑ k ∈ s.support, s k = e := by simpa [Finsupp.weight_apply, Finsupp.sum] using this
    exact h2
  have aux_sym_398 : ∀ R : MvPolynomial ι ℂ, (∀ s ∈ R.support, R.coeff s ∈ W) →
      ∀ x : ι → ℂ, eval x R = ∑ j, (aux_sym_2567 j : ℂ) * eval x (map i (mk R j)) := by
    intro R hR x
    simp only [mk, map_sum, map_monomial, eval_monomial, Finset.mul_sum]
    rw [Finset.sum_comm, eval_eq]
    refine Finset.sum_congr rfl fun s hs => ?_
    nth_rewrite 1 [hcf _ (hR s hs)]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finsupp.prod]
    ring
  refine ⟨_, fun j => aux_sym_2567 j, mk P, mk Q,
    aux_sym_2567.linearIndependent.map' W.subtype (Submodule.ker_subtype W), aux_sym_1068 P hP, aux_sym_1068 Q hQ,
    aux_sym_398 P fun s hs => Submodule.subset_span ?_, aux_sym_398 Q fun s hs => Submodule.subset_span ?_⟩
  · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs)
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs)

theorem sum_eq_of_ring_hom_alg_hom_lem_2 {K L : Type} [Field K] [Field L] [Algebra K L] {d : ℕ}
    (aux_sym_1749 : Module.Basis (Fin d) K L) (σ : K →+* ℂ) (i : L →+* ℂ)
    (h_step_13935 : i.comp (algebraMap K L) = σ) {n : ℕ} (a : Fin n → L) (H : Fin n → ℂ) :
    ∑ l, i (aux_sym_1749 l) * ∑ k, σ (aux_sym_1749.repr (a k) l) * H k = ∑ k, i (a k) * H k := by
  have hig : ∀ k, i (a k) = ∑ l, σ (aux_sym_1749.repr (a k) l) * i (aux_sym_1749 l) := by
    intro k
    conv_lhs => rw [← aux_sym_1749.sum_repr (a k)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Algebra.smul_def, map_mul, ← h_step_13935]
    rfl
  simp only [hig, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem lin_indep_of_sum_lem_2 {R N ι : Type} [Ring R] [AddCommGroup N]
    {_m : Module R N} [Fintype ι] {v : ι → N}
    (h : ∀ g : ι → R, ∑ k, g k • v k = 0 → ∀ k, g k = 0) : LinearIndependent R v :=
  (Fintype.linearIndependent_iff (R := R) (v := v)).2 h


end aux_sym_5167.aux_sym_6953
