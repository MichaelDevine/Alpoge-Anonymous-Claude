module
public import Proofs.WittSubspace.WittSubspaceHelpersNsHelpersSumEq2014

@[expose] public section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs66.WittSubspaceHelpersNs
open MvPolynomial WittJetPolynomials PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4 Arithmetic2.V.EffectiveForm
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166 wittMvpolyPolyDef_6)
open Arithmetic2.WittSubspaceWeightNs10.Core (PolynomialRingsNs1582)
open Fintype (card)

section Section
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

def wittDef_24 {σ S : Type} [DecidableEq σ] [CommRing S] {r' r : ℕ}
    (x : ArtinGaloisNs1088 p (σ ⊕ Fin r) S) (ν : (σ ⊕ Fin r) × Fin r' → WittVector p S) :
    σ ⊕ Fin r → Fin r' ⊕ Fin r → S :=
  fun l => Sum.elim (fun a => (x l).coeff 0 * (ν (l, a)).coeff 0)
    fun k => if l = .inr k then (x (.inr k)).coeff 0 else 0

def wittSubspaceDef_876 (K σ : Type) [Field K] (r' r : ℕ) :
    ArtinGaloisNs1088 p (σ ⊕ Fin r) (CoreArithmeticNs16 K fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) :=
  fun l => threeSiteGhzOrWittVar p _ K (.inl l)

def wittDef_50 (K σ : Type) [Field K] (r' r : ℕ) :
    (σ ⊕ Fin r) × Fin r' → WittVector p (CoreArithmeticNs16 K fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) :=
  fun la => threeSiteGhzOrWittVar p _ K (.inr la)

def wittSubspaceDef_1052 (K σ : Type) [Field K] [DecidableEq σ] (r' r w : ℕ) (Q : MatrixLinearNs166 K (m + 1) (σ ⊕ Fin r))
    (I : CombinatoricsGraphNs4 fun _ : Fin r' ⊕ Fin r => m + 1) :
    CoreArithmeticNs16 K fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1 :=
  (matrix_linear_prop_of_mvpoly_poly_lem_16 p m (wittDef_24 (wittSubspaceDef_876 (p := p) (m := m) K σ r' r) (wittDef_50 K σ r' r))
    (poly_tot_deg_mem_of_mvpoly_lem p m w (shift p m (wittSubspaceDef_876 K σ r' r) Q))).coeff I

lemma witt_subspace_prop_of_witt_lem_74 {K Ω σ : Type} [Field K] [Field Ω] [Algebra K Ω] [DecidableEq σ]
    {r' r : ℕ} (w : ℕ) (Q : MatrixLinearNs166 K (m + 1) (σ ⊕ Fin r)) (I : CombinatoricsGraphNs4 fun _ : Fin r' ⊕ Fin r => m + 1)
    (x : ArtinGaloisNs1088 p (σ ⊕ Fin r) Ω) (ν : (σ ⊕ Fin r) × Fin r' → WittVector p Ω) :
    ev K _ (Sum.elim x ν) (wittSubspaceDef_1052 (p := p) (m := m) K σ r' r w Q I) =
      (matrix_linear_prop_of_mvpoly_poly_lem_16 p m (wittDef_24 x ν) (poly_tot_deg_mem_of_mvpoly_lem p m w (shift p m x Q))).coeff I := by
  classical
  set φ := ev K (fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) (Sum.elim x ν) with hφ
  have hu : ∀ (v : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r') (j : ℕ), j < m + 1 →
      φ ((threeSiteGhzOrWittVar p (fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) K v).coeff j) =
        (Sum.elim x ν v).coeff j := by
    intro v j hj
    have hX : (threeSiteGhzOrWittVar p (fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) K v).coeff j =
        X (⟨(v, j), hj⟩ : ConvexMeasureNs106 fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) := by
      simp only [PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.threeSiteGhzOrWittVar, WittVector.coeff_mk, hj, ↓reduceDIte]
      rfl
    rw [hX, hφ]
    exact PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.ideal_eq_lem_354 (p := p) (K := K) (Sum.elim x ν) _
  have hcols : (fun l k => (φ : _ →+* Ω)
      (wittDef_24 (wittSubspaceDef_876 (p := p) (m := m) K σ r' r) (wittDef_50 K σ r' r) l k)) =
      wittDef_24 x ν := by
    funext l k
    rcases k with a | k
    · simp only [wittDef_24, Sum.elim_inl, wittSubspaceDef_876, wittDef_50, RingHom.coe_coe, map_mul]
      rw [hu _ 0 (Nat.succ_pos m), hu _ 0 (Nat.succ_pos m)]
      rfl
    · simp only [wittDef_24, Sum.elim_inr, wittSubspaceDef_876, RingHom.coe_coe]
      split_ifs
      · rw [hu _ 0 (Nat.succ_pos m)]
        rfl
      · exact map_zero _
  have hshift : shift p m (ArtinGaloisNs1088.map (φ : _ →+* Ω) (wittSubspaceDef_876 (p := p) (m := m) K σ r' r)) Q =
      shift p m x Q := by
    refine core_arithmetic_eq_lem_17674 (fun l j hj => ?_) Q
    simp only [ArtinGaloisNs1088.map, wittSubspaceDef_876, WittVector.map_coeff, RingHom.coe_coe]
    rw [hu _ j hj]
    rfl
  have h1 : φ (wittSubspaceDef_1052 (p := p) (m := m) K σ r' r w Q I) =
      ((matrix_linear_prop_of_mvpoly_poly_lem_16 p m (wittDef_24 (wittSubspaceDef_876 (p := p) (m := m) K σ r' r) (wittDef_50 K σ r' r))
        (poly_tot_deg_mem_of_mvpoly_lem p m w (shift p m (wittSubspaceDef_876 K σ r' r) Q))).map (φ : _ →+* Ω)).coeff I :=
    (coeff_map _ _ _).symm
  rw [h1, polynomial_rings_eq_lem_446, witt_subspace_eq_lem_3470, witt_subspace_eq_of_coeff_lem_6 φ, hshift, hcols]

lemma witt_subspace_mem_lem_84 {ι K : Type} [CommRing K] {dep : ι → ℕ} {γ γ' : ℝ} (h : γ ≤ γ')
    {f : CoreArithmeticNs16 K dep} (hf : f ∈ IsSubmoduleAbsLePred p dep K 1 γ) : f ∈ IsSubmoduleAbsLePred p dep K 1 γ' := by
  rw [supp_iff_lem_50] at hf ⊢
  exact fun a ha => (hf a ha).trans h

omit [Fact p.Prime] in
lemma witt_subspace_le_lem_214 {ι : Type} {dep : ι → ℕ} (a : CombinatoricsGraphNs4 dep) :
    0 ≤ deg_ne_lem p (1 : ι → ℝ) a := by
  rw [deg_ne_lem, Finsupp.weight_apply]
  exact Finset.sum_nonneg fun v _ => by
    simp only [Pi.one_apply, one_mul, val_iff_lem_160, nsmul_eq_mul]
    positivity

lemma witt_subspace_mem_lem_580 {ι K : Type} [CommRing K] {dep : ι → ℕ} :
    (1 : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K 1 0 := by
  rw [supp_iff_lem_50]
  intro a ha
  have : a = 0 := by
    have h1 : (1 : CoreArithmeticNs16 K dep) = monomial 0 1 := rfl
    rw [h1] at ha
    simpa using support_monomial_subset ha
  subst this
  simp [deg_ne_lem]

lemma witt_subspace_mem_lem_152 {ι K : Type} [CommRing K] {dep : ι → ℕ} {γ : ℝ} {f : CoreArithmeticNs16 K dep}
    (hf : f ∈ IsSubmoduleAbsLePred p dep K 1 γ) (n : ℕ) : f ^ n ∈ IsSubmoduleAbsLePred p dep K 1 (n * γ) := by
  induction n with
  | zero => simpa using witt_subspace_mem_lem_580
  | succ n ih =>
    rw [pow_succ]
    have := witt_subspace_mem_lem_190 ih hf
    convert this using 2
    push_cast
    ring

lemma witt_subspace_mem_lem_162 {ι K : Type} [CommRing K] (v : ConvexMeasureNs106 fun _ : ι => m + 1)
    (core_arithmetic_eq_lem_15176 : v.1.2 = 0) : (X v : CoreArithmeticNs16 K fun _ : ι => m + 1) ∈ IsSubmoduleAbsLePred p _ K 1 (1 / (p : ℝ) ^ m) := by
  rw [supp_iff_lem_50]
  intro a ha
  have : a = Finsupp.single v 1 := by simpa using support_monomial_subset ha
  subst this
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum_single_index, Pi.one_apply, one_mul, val_iff_lem_160, core_arithmetic_eq_lem_15176,
    one_smul, zero_add, pow_one, zero_smul]
  rw [pow_succ]
  field_simp
  rfl

lemma coeff_mem_lem_92 {ι κ K : Type} [CommRing K] {dep : ι → ℕ}
    {F G : CoreArithmeticNs16 (CoreArithmeticNs16 K dep) fun _ : κ => m + 1} {γ γ' : ℝ} (hF : ∀ b, F.coeff b ∈ IsSubmoduleAbsLePred p dep K 1 γ)
    (hG : ∀ b, G.coeff b ∈ IsSubmoduleAbsLePred p dep K 1 γ') : ∀ b, (F * G).coeff b ∈ IsSubmoduleAbsLePred p dep K 1 (γ + γ') := by
  classical
  intro b
  rw [coeff_mul]
  exact Submodule.sum_mem _ fun x _ => witt_subspace_mem_lem_190 (hF _) (hG _)

lemma coeff_mem_lem_190 {ι κ K : Type} [CommRing K] {dep : ι → ℕ} :
    ∀ b, (1 : CoreArithmeticNs16 (CoreArithmeticNs16 K dep) fun _ : κ => m + 1).coeff b ∈ IsSubmoduleAbsLePred p dep K 1 0 := by
  classical
  intro b
  rw [coeff_one]
  split_ifs
  · exact witt_subspace_mem_lem_580
  · exact Submodule.zero_mem _

lemma coeff_mem_lem_238 {ι κ K : Type} [CommRing K] {dep : ι → ℕ}
    {F : CoreArithmeticNs16 (CoreArithmeticNs16 K dep) fun _ : κ => m + 1} {γ : ℝ} (hF : ∀ b, F.coeff b ∈ IsSubmoduleAbsLePred p dep K 1 γ) (n : ℕ) :
    ∀ b, (F ^ n).coeff b ∈ IsSubmoduleAbsLePred p dep K 1 (n * γ) := by
  induction n with
  | zero => simpa using coeff_mem_lem_190 (p := p) (m := m)
  | succ n ih =>
    rw [pow_succ]
    intro b
    have := coeff_mem_lem_92 ih hF b
    convert this using 2
    push_cast
    ring

lemma coeff_sum_prod_mem_lem_2 {ι κ K α : Type} [CommRing K] {dep : ι → ℕ}
    (s : Finset α) (F : α → CoreArithmeticNs16 (CoreArithmeticNs16 K dep) fun _ : κ => m + 1) (γ : α → ℝ)
    (hF : ∀ i ∈ s, ∀ b, (F i).coeff b ∈ IsSubmoduleAbsLePred p dep K 1 (γ i)) :
    ∀ b, (∏ i ∈ s, F i).coeff b ∈ IsSubmoduleAbsLePred p dep K 1 (∑ i ∈ s, γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeff_mem_lem_190 (p := p) (m := m)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact coeff_mem_lem_92 (hF i (Finset.mem_insert_self i s))
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

lemma witt_subspace_prop_lem_342 {K σ : Type} [Field K] {r' r : ℕ} {γ : ℝ}
    {f : CoreArithmeticNs16 K fun _ : σ ⊕ Fin r => m + 1} (hf : f ∈ IsSubmoduleAbsLePred p _ K 1 γ) :
    ev K _ (wittSubspaceDef_876 (p := p) (m := m) K σ r' r) f ∈ IsSubmoduleAbsLePred p _ K 1 γ := by
  let φ : (ConvexMeasureNs106 fun _ : σ ⊕ Fin r => m + 1) →
      ConvexMeasureNs106 fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1 :=
    fun v => ⟨(.inl v.1.1, v.1.2), v.2⟩
  have hφ : Function.Injective φ := by
    intro v w h
    apply Subtype.ext
    have h' := congrArg Subtype.val h
    simp only [φ, Prod.mk.injEq, Sum.inl.injEq] at h'
    exact Prod.ext h'.1 h'.2
  have he : ev K _ (wittSubspaceDef_876 (p := p) (m := m) K σ r' r) f = rename φ f := by
    have : ev K _ (wittSubspaceDef_876 (p := p) (m := m) K σ r' r) = rename φ := by
      apply MvPolynomial.algHom_ext
      intro v
      rw [PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.ideal_eq_lem_354, rename_X]
      simp only [wittSubspaceDef_876, PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.threeSiteGhzOrWittVar, WittVector.coeff_mk]
      split_ifs with h
      · rfl
      · exact absurd v.2 h
    rw [this]
  classical
  rw [he, supp_iff_lem_50]
  rw [supp_iff_lem_50] at hf
  intro a ha
  rw [support_rename_of_injective hφ, Finset.mem_image] at ha
  obtain ⟨c, hc, rfl⟩ := ha
  refine le_trans (le_of_eq ?_) (hf c hc)
  simp only [deg_ne_lem, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_smul])]
  rfl

lemma witt_subspace_mem_of_supp_lem {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] (d : ℕ)
    (Q : CoreArithmeticNs16 K fun _ : ι => m + 1) (hQ : ∀ b ∈ Q.support, ∀ l, absDef_436 p b l ≤ (d + 1) * p ^ m)
    (a : CombinatoricsGraphNs4 fun _ : ι => m + 1) :
    PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.D p K a Q ∈
      IsSubmoduleAbsLePred p _ K 1 (((card ι * (d + 1) : ℕ) : ℝ) - deg_ne_lem p 1 a) := by
  rw [supp_iff_lem_50]
  intro c hc
  obtain ⟨b, hb, h_step_hyp_57022⟩ := supp_exists_lem_6 hc
  rw [sum_eq_lem_1924, sum_eq_lem_1924]
  have hsum : ∑ i, absDef_436 p b i = ∑ i, absDef_436 p c i + ∑ i, absDef_436 p a i := by
    rw [h_step_hyp_57022]; simp [Finset.sum_add_distrib]
  have hb' : ∑ i, absDef_436 p b i ≤ card ι * ((d + 1) * p ^ m) := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset ι) (absDef_436 p b) ((d + 1) * p ^ m)
      (fun i _ => hQ b hb i)
    simpa using this
  have hp : (0 : ℝ) < (p : ℝ) ^ m := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  rw [div_le_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
  have h1 : ((∑ i, absDef_436 p c i : ℕ) : ℝ) + ((∑ i, absDef_436 p a i : ℕ) : ℝ) ≤
      ((card ι * ((d + 1) * p ^ m) : ℕ) : ℝ) := by
    exact_mod_cast hsum ▸ hb'
  push_cast at h1 ⊢
  nlinarith

lemma coeff_mem_lem_202 {ι K : Type} [Field K] (i : ι) :
    (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K i).coeff 0 ∈ IsSubmoduleAbsLePred p _ K 1 (1 / (p : ℝ) ^ m) := by
  have : (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K i).coeff 0 = X ⟨(i, 0), Nat.succ_pos m⟩ := by
    simp [PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.threeSiteGhzOrWittVar, WittVector.coeff_mk]
  rw [this]
  exact witt_subspace_mem_lem_162 _ rfl

lemma witt_subspace_prop_lem_856 {K σ : Type} [Field K] [DecidableEq σ] {r' r : ℕ}
    (l : σ ⊕ Fin r) (k : Fin r' ⊕ Fin r) :
    wittDef_24 (wittSubspaceDef_876 (p := p) (m := m) K σ r' r) (wittDef_50 K σ r' r) l k ∈
      IsSubmoduleAbsLePred p _ K 1 (2 / (p : ℝ) ^ m) := by
  rcases k with a | k
  · have := witt_subspace_mem_lem_190 (coeff_mem_lem_202 (p := p) (m := m) (K := K) (Sum.inl l))
      (coeff_mem_lem_202 (p := p) (m := m) (K := K) (Sum.inr (l, a)))
    refine witt_subspace_mem_lem_84 (le_of_eq ?_) this
    ring
  · simp only [wittDef_24, Sum.elim_inr]
    split_ifs
    · refine witt_subspace_mem_lem_84 ?_ (coeff_mem_lem_202 (p := p) (m := m) (K := K) _)
      have : (0 : ℝ) ≤ 1 / (p : ℝ) ^ m := by positivity
      have h2 : 2 / (p : ℝ) ^ m = 2 * (1 / (p : ℝ) ^ m) := by ring
      linarith
    · exact Submodule.zero_mem _

omit [Fact p.Prime] in
lemma coeff_mem_lem_156 {ι κ K : Type} [CommRing K] {dep : ι → ℕ} {γ : ℝ} {c : CoreArithmeticNs16 K dep}
    (hc : c ∈ IsSubmoduleAbsLePred p dep K 1 γ) (w : ConvexMeasureNs106 fun _ : κ => m + 1) (b : CombinatoricsGraphNs4 fun _ : κ => m + 1) :
    (C c * X w : CoreArithmeticNs16 (CoreArithmeticNs16 K dep) fun _ : κ => m + 1).coeff b ∈ IsSubmoduleAbsLePred p dep K 1 γ := by
  classical
  rw [coeff_C_mul, coeff_X]
  split_ifs
  · rw [mul_one]; exact hc
  · rw [mul_zero]; exact Submodule.zero_mem _

lemma sum_prop_lem_26 {K σ : Type} [Field K] [DecidableEq σ] {r' r : ℕ}
    (v : ConvexMeasureNs106 fun _ : σ ⊕ Fin r => m + 1) (b : CombinatoricsGraphNs4 fun _ : Fin r' ⊕ Fin r => m + 1) :
    (∑ k, C (wittDef_24 (wittSubspaceDef_876 (p := p) (m := m) K σ r' r) (wittDef_50 K σ r' r) v.1.1 k ^
        p ^ v.1.2) * (X ⟨(k, v.1.2), v.2⟩ : CoreArithmeticNs16 _ fun _ : Fin r' ⊕ Fin r => m + 1)).coeff b ∈
      IsSubmoduleAbsLePred p _ K 1 (2 * val_iff_lem_160 p v) := by
  rw [coeff_sum]
  refine Submodule.sum_mem _ fun k _ => coeff_mem_lem_156 ?_ _ _
  refine witt_subspace_mem_lem_84 (le_of_eq ?_) (witt_subspace_mem_lem_152 (witt_subspace_prop_lem_856 v.1.1 k) _)
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [val_iff_lem_160]
  push_cast
  rw [pow_succ, pow_succ]
  field_simp

lemma witt_subspace_prop_of_supp_coeff_lem {K σ : Type} [Field K] [DecidableEq σ] {r' r : ℕ} {θ : ℝ}
    (F : CoreArithmeticNs16 (CoreArithmeticNs16 K fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) fun _ : σ ⊕ Fin r => m + 1)
    (hF : ∀ a, F.coeff a ∈ IsSubmoduleAbsLePred p _ K 1 (θ - deg_ne_lem p 1 a)) (IsPolyCoeffNatDegLePred6 : ∀ a ∈ F.support, deg_ne_lem p 1 a ≤ θ)
    (I : CombinatoricsGraphNs4 fun _ : Fin r' ⊕ Fin r => m + 1) :
    (matrix_linear_prop_of_mvpoly_poly_lem_16 p m (wittDef_24 (wittSubspaceDef_876 (p := p) (m := m) K σ r' r) (wittDef_50 K σ r' r))
      F).coeff I ∈
      IsSubmoduleAbsLePred p _ K 1 (2 * θ) := by
  classical
  rw [F.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [matrix_linear_prop_of_mvpoly_poly_lem_16, aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  have mvpoly_poly_tot_deg_le_lem_206 := coeff_sum_prod_mem_lem_2 (p := p) (m := m) (K := K) a.support _ (fun v => a v * (2 * val_iff_lem_160 p v))
    (fun v _ => coeff_mem_lem_238 (sum_prop_lem_26 (K := K) (σ := σ) (r' := r') (r := r) v) (a v))
  have hC : ∀ b, (C (F.coeff a) : CoreArithmeticNs16 _ fun _ : Fin r' ⊕ Fin r => m + 1).coeff b ∈
      IsSubmoduleAbsLePred p _ K 1 (θ - deg_ne_lem p 1 a) := by
    intro b
    rw [coeff_C]
    split_ifs
    · exact hF a
    · exact Submodule.zero_mem _
  have := coeff_mem_lem_92 hC mvpoly_poly_tot_deg_le_lem_206 I
  refine witt_subspace_mem_lem_84 ?_ this
  have hsum : ∑ v ∈ a.support, (a v : ℝ) * (2 * val_iff_lem_160 p v) = 2 * deg_ne_lem p 1 a := by
    simp only [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, nsmul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [hsum]
  have := IsPolyCoeffNatDegLePred6 a ha
  linarith

lemma witt_subspace_prop_of_supp_lem_2 {K σ : Type} [Field K] [Fintype σ] [DecidableEq σ] {r' r : ℕ}
    (D w : ℕ) (Q : MatrixLinearNs166 K (m + 1) (σ ⊕ Fin r))
    (hQ : ∀ a ∈ Q.support, ∀ l, absDef_436 p a l ≤ (D + 1) * p ^ m)
    (I : CombinatoricsGraphNs4 fun _ : Fin r' ⊕ Fin r => m + 1) :
    wittSubspaceDef_1052 (p := p) (m := m) K σ r' r w Q I ∈
      IsSubmoduleAbsLePred p _ K 1 (3 * (card (σ ⊕ Fin r) * (D + 1)) : ℕ) := by
  classical
  have h_ne_zero_hyp_2022 : (0 : ℝ) ≤ ((card (σ ⊕ Fin r) * (D + 1) : ℕ) : ℝ) := by positivity
  have hF : ∀ a, (poly_tot_deg_mem_of_mvpoly_lem p m w (shift p m (wittSubspaceDef_876 (p := p) (m := m) K σ r' r) Q)).coeff a ∈
      IsSubmoduleAbsLePred p _ K 1 (((card (σ ⊕ Fin r) * (D + 1) : ℕ) : ℝ) - deg_ne_lem p 1 a) := by
    intro a
    rw [poly_tot_deg_mem_of_mvpoly_lem, coeff_weightedHomogeneousComponent]
    split_ifs
    · rw [matrix_linear_eq_lem_4510]
      exact witt_subspace_prop_lem_342 (witt_subspace_mem_of_supp_lem D Q hQ a)
    · exact Submodule.zero_mem _
  have IsPolyCoeffNatDegLePred6 : ∀ a ∈ (poly_tot_deg_mem_of_mvpoly_lem p m w (shift p m (wittSubspaceDef_876 (p := p) (m := m) K σ r' r) Q)).support,
      deg_ne_lem p 1 a ≤ ((card (σ ⊕ Fin r) * (D + 1) : ℕ) : ℝ) := by
    intro a ha
    have coeff_ne_zero_of_val_lem := mem_support_iff.mp ha
    have h := hF a
    rw [supp_iff_lem_50] at h
    obtain ⟨c, hc⟩ : ((poly_tot_deg_mem_of_mvpoly_lem p m w (shift p m (wittSubspaceDef_876 (p := p) (m := m) K σ r' r) Q)).coeff
        a).support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr fun h => coeff_ne_zero_of_val_lem (support_eq_empty.mp h)
    have := h c hc
    have := witt_subspace_le_lem_214 (p := p) c
    linarith
  refine witt_subspace_mem_lem_84 ?_ (witt_subspace_prop_of_supp_coeff_lem _ hF IsPolyCoeffNatDegLePred6 I)
  push_cast
  push_cast at h_ne_zero_hyp_2022
  linarith

lemma witt_subspace_eq_lem_1474 {ι S : Type} [Fintype ι] [DecidableEq ι] [CommRing S]
    (P : CoreArithmeticNs16 S fun _ : ι => m + 1) :
    matrix_linear_prop_of_mvpoly_poly_lem_16 p m (fun l k : ι => if l = k then (1 : S) else 0) P = P := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have h : matrix_linear_prop_of_mvpoly_poly_lem_16 p m (fun l k : ι => if l = k then (1 : S) else 0) = AlgHom.id S _ := by
    apply MvPolynomial.algHom_ext
    intro v
    simp only [matrix_linear_prop_of_mvpoly_poly_lem_16, aeval_X, AlgHom.id_apply]
    rw [Finset.sum_eq_single v.1.1]
    · simp
      rfl
    · intro k _ hk
      simp [Ne.symm hk, hp]
    · simp
  rw [h]
  rfl

lemma witt_subspace_prop_of_witt_coeff_lem_2 (hInv : PolynomialRingsNs112) {K Ω σ κ : Type} [Field K] [CharP K p] [Field Ω]
    [Algebra K Ω] [Finite σ] [DecidableEq σ] [Fintype κ] {r' r : ℕ}
    (Q : MatrixLinearNs166 K (m + 1) (σ ⊕ Fin r)) (x : ArtinGaloisNs1088 p (σ ⊕ Fin r) Ω) (A : σ ⊕ Fin r → κ → Ω)
    (ν : (σ ⊕ Fin r) × Fin r' → WittVector p Ω) (w : ℕ) (hx : ∀ l, (x l).coeff 0 ≠ 0)
    (hw : WittSubspaceWeightNs2 p m w (shift p m x Q)) (polynomial_rings_eq_lem_5442 : IsWittSubspacePropPred36 p m K x fun l k => (x l).coeff 0 * A l k)
    (h_mem_hyp_2074 : ∀ z : σ → Ω, ∃ (b : κ → Ω) (b' : Fin r' → Ω),
      ∀ s, z s = ∑ k, A (.inl s) k * b k + ∑ a, (ν (.inl s, a)).coeff 0 * b' a)
    (hP : poly_tot_deg_mem_of_mvpoly_lem p m w (shift p m x Q) ≠ 0) :
    matrix_linear_prop_of_mvpoly_poly_lem_16 p m (wittDef_24 x ν) (poly_tot_deg_mem_of_mvpoly_lem p m w (shift p m x Q)) ≠ 0 := by
  have := Fintype.ofFinite σ
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  intro hT
  apply hP
  choose matrix_det_ne_zero_of_lin_indep_lem_4 prop_fld_1236 h_ne_zero_hyp_1932 using fun l' : σ ⊕ Fin r => h_mem_hyp_2074 fun s =>
    (if (Sum.inl s : σ ⊕ Fin r) = l' then (1 : Ω) else 0) / (x (.inl s)).coeff 0
  let CoreArithmeticNs782 : Fin r' ⊕ Fin r → σ ⊕ Fin r → Ω := fun a l' => Sum.elim (fun a => prop_fld_1236 l' a)
    (fun k => (if (Sum.inr k : σ ⊕ Fin r) = l' then (1 : Ω) else 0) / (x (.inr k)).coeff 0 -
      ∑ a, (ν (.inr k, a)).coeff 0 * prop_fld_1236 l' a - ∑ k', A (.inr k) k' * matrix_det_ne_zero_of_lin_indep_lem_4 l' k') a
  let b : κ → σ ⊕ Fin r → Ω := fun k l' => matrix_det_ne_zero_of_lin_indep_lem_4 l' k
  have card_le_lem_1152 : ∀ l l', (if l = l' then (1 : Ω) else 0) = ∑ a, wittDef_24 x ν l a * CoreArithmeticNs782 a l' +
      ∑ k, algebraMap Ω Ω ((x l).coeff 0 * A l k) * b k l' := by
    intro l l'
    rcases l with s | k
    · have h := h_ne_zero_hyp_1932 l' s
      have hx0 := hx (.inl s)
      simp only [wittDef_24, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, CoreArithmeticNs782, b,
        reduceCtorEq, ite_false, zero_mul, Finset.sum_const_zero, add_zero,
        Algebra.algebraMap_self, RingHom.id_apply]
      have e1 : ∑ a, (x (.inl s)).coeff 0 * (ν (.inl s, a)).coeff 0 * prop_fld_1236 l' a +
          ∑ k, (x (.inl s)).coeff 0 * A (.inl s) k * matrix_det_ne_zero_of_lin_indep_lem_4 l' k = (x (.inl s)).coeff 0 *
          (∑ k, A (.inl s) k * matrix_det_ne_zero_of_lin_indep_lem_4 l' k + ∑ a, (ν (.inl s, a)).coeff 0 * prop_fld_1236 l' a) := by
        simp only [mul_add, Finset.mul_sum, mul_assoc]
        ring
      rw [e1, ← h]
      field_simp
    · have hx0 := hx (.inr k)
      simp only [wittDef_24, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, CoreArithmeticNs782, b,
        Algebra.algebraMap_self, RingHom.id_apply, Sum.inr.injEq, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      field_simp
      simp only [Finset.mul_sum, mul_assoc]
      ring
  have key := hInv p m K Ω (σ ⊕ Fin r) κ (σ ⊕ Fin r) Q x (fun l k => (x l).coeff 0 * A l k) w hw
    polynomial_rings_eq_lem_5442 Ω (fun l l' => ∑ a, wittDef_24 x ν l a * CoreArithmeticNs782 a l') b
  have h_eq_hyp_9734 : (fun l a => ∑ a', wittDef_24 x ν l a' * CoreArithmeticNs782 a' a +
      ∑ k, algebraMap Ω Ω ((fun l k => (x l).coeff 0 * A l k) l k) * b k a) =
      fun l k => if l = k then (1 : Ω) else 0 := by
    funext l a
    exact (card_le_lem_1152 l a).symm
  rw [h_eq_hyp_9734, Algebra.algebraMap_self, MvPolynomial.map_id, witt_subspace_eq_lem_1474, ← sum_eq_of_prime_lem_2, hT, map_zero] at key
  exact key
end Section

end Arithmetic2.V.WittSubspaceNs66.WittSubspaceHelpersNs
