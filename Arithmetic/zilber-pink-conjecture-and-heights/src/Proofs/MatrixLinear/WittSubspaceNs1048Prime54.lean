module
public import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLtPart2
public import Proofs.CoreArithmetic.MatrixLinearNs1650PrimeZmod28

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open MvPolynomial

abbrev primeDef_54 (d n : ℕ) : Fin d → ℕ := fun _ => n

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

def wittSubspaceDef_382 (v : Fin 3) (e : ℕ) : ArtinGaloisNs1088 p (Fin 2) (CoreArithmeticNs16 K (primeDef_54 3 (m + 1))) :=
  ![sig v e (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K) 0, sig v e (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K) 1]

def submoduleDef_8 : ConvexMeasureNs106 (primeDef_54 3 (m + 1)) := ⟨(1, 0), Nat.succ_pos m⟩

def IsSubmoduleAbsLePred14 (s : ℝ) : Submodule K (CoreArithmeticNs16 K (primeDef_54 3 (m + 1))) :=
  restrictSupport K {a | s ≤ (a (submoduleDef_8 m) : ℝ) / (p : ℝ) ^ m}

def submoduleDef_190 (v : Fin 3) (e : ℕ) (g : ℝ) : Submodule K (CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) :=
  ⨅ I : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1)), (IsSubmoduleAbsLePred14 p K m (g - (e + m + 1) * deg_ne_lem p 1 I)).comap
    ((ev K _ (wittSubspaceDef_382 p K m v e)).toLinearMap ∘ₗ D p K I)

def TensorLiouvilleNs122 (r : ℕ) (l T s : ℝ) : Submodule K (CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) :=
  (⨅ i : Fin 2, IsSubmoduleAbsLePred p _ K (wittSubspaceDef_564 {i}) (T * (l + s))) ⊓
    ⨅ (v : Fin 3) (e : ℕ) (_ : 1 ≤ e) (_ : e ≤ r), submoduleDef_190 p K m v e (T * ((e - 1) * l - s * e))

def IsSubmoduleAbsIffPred14 (r : ℕ) (l T s δ : ℝ) : Submodule K (CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) :=
  Submodule.span K {x | ∃ P ∈ TensorLiouvilleNs122 p K m r l T s, ∃ A ∈ IsSubmoduleAbsLePred p _ K 1 δ, x = P * A}

variable {p K m} {r : ℕ} {l T T' s s' δ δ' : ℝ} {P P' : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))}

theorem witt_subspace_iff_lem_34 {v : Fin 3} {e : ℕ} {g : ℝ} : P ∈ submoduleDef_190 p K m v e g ↔
    ∀ I, ev K _ (wittSubspaceDef_382 p K m v e) (D p K I P) ∈ IsSubmoduleAbsLePred14 p K m (g - (e + m + 1) * deg_ne_lem p 1 I) := by
  simp only [submoduleDef_190, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_comp,
    Function.comp_apply, AlgHom.toLinearMap_apply]

theorem witt_subspace_iff_lem_44 : P ∈ TensorLiouvilleNs122 p K m r l T s ↔ (∀ i : Fin 2, P ∈ IsSubmoduleAbsLePred p _ K (wittSubspaceDef_564 {i}) (T * (l + s))) ∧
    ∀ (v : Fin 3) (e : ℕ), 1 ≤ e → e ≤ r → P ∈ submoduleDef_190 p K m v e (T * ((e - 1) * l - s * e)) := by
  simp only [TensorLiouvilleNs122, Submodule.mem_inf, Submodule.mem_iInf]

omit [Fact p.Prime] in
private theorem supp_iff_lem_2 {Q : CoreArithmeticNs16 K (primeDef_54 3 (m + 1))} :
    Q ∈ IsSubmoduleAbsLePred14 p K m s ↔ ∀ a ∈ Q.support, s ≤ (a (submoduleDef_8 m) : ℝ) / (p : ℝ) ^ m := Iff.rfl

omit [Fact p.Prime] in
private theorem witt_subspace_mem_lem_60 {Q : CoreArithmeticNs16 K (primeDef_54 3 (m + 1))} (h : Q ∈ IsSubmoduleAbsLePred14 p K m s) (hs : s' ≤ s) :
    Q ∈ IsSubmoduleAbsLePred14 p K m s' :=
  supp_iff_lem_2.2 fun a ha => hs.trans (supp_iff_lem_2.1 h a ha)

omit [Fact p.Prime] in
private theorem prime_mem_lem_12 (Q : CoreArithmeticNs16 K (primeDef_54 3 (m + 1))) (hs : s ≤ 0) : Q ∈ IsSubmoduleAbsLePred14 p K m s :=
  supp_iff_lem_2.2 fun _ _ => hs.trans (by positivity)

omit [Fact p.Prime] in
private theorem witt_subspace_mem_lem_6 {Q R : CoreArithmeticNs16 K (primeDef_54 3 (m + 1))} (h : Q ∈ IsSubmoduleAbsLePred14 p K m s)
    (h' : R ∈ IsSubmoduleAbsLePred14 p K m s') : Q * R ∈ IsSubmoduleAbsLePred14 p K m (s + s') := by
  refine supp_iff_lem_2.2 fun a ha => ?_
  obtain ⟨b, hb, c, hc, rfl⟩ := supp_exists_lem_20 ha
  rw [Finsupp.add_apply, Nat.cast_add, add_div]
  exact add_le_add (supp_iff_lem_2.1 h b hb) (supp_iff_lem_2.1 h' c hc)

private theorem witt_subspace_mem_lem_394 {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ} {Q : CoreArithmeticNs16 K dep}
    (h : Q ∈ IsSubmoduleAbsLePred p dep K ω γ) (hγ : γ ≤ γ') : Q ∈ IsSubmoduleAbsLePred p dep K ω γ' :=
  supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 h a ha).trans hγ

private theorem witt_subspace_mem_lem_580 {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} :
    (1 : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K ω 0 := by
  simpa using abs_mem_lem_232 (Submodule.zero_mem (IsSubmoduleAbsLePred p dep K ω 0)) 0

private theorem witt_subspace_le_lem_214 {ι : Type} {dep : ι → ℕ} (a : CombinatoricsGraphNs4 dep) : 0 ≤ deg_ne_lem p 1 a :=
  witt_subspace_le_lem_98 (fun _ => by norm_num) a

private theorem witt_subspace_mem_lem_486 {v : Fin 3} {e : ℕ} {g g' : ℝ} (h : P ∈ submoduleDef_190 p K m v e g)
    (hg : g' ≤ g) : P ∈ submoduleDef_190 p K m v e g' :=
  witt_subspace_iff_lem_34.2 fun I => witt_subspace_mem_lem_60 (witt_subspace_iff_lem_34.1 h I) (sub_le_sub_right hg _)

private theorem witt_subspace_le_lem_654 (v : Fin 3) (e : ℕ) (P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) :
    P ∈ submoduleDef_190 p K m v e 0 :=
  witt_subspace_iff_lem_34.2 fun I => prime_mem_lem_12 _ (sub_nonpos.2 (mul_nonneg (by positivity)
    (witt_subspace_le_lem_214 I)))

theorem witt_subspace_mem_lem_214 {v : Fin 3} {e : ℕ} {g g' : ℝ} (h : P ∈ submoduleDef_190 p K m v e g)
    (h' : P' ∈ submoduleDef_190 p K m v e g') : P * P' ∈ submoduleDef_190 p K m v e (g + g') := by
  classical
  refine witt_subspace_iff_lem_34.2 fun I => ?_
  rw [sum_mem_lem_210, map_sum]
  refine Submodule.sum_mem _ fun q hq => ?_
  rw [map_mul]
  refine witt_subspace_mem_lem_60 (witt_subspace_mem_lem_6 (witt_subspace_iff_lem_34.1 h q.1) (witt_subspace_iff_lem_34.1 h' q.2)) (le_of_eq ?_)
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hq, witt_subspace_le_lem_1044]
  ring

theorem witt_subspace_mem_lem_396 {v : Fin 3} {e : ℕ} {g : ℝ} (h : P ∈ submoduleDef_190 p K m v e g)
    (I : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) : D p K I P ∈ submoduleDef_190 p K m v e (g - (e + m + 1) * deg_ne_lem p 1 I) := by
  classical
  refine witt_subspace_iff_lem_34.2 fun J => ?_
  have hJI : D p K J (D p K I P) = (D p K J * D p K I) P := rfl
  rw [hJI, sum_mem_lem_2046, LinearMap.sum_apply, map_sum]
  refine Submodule.sum_mem _ fun L hL => ?_
  rw [LinearMap.smul_apply, map_smul]
  refine Submodule.smul_mem _ _ (witt_subspace_mem_lem_60 (witt_subspace_iff_lem_34.1 h L) (le_of_eq ?_))
  have h_step_hyp_57022 : absDef_436 p (J + I) = absDef_436 p J + absDef_436 p I :=
    funext fun i => by simp only [absDef_436, Pi.add_apply, map_add]
  have IsPolyCoeffNatDegLePred6 : deg_ne_lem p 1 L = deg_ne_lem p 1 (J + I) := by
    rw [sum_eq_lem_1924, sum_eq_lem_1924 1 (J + I), (Set.Finite.mem_toFinset _).1 hL, h_step_hyp_57022]
  rw [IsPolyCoeffNatDegLePred6, witt_subspace_le_lem_1044]
  ring

theorem witt_subspace_mem_lem_268 : (1 : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) ∈ TensorLiouvilleNs122 p K m r l 0 s := by
  refine witt_subspace_iff_lem_44.2 ⟨fun _ => witt_subspace_mem_lem_394 witt_subspace_mem_lem_580 (by simp), fun v e _ _ => ?_⟩
  rw [zero_mul]; exact witt_subspace_le_lem_654 v e 1

theorem witt_subspace_mem_lem_480 (h : P ∈ TensorLiouvilleNs122 p K m r l T s) (h' : P' ∈ TensorLiouvilleNs122 p K m r l T' s) :
    P * P' ∈ TensorLiouvilleNs122 p K m r l (T + T') s := by
  obtain ⟨hd, core_arithmetic_eq_lem_15176⟩ := witt_subspace_iff_lem_44.1 h
  obtain ⟨hd', hv'⟩ := witt_subspace_iff_lem_44.1 h'
  refine witt_subspace_iff_lem_44.2 ⟨fun i => ?_, fun v e h1 h2 => ?_⟩
  · rw [add_mul]; exact witt_subspace_mem_lem_190 (hd i) (hd' i)
  · rw [add_mul]; exact witt_subspace_mem_lem_214 (core_arithmetic_eq_lem_15176 v e h1 h2) (hv' v e h1 h2)

theorem witt_subspace_mem_lem_202 (h : P ∈ TensorLiouvilleNs122 p K m r l T s) {I : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))}
    (hI : 2 * (m + 1) * deg_ne_lem p 1 I ≤ T) : D p K I P ∈ TensorLiouvilleNs122 p K m r l T (s + 1) := by
  obtain ⟨hd, core_arithmetic_eq_lem_15176⟩ := witt_subspace_iff_lem_44.1 h
  have core_arithmetic_exists_lem_828 := witt_subspace_le_lem_214 (p := p) I
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have val_fld_2864 : 0 ≤ T := le_trans (mul_nonneg (by positivity) core_arithmetic_exists_lem_828) hI
  refine witt_subspace_iff_lem_44.2 ⟨fun i => witt_subspace_mem_lem_394 (witt_subspace_mem_lem_516 I (hd i)) ?_, fun v e h1 h2 =>
    witt_subspace_mem_lem_486 (witt_subspace_mem_lem_396 (core_arithmetic_eq_lem_15176 v e h1 h2) I) ?_⟩
  · have : 0 ≤ deg_ne_lem p (wittSubspaceDef_564 {i}) I := witt_subspace_le_lem_98 (fun _ => by unfold wittSubspaceDef_564; split_ifs <;> norm_num) I
    nlinarith
  · have he : (1 : ℝ) ≤ e := Nat.one_le_cast.2 h1
    have he0 : (0 : ℝ) ≤ e := by linarith
    nlinarith [mul_nonneg (sub_nonneg.2 hI) he0, mul_nonneg (mul_nonneg core_arithmetic_exists_lem_828 (sub_nonneg.2 he)) hm0,
      mul_nonneg core_arithmetic_exists_lem_828 (sub_nonneg.2 he), mul_nonneg (mul_nonneg core_arithmetic_exists_lem_828 he0) hm0]

theorem witt_subspace_le_lem_122 (hl : 0 ≤ l) (hs : 0 ≤ s) (h0 : 0 ≤ T') (hT : T' ≤ T) (hd : (T - T') * l ≤ T) :
    TensorLiouvilleNs122 p K m r l T' s ≤ TensorLiouvilleNs122 p K m r l T (s + 1) := by
  intro Q hQ
  obtain ⟨h_step_hyp_3190, h_step_hyp_46874⟩ := witt_subspace_iff_lem_44.1 hQ
  refine witt_subspace_iff_lem_44.2 ⟨fun i => witt_subspace_mem_lem_394 (h_step_hyp_3190 i) ?_, fun v e h1 h2 => witt_subspace_mem_lem_486 (h_step_hyp_46874 v e h1 h2) ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right hT (add_nonneg hl hs)]
  · have he : (1 : ℝ) ≤ e := Nat.one_le_cast.2 h1
    nlinarith [mul_le_mul_of_nonneg_right hd (sub_nonneg.2 he),
      mul_nonneg (mul_nonneg (sub_nonneg.2 hT) hs) (by linarith : (0 : ℝ) ≤ e)]

private theorem matrix_linear_eq_lem_10918 (a : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) :
    deg_ne_lem p 1 a = deg_ne_lem p (wittSubspaceDef_564 {0}) a + deg_ne_lem p (wittSubspaceDef_564 {1}) a := by
  simp [sum_eq_lem_1924, Fin.sum_univ_two, wittSubspaceDef_564]

theorem witt_subspace_le_lem_594 : TensorLiouvilleNs122 p K m r l T s ≤ IsSubmoduleAbsLePred p _ K 1 (2 * (T * (l + s))) := by
  intro Q hQ
  have hd := (witt_subspace_iff_lem_44.1 hQ).1
  refine supp_iff_lem_50.2 fun a ha => ?_
  have h0 := supp_iff_lem_50.1 (hd 0) a ha
  have h1 := supp_iff_lem_50.1 (hd 1) a ha
  rw [matrix_linear_eq_lem_10918 a]
  linarith

variable (p m) in
private def primeDef_130 (v : ConvexMeasureNs106 (primeDef_54 3 (m + 1))) : ℤ := if v.1.1 = 1 then 0 else (p : ℤ) ^ v.1.2

omit [Fact p.Prime] in
private theorem witt_subspace_eq_lem_2724 (σ : ℤ) (t : Fin 3) :
    WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 K fun v => σ * primeDef_130 p m v) (if t = 1 then 0 else σ) m
      (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K t) := by
  intro j hj
  have hj' : j < primeDef_54 3 (m + 1) t := Nat.lt_succ_of_le hj
  have hc : (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K t).coeff j = X (⟨(t, j), hj'⟩ : ConvexMeasureNs106 (primeDef_54 3 (m + 1))) := by
    simp [threeSiteGhzOrWittVar, hj]
    rfl
  have hw : (if t = 1 then 0 else σ) * (p : ℤ) ^ j = σ * primeDef_130 p m ⟨(t, j), hj'⟩ := by
    by_cases ht : t = 1 <;> simp [primeDef_130, ht]
  rw [hc, hw]
  exact WittJetPolynomials.polynomial_rings_mem_lem_580 _ _

private theorem witt_subspace_eq_lem_1094 (σ : ℤ) (v : Fin 3) (e : ℕ) (i : Fin 2) :
    WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 K fun v => σ * primeDef_130 p m v) σ m (wittSubspaceDef_382 p K m v e i) := by
  have h0 : WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 K fun v => σ * primeDef_130 p m v) σ m (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 0) :=
    (witt_subspace_eq_lem_2724 σ 0).core_arithmetic_eq_lem_216 (by simp)
  have h1 : WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 K fun v => σ * primeDef_130 p m v) 0 m (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 1) :=
    (witt_subspace_eq_lem_2724 σ 1).core_arithmetic_eq_lem_216 (by simp)
  have h2 : WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 K fun v => σ * primeDef_130 p m v) σ m (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 2) :=
    (witt_subspace_eq_lem_2724 σ 2).core_arithmetic_eq_lem_216 (by simp)
  have hw : WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 K fun v => σ * primeDef_130 p m v) σ m
      (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 1 ^ e * threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 2) :=
    ((h1.pow e).mul h2).core_arithmetic_eq_lem_216 (by ring)
  have hd : WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 K fun v => σ * primeDef_130 p m v) σ m
      (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 1 ^ e * threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 2 -
        threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 0) := by
    rw [sub_eq_add_neg]
    exact hw.add h0.mvpoly_poly_eq_lem_14
  fin_cases v <;> fin_cases i <;> simp [wittSubspaceDef_382, sig] <;> first | exact hw | exact h0 | exact hd

private theorem sum_eq_of_supp_lem_2 {v : Fin 3} {e : ℕ} {a : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))} {c : K}
    {b : CombinatoricsGraphNs4 (primeDef_54 3 (m + 1))} (hb : b ∈ (ev K _ (wittSubspaceDef_382 p K m v e) (monomial a c)).support) :
    Finsupp.weight (primeDef_130 p m) b = ∑ i, (absDef_436 p a i : ℤ) := by
  have key : ∀ σ : ℤ, Finsupp.weight (fun v => σ * primeDef_130 p m v) b ≤ σ * ∑ i, (absDef_436 p a i : ℤ) := by
    intro σ
    refine WittJetPolynomials.supp_iff_of_mvpoly_poly_lem_8.1 (witt_subspace_mem_of_mono_supp_lem (Q := monomial a c) (WittJetPolynomials.mvpolyPolyDef_300 K fun v => σ * primeDef_130 p m v)
      (WittJetPolynomials.mono_mem_lem_14 _) (fun c => ?_) (z := wittSubspaceDef_382 p K m v e) (g := fun _ => σ)
      (fun i j hj => witt_subspace_eq_lem_1094 σ v e i j (Nat.le_of_lt_succ hj)) ?_) b hb
    · rw [MvPolynomial.algebraMap_eq]
      exact WittJetPolynomials.polynomial_rings_mem_lem_514 _ c
    · intro a' ha'
      obtain rfl := Finset.mem_singleton.1 (support_monomial_subset ha')
      exact le_of_eq (Finset.mul_sum _ _ _).symm
  have matrixLinearDef_1242 : ∀ σ : ℤ, Finsupp.weight (fun v => σ * primeDef_130 p m v) b =
      σ * Finsupp.weight (primeDef_130 p m) b := by
    intro σ
    simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h1 := key 1
  have h2 := key (-1)
  rw [matrixLinearDef_1242] at h1 h2
  linarith

private theorem supp_exists_lem {v : Fin 3} {e : ℕ} {I : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))}
    {b : CombinatoricsGraphNs4 (primeDef_54 3 (m + 1))} (hb : b ∈ (ev K _ (wittSubspaceDef_382 p K m v e) (D p K I P)).support) :
    ∃ a ∈ P.support, deg_ne_lem p 1 a =
      (Finsupp.weight (primeDef_130 p m) b : ℤ) * ((p : ℝ) / (p : ℝ) ^ (m + 1)) + deg_ne_lem p 1 I := by
  classical
  rw [(D p K I P).as_sum, map_sum] at hb
  obtain ⟨a', ha', hb'⟩ := Finset.mem_biUnion.1 (support_sum hb)
  obtain ⟨a, ha, core_arithmetic_prop_lem_2528⟩ := supp_exists_lem_6 ha'
  refine ⟨a, ha, ?_⟩
  rw [sum_eq_of_supp_lem_2 hb', sum_eq_lem_1924, sum_eq_lem_1924 1 I, core_arithmetic_prop_lem_2528]
  simp only [Fin.sum_univ_two, Pi.add_apply, Pi.one_apply, one_mul, primeDef_54]
  push_cast
  ring

private theorem witt_subspace_mem_of_supp_lem_2 {v : Fin 3} {e : ℕ} {g γ : ℝ} (h : P + P' ∈ submoduleDef_190 p K m v e g)
    (hP : ∀ a ∈ P.support, deg_ne_lem p 1 a = γ) (hP' : ∀ a ∈ P'.support, deg_ne_lem p 1 a ≠ γ) :
    P ∈ submoduleDef_190 p K m v e g := by
  refine witt_subspace_iff_lem_34.2 fun I => supp_iff_lem_2.2 fun b hb => ?_
  refine supp_iff_lem_2.1 (witt_subspace_iff_lem_34.1 h I) b ?_
  have h0 : (ev K _ (wittSubspaceDef_382 p K m v e) (D p K I P')).coeff b = 0 := by
    by_contra coeff_ne_zero_of_val_lem
    obtain ⟨a', ha', e'⟩ := supp_exists_lem (mem_support_iff.2 coeff_ne_zero_of_val_lem)
    obtain ⟨a, ha, e⟩ := supp_exists_lem hb
    exact hP' a' ha' (e'.trans (e.symm.trans (hP a ha)))
  rw [map_add, map_add, mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h0,
    add_zero]
  exact mem_support_iff.1 hb

theorem witt_subspace_exists_lem_40 (h : P ∈ TensorLiouvilleNs122 p K m r l T s) (h0 : P ≠ 0) :
    ∃ P₁ γ, P₁ ≠ 0 ∧ P₁ ∈ TensorLiouvilleNs122 p K m r l T s ∧ P₁ ∈ submoduleAbsDef_16 p _ K 1 γ := by
  classical
  obtain ⟨a₀, ha₀⟩ := ne_zero_iff.1 h0
  set P₁ := weightedHomogeneousComponent
    (fun v : ConvexMeasureNs106 (primeDef_54 2 (m + 1)) => (1 : Fin 2 → ℝ) v.1.1 * val_iff_lem_160 p v) (deg_ne_lem p 1 a₀) P
  have c1 : ∀ a, deg_ne_lem p 1 a = deg_ne_lem p 1 a₀ → P₁.coeff a = P.coeff a := fun a ha =>
    (coeff_weightedHomogeneousComponent _ _ _).trans (ite_eq_left ha)
  have c2 : ∀ a, deg_ne_lem p 1 a ≠ deg_ne_lem p 1 a₀ → P₁.coeff a = 0 := fun a ha =>
    (coeff_weightedHomogeneousComponent _ _ _).trans (ite_eq_right ha)
  have s1 : ∀ a ∈ P₁.support, deg_ne_lem p 1 a = deg_ne_lem p 1 a₀ ∧ a ∈ P.support := by
    intro a ha
    have coeff_ne_zero_of_val_lem := mem_support_iff.1 ha
    by_cases hd : deg_ne_lem p 1 a = deg_ne_lem p 1 a₀
    · exact ⟨hd, mem_support_iff.2 (c1 a hd ▸ coeff_ne_zero_of_val_lem)⟩
    · exact absurd (c2 a hd) coeff_ne_zero_of_val_lem
  have s2 : ∀ a ∈ (P - P₁).support, deg_ne_lem p 1 a ≠ deg_ne_lem p 1 a₀ := by
    intro a ha hd
    rw [mem_support_iff, MvPolynomial.coeff_sub, c1 a hd, sub_self] at ha
    exact ha rfl
  obtain ⟨hd, core_arithmetic_eq_lem_15176⟩ := witt_subspace_iff_lem_44.1 h
  have hsum : P₁ + (P - P₁) = P := by ring
  refine ⟨P₁, deg_ne_lem p 1 a₀, ne_zero_iff.2 ⟨a₀, by rwa [c1 a₀ rfl]⟩, witt_subspace_iff_lem_44.2 ⟨fun i =>
    supp_iff_lem_50.2 fun a ha => supp_iff_lem_50.1 (hd i) a (s1 a ha).2, fun v e h1 h2 =>
    witt_subspace_mem_of_supp_lem_2 (by rw [hsum]; exact core_arithmetic_eq_lem_15176 v e h1 h2) (fun a ha => (s1 a ha).1) s2⟩,
    supp_iff_lem_32.2 fun a ha => (s1 a ha).1⟩

theorem witt_subspace_mem_lem_602 (h : P ∈ IsSubmoduleAbsIffPred14 p K m r l T s δ) (h' : P' ∈ IsSubmoduleAbsIffPred14 p K m r l T' s δ') :
    P * P' ∈ IsSubmoduleAbsIffPred14 p K m r l (T + T') s (δ + δ') := by
  have hmem := Submodule.mul_mem_mul h h'
  rw [IsSubmoduleAbsIffPred14, IsSubmoduleAbsIffPred14, Submodule.span_mul_span] at hmem
  refine Submodule.span_mono ?_ hmem
  rintro _ ⟨_, ⟨P₁, h₁, A₁, hA₁, rfl⟩, _, ⟨P₂, h₂, A₂, hA₂, rfl⟩, rfl⟩
  exact ⟨P₁ * P₂, witt_subspace_mem_lem_480 h₁ h₂, A₁ * A₂, witt_subspace_mem_lem_190 hA₁ hA₂, by ring⟩

theorem submodule_abs_le_lem_26 (h : P ∈ IsSubmoduleAbsIffPred14 p K m r l T s δ) (k : ℕ) :
    P ^ k ∈ IsSubmoduleAbsIffPred14 p K m r l (k * T) s (k * δ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, zero_mul]
    exact Submodule.subset_span ⟨1, witt_subspace_mem_lem_268, 1, witt_subspace_mem_lem_580, (mul_one 1).symm⟩
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul, add_one_mul]
    exact witt_subspace_mem_lem_602 ih h

theorem witt_subspace_le_lem_1190 (h : TensorLiouvilleNs122 p K m r l T s ≤ TensorLiouvilleNs122 p K m r l T' s') (hδ : δ ≤ δ') :
    IsSubmoduleAbsIffPred14 p K m r l T s δ ≤ IsSubmoduleAbsIffPred14 p K m r l T' s' δ' := by
  refine Submodule.span_mono ?_
  rintro _ ⟨P₁, h₁, A, hA, rfl⟩
  exact ⟨P₁, h h₁, A, witt_subspace_mem_lem_394 hA hδ, rfl⟩

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
