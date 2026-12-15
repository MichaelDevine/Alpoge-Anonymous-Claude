module
public import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLt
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

def IsSubmoduleAbsLePred14 (s : ℝ) : Submodule K (CoreArithmeticNs16 K (primeDef_54 3 (m + 1))) := restrictSupport K {a | s ≤ (a (submoduleDef_8 m) : ℝ) / (p : ℝ) ^ m}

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
  simp [submoduleDef_190, Submodule.mem_iInf]

theorem witt_subspace_iff_lem_44 : P ∈ TensorLiouvilleNs122 p K m r l T s ↔ (∀ i : Fin 2, P ∈ IsSubmoduleAbsLePred p _ K (wittSubspaceDef_564 {i}) (T * (l + s))) ∧
    ∀ (v : Fin 3) (e : ℕ), 1 ≤ e → e ≤ r → P ∈ submoduleDef_190 p K m v e (T * ((e - 1) * l - s * e)) := by
  simp [TensorLiouvilleNs122, Submodule.mem_iInf]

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
private theorem witt_subspace_mem_lem_6 {Q R : CoreArithmeticNs16 K (primeDef_54 3 (m + 1))} (h : Q ∈ IsSubmoduleAbsLePred14 p K m s) (h' : R ∈ IsSubmoduleAbsLePred14 p K m s') :
    Q * R ∈ IsSubmoduleAbsLePred14 p K m (s + s') := by
  refine supp_iff_lem_2.2 fun a ha => ?_
  obtain ⟨b, hb, c, hc, rfl⟩ := supp_exists_lem_20 ha
  rw [Finsupp.add_apply, Nat.cast_add, add_div]
  exact add_le_add (supp_iff_lem_2.1 h b hb) (supp_iff_lem_2.1 h' c hc)

private theorem witt_subspace_mem_lem_394 {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ} {Q : CoreArithmeticNs16 K dep}
    (h : Q ∈ IsSubmoduleAbsLePred p dep K ω γ) (hγ : γ ≤ γ') : Q ∈ IsSubmoduleAbsLePred p dep K ω γ' :=
  supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 h a ha).trans hγ

private theorem witt_subspace_mem_lem_580 {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} : (1 : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K ω 0 := by
  simpa using abs_mem_lem_232 (p := p) (ω := ω) (γ := 0) (Q := (0 : CoreArithmeticNs16 K dep)) (zero_mem _) 0

private theorem witt_subspace_le_lem_214 {ι : Type} {dep : ι → ℕ} (a : CombinatoricsGraphNs4 dep) : 0 ≤ deg_ne_lem p 1 a :=
  witt_subspace_le_lem_98 (fun _ => zero_le_one) a

private theorem witt_subspace_mem_lem_486 {v : Fin 3} {e : ℕ} {g g' : ℝ} (h : P ∈ submoduleDef_190 p K m v e g) (hg : g' ≤ g) :
    P ∈ submoduleDef_190 p K m v e g' :=
  witt_subspace_iff_lem_34.2 fun I => witt_subspace_mem_lem_60 (witt_subspace_iff_lem_34.1 h I) (by linarith)

private theorem witt_subspace_le_lem_654 (v : Fin 3) (e : ℕ) (P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) : P ∈ submoduleDef_190 p K m v e 0 := by
  refine witt_subspace_iff_lem_34.2 fun I => prime_mem_lem_12 _ ?_
  have : 0 ≤ ((e : ℝ) + m + 1) * deg_ne_lem p 1 I := mul_nonneg (by positivity) (witt_subspace_le_lem_214 I)
  linarith

theorem witt_subspace_mem_lem_214 {v : Fin 3} {e : ℕ} {g g' : ℝ} (h : P ∈ submoduleDef_190 p K m v e g) (h' : P' ∈ submoduleDef_190 p K m v e g') :
    P * P' ∈ submoduleDef_190 p K m v e (g + g') := by
  refine witt_subspace_iff_lem_34.2 fun I => ?_
  rw [sum_mem_lem_210, map_sum]
  refine Submodule.sum_mem _ fun q hq => ?_
  have hI : deg_ne_lem p 1 I = deg_ne_lem p 1 q.1 + deg_ne_lem p 1 q.2 := by
    rw [← witt_subspace_le_lem_1044, Finset.HasAntidiagonal.mem_antidiagonal.1 hq]
  rw [map_mul]
  refine witt_subspace_mem_lem_60 (witt_subspace_mem_lem_6 (witt_subspace_iff_lem_34.1 h q.1) (witt_subspace_iff_lem_34.1 h' q.2)) (le_of_eq ?_)
  rw [hI]; ring

theorem witt_subspace_mem_lem_396 {v : Fin 3} {e : ℕ} {g : ℝ} (h : P ∈ submoduleDef_190 p K m v e g) (I : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) :
    D p K I P ∈ submoduleDef_190 p K m v e (g - (e + m + 1) * deg_ne_lem p 1 I) := by
  refine witt_subspace_iff_lem_34.2 fun J => ?_
  rw [← Module.End.mul_apply, sum_mem_lem_2046, LinearMap.sum_apply, map_sum]
  refine Submodule.sum_mem _ fun L hL => ?_
  rw [LinearMap.smul_apply, map_smul]
  refine Submodule.smul_mem _ _ (witt_subspace_mem_lem_60 (witt_subspace_iff_lem_34.1 h L) (le_of_eq ?_))
  have h_step_hyp_57022 : absDef_436 p L = absDef_436 p J + absDef_436 p I := by simpa using hL
  have IsPolyCoeffNatDegLePred6 : deg_ne_lem p 1 L = deg_ne_lem p 1 J + deg_ne_lem p 1 I := by
    simp only [sum_eq_lem_1924, h_step_hyp_57022, Pi.add_apply, Nat.cast_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [IsPolyCoeffNatDegLePred6]; ring

theorem witt_subspace_mem_lem_268 : (1 : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) ∈ TensorLiouvilleNs122 p K m r l 0 s := by
  refine witt_subspace_iff_lem_44.2 ⟨fun i => ?_, fun v e _ _ => ?_⟩
  · rw [zero_mul]; exact witt_subspace_mem_lem_580
  · rw [zero_mul]; exact witt_subspace_le_lem_654 v e 1

theorem witt_subspace_mem_lem_480 (h : P ∈ TensorLiouvilleNs122 p K m r l T s) (h' : P' ∈ TensorLiouvilleNs122 p K m r l T' s) : P * P' ∈ TensorLiouvilleNs122 p K m r l (T + T') s := by
  obtain ⟨hd, core_arithmetic_eq_lem_15176⟩ := witt_subspace_iff_lem_44.1 h
  obtain ⟨hd', hv'⟩ := witt_subspace_iff_lem_44.1 h'
  refine witt_subspace_iff_lem_44.2 ⟨fun i => ?_, fun v e he matrix_linear_eq_lem_4016 => ?_⟩
  · rw [add_mul]; exact witt_subspace_mem_lem_190 (hd i) (hd' i)
  · rw [add_mul]; exact witt_subspace_mem_lem_214 (core_arithmetic_eq_lem_15176 v e he matrix_linear_eq_lem_4016) (hv' v e he matrix_linear_eq_lem_4016)

theorem witt_subspace_mem_lem_202 (h : P ∈ TensorLiouvilleNs122 p K m r l T s) {I : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))} (hI : 2 * (m + 1) * deg_ne_lem p 1 I ≤ T) :
    D p K I P ∈ TensorLiouvilleNs122 p K m r l T (s + 1) := by
  obtain ⟨hd, core_arithmetic_eq_lem_15176⟩ := witt_subspace_iff_lem_44.1 h
  have hI0 : 0 ≤ deg_ne_lem p 1 I := witt_subspace_le_lem_214 I
  have hT : 0 ≤ T := le_trans (by positivity) hI
  refine witt_subspace_iff_lem_44.2 ⟨fun i => witt_subspace_mem_lem_394 (witt_subspace_mem_lem_516 I (hd i)) ?_, fun v e he matrix_linear_eq_lem_4016 => witt_subspace_mem_lem_486 (witt_subspace_mem_lem_396 (core_arithmetic_eq_lem_15176 v e he matrix_linear_eq_lem_4016) I) ?_⟩
  · have : 0 ≤ deg_ne_lem p (wittSubspaceDef_564 {i}) I := witt_subspace_le_lem_98 (fun l => by unfold wittSubspaceDef_564; split_ifs <;> norm_num) I
    linarith
  · have matrix_linear_eq_zero_lem_1192 : (1 : ℝ) ≤ e := by exact_mod_cast he
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : (e : ℝ) + m + 1 ≤ 2     * (m + 1) * e := by nlinarith
    have h2 : ((e : ℝ) + m + 1) *     deg_ne_lem p 1 I ≤ 2 * (m + 1) * e * deg_ne_lem p 1 I := mul_le_mul_of_nonneg_right h1 hI0
    have h3 : 2 * (m + 1) * deg_ne_lem p 1 I * e ≤ T * e := mul_le_mul_of_nonneg_right hI (by linarith)
    linarith

theorem witt_subspace_le_lem_122 (hl : 0 ≤ l) (hs : 0 ≤ s) (h0 : 0 ≤ T') (hT : T' ≤ T) (hd : (T - T') * l ≤ T) :
    TensorLiouvilleNs122 p K m r l T' s ≤ TensorLiouvilleNs122 p K m r l T (s + 1) := by
  intro P h
  obtain ⟨IsPolyCoeffNatDegLePred6, core_arithmetic_eq_lem_15176⟩ := witt_subspace_iff_lem_44.1 h
  refine witt_subspace_iff_lem_44.2 ⟨fun i => witt_subspace_mem_lem_394 (IsPolyCoeffNatDegLePred6 i) ?_, fun v e he matrix_linear_eq_lem_4016 => witt_subspace_mem_lem_486 (core_arithmetic_eq_lem_15176 v e he matrix_linear_eq_lem_4016) ?_⟩
  · have : T' * (l + s) ≤ T * (l + s) := mul_le_mul_of_nonneg_right hT (by linarith)
    linarith
  · have matrix_linear_eq_zero_lem_1192 : (1 : ℝ) ≤ e := by exact_mod_cast he
    have h1 : (T - T') * l * (e -     1) ≤ T * (e - 1) := mul_le_mul_of_nonneg_right hd (by linarith)
    have h2 : 0 ≤ (T - T') * s * e    := mul_nonneg (mul_nonneg (by linarith) hs) (by linarith)
    linarith

theorem witt_subspace_le_lem_594 : TensorLiouvilleNs122 p K m r l T s ≤ IsSubmoduleAbsLePred p _ K 1 (2 * (T * (l + s))) := by
  intro P h
  obtain ⟨hd, -⟩ := witt_subspace_iff_lem_44.1 h
  refine supp_iff_lem_50.2 fun a ha => ?_
  have hsum : deg_ne_lem p 1 a = deg_ne_lem p (wittSubspaceDef_564 {0}) a + deg_ne_lem p (wittSubspaceDef_564 {1}) a := by
    simp [sum_eq_lem_1924, wittSubspaceDef_564, Fin.sum_univ_two]
  have h0 := supp_iff_lem_50.1 (hd 0) a ha
  have h1 := supp_iff_lem_50.1 (hd 1) a ha
  linarith

variable (p m) in
private def primeDef_130 (v : ConvexMeasureNs106 (primeDef_54 3 (m + 1))) : ℤ := if v.1.1 = 1 then 0 else (p : ℤ) ^ v.1.2

omit [Fact p.Prime] in
private theorem witt_subspace_eq_lem_2724 (σ : ℤ) (t : Fin 3) :
    WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 K fun v => σ * primeDef_130 p m v) (if t = 1 then 0 else σ) m (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K t) := by
  intro j hj
  have hj' : j < primeDef_54 3 (m + 1) t := Nat.lt_succ_of_le hj
  let w : ConvexMeasureNs106 (primeDef_54 3 (m + 1)) := ⟨(t, j), hj'⟩
  have hc : (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K t).coeff j = X w := by
    rw [threeSiteGhzOrWittVar, WittVector.coeff_mk, dite_eq_left hj']
  have hw : (if t = 1 then 0 else σ) * (p : ℤ) ^ j = σ * primeDef_130 p m w := by
    by_cases ht : t = 1 <;> simp [primeDef_130, w, ht]
  rw [hc, hw]
  exact WittJetPolynomials.polynomial_rings_mem_lem_580 (R := K) (fun v => σ * primeDef_130 p m v) w

private theorem witt_subspace_eq_lem_1094 (σ : ℤ) (v : Fin 3) (e : ℕ) (i : Fin 2) :
    WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 K fun v => σ * primeDef_130 p m v) σ m (wittSubspaceDef_382 p K m v e i) := by
  have h0 := witt_subspace_eq_lem_2724 (p := p) (K := K) (m := m) σ 0
  have h1 := witt_subspace_eq_lem_2724 (p := p) (K := K) (m := m) σ 1
  have h2 := witt_subspace_eq_lem_2724 (p := p) (K := K) (m := m) σ 2
  rw [ite_eq_right (by decide)] at h0 h2
  rw [ite_eq_left rfl] at h1
  have hl := ((h1.pow e).mul h2).core_arithmetic_eq_lem_216 (δ := σ) (by ring)
  have hsub := hl.add h0.mvpoly_poly_eq_lem_14
  rw [← sub_eq_add_neg] at hsub
  fin_cases v <;> fin_cases i
  exacts [hl, h0, h0, hl, hsub, h0]

private theorem sum_eq_of_supp_lem_2 {v : Fin 3} {e : ℕ} {a : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))} {c : K}
    {b : CombinatoricsGraphNs4 (primeDef_54 3 (m + 1))} (hb : b ∈ (ev K _ (wittSubspaceDef_382 p K m v e) (monomial a c)).support) :
    Finsupp.weight (primeDef_130 p m) b = ∑ i, (absDef_436 p a i : ℤ) := by
  have key : ∀ σ : ℤ, σ * Finsupp.weight (primeDef_130 p m) b ≤ σ * ∑ i, (absDef_436 p a i : ℤ) := by
    intro σ
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ev K _ (wittSubspaceDef_382 p K m v e) (monomial a c) ∈
        (WittJetPolynomials.mvpolyPolyDef_300 K fun v => σ * primeDef_130 p m v).F (σ * ∑ i, (absDef_436 p a i : ℤ)) := by
      refine witt_subspace_mem_of_mono_supp_lem (K := K) (dep := primeDef_54 2 (m + 1)) (WittJetPolynomials.mvpolyPolyDef_300 K fun v => σ * primeDef_130 p m v) (WittJetPolynomials.mono_mem_lem_14 _)
        (fun c => ?_) (z := wittSubspaceDef_382 p K m v e) (g := fun _ => σ) (fun i j hj => ?_) fun a' ha' => ?_
      · rw [algebraMap_eq]; exact WittJetPolynomials.polynomial_rings_mem_lem_514 _ c
      · exact witt_subspace_eq_lem_1094 σ v e i j (Nat.le_of_lt_succ hj)
      · rw [Finset.mem_singleton.1 (support_monomial_subset ha'), Finset.mul_sum]
    have hle := WittJetPolynomials.supp_iff_of_mvpoly_poly_lem_8.1 matrix_linear_eq_of_mvpoly_poly_lem_12 b hb
    have hσ : Finsupp.weight (fun v => σ * primeDef_130 p m v) b = σ * Finsupp.weight (primeDef_130 p m) b := by
      simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_smul_comm]
    rwa [hσ] at hle
  have h1 := key 1
  have h2 := key (-1)
  linarith

private theorem supp_exists_lem {v : Fin 3} {e : ℕ} {I : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))} {b : CombinatoricsGraphNs4 (primeDef_54 3 (m + 1))}
    (hb : b ∈ (ev K _ (wittSubspaceDef_382 p K m v e) (D p K I P)).support) :
    ∃ a ∈ P.support, deg_ne_lem p 1 a = (Finsupp.weight (primeDef_130 p m) b : ℤ) * ((p : ℝ) / (p : ℝ) ^ (m + 1)) + deg_ne_lem p 1 I := by
  classical
  rw [(D p K I P).as_sum, map_sum] at hb
  obtain ⟨a', ha', hb'⟩ := Finset.mem_biUnion.1 (support_sum hb)
  obtain ⟨a, ha, h_step_hyp_57022⟩ := supp_exists_lem_6 ha'
  refine ⟨a, ha, ?_⟩
  rw [sum_eq_of_supp_lem_2 hb']
  simp only [sum_eq_lem_1924, h_step_hyp_57022, Pi.add_apply, Pi.one_apply, Fin.sum_univ_two]
  push_cast
  ring

private theorem witt_subspace_mem_of_supp_lem_2 {v : Fin 3} {e : ℕ} {g γ : ℝ} (h : P + P' ∈ submoduleDef_190 p K m v e g)
    (hP : ∀ a ∈ P.support, deg_ne_lem p 1 a = γ) (hP' : ∀ a ∈ P'.support, deg_ne_lem p 1 a ≠ γ) : P ∈ submoduleDef_190 p K m v e g := by
  refine witt_subspace_iff_lem_34.2 fun I => supp_iff_lem_2.2 fun b hb => supp_iff_lem_2.1 (witt_subspace_iff_lem_34.1 h I) b ?_
  have hb' : b ∉ (ev K _ (wittSubspaceDef_382 p K m v e) (D p K I P')).support := fun hb' => by
    obtain ⟨a, ha, hd⟩ := supp_exists_lem hb
    obtain ⟨a', ha', hd'⟩ := supp_exists_lem hb'
    exact hP' a' ha' (by rw [hd', ← hd, hP a ha])
  rw [map_add, map_add, mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    notMem_support_iff.1 hb', add_zero]
  exact mem_support_iff.1 hb

theorem witt_subspace_exists_lem_40 (h : P ∈ TensorLiouvilleNs122 p K m r l T s) (h0 : P ≠ 0) :
    ∃ P₁ γ, P₁ ≠ 0 ∧ P₁ ∈ TensorLiouvilleNs122 p K m r l T s ∧ P₁ ∈ submoduleAbsDef_16 p _ K 1 γ := by
  classical
  obtain ⟨hd, core_arithmetic_eq_lem_15176⟩ := witt_subspace_iff_lem_44.1 h
  obtain ⟨a₀, ha₀⟩ := support_nonempty.2 h0
  set P₁ := weightedHomogeneousComponent (fun v => (1 : Fin 2 → ℝ) v.1.1 * val_iff_lem_160 p v) (deg_ne_lem p 1 a₀) P
  have hc : ∀ a, P₁.coeff a = if deg_ne_lem p 1 a = deg_ne_lem p 1 a₀ then P.coeff a else 0 := fun a =>
    coeff_weightedHomogeneousComponent _ _ _
  have hsupp : ∀ a ∈ P₁.support, deg_ne_lem p 1 a = deg_ne_lem p 1 a₀ ∧ a ∈ P.support := fun a ha => by
    rw [mem_support_iff, hc] at ha
    simpa using ha
  have h_prod_mem_hyp_4 : ∀ a ∈ (P - P₁).support, deg_ne_lem p 1 a ≠ deg_ne_lem p 1 a₀ := fun a ha IsPolyCoeffNatDegLePred6 => by
    rw [mem_support_iff, coeff_sub, hc, ite_eq_left IsPolyCoeffNatDegLePred6, sub_self] at ha
    exact ha rfl
  refine ⟨P₁, deg_ne_lem p 1 a₀, fun hz => ?_, witt_subspace_iff_lem_44.2 ⟨fun i => ?_, fun v e he matrix_linear_eq_lem_4016 => ?_⟩,
    supp_iff_lem_32.2 fun a ha => (hsupp a ha).1⟩
  · have := hc a₀
    rw [hz, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    exact mem_support_iff.1 ha₀ this.symm
  · exact supp_iff_lem_50.2 fun a ha => supp_iff_lem_50.1 (hd i) a (hsupp a ha).2
  · refine witt_subspace_mem_of_supp_lem_2 (P' := P - P₁) ?_ (fun a ha => (hsupp a ha).1) h_prod_mem_hyp_4
    rw [add_sub_cancel]
    exact core_arithmetic_eq_lem_15176 v e he matrix_linear_eq_lem_4016

theorem witt_subspace_mem_lem_602 (h : P ∈ IsSubmoduleAbsIffPred14 p K m r l T s δ) (h' : P' ∈ IsSubmoduleAbsIffPred14 p K m r l T' s δ') :
    P * P' ∈ IsSubmoduleAbsIffPred14 p K m r l (T + T') s (δ + δ') := by
  have hmul : IsSubmoduleAbsIffPred14 p K m r l T s δ * IsSubmoduleAbsIffPred14 p K m r l T' s δ' ≤ IsSubmoduleAbsIffPred14 p K m r l (T + T') s (δ + δ') := by
    rw [IsSubmoduleAbsIffPred14, IsSubmoduleAbsIffPred14, Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨Q, hQ, A, hA, rfl⟩, _, ⟨Q', hQ', A', hA', rfl⟩, rfl⟩
    exact ⟨Q * Q', witt_subspace_mem_lem_480 hQ hQ', A * A', witt_subspace_mem_lem_190 hA hA', by ring⟩
  exact hmul (Submodule.mul_mem_mul h h')

theorem submodule_abs_le_lem_26 (h : P ∈ IsSubmoduleAbsIffPred14 p K m r l T s δ) (k : ℕ) : P ^ k ∈ IsSubmoduleAbsIffPred14 p K m r l (k * T) s (k * δ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, zero_mul]
    exact Submodule.subset_span ⟨1, witt_subspace_mem_lem_268, 1, witt_subspace_mem_lem_580, (mul_one 1).symm⟩
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, add_mul, one_mul, one_mul]
    exact witt_subspace_mem_lem_602 ih h

theorem witt_subspace_le_lem_1190 (h : TensorLiouvilleNs122 p K m r l T s ≤ TensorLiouvilleNs122 p K m r l T' s') (hδ : δ ≤ δ') :
    IsSubmoduleAbsIffPred14 p K m r l T s δ ≤ IsSubmoduleAbsIffPred14 p K m r l T' s' δ' := by
  refine Submodule.span_mono ?_
  rintro _ ⟨Q, hQ, A, hA, rfl⟩
  exact ⟨Q, h hQ, A, witt_subspace_mem_lem_394 hA hδ, rfl⟩

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
