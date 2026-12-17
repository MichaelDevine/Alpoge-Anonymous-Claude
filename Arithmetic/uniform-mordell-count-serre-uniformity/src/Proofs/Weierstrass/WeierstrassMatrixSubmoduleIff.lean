module
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule45
public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.Topology.Algebra.Module.Cardinality

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6114.AuxNs3062
open PeriodPair Filter Topology

variable {Λ : PeriodPair} {p : ℕ}

theorem complex_iff_lem_14 (hp : p ≠ 0) (x y : ℤ) :
    ((x : ℂ) * Λ.ω₁ + y * Λ.ω₂) / p ∈ Λ.lattice ↔ (x : ZMod p) = 0 ∧ (y : ZMod p) = 0 := by
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  have key : ∀ z : ℤ, ((z : ℚ) / p).den = 1 ↔ (z : ZMod p) = 0 := by
    intro z
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Rat.den_eq_one_iff]
    constructor
    · intro h
      refine ⟨((z : ℚ) / p).num, ?_⟩
      have h2 : (z : ℚ) = p * ((z : ℚ) / p).num := by rw [h]; field_simp
      exact_mod_cast h2
    · rintro ⟨k, rfl⟩
      have : ((((p : ℤ) * k : ℤ) : ℚ) / p) = (k : ℚ) := by push_cast; field_simp
      rw [this, Rat.num_intCast]
  have e : ((x : ℂ) * Λ.ω₁ + y * Λ.ω₂) / p = (((x : ℚ) / p : ℚ) : ℂ) * Λ.ω₁ + (((y : ℚ) / p : ℚ) : ℂ) * Λ.ω₂ := by
    push_cast; ring
  rw [e, mul_ω₁_add_mul_ω₂_mem_lattice, key, key]

theorem complex_eq_of_zmod_lem (a : Fin 2 → ZMod p) :
    aux_sym_728 Λ a = ((((a 0).val : ℤ) : ℂ) * Λ.ω₁ + (((a 1).val : ℤ) : ℂ) * Λ.ω₂) / p := by
  simp [aux_sym_728]

theorem complex_mem_of_zmod_lem_2 (hp : p ≠ 0) (a : Fin 2 → ZMod p) :
    (p : ℂ) * aux_sym_728 Λ a ∈ Λ.lattice := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  rw [aux_sym_728, mul_div_cancel₀ _ hp']
  have h := add_mem (Submodule.smul_mem Λ.lattice ((a 0).val : ℤ) Λ.ω₁_mem_lattice)
    (Submodule.smul_mem Λ.lattice ((a 1).val : ℤ) Λ.ω₂_mem_lattice)
  simpa [zsmul_eq_mul] using h

theorem eq_of_zmod_lem_301 [NeZero p] {a b : Fin 2 → ZMod p}
    (h : aux_sym_728 Λ a - aux_sym_728 Λ b ∈ Λ.lattice) : a = b := by
  have e : aux_sym_728 Λ a - aux_sym_728 Λ b = ((((a 0).val - (b 0).val : ℤ) : ℂ) * Λ.ω₁ +
      (((a 1).val - (b 1).val : ℤ) : ℂ) * Λ.ω₂) / p := by
    rw [complex_eq_of_zmod_lem, complex_eq_of_zmod_lem]; push_cast; ring
  rw [e, complex_iff_lem_14 (NeZero.ne p)] at h
  obtain ⟨h0, h1⟩ := h
  push_cast [ZMod.natCast_val, ZMod.cast_id', id] at h0 h1
  funext i
  fin_cases i
  · exact sub_eq_zero.1 h0
  · exact sub_eq_zero.1 h1

theorem mem_of_zmod_lem_9 [NeZero p] (a b : Fin 2 → ZMod p) :
    aux_sym_728 Λ a + aux_sym_728 Λ b - aux_sym_728 Λ (a + b) ∈ Λ.lattice := by
  have e : aux_sym_728 Λ a + aux_sym_728 Λ b - aux_sym_728 Λ (a + b) =
      ((((a 0).val + (b 0).val - (a 0 + b 0).val : ℤ) : ℂ) * Λ.ω₁ +
      (((a 1).val + (b 1).val - (a 1 + b 1).val : ℤ) : ℂ) * Λ.ω₂) / p := by
    simp only [complex_eq_of_zmod_lem, Pi.add_apply]; push_cast; ring
  rw [e, complex_iff_lem_14 (NeZero.ne p)]
  push_cast [ZMod.natCast_val, ZMod.cast_id', id]
  constructor <;> ring

theorem of_zmod_lem_241 (hodd : p % 2 = 1) (g : Fin 2 → ZMod p) (i : Fin 2) :
    ![Λ.ω₁ / 2, Λ.ω₂ / 2] i + aux_sym_728 Λ g ∉ Λ.lattice := by
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have odd : ∀ n : ℕ, ((1 / 2 + (n : ℚ) / p : ℚ)).den ≠ 1 := by
    intro n h
    rw [Rat.den_eq_one_iff] at h
    have h2 : ((((1 / 2 + (n : ℚ) / p : ℚ)).num : ℚ)) * (2 * p) = p + 2 * n := by
      rw [h]; field_simp
    have h3 : 2 * ((((1 / 2 + (n : ℚ) / p : ℚ)).num) * p) = (p : ℤ) + 2 * n := by
      have : ((((1 / 2 + (n : ℚ) / p : ℚ)).num * (2 * p) : ℤ) : ℚ) = ((p + 2 * n : ℤ) : ℚ) := by
        push_cast; exact h2
      have := Int.cast_injective this
      linarith
    generalize (((1 / 2 + (n : ℚ) / p : ℚ)).num) * p = m at h3
    omega
  fin_cases i
  · have e : ![Λ.ω₁ / 2, Λ.ω₂ / 2] 0 + aux_sym_728 Λ g = ((1 / 2 + ((g 0).val : ℚ) / p : ℚ) : ℂ) * Λ.ω₁ +
        ((((g 1).val : ℚ) / p : ℚ) : ℂ) * Λ.ω₂ := by
      simp [aux_sym_728]; ring
    simp only [Fin.zero_eta] at e ⊢
    rw [e, mul_ω₁_add_mul_ω₂_mem_lattice]
    exact fun h => odd _ h.1
  · have e : ![Λ.ω₁ / 2, Λ.ω₂ / 2] 1 + aux_sym_728 Λ g = ((((g 0).val : ℚ) / p : ℚ) : ℂ) * Λ.ω₁ +
        ((1 / 2 + ((g 1).val : ℚ) / p : ℚ) : ℂ) * Λ.ω₂ := by
      simp [aux_sym_728]; ring
    simp only [Fin.mk_one] at e ⊢
    rw [e, mul_ω₁_add_mul_ω₂_mem_lattice]
    exact fun h => odd _ h.2

theorem eq_of_complex_continuous_lem_11 {u v : ℂ → ℂ} (hu : Continuous u) (aux_sym_6589 : Continuous v) (t : ℂ)
    (h : ∀ w, w + t ∉ Λ.lattice → u w = v w) : u = v := by
  have : Countable Λ.lattice := Countable.of_equiv _ Λ.latticeEquivProd.toEquiv.symm
  have hc : ((· + t) ⁻¹' (Λ.lattice : Set ℂ)).Countable :=
    (Set.countable_coe_iff.mp this).preimage (add_left_injective t)
  exact Continuous.ext_on (hc.dense_compl ℝ) hu aux_sym_6589 fun w hw => h w hw

def weierstrassComplexDef_21 (Λ : PeriodPair) (θ : ℂ → ℂ) (p : ℕ) (t w : ℂ) : ℂ :=
  Λ.weierstrassP (w + t) * θ (p * w) ^ 2

def term (Λ : PeriodPair) (θ : ℂ → ℂ) (p : ℕ) (t : ℂ) : ℂ → ℂ :=
  toMeromorphicNFOn (weierstrassComplexDef_21 Λ θ p t) Set.univ

variable {η : ℂ →ₗ[ℝ] ℂ} {θ : ℂ → ℂ}

theorem complex_analytic_lem_141 (hθ : AuxNs431 Λ η θ) (x : ℂ) : AnalyticAt ℂ (fun w => θ (p * w)) x :=
  (hθ.differentiable.analyticAt _).comp (analyticAt_const.mul analyticAt_id)

theorem of_complex_lem_833 (hθ : AuxNs431 Λ η θ) (t : ℂ) : MeromorphicOn (weierstrassComplexDef_21 Λ θ p t) Set.univ := by
  intro x _
  have h1 : MeromorphicAt (fun w => Λ.weierstrassP (w + t)) x :=
    (meromorphicAt_comp_add_const_iff_meromorphicAt (c := t)).2 (Λ.meromorphic_weierstrassP (x + t))
  exact h1.mul ((complex_analytic_lem_141 hθ x).pow 2).meromorphicAt

theorem complex_analytic_lem_94 {t x : ℂ} (hθ : AuxNs431 Λ η θ) (h : x + t ∉ Λ.lattice) :
    AnalyticAt ℂ (weierstrassComplexDef_21 Λ θ p t) x := by
  have h1 : AnalyticAt ℂ (fun w => Λ.weierstrassP (w + t)) x :=
    (Λ.analyticOnNhd_weierstrassP (x + t) h).comp (f := fun w => w + t) (analyticAt_id.add analyticAt_const)
  exact h1.mul ((complex_analytic_lem_141 hθ x).pow 2)

theorem eq_zero_of_complex_lem_96 {t x : ℂ} (hθ : AuxNs431 Λ η θ) (hp : p ≠ 0) (ht : (p : ℂ) * t ∈ Λ.lattice)
    (h : x + t ∈ Λ.lattice) : meromorphicOrderAt (weierstrassComplexDef_21 Λ θ p t) x = 0 := by
  have hpx : (p : ℂ) * x ∈ Λ.lattice := by
    have := sub_mem (Submodule.smul_mem Λ.lattice (p : ℤ) h) ht
    simpa [zsmul_eq_mul, mul_add] using this
  have h1 : meromorphicOrderAt (fun w => Λ.weierstrassP (w + t)) x = -2 :=
    (meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt (f := Λ.weierstrassP) (c := t)).trans
      (Λ.order_weierstrassP _ h)
  have hA := complex_analytic_lem_141 (p := p) hθ x
  have hd : deriv (fun w => θ (p * w)) x ≠ 0 := by
    rw [deriv_comp_mul_left]
    exact smul_ne_zero (by exact_mod_cast hp) (hθ.simple _ hpx)
  have h2 : analyticOrderAt (fun w => θ (p * w)) x = 1 :=
    hA.analyticOrderAt_eq_one_of_zero_deriv_ne_zero ((hθ.zero_iff _).2 hpx) hd
  have h_step_22576 : MeromorphicAt (fun w => Λ.weierstrassP (w + t)) x :=
    (meromorphicAt_comp_add_const_iff_meromorphicAt (c := t)).2 (Λ.meromorphic_weierstrassP (x + t))
  rw [show weierstrassComplexDef_21 Λ θ p t =
    (fun w => Λ.weierstrassP (w + t)) * (fun w => θ (p * w)) ^ 2 from rfl,
    meromorphicOrderAt_mul h_step_22576 (hA.meromorphicAt.pow 2), meromorphicOrderAt_pow hA.meromorphicAt,
    hA.meromorphicOrderAt_eq, h2, h1]
  rfl

theorem le_of_complex_lem_60 {t : ℂ} (hθ : AuxNs431 Λ η θ) (hp : p ≠ 0) (ht : (p : ℂ) * t ∈ Λ.lattice)
    (x : ℂ) : 0 ≤ meromorphicOrderAt (weierstrassComplexDef_21 Λ θ p t) x := by
  by_cases h : x + t ∈ Λ.lattice
  · rw [eq_zero_of_complex_lem_96 hθ hp ht h]
  · rw [(complex_analytic_lem_94 hθ h).meromorphicOrderAt_eq]
    cases analyticOrderAt (weierstrassComplexDef_21 Λ θ p t) x <;> simp

theorem complex_analytic_lem_35 {t : ℂ} (hθ : AuxNs431 Λ η θ) (hp : p ≠ 0) (ht : (p : ℂ) * t ∈ Λ.lattice)
    (x : ℂ) : AnalyticAt ℂ (term Λ θ p t) x := by
  have N := meromorphicNFOn_toMeromorphicNFOn (weierstrassComplexDef_21 Λ θ p t) Set.univ (Set.mem_univ x)
  refine N.meromorphicOrderAt_nonneg_iff_analyticAt.1 ?_
  rw [meromorphicOrderAt_toMeromorphicNFOn (of_complex_lem_833 hθ t) (Set.mem_univ x)]
  exact le_of_complex_lem_60 hθ hp ht x

theorem complex_deriv_lem_61 {t : ℂ} (hθ : AuxNs431 Λ η θ) (hp : p ≠ 0) (ht : (p : ℂ) * t ∈ Λ.lattice) :
    Differentiable ℂ (term Λ θ p t) := fun x => (complex_analytic_lem_35 hθ hp ht x).differentiableAt

theorem aux_lem_17448 {t x : ℂ} (hθ : AuxNs431 Λ η θ) (h : x + t ∉ Λ.lattice) :
    term Λ θ p t x = Λ.weierstrassP (x + t) * θ (p * x) ^ 2 := by
  change toMeromorphicNFOn (weierstrassComplexDef_21 Λ θ p t) Set.univ x = _
  rw [toMeromorphicNFOn_eq_toMeromorphicNFAt (of_complex_lem_833 hθ t) (Set.mem_univ x),
    toMeromorphicNFAt_eq_self.2 (complex_analytic_lem_94 hθ h).meromorphicNFAt]
  rfl

theorem ne_zero_of_complex_lem_88 {t x : ℂ} (hθ : AuxNs431 Λ η θ) (hp : p ≠ 0) (ht : (p : ℂ) * t ∈ Λ.lattice)
    (h : x + t ∈ Λ.lattice) : term Λ θ p t x ≠ 0 := by
  have N := meromorphicNFOn_toMeromorphicNFOn (weierstrassComplexDef_21 Λ θ p t) Set.univ (Set.mem_univ x)
  refine N.meromorphicOrderAt_eq_zero_iff.1 ?_
  rw [meromorphicOrderAt_toMeromorphicNFOn (of_complex_lem_833 hθ t) (Set.mem_univ x)]
  exact eq_zero_of_complex_lem_96 hθ hp ht h

theorem eq_zero_of_complex_lem_101 {t x : ℂ} (hθ : AuxNs431 Λ η θ) (hx : (p : ℂ) * x ∈ Λ.lattice)
    (h : x + t ∉ Λ.lattice) : term Λ θ p t x = 0 := by
  rw [aux_lem_17448 hθ h, (hθ.zero_iff _).2 hx]
  ring

theorem aux_lem_29864 {t t' δ : ℂ} (hθ : AuxNs431 Λ η θ) (hp : p ≠ 0) (ht : (p : ℂ) * t ∈ Λ.lattice)
    (ht' : (p : ℂ) * t' ∈ Λ.lattice) (hδ : (p : ℂ) * δ ∈ Λ.lattice) (h_step_36891 : t + δ - t' ∈ Λ.lattice)
    (w : ℂ) : term Λ θ p t (w + δ) =
      Complex.exp (η (p * δ) * (2 * (p * w) + p * δ)) * term Λ θ p t' w := by
  have hc := (complex_deriv_lem_61 hθ hp ht).continuous
  have hc' := (complex_deriv_lem_61 hθ hp ht').continuous
  refine congrFun (eq_of_complex_continuous_lem_11 (Λ := Λ) (u := fun w => term Λ θ p t (w + δ))
    (v := fun w => Complex.exp (η (p * δ) * (2 * (p * w) + p * δ)) * term Λ θ p t' w)
    (hc.comp (continuous_id.add continuous_const)) (by fun_prop) t' fun w hw => ?_) w
  have hw' : w + δ + t ∉ Λ.lattice := by
    intro hm
    apply hw
    have := sub_mem hm h_step_36891
    rwa [show w + δ + t - (t + δ - t') = w + t' by ring] at this
  rw [aux_lem_17448 hθ hw', aux_lem_17448 hθ hw]
  obtain ⟨s, hs⟩ := hθ.period _ hδ
  have hP : Λ.weierstrassP (w + δ + t) = Λ.weierstrassP (w + t') := by
    rw [show w + δ + t = w + t' + ((⟨t + δ - t', h_step_36891⟩ : Λ.lattice) : ℂ) by simp; ring,
      Λ.weierstrassP_add_coe]
  have aux_sym_4074 : ((s : ℤ) : ℂ) ^ 2 = 1 := by
    rcases Int.units_eq_one_or s with h | h <;> simp [h]
  rw [hP, show (p : ℂ) * (w + δ) = p * w + p * δ by ring, hs, mul_pow, mul_pow, aux_sym_4074,
    ← Complex.exp_nat_mul]
  push_cast
  ring_nf

theorem of_complex_lem_865 {t : ℂ} (hθ : AuxNs431 Λ η θ) (hp : p ≠ 0) (ht : (p : ℂ) * t ∈ Λ.lattice) :
    AuxNs6166 Λ η (p ^ 2) (term Λ θ p t) := by
  refine ⟨complex_deriv_lem_61 hθ hp ht, fun ω hω z => ?_⟩
  have h_step_54799 : (p : ℂ) * ω ∈ Λ.lattice := by
    simpa [zsmul_eq_mul] using Submodule.smul_mem Λ.lattice (p : ℤ) hω
  rw [aux_lem_29864 hθ hp ht ht h_step_54799 (by simpa using hω) z]
  have hη : η (p * ω) = p * η ω := by
    rw [show (p : ℂ) * ω = (p : ℝ) • ω by simp [Complex.real_smul], map_smul, Complex.real_smul]
    simp
  rw [hη]
  push_cast
  ring_nf

def auxDef_12973 (Λ : PeriodPair) (θ : ℂ → ℂ) (p : ℕ) [NeZero p] (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (z : Fin 2 → ℂ) : ℂ :=
  ∑ m, c m * (term Λ θ p (aux_sym_728 Λ (m 0)) (z 0) * term Λ θ p (aux_sym_728 Λ (m 1)) (z 1))

variable [NeZero p]

theorem mem_of_matrix_zmod_lem_7 (hθ : AuxNs431 Λ η θ) (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) :
    auxDef_12973 Λ θ p c ∈ aux_decl_58 Λ η (p ^ 2) := by
  have e : auxDef_12973 Λ θ p c = ∑ m, c m • fun z : Fin 2 → ℂ =>
      term Λ θ p (aux_sym_728 Λ (m 0)) (z 0) * term Λ θ p (aux_sym_728 Λ (m 1)) (z 1) := by
    funext z; simp [auxDef_12973, Finset.sum_apply]
  have hp := NeZero.ne p
  rw [e]
  exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨_, _, of_complex_lem_865 hθ hp (complex_mem_of_zmod_lem_2 hp _),
      of_complex_lem_865 hθ hp (complex_mem_of_zmod_lem_2 hp _), rfl⟩)

theorem eq_zero_of_zmod_lem_27 (hθ : AuxNs431 Λ η θ) {g g' : Fin 2 → ZMod p} (h : g ≠ g') :
    term Λ θ p (aux_sym_728 Λ g) (-aux_sym_728 Λ g') = 0 := by
  refine eq_zero_of_complex_lem_101 hθ ?_ fun hm => h (eq_of_zmod_lem_301 (Λ := Λ) ?_)
  · simpa [mul_neg] using neg_mem (complex_mem_of_zmod_lem_2 (Λ := Λ) (NeZero.ne p) g')
  · rwa [neg_add_eq_sub] at hm

theorem ne_zero_of_zmod_lem_17 (hθ : AuxNs431 Λ η θ) (g : Fin 2 → ZMod p) :
    term Λ θ p (aux_sym_728 Λ g) (-aux_sym_728 Λ g) ≠ 0 :=
  ne_zero_of_complex_lem_88 hθ (NeZero.ne p) (complex_mem_of_zmod_lem_2 (NeZero.ne p) g)
    (by rw [neg_add_cancel]; exact zero_mem _)

theorem ne_zero_of_matrix_zmod_lem (hθ : AuxNs431 Λ η θ) {c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hc : c ≠ 0) :
    auxDef_12973 Λ θ p c ≠ 0 := by
  obtain ⟨m', hm'⟩ := Function.ne_iff.1 hc
  intro hf
  have aux_sym_1515 : auxDef_12973 Λ θ p c ![-aux_sym_728 Λ (m' 0), -aux_sym_728 Λ (m' 1)] =
      c m' * (term Λ θ p (aux_sym_728 Λ (m' 0)) (-aux_sym_728 Λ (m' 0)) *
        term Λ θ p (aux_sym_728 Λ (m' 1)) (-aux_sym_728 Λ (m' 1))) := by
    rw [auxDef_12973, Finset.sum_eq_single m']
    · rfl
    · intro m _ hm
      have : m 0 ≠ m' 0 ∨ m 1 ≠ m' 1 := by
        by_contra hcon
        push Not at hcon
        apply hm
        funext i
        fin_cases i
        exacts [hcon.1, hcon.2]
      rcases this with h | h
      · simp [eq_zero_of_zmod_lem_27 hθ h]
      · simp [eq_zero_of_zmod_lem_27 hθ h]
    · simp
  rw [hf] at aux_sym_1515
  exact mul_ne_zero hm' (mul_ne_zero (ne_zero_of_zmod_lem_17 hθ _) (ne_zero_of_zmod_lem_17 hθ _)) aux_sym_1515.symm

theorem of_matrix_zmod_lem_4 (hθ : AuxNs431 Λ η θ) {A : AddSubgroup (Matrix (Fin 2) (Fin 2) (ZMod p))}
    {c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hA : ∀ a ∈ A, ∀ m, c (m + a) = c m) :
    complexDef_88 (auxDef_170 Λ A) (auxDef_12973 Λ θ p c) := by
  rintro γ ⟨a, ha, hγ⟩
  have hp := NeZero.ne p
  have h_step_12142 : ∀ i, (p : ℂ) * γ i ∈ Λ.lattice := fun i => by
    have := add_mem (Submodule.smul_mem Λ.lattice (p : ℤ) (hγ i)) (complex_mem_of_zmod_lem_2 hp (a i))
    simpa [zsmul_eq_mul, mul_sub] using this
  have hshift : ∀ i g w, term Λ θ p (aux_sym_728 Λ g) (w + γ i) =
      Complex.exp (η (p * γ i) * (2 * (p * w) + p * γ i)) * term Λ θ p (aux_sym_728 Λ (g + a i)) w := by
    intro i g w
    refine aux_lem_29864 hθ hp (complex_mem_of_zmod_lem_2 hp _) (complex_mem_of_zmod_lem_2 hp _) (h_step_12142 i) ?_ w
    have := add_mem (hγ i) (mem_of_zmod_lem_9 (Λ := Λ) g (a i))
    convert this using 1
    ring
  refine ⟨fun z => Complex.exp (η (p * γ 0) * (2 * (p * z 0) + p * γ 0)) *
    Complex.exp (η (p * γ 1) * (2 * (p * z 1) + p * γ 1)), ?_, fun z => ⟨mul_ne_zero (Complex.exp_ne_zero _)
      (Complex.exp_ne_zero _), ?_⟩⟩
  · show AnalyticOnNhd ℂ _ Set.univ
    intro x _
    have hc : ∀ i : Fin 2, AnalyticAt ℂ (fun z : Fin 2 → ℂ => z i) x := fun i =>
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i).analyticAt x
    have he : ∀ i : Fin 2, AnalyticAt ℂ
        (fun z : Fin 2 → ℂ => Complex.exp (η (p * γ i) * (2 * (p * z i) + p * γ i))) x := fun i =>
      (analyticAt_const.mul ((analyticAt_const.mul (analyticAt_const.mul (hc i))).add analyticAt_const)).cexp
    exact (he 0).mul (he 1)
  · set φ : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ := fun m =>
      term Λ θ p (aux_sym_728 Λ (m 0)) (z 0) * term Λ θ p (aux_sym_728 Λ (m 1)) (z 1) with hφ
    have hsum : ∑ m, c m * φ (m + a) = ∑ m, c m * φ m := by
      calc _ = ∑ m, c (m + a) * φ (m + a) := Finset.sum_congr rfl fun m _ => by rw [hA a ha m]
        _ = _ := Equiv.sum_comp (Equiv.addRight a) (fun m => c m * φ m)
    have e : auxDef_12973 Λ θ p c z = ∑ m, c m * φ m := rfl
    rw [e, ← hsum, Finset.mul_sum, auxDef_12973]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Pi.add_apply, Pi.add_apply, hshift 0 (m 0), hshift 1 (m 1), hφ]
    show _ = _ * (c m * (term Λ θ p (aux_sym_728 Λ (m 0 + a 0)) (z 0) *
      term Λ θ p (aux_sym_728 Λ (m 1 + a 1)) (z 1)))
    ring

theorem eq_of_matrix_zmod_lem_47 (hθ : AuxNs431 Λ η θ) (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) {z : Fin 2 → ℂ}
    (hz : ∀ i (g : Fin 2 → ZMod p), z i + aux_sym_728 Λ g ∉ Λ.lattice) :
    auxDef_12973 Λ θ p c z = matrixComplexSumDef_6 Λ c z * (θ (p * z 0) ^ 2 * θ (p * z 1) ^ 2) := by
  rw [auxDef_12973, matrixComplexSumDef_6, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [aux_lem_17448 hθ (hz 0 _), aux_lem_17448 hθ (hz 1 _), Fin.prod_univ_two]
  ring

theorem complex_deriv_eq_zero_of_matrix_lem (hθ : AuxNs431 Λ η θ) (hodd : p % 2 = 1) {c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ}
    {T : ℕ} (h_step_31635 : ∀ v, ∀ k < T, matrixZmodComplexDef_19 Λ c v k = 0) (v : Fin 2 → ℂ) (k : ℕ) (hk : k < T) :
    iteratedDeriv k (fun t : ℂ => auxDef_12973 Λ θ p c (![Λ.ω₁ / 2, Λ.ω₂ / 2] + t • v)) 0 = 0 := by
  set h₀ : Fin 2 → ℂ := ![Λ.ω₁ / 2, Λ.ω₂ / 2] with hh₀
  have h_step_33046 : ∀ i, AnalyticAt ℂ (fun t : ℂ => (h₀ + t • v) i) 0 := fun i => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; fun_prop
  have hnot : ∀ i (g : Fin 2 → ZMod p), (h₀ + (0 : ℂ) • v) i + aux_sym_728 Λ g ∉ Λ.lattice := by
    intro i g
    simpa [hh₀] using of_zmod_lem_241 (Λ := Λ) hodd g i
  have h_step_42453 : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ i (g : Fin 2 → ZMod p),
      (h₀ + t • v) i + aux_sym_728 Λ g ∉ Λ.lattice := by
    simp only [eventually_all]
    intro i g
    have hc : Continuous fun t : ℂ => (h₀ + t • v) i + aux_sym_728 Λ g := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; fun_prop
    exact hc.continuousAt.preimage_mem_nhds (Λ.isClosed_lattice.isOpen_compl.mem_nhds (hnot i g))
  set S : ℂ → ℂ := fun t => matrixComplexSumDef_6 Λ c (h₀ + t • v) with h_step_25761
  set Θ : ℂ → ℂ := fun t => θ (p * (h₀ + t • v) 0) ^ 2 * θ (p * (h₀ + t • v) 1) ^ 2 with h_step_22945
  have heq : (fun t : ℂ => auxDef_12973 Λ θ p c (h₀ + t • v)) =ᶠ[𝓝 0] S * Θ := by
    filter_upwards [h_step_42453] with t ht
    exact eq_of_matrix_zmod_lem_47 hθ c ht
  have hP : ∀ i (g : Fin 2 → ZMod p),
      AnalyticAt ℂ (fun t : ℂ => Λ.weierstrassP ((h₀ + t • v) i + aux_sym_728 Λ g)) 0 := fun i g =>
    (Λ.analyticOnNhd_weierstrassP _ (hnot i g)).comp (f := fun t : ℂ => (h₀ + t • v) i + aux_sym_728 Λ g)
      ((h_step_33046 i).add analyticAt_const)
  have hS : AnalyticAt ℂ S 0 :=
    Finset.analyticAt_fun_sum _ fun m _ =>
      analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => hP i (m i))
  have hT : ∀ i, AnalyticAt ℂ (fun t : ℂ => θ (p * (h₀ + t • v) i)) 0 := fun i =>
    (hθ.differentiable.analyticAt _).comp (analyticAt_const.mul (h_step_33046 i))
  have hΘ : AnalyticAt ℂ Θ 0 := ((hT 0).pow 2).mul ((hT 1).pow 2)
  have h_step_26621 : (T : ℕ∞) ≤ analyticOrderAt S 0 :=
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hS).2 fun i hi => h_step_31635 v i hi
  have h_step_53778 : (T : ℕ∞) ≤ analyticOrderAt (S * Θ) 0 := by
    rw [analyticOrderAt_mul hS hΘ]
    exact h_step_26621.trans le_self_add
  rw [Filter.EventuallyEq.iteratedDeriv_eq k heq]
  exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hS.mul hΘ)).1 h_step_53778 k hk

end AuxNs3019.AuxNs6114.AuxNs3062

namespace AuxNs3019.AuxNs6114
open AuxNs3062

theorem aux_lem_10559 : AuxNs3062 := by
  intro Λ η θ hθ p _ A c T hp hc hA h_step_31635
  have hodd : p % 2 = 1 := Nat.odd_iff.1 ((Fact.out : p.Prime).odd_of_ne_two (by omega))
  exact ⟨auxDef_12973 Λ θ p c, mem_of_matrix_zmod_lem_7 hθ c, ne_zero_of_matrix_zmod_lem hθ hc, of_matrix_zmod_lem_4 hθ hA,
    fun v k hk => complex_deriv_eq_zero_of_matrix_lem hθ hodd h_step_31635 v k hk⟩

end AuxNs3019.AuxNs6114
