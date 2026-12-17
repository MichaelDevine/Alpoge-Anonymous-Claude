module
public import Proofs.Measure.MeasureZmodFilter23

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_142.MeasureZmodNs67
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.aux_sym_142

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

theorem of_zmod_lem_199 {τ' e : ℝ} {y : AuxStruct302 w (∀ α, ZMod (q α))}
    {yp h_step_5950 : ∀ P : Nat.Primes, (aux_sym_1797 → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h : auxDef_258 sc τ' y yp e) (heq : ∀ P E, AuxNs2909 E → yp P E = h_step_5950 P E) : auxDef_258 sc τ' y h_step_5950 e :=
  fun X hX => AuxNs26.AuxNs6603.mono sc.ω (h X hX) le_rfl fun P _ hP E hE hτ => by
    rw [← heq P E hE]
    exact hP E hE hτ

theorem of_zmod_lem_93 {τ' e : ℝ} {y : AuxStruct302 w (∀ α, ZMod (q α))}
    {yp h_step_5950 : ∀ P : Nat.Primes, (aux_sym_1797 → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h : auxDef_258 sc τ' y yp e) (heq : ∀ P ∈ sc.ω.S, h_step_5950 P = yp P) : auxDef_258 sc τ' y h_step_5950 e :=
  fun X hX => AuxNs26.AuxNs6603.mono sc.ω (h X hX) le_rfl fun P hP hQ => by
    rw [heq P hP]
    exact hQ

theorem of_zmod_lem_201 {τ' e e' : ℝ} {y : AuxStruct302 w (∀ α, ZMod (q α))}
    {yp : ∀ P : Nat.Primes, (aux_sym_1797 → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h : auxDef_258 sc τ' y yp e) (he : e ≤ e') : auxDef_258 sc τ' y yp e' :=
  fun X hX => AuxNs26.AuxNs6603.mono sc.ω (h X hX) he fun P _ hQ E hE hτ => (hQ E hE hτ).trans he

theorem aux_le_lem_4774 {T a b : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hba : b ≤ a) {k : ℕ}
    (hk : (k : ℝ) ≤ 5000 * (a - b)) : (10 : ℝ) ^ k * T ^ (-a) ≤ T ^ (-b) := by
  have aux_sym_4786 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h1 : (10 : ℝ) ^ k ≤ T ^ (a - b) := by
    calc (10 : ℝ) ^ k = (10 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (10 : ℝ) ^ (5000 * (a - b)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hk
      _ = ((10 : ℝ) ^ (5000 : ℕ)) ^ (a - b) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ T ^ (a - b) := Real.rpow_le_rpow (by positivity) hT (by linarith)
  calc (10 : ℝ) ^ k * T ^ (-a) ≤ T ^ (a - b) * T ^ (-a) :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg aux_sym_4786.le _)
    _ = T ^ (-b) := by
        rw [← Real.rpow_add aux_sym_4786]
        ring_nf

theorem aux_le_lem_5253 {Θ : ℝ} (hΘ : 1 ≤ Θ) {N : ℕ} (h : Θ ^ (729 * N) ≤ sc.T) : aux_sym_7357.aux_decl_302 sc 6 ≤ Θ ^ (-(N : ℝ)) := by
  have h_step_23845 : 0 < Θ := by linarith
  have hpos : 0 < Θ ^ (729 * N) := by positivity
  unfold aux_sym_7357.aux_decl_302
  calc sc.T ^ (-((1 / 3 : ℝ) ^ 6)) ≤ (Θ ^ (729 * N)) ^ (-((1 / 3 : ℝ) ^ 6)) :=
        Real.rpow_le_rpow_of_nonpos hpos h (by norm_num)
    _ = Θ ^ (-(N : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h_step_23845.le]
        push_cast
        ring_nf

theorem aux_le_lem_6065 (hT : aux_sym_7357.auxDef_12108 sc) :
    10 * aux_sym_7357.aux_decl_302 sc 5 ≤ sc.T ^ (-(1 / 400 : ℝ)) ∧ 10 * aux_sym_7357.aux_decl_302 sc 5 ≤ aux_sym_7357.aux_decl_302 sc 6 ∧
      1 / sc.T ≤ 10 * aux_sym_7357.aux_decl_302 sc 5 := by
  have aux_sym_4786 : 0 < sc.T := lt_of_lt_of_le (by norm_num) sc.aux_sym_5686
  have aux_sym_9572 : 1 ≤ sc.T := le_trans (by norm_num) sc.aux_sym_5686
  have h1 := aux_le_lem_4774 (k := 1) hT.1 (a := (1 / 3 : ℝ) ^ 5) (b := 1 / 400) (by norm_num) (by norm_num)
  have h2 := aux_le_lem_4774 (k := 1) hT.1 (a := (1 / 3 : ℝ) ^ 5) (b := (1 / 3 : ℝ) ^ 6) (by norm_num)
    (by norm_num)
  rw [pow_one] at h1 h2
  have h5 : sc.T ^ (-(1 : ℝ)) ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  rw [Real.rpow_neg aux_sym_4786.le, Real.rpow_one] at h5
  have h_step_5302 : 0 ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := by positivity
  unfold aux_sym_7357.aux_decl_302
  refine ⟨h1, h2, ?_⟩
  rw [one_div]
  linarith

theorem nnreal_le_lem_68 (hT : aux_sym_7357.auxDef_12108 sc) {Z x : ℝ} {r : ℕ} (h_step_15310 : Z ≤ sc.T ^ (1 / 1000 : ℝ)) (h_step_25315 : (r : ℝ) ≤ Z)
    (hx0 : 0 ≤ x) (h_step_48475 : x ≤ Z) : 2 * (((10 * r : ℝ≥0) : ℝ) * (aux_sym_7357.aux_decl_302 sc 1 * x)) ≤ aux_sym_7357.aux_decl_302 sc 6 := by
  have aux_sym_4786 : 0 < sc.T := lt_of_lt_of_le (by norm_num) sc.aux_sym_5686
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_step_1054 : 0 ≤ Z := hr0.trans h_step_25315
  have hZ2 : Z ^ 2 ≤ sc.T ^ (1 / 500 : ℝ) := by
    calc Z ^ 2 ≤ (sc.T ^ (1 / 1000 : ℝ)) ^ 2 := pow_le_pow_left₀ h_step_1054 h_step_15310 2
      _ = sc.T ^ (1 / 500 : ℝ) := by rw [← Real.rpow_mul_natCast aux_sym_4786.le]; norm_num
  have h_step_2075 : aux_sym_7357.aux_decl_302 sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by unfold aux_sym_7357.aux_decl_302; norm_num
  have h_step_14397 : sc.T ^ (1 / 500 : ℝ) * sc.T ^ (-(1 / 3 : ℝ)) = sc.T ^ (-(1 / 3 - 1 / 500 : ℝ)) := by
    rw [← Real.rpow_add aux_sym_4786]
    norm_num
  have hfin := aux_le_lem_4774 (k := 2) hT.1 (a := 1 / 3 - 1 / 500) (b := (1 / 3 : ℝ) ^ 6) (by norm_num)
    (by norm_num)
  have hm : 0 ≤ sc.T ^ (-(1 / 3 : ℝ)) := by positivity
  have hp : 0 ≤ sc.T ^ (-(1 / 3 - 1 / 500 : ℝ)) := by positivity
  have hrx : (r : ℝ) * x ≤ Z ^ 2 := by rw [sq]; exact mul_le_mul h_step_25315 h_step_48475 hx0 h_step_1054
  have key : 2 * (((10 * r : ℝ≥0) : ℝ) * (aux_sym_7357.aux_decl_302 sc 1 * x)) = 20 * ((r : ℝ) * x * sc.T ^ (-(1 / 3 : ℝ))) := by
    rw [h_step_2075]
    push_cast
    ring
  rw [key]
  have h3 := mul_le_mul_of_nonneg_right (hrx.trans hZ2) hm
  calc 20 * ((r : ℝ) * x * sc.T ^ (-(1 / 3 : ℝ))) ≤ 20 * (sc.T ^ (1 / 500 : ℝ) * sc.T ^ (-(1 / 3 : ℝ))) := by
        linarith
    _ = 20 * sc.T ^ (-(1 / 3 - 1 / 500 : ℝ)) := by rw [h_step_14397]
    _ ≤ (10 : ℝ) ^ 2 * sc.T ^ (-(1 / 3 - 1 / 500 : ℝ)) := mul_le_mul_of_nonneg_right (by norm_num) hp
    _ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 6)) := hfin
    _ = aux_sym_7357.aux_decl_302 sc 6 := rfl

theorem le_of_exp_log_lem {c : ℕ} {g : aux_sym_6503} (hW : aux_sym_4585 c sc g sc.T) (hc : 2 ≤ c) (hG : (g.β * sc.T) ^ c ≤ sc.G)
    {ϖ : ℝ≥0} {i₀ : ℕ} (hK : i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K)
    (hϖ : (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η))) :
    sc.T ≤ (ϖ : ℝ) ∧ (ϖ : ℝ) ≤ sc.G ∧ ∃ R : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R ∧ (R : ℝ) ≤ sc.G ^ 4 := by
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  obtain ⟨-, h_step_27655, h_step_49283, -, -, -, -, -⟩ := hW
  have h_step_10953 : (1 : ℝ) ≤ g.β := (one_le_pow₀ aux_sym_9572).trans h_step_49283
  have h_step_45884 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_step_10953 aux_sym_9572
  have aux_sym_4939 : (1 : ℝ) ≤ sc.G := (one_le_pow₀ h_step_45884).trans hG
  have h_step_19059 : (i₀ : ℝ) ≤ g.K := by exact_mod_cast le_trans (Nat.le_add_right _ _) hK
  have h_step_34010 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.fld_2681.le)
  have h_step_48790 : Real.exp (i₀ * g.η) ≤ sc.T :=
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h_step_19059 g.fld_2681.le)).trans h_step_27655
  have h_step_25976 : sc.T ^ 2 ≤ g.β := (pow_le_pow_right₀ aux_sym_9572 hc).trans h_step_49283
  have hbe : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right (by linarith) h_step_34010
  have h_step_23329 : 100 * sc.T ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right h_step_49552 aux_sym_4786.le
  have h_step_3930 : sc.T ≤ (ϖ : ℝ) := by rw [hϖ]; linarith
  have h_step_27148 : (ϖ : ℝ) ≤ sc.G := by
    have hb : g.β * Real.exp (i₀ * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left h_step_48790 (by linarith)
    have h_step_48525 := (pow_le_pow_right₀ h_step_45884 (by omega : 1 ≤ c)).trans hG
    rw [pow_one] at h_step_48525
    rw [hϖ]
    linarith
  refine ⟨h_step_3930, h_step_27148, ⌈(ϖ : ℝ) * sc.G ^ 2⌉₊, Nat.le_ceil _, ?_⟩
  have hlt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (ϖ : ℝ) * sc.G ^ 2)
  have h3 : (ϖ : ℝ) * sc.G ^ 2 ≤ sc.G ^ 3 := by
    have := mul_le_mul_of_nonneg_right h_step_27148 (sq_nonneg sc.G)
    exact this.trans (le_of_eq (by ring))
  have aux_sym_7114 : 1 ≤ sc.G ^ 3 := one_le_pow₀ aux_sym_4939
  have h_step_298 : (100 : ℝ) ≤ sc.G := le_trans h_step_49552 sc.aux_sym_10381
  have h4 : sc.G ^ 4 = sc.G * sc.G ^ 3 := by ring
  have h5 := mul_le_mul_of_nonneg_right h_step_298 (by positivity : (0 : ℝ) ≤ sc.G ^ 3)
  linarith

theorem aux_lt_lem_296 {c : ℕ} {g : aux_sym_6503} (hW : aux_sym_4585 c sc g sc.T) (hc : 1 ≤ c) {r : ℕ} (hr : (r : ℝ) ≤ sc.T) :
    ∀ P ∈ sc.ω.S, r < (P : ℕ) := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  obtain ⟨-, -, h_step_49283, h_step_38957, -, hlo, h_step_12496, -⟩ := hW
  have h_step_10953 : (1 : ℝ) ≤ g.β := (one_le_pow₀ aux_sym_9572).trans h_step_49283
  have h_step_45884 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_step_10953 aux_sym_9572
  have h_step_54648 := pow_le_pow_right₀ h_step_45884 hc
  rw [pow_one] at h_step_54648
  have h_step_12965 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left aux_sym_4786.le h_step_10953
  have h_step_42849 : (r : ℝ) ≤ sc.lo := by linarith
  intro P hP
  have h2 := (h_step_12496 P hP).1
  have h3 : r ≤ ⌊sc.lo⌋₊ := by
    have : (r : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := by rw [← hlo]; exact h_step_42849
    exact_mod_cast this
  omega

theorem aux_le_lem_4639 {Θ : ℝ} (h_step_40367 : 100 ≤ Θ) (A : ℕ) :
    1000 * Θ ^ (-((A + 5 : ℕ) : ℝ)) ≤ Θ ^ (-(A : ℝ)) ∧ Θ ^ (-(A : ℝ)) ≤ 1 := by
  have h_step_23845 : (0 : ℝ) < Θ := by linarith
  have hu0 : 0 ≤ Θ ^ (-(A : ℝ)) := by positivity
  have aux_sym_6589 : Θ ^ (-((A + 5 : ℕ) : ℝ)) = Θ ^ (-(A : ℝ)) * (Θ ^ 5)⁻¹ := by
    rw [show (-((A + 5 : ℕ) : ℝ)) = -(A : ℝ) + -((5 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_add h_step_23845, Real.rpow_neg h_step_23845.le ((5 : ℕ) : ℝ), Real.rpow_natCast]
  have h_step_11874 : (1000 : ℝ) ≤ Θ ^ 5 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_step_40367 5)
  refine ⟨?_, Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
    (by have := (Nat.cast_nonneg A : (0 : ℝ) ≤ A); linarith)⟩
  rw [aux_sym_6589]
  calc 1000 * (Θ ^ (-(A : ℝ)) * (Θ ^ 5)⁻¹) = Θ ^ (-(A : ℝ)) * (1000 / Θ ^ 5) := by ring
    _ ≤ Θ ^ (-(A : ℝ)) * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 h_step_11874) hu0
    _ = Θ ^ (-(A : ℝ)) := mul_one _

end aux_sym_10207.aux_sym_142.MeasureZmodNs67
