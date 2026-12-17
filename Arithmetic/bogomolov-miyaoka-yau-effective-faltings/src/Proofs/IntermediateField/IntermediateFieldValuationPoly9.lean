module
public import Proofs.IntermediateField.IntermediateFieldPolySubmodule4
public import Proofs.IntermediateField.IntermediateFieldDerivationPolyEqZero2
public import Proofs.IntermediateField.IntermediateFieldDerivationPolyNeZero
public import Proofs.IntermediateField.IntermediateFieldFinrank

@[expose] public section

noncomputable section

open aux_sym_6463.V AuxNs4718 Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [aux_sym_6047 k F]

variable (k) in
def AuxNs1458 (p : ℕ) (x : F) (ε : aux_sym_360 k F → F) : Prop :=
  ε ∈ aux_sym_4330 k F ∧ ∀ P : aux_sym_360 k F,
    P.1 (x ^ (p - 1) + aux_sym_1376 k x (ε P)) ≤ WithZero.exp ((1 - (p : ℤ)) * aux_sym_10661 k x P)

theorem aux_le_lem_5537 {n p : ℕ} (hn : 1 ≤ n) (hp : n + 2 ≤ p) :
    ∃ m j : ℕ, n * (m + 1) + 2 ≤ p ∧ n * m + j = p + 1 ∧ n + 3 ≤ j ∧ j ≤ 2 * n + 2 := by
  have hdm := Nat.div_add_mod (p - 2) n
  have hr := Nat.mod_lt (p - 2) (by omega : 0 < n)
  have hq : 0 < (p - 2) / n := Nat.div_pos (by omega) (by omega)
  obtain ⟨m, hm⟩ : ∃ m, (p - 2) / n = m + 1 := ⟨(p - 2) / n - 1, by omega⟩
  rw [hm] at hdm
  have h1 : n * (m + 1) = n * m + n := by ring
  refine ⟨m, p + 1 - n * m, ?_, ?_, ?_, ?_⟩ <;> omega

variable {p : ℕ} [Fact p.Prime] [CharP F p] {x : F}

theorem AuxNs1458.aux_ne_zero_lem_495 (hx : auxDef_12956 k x) (hg : 2 ≤ aux_sym_2928 k F)
    {ε : aux_sym_360 k F → F} (hε : AuxNs1458 k p x ε) {n m j : ℕ} (hp : n * (m + 1) + 2 ≤ p)
    (hj : n * m + j = p + 1) {e : F} (he : e ∈ submoduleDef_147 k x n) (he0 : e ≠ 0) :
    ∃ η ∈ submoduleDef_147 k x j, sumDef_32 k x ((e ^ m * η) • ε) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  set W := aux_sym_10661 k x with hW
  set Z : aux_sym_4569 k F := aux_sym_3308 k e + (n : ℤ) • W with aux_sym_5944
  have h_step_1054 : 0 ≤ Z := (aux_iff_lem_1617 he0).1 he
  have h_step_16 : W.degree = 2 * (aux_sym_2928 k F : ℤ) - 2 := (aux_eq_lem_6994 hx).1
  have hα : e ^ m • ε ∈ aux_sym_4330 k F := (aux_sym_4330 k F).smul_mem _ hε.1
  have hsub : W - (1 - (j : ℤ)) • W = (j : ℤ) • W := by rw [sub_smul, one_smul]; abel
  obtain ⟨f, hf⟩ := aux_mem_lem_2300 hx ((1 - (j : ℤ)) • W) hα (by
    intro h hh
    rw [hsub] at hh
    rw [smul_smul, mul_comm]
    exact hcon h hh)
  have h_step_16991 : e ^ m ≠ 0 := pow_ne_zero _ he0
  set hh := f / e ^ m with h_step_28323
  have h_step_45439 : ∀ P : aux_sym_360 k F, P.1 e = WithZero.exp ((n : ℤ) * W P - Z P) := by
    intro P
    rw [aux_sym_360.aux_eq_lem_12141 P he0, aux_sym_5944, Finsupp.add_apply, Finsupp.smul_apply, aux_eq_lem_1001, smul_eq_mul]
    congr 1
    ring
  have h_step_18966 : ∀ P : aux_sym_360 k F,
      P.1 (ε P - hh) ≤ WithZero.exp (-(p : ℤ) * W P + (m : ℤ) * Z P) := by
    intro P
    have h1 : e ^ m * (ε P - hh) = e ^ m * ε P - f := by
      rw [h_step_28323, mul_sub, mul_div_cancel₀ _ h_step_16991]
    have h2 := hf P
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finsupp.smul_apply] at h2
    rw [← h1, map_mul, map_pow, h_step_45439 P, ← WithZero.exp_nsmul] at h2
    have h3 : P.1 (ε P - hh) * WithZero.exp (m • ((n : ℤ) * W P - Z P)) *
        WithZero.exp (-(m • ((n : ℤ) * W P - Z P))) ≤
        WithZero.exp ((1 - (j : ℤ)) * W P) * WithZero.exp (-(m • ((n : ℤ) * W P - Z P))) := by
      gcongr
      rwa [mul_comm]
    rw [mul_assoc, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero, mul_one,
      ← WithZero.exp_add] at h3
    refine h3.trans (WithZero.exp_le_exp.2 (le_of_eq ?_))
    have hj' : (j : ℤ) = p + 1 - n * m := by omega
    rw [hj', nsmul_eq_mul]
    ring
  have aux_sym_2511 : ∀ P : aux_sym_360 k F, P.1 (aux_sym_1376 k x (ε P - hh)) ≤
      WithZero.exp ((1 - (p : ℤ)) * W P + ((m : ℤ) + 1) * Z P) := by
    intro P
    have h_step_18094 : 0 ≤ Z P := h_step_1054 P
    rcases h_step_18094.eq_or_lt with h0 | h0
    · have h1 : P.1 (ε P - hh) ≤ WithZero.exp ((p : ℤ) * (-W P)) := by
        refine (h_step_18966 P).trans (WithZero.exp_le_exp.2 (le_of_eq ?_))
        rw [← h0]
        ring
      refine (exp_le_of_prime_lem_4 hx P p h1).trans (WithZero.exp_le_exp.2 (le_of_eq ?_))
      rw [← hW, ← h0]
      ring
    · refine (exp_le_lem_73 hx P (h_step_18966 P)).trans (WithZero.exp_le_exp.2 ?_)
      rw [← hW]
      nlinarith
  set θ := x ^ (p - 1) + aux_sym_1376 k x hh with hθ
  have h_step_14226 : θ ∈ aux_sym_2217 (((m : ℤ) + 1) • Z + (1 - (p : ℤ)) • W) := by
    intro P
    have hsplit : θ = (x ^ (p - 1) + aux_sym_1376 k x (ε P)) - aux_sym_1376 k x (ε P - hh) := by
      rw [hθ, map_sub]
      ring
    simp only [LinearMap.pi_apply, LinearMap.id_apply, Finsupp.add_apply, Finsupp.smul_apply,
      smul_eq_mul]
    rw [hsplit]
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · refine (hε.2 P).trans (WithZero.exp_le_exp.2 ?_)
      have : (0 : ℤ) ≤ ((m : ℤ) + 1) * Z P := mul_nonneg (by positivity) (h_step_1054 P)
      rw [← hW]
      linarith
    · refine (aux_sym_2511 P).trans (WithZero.exp_le_exp.2 (le_of_eq ?_))
      ring
  have aux_sym_8921 : (((m : ℤ) + 1) • Z + (1 - (p : ℤ)) • W).degree < 0 := by
    have h_step_1763 : Z.degree = (n : ℤ) * W.degree := by
      rw [aux_sym_5944, map_add, aux_lem_19154, zero_add, map_zsmul, smul_eq_mul]
    rw [map_add, map_zsmul, map_zsmul, h_step_1763, h_step_16, smul_eq_mul, smul_eq_mul]
    have hg' : (2 : ℤ) ≤ aux_sym_2928 k F := by exact_mod_cast hg
    have hp' : (n : ℤ) * (m + 1) + 2 ≤ p := by exact_mod_cast hp
    nlinarith
  rw [aux_eq_lem_15831 aux_sym_8921, Submodule.mem_bot] at h_step_14226
  exact aux_ne_zero_lem_1182 p hx hh h_step_14226

theorem AuxNs1458.ne_zero_of_submodule_lem_7 (hx : auxDef_12956 k x) (hg : 2 ≤ aux_sym_2928 k F)
    {ε : aux_sym_360 k F → F} (hε : AuxNs1458 k p x ε) {n m j : ℕ} (hp : n * (m + 1) + 2 ≤ p)
    (hj : n * m + j = p + 1) {e : F} (he : e ∈ submoduleDef_147 k x n) (he0 : e ≠ 0) {κ : Type} {η : κ → F}
    (hη : submoduleDef_147 k x j ≤ Submodule.span k (Set.range η)) :
    ∃ i, sumDef_32 k x ((e ^ m * η i) • ε) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨φ, hφ⟩ := linear_map_eq_lem_6 hx ((aux_sym_4330 k F).smul_mem (e ^ m) hε.1)
  have hswap : ∀ h : F, (e ^ m * h) • ε = h • e ^ m • ε := fun h => by rw [smul_smul, mul_comm]
  have aux_sym_5181 : Submodule.span k (Set.range η) ≤ LinearMap.ker φ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hφ, ← hswap]
    exact hcon i
  obtain ⟨h, hh, aux_sym_8036⟩ := hε.aux_ne_zero_lem_495 hx hg hp hj he he0
  exact aux_sym_8036 (by rw [hswap, ← hφ]; exact aux_sym_5181 (hη hh))

end aux_sym_5167.aux_sym_3096
