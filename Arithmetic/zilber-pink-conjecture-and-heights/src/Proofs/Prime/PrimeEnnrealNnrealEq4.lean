module
public import Proofs.Measure.MeasurePolyPrime4

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace aux_sym_9833.Field.AuxNs6869
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033

variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem aux_sym_8521 (a b : ℕ) (s : OnePoint K) :
    (AuxNs1460.aux_decl_111 K p).up (a + b) s = (AuxNs1460.aux_decl_111 K p).up a ((AuxNs1460.aux_decl_111 K p).up b s) := by
  unfold AuxNs1460.up
  rw [Function.iterate_add, OnePoint.map_comp]
  rfl

@[simp] theorem aux_lem_32589 (s : OnePoint K) : (AuxNs1460.aux_decl_111 K p).up 0 s = s := by
  simp [AuxNs1460.up]

theorem aux_eq_lem_8050 : (AuxNs1460.aux_decl_111 K p).q = p := by
  rfl

variable (j : ℕ)

theorem ennreal_eq_lem_28 (ξ : aux_sym_3096 p M) :
    ((AuxNs4528.aux_decl_111 (Λ := AuxNs1460.aux_decl_111 K p) (M := M))^[j] ξ).aux_sym_235 = ((AuxNs1460.aux_decl_111 K p).q : ENNReal) ^ j * ξ.aux_sym_235 := by
  induction j generalizing ξ with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, (AuxNs4528.nnreal_eq_lem_59 ξ ξ OnePoint.infty 0).2.1, pow_succ, mul_assoc]

theorem aux_lem_7058 {ξ : aux_sym_3096 p M} (hξ : ξ.AuxNs1207) : ((AuxNs4528.aux_decl_111 (Λ := AuxNs1460.aux_decl_111 K p) (M := M))^[j] ξ).AuxNs1207 := by
  simp only [AuxNs4528.AuxNs1207] at hξ ⊢
  rw [ennreal_eq_lem_28]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) hξ

theorem aux_lem_3952 {ξ : aux_sym_3096 p M} (hξ : ξ.AuxNs1207) : ((AuxNs4528.aux_decl_111 (Λ := AuxNs1460.aux_decl_111 K p) (M := M))^[j] ξ).aux_sym_92 = ((AuxNs1460.aux_decl_111 K p).q : ℝ) ^ j * ξ.aux_sym_92 := by
  simp only [AuxNs4528.aux_sym_92]
  rw [ennreal_eq_lem_28, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast]

theorem aux_eq_lem_13029 (ξ : aux_sym_3096 p M) (s : OnePoint K) : ((AuxNs4528.aux_decl_111 (Λ := AuxNs1460.aux_decl_111 K p) (M := M))^[j] ξ).aux_sym_347 s = ξ.aux_sym_347 ((AuxNs1460.aux_decl_111 K p).up j s) := by
  induction j generalizing ξ with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, AuxNs4528.aux_eq_lem_11114, ← aux_sym_8521, show 1 + j = j + 1 from add_comm 1 j]

theorem nnreal_lem_38 (ξ : aux_sym_3096 p M) (s : OnePoint K) (z : M.F) :
    AuxNs4528.aux_sym_281 s ((((AuxNs1460.aux_decl_111 K p).q ^ j : ℕ) : ℝ≥0) • z) ((AuxNs4528.aux_decl_111 (Λ := AuxNs1460.aux_decl_111 K p) (M := M))^[j] ξ) =
      ((AuxNs1460.aux_decl_111 K p).q : ℝ) ^ j * AuxNs4528.aux_sym_281 ((AuxNs1460.aux_decl_111 K p).up j s) z ξ := by
  induction j generalizing s with
  | zero => simp
  | succ j ih =>
    have hz : (((AuxNs1460.aux_decl_111 K p).q ^ (j + 1) : ℕ) : ℝ≥0) • z =
        ((AuxNs1460.aux_decl_111 K p).q : ℝ≥0) • ((((AuxNs1460.aux_decl_111 K p).q ^ j : ℕ) : ℝ≥0) • z) := by
      rw [smul_smul]
      congr 1
      push_cast
      ring
    have h := (AuxNs4528.nnreal_eq_lem_59 ((AuxNs4528.aux_decl_111 (Λ := AuxNs1460.aux_decl_111 K p) (M := M))^[j] ξ) ξ s
      ((((AuxNs1460.aux_decl_111 K p).q ^ j : ℕ) : ℝ≥0) • z)).2.2
    rw [Function.iterate_succ_apply', hz, h, ih, ← aux_sym_8521]
    ring

theorem aux_eq_lem_13810 (y : M.F) : AuxNs4528.aux_decl_111 (AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 K p) y) = AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 K p) y := by
  apply AuxNs4528.aux_eq_lem_763
  intro s
  rw [AuxNs4528.aux_eq_lem_11114, AuxNs4528.aux_eq_lem_12057, AuxNs4528.aux_eq_lem_12057]

theorem aux_eq_lem_15898 (ξ : aux_sym_3096 p M) (y : M.F) : aux_sym_6129 ((AuxNs4528.aux_decl_111 (Λ := AuxNs1460.aux_decl_111 K p) (M := M))^[j] ξ) (AuxNs4528.aux_sym_2745 _ y) = aux_sym_6129 ξ (AuxNs4528.aux_sym_2745 _ y) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h := (AuxNs4528.nnreal_eq_lem_59 ((AuxNs4528.aux_decl_111 (Λ := AuxNs1460.aux_decl_111 K p) (M := M))^[j] ξ) (AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 K p) y)
      OnePoint.infty 0).1
    rw [aux_eq_lem_13810] at h
    rw [Function.iterate_succ_apply', h, ih]

theorem aux_eq_lem_16220 (ξ : aux_sym_3096 p M) : aux_sym_2804 ((AuxNs4528.aux_decl_111 (Λ := AuxNs1460.aux_decl_111 K p) (M := M))^[j] ξ) = aux_sym_2804 ξ := by
  rw [← AuxNs4528.aux_eq_lem_8989 ((AuxNs4528.aux_decl_111 (Λ := AuxNs1460.aux_decl_111 K p) (M := M))^[j] ξ) OnePoint.infty, aux_eq_lem_13029, AuxNs4528.aux_eq_lem_8989]

theorem aux_eq_lem_11389 : (AuxNs1460.aux_decl_111 K p).up j OnePoint.infty = OnePoint.infty := by
  rfl

theorem aux_eq_lem_2871 (a : K) : (AuxNs1460.aux_decl_111 K p).up j (a : OnePoint K) = ((a ^ (p ^ j) : K) : OnePoint K) := by
  simp only [AuxNs1460.up, OnePoint.map_some]
  congr 1
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ, pow_mul]
    exact (AuxNs1460.aux_decl_111 K p).aux_sym_5963 _

end aux_sym_9833.Field.AuxNs6869
