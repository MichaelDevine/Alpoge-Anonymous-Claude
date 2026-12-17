module
public import Proofs.Measure.MeasureZmodFilterLe5
public import Proofs.Measure.MeasureZmodFilterLe37
public import Proofs.Measure.MeasureZmodFilterLe44
import Proofs.Measure.MeasureDistSqrt2
import Proofs.Measure.MeasureZmodDistDefs

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_142
namespace aux_sym_6058
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)]
  [∀ α, NeZero (q α)]

theorem aux_le_lem_7263 {x T a : ℝ} {N : ℕ} (hN : N ≠ 0) (hx : 0 ≤ x) (hT : 1 ≤ T) (h_step_14262 : x ^ N ≤ T)
    (ha : (N : ℝ)⁻¹ ≤ a) : x ≤ T ^ a :=
  calc x = (x ^ N) ^ ((N : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hx hN).symm
    _ ≤ T ^ ((N : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg hx N) h_step_14262 (by positivity)
    _ ≤ T ^ a := Real.rpow_le_rpow_of_exponent_le hT ha

theorem aux_le_lem_5472 (sc : AuxStruct286) : 1 ≤ sc.T := by linarith [sc.aux_sym_5686]

theorem aux_lem_11135 (sc : AuxStruct286) : sc.T ^ (1 / 200 : ℝ) ≤ sc.T :=
  calc sc.T ^ (1 / 200 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (aux_le_lem_5472 sc) (by norm_num)
    _ = sc.T := Real.rpow_one _

theorem aux_le_lem_4871 (hT : aux_sym_7357.auxDef_12108 sc) : 100 ≤ sc.T ^ (1 / 200 : ℝ) := by
  refine aux_le_lem_7263 (N := 200) (by norm_num) (by norm_num) (aux_le_lem_5472 sc) ?_ (by norm_num)
  calc (100 : ℝ) ^ 200 = 10 ^ 400 := by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul]
    _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    _ ≤ sc.T := hT.1

def aux_decl_670 (sc : AuxStruct286) (hT : aux_sym_7357.auxDef_12108 sc) (hΛ : (sc.G ^ 31 / sc.e) ^ 20 ≤ sc.ω.Λ) : AuxStruct286 where
  ω := sc.ω
  n := sc.n
  T := sc.T ^ (1 / 200 : ℝ)
  e := sc.e
  τ := sc.τ
  G := sc.G ^ 31
  lo := sc.lo
  Y := sc.Y
  aux_sym_7862 := sc.aux_sym_7862
  aux_sym_1418 := sc.aux_sym_1418
  log_fld_46 := hT.2.1.trans (Real.rpow_le_rpow_of_exponent_le (aux_le_lem_5472 sc) (by norm_num))
  aux_sym_5686 := aux_le_lem_4871 hT
  aux_sym_10381 := (aux_lem_11135 sc).trans (sc.aux_sym_10381.trans (le_self_pow₀ (by linarith [sc.aux_sym_5686, sc.aux_sym_10381]) (by norm_num)))
  aux_sym_1729 := sc.aux_sym_1729
  aux_sym_2272 := sc.aux_sym_2272.trans (one_div_le_one_div_of_le (by linarith [aux_le_lem_4871 hT]) (aux_lem_11135 sc))
  aux_sym_3445 := sc.aux_sym_3445
  fld_2523 := sc.fld_2523.trans (pow_le_pow_left₀ (div_nonneg sc.aux_sym_1729.le (by linarith [sc.aux_sym_5686]))
    (div_le_div_of_nonneg_left sc.aux_sym_1729.le (by linarith [aux_le_lem_4871 hT]) (aux_lem_11135 sc)) 4)
  fld_1990 := hΛ

theorem aux_le_lem_3130 {ce : ℕ} (he : sc.e = (sc.T ^ ce)⁻¹) (hΛ : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ) :
    (sc.G ^ 31 / sc.e) ^ 20 ≤ sc.ω.Λ := by
  have aux_sym_4786 : 0 ≤ sc.T := by linarith [sc.aux_sym_5686]
  have h_step_41509 : 0 ≤ sc.G := by linarith [sc.aux_sym_5686, sc.aux_sym_10381]
  have aux_sym_4939 : 1 ≤ sc.G := by linarith [sc.aux_sym_5686, sc.aux_sym_10381]
  rw [he, div_inv_eq_mul]
  calc (sc.G ^ 31 * sc.T ^ ce) ^ 20 ≤ (sc.G ^ 31 * sc.G ^ ce) ^ 20 :=
        pow_le_pow_left₀ (mul_nonneg (pow_nonneg h_step_41509 _) (pow_nonneg aux_sym_4786 _))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ aux_sym_4786 sc.aux_sym_10381 ce) (pow_nonneg h_step_41509 _)) 20
    _ = sc.G ^ (620 + 20 * ce) := by ring
    _ ≤ sc.G ^ (10000 + 20 * ce) := pow_le_pow_right₀ aux_sym_4939 (by omega)
    _ ≤ sc.ω.Λ := hΛ

theorem of_log_lem_9 (hT : aux_sym_7357.auxDef_12108 sc) (hΛ : (sc.G ^ 31 / sc.e) ^ 20 ≤ sc.ω.Λ) {Z : ℝ} (aux_sym_5944 : 100 ≤ Z)
    (hZT : Z ^ 1000000 ≤ sc.T) (h_step_55190 : sc.n * Real.log sc.Y ≤ Z) : aux_sym_7357.auxDef_12108 (aux_decl_670 sc hT hΛ) := by
  have aux_sym_9572 := aux_le_lem_5472 sc
  have aux_sym_4786 : 0 ≤ sc.T := by linarith
  refine ⟨?_, ?_, ?_⟩
  · show (10 : ℝ) ^ 5000 ≤ sc.T ^ (1 / 200 : ℝ)
    calc (10 : ℝ) ^ 5000 ≤ Z ^ 5000 := pow_le_pow_left₀ (by norm_num) (by linarith) 5000
      _ ≤ sc.T ^ (1 / 200 : ℝ) := aux_le_lem_7263 (N := 200) (by norm_num) (by positivity) aux_sym_9572
          (by rw [← pow_mul]; exact hZT) (by norm_num)
  · show sc.n * Real.log sc.Y ≤ (sc.T ^ (1 / 200 : ℝ)) ^ (1 / 1000 : ℝ)
    rw [← Real.rpow_mul aux_sym_4786]
    exact h_step_55190.trans (aux_le_lem_7263 (N := 1000000) (by norm_num) (by linarith) aux_sym_9572 hZT (by norm_num))
  · show sc.e ≤ (sc.T ^ (1 / 200 : ℝ)) ^ (-20 : ℝ)
    rw [← Real.rpow_mul aux_sym_4786]
    exact hT.2.2.trans (Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num))

theorem aux_le_lem_653 (hT : aux_sym_7357.auxDef_12108 sc) (hΛ : (sc.G ^ 31 / sc.e) ^ 20 ≤ sc.ω.Λ) {Z : ℝ} (aux_sym_5944 : 0 ≤ Z)
    (hZT : Z ^ 1000000 ≤ sc.T) {x : ℝ} (hx : x ≤ Z) : x ≤ (aux_decl_670 sc hT hΛ).T ^ (1 / 1000 : ℝ) := by
  show x ≤ (sc.T ^ (1 / 200 : ℝ)) ^ (1 / 1000 : ℝ)
  rw [← Real.rpow_mul (by linarith [sc.aux_sym_5686])]
  exact hx.trans (aux_le_lem_7263 (N := 1000000) (by norm_num) aux_sym_5944 (aux_le_lem_5472 sc) hZT (by norm_num))

theorem aux_le_lem_4064 (hT : aux_sym_7357.auxDef_12108 sc) (hΛ : (sc.G ^ 31 / sc.e) ^ 20 ≤ sc.ω.Λ) {o : ℝ}
    (ho : o ≤ sc.T ^ (-(1 / 400 : ℝ))) : o ≤ (aux_decl_670 sc hT hΛ).T ^ (-(1 / 2 : ℝ)) := by
  show o ≤ (sc.T ^ (1 / 200 : ℝ)) ^ (-(1 / 2 : ℝ))
  rw [← Real.rpow_mul (by linarith [sc.aux_sym_5686])]
  convert ho using 2
  norm_num

theorem aux_le_lem_10070 (hT : aux_sym_7357.auxDef_12108 sc) (hΛ : (sc.G ^ 31 / sc.e) ^ 20 ≤ sc.ω.Λ) :
    aux_sym_7357.aux_decl_302 (aux_decl_670 sc hT hΛ) 1 ≤ aux_sym_7357.aux_decl_302 sc 6 := by
  unfold aux_sym_7357.aux_decl_302
  show (sc.T ^ (1 / 200 : ℝ)) ^ (-((1 / 3 : ℝ) ^ 1)) ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 6))
  rw [← Real.rpow_mul (by linarith [sc.aux_sym_5686])]
  exact Real.rpow_le_rpow_of_exponent_le (aux_le_lem_5472 sc) (by norm_num)

theorem aux_le_lem_3908 (hT : aux_sym_7357.auxDef_12108 sc) (hΛ : (sc.G ^ 31 / sc.e) ^ 20 ≤ sc.ω.Λ) :
    sc.G ^ 5 ≤ (aux_decl_670 sc hT hΛ).G :=
  pow_le_pow_right₀ (by linarith [sc.aux_sym_5686, sc.aux_sym_10381]) (by norm_num)

theorem aux_le_lem_9913 (hT : aux_sym_7357.auxDef_12108 sc) (h_step_36391 : (sc.G ^ 31 / sc.e) ^ 20 ≤ sc.ω.Λ) {ce : ℕ}
    (hΛ : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ) :
    ((aux_decl_670 sc hT h_step_36391).G * (aux_decl_670 sc hT h_step_36391).T) ^ 280 ≤ (aux_decl_670 sc hT h_step_36391).ω.Λ := by
  show (sc.G ^ 31 * sc.T ^ (1 / 200 : ℝ)) ^ 280 ≤ sc.ω.Λ
  have h_step_41509 : 0 ≤ sc.G := by linarith [sc.aux_sym_5686, sc.aux_sym_10381]
  have aux_sym_4939 : 1 ≤ sc.G := by linarith [sc.aux_sym_5686, sc.aux_sym_10381]
  calc (sc.G ^ 31 * sc.T ^ (1 / 200 : ℝ)) ^ 280 ≤ (sc.G ^ 31 * sc.G) ^ 280 :=
        pow_le_pow_left₀ (mul_nonneg (pow_nonneg h_step_41509 _) (Real.rpow_nonneg (by linarith [sc.aux_sym_5686]) _))
          (mul_le_mul_of_nonneg_left ((aux_lem_11135 sc).trans sc.aux_sym_10381) (pow_nonneg h_step_41509 _)) 280
    _ = sc.G ^ 8960 := by ring
    _ ≤ sc.G ^ (10000 + 20 * ce) := pow_le_pow_right₀ aux_sym_4939 (by omega)
    _ ≤ sc.ω.Λ := hΛ

theorem aux_decl_44 (hT : aux_sym_7357.auxDef_12108 sc) {ce : ℕ} (he : sc.e = (sc.T ^ ce)⁻¹)
    (hΛ : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ) {Z : ℝ} (aux_sym_5944 : 100 ≤ Z) (hZT : Z ^ 1000000 ≤ sc.T)
    (h_step_55190 : sc.n * Real.log sc.Y ≤ Z) {τ' : ℝ} (hτ : 0 < τ') (h_step_52148 : τ' ≤ sc.τ) (h_step_34771 : (Fintype.card σ : ℝ) ≤ Z)
    (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α) (hlq : ∀ α, Real.log (q α) ≤ Z)
    (hQ : ∀ α, (q α : ℝ) ≤ τ' * Q α) (h_step_28002 : ∀ α, Real.log (Q α) ≤ Z)
    {ξ : AuxStruct302 w (∀ α, ZMod (Q α))} {y : AuxStruct302 w (∀ α, ZMod (q α))} {δ ε : ℝ} (hle : Le zmodDef_292 ξ y δ)
    {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 400 : ℝ))) (h_step_25288 : AuxNs207.AuxNs243 ξ (sc.G ^ 5) (sc.G ^ 31) o)
    (hyR : AuxNs207.AuxNs243 y (sc.G ^ 5) (sc.G ^ 31) o)
    {h_step_31493 yp : ∀ P : Nat.Primes, (aux_sym_1797 → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h_step_45840 : ∀ P, Eqv (h_step_31493 P)) (h_step_40408 : ∀ P, Eqv (yp P)) (hξ : auxDef_258 sc τ' ξ h_step_31493 ε) (hy : auxDef_258 sc τ' y yp ε) :
    sc.ω.AuxNs6603 (2 * ε + aux_sym_7357.aux_decl_302 sc 6) fun P => distDef_23 (δ + 4 * ε + 4 * o + aux_sym_7357.aux_decl_302 sc 6) (h_step_31493 P) (yp P) := by
  have h_step_36391 := aux_le_lem_3130 he hΛ
  have h_step_1054 : 0 ≤ Z := by linarith
  have h_step_1806 := aux_le_lem_10070 hT h_step_36391
  have hD := aux_lem_29449 (sc := aux_decl_670 sc hT h_step_36391) (of_log_lem_9 hT h_step_36391 aux_sym_5944 hZT h_step_55190) hτ h_step_52148
    (aux_le_lem_653 hT h_step_36391 h_step_1054 hZT h_step_34771) hq (fun α => aux_le_lem_653 hT h_step_36391 h_step_1054 hZT (hlq α)) hQ
    (fun α => aux_le_lem_653 hT h_step_36391 h_step_1054 hZT (h_step_28002 α)) hle (aux_le_lem_4064 hT h_step_36391 ho)
    (AuxNs207.aux_lem_32701 h_step_25288 (aux_le_lem_3908 hT h_step_36391) le_rfl le_rfl)
    (AuxNs207.aux_lem_32701 hyR (aux_le_lem_3908 hT h_step_36391) le_rfl le_rfl) h_step_45840 h_step_40408 hξ hy
  refine AuxNs26.AuxNs6603.mono sc.ω hD (by linarith) fun P _ hP => ?_
  intro E E' hE
  exact (hP E E' hE).trans (by linarith)

theorem finset_of_zmod_log_lem_2 (hT : aux_sym_7357.auxDef_12108 sc) {ce : ℕ} (he : sc.e = (sc.T ^ ce)⁻¹)
    (hΛ : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ) {Z : ℝ} (aux_sym_5944 : 100 ≤ Z) (hZT : Z ^ 1000000 ≤ sc.T)
    (h_step_55190 : sc.n * Real.log sc.Y ≤ Z) {τ' : ℝ} (hτ : 0 < τ') (h_step_52148 : τ' ≤ sc.τ) (h_step_34771 : (Fintype.card σ : ℝ) ≤ Z)
    (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α) (hlq : ∀ α, Real.log (q α) ≤ Z)
    (hQ : ∀ α, (q α : ℝ) ≤ τ' * Q α) (h_step_28002 : ∀ α, Real.log (Q α) ≤ Z)
    {ξ : AuxStruct302 w (∀ α, ZMod (Q α))} {y : AuxStruct302 w (∀ α, ZMod (q α))} (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ Z)
    {δ ε : ℝ} (hle : Le zmodDef_292 ξ (AuxStruct302.auxDef_12680 (AuxStruct302.aux_decl_151 fun _ : σ => AuxStruct302.aux_sym_8746 θ) y) δ)
    {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 400 : ℝ))) (h_step_25288 : AuxNs207.AuxNs243 ξ (sc.G ^ 5) (sc.G ^ 31) o)
    (hyR : AuxNs207.AuxNs243 y (sc.G ^ 5) (sc.G ^ 31) o)
    {h_step_31493 yp : ∀ P : Nat.Primes, (aux_sym_1797 → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h_step_45840 : ∀ P, Eqv (h_step_31493 P)) (h_step_40408 : ∀ P, Eqv (yp P)) (hξ : auxDef_258 sc τ' ξ h_step_31493 ε) (hy : auxDef_258 sc τ' y yp ε) :
    sc.ω.AuxNs6603 (2 * ε + aux_sym_7357.aux_decl_302 sc 6) fun P => distDef_23 (δ + 4 * ε + 4 * o + aux_sym_7357.aux_decl_302 sc 6) (h_step_31493 P)
      (fun E => aux_sym_4518 Finset.univ (fun α => θ • aux_sym_9505 (w.core P).W' fun o => E o α) ⊞₂ yp P E) := by
  have h_step_36391 := aux_le_lem_3130 he hΛ
  have h_step_1054 : 0 ≤ Z := by linarith
  have h_step_1806 := aux_le_lem_10070 hT h_step_36391
  have hD := finset_of_zmod_log_lem_3 (sc := aux_decl_670 sc hT h_step_36391) (of_log_lem_9 hT h_step_36391 aux_sym_5944 hZT h_step_55190) hτ h_step_52148
    (aux_le_lem_653 hT h_step_36391 h_step_1054 hZT h_step_34771) hq (fun α => aux_le_lem_653 hT h_step_36391 h_step_1054 hZT (hlq α)) hQ
    (fun α => aux_le_lem_653 hT h_step_36391 h_step_1054 hZT (h_step_28002 α)) θ (aux_le_lem_653 hT h_step_36391 h_step_1054 hZT hθ) hle (aux_le_lem_4064 hT h_step_36391 ho)
    (AuxNs207.aux_lem_32701 h_step_25288 (aux_le_lem_3908 hT h_step_36391) le_rfl le_rfl)
    (AuxNs207.aux_lem_32701 hyR (aux_le_lem_3908 hT h_step_36391) le_rfl le_rfl) h_step_45840 h_step_40408 hξ hy
  refine AuxNs26.AuxNs6603.mono sc.ω hD (by linarith) fun P _ hP => ?_
  intro E E' hE
  exact (hP E E' hE).trans (by linarith)

theorem up (hT : aux_sym_7357.auxDef_12108 sc) {ce : ℕ} (he : sc.e = (sc.T ^ ce)⁻¹)
    (hΛ : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ) {Z : ℝ} (aux_sym_5944 : 100 ≤ Z) (hZT : Z ^ 1000000 ≤ sc.T)
    (h_step_55190 : sc.n * Real.log sc.Y ≤ Z) {τ' : ℝ} (hτ : 0 < τ') (h_step_52148 : τ' ≤ sc.τ) (h_step_34771 : (Fintype.card σ : ℝ) ≤ Z)
    (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α) (hlq : ∀ α, Real.log (q α) ≤ Z)
    (hQ : ∀ α, (q α : ℝ) ≤ τ' * Q α) (h_step_28002 : ∀ α, Real.log (Q α) ≤ Z)
    {ξ : AuxStruct302 w (∀ α, ZMod (Q α))} {y : AuxStruct302 w (∀ α, ZMod (q α))} {δ ε : ℝ} (hε : ε ≤ 1 / 10)
    {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 400 : ℝ))) (h_step_25288 : AuxNs207.AuxNs243 ξ (sc.G ^ 5) (sc.G ^ 31) o)
    (hyR : AuxNs207.AuxNs243 y (sc.G ^ 5) (sc.G ^ 31) o)
    {h_step_31493 yp : ∀ P : Nat.Primes, (aux_sym_1797 → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h_step_45840 : ∀ P, Eqv (h_step_31493 P)) (h_step_40408 : ∀ P, Eqv (yp P)) (hξ : auxDef_258 sc τ' ξ h_step_31493 ε) (hy : auxDef_258 sc τ' y yp ε)
    (hD : sc.ω.AuxNs6603 (1 / 4) fun P => distDef_23 δ (h_step_31493 P) (yp P)) :
    Le zmodDef_292 ξ y (δ + 4 * ε + 4 * o + aux_sym_7357.aux_decl_302 sc 6) := by
  have h_step_36391 := aux_le_lem_3130 he hΛ
  have h_step_1054 : 0 ≤ Z := by linarith
  have h_step_1806 := aux_le_lem_10070 hT h_step_36391
  have hU := of_zmod_log_lem (sc := aux_decl_670 sc hT h_step_36391) (of_log_lem_9 hT h_step_36391 aux_sym_5944 hZT h_step_55190) hτ h_step_52148
    (aux_le_lem_653 hT h_step_36391 h_step_1054 hZT h_step_34771) hq (fun α => aux_le_lem_653 hT h_step_36391 h_step_1054 hZT (hlq α)) hQ
    (fun α => aux_le_lem_653 hT h_step_36391 h_step_1054 hZT (h_step_28002 α)) hε (aux_le_lem_4064 hT h_step_36391 ho)
    (AuxNs207.aux_lem_32701 h_step_25288 (aux_le_lem_3908 hT h_step_36391) le_rfl le_rfl)
    (AuxNs207.aux_lem_32701 hyR (aux_le_lem_3908 hT h_step_36391) le_rfl le_rfl) h_step_45840 h_step_40408 hξ hy hD
  exact AuxNs207.aux_lem_29511 hU (by linarith)

theorem zmod_le_of_log_card_lem (hT : aux_sym_7357.auxDef_12108 sc) {ce : ℕ} (he : sc.e = (sc.T ^ ce)⁻¹)
    (hΛ : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ) {Z : ℝ} (aux_sym_5944 : 100 ≤ Z) (hZT : Z ^ 1000000 ≤ sc.T)
    (h_step_55190 : sc.n * Real.log sc.Y ≤ Z) {τ' : ℝ} (hτ : 0 < τ') (h_step_52148 : τ' ≤ sc.τ) (h_step_34771 : (Fintype.card σ : ℝ) ≤ Z)
    (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α) (hlq : ∀ α, Real.log (q α) ≤ Z)
    {y : AuxStruct302 w (∀ α, ZMod (q α))} {ε o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 400 : ℝ)))
    (hyR : AuxNs207.AuxNs243 y (sc.G ^ 5) (sc.G ^ 31) o)
    {yp : ∀ P : Nat.Primes, (aux_sym_1797 → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F} (h_step_40408 : ∀ P, Eqv (yp P))
    (hy : auxDef_258 sc τ' y yp ε) :
    sc.ω.AuxNs6603 (ε + aux_sym_7357.aux_decl_302 sc 6) fun P =>
      ∀ E : aux_sym_1797 → σ → ZMod ((P : ℕ) ^ sc.n), AuxNs2909 E → aux_sym_2804 (aux_sym_10645 (yp P E)) ≤ ε + 4 * o + aux_sym_7357.aux_decl_302 sc 6 := by
  have h_step_36391 := aux_le_lem_3130 he hΛ
  have h_step_1054 : 0 ≤ Z := by linarith
  have h_step_1806 := aux_le_lem_10070 hT h_step_36391
  have hN := zmod_le_of_log_card_lem_2 (sc := aux_decl_670 sc hT h_step_36391) (of_log_lem_9 hT h_step_36391 aux_sym_5944 hZT h_step_55190)
    (aux_le_lem_9913 hT h_step_36391 hΛ) hτ h_step_52148
    (aux_le_lem_653 hT h_step_36391 h_step_1054 hZT h_step_34771) hq (fun α => aux_le_lem_653 hT h_step_36391 h_step_1054 hZT (hlq α)) (aux_le_lem_4064 hT h_step_36391 ho)
    (AuxNs207.aux_lem_32701 hyR (aux_le_lem_3908 hT h_step_36391) le_rfl le_rfl) h_step_40408 hy
  refine AuxNs26.AuxNs6603.mono sc.ω hN (by linarith) fun P _ hP E hE => ?_
  exact (hP E hE).trans (by linarith)

end aux_sym_6058
end aux_sym_10207.aux_sym_142
