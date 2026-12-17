module
public import Proofs.Measure.MeasurePolyMatrixDefs5
import Proofs.Polynomial.PolyMatrixDet58
import Proofs.Polynomial.PolyMatrixDetEq25

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

namespace AuxStruct29
variable {k : ℕ} (D : AuxStruct29 M k)

private theorem aux_lem_118 (v : Fin k) : Monotone fun j : ℕ => (D.z v).step (D.R v - j) :=
  fun _ _ h => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 h) _)

private theorem i_inf_eq_lem_12 (e : ℕ) :
    D.aux_decl_973 e = ⨅ v, AuxNs2650.aux_sym_118 (D.g v) (fun j : ℕ => (D.z v).step (D.R v - j)) e := rfl

theorem i_inf_eq_lem_3 (e : ℕ) : D.aux_decl_973 e = ⨅ v, (aux_sym_640 (D.z v) (D.R v)).aux_sym_254 (matrixDef_76 (D.g v) (2 * D.R v) e) := by
  rw [i_inf_eq_lem_12]
  refine iInf_congr fun v => AuxNs2650.eq_of_det_lem_38 (D.det v) (D.aux_lem_118 v) ?_ e
  rw [← (D.int v).2.1]
  congr 1
  push_cast
  ring

theorem aux_lem_7951 : AuxStruct302.AuxNs387 D.aux_decl_973 := fun α β e =>
  le_iInf fun v => (AuxStruct26.Sub.aux_lem_91 _ (iInf_le _ v)).trans (AuxNs2650.of_det_lem_21 (D.det v) (D.aux_lem_118 v) α β e)

private theorem aux_eq_lem_6002 {α β : K} (h : ∀ v, D.g v 0 0 * β - D.g v 0 1 * α ≠ 0) (e : ℕ) :
    (D.aux_decl_973 (e + 1)).aux_sym_254 (auxDef_4167 α β e) = D.aux_decl_973 e := by
  rw [i_inf_eq_lem_12, i_inf_eq_lem_12, aux_sym_3844.i_inf_eq_lem]
  exact iInf_congr fun v => AuxNs2650.eq_of_det_lem_4 (D.det v) (D.aux_lem_118 v) (h v) e

theorem aux_eq_lem_15587 {α β : K} (h : D.aux_sym_10349 (β, -α)) (e : ℕ) : (D.aux_decl_973 (e + 1)).aux_sym_254 (auxDef_4167 α β e) = D.aux_decl_973 e :=
  D.aux_eq_lem_6002 (fun v h0 => h.2 v (by simp only [aux_sym_378]; linear_combination h0)) e

private theorem aux_eq_lem_10123 {p : K × K} (hp : D.aux_sym_10349 p) (e : ℕ) :
    (D.aux_decl_973 (e + 1)).aux_sym_254 (auxDef_4167 p.2 (-p.1) e) = D.aux_decl_973 e :=
  D.aux_eq_lem_6002 (fun v h0 => hp.2 v (by simp only [aux_sym_378]; linear_combination -h0)) e

private theorem sum_eq_lem_887 : 2 * D.aux_sym_5734 = ∑ v, 2 * D.R v := by rw [aux_sym_5734, Finset.mul_sum]

private theorem poly_le_lem_166 : D.aux_sym_6066.natDegree ≤ 2 * D.aux_sym_5734 := by
  rw [sum_eq_lem_887]
  exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ => AuxNs1672.poly_le_of_matrix_lem_3 _ _ _)

private theorem aux_eq_lem_3305 (e : ℕ) : AuxStruct26.Sub.aux_sym_254 (M := M.toAuxStruct26) (polyMatrixCoeffDef_3 D.aux_sym_6066 e (e + 2 * D.aux_sym_5734)) ⊥ = ⊥ :=
  eq_of_poly_lem_5 (AuxNs777.prod_ne_zero_lem (fun v => 2 * D.R v) D.det) e _ D.poly_le_lem_166

private theorem aux_eq_lem_4068 (e : ℕ) :
    AuxStruct26.Sub.map (M := M.toAuxStruct26) (AuxNs777.matrixDef_236 D.g (fun v => 2 * D.R v) (e + 2 * D.aux_sym_5734)) ⊤ = ⊤ ∧
      AuxStruct26.Sub.aux_sym_254 (M := M.toAuxStruct26) (AuxNs777.matrixDef_236 D.g (fun v => 2 * D.R v) (e + 2 * D.aux_sym_5734)) ⊥ =
        AuxStruct26.Sub.map (polyMatrixCoeffDef_3 D.aux_sym_6066 e (e + 2 * D.aux_sym_5734)) ⊤ := by
  rw [sum_eq_lem_887]
  exact matrix_sum_of_det_lem D.g D.det D.aux_sym_6434 _ e

private theorem aux_eq_lem_13129 (e : ℕ) : D.aux_decl_973 e = (AuxNs777.auxDef_13574 (fun v => 2 * D.R v) fun v =>
    aux_sym_640 (D.z v) (D.R v)).aux_sym_254 (AuxNs777.matrixDef_236 D.g (fun v => 2 * D.R v) e) := by
  rw [AuxNs777.i_inf_eq_lem_7, i_inf_eq_lem_3]

theorem aux_le_lem_5320 (e : ℕ) :
    AuxStruct26.Sub.map (M := M.toAuxStruct26) (polyMatrixCoeffDef_3 D.aux_sym_6066 e (e + 2 * D.aux_sym_5734)) ⊤ ≤ D.aux_decl_973 (e + 2 * D.aux_sym_5734) := by
  rw [← (D.aux_eq_lem_4068 e).2, aux_eq_lem_13129]
  exact AuxStruct26.Sub.aux_lem_427 _ bot_le

private theorem aux_eq_lem_1767 (e : ℕ) : (D.aux_decl_973 (e + 2 * D.aux_sym_5734)).aux_sym_254 (polyMatrixCoeffDef_3 D.aux_sym_6066 e (e + 2 * D.aux_sym_5734)) = ⊤ :=
  eq_top_iff.2 (AuxStruct26.Sub.iff_of_matrix_lem_7.1 (D.aux_le_lem_5320 e))

private theorem aux_lem_19101 (p : K × K) (A : M.Sub (Fin 0)) : A.map (aux_sym_8762 p 0) = ⊥ := by
  rw [AuxStruct26.Sub.aux_eq_lem_13290 A ⊥, AuxStruct26.Sub.eq_of_matrix_lem_14]

theorem sum_eq_lem_808 (e : ℕ) :
    aux_sym_3844.aux_sym_6360 (D.aux_decl_973 (e + 2 * D.aux_sym_5734)) = e * M.aux_sym_127 + ∑ v, ((D.z v).aux_sym_181 + D.R v * M.aux_sym_127) := by
  rw [AuxNs777.eq_of_matrix_lem_145 (D.aux_eq_lem_3305 e) (D.aux_eq_lem_4068 e).2, aux_eq_lem_1767, aux_sym_3844.aux_eq_lem_930,
    aux_eq_lem_13129, AuxStruct26.Sub.aux_eq_lem_36, (D.aux_eq_lem_4068 e).1, top_inf_eq, AuxNs777.sum_eq_lem_476, Fintype.card_fin, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [aux_sym_640, sum_eq_lem_866, (D.int v).aux_sym_5814]
  exact Fin.sum_univ_eq_sum_range (fun i => aux_sym_3844.aux_sym_6360 ((D.z v).step (D.R v - i))) _

private theorem aux_eq_lem_16606 {e : ℕ} (he : 2 * D.aux_sym_5734 < e) : D.aux_sym_7793 e = M.aux_sym_127 := by
  obtain ⟨n, rfl⟩ : ∃ n, e = n + 1 + 2 * D.aux_sym_5734 := ⟨e - 1 - 2 * D.aux_sym_5734, by omega⟩
  rw [aux_sym_7793, show n + 1 + 2 * D.aux_sym_5734 - 1 = n + 2 * D.aux_sym_5734 by omega, sum_eq_lem_808, sum_eq_lem_808]
  push_cast
  ring

theorem aux_eq_lem_6395 {p : K × K} (hp : D.aux_sym_10349 p) (e : ℕ) :
    aux_sym_3844.aux_sym_6360 (M := M) ((D.aux_decl_973 e).map (aux_sym_8762 p e)) = D.aux_sym_7793 e := by
  cases e with
  | zero => simp [aux_lem_19101, aux_sym_7793, aux_sym_3844.aux_eq_zero_lem_1398]
  | succ e =>
    rw [aux_sym_7793, AuxNs1519.aux_eq_lem_10335 hp.1 (D.aux_decl_973 (e + 1)), D.aux_eq_lem_10123 hp e, Nat.add_sub_cancel]
    ring

theorem aux_mono_lem_71 {p : K × K} (hp : p ≠ 0) : Monotone fun e => (D.aux_decl_973 e).map (aux_sym_8762 p e) :=
  AuxNs1519.aux_lem_9123 D.aux_lem_7951 hp

theorem aux_eq_lem_4543 {p : K × K} (hp : D.aux_sym_10349 p) {e : ℕ} (he : 2 * D.aux_sym_5734 < e) : (D.aux_decl_973 e).map (aux_sym_8762 p e) = ⊤ :=
  aux_sym_3844.aux_eq_lem_8229 le_top (by simp [D.aux_eq_lem_6395 hp, D.aux_eq_lem_16606 he, aux_sym_3844.aux_eq_lem_930])

private theorem aux_lem_25618 : Antitone D.aux_sym_204 := fun a b h =>
  Int.toNat_le_toNat (by have := Int.ceil_mono h; omega)

private theorem aux_eq_lem_10469 (a : ℝ) : ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, D.aux_sym_204 s = D.aux_sym_204 a :=
  ⟨a - (⌈a⌉ - 1), by linarith [Int.ceil_lt_add_one a], fun s hs => by
    have h : ⌈s⌉ = ⌈a⌉ := Int.ceil_eq_iff.2 ⟨by linarith [hs.1], hs.2.trans (Int.le_ceil a)⟩
    simp only [aux_sym_204, h]⟩

private theorem aux_lt_lem_1182 : 2 * D.aux_sym_5734 < D.aux_sym_204 (-D.aux_sym_5734) := by
  simp only [aux_sym_204, Int.ceil_neg, Int.floor_natCast]
  omega

private theorem aux_eq_zero_lem_1748 : D.aux_sym_204 (D.aux_sym_5734 + 1) = 0 := by
  simp [aux_sym_204]

theorem aux_lem_22575 (p : K × K) (hp : D.aux_sym_10349 p) : AuxNs639 fun a => (D.aux_decl_973 (D.aux_sym_204 a)).map (aux_sym_8762 p _) :=
  AuxNs639.aux_lem_250 (fun _ _ h => D.aux_mono_lem_71 hp.1 (D.aux_lem_25618 h))
    (fun a => (D.aux_eq_lem_10469 a).imp fun _ ⟨hε, h⟩ => ⟨hε, fun s hs => by rw [h s hs]⟩)
    ⟨-D.aux_sym_5734, D.aux_eq_lem_4543 hp D.aux_lt_lem_1182⟩ ⟨D.aux_sym_5734 + 1, D.aux_eq_zero_lem_1748 ▸ aux_lem_19101 p _⟩
open Classical in
def aux_sym_347 (p : K × K) : M.F := if hp : D.aux_sym_10349 p then (D.aux_lem_22575 p hp).aux_sym_4638 else 0
theorem aux_eq_lem_9223 {p : K × K} (hp : D.aux_sym_10349 p) (a : ℝ) : (D.aux_sym_347 p).step a = (D.aux_decl_973 (D.aux_sym_204 a)).map (aux_sym_8762 p _) := by
  simp [aux_sym_347, hp]

theorem aux_eq_lem_11493 (e : ℕ) : D.aux_decl_813 e e = D.aux_decl_973 e := AuxNs2650.aux_lem_17713 _
theorem aux_le_lem_6530 {e e' : ℕ} (h : e ≤ e') : D.aux_decl_813 e e' ≤ D.aux_decl_973 e' :=
  AuxNs2650.aux_le_lem_10155 D.aux_lem_7951 h

private theorem aux_eq_lem_15659 {p : K × K} (hp : p ≠ 0) {e e' : ℕ} (h : e ≤ e') :
    (D.aux_decl_813 e e').map (aux_sym_8762 p e') = (D.aux_decl_973 e).map (aux_sym_8762 p e) := AuxNs2650.aux_eq_lem_6880 hp h

private theorem aux_ne_zero_lem_1165 {p : K × K} (hp : D.aux_sym_10349 p) : AuxNs1672.val p (2 * D.aux_sym_5734) D.aux_sym_6066 ≠ 0 := by
  have key : ∀ s : Finset (Fin k), AuxNs1672.val p (∑ v ∈ s, 2 * D.R v)
      (∏ v ∈ s, polyMatrixDef_9 (D.g v) 0 ^ (2 * D.R v)) = ∏ v ∈ s, D.aux_sym_378 v p ^ (2 * D.R v) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [AuxNs1672.sum_lem_207]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha, AuxNs1672.aux_lem_585 p
        (AuxNs1672.poly_le_of_matrix_lem_3 _ _ _) ((natDegree_prod_le _ _).trans
          (Finset.sum_le_sum fun v _ => AuxNs1672.poly_le_of_matrix_lem_3 _ _ _)), ih,
        AuxNs1672.eq_of_matrix_lem_947]; rfl
  rw [sum_eq_lem_887, aux_sym_6066, key]
  exact Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (hp.2 v)

private theorem aux_le_lem_6913 (e : ℕ) {e' : ℕ} (h : e' ≠ 0) : min e (2 * D.aux_sym_5734 + 1) ≤ e' + 2 * D.aux_sym_5734 := by
  omega

private theorem aux_le_lem_7958 {p : K × K} (hp : D.aux_sym_10349 p) (e e' : ℕ) :
    (D.aux_sym_10797 e e').map (aux_sym_8762 p e') ≤ (D.aux_decl_973 e).map (aux_sym_8762 p e) := by
  rcases Nat.eq_zero_or_pos e' with rfl | h
  · exact (aux_lem_19101 p _).trans_le bot_le
  dsimp only [aux_sym_10797]
  rw [← AuxStruct26.Sub.eq_of_matrix_lem_555 (D.aux_ne_zero_lem_1165 hp).isUnit (aux_sym_8762 p e'),
    ← AuxNs2650.eq_of_poly_lem_177 p D.poly_le_lem_166 (e := e') (e' := e' + 2 * D.aux_sym_5734) rfl, ← AuxStruct26.Sub.aux_eq_lem_195]
  refine (AuxStruct26.Sub.aux_lem_91 _ (AuxStruct26.Sub.le_of_matrix_lem_3 _ _)).trans ?_
  rw [D.aux_eq_lem_15659 hp.1 (D.aux_le_lem_6913 e h.ne')]
  exact D.aux_mono_lem_71 hp.1 (min_le_left _ _)

private theorem aux_lem_3736 (α β : K) (e : ℕ) : polyMatrixCoeffDef_3 D.aux_sym_6066 (e + 1) (e + 2 * D.aux_sym_5734 + 1) * auxDef_4167 α β e =
    auxDef_4167 α β (e + 2 * D.aux_sym_5734) * polyMatrixCoeffDef_3 D.aux_sym_6066 e (e + 2 * D.aux_sym_5734) := by
  have := D.poly_le_lem_166
  have := AuxNs777.poly_le_lem_183 α β
  rw [aux_sym_1805, aux_sym_1805, AuxNs777.eq_of_poly_lem_68, AuxNs777.eq_of_poly_lem_68, mul_comm D.aux_sym_6066] <;> omega

variable [Infinite K]

set_option linter.unusedSectionVars false in
theorem aux_mono_lem_143 : Monotone D.aux_sym_10797 := fun e e₂ h e' => by
  rcases Nat.eq_zero_or_pos e' with rfl | aux_sym_7719
  · exact (AuxStruct26.Sub.aux_eq_lem_13290 _ _).le
  have h₁ := min_le_min_right (2 * D.aux_sym_5734 + 1) h
  exact AuxStruct26.Sub.aux_lem_427 _ ((AuxNs2650.aux_le_lem_9285 h₁ (D.aux_le_lem_6913 e₂ aux_sym_7719.ne')).trans
    (AuxNs2650.aux_le_lem_24 (D.aux_le_lem_6530 h₁) _))

set_option linter.unusedSectionVars false in
theorem aux_eq_lem_9561 (e' : ℕ) : D.aux_sym_10797 0 e' = ⊥ := by
  dsimp only [aux_sym_10797]
  rw [Nat.zero_min]
  simp only [aux_decl_813, AuxStruct26.Sub.aux_eq_lem_13290 (D.aux_decl_973 0) ⊥, AuxStruct26.Sub.eq_of_matrix_lem_14, iSup_bot, D.aux_eq_lem_3305]

set_option linter.unusedSectionVars false in
theorem aux_lem_23312 {𝒰 : Set (M.Sub Unit)} (h : ∀ v a, AuxStruct26.AuxNs457 𝒰 Unit ((D.z v).step a)) (e e' : ℕ) :
    AuxStruct26.AuxNs457 𝒰 (Fin e') (D.aux_sym_10797 e e') ∧ AuxStruct26.AuxNs457 𝒰 (Fin e') (D.aux_decl_973 e') := by
  have hG : ∀ n, AuxStruct26.AuxNs457 𝒰 (Fin n) (D.aux_decl_973 n) := fun n =>
    AuxNs2650.i_inf_lem_4 fun v => .map _ (AuxNs2650.i_inf_lem_4 fun j => .comap _ (h v _))
  exact ⟨.comap _ (AuxNs2650.i_sup_lem_4 fun i => .map _ (hG _)), hG e'⟩


private theorem aux_lem_23348 {α β : K} (h : (α, β) ≠ 0) : ∃ p, D.aux_sym_10349 p ∧ α * p.1 + β * p.2 ≠ 0 := by
  have aux_sym_6589 : ∀ v, (D.g v 0 0, D.g v 0 1) ≠ 0 := fun v h0 => D.det v (by simp_all [Matrix.det_fin_two])
  obtain ⟨s, hs, hs'⟩ := ((AuxNs1519.eventually_ne_zero_lem_5 h).and
    (Filter.eventually_all.2 fun v => AuxNs1519.eventually_ne_zero_lem_5 (aux_sym_6589 v))).exists
  exact ⟨aux_sym_283 s, ⟨aux_ne_zero_lem_515 s, hs'⟩, hs⟩

private theorem aux_exists_lem_100 : ∃ p, D.aux_sym_10349 p :=
  (D.aux_lem_23348 (α := 1) (β := 0) (by simp)).imp fun _ h => h.1

theorem aux_eq_lem_422 {α β : K} (h : (α, β) ≠ 0) {e e' : ℕ} (he : e ≤ e') :
    D.aux_decl_813 e (e' + 1) ⊓ (D.aux_decl_973 e').map (auxDef_4167 α β e') = (D.aux_decl_813 e e').map (auxDef_4167 α β e') := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le he
  obtain ⟨q, hq, hq'⟩ := D.aux_lem_23348 h
  have hg : (!![α, β; -q.2, q.1]).det ≠ 0 := by simpa [Matrix.det_fin_two_of] using hq'
  have hs : AuxNs777.AuxNs809 D.aux_decl_973 (polyMatrixDef_9 !![α, β; -q.2, q.1] 1) 1 := ⟨AuxNs1672.poly_le_of_matrix_lem_2 _ _, by
    rintro n _ rfl
    rw [show polyMatrixDef_9 !![α, β; -q.2, q.1] 1 = C (-q.2) * X + C q.1 from rfl, ← aux_sym_1805]
    exact D.aux_eq_lem_15587 (by simpa using hq) n⟩
  refine le_antisymm (AuxNs2650.aux_le_lem_5685 hg D.aux_lem_7951 hs e j)
    (le_inf ?_ (AuxStruct26.Sub.aux_lem_91 _ (D.aux_le_lem_6530 he)))
  rw [aux_sym_1805]
  exact AuxNs2650.le_of_poly_lem he (by have := AuxNs777.poly_le_lem_183 α β; omega)

private theorem aux_eq_lem_4471 {α β : K} (h : (α, β) ≠ 0) {e e' : ℕ} (he : e ≤ e') :
    (D.aux_decl_813 e (e' + 1)).aux_sym_254 (auxDef_4167 α β e') ⊓ D.aux_decl_973 e' = D.aux_decl_813 e e' := by
  refine le_antisymm ?_ (le_inf (AuxStruct26.Sub.iff_of_matrix_lem_7.1 (le_inf_iff.1 (D.aux_eq_lem_422 h he).ge).1) (D.aux_le_lem_6530 he))
  have h1 := AuxStruct26.Sub.aux_lem_427 (auxDef_4167 α β e') (D.aux_eq_lem_422 h he).le
  rw [AuxStruct26.Sub.eq_of_matrix_lem_9, AuxStruct26.Sub.aux_eq_lem_126, AuxStruct26.Sub.aux_eq_lem_126, AuxNs1519.aux_eq_lem_16261 h, sup_bot_eq, sup_bot_eq] at h1
  exact h1

private theorem aux_eq_lem_1927 {p : K × K} (hp : D.aux_sym_10349 p) {e e' : ℕ} (he : e ≤ e') :
    (D.aux_decl_813 e (e' + 1)).aux_sym_254 (auxDef_4167 p.2 (-p.1) e') = D.aux_decl_813 e e' := by
  rw [← D.aux_eq_lem_4471 (AuxNs1519.aux_ne_zero_lem_252 hp.1) he, left_eq_inf, ← D.aux_eq_lem_10123 hp e']
  exact AuxStruct26.Sub.aux_lem_427 _ (D.aux_le_lem_6530 (Nat.le_succ_of_le he))

theorem aux_eq_lem_8855 (e j : ℕ) : aux_sym_3844.aux_sym_6360 (D.aux_decl_813 e (e + j)) = aux_sym_3844.aux_sym_6360 (D.aux_decl_973 e) + j * D.aux_sym_7793 e := by
  obtain ⟨p, hp⟩ := D.aux_exists_lem_100
  induction j with
  | zero => simp [aux_eq_lem_11493]
  | succ j ih =>
    rw [← add_assoc, AuxNs1519.aux_eq_lem_10335 hp.1, D.aux_eq_lem_1927 hp (Nat.le_add_right e j), ih,
      D.aux_eq_lem_15659 hp.1 (by omega), D.aux_eq_lem_6395 hp]
    push_cast
    ring

private theorem aux_eq_lem_7123 {e e' : ℕ} (h : e ≤ e') :
    aux_sym_3844.aux_sym_6360 (D.aux_decl_813 e e') = aux_sym_3844.aux_sym_6360 (D.aux_decl_973 e) + (e' - e : ℕ) * D.aux_sym_7793 e := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [aux_eq_lem_8855, Nat.add_sub_cancel_left]

private theorem aux_eq_lem_5492 {e e' : ℕ} (he : 2 * D.aux_sym_5734 < e) (h : e ≤ e') : D.aux_decl_813 e e' = D.aux_decl_973 e' := by
  refine aux_sym_3844.aux_eq_lem_8229 (D.aux_le_lem_6530 h) ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [aux_eq_lem_8855, D.aux_eq_lem_16606 he]
  obtain ⟨n, rfl⟩ : ∃ n, e = n + 2 * D.aux_sym_5734 := ⟨e - 2 * D.aux_sym_5734, by omega⟩
  rw [show n + 2 * D.aux_sym_5734 + j = n + j + 2 * D.aux_sym_5734 by omega, sum_eq_lem_808, sum_eq_lem_808]
  push_cast
  linarith

theorem aux_lem_8564 (e : ℕ) : (D.aux_sym_10797 e).aux_sym_305 := by
  intro α β e' h
  rcases Nat.eq_zero_or_pos e' with rfl | aux_sym_7719
  · exact AuxStruct26.Sub.aux_eq_lem_13290 _ _
  dsimp only [aux_sym_10797]
  rw [show e' + 1 + 2 * D.aux_sym_5734 = e' + 2 * D.aux_sym_5734 + 1 by omega, AuxStruct26.Sub.aux_eq_lem_255, aux_lem_3736, ← AuxStruct26.Sub.aux_eq_lem_255,
    ← D.aux_eq_lem_4471 h (D.aux_le_lem_6913 e aux_sym_7719.ne'), AuxStruct26.Sub.eq_of_matrix_lem_9, aux_eq_lem_1767, inf_top_eq]

theorem aux_eq_lem_7189 {e : ℕ} (he : 2 * D.aux_sym_5734 < e) (e' : ℕ) : D.aux_sym_10797 e e' = ⊤ := by
  rcases Nat.eq_zero_or_pos e' with rfl | aux_sym_7719
  · exact AuxStruct26.Sub.aux_eq_lem_13290 _ _
  dsimp only [aux_sym_10797]
  rw [min_eq_right he, D.aux_eq_lem_5492 (by omega) (by omega), aux_eq_lem_1767]

theorem aux_le_lem_7788 {e e' : ℕ} (h : e ≤ e') : D.aux_decl_813 e e' ≤ D.aux_sym_10797 e e' := by
  refine AuxStruct26.Sub.iff_of_matrix_lem_7.1 ?_
  rcases le_or_gt e (2 * D.aux_sym_5734 + 1) with h2 | h2
  · rw [min_eq_left h2]
    exact AuxNs2650.le_of_poly_lem h (by have := D.poly_le_lem_166; omega)
  · rw [min_eq_right h2.le, D.aux_eq_lem_5492 (e := 2 * D.aux_sym_5734 + 1) (e' := e' + 2 * D.aux_sym_5734) (by omega) (by omega)]
    exact (AuxStruct26.Sub.aux_lem_91 _ le_top).trans (D.aux_le_lem_5320 e')

theorem aux_le_lem_2179 {e e' : ℕ} (h : e' ≤ e) : D.aux_decl_973 e' ≤ D.aux_sym_10797 e e' :=
  (D.aux_eq_lem_11493 e').ge.trans ((D.aux_le_lem_7788 le_rfl).trans (D.aux_mono_lem_143 h e'))

def aux_sym_7152 (e : ℕ) : AuxNs4727 M := ⟨D.aux_sym_10797 e, D.aux_lem_8564 e⟩

theorem aux_eq_lem_3714 (e : ℕ) {p : K × K} (hp : D.aux_sym_10349 p) : (D.aux_sym_7152 e).aux_sym_347 p = (D.aux_decl_973 e).map (aux_sym_8762 p e) :=
  le_antisymm (iSup_le fun e' => D.aux_le_lem_7958 hp e e')
    (le_iSup_of_le e (AuxStruct26.Sub.aux_lem_91 _ (D.aux_le_lem_2179 le_rfl)))

theorem aux_eq_lem_9195 (e : ℕ) : (D.aux_sym_7152 e).aux_sym_332 = D.aux_sym_7793 e := by
  obtain ⟨p, hp⟩ := D.aux_exists_lem_100
  rw [← AuxNs4727.aux_sym_5305 _ hp.1, D.aux_eq_lem_3714 e hp, D.aux_eq_lem_6395 hp]

theorem aux_lem_24474 (e : ℕ) : (D.aux_sym_7152 e).AuxNs586 := by
  have hb : ∀ j, ((e + j : ℕ) : ℝ) * (D.aux_sym_7152 e).aux_sym_332 - aux_sym_3844.aux_sym_6360 ((D.aux_sym_7152 e).b (e + j)) ≤
      e * D.aux_sym_7793 e - aux_sym_3844.aux_sym_6360 (D.aux_decl_973 e) := fun j => by
    have := aux_sym_3844.aux_le_lem_1915 (D.aux_le_lem_7788 (Nat.le_add_right e j))
    rw [aux_eq_lem_8855] at this
    rw [aux_eq_lem_9195]
    show _ - aux_sym_3844.aux_sym_6360 (D.aux_sym_10797 e (e + j)) ≤ _
    push_cast
    linarith
  refine ⟨e * D.aux_sym_7793 e - aux_sym_3844.aux_sym_6360 (D.aux_decl_973 e), ?_⟩
  rintro _ ⟨e', rfl⟩
  rcases le_total e' e with h | h
  · exact (AuxNs4727.aux_mono_lem_150 _ h).trans (hb 0)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    exact hb j

theorem aux_eq_lem_8791 (e : ℕ) {p : K × K} (hp : p ≠ 0) : (D.aux_sym_7152 e).aux_sym_347 p = (D.aux_sym_10797 e e).map (aux_sym_8762 p e) := by
  obtain ⟨q, hq⟩ := D.aux_exists_lem_100
  have hlg : ∀ p : K × K, p ≠ 0 → aux_sym_3844.aux_sym_6360 (M := M) ((D.aux_sym_10797 e e).map (aux_sym_8762 p e)) =
      aux_sym_3844.aux_sym_6360 (D.aux_sym_10797 e e) - aux_sym_3844.aux_sym_6360 (D.aux_sym_10797 e (e - 1)) := fun p hp => by
    cases e with
    | zero => simp [aux_lem_19101, aux_sym_3844.aux_eq_zero_lem_1398]
    | succ e => exact AuxNs4727.aux_sym_9627 (D.aux_sym_7152 (e + 1)) hp e
  have hq' : (D.aux_sym_10797 e e).map (aux_sym_8762 q e) = (D.aux_decl_973 e).map (aux_sym_8762 q e) :=
    le_antisymm (D.aux_le_lem_7958 hq e e) (AuxStruct26.Sub.aux_lem_91 _ (D.aux_le_lem_2179 le_rfl))
  refine (aux_sym_3844.aux_eq_lem_8229 (le_iSup_of_le e le_rfl) ?_).symm
  show aux_sym_3844.aux_sym_6360 ((D.aux_sym_7152 e).aux_sym_347 p) ≤ aux_sym_3844.aux_sym_6360 ((D.aux_sym_10797 e e).map (aux_sym_8762 p e))
  rw [AuxNs4727.aux_sym_5305 _ hp, aux_eq_lem_9195, hlg p hp, ← hlg q hq.1, hq', D.aux_eq_lem_6395 hq]

private theorem eq_of_matrix_lem_628 {g : Matrix (Fin 2) (Fin 2) K} (hoff : D.aux_sym_10349 (aux_sym_1536 g)) {e e' : ℕ} (he : e ≤ e')
    (q : ℕ) : (D.aux_decl_813 e (e' + q)).aux_sym_254 (polyMatrixCoeffDef_3 (polyMatrixDef_9 g 0 ^ q) e' (e' + q)) = D.aux_decl_813 e e' := by
  induction q with
  | zero => simp [AuxNs777.aux_sym_7607, AuxStruct26.Sub.aux_lem_27450]
  | succ q ih =>
    have h := D.aux_eq_lem_1927 hoff (he.trans (Nat.le_add_right e' q))
    simp only [aux_sym_1536, neg_neg] at h
    rw [← add_assoc, pow_succ', ← AuxNs777.eq_of_poly_lem_68 (polyMatrixDef_9 g 0) (e := e') (e' := e' + q)
      (by have := AuxNs1672.poly_le_of_matrix_lem_3 g 0 q; omega), ← AuxStruct26.Sub.aux_eq_lem_255,
      show polyMatrixCoeffDef_3 (polyMatrixDef_9 g 0) (e' + q) (e' + q + 1) = auxDef_4167 (g 0 0) (g 0 1) (e' + q) by rw [aux_sym_1805]; rfl, h, ih]

theorem eq_of_matrix_det_lem_49 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hoff : D.aux_sym_10349 (aux_sym_1536 g)) (e q j : ℕ) (hj : q ≤ j) :
    (D.aux_decl_813 e (e + j)).map (matrixDef_76 g q _) = (D.aux_sym_7152 e).aux_sym_3864 g q := by
  refine aux_sym_3844.aux_eq_lem_8229 ?_ ?_
  · rw [AuxNs777.aux_eq_lem_3824 hg]
    exact le_iSup_of_le (e + j) (AuxStruct26.Sub.aux_lem_91 _ (AuxStruct26.Sub.aux_lem_427 _ (D.aux_le_lem_7788 (Nat.le_add_right e j))))
  obtain ⟨n, hn, aux_sym_9403⟩ : ∃ n, e + j = n + q ∧ e ≤ n := ⟨e + j - q, by omega, by omega⟩
  rw [AuxNs4727.aux_eq_lem_8157 _ hg, aux_eq_lem_9195, hn]
  have h1 := aux_sym_3844.eq_of_matrix_lem_354 (matrixDef_76 g q (n + q)) (D.aux_decl_813 e (n + q))
  rw [AuxNs2650.eq_of_matrix_det_lem_68 hg, inf_comm, ← AuxStruct26.Sub.aux_eq_lem_36, AuxNs777.eq_of_matrix_lem_640 (eq_of_poly_lem_5
    (pow_ne_zero _ (AuxNs1672.ne_zero_of_det_lem hg)) n q (AuxNs1672.poly_le_of_matrix_lem_3 g 0 q)),
    D.eq_of_matrix_lem_628 hoff aux_sym_9403, D.aux_eq_lem_7123 (by omega : e ≤ n + q), D.aux_eq_lem_7123 aux_sym_9403,
    show n + q - e = n - e + q by omega] at h1
  push_cast at h1
  linarith

theorem aux_le_lem_1546 {e : ℕ} {𝔟 : AuxNs4727 M} (h : D.aux_decl_973 e ≤ 𝔟.b e) : D.aux_sym_7152 e ≤ 𝔟 := by
  have key : ∀ E i, E + i = e → D.aux_decl_973 E ≤ 𝔟.b E := by
    rintro E i rfl
    rw [← (AuxNs777.AuxNs809.aux_lem_139 𝔟.sat i).comap_eq E (E + i) rfl]
    exact AuxStruct26.Sub.iff_of_matrix_lem_7.1 ((AuxNs777.aux_le_lem_3670 D.aux_lem_7951 E i i le_rfl).trans h)
  refine AuxNs4727.aux_iff_lem_16.2 fun e' => ?_
  rcases Nat.eq_zero_or_pos e' with rfl | aux_sym_7719
  · exact (AuxStruct26.Sub.aux_eq_lem_13290 _ _).le
  rw [← (AuxNs777.sum_prod_lem_16 𝔟 (fun v => 2 * D.R v) D.det).comap_eq e' (e' + 2 * D.aux_sym_5734) (by rw [sum_eq_lem_887])]
  exact AuxStruct26.Sub.aux_lem_427 _ ((AuxNs2650.aux_le_lem_24 (key _ (e - min e (2 * D.aux_sym_5734 + 1)) (by omega)) _).trans
    (AuxNs2650.aux_le_lem_10155 𝔟.sat.mul (D.aux_le_lem_6913 e aux_sym_7719.ne')))

theorem aux_lem_23067 : (Set.range fun a => D.aux_sym_7152 (D.aux_sym_204 a)).Finite :=
  ((Set.finite_Iic (2 * D.aux_sym_5734 + 1)).image D.aux_sym_7152).subset (by
    rintro _ ⟨a, rfl⟩
    refine ⟨min (D.aux_sym_204 a) _, Set.mem_Iic.2 (min_le_right _ _), ?_⟩
    ext1
    funext e'
    simp only [aux_sym_7152, aux_sym_10797, min_assoc, min_self])
theorem aux_lem_7442 : Antitone fun a => D.aux_sym_7152 (D.aux_sym_204 a) :=
  fun _ _ h => AuxNs4727.aux_iff_lem_16.2 (D.aux_mono_lem_143 (D.aux_lem_25618 h))
theorem aux_eq_lem_15660 (a : ℝ) : ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, D.aux_sym_7152 (D.aux_sym_204 s) = D.aux_sym_7152 (D.aux_sym_204 a) :=
  (D.aux_eq_lem_10469 a).imp fun _ ⟨hε, h⟩ => ⟨hε, fun s hs => by rw [h s hs]⟩
theorem aux_eq_lem_7245 : ∃ a, D.aux_sym_7152 (D.aux_sym_204 a) = AuxNs4727.const ⊤ :=
  ⟨-D.aux_sym_5734, AuxNs4727.ext (funext fun e' => (D.aux_eq_lem_7189 D.aux_lt_lem_1182 e').trans (AuxNs4727.aux_eq_lem_15885 e').symm)⟩
theorem aux_eq_lem_6513 : ∃ a, D.aux_sym_7152 (D.aux_sym_204 a) = AuxNs4727.const ⊥ :=
  ⟨D.aux_sym_5734 + 1, AuxNs4727.ext (funext fun e' => by rw [D.aux_eq_zero_lem_1748]; exact (D.aux_eq_lem_9561 e').trans (AuxNs4727.aux_eq_lem_1469 e').symm)⟩
def aux_sym_228 : AuxStruct209 M :=
  ⟨fun a => D.aux_sym_7152 (D.aux_sym_204 a), D.aux_lem_23067, fun _ => D.aux_lem_24474 _, D.aux_lem_7442, D.aux_eq_lem_15660, D.aux_eq_lem_7245, D.aux_eq_lem_6513⟩
abbrev h (D : AuxStruct29 M k) (h_step_27293 : M.aux_sym_127 = 1) : AuxStruct209 M := D.aux_sym_228
end AuxStruct29
end aux_sym_10033
end aux_sym_4249
