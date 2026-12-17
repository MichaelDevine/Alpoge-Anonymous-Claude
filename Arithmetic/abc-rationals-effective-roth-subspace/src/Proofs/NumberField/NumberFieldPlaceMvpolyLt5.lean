import Proofs.MvPolynomial.MvpolyRingHomAevalEq4
import Proofs.NumberField.NumberFieldPlaceFinrankLe85
import Proofs.MvPolynomial.MvpolyPolyMatrix144
import Proofs.NumberField.NumberFieldFinrankAlgHomLe2

namespace aux_sym_4781.AuxNs508.AuxNs986

open aux_sym_5167 aux_sym_5167.V
open MvPolynomial aux_sym_5167.V.aux_sym_309 aux_sym_5167.V.aux_sym_309.AuxNs5257

section h_step_47625

variable {G : ℕ → ℕ}

theorem aux_lt_lem_1121 (hG : aux_sym_7037.aux_sym_8606 G) (b : ℕ) : b < G b :=
  (Nat.lt_add_of_pos_right two_pos).trans_le ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

theorem aux_le_lem_5421 (hG : aux_sym_7037.aux_sym_8606 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (fun b => (aux_lt_lem_1121 hG b).le) h b

theorem aux_sym_582 (hG : aux_sym_7037.aux_sym_8606 G) (i b : ℕ) : i ≤ G^[i] b := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact Nat.succ_le_of_lt (ih.trans_lt (aux_lt_lem_1121 hG _))

theorem aux_le_lem_11 (hG : aux_sym_7037.aux_sym_8606 G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (h : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans (aux_le_lem_5421 hG h b)

theorem aux_le_lem_181 (hG : aux_sym_7037.aux_sym_8606 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧ x ^ y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  set z := G^[i] b
  have hz : (z + 2) ^ (z + 2) ≤ G z := hG.2 z
  have h2 : (z + 2) ^ 2 ≤ (z + 2) ^ (z + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hxy : x * y ≤ z * z := Nat.mul_le_mul hx hy
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  calc x ^ y ≤ (z + 2) ^ y := Nat.pow_le_pow_left (by omega) y
    _ ≤ (z + 2) ^ (z + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G z := hz

theorem aux_sym_266 (hG : aux_sym_7037.aux_sym_8606 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x + y ≤ G^[max i j + 1] b :=
  (aux_le_lem_181 hG (aux_le_lem_11 hG hx (le_max_left i j))
    (aux_le_lem_11 hG hy (le_max_right i j))).1

theorem aux_sym_351 (hG : aux_sym_7037.aux_sym_8606 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x * y ≤ G^[max i j + 1] b :=
  (aux_le_lem_181 hG (aux_le_lem_11 hG hx (le_max_left i j))
    (aux_le_lem_11 hG hy (le_max_right i j))).2.1

theorem aux_sym_32 (hG : aux_sym_7037.aux_sym_8606 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x ^ y ≤ G^[max i j + 1] b :=
  (aux_le_lem_181 hG (aux_le_lem_11 hG hx (le_max_left i j))
    (aux_le_lem_11 hG hy (le_max_right i j))).2.2

theorem aux_le_lem_55 (hG : aux_sym_7037.aux_sym_8606 G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    x.factorial ≤ G^[i + 1] b :=
  (Nat.factorial_le_pow x).trans (aux_le_lem_181 hG hx hx).2.2

theorem aux_le_lem_6 (hG : aux_sym_7037.aux_sym_8606 G) {i b x : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

theorem aux_le_lem_5661 (hG : aux_sym_7037.aux_sym_8606 G) {i : ℕ} (hi : i ≤ 99) (b : ℕ) :
    G^[i] b ≤ aux_sym_7037.aux_sym_1727 G b :=
  aux_le_lem_5421 hG (hi.trans (aux_sym_582 hG 99 b)) b

end h_step_47625

section Norms

variable {σ τ : Type*}

def mvpolyCoeffSumDef_22 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem coeff_sum_eq_of_mvpoly_lem_5 {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) : mvpolyCoeffSumDef_22 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [mem_support_iff, not_not] at ha; simp [ha]

theorem le_of_mvpoly_lem_175 (P Q : MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (P + Q) ≤ mvpolyCoeffSumDef_22 P + mvpolyCoeffSumDef_22 Q := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_5 support_add,
    coeff_sum_eq_of_mvpoly_lem_5 (Finset.subset_union_left (s₂ := Q.support)),
    coeff_sum_eq_of_mvpoly_lem_5 (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have h : (P + Q).coeff a = P.coeff a + Q.coeff a := by simp
  rw [h]
  exact Int.natAbs_add_le _ _

theorem eq_of_mvpoly_lem_107 (P : MvPolynomial σ ℤ) : mvpolyCoeffSumDef_22 (-P) = mvpolyCoeffSumDef_22 P := by
  simp [mvpolyCoeffSumDef_22, support_neg]

theorem le_of_mvpoly_lem_135 (P Q : MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (P - Q) ≤ mvpolyCoeffSumDef_22 P + mvpolyCoeffSumDef_22 Q := by
  rw [sub_eq_add_neg, ← eq_of_mvpoly_lem_107 Q]
  exact le_of_mvpoly_lem_175 P (-Q)

theorem sum_le_of_mvpoly_finset_lem_10 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvpolyCoeffSumDef_22 (f i) :=
  Finset.le_sum_of_subadditive mvpolyCoeffSumDef_22 (by simp [mvpolyCoeffSumDef_22]) le_of_mvpoly_lem_175 s f

theorem aux_le_lem_10512 (a : σ →₀ ℕ) (c : ℤ) : mvpolyCoeffSumDef_22 (monomial a c) ≤ c.natAbs := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_5 support_monomial_subset]
  simp [coeff_monomial]

theorem le_of_mvpoly_lem_18 (a : σ →₀ ℕ) (c : ℤ) (Q : MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (monomial a c * Q) ≤ c.natAbs * mvpolyCoeffSumDef_22 Q := by
  conv_lhs => rw [Q.as_sum]
  rw [Finset.mul_sum]
  refine (sum_le_of_mvpoly_finset_lem_10 _ _).trans ((Finset.sum_le_sum fun b _ => ?_).trans_eq
    (Finset.mul_sum _ _ _).symm)
  rw [monomial_mul_monomial, ← Int.natAbs_mul]
  exact aux_le_lem_10512 _ _

theorem le_of_mvpoly_lem_62 (P Q : MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (P * Q) ≤ mvpolyCoeffSumDef_22 P * mvpolyCoeffSumDef_22 Q := by
  conv_lhs => rw [P.as_sum]
  rw [Finset.sum_mul]
  exact (sum_le_of_mvpoly_finset_lem_10 _ _).trans ((Finset.sum_le_sum fun a _ =>
    le_of_mvpoly_lem_18 _ _ _).trans_eq (Finset.sum_mul _ _ _).symm)

theorem le_of_mvpoly_lem_68 (f : σ → τ) (P : MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (rename f P) ≤ mvpolyCoeffSumDef_22 P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (sum_le_of_mvpoly_finset_lem_10 _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [rename_monomial]
  exact aux_le_lem_10512 _ _

theorem mvpoly_le_lem_271 (i : σ) (m : ℕ) : mvpolyCoeffSumDef_22 (X i ^ m : MvPolynomial σ ℤ) ≤ 1 := by
  rw [X_pow_eq_monomial]
  exact aux_le_lem_10512 _ _

theorem mvpoly_le_lem_101 (i : σ) : mvpolyCoeffSumDef_22 (X i : MvPolynomial σ ℤ) ≤ 1 := by
  simpa using mvpoly_le_lem_271 i 1

section AuxNs6858

variable {ν : Type*}

private theorem mvpoly_le_lem_335 {P Q : MvPolynomial ν ℤ} {d e m n : ℕ}
    (hP : P.totalDegree ≤ d ∧ mvpolyCoeffSumDef_22 P ≤ m) (hQ : Q.totalDegree ≤ e ∧ mvpolyCoeffSumDef_22 Q ≤ n) :
    (P * Q).totalDegree ≤ d + e ∧ mvpolyCoeffSumDef_22 (P * Q) ≤ m * n :=
  ⟨(totalDegree_mul P Q).trans (add_le_add hP.1 hQ.1),
    (le_of_mvpoly_lem_62 P Q).trans (Nat.mul_le_mul hP.2 hQ.2)⟩

private theorem mvpoly_le_lem_40 {P Q : MvPolynomial ν ℤ} {d e m n : ℕ}
    (hP : P.totalDegree ≤ d ∧ mvpolyCoeffSumDef_22 P ≤ m) (hQ : Q.totalDegree ≤ e ∧ mvpolyCoeffSumDef_22 Q ≤ n) :
    (P + Q).totalDegree ≤ max d e ∧ mvpolyCoeffSumDef_22 (P + Q) ≤ m + n :=
  ⟨(totalDegree_add P Q).trans (max_le_max hP.1 hQ.1),
    (le_of_mvpoly_lem_175 P Q).trans (add_le_add hP.2 hQ.2)⟩

private theorem mvpoly_le_lem_272 {P Q : MvPolynomial ν ℤ} {d e m n : ℕ}
    (hP : P.totalDegree ≤ d ∧ mvpolyCoeffSumDef_22 P ≤ m) (hQ : Q.totalDegree ≤ e ∧ mvpolyCoeffSumDef_22 Q ≤ n) :
    (P - Q).totalDegree ≤ max d e ∧ mvpolyCoeffSumDef_22 (P - Q) ≤ m + n :=
  ⟨(totalDegree_sub P Q).trans (max_le_max hP.1 hQ.1),
    (le_of_mvpoly_lem_135 P Q).trans (add_le_add hP.2 hQ.2)⟩

private theorem mvpoly_le_lem_139 (i : ν) (m : ℕ) :
    (X i ^ m : MvPolynomial ν ℤ).totalDegree ≤ m ∧ mvpolyCoeffSumDef_22 (X i ^ m : MvPolynomial ν ℤ) ≤ 1 :=
  ⟨(totalDegree_X_pow i m).le, mvpoly_le_lem_271 i m⟩

private theorem mvpoly_le_lem_22 (i : ν) :
    (X i : MvPolynomial ν ℤ).totalDegree ≤ 1 ∧ mvpolyCoeffSumDef_22 (X i : MvPolynomial ν ℤ) ≤ 1 := by
  simpa using mvpoly_le_lem_139 i 1

private theorem mvpoly_le_lem_227 {P : MvPolynomial σ ℤ} {d m : ℕ} (f : σ → ν)
    (hP : P.totalDegree ≤ d ∧ mvpolyCoeffSumDef_22 P ≤ m) :
    (rename f P).totalDegree ≤ d ∧ mvpolyCoeffSumDef_22 (rename f P) ≤ m :=
  ⟨(totalDegree_rename_le f P).trans hP.1, (le_of_mvpoly_lem_68 f P).trans hP.2⟩

end AuxNs6858

end Norms

section Relations

variable {γ α β σ μ : Type}

private theorem of_mvpoly_lem_459 {ν : Type} {P : MvPolynomial ν ℤ} {d m g : ℕ}
    (hP : P.totalDegree ≤ d ∧ mvpolyCoeffSumDef_22 P ≤ m) (hd : d ≤ g) (hm : m ≤ 2 ^ g) : aux_sym_7037.aux_sym_388 g P :=
  ⟨hP.1.trans hd, hP.2.trans hm⟩

theorem of_mvpoly_lem_261 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α) (u : α) {a E κ g : ℕ} (mon : μ → σ →₀ ℕ) (hg : 1 ≤ g) (h_step_52434 : a + E ≤ g)
    (hκ : κ ≤ g) (h_step_16576 : ∀ i, (mon i).degree = κ) (hden : aux_sym_7037.aux_sym_388 g den)
    (hnum : ∀ l, aux_sym_7037.aux_sym_388 g (num l)) (q : β ⊕ Bool ⊕ μ × μ) :
    aux_sym_7037.aux_sym_388 (g + 1) (mvpolyDef_288 den num e u a E mon q) := by
  have h2 : 2 ≤ 2 ^ g := Nat.le_self_pow (by omega) 2
  have aux_sym_5406 : 2 ^ (g + 1) = 2 * 2 ^ g := by ring
  have hmo (i : μ) : (monomial (mon i) (1 : ℤ)).totalDegree ≤ κ ∧
      mvpolyCoeffSumDef_22 (monomial (mon i) (1 : ℤ)) ≤ 1 :=
    ⟨by rw [totalDegree_monomial _ one_ne_zero]; exact (h_step_16576 i).le, aux_le_lem_10512 _ _⟩
  rcases q with l | b | ⟨b, i⟩
  · exact of_mvpoly_lem_459 (mvpoly_le_lem_272 (mvpoly_le_lem_335 (mvpoly_le_lem_227 _ hden) (mvpoly_le_lem_22 _))
      (mvpoly_le_lem_227 _ (hnum l))) (by omega) (by omega)
  · cases b
    · exact of_mvpoly_lem_459 (mvpoly_le_lem_272 (mvpoly_le_lem_22 _) (mvpoly_le_lem_335 (mvpoly_le_lem_22 _)
        (mvpoly_le_lem_227 _ hden))) (by omega) (by omega)
    · exact of_mvpoly_lem_459 (mvpoly_le_lem_272 (mvpoly_le_lem_22 _) (mvpoly_le_lem_335 (mvpoly_le_lem_139 _ a)
        (mvpoly_le_lem_139 _ E))) (by omega) (by omega)
  · exact of_mvpoly_lem_459 (mvpoly_le_lem_272 (mvpoly_le_lem_22 _) (mvpoly_le_lem_40
      (mvpoly_le_lem_335 (mvpoly_le_lem_22 _) (mvpoly_le_lem_227 _ (hmo i))) (mvpoly_le_lem_335 (mvpoly_le_lem_22 _) (mvpoly_le_lem_22 _))))
      (by omega) (by omega)

end Relations

abbrev auxDef_3300 (σ : Type) (κ : ℕ) : Type := {b : σ →₀ ℕ // b.degree = κ}

theorem card_le_lem_298 (σ : Type*) [Fintype σ] (κ : ℕ) [Fintype {b : σ →₀ ℕ // b.degree = κ}] :
    Fintype.card {b : σ →₀ ℕ // b.degree = κ} ≤ (κ + 1) ^ Fintype.card σ := by
  classical
  let f : {b : σ →₀ ℕ // b.degree = κ} → σ → Fin (κ + 1) :=
    fun b s => ⟨b.1 s, Nat.lt_succ_of_le ((Finsupp.le_degree s b.1).trans_eq b.2)⟩
  have hf : Function.Injective f := fun b b' h =>
    Subtype.ext (Finsupp.ext fun s => congrArg Fin.val (congrFun h s))
  simpa using Fintype.card_le_of_injective f hf

theorem aux_lem_27651 (A W d g : ℕ) {r : ℝ} (hr : 1 ≤ g * r) (j : ℕ) :
    (A : ℝ) + W * d * ∑ i ∈ Finset.range j, ((4 * A * g * (4 * W * d * g + 1) ^ i : ℕ) : ℝ) ≤
      r / 4 * ((4 * A * g * (4 * W * d * g + 1) ^ j : ℕ) : ℝ) := by
  push_cast
  set Q : ℝ := 4 * W * d * g + 1 with hQ
  have hA : (A : ℝ) ≤ r / 4 * (4 * A * g) := by
    have := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) A)
    nlinarith
  have h_step_2235 : (W : ℝ) * d ≤ r / 4 * (Q - 1) := by
    have := mul_le_mul_of_nonneg_left hr (by positivity : (0 : ℝ) ≤ W * d)
    rw [hQ]
    nlinarith
  have h_step_54523 : (∑ i ∈ Finset.range j, Q ^ i) * (Q - 1) = Q ^ j - 1 := geom_sum_mul _ _
  have hS : 0 ≤ ∑ i ∈ Finset.range j, Q ^ i := Finset.sum_nonneg fun i _ => by positivity
  have hB : (0 : ℝ) ≤ 4 * A * g := by positivity
  rw [← Finset.mul_sum]
  calc (A : ℝ) + W * d * (4 * A * g * ∑ i ∈ Finset.range j, Q ^ i)
      ≤ r / 4 * (4 * A * g) + r / 4 * (Q - 1) * (4 * A * g * ∑ i ∈ Finset.range j, Q ^ i) := by
        gcongr
    _ = r / 4 * (4 * A * g * Q ^ j) := by
        rw [show r / 4 * (Q - 1) * (4 * A * g * ∑ i ∈ Finset.range j, Q ^ i) =
          r / 4 * (4 * A * g) * ((∑ i ∈ Finset.range j, Q ^ i) * (Q - 1)) by ring, h_step_54523]
        ring

section Balancing

open _root_.NumberField Module

theorem aux_lem_28653 (aux_sym_4647 : aux_sym_5681.aux_sym_309.numberFieldPlaceFinrankDef_87) {F : Type} [Field F]
    [NumberField F] (D : 𝓞 F) (hD : D ≠ 0) :
    ∃ ζ : 𝓞 F, ζ ≠ 0 ∧
      aux_sym_349.aux_sym_2211 (ζ * D) ≤ aux_sym_349.aux_sym_2211 D + 2 * finrank ℚ F * aux_sym_349.aux_sym_7133 F ∧
      finrank ℚ F * (aux_sym_349.aux_sym_2211 D - 2 * finrank ℚ F * aux_sym_349.aux_sym_7133 F) ≤
        aux_sym_5167.aux_sym_17 (Algebra.norm ℤ (ζ * D)) := by
  classical
  set d : ℝ := (finrank ℚ F : ℝ) with h_step_42880
  have h_step_5457 : ∑ w : InfinitePlace F, (w.mult : ℝ) = d := by
    rw [h_step_42880, ← InfinitePlace.sum_mult_eq]; push_cast; rfl
  let t : InfinitePlace F → ℝ := fun w => aux_sym_349.aux_sym_2211 D - Real.log (w (D : F))
  have hsum : Real.log (Ideal.absNorm (⊤ : Ideal (𝓞 F))) ≤
      ∑ w : InfinitePlace F, w.mult * t w := by
    rw [Ideal.absNorm_top]
    simp only [Nat.cast_one, Real.log_one, t, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h_step_5457,
      ← aux_sym_5681.aux_sym_309.place_norm_eq_lem_7 D hD]
    have := aux_sym_5681.aux_sym_309.finrank_norm_le_lem D
    linarith
  obtain ⟨ζ, -, aux_sym_4691, hζ⟩ := aux_sym_4647 F ⊤ top_ne_bot t hsum
  have h_step_54600 : 1 ≤ aux_sym_349.aux_sym_7133 F := le_of_number_field_lem_89 F
  have hd : 0 ≤ d := by positivity
  have hD' : (D : F) ≠ 0 := by exact_mod_cast hD
  have hζ' : (ζ : F) ≠ 0 := by exact_mod_cast aux_sym_4691
  have aux_sym_5417 : ∀ w : InfinitePlace F, Real.log (w ((ζ * D : 𝓞 F) : F)) =
      Real.log (w (ζ : F)) + Real.log (w (D : F)) := by
    intro w
    rw [show ((ζ * D : 𝓞 F) : F) = (ζ : F) * (D : F) by push_cast; rfl, map_mul,
      Real.log_mul (InfinitePlace.pos_iff.mpr hζ').ne' (InfinitePlace.pos_iff.mpr hD').ne']
  have hbounds : ∀ w : InfinitePlace F,
      aux_sym_349.aux_sym_2211 D - 2 * d * aux_sym_349.aux_sym_7133 F ≤ Real.log (w ((ζ * D : 𝓞 F) : F)) ∧
      Real.log (w ((ζ * D : 𝓞 F) : F)) ≤ aux_sym_349.aux_sym_2211 D + 2 * d * aux_sym_349.aux_sym_7133 F := by
    intro w
    have h := abs_le.mp (hζ w)
    rw [aux_sym_5417]
    simp only [t] at h
    constructor <;> linarith [h.1, h.2]
  have h_step_41879 : ζ * D ≠ 0 := mul_ne_zero aux_sym_4691 hD
  refine ⟨ζ, aux_sym_4691, ?_, ?_⟩
  · have hL : 0 ≤ aux_sym_349.aux_sym_2211 D + 2 * d * aux_sym_349.aux_sym_7133 F := by
      have := le_of_number_field_lem_92 D
      positivity
    refine (aux_sym_5681.aux_sym_309.place_exp_iff_lem _ hL).mpr fun w => ?_
    have h_step_10763 : ((ζ * D : 𝓞 F) : F) ≠ 0 := by exact_mod_cast h_step_41879
    rw [← Real.exp_log (InfinitePlace.pos_iff.mpr h_step_10763)]
    exact Real.exp_le_exp.mpr (hbounds w).2
  · rw [aux_sym_5681.aux_sym_309.place_norm_eq_lem_7 _ h_step_41879]
    calc d * (aux_sym_349.aux_sym_2211 D - 2 * d * aux_sym_349.aux_sym_7133 F) =
          ∑ w : InfinitePlace F,
            (w.mult : ℝ) * (aux_sym_349.aux_sym_2211 D - 2 * d * aux_sym_349.aux_sym_7133 F) := by
          rw [← Finset.sum_mul, h_step_5457]
      _ ≤ _ := Finset.sum_le_sum fun w _ =>
          mul_le_mul_of_nonneg_left (hbounds w).1 (by positivity)

theorem log_le_lem_453 (X : ℝ) (hX : 0 ≤ X) :
    ∃ w : ℕ, 1 ≤ w ∧ X ≤ Real.log w ∧ Real.log w ≤ X + 1 := by
  refine ⟨⌈Real.exp X⌉₊, ?_, ?_, ?_⟩
  · have : (1 : ℝ) ≤ Real.exp X := Real.one_le_exp hX
    exact_mod_cast (this.trans (Nat.le_ceil _))
  · rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos X) (Nat.le_ceil _))]
    exact Nat.le_ceil _
  · have hpos : (0 : ℝ) < ⌈Real.exp X⌉₊ := lt_of_lt_of_le (Real.exp_pos X) (Nat.le_ceil _)
    rw [Real.log_le_iff_le_exp hpos, Real.exp_add]
    have h1 := Nat.ceil_lt_add_one (Real.exp_pos X).le
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have h3 : 1 ≤ Real.exp X := Real.one_le_exp hX
    nlinarith

end Balancing

end aux_sym_4781.AuxNs508.AuxNs986
