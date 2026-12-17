import Proofs.WittVector.WittMatrixDetEq3

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

namespace AuxNs3449

section Witt
variable {p : ℕ} [Fact p.Prime]

theorem coeff_eq_lem_155 {x y : AuxNs265 p} {n : ℕ} (hn : 0 < n) (h : (p : AuxNs265 p) ^ n ∣ x - y) :
    x.coeff 0 = y.coeff 0 := by
  obtain ⟨z, hz⟩ := h
  have e := congrArg WittVector.constantCoeff hz
  rw [map_sub, map_mul, map_pow, map_natCast, CharP.cast_eq_zero, zero_pow hn.ne', zero_mul,
      sub_eq_zero,
    WittVector.constantCoeff_apply, WittVector.constantCoeff_apply] at e
  exact e

theorem of_matrix_lem_133 {A σ : Type} {w w' : Matrix σ A (AuxNs265 p)} (hw : AuxNs564 w) {n : ℕ}
    (hn : 0 < n)
    (h : ∀ α l, (p : AuxNs265 p) ^ n ∣ w α l - w' α l) : AuxNs564 w' := by
  have e : (fun α l => (w α l).coeff 0) = fun α l => (w' α l).coeff 0 := by
    funext α l
    exact coeff_eq_lem_155 hn (h α l)
  unfold AuxNs564
  rw [← e]
  exact hw

theorem aux_lem_24736 {A : Type} {r : A → AuxNs265 p} (a : A) (ha : r a = 1) :
    AuxNs564 (aux_sym_3669 r) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h a
  simp [aux_sym_3669, ha] at this

theorem sum_eq_lem_924 (h_step_24235 : wittPrimeFinsetDef_3) {A : Type} [Fintype A] [DecidableEq A] (n : ℕ)
    (r : A → AuxNs265 p) :
    ∃ (L : ℕ) (k : Fin L → A) (c : Fin L → ℕ) (t : Fin L → aux_sym_7932 p),
      (∀ a, (p : AuxNs265 p) ^ n ∣ r a - wittSumDef k c t a) ∧ ∀ f : A → ℝ, ∑ q, f (k q) = n * ∑ a,
          f a := by
  choose T hT using fun a => h_step_24235 p n (r a)
  let e := Fintype.equivFin (A × Fin n)
  refine ⟨Fintype.card (A × Fin n), fun q => (e.symm q).1, fun q => (e.symm q).2,
    fun q => T (e.symm q).1 (e.symm q).2, fun a => ?_, fun f => ?_⟩
  · have hs : wittSumDef (fun q => (e.symm q).1) (fun q => ((e.symm q).2 : ℕ))
        (fun q => T (e.symm q).1 (e.symm q).2) a =
        ∑ c ∈ Finset.range n, (p : AuxNs265 p) ^ c * WittVector.teichmuller p (T a c) := by
      simp only [wittSumDef, Finset.sum_apply]
      rw [Equiv.sum_comp e.symm (fun q : A × Fin n =>
        (Pi.single q.1 ((p : AuxNs265 p) ^ (q.2 : ℕ) * WittVector.teichmuller p (T q.1 q.2)) : A →
            AuxNs265 p) a),
        Fintype.sum_prod_type, Finset.sum_eq_single a, ← Fin.sum_univ_eq_sum_range]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
    rw [hs]
    exact hT a
  · rw [Equiv.sum_comp e.symm (fun q : A × Fin n => f q.1), Fintype.sum_prod_type]
    simp [Finset.mul_sum]

end Witt

section Cone
variable {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X]

theorem dist_le_lem_145 {σ : Type} (s : Finset σ) (u v : σ → X) :
    dist (aux_sym_1256.aux_sym_4518 s u) (aux_sym_1256.aux_sym_4518 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold aux_sym_1256.aux_sym_4518
  rw [← Finset.sum_map_toList s fun i => dist (u i) (v i)]
  generalize s.toList = m
  induction m with
  | nil => simp
  | cons a m ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_lem_19 _ _ _ _).trans (add_le_add le_rfl ih)

theorem dist_nnreal_le_lem_26 {N : ℕ} (x y : Fin (N + 1) → X) {D : ℝ} (h : ∀ i, dist (x i) (y i) ≤ D) :
    dist (aux_sym_1256.aux_sym_4518 Finset.univ fun i => ((N + 1 : ℕ) : ℝ≥0)⁻¹ • x i)
      (aux_sym_1256.aux_sym_4518 Finset.univ fun i => ((N + 1 : ℕ) : ℝ≥0)⁻¹ • y i) ≤ D := by
  refine (dist_le_lem_145 _ _ _).trans ?_
  simp only [aux_sym_10020.dist_eq_of_nnreal_lem]
  calc ∑ i, (((N + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) * dist (x i) (y i)
      ≤ ∑ _i : Fin (N + 1), (((N + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) * D :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (by positivity)
    _ = D := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
        push_cast
        field_simp

end Cone

theorem aux_le_lem_9385 {d D B : ℝ}
    (h : ∀ N : ℕ, ∃ a b : ℝ, d ≤ a + D + b ∧ a ^ 2 * ((N : ℝ) + 1) ≤ B ∧ b ^ 2 * ((N : ℝ) + 1) ≤
        B) : d ≤ D := by
  by_contra hlt
  rw [not_le] at hlt
  have he : 0 < d - D := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * B / (d - D) ^ 2)
  obtain ⟨a, b, hd, ha, hb⟩ := h N
  have h0 : (d - D) ^ 2 ≤ (a + b) ^ 2 := pow_le_pow_left₀ he.le (by linarith) 2
  have h1 : (d - D) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have hs : (0 : ℝ) < N + 1 := by positivity
  have h2 := mul_le_mul_of_nonneg_right h1 hs.le
  rw [div_lt_iff₀ (by positivity)] at hN
  nlinarith

section Rule
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ} {ζ : AuxNs5297 W n}
  {ξ : matrixZmodNnrealDef_2 W n}

theorem eq_of_zmod_nnreal_lem_80 (hT : MatrixZmodSumStruct ζ ξ) {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B]
    (Z : A → aux_sym_1797 → ZMod (p ^ n)) (V : B → aux_sym_1797 → ZMod (p ^ n)) (h_step_14523 : AuxNs2909 fun ω α => Sum.elim Z V α ω)
    (g : B → AuxNs265 p) (hg : AuxNs564 (aux_sym_3669 g)) (a : Unit × Fin n → ℝ≥0) :
    ξ (Sum.elim Z V) (aux_sym_3669 (Sum.elim 0 g)) a = ξ V (aux_sym_3669 g) a := by
  have hV : AuxNs2909 fun ω b => V b ω := h_step_14523.aux_sym_89 (i := Sum.inr) Sum.inr_injective
  let M : Matrix B (A ⊕ B) ℤ := Matrix.of fun b γ => if γ = Sum.inr b then 1 else 0
  have aux_sym_10544 : ∀ b ω, ∑ γ, (M b γ : ZMod (p ^ n)) * Sum.elim Z V γ ω = V b ω := by
    intro b ω
    simp [M]
  have aux_sym_8790 : aux_sym_3669 g * M.map (Int.cast : ℤ → AuxNs265 p) = aux_sym_3669 (Sum.elim 0 g) := by
    refine Matrix.ext fun u γ => ?_
    rcases γ with γ | γ <;> simp [M, aux_sym_3669, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply]
  have h := hT.pull (Sum.elim Z V) M (aux_sym_3669 g) a h_step_14523 (by simp only [aux_sym_10544]; exact hV) hg
  simp only [aux_sym_10544, aux_sym_8790] at h
  exact h.symm

omit [NeZero p] in
theorem witt_lem_15 {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (k : A) (c : ℕ)
    (t : aux_sym_7932 p) :
    aux_sym_3669 (Sum.elim (Pi.single k ((p : AuxNs265 p) ^ c * WittVector.teichmuller p t))
        (Pi.single b 1)) =
      aux_sym_9448 b k c t := by
  refine Matrix.ext fun u x => ?_
  rcases x with x | x <;> simp [aux_sym_3669, aux_sym_9448, Pi.single_apply]

theorem dist_sum_le_of_zmod_lem_8 (hT : MatrixZmodSumStruct ζ ξ) {A : Type} [Fintype A] [DecidableEq A]
    (Z Z' : A → aux_sym_1797 → ZMod (p ^ n))
    {N L : ℕ} (V : Fin (N + 1) × Fin L → aux_sym_1797 → ZMod (p ^ n)) (h_step_14523 : AuxNs2909 fun ω α => Sum.elim Z V α ω)
    (h_step_30393 : AuxNs2909 fun ω α => Sum.elim Z' V α ω) (hL : 0 < L) (k : Fin L → A) (c : Fin L → ℕ)
    (t : Fin L → aux_sym_7932 p)
    (j : Fin n) (i : Fin (N + 1)) {D : Fin L → ℝ}
    (hD : ∀ q, dist (ξ (Sum.elim Z V) (aux_sym_9448 (i, q) (k q) (c q) (t q)) (Pi.single ((), j) 1))
      (ξ (Sum.elim Z' V) (aux_sym_9448 (i, q) (k q) (c q) (t q)) (Pi.single ((), j) 1)) ≤ D q) :
    dist (wittZmodFinsetDef_2 ξ Z V k c t j i) (wittZmodFinsetDef_2 ξ Z' V k c t j i) ≤ ∑ q, D q := by
  have hg := aux_lem_24736
    (r := fun q : Fin (N + 1) × Fin L => if q.1 = i then (1 : AuxNs265 p) else 0) (i, ⟨0, hL⟩) (by simp)
  unfold wittZmodFinsetDef_2
  beta_reduce
  rw [eq_of_zmod_nnreal_lem_80 hT Z V h_step_14523 _ hg, eq_of_zmod_nnreal_lem_80 hT Z' V h_step_30393 _ hg]
  refine (dist_lem_19 _ _ _ _).trans ?_
  rw [dist_self, zero_add]
  refine (dist_le_lem_145 _ _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  rw [witt_lem_15]
  exact hD q

end Rule

end AuxNs3449

theorem aux_lem_27275 : AuxNs3449 := by
  intro hlim h_step_24235 h_step_47938 h_step_38439 p _ _ W n ζ ξ κ hn hp hex hT hfr κ₁ l hz A _ _ Z Z' v j aux_sym_5944 hZ' aux_sym_6589
  beta_reduce at hfr hz ⊢
  obtain ⟨L, k, c, t, aux_sym_7550, hsum⟩ := AuxNs3449.sum_eq_lem_924 h_step_24235 n (v ())
  have hcong : ∀ α q, (p : AuxNs265 p) ^ n ∣ v α q - aux_sym_3669 (wittSumDef k c t) α q := fun _ q => aux_sym_7550 q
  have hv' : AuxNs564 (aux_sym_3669 (wittSumDef k c t)) := AuxNs3449.of_matrix_lem_133 aux_sym_6589 hn hcong
  have hL : 0 < L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · subst h
      exact absurd (funext fun q => by simp [aux_sym_3669, wittSumDef]) (hv'.ne_zero ())
    · exact h
  rw [hT.congr Z v _ _ aux_sym_5944 aux_sym_6589 hcong, hT.congr Z' v _ _ hZ' aux_sym_6589 hcong]
  have e : 4 * ((l : ℝ) * n) * ∑ α, √(aux_sym_1256.H fun ω => Z α ω - Z' α ω) =
      ∑ q, 4 * (l : ℝ) * √(aux_sym_1256.H fun ω => Z (k q) ω - Z' (k q) ω) := by
    rw [hsum fun α => 4 * (l : ℝ) * √(aux_sym_1256.H fun ω => Z α ω - Z' α ω), ← Finset.mul_sum]
    ring
  rw [e]
  refine AuxNs3449.aux_le_lem_9385 (B := L * ((j : ℝ) + 1) * κ) fun N => ?_
  obtain ⟨V, h_step_14523, h_step_30393, h_step_44887⟩ := hT.aux_sym_2695 (B := Fin (N + 1) × Fin L) Z Z' aux_sym_5944 hZ'
  have h1 := h_step_47938 p W n ζ ξ κ hfr Z N L V k c t j h_step_14523 hv'
  have h2 := h_step_47938 p W n ζ ξ κ hfr Z' N L V k c t j h_step_30393 hv'
  have hN : (0 : ℝ) < N + 1 := by positivity
  rw [le_div_iff₀ hN] at h1 h2
  have hmid := AuxNs3449.dist_nnreal_le_lem_26 (wittZmodFinsetDef_2 ξ Z V k c t j)
      (wittZmodFinsetDef_2 ξ Z' V k c t j) fun i =>
    AuxNs3449.dist_sum_le_of_zmod_lem_8 hT Z Z' V h_step_14523 h_step_30393 hL k c t j i
      (D := fun q => 4 * (l : ℝ) * √(aux_sym_1256.H fun ω => Z (k q) ω - Z' (k q) ω)) fun q =>
        h_step_38439 hlim p W n ζ ξ κ hn hp hex hT hfr κ₁ l hz Z Z' V h_step_14523 h_step_30393 h_step_44887 (i, q) (k q)
            (c q) (t q) j
  refine ⟨_, _, ?_, h1, h2⟩
  refine (dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add le_rfl hmid)
      (le_of_eq (dist_comm _ _)))

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100
