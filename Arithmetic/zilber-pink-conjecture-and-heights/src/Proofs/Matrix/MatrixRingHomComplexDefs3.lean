import Proofs.Convex.ConvexIntegralMatrix
import Proofs.Matrix.MatrixTraceFinrankEq4
import Proofs.Polynomial.PolyMatrixSubmoduleEq11
import Proofs.Matrix.MatrixDetTrace45
import Proofs.Matrix.MatrixComplexTendsto4
import Proofs.Matrix.MatrixLinearMapNormIff
import Proofs.Matrix.MatrixTraceComplexEq2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_9159
open Matrix Complex Finset aux_sym_6671.L
open aux_sym_10278 (aux_sym_8639 aux_decl_452 aux_sym_7793 aux_sym_8323 AuxNs1720)
open aux_sym_10665 (aux_sym_6806)
open NormedSpace (exp)

section
variable {n : ℕ} {L : MatrixSumStruct n} {y b : aux_sym_3583 n ℝ} {N : Seminorm ℝ (aux_sym_3583 n ℝ)}
variable (L) in
structure AuxStruct196 (y : aux_sym_3583 n ℝ) (N : Seminorm ℝ (aux_sym_3583 n ℝ)) : Prop where
  sq : ∀ v, N v ^ 2 = v ⬝ᵥ aux_sym_9137 L y *ᵥ v
  cs : ∀ u v, |u ⬝ᵥ aux_sym_9137 L y *ᵥ v| ≤ N u * N v
  z : ∀ v, N v ≤ 0 → v = 0
  aux_sym_1028 : ∀ v w, N (ad L ℝ v *ᵥ w) ≤ N v * N w
  kl : ∀ u v, |u ⬝ᵥ aux_sym_9261 L ℝ *ᵥ v| ≤ N u * N v
  J : ∀ w, N (ad L ℝ y *ᵥ w) ≤ N w
  pp : ∀ v, aux_sym_8204 L y v → N (ad L ℝ v *ᵥ y) = N v ∧ N v ^ 2 = v ⬝ᵥ aux_sym_9261 L ℝ *ᵥ v
  top : ∀ v, (∀ w, N (ad L ℝ v *ᵥ w) ≤ N w) → N v ^ 2 ≤ n
  aux_sym_8482 : ∀ v w, aux_sym_8204 L y v → aux_sym_8204 L y w → 2 * N (ad L ℝ v *ᵥ w) ^ 2 ≤ N v ^ 2 * N w ^ 2
theorem aux_sym_1750 (u v : aux_sym_3583 n ℝ) : u ⬝ᵥ aux_sym_9137 L y *ᵥ v = -(u ⬝ᵥ aux_sym_9261 L ℝ *ᵥ aux_sym_2332 L y *ᵥ v) := by
  rw [mulVec_mulVec, ← dotProduct_neg, ← neg_mulVec, aux_sym_9137]
theorem aux_le_lem_7644 {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (z : 0 ≤ b := by positivity) : a ≤ b := (abs_le_of_sq_le_sq' h z).2
theorem aux_eq_lem_7209 (h : y ∈ aux_sym_8060 L) (v : aux_sym_3583 n ℝ) : (ad L ℝ v)ᵀ * aux_sym_9137 L y = aux_sym_9137 L y * ad L ℝ (-(aux_sym_2332 L y *ᵥ v)) := by
  rw [aux_sym_9137, mul_neg, ← mul_assoc, aux_eq_lem_351, aux_eq_lem_14178, neg_mul, neg_neg, neg_mul_neg, mul_assoc, mul_assoc, aux_lem_19859 h.1, aux_decl_268 h]
theorem aux_exists_lem_70 (h : y ∈ aux_sym_8060 L) : ∃ N, AuxStruct196 L y N := by
  obtain ⟨N, n1, aux_sym_6544, aux_sym_1186⟩ := aux_lem_4264 (aux_lem_13689 h)
  have kl : ∀ u v, |u ⬝ᵥ aux_sym_9261 L ℝ *ᵥ v| ≤ N u * N v := fun u v => by
    have := aux_sym_6544 u (aux_sym_2332 L y *ᵥ v)
    rwa [aux_sym_1750, aux_decl_268 h, abs_neg, (pow_left_inj₀ (apply_nonneg N (aux_sym_2332 L y *ᵥ v)) (apply_nonneg N v) two_ne_zero).1 (by
      rw [n1, n1, aux_sym_1750, aux_sym_1750, aux_decl_268 h, aux_eq_lem_3627])] at this
  have j : ∀ w, N (ad L ℝ y *ᵥ w) ^ 2 = -(w ⬝ᵥ aux_sym_9137 L y *ᵥ ad L ℝ y *ᵥ ad L ℝ y *ᵥ w) := fun w => by
    rw [n1, aux_decl_76 (aux_eq_lem_7209 h y), aux_eq_lem_13542, aux_eq_lem_14178, neg_mulVec, mulVec_neg, dotProduct_neg]
  have aux_sym_8905 : ∀ v, aux_sym_8204 L y v → N v ^ 2 = v ⬝ᵥ aux_sym_9261 L ℝ *ᵥ v := fun v p => by rw [n1, aux_sym_1750, p, mulVec_neg, dotProduct_neg, neg_neg]
  refine ⟨N, n1, aux_sym_6544, fun v l => by_contra fun o => ?_, fun v w => aux_le_lem_7644 ?_, kl, fun w => aux_le_lem_7644 ?_, fun v p => ⟨?_, aux_sym_8905 v p⟩,
    fun v l => ?_, fun v w p q => ?_⟩
  · have : 0 < v ⬝ᵥ _ := (aux_lem_13689 h).dotProduct_mulVec_pos o
    rw [← n1, le_antisymm l (apply_nonneg N v)] at this
    simp at this
  · have := (aux_sym_1186 _ _ (aux_eq_lem_7209 h (-(aux_sym_2332 L y *ᵥ v)))).1 w
    rwa [mulVec_neg, aux_decl_268 h, neg_neg, ← trace_eq_lem_82, mulVec_neg, dotProduct_neg, ← aux_sym_1750, ← n1, ← mul_pow] at this
  · have a := aux_sym_1750 (L := L) (y := y) w (aux_sym_2332 L y *ᵥ w)
    rw [aux_decl_268 h, aux_sym_2332, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, mulVec_add, mulVec_smul, dotProduct_add,
      dotProduct_smul, smul_eq_mul, ← n1] at a
    linarith [j w, (abs_le.1 (kl w w)).2]
  · refine (pow_left_inj₀ (apply_nonneg N _) (apply_nonneg N v) two_ne_zero).1 ?_
    rw [aux_eq_lem_10312, map_neg_eq_map, j, aux_iff_lem_1984.1 p, mulVec_neg, dotProduct_neg, neg_neg, n1]
  · have := (aux_sym_1186 _ _ (aux_eq_lem_7209 h v)).2 l
    rwa [← trace_eq_lem_82, aux_eq_lem_3627, mulVec_neg, dotProduct_neg, ← aux_sym_1750, ← n1] at this
  · have a := p.aux_sym_19 h
    have t := aux_eq_lem_5418 h.1
    have := (aux_sym_1186 ((1 - aux_sym_2332 L y) * ad L ℝ v) (ad L ℝ v * (1 - aux_sym_2332 L y)) (by
      rw [transpose_mul, ← mul_assoc (aux_sym_9137 L y), ← p.sym h, transpose_sub, transpose_one, aux_sym_9137]
      linear_combination (norm := noncomm_ring) (ad L ℝ v)ᵀ * aux_eq_lem_3989 h * aux_sym_2332 L y)).1 w
    rw [show ad L ℝ v * (1 - aux_sym_2332 L y) * ((1 - aux_sym_2332 L y) * ad L ℝ v) = ad L ℝ v * ad L ℝ v + ad L ℝ v * ad L ℝ v +
      (ad L ℝ v * (ad L ℝ v * aux_sym_2332 L y) - ad L ℝ v * aux_sym_2332 L y * ad L ℝ v) by
        linear_combination (norm := noncomm_ring) ad L ℝ v * t * ad L ℝ v - ad L ℝ v * a, trace_add, trace_add, trace_sub,
      trace_mul_comm _ (_ * aux_sym_2332 L y), ← trace_eq_lem_82, ← aux_sym_8905 v p, ← mulVec_mulVec, sub_mulVec, one_mulVec, q, sub_neg_eq_add, ← two_smul ℝ,
      mulVec_smul, map_smul_eq_mul, Real.norm_two] at this
    linarith
theorem AuxStruct196.aux_sym_158 (m : AuxStruct196 L y N) (x v : aux_sym_3583 n ℝ) : v ⬝ᵥ aux_sym_9137 L x *ᵥ v ≤ (1 + N (x - y)) ^ 4 * N v ^ 2 := by
  obtain ⟨d, rfl⟩ : ∃ d, x = y + d := ⟨x - y, by simp⟩
  have e : aux_sym_2332 L (y + d) *ᵥ v = aux_sym_2332 L y *ᵥ v + (2 : ℝ) • (ad L ℝ y *ᵥ ad L ℝ d *ᵥ v + ad L ℝ d *ᵥ ad L ℝ y *ᵥ v +
      ad L ℝ d *ᵥ ad L ℝ d *ᵥ v) := by
    simp only [aux_sym_2332, aux_sym_5935, pow_two, add_mulVec, smul_mulVec, ← mulVec_mulVec, mulVec_add]; module
  have d0 := apply_nonneg N d
  have v0 := apply_nonneg N v
  have a := (neg_le_abs _).trans ((m.kl v _).trans (mul_le_mul_of_nonneg_left ((map_add_le_add N _ _).trans (add_le_add
    ((map_add_le_add N _ _).trans (add_le_add ((m.J _).trans (m.aux_sym_1028 d v)) ((m.aux_sym_1028 d _).trans (mul_le_mul_of_nonneg_left (m.J v) d0))))
    ((m.aux_sym_1028 d _).trans (mul_le_mul_of_nonneg_left (m.aux_sym_1028 d v) d0)))) v0))
  rw [add_sub_cancel_left, aux_sym_1750, e, mulVec_add, dotProduct_add, neg_add, ← aux_sym_1750, ← m.sq, mulVec_smul, dotProduct_smul, smul_eq_mul]
  nlinarith [mul_nonneg (sq_nonneg (N v * N d)) (show 0 ≤ 4 + 4 * N d + N d ^ 2 by positivity)]
theorem aux_eq_lem_13299 (k : b ∈ aux_sym_3452 L y) : aux_sym_4184 L y b - y - ad L ℝ b *ᵥ (aux_sym_4184 L y b - y) = (2 : ℝ) • ad L ℝ b *ᵥ y := by
  have := (aux_iff_lem_883 (z := y) k).1 rfl
  rw [sub_mulVec, add_mulVec, one_mulVec, one_mulVec] at this
  rw [mulVec_sub]; linear_combination (norm := module) this
theorem AuxStruct196.aux_sym_6817 (m : AuxStruct196 L y N) (h : y ∈ aux_sym_8060 L) (p : aux_sym_8204 L y b) :
    ‖star (Lie.aux_sym_6817 L y b) ⬝ᵥ (aux_sym_9137 L y).map ofReal *ᵥ Lie.aux_sym_6817 L y b‖ = 2 * N b ^ 2 := by
  have e : ∀ u v, star (aux_sym_135 u) ⬝ᵥ (aux_sym_9137 L y).map ofReal *ᵥ aux_sym_135 v = (u ⬝ᵥ aux_sym_9137 L y *ᵥ v : ℝ) := fun u v => by
    rw [← eq_of_matrix_lem_759]; simp [aux_sym_135, dotProduct]
  have s : ∀ u v, u ⬝ᵥ aux_sym_9137 L y *ᵥ v = v ⬝ᵥ aux_sym_9137 L y *ᵥ u := fun u v => by
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm, show (aux_sym_9137 L y)ᵀ = _ from (aux_lem_13689 h).1]
  have j : N (ad L ℝ y *ᵥ b) = N b := by rw [aux_eq_lem_10312, map_neg_eq_map, (m.pp b p).1]
  refine (congrArg norm ?_).trans (Complex.norm_of_nonneg (by positivity))
  simp only [Lie.aux_sym_6817, Lie.aux_sym_1028, star_add, star_smul, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, e, s b (_ *ᵥ b), ← m.sq, j, smul_eq_mul, star_def, conj_I]
  push_cast
  linear_combination -(N b : ℂ) ^ 2 * I_mul_I
theorem AuxStruct196.aux_sym_53 (m : AuxStruct196 L y N) (h : y ∈ aux_sym_8060 L) (k : b ∈ aux_sym_3452 L y) {s : ℕ} {t : Fin s → ℝ} {c} (f : Lie.AuxStruct153 L y b t c)
    (l : ∀ a, 1 - t a ^ 2 ≠ 0) : (∀ a, 2 ≤ N (c a) ^ 2) ∧ ∑ a, N (c a) ^ 2 ≤ n ∧ N (aux_sym_4184 L y b - y) ^ 2 =
      ∑ a, 4 * (t a ^ 2 / (1 - t a ^ 2)) * (1 + 2 * (t a ^ 2 / (1 - t a ^ 2))) * N (c a) ^ 2 ∧
      (aux_sym_4184 L y b - y) ⬝ᵥ aux_sym_9137 L y *ᵥ y = ∑ a, 2 * (t a ^ 2 / (1 - t a ^ 2)) * N (c a) ^ 2 := by
  have p : ∀ a, aux_sym_8204 L y (c a) := fun a => aux_iff_lem_1629.1 (f.pos a).2.2.1
  obtain ⟨u, hu⟩ : ∃ u : Fin s → aux_sym_3583 n ℝ, ∀ a, ad L ℝ (c a) *ᵥ y = u a := ⟨_, fun _ => rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : Fin s → aux_sym_3583 n ℝ, ∀ a, ad L ℝ (c a) *ᵥ u a = w a := ⟨_, fun _ => rfl⟩
  have h3 : ∀ a, ad L ℝ (c a) *ᵥ w a = u a := fun a => by
    rw [← hw, ← hu, mulVec_mulVec, mulVec_mulVec, ← pow_three', (f.pos a).2.2.2]
  have o : ∀ a a', a' ≠ a → ad L ℝ (c a') *ᵥ u a = 0 ∧ ad L ℝ (c a') *ᵥ w a = 0 := fun a a' d => by
    have : ad L ℝ (c a') *ᵥ u a = 0 := hu a ▸ (f.aux_sym_4253 _ _ d).2
    exact ⟨this, by rw [← hw, aux_sym_211, this, show ad L ℝ (c a') *ᵥ c a = 0 from (f.aux_sym_4253 _ _ d).1]; simp [aux_eq_zero_lem_1359]⟩
  have A : ∀ v, ad L ℝ b *ᵥ v = ∑ a, t a • ad L ℝ (c a) *ᵥ v := fun v => by
    simp only [f.sum, sum_eq_of_finset_lem_161, sum_mulVec, aux_sym_8511, smul_mulVec]
  have aux_sym_5908 : ∀ a, ad L ℝ b *ᵥ u a = t a • w a := fun a => by
    rw [A, sum_eq_single a (fun a' _ d => by rw [(o _ _ d).1, smul_zero]) (by simp), hw]
  have aux_sym_5434 : ∀ a, ad L ℝ b *ᵥ w a = t a • u a := fun a => by
    rw [A, sum_eq_single a (fun a' _ d => by rw [(o _ _ d).2, smul_zero]) (by simp), h3]
  have nu : ∀ a, u a ⬝ᵥ aux_sym_9137 L y *ᵥ u a = N (c a) ^ 2 := fun a => by rw [← m.sq, ← hu, (m.pp _ (p a)).1]
  have aux_sym_5312 : ∀ a v, w a ⬝ᵥ aux_sym_9137 L y *ᵥ v = u a ⬝ᵥ aux_sym_9137 L y *ᵥ ad L ℝ (c a) *ᵥ v := fun a v => by rw [← hw, aux_decl_76 ((p a).sym h)]
  have uy : ∀ a, u a ⬝ᵥ aux_sym_9137 L y *ᵥ y = 0 := fun a => by
    have := aux_eq_lem_8861 (L := L) (c a) y y
    rw [hu, aux_eq_lem_3627 y] at this
    rw [aux_sym_1750, aux_eq_lem_13542]; linarith
  have aux_sym_10634 : ∀ a, w a ⬝ᵥ aux_sym_9137 L y *ᵥ y = N (c a) ^ 2 := fun a => by rw [aux_sym_5312, hu, nu]
  have d : aux_sym_4184 L y b - y = ∑ a, (2 * t a / (1 - t a ^ 2)) • (u a + t a • w a) := sub_eq_of_eq_add' ((aux_iff_lem_883 k).2 (by
    have : ∀ a, (1 - ad L ℝ b) *ᵥ (2 * t a / (1 - t a ^ 2)) • (u a + t a • w a) = (2 : ℝ) • t a • u a := fun a => by
      have := l a
      rw [mulVec_smul, sub_mulVec, one_mulVec, mulVec_add, mulVec_smul, aux_sym_5908, aux_sym_5434]
      match_scalars <;> field_simp <;> ring
    simp only [mulVec_add (1 - _) y, mulVec_sum, this, ← smul_sum]
    simp only [← hu, ← A, sub_mulVec, add_mulVec]; module)).symm
  refine ⟨fun a => ?_, ?_, ?_, ?_⟩
  · have := m.aux_sym_8482 _ (u a) (p a) (by rw [← hu, aux_eq_lem_10312, ← mulVec_neg]; exact aux_lem_13238 h _)
    rw [hw, m.sq (w a), aux_sym_5312, h3, m.sq (u a), nu] at this
    exact le_of_mul_le_mul_right this (pow_pos (lt_of_not_ge fun z => (f.pos a).2.1 (m.z _ z)) 2)
  · have e : N (∑ a, w a) ^ 2 = ∑ a, N (c a) ^ 2 := by
      rw [m.sq, sum_dotProduct]
      exact sum_congr rfl fun a _ => by rw [aux_sym_5312, mulVec_sum (ad _ _ _), sum_eq_single a (fun a' _ d => (o _ _ d.symm).2) (by simp), h3, nu]
    have := (le_abs_self _).trans (m.cs (∑ a, w a) y)
    simp only [sum_dotProduct, aux_sym_10634] at this
    nlinarith [m.top y m.J, sq_nonneg (N (∑ a, w a) - N y)]
  · rw [m.sq]
    nth_rw 1 [d]
    rw [sum_dotProduct]
    refine sum_congr rfl fun a _ => ?_
    have e := congrArg (((1 + t a ^ 2) • u a + (2 * t a) • w a) ⬝ᵥ aux_sym_9137 L y *ᵥ ·) (aux_eq_lem_13299 k)
    generalize aux_sym_4184 L y b - y = d at e ⊢
    simp only [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, ← aux_decl_76 (k.1.sym h), mulVec_add, aux_sym_5908, aux_sym_5434, add_dotProduct,
      smul_dotProduct, uy, aux_sym_10634, smul_eq_mul] at e ⊢
    have := l a
    field_simp
    linear_combination 2 * t a * e
  · simp only [d, sum_dotProduct, smul_dotProduct, add_dotProduct, uy, aux_sym_10634, smul_eq_mul]
    exact sum_congr rfl fun a _ => by ring
end

variable {D : AuxStruct54} {x y : aux_sym_3583 D.n ℝ}
open aux_sym_10665.P in
theorem aux_sym_4045 {b : aux_sym_3583 D.n ℝ} (h : b ∈ Lie.aux_decl_65 D.L D.y₀) {s : ℕ} {t : Fin s → ℝ} {c} (f : Lie.AuxStruct153 D.L D.y₀ b t c)
    (q : ∀ i, 0 < 1 - t i ^ 2) : aux_sym_10665.aux_decl_156 D (aux_sym_4184 D.L D.y₀ b) = ∏ a, (1 - t a ^ 2) ^ (c a ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ c a) := by
  obtain ⟨B, hB⟩ := aux_sym_288 (D := D)
  have e := aux_lem_29705 _ D.L _ D.mem b h s t c f B hB
  have a := det_complex_eq_lem_14 hB (aux_sym_92 D (Lie.aux_sym_1440 D.L (Lie.aux_sym_6817 D.L D.y₀ b)) * Lie.aux_sym_1440 D.L (Lie.aux_sym_6817 D.L D.y₀ b))
  rw [Matrix.mul_assoc (aux_sym_92 _ _), ← Matrix.mul_assoc _ (aux_sym_92 _ _), Matrix.mul_assoc _ _ (aux_sym_92 _ _),
    show ∀ M, aux_sym_9261 D.L ℂ * aux_sym_92 D M = Mᴴ * aux_sym_9261 D.L ℂ from fun M => mul_nonsing_inv_cancel_left _ _ aux_sym_5271,
    ← Matrix.mul_assoc (of B)ᴴ, ← conjTranspose_mul, e] at a
  rw [aux_lem_5700, E, aux_eq_lem_4620 D.mem ((aux_eq_lem_3024 D.mem).le h)]
  refine (congrArg norm (mul_right_cancel₀ (aux_sym_2281.MatrixDetNs56.aux_decl_156 hB) a)).trans ?_
  rw [norm_real, Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => (Real.rpow_pos_of_pos (q i) _).le)]
theorem aux_sym_2719 (hx : x ∈ D.X) (hy : y ∈ D.X) : ∃ b ∈ aux_sym_3452 D.L y, aux_sym_4184 D.L y b = x := (aux_lem_2630 (aux_sym_10142 hy)).1.le ((aux_eq_lem_12938 hy).ge hx)
theorem aux_sym_10951 (hx : x ∈ D.X) (hy : y ∈ D.X) {c : ℕ} (hc : 8 * D.n < c) : (0 < aux_sym_7793 D x y ∧ aux_sym_7793 D x y * (1 + aux_decl_452 D y x / c) ≤ 1 ∧
    1 ≤ aux_sym_7793 D x y * (1 + aux_decl_452 D y x) ^ c) ∧ aux_decl_452 D y x ≤ 2 * ((x - y) ⬝ᵥ aux_sym_9137 D.L y *ᵥ y) + ((x - y) ⬝ᵥ aux_sym_9137 D.L y *ᵥ y) ^ 2 ∧
      0 ≤ (x - y) ⬝ᵥ aux_sym_9137 D.L y *ᵥ y := by
  obtain ⟨b, k, rfl⟩ := aux_sym_2719 hx hy
  have h := aux_sym_10142 hy
  have k' := (aux_eq_lem_3024 h).ge k
  obtain ⟨N, m⟩ := aux_exists_lem_70 h
  obtain ⟨s, t, e, f, ht, -⟩ := aux_lem_14089 _ D.L _ h b k'.1
  have q : ∀ i, 0 < 1 - t i ^ 2 := fun i => sub_pos.2 (pow_lt_one₀ (f.pos i).1.le (ht.1 k' i) two_ne_zero)
  obtain ⟨f1, f2, aux_sym_2616, aux_sym_9157⟩ := m.aux_sym_53 h k f fun a => (q a).ne'
  have r : aux_sym_7793 D (aux_sym_4184 D.L y b) y = ∏ a, (1 - t a ^ 2) ^ N (e a) ^ 2 := by
    have a := aux_sym_10665.P.aux_decl_255 aux_lem_6194 aux_lem_11768 hy hx
    rw [aux_sym_7793, mul_comm, ← a, mul_div_cancel_right₀ _ (right_ne_zero_of_mul (a.trans_ne (mul_pos (aux_sym_10665.P.aux_lt_lem_909 aux_lem_6194 aux_lem_11768 hy)
      (aux_sym_10665.P.aux_lt_lem_909 aux_lem_6194 aux_lem_11768 hx)).ne'))]
    exact (aux_sym_4045 (D := aux_sym_10665.P.aux_sym_8370 hy) k' f q).trans (prod_congr rfl fun a _ => by rw [(m.pp _ (aux_iff_lem_1629.1 (f.pos a).2.2.1)).2])
  have := aux_sym_1009 (c := c) (fun a => ⟨q a, div_nonneg (sq_nonneg _) (q a).le, by have := (q a).ne'; field_simp; ring, f1 a⟩)
    (by have : (8 * D.n : ℝ) < c := by exact_mod_cast hc
        linarith) ((m.sq _).symm.trans aux_sym_2616)
  rw [r, aux_sym_9157]
  exact ⟨this.1, this.2, sum_nonneg fun a _ => by have := q a; positivity⟩

theorem AuxStruct196.aux_sym_2926 {N} (m : AuxStruct196 D.L y N) (h : y ∈ aux_sym_8060 D.L) {b} (k : b ∈ aux_sym_3452 D.L y) : N b ^ 2 ≤ D.n ∧ N b ≤ N (aux_sym_4184 D.L y b - y) := by
  have A : ∀ w, N (ad D.L ℝ b *ᵥ w) ≤ N w := fun w => aux_le_lem_7644 (by
    have : 0 ≤ w ⬝ᵥ (aux_sym_9137 D.L y * (1 - ad D.L ℝ b ^ 2)) *ᵥ w := ((aux_eq_lem_3024 h).ge k).2.posSemidef.dotProduct_mulVec_nonneg w
    rwa [← mulVec_mulVec, sub_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, mulVec_sub, dotProduct_sub, ← aux_decl_76 (k.1.sym h), ← m.sq,
      ← m.sq, sub_nonneg] at this)
  have B := (map_sub_le_add N (aux_sym_4184 D.L y b - y) _).trans (add_le_add le_rfl (A (aux_sym_4184 D.L y b - y)))
  rw [aux_eq_lem_13299 k, map_smul_eq_mul, Real.norm_two, (m.pp b k.1).1] at B
  exact ⟨m.top b A, by linarith⟩

theorem aux_sym_373 (aux_sym_3546 : aux_sym_8323) : AuxNs1720 := fun n => ⟨8 * n + 4, by omega, fun D hn x hx y hy => by
  obtain ⟨⟨a1, a2, a3⟩, -⟩ := aux_sym_10951 hx hy (c := 8 * n + 4) (by omega)
  have h := aux_sym_10142 hy
  obtain ⟨N, m⟩ := aux_exists_lem_70 h
  obtain ⟨N', m'⟩ := aux_exists_lem_70 (aux_sym_10142 hx)
  have e : ∀ v, aux_sym_8639 D y v = N v ^ 2 := fun v => (m.sq v).symm
  have e' : ∀ v, aux_sym_8639 D x v = N' v ^ 2 := fun v => (m'.sq v).symm
  have l : (D.n : ℝ) ≤ n := Nat.cast_le.2 hn
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have t := (m.top y m.J).trans l
  refine ⟨a1, a2, a3, fun v => (m.aux_sym_158 x v).trans ?_, fun T p aux_sym_8380 => ?_, ?_, by rw [e]; push_cast; linarith, fun v w => ?_⟩
  · rw [aux_decl_452, e, e, Real.sqrt_sq (apply_nonneg _ _)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_add_of_nonneg_right (apply_nonneg _ _)) (by omega)) (sq_nonneg _)
  · have := p y
    rw [e, e'] at this
    rw [((aux_sym_3546 D y hy).2.2.1 x hx).2.2.1, aux_decl_452, e']
    push_cast
    nlinarith [(m'.top x m'.J).trans l, pow_le_pow_left₀ (apply_nonneg _ _) (map_sub_le_add N' y x) 2, sq_nonneg (N' y - N' x),
      mul_le_mul_of_nonneg_left t aux_sym_8380, mul_nonneg n0 aux_sym_8380]
  · obtain ⟨b, k, rfl⟩ := aux_sym_2719 hx hy
    obtain ⟨A, B⟩ := m.aux_sym_2926 h k
    rw [aux_eq_lem_4620 h k, mul_min_of_nonneg _ _ (Nat.cast_nonneg _), aux_decl_452, e]
    refine (m.aux_sym_6817 h k.1).trans_le (le_min (by push_cast; linarith) (mul_le_mul (by push_cast; linarith)
      (pow_le_pow_left₀ (apply_nonneg _ _) B 2) (sq_nonneg _) (Nat.cast_nonneg _)))
  · rw [e, e, e, ← mul_pow, ← sq_abs (v ⬝ᵥ _)]
    exact ⟨pow_le_pow_left₀ (apply_nonneg _ _) (m.aux_sym_1028 v w) 2, pow_le_pow_left₀ (abs_nonneg _) (m.kl v w) 2⟩⟩

theorem aux_sym_1389 : aux_sym_10278.auxDef_4396 := fun _ => ⟨400, by norm_num, fun D _ x hx v aux_sym_6589 => by
  have h := aux_sym_10142 hx
  obtain ⟨N, m⟩ := aux_exists_lem_70 h
  have e : ∀ v, aux_decl_452 D x v = N (v - x) ^ 2 := fun v => (m.sq _).symm
  have aux_sym_5940 := apply_nonneg N (v - x)
  have η : N (v - x) ≤ 1 / 20 := aux_le_lem_7644 (by rw [e] at aux_sym_6589; push_cast at aux_sym_6589; linarith)
  have H : ∀ z ∈ D.X, -(z ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ v) ≤ -(x ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ v) → N (z - x) ≤ 3 * N (v - x) := fun z hz l => by
    obtain ⟨-, a, b⟩ := aux_sym_10951 hz hx (Nat.lt_succ_self _)
    have c : (z - x) ⬝ᵥ aux_sym_9137 D.L x *ᵥ x ≤ N (z - x) * N (v - x) := le_trans (by
      rw [aux_sym_1750, aux_eq_lem_13542, mulVec_sub, dotProduct_sub, sub_dotProduct z x (_ *ᵥ v)]; linarith) (abs_le.1 (m.kl (z - x) (v - x))).2
    have d := apply_nonneg N (z - x)
    rw [e] at a
    have := pow_le_pow_left₀ b (c.trans (mul_le_mul_of_nonneg_left η d)) 2
    by_contra o
    nlinarith
  have cf : Continuous fun z => -(z ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ v) := (continuous_id.dotProduct continuous_const).neg
  obtain ⟨y, ⟨hy, aux_sym_2778⟩, aux_sym_6281⟩ := (aux_sym_1588 (aux_lem_13689 h) ((1 + N x) ^ 2) (S := {z ∈ D.X | -(z ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ v) ≤ -(x ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ v)})
    ((aux_lem_2630 D.mem).2.inter (isClosed_le cf continuous_const)) fun z hz => (m.sq z).ge.trans (pow_le_pow_left₀ (apply_nonneg _ _) (by
      have := map_add_le_add N (z - x) x
      rw [sub_add_cancel] at this
      linarith [H z hz.1 hz.2]) 2)).exists_isMinOn ⟨x, hx, le_rfl⟩ cf.continuousOn
  have h' := aux_sym_10142 hy
  have y2 := H y hy aux_sym_2778
  have h_step_28263 : ad D.L ℝ y *ᵥ v = 0 := eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_7 h) (dotProduct_eq_zero _ fun w => by
    have : -((ad D.L ℝ w * 1 + 1 * 0) *ᵥ y ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ v) = 0 := AuxNs406.aux_sym_1002 (ad D.L ℝ w) 0 1
      ⟨⟨fun M => -(M *ᵥ y ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ v), fun A B => by rw [add_mulVec, add_dotProduct, neg_add]⟩, fun r A => by
        simp only [smul_mulVec, smul_dotProduct, smul_neg, RingHom.id_apply]⟩ fun s => by
      rw [smul_zero, NormedSpace.exp_zero, mul_one, mul_one, ← aux_sym_8511]
      refine (congrArg (fun z => -(z ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ v)) (one_mulVec y)).trans_le ?_
      exact (le_total _ _).elim (fun o => aux_sym_6281 ⟨exp_mem_lem_9 _ hy, o⟩) aux_sym_2778.trans
    rwa [mul_one, mul_zero, add_zero, aux_eq_lem_10312, neg_dotProduct, neg_neg, aux_eq_lem_8861, neg_eq_zero, dotProduct_comm] at this)
  have aux_sym_9215 : ad D.L ℝ v *ᵥ y = 0 := by rw [aux_eq_lem_10312, h_step_28263, neg_zero]
  obtain ⟨N', m'⟩ := aux_exists_lem_70 h'
  have h_step_20990 : N' (y - v) ≤ 1 / 2 := aux_le_lem_7644 (by
    have := map_sub_le_add N (y - x) (v - x)
    rw [sub_sub_sub_cancel_right] at this
    refine (m'.sq _).trans_le ((m.aux_sym_158 y _).trans (le_trans (b := (1 + 1 / 5) ^ 4 * (1 / 5) ^ 2) ?_ (by norm_num)))
    gcongr <;> linarith)
  have h_step_31393 : ∀ w, ad D.L ℝ v *ᵥ w = 0 → ad D.L ℝ y *ᵥ w = 0 := fun w z => m'.z _ (by
    have a := m'.aux_sym_1028 (y - v) (ad D.L ℝ y *ᵥ w)
    rw [aux_sym_6328, sub_mulVec, aux_sym_211 v, aux_sym_9215, z, aux_eq_zero_lem_1359, zero_mulVec, mulVec_zero, add_zero, sub_zero, aux_eq_lem_10312, map_neg_eq_map,
      (m'.pp _ (aux_lem_13238 h' w)).1] at a
    nlinarith [apply_nonneg N' (ad D.L ℝ y *ᵥ w)])
  refine ⟨y, hy, by rw [e, e]; push_cast; nlinarith [apply_nonneg N (y - x)], fun z hz => ⟨fun o => ?_, fun o => o ▸ aux_sym_9215⟩, h_step_31393⟩
  obtain ⟨b, k, rfl⟩ := aux_sym_2719 hz hy
  have t : aux_sym_2332 D.L y *ᵥ (aux_sym_4184 D.L y b - y) = aux_sym_4184 D.L y b - y := by
    rw [mulVec_sub, aux_eq_lem_13542, aux_sym_2332, add_mulVec, smul_mulVec, sq, ← mulVec_mulVec, h_step_31393 _ o, mulVec_zero, smul_zero, add_zero,
      one_mulVec]
  have a := congrArg (aux_sym_2332 D.L y *ᵥ ·) (aux_eq_lem_13299 k)
  simp only [mulVec_sub _ _ (_ *ᵥ _), mulVec_smul, (aux_lem_19859 h'.1).aux_sym_1028, t, show aux_sym_2332 D.L y *ᵥ b = -b from k.1, aux_eq_lem_13542, aux_eq_lem_14178,
    neg_mulVec] at a
  linear_combination (norm := module) (2⁻¹ : ℝ) • a + (2⁻¹ : ℝ) • aux_eq_lem_13299 k⟩
end aux_sym_6671.aux_sym_9159
