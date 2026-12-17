import Proofs.IntermediateField.IntermediateFieldMatrixDetLe9
import Proofs.NumberField.NumberFieldMatrixFinrank50
import Proofs.Polynomial.PolyMatrixAlgHomEq4

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_7922
open aux_sym_6671.aux_sym_2902 hiding k
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_2902.AuxStruct26 aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.aux_sym_4702.aux_sym_6157.aux_sym_6412 aux_sym_6671.AuxNs462.T
open aux_sym_6671.AuxNs6498 (aux_sym_10430 aux_sym_79 auxDef_501 aux_sym_360 auxDef_8790 AuxStruct76)
variable {Fs : ℕ → ℕ} {aux_sym_9860 : aux_sym_10109} {T : aux_sym_6157} {m : T.aux_sym_6412} {j l : ℕ} {f f' : T.R}

section
open MvPolynomial (aeval monomial)
def aux_sym_10920 (m : T.aux_sym_6412) (j : ℕ) (f : T.R) : Prop := ∃ μ : m.κ →₀ ℕ, (μ.sum fun _ e => e) ≤ j ∧ f = aeval m.z (monomial μ (1 : aux_sym_4014))
theorem aux_lem_4151 (i : m.κ) : aux_sym_10920 m 1 (m.z i) := ⟨.single i 1, by simp, (MvPolynomial.aeval_X _ _).symm⟩
theorem aux_lem_31916 : aux_sym_10920 m 0 1 := ⟨0, by simp, by simp⟩
theorem aux_sym_10920.mul : aux_sym_10920 m j f → aux_sym_10920 m l f' → aux_sym_10920 m (j + l) (f * f') := fun ⟨μ, a, b⟩ ⟨ν, c, d⟩ =>
  ⟨μ + ν, (Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl).trans_le (add_le_add a c), by
    rw [b, d, ← map_mul, MvPolynomial.monomial_mul, one_mul]⟩
theorem aux_sym_10920.pow (h : aux_sym_10920 m j f) (n : ℕ) : aux_sym_10920 m (j * n) (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact aux_lem_31916
  | succ n i => rw [pow_succ]; exact i.mul h
theorem of_finset_lem_156 {a r : ℕ} (e : m.κ ≃ (Fin (a + 1) → Fin r)) (A : Finset (Fin r)) (i : Fin r) : aux_sym_10920 m r (aux_sym_255 e A i) := by
  have : aux_sym_10920 m A.card (∏ l ∈ A, m.z (aux_sym_62 e l i)) := by
    induction A using Finset.cons_induction with
    | empty => exact aux_lem_31916
    | cons a A h u => rw [Finset.prod_cons, Finset.card_cons, mul_comm]; exact u.mul (aux_lem_4151 _)
  have := this.mul ((aux_lem_4151 (aux_sym_62 e i i)).pow (r - A.card))
  rwa [one_mul, Nat.add_sub_cancel' ((Finset.card_le_univ A).trans_eq (Fintype.card_fin r))] at this
theorem aux_lem_8133 {σ K : Type} [Field K] {R : ℕ} (b : 65536 ≤ R) {c : ℤ} (u : |c| ≤ 1) {μ : σ →₀ ℕ} (l : (μ.sum fun _ e => e) ≤ R) :
    aux_sym_4729.AuxNs30 R (monomial μ (c : K)) := by
  classical
  refine ⟨(MvPolynomial.totalDegree_monomial_le _ _).trans l, fun ν => ?_⟩
  rw [MvPolynomial.coeff_monomial]
  split_ifs
  exacts [aux_sym_4729.M.aux_lem_15005 b u, aux_sym_4729.AuxNs924.aux_sym_738 (aux_sym_4729.K.P.aux_sym_105 b)]
theorem aux_sym_10920.aux_sym_251 (h : aux_sym_10920 m j f) {R : ℕ} (l : j ≤ R) (b : 65536 ≤ R) (c : ℤ) (u : |c| ≤ 1) (e : f' = c * f) : aux_sym_4729.M.aux_sym_5458 m R f' := by
  obtain ⟨μ, v, w⟩ := h
  refine ⟨_, aux_lem_8133 b u (v.trans l), ?_⟩
  rw [e, w, MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, map_one, one_mul, map_intCast]
theorem aux_sym_10920.sf (h : aux_sym_10920 m j f) {R : ℕ} (l : j ≤ R) (b : 65536 ≤ R) : aux_sym_4729.M.AuxNs367 m R f := by
  refine ⟨_, Polynomial.monic_X_sub_C f, (Polynomial.natDegree_X_sub_C_le f).trans (by omega), fun i => ?_, by simp⟩
  rcases i with _ | _ | i
  · exact h.aux_sym_251 l b (-1) (by simp) (by simp)
  · exact aux_lem_31916.aux_sym_251 R.zero_le b 1 (by simp) (by simp)
  · exact h.aux_sym_251 l b 0 (by simp) (by simp [Polynomial.coeff_X])
end

theorem aux_lem_19975 (aux_sym_8744 : aux_sym_4729.AuxStruct114 Fs) (aux_sym_4440 : auxDef_9806) (aux_sym_1028 : primeComplexDef_21) (aux_sym_9439 : aux_sym_4729.M.AuxNs3205 Fs aux_sym_9860) (dep : aux_sym_4729.aux_sym_3388.auxDef_5346 Fs aux_sym_9860) (fin : aux_sym_4729.Z.auxDef_5734 Fs)
    (aux_sym_1427 : aux_sym_4729.M.auxDef_5151 Fs aux_sym_9860) (aux_sym_1704 : aux_sym_4729.M.auxDef_11956 Fs) (aux_sym_8874 : aux_sym_4729.M.auxDef_9806 Fs) : aux_sym_4729.M.auxDef_10502 (aux_sym_4729.aux_sym_8270 Fs) aux_sym_9860 := by
  intro D C aux_sym_6930 aux_sym_2158 s0
  have ch := aux_sym_8744.aux_sym_78 s0.1
  obtain ⟨T, o, m, z⟩ := aux_sym_9439.aux_sym_8248 aux_sym_2158 s0 aux_sym_4729.M.aux_sym_862
  have is := z.is
  have m0 := z.aux_decl_170.1
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, -⟩ := aux_sym_1028 T D D o 1 C m (aux_sym_6640 D) is
  obtain ⟨a, e, v, -⟩ := is.aux_sym_7313
  replace v : ∀ x, ∃ s : ℂ, ∀ i, T.ev x (m.z i) = s * ∏ j, C.θ 3 (aux_sym_283 o 1 x) (e i j) := v
  have B := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨q, ql, q0, hd⟩ : aux_sym_4729.aux_sym_3388.auxDef_9874 aux_sym_6930 (Fs aux_sym_6930) C := by rw [aux_sym_2158]; exact dep D aux_sym_6930 _ s0 le_rfl
  obtain ⟨c, c0, hd⟩ : ∃ c : ℝ, 0 < c ∧ ∀ y ∈ D.X, ∃ α, H.aux_sym_8996 D q α ∧
      c * H.complexNormFinsetDef_15 D (C.θ 3) (C.𝒯 3) y ≤ H.complexNormFinsetDef_15 D (C.θ 3) (C.𝒯 3) (H.aux_sym_192 D α y) ^ 2 := by
    have p : (0 : ℝ) < Fs aux_sym_6930 := Nat.cast_pos.2 (by omega)
    exact ⟨_, inv_pos.2 p, fun y h => (hd 2 (by omega) y h).imp fun _ k => ⟨k.1, (inv_mul_le_iff₀ p).2 k.2⟩⟩
  obtain ⟨M, n, 𝒜, aux_sym_1545, -, f1, sq, f2⟩ := fin D (Fs aux_sym_6930) _ z.sd le_rfl q ql q0
  choose d hk using fun i => aux_exists_lem_317 (f1.2.1.choose_spec.2 i).1.1
  choose g hg using fun i => aux_sym_5404 _ _ (hk i)
  choose c₁ c1 c2 using fun t : Fin (n + 1) × m.κ => norm_le_lem_71 m (aux_lem_8148 (g := g t.1) (m.aux_sym_7014 t.2))
  have aux_sym_3129 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨j₀, -⟩ := Function.ne_iff.1 (B.model.ne _ aux_sym_3129)
  obtain ⟨A₀, a0, -⟩ := B.model.aux_sym_4076 _ aux_sym_3129
  haveI : Nonempty (Fin (n + 1) × C.𝒯 3 × Fin (C.r 3)) := ⟨0, ⟨A₀, a0⟩, j₀⟩
  have key := fun t : C.𝒯 3 × Fin (C.r 3) => aux_sym_4440 T m (Fin (n + 1) × C.𝒯 3 × Fin (C.r 3)) _ _ (fun i => T.ρ (g i.1)⁻¹ (aux_sym_255 e i.2.1 i.2.2) ^ 2)
    ((∑ t, c₁ t) ^ (C.r 3 * 2) * (C.𝒯 3).card ^ 2 / c) (Nat.mul_pos j₀.pos two_pos) (by
      simpa only [one_mul, mul_two] using aux_lem_10103 (of_finset_lem_107 e t.1 t.2) (aux_lem_17953 (m.aux_sym_7014 (aux_sym_62 e t.2 t.2)) (C.r 3)))
    (fun i => aux_lem_17953 (aux_lem_8148 (of_finset_lem_107 _ _ _)) 2) fun x => by
      obtain ⟨β, k, l⟩ := hd _ (aux_sym_6691 x).1
      obtain ⟨i, δ, dl, rfl⟩ := f2 β k
      obtain ⟨j, n, u⟩ := ne_zero_of_complex_lem_82 nnnormHom (B.model.ne _ (aux_sym_6691 x).1)
      obtain ⟨j', n', u'⟩ := ne_zero_of_complex_lem_82 nnnormHom (B.model.ne _ (aux_sym_6691 (g i • x)).1)
      obtain ⟨A, k', aux_sym_4537⟩ := (C.𝒯 3).exists_max_image (fun A => ‖∏ l ∈ A, C.θ 3 (aux_sym_283 o 1 (g i • x)) l / C.θ 3 (aux_sym_283 o 1 (g i • x)) j'‖) ⟨_, a0⟩
      rw [norm_sum_eq_of_complex_lem_7 _ ⟨1, one_ne_zero, (one_smul _ _).symm⟩ n u] at l
      replace l := l.trans_eq (congrArg (· ^ 2) (norm_sum_eq_of_complex_lem_7 _ ((B.sep _ (aux_sym_6691 (g i • x)).1 _ (k.1.2.2.2 _ (aux_sym_6691 x).1)).2
        ⟨δ, dl, (aux_lem_12298 _ _ _).trans (by rw [aux_sym_9087 _ _ x (hg i)]; exact aux_eq_lem_2869 _ _)⟩) n' u'))
      have l1 := (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun _ _ => norm_nonneg _) t.1.2) c0.le).trans (l.trans
        (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.sum_le_card_nsmul _ _ _ aux_sym_4537) 2))
      have aux_sym_1247 := (c2 (i, aux_sym_62 e j j) (g i • x) _ (aux_sym_7790 (v _) n' nnnormHom u').1).trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun t _ => c1 t) (Finset.mem_univ _)) (norm_nonneg _))
      have aux_sym_2187 : ‖T.ev x (aux_sym_255 e t.1 t.2)‖ ≤ ‖T.ev x (m.z (aux_sym_62 e j j))‖ ^ C.r 3 * ‖∏ k ∈ t.1.1, C.θ 3 (aux_sym_283 o 1 x) k / C.θ 3 (aux_sym_283 o 1 x) j‖ := by
        exact_mod_cast (aux_sym_7790 (v x) n nnnormHom u).2 t.1 t.2
      have aux_sym_3490 : ‖_‖ ≤ ‖T.ev x (m.z (aux_sym_62 e j j))‖ := (aux_sym_7790 (v x) n nnnormHom u).1 (aux_sym_62 e t.2 t.2)
      have s0 := Finset.sum_nonneg fun t (_ : t ∈ Finset.univ) => c1 t
      refine .trans ?_ (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ (i, ⟨A, k'⟩, j')) (by positivity))
      rw [T.aux_sym_2867] at aux_sym_1247
      rw [← le_div_iff₀' c0, nsmul_eq_mul] at l1
      rw [map_mul, map_pow, map_pow, aux_eq_lem_303, inv_inv, aux_lem_13469 (v _) n', div_self n', one_pow, mul_one, norm_mul, norm_pow, norm_pow, norm_mul,
        norm_pow]
      refine (mul_le_mul (aux_sym_2187.trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) aux_sym_1247 _) l1 (norm_nonneg _) (by positivity)))
        (pow_le_pow_left₀ (norm_nonneg _) (aux_sym_3490.trans aux_sym_1247) _) (by positivity) (by positivity)).trans_eq ?_
      ring
  have aux_sym_7356 := fun i => (aux_sym_1704 T m (Fs (Fs (Fs aux_sym_6930))) m0.up).1 m (g i) m0.up
    ((aux_sym_1427 (Fs (Fs aux_sym_6930)) T D D o 1 3 m z.aux_sym_9570.up).1 D 1 3 m (g i) _ z.aux_sym_9570.up (sq i) (hg i).symm)
  have aux_sym_6612 := f1.1
  have r1 : C.r 3 ≤ Fs aux_sym_6930 := le_trans (by
    rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact Nat.le_self_pow a.succ_ne_zero _) m0.2.1
  have r2 := ((Finset.card_le_univ (C.𝒯 3)).trans_eq (by rw [Fintype.card_finset, Fintype.card_fin])).trans
    (aux_sym_8744.pow (Fs aux_sym_6930) (a := 2) (c := C.r 3))
  have aux_sym_1252 := aux_sym_8744.mul (Fs aux_sym_6930) (a := C.r 3) (c := 2)
  have aux_sym_8663 := aux_sym_8744.mul (Fs (Fs (Fs aux_sym_6930))) (a := n + 1) (by omega) (aux_sym_8744.mul (Fs (Fs aux_sym_6930)) r2 (c := C.r 3))
  have aux_sym_1726 := aux_sym_8744.aux_sym_111 (Fs (Fs (Fs aux_sym_6930))) (a := (Fs (Fs (Fs aux_sym_6930))))
  replace key := fun t : C.𝒯 3 × Fin (C.r 3) => aux_sym_8874 T m (Fs (Fs (Fs (Fs aux_sym_6930)))) m0.up (Fin (n + 1) × C.𝒯 3 × Fin (C.r 3)) _
    (fun i => T.ρ (g i.1)⁻¹ (aux_sym_255 e i.2.1 i.2.2) ^ 2) (by simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] using aux_sym_8663)
    (((of_finset_lem_156 e t.1 t.2).mul ((aux_lem_4151 (aux_sym_62 e t.2 t.2)).pow (C.r 3))).sf (by omega) (by omega))
    (fun i => by rw [← map_pow]; exact (aux_sym_7356 i.1).2.1 _ (((of_finset_lem_156 e _ _).pow 2).sf (by omega) (by omega))) _ rfl (key t)
  refine ⟨(Fs (Fs (Fs aux_sym_6930))).factorial, by omega, Nat.factorial_pos _, aux_sym_4729.M.of_prime_lem_133 (aux_sym_4729.M.aux_lem_9917 (aux_sym_4729.M.of_complex_lem_823 key) (aux_sym_4729.M.of_complex_lem_823 fun i => (aux_sym_7356 i).2.2.2)) ?_⟩
  rintro p V - - ⟨k, iso⟩ h y hy _ ⟨j, n, u, A, hA, rfl⟩
  obtain ⟨x, rfl, aux_sym_7014⟩ : ∃ x, aux_sym_283 o 1 x = y ∧ T.ev x (m.z (aux_sym_62 e j j)) = 1 := by
    obtain ⟨x, rfl, -⟩ := aux_sym_8407 y hy
    exact ⟨(Units.mk0 _ (aux_ne_zero_lem_204 (v x) n))⁻¹ • x, aux_sym_2531 _ _, by simp [aux_sym_4673, aux_ne_zero_lem_204 (v x) n]⟩
  obtain ⟨⟨i, A', l⟩, k⟩ := k (⟨A, hA⟩, j) x
  obtain ⟨j', n', u'⟩ := ne_zero_of_complex_lem_82 V.valuation.toMonoidWithZeroHom (B.model.ne _ (aux_sym_6691 (g i • x)).1)
  refine ⟨𝒜 i, ∏ l ∈ A'.1, C.θ 3 (aux_sym_283 o 1 (g i • x)) l / C.θ 3 (aux_sym_283 o 1 (g i • x)) j', aux_sym_4729.M.aux_sym_5302 aux_sym_8744 (aux_sym_4729.M.aux_lem_30134 s0) (sq i) (hk i), ?_⟩
  rw [← aux_sym_9087 _ _ x (hg i), ← (aux_sym_6691 _).2.2.2, ← (aux_sym_6691 _).2.2.2]
  refine ⟨⟨j', n', fun l => (V.valuation_le_one_iff _).1 (u' l), _, A'.2, rfl⟩, ?_, fun ⟨s, t⟩ => ⟨s, ((iso i).2 _).1 (T.aux_sym_1126 _ _ _ ▸ t)⟩⟩
  have aux_sym_529 := (V.valuation_le_one_iff _).2 (aux_mem_lem_769 (fun i => by rw [aux_eq_lem_2985 (v x) n, aux_sym_7014, one_mul]; exact prod_mem fun _ _ => u _)
    (((iso i).1 (T.ρ (g i)⁻¹ (m.z (aux_sym_62 e j' j')))).1 (by rw [aux_eq_lem_28]; exact m.aux_le_lem_1756 bot_le (m.aux_mem_lem_1810 V _))))
  rw [aux_eq_lem_303, inv_inv] at aux_sym_529
  rw [map_mul, map_pow, aux_lem_13469 (v x) n, aux_sym_7014, div_self n, one_pow, one_pow, one_mul, mul_one, mul_one, map_pow, map_pow, aux_eq_lem_303, inv_inv] at k
  exact k.trans (pow_le_pow_left₀ zero_le (((aux_sym_7790 (v _) n' V.valuation.toMonoidWithZeroHom u').2 _ _).trans
    (mul_le_of_le_one_left' (pow_le_one' aux_sym_529 _))) 2)
end aux_sym_6671.aux_sym_7922
