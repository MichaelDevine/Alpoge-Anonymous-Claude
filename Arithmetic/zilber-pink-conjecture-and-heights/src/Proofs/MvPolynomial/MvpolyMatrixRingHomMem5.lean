import Proofs.MvPolynomial.MvpolyMatrixSubmoduleDefs2

set_option autoImplicit false

noncomputable section
namespace AuxNs893.P
open aux_sym_9078 aux_sym_2832 Matrix Complex MvPolynomial
open aux_sym_3620 (aux_sym_6058 E aux_sym_8248 Le)
open aux_sym_2832.aux_sym_7288 (AuxStruct297 ht aux_sym_638 complexDef_631 auxDef_6)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local irreducible] aux_sym_3620.E
variable {g r M R : ℕ}

theorem aux_sym_3519 (G : AuxStruct184) (l : aux_sym_3875) {𝔲 : Sub r} (D : AuxNs462 g r M 𝔲) {p : aux_sym_3628 (g + r)} (hp : p ∈ aux_sym_10858 g r) {n N : ℕ}
    (h : D.AuxStruct232 (D.aux_sym_251 p) n) (hn : n ≤ N) : ∃ 𝔥, aux_sym_2832.aux_sym_7570 𝔥 (aux_sym_2836 (0 : aux_sym_3628 (0 + 0)) p) ∧ aux_sym_1601 𝔥 N ∧
      ∀ T ∈ aux_sym_10858 g r, aux_sym_2832.aux_sym_7570 𝔥 (aux_sym_2836 (0 : aux_sym_3628 (0 + 0)) T) → T ∈ D.aux_sym_251 p := by
  have key : ∀ g' r' (hg : g = g') (hr : r = r') (β : aux_sym_3628 (g + r) → aux_sym_3628 (g' + r')), (∀ T i j,
      β T (i.cast (by rw [hg, hr])) (j.cast (by rw [hg, hr])) = T i j) → ∀ 𝔥 : Lie (g + r), ∃ h_step_36266 : Lie (g' + r'),
        (∀ T, aux_sym_2832.aux_sym_7570 h_step_36266 (β T) ↔ aux_sym_2832.aux_sym_7570 𝔥 T) ∧ ∀ N, aux_sym_1601 𝔥 N → aux_sym_1601 h_step_36266 N := by
    rintro _ _ rfl rfl β h 𝔥
    exact ⟨𝔥, fun T => by rw [show β T = T from Matrix.ext (h T)], fun _ => id⟩
  have e : ∀ i : Fin (g + r), i.cast (by simp) = aux_sym_6586 0 0 g r (.inr i) := fun i => by
    induction i using Fin.addCases <;> ext <;> simp [aux_sym_6586]
  obtain ⟨𝔥, T₀, aux_sym_6438, aux_sym_6135, aux_sym_1912⟩ := h
  obtain ⟨γ, aux_sym_8407, T, aux_sym_6691, rfl⟩ := aux_sym_1912.le (aux_mem_lem_2483 _ (aux_mem_lem_1481 _ hp))
  obtain ⟨𝔨, aux_sym_5404⟩ := aux_exists_lem_379 G γ 𝔥
  obtain ⟨aux_sym_9087, -, aux_sym_7089⟩ := aux_lem_4573 G l (aux_sym_9218 l aux_sym_8407) aux_sym_5404
  obtain ⟨-, aux_sym_4226, aux_sym_3940, -⟩ := aux_sym_7089 T aux_sym_6691.1
  obtain ⟨h_step_36266, c1, c2⟩ := key _ _ (zero_add g).symm (zero_add r).symm (aux_sym_2836 0) (fun T i j => by simp [e, aux_sym_2836]) 𝔨
  replace aux_sym_4226 := aux_sym_4226 (aux_sym_6438.aux_lem_26489.1 aux_sym_6691)
  refine ⟨h_step_36266, (c1 _).2 aux_sym_4226, c2 _ (aux_lem_21235 (aux_sym_9087 _ aux_sym_6135) hn), fun T' _ h => ?_⟩
  obtain ⟨T', aux_sym_10146, rfl⟩ := aux_sym_3940.ge (aux_sym_4226.aux_lem_26489.2 ((c1 _).1 h))
  exact aux_sym_1912.ge ⟨γ, aux_sym_8407, T', aux_sym_6438.aux_eq_lem_15017 (aux_sym_6438.aux_lem_26489.1 aux_sym_6691) ▸ aux_sym_10146, rfl⟩

theorem aux_lem_26632 (l : aux_sym_3875) {𝔲 : Sub r} {D : AuxNs462 g r M 𝔲} (al : D.aux_sym_9507) {p : aux_sym_3628 (g + r)} (hp : p ∈ aux_sym_10858 g r) :
    D.aux_sym_3558 (D.aux_sym_251 p) < (g + r) ^ 2 + 1 := by
  obtain ⟨𝔭, a, b⟩ := (l.fld_1691 g r).2.1
  have c := aux_le_lem_2017 (show aux_sym_2974 𝔲 p ≤ 𝔭 from fun A h =>
    (a A).2 ((((l.fld_1691 g r).2.2 p hp).2.2.2.2.2 𝔲 D.symm).1.2.1 A h)) p
  have d := AuxNs462.finrank_eq_lem_9 l al hp
  rw [(b p hp).2.2, mul_add, mul_one, ← sq] at c
  have := Nat.le_self_pow two_ne_zero (g + r)
  omega

theorem solve {n C Y U X N : ℝ} {c : ℕ} (c0 : 0 < c) (n1 : 1 ≤ n) (C0 : 0 ≤ C) (aux_sym_3759 : 0 ≤ N) (aux_sym_3415 : 0 ≤ Y) (hN : N ≤ Y ^ c)
    (h : n ≤ C * N ^ (1 / ((2 * c : ℕ) : ℝ))) (hY : Y ≤ n * (U * X)) : n ≤ C ^ 2 * (U * X) := by
  have z0 : 0 ≤ N ^ (1 / ((2 * c : ℕ) : ℝ)) := Real.rpow_nonneg aux_sym_3759 _
  have aux_sym_7014 : (N ^ (1 / ((2 * c : ℕ) : ℝ))) ^ 2 ≤ Y := (pow_le_pow_iff_left₀ (by positivity) aux_sym_3415 c0.ne').1 (by
    rwa [← pow_mul, one_div, Real.rpow_inv_natCast_pow aux_sym_3759 (by omega)])
  refine le_of_mul_le_mul_left ?_ (show 0 < n by linarith)
  nlinarith [pow_le_pow_left₀ (by linarith) h 2, mul_le_mul_of_nonneg_left (aux_sym_7014.trans hY) (sq_nonneg C)]

theorem aux_lem_19675 (H : aux_sym_10496) : auxDef_5764 := by
  intro aux_sym_1573 iso aux_sym_6174 aux_sym_7872 aux_sym_6787 aux_sym_4329 aux_sym_9958 h_step_8831 g M lv r 𝔲 D R aux_sym_1480 μ hμ 𝒢 h𝒢 a d t ar p hp h_step_51675 aux_sym_9867
  classical
  have cl : ∀ s, AuxNs4199 g r M s := fun s => by
    induction s with
    | zero => exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
    | succ s ih => exact aux_sym_302 H aux_sym_1573 iso aux_sym_6174 aux_sym_4329 aux_sym_9958 h_step_8831 lv ih
  obtain ⟨aux_sym_7269, aux_sym_2561⟩ := aux_le_lem_2319 lv aux_sym_1480.1
  have aux_sym_804 := lv.mono (show 7 ≤ 9 by norm_num) le_rfl
  have al := H.alg g M lv r 𝔲 D
  obtain ⟨a1, a2, t0⟩ := aux_le_lem_3008 H.h0 ar
  obtain ⟨aux_sym_7014, -⟩ := aux_sym_196 H.h0 (n := 2 * M ^ 2) (by have := lv.1; positivity)
  rw [show ex (1 / ((2 * M ^ 2 : ℕ) : ℂ)) = aux_sym_9820 M by rw [aux_sym_9820]; push_cast; rfl] at aux_sym_7014
  obtain ⟨k, _, aux_sym_5336, aux_sym_5555⟩ := a1.elim aux_sym_7014
  have := aux_sym_7288.intermediate_field_number_field_of_complex_lem k h_step_51675
  have fin := (aux_sym_7288.finrank_le_of_number_field_complex_lem k _ (aux_sym_7288.aux_lem_16176 k (aux_sym_638 (D.θ p)))).1
  obtain ⟨n, hn⟩ : ∃ n, n = (aux_sym_7288.aux_sym_8668 k (aux_sym_638 (D.θ p))).ncard := ⟨_, rfl⟩
  have n1 : 1 ≤ n := hn ▸ (Set.ncard_pos fin).2 ⟨_, RingEquiv.refl ℂ, fun _ _ => rfl, rfl⟩
  have dg : aux_sym_235 (Sum.elim a (aux_sym_638 (D.θ p))) (n * (d * (2 * M ^ 2))) := ⟨_, this, (aux_sym_7288.aux_lem_17749
    (fun L c => (H.G.f.fld_1436 L c).1) k h_step_51675 hn.ge).trans (Nat.mul_le_mul_left n aux_sym_5336), by
      rintro (i | i)
      exacts [le_sup_left (a := k) (aux_sym_5555 (.inl i)), aux_sym_7288.aux_lem_16176 k _ i]⟩
  have hb := cl _ 𝔲 D R aux_sym_1480 μ hμ 𝒢 h𝒢 a _ t p hp t0 a2 dg aux_sym_9867 (aux_lem_26632 H.l al hp.1)
  obtain ⟨U, hU⟩ : ∃ U, U = E 45 (E (600 * ((g + r) ^ 2 + 1)) R) := ⟨_, rfl⟩
  have lR := aux_sym_3620.aux_le_lem_6896 (600 * ((g + r) ^ 2 + 1)) R
  have aux_sym_5034 : ∀ {x}, x ≤ E 45 R → x ≤ U := fun h => (h.trans (aux_sym_3620.aux_le_lem_7464 45 lR)).trans_eq hU.symm
  have aux_sym_2295 := aux_sym_5034 (aux_sym_3620.aux_le_lem_6896 45 R)
  have h_step_22266 := aux_sym_7269.mono aux_sym_2295
  have aux_sym_8753 : (2 : ℝ) ≤ U := by exact_mod_cast le_trans (by norm_num) h_step_22266
  have mU : ((2 * M ^ 2 : ℕ) : ℝ) ≤ U :=
    Nat.cast_le.2 (aux_sym_5034 (aux_sym_3620.up (aux_sym_3620.aux_sym_10407 aux_sym_7269 (Le.mono (j := 3) (Le.mul Le.aux_sym_373 (Le.pow (Le.aux_decl_256 aux_sym_2561) Le.aux_sym_373))))))
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (n * (d * (2 * M ^ 2)) : ℕ) + t + 2 := ⟨_, rfl⟩
  rw [← hY] at hb
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h_step_19918 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 n1
  have aux_sym_5471 : (2 : ℝ) ≤ d + t + 2 := by linarith
  have aux_sym_6754 : ((n * (d * (2 * M ^ 2)) : ℕ) : ℝ) + 2 ≤ Y := by linarith
  have aux_sym_10151 : 2 ≤ Y := by linarith [Nat.cast_nonneg (α := ℝ) (n * (d * (2 * M ^ 2)))]
  have aux_sym_9243 : Y ≤ n * (U * (d + t + 2)) := by
    have aux_sym_8407 : 1 ≤ (n : ℝ) * U := by nlinarith
    rw [hY, Nat.cast_mul, Nat.cast_mul]
    nlinarith [mul_le_mul_of_nonneg_left mU (mul_nonneg (by linarith : (0 : ℝ) ≤ n) d0),
      mul_le_mul_of_nonneg_right aux_sym_8407 (show 0 ≤ t + 2 by linarith)]
  have aux_sym_822 : ∀ (σ : ℂ ≃+* ℂ), ∀ p' ∈ aux_sym_10858 g r, (aux_sym_638 (D.θ p') = fun i => σ (aux_sym_638 (D.θ p) i)) →
      ∃ N : ℕ, (N : ℝ) ≤ Y ^ (E 1 U * U) ∧ D.AuxStruct232 (D.aux_sym_251 p') N := fun σ p' m e => by
    have w := aux_sym_9569 h_step_22266 aux_sym_10151 (by linarith) (le_mul_of_one_le_left (by linarith) (by linarith))
      (show E (600 * ((g + r) ^ 2 + 1)) R ≤ U from (aux_sym_3620.aux_le_lem_6896 45 _).trans_eq hU.symm)
    have aux_sym_3055 := aux_sym_9569 (y := Y) (e := 1) h_step_22266 aux_sym_10151 (by linarith) (le_mul_of_one_le_left (by linarith) (by linarith))
      (le_trans (by norm_num) h_step_22266)
    obtain ⟨N, aux_sym_8407, aux_sym_6691⟩ := aux_sym_6787 g M aux_sym_804 r 𝔲 D R aux_sym_1480 p' m _ _ (aux_lem_26564 H.h0 (U := U)
      ((dg.map σ).aux_decl_157 le_rfl fun k h i => by rw [e]; exact h (.inr i))
      (fun i => by rw [e]; exact (eq_of_ring_hom_complex_lem_8 H.h0 σ _).trans_le ((hb i).trans w)) (by positivity) (by
        rw [Fintype.card_prod, Fintype.card_fin]
        exact aux_sym_5034 (aux_sym_3620.up (aux_sym_3620.aux_sym_10407 aux_sym_7269 (Le.mono (j := 1) (Le.mul (Le.aux_decl_256 aux_sym_1480.2.1) (Le.aux_decl_256 aux_sym_1480.2.1)))))))
    refine ⟨N, aux_sym_8407.trans ?_, aux_sym_6691⟩
    rw [pow_mul]
    refine (pow_le_pow_left₀ (by positivity) (aux_sym_373 h_step_22266 aux_sym_10151 ?_) _).trans
      (pow_le_pow_right₀ (one_le_pow₀ (by linarith)) (aux_sym_5034 le_rfl))
    generalize (U * Y) ^ U = W at aux_sym_3055 ⊢
    have aux_sym_2416 : W ≤ U * W := le_mul_of_one_le_left (by linarith) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right aux_sym_8753 (show 0 ≤ U * W by linarith)]
  have ch : ∀ ξ ∈ aux_sym_7288.aux_sym_8668 k (aux_sym_638 (D.θ p)), ∃ p', aux_sym_638 (D.θ p') = ξ ∧ D.aux_sym_3558 (D.aux_sym_251 p') = D.aux_sym_3558 (D.aux_sym_251 p) ∧
      p' ∈ AuxNs473 (aux_sym_10858 g r) D.θ 𝒢 a ∧ ¬ D.AuxNs156 (AuxNs473 (aux_sym_10858 g r) D.θ 𝒢 a) p' ∧
      ∃ N : ℕ, (N : ℝ) ≤ Y ^ (E 1 U * U) ∧ D.AuxStruct232 (D.aux_sym_251 p') N := by
    rintro _ ⟨σ, x, rfl⟩
    have s2 : σ (aux_sym_9820 M) = aux_sym_9820 M := x _ (aux_sym_5555 (.inr ()))
    obtain ⟨p', c, -⟩ := al.1.aux_sym_7594 σ s2 p hp.1
    obtain ⟨aux_sym_7167, aux_sym_4350, aux_sym_725, aux_sym_5151⟩ := eq_of_mvpoly_ring_hom_lem_47 H.G al h𝒢 (fun i => x _ (aux_sym_5555 (.inl i))) s2 c hp aux_sym_9867
    exact ⟨p', aux_sym_5151, aux_sym_7167, aux_sym_4350, aux_sym_725, aux_sym_822 σ p' aux_sym_4350.1 aux_sym_5151⟩
  choose! f f1 f2 aux_sym_2616 aux_sym_9157 aux_sym_3991 using ch
  have c0 : 0 < E 1 U * U := Nat.mul_pos (lt_of_lt_of_le (by norm_num) (h_step_22266.E 1)) (lt_of_lt_of_le (by norm_num) h_step_22266)
  have c1 : 2 * (E 1 U * U) ≤ E 2 U :=
    aux_sym_3620.aux_sym_302 h_step_22266 (Le.mono (j := 2) (Le.mul Le.aux_sym_373 (Le.mul (Le.aux_decl_256 le_rfl) (Le.aux_decl_256 (aux_sym_3620.aux_le_lem_6896 1 U)))))
  have aux_sym_3129 : 1 ≤ Y ^ (E 1 U * U) := one_le_pow₀ (by linarith)
  have key : (n : ℝ) ≤ E 30 (E 2 U) * (⌊Y ^ (E 1 U * U)⌋₊ : ℝ) ^ (1 / ((2 * (E 1 U * U) : ℕ) : ℝ)) := by
    by_contra hc
    obtain ⟨q, m, j⟩ := aux_sym_7872 g M aux_sym_804 r 𝔲 D _ (aux_lem_3443 aux_sym_1480 (aux_sym_3620.aux_sym_8093 2 aux_sym_2295)) 0 0 _ _ (Nat.zero_le _) (Nat.zero_le _) (by omega) c1
      (of_mvpoly_subfield_lem_4 _ _ h𝒢 (aux_sym_3620.aux_sym_8093 2 aux_sym_2295) (a := a) (K := ⊤) fun _ => trivial) 0 ⟨isSymm_zero, Subsingleton.elim (α := aux_sym_3628 0) _ _,
        (congrArg PosDef (Subsingleton.elim (α := Matrix (Fin 0) (Fin 0) ℝ) _ 1)).mpr PosDef.one⟩ (D.aux_sym_3558 (D.aux_sym_251 p))
      ⌊Y ^ (E 1 U * U)⌋₊ (fin.toFinset.image f) (Nat.le_floor (by rwa [Nat.cast_one])) (fun q m => by
        obtain ⟨ξ, x, rfl⟩ := Finset.mem_image.1 m
        replace x := fin.mem_toFinset.1 x
        obtain ⟨N, aux_sym_8407, aux_sym_6691⟩ := aux_sym_3991 ξ x
        exact ⟨aux_sym_2616 ξ x, f2 ξ x, aux_sym_3519 H.G H.l D (aux_sym_2616 ξ x).1 aux_sym_6691 (Nat.le_floor aux_sym_8407)⟩) (fun q m q' m' e => by
        obtain ⟨ξ, x, rfl⟩ := Finset.mem_image.1 m
        obtain ⟨aux_sym_444, x', rfl⟩ := Finset.mem_image.1 m'
        exact congrArg f ((f1 ξ (fin.mem_toFinset.1 x)).symm.trans ((eq_of_complex_lem_200 e).symm.trans
          (f1 aux_sym_444 (fin.mem_toFinset.1 x'))))) (by
        rw [Finset.card_image_of_injOn (f := f) fun ξ x aux_sym_444 x' e => (f1 ξ (fin.mem_toFinset.1 x)).symm.trans
          (by rw [e]; exact f1 aux_sym_444 (fin.mem_toFinset.1 x')), ← Set.ncard_eq_toFinset_card _ fin, ← hn]
        exact lt_of_not_ge hc)
    obtain ⟨ξ, x, rfl⟩ := Finset.mem_image.1 m
    exact aux_sym_9157 ξ (fin.mem_toFinset.1 x) j
  have aux_sym_3958 := solve c0 h_step_19918 (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by linarith) (Nat.floor_le (by linarith)) key aux_sym_9243
  obtain ⟨N, aux_sym_8407, aux_sym_6691⟩ := aux_sym_822 (RingEquiv.refl ℂ) p hp.1 rfl
  have h_step_35245 := h_step_22266.E 33
  have c2 : ((E 30 (E 2 U) : ℕ) : ℝ) * U ≤ E 33 U := by
    rw [aux_sym_3620.aux_eq_lem_9873]
    exact_mod_cast aux_sym_3620.aux_sym_302 h_step_22266 (Le.mono (j := 1) (Le.mul (Le.aux_decl_256 le_rfl) (Le.aux_decl_256 (aux_sym_3620.aux_le_lem_6896 32 U))))
  have aux_sym_10146 : Y ≤ (E 33 U * (d + t + 2)) ^ 2 := (aux_sym_9243.trans (mul_le_mul_of_nonneg_right aux_sym_3958 (by positivity))).trans
    (le_trans (le_of_eq (by ring)) (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right c2 (show 0 ≤ d + t + 2 by linarith)) 2))
  refine ⟨N, (aux_le_lem_3820 h_step_35245 aux_sym_5471 ?_).trans (pow_le_pow_right₀ (by linarith) ?_), aux_sym_6691⟩
  · refine ((aux_sym_8407.trans (pow_le_pow_left₀ (by linarith) aux_sym_10146 _)).trans ((pow_mul _ _ _).ge.trans
      (aux_sym_9569 h_step_35245 aux_sym_5471 (by positivity) le_rfl (aux_sym_3620.up c1)))).trans (le_mul_of_one_le_left (by positivity) ?_)
    exact Nat.one_le_cast.2 (le_trans (by norm_num) h_step_35245)
  · simp only [hU, aux_sym_3620.aux_eq_lem_9873]
    exact aux_sym_3620.aux_le_lem_9176 (by omega) R

end AuxNs893.P
