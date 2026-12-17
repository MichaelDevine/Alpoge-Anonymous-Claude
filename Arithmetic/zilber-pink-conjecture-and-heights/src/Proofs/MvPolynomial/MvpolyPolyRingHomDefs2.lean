import Proofs.MvPolynomial.MvpolyPolyRingHomLe11

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7188.H
open MvPolynomial W V K Filter
open Sum (inl inr)
open MvpolyPolyNs67 (aux_sym_924)
open aux_sym_9078.F (aux_sym_4014)

variable {e Q : ℕ} {κ : Type} [Fintype κ]
structure aux_sym_4818 (ω : κ → ℂ) (j : Fin e → κ) (o o' : κ) (q : Fin e → MvPolynomial (Fin e) aux_sym_924) (Q w : ℕ) (B : ℝ) : Prop where
  num : 0 < Q ∧ w ≤ Q ∧ 0 ≤ B
  ind : AlgebraicIndependent aux_sym_4014 (ω ∘ j) ∧ ω o' ≠ 0
  alg : ∀ o, aux_sym_9152 Q (ω ∘ j) (ω o) ∧ aux_sym_9090 B Q (ω o) (ω ∘ j)
  aux_sym_5331 : ∀ i, aux_sym_1601 B Q (q i) ∧ aux_sym_3994 (ω ∘ j) (q i) ≠ 0 ∧ ∀ (v : Fin e → ℂ) (c : Fin 2), v i = (c : ℕ) → aux_sym_3994 v (q i) = 0
  aux_sym_5950 : ∃ m m' : ℕ, ∀ N₀, ∃ N ≥ N₀, ∃ K ≥ 0, ∀ v ∈ aux_sym_9593 ω, v o' ≠ 0 → (∀ i, aux_sym_3994 (v ∘ j) (q i) ≠ 0) → ∃ f, aux_decl_474 q (v ∘ j) f ∧
    ‖v o / v o' * (∏ i, f i) ^ w‖ ^ N * ‖∏ i, f i‖ ^ m ≤ K * ‖v o'‖ ^ m'
def aux_sym_3081 (q : Fin e → MvPolynomial (Fin e) aux_sym_924) (Q : ℕ) (x f : Fin e → ℂ) (l : Fin e × (Fin Q ⊕ Fin 2)) : ℂ :=
  l.2.elim (fun i : Fin Q =>
  ((aux_sym_76 l.1 (q l.1)).map (aux_sym_3994 x)).coeff (Q - i) * f l.1 ^ (Q - i) / ((aux_sym_76 l.1 (q l.1)).map (aux_sym_3994 x)).coeff 0)
  fun c : Fin 2 => f l.1 / (x l.1 - (c : ℕ))
theorem of_complex_lem_634 {q : MvPolynomial (Fin e) aux_sym_924} {B : ℝ} {x : Fin e → ℂ} {i f} (h : aux_sym_1601 B Q q) (h0 : aux_sym_3994 x q ≠ 0)
    (r : aux_sym_3994 (x + Pi.single i f) q = 0) : aux_sym_9152 (Q * Q) x (aux_sym_3994 x q / f) ∧ aux_sym_9090 (B + Q + Q) Q (aux_sym_3994 x q / f) x := by
  obtain ⟨g, hg⟩ : ∃ g : Fin Q → MvPolynomial (Fin e) aux_sym_924, ∀ l, g l = (aux_sym_76 i q).coeff (Q - l) * q ^ (Q - l - 1) := ⟨_, fun _ => rfl⟩
  have s1 : ∀ {p : MvPolynomial (Fin e) aux_sym_924}, aux_sym_1601 (B + Q) Q p → aux_sym_1595 (B + Q) Q 1 p := fun u => u.le (by simp) (by simp)
  have s : ∀ l : Fin Q, aux_sym_1595 (B + Q) Q (Q - l) (g l) := fun l => by
    have := (s1 (h.aux_sym_76 (j := i) (Q - l))).mul ((s1 (h.le (by simp) le_rfl)).pow (Q - l - 1))
    rwa [← hg, show 1 + 1 * (Q - l - 1) = Q - l by omega] at this
  have d := Polynomial.degree_sum_fin_lt g
  have m := Polynomial.monic_X_pow_add d
  have ev : ∀ (χ : _ →+* ℂ) t, (Polynomial.X ^ Q + ∑ l : Fin Q, Polynomial.C (g l) * Polynomial.X ^ (l : ℕ)).eval₂ χ t =
      t ^ Q + ∑ l : Fin Q, χ (g l) * t ^ (l : ℕ) := fun χ t => by
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
  have z : (aux_sym_3994 x q / f) ^ Q + ∑ l : Fin Q, aux_sym_3994 x (g l) * (aux_sym_3994 x q / f) ^ (l : ℕ) = 0 := by
    rw [← aux_decl_442 ((coeff_eval_eq_of_ring_hom_lem (j := i) _ x).trans_ne h0) (Polynomial.natDegree_map_le.trans (aux_lem_31502.1.trans h.1)) ((eval_eq_of_ring_hom_complex_lem_2 _ x f).trans r) (aux_sym_3994 x q)]
    refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
    rw [hg, coeff_eval_eq_of_ring_hom_lem, Polynomial.coeff_map, map_mul, map_pow, pow_sub₀ _ h0 (by omega : 1 ≤ Q - l), pow_one, ← mul_assoc, ← div_eq_mul_inv]
  rw [← ev] at z
  refine ⟨aux_lem_9572 (m.map _).ne_zero (Polynomial.natDegree_add_le_of_degree_le (by simp [Nat.le_mul_self])
    ((Polynomial.natDegree_le_of_degree_le d.le).trans (Nat.le_mul_self Q))) (fun k => ?_) ((Polynomial.eval_map _ _).trans z),
    _, m, z, fun σ v t k => ?_⟩
  · simp only [Polynomial.coeff_add, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_X_pow]
    refine (totalDegree_add _ _).trans (max_le (by split_ifs <;> simp) (totalDegree_finsetSum_le fun l _ => ?_))
    split_ifs
    exacts [(s l).1.trans (Nat.mul_le_mul_right Q (Nat.sub_le _ _)), by simp]
  · refine (AuxNs6544.aux_sym_196 _ _ _ Q (Real.exp (B + Q) * (1 + ‖v‖) ^ Q) t (by positivity) (fun l _ => l.2) (fun l _ => ((s l).2 σ v).trans_eq
      (by rw [Real.exp_nat_mul, pow_mul', ← mul_pow])) ((ev _ t).symm.trans k)).trans ?_
    rw [Finset.card_fin, Real.exp_add (B + Q), mul_right_comm, mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)
theorem aux_lem_21066 {a F g u τ G : ℂ} {K ρ : ℝ} {w N m m' : ℕ} (r : 1 ≤ ρ) (K0 : 0 ≤ K) (h : ‖a * g ^ w‖ ^ N * ‖g‖ ^ m ≤ K * ‖G‖ ^ m')
    (h' : ‖F‖ ≤ ((Q + 1) * ρ) ^ e * ‖g‖) (k : τ = F * u) : ‖a * F ^ w‖ ^ N * ‖τ ^ (m + 1)‖ ≤
      K * (Q + 1) ^ (e * w * N + e * m) * ρ ^ ((e * w + 1) * N + e * m) * ‖G ^ m' * u ^ m * τ‖ := by
  rw [pow_succ]
  nth_rw 1 [k]
  simp only [norm_mul, norm_pow] at h ⊢
  calc _ ≤ (‖a‖ * (((Q + 1) * ρ) ^ e * ‖g‖) ^ w) ^ N * ((((Q + 1) * ρ) ^ e * ‖g‖ * ‖u‖) ^ m * ‖τ‖) := by gcongr
    _ = (‖a‖ * ‖g‖ ^ w) ^ N * ‖g‖ ^ m * (((Q + 1) * ρ) ^ (e * w * N + e * m) * ‖u‖ ^ m * ‖τ‖) * 1 := by
      generalize (Q + 1) * ρ = t; ring
    _ ≤ K * ‖G‖ ^ m' * (((Q + 1) * ρ) ^ (e * w * N + e * m) * ‖u‖ ^ m * ‖τ‖) * ρ ^ N := by
      gcongr
      exact one_le_pow₀ r
    _ = _ := by rw [mul_pow]; generalize (Q + 1 : ℝ) ^ _ = t; ring
theorem aux_sym_10738 (fr : mvpolyCardDef_18) (e n : ℕ) : ∃ c : ℕ, ∀ (κ : Type) [Fintype κ] ω (j : Fin e → κ) o o' q Q w B, Fintype.card κ ≤ n →
    aux_sym_4818 ω j o o' q Q w B → ∀ f, aux_decl_474 q (ω ∘ j) f → ∀ Y : ℝ, Y = (((e + 1) * (Q + 2) * Q : ℕ) + ((e + 1) * (Q + 2) : ℕ) * (B + Q) + 2) ^ c →
      ∃ d, d ≠ 0 ∧ aux_sym_1830 Y d ∧ Le Y (e * w + 1) (d * (ω o / ω o' * (∏ i, f i) ^ w)) fun l : Option _ => l.elim 1 (aux_sym_3081 q Q (ω ∘ j) f) := by
  refine (fr e (n + e)).imp fun c fr κ _ ω j o o' q Q w B hn h f r Y hX => ?_
  obtain ⟨m, m', aux_sym_5420⟩ := h.aux_sym_5950
  obtain ⟨aux_sym_9284, h_step_26348, aux_sym_9577⟩ := h.num
  let ι : Fin e → κ ⊕ Fin e := fun i => inl (j i)
  let a : MvPolynomial (κ ⊕ Fin e) aux_sym_924 := X (inl o) * (∏ i, rename ι (q i)) ^ w
  let a' : MvPolynomial (κ ⊕ Fin e) aux_sym_924 := X (inl o') * (∏ i, X (inr i)) ^ w
  let b := fun l : Fin e × (Fin Q ⊕ Fin 2) => rename ι (l.2.elim (fun i : Fin Q => (aux_sym_76 l.1 (q l.1)).coeff (Q - i) * q l.1 ^ (Q - i - 1))
    fun _ => q l.1)
  let b' := fun l : Fin e × (Fin Q ⊕ Fin 2) => l.2.elim (fun i : Fin Q => (X (inr l.1) : MvPolynomial (κ ⊕ Fin e) aux_sym_924) ^ (Q - i))
    fun c : Fin 2 => X (inr l.1) * (X (ι l.1) - ((c : ℕ) : MvPolynomial (κ ⊕ Fin e) aux_sym_924))
  have e1 : ∀ v : κ ⊕ Fin e → ℂ, aux_sym_3994 v a / aux_sym_3994 v a' = v (inl o) / v (inl o') * (∏ i, aux_sym_3994 (v ∘ ι) (q i) / v (inr i)) ^ w := fun v => by
    simp only [a, a', map_mul, map_pow, map_prod, eval₂Hom_X', eval₂Hom_rename, Finset.prod_div_distrib, div_pow, mul_div_mul_comm]
  have e2 : ∀ v : κ ⊕ Fin e → ℂ, (∀ i, aux_sym_3994 (v ∘ ι) (q i) ≠ 0) → ∀ l, aux_sym_3994 v (b l) / aux_sym_3994 v (b' l) =
      aux_sym_3081 q Q (v ∘ ι) (fun i => aux_sym_3994 (v ∘ ι) (q i) / v (inr i)) l := fun v u ⟨i, l⟩ => by
    obtain l | l := l <;> simp only [b, b', aux_sym_3081, Sum.elim_inl, Sum.elim_inr, eval₂Hom_rename, coeff_eval_eq_of_ring_hom_lem]
    · rw [Polynomial.coeff_map, map_mul, map_pow, map_pow, eval₂Hom_X', pow_sub₀ _ (u i) (by omega : 1 ≤ Q - l), div_pow]
      ring
    · simp [div_div]
  have aux_sym_1305 : ∀ i, f i ≠ 0 := fun i => ne_zero_of_eval_lem_3 ((coeff_eval_eq_of_ring_hom_lem (j := i) _ _).trans_ne (h.aux_sym_5331 i).2.1) ((eval_eq_of_ring_hom_complex_lem_2 _ _ _).trans (r i))
  have u0 : ∀ i, aux_sym_3994 (ω ∘ j) (q i) / f i ≠ 0 := fun i => div_ne_zero (h.aux_sym_5331 i).2.1 (aux_sym_1305 i)
  have x0 : ∀ i (c : Fin 2), ω (j i) - (c : ℕ) ≠ 0 := fun i c z => (h.aux_sym_5331 i).2.1 ((h.aux_sym_5331 i).2.2 _ c (sub_eq_zero.1 z))
  have aux_sym_7858 : (fun i => aux_sym_3994 (ω ∘ j) (q i) / (aux_sym_3994 (ω ∘ j) (q i) / f i)) = f := funext fun i => div_div_cancel₀ (h.aux_sym_5331 i).2.1
  have aux_sym_3389 : 0 ≤ B + Q := by positivity
  have s0 : ∀ {g : MvPolynomial (κ ⊕ Fin e) aux_sym_924} {B' Q'}, aux_sym_1601 B' Q' g → B' ≤ B + Q → Q' ≤ Q → aux_sym_1595 (B + Q) Q 1 g := fun u v v' =>
    u.le (by simpa using v) (by simpa using v')
  have s1 : ∀ i : κ ⊕ Fin e, aux_sym_1595 (B + Q) Q 1 (X i) := fun i => s0 (by simpa using mvpoly_lem_178 i 0) aux_sym_3389 aux_sym_9284
  have s2 : ∀ i, aux_sym_1595 (B + Q) Q 1 (rename ι (q i)) := fun i => s0 ((h.aux_sym_5331 i).1.aux_sym_9758 ι) (by simp) le_rfl
  have n1 : 1 + e * w ≤ (e + 1) * (Q + 2) ∧ Q + 2 ≤ (e + 1) * (Q + 2) := ⟨by nlinarith, by nlinarith⟩
  have aux_sym_6544 : e * (Q + 2) ≤ (e + 1) * (Q + 2) := by nlinarith
  generalize (e + 1) * (Q + 2) = n₀ at n1 aux_sym_6544 hX
  have aux_sym_1186 : n₀ ≤ n₀ * Q ∧ Q * Q ≤ n₀ * Q := ⟨Nat.le_mul_of_pos_right _ aux_sym_9284, Nat.mul_le_mul_right _ (by omega)⟩
  have aux_sym_9071 : B + Q + Q ≤ n₀ * (B + Q) := by
    have : (2 : ℝ) ≤ n₀ := by exact_mod_cast le_add_self.trans n1.2
    nlinarith
  have aux_sym_9878 := (Nat.le_mul_self Q).trans aux_sym_1186.2
  have aux_sym_7098 : ∀ l, aux_sym_1595 (B + Q) Q n₀ (b l) ∧ aux_sym_1595 (B + Q) Q n₀ (b' l) ∧ aux_sym_3994 (Sum.elim ω fun i => aux_sym_3994 (ω ∘ j) (q i) / f i) (b' l) ≠ 0 := by
    rintro ⟨i, l | l⟩ <;> simp only [b, b', Sum.elim_inl, Sum.elim_inr, map_mul, map_pow, map_sub, map_natCast, eval₂Hom_X']
    exacts [⟨((s0 (((h.aux_sym_5331 i).1.aux_sym_76 _).aux_sym_9758 ι) le_rfl le_rfl).mul ((s2 i).pow _)).le aux_sym_3389 (by omega), ((s1 _).pow _).le aux_sym_3389 (by omega),
      pow_ne_zero _ (u0 i)⟩, ⟨(s2 i).le aux_sym_3389 (by omega), ((s1 _).mul (s0 (mvpoly_lem_178 _ l) aux_sym_3389 aux_sym_9284)).le aux_sym_3389 (by omega), mul_ne_zero (u0 i) (x0 i l)⟩]
  have aux_sym_755 := e2 (Sum.elim ω fun i => aux_sym_3994 (ω ∘ j) (q i) / f i) fun i => (h.aux_sym_5331 i).2.1
  have aux_sym_6595 := e1 (Sum.elim ω fun i => aux_sym_3994 (ω ∘ j) (q i) / f i)
  replace aux_sym_755 := fun l => (aux_sym_755 l).trans (congrArg (aux_sym_3081 q Q (ω ∘ j) · l) aux_sym_7858)
  replace aux_sym_6595 := aux_sym_6595.trans (congrArg (fun g : Fin e → ℂ => ω o / ω o' * (∏ i, g i) ^ w) aux_sym_7858)
  rw [hX, ← aux_sym_6595, ← funext aux_sym_755]
  refine fr _ _ _ ι _ _ (e * m) _ a a' ((∏ i, rename ι (q i)) ^ (m + 1)) (X (inl o') ^ m' * (∏ i, X (inr i)) ^ m * ∏ i, rename ι (q i))
    b b' (by simpa using hn) (by simpa using aux_sym_6544.trans aux_sym_1186.1) (by omega) (Nat.succ_pos _) (by positivity) h.ind.1 (Sum.rec (fun o => ⟨aux_lem_13630 (h.alg o).1 aux_sym_9878,
      (h.alg o).2.le (by linarith [Q.cast_nonneg (α := ℝ)]) aux_sym_9878⟩) fun i => (of_complex_lem_634 (h.aux_sym_5331 i).1 (h.aux_sym_5331 i).2.1 (r i)).imp (aux_lem_13630 · aux_sym_1186.2)
        (·.le aux_sym_9071 aux_sym_9878)) (((s1 _).mul ((card_prod_mem_of_mvpoly_lem_5 _ s2).pow w)).le aux_sym_3389 (by simpa using n1.1))
    (((s1 _).mul ((card_prod_mem_of_mvpoly_lem_5 _ fun i => s1 _).pow w)).le aux_sym_3389 (by simpa using n1.1)) ?_ ?_ aux_sym_7098 (fun i => ⟨(i, inr 0), (i, inr 1), ?_, ?_⟩)
    fun N₀ => (aux_sym_5420 N₀).imp fun N ⟨u, K, K0, aux_sym_5420⟩ => ⟨u, K * (Q + 1) ^ (e * w * N + e * m), by positivity, fun v aux_sym_6589 v1 v2 ρ r1 r2 => ?_⟩
  · simp only [a', map_mul, map_pow, map_prod, eval₂Hom_X']
    exact mul_ne_zero h.ind.2 (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => u0 i))
  · simp only [map_pow, map_prod, eval₂Hom_rename]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => (h.aux_sym_5331 i).2.1)
  · exact (eval₂Hom_rename _ _ _ _).trans_ne (h.aux_sym_5331 i).2.1
  · have := x0 i 0
    have := x0 i 1
    simp only [aux_sym_755, aux_sym_3081, ι, Sum.elim_inl, Sum.elim_inr, Function.comp]
    field_simp
    simp
  · rw [e1]
    simp only [a', map_mul, map_pow, map_prod, eval₂Hom_X', eval₂Hom_rename] at v1 v2 ⊢
    have t0 := fun i => Finset.prod_ne_zero_iff.1 (ne_zero_pow m.succ_ne_zero v2) i (Finset.mem_univ i)
    obtain ⟨g, g1, g2⟩ := aux_sym_5420 (v ∘ inl) (mvpoly_complex_iff_lem.2 fun R z => (aeval_rename _ _ R).symm.trans (mvpoly_complex_iff_lem.1 aux_sym_6589 _
      ((aeval_rename _ _ R).trans z))) (left_ne_zero_of_mul v1) t0
    have aux_sym_8244 : ‖∏ i, aux_sym_3994 (v ∘ ι) (q i) / v (inr i)‖ ≤ ((Q + 1) * ρ) ^ e * ‖∏ i, g i‖ := by
      rw [norm_prod, norm_prod, ← Fin.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
      have c0 := (coeff_eval_eq_of_ring_hom_lem (j := i) _ _).trans_ne (t0 i)
      have c1 := (eval_eq_of_ring_hom_complex_lem_2 _ _ _).trans (g1 i)
      have := AuxNs6544.aux_sym_196 _ _ _ Q ρ _ (zero_le_one.trans r1) (fun l _ => l.2) (fun l _ => ((congrArg norm (e2 v t0 (i, inl l))).ge.trans
        (r2 (i, inl l)).2).trans (le_self_pow₀ r1 (Nat.sub_ne_zero_of_lt l.2))) (aux_decl_442 c0 (Polynomial.natDegree_map_le.trans
          (aux_lem_31502.1.trans (h.aux_sym_5331 i).1.1)) c1 (aux_sym_3994 (v ∘ ι) (q i) / v (inr i)))
      rwa [norm_div _ (g i), div_le_iff₀ (norm_pos_iff.2 (ne_zero_of_eval_lem_3 c0 c1)), Finset.card_fin] at this
    have aux_sym_10718 : ∏ i, aux_sym_3994 (v ∘ ι) (q i) = (∏ i, aux_sym_3994 (v ∘ ι) (q i) / v (inr i)) * ∏ i, v (inr i) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => (div_mul_cancel₀ _ (left_ne_zero_of_mul (by simpa [b'] using (r2 (i, inr 0)).1 :
        v (inr i) * v (ι i) ≠ 0))).symm
    exact aux_lem_21066 r1 K0 g2 aux_sym_8244 aux_sym_10718
theorem aux_sym_6360 (fr : mvpolyCardDef_18) (e n : ℕ) : ∀ᶠ c : ℕ in atTop, ∀ (κ : Type) [Fintype κ] ω (j : Fin e → κ) o o' q Q w B, Fintype.card κ ≤ n →
    aux_sym_4818 ω j o o' q Q w B → ∃ d, d ≠ 0 ∧ aux_sym_1830 ((Q + B + 2) ^ c) d ∧ aux_sym_5128 q (ω ∘ j) ((Q + B + 2) ^ c) w (d * (ω o / ω o')) := by
  classical
  obtain ⟨c₁, l1⟩ := aux_sym_10738 fr e n
  have pl : aux_sym_360 fun y => y ^ e * (2 * ((e + 1) * (y + 2) * y) + 2) ^ c₁ + ((2 * ((e + 1) * (y + 2) * y) + 2) ^ c₁ + (e * y + 1) * y) := by
    repeat' with_reducible first | exact aux_sym_360.const _ | exact aux_sym_360.aux_decl_6 | apply aux_sym_360.add | apply aux_sym_360.mul | apply aux_sym_360.pow
  refine pl.mono fun c pl κ _ ω j o o' q Q w B hn h => ?_
  obtain ⟨aux_sym_9284, h_step_26348, aux_sym_9577⟩ := h.num
  replace l1 := l1 κ ω j o o' q Q w B hn h
  obtain ⟨Y, hY, aux_sym_3415, aux_sym_2778⟩ : ∃ Y : ℝ, Y = (((e + 1) * (Q + 2) * Q : ℕ) + ((e + 1) * (Q + 2) : ℕ) * (B + Q) + 2) ^ c₁ ∧ 0 ≤ Y ∧
      (Q ^ e : ℕ) * Y + (Y + (e * w + 1 : ℕ) * Q) ≤ (Q + B + 2) ^ c := by
    refine ⟨_, rfl, by positivity, le_trans ?_ ((le_abs_self _).trans (pl (Q + B) (by positivity)))⟩
    have a : (Q : ℝ) ≤ Q + B := le_add_of_nonneg_right aux_sym_9577
    have b : (w : ℝ) ≤ Q + B := (Nat.cast_le.2 h_step_26348).trans a
    simp only [add_comm B, two_mul]
    push_cast
    gcongr
  obtain ⟨T, hT⟩ : ∃ T : Fin e → Polynomial ℂ, ∀ i, (aux_sym_76 i (q i)).map (aux_sym_3994 (ω ∘ j)) = T i := ⟨_, fun _ => rfl⟩
  have t0 : ∀ i, (T i).coeff 0 ≠ 0 := fun i => hT i ▸ (coeff_eval_eq_of_ring_hom_lem _ _).trans_ne (h.aux_sym_5331 i).2.1
  have t1 : ∀ i, (T i).natDegree ≤ Q := fun i => hT i ▸ Polynomial.natDegree_map_le.trans (aux_lem_31502.1.trans (h.aux_sym_5331 i).1.1)
  have t2 : ∀ i r, r ∈ (T i).roots ↔ aux_sym_3994 (ω ∘ j + Pi.single i r) (q i) = 0 := fun i r => by
    rw [Polynomial.mem_roots fun z => t0 i (by rw [z, Polynomial.coeff_zero]), ← eval_eq_of_ring_hom_complex_lem_2, hT, Polynomial.IsRoot]
  have aux_sym_9222 : ∀ i (c : Fin 2), -(ω (j i) - (c : ℕ)) ∈ (T i).roots := fun i c => (t2 i _).2 ((h.aux_sym_5331 i).2.2 _ c (by simp))
  have aux_sym_8421 : ∀ {Γ : Type} [LinearOrder Γ] (ν : ℂ → Γ), ∃ f, aux_decl_474 q (ω ∘ j) f ∧ ∀ i, ∀ r ∈ (T i).roots, ν (f i) ≤ ν r := fun ν => by
    choose f f1 f2 using fun i => (T i).roots.toFinset.exists_min_image ν ⟨_, Multiset.mem_toFinset.2 (aux_sym_9222 i 0)⟩
    exact ⟨f, fun i => (t2 i _).1 (Multiset.mem_toFinset.1 (f1 i)), fun i r u => f2 i r (Multiset.mem_toFinset.2 u)⟩
  obtain ⟨F, f1, f2⟩ : ∃ F : Finset (Fin e → ℂ), F.card ≤ Q ^ e ∧ ∀ f, f ∈ F ↔ aux_decl_474 q (ω ∘ j) f :=
    ⟨Fintype.piFinset fun i => (T i).roots.toFinset, (Fintype.card_piFinset _).trans_le ((Finset.prod_le_pow_card _ _ Q fun i _ =>
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (t1 i))).trans_eq (by simp)),
      fun f => Fintype.mem_piFinset.trans (forall_congr' fun i => Multiset.mem_toFinset.trans (t2 i _))⟩
  choose! d d0 d1 d2 using fun f u => l1 f ((f2 f).1 u) Y hY
  have d3 : ∀ s ⊆ F, aux_sym_1830 ((Q ^ e : ℕ) * Y) (∏ f ∈ s, d f) := fun s u => aux_sym_3091.mono (aux_sym_3091.aux_decl_100 s d (fun _ => Y) fun f v => d1 f (u v)) (by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((Finset.card_le_card u).trans f1)) aux_sym_3415)
  have aux_sym_5663 : ∀ f ∈ F, (∏ f ∈ F, d f) * (ω o / ω o') * (∏ i, f i) ^ w = (∏ f ∈ F.erase f, d f) * (d f * (ω o / ω o' * (∏ i, f i) ^ w)) :=
    fun f u => by rw [← Finset.prod_erase_mul F d u]; ring
  refine ⟨_, Finset.prod_ne_zero_iff.2 d0, aux_sym_3091.mono (d3 F subset_rfl) ((le_add_of_nonneg_right (by positivity)).trans aux_sym_2778),
    fun O => (aux_sym_8421 O.valuation).imp fun f u => ⟨u.1, ?_⟩, fun φ => (aux_sym_8421 fun z => ‖φ z‖).imp fun f u => ⟨u.1, ?_⟩⟩
  · have a : ∀ i, ∀ r ∈ (T i).roots, f i / r ∈ O := fun i r v => (O.valuation_le_one_iff _).1
      ((map_div₀ _ _ _).trans_le (div_le_one_of_le₀ (u.2 i r v) zero_le'))
    have := (d2 f ((f2 f).2 u.1)).1 O 1 (by
      rintro (_ | ⟨i, l | l⟩) <;> simp only [one_mul, Option.elim, aux_sym_3081, Sum.elim_inl, Sum.elim_inr, hT]
      exacts [O.one_mem, coeff_mem_of_subring_complex_lem (O := O.toSubring) (t0 i) (a i) _, neg_mem_iff.1 (div_neg (f i) ▸ a i _ (aux_sym_9222 i l))])
    rw [one_pow, one_mul] at this
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((d3 _ (F.erase_subset f)).1.tower_top (A := O))
    rw [aux_sym_5663 f ((f2 f).2 u.1)]
    exact mul_mem (hy ▸ y.2) this
  · have a : ∀ i, ∀ r ∈ (T i).roots, ‖φ (f i / r)‖ ≤ 1 := fun i r v => by
      rw [map_div₀, norm_div]; exact div_le_one_of_le₀ (u.2 i r v) (norm_nonneg _)
    have b : (2 : ℝ) ^ Q ≤ Real.exp Q := Real.exp_one_pow Q ▸ pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp 1]) Q
    have b' : (1 : ℝ) ≤ Real.exp Q := Real.one_le_exp Q.cast_nonneg
    have := ((d2 f ((f2 f).2 u.1)).2 φ).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      ((pi_norm_le_iff_of_nonneg (Real.exp_pos Q).le).2 (by
        rintro (_ | ⟨i, l | l⟩) <;> simp only [Function.comp_apply, Option.elim, aux_sym_3081, Sum.elim_inl, Sum.elim_inr, hT]
        exacts [by simpa using b', (aux_le_lem_3082 (t0 i) (t1 i) φ (a i) _).trans b, le_trans (by
          simpa only [div_neg, map_neg, norm_neg] using a i _ (aux_sym_9222 i l)) b'])) _) (Real.exp_pos _).le)
    rw [aux_sym_5663 f ((f2 f).2 u.1), map_mul, norm_mul]
    refine (mul_le_mul ((d3 _ (F.erase_subset f)).2 φ) this (norm_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 aux_sym_2778

end aux_sym_6671.aux_sym_7188.H
