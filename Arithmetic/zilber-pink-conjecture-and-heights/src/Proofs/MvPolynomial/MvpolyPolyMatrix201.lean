import Proofs.Matrix.MatrixDetZmod22
import Proofs.MvPolynomial.MvpolyPolyMatrix186
set_option autoImplicit false
noncomputable section

namespace aux_sym_6671.aux_sym_6966.Q
open Matrix Complex aux_sym_6671.Z.AuxNs34
open MvPolynomial hiding funext
open W (AuxNs188 aux_sym_1830 AuxNs173 Le)
open W.MvpolyPolyNs67 (aux_lem_9000)
open aux_sym_6671.aux_sym_10665.P (aux_sym_10006)
open aux_sym_9078.F (aux_sym_4014)
variable {D : AuxStruct54} {κ : Type} {M k w : ℕ} {f : aux_sym_3583 D.n ℝ → ℂ}

theorem of_complex_lem_34 (h : D.AuxStruct153 M k f) (c : ℂ) : D.AuxStruct153 M k fun x => c * f x :=
  ⟨(aux_sym_10006 D).smul_mem h.1 c, fun γ g x q => (congrArg (c * ·) (h.2 γ g x q)).trans (mul_left_comm _ _ _)⟩
def aux_sym_176 (k : ℕ) (z : κ → ℂ) (I : κ × κ) : ℂ := z I.1 * z I.2 ^ k
theorem aux_eq_lem_2920 (b : ℂ) (σ : ℂ ≃+* ℂ) (z : κ → ℂ) (I : κ × κ) : aux_sym_176 k (b • σ ∘ z) I = b ^ (k + 1) * σ (aux_sym_176 k z I) := by
  simp only [aux_sym_176, Pi.smul_apply, smul_eq_mul, Function.comp, map_mul, map_pow]; ring
theorem eq_of_complex_lem_535 [Fintype κ] (σ : ℂ ≃+* ℂ) {P : MvPolynomial κ ℂ} (h : P.IsHomogeneous k) (c : ∀ μ, σ (P.coeff μ) = P.coeff μ)
    (a : ℂ) (u : κ → ℂ) : eval (a • fun i => σ (u i)) P = a ^ k * σ (eval u P) := by
  rw [aux_eq_lem_10476 h, aux_sym_2902.MvpolyMatrixNs39.aux_lem_7174, show map (σ : ℂ →+* ℂ) P = P from MvPolynomial.ext _ _ fun μ => (coeff_map _ _ _).trans (c μ)]
theorem complex_ne_zero_of_mvpoly_ring_hom_lem (aux_sym_1771 : aux_sym_298.auxDef_11976) (aux_sym_10256 : F.aux_sym_3740) (C : D.AuxNs171) (wt : AuxStruct23.aux_sym_7418 D 3 (C.θ 3) (k + 1)) {z : aux_sym_3583 D.n ℝ → κ → ℂ}
    (aux_sym_4243 : ∀ i, D.AuxStruct153 3 w (z · i)) (nz : ∀ x ∈ D.X, ∃ i, z x i ≠ 0) (aux_sym_10814 : ∀ k f g φ, D.AuxStruct153 3 k f → D.AuxStruct153 3 k g → D.aux_sym_8435 φ →
      (∀ y ∈ D.X, f y = φ y * g y) → (∀ y ∈ D.X, g y = 0) ∨ ∀ y ∈ D.X, φ y = φ D.y₀) {e : ℕ}
    {P : κ → MvPolynomial (Fin (C.r 3)) ℂ} (hP : ∀ i, (P i).IsHomogeneous e ∧ ∀ μ, IsAlgebraic ℚ ((P i).coeff μ))
    (P0 : ∃ y ∈ D.X, ∃ i, eval (C.θ 3 y) (P i) ≠ 0) (par : ∀ y ∈ D.X, ∃ s : ℂ, (fun i => eval (C.θ 3 y) (P i)) = s • z y)
    {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) {s : ℂ} (s0 : s ≠ 0) (hs : ∀ i, s * C.θ 3 y i ∈ aux_sym_4014) {i₀ : κ} (n : s ^ w * aux_sym_176 k (z y) (i₀, i₀) = 1)
    {σ : ℂ ≃+* ℂ} (hσ : ∀ a ∈ aux_sym_4014, σ a = a) : ∀ x ∈ D.X, ∃ x' ∈ D.X, ∃ a : ℂ, a ≠ 0 ∧ C.θ 3 x' = a • σ ∘ C.θ 3 x ∧
      ∀ I, aux_sym_176 k (z x') I = a ^ w * σ (aux_sym_176 k (z x) I) := by
  obtain ⟨c, -⟩ := aux_sym_1771 D
  have aux_sym_2634 := hσ _ (aux_mem_lem_1129 C three_pos dvd_rfl)
  have ex := C.ex 3 σ three_pos dvd_rfl aux_sym_2634
  have aux_sym_2417 : ∀ I, D.AuxStruct153 3 ((k + 1) * w) fun x => aux_sym_176 k (z x) I := fun I => by
    rw [add_one_mul, add_comm, mul_comm]; exact aux_lem_6664 (aux_sym_4243 _) (aux_sym_7250 (aux_sym_4243 _) k)
  obtain ⟨G, aux_sym_4045, g1⟩ : ∃ G : κ × κ → aux_sym_3583 D.n ℝ → ℂ, (∀ I, D.AuxStruct153 3 ((k + 1) * w) (G I)) ∧ ∀ x ∈ D.X, ∀ x' (a : ℂ),
      C.θ 3 x' = a • σ ∘ C.θ 3 x → ∀ I, G I x' = a ^ w * σ (aux_sym_176 k (z x) I) := by
    choose Q aux_sym_1323 aux_sym_1492 using fun I => (wt.2 _ _).1 (aux_sym_2417 I)
    choose Q' aux_sym_4257 aux_sym_9620 using fun I => aux_sym_5331 1 σ (aux_sym_1323 I)
    exact ⟨fun I x => eval (C.θ 3 x) (Q' I), fun I => (wt.2 _ _).2 ⟨_, aux_sym_4257 I, fun _ _ => rfl⟩, fun x q x' a b I =>
      (aux_sym_9620 I (C.θ 3 x) (C.θ 3 x') a ((one_mulVec _).trans b)).trans (by rw [aux_sym_1492 I x q])⟩
  have cr : ∀ I J, ∀ x ∈ D.X, G I x * aux_sym_176 k (z x) J - G J x * aux_sym_176 k (z x) I = 0 := fun I J => by
    obtain ⟨y, hy, i, n⟩ := P0
    refine (aux_sym_7103.P.aux_sym_4779 aux_sym_10256 (fun x => eval (C.θ 3 x) (P i)) ((wt.2 _ _).2 ⟨_, (hP i).1, fun _ _ => rfl⟩).1
      (fun x => G I x * aux_sym_176 k (z x) J - G J x * aux_sym_176 k (z x) I) ((aux_sym_10006 D).sub_mem (aux_lem_6664 (aux_sym_4045 I) (aux_sym_2417 J)).1 (aux_lem_6664 (aux_sym_4045 J) (aux_sym_2417 I)).1)
      fun x' q => mul_eq_zero.2 (or_iff_not_imp_left.2 fun n => ?_)).resolve_left fun h => n (h y hy)
    obtain ⟨x, u, m, b⟩ := aux_sym_7103.P.aux_decl_16 C three_pos dvd_rfl aux_sym_2634 x' q
    obtain ⟨hx, -, a, -, aux_sym_10896⟩ := ex.2 x x' u m b
    obtain ⟨t, ht⟩ := par x hx
    obtain ⟨t', ht'⟩ := par x' q
    replace ht : ∀ j, eval (C.θ 3 x) (P j) = t * z x j := congrFun ht
    replace ht' : ∀ j, eval (C.θ 3 x') (P j) = t' * z x' j := congrFun ht'
    have t0 := left_ne_zero_of_mul ((ht' i).symm.trans_ne n)
    have : z x' = (t'⁻¹ * (a ^ e * σ t)) • σ ∘ z x := funext fun j => by
      have := ht' j
      rw [aux_sym_10896, eq_of_complex_lem_535 σ (hP j).1 fun μ => hσ _ (aux_sym_7103.P.iff_of_complex_lem_70.2 ((hP j).2 μ)), ht, map_mul, ← mul_assoc] at this
      exact ((eq_inv_mul_iff_mul_eq₀ t0).2 this.symm).trans (mul_assoc _ _ _).symm
    rw [g1 x hx x' a aux_sym_10896, g1 x hx x' a aux_sym_10896, this, aux_eq_lem_2920, aux_eq_lem_2920]
    ring
  haveI : Nonempty κ := ⟨i₀⟩
  choose! j hj using nz
  have m0 : ∀ x ∈ D.X, aux_sym_176 k (z x) (j x, j x) ≠ 0 := fun x q => mul_ne_zero (hj x q) (pow_ne_zero _ (hj x q))
  have g2 : ∀ x ∈ D.X, ∀ I, G (j x, j x) x / aux_sym_176 k (z x) (j x, j x) * aux_sym_176 k (z x) I = G I x :=
    fun x q I => by rw [div_mul_eq_mul_div, sub_eq_zero.1 (cr _ I x q), mul_div_cancel_right₀ _ (m0 x q)]
  have aux_sym_3129 := right_ne_zero_of_mul_eq_one n
  have aux_sym_8244 := (aux_sym_10814 _ _ _ (fun x => G (j x, j x) x / aux_sym_176 k (z x) (j x, j x)) (aux_sym_4045 (i₀, i₀)) (aux_sym_2417 (i₀, i₀)) (of_complex_lem_481 c (fun I => (aux_sym_4045 I).1.1) (fun I => (aux_sym_2417 I).1.1)
    (fun x q => ⟨_, m0 x q⟩) g2) fun x q => (g2 x q _).symm).resolve_left fun h => aux_sym_3129 (h y hy)
  have aux_sym_10718 := (g2 y hy (i₀, i₀)).trans (g1 y hy y (s⁻¹ * σ s) (funext fun i => ((eq_inv_mul_iff_mul_eq₀ s0).2
    ((hσ _ (hs i)).symm.trans (map_mul σ _ _))).trans (mul_assoc _ _ _).symm) _)
  rw [mul_pow, mul_assoc, ← map_pow, ← map_mul, n, map_one, mul_one, inv_pow, ← eq_inv_of_mul_eq_one_right n,
    mul_eq_right₀ aux_sym_3129] at aux_sym_10718
  intro x hx
  obtain ⟨x', u, m, b⟩ := ex.1 x hx
  obtain ⟨-, q, a, a0, e⟩ := ex.2 x x' u m b
  exact ⟨x', q, a, a0, e, fun I => by rw [← g1 x hx x' a e, ← g2 x' q I, (aux_sym_8244 x' q).trans ((aux_sym_8244 y hy).symm.trans aux_sym_10718), one_mul]⟩
theorem aux_sym_3097 {A : Type} [Fintype κ] {X : Set A} {B B' : ℝ} {d : ℕ} {a : A → ℂ} {b : A → κ → ℂ}
    (h : AuxNs188 X B k (fun x => d * a x) b) (e : ℕ) (l : B + e ≤ B') : AuxNs188 X B' k (fun x => (d * e : ℕ) * a x) b :=
  aux_lem_11839 ((aux_lem_9000 _ _ κ _ _ e _ 1 _ _ 0 one_pos h).2.2.2.1 e ⟨isIntegral_natCast e, fun σ => by
    rw [map_natCast, norm_natCast]; exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)⟩) l
      fun _ _ => by push_cast; ring
theorem aux_sym_4795 {ι : Type} [Fintype ι] {p : ι → ℕ → ℝ → Prop} (m : ∀ i d B, p i d B → ∀ (e : ℕ) B', B + e ≤ B' → p i (d * e) B')
    (h : ∀ i, ∃ d B, 0 < d ∧ p i d B) : ∃ d B, 0 < d ∧ ∀ i, p i d B := by
  choose d B d0 h using h
  choose e he using fun i => Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  obtain ⟨A, hA⟩ := Finite.bddAbove_range fun i => B i + e i
  exact ⟨_, A, Finset.prod_pos fun i _ => d0 i, fun i => he i ▸ m i _ _ (h i) _ _ (hA ⟨i, rfl⟩)⟩

theorem aux_sym_9820 (aux_sym_1771 : aux_sym_298.auxDef_11976) (aux_sym_10256 : F.aux_sym_3740) (iq : ringHomComplexDef_17) : auxDef_7219 := by
  rintro D C r w z Δ ⟨y, hy, η, -, s, s0, hs⟩ em ⟨aux_sym_6643, -, e, P, hP, P0, par⟩
  obtain ⟨k, wt⟩ := (aux_sym_5404 C).full
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 wt.1
  have nz : ∀ x ∈ D.X, ∃ i, z x i ≠ 0 := fun x q => (em.aux_sym_722 x q).elim fun a h =>
    Function.ne_iff.1 fun e => h.1 ((congrArg _ e).trans (dotProduct_zero a))
  obtain ⟨i₀, n⟩ := nz y hy
  have n := mul_ne_zero (pow_ne_zero w s0) (mul_ne_zero n (pow_ne_zero k n))
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (s ^ w * aux_sym_176 k (z y) (i₀, i₀))⁻¹ wt.1
  have aux_sym_9724 := ne_zero_pow k.succ_ne_zero (hρ.trans_ne (inv_ne_zero n))
  have aux_sym_4243 := fun i => of_complex_lem_34 (em.aux_sym_4243 i) ρ
  replace nz := fun x q => (nz x q).imp fun i => mul_ne_zero aux_sym_9724
  have key := @complex_ne_zero_of_mvpoly_ring_hom_lem D _ k w aux_sym_1771 aux_sym_10256 C wt (fun x => ρ • z x) aux_sym_4243 nz em.aux_sym_10814 e P hP P0 (fun x q => (par x q).elim fun t h =>
    ⟨t / ρ, by rw [smul_smul, div_mul_cancel₀ _ aux_sym_9724, h]⟩) y hy s s0 (fun i => aux_sym_7103.P.iff_of_complex_lem_70.2 (hs i).1.tower_top.isAlgebraic) i₀ (by
      rw [show aux_sym_176 k (ρ • z y) _ = _ from aux_eq_lem_2920 ρ (.refl ℂ) _ _, hρ, mul_left_comm]; exact inv_mul_cancel₀ n)
  have it : ∀ i, W.Int D.X Set.univ (k + 1) (fun x => C.θ 3 x i ^ w) fun x => ρ • z x := fun i =>
    (em.int 3 (k + 1) _ three_pos (of_complex_lem_34 (aux_sym_7103.P.aux_lem_8273 (aux_sym_7103.P.of_complex_lem_817 wt i) w) (ρ ^ (k + 1))⁻¹)).imp fun _ q => ⟨q.1, q.2.1, fun x m => by
      have := (W.AuxNs6496.aux_sym_3318 (RingHom.id ℂ) (fun n => (q.2.1 n).1) ρ _ _).trans (mul_eq_zero_of_right _ (q.2.2 x m))
      rwa [mul_inv_cancel_left₀ (pow_ne_zero _ aux_sym_9724)] at this⟩
  change ∀ i, D.AuxStruct153 3 w fun x => (ρ • z x) i at aux_sym_4243
  change ∀ x ∈ D.X, ∃ i, (ρ • z x) i ≠ 0 at nz
  obtain ⟨d, B, d0, h⟩ := aux_sym_4795 (p := Sum.elim (fun i d B => AuxNs188 D.X B w (fun x => d * (ρ • z x) i ^ (k + 1)) (C.θ 3))
    fun i d B => AuxNs188 D.X B (k + 1) (fun x => d * C.θ 3 x i ^ w) fun x => ρ • z x)
    (by rintro (i | i) d B h e B' l <;> exact aux_sym_3097 h e l) (by
      rintro (i | i)
      · obtain ⟨Q, aux_sym_1323, aux_sym_1492⟩ := (wt.2 _ _).1 (aux_sym_7103.P.aux_lem_8273 (aux_sym_4243 i) (k + 1))
        refine iq _ _ _ _ _ _ ⟨Polynomial.X - Polynomial.C Q, Polynomial.monic_X_sub_C Q, fun m => ⟨?_, fun _ => trivial⟩,
          fun x q => by rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]; exact sub_eq_zero.2 (aux_sym_1492 x q)⟩ fun σ c x q => ?_
        · rw [Polynomial.natDegree_X_sub_C]
          rcases m with _ | _ | m
          exacts [by simpa using aux_sym_1323.neg, by simpa using isHomogeneous_one _ _, by
            simpa [Polynomial.coeff_X] using isHomogeneous_zero _ _ _]
        · obtain ⟨x', q', a, a0, e1, e2⟩ := key c x q
          exact ⟨x', q', a⁻¹, by rw [e1, inv_smul_smul₀ a0], by
            rw [pow_succ', pow_succ', inv_pow]; exact (eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ a0)).2 (e2 (i, i)).symm⟩
      refine iq _ _ _ _ _ _ (it i) fun σ c x q => ?_
      obtain ⟨x', q', a, a0, e1, e2⟩ := key c x q
      obtain ⟨j, n⟩ := nz x' q'
      generalize ρ • z x = u at e2 ⊢
      refine ⟨x', q', σ (u j) / (ρ • z x') j, ?_⟩
      generalize ρ • z x' = u' at e2 n ⊢
      simp only [aux_sym_176, map_mul, map_pow] at e2
      have n' := (e2 (j, j)).symm.trans_ne (mul_ne_zero n (pow_ne_zero k n))
      refine ⟨funext fun l => ?_, ?_⟩
      · show σ (u l) = _ * u' l
        rw [div_mul_eq_mul_div, eq_div_iff n]
        exact mul_right_cancel₀ (pow_ne_zero k n) (by linear_combination σ (u l) * e2 (j, j) - σ (u j) * e2 (l, j))
      · rw [e1, div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ n), pow_succ' (u' j), e2 (j, j), map_pow]
        show _ = _ * (a * σ (C.θ 3 x i)) ^ w
        ring)
  exact ⟨ρ, d, k + 1, B, aux_sym_9724, d0, wt.1, fun i => h (.inl i), fun i => h (.inr i)⟩

end aux_sym_6671.aux_sym_6966.Q
