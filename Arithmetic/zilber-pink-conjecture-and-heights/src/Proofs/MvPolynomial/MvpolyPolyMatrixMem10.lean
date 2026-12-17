import Proofs.MvPolynomial.MvpolyMatrixSubgroup25
import Proofs.MvPolynomial.MvpolyPolyMatrix245
import Proofs.MvPolynomial.MvpolyPolyLinearMap11
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.AuxNs5161
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_10278 aux_sym_6671.aux_sym_10665.P aux_sym_6671.aux_sym_6529.aux_sym_7990 aux_sym_9078.aux_sym_3096 MvPolynomial
open W (auxDef_2239 aux_sym_1372 aux_sym_816 auxDef_194 aux_sym_8415 matrixDef_334 aux_sym_2678 AuxNs5263 aux_sym_5458 aux_sym_4831 aux_sym_2804 aux_sym_11009 aux_decl_190 Int AuxNs292 AuxNs173 aux_sym_1830)
open aux_sym_10665 (aux_sym_364 aux_decl_156 auxDef_10560)
open W (AuxNs188 auxDef_3761)
open aux_sym_9078 (aux_sym_5808 aux_sym_9136)
variable {D : AuxStruct54} {Γ : Subgroup (aux_sym_5527 D.n)} {κ κ' : Type} {β β' : ℝ}

theorem aux_sym_187 (hL : aux_sym_9078.AuxNs459) {g M : ℕ} {δ : aux_sym_9078.aux_sym_5458 g} (h : δ ∈ aux_sym_9078.aux_sym_472 g M) : ∀ τ ∈ aux_sym_5808 g, aux_sym_9078.aux_sym_5591 (aux_sym_9136 M τ) (aux_sym_9136 M (aux_sym_9078.aux_sym_47 δ.1 τ)) := by
  obtain ⟨l1, aux_sym_1247, aux_sym_2187, aux_sym_3490⟩ := hL g
  have mul : ∀ x y : aux_sym_9078.aux_sym_5458 g, ∀ τ ∈ aux_sym_5808 g, aux_sym_9078.aux_sym_47 y.1 τ ∈ aux_sym_5808 g ∧ aux_sym_9078.aux_sym_47 (x * y).1 τ = aux_sym_9078.aux_sym_47 x.1 (aux_sym_9078.aux_sym_47 y.1 τ) :=
    fun x y τ m => by
      rw [l1, l1, l1, ← ((aux_sym_3490 _ (aux_sym_1247 y).1).2 τ m).2.2 _ (aux_sym_1247 x).1]
      exact ⟨((aux_sym_3490 _ (aux_sym_1247 y).1).2 τ m).1, congrArg (aux_sym_9078.complexDef_601 · τ) (Matrix.map_mul (f := Int.castRingHom ℚ))⟩
  have one : ∀ τ, aux_sym_9078.aux_sym_47 (1 : aux_sym_9078.aux_sym_5458 g).1 τ = τ := fun τ =>
    (l1 _ τ).trans ((congrArg (aux_sym_9078.complexDef_601 · τ) (Matrix.map_one _ Int.cast_zero Int.cast_one)).trans (aux_sym_2187 τ).1)
  induction h using Subgroup.closure_induction with
  | mem x h => exact h
  | one => exact fun τ _ => ⟨1, one_ne_zero, by rw [one, one_smul]⟩
  | mul x y _ _ a b =>
    intro τ m
    obtain ⟨⟨s, s0, e⟩, s', s1, e'⟩ := a _ (mul x y τ m).1, b τ m
    exact ⟨s * s', mul_ne_zero s0 s1, by rw [(mul x y τ m).2, e, e', smul_smul]⟩
  | inv x _ a =>
    intro τ m
    obtain ⟨s, s0, e⟩ := a _ (mul x x⁻¹ τ m).1
    rw [← (mul x x⁻¹ τ m).2, mul_inv_cancel, one] at e
    exact ⟨s⁻¹, inv_ne_zero s0, by rw [e, inv_smul_smul₀ s0]⟩
theorem aux_sym_9322 [Fintype κ] {A : Type} {Y : Set A} {k : ℕ} {a : A → ℂ} {b : A → κ → ℂ} (h : AuxNs188 Y β k a b) {y : A} (m : y ∈ Y) {l : ℂ}
    (z : ∀ i, aux_sym_1830 β' (l * b y i)) : aux_sym_1830 (β + k * β') (l ^ k * a y) := by
  obtain ⟨P, p1, p2, aux_sym_838, aux_sym_2364⟩ := (aux_sym_6671.W.MvpolyPolyNs67.aux_lem_9000 A κ κ Y β β k 1 a b b one_pos h).2.2.2.2 fun _ => l
  obtain ⟨q, e, -, aux_sym_1323⟩ := Polynomial.lifts_and_degree_eq_and_monic (f := algebraMap (integralClosure ℤ ℂ) ℂ)
    ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => ⟨⟨eval (l • b y) (P.coeff n), eval_mem (s := integralClosure ℤ ℂ)
      (fun μ _ => (p2 n).2 μ) fun i => (z i).1⟩, (Polynomial.coeff_map (eval (l • b y)) n).symm⟩) (p1.map (eval (l • b y)))
  refine ⟨isIntegral_trans (A := integralClosure ℤ ℂ) _ ⟨q, aux_sym_1323, by rw [← Polynomial.eval_map, e, Polynomial.eval_map, aux_sym_838 y m]⟩,
    fun σ => (aux_sym_2364 σ (fun i => σ (l * b y i)) _ ?_).trans ?_⟩
  · exact (congrArg (P.eval₂ · _) (ringHom_ext (fun c => by simp) fun i => by simp)).trans
      ((P.hom_eval₂ _ σ.toRingHom _).symm.trans ((congrArg _ (aux_sym_838 y m)).trans (map_zero _)))
  · rw [Real.exp_add, Real.exp_nat_mul]
    gcongr
    exact (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).2 fun i => (z i).2 σ
theorem eval_of_mvpoly_complex_lem_3 {p j : ℕ} {w : κ → ℕ} {u : aux_sym_3583 D.n ℝ → κ → ℂ} (h : ∀ o, aux_sym_4509 D Γ 1 (p * w o) (u · o)) {P : MvPolynomial κ ℂ}
    (q : IsWeightedHomogeneous w P j) : aux_sym_4509 D Γ 1 (p * j) fun y => eval (u y) P := aux_iff_lem_1079.2 ⟨aux_sym_911 (aux_sym_10006 D)
  (fun o => (aux_iff_lem_1079.1 (h o)).1) P, fun γ g y m => by
    rw [show u (aux_sym_47 γ y) = fun o => (D.aux_sym_9256 (aux_sym_364 D γ) y ^ p) ^ w o * u y o from funext fun o =>
      (eq_of_subgroup_complex_lem_7 (h o) g m).trans (by rw [pow_mul]), pow_mul]
    exact W.AuxNs6544.aux_sym_226 (RingHom.id ℂ) q _ _⟩
theorem aux_sym_2745 (i : D.auxDef_5201 D.X) (L : Γ ≤ D.aux_sym_5807 3) (d : Module.Finite ℂ (aux_sym_8258 D Γ 0)) {f} (h : aux_sym_4509 D Γ 1 0 f) : ∃ c, ∀ y ∈ D.X, f y = c := by
  haveI := aux_sym_94 i
  have := isIntegral_of_smul_mem_submodule (aux_sym_8258 D Γ 0) ((Submodule.ne_bot_iff _).2 ⟨1, fun _ _ _ _ _ => by simp, one_ne_zero⟩)
    (Module.Finite.iff_fg.1 d) (mk h) fun n m => aux_mem_lem_790 (aux_mem_lem_710 h) m
  obtain ⟨c, e⟩ := minpoly.mem_range_of_degree_eq_one ℂ _ (IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible this))
  exact ⟨c, fun y m => (congrArg (aux_sym_5536 ⟨y, m⟩) e).symm⟩

set_option maxHeartbeats 800000 in
theorem aux_decl_300 (aux_sym_1247 : aux_sym_9078.AuxNs459) (aux_sym_10256 : F.aux_sym_3740) (mu : auxDef_3514) (up : auxDef_9595) (aux_sym_8874 : auxDef_9806) (fg : auxDef_7921) (aux_sym_9439 : auxDef_10271) (aux_sym_4091 : auxDef_2806) (aux_sym_6920 : auxDef_1129) (re : auxDef_3761) :
    auxDef_8730 := fun g => by
  obtain ⟨⟨M₁, m1, mu⟩, M₂, aux_sym_1112, aux_sym_8874⟩ := mu g, aux_sym_8874 g
  refine ⟨_, Nat.mul_pos m1 aux_sym_1112, fun M M0 d q p b c₁ _ aux_sym_9404 D₀ y₀ t₀ C n => ?_⟩
  choose aux_sym_2847 re using re
  obtain ⟨cr, hr⟩ := (Set.finite_range fun e : Fin (n + 1) => aux_sym_2847 e).bddAbove
  obtain ⟨⟨aux_sym_1945, up⟩, c₂, aux_sym_9439⟩ := up n g q, aux_sym_9439 D₀ C.aux_sym_10990.1 n
  obtain ⟨⟨cs, _, -, aux_sym_4091⟩, cc, _, -, aux_sym_6920⟩ := aux_sym_4091 D₀ y₀ t₀ C n, aux_sym_6920 1 one_pos D₀ y₀ t₀ C n
  obtain ⟨a₁, p1⟩ : aux_sym_5800 fun W => W * (W + 6 * M ^ 2) ^ aux_sym_1945 := by pb
  obtain ⟨a₂, p2⟩ : aux_sym_5800 fun W => W ^ c₂ * W ^ a₁ * p ^ n := by pb
  obtain ⟨a₃, aux_sym_838⟩ : aux_sym_5800 fun W => (p * W + 2 * W) ^ cc + (W + W ^ a₁ + ((p * W + 2 * W) ^ cc + p * (W ^ a₂ + W) ^ cr)) ^ cs := by pb
  obtain ⟨a₄, aux_sym_2364⟩ : aux_sym_5800 fun W => W * (W + W ^ a₃ + (W ^ a₃) ^ cc) ^ c₁ := by pb
  obtain ⟨a₅, aux_sym_7726⟩ : aux_sym_5800 fun W => W * (W ^ a₄ + (W ^ a₃ + W ^ a₄ + 2) ^ cc) := by pb
  obtain ⟨a₆, aux_sym_8279⟩ : aux_sym_5800 fun W => (W ^ a₂ + W + Fintype.card (aux_sym_9078.aux_sym_6119 g M) + W ^ a₅) ^ cr + W * W ^ c₁ + W ^ a₂ * W ^ n := by pb
  beta_reduce at p1 p2 aux_sym_838 aux_sym_2364 aux_sym_7726 aux_sym_8279
  refine ⟨a₆, (), trivial, fun D ι B t s hn aux_sym_10091 E r τ 𝒥 Γ k aux_sym_3836 aux_sym_5344 L fr bs => ?_⟩
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ := aux_sym_8874 M M0 ((Dvd.intro_left _ rfl).trans d) D r τ B q p b 𝒥 s aux_sym_3836 aux_sym_5344
  obtain ⟨Γ₁, L₁, u⟩ := up D 1 r τ B hn s aux_sym_10091.2.2.2.2.1 aux_sym_3836 rfl (6 * M ^ 2) (by positivity)
  have h_step_49845 : ∀ i, aux_sym_4509 D (Γ ⊓ Γ₁) 1 (p * 1) (aux_sym_5955 D τ M b 𝒥 · i) := fun i => aux_iff_lem_1079.2 ⟨by
      have := aux_sym_8407 1 one_pos
      rw [mul_one] at this
      have := this (X i ^ (2 * b)) (by simpa using (isHomogeneous_X ℂ i).pow (2 * b))
      simp only [map_pow, eval_X] at this
      exact this, fun γ a y m => by
    obtain ⟨δ, d1, d2⟩ := u γ a.2
    obtain ⟨_, _, -, -, sg⟩ := aux_sym_3836.aux_sym_5619
    have st := (mu M M0 ((Dvd.intro _ rfl).trans d)).2 δ fun i j => Dvd.dvd.trans ⟨3, by push_cast; ring⟩ (d1 i j)
    obtain ⟨σ, -, e⟩ := aux_sym_187 aux_sym_1247 st _ (sg y (aux_iff_lem_845.2 m)).1
    have := aux_sym_5344.eqv γ (L.1 a.1) δ (fun i j => Dvd.dvd.trans ⟨2 * M ^ 2, by push_cast; ring⟩ (d1 i j)) (by simp)
      (fun y m => d2 y m.1) y (aux_iff_lem_845.2 m)
    rw [aux_sym_5955, aux_sym_5955, d2 y m, e, Pi.smul_apply, smul_eq_mul, mul_pow, aux_sym_9404 δ σ _ (sg y (aux_iff_lem_845.2 m)).1 st e, ← mul_assoc, this, mul_one,
      mul_assoc]⟩
  unfold aux_sym_10278.AuxNs223 at fr
  unfold aux_sym_10278.AuxNs2654 at bs ⊢
  generalize aux_sym_5955 D τ M b 𝒥 = θ at aux_sym_6691 h_step_49845 fr bs ⊢
  obtain ⟨W, hW⟩ : ∃ W, W = B + k + 2 := ⟨_, rfl⟩
  have aux_sym_10278 : 2 ≤ W := by omega
  have L₂ : AuxNs5727 D (Γ ⊓ Γ₁) (W ^ a₁) := (of_subgroup_lem_18 L L₁).imp_right fun a => ⟨a.1, a.2.trans (le_trans (Nat.mul_le_mul (by omega)
    (Nat.pow_le_pow_left (by omega) _)) (p1 W aux_sym_10278))⟩
  have ir := aux_sym_4779 aux_sym_10256 D
  have en := aux_le_lem_2449.trans hn
  have aux_sym_1305 : ∀ T y, aux_sym_5458 D T y → AuxNs173 ((B + T + 2) ^ c₁) (θ y) := fun T y x => by
    have := fr 1 (one_mem _) T y x
    rw [aux_sym_10665.P.aux_sym_324] at this
    exact of_complex_lem_276 this le_rfl (fun z => this.1 (by rw [z, smul_zero]; exact Sum.elim_zero_zero)) fun i => ⟨.inl i, rfl⟩
  let i₀ := fun y => @Classical.epsilon _ ⟨fun _ => ⟨0, M0⟩⟩ fun i => θ y i ≠ 0
  have n0 : ∀ T y, aux_sym_5458 D T y → θ y (i₀ y) ^ k ≠ 0 := fun T y x => pow_ne_zero k (Classical.epsilon_spec (Function.ne_iff.1 (aux_sym_1305 T y x).1))
  have fin : ∀ {m} (φ : aux_sym_3583 D.n ℝ → Fin m → ℂ), (∀ y ∈ D.X, ∀ l (β : ℝ), (∀ i, aux_sym_1830 β (l * θ y i)) → ∀ j,
      aux_sym_1830 (((W ^ a₂ + W + Fintype.card (aux_sym_9078.aux_sym_6119 g M) + W ^ a₅) ^ cr : ℕ) + k * β) (l ^ k * φ y j)) → ∀ T y, aux_sym_816 1 y = y → aux_sym_5458 D T y →
      AuxNs173 ((B + T + k + 2) ^ a₆) (Sum.elim (fun i => θ y i ^ k) (φ y)) := fun φ h T y _ x => by
    obtain ⟨-, l, aux_sym_7933, l1⟩ := aux_sym_1305 T y x
    have : ∀ V, V = B + T + k + 2 → (W ^ a₂ + W + Fintype.card (aux_sym_9078.aux_sym_6119 g M) + W ^ a₅) ^ cr + k * (B + T + 2) ^ c₁ ≤ V ^ a₆ :=
      fun V h => le_trans (le_trans (by gcongr <;> omega) (Nat.le_add_right _ _)) (aux_sym_8279 V (by omega))
    refine ⟨fun z => n0 T y x (congrFun z (.inl _)), _, pow_ne_zero k aux_sym_7933, fun o => aux_sym_6671.W.aux_sym_3091.mono ?_
      (show ((_ : ℕ) + k * (B + T + 2) ^ c₁ : ℝ) ≤ _ by exact mod_cast this _ rfl)⟩
    rcases o with i | j
    exacts [aux_sym_6671.W.aux_sym_3091.mono (mul_pow l _ k ▸ aux_sym_6671.W.aux_sym_3091.pow (l1 i) k) (le_add_of_nonneg_left (Nat.cast_nonneg _)), h y x.1.1 l _ l1 j]
  by_cases z : p * k = 0
  · have aux_sym_1771 := @aux_sym_2745 D _ ir L₂.1 (finrank_complex_le_of_lin_indep_lem L₂.1 fun j f => aux_sym_9439 D ι B _ _ 0 j f s hn aux_sym_10091 L₂).1
    rw [z]
    by_cases v : ∃ T y, aux_sym_5458 D T y
    swap
    · exact ⟨1, Nat.one_le_pow _ _ (by omega), 1, ⟨fun _ => aux_iff_lem_1079.2 ⟨one_mem (aux_sym_10006 D), by simp⟩, fun f h =>
        (aux_sym_1771 (aux_sym_8063 h inf_le_left)).elim fun c e => ⟨fun _ => c, fun y m => by simpa [dotProduct] using e y m.1⟩⟩,
        fun T y _ x => (v ⟨T, y, x⟩).elim⟩
    obtain ⟨T, y₁, x⟩ := v
    obtain ⟨c, e⟩ := aux_sym_1771 (z ▸ eval_of_mvpoly_complex_lem_3 h_step_49845 (P := X (i₀ y₁) ^ k) (j := k) (show IsHomogeneous _ k by simpa using (isHomogeneous_X ℂ _).pow k))
    simp only [map_pow, eval_X] at e
    refine ⟨1, Nat.one_le_pow _ _ (by omega), fun _ _ => c, ⟨fun _ => aux_iff_lem_1079.2 ⟨(aux_sym_10006 D).algebraMap_mem c, by simp⟩, fun f h =>
      (aux_sym_1771 (aux_sym_8063 h inf_le_left)).elim fun c' e' => ⟨fun _ => c' / c, fun y m => by
        simpa [dotProduct, e _ x.1.1 ▸ n0 T y₁ x] using e' y m.1⟩⟩, fin _ fun y m l β h _ => ?_⟩
    rw [← e y m, ← mul_pow]
    exact aux_sym_6671.W.aux_sym_3091.mono (aux_sym_6671.W.aux_sym_3091.pow (h _) k) (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have p0 := Nat.pos_of_ne_zero (left_ne_zero_of_mul z)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (right_ne_zero_of_mul z)
  rw [Nat.succ_eq_add_one] at *
  have q0 : (B + B + p * (k + 1) + 2) ^ cc ≤ (p * W + 2 * W) ^ cc := Nat.pow_le_pow_left (by
    have := Nat.mul_le_mul_left p (show k + 1 ≤ W by omega); omega) _
  have aux_sym_4257 := aux_sym_838 W aux_sym_10278
  have aux_sym_9620 : ∀ j x, j ≤ W → x ≤ W + W ^ a₃ + (W ^ a₃) ^ cc → j * x ^ c₁ ≤ W ^ a₄ := fun j x u v => le_trans (by gcongr) (aux_sym_2364 W aux_sym_10278)
  have h_step_10649 := fun x v => (one_mul _).ge.trans (aux_sym_9620 1 x (by omega) v)
  have aux_sym_3558 : ∀ j m (f : Fin m → aux_sym_3583 D.n ℝ → ℂ), (∀ i, aux_sym_4509 D (Γ ⊓ Γ₁) 1 (p * j) (f i)) → LinearIndependent ℂ (fun i (y : D.X) => f i y) →
      m ≤ W ^ a₂ * (j + 1) ^ aux_decl_190 D := fun j m f u v => (aux_sym_9439 D ι B _ _ _ m f s hn aux_sym_10091 L₂ u v).trans (le_trans (by
    have := Nat.pow_le_pow_left (show p * j + 1 ≤ p * (j + 1) by rw [mul_add]; omega) (aux_decl_190 D)
    rw [mul_pow] at this
    rw [mul_assoc (_ * _)]
    exact Nat.mul_le_mul (by gcongr; omega) (this.trans (by gcongr))) (Nat.mul_le_mul_right _ (p2 W aux_sym_10278)))
  obtain ⟨m, φ, w, v, aux_sym_7014, aux_sym_619, aux_sym_2634, ⟨aux_sym_6603, y₁, aux_sym_2778, y2⟩, h_step_14060⟩ := aux_sym_6920 D ι B t s hn aux_sym_10091 E Γ B (W ^ a₃) (p * (k + 1)) (W ^ a₄ : ℕ)
    (fun _ _ y => θ y (i₀ y) ^ (k + 1)) L (by omega) (Nat.cast_nonneg _) ⟨fun l x _ v => ⟨fun z => n0 _ x v.1
      (congrFun z 0), _, inv_ne_zero (n0 _ x v.1), fun _ => by
        rw [inv_mul_cancel₀ (n0 _ x v.1)]; exact aux_sym_6671.W.aux_sym_3091.mono aux_sym_6671.W.aux_sym_3091.aux_sym_62 (Nat.cast_nonneg _)⟩, fun i l h => by
      obtain ⟨m, m1, φ, aux_sym_1112, aux_sym_9946⟩ := bs i _ l h
      refine ⟨m, φ, Nat.cast_le.2 (m1.trans (h_step_10649 _ (by omega))), aux_sym_1112, fun y e x => ⟨n0 _ y x, of_complex_lem_276 (aux_sym_9946 _ y e x)
        (by norm_cast; exact h_step_10649 _ (by omega)) (fun z => n0 _ y x (congrFun z none)) (by
          rintro (_ | j); exacts [⟨.inl _, rfl⟩, ⟨.inr j, rfl⟩]), fun γ a => ?_⟩⟩
      obtain ⟨-, σ, s0, s1⟩ := fr γ a _ y x
      refine ⟨fun z => n0 _ _ (aux_lem_17380 (L.1 a) x) (congrFun z 0), _, pow_ne_zero (k + 1) s0, fun o => aux_sym_6671.W.aux_sym_3091.mono ?_
        (show ((k + 1 : ℕ) * (B + ((W ^ a₃) ^ cc : ℕ) + 2) ^ c₁ : ℝ) ≤ _ by norm_cast; exact aux_sym_9620 _ _ (by omega) (by omega))⟩
      fin_cases o
      · exact mul_pow σ _ _ ▸ aux_sym_6671.W.aux_sym_3091.pow (s1 (.inl _)) (k + 1)
      · exact (congrArg (aux_sym_1830 _) (show (σ * (D.aux_sym_9256 (aux_sym_364 D γ) y ^ p * θ y (i₀ y))) ^ (k + 1) = σ ^ (k + 1) *
          (D.aux_sym_9256 (aux_sym_364 D γ) y ^ (p * (k + 1)) * θ y (i₀ y) ^ (k + 1)) by ring)).mp (aux_sym_6671.W.aux_sym_3091.pow (s1 (.inr (i₀ y))) (k + 1))⟩
  clear aux_sym_6920 fr bs aux_sym_9404 mu aux_sym_8874 up u aux_sym_8407 aux_sym_5344 aux_sym_3836 aux_sym_9439 aux_sym_9620 p1 p2 aux_sym_838 aux_sym_2364 aux_sym_1247 L₁
  obtain ⟨g1, g2⟩ := fg D _ _ p _ θ s L₂ p0 (fun i => mul_one p ▸ h_step_49845 i) fun j f h => aux_sym_6691 _ 1 j f ⟨le_rfl, by simp⟩ (aux_iff_lem_1079.2 h)
  have c1 : aux_sym_2847 (aux_decl_190 D) ≤ cr := hr ⟨⟨aux_decl_190 D, by omega⟩, rfl⟩
  choose e e0 _ e1 using fun j => by
    have aux_sym_6786 : ∀ o : Option (aux_sym_9078.aux_sym_6119 g M), aux_sym_4509 D (Γ ⊓ Γ₁) 1 (p * o.elim (k + 1) fun _ => 1) fun y => o.elim (φ y j) (θ y) := by
      rintro (_ | i); exacts [aux_sym_8063 (aux_sym_619.1 j) inf_le_left, h_step_49845 i]
    exact re (aux_decl_190 D) _ _ D.X (φ · j) θ (k + 1) (W ^ a₂) (W ^ a₅ : ℕ) (Nat.cast_nonneg _) ⟨fun _ _ P P' u u' h =>
      ir _ _ (eval_of_mvpoly_complex_lem_3 aux_sym_6786 u).1.1 (eval_of_mvpoly_complex_lem_3 aux_sym_6786 u').1.1 fun y a => (map_mul _ _ _).symm.trans (h y a),
      fun i _ P u => aux_sym_3558 i _ _ fun a => eval_of_mvpoly_complex_lem_3 aux_sym_6786 (u a),
      {y | (∃ l, aux_sym_10258 D (W ^ a₃) (t 0) l ∧ aux_sym_816 l y = y) ∧ aux_sym_5458 D (W ^ a₃) y ∧ v y ≠ 0}, fun y a => a.2.1.1.1, fun y ⟨⟨l, a1, a2⟩, a3, aux_sym_6438⟩ => by
        obtain ⟨⟨-, σ, s0, s1⟩, -, ρ, aux_sym_6612, r1⟩ := h_step_14060 l y a1 a2 a3 aux_sym_6438,
          of_complex_lem_276 (aux_sym_1305 _ y a3) (β' := (W ^ a₄ : ℕ)) (by norm_cast; exact h_step_10649 _ (by omega)) (aux_sym_1305 _ y a3).1 fun i => ⟨i, rfl⟩
        have : ∀ j ≤ W, (j * ((W ^ a₄ : ℕ) + ((W ^ a₃ : ℕ) + (W ^ a₄ : ℕ) + 2) ^ cc) : ℝ) ≤ (W ^ a₅ : ℕ) := fun j l => by
          norm_cast; exact (Nat.mul_le_mul_right _ l).trans (aux_sym_7726 W aux_sym_10278)
        refine ⟨_, mul_ne_zero aux_sym_6612 (mul_ne_zero s0 (n0 _ y a3)), ?_⟩
        rintro (_ | i)
        · convert aux_sym_6671.W.aux_sym_3091.mono (aux_sym_6671.W.aux_sym_3091.mul (aux_sym_6671.W.aux_sym_3091.pow (r1 (i₀ y)) (k + 1)) (aux_sym_6671.W.aux_sym_3091.mul (aux_sym_6671.W.aux_sym_3091.pow (s1 none) k) (s1 (some j))))
            (le_of_eq_of_le (by push_cast; ring) (this (k + 1) (by omega))) using 1
          simp only [Option.elim]; ring
        · convert aux_sym_6671.W.aux_sym_3091.mono (aux_sym_6671.W.aux_sym_3091.mul (r1 i) (s1 none)) (le_of_eq_of_le (by push_cast; ring) (this 1 (by omega))) using 1
          simp only [Option.elim]; ring,
      fun i l P u h => (ir _ _ aux_sym_6603.1.1 (eval_of_mvpoly_complex_lem_3 aux_sym_6786 u).1.1 (aux_sym_4091 D ι B t s hn aux_sym_10091 E _ _ (w + p * i) (W ^ a₃) _ L₂ (by
        have : p * i ≤ p * (W ^ a₂ + W) ^ cr := Nat.mul_le_mul_left p (l.trans ((Nat.pow_le_pow_left (by omega) _).trans
          (Nat.pow_le_pow_right (by omega) c1)))
        exact (Nat.pow_le_pow_left (by omega) _).trans ((Nat.le_add_left _ _).trans aux_sym_4257))
        ⟨of_complex_lem_638 aux_sym_6603.1 (eval_of_mvpoly_complex_lem_3 aux_sym_6786 u).1, fun γ a x y c => (congrArg₂ (· * ·) (aux_sym_6603.2 γ a.1 x y c) ((eval_of_mvpoly_complex_lem_3 aux_sym_6786 u).2 γ a x y c)).trans
          (by rw [pow_add]; exact mul_mul_mul_comm _ _ _ _)⟩ fun l y a1 a2 a3 => mul_eq_zero.2 (or_iff_not_imp_left.2
            fun aux_sym_6438 => h y ⟨⟨l, a1, a2⟩, a3, aux_sym_6438⟩))).resolve_left fun x => y2 (x y₁ aux_sym_2778)⟩ g1 (g2 Γ B _ _ L (aux_sym_619.1 j))
  refine ⟨m, (aux_sym_3558 _ _ _ (fun j => aux_sym_8063 (aux_sym_619.1 j) inf_le_left) aux_sym_7014).trans (hW ▸ le_trans (le_trans (Nat.mul_le_mul_left _
    ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) en))) (Nat.le_add_left _ _)) (aux_sym_8279 W aux_sym_10278)),
    fun y j => e j * φ y j, ⟨fun j => of_subgroup_complex_lem_6 (aux_sym_619.1 j) _, fun f h => (aux_sym_619.2 f h).elim fun a x => ⟨fun j => a j / e j,
      fun y c => (x y c.1).trans (Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, div_mul_cancel₀ _ (e0 j)])⟩⟩,
    fin _ fun y c l β h j => aux_sym_6671.W.aux_sym_3091.mono (aux_sym_9322 (e1 j) c h) (add_le_add_left ?_ _)⟩
  norm_cast
  exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) c1)
end aux_sym_6671.aux_sym_6529.AuxNs5161
