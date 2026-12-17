import Proofs.Matrix.MatrixDetSubmoduleEq39
import Proofs.Matrix.MatrixDetLinearMap30
import Proofs.Matrix.MatrixSubmoduleSubgroupLe3
import Proofs.Matrix.MatrixDetSubmodule37

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10665.G.I
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_10278 aux_sym_6671.aux_sym_10278.U Filter Topology
open W (aux_sym_11009 aux_sym_2804 auxDef_194)
open NormedSpace (exp)
open N.aux_sym_10325 (aux_sym_4428 aux_decl_176 aux_sym_8863)
open scoped N.aux_sym_10325
open Complex hiding exp
open P (aux_sym_4150)
open H (aux_decl_458 aux_lt_lem_1105 aux_lem_7335)
variable {D : AuxStruct54} {γ : aux_sym_5527 D.n}
theorem aux_mem_lem_674 (aux_sym_9570 : aux_sym_6529.auxDef_4023) (s : auxDef_194 D) {M : ℕ} (d : 3 ∣ M) (h : γ ∈ D.aux_sym_5807 M) : γ.1.map (Int.castRingHom ℝ) ∈ aux_sym_11009 D := by
  choose A hA using fun i j => (Int.natCast_dvd_natCast.2 d).trans ((((aux_lem_8125 D M).1 γ).1 h).2 i j)
  convert aux_sym_9570 D (aux_sym_3395 γ) 1 s ((aux_lem_8125 D M).2 γ (aux_lem_7335 h)) (Nat.coprime_one_left 3) (by
    convert (IsIntegral.of_finite ℤ (of A)).map (Int.castRingHom ℚ).mapMatrix.toIntAlgHom using 1
    ext i j
    have := congrArg (Int.cast : ℤ → ℚ) (hA i j)
    simp only [Matrix.sub_apply, Matrix.one_apply] at this
    push_cast at this
    simp [aux_sym_3395, Matrix.one_apply, this]) using 1
  exact Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
theorem aux_sym_8752 {j : ℂ} {l T : ℝ} (t : 2 ≤ T) (h : T ≤ l * ‖j‖ ^ 2) (m : ℕ) : ‖1 / j ^ (2 * m)‖ * (l * ‖j‖ ^ 2) ^ m = l ^ m := by
  have : ‖j‖ ≠ 0 := fun z => by rw [z] at h; linarith
  rw [norm_div, norm_one, norm_pow, pow_mul, mul_pow]
  field_simp
theorem aux_sym_79 {j : ℂ} {l T : ℝ} (t : 2 ≤ T) (q : T ≤ l * ‖j‖ ^ 2) {e ν m : ℕ} (k : e * (ν + 1) ≤ m) :
    ‖1 / j ^ (2 * m)‖ * ((l * ‖j‖ ^ 2) ^ e) ^ ν * (l * ‖j‖ ^ 2) ^ e ≤ l ^ m := by
  rw [← aux_sym_8752 t q m, mul_assoc, ← pow_succ, ← pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) k) (norm_nonneg _)
theorem aux_sym_94 {ι p : Type} {f : ι → p → ℤ} {j : ι → ℂ} {i₁ : ι} {T Λ : ℝ} {e ν m a ζ M : ℕ} (aux_sym_9445 : ∀ (β : ι → ℝ) (F : ι → ℂ) (K : ℝ), 0 ≤ K →
    (∀ i, 1 ≤ β i ∧ (∀ q, |(f i q : ℝ)| ≤ β i) ∧ ‖F i‖ * β i ^ ν ≤ K) → ‖∑' i, F i‖ ≤ K * 2 ^ ζ) (t : 2 ≤ T)
    (s : Summable fun i => 1 / j i ^ (2 * m)) (h : ∀ i, T ≤ Λ * ‖j i‖ ^ 2 ∧ ∀ q, |(f i q : ℝ)| ≤ (Λ * ‖j i‖ ^ 2) ^ e ∧
      (M : ℤ) ∣ f i q - f i₁ q) (aux_sym_4494 : Function.Injective f) (aux_sym_5555 : Λ * ‖j i₁‖ ^ 2 = T ^ a) (k : e * (ν + 1) ≤ m)
    (aux_sym_6948 : T ^ (a * m + ζ + 1 + 1) ≤ M) : ‖1 / j i₁ ^ (2 * m)‖ ≤ 2 * ‖∑' i, 1 / j i ^ (2 * m)‖ := by
  have aux_sym_3657 := aux_sym_8752 t (h i₁).1 m
  have aux_sym_9236 := fun q => ((h i₁).2 q).1
  rw [aux_sym_5555, ← pow_mul] at aux_sym_3657 aux_sym_9236
  have aux_sym_4183 := aux_lem_2302 t (le_refl (T ^ (a * m))) (pow_le_pow_left₀ zero_le_two t ζ) (by positivity)
  replace aux_sym_4183 := (aux_lem_18243 t (aux_lem_18243 t aux_sym_4183 aux_sym_4183) (aux_lem_18243 t aux_sym_4183 aux_sym_4183)).trans aux_sym_6948
  have aux_sym_7150 := (aux_sym_5684 t (Nat.mul_le_mul_left a ((Nat.le_mul_of_pos_right e ν.succ_pos).trans k))).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (n := ζ) one_le_two))
  classical
  have aux_sym_9378 := aux_sym_9445 _ (fun i => if i = i₁ then 0 else 1 / j i ^ (2 * m)) (‖1 / j i₁ ^ (2 * m)‖ / 2 / 2 ^ ζ) (by positivity) fun i =>
    ⟨one_le_pow₀ (by linarith [(h i).1]), fun q => ((h i).2 q).1, by
      split_ifs with q
      · rw [norm_zero, zero_mul]
        positivity
      obtain ⟨p, hp⟩ := Function.ne_iff.1 (aux_sym_4494.ne q)
      have aux_sym_1323 := Int.cast_mono (R := ℝ) (Int.le_abs_of_dvd (sub_ne_zero.2 hp) ((h i).2 p).2)
      rw [Int.cast_natCast, Int.cast_abs, Int.cast_sub] at aux_sym_1323
      replace aux_sym_1323 := aux_sym_1323.trans ((abs_sub _ _).trans (add_le_add ((h i).2 p).1 ((aux_sym_9236 p).trans aux_sym_7150)))
      rw [div_div, le_div_iff₀ (by positivity)]
      refine le_of_mul_le_mul_right (((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg _)
        (pow_nonneg ((abs_nonneg _).trans ((h i).2 p).1) _)))).trans ((aux_sym_79 t (h i).1 k).trans aux_sym_3657.ge)) (by positivity)
      linarith [show 0 ≤ T ^ (a * m) * 2 ^ ζ by positivity]⟩
  have aux_sym_7587 := norm_le_add_norm_add (1 / j i₁ ^ (2 * m)) (∑' i, if i = i₁ then 0 else 1 / j i ^ (2 * m))
  rw [← s.tsum_eq_add_tsum_ite i₁] at aux_sym_7587
  rw [div_mul_cancel₀ _ (by positivity)] at aux_sym_9378
  linarith
theorem aux_sym_4293 {p q : Type} [Fintype p] [Fintype q] (Z : aux_sym_5527 D.n → Matrix p q ℤ) {ν e r : ℕ} (l : Fintype.card (p × q) ≤ ν) {g : aux_sym_5046 D.n ℂ}
    (aux_sym_641 : ∀ γ γ', Z γ = Z γ' → D.aux_sym_9256 (g * aux_sym_364 D γ) = D.aux_sym_9256 (g * aux_sym_364 D γ')) {A : ℝ} (A1 : 1 ≤ A) (h : ∀ u ∈ D.X, ∃ Λ ≤ A * (1 + ‖u‖) ^ r,
      ∀ γ, auxDef_4889 D.L D.y₀ γ → 1 ≤ Λ * ‖D.aux_sym_9256 (g * aux_sym_364 D γ) u‖ ^ 2 ∧ aux_sym_8252 ((Z γ).map (Int.castRingHom ℝ)) ((Λ * ‖D.aux_sym_9256 (g * aux_sym_364 D γ) u‖ ^ 2) ^ e)) :
    B.AuxNs5826 g (3 ^ ν * A ^ (e * ν + 1)) ((r + 2) * (e * ν + 1)) := fun u mu => by
  obtain ⟨Λ, aux_sym_5336, h⟩ := h u mu
  have s1 : 1 ≤ 1 + ‖u‖ := le_add_of_nonneg_right (norm_nonneg _)
  generalize 1 + ‖u‖ = s at aux_sym_5336 s1 ⊢
  have aux_sym_5270 := one_le_mul_of_one_le_of_one_le A1 (one_le_pow₀ (n := r) s1)
  have aux_sym_5555 : ∀ v : ℝ, 1 ≤ v → 3 ^ ν * (A * s ^ r * v ^ 2) ^ (e * ν + 1) ≤ 3 ^ ν * A ^ (e * ν + 1) * (s * v) ^ ((r + 2) * (e * ν + 1)) :=
    fun v v1 => by
      rw [pow_mul _ (r + 2), mul_assoc (3 ^ ν), ← mul_pow, mul_pow s, mul_assoc]
      gcongr <;> omega
  refine ⟨fun γ ia => ?_, fun v v1 S hs => ?_⟩
  · have aux_sym_9236 := aux_sym_5555 1 le_rfl
    rw [one_pow, mul_one, mul_one] at aux_sym_9236
    refine le_trans ((one_le_sq_iff₀ (by positivity)).1 ((h γ ia).1.trans ?_)) (mul_le_mul_of_nonneg_right (((le_self_pow₀ aux_sym_5270
      (Nat.succ_ne_zero _)).trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))).trans aux_sym_9236) (norm_nonneg _))
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (aux_sym_5336.trans (le_self_pow₀ aux_sym_5270 two_ne_zero)) (sq_nonneg _)
  have aux_sym_3657 := one_le_mul_of_one_le_of_one_le aux_sym_5270 (one_le_pow₀ (n := 2) v1)
  choose! γ hγ using hs
  refine (aux_lem_451 S (fun φ => Z (γ φ)) (fun φ a φ' a' q => (hγ φ a).2.1.trans ((congrArg (fun (F : aux_sym_3583 D.n ℝ → ℂ) (x : D.X) => F x.1)
    (aux_sym_641 _ _ q)).trans (hγ φ' a').2.1.symm)) (one_le_pow₀ (n := e) aux_sym_3657) fun φ a i j => ((h _ (hγ φ a).1).2 i j).trans (pow_le_pow_left₀
      (zero_le_one.trans (h _ (hγ φ a).1).1) (mul_le_mul aux_sym_5336 (pow_le_pow_left₀ (norm_nonneg _) (hγ φ a).2.2 2) (sq_nonneg _)
        (zero_le_one.trans aux_sym_5270)) _)).trans (le_trans ?_ (aux_sym_5555 v v1))
  rw [mul_comm (Fintype.card q), ← Fintype.card_prod, mul_pow, ← pow_mul]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) l) (pow_le_pow_right₀ aux_sym_3657 ((Nat.mul_le_mul_left _ l).trans (Nat.le_succ _)))
    (by positivity) (by positivity)
theorem aux_sym_7026 {b : D.AuxNs3719} {x y k Y : aux_sym_3583 D.n ℝ} {g : aux_sym_5046 D.n ℂ} (aux_sym_8407 : SubmoduleStruct6 b x k) (aux_sym_7699 : ad D.L ℝ k *ᵥ Y = Y) (t1 : D.aux_sym_1065 (I • aux_sym_135 Y) x y)
    (t2 : ∀ σ : ℝ, 0 ≤ σ → ∃ y, D.aux_sym_1065 (I • aux_sym_135 (σ • Y)) x y) (g1 : ∀ z, D.aux_sym_68 D.y₀ * g * D.e2 (b.aux_sym_4347 z) = D.aux_sym_68 D.y₀ * g)
    (g2 : ‖D.aux_sym_9256 g x‖ ^ 2 = aux_decl_156 D x) : ‖D.aux_sym_9256 g y‖ ^ 2 ≤ aux_decl_156 D y * aux_sym_10278.aux_sym_7793 D y x := by
  obtain ⟨c, rfl⟩ : ∃ c, H.aux_sym_3093 b c = Y := (Submodule.mem_span_range_iff_exists_fun ℝ).1 ((aux_sym_8407.top Y).1 aux_sym_7699)
  replace t1 : N.complexDef_122 D (H.G b c I) x y := by rw [H.G, H.eq_of_complex_lem_381]; exact t1
  have hx := aux_sym_8407.mem.1
  have aux_sym_5336 := pow_le_pow_left₀ (norm_nonneg _) (H.aux_le_lem_3152 hx (fun ζ z => H.aux_sym_456 hx (by
    rw [H.G, H.eq_of_complex_lem_381, show (I * ζ.im) • aux_sym_135 (H.aux_sym_3093 b c) = I • aux_sym_135 (ζ.im • H.aux_sym_3093 b c) from funext fun i => by simp [aux_sym_135, mul_assoc]]
    exact t2 _ z)) zero_le_one (show 1 ≤ 2 * I.im by simp)) 2
  have aux_sym_5555 := H.aux_lem_32942 hx t1 g
  rw [show D.aux_sym_9256 (g * _) x = D.aux_sym_9256 g x by rw [AuxStruct54.aux_sym_9256, ← mul_assoc, H.G, g1, AuxStruct54.aux_sym_9256]] at aux_sym_5555
  rw [aux_sym_5555, norm_mul, mul_pow] at g2
  rw [ofReal_one, mul_one] at aux_sym_5336
  refine le_of_mul_le_mul_right ?_ (mul_pos (pow_pos (norm_pos_iff.2 (H.aux_ne_zero_lem_550 hx t1)) 2) (pow_pos (norm_pos_iff.2 (H.aux_ne_zero_lem_104 hx t1)) 2))
  rw [← mul_assoc, g2, mul_mul_mul_comm, H.aux_sym_10146 hx t1, H.aux_eq_lem_4576 hx t1, mul_left_comm, ← sq]
  exact mul_le_mul_of_nonneg_left aux_sym_5336 (aux_lt_lem_1105 hx).le

theorem aux_sym_4235 (aux_sym_9570 : aux_sym_6529.auxDef_4023) (nu : AuxNs1720) (aux_sym_7392 : auxDef_961) (aux_sym_783 : submoduleLogISupDef) (aux_sym_10448 : complexDef_162) (n : ℕ) : ∃ c k : ℕ, 0 < k ∧ ∀ D : AuxStruct54, D.n ≤ n → auxDef_194 D →
    ∃ Φ : ℕ → aux_sym_3583 D.n ℝ → ℝ, ∀ T M y x h, aux_sym_4990 D T 1 y x h → 3 ∣ M → T ^ c ≤ M → ∃ E, D.AuxStruct153 M k E ∧
      1 ≤ 2 * (aux_sym_2804 D k E y * √(aux_sym_10278.aux_sym_7793 D y x ^ k)) ∧ ∀ u ∈ D.X, ‖E u‖ ≤ Φ T u := by
  obtain ⟨c₁, -, aux_sym_783⟩ := aux_sym_783 n
  obtain ⟨ν, hν⟩ : ∃ ν, ν = (n + 1) ^ n := ⟨_, rfl⟩
  obtain ⟨c₂, aux_sym_2220⟩ := matrix_complex_eq_zero_lem_13 aux_sym_7392 n ν c₁
  obtain ⟨a, e, co⟩ := aux_sym_216 nu n ν c₂
  obtain ⟨c₀, -, nu⟩ := nu n
  obtain ⟨ζ, aux_sym_9445⟩ := complex_sum_aux
  obtain ⟨c', hc⟩ : ∃ c', c' = (2 * (1 * n * 2 + c₀) + 2) * ((e + 1) * (ν * ν) + 1) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (e + 1) * (2 * (ν * ν) + (c' + 1)) := ⟨_, rfl⟩
  have m1 : 2 * (ν * ν) + (c' + 1) ≤ m := hm ▸ Nat.le_mul_of_pos_left _ e.succ_pos
  have aux_sym_1112 : (e + 1) * (2 * (ν * ν) + 1) ≤ m := hm ▸ Nat.mul_le_mul_left _ (by omega)
  refine ⟨(a + 1 * n * 2) * m + ζ * (ν * ν) + 1 + 1, 2 * m, by omega, fun D l sp => ?_⟩
  obtain ⟨C₀, C1, aux_sym_6682⟩ := aux_sym_7573 D
  refine ⟨fun T u => (T ^ a * ((C₀ * (1 + ‖u‖) ^ 2) ^ (1 * n)) ^ 2 / aux_decl_156 D u) ^ m * 2 ^ (ζ * (ν * ν)), fun T M y x h S aux_sym_7414 aux_sym_6948 => ?_⟩
  obtain ⟨P, -, -, -, K, -⟩ := log_eq_lem_75 S
  have hx := K.1
  have t := K.2.1
  obtain ⟨s, τ, κ, Y, aux_sym_4243, aux_sym_7699, t1, t2⟩ := H.aux_sym_807 hx S.pt.2.2.1
  obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := (aux_sym_783 D l T 1 y x h s τ κ one_pos S aux_sym_4243).2.2.1
  obtain ⟨p1, p2⟩ := aux_sym_187 one_pos S aux_sym_4243
  obtain ⟨g, N, aux_sym_10678, g1, g2, aux_sym_10871⟩ := aux_sym_110 aux_lem_25823 aux_lem_31058 H.aux_sym_1524 aux_decl_458 D b x _ aux_sym_8407
  have N2 := aux_sym_10678.trans l
  have aux_sym_1247 : Fintype.card (Fin N → Fin D.n) ≤ ν := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hν]
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right n.succ_pos N2)
  obtain ⟨d, W, aux_sym_3055, aux_sym_2416, aux_sym_9490, aux_sym_4648, h_step_39768⟩ := aux_sym_2220 D T N _ x P b.N l N2 aux_sym_1247 K aux_sym_6691
  obtain ⟨d0, wK, aux_sym_7167, aux_sym_10871⟩ := aux_sym_10871 d W aux_sym_9490 aux_sym_4648 h_step_39768
  have aux_sym_2187 : Fintype.card (Fin d × (Fin N → Fin D.n)) ≤ ν * ν := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul aux_sym_3055 aux_sym_1247
  have pt : ∀ u ∈ D.X, ∀ (F : aux_sym_5046 D.n ℝ) (Q : aux_sym_5527 D.n) L ℓ γ, auxDef_4889 D.L D.y₀ γ → (∀ j, 𝐐[D, u] (F *ᵥ Pi.single j 1) (F *ᵥ Pi.single j 1) = 1) →
      aux_sym_8252 L ℓ → 0 ≤ ℓ → (W * aux_sym_7793 (Fin N) γ.1).map (Int.castRingHom ℝ) * (aux_sym_7793 (Fin N) F * L) =
        (W * aux_sym_7793 (Fin N) γ.1).map (Int.castRingHom ℝ) * aux_sym_7793 (Fin N) (aux_sym_7426 ℝ Q) →
      T ≤ T ^ a * ℓ ^ 2 / aux_decl_156 D u * ‖D.aux_sym_9256 (g * aux_sym_364 D γ) u‖ ^ 2 ∧ aux_sym_8252 ((W * aux_sym_7793 (Fin N) γ.1 * aux_sym_7793 (Fin N) Q.1).map (Int.castRingHom ℝ))
        ((T ^ a * ℓ ^ 2 / aux_decl_156 D u * ‖D.aux_sym_9256 (g * aux_sym_364 D γ) u‖ ^ 2) ^ (e + 1)) := fun u mu F Q L ℓ γ ia hF hL aux_sym_7933 eL => by
    obtain ⟨σ, p, k, R, h_step_6593, aux_sym_5381, rk, aux_sym_6527, hR, e1, e2, aux_sym_7858⟩ := aux_sym_10871 u mu γ ia
    replace eL := (Matrix.map_mul.trans (congrArg _ (aux_lem_14912 _ Q.1))).trans eL.symm
    have cr : ∀ A : Matrix (Fin d) (Fin N → Fin D.n) ℤ, (A.map (Int.castRingHom ℝ)).map ofRealHom = A.map (Int.castRingHom ℂ) :=
      fun A => Matrix.ext fun _ _ => ofReal_intCast _
    exact co D T x P N d _ l N2 aux_sym_1247 aux_sym_3055 d0 K aux_sym_2416 _ F p k L R ℓ σ _ _ u mu hF hL aux_sym_7933 (aux_lt_lem_1105 mu) h_step_6593 aux_sym_5381 rk aux_sym_6527 hR (of_matrix_lem_155 (of_matrix_lem_155 aux_sym_4648 γ) Q)
      (by rw [eL, e1, Matrix.smul_mul, Matrix.mul_assoc _ _ L])
      (by rw [← cr, eL, Matrix.map_mul, cr, e2, Matrix.smul_mul, Matrix.mul_assoc _ _ L, Matrix.mul_assoc R, ← Matrix.map_mul]) aux_sym_7858
  have aux_sym_641 : ∀ γ γ' Q : aux_sym_5527 D.n, W * aux_sym_7793 (Fin N) γ.1 * aux_sym_7793 (Fin N) Q.1 = W * aux_sym_7793 (Fin N) γ'.1 * aux_sym_7793 (Fin N) Q.1 →
      D.aux_sym_9256 (g * aux_sym_364 D γ) = D.aux_sym_9256 (g * aux_sym_364 D γ') := fun γ γ' Q e => funext fun u => (aux_sym_7167 _ _ 1 (by
    have := congrArg (·.map (Int.castRingHom ℂ) * aux_sym_7793 (Fin N) (Q⁻¹.1.map (Int.castRingHom ℂ))) e
    simp only [Matrix.map_mul, aux_lem_14912, Matrix.mul_assoc, aux_eq_lem_9693, mul_one] at this
    exact this.trans (one_smul _ _).symm) u).trans (one_mul _)
  have aux_sym_10007 := fun u (mu : u ∈ D.X) γ ia => (aux_lem_15494 (T := 0) (aux_lem_13689 (aux_sym_10142 mu)) (by simp)).elim fun F q => q.elim fun F' q =>
    q.elim fun _ q => pt u mu F 1 _ _ γ ia (aux_sym_9669 q.1 q.2.1) (of_matrix_lem_39 (aux_sym_6682 u mu).1.2.1 N2 (aux_sym_7637 (aux_sym_6682 u mu).1 q.2.1)) (by positivity)
      (by rw [← eq_of_matrix_lem_526, ← mul_assoc, q.1, one_mul])
  have T1 : (1 : ℝ) ≤ T := by linarith
  obtain ⟨ι, γ, i₁, h_step_37974, h_step_44019, h_step_25928, h_step_30728⟩ := aux_sym_5695 aux_decl_458 aux_sym_10448 M (k := 2 * m) (aux_sym_4293 _ aux_sym_2187 (fun _ _ => aux_sym_641 _ _ 1) (r := 2 * (1 * n * 2 + c₀))
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := a) T1) (one_le_pow₀ (n := 1 * n * 2 + c₀) C1)) fun u mu => ⟨_, by
      have aux_sym_5270 := (nu D l u mu _ aux_sym_4150).2.2.1
      rw [aux_sym_10278.aux_sym_7793, A.aux_eq_lem_10140 aux_decl_458 mu, aux_eq_lem_15417 aux_decl_458, norm_one, one_pow, div_one, mul_one] at aux_sym_5270
      refine (div_le_iff₀ (aux_lt_lem_1105 mu)).2 ((le_mul_of_one_le_right (by positivity) (aux_sym_5270.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (add_nonneg zero_le_one ((aux_eq_lem_9594 _ _).ge.trans' ((aux_sym_1771 aux_sym_4150).aux_sym_4426 _))) (aux_sym_6682 u mu).2 _) (aux_lt_lem_1105 mu).le))).trans_eq ?_)
      generalize 1 + ‖u‖ = s
      ring, fun γ ia => (aux_sym_10007 u mu γ ia).imp_left T1.trans⟩) (by omega)
  have aux_sym_4494 : ∀ Q : aux_sym_5527 D.n, Function.Injective fun i (p : Fin d × (Fin N → Fin D.n)) =>
      (W * aux_sym_7793 (Fin N) (γ i).1 * aux_sym_7793 (Fin N) Q.1) p.1 p.2 := fun Q i j q => h_step_44019 i j (aux_sym_641 _ _ Q (Matrix.ext fun a b => congrFun q (a, b)))
  refine ⟨_, h_step_25928, ?_, fun u mu => ?_⟩
  swap
  · have q := fun i => aux_sym_10007 u mu _ (aux_lem_7335 (h_step_37974 i))
    have o := fun i => one_le_pow₀ (n := e + 1) (T1.trans (q i).1)
    exact aux_sym_9445 _ _ _ _ _ _ _ aux_sym_2187 (aux_sym_4494 1) (pow_nonneg (div_nonneg (mul_nonneg (pow_nonneg T.cast_nonneg _) (sq_nonneg _)) (aux_lt_lem_1105 mu).le) _)
      fun i => ⟨o i, fun p => (q i).2 p.1 p.2,
      (le_mul_of_one_le_right (mul_nonneg (norm_nonneg _) (pow_nonneg (zero_le_one.trans (o i)) _)) (o i)).trans (aux_sym_79 t (q i).1 aux_sym_1112)⟩
  clear aux_sym_10007 aux_sym_6682 nu co aux_sym_2220 aux_sym_783 aux_sym_10871 aux_sym_2416 aux_sym_9490 aux_sym_4648 h_step_39768 h_step_25928
  have aux_sym_5223 := S.pt.2.2.2
  rw [← aux_sym_5223] at t1
  have hy := t1.1
  have gy := aux_lt_lem_1105 hy
  obtain ⟨χ, hχ⟩ := aux_eq_lem_10106 (p := Fin d) (κ := Fin N) p1
  have re : aux_sym_4497 D (exp (ad D.L ℝ h)) := exp_mem_lem_10 D h
  have aux_sym_5336 : ‖D.aux_sym_9256 g y‖ ^ 2 = Real.exp χ ^ 2 * aux_decl_156 D y := by
    have aux_sym_5336 := congrArg norm (aux_sym_7167 ((exp (ad D.L ℝ h)).map ofRealHom) 1 (Real.exp χ) (by
      rw [← aux_lem_14912, aux_eq_lem_9635, Matrix.mul_one, show W.map (Int.castRingHom ℂ) = (W.map (Int.castRingHom ℝ)).map ofRealHom from
        Matrix.ext fun _ _ => (ofReal_intCast _).symm, ← Matrix.map_mul, show _ * aux_sym_7793 _ _ = Real.exp χ • W.map (Int.castRingHom ℝ) from
        funext fun k => norm_exp_eq_of_matrix_lem_2 (congrFun (hχ _ wK) k)]
      exact Matrix.ext fun _ _ => ofReal_mul _ _) x)
    have aux_sym_5555 := A.aux_eq_lem_15060 re hx
    rw [show D.aux_sym_9256 (g * Matrix.map _ ofRealHom) x = _ from A.eq_of_complex_lem_163 re hx g, ← aux_sym_5223, norm_mul, norm_mul, mul_one, norm_real,
      Real.norm_of_nonneg (Real.exp_pos χ).le] at aux_sym_5336
    rw [← aux_sym_5223] at aux_sym_5555
    refine mul_right_cancel₀ (aux_lt_lem_1105 hx).ne' ?_
    generalize ‖aux_sym_10170 D _ x‖ = J, ‖D.aux_sym_9256 g y‖ = j, ‖D.aux_sym_9256 g x‖ = i at aux_sym_5336 aux_sym_5555 g2
    linear_combination (aux_decl_156 D y * (j * J + Real.exp χ * i)) * aux_sym_5336 - j ^ 2 * aux_sym_5555 + Real.exp χ ^ 2 * aux_decl_156 D y * g2
  obtain ⟨F, F', δ, f1, f2, aux_sym_2616⟩ := aux_lem_15494 (aux_lem_13689 (aux_sym_10142 hx)) (aux_eq_lem_5542 (aux_sym_10142 hx) ((aux_iff_lem_1958 (aux_sym_10142 hx)).1 S.pt.2.2.1))
  have sp := fun i => pt y hy (exp (ad D.L ℝ h) * F) P (diagonal (fun I => if ∑ j, δ (I j) < χ then 0 else Real.exp (-∑ j, δ (I j))) *
    aux_sym_7793 (Fin N) (F' * aux_sym_7426 ℝ P)) (Real.exp (-χ) * T ^ (1 * n)) _ (aux_lem_7335 (h_step_37974 i)) (fun j => by
      rw [← mulVec_mulVec, aux_sym_5223, aux_eq_lem_3448 re.1, aux_sym_9669 f1 f2]) (fun I J => by
      rw [diagonal_mul, abs_mul]
      refine mul_le_mul ?_ (of_matrix_lem_39 t N2 (aux_sym_7637 K f2) I J) (abs_nonneg _) (Real.exp_pos _).le
      split_ifs with q
      exacts [abs_zero.trans_le (Real.exp_pos _).le, (Real.abs_exp _).trans_le (Real.exp_le_exp.2 (neg_le_neg (not_lt.1 q)))])
    (mul_nonneg (Real.exp_pos _).le (pow_nonneg T.cast_nonneg _)) (by
      rw [show aux_sym_7793 (Fin N) (aux_sym_7426 ℝ P) = aux_sym_7793 (Fin N) F * aux_sym_7793 (Fin N) (F' * aux_sym_7426 ℝ P) by rw [← eq_of_matrix_lem_526, ← mul_assoc, f1, one_mul],
        show exp (ad D.L ℝ h) * F = F * diagonal fun i => Real.exp (δ i) by
          rw [aux_sym_2616, ← inv_eq_right_inv f1, Matrix.exp_conj _ _ (.of_mul_eq_one _ f1), Matrix.exp_diagonal, inv_eq_right_inv f1, mul_assoc,
            mul_eq_one_comm.1 f1, mul_one, Pi.exp_def, Real.exp_eq_exp_ℝ],
        eq_of_matrix_lem_526 F, show aux_sym_7793 (Fin N) (diagonal _) = _ from prod_eq_lem_17 _, Matrix.map_mul, aux_lem_14912]
      simp only [← Matrix.mul_assoc]
      refine congrArg (· * _) (Matrix.ext fun a I => ?_)
      rw [mul_diagonal, mul_diagonal, ← Real.exp_sum]
      split_ifs with q
      · exact (mul_zero _).trans (low f1 aux_sym_2616 hχ (fun w m μ l z a => aux_mem_lem_265 (p2 μ l z a) m) wK (aux_mem_lem_674 aux_sym_9570 sp aux_sym_7414 (h_step_37974 i)) a I q).symm
      · rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one])
  have aux_sym_5555 : T ^ a * (Real.exp (-χ) * T ^ (1 * n)) ^ 2 / aux_decl_156 D y * ‖D.aux_sym_9256 (g * aux_sym_364 D (γ i₁)) y‖ ^ 2 = T ^ (a + 1 * n * 2) := by
    rw [(h_step_30728 y hy).1, aux_sym_5336, Real.exp_neg, pow_add, pow_mul _ _ 2]
    clear * - gy
    field_simp
  have cg : ∀ i, (W * aux_sym_7793 (Fin N) (γ i).1 * aux_sym_7793 (Fin N) P.1).map (Int.castRingHom (ZMod M)) =
      (W * aux_sym_7793 (Fin N) P.1).map (Int.castRingHom (ZMod M)) := fun i => by
    rw [Matrix.map_mul, Matrix.map_mul, aux_lem_14912, show (γ i).1.map (Int.castRingHom (ZMod M)) = Matrix.map 1 (Int.castRingHom (ZMod M)) from
      Matrix.ext fun a b => ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 ((((aux_lem_8125 D M).1 _).1 (h_step_37974 i)).2 a b)).symm, ← aux_lem_14912,
      aux_eq_lem_9635, ← Matrix.map_mul, Matrix.mul_one, ← Matrix.map_mul]
  have aux_sym_9378 := aux_sym_94 (aux_sym_9445 _ _ _ _ · · · aux_sym_2187 (aux_sym_4494 P)) t (h_step_30728 y hy).2.of_norm (fun i => ⟨(sp i).1, fun p => ⟨(sp i).2 p.1 p.2,
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun (congrFun ((cg i₁).trans (cg i).symm) p.1) p.2)⟩⟩) (aux_sym_4494 P) aux_sym_5555 aux_sym_1112
      (by exact_mod_cast aux_sym_6948)
  have aux_sym_6612 : 0 ≤ aux_sym_10278.aux_sym_7793 D y x := div_nonneg (mul_pos gy (aux_lt_lem_1105 hx)).le (sq_nonneg _)
  have aux_sym_1301 : 0 < ‖D.aux_sym_9256 g y‖ ^ 2 := aux_sym_5336 ▸ mul_pos (pow_pos (Real.exp_pos χ) 2) gy
  rw [aux_sym_2804, mul_comm 2 m, pow_mul (aux_decl_156 D y), pow_mul (aux_sym_10278.aux_sym_7793 D y x), Real.sqrt_sq (pow_nonneg gy.le _), Real.sqrt_sq (pow_nonneg aux_sym_6612 _), mul_assoc,
    ← mul_pow, ← mul_assoc, mul_comm m 2]
  refine le_trans ?_ (mul_le_mul aux_sym_9378 (pow_le_pow_left₀ aux_sym_1301.le (aux_sym_7026 aux_sym_8407 aux_sym_7699 t1 t2 g1 g2) m)
    (pow_nonneg aux_sym_1301.le _) ((norm_nonneg _).trans aux_sym_9378))
  rw [(h_step_30728 y hy).1, norm_div, norm_one, norm_pow, pow_mul, one_div_mul_cancel (pow_pos aux_sym_1301 m).ne']

end aux_sym_6671.aux_sym_10665.G.I
