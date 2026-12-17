import Proofs.Matrix.MatrixSubmoduleZmodMem
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.Matrix.MatrixDetLinearMapEqZero
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
local instance (priority := 500) aux_sym_4729.aux_sym_10314.h_step_17451 {Sₜ h_step_18191} {h_step_6157 : Type} {h_step_54760 : h_step_6157 → ℝ} {n : h_step_6157 → ℕ} [h_step_38883 : aux_sym_4729.aux_sym_10314.aux_sym_5701 Sₜ (aux_sym_4729.aux_sym_10314.aux_sym_4373 h_step_54760 fun h_step_10517 => delta% aux_sym_6671.aux_sym_10278.U.e2 (n h_step_10517)) h_step_18191] : aux_sym_4729.aux_sym_10314.aux_sym_5701 Sₜ (aux_sym_4729.aux_sym_10314.aux_sym_4373 h_step_54760 fun h_step_10517 => aux_sym_6671.aux_sym_10278.U.e2 (n h_step_10517)) h_step_18191 := h_step_38883
local instance (priority := 500) aux_sym_4729.aux_sym_10314.h_step_14494 {Sₜ h_step_18191} {h_step_6157 : Type} {h_step_54760 : h_step_6157 → ℝ} {n : h_step_6157 → ℕ} [h_step_38883 : aux_sym_4729.aux_sym_10314.aux_sym_5701 Sₜ (aux_sym_4729.aux_sym_10314.aux_sym_4373 h_step_54760 fun h_step_10517 => delta% aux_sym_6671.aux_sym_10278.U.aux_sym_2758 (n h_step_10517)) h_step_18191] : aux_sym_4729.aux_sym_10314.aux_sym_5701 Sₜ (aux_sym_4729.aux_sym_10314.aux_sym_4373 h_step_54760 fun h_step_10517 => aux_sym_6671.aux_sym_10278.U.aux_sym_2758 (n h_step_10517)) h_step_18191 := h_step_38883
local instance aux_sym_4729.aux_sym_10314.h_step_43188 {Sₜ h_step_18191} {n : ℕ} [h_step_38883 : aux_sym_4729.aux_sym_10314.aux_sym_5701 Sₜ (aux_sym_4729.aux_sym_10314.aux_sym_10453 (delta% aux_sym_6671.aux_sym_10278.U.e2 n)) h_step_18191] : aux_sym_4729.aux_sym_10314.aux_sym_5701 Sₜ (aux_sym_4729.aux_sym_10314.aux_sym_10453 (aux_sym_6671.aux_sym_10278.U.e2 n)) h_step_18191 := h_step_38883
local instance aux_sym_4729.aux_sym_10314.h_step_33428 {Sₜ h_step_18191} {n : ℕ} [h_step_38883 : aux_sym_4729.aux_sym_10314.aux_sym_5701 Sₜ (aux_sym_4729.aux_sym_10314.aux_sym_10453 (delta% aux_sym_6671.aux_sym_10278.U.aux_sym_2758 n)) h_step_18191] : aux_sym_4729.aux_sym_10314.aux_sym_5701 Sₜ (aux_sym_4729.aux_sym_10314.aux_sym_10453 (aux_sym_6671.aux_sym_10278.U.aux_sym_2758 n)) h_step_18191 := h_step_38883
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
theorem norm_le_lem_283 (aux_sym_9570 : aux_sym_6529.auxDef_4023) (nu : AuxNs3008) (aux_sym_7392 : AuxNs600) (aux_sym_783 : AuxNs4740) (aux_sym_10448 : complexDef_162) (n : ℕ) : aux_sym_4729.aux_sym_10314.aux_sym_2678 (aux_sym_4729.aux_sym_10314.aux_sym_10453 n) (aux_sym_4729.aux_sym_10314.aux_sym_326 11) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun (c : ℕ) => aux_sym_4729.aux_sym_10314.aux_sym_2678 (aux_sym_4729.aux_sym_10314.aux_sym_10453 n) (aux_sym_4729.aux_sym_10314.aux_sym_326 11) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun (k : ℕ) => 0 < k ∧ ∀ D : AuxStruct54, D.n ≤ n → auxDef_194 D →
    ∃ Φ : ℕ → aux_sym_3583 D.n ℝ → ℝ, ∀ T M y x h, aux_sym_4990 D T 1 y x h → 3 ∣ M → T ^ c ≤ M → ∃ E, D.AuxStruct153 M k E ∧
      1 ≤ 2 * (aux_sym_2804 D k E y * √(aux_sym_10278.aux_sym_7793 D y x ^ k)) ∧ ∀ u ∈ D.X, ‖E u‖ ≤ Φ T u := by
  obtain ⟨c₁, -, aux_sym_783⟩ := aux_sym_783 n
  obtain ⟨ν, hν⟩ : ∃ ν, ν = (n + 1) ^ n := ⟨_, rfl⟩
  try have h_step_33965 := aux_sym_4729.aux_sym_10314.aux_sym_6738.eq hν
  obtain ⟨c₂, aux_sym_2220⟩ := matrix_complex_eq_zero_lem_15 aux_sym_7392 n ν c₁
  obtain ⟨a, e, co⟩ := matrix_det_ne_zero_lem_19 nu n ν c₂
  obtain ⟨c₀, -, nu⟩ := nu n
  obtain ⟨ζ, aux_sym_9445⟩ := complex_norm_le_lem_55
  obtain ⟨c', hc⟩ : ∃ c', c' = (2 * (1 * n * 2 + c₀) + 2) * ((e + 1) * (ν * ν) + 1) := ⟨_, rfl⟩
  try have h_step_33965 := aux_sym_4729.aux_sym_10314.aux_sym_6738.eq hc
  obtain ⟨m, hm⟩ : ∃ m, m = (e + 1) * (2 * (ν * ν) + (c' + 1)) := ⟨_, rfl⟩
  try have h_step_33965 := aux_sym_4729.aux_sym_10314.aux_sym_6738.eq hm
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
