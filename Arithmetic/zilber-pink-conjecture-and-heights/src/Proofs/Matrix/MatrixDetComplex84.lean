import Proofs.MvPolynomial.MvpolyMatrixDet245
import Proofs.Polynomial.PolyMatrixDet88
import Proofs.Matrix.MatrixRingHomComplex5
import Proofs.Matrix.MatrixDetFinrankIff2
import Proofs.Polynomial.PolyMatrixDetLe3

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs475.AuxNs3513
open aux_sym_6671 aux_sym_6671.L aux_sym_6671.AuxStruct54 Matrix Complex Finset
open aux_sym_9078 (matrixDef_73)

theorem aux_sym_10830 : auxDef_11804 := fun n R Q U χ χ' g l d b w w' i j => by
  have p : (0 : ℝ) < R := Nat.cast_pos.2 (lt_of_lt_of_le (by decide) g)
  obtain ⟨C, c, H⟩ := aux_sym_9078.aux_sym_7320.T.aux_lem_20393 (κ := Fin n) aux_sym_9078.aux_lem_22147 (c := 1 / R) (by positivity) (aux_sym_3620.aux_sym_6058.E g 1)
    (by rw [Fintype.card_sum, Fintype.card_fin]; exact aux_sym_3620.aux_sym_10407 g ((aux_sym_3620.Le.add (.aux_decl_256 l) (.aux_decl_256 l) : aux_sym_3620.Le 1 R _).mono))
    (by rw [one_div, inv_inv]; exact aux_sym_3620.aux_le_lem_179 1 le_rfl)
  have m : ∀ A : aux_sym_5046 n ℤ, matrixDef_73 (U.det • A) = (U.det : ℝ) • matrixDef_73 A := fun A => Matrix.ext fun _ _ => Int.cast_mul _ _
  have o : matrixDef_73 (1 : aux_sym_5046 n ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  have t : ∀ A B : aux_sym_5046 n ℤ, matrixDef_73 A * matrixDef_73 B = matrixDef_73 (A * B) := fun A B => (Matrix.map_mul (f := Int.castRingHom ℝ)).symm
  have b' : |(U.det : ℝ)| ≤ R := by exact_mod_cast b
  have := H _ Q χ' χ (U.det • U) U.adjugate (2 * (R * R * R)) w' w (by positivity)
    (by rw [mul_assoc, t, mul_adjugate, m, m, o, transpose_mul, w.1.eq, transpose_smul, mul_smul_comm, smul_mul_assoc, mul_one]) (by
      rw [m, mul_smul_comm, t, adjugate_mul, m, o, trace_smul, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul,
        ← mul_assoc _ _ (n : ℝ), ← abs_mul_abs_self (U.det : ℝ)]
      gcongr) i j
  rw [aux_sym_3620.aux_eq_lem_9873] at c
  have a := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_le_lem_6896 6 R)
  have y : aux_sym_3620.E 6 R * (2 * (R * R * R)) ≤ A 1 R := (aux_sym_3620.aux_sym_302 g ((aux_sym_3620.Le.aux_decl_256 le_rfl).mul (aux_sym_3620.Le.mul .aux_sym_373
    (((a 0).mul (a _)).mul (a _)))).mono).trans (aux_sym_253 g (by unfold aux_sym_6058 at g; nlinarith))
  have z : |(U.det • U) i j| ≤ (aux_sym_3620.E 6 R * (2 * (R * R * R)) : ℕ) := by
    exact_mod_cast this.trans (mul_le_mul_of_nonneg_right c (by positivity))
  rw [Matrix.smul_apply, smul_eq_mul, abs_mul] at z
  exact (le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs d)).trans (z.trans (Int.ofNat_le.2 y))

variable {D : AuxStruct54} {x x' y h f : aux_sym_3583 D.n ℝ}
theorem aux_eq_lem_2024 (y w : aux_sym_3583 D.n ℝ) : aux_sym_228 D y (aux_sym_135 w) = w ⬝ᵥ D.aux_sym_6532 y *ᵥ w := by
  rw [aux_sym_228, ← eq_of_matrix_lem_759]; simp [aux_sym_135, dotProduct]
theorem aux_sym_10062 (x : aux_sym_3583 D.n ℝ) : ∃ C : ℝ, ∀ v, aux_sym_228 D x v ≤ C * ‖v‖ ^ 2 := by
  refine ⟨∑ i, ∑ j, ‖(D.aux_sym_6532 x).map ofReal i j‖, fun v => (re_le_norm _).trans ((norm_sum_le _ _).trans ?_)⟩
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [norm_mul, Pi.star_apply, norm_star, sq, mul_comm, ← mul_assoc, sum_mul]
  exact mul_le_mul ((norm_sum_le _ _).trans (sum_le_sum fun j _ => (norm_mul _ _).trans_le
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (norm_nonneg _)))) (norm_le_pi_norm v i) (norm_nonneg _) (by positivity)
theorem aux_sym_352 (m : y ∈ aux_sym_8060 D.L) (u w : aux_sym_3583 D.n ℝ) : 2 * (w ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ u) ≤ u ⬝ᵥ D.aux_sym_6532 y *ᵥ u + w ⬝ᵥ D.aux_sym_6532 y *ᵥ w := by
  have p : 0 ≤ (u + aux_sym_2332 D.L y *ᵥ w) ⬝ᵥ D.aux_sym_6532 y *ᵥ (u + aux_sym_2332 D.L y *ᵥ w) := m.2.posSemidef.dotProduct_mulVec_nonneg _
  have s : ∀ a b, a ⬝ᵥ D.aux_sym_6532 y *ᵥ b = b ⬝ᵥ D.aux_sym_6532 y *ᵥ a := fun a b => by
    rw [dotProduct_mulVec, ← mulVec_transpose, show (D.aux_sym_6532 y)ᵀ = D.aux_sym_6532 y from m.2.1, dotProduct_comm]
  have e : ∀ v, D.aux_sym_6532 y *ᵥ v = -(aux_sym_9261 D.L ℝ *ᵥ aux_sym_2332 D.L y *ᵥ v) := fun v => by rw [mulVec_mulVec, ← neg_mulVec]; rfl
  rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, s (_ *ᵥ w) u, e (_ *ᵥ w), mulVec_mulVec w, aux_eq_lem_5418 m.1, one_mulVec,
    dotProduct_neg, dotProduct_neg, aux_eq_lem_3627 u, aux_eq_lem_3627 (_ *ᵥ w)] at p
  rw [e w, dotProduct_neg]
  linarith
section
variable {ι : Type} {r : ι → aux_sym_3583 D.n ℝ} {s t u : ι} (e : r u = r s + r t)
  (hr : ∀ s t u, ad D.L ℝ (r s) *ᵥ r t = 0 ∧ ad D.L ℝ (r s) * ad D.L ℝ (r t) * ad D.L ℝ (r u) = 0)
include hr e
theorem aux_decl_728 {w : ℂ} (hx : x ∈ D.X) (p : D.aux_sym_1065 (w • aux_sym_135 (r t)) x x') (q : D.aux_sym_1065 (w • aux_sym_135 (r s)) x' y) : D.aux_sym_1065 (w • aux_sym_135 (r u)) x y := by
  obtain ⟨A1, -, aux_sym_8971⟩ := aux_lem_11768 D
  have m : ∀ a, ad D.L ℂ (w • aux_sym_135 a) = w • ofRealHom.mapMatrix (ad D.L ℝ a) := fun a => by rw [aux_sym_8511, complex_eq_lem_106]; rfl
  have z : ∀ s t u, ad D.L ℂ (w • aux_sym_135 (r s)) * ad D.L ℂ (w • aux_sym_135 (r t)) * ad D.L ℂ (w • aux_sym_135 (r u)) = 0 := fun s t u => by
    simp only [m, smul_mul_assoc, mul_smul_comm, ← map_mul, (hr _ _ _).2, map_zero, smul_zero]
  have k : Commute (ad D.L ℂ (w • aux_sym_135 (r s))) (ad D.L ℂ (w • aux_sym_135 (r t))) := by
    rw [m, m]
    exact ((Commute.map (sub_eq_zero.1 (by rw [← aux_eq_lem_5927, (hr s t s).1, aux_eq_zero_lem_1359])) _).smul_left _).smul_right _
  have := (((aux_sym_8971 x hx).2.2.2 _ x' (A1 _ ((pow_three' _).trans (z t t t))) p).2.1 _ y (A1 _ ((pow_three' _).trans (z s s s)))).1 q
  rwa [show D.e2 (w • aux_sym_135 (r s)) * D.e2 (w • aux_sym_135 (r t)) = D.e2 (w • aux_sym_135 (r u)) from (aux_eq_lem_7702 k (z _ _ _) (z _ _ _)).symm.trans
    (congrArg aux_sym_7377 (by rw [e, m, m, m, aux_sym_5935, map_add, smul_add]))] at this
theorem aux_lem_18243 (p : AuxNs11 (r s)) (q : AuxNs11 (r t)) : AuxNs11 (r u) := fun w a x b =>
  let ⟨_, c⟩ := q w a x b; (p w a _ c.1).imp fun _ => aux_decl_728 e hr b c
theorem aux_sym_110 (aux_sym_6713 : auxDef_12761) (aux_sym_5336 : AuxNs249) (s1 : AuxNs238) (p : AuxNs11 (r s)) (q : AuxNs11 (r t)) (T : AuxNs2322 (r u) h f) : ad D.L ℝ h *ᵥ r s = (2 : ℝ) • r s := by
  refine aux_lem_30394 T fun l hl w o => ?_
  by_contra z
  obtain ⟨_, G⟩ := aux_sym_6713 D
  obtain ⟨b, G, -⟩ := G.exists
  have x0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨C, c⟩ := aux_sym_10062 D.y₀
  obtain ⟨R, hR⟩ := exists_nat_ge (max (max (b : ℝ) (b * C)) (max ‖r u‖ (max ‖h‖ ‖f‖)))
  simp only [max_le_iff, Nat.cast_le] at hR
  obtain ⟨B, aux_sym_9577, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ aux_sym_8248 4 R * ‖w‖ ^ 2 = B := ⟨_, by positivity, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ, μ * (w ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ r s) = B + 1 := ⟨_, div_mul_cancel₀ _ z⟩
  obtain ⟨τ, h_step_23458, hτ⟩ : ∃ τ : ℝ, 0 < τ ∧ μ ^ 2 * A 1 b + B + 1 = τ := ⟨_, by positivity, rfl⟩
  have im : 0 ≤ (I * τ).im := by simpa using h_step_23458.le
  obtain ⟨x', a1⟩ := q _ im _ x0
  obtain ⟨y, a2⟩ := p _ im _ a1.1
  have my := connectedComponentIn_subset _ _ a2.1
  have aux_sym_8407 := (aux_sym_5336 D b _ G ((pow_three' _).trans (hr s s s).2) p τ h_step_23458.le _ a1.1 y a2).2
  have aux_sym_6691 := s1 D R _ h f y τ (le_trans G.aux_sym_10448.1 hR.1.1) ⟨G.aux_sym_10448.2.1.trans hR.1.1, fun i j k => (G.aux_sym_10448.2.2 i j k).trans (Int.ofNat_le.2 hR.1.1)⟩
    my T hR.2.1 hR.2.2.1 hR.2.2.2 h_step_23458.le (fun v => ((aux_sym_5336 D b _ G T.1 (aux_lem_18243 e hr p q) τ h_step_23458.le _ x0 y (aux_decl_728 e hr x0 a1 a2)).1 v).trans
      ((mul_le_mul_of_nonneg_left (c v) b.cast_nonneg).trans ((mul_assoc _ _ _).ge.trans
        (mul_le_mul_of_nonneg_right hR.1.2 (sq_nonneg _))))) l w o
  have aux_sym_5404 := aux_sym_352 my ((τ * μ) • r s) w
  rw [aux_eq_lem_2024] at aux_sym_8407 aux_sym_6691
  have aux_sym_9087 := (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (show 1 ≤ 1 + τ by linarith) hl)
    (my.2.posSemidef.dotProduct_mulVec_nonneg w)).trans aux_sym_6691
  rw [_root_.zpow_neg_one, mul_inv_le_iff₀ (by positivity), hB] at aux_sym_9087
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at aux_sym_5404
  rw [mul_assoc τ, hμ] at aux_sym_5404
  have aux_sym_7089 : w ⬝ᵥ D.aux_sym_6532 y *ᵥ w ≤ B * (1 + τ) := aux_sym_9087
  nlinarith [mul_le_mul_of_nonneg_left aux_sym_8407 (sq_nonneg μ), mul_nonneg aux_sym_9577 h_step_23458.le]
end

theorem aux_sym_9138 {h w : aux_sym_3583 D.n ℚ} {l : ℤ} : aux_sym_5957 (aux_sym_8218 h) l (aux_sym_8218 w) ↔ ad D.L ℚ h *ᵥ w = (l : ℚ) • w := by
  rw [aux_sym_5957, aux_eq_lem_7051, funext_iff, funext_iff]
  simp only [aux_sym_8218, Pi.smul_apply, smul_eq_mul]
  norm_cast
theorem aux_decl_94 (aux_sym_6713 : auxDef_12761) (aux_sym_5336 : AuxNs249) (s1 : AuxNs238) : sumDef_87 := fun D R a N g s aux_sym_1545 p => by
  have q0 : aux_sym_4062 (0 : aux_sym_5046 D.n ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
  have c0 : aux_sym_8218 (0 : aux_sym_3583 D.n ℚ) = 0 := funext fun _ => Rat.cast_zero
  have aux_sym_2003 : ∀ s t u : Finset (Fin a), ad D.L ℚ (∑ j ∈ s, N j) * ad D.L ℚ (∑ j ∈ t, N j) * ad D.L ℚ (∑ j ∈ u, N j) = 0 :=
    fun s t u => by simp only [sum_eq_of_finset_lem_161, sum_mul, mul_sum, (aux_sym_1545.2.2 _ _ _).2, sum_const_zero]
  have hr : ∀ s t u : Finset (Fin a), ad D.L ℝ (aux_sym_8218 (∑ j ∈ s, N j)) *ᵥ aux_sym_8218 (∑ j ∈ t, N j) = 0 ∧
      ad D.L ℝ (aux_sym_8218 (∑ j ∈ s, N j)) * ad D.L ℝ (aux_sym_8218 (∑ j ∈ t, N j)) * ad D.L ℝ (aux_sym_8218 (∑ j ∈ u, N j)) = 0 := fun s t u =>
    ⟨by simp only [aux_eq_lem_7051, sum_eq_of_finset_lem_161, sum_mulVec, mulVec_sum, fun i j => (aux_sym_1545.2.2 i j i).1, sum_const_zero, c0],
      by simp only [aux_eq_lem_11692, ← aux_eq_lem_15563, aux_sym_2003, q0]⟩
  have aux_sym_6886 : ∀ t : Finset (Fin a), AuxNs11 (aux_sym_8218 (∑ j ∈ t, N j)) := fun t => by
    induction t using Finset.cons_induction with
    | empty =>
      refine fun w _ x m => ⟨x, m, ?_⟩
      rw [sum_empty, c0, show aux_sym_135 (0 : aux_sym_3583 D.n ℝ) = 0 from rfl, smul_zero, e2, aux_eq_zero_lem_1359]
      simp
    | cons k t m ih =>
      have := aux_lem_18243 (s := {k}) (t := t) (u := cons k t m) (by rw [sum_cons, sum_singleton, aux_eq_lem_16176]) hr (by rw [sum_singleton]; exact p k) ih
      exact this
  have aux_sym_10871 : ∀ (u : Finset (Fin a)) h f, aux_sym_6445 (∑ j ∈ u, N j) h f → ∀ t ⊆ u, aux_sym_5957 (aux_sym_8218 h) 2 (aux_sym_8218 (∑ j ∈ t, N j)) := fun u h f T t m => by
    have := aux_sym_110 (u := u) (s := t) (t := u \ t) (h := aux_sym_8218 h) (f := aux_sym_8218 f) (by rw [← aux_eq_lem_16176, add_comm, sum_sdiff m]) hr aux_sym_6713 aux_sym_5336 s1 (aux_sym_6886 _) (aux_sym_6886 _)
      ⟨(pow_three' _).trans (hr u u u).2, by rw [aux_eq_lem_7051, T.2.1], by simpa only [aux_sym_5957, Int.cast_ofNat] using (aux_sym_9138 (l := 2)).2 T.2.2.1,
        by simpa only [aux_sym_5957, Int.cast_neg, Int.cast_ofNat, neg_smul] using (aux_sym_9138 (l := -2)).2 (T.2.2.2.trans (neg_smul _ _).symm)⟩
    simpa only [aux_sym_5957, Int.cast_ofNat] using this
  obtain ⟨h, f, P, l, h1, h2, h3, h4, H⟩ := aux_sym_299 g s aux_sym_1545.1 (e := fun k => ∑ j ∈ Iic k, N j) (fun k i => by
    rw [Finset.sum_apply]
    exact B.aux_sym_3383.aux_sym_302 (k := 0) g ⟨_, B.aux_lem_17697 _ fun j => aux_sym_10103 (aux_sym_1545.2.1 j i), ((aux_sym_3620.Le.aux_decl_256 (j := 0) le_rfl).add (.aux_decl_256 le_rfl)).pow
      (.aux_decl_256 ((card_le_univ _).trans ((Fintype.card_fin a).trans_le aux_sym_1545.1)))⟩) (fun k => (pow_three' _).trans (aux_sym_2003 _ _ _))
    fun k h f T j m => aux_sym_9138.1 (aux_sym_10871 _ h f T _ (Iic_subset_Iic.2 m))
  exact ⟨h, f, P, l, h1, h2, h3, h4, fun k => ⟨(H k).1, fun j m => by
    simpa only [sum_singleton] using aux_sym_10871 _ _ _ (H k).1 {j} (by simpa using m),
    fun j => aux_sym_9138.2 (((H k).2.1 j).trans (zero_smul ℚ _).symm), fun i => ⟨aux_sym_9138.2 ((H k).2.2 i).1, ((H k).2.2 i).2⟩⟩⟩

end aux_sym_4729.AuxNs475.AuxNs3513
