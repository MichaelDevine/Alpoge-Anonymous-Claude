import Proofs.Topology.ZmodFilterDist
import Proofs.Measure.MeasureZmodPrime45
import Proofs.Measure.MeasureMatrixEventuallyMem

open scoped NNReal
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020
open aux_sym_5167.aux_sym_2357 (AuxNs34 aux_decl_268 aux_sym_36 aux_sym_5656)

private theorem eq_of_prime_lem_154 {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} {D : AuxNs413 W} {η l : ℝ}
    (L : AuxNs896 D η l) (j : ℕ) : aux_decl_293 L 0 j = L.G j := by
  cases j <;> rfl

private theorem aux_le_lem_9053 {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 3) : 0 ≤ aux_sym_197 η :=
  Real.log_nonneg ((one_le_div (by linarith)).2 (by linarith))

theorem aux_lem_13507 (h_step_19843 : auxDef_11911) (h_step_31005 : logDef_124) (h_step_42494 : AuxNs5809) :
    auxDef_9060 := by
  intro K A d C n a s _ _ _ 𝒮 T hA adm j hj round V aux_sym_1480 hV
  have hs : aux_sym_5167.aux_sym_2357.AuxNs6177 s := aux_sym_5167.aux_sym_2357.eventually_iff_lem_15.1 aux_sym_5167.aux_sym_2357.eventually_lem_20 s adm.ok
  obtain ⟨h_step_55001, h_step_32546, -, unit, h_step_35903, h_step_52331, -, -⟩ := h_step_31005 adm
  obtain ⟨y, eqv, aux_sym_3679, lifts⟩ := round
  have ht := hs.t
  have hl := hs.lam
  have aux_sym_5952 := hs.J
  have h_step_8977 := hs.aux_sym_9989
  have hbase : 1 ≤ s.aux_sym_363 n 10 := Nat.ceil_pos.2 (pow_pos (by nlinarith) _)
  obtain ⟨u, hu, lift⟩ := lifts V aux_sym_1480 fun ω => (hV ω).trans (by
    exact_mod_cast AuxNs423.aux_lem_21235 hbase (by unfold ex; omega))
  have h_step_51659 : (1 : ℝ) ≤ aux_sym_2818 n a s := by exact_mod_cast h_step_55001
  have hΘ : 1 ≤ aux_sym_5421 a s := by linarith
  have hε0 : 0 < aux_decl_401 n a s := hs.aux_lt_lem_457 _
  have hinv : (aux_decl_268 s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have aux_sym_3785 : aux_decl_401 n a s ≤ 1 := pow_le_one₀ (by positivity) hinv
  have hsq : aux_decl_401 n a s ≤ √(aux_decl_268 s * aux_decl_401 n a s) := Real.le_sqrt_of_sq_le (by nlinarith)
  have h_step_12723 : aux_sym_5421 a s ^ j ≤ aux_sym_5421 a s ^ n := pow_le_pow_right₀ hΘ hj
  have h_step_54353 : 0 ≤ aux_sym_5421 a s ^ j * √(aux_decl_268 s * aux_decl_401 n a s) := by positivity
  have h_step_24436 : aux_sym_5421 a s ^ j * √(aux_decl_268 s * aux_decl_401 n a s) * aux_sym_5421 a s ≤ 1 := by
    rw [← unit, pow_succ]
    have := mul_le_mul_of_nonneg_right h_step_12723 (Real.sqrt_nonneg (aux_decl_268 s * aux_decl_401 n a s))
    nlinarith
  have h_step_4308 : 0 < aux_sym_5656 s a := hs.aux_lt_lem_457 a
  have aux_sym_4735 : aux_sym_5656 s a ≤ 1 := pow_le_one₀ (by positivity) hinv
  have h_step_31211 : aux_decl_268 s ^ a * aux_sym_5656 s a = 1 := by
    rw [aux_sym_5167.aux_sym_2357.aux_sym_5656, ← mul_pow, mul_inv_cancel₀ (by linarith), one_pow]
  have hId : aux_sym_5421 a s * aux_sym_5656 s a ^ 2 = aux_decl_268 s ^ 2 := by
    calc aux_sym_5421 a s * aux_sym_5656 s a ^ 2 = aux_decl_268 s ^ 2 * (aux_decl_268 s ^ a * aux_sym_5656 s a) ^ 2 := by rw [aux_sym_5421]; ring
      _ = aux_decl_268 s ^ 2 := by rw [h_step_31211]; ring
  have hXE : aux_sym_5421 a s ^ j * √(aux_decl_268 s * aux_decl_401 n a s) * 10000 ≤ aux_sym_5656 s a ^ 2 := by
    have : aux_sym_5421 a s ^ j * √(aux_decl_268 s * aux_decl_401 n a s) * aux_decl_268 s ^ 2 ≤ aux_sym_5656 s a ^ 2 := by
      rw [← hId]; nlinarith
    nlinarith
  have h_step_28925 : aux_sym_5421 a s ^ j * aux_decl_401 n a s ≤ aux_sym_5421 a s ^ j * √(aux_decl_268 s * aux_decl_401 n a s) :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  have aux_sym_8854 : a + 1 ≤ K.al := by
    have := adm.exponent
    have := Nat.le_mul_of_pos_right (12 * a + 12) (show 0 < n + 1 by omega)
    omega
  have h_step_4305 : 100 ≤ aux_sym_5656 s a * s.lam := by
    have := adm.ok.aux_le_lem_3895 aux_sym_8854
    rw [pow_succ] at this
    nlinarith
  have h_step_14613 : aux_sym_5421 a s ^ j ≤ s.lam := by
    rw [aux_sym_5421, ← pow_mul]
    refine adm.ok.aux_le_lem_3895 ?_
    have := adm.exponent
    have := Nat.mul_le_mul (show 2 * a + 2 ≤ 12 * a + 12 by omega) (show j ≤ n + 1 by omega)
    omega
  have key : ∀ p : aux_sym_4191 10 s.J, (distDef_23 (aux_sym_5421 a s ^ j * √(aux_decl_268 s * aux_decl_401 n a s) * s.lam) (fun E => s.aux_sym_9989 • (T.low p).G j E) (y p) ∧
      (distDef_23 (aux_sym_5421 a s ^ j * √(aux_decl_268 s * aux_decl_401 n a s) * s.lam) (y p) fun E => s.aux_sym_9989 • aux_decl_293 (T.high p) (j - j) j E) ∧
      ∀ E, AuxNs2909 E → aux_sym_2804 (aux_sym_10645 (y p E)) ≤ 2 * (aux_sym_5421 a s ^ j * aux_decl_401 n a s * s.lam)) →
      ∀ E, AuxNs2909 E → dist (y p E) (s.aux_sym_9989 • (T.low p).G j E) ≤ 3 / 5 * aux_sym_5656 s a * s.lam := by
    rintro p ⟨lo, up, nu⟩ E hE
    rw [Nat.sub_self, eq_of_prime_lem_154] at up
    have h_step_39883 : 0 ≤ aux_sym_36 s := by unfold aux_sym_36; positivity
    have h_step_41004 : aux_sym_36 s ≤ 1 := pow_le_one₀ (by positivity) hinv
    have h_step_27993 : (2 : ℝ) / aux_sym_2818 n a s ≤ 2 := div_le_self (by norm_num) h_step_51659
    have aux_sym_10764 : 0 ≤ aux_sym_197 (aux_sym_3741 n a s) :=
      aux_le_lem_9053 (add_nonneg h_step_39883 (by positivity)) (show aux_sym_36 s + 2 / aux_sym_2818 n a s ≤ 3 by linarith)
    have hn : (n : ℝ) + 1 ≤ aux_decl_268 s := (aux_sym_5167.aux_sym_2357.aux_le_lem_10615 n).trans adm.ok.1
    have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
    have h_step_29697 : (j : ℝ) * aux_sym_36 s ≤ 1 :=
      calc (j : ℝ) * aux_sym_36 s ≤ aux_decl_268 s * (aux_decl_268 s)⁻¹ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) h_step_39883
        _ = (aux_decl_268 s)⁻¹ := by field_simp
        _ ≤ 1 := hinv
    have aux_sym_2220 := h_step_42494 (T.high p) (T.low p) (h_step_19843 adm p).2.2.1 (h_step_19843 adm p).2.1
      ((mul_le_mul_of_nonneg_right hj' aux_sym_10764).trans h_step_52331)
      ((mul_le_mul_of_nonneg_left hs.aux_sym_5122 (Nat.cast_nonneg j)).trans h_step_29697) (eqv p) lo up nu E hE
    have hdiff : (j : ℝ) * (aux_sym_197 (aux_sym_3741 n a s) - aux_sym_197 (aux_sym_36 s)) ≤ aux_sym_5656 s a ^ 2 / 4 := by
      rcases le_total 0 (aux_sym_197 (aux_sym_3741 n a s) - aux_sym_197 (aux_sym_36 s)) with h | h
      · exact (mul_le_mul_of_nonneg_right hj' h).trans h_step_35903
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg j) h]
    obtain ⟨D, hD⟩ : ∃ D, D = dist (y p E) (s.aux_sym_9989 • (T.low p).G j E) := ⟨_, rfl⟩
    rw [← hD] at aux_sym_2220 ⊢
    rw [h_step_8977] at aux_sym_2220
    set X := aux_sym_5421 a s ^ j * √(aux_decl_268 s * aux_decl_401 n a s)
    have h_step_17229 : 0 ≤ s.lam := by linarith [sq_nonneg (aux_decl_268 s)]
    have hν : X * s.lam + 2 * (aux_sym_5421 a s ^ j * aux_decl_401 n a s * s.lam) ≤ 3 * X * s.lam := by
      linarith [mul_le_mul_of_nonneg_right h_step_28925 h_step_17229]
    have hX1 : X ≤ 1 := by linarith [pow_le_one₀ (n := 2) h_step_4308.le aux_sym_4735]
    have h₂ : (X * s.lam + 2 * (aux_sym_5421 a s ^ j * aux_decl_401 n a s * s.lam)) *
        (4 * s.lam + (X * s.lam + 2 * (aux_sym_5421 a s ^ j * aux_decl_401 n a s * s.lam))) ≤
        3 * X * s.lam * (4 * s.lam + 3 * X * s.lam) :=
      mul_le_mul hν (by linarith) (by positivity) (by positivity)
    have h₃ : 3 * X * s.lam * (4 * s.lam + 3 * X * s.lam) ≤ s.lam ^ 2 * (21 / 10000 * aux_sym_5656 s a ^ 2) :=
      calc 3 * X * s.lam * (4 * s.lam + 3 * X * s.lam) = s.lam ^ 2 * (12 * X + 9 * X ^ 2) := by ring
        _ ≤ s.lam ^ 2 * (21 * X) := mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left hX1 h_step_54353]) (sq_nonneg _)
        _ ≤ s.lam ^ 2 * (21 / 10000 * aux_sym_5656 s a ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have h₄ := mul_le_mul_of_nonneg_left hdiff (sq_nonneg s.lam)
    have : D ^ 2 ≤ (3 / 5 * aux_sym_5656 s a * s.lam) ^ 2 :=
      calc _ ≤ s.lam ^ 2 * (aux_sym_5656 s a ^ 2 / 4) + s.lam ^ 2 * (21 / 10000 * aux_sym_5656 s a ^ 2) := by linarith
        _ ≤ (3 / 5 * aux_sym_5656 s a * s.lam) ^ 2 := by linarith [sq_nonneg (aux_sym_5656 s a * s.lam)]
    exact (pow_le_pow_iff_left₀ (hD ▸ dist_nonneg) (by positivity) two_ne_zero).1 this
  have h_step_17229 : 0 < s.lam := by linarith [mul_pos (by linarith : (0 : ℝ) < aux_decl_268 s) (by linarith : (0 : ℝ) < aux_decl_268 s)]
  have h_step_2706 : s.aux_sym_9989 ≠ 0 := fun e => by rw [e, NNReal.coe_zero] at h_step_8977; linarith
  have aux_sym_1834 : aux_sym_5167.aux_sym_2357.AuxNs1031 𝒮 (9 * aux_sym_5421 a s ^ j * aux_decl_401 n a s + 9 * aux_sym_5421 a s ^ j * aux_decl_401 n a s)
      (aux_sym_5421 a s ^ j * aux_decl_401 n a s + 3 / 5 * aux_sym_5656 s a) (s.aux_sym_9989⁻¹ • u) (fun p => (𝒮 p).T.G j) V := by
    refine AuxNs6603.mono (AuxNs6603.aux_decl_400 lift aux_sym_3679) le_rfl ?_
    rintro p ⟨hp₁, hp₂⟩ E hE
    have h₁ := key p hp₂ _ (AuxNs4037.aux_lem_6633 hj hE.1)
    rw [← (𝒮 p).dist_eq_lem_118, AuxNs2966.eq_of_nnreal_lem_250] at h₁
    have h₂ := (dist_triangle _ _ _).trans (add_le_add (hp₁ E hE) h₁)
    have h₃ := aux_sym_10020.dist_eq_of_nnreal_lem s.aux_sym_9989 (A.auxDef_6224 p.1 (s.aux_sym_9989⁻¹ • u)) ((𝒮 p).aux_decl_62 ((𝒮 p).T.G j E))
    rw [aux_sym_279.eq_of_nnreal_lem_449, smul_smul, mul_inv_cancel₀ h_step_2706, one_smul, h_step_8977, ← aux_sym_279.eq_of_nnreal_lem_449, T.link p j] at h₃
    show dist _ ((𝒮 p).aux_decl_62 ((𝒮 p).T.G j E)) ≤ _
    rw [T.link p j]
    exact le_of_mul_le_mul_left (h₃.ge.trans (h₂.trans_eq (by ring))) h_step_17229
  have aux_sym_2947 : aux_sym_5656 s a ^ 2 ≤ aux_sym_5656 s a := pow_le_of_le_one h_step_4308.le aux_sym_4735 two_ne_zero
  have h_step_49224 : 100 * aux_sym_5656 s a ≤ 1 := hs.aux_le_lem_10239 adm.accuracy
  obtain ⟨G, hG, aux_sym_1173⟩ := aux_sym_5167.aux_sym_2357.eventually_iff_lem_15.1 (aux_sym_5167.aux_sym_2357.eventually_eq_zero_lem_3 (n := n) hA (le_refl 10) 1
    (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))) s adm.ok 𝒮 _ _ _ _ _ _ V (fun p E hE =>
      ⟨((𝒮 p).T.fld_2418 _ hj E hE).2, aux_sym_5167.aux_sym_2357.eventually_iff_lem_15.1 (aux_sym_5167.aux_sym_2357.prime_eventually_le_lem n) s adm.ok (𝒮 p).T j hj E hE,
        (((𝒮 p).T.aux_sym_10068 _ hj).aux_sym_3123 E hE).aux_sym_181⟩) aux_sym_1480 (by linarith) (by linarith) (hu.smul hA s.aux_sym_9989⁻¹) aux_sym_1834
  have hti : s.aux_sym_1530 1 * (aux_sym_5656 s a * s.lam) = aux_sym_5656 s a := by
    rw [show s.aux_sym_1530 1 * (aux_sym_5656 s a * s.lam) = aux_sym_5656 s a * (s.lam * s.aux_sym_1530 1) by ring, hs.aux_eq_lem_7246, mul_one]
  have h_step_46736 := mul_le_mul_of_nonneg_left h_step_4305 (hs.aux_lt_lem_822 1).le
  refine ⟨G, hG.mono le_rfl ?_, aux_sym_1173.mono (by linarith) (by linarith)⟩
  rw [NNReal.coe_inv, h_step_8977]
  calc s.lam⁻¹ * (3 * aux_sym_5421 a s ^ j * s.lam ^ 255) ≤ s.lam⁻¹ * (3 * s.lam * s.lam ^ 255) := by gcongr
    _ = 3 * s.lam ^ 255 := by field_simp
    _ ≤ s.lam * s.lam ^ 255 := by gcongr; linarith [hs.aux_sym_7269]
    _ = s.lam ^ 256 := by ring
end aux_sym_5167.E.AuxNs6906
