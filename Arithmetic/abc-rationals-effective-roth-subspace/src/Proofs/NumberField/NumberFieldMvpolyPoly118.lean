import Proofs.WittVector.WittNumberFieldMvpoly46
import Proofs.NumberField.NumberFieldMvpolyPolyLe54

namespace aux_sym_4781.aux_sym_9190.AuxNs896
open aux_sym_5167 aux_sym_5167.V aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module _root_.aux_sym_4157
  Height aux_sym_5167.V.aux_sym_7037
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)
open aux_sym_5167.aux_sym_349 (aux_sym_2211 aux_sym_7133)
open Fintype (card)

theorem aux_sym_6714 {ι : Type} {g g' : ℕ} {P : MvPolynomial ι ℤ} (h : aux_sym_388 g P)
    (hg : g ≤ g') : aux_sym_388 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem of_mvpoly_poly_lem_7 {ι : Type} {g g' : ℕ} {P : Polynomial (MvPolynomial ι ℤ)}
    (h : AuxNs4315 g P) (hg : g ≤ g') : AuxNs4315 g' P :=
  ⟨h.1.trans hg, fun j => aux_sym_6714 (h.2 j) hg⟩

theorem aux_lem_11972 {γ ι ζ φ : Type} {g g' : ℕ} {𝒜 : AuxNs3197 γ ι ζ φ} (h :
    AuxNs508.auxDef_1466 g 𝒜)
    (hg : g ≤ g') : AuxNs508.auxDef_1466 g' 𝒜 :=
  ⟨aux_sym_6714 h.1 hg, of_mvpoly_poly_lem_7 h.2.1 hg, fun f i => of_mvpoly_poly_lem_7 (h.2.2.1 f i) hg,
    fun f => of_mvpoly_poly_lem_7 (h.2.2.2 f) hg⟩

section auxDef_2810
variable {M x y i j : ℕ}
private theorem aux_le_lem_7807 (hM : 2 ≤ M) (hx : x ≤ M ^ i) (hy : y ≤ M ^ j) :
    x + y ≤ M ^ (max i j + 1) := by
  have h1 : M ^ i ≤ M ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : M ^ j ≤ M ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have h3 : 2 * M ^ max i j ≤ M ^ max i j * M := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ hM
  rw [pow_succ]
  omega

private theorem aux_le_lem_9801 (hx : x ≤ M ^ i) (hy : y ≤ M ^ j) : x * y ≤ M ^ (i + j) :=
  (pow_add M i j).symm ▸ Nat.mul_le_mul hx hy

end auxDef_2810

section AuxNs896
variable {a s : ℕ} {G : ℕ → ℕ}

private theorem aux_le_lem_22 (hG : AuxNs6762 a G) {b x E : ℕ} (hE : E ≤ 100) (hx : x ≤ (a + b + 2) ^ E) :
    x ≤ G b := by
  have h_step_40367 : 100 ≤ (a + 10) ^ 2 := by
    have := Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2
    norm_num at this ⊢
    exact this
  calc x ≤ (a + b + 2) ^ E := hx
    _ ≤ (a + b + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) (hE.trans h_step_40367)
    _ ≤ G b := hG.2 b

private theorem aux_le_lem_9850 (hG : AuxNs6762 a G) {x E : ℕ} (i : ℕ) (hE : E ≤ 100)
    (hx : x ≤ (a + G^[i] s + 2) ^ E) : x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact aux_le_lem_22 hG hE hx

private theorem aux_lem_7427 (hG : AuxNs6762 a G) : Monotone fun i => G^[i] s := by
  refine monotone_nat_of_le_succ fun i => aux_le_lem_9850 hG i (E := 1) (by norm_num) ?_
  rw [pow_one]
  omega

private theorem aux_le_lem_2720 (hG : AuxNs6762 a G) {x i : ℕ} (hx : x ≤ G^[i] s) : G x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem aux_le_lem_7051 {x i : ℕ} (hx : x ≤ G^[i] s) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem aux_le_lem_4541 {x i : ℕ} (hx : x ≤ a) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

end AuxNs896

theorem aux_lem_33159 {a : ℕ} {G G' : ℕ → ℕ} (hS : AuxNs57 a G G')
    {s n k d h_step_16219 aux_sym_6198 aux_sym_3946 Hc g1 AuxStruct196 h_step_857 km aux_sym_8244 : ℕ} (hn : n ≤ a) (hd : d ≤ a) (hk : k ≤ s) (h_step_34663 : h_step_16219 ≤ s)
    (hsa : aux_sym_6198 = s + a) (h_step_2469 : aux_sym_3946 = s + n * k)
    (h_step_3871 : Hc = aux_sym_9190.aux_sym_183.AuxNs239.auxDef_12796 G aux_sym_6198) (hg1 : g1 = Hc + aux_sym_6198 + n * k)
    (h_step_10881 : AuxStruct196 ≤ G g1) (h_step_13974 : h_step_857 = G aux_sym_3946 + aux_sym_6198)
    (aux_sym_9143 : km = G h_step_857 + AuxStruct196 + 2 * d * aux_sym_6198 * aux_sym_6198 + d * aux_sym_6198 + 2 * aux_sym_6198 + k + 1)
    (hg3 : aux_sym_8244 = km + G aux_sym_3946 + 8 * (aux_sym_6198 * aux_sym_6198) + 8 * aux_sym_6198 + 8) :
    G aux_sym_8244 + (2 * d * h_step_16219 + 1) * ((2 * (d + 1) * AuxStruct196 + 1) * s) ≤ G' s := by
  have hG : AuxNs6762 a G := hS.1
  have mono := aux_lem_7427 (s := s) hG
  have hs0 : s ≤ G^[0] s := le_rfl
  have aux_sym_6142 : k ≤ G^[0] s := hk
  have h_step_32916 : aux_sym_6198 ≤ G^[1] s := by
    rw [hsa]
    exact aux_le_lem_9850 hG 0 (by norm_num)
      (aux_le_lem_7807 (by omega) (aux_le_lem_7051 hs0) (aux_le_lem_4541 le_rfl))
  have h_step_9514 : aux_sym_3946 ≤ G^[1] s := by
    rw [h_step_2469]
    exact aux_le_lem_9850 hG 0 (by norm_num) (aux_le_lem_7807 (by omega) (aux_le_lem_7051 hs0)
      (aux_le_lem_9801 (aux_le_lem_4541 hn) (aux_le_lem_7051 aux_sym_6142)))
  have h_step_12071 : G aux_sym_3946 ≤ G^[2] s := aux_le_lem_2720 hG h_step_9514
  have h_step_18046 : G aux_sym_6198 ≤ G^[2] s := aux_le_lem_2720 hG h_step_32916
  have h_step_40575 : aux_sym_6198 ≤ G^[2] s := h_step_32916.trans (mono (by norm_num))
  have aux_sym_969 : k ≤ G^[2] s := aux_sym_6142.trans (mono (by norm_num))
  have aux_sym_7296 : 2 ≤ a + G^[2] s + 2 := by omega
  have p1 : 1 ≤ (a + G^[2] s + 2) ^ 0 := by simp
  have pS := aux_le_lem_7051 (a := a) h_step_40575
  have aux_sym_1208 := aux_le_lem_7051 (a := a) h_step_18046
  have aux_sym_1492 := aux_le_lem_7807 aux_sym_7296 (aux_le_lem_7807 aux_sym_7296 p1 pS) (aux_le_lem_9801 pS pS)
  have aux_sym_4257 := aux_le_lem_9801 aux_sym_1208 aux_sym_1492
  have aux_sym_9620 := aux_le_lem_7807 aux_sym_7296 (aux_le_lem_7807 aux_sym_7296 p1 aux_sym_4257) (aux_le_lem_9801 pS pS)
  have aux_sym_4065 := aux_le_lem_7807 aux_sym_7296 (aux_le_lem_9801 (aux_le_lem_7807 aux_sym_7296 pS p1) aux_sym_9620) aux_sym_4257
  have h_step_48107 : Hc = (aux_sym_6198 + 1) * (1 + G aux_sym_6198 * (1 + aux_sym_6198 + aux_sym_6198 * aux_sym_6198) + aux_sym_6198 * aux_sym_6198) +
      G aux_sym_6198 * (1 + aux_sym_6198 + aux_sym_6198 * aux_sym_6198) := by rw [h_step_3871]; rfl
  have h_step_20404 : g1 ≤ G^[3] s := by
    rw [hg1, h_step_48107]
    exact aux_le_lem_9850 hG 2 (by norm_num) (aux_le_lem_7807 aux_sym_7296 (aux_le_lem_7807 aux_sym_7296 aux_sym_4065 pS)
      (aux_le_lem_9801 (aux_le_lem_4541 hn) (aux_le_lem_7051 aux_sym_969)))
  have h_step_33395 : h_step_857 ≤ G^[3] s := by
    rw [h_step_13974]
    exact aux_le_lem_9850 hG 2 (by norm_num) (aux_le_lem_7807 aux_sym_7296 (aux_le_lem_7051 h_step_12071) pS)
  have h_step_32825 : AuxStruct196 ≤ G^[4] s := h_step_10881.trans (aux_le_lem_2720 hG h_step_20404)
  have h_step_28170 : G h_step_857 ≤ G^[4] s := aux_le_lem_2720 hG h_step_33395
  have h_step_1035 : aux_sym_6198 ≤ G^[4] s := h_step_32916.trans (mono (by norm_num))
  have h_step_54209 : k ≤ G^[4] s := aux_sym_6142.trans (mono (by norm_num))
  have h_step_6837 : s ≤ G^[4] s := hs0.trans (mono (by norm_num))
  have h_step_15912 : h_step_16219 ≤ G^[4] s := h_step_34663.trans (hs0.trans (mono (by norm_num)))
  have aux_sym_6115 : 2 ≤ a + G^[4] s + 2 := by omega
  have r1 : 1 ≤ (a + G^[4] s + 2) ^ 0 := by simp
  have r2 : 2 ≤ (a + G^[4] s + 2) ^ 1 := by rw [pow_one]; omega
  have aux_sym_3555 := aux_le_lem_4541 (G := G) (s := s) (i := 4) hd
  have aux_sym_9080 := aux_le_lem_7051 (a := a) h_step_1035
  have h_step_29160 : km ≤ G^[5] s := by
    rw [aux_sym_9143]
    have t1 := aux_le_lem_7807 aux_sym_6115 (aux_le_lem_7051 h_step_28170) (aux_le_lem_7051 h_step_32825)
    have t2 := aux_le_lem_7807 aux_sym_6115 t1 (aux_le_lem_9801 (aux_le_lem_9801 (aux_le_lem_9801 r2 aux_sym_3555) aux_sym_9080) aux_sym_9080)
    have aux_sym_9222 := aux_le_lem_7807 aux_sym_6115 (aux_le_lem_7807 aux_sym_6115 t2 (aux_le_lem_9801 aux_sym_3555 aux_sym_9080)) (aux_le_lem_9801 r2 aux_sym_9080)
    exact aux_le_lem_9850 hG 4 (by norm_num) (aux_le_lem_7807 aux_sym_6115 (aux_le_lem_7807 aux_sym_6115 aux_sym_9222 (aux_le_lem_7051 h_step_54209)) r1)
  have x1 := aux_le_lem_7807 aux_sym_6115 (aux_le_lem_9801 (aux_le_lem_9801 r2 aux_sym_3555) (aux_le_lem_7051 h_step_15912)) r1
  have aux_sym_9368 := aux_le_lem_7807 aux_sym_6115 (aux_le_lem_9801 (aux_le_lem_9801 r2 (aux_le_lem_7807 aux_sym_6115 aux_sym_3555 r1)) (aux_le_lem_7051 h_step_32825)) r1
  have h_step_50073 : (2 * d * h_step_16219 + 1) * ((2 * (d + 1) * AuxStruct196 + 1) * s) ≤ G^[5] s :=
    aux_le_lem_9850 hG 4 (by norm_num) (aux_le_lem_9801 x1 (aux_le_lem_9801 aux_sym_9368 (aux_le_lem_7051 h_step_6837)))
  have h_step_36787 : G aux_sym_3946 ≤ G^[5] s := h_step_12071.trans (mono (by norm_num))
  have h_step_36540 : aux_sym_6198 ≤ G^[5] s := h_step_32916.trans (mono (by norm_num))
  have aux_sym_6350 : 2 ≤ a + G^[5] s + 2 := by omega
  have aux_sym_10713 : 8 ≤ (a + G^[5] s + 2) ^ 3 := by
    have := Nat.pow_le_pow_left aux_sym_6350 3
    norm_num at this
    exact this
  have aux_sym_569 := aux_le_lem_7051 (a := a) h_step_36540
  have h_step_14929 : aux_sym_8244 ≤ G^[6] s := by
    rw [hg3]
    exact aux_le_lem_9850 hG 5 (by norm_num) (aux_le_lem_7807 aux_sym_6350 (aux_le_lem_7807 aux_sym_6350 (aux_le_lem_7807 aux_sym_6350 (aux_le_lem_7807 aux_sym_6350
      (aux_le_lem_7051 h_step_29160) (aux_le_lem_7051 h_step_36787)) (aux_le_lem_9801 aux_sym_10713 (aux_le_lem_9801 aux_sym_569 aux_sym_569))) (aux_le_lem_9801 aux_sym_10713 aux_sym_569)) aux_sym_10713)
  have h_step_50737 : G aux_sym_8244 ≤ G^[7] s := aux_le_lem_2720 hG h_step_14929
  have h_step_22240 : (2 * d * h_step_16219 + 1) * ((2 * (d + 1) * AuxStruct196 + 1) * s) ≤ G^[7] s :=
    h_step_50073.trans (mono (by norm_num))
  have h_step_21241 : G aux_sym_8244 + (2 * d * h_step_16219 + 1) * ((2 * (d + 1) * AuxStruct196 + 1) * s) ≤ G^[8] s :=
    aux_le_lem_9850 hG 7 (by norm_num) (aux_le_lem_7807 (by omega) (aux_le_lem_7051 h_step_50737) (aux_le_lem_7051 h_step_22240))
  exact (h_step_21241.trans (mono (by norm_num : 8 ≤ 9))).trans (hS.2 s)

theorem aux_le_lem_9196 {Q E X T : ℕ} (h : E + X ≤ T) : (Q + 2) ^ E * X ≤ (Q + 2) ^ T := by
  calc (Q + 2) ^ E * X ≤ (Q + 2) ^ E * (Q + 2) ^ X := by
        gcongr
        exact X.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) X)
    _ = (Q + 2) ^ (E + X) := (pow_add _ _ _).symm
    _ ≤ (Q + 2) ^ T := Nat.pow_le_pow_right (by omega) h

theorem aux_le_lem_5878 {P P' sz d h_step_16219 AuxStruct196 : ℕ} {δ h_step_31073 : ℝ} (hP : 1 ≤ P)
    (h_step_25411 : 1 ≤ sz) (h_step_32629 : 1 ≤ (sz : ℝ) * δ) (h_step_22679 : 1 ≤ (P : ℝ) * h_step_31073)
    (h_step_27561 : P * (2 * d * h_step_16219 + 1) * ((2 * (d + 1) * AuxStruct196 + 1) * sz) ≤ P') :
    ∃ aux_sym_9724 : ℝ, 1 ≤ P' * aux_sym_9724 ∧ 0 < aux_sym_9724 ∧ aux_sym_9724 ≤ 1 ∧ aux_sym_9724 ≤ h_step_31073 ∧ 2 * d * h_step_16219 * aux_sym_9724 ≤ h_step_31073 ∧
      ((d : ℝ) + 1) * AuxStruct196 * aux_sym_9724 ≤ δ / 2 := by
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = P * (2 * d * h_step_16219 + 1) * ((2 * (d + 1) * AuxStruct196 + 1) * sz) := ⟨_, rfl⟩
  have h_step_35682 : 0 < B := by
    rw [hB]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos (by omega) (by omega))
  have h_step_49886 : (0 : ℝ) < B := by exact_mod_cast h_step_35682
  have h_step_54538 : (B : ℝ) = P * (2 * d * h_step_16219 + 1) * ((2 * (d + 1) * AuxStruct196 + 1) * sz) := by
    rw [hB]; push_cast; ring
  have h_step_33031 : 0 < h_step_31073 := pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg P)
  have h_step_32363 : (1 : ℝ) ≤ sz := by exact_mod_cast h_step_25411
  have aux_sym_4939 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hδ : 0 < δ := pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg sz)
  have hX1 : (1 : ℝ) ≤ (2 * (d + 1) * AuxStruct196 + 1) * sz :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (by positivity)) h_step_32363
  have h_step_40752 : (1 : ℝ) ≤ P * (2 * d * h_step_16219 + 1) :=
    one_le_mul_of_one_le_of_one_le aux_sym_4939 (le_add_of_nonneg_left (by positivity))
  have hm : 1 / (B : ℝ) ≤ h_step_31073 / (2 * d * h_step_16219 + 1) := by
    rw [div_le_div_iff₀ h_step_49886 (by positivity), one_mul, h_step_54538]
    have h1 : (1 : ℝ) * (2 * d * h_step_16219 + 1) * 1 ≤
        (P * h_step_31073) * (2 * d * h_step_16219 + 1) * ((2 * (d + 1) * AuxStruct196 + 1) * sz) := by
      gcongr
    linarith
  refine ⟨1 / B, ?_, by positivity, ?_,
    hm.trans (div_le_self h_step_33031.le (le_add_of_nonneg_left (by positivity))), ?_, ?_⟩
  · rw [mul_one_div, le_div_iff₀ h_step_49886, one_mul]
    exact_mod_cast hB ▸ h_step_27561
  · rw [div_le_one h_step_49886]; exact_mod_cast h_step_35682
  · have := (le_div_iff₀ (by positivity)).mp hm
    have h0 : 0 ≤ 1 / (B : ℝ) := by positivity
    linear_combination this + h0
  · have hm : 1 / (B : ℝ) ≤ δ / (2 * (d + 1) * AuxStruct196 + 1) := by
      rw [div_le_div_iff₀ h_step_49886 (by positivity), one_mul, h_step_54538]
      have h1 : (1 : ℝ) * (2 * (d + 1) * AuxStruct196 + 1) * 1 ≤
          (P * (2 * d * h_step_16219 + 1)) * (2 * (d + 1) * AuxStruct196 + 1) * (sz * δ) := by
        gcongr
      linarith
    have := (le_div_iff₀ (by positivity)).mp hm
    have h0 : 0 ≤ 1 / (B : ℝ) := by positivity
    linear_combination this / 2 + h0 / 2
end aux_sym_4781.aux_sym_9190.AuxNs896
