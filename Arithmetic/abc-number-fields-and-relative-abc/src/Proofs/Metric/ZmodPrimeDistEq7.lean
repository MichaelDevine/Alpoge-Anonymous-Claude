import Proofs.Topology.ZmodPrimeFilter15

section

open scoped NNReal
noncomputable section
namespace aux_sym_5167.E.AuxNs6720
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

namespace AuxNs6392

section Cone
variable {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X]

theorem aux_eq_lem_12972 (x y : X) : aux_sym_6129 x (x ⊞₂ y) = aux_sym_2804 x ^ 2 + aux_sym_6129 x y := by
  rw [aux_sym_6129, aux_eq_lem_15214, dist_eq_lem_127, aux_sym_6129]; ring

theorem dist_nnreal_eq_lem (x y : X) : dist (x ⊞₂ y) ((2 : ℝ≥0) • x) ^ 2 = dist x y ^ 2 := by
  rw [dist_lem, dist_lem x y, aux_eq_lem_15214, aux_eq_lem_14871, eq_of_nnreal_lem_359, aux_sym_876 (x ⊞₂ y) x,
      aux_eq_lem_12972]
  push_cast; ring
end Cone

section Span
variable {K : Type} [Field K] {W : AuxStruct53 K} [W.IsDense] {Γ Δ : Type}

theorem aux_eq_lem_48 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Indep Z Z') {a b : W.M.F} (ha : AuxNs3846 a)
    (hb : AuxNs3846 b)
    (hab : AuxNs3846 (a ⊞₂ b)) (fa : aux_sym_34 Z a) (fb : aux_sym_34 Z b) {x x' y y' : W.M.F}
    (hx : x ∈ {u | ∃ c d : ℝ≥0, u = c • a ⊞₂ d • b})
    (hx' : x' ∈ {u | ∃ c d : ℝ≥0, u = c • a ⊞₂ d • b})
    (hy : aux_sym_34 Z' y) (hy' : aux_sym_34 Z' y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧ aux_sym_6129 (x ⊞₂ y) (x' ⊞₂ y') =
        aux_sym_6129 x x' + aux_sym_6129 y y' := by
  obtain ⟨B, hB, hB'⟩ := h.aux_lem_17258
  have flat := nnreal_eq_lem_69 a b
  refine (dist_eq_lem_41 (B := B) ⟨flat.zero, flat.smul, flat.box⟩ ?_ hx hx' (hy.aux_sym_90 hB')
      (hy'.aux_sym_90 hB')).imp_right And.left
  rintro _ ⟨c, d, rfl⟩
  exact ⟨aux_lem_1820 ha hb hab (fun q hq =>
      ⟨ha.aux_sym_6021 (fa.aux_sym_6757 h.1) hq, hb.aux_sym_6021 (fb.aux_sym_6757 h.1) hq⟩) c d,
    (aux_sym_6925 B).1.box _ ((aux_sym_6925 B).1.smul c _ (fa.on hB)) _ ((aux_sym_6925 B).1.smul d _ (fb.on hB))⟩
end Span

section Tower
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {n j : ℕ} {η l : ℝ}

omit [Fact p.Prime] in
theorem of_zmod_lem_184 {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)} (h : AuxNs2909 (aux_sym_352 E₁ E₂)) :
    AuxNs2909 (aux_sym_352 (fun ω => -E₂ ω) (aux_decl_292 E₁ E₂ 0)) := by
  have := aux_sym_1069.aux_lem_17925 h
    { toFun := fun q => (-q.2, q.1), invFun := fun q => (q.2, -q.1),
      left_inv := fun q => by simp, right_inv := fun q => by simp }
  convert this using 1
  funext ω
  simp [aux_decl_292, aux_sym_352]

theorem aux_lem_27952 {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)} (h : AuxNs2909 (aux_sym_352 E₁ E₂)) :
    AuxNs2909 (aux_sym_352 E₂ (aux_decl_292 E₁ E₂ (-1))) ∧ AuxNs2909 (aux_sym_352 (aux_decl_292 E₁ E₂ 0) (aux_decl_292 E₁ E₂ (-1))) := by
  obtain ⟨h_step_51756, aux_sym_2424, ind⟩ := aux_sym_3104.1 (aux_sym_5838.aux_lem_31063 h (-1))
  obtain ⟨aux_sym_9707, indA⟩ := AuxNs6234.shift aux_sym_2424 ind.symm fun c => c
  have e : (fun ω => E₂ ω + aux_decl_292 E₁ E₂ (-1) ω) = aux_decl_292 E₁ E₂ 0 := funext fun ω => by simp [aux_decl_292]
  rw [e] at aux_sym_9707 indA
  exact ⟨aux_sym_3104.2 ⟨aux_sym_2424, h_step_51756, ind.symm⟩, aux_sym_3104.2 ⟨aux_sym_9707, h_step_51756, indA⟩⟩

variable (T : AuxStruct14 W n l η)

theorem of_zmod_lem_245 (hj : j < n) (hle : Le (T.G j) (T.G (j + 1)))
    (hU : AuxStruct273 fun E => T.G (j + 1) E ⊞₂ T.G j E)
    (h_step_27764 : Le (fun E => T.G (j + 1) E ⊞₂ T.G j E) fun E => T.G (j + 1) E ⊞₂ T.G j E)
    {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (σ : ℤ) :
    aux_sym_215 T j E₁ E₂ 0 ⊞₂ aux_sym_215 T j E₁ E₂ (-1) =
      aux_sym_2232 η l • ((T.G (j + 1) (aux_decl_292 E₁ E₂ σ) ⊞₂ T.G j (aux_decl_292 E₁ E₂ σ)) ⊞₂
              (T.G (j + 1) E₂ ⊞₂ T.G j E₂)) := by
  set U : (aux_sym_1797 → ZMod (p ^ n)) → W.M.F := fun E => T.G (j + 1) E ⊞₂ T.G j E
  set A := aux_decl_292 E₁ E₂ 0
  set B := aux_decl_292 E₁ E₂ (-1)
  obtain ⟨h_step_21099, hAB⟩ := aux_lem_27952 hE
  obtain ⟨u₁, aux_sym_2424, -⟩ := aux_sym_3104.1 hE
  obtain ⟨aux_sym_9707, h_step_51756, h_step_43612⟩ := aux_sym_3104.1 hAB
  have h₀ : T.G (j + 1) A ⊞₂ T.G j E₂ = T.G (j + 1) A ⊞₂ T.G j B := by
    have := hle _ _ (of_zmod_lem_184 hE)
    rw [T.fld_879 j hj.le E₂ aux_sym_2424] at this
    rw [aux_sym_7494, ← this, aux_sym_7494]
    congr 2
    funext ω
    simp [B, aux_decl_292]; ring
  have h₁ : T.G (j + 1) B ⊞₂ T.G j E₂ = T.G (j + 1) B ⊞₂ T.G j A := by
    have := hle _ _ h_step_21099
    rw [aux_sym_7494, ← this, aux_sym_7494]
    congr 2
    funext ω
    simp [A, aux_decl_292]
  have h₂ := (dist_eq_lem_155 h_step_43612 ((T.aux_sym_10068 (j + 1) hj).aux_sym_3123 A aux_sym_9707) ((T.aux_sym_10068 j hj.le).aux_sym_3123 A aux_sym_9707)
      (hU.aux_sym_3123 A aux_sym_9707)
    ((T.aux_sym_10068 (j + 1) hj).eqv.aux_sym_35 aux_sym_9707) ((T.aux_sym_10068 j hj.le).eqv.aux_sym_35 aux_sym_9707) ((T.aux_sym_10068 j hj.le).eqv.aux_sym_35 h_step_51756)
    ((T.aux_sym_10068 (j + 1) hj).eqv.aux_sym_35 h_step_51756)).2.2
  have h₃ : U A ⊞₂ U B = U E₂ ⊞₂ U B := by
    rw [← h_step_27764 _ _ h_step_21099]
    congr 2
    funext ω
    simp [A, aux_decl_292]
  have step : ∀ t : ℤ, U (aux_decl_292 E₁ E₂ (t + 1)) ⊞₂ U E₂ = U (aux_decl_292 E₁ E₂ t) ⊞₂ U E₂ := fun t => by
    rw [← h_step_27764 _ _ (aux_sym_5838.aux_lem_31063 hE t)]
    congr 2
    funext ω
    simp [aux_decl_292]; ring
  have shift : ∀ m : ℤ, U (aux_decl_292 E₁ E₂ (σ + m)) ⊞₂ U E₂ = U (aux_decl_292 E₁ E₂ σ) ⊞₂ U E₂ := fun m => by
    induction m using Int.induction_on with
    | zero => simp
    | succ m ih => rw [← add_assoc, step, ih]
    | pred m ih => rw [← ih, ← step, show σ + (-(m : ℤ) - 1) + 1 = σ + -(m : ℤ) by ring]
  have hσ := shift (-1 - σ)
  rw [add_sub_cancel] at hσ
  simp only [aux_sym_215, AuxNs284.aux_sym_5829, AuxNs284.aux_eq_lem_15336]
  rw [← aux_sym_7451, h₀, h₁, aux_sym_7494 (T.G (j + 1) B), h₂, aux_sym_7494 (T.G j B)]
  change aux_sym_2232 η l • (U A ⊞₂ U B) = aux_sym_2232 η l • (U (aux_decl_292 E₁ E₂ σ) ⊞₂ U E₂)
  rw [h₃, aux_sym_7494, hσ]
end Tower

end AuxNs6392

theorem aux_lem_31407 : AuxNs6392 := by
  unfold AuxNs6392 zmodPrimeDistDef_2
  intro cons p _ _ aux_sym_1473 n j η l S E₁ E₂ σ aux_sym_5649 h_step_40769 hj hE
  obtain ⟨hle, hU, h_step_27764⟩ := cons S aux_sym_5649 h_step_40769 hj
  obtain ⟨h_step_54936, aux_sym_2424, iL⟩ := aux_sym_3104.1 (aux_sym_5838.aux_lem_31063 hE σ)
  rw [AuxNs6392.of_zmod_lem_245 S.T hj hle hU h_step_27764 hE σ]
  simp only [aux_sym_215, AuxNs284.aux_sym_5829, AuxNs284.aux_eq_lem_15336]
  have hlo : 0 ≤ lo η l := by
    rw [lo]; nlinarith [aux_sym_5649.aux_sym_2271, aux_sym_5649.aux_sym_1247, aux_sym_5649.aux_sym_5940]
  have hw : 0 ≤ aux_sym_197 η := by linarith [aux_sym_5649.aux_sym_5122.1, aux_sym_5649.aux_sym_5940]
  have hN : ((aux_sym_2232 η l : ℝ≥0) : ℝ) = lo η l := Real.coe_toNNReal _ hlo
  have aux_sym_2268 := (S.T.fld_2418 (j + 1) hj _ h_step_54936).1
  have nb := (S.T.fld_2418 j hj.le _ h_step_54936).1
  have n₀ := (S.T.fld_2418 j hj.le _ aux_sym_2424).1
  have n₁ := (S.T.fld_2418 (j + 1) hj _ aux_sym_2424).1
  have h_step_32913 : dist (S.T.G j (aux_decl_292 E₁ E₂ σ)) (S.T.G (j + 1) (aux_decl_292 E₁ E₂ σ)) ^ 2 = aux_sym_197 η := by
    simpa [auxDef_3367] using (S.T.aux_sym_8891 j hj 0 ⟨le_rfl, zero_le_one⟩ _ h_step_54936).2.2
  have d₀ : dist (S.T.G j E₂) (S.T.G (j + 1) E₂) ^ 2 = aux_sym_197 η := by
    simpa [auxDef_3367] using (S.T.aux_sym_8891 j hj 0 ⟨le_rfl, zero_le_one⟩ _ aux_sym_2424).2.2
  have span := fun x x' y y' : S.W.M.F => AuxNs6392.aux_eq_lem_48 (x := x) (x' := x') (y := y)
      (y' := y') iL ((S.T.aux_sym_10068 (j + 1) hj).aux_sym_3123 _ h_step_54936) ((S.T.aux_sym_10068 j hj.le).aux_sym_3123 _ h_step_54936)
    (hU.aux_sym_3123 _ h_step_54936) ((S.T.aux_sym_10068 (j + 1) hj).eqv.aux_sym_35 h_step_54936) ((S.T.aux_sym_10068 j hj.le).eqv.aux_sym_35 h_step_54936)
  have f₀ := (S.T.aux_sym_10068 j hj.le).eqv.aux_sym_35 aux_sym_2424
  have fU := hU.eqv.aux_sym_35 aux_sym_2424
  have hq : aux_decl_890 η l j ^ 2 = lo η l ^ 2 * ((2 * j + 1) * aux_sym_197 η) := by
    rw [aux_decl_890, mul_pow, Real.sq_sqrt (by positivity)]
  constructor
  · rw [aux_sym_3973, (span _ _ _ _ ⟨1, 0, by simp⟩ ⟨1, 1, by simp⟩ f₀ fU).2, AuxNs6392.aux_eq_lem_12972,
      aux_sym_7494 (S.T.G (j + 1) E₂), AuxNs6392.aux_eq_lem_12972, aux_sym_6129, aux_sym_6129, hN, hq, aux_sym_2268, nb, n₀, n₁, dist_comm,
          h_step_32913, d₀]
    push_cast
    ring
  · rw [smul_smul (2 : ℝ≥0) (aux_sym_2232 η l), mul_comm (2 : ℝ≥0), ← smul_smul, aux_sym_10020.dist_eq_of_nnreal_lem, aux_sym_7451,
        mul_pow,
      (span _ _ _ _ ⟨1, 1, by simp⟩ ⟨2, 0, by simp⟩ fU ((aux_lem_5172 E₂).1.smul 2 _ f₀)).1,
          AuxNs6392.dist_nnreal_eq_lem,
      aux_sym_7494 (S.T.G (j + 1) E₂), AuxNs6392.dist_nnreal_eq_lem, hN, dist_comm, h_step_32913, d₀]
    ring
end aux_sym_5167.E.AuxNs6720

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6720
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020
open aux_sym_4249.aux_sym_1256.AuxNs284 (aux_sym_118)

namespace AuxNs4510

section Cone
variable {X : Type*} [MetricSpace X] [aux_sym_10020 X]

theorem dist_le_lem_234 (x y : X) : aux_sym_2804 x ≤ aux_sym_2804 y + dist x y := by
  unfold aux_sym_2804
  linarith [dist_triangle x y 0]

variable [AuxNs355 X]

theorem dist_le_lem_116 (h q V : X) (W : ℝ≥0) :
    dist h (W • q ⊞₂ V) ^ 2 ≤ dist h V ^ 2 - 2 * W * aux_sym_6129 h q + W ^ 2 * aux_sym_2804 q ^ 2 + 2 * W * aux_sym_6129
        q V := by
  have h₁ := aux_lem_27896 h (W • q) V
  rw [eq_of_nnreal_lem_359] at h₁
  have h₂ := aux_eq_lem_15214 (W • q) V
  rw [aux_eq_lem_14871, aux_sym_1725, mul_pow] at h₂
  rw [dist_lem, dist_lem, h₂]
  linarith

theorem aux_le_lem_3726 (x y : X) {ν : ℝ} (hν : 0 ≤ ν) (hx : aux_sym_2804 x = ν) (hy : aux_sym_2804 y = ν) : aux_sym_2804 (x ⊞₂ y) ≤
    2 * ν := by
  have h₁ := aux_eq_lem_15214 x y
  have h₂ := (le_abs_self _).trans (aux_le_lem_2748 x y)
  rw [hx, hy] at h₁ h₂
  nlinarith [aux_sym_6881 (x ⊞₂ y)]

end Cone

theorem aux_le_lem_10585 {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  nlinarith

theorem aux_decl_373 {t u L K : ℝ} (ht : 10 ^ 6 ≤ t) (htu : t * u = 1) (hK : t ^ 7 ≤ K)
    (hK' : K ≤ t ^ 7 + 1)
    (hL : t ^ 20 / 2 ≤ L) : 0 < u ∧ u ≤ 1 ∧ 1 ≤ K * u ^ 7 ∧ 10 ^ 6 ≤ K ∧ 44 * K ≤ L * u ^ 3 ∧
        44 * K ≤ L * u := by
  have aux_sym_799 : (1 : ℝ) ≤ t := by linarith
  have hu0 : 0 < u := by nlinarith
  have hu1 : u ≤ 1 := by nlinarith
  have h7 : t ≤ t ^ 7 := by simpa using pow_le_pow_right₀ aux_sym_799 (show 1 ≤ 7 by norm_num)
  have h_step_42554 : t ≤ t ^ 10 := by simpa using pow_le_pow_right₀ aux_sym_799 (show 1 ≤ 10 by norm_num)
  have hKu : 1 ≤ K * u ^ 7 := by
    have := mul_le_mul_of_nonneg_right hK (pow_nonneg hu0.le 7)
    rwa [← mul_pow, htu, one_pow] at this
  have aux_sym_7299 : 44 * K ≤ L * u ^ 3 := by
    have e : t ^ 20 * u ^ 3 = t ^ 7 * t ^ 10 := by
      rw [show t ^ 20 = t ^ 7 * t ^ 10 * t ^ 3 by ring, mul_assoc, ← mul_pow, htu, one_pow, mul_one]
    have := mul_le_mul_of_nonneg_right hL (pow_nonneg hu0.le 3)
    have h_step_16774 : 88 * t ^ 7 ≤ t ^ 7 * t ^ 10 / 2 := by nlinarith
    nlinarith
  have hu3 : u ^ 3 ≤ u := by nlinarith [pow_pos hu0 2]
  have h_step_14704 : 0 ≤ L := by nlinarith [pow_pos hu0 3]
  exact ⟨hu0, hu1, hKu, by linarith, aux_sym_7299, aux_sym_7299.trans (mul_le_mul_of_nonneg_left hu3 h_step_14704)⟩

theorem aux_le_lem_10604 {u L K ν D μ S h_step_9976 aux_sym_2157 aux_sym_10014 : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (hK : 10 ^ 6 ≤ K)
    (hM3 : 44 * K ≤ L * u ^ 3) (hM : 44 * K ≤ L * u) (h_step_17104 : L * u / 2 ≤ ν) (h_step_55549 : ν ≤ L)
    (hD0 : 0 ≤ D)
    (hD : D ≤ 2 * (L * u) ^ 2) (hμ : ν - 3 * u ≤ μ) (hS : (2 + K / 2) * ν - (K + 2) * (6 * u) ≤ S)
    (hγ : μ * (S - D / (ν - 1)) ≤ h_step_9976) (hq : h_step_9976 - aux_sym_2157 ≤ aux_sym_10014 * (3 * u)) (h_step_13461 : aux_sym_10014 ≤ (2 + K / 2) * ν) :
    (2 + K / 2) * ν ^ 2 - D - L ^ 2 * u ^ 4 ≤ aux_sym_2157 := by
  set M := L * u with h_step_20107
  set δ := D / (ν - 1) with hδ
  have h_step_38248 : 2 ≤ ν := by nlinarith
  have h_step_29123 : ν * δ = D + δ := by
    rw [hδ]
    field_simp [show ν - 1 ≠ 0 by linarith]
    ring
  have aux_sym_6035 : 0 ≤ δ := div_nonneg hD0 (by linarith)
  have h_step_32222 : δ ≤ 8 * M := by
    rw [hδ, div_le_iff₀ (by linarith)]
    nlinarith
  set k := 2 + K / 2 with hk
  set B := k * ν - (K + 2) * (6 * u) - δ with hB
  have hB0 : 0 ≤ B := by
    have h1 : K * M / 4 ≤ k * ν := by nlinarith
    have h2 : (K + 2) * (6 * u) ≤ 18 * K := by nlinarith
    nlinarith
  have h_step_23733 : B ≤ k * ν := by nlinarith
  have hμ0 : 0 ≤ μ := by nlinarith
  have e1 : μ * B ≤ h_step_9976 := le_trans (mul_le_mul_of_nonneg_left (by linarith) hμ0) hγ
  have e2 : (ν - 3 * u) * B ≤ μ * B := mul_le_mul_of_nonneg_right hμ hB0
  have aux_sym_7858 : 3 * u * B ≤ 3 * u * (k * ν) := mul_le_mul_of_nonneg_left h_step_23733 (by linarith)
  have aux_sym_755 : aux_sym_10014 * (3 * u) ≤ k * ν * (3 * u) := mul_le_mul_of_nonneg_right h_step_13461 (by linarith)
  have aux_sym_6595 : (K + 2) * (6 * u) * ν ≤ (K + 2) * (6 * u) * L :=
      mul_le_mul_of_nonneg_left h_step_55549 (by positivity)
  have aux_sym_8197 : 6 * u * k * ν ≤ 6 * u * k * L := mul_le_mul_of_nonneg_left h_step_55549 (by positivity)
  have h_step_33036 : 44 * K * M ≤ L * u ^ 3 * M := mul_le_mul_of_nonneg_right hM3 (by linarith)
  have aux_sym_8291 : L * u ^ 3 * M = L ^ 2 * u ^ 4 := by rw [h_step_20107]; ring
  have aux_sym_1340 : (K + 2) * (6 * u) * L + 8 * M + 6 * u * k * L ≤ 44 * K * M := by
    rw [hk, h_step_20107]
    nlinarith [mul_pos hu0 (show 0 < L by nlinarith)]
  have expand : (ν - 3 * u) * B = k * ν ^ 2 - (K + 2) * (6 * u) * ν - (D + δ) - 3 * u * B := by
    rw [← h_step_29123, hB]; ring
  nlinarith

theorem aux_lem_19674 {t u L K A B : ℝ} (ht : 0 < t) (hu : u = t⁻¹) (hKu : 1 ≤ K * u ^ 7) (hK : 0 ≤ K)
    (hL : 0 ≤ L) (hA : A ^ 2 ≤ 2 * (K / 2) * (2 * L ^ 2 * u ^ 4)) 
    (hB : B ^ 2 ≤ 2 * L ^ 2 * u ^ 2) :
    (2 + K / 2)⁻¹ * (A + B) ≤ 3 * L * (u ^ 5 / √t + u ^ 8) := by
  have hu0 : 0 < u := hu ▸ inv_pos.2 ht
  have hs : (u ^ 5 / √t) ^ 2 = u ^ 11 := by
    rw [div_pow, Real.sq_sqrt ht.le, div_eq_mul_inv, ← hu]; ring
  have hs0 : 0 ≤ u ^ 5 / √t := by positivity
  set W := K / 2 with hW
  have h_step_29740 : 1 / 2 ≤ W * u ^ 7 := by rw [hW]; linarith
  have h_step_30850 : 0 ≤ W := by positivity
  have hA' : A ≤ (2 + W) * (3 * L * (u ^ 5 / √t)) := by
    refine aux_le_lem_10585 (by positivity) (hA.trans ?_)
    rw [mul_pow, mul_pow, hs]
    have h1 : W ^ 2 ≤ (2 + W) ^ 2 := by nlinarith
    have h2 : 2 * W * (2 * L ^ 2 * u ^ 4) ≤ 9 * L ^ 2 * u ^ 4 * (W * (W * u ^ 7)) := by
      have := mul_le_mul_of_nonneg_left h_step_29740 (show 0 ≤ 9 * L ^ 2 * u ^ 4 * W by positivity)
      nlinarith [sq_nonneg L, pow_pos hu0 4]
    have h3 : 9 * L ^ 2 * u ^ 4 * (W * (W * u ^ 7)) = W ^ 2 * (3 * L) ^ 2 * u ^ 11 := by ring
    have h4 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (3 * L) ^ 2 * u ^ 11 by positivity)
    nlinarith
  have hB' : B ≤ (2 + W) * (3 * L * u ^ 8) := by
    refine aux_le_lem_10585 (by positivity) (hB.trans ?_)
    have h1 : 1 / 4 ≤ (W * u ^ 7) ^ 2 := by nlinarith
    have h2 : W ^ 2 ≤ (2 + W) ^ 2 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 9 * L ^ 2 * u ^ 2 by positivity)
    have h4 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 9 * L ^ 2 * u ^ 16 by positivity)
    nlinarith [sq_nonneg L, pow_pos hu0 2]
  rw [inv_mul_le_iff₀ (by positivity)]
  nlinarith

theorem aux_sym_226 {p n j : ℕ} {t η l : ℝ} (hR : AuxNs1240 p n t η l) (hj : j < n) :
    0 < t⁻¹ ∧ t⁻¹ ≤ 1 / 2 ∧ 1 ≤ (aux_sym_1709 t : ℝ) * t⁻¹ ^ 7 ∧ 10 ^ 6 ≤ (aux_sym_1709 t : ℝ) ∧
    44 * (aux_sym_1709 t : ℝ) ≤ lo η l * t⁻¹ ^ 3 ∧ 44 * (aux_sym_1709 t : ℝ) ≤ lo η l * t⁻¹ ∧ 0 ≤ lo η l ∧
    lo η l * t⁻¹ / 2 ≤ aux_decl_890 η l j ∧ aux_decl_890 η l j ≤ lo η l ∧ 0 ≤ auxDef_6913 η l ∧
    auxDef_6913 η l ≤ lo η l ^ 2 * aux_sym_197 η + lo η l ^ 2 * t⁻¹ ^ 4 ∧ auxDef_6913 η l ≤
        2 * (lo η l * t⁻¹) ^ 2 ∧
    aux_sym_197 η ≤ t⁻¹ ^ 2 ∧ aux_sym_1709 t + 2 ≤ p := by
  have aux_sym_3054 : AuxNs284.AuxNs6111 η l := AuxNs284.aux_sym_3054 hR.par.aux_sym_5940 hR.par.aux_sym_2271 (by linarith [hR.par.aux_sym_1247])
  have h_step_12154 : (0 : ℝ) < t := by linarith [hR.aux_sym_7269]
  have htu : t * t⁻¹ = 1 := mul_inv_cancel₀ h_step_12154.ne'
  have h_step_38289 : t ^ 7 ≤ (aux_sym_1709 t : ℝ) := Nat.le_ceil _
  have h_step_31807 : (aux_sym_1709 t : ℝ) ≤ t ^ 7 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h_step_2181 : t ^ 20 / 2 ≤ lo η l := le_trans (by linarith [hR.pow]) aux_sym_3054.aux_sym_4805
  obtain ⟨hu0, hu1, hKu, hK, hM3, hM⟩ := aux_decl_373 hR.aux_sym_7269 htu h_step_38289 h_step_31807 h_step_2181
  have hu2 : t⁻¹ ≤ 1 / 2 := by nlinarith [hR.aux_sym_7269]
  have hw0 : t⁻¹ ^ 2 / 2 ≤ aux_sym_197 η := by
    calc t⁻¹ ^ 2 / 2 = η / 2 := by rw [hR.width]
      _ ≤ aux_sym_197 η := aux_sym_3054.fld_1878
  have hw1 : aux_sym_197 η ≤ t⁻¹ ^ 2 := by
    calc aux_sym_197 η ≤ η := aux_sym_3054.aux_sym_5122
      _ = t⁻¹ ^ 2 := hR.width
  have h_step_14704 : 0 ≤ lo η l := by nlinarith [pow_pos hu0 3]
  have h_step_49638 : t⁻¹ / 2 ≤ √((2 * j + 1) * aux_sym_197 η) :=
      Real.le_sqrt_of_sq_le (by nlinarith [pow_pos hu0 2])
  have h_step_41430 : √((2 * j + 1) * aux_sym_197 η) ≤ 1 := by
    refine Real.sqrt_le_iff.2 ⟨zero_le_one, ?_⟩
    have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    have h_step_15035 : 2 * (j : ℝ) + 1 ≤ 2 * t := by linarith [hR.order]
    have := mul_le_mul h_step_15035 hw1 (by linarith) (by linarith)
    nlinarith
  have h_step_17104 : lo η l * t⁻¹ / 2 ≤ aux_decl_890 η l j := by
    have := mul_le_mul_of_nonneg_left h_step_49638 h_step_14704
    rw [aux_decl_890]
    linarith
  have h_step_55549 : aux_decl_890 η l j ≤ lo η l := by
    have := mul_le_mul_of_nonneg_left h_step_41430 h_step_14704
    rw [aux_decl_890]
    linarith
  have hD0 : 0 ≤ auxDef_6913 η l := by
    have : 0 ≤ aux_sym_231 η l - lo η l := by unfold aux_sym_231 lo; nlinarith [hR.par.aux_sym_5940, hR.par.aux_sym_1247]
    exact mul_nonneg h_step_14704 this
  have h_step_10580 : auxDef_6913 η l ≤ lo η l ^ 2 * aux_sym_197 η + lo η l ^ 2 * t⁻¹ ^ 4 := by
    have h₁ := mul_le_mul_of_nonneg_left aux_sym_3054.len h_step_14704
    have h₂ : η * aux_sym_197 η ≤ t⁻¹ ^ 4 := by
      have e : η * aux_sym_197 η = t⁻¹ ^ 2 * aux_sym_197 η := congrArg (· * aux_sym_197 η) hR.width
      rw [e]
      nlinarith [pow_pos hu0 2]
    have h₃ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg (lo η l))
    rw [auxDef_6913]
    nlinarith
  have hD : auxDef_6913 η l ≤ 2 * (lo η l * t⁻¹) ^ 2 := by
    have : lo η l ^ 2 * aux_sym_197 η ≤ lo η l ^ 2 * t⁻¹ ^ 2 := mul_le_mul_of_nonneg_left hw1 (sq_nonneg _)
    have : lo η l ^ 2 * t⁻¹ ^ 4 ≤ lo η l ^ 2 * t⁻¹ ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith [pow_pos hu0 2]) (sq_nonneg _)
    nlinarith
  have h_step_19372 : aux_sym_1709 t + 2 ≤ p := by
    have h_step_41701 : t ^ 7 ≤ t ^ 20 := pow_le_pow_right₀ (by linarith [hR.aux_sym_7269]) (by norm_num)
    have h3 : (3 : ℝ) ≤ t ^ 7 := by linarith
    have : (aux_sym_1709 t : ℝ) + 2 ≤ p := by linarith [hR.pow, hR.par.lp]
    exact_mod_cast this
  exact ⟨hu0, hu2, hKu, hK, hM3, hM, h_step_14704, h_step_17104, h_step_55549, hD0, h_step_10580, hD, hw1, h_step_19372⟩

end AuxNs4510

open AuxNs4510 in
theorem aux_lem_15141 : AuxNs4510 := by
  intro hT hH aux_sym_2643 h_step_4915 h_step_14264 p _ _ aux_sym_1473 n j t η l S E₁ E₂ σ hR hF hj hE
  obtain ⟨hu0, hu2, hKu, hK, hM3, hM, h_step_14704, h_step_17104, h_step_55549, hD0, h_step_10580, hD, hw1, h_step_19372⟩ := aux_sym_226 hR hj
  have h_step_12154 : (0 : ℝ) < t := by linarith [hR.aux_sym_7269]
  have hu1 : t⁻¹ ≤ 1 := by linarith
  set ν := aux_decl_890 η l j with hν
  have h_step_38248 : 2 ≤ ν := by nlinarith
  set q := aux_sym_215 S.T j E₁ E₂ with hq
  have aux_sym_425 := (h_step_4915 S hR hj hE).1
  obtain ⟨γ, μ, hγ⟩ := hT hR h_step_38248 aux_sym_425
  have h_step_27146 : 3 / t = 3 * t⁻¹ := div_eq_mul_inv _ _
  have hμ : ν - 3 * t⁻¹ ≤ μ := by
    have := dist_le_lem_234 (q σ) (γ σ)
    rw [(aux_sym_425 σ).1, (hγ σ).1, dist_comm] at this
    linarith [(hγ σ).2.1]
  set a : Fin (aux_sym_1709 t + 2) → S.W.M.F := fun v => aux_sym_182 v • q (aux_sym_118 _ v) with ha
  have h_step_47938 : ∀ v, (a v).aux_sym_181 = 0 := fun v => by
    simp only [ha]
    rw [aux_sym_6440.aux_sym_1080, (aux_sym_425 _).2.1, mul_zero]
  have h_step_12338 : ∀ v : Fin (aux_sym_1709 t + 2),
      (if (v : ℕ) < 2 then ν - 6 * t⁻¹ else ν / 2 - 6 * t⁻¹) ≤ μ - dist (a v) (γ (aux_sym_118 _ v)) := by
    intro v
    have h_step_35519 := hγ (aux_sym_118 _ v)
    have hqv := (aux_sym_425 (aux_sym_118 _ v)).1
    simp only [ha, aux_sym_182]
    split_ifs with aux_sym_6589
    · rw [one_smul, dist_comm]
      linarith [h_step_35519.2.1]
    · have hh := hH (γ (aux_sym_118 _ v)) (q (aux_sym_118 _ v)) (3 / t) ν (by rw [dist_comm]; exact h_step_35519.2.1)
          (by linarith)
        (by rw [h_step_35519.1]; linarith)
      rw [hqv, h_step_35519.1] at hh
      have : (3 / t) ^ 2 / ν ≤ 6 * t⁻¹ := by
        rw [div_le_iff₀ (by linarith), h_step_27146]
        nlinarith
      linarith
  have hsum : (2 + (aux_sym_1709 t : ℝ) / 2) * ν - ((aux_sym_1709 t : ℝ) + 2) * (6 * t⁻¹) ≤
      ∑ v, (μ - dist (a v) (γ (aux_sym_118 _ v))) := by
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun v _ => h_step_12338 v)
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  have two := aux_sym_2643 a (ν / 2) σ h_step_19372 fun v aux_sym_6589 => by
    simp only [ha, aux_sym_182, show ¬ (v : ℕ) < 2 by omega, ite_false]
    rw [aux_eq_lem_14871, (aux_sym_425 _).1]
    norm_num
    linarith
  have hV : a 0 ⊞₂ a 1 = q 0 ⊞₂ q (-1) := by simp [ha, aux_sym_182, aux_sym_118]
  rw [hV] at two
  set V := q 0 ⊞₂ q (-1) with h_step_49860
  obtain ⟨h_step_9001, h_step_31238⟩ := h_step_14264 S σ hR.par hF hj hE
  have h_step_49045 : aux_sym_2804 V ≤ 2 * ν := aux_le_lem_3726 _ _ (by linarith) (aux_sym_425 0).1 (aux_sym_425 (-1)).1
  obtain ⟨h, hh⟩ : ∃ h, h = aux_sym_5944 p (aux_sym_118 (aux_sym_1709 t + 2)) a σ := ⟨_, rfl⟩
  rw [← hh] at two
  rw [← hh]
  have h_step_13461 : aux_sym_2804 h ≤ (2 + (aux_sym_1709 t : ℝ) / 2) * ν := by
    have := dist_le_lem_234 h V
    linarith
  have hIq : aux_sym_6129 h (γ σ) - aux_sym_6129 h (q σ) ≤ aux_sym_2804 h * (3 * t⁻¹) :=
    (dist_le_lem_5 h (γ σ) (q σ)).trans (mul_le_mul_of_nonneg_left (h_step_27146 ▸ (hγ σ).2.1) (aux_sym_6881 h))
  have h_step_7366 := (hγ σ).2.2 a h_step_47938
  rw [← hh] at h_step_7366
  have hip := aux_le_lem_10604 hu0 hu1 hK hM3 hM h_step_17104 h_step_55549 hD0 hD hμ hsum h_step_7366 hIq h_step_13461
  obtain ⟨W, hW⟩ : ∃ W : ℝ≥0, W = (aux_sym_1709 t : ℝ≥0) / 2 := ⟨_, rfl⟩
  have hWr : (W : ℝ) = (aux_sym_1709 t : ℝ) / 2 := by rw [hW]; push_cast; ring
  have h_step_33947 : aux_sym_134 t = W + 2 := by rw [hW, aux_sym_134, add_comm]
  have hA := dist_le_lem_116 h (q σ) V W
  rw [(aux_sym_425 σ).1, h_step_9001, hWr] at hA
  have hA' : dist h (W • q σ ⊞₂ V) ^ 2 ≤ 2 * ((aux_sym_1709 t : ℝ) / 2) * (2 * lo η l ^ 2 * t⁻¹ ^ 4) := by
    have e1 := mul_le_mul_of_nonneg_left hip (show 0 ≤ (aux_sym_1709 t : ℝ) / 2 by positivity)
    have e2 : dist h V ^ 2 ≤ ((aux_sym_1709 t : ℝ) / 2 * ν) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg (by linarith) 2
    have aux_sym_7858 := mul_le_mul_of_nonneg_left h_step_10580 (show 0 ≤ (aux_sym_1709 t : ℝ) / 2 by positivity)
    linarith
  have hB : dist V ((2 : ℝ≥0) • q σ) ^ 2 ≤ 2 * lo η l ^ 2 * t⁻¹ ^ 2 := by
    rw [h_step_31238]
    linarith [mul_le_mul_of_nonneg_left hw1 (sq_nonneg (lo η l))]
  have aux_sym_4786 : (0 : ℝ) < aux_sym_134 t := by rw [h_step_33947]; push_cast; positivity
  have h_step_13241 : ((aux_sym_134 t : ℝ≥0) : ℝ) = 2 + (aux_sym_1709 t : ℝ) / 2 := by
    rw [h_step_33947]; push_cast; rw [hWr]; ring
  have hdist : dist h (aux_sym_134 t • q σ) ≤ dist h (W • q σ ⊞₂ V) + dist V ((2 : ℝ≥0) • q σ) := by
    rw [h_step_33947, ← aux_sym_2792]
    refine (dist_triangle _ (W • q σ ⊞₂ V) _).trans (add_le_add le_rfl ?_)
    simpa using dist_lem_19 (W • q σ) V (W • q σ) ((2 : ℝ≥0) • q σ)
  calc dist ((aux_sym_134 t)⁻¹ • h) (q σ) = ((aux_sym_134 t)⁻¹ : ℝ≥0) * dist h (aux_sym_134 t • q σ) := by
        conv_lhs => rw [← inv_smul_smul₀ (NNReal.coe_pos.1 aux_sym_4786).ne' (q σ)]
        rw [aux_sym_10020.dist_eq_of_nnreal_lem]
    _ ≤ ((aux_sym_134 t)⁻¹ : ℝ≥0) * (dist h (W • q σ ⊞₂ V) + dist V ((2 : ℝ≥0) • q σ)) :=
        mul_le_mul_of_nonneg_left hdist (by positivity)
    _ ≤ 3 * lo η l * (auxDef_5248 t + t⁻¹ ^ 8) := by
        rw [NNReal.coe_inv, h_step_13241, auxDef_5248]
        exact aux_lem_19674 h_step_12154 rfl hKu (by positivity) h_step_14704 hA' hB

end aux_sym_5167.E.AuxNs6720

end

end
