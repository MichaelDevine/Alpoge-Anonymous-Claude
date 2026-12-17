import Proofs.Finset.NnrealFinsetSumEq11
import Proofs.Metric.DistLogNnrealLe11
import Proofs.Finset.ExpNnrealFinsetEq2

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4781.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : AuxNs3387 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem aux_le_lem_1347 (h : K.AuxNs6394) {ℓ N X₀ h_step_54820 : ℝ} (hN : 1 ≤ N)
    (h_step_25557 : ℓ ≤ K.auxDef_12364) (h_step_36059 : 0 ≤ X₀)
    (h_step_15696 : K.auxDef_12364 * X₀ ≤ (K.Q : ℝ) ^ 8 * K.auxDef_482 * K.J / 2) (h_step_33437 : 0 ≤ h_step_54820)
    (h_step_45848 : h_step_54820 ≤ N * (K.Q * K.auxDef_482)) :
    ℓ * (N * K.auxDef_10380 50 * X₀ + K.auxDef_10380 60 * (h_step_54820 + 2 * (N * K.auxDef_10380 50)) + 1) ≤
      N * ((K.auxDef_10380 9 - 2 * K.auxDef_10380 10) * K.auxDef_482 * K.J) := by
  have aux_sym_5952 := h.aux_lt_lem_956
  have aux_sym_6910 := h.aux_lt_lem_508
  have aux_sym_6804 : 0 ≤ N := zero_le_one.trans hN
  set P := N * (K.auxDef_482 * K.J) with hP
  have hP0 : 0 ≤ P := by positivity
  have h_step_22920 : (K.Q : ℝ) ^ 8 * K.auxDef_10380 50 = K.auxDef_10380 42 := h.aux_eq_lem_4604 rfl
  have h_step_43772 : (K.Q : ℝ) ^ 31 * K.auxDef_10380 73 = K.auxDef_10380 42 := h.aux_eq_lem_4604 rfl
  have eL : K.auxDef_12364 * K.auxDef_10380 60 = K.auxDef_10380 73 * K.J := K.aux_eq_lem_12789 60
  have h_step_28278 := (h.aux_lt_lem_1327 50).le
  have h_step_14821 := (h.aux_lt_lem_1327 60).le
  have b₁ : ℓ * (N * K.auxDef_10380 50 * X₀) ≤ K.auxDef_10380 42 * P / 2 := by
    have hX : ℓ * X₀ ≤ (K.Q : ℝ) ^ 8 * K.auxDef_482 * K.J / 2 :=
      (mul_le_mul_of_nonneg_right h_step_25557 h_step_36059).trans h_step_15696
    calc ℓ * (N * K.auxDef_10380 50 * X₀) = N * K.auxDef_10380 50 * (ℓ * X₀) := by ring
      _ ≤ N * K.auxDef_10380 50 * ((K.Q : ℝ) ^ 8 * K.auxDef_482 * K.J / 2) :=
        mul_le_mul_of_nonneg_left hX (mul_nonneg aux_sym_6804 h_step_28278)
      _ = K.auxDef_10380 42 * P / 2 := by rw [← h_step_22920]; ring
  have b₂ : ℓ * (K.auxDef_10380 60 * (h_step_54820 + 2 * (N * K.auxDef_10380 50))) ≤ K.auxDef_10380 42 * P := by
    have h_step_20089 : K.auxDef_10380 50 ≤ K.auxDef_482 := K.aux_eq_lem_5984 ▸ h.aux_le_lem_2386 (by norm_num)
    have h_step_21208 : (K.Q : ℝ) + 2 ≤ (K.Q : ℝ) ^ 31 := by
      have := h.aux_le_lem_5181 (i := 1) (j := 31) (by norm_num)
      linarith [h.aux_le_lem_5674, pow_one (K.Q : ℝ)]
    calc ℓ * (K.auxDef_10380 60 * (h_step_54820 + 2 * (N * K.auxDef_10380 50)))
        ≤ K.auxDef_12364 * (K.auxDef_10380 60 * (N * (K.Q * K.auxDef_482) + 2 * (N * K.auxDef_482))) :=
          mul_le_mul h_step_25557 (mul_le_mul_of_nonneg_left (by nlinarith) h_step_14821)
            (mul_nonneg h_step_14821 (add_nonneg h_step_33437 (mul_nonneg zero_le_two (mul_nonneg aux_sym_6804 h_step_28278))))
            h.aux_lt_lem_59.le
      _ = K.auxDef_10380 73 * ((K.Q : ℝ) + 2) * P := by
          linear_combination (K.Q + 2) * (N * K.auxDef_482) * eL
      _ ≤ K.auxDef_10380 73 * (K.Q : ℝ) ^ 31 * P :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_step_21208 (h.aux_lt_lem_1327 73).le) hP0
      _ = K.auxDef_10380 42 * P := by rw [← h_step_43772]; ring
  have b₃ : ℓ ≤ K.auxDef_10380 42 * P := by
    have h_step_3617 : K.auxDef_12364 ≤ K.J := div_le_self aux_sym_5952.le (h.aux_le_lem_4665 13)
    have h1 : 1 ≤ K.auxDef_10380 42 * N * K.auxDef_482 :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (h.aux_le_lem_8925 (by norm_num)) hN) h.aux_le_lem_4513
    calc ℓ ≤ K.J := h_step_25557.trans h_step_3617
      _ ≤ K.auxDef_10380 42 * N * K.auxDef_482 * K.J := le_mul_of_one_le_left aux_sym_5952.le h1
      _ = K.auxDef_10380 42 * P := by ring
  have hm : 2 * K.auxDef_10380 10 + 3 * K.auxDef_10380 42 ≤ K.auxDef_10380 9 := by
    have c₁ := h.aux_le_lem_731 (i := 9) (j := 10) (by norm_num)
    have c₂ := h.aux_le_lem_731 (i := 41) (j := 42) (by norm_num)
    have c₃ := h.aux_le_lem_2386 (i := 9) (j := 41) (by norm_num)
    linarith [h.aux_lt_lem_1327 10, h.aux_lt_lem_1327 42]
  have h_step_44034 := mul_le_mul_of_nonneg_right hm hP0
  have h_step_18237 := mul_nonneg (h.aux_lt_lem_1327 42).le hP0
  clear_value P
  subst hP
  linarith

omit [Fintype ι] [DecidableEq ι] in
private theorem aux_lem_1750 {σ : Type} [Finite σ] (Z : σ → auxDef_3536) (aux_sym_5944 : ∀ α, Loc (Z α))
    (f : (σ → ℤ) → ℤ) : Loc fun ω => f fun α => Z α ω :=
  have := Fintype.ofFinite σ
  (aux_sym_1256.Loc.aux_decl_151 aux_sym_5944).comp f

omit [Fintype ι] [DecidableEq ι] in
private theorem aux_eq_lem_3641 (z : ι → ℤ) (E : AuxStruct196 dep → auxDef_3536) (α : AuxStruct196 dep) (ω : aux_sym_1797) :
    G.aux_sym_53 dep z E α ω = G.aux_sym_53 dep z (fun α' => E α' ω) α := by
  rcases α with ⟨β, _ | _⟩ <;> rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem aux_lem_2735 (z : ι → ℤ) (E : AuxStruct196 dep → auxDef_3536) :
    G.aux_sym_53 dep z E = fun α ω => G.aux_sym_53 dep z (fun α' => E α' ω) α :=
  funext₂ (aux_eq_lem_3641 z E)

omit [Fintype ι] [DecidableEq ι] in
private theorem aux_eq_lem_4178 (g : aux_sym_4202) (z : ι → ℤ) (E : AuxStruct196 dep → auxDef_3536) :
    auxDef_14037 g (G.aux_sym_53 dep z E) = G.aux_sym_53 dep z (auxDef_14037 g E) := by
  funext α
  rcases α with ⟨β, _ | _⟩ <;> rfl

namespace AuxNs2605
variable {R : aux_sym_4113 K dep τ} {q : Nat.Primes} {m : ℕ}

theorem aux_lem_5586 (h : K.AuxNs6394) (hs : NnrealCardStruct K dep τ) (hg : AuxNs2605 R q m) :
    logNnrealDef_2 K q (R.aux_decl_422 q m) R.aux_sym_288 (auxDef_10393 K dep ∘ auxDef_11022 K dep τ) := by
  intro N s t y hN hst hy
  have aux_sym_5417 := Real.log_natCast_nonneg (q : ℕ)
  have hℓ : 0 ≤ (m : ℝ) * Real.log (q : ℕ) := mul_nonneg m.cast_nonneg aux_sym_5417
  have h_step_25557 : (m : ℝ) * Real.log (q : ℕ) ≤ K.auxDef_12364 := hg.hi.trans (by linarith [h.aux_sym_2227.1])
  obtain ⟨a, h_step_1665, h_step_35578, h_step_7885, h_step_48953⟩ :=
    nnreal_eq_zero_lem_14 h hs N s t (m * Real.log (q : ℕ)) hst hg.lo
  have hya : K.AuxNs6121 R.Z a y (N * K.auxDef_10380 50) 10 (K.Q ^ 10) :=
    hy.aux_lem_181 h (aux_injective_lem_316 hs) h_step_1665 h_step_35578
  have aux_sym_9871 := (K.of_card_lem_104 h (Z' := R.Z) 1 R.aux_sym_662 (fun x => (aux_le_lem_213 h x).2)
    (card_le_lem_233 h hs).1).2.1
  have hc : K.Q ^ 10 + 1 ≤ K.Q ^ 59 := by
    have := h.aux_le_lem_8804 (i := 10) (j := 59) (by norm_num)
    have := h.aux_le_lem_542 10
    omega
  have hip := (abs_le.1 (hya.dist_eq_zero_of_nnreal_lem_4 h aux_sym_9871 R.fld_1797 le_rfl (by norm_num) hc).2.1).1
  have h_step_19984 := ((A.pl q).dist_eq_zero_lem_4 y ((m : ℝ≥0) • R.y₀)).1
  rw [aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_10020.eq_of_nnreal_lem_359, NNReal.coe_natCast] at h_step_19984
  have h_step_1806 := aux_le_lem_1347 h (Nat.one_le_cast.2 hN) h_step_25557 (X₀ := AuxNs6801.nnrealDef_119 K.level
      (nnrealDef_115 K dep τ) 0)
    (Real.sqrt_nonneg _) (aux_le_lem_4388 h hs) (h_step_54820 := AuxNs6801.nnrealDef_119
        K.level a 0)
    (Real.sqrt_nonneg _) h_step_7885
  have := mul_le_mul_of_nonneg_left h_step_19984 aux_sym_5417
  have := mul_le_mul_of_nonneg_left (neg_le_sub_iff_le_add.1 hip) hℓ
  unfold aux_sym_4113.aux_decl_422
  linarith

theorem aux_lem_32892 (h : K.AuxNs6394) (hs : NnrealCardStruct K dep τ) (hg : AuxNs2605 R q m) :
    distLogDef_5 K q (fun l => m * auxDef_2913 K τ l) (R.aux_decl_422 q m) R.aux_sym_288 := by
  obtain ⟨-, -, -, -, h_step_23605, -, -, -, -, h_step_54579, hComp, -, -, -, -, -, -, -, -, -, -, -, -, h_step_34248,
    h_step_47995, -, -, -, -, -⟩ := aux_lem_26229
  rintro z ⟨y, hy, rfl⟩
  obtain ⟨aux_sym_8722, h_step_37022, h_step_30822⟩ := hg.aux_lem_3838 h hs
  have aux_sym_5944 : ∀ α, Loc (R.Z α) := R.aux_sym_662.1
  have hπ := h.aux_sym_10912.1
  have h_step_7988 : auxDef_2870 (fun β : aux_sym_788 dep => (.inr (β, false) : auxDef_689 K dep))
      fun β => .inr (β, true) :=
    ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩
  have h_step_15592 : ∀ β : aux_sym_788 dep, |((y (G.aux_sym_788.aux_sym_73 β) : ℤ) : ℝ)| *
      Real.exp (auxDef_10393 K dep (.inr (β, true)) + K.aux_sym_6269) ≤
        Real.exp (auxDef_10393 K dep (.inr (β, false))) := by
    intro β
    calc |((y (G.aux_sym_788.aux_sym_73 β) : ℤ) : ℝ)| * Real.exp (K.aux_sym_6269 + K.aux_sym_6269)
        ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) * Real.exp (K.aux_sym_6269 + K.aux_sym_6269) :=
          mul_le_mul_of_nonneg_right (hy _) (Real.exp_pos _).le
      _ = Real.exp (K.J / (K.Q : ℝ) ^ 12 + 2 * K.aux_sym_6269) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp K.fld_228 := Real.exp_le_exp.2 h.aux_sym_2227.2.2.2.1
  obtain ⟨aux_sym_3884, h_step_46954⟩ := h.exists_of_exp_card_lem (fun β => y (G.aux_sym_788.aux_sym_73 β)) h_step_7988
    hs.card_fld_6 R.aux_sym_662 h_step_15592
  change auxDef_8549 _ (aux_sym_10771 (auxDef_10358 K dep y) R.Z) _ at h_step_46954
  have h_step_1476 : auxDef_8549 (auxDef_14037 aux_sym_3884 (R.Z ∘ Sum.inl)) (R.Z ∘ Sum.inl) (K.π / 4) := by
    have := h_step_23605 _ _ _ h_step_46954 fun (x : auxDef_7075 K dep) v => v (.inl x)
    simp only [aux_sym_10771, aux_eq_lem_7422] at this
    exact this
  have h_step_2235 : dist (aux_sym_3884 • R.aux_decl_422 q m) (R.aux_decl_422 q m) ≤ m * (3 * K.auxDef_10380 60) :=
    hg.dist_le_lem_322 h hs aux_sym_3884 (h_step_1476.trans (by linarith))
  refine ⟨aux_sym_8722⁻¹ * aux_sym_3884 * aux_sym_8722, ?_, ?_⟩
  ·
    set Λ := R.aux_decl_422 q m
    have hdist : dist ((aux_sym_8722⁻¹ * aux_sym_3884 * aux_sym_8722) • Λ) Λ ≤ 2 * dist (aux_sym_8722 • Λ) Λ + dist (aux_sym_3884 • Λ) Λ := by
      calc dist ((aux_sym_8722⁻¹ * aux_sym_3884 * aux_sym_8722) • Λ) Λ = dist (aux_sym_3884 • aux_sym_8722 • Λ) (aux_sym_8722 • Λ) := by
            rw [mul_smul, mul_smul, ← _root_.dist_smul aux_sym_8722, smul_inv_smul]
        _ ≤ dist (aux_sym_3884 • aux_sym_8722 • Λ) (aux_sym_3884 • Λ) + dist (aux_sym_3884 • Λ) Λ + dist Λ (aux_sym_8722 • Λ) :=
            dist_triangle4 _ _ _ _
        _ = 2 * dist (aux_sym_8722 • Λ) Λ + dist (aux_sym_3884 • Λ) Λ := by
            rw [_root_.dist_smul, dist_comm Λ]; ring
    have h_step_23570 : (m : ℝ) * Real.log (q : ℕ) ≤ K.auxDef_12364 :=
      hg.hi.trans (by linarith [h.aux_sym_2227.1])
    have h_step_19138 : K.auxDef_12364 * ((K.Q : ℝ) ^ 2 * K.auxDef_482) = K.auxDef_10380 11 * K.J := by
      have h1 := K.aux_eq_lem_12789 0
      have h2 : (K.Q : ℝ) ^ 2 * K.auxDef_10380 13 = K.auxDef_10380 11 := h.aux_eq_lem_4604 rfl
      rw [K.aux_eq_lem_5984] at h1
      linear_combination (K.Q : ℝ) ^ 2 * h1 + K.J * h2
    have h_step_43772 := K.aux_eq_lem_12789 60
    have h_step_8553 : K.auxDef_10380 73 ≤ K.auxDef_10380 11 := h.aux_le_lem_2386 (by norm_num)
    have h_step_11541 : 100 * K.auxDef_10380 11 ≤ K.auxDef_10380 10 := h.aux_le_lem_731 (by norm_num)
    have hB : 0 ≤ 4 * ((K.Q : ℝ) ^ 2 * K.auxDef_482) + 3 * K.auxDef_10380 60 :=
      add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (h.aux_lt_lem_170 2).le h.aux_lt_lem_508.le))
        (mul_nonneg (by norm_num) (h.aux_lt_lem_1327 60).le)
    calc Real.log (q : ℕ) * dist ((aux_sym_8722⁻¹ * aux_sym_3884 * aux_sym_8722) • Λ) Λ
        ≤ Real.log (q : ℕ) * (2 * (m * (2 * (K.Q : ℝ) ^ 2 * K.auxDef_482)) +
            m * (3 * K.auxDef_10380 60)) :=
          mul_le_mul_of_nonneg_left (hdist.trans (by linarith)) (Real.log_natCast_nonneg _)
      _ = (m * Real.log (q : ℕ)) * (4 * ((K.Q : ℝ) ^ 2 * K.auxDef_482) + 3 * K.auxDef_10380 60) := by
          ring
      _ ≤ K.auxDef_12364 * (4 * ((K.Q : ℝ) ^ 2 * K.auxDef_482) + 3 * K.auxDef_10380 60) :=
          mul_le_mul_of_nonneg_right h_step_23570 hB
      _ = (4 * K.auxDef_10380 11 + 3 * K.auxDef_10380 73) * K.J := by
          linear_combination 4 * h_step_19138 + 3 * h_step_43772
      _ ≤ K.auxDef_10380 10 * K.J :=
          mul_le_mul_of_nonneg_right (by linarith [h.aux_lt_lem_1327 11]) h.aux_lt_lem_956.le
  ·
    set u : ℤ := ((q : ℕ) : ℤ) ^ m with hu
    have aux_sym_10280 : auxDef_8549 (auxDef_14037 aux_sym_8722 R.aux_sym_288)
        (fun α ω => aux_sym_1233 K dep τ u (fun α' => R.Z α' ω) (auxDef_11022 K dep τ α)) (K.π / 4) :=
      h_step_23605 _ _ _ h_step_37022 fun α v => v (auxDef_11022 K dep τ α)
    have h_step_1337 : ∀ α, Loc (auxDef_14037 aux_sym_8722 R.aux_sym_288 α) := fun α => (aux_sym_5944 _).aux_decl_574 aux_sym_8722
    have h_step_55310 : ∀ α, Loc ((fun α ω => aux_sym_1233 K dep τ u (fun α' => R.Z α' ω)
        (auxDef_11022 K dep τ α) : AuxStruct196 dep → auxDef_3536) α) :=
      fun α => aux_lem_1750 R.Z aux_sym_5944 fun v => aux_sym_1233 K dep τ u v (auxDef_11022 K dep τ α)
    have E2 := h_step_54579 _ _ _ aux_sym_3884 h_step_1337 h_step_55310 aux_sym_10280
    have aux_sym_6929 : auxDef_8549 (auxDef_14037 aux_sym_3884
        fun α ω => aux_sym_1233 K dep τ u (fun α' => R.Z α' ω) (auxDef_11022 K dep τ α))
        (fun α ω => aux_sym_1233 K dep τ u (auxDef_10358 K dep y fun α' => R.Z α' ω) (auxDef_11022 K dep τ α))
        (K.π / 4) :=
      h_step_23605 _ _ _ h_step_46954 fun α v => aux_sym_1233 K dep τ u v (auxDef_11022 K dep τ α)
    have aux_sym_3065 : (fun α (ω : aux_sym_1797) => aux_sym_1233 K dep τ u (auxDef_10358 K dep y fun α' => R.Z α' ω)
          (auxDef_11022 K dep τ α)) =
        G.aux_sym_53 dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * auxDef_2913 K τ l))
          (fun α ω => aux_sym_1233 K dep τ u (fun α' => R.Z α' ω) (auxDef_11022 K dep τ α)) := by
      funext α ω
      rw [aux_eq_lem_3641]
      simp only [pow_mul, ← hu]
      exact congrFun (aux_lem_5528 hs u y fun α' => R.Z α' ω) α
    rw [aux_sym_3065] at aux_sym_6929
    have E6 := h_step_23605 _ _ _ (h_step_34248 _ _ _ aux_sym_10280) fun α v =>
      G.aux_sym_53 dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * auxDef_2913 K τ l)) v α
    rw [← aux_lem_2735, ← aux_lem_2735] at E6
    have T := h_step_47995 _ _ _ _ _ (h_step_47995 _ _ _ _ _ E2 aux_sym_6929) E6
    have h_step_14732 : ∀ α, Loc (auxDef_14037 aux_sym_3884 (auxDef_14037 aux_sym_8722 R.aux_sym_288) α) :=
        fun α => ((aux_sym_5944 _).aux_decl_574 aux_sym_8722).aux_decl_574 aux_sym_3884
    have h_step_45424 : ∀ α, Loc (G.aux_sym_53 dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * auxDef_2913 K τ l))
        (auxDef_14037 aux_sym_8722 R.aux_sym_288) α) := by
      intro α
      rw [aux_lem_2735]
      exact aux_lem_1750 (auxDef_14037 aux_sym_8722 R.aux_sym_288) h_step_1337 fun v =>
        G.aux_sym_53 dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * auxDef_2913 K τ l)) v α
    have E7 := h_step_54579 _ _ _ aux_sym_8722⁻¹ h_step_14732 h_step_45424 T
    have hInv : auxDef_14037 aux_sym_8722⁻¹ (auxDef_14037 aux_sym_8722 R.aux_sym_288) = R.aux_sym_288 := by
      rw [← hComp, inv_mul_cancel]
      rfl
    have hH : auxDef_14037 (aux_sym_8722⁻¹ * aux_sym_3884 * aux_sym_8722) R.aux_sym_288 = auxDef_14037 aux_sym_8722⁻¹ (auxDef_14037 aux_sym_3884 (auxDef_14037 aux_sym_8722
        R.aux_sym_288)) := by
      rw [hComp, hComp]
    rw [aux_eq_lem_4178, hInv, ← hH] at E7
    exact E7.trans (by linarith)

end AuxNs2605

end aux_sym_4781.AuxStruct286
