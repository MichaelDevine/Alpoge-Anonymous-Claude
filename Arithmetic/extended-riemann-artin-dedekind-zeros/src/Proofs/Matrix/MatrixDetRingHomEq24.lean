module
public import Proofs.Measure.MeasurePolyTendstoLe5

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace aux_sym_10033
namespace MatrixDetNs23
open AuxStruct315
variable {K : Type} [Field K] {Λ : AuxNs1460 K} {M N : aux_sym_3844.{0} K}

section Hom
variable (φ : M.toAuxStruct26.Hom N.toAuxStruct26) (hφ : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := N) (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A)
include hφ

theorem aux_lem_11285 (𝔟 : AuxNs4727 M) (f : ℕ) (s : OnePoint K) : (𝔟.hom φ).at Λ f s = φ.app Unit (𝔟.at Λ f s) :=
  𝔟.aux_eq_lem_14799 φ hφ _

theorem aux_lem_25163 {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : AuxNs4727 M} {ε : ℝ} (h : aux_sym_7087 Λ x f 𝔟 ε) :
    aux_sym_7087 Λ (M := N) (fun s => φ.app Unit (x s)) f (𝔟.hom φ) ε := by
  refine ⟨(𝔟.aux_iff_lem_2053 φ hφ).2.1.2 h.1, fun s => ?_⟩
  rw [aux_lem_11285 φ hφ]
  exact (aux_le_lem_4863 (OrderHomClass.mono (φ.app Unit)) hφ _ _).trans (h.2 s)

theorem aux_eq_lem_5593 (𝔟 : AuxNs4727 M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.hom φ).auxDef_6051 Λ f s (aux_sym_3844.aux_decl_926 φ hφ z) = 𝔟.auxDef_6051 Λ f s z := by
  have e : Λ.Q f • aux_sym_3844.aux_decl_926 φ hφ z = aux_sym_3844.aux_decl_926 φ hφ (Λ.Q f • z) := (aux_sym_6440.eq_of_nnreal_lem_495 _ _ _ _ _).symm
  simp only [AuxNs4727.auxDef_6051, e]
  rw [AuxNs4727.aux_eq_lem_3652 (by rw [det_eq_lem_43]; exact one_ne_zero) 𝔟 φ hφ]
end Hom

section h_step_42693
variable [DecidableEq K]

theorem matrix_eq_of_ring_hom_lem_4 (ψ : K →+* K) (γ : GL (Fin 2) K) (s : OnePoint K) :
    OnePoint.map ψ (γ • s) = Matrix.GeneralLinearGroup.map ψ γ • OnePoint.map ψ s :=
  OnePoint.map_smul ψ γ s

def aux_decl_96 (Λ : AuxNs1460 K) (f : ℕ) (γ : GL (Fin 2) K) : GL (Fin 2) K :=
  Matrix.GeneralLinearGroup.map ((Λ.φ.symm : K →+* K) ^ f) γ

omit [DecidableEq K] in
private theorem ring_hom_eq_lem_49 (f : ℕ) (s : OnePoint K) :
    Λ.aux_sym_196 f s = OnePoint.map (((Λ.φ.symm : K →+* K) ^ f : K →+* K)) s := by
  rw [AuxNs1460.aux_sym_196, RingHom.coe_pow]; rfl

theorem aux_eq_lem_10811 (f : ℕ) (γ : GL (Fin 2) K) (s : OnePoint K) :
    Λ.aux_sym_196 f (γ • s) = aux_decl_96 Λ f γ • Λ.aux_sym_196 f s := by
  rw [ring_hom_eq_lem_49, ring_hom_eq_lem_49]
  exact OnePoint.map_smul _ γ s

theorem aux_eq_lem_3342 (γ : GL (Fin 2) K) (𝔟 : AuxNs4727 M) (f : ℕ) (s : OnePoint K) :
    (𝔟.aux_sym_1354 (aux_decl_96 Λ f γ)).at Λ f s = 𝔟.at Λ f (γ • s) := by
  obtain ⟨c, hc, e⟩ := aux_sym_2531 (aux_decl_96 Λ f γ) (Λ.aux_sym_196 f s)
  simp only [AuxNs4727.at]
  rw [AuxNs4727.aux_eq_lem_2935, e, AuxNs4727.aux_eq_lem_6979 _ _ hc, aux_eq_lem_10811]

theorem aux_lem_15550 (γ : GL (Fin 2) K) {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : AuxNs4727 M} {ε : ℝ}
    (h : aux_sym_7087 Λ x f 𝔟 ε) : aux_sym_7087 Λ (fun s => x (γ • s)) f (𝔟.aux_sym_1354 (aux_decl_96 Λ f γ)) ε :=
  ⟨(𝔟.aux_iff_lem_93 _).2.1.2 h.1, fun s => by rw [aux_eq_lem_3342]; exact h.2 _⟩

omit [DecidableEq K] in
theorem aux_eq_lem_3192 {r : Fin 2 → K} {s : OnePoint K} (h : r 0 * (aux_sym_283 s).1 + r 1 * (aux_sym_283 s).2 = 0) :
    ∃ a : K, r = a • aux_sym_439 s 0 := by
  induction s using OnePoint.rec
  · refine ⟨r 1, funext fun i => ?_⟩
    simp [aux_sym_283] at h
    fin_cases i <;> simp [aux_sym_439, h]
  · refine ⟨r 0, funext fun i => ?_⟩
    simp [aux_sym_283] at h
    fin_cases i <;> simp [aux_sym_439]
    linear_combination h

theorem aux_eq_lem_10948 (γ : GL (Fin 2) K) (𝔟 : AuxNs4727 M) (s : OnePoint K) (z : M.F) :
    (𝔟.aux_sym_1354 γ).aux_sym_281 (aux_sym_439 s) z = 𝔟.aux_sym_281 (aux_sym_439 (γ • s)) z := by
  obtain ⟨c, -, e⟩ := aux_sym_2531 γ s
  simp only [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e
  have z₀ := (aux_iff_lem_201 (γ • s) (γ • s)).2 rfl
  have hn : ∀ t : OnePoint K, (aux_sym_439 t).det ≠ 0 := fun t => by simp [det_eq_lem_43]
  obtain ⟨a, ha⟩ := aux_eq_lem_3192 (r := (aux_sym_439 (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)) 0) (s := s) (by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination aux_sym_439 (γ • s) 0 0 * e.1 + aux_sym_439 (γ • s) 0 1 * e.2 + c * z₀)
  have hd : (aux_sym_439 (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)).det ≠ 0 := by
    rw [Matrix.det_mul, det_eq_lem_43, one_mul]; exact γ.det_ne_zero
  rw [← AuxNs4727.aux_lem_22116 (hn s) _ hd ha, AuxNs4727.aux_eq_lem_5754 (hn _)]

theorem aux_eq_lem_4871 (γ : GL (Fin 2) K) (𝔟 : AuxNs4727 M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.aux_sym_1354 (aux_decl_96 Λ f γ)).auxDef_6051 Λ f s z = 𝔟.auxDef_6051 Λ f (γ • s) z := by
  simp only [AuxNs4727.auxDef_6051]
  rw [aux_eq_lem_10948, aux_eq_lem_10811]
end h_step_42693

theorem aux_eq_lem_8873 (𝔟 : AuxNs4727 M) (f : ℕ) (s : OnePoint K) : (𝔟.pull Λ).at Λ f s = 𝔟.at Λ f (Λ.up 1 s) := by
  simp only [AuxNs4727.at]
  rw [AuxNs4727.aux_eq_lem_13029 _ _ _ (aux_ne_zero_lem_515 _), ← AuxNs1460.aux_eq_lem_15365, AuxNs1460.aux_eq_lem_13448]

theorem aux_eq_lem_1167 (𝔟 : AuxNs4727 M) (f : ℕ) (s : OnePoint K) : 𝔟.at Λ (f + 1) s = 𝔟.at Λ f (Λ.aux_sym_196 1 s) := by
  rcases s with _ | a <;> rfl

theorem aux_lem_20880 {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : AuxNs4727 M} {ε : ℝ} (h : aux_sym_7087 Λ x f 𝔟 ε) :
    aux_sym_7087 Λ (fun s => x (Λ.up 1 s)) f (𝔟.pull Λ) ε :=
  ⟨(𝔟.aux_lem_3952 Λ).2.1.2 h.1, fun s => by rw [aux_eq_lem_8873]; exact h.2 _⟩

theorem aux_lem_33401 {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : AuxNs4727 M} {ε : ℝ} (h : aux_sym_7087 Λ x f 𝔟 ε) :
    aux_sym_7087 Λ (fun s => x (Λ.aux_sym_196 1 s)) (f + 1) 𝔟 ε :=
  ⟨h.1, fun s => by rw [aux_eq_lem_1167]; exact h.2 _⟩

theorem aux_eq_lem_12390 (𝔟 : AuxNs4727 M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.pull Λ).auxDef_6051 Λ f s ((Λ.q : ℝ≥0) • z) = Λ.q * 𝔟.auxDef_6051 Λ f (Λ.up 1 s) z := by
  simp only [AuxNs4727.auxDef_6051]
  rw [smul_comm (Λ.Q f) (Λ.q : ℝ≥0) z, AuxNs4727.aux_lem_31313, ← AuxNs1460.aux_eq_lem_13448, mul_div_assoc]

theorem aux_eq_lem_6788 (D : ℝ) (f : ℕ) : Λ.q * (D / Λ.Q (f + 1)) = D / Λ.Q f := by
  have hq : (0 : ℝ) < Λ.q := by exact_mod_cast Λ.q_pos
  simp only [AuxNs1460.Q, pow_succ, Nat.cast_mul, Nat.cast_pow, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast]
  field_simp

theorem aux_le_lem_10382 {x : aux_sym_8690 Λ M} {y : aux_sym_8690 Λ N} {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ ε f 𝔟, aux_sym_7087 Λ x.1 f 𝔟 ε → ∃ g 𝔠, aux_sym_7087 Λ y.1 g 𝔠 ε ∧ a * (𝔠.aux_sym_92 / Λ.Q g) ≤ b * (𝔟.aux_sym_92 / Λ.Q f)) :
    a * y.aux_sym_92 ≤ b * x.aux_sym_92 := by
  have hb' : (b : ℝ≥0∞) ≠ 0 := by exact_mod_cast hb
  unfold aux_sym_8690.aux_sym_92
  simp only [ENNReal.mul_iSup]
  refine iSup₂_le fun ε hε => le_iSup₂_of_le ε hε ?_
  simp only [ENNReal.mul_iInf_of_ne hb' (ENNReal.natCast_ne_top b)]
  refine le_iInf fun f => le_iInf fun 𝔟 => le_iInf fun hx => ?_
  obtain ⟨g, 𝔠, hy, hle⟩ := h ε f 𝔟 hx
  refine (mul_le_mul' le_rfl ((iInf₂_le g 𝔠).trans (iInf_le _ hy))).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast b, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hle

theorem aux_sym_4155 {x : aux_sym_8690 Λ M} {y : aux_sym_8690 Λ N}
    (h : ∀ ε f 𝔟, aux_sym_7087 Λ x.1 f 𝔟 ε → ∃ 𝔠, aux_sym_7087 Λ y.1 f 𝔠 ε ∧ 𝔠.aux_sym_92 ≤ 𝔟.aux_sym_92) : y.aux_sym_92 ≤ x.aux_sym_92 := by
  simpa using aux_le_lem_10382 (a := 1) (b := 1) one_ne_zero one_ne_zero fun ε f 𝔟 hx =>
    let ⟨𝔠, hy, hle⟩ := h ε f 𝔟 hx
    ⟨f, 𝔠, hy, by simpa using div_le_div_of_nonneg_right hle (Λ.Q f).2⟩

variable [Infinite K]

theorem aux_le_lem_9719 {c c' : aux_sym_8690 Λ M → ℝ} {A A' : ℝ} (hA : 0 ≤ A) (hA' : 0 ≤ A')
    (hc : ∀ x y, c x - c y ≤ A * √(aux_decl_247 x y)) (hc' : ∀ x y, c' x - c' y ≤ A' * √(aux_decl_247 x y))
    (h : ∀ f 𝔟 h, c (aux_sym_8690.gen Λ f 𝔟 h) ≤ c' (aux_sym_8690.gen Λ f 𝔟 h)) (x : aux_sym_8690 Λ M) : c x ≤ c' x := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hB : 0 < A + A' + 1 := by positivity
  obtain ⟨f, 𝔞, -, ha, -, hx, -⟩ := aux_sym_8690.aux_le_lem_6252 x x (pow_pos (div_pos hε hB) 2)
  have hr := (Real.sqrt_le_sqrt hx).trans_eq (Real.sqrt_sq (div_pos hε hB).le)
  have h₂ := hc' (aux_sym_8690.gen Λ f 𝔞 ha) x
  rw [aux_eq_lem_10867] at h₂
  have h₄ : (A + A') * (ε / (A + A' + 1)) ≤ ε := by
    rw [mul_div_assoc']; exact (div_le_iff₀ hB).2 (by nlinarith)
  nlinarith [hc x (aux_sym_8690.gen Λ f 𝔞 ha), h f 𝔞 ha, mul_le_mul_of_nonneg_left hr hA,
    mul_le_mul_of_nonneg_left hr hA']

theorem aux_eq_lem_364 {F : aux_sym_8690 Λ M → aux_sym_8690 Λ N} (hF : Monotone F) (aux_sym_6589 : ∀ x, val (F x) = val x) {k : ℝ} (hk : 0 ≤ k)
    {s s' : OnePoint K} {z : M.F} {z' : N.F}
    (h : ∀ f 𝔟 h, aux_sym_8690.aux_sym_281 s' z' (F (aux_sym_8690.gen Λ f 𝔟 h)) = k * 𝔟.auxDef_6051 Λ f s z) (x : aux_sym_8690 Λ M) :
    aux_sym_8690.aux_sym_281 s' z' (F x) = k * aux_sym_8690.aux_sym_281 s z x := by
  have l₁ : ∀ x y, aux_sym_8690.aux_sym_281 s' z' (F x) - aux_sym_8690.aux_sym_281 s' z' (F y) ≤ aux_sym_2804 z' * √(aux_decl_247 x y) := fun x y =>
    (aux_sym_8690.aux_le_lem_2807 s' z' _ _).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (aux_le_lem_4863 hF aux_sym_6589 x y)) (aux_sym_6881 _))
  have l₂ : ∀ x y : aux_sym_8690 Λ M, k * aux_sym_8690.aux_sym_281 s z x - k * aux_sym_8690.aux_sym_281 s z y ≤ k * aux_sym_2804 z * √(aux_decl_247 x y) := fun x y => by
    rw [← mul_sub, mul_assoc]; exact mul_le_mul_of_nonneg_left (aux_sym_8690.aux_le_lem_2807 s z x y) hk
  have e : ∀ f 𝔟 h, aux_sym_8690.aux_sym_281 s' z' (F (aux_sym_8690.gen Λ f 𝔟 h)) = k * aux_sym_8690.aux_sym_281 s z (aux_sym_8690.gen Λ f 𝔟 h) := fun f 𝔟 h' => by
    rw [h, aux_sym_8690.aux_eq_lem_3269]
  have n₁ := aux_sym_6881 z'
  have n₂ := mul_nonneg hk (aux_sym_6881 z)
  exact le_antisymm (aux_le_lem_9719 n₁ n₂ l₁ l₂ (fun f 𝔟 h' => (e f 𝔟 h').le) x)
    (aux_le_lem_9719 n₂ n₁ l₂ l₁ (fun f 𝔟 h' => (e f 𝔟 h').ge) x)

section AuxStruct334
variable (d : aux_sym_3844.AuxStruct334 M N)

omit [Infinite K] in
theorem aux_le_lem_3641 (A B : M.Sub Unit) : aux_decl_247 (d.aux_sym_8744 Unit A) (d.aux_sym_8744 Unit B) ≤ aux_decl_247 A B :=
  aux_le_lem_4863 (d.aux_sym_8744 Unit).monotone (d.aux_sym_6370 Unit) A B

omit [Infinite K] in
private theorem aux_injective_lem_236 (f : ℕ) : Function.Injective (Λ.aux_sym_196 f) :=
  Option.map_injective (Λ.φ.symm.injective.iterate f)

theorem tendsto_nhds_lem_283 {𝔟 : AuxNs4727 M} (h : 𝔟.AuxNs586) (f : ℕ) :
    Tendsto (fun s => aux_decl_247 ((𝔟.aux_sym_10573 d).at Λ f s) (d.aux_sym_8744 Unit (𝔟.at Λ f s))) cofinite (𝓝 0) :=
  (𝔟.tendsto_nhds_le_lem_25 d h).2.2.2.comp (aux_injective_lem_236 f).tendsto_cofinite

theorem tendsto_nhds_exists_lem_3 (x : aux_sym_8690 Λ M) :
    ∃ c : aux_sym_8690 Λ N, Tendsto (fun s => aux_decl_247 (c.1 s) (d.aux_sym_8744 Unit (x.1 s))) cofinite (𝓝 0) := by
  refine aux_sym_8690.aux_lem_9777 fun ε hε => ?_
  obtain ⟨f, 𝔟, hn⟩ := x.2 (ε / 2) (half_pos hε)
  refine ⟨aux_sym_8690.gen Λ f (𝔟.aux_sym_10573 d) (𝔟.tendsto_nhds_le_lem_25 d hn.1).1, ?_⟩
  filter_upwards [(tendsto_order.1 (tendsto_nhds_lem_283 (Λ := Λ) d hn.1 f)).2 _ (half_pos hε)] with s hs
  have h₁ := aux_le_lem_3641 d (𝔟.at Λ f s) (x.1 s)
  have h₂ := hn.2 s
  rw [aux_eq_lem_10867] at h₂
  calc aux_decl_247 ((𝔟.aux_sym_10573 d).at Λ f s) (d.aux_sym_8744 Unit (x.1 s)) ≤ _ := aux_le_lem_7107 _ (d.aux_sym_8744 Unit (𝔟.at Λ f s)) _
    _ ≤ ε := by linarith
end AuxStruct334

section AuxNs4317
variable {x y : aux_sym_8690 Λ M} {g g' : OnePoint K → M.Sub Unit}

theorem le_of_tendsto_nhds_lem_17 (hx : Tendsto (fun s => aux_decl_247 (x.1 s) (g s)) cofinite (𝓝 0))
    (hy : Tendsto (fun s => aux_decl_247 (y.1 s) (g' s)) cofinite (𝓝 0)) (h : ∀ s, g s ≤ g' s) : x ≤ y := by
  have t : Tendsto (fun s => aux_decl_247 (x.1 s) (g s) + aux_decl_247 (y.1 s) (g' s)) cofinite (𝓝 0) := by
    simpa using hx.add hy
  refine aux_sym_8690.le_of_tendsto_nhds_lem_21 (squeeze_zero (fun s => aux_le_lem_9282 _ _) (fun s => ?_) t)
  show _ ≤ aux_decl_247 (x.1 s) (g s) + aux_decl_247 (y.1 s) (g' s)
  linarith [aux_le_lem_7259 (x.1 s) (g s) (y.1 s), aux_le_lem_7259 (g s) (g' s) (y.1 s), aux_sym_7315 (h s),
    aux_eq_lem_3486 (x.1 s) (g s), aux_le_lem_9282 (g s) (x.1 s), aux_eq_lem_3486 (y.1 s) (g' s), aux_le_lem_9282 (y.1 s) (g' s)]

theorem aux_lem_26829 (hx : Tendsto (fun s => aux_decl_247 (x.1 s) (g s)) cofinite (𝓝 0))
    (hy : Tendsto (fun s => aux_decl_247 (y.1 s) (g s)) cofinite (𝓝 0)) : x = y :=
  le_antisymm (le_of_tendsto_nhds_lem_17 hx hy fun _ => le_rfl) (le_of_tendsto_nhds_lem_17 hy hx fun _ => le_rfl)

theorem eq_of_tendsto_nhds_lem_10 (hx : Tendsto (fun s => aux_decl_247 (x.1 s) (g s)) cofinite (𝓝 0)) {r : ℝ} (h : ∀ s, val (g s) = r) :
    val x = r := by
  have : |val x - r| ≤ 0 := ge_of_tendsto' hx fun s => by
    rw [← aux_sym_8690.aux_sym_4922 s x, ← h s]; exact aux_le_lem_3476 _ _
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm this (abs_nonneg _)))
end AuxNs4317

end MatrixDetNs23
end aux_sym_10033
end aux_sym_4249
