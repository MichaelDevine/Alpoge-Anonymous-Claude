module

public import Proofs.Measure.MeasurePolyTendstoLe2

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
    aux_sym_7087 Λ (M := N) (fun s => φ.app Unit (x s)) f (𝔟.hom φ) ε :=
  ⟨(𝔟.aux_iff_lem_2053 φ hφ).2.1.2 h.1, fun s => by
    rw [aux_lem_11285 φ hφ]
    exact (aux_le_lem_4863 (L' := N.Sub Unit) (OrderHomClass.mono (φ.app Unit)) hφ _ _).trans (h.2 s)⟩

theorem aux_eq_lem_5593 (𝔟 : AuxNs4727 M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.hom φ).auxDef_6051 Λ f s (aux_sym_3844.aux_decl_926 φ hφ z) = 𝔟.auxDef_6051 Λ f s z := by
  rw [AuxNs4727.auxDef_6051, ← aux_sym_3844.aux_sym_10195, AuxNs4727.aux_eq_lem_3652 (by simp [det_eq_lem_43]), AuxNs4727.auxDef_6051]
end Hom

section h_step_42693
variable [DecidableEq K]

theorem matrix_eq_of_ring_hom_lem_4 (ψ : K →+* K) (γ : GL (Fin 2) K) (s : OnePoint K) :
    OnePoint.map ψ (γ • s) = Matrix.GeneralLinearGroup.map ψ γ • OnePoint.map ψ s := by
  cases s with
  | infty =>
    rw [OnePoint.map_infty, OnePoint.smul_infty_eq_ite, OnePoint.smul_infty_eq_ite]
    by_cases h : γ 1 0 = 0 <;> simp [h]
  | coe a =>
    have e : ∀ i, Matrix.GeneralLinearGroup.map ψ γ i 0 * ψ a + Matrix.GeneralLinearGroup.map ψ γ i 1 =
        ψ (γ i 0 * a + γ i 1) := fun i => by simp
    rw [OnePoint.map_some, OnePoint.smul_some_eq_ite, OnePoint.smul_some_eq_ite, e, e, ← map_div₀]
    by_cases h : γ 1 0 * a + γ 1 1 = 0 <;> simp only [h, map_eq_zero, ite_true, ite_false] <;> rfl

def aux_decl_96 (Λ : AuxNs1460 K) (f : ℕ) (γ : GL (Fin 2) K) : GL (Fin 2) K :=
  Matrix.GeneralLinearGroup.map ((Λ.φ.symm : K →+* K) ^ f) γ

theorem aux_eq_lem_10811 (f : ℕ) (γ : GL (Fin 2) K) (s : OnePoint K) :
    Λ.aux_sym_196 f (γ • s) = aux_decl_96 Λ f γ • Λ.aux_sym_196 f s := by
  simpa only [AuxNs1460.aux_sym_196, aux_decl_96, RingHom.coe_pow, RingHom.coe_coe] using matrix_eq_of_ring_hom_lem_4 ((Λ.φ.symm : K →+* K) ^ f) γ s

theorem aux_eq_lem_3342 (γ : GL (Fin 2) K) (𝔟 : AuxNs4727 M) (f : ℕ) (s : OnePoint K) :
    (𝔟.aux_sym_1354 (aux_decl_96 Λ f γ)).at Λ f s = 𝔟.at Λ f (γ • s) := by
  obtain ⟨c, hc, e⟩ := aux_sym_2531 (aux_decl_96 Λ f γ) (Λ.aux_sym_196 f s)
  rw [AuxNs4727.at, AuxNs4727.at, AuxNs4727.aux_eq_lem_2935, e, AuxNs4727.aux_eq_lem_6979 _ _ hc, aux_eq_lem_10811]

theorem aux_lem_15550 (γ : GL (Fin 2) K) {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : AuxNs4727 M} {ε : ℝ}
    (h : aux_sym_7087 Λ x f 𝔟 ε) : aux_sym_7087 Λ (fun s => x (γ • s)) f (𝔟.aux_sym_1354 (aux_decl_96 Λ f γ)) ε :=
  ⟨(𝔟.aux_iff_lem_93 _).2.1.2 h.1, fun s => (aux_eq_lem_3342 γ 𝔟 f s).symm ▸ h.2 (γ • s)⟩

omit [DecidableEq K] in
theorem aux_eq_lem_3192 {r : Fin 2 → K} {s : OnePoint K} (h : r 0 * (aux_sym_283 s).1 + r 1 * (aux_sym_283 s).2 = 0) :
    ∃ a : K, r = a • aux_sym_439 s 0 := by
  cases s with
  | infty => exact ⟨r 1, funext (Fin.forall_fin_two.2 ⟨by simpa [aux_sym_283, aux_sym_439] using h, by simp [aux_sym_439]⟩)⟩
  | coe a =>
    refine ⟨r 0, funext (Fin.forall_fin_two.2 ⟨by simp [aux_sym_439], ?_⟩)⟩
    simpa [aux_sym_283, aux_sym_439] using eq_neg_of_add_eq_zero_right h

theorem aux_eq_lem_10948 (γ : GL (Fin 2) K) (𝔟 : AuxNs4727 M) (s : OnePoint K) (z : M.F) :
    (𝔟.aux_sym_1354 γ).aux_sym_281 (aux_sym_439 s) z = 𝔟.aux_sym_281 (aux_sym_439 (γ • s)) z := by
  have det : ∀ v : OnePoint K, (aux_sym_439 v).det ≠ 0 := fun v => by simp [det_eq_lem_43]
  obtain ⟨c, -, e⟩ := aux_sym_2531 γ s
  obtain ⟨a, ha⟩ := aux_eq_lem_3192 (r := (aux_sym_439 (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)) 0) (s := s) <| by
    have h₀ := congrArg Prod.fst e
    have h₁ := congrArg Prod.snd e
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h₀ h₁
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination aux_sym_439 (γ • s) 0 0 * h₀ + aux_sym_439 (γ • s) 0 1 * h₁ +
      c * (aux_iff_lem_201 (γ • s) (γ • s)).2 rfl
  rw [← AuxNs4727.aux_eq_lem_5754 (det (γ • s)) 𝔟 γ,
    AuxNs4727.aux_lem_22116 (det s) _ (by rw [Matrix.det_mul]; exact mul_ne_zero (det _) γ.det_ne_zero) ha]

theorem aux_eq_lem_4871 (γ : GL (Fin 2) K) (𝔟 : AuxNs4727 M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.aux_sym_1354 (aux_decl_96 Λ f γ)).auxDef_6051 Λ f s z = 𝔟.auxDef_6051 Λ f (γ • s) z := by
  rw [AuxNs4727.auxDef_6051, AuxNs4727.auxDef_6051, aux_eq_lem_10948, aux_eq_lem_10811]
end h_step_42693

theorem aux_eq_lem_8873 (𝔟 : AuxNs4727 M) (f : ℕ) (s : OnePoint K) : (𝔟.pull Λ).at Λ f s = 𝔟.at Λ f (Λ.up 1 s) := by
  rw [AuxNs4727.at, AuxNs4727.at, AuxNs4727.aux_eq_lem_13029 _ _ _ (aux_ne_zero_lem_515 _), ← AuxNs1460.aux_eq_lem_15365, AuxNs1460.aux_eq_lem_13448]

theorem aux_eq_lem_1167 (𝔟 : AuxNs4727 M) (f : ℕ) (s : OnePoint K) : 𝔟.at Λ (f + 1) s = 𝔟.at Λ f (Λ.aux_sym_196 1 s) := by
  cases s <;> rfl

theorem aux_lem_20880 {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : AuxNs4727 M} {ε : ℝ} (h : aux_sym_7087 Λ x f 𝔟 ε) :
    aux_sym_7087 Λ (fun s => x (Λ.up 1 s)) f (𝔟.pull Λ) ε :=
  ⟨(𝔟.aux_lem_3952 Λ).2.1.2 h.1, fun s => (aux_eq_lem_8873 𝔟 f s).symm ▸ h.2 (Λ.up 1 s)⟩

theorem aux_lem_33401 {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : AuxNs4727 M} {ε : ℝ} (h : aux_sym_7087 Λ x f 𝔟 ε) :
    aux_sym_7087 Λ (fun s => x (Λ.aux_sym_196 1 s)) (f + 1) 𝔟 ε :=
  ⟨h.1, fun s => (aux_eq_lem_1167 𝔟 f s).symm ▸ h.2 (Λ.aux_sym_196 1 s)⟩

theorem aux_eq_lem_12390 (𝔟 : AuxNs4727 M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.pull Λ).auxDef_6051 Λ f s ((Λ.q : ℝ≥0) • z) = Λ.q * 𝔟.auxDef_6051 Λ f (Λ.up 1 s) z := by
  rw [AuxNs4727.auxDef_6051, AuxNs4727.auxDef_6051, ← mul_smul, mul_comm (Λ.Q f), mul_smul, AuxNs4727.aux_lem_31313, AuxNs1460.aux_eq_lem_13448, mul_div_assoc]

theorem aux_eq_lem_6788 (D : ℝ) (f : ℕ) : Λ.q * (D / Λ.Q (f + 1)) = D / Λ.Q f := by
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  simp only [AuxNs1460.Q, pow_succ]
  push_cast
  field_simp

theorem aux_le_lem_10382 {x : aux_sym_8690 Λ M} {y : aux_sym_8690 Λ N} {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ ε f 𝔟, aux_sym_7087 Λ x.1 f 𝔟 ε → ∃ g 𝔠, aux_sym_7087 Λ y.1 g 𝔠 ε ∧ a * (𝔠.aux_sym_92 / Λ.Q g) ≤ b * (𝔟.aux_sym_92 / Λ.Q f)) :
    a * y.aux_sym_92 ≤ b * x.aux_sym_92 := by
  simp only [aux_sym_8690.aux_sym_92, ENNReal.mul_iSup, ENNReal.mul_iInf_of_ne (Nat.cast_ne_zero.2 ha) (ENNReal.natCast_ne_top a),
    ENNReal.mul_iInf_of_ne (Nat.cast_ne_zero.2 hb) (ENNReal.natCast_ne_top b)]
  refine iSup₂_mono fun ε _ => le_iInf₂ fun f 𝔟 => le_iInf fun aux_sym_3679 => ?_
  obtain ⟨g, 𝔠, aux_sym_827, le⟩ := h ε f 𝔟 aux_sym_3679
  refine iInf₂_le_of_le g 𝔠 (iInf_le_of_le aux_sym_827 ?_)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul a.cast_nonneg,
    ← ENNReal.ofReal_mul b.cast_nonneg]
  exact ENNReal.ofReal_le_ofReal le

theorem aux_sym_4155 {x : aux_sym_8690 Λ M} {y : aux_sym_8690 Λ N}
    (h : ∀ ε f 𝔟, aux_sym_7087 Λ x.1 f 𝔟 ε → ∃ 𝔠, aux_sym_7087 Λ y.1 f 𝔠 ε ∧ 𝔠.aux_sym_92 ≤ 𝔟.aux_sym_92) : y.aux_sym_92 ≤ x.aux_sym_92 := by
  simpa using aux_le_lem_10382 one_ne_zero one_ne_zero fun ε f 𝔟 hb => (h ε f 𝔟 hb).elim fun 𝔠 hc =>
    ⟨f, 𝔠, hc.1, by simpa using div_le_div_of_nonneg_right hc.2 (Λ.Q f).coe_nonneg⟩

variable [Infinite K]

theorem aux_le_lem_9719 {c c' : aux_sym_8690 Λ M → ℝ} {A A' : ℝ} (hA : 0 ≤ A) (hA' : 0 ≤ A')
    (hc : ∀ x y, c x - c y ≤ A * √(aux_decl_247 x y)) (hc' : ∀ x y, c' x - c' y ≤ A' * √(aux_decl_247 x y))
    (h : ∀ f 𝔟 h, c (aux_sym_8690.gen Λ f 𝔟 h) ≤ c' (aux_sym_8690.gen Λ f 𝔟 h)) (x : aux_sym_8690 Λ M) : c x ≤ c' x := by
  have lim : Tendsto (fun ε : ℝ => c' x + (A + A') * √ε) (𝓝[>] 0) (𝓝 (c' x)) :=
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim (eventually_nhdsWithin_of_forall fun ε hε => ?_)
  obtain ⟨f, 𝔟, hb⟩ := x.2 ε hε
  have aux_sym_3679 : √(aux_decl_247 x (aux_sym_8690.gen Λ f 𝔟 hb.1)) ≤ √ε := Real.sqrt_le_sqrt ((aux_sym_8690.aux_iff_lem_1894 ..).2 hb.2)
  have h₁ := (hc x _).trans (mul_le_mul_of_nonneg_left aux_sym_3679 hA)
  have h₂ := (hc' _ x).trans (mul_le_mul_of_nonneg_left (aux_eq_lem_10867 x _ ▸ aux_sym_3679) hA')
  linarith [h f 𝔟 hb.1]

theorem aux_eq_lem_364 {F : aux_sym_8690 Λ M → aux_sym_8690 Λ N} (hF : Monotone F) (aux_sym_6589 : ∀ x, val (F x) = val x) {k : ℝ} (hk : 0 ≤ k)
    {s s' : OnePoint K} {z : M.F} {z' : N.F}
    (h : ∀ f 𝔟 h, aux_sym_8690.aux_sym_281 s' z' (F (aux_sym_8690.gen Λ f 𝔟 h)) = k * 𝔟.auxDef_6051 Λ f s z) (x : aux_sym_8690 Λ M) :
    aux_sym_8690.aux_sym_281 s' z' (F x) = k * aux_sym_8690.aux_sym_281 s z x := by
  have left : ∀ x y, aux_sym_8690.aux_sym_281 s' z' (F x) - aux_sym_8690.aux_sym_281 s' z' (F y) ≤ aux_sym_2804 z' * √(aux_decl_247 x y) := fun x y =>
    (aux_sym_8690.aux_le_lem_2807 ..).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (aux_le_lem_4863 hF aux_sym_6589 x y)) (aux_sym_6881 _))
  have right : ∀ x y : aux_sym_8690 Λ M, k * aux_sym_8690.aux_sym_281 s z x - k * aux_sym_8690.aux_sym_281 s z y ≤ k * aux_sym_2804 z * √(aux_decl_247 x y) := fun x y => by
    rw [← mul_sub, mul_assoc]
    exact mul_le_mul_of_nonneg_left (aux_sym_8690.aux_le_lem_2807 ..) hk
  have hz := mul_nonneg hk (aux_sym_6881 z)
  exact le_antisymm (aux_le_lem_9719 (aux_sym_6881 _) hz left right (fun f 𝔟 hb => by rw [h, aux_sym_8690.aux_eq_lem_3269]) x)
    (aux_le_lem_9719 hz (aux_sym_6881 _) right left (fun f 𝔟 hb => by rw [h, aux_sym_8690.aux_eq_lem_3269]) x)

section AuxStruct334
variable (d : aux_sym_3844.AuxStruct334 M N)

omit [Infinite K] in
theorem aux_le_lem_3641 (A B : M.Sub Unit) : aux_decl_247 (d.aux_sym_8744 Unit A) (d.aux_sym_8744 Unit B) ≤ aux_decl_247 A B :=
  aux_le_lem_4863 (L' := N.Sub Unit) (d.aux_sym_8744 Unit).monotone (d.aux_sym_6370 Unit) A B

theorem tendsto_nhds_lem_283 {𝔟 : AuxNs4727 M} (h : 𝔟.AuxNs586) (f : ℕ) :
    Tendsto (fun s => aux_decl_247 ((𝔟.aux_sym_10573 d).at Λ f s) (d.aux_sym_8744 Unit (𝔟.at Λ f s))) cofinite (𝓝 0) :=
  (𝔟.tendsto_nhds_le_lem_25 d h).2.2.2.comp (Function.LeftInverse.injective (Λ.aux_eq_lem_7907 f)).tendsto_cofinite

theorem tendsto_nhds_exists_lem_3 (x : aux_sym_8690 Λ M) :
    ∃ c : aux_sym_8690 Λ N, Tendsto (fun s => aux_decl_247 (c.1 s) (d.aux_sym_8744 Unit (x.1 s))) cofinite (𝓝 0) :=
  aux_sym_8690.aux_lem_9777 fun ε hε => by
    obtain ⟨f, 𝔟, hb⟩ := x.2 _ (half_pos hε)
    refine ⟨aux_sym_8690.gen Λ f _ (𝔟.tendsto_nhds_le_lem_25 d hb.1).1, ?_⟩
    filter_upwards [(tendsto_nhds_lem_283 (Λ := Λ) d hb.1 f).eventually_lt_const (half_pos hε)] with s hs
    have h₁ := aux_le_lem_7107 ((𝔟.aux_sym_10573 d).at Λ f s) (d.aux_sym_8744 Unit (𝔟.at Λ f s)) (d.aux_sym_8744 Unit (x.1 s))
    have h₂ := aux_le_lem_3641 d (𝔟.at Λ f s) (x.1 s)
    exact h₁.trans (by linarith [hb.2 s, aux_eq_lem_10867 (x.1 s) (𝔟.at Λ f s)])
end AuxStruct334

section AuxNs4317
variable {x y : aux_sym_8690 Λ M} {g g' : OnePoint K → M.Sub Unit}

theorem le_of_tendsto_nhds_lem_17 (hx : Tendsto (fun s => aux_decl_247 (x.1 s) (g s)) cofinite (𝓝 0))
    (hy : Tendsto (fun s => aux_decl_247 (y.1 s) (g' s)) cofinite (𝓝 0)) (h : ∀ s, g s ≤ g' s) : x ≤ y := by
  refine aux_sym_8690.le_of_tendsto_nhds_lem_21 (squeeze_zero (fun _ => aux_le_lem_9282 _ _) (fun s => ?_) (by simpa using hx.add hy))
  linarith [aux_le_lem_7259 (x.1 s) (g s) (y.1 s), aux_le_lem_5168 (h s) (y.1 s), aux_eq_lem_3486 (x.1 s) (g s),
    aux_eq_lem_3486 (y.1 s) (g' s), aux_le_lem_9282 (g s) (x.1 s), aux_le_lem_9282 (y.1 s) (g' s)]

theorem aux_lem_26829 (hx : Tendsto (fun s => aux_decl_247 (x.1 s) (g s)) cofinite (𝓝 0))
    (hy : Tendsto (fun s => aux_decl_247 (y.1 s) (g s)) cofinite (𝓝 0)) : x = y :=
  (le_of_tendsto_nhds_lem_17 hx hy fun _ => le_rfl).antisymm (le_of_tendsto_nhds_lem_17 hy hx fun _ => le_rfl)

theorem eq_of_tendsto_nhds_lem_10 (hx : Tendsto (fun s => aux_decl_247 (x.1 s) (g s)) cofinite (𝓝 0)) {r : ℝ} (h : ∀ s, val (g s) = r) :
    val x = r :=
  sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto' hx fun s => by
    rw [← aux_sym_8690.aux_sym_4922 s x, ← h s]
    exact aux_le_lem_3476 _ _))
end AuxNs4317

end MatrixDetNs23
end aux_sym_10033
end aux_sym_4249
