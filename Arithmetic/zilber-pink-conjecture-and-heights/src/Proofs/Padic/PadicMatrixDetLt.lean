import Proofs.Padic.PadicMatrixSubgroup5

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.E7
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_2639 aux_sym_6671.E aux_sym_6671.E.AuxNs2752 aux_sym_6671.Top.U Module aux_sym_6671.aux_sym_2902 IsUltrametricDist Filter Topology
open aux_sym_6671.E.AuxNs4262 hiding aux_eq_lem_10227 aux_eq_lem_2050
open scoped aux_sym_6671.E.AuxNs4262 Nat
open W (aux_sym_8415 aux_sym_816 auxDef_194)
open aux_sym_7836 (aux_sym_10647)
variable {l : ℕ} [Fact l.Prime] {n : ℕ} {g g' A : aux_sym_5046 n ℚ_[l]} {η : ℝ}
theorem aux_lem_12045 (e : η ≤ 1) (a : ‖g - 1‖ < η) (b : ‖g' - 1‖ < η) : ‖g * g' - 1‖ < η := by
  rw [show g * g' - 1 = g * (g' - 1) + (g - 1) by noncomm_ring]
  exact (norm_add_le_max _ _).trans_lt (max_lt ((aux_sym_1545 (aux_lem_8628 (a.trans_le e)).choose_spec.2.1 _).trans_lt b) a)
theorem aux_lem_28899 (e : η ≤ 1) (a : ‖g - 1‖ < η) : ∃ g', g * g' = 1 ∧ ‖g‖ ≤ 1 ∧ ‖g'‖ ≤ 1 ∧ ‖g' - 1‖ < η := by
  obtain ⟨g', i, b, c⟩ := aux_lem_8628 (a.trans_le e)
  refine ⟨g', i, b, c, ?_⟩
  rw [norm_sub_rev, show 1 - g' = (g - 1) * g' by rw [sub_mul, i, one_mul]]
  exact (aux_sym_10648 c _).trans_lt a
theorem eq_of_det_lem_60 {β : aux_sym_5046 n ℚ} (d : β.det ≠ 0) (i : aux_decl_38 ℚ_[l] β * g = 1) : aux_decl_38 ℚ_[l] β⁻¹ = g := by
  rw [← mul_one (aux_decl_38 _ β⁻¹), ← i, ← mul_assoc, ← map_mul, nonsing_inv_mul _ d.isUnit, map_one, one_mul]
theorem norm_le_lem_141 {R : ℝ} (h : ‖g‖ ≤ R) (k : ℕ) : ‖g ^ k‖ ≤ R ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact aux_decl_242
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul ih h (norm_nonneg _) ((norm_nonneg _).trans ih))
abbrev aux_sym_2678 (A : aux_sym_5046 n ℚ_[l]) (s : ℚ_[l]) : aux_sym_5046 n ℚ_[l] := IsNilpotent.exp (s • A)
theorem aux_lem_32162 (h : IsNilpotent A) (s t : ℚ_[l]) : aux_sym_2678 A s * aux_sym_2678 A t = aux_sym_2678 A (s + t) := by
  rw [aux_sym_2678, aux_sym_2678, aux_sym_2678, add_smul, IsNilpotent.exp_add_of_commute (((Commute.refl A).smul_left s).smul_right t) (h.smul s) (h.smul t)]
theorem aux_eq_lem_5043 : aux_sym_2678 A 0 = 1 := by rw [aux_sym_2678, zero_smul, IsNilpotent.exp_zero]
theorem aux_lem_10969 (h : IsNilpotent A) : (∀ s v, A *ᵥ v = 0 → aux_sym_2678 A s *ᵥ v = v) ∧ ∃ c : ℕ,
    (∀ s, ‖s‖ ≤ ‖(l : ℚ_[l])‖ ^ c → ‖aux_sym_2678 A s - 1‖ < 1) ∧ ∀ (B : ℕ) s, ‖s‖ ≤ l ^ B → ‖aux_sym_2678 A s‖ ≤ l ^ (c * (B + 1)) := by
  obtain ⟨N, z⟩ := h
  have e : ∀ s, aux_sym_2678 A s = ∑ i ∈ Finset.range (N + 1), s ^ i • (i ! : ℚ)⁻¹ • A ^ i := fun s => by
    rw [aux_sym_2678, IsNilpotent.exp_eq_sum (k := N + 1) (by rw [smul_pow, pow_succ A, z, zero_mul, smul_zero])]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_pow, smul_comm]
  have aux_sym_1771 : Continuous (aux_sym_2678 A) := by
    rw [show aux_sym_2678 A = _ from funext e]
    exact continuous_finset_sum _ fun i _ => (continuous_pow i).smul continuous_const
  obtain ⟨r, aux_sym_2837, b⟩ := Metric.continuousAt_iff.1 (aux_sym_1771.continuousAt (x := 0)) 1 one_pos
  obtain ⟨c, hc⟩ := eventually_atTop.1 (aux_decl_442 (l := l) 1 aux_sym_2837)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (∑ i ∈ Finset.range (N + 1), ‖(i ! : ℚ)⁻¹ • A ^ i‖) (PadicMatrixNs4.aux_decl_269 (l := l))
  have l1 := (PadicMatrixNs4.aux_decl_269 (l := l)).le
  refine ⟨fun s v q => ?_, c + k + N, fun s q => ?_, fun B s q => ?_⟩
  · rw [e, Finset.sum_range_succ', add_mulVec, sum_mulVec, Finset.sum_eq_zero fun i _ => by
      rw [pow_succ A, ← smul_mul_assoc, ← smul_mul_assoc, ← mulVec_mulVec, q, mulVec_zero]]
    simp
  · rw [← aux_eq_lem_5043 (A := A), ← dist_eq_norm]
    exact b ((dist_zero_right s).trans_lt (q.trans_lt ((mul_one _).symm.trans_lt (hc _ (by omega)))))
  · rw [e]
    refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i u => (norm_smul_le _ _).trans ((mul_le_mul
      ((norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) q i)) ((Finset.single_le_sum (f := fun i => ‖(i ! : ℚ)⁻¹ • A ^ i‖)
        (fun _ _ => norm_nonneg _) u).trans hk.le) (norm_nonneg _) (by positivity)).trans ?_)
    rw [← pow_mul, ← pow_add]
    have := Finset.mem_range.1 u
    exact pow_le_pow_right₀ l1 (by nlinarith [Nat.mul_le_mul_left B (Nat.le_of_lt_succ this)])
theorem aux_sym_7090 (B c : ℕ) {s : ℚ_[l]} (h : ‖s‖ ≤ l ^ B) : ∃ i ∈ Finset.range (l ^ (B + c)), ‖(i : ℚ_[l]) / l ^ B - s‖ ≤ ‖(l : ℚ_[l])‖ ^ c := by
  have p := pow_pos (aux_sym_6612 (l := l)) B
  let x : ℤ_[l] := ⟨l ^ B * s, by
    rw [norm_mul, norm_pow, Padic.norm_p, inv_pow]; exact inv_mul_le_one_of_le₀ h (by positivity)⟩
  refine ⟨x.appr (B + c), Finset.mem_range.2 (PadicInt.appr_lt x _), ?_⟩
  have := (PadicInt.norm_le_pow_iff_mem_span_pow _ _).2 (PadicInt.appr_spec (B + c) x)
  rw [aux_sym_7793, PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_natCast, pow_add, norm_sub_rev] at this
  rw [div_sub' (pow_ne_zero B aux_sym_7933), norm_div, norm_pow, div_le_iff₀' p]
  exact this
variable {D₀ D : AuxStruct54} {M : ℕ} {ε : aux_sym_5046 D.n ℚ_[l]}
theorem aux_lem_27019 {g} (h : g ∈ (aux_decl_215 l D M).topologicalClosure) {O : Set (aux_sym_5046 D.n ℚ_[l])} (o : O ∈ 𝓝 g) : ∃ α ∈ aux_sym_3254 D l M, aux_decl_38 ℚ_[l] α ∈ O :=
  let ⟨_, a, α, b, c⟩ := mem_closure_iff_nhds.1 h O o
  ⟨α, b, c ▸ a⟩
theorem aux_lem_4905 {g} (h : ∀ η > 0, ∃ α ∈ aux_sym_3254 D l M, aux_sym_7106 η (aux_sym_274 α) g) : g ∈ (aux_decl_215 l D M).topologicalClosure :=
  Metric.mem_closure_iff.2 fun η e => let ⟨α, m, d⟩ := h η e
    ⟨_, ⟨α, m, rfl⟩, by rw [dist_comm, dist_eq_norm]; exact (aux_sym_580 e).2 d⟩
theorem lt_of_coprime_lem_7 (aux_sym_2926 : aux_sym_2962.MatrixSubmoduleNs20.aux_sym_10117) (aux_sym_3555 : aux_sym_9078.auxDef_12687) (aux_sym_1247 : aux_sym_9078.AuxNs459) (aux_sym_6833 : AuxStruct65 D) (M0 : 0 < M) (c : M.Coprime l) {h : aux_sym_3583 D.n ℚ_[l]}
    (t : aux_decl_371 D.L h = ⊤) : ∃ lam ∈ (aux_decl_215 l D M).topologicalClosure, ∃ h_step_53604 e, 0 < e ∧ lam * h_step_53604 = 1 ∧
      ∀ i, ∀ v ∈ wt D.L h i, lam *ᵥ v = ((l : ℚ_[l]) ^ e) ^ i • v := by
  obtain ⟨η, e, H⟩ := PadicMatrixNs.aux_sym_10587 D l (D.aux_sym_5807 (3 * M)) (AuxNs4262.aux_sym_10111 (dvd_mul_right 3 M)) (submodule_eq_lem_59 aux_sym_2926 aux_sym_6833 (by positivity) (dvd_mul_right 3 M))
  have e' := lt_min e one_pos
  have n1 : ∀ g, Lie.AuxNs120 D.L g → ‖g - 1‖ < min η 1 → g ∈ (aux_decl_215 l D M).topologicalClosure := fun g a d => aux_lem_4905 fun η' p =>
    let ⟨γ, m, d'⟩ := H g a ((aux_sym_580 e).1 (d.trans_le (min_le_left _ _))) η' p
    ⟨_, aux_mem_lem_1615 PadicMatrixNs4.aux_sym_17 (AuxNs4262.aux_sym_10111 (dvd_mul_left M 3) m), d'⟩
  have aux_sym_6544 : ∀ g, Lie.AuxNs120 D.L g → aux_sym_7106 (min η 1) g 1 → ∃ g' ∈ (aux_decl_215 l D M).topologicalClosure, g * g' = 1 := fun g a d =>
    let ⟨g', i, _, _, d'⟩ := aux_lem_28899 (min_le_right _ _) ((aux_sym_580 e').2 d)
    ⟨g', n1 g' ⟨.of_mul_eq_one _ (mul_eq_one_comm.1 i), aux_sym_10576.aux_decl_130 a.2 i⟩ d', i⟩
  obtain ⟨a, sp, ha⟩ := aux_decl_305 (K := ℚ_[l]) D.mem h
  obtain ⟨s, as, hs⟩ := eq_of_i_sup_lem t (aux_sym_7933 (l := l))
  obtain ⟨s', -, hs'⟩ := eq_of_i_sup_lem t (inv_ne_zero (aux_sym_7933 (l := l)))
  have i : s * s' = 1 := eq_of_i_sup_lem_3 t fun k w m => by
    rw [← mulVec_mulVec, hs' k w m, mulVec_smul, hs k w m, smul_smul, ← _root_.mul_zpow, inv_mul_cancel₀ aux_sym_7933, _root_.one_zpow, one_smul,
      one_mulVec]
  obtain ⟨τ, m, j, v, w, aux_sym_3336, -, aux_sym_7835, aux_sym_7481, aux_sym_3308, aux_sym_1254, e1, -⟩ := aux_decl_585 aux_sym_3555 aux_sym_1247 D l M s a M0 c ⟨.of_mul_eq_one _ i, as⟩ sp (fun b hb =>
    ⟨by obtain ⟨k, hk⟩ := (ha b hb).1; rw [hs 0 b (mem_of_i_sup_lem_2 t k hk), zpow_zero, one_smul], (ha b hb).2⟩) _ e'
  obtain ⟨v', h_step_56152, aux_sym_1850⟩ := aux_sym_6544 v aux_sym_7835 aux_sym_3308
  obtain ⟨w', h_step_24176, aux_sym_5892⟩ := aux_sym_6544 w aux_sym_7481 aux_sym_1254
  have := mul_mem h_step_56152 (mul_mem (mul_mem (show aux_sym_274 τ ∈ (aux_decl_215 l D M).topologicalClosure from subset_closure ⟨τ, m, rfl⟩)
    (n1 v aux_sym_7835 ((aux_sym_580 e').2 aux_sym_3308))) h_step_24176)
  rw [e1, mul_assoc _ w, aux_sym_5892, mul_one, ← mul_assoc, mul_eq_one_comm.1 aux_sym_1850, one_mul] at this
  refine ⟨_, this, s' ^ j, j, aux_sym_3336, pow_mul_pow_eq_one j i, fun k w m => ?_⟩
  clear this e1 aux_sym_3336
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, ← mulVec_mulVec, hs k w m, mulVec_smul, ih, smul_smul, pow_succ', _root_.mul_zpow]
set_option maxHeartbeats 800000 in
theorem sig (aux_sym_6198 : E.auxDef_6171) (aux_sym_6833 : AuxStruct65 D) (o : PadicMatrixNs4.AuxNs149 D M ε) (M0 : 0 < M) (aux_sym_9946 : 3 ∣ M * l) {Z : aux_sym_3583 D.n ℚ_[l]} {lam h_step_53604}
    (cl : lam ∈ (aux_decl_215 l D M).topologicalClosure) (i : lam * h_step_53604 = 1) (f : ∀ v, ε *ᵥ v = 0 → lam *ᵥ v = v ∧ ad D.L _ Z *ᵥ v = 0)
    (nil : IsNilpotent (ad D.L _ Z)) : ∃ c : ℕ, ∀ B : ℕ, ∀ η > 0, η ≤ 1 → ∃ α₀ ∈ auxDef_9089 D M ε, ∃ A : Finset (aux_sym_5046 D.n ℚ),
      A.card ≤ l ^ (c * (B + 1)) ∧ (∀ β ∈ A, β ∈ aux_sym_3254 D l M ∧ aux_sym_10647 (l ^ (c * (B + 1))) β ∧ ∃ s κ, ‖s‖ ≤ l ^ B ∧ ‖κ - 1‖ < η ∧
        aux_decl_38 _ β = κ * (aux_sym_2678 (ad D.L _ Z) s * lam ^ (2 * D.n * B)) ∧ ∀ v, ε *ᵥ v = 0 → aux_decl_38 _ β *ᵥ v = κ *ᵥ v) ∧
      ∀ s : ℚ_[l], ∀ α ∈ aux_sym_3254 D l M, ‖s‖ ≤ l ^ B → aux_sym_7106 1 (aux_sym_274 α * aux_sym_2678 (ad D.L _ Z) s) 1 → ∃ γ ∈ D.aux_sym_5807 3, ∃ β ∈ A, α * α₀ = aux_sym_7836.aux_sym_3395 γ.1 * β := by
  classical
  obtain ⟨e1, c, e2, aux_sym_7858⟩ := aux_lem_10969 nil
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max ‖lam‖ ‖h_step_53604‖) (PadicMatrixNs4.aux_decl_269 (l := l))
  refine ⟨c + k * (2 * D.n) + 1, fun B η p p1 => ?_⟩
  have aux_sym_1143 : ∀ s, aux_sym_2678 (ad D.L _ Z) s * aux_sym_2678 (ad D.L _ Z) (-s) = 1 := fun s => by rw [aux_lem_32162 nil, add_neg_cancel, aux_eq_lem_5043]
  have ei' := fun s => mul_eq_one_comm.1 (aux_sym_1143 s)
  have h_step_29667 := pow_mem cl (2 * D.n * B)
  have h_step_10248 := pow_mul_pow_eq_one (2 * D.n * B) i
  have h_step_42080 := fun v u => aux_sym_8818 (f v u).1 (2 * D.n * B)
  have h_step_2139 := norm_le_lem_141 (max_lt_iff.1 hk).1.le (2 * D.n * B)
  have h_step_1036 := norm_le_lem_141 (max_lt_iff.1 hk).2.le (2 * D.n * B)
  generalize lam ^ (2 * D.n * B) = Λ at h_step_29667 h_step_10248 h_step_42080 h_step_2139
  generalize h_step_53604 ^ (2 * D.n * B) = Λ' at h_step_10248 h_step_1036
  have aux_sym_10014 : ∀ a g b : aux_sym_5046 D.n ℚ_[l], a * g * b = 1 → {x | ‖a * x * b - 1‖ < η} ∈ 𝓝 g := fun a g b e =>
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (show ‖a * g * b - 1‖ < η by rwa [e, sub_self, norm_zero])
  obtain ⟨α₀, a1, a2⟩ := aux_lem_27019 h_step_29667 ((biInter_finset_mem (Finset.range (l ^ (B + c)))).2 fun (j : ℕ) _ => aux_sym_10014 (aux_sym_2678 (ad D.L _ Z) (-(j / l ^ B))) Λ
    (Λ' * aux_sym_2678 (ad D.L _ Z) (j / l ^ B)) (by rw [mul_assoc, ← mul_assoc Λ, h_step_10248, one_mul, ei']))
  replace a2 := Set.mem_iInter₂.1 a2
  choose β aux_sym_8407 aux_sym_6691 using fun s => aux_lem_27019 (aux_lem_4905 (aux_sym_8511 (L := D.L) (-s) Z ▸ aux_sym_6198 D l M (-s • Z) aux_sym_6833 M0 o.aux_sym_1175 (aux_sym_8511 (L := D.L) (-s) Z ▸
    nil.smul _))) (aux_sym_10014 1 _ (aux_sym_2678 (ad D.L _ Z) s) (by rw [one_mul, ei']))
  simp only [Set.mem_setOf_eq, one_mul] at a2 aux_sym_6691
  have aux_sym_2926 : ∀ x y : aux_sym_5046 D.n ℚ_[l], ‖x‖ ≤ l ^ (c * (B + 1)) → ‖y‖ ≤ (l ^ k) ^ (2 * D.n * B) →
      ‖x‖ * ‖y‖ ≤ l ^ ((c + k * (2 * D.n) + 1) * (B + 1)) := fun x y u v => (mul_le_mul u v (norm_nonneg _) (by positivity)).trans (by
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ (PadicMatrixNs4.aux_decl_269 (l := l)).le (by nlinarith [Nat.zero_le (k * D.n)]))
  refine ⟨α₀, ?_, (Finset.range (l ^ (B + c))).image fun j : ℕ => β (j / l ^ B) * α₀, Finset.card_image_le.trans
    ((Finset.card_range _).trans_le (Nat.pow_le_pow_right PadicMatrixNs4.aux_sym_17 (by nlinarith [Nat.zero_le (k * D.n), Nat.zero_le (k * D.n * B)]))),
    fun _ u => ?_, fun s α u v w => ?_⟩
  · have := a2 0 (Finset.mem_range.2 (aux_sym_17 _))
    rw [Nat.cast_zero, zero_div, neg_zero, aux_eq_lem_5043, one_mul, mul_one] at this
    obtain ⟨κ', j, q, q', -⟩ := aux_lem_28899 p1 this
    have f1 : Λ * (1 - ε) = 1 - ε := ext_iff_mulVec.2 fun v => (mulVec_mulVec _ _ _).symm.trans (h_step_42080 _ (by
      rw [mulVec_mulVec, mul_sub, mul_one, o.pl.1.1, sub_self, zero_mulVec]))
    have e : aux_decl_38 _ α₀ * Λ' * (1 - ε) = (1 - ε) * aux_decl_38 _ α₀ := by
      rw [o.aux_sym_1126 a1, mul_assoc]
      exact congrArg _ ((congrArg _ f1).symm.trans (by rw [← mul_assoc, mul_eq_one_comm.1 h_step_10248, one_mul]))
    have e' : κ' * _ * aux_decl_38 ℚ_[l] α₀⁻¹ = κ' * _ * aux_decl_38 ℚ_[l] α₀⁻¹ := congrArg (κ' * · * aux_decl_38 ℚ_[l] α₀⁻¹) e
    rw [← mul_assoc κ', mul_eq_one_comm.1 j, one_mul, mul_assoc κ', mul_assoc (1 - ε), ← map_mul,
      mul_nonsing_inv _ a1.2.1.choose_spec.2.1.isUnit, map_one, mul_one] at e'
    exact (PadicMatrixNs4.norm_iff_lem_10 o.pl).2 ⟨a1, (congrArg norm e).ge.trans (norm_le_lem_73 q (PadicMatrixNs4.aux_sym_6887 o.pl)), (congrArg norm e').trans_le (norm_le_lem_73 q' (PadicMatrixNs4.aux_sym_6887 o.pl))⟩
  · obtain ⟨j, u', rfl⟩ := Finset.mem_image.1 u
    clear u
    have aux_sym_6682 : ‖(j : ℚ_[l]) / l ^ B‖ ≤ l ^ B := by
      rw [norm_div, norm_pow, Padic.norm_p, inv_pow, div_inv_eq_mul]
      exact mul_le_of_le_one_left (by positivity) (norm_natCast_le_one _ j)
    have aux_sym_2375 := aux_lem_12045 p1 (aux_sym_6691 (j / l ^ B)) (a2 j u')
    have m := PadicMatrixNs4.aux_lem_16902 (aux_sym_8407 (j / l ^ B)) a1
    generalize (j : ℚ_[l]) / l ^ B = s at aux_sym_6682 aux_sym_2375 m
    obtain ⟨κ', aux_sym_4775, q, q', -⟩ := aux_lem_28899 p1 aux_sym_2375
    have e : aux_decl_38 _ (β s * α₀) = aux_decl_38 _ (β s) * aux_sym_2678 (ad D.L ℚ_[l] Z) s * (aux_sym_2678 (ad D.L ℚ_[l] Z) (-s) * aux_decl_38 _ α₀ * (Λ' * aux_sym_2678 (ad D.L _ Z) s)) * (aux_sym_2678 (ad D.L ℚ_[l] Z) (-s) * Λ) := by
      simp only [map_mul, mul_assoc, ← mul_assoc (aux_sym_2678 (ad D.L ℚ_[l] Z) s), aux_sym_1143, one_mul, mul_eq_one_comm.1 h_step_10248, mul_one]
    refine ⟨m, (PadicMatrixNs4.aux_iff_lem_142 m).2 ⟨?_, ?_⟩, -s, _, (norm_neg s).trans_le aux_sym_6682, aux_sym_2375, e, fun v z => by
      rw [e, ← mulVec_mulVec, ← mulVec_mulVec v, h_step_42080 v z, e1 _ v (f v z).2]⟩
    · exact e ▸ (aux_sym_1545 q _).trans ((norm_mul_le _ _).trans (aux_sym_2926 _ _ (aux_sym_7858 B _ ((norm_neg s).trans_le aux_sym_6682)) h_step_2139))
    · rw [eq_of_det_lem_60 (g := Λ' * aux_sym_2678 (ad D.L _ Z) s * κ') m.2.1.choose_spec.2.1 (by
        rw [e, mul_assoc, mul_assoc _ Λ, mul_assoc Λ', ← mul_assoc Λ, h_step_10248, one_mul, ← mul_assoc (aux_sym_2678 (ad D.L ℚ_[l] Z) (-s)) _ κ', ei', one_mul, aux_sym_4775])]
      exact (aux_sym_10648 q' _).trans ((norm_mul_le _ _).trans ((mul_comm _ _).trans_le (aux_sym_2926 _ _ (aux_sym_7858 B _ aux_sym_6682) h_step_1036)))
  · obtain ⟨j, aux_sym_7167, aux_sym_4350⟩ := aux_sym_7090 B c v
    obtain ⟨κ', aux_sym_4775, -, -, q⟩ := aux_lem_28899 le_rfl ((aux_sym_6691 (j / l ^ B)).trans_le p1)
    have d := (aux_sym_8407 (j / l ^ B)).2.1.choose_spec.2.1
    have := aux_lem_12045 le_rfl (aux_lem_12045 le_rfl ((aux_sym_580 one_pos).2 w) (e2 _ aux_sym_4350)) q
    rw [mul_assoc (aux_sym_274 α), aux_lem_32162 nil, add_sub_cancel, mul_assoc, ← eq_of_det_lem_60 d ((mul_assoc _ _ _).symm.trans aux_sym_4775)] at this
    obtain ⟨γ, g1, g2⟩ := (PadicMatrixNs4.norm_iff_of_coprime_lem (a := 1) o.aux_sym_1175 (PadicMatrixNs4.aux_lem_16902 u (PadicMatrixNs4.aux_lem_7243 (aux_sym_8407 (j / l ^ B))))).1 ((aux_sym_10707 (by positivity)).2 fun a b => by
      rw [pow_one, ← _root_.zpow_neg_one (l : ℝ), Padic.norm_le_pow_iff_norm_lt_pow_add_one, neg_add_cancel, zpow_zero, map_mul]
      exact (aux_sym_580 one_pos).1 this a b)
    refine ⟨γ, AuxNs4262.aux_sym_10111 (by rwa [pow_one]) g1, _, Finset.mem_image_of_mem _ aux_sym_7167, ?_⟩
    rw [show aux_sym_7836.aux_sym_3395 γ.1 = _ from g2, mul_assoc, ← mul_assoc _ _ α₀, nonsing_inv_mul _ d.isUnit, one_mul]
end aux_sym_6671.E7
