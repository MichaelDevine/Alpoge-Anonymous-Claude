module

public import Proofs.Convex.ConvexTendstoEventually3
public import Proofs.Topology.FilterFinsetSumEq3
public import Proofs.Topology.EventuallyFilterExpLe

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs2354
set_option linter.unusedSectionVars false
variable {B Z W V : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] {D : AuxNs6751 B} {ε γ₀ G : ℝ} {R : Set AuxNs119}
  (F : Flat) (hD : D.aux_sym_8606 ε γ₀) (hc : Convex ℝ R) (hR : ∀ b, D.aux_sym_31 b ⊆ R)

def aux_sym_4719 (y : V → R) : V ⊕ D.A ⊕ D.J ⊕ D.J → R :=
  Sum.elim y (Sum.elim (fun a => ⟨D.pos a, aux_sym_5745 hR a⟩)
    (Sum.elim (fun j => ⟨D.pos (D.aux_sym_4640 j), aux_sym_5745 hR _⟩) fun j => ⟨D.aux_sym_6377 j, aux_sym_9379 hD hc hR j⟩))

theorem aux_eq_lem_5388 (y : V → R) : Subtype.val ∘ aux_sym_4719 hD hc hR y = D.auxDef_5393 (Subtype.val ∘ y) := by
  funext p
  rcases p with v | a | j | j <;> rfl

theorem sum_le_lem_394 (hG : 0 < G) (ψ : AuxNs5882 (R ⊕ D.J) B G) {F' : AuxStruct18 (R ⊕ D.J)} (hF' : ψ.AuxNs652 F' id id)
    (y : V → R) (t : D.J → Set.Icc (0 : ℝ) 1) :
    ∑ b, ((ψ.aux_sym_254 .inl).I b fun h : {h // aux_sym_10268 D h = b} => auxDef_1066 hD hc hR t h) ≤
      (∑ b, ψ.I b fun h : {h // aux_sym_10268 D h = b} => Sum.map (aux_sym_4719 hD hc hR y) id (aux_sym_5649 D h)) +
        ∑ j, F'.d (.inr j) (.inl (auxDef_1066 hD hc hR t (.inr j))) := by
  refine (sum_le_sum fun b _ => ψ.sum_le_lem_262 hG hF' b
    (fun h : {h // aux_sym_10268 D h = b} => Sum.map (aux_sym_4719 hD hc hR y) id (aux_sym_5649 D h)) _).trans (le_of_eq ?_)
  rw [sum_add_distrib, add_right_inj]
  refine (Fintype.sum_fiberwise (aux_sym_10268 D) fun h =>
    F'.d (Sum.map (aux_sym_4719 hD hc hR y) id (aux_sym_5649 D h)) (.inl (auxDef_1066 hD hc hR t h))).trans ?_
  rw [Fintype.sum_sum_type, sum_eq_zero, zero_add]
  · rfl
  · exact fun a _ => F'.aux_sym_5506 _

include hD in
theorem sum_le_lem_362 (t : D.J → Set.Icc (0 : ℝ) 1) : auxDef_8751 D (fun j => t j) ≤ ∑ j, t j * D.γ j := by
  rw [← sum_fiberwise univ D.auxDef_12353]
  exact sum_le_sum fun b _ => by linarith [hD.lin (fun j => t j) (fun j => (t j).2) b]

variable {aux_sym_1288 aux_sym_9049 : Type} {Dc : D.J → Type} [Fintype aux_sym_1288] [Nonempty aux_sym_1288] [Fintype aux_sym_9049] [Nonempty aux_sym_9049]
  [∀ j, Fintype (Dc j)] [∀ j, Nonempty (Dc j)]

theorem sum_le_of_log_card_lem (hG : 0 < G) {T : AuxStruct302 B Z W V X} (h0 : T ≠ 0) (y : V → R) {κ lam M ρ : ℝ}
    (aux_sym_6910 : Real.log (Fintype.card aux_sym_1288) = lam) (hM : Real.log (Fintype.card aux_sym_9049) = M) (hκ : κ ≤ lam) (hρ : 0 < ρ)
    (ha : ∀ j, M + (lam - κ) * D.γ j / D.aux_sym_272 j - ρ ≤ Real.log (Fintype.card (Dc j)))
    (h_step_7713 : ∀ j, ρ + lam * (D.aux_sym_272 j / (4 * ρ) + 1 / 2) ≤ M)
    (ψ : AuxNs5882 (R ⊕ D.J) B G) (hψ : ψ.AuxNs652 F.toAuxStruct18 Subtype.val Sum.inl) : ∃ t : D.J → Set.Icc (0 : ℝ) 1,
      lam * ∑ b, aux_sym_8658 (D.aux_sym_31 b) + M * ∑ j, D.aux_sym_272 j +
        ((ψ.aux_sym_254 .inl).val T y + lam * ∑ b, aux_sym_5624 hD hc hR (ψ.aux_sym_254 .inl) t b) - κ * auxDef_8751 D (fun j => t j) -
        ρ * ∑ j, (D.aux_sym_272 j + lam) ≤ ψ.val (auxDef_136 D aux_sym_1288 aux_sym_9049 Dc T) (Sum.map (aux_sym_4719 hD hc hR y) id) := by
  obtain ⟨F', hF'⟩ := ψ.aux_lem_32147 hG
  have h_step_41741 : 0 ≤ lam := aux_sym_6910 ▸ Real.log_natCast_nonneg _
  have hd : ∀ p q : R, F'.d (.inl p) (.inl q) = dist (p : AuxNs119) q := fun p q => by
    have aux_sym_1515 : F'.aux_sym_254 Sum.inl = F.toAuxStruct18.aux_sym_254 Subtype.val :=
      AuxStruct18.ext (funext fun x => (hF' x.T (Sum.inl ∘ x.y)).symm.trans (hψ x.T x.y))
    rw [← AuxStruct18.aux_eq_lem_2930, aux_sym_1515, AuxStruct18.aux_eq_lem_2930, F.aux_sym_8423]
  have h_step_16059 : ∀ j, ∃ t : Set.Icc (0 : ℝ) 1,
      M * D.aux_sym_272 j + t * ((lam - κ) * D.γ j) - (ρ * D.aux_sym_272 j + lam * ρ) +
        lam * F'.d (.inr j) (.inl (auxDef_1066 hD hc hR (fun _ => t) (.inr j))) ≤
      F'.d (.inl (aux_sym_4719 hD hc hR y (.inr (.inr (.inl j))))) (.inr j) * Real.log (Fintype.card (Dc j)) +
        F'.d (.inr j) (.inl (aux_sym_4719 hD hc hR y (.inr (.inr (.inr j))))) * M := fun j => by
    refine aux_lem_5438 F' _ _ _ (fun t => .inl (auxDef_1066 hD hc hR (fun _ => t) (.inr j))) (hD.aux_sym_8964 j) (hd _ _)
      (fun t => ?_) hρ (ha j) (mul_nonneg (sub_nonneg.2 hκ) (hD.fld_1678 j)) hρ.le h_step_41741 (h_step_7713 j)
    rw [hd, hd]
    refine ⟨(dist_left_lineMap _ _ _).trans ?_, (dist_lineMap_right _ _ _).trans ?_⟩
    · rw [Real.norm_of_nonneg t.2.1]
      rfl
    · rw [Real.norm_of_nonneg (sub_nonneg.2 t.2.2)]
      rfl
  choose t ht using h_step_16059
  refine ⟨t, le_trans ?_ (log_card_le_lem_78 D aux_sym_1288 aux_sym_9049 Dc hG ψ hF' h0 _)⟩
  have h1 := sum_le_sum fun j (_ : j ∈ univ) => ht j
  have h2 := mul_le_mul_of_nonneg_left (sum_le_lem_394 hD hc hR hG ψ hF' y t) h_step_41741
  have h3 := mul_le_mul_of_nonneg_left (sum_le_lem_362 hD t) (sub_nonneg.2 hκ)
  have e1 : ∑ j, (M * D.aux_sym_272 j + t j * ((lam - κ) * D.γ j) - (ρ * D.aux_sym_272 j + lam * ρ) +
      lam * F'.d (.inr j) (.inl (auxDef_1066 hD hc hR (fun _ => t j) (.inr j)))) =
      M * ∑ j, D.aux_sym_272 j + (lam - κ) * ∑ j, t j * D.γ j - ρ * ∑ j, (D.aux_sym_272 j + lam) +
        lam * ∑ j, F'.d (.inr j) (.inl (auxDef_1066 hD hc hR t (.inr j))) := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [show auxDef_1066 hD hc hR (fun _ => t j) (.inr j) = auxDef_1066 hD hc hR t (.inr j) from rfl]
    ring
  have e2 : (ψ.aux_sym_254 .inl).val T y = ψ.val T fun v => Sum.map (aux_sym_4719 hD hc hR y) id (.inl (.inl v)) := rfl
  rw [e1] at h1
  simp only [aux_sym_5624, auxDef_8751, sum_sub_distrib] at h3 ⊢
  rw [aux_sym_6910, hM, e2]
  simp only [Sum.map_inl, Sum.map_inr, id] at h1 h2 ⊢
  linarith

theorem log_le_lem_240 (hD : D.aux_sym_8606 ε γ₀) {κ lam ρ : ℝ} (hκ : κ ≤ lam) (hρ : 0 < ρ) :
    ∃ m : ℕ, 0 < m ∧ (∀ j, ρ + lam * (D.aux_sym_272 j / (4 * ρ) + 1 / 2) ≤ Real.log m) ∧ ∃ d : D.J → ℕ, ∀ j, 0 < d j ∧
      Real.log m + (lam - κ) * D.γ j / D.aux_sym_272 j - ρ ≤ Real.log (d j) ∧
      Real.log (d j) ≤ Real.log m + (lam - κ) * D.γ j / D.aux_sym_272 j := by
  have aux_sym_5417 := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h1 := eventually_all.2 fun j => aux_sym_5417.eventually_ge_atTop (ρ + lam * (D.aux_sym_272 j / (4 * ρ) + 1 / 2))
  obtain ⟨m, hm0, hm1, aux_sym_3668⟩ := ((eventually_gt_atTop 0).and (h1.and (eventually_filter_le_lem_90 hρ))).exists
  choose d hd using fun j => aux_sym_3668 ((lam - κ) * D.γ j / D.aux_sym_272 j)
    (div_nonneg (mul_nonneg (sub_nonneg.2 hκ) (hD.fld_1678 j)) (hD.aux_sym_8964 j).le)
  exact ⟨m, hm0, hm1, d, hd⟩

section aux_sym_3100
variable {n : ℕ} (u : B → (Fin n → Z × aux_sym_1288) → Fin n → W) (θ : B → (Fin n → Z × aux_sym_1288) → ℚ)
  (φ : D.J → (∀ p, Fin n → auxDef_10142 D aux_sym_1288 aux_sym_9049 Dc X p) → ℚ) (x₀ : ∀ p, Fin n → auxDef_10142 D aux_sym_1288 aux_sym_9049 Dc X p)

private theorem log_card_eq_lem (A : Type) [Fintype A] (n : ℕ) [inst : Fintype (Fin n → A)] :
    Real.log (Fintype.card (Fin n → A)) = n * Real.log (Fintype.card A) := by
  rw [Subsingleton.elim inst Pi.instFintype, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]

theorem log_card_lem_16 : ∑ b, (auxDef_7017 u θ φ x₀).aux_decl_60 b =
    n * (Real.log (Fintype.card aux_sym_1288) * ∑ b, aux_sym_8658 (D.aux_sym_31 b) + Real.log (Fintype.card aux_sym_9049) * ∑ j, D.aux_sym_272 j) := by
  have h1 : Real.log (Fintype.card (auxDef_7017 u θ φ x₀).aux_sym_1288) = n * Real.log (Fintype.card aux_sym_1288) := log_card_eq_lem ..
  have h2 : Real.log (Fintype.card (auxDef_7017 u θ φ x₀).aux_sym_9049) = n * Real.log (Fintype.card aux_sym_9049) := log_card_eq_lem ..
  simp only [AuxNs5457.aux_decl_60, h1, h2, sum_add_distrib, ← mul_sum, sum_fiberwise]
  ring

theorem le_of_log_card_lem_4 (hD : D.aux_sym_8606 ε γ₀) {κ : ℝ} (ha : ∀ j, Real.log (Fintype.card (Dc j)) ≤
    Real.log (Fintype.card aux_sym_9049) + (Real.log (Fintype.card aux_sym_1288) - κ) * D.γ j / D.aux_sym_272 j) (i : D.C) :
    κ * n * D.sumDef_127 i ≤ (auxDef_7017 u θ φ x₀).aux_decl_754 i := by
  have h1 : Real.log (Fintype.card (auxDef_7017 u θ φ x₀).aux_sym_1288) = n * Real.log (Fintype.card aux_sym_1288) := log_card_eq_lem ..
  have h2 : Real.log (Fintype.card (auxDef_7017 u θ φ x₀).aux_sym_9049) = n * Real.log (Fintype.card aux_sym_9049) := log_card_eq_lem ..
  have h3 : ∀ j, Real.log (Fintype.card ((auxDef_7017 u θ φ x₀).Dc j)) = n * Real.log (Fintype.card (Dc j)) :=
    fun j => log_card_eq_lem ..
  simp only [AuxNs5457.aux_decl_754, h1, h2, h3, AuxNs6751.sumDef_127, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have h4 := mul_le_mul_of_nonneg_left (ha j) (hD.aux_sym_8964 j).le
  rw [mul_add, mul_div_cancel₀ _ (hD.aux_sym_8964 j).ne'] at h4
  have h5 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) n)
  linarith

end aux_sym_3100

theorem aux_sym_6130 (y : V → AuxNs119) (V' : Type) [Fintype V'] [DecidableEq V'] (y' : V' → aux_decl_649 y) :
    F.g (Subtype.val ∘ y') ≤ Flat.aux_sym_9435 y := by
  rcases isEmpty_or_nonempty V' with h | h
  · rw [AuxStruct18.g, F.aux_sym_10984 _ _ fun u => h.elim u, zero_div]
    exact aux_sym_7701 y
  · exact (F.aux_le_lem_1953 _).trans (le_of_convex_lem_2 _ _ fun v => (y' v).2)

theorem sum_ne_zero_of_convex_lem {T : AuxStruct302 B Z W V X} {y : V → AuxNs119} (h0 : T ≠ 0) (hy : 0 < Flat.aux_sym_9435 y) (hD : D.aux_sym_8606 ε γ₀)
    (hγ : 0 < γ₀) (hR : ∀ b, D.aux_sym_31 b ⊆ aux_decl_649 y) {κ e₀ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ (t : D.J → Set.Icc (0 : ℝ) 1) (ψ : AuxNs5882 (aux_decl_649 y) B (Flat.aux_sym_9435 y)),
      aux_sym_7570 F (fun b => convexHull ℝ (D.aux_sym_3301 (fun j => t j) b)) ψ →
        e₀ + κ * auxDef_8751 D (fun j => t j) ≤ ψ.val T (aux_sym_2401 y)) {ε' : ℝ} (hε' : 0 < ε') :
    ∃ n > 0, ∃ t : AuxNs5457 D (Fin n → Z) (Fin n → W), t.aux_sym_1333 (T.aux_sym_9569 n) ≠ 0 ∧ (∀ i, κ * n * D.sumDef_127 i ≤ t.aux_decl_754 i) ∧
      ∑ b, t.aux_decl_60 b + n * (e₀ - ε') ≤ F.val (aux_sym_2072 (t.aux_sym_1333 (T.aux_sym_9569 n)) (D.auxDef_5393 y)) := by
  have hc : Convex ℝ (aux_decl_649 y) := convex_convexHull _ _
  obtain ⟨v₀⟩ : Nonempty V := by
    by_contra hV
    have := not_nonempty_iff.1 hV
    exact hy.ne' ((aux_eq_lem_2359 y (fun _ : V => 0) (by simp only [Set.range_eq_empty])).trans (aux_eq_zero_lem_1873 0))
  obtain ⟨l₀, hl₀⟩ := aux_lem_2351 F hD hc hR hγ hy T (aux_sym_2401 y) hκ (by positivity : 0 < ε' / 3) h
  have aux_sym_5417 := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨l, h_step_17229, aux_sym_2961, aux_sym_7560⟩ :=
    ((eventually_gt_atTop 0).and ((aux_sym_5417.eventually_ge_atTop κ).and (aux_sym_5417.eventually_ge_atTop l₀))).exists
  replace aux_sym_2961 : κ ≤ Real.log l := aux_sym_2961
  replace aux_sym_7560 : l₀ ≤ Real.log l := aux_sym_7560
  have hsum : 0 ≤ ∑ j, (D.aux_sym_272 j + Real.log l) :=
    sum_nonneg fun j _ => add_nonneg (hD.aux_sym_8964 j).le (Real.log_natCast_nonneg l)
  obtain ⟨ρ, hρ, h_step_36051⟩ : ∃ ρ > 0, ρ * ∑ j, (D.aux_sym_272 j + Real.log l) ≤ ε' / 3 := by
    refine ⟨ε' / 3 / (∑ j, (D.aux_sym_272 j + Real.log l) + 1), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨m, hm0, hm, d, hd⟩ := log_le_lem_240 hD aux_sym_2961 hρ
  have : NeZero l := ⟨h_step_17229.ne'⟩
  have : NeZero m := ⟨hm0.ne'⟩
  have : ∀ j, NeZero (d j) := fun j => ⟨(hd j).1.ne'⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨ψ, hψ, hle⟩ := aux_le_lem_8235 F.toAuxStruct18 Subtype.val hy (aux_sym_6130 F y) (aux_sym_2401 y v₀)
    (aux_ne_zero_lem_273 D (Fin l) (Fin m) (fun j => Fin (d j)) h0) (Sum.map (aux_sym_4719 hD hc hR (aux_sym_2401 y)) id)
    (Real.log l * ∑ b, aux_sym_8658 (D.aux_sym_31 b) + Real.log m * ∑ j, D.aux_sym_272 j + (e₀ - ε')) fun n u θ φ hn hφ aux_sym_8036 => by
      obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 aux_sym_8036
      have heq := aux_lem_14888 T (aux_sym_4719 hD hc hR (aux_sym_2401 y)) u θ hφ x₀
      have hact : (auxDef_7017 u θ φ x₀).aux_sym_1333 (T.aux_sym_9569 n) ≠ 0 := fun h => hx₀ (by rw [heq, h]; rfl)
      have h1 := hcon n hn _ hact (le_of_log_card_lem_4 u θ φ x₀ hD fun j => by simpa using (hd j).2.2)
      refine (F.toAuxStruct18.le_of_prod_lem_5 Sum.inl _ _ (fun _ _ => 1) (auxDef_7173 u θ φ x₀)
        (fun z => by rw [prod_const_one, one_mul, heq]) _).trans ?_
      rw [log_card_lem_16, Fintype.card_fin, Fintype.card_fin, ← mul_add] at h1
      have aux_sym_7039 := aux_eq_lem_5388 hD hc hR (aux_sym_2401 y)
      exact (congrArg (fun p => F.val (aux_sym_2072 _ p)) aux_sym_7039).trans_le h1.le
  obtain ⟨t, ht⟩ := sum_le_of_log_card_lem F hD hc hR (aux_sym_1288 := Fin l) (aux_sym_9049 := Fin m) (Dc := fun j => Fin (d j)) hy h0
    (aux_sym_2401 y) (by rw [Fintype.card_fin]) (by rw [Fintype.card_fin]) aux_sym_2961 hρ
    (fun j => by simpa using (hd j).2.1) hm ψ hψ
  have hψ' : (ψ.aux_sym_254 Sum.inl).AuxNs652 F.toAuxStruct18 Subtype.val id := fun S y' => hψ S y'
  have h1 := hl₀ t _ hψ'
  have h2 := mul_le_mul_of_nonneg_right aux_sym_7560 (sum_nonneg fun b (_ : b ∈ univ) => aux_le_lem_6842 F hD hc hR hγ hψ' t b)
  linarith

theorem aux_eq_lem_2992 (T : AuxStruct302 B Z W V X) (n q : ℕ) (z : B → Fin n → Fin q → Z) (w : B → Fin n → Fin q → W)
    (x : ∀ v, Fin n → Fin q → X v) : (T.aux_sym_9569 q).aux_sym_9569 n z w x = T.aux_sym_9569 (n * q)
      (fun b => ((Equiv.curry _ _ Z).symm.trans (finProdFinEquiv.arrowCongr (.refl Z))) (z b))
      (fun b k => w b (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
      fun v k => x v (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
  simp only [AuxStruct302.aux_sym_9569]
  rw [← Fintype.prod_prod_type', ← finProdFinEquiv.symm.prod_comp]
  rfl

theorem aux_ne_zero_lem_229 {T : AuxStruct302 B Z W V X} (h0 : T ≠ 0) (n : ℕ) : T.aux_sym_9569 n ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  exact fun h => aux_sym_9249 hw n (congrFun (congrFun h fun b _ => z b) fun b _ => w b)

end aux_sym_4249.AuxNs65.AuxNs2354
