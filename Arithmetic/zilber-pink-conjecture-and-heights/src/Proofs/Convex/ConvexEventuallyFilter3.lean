module

public import Proofs.Convex.ConvexTendstoEventually5
public import Proofs.Topology.FilterFinsetEq
public import Proofs.Topology.EventuallyFilterExpLe3

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs2354
set_option linter.unusedSectionVars false
variable {B Z W V : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] {D : AuxNs6751 B} {ε γ₀ G : ℝ} {R : Set AuxNs119}
  (F : Flat) (hD : D.aux_sym_8606 ε γ₀) (hc : Convex ℝ R) (hR : ∀ b, D.aux_sym_31 b ⊆ R)

def aux_sym_4719 (y : V → R) : V ⊕ D.A ⊕ D.J ⊕ D.J → R :=
  Sum.elim y (Sum.elim (fun a => ⟨D.pos a, aux_sym_5745 hR a⟩)
    (Sum.elim (fun j => ⟨D.pos (D.aux_sym_4640 j), aux_sym_5745 hR _⟩) fun j => ⟨D.aux_sym_6377 j, aux_sym_9379 hD hc hR j⟩))

theorem aux_eq_lem_5388 (y : V → R) : Subtype.val ∘ aux_sym_4719 hD hc hR y = D.auxDef_5393 (Subtype.val ∘ y) := by
  funext p
  rcases p with v | a | j | j <;> rfl

theorem sum_le_lem_394 (hG : 0 < G) (ψ : AuxNs5882 (R ⊕ D.J) B G) {F' : AuxStruct18 (R ⊕ D.J)}
    (hF' : ψ.AuxNs652 F' id id)
    (y : V → R) (t : D.J → Set.Icc (0 : ℝ) 1) :
    ∑ b, ((ψ.aux_sym_254 .inl).I b fun h : {h // aux_sym_10268 D h = b} => auxDef_1066 hD hc hR t h) ≤
      (∑ b, ψ.I b fun h : {h // aux_sym_10268 D h = b} => Sum.map (aux_sym_4719 hD hc hR y) id (aux_sym_5649 D h)) +
        ∑ j, F'.d (.inr j) (.inl (auxDef_1066 hD hc hR t (.inr j))) := by
  let f : auxDef_5908 D → R ⊕ D.J := fun h => Sum.map (aux_sym_4719 hD hc hR y) id (aux_sym_5649 D h)
  let g : auxDef_5908 D → R ⊕ D.J := fun h => .inl (auxDef_1066 hD hc hR t h)
  have key : ∀ b, ((ψ.aux_sym_254 .inl).I b fun h : {h // aux_sym_10268 D h = b} => auxDef_1066 hD hc hR t h) ≤
      (ψ.I b fun h : {h // aux_sym_10268 D h = b} => f h) + ∑ h : {h // aux_sym_10268 D h = b}, F'.d (f h) (g h) :=
    fun b => le_of_eq_of_le rfl
      (ψ.sum_le_lem_262 hG hF' b (fun h : {h // aux_sym_10268 D h = b} => f h) fun h => g h)
  refine (sum_le_sum fun b _ => key b).trans_eq ?_
  rw [sum_add_distrib, Fintype.sum_fiberwise (aux_sym_10268 D) fun h => F'.d (f h) (g h),
    Fintype.sum_sum_type]
  simp [f, g, aux_sym_5649, aux_sym_4719, auxDef_1066, aux_sym_6193, AuxStruct18.aux_sym_5506]

include hD in
theorem sum_le_lem_362 (t : D.J → Set.Icc (0 : ℝ) 1) :
    auxDef_8751 D (fun j => t j) ≤ ∑ j, t j * D.γ j := by
  rw [auxDef_8751, ← Finset.sum_fiberwise univ D.auxDef_12353 fun j => (t j : ℝ) * D.γ j]
  exact sum_le_sum fun b _ => by linarith [hD.lin (fun j => t j) (fun j => (t j).2) b]

variable {aux_sym_1288 aux_sym_9049 : Type} {Dc : D.J → Type} [Fintype aux_sym_1288] [Nonempty aux_sym_1288] [Fintype aux_sym_9049] [Nonempty aux_sym_9049]
  [∀ j, Fintype (Dc j)] [∀ j, Nonempty (Dc j)]

theorem sum_le_of_log_card_lem (hG : 0 < G) {T : AuxStruct302 B Z W V X} (h0 : T ≠ 0) (y : V → R) {κ lam M ρ : ℝ}
    (aux_sym_6910 : Real.log (Fintype.card aux_sym_1288) = lam) (hM : Real.log (Fintype.card aux_sym_9049) = M) (hκ : κ ≤ lam)
    (hρ : 0 < ρ)
    (ha : ∀ j, M + (lam - κ) * D.γ j / D.aux_sym_272 j - ρ ≤ Real.log (Fintype.card (Dc j)))
    (h_step_7713 : ∀ j, ρ + lam * (D.aux_sym_272 j / (4 * ρ) + 1 / 2) ≤ M)
    (ψ : AuxNs5882 (R ⊕ D.J) B G) (hψ : ψ.AuxNs652 F.toAuxStruct18 Subtype.val Sum.inl) :
    ∃ t : D.J → Set.Icc (0 : ℝ) 1,
      lam * ∑ b, aux_sym_8658 (D.aux_sym_31 b) + M * ∑ j, D.aux_sym_272 j +
        ((ψ.aux_sym_254 .inl).val T y + lam * ∑ b, aux_sym_5624 hD hc hR (ψ.aux_sym_254 .inl) t b) -
        κ * auxDef_8751 D (fun j => t j) -
        ρ * ∑ j, (D.aux_sym_272 j + lam) ≤ ψ.val (auxDef_136 D aux_sym_1288 aux_sym_9049 Dc T) (Sum.map (aux_sym_4719 hD hc hR y) id) := by
  obtain ⟨F', hF'⟩ := ψ.aux_lem_32147 hG
  have hd : ∀ p q : R, F'.d (.inl p) (.inl q) = dist (p : AuxNs119) q := fun p q => by
    rw [← AuxStruct18.aux_eq_lem_2930 F' Sum.inl p q, show F'.aux_sym_254 Sum.inl = F.aux_sym_254 Subtype.val from
      AuxStruct18.ext (funext fun x => by
        rcases x with ⟨V', X', T', y'⟩
        exact (hF' T' (Sum.inl ∘ y')).symm.trans (hψ T' y')), AuxStruct18.aux_eq_lem_2930, F.aux_sym_8423]
  have hl : 0 ≤ lam := by rw [← aux_sym_6910]; exact Real.log_natCast_nonneg _
  choose t ht using fun j => aux_lem_5438 F' (.inl (aux_sym_4719 hD hc hR y (.inr (.inr (.inl j))))) (.inr j)
    (.inl (aux_sym_4719 hD hc hR y (.inr (.inr (.inr j)))))
    (fun s => .inl ⟨D.aux_sym_6637 j s, hc.lineMap_mem (aux_sym_5745 hR _) (aux_sym_9379 hD hc hR j) s.2⟩)
    (hD.aux_sym_8964 j) (hd _ _) (fun s => ⟨(hd _ _).trans ((dist_left_lineMap _ _ _).trans
      (by rw [Real.norm_eq_abs, abs_of_nonneg s.2.1]; rfl)), (hd _ _).trans
      ((dist_lineMap_right _ _ _).trans
        (by rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 s.2.2)]; rfl))⟩)
    hρ (ha j) (mul_nonneg (sub_nonneg.2 hκ) (hD.fld_1678 j)) hρ.le hl (h_step_7713 j)
  refine ⟨t, ?_⟩
  have hsum := sum_le_sum fun j (_ : j ∈ univ) => ht j
  have hobj := log_card_le_lem_78 D aux_sym_1288 aux_sym_9049 Dc hG ψ hF' h0 (Sum.map (aux_sym_4719 hD hc hR y) id)
  have aux_sym_4717 := sum_le_lem_394 hD hc hR hG ψ hF' y t
  have h_step_45035 := mul_le_mul_of_nonneg_left (sum_le_lem_362 hD t) (sub_nonneg.2 hκ)
  rw [aux_sym_6910, hM] at hobj
  simp only [aux_sym_5624, auxDef_8751, auxDef_1066, aux_sym_6193, Sum.elim_inr, Sum.map_inl, Sum.map_inr, id_eq,
    sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_left_comm _ (lam - κ)]
    at hsum hobj aux_sym_4717 h_step_45035 ⊢
  have e : (ψ.aux_sym_254 .inl).val T y = ψ.val T fun v => .inl (aux_sym_4719 hD hc hR y (.inl v)) := rfl
  linarith [mul_le_mul_of_nonneg_left aux_sym_4717 hl]

theorem log_le_lem_240 (hD : D.aux_sym_8606 ε γ₀) {κ lam ρ : ℝ} (hκ : κ ≤ lam) (hρ : 0 < ρ) :
    ∃ m : ℕ, 0 < m ∧ (∀ j, ρ + lam * (D.aux_sym_272 j / (4 * ρ) + 1 / 2) ≤ Real.log m) ∧
      ∃ d : D.J → ℕ, ∀ j, 0 < d j ∧
      Real.log m + (lam - κ) * D.γ j / D.aux_sym_272 j - ρ ≤ Real.log (d j) ∧
      Real.log (d j) ≤ Real.log m + (lam - κ) * D.γ j / D.aux_sym_272 j := by
  have aux_sym_5417 : ∀ c : ℝ, ∀ᶠ m : ℕ in atTop, c ≤ Real.log m := fun c =>
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop c
  obtain ⟨m, hm0, hm1, aux_sym_3668⟩ := ((eventually_gt_atTop 0).and ((eventually_all.2 fun j =>
    aux_sym_5417 (ρ + lam * (D.aux_sym_272 j / (4 * ρ) + 1 / 2))).and (eventually_filter_le_lem_90 hρ))).exists
  choose d hd using fun j => aux_sym_3668 ((lam - κ) * D.γ j / D.aux_sym_272 j)
    (div_nonneg (mul_nonneg (sub_nonneg.2 hκ) (hD.fld_1678 j)) (hD.aux_sym_8964 j).le)
  exact ⟨m, hm0, hm1, d, hd⟩

section aux_sym_3100
variable {n : ℕ} (u : B → (Fin n → Z × aux_sym_1288) → Fin n → W) (θ : B → (Fin n → Z × aux_sym_1288) → ℚ)
  (φ : D.J → (∀ p, Fin n → auxDef_10142 D aux_sym_1288 aux_sym_9049 Dc X p) → ℚ) (x₀ : ∀ p, Fin n → auxDef_10142 D aux_sym_1288 aux_sym_9049 Dc X p)

private theorem log_card_eq_lem (A : Type) [Fintype A] (n : ℕ) [inst : Fintype (Fin n → A)] :
    Real.log (Fintype.card (Fin n → A)) = n * Real.log (Fintype.card A) := by
  rw [Fintype.card_eq_nat_card, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fin, Nat.cast_pow, Real.log_pow]

theorem log_card_lem_16 : ∑ b, (auxDef_7017 u θ φ x₀).aux_decl_60 b =
    n * (Real.log (Fintype.card aux_sym_1288) * ∑ b, aux_sym_8658 (D.aux_sym_31 b) +
      Real.log (Fintype.card aux_sym_9049) * ∑ j, D.aux_sym_272 j) := by
  have h : ∀ b, (auxDef_7017 u θ φ x₀).aux_decl_60 b = n * (Real.log (Fintype.card aux_sym_1288) * aux_sym_8658 (D.aux_sym_31 b) +
      Real.log (Fintype.card aux_sym_9049) * ∑ j with D.auxDef_12353 j = b, D.aux_sym_272 j) := fun b => by
    dsimp only [AuxNs5457.aux_decl_60, auxDef_7017]
    rw [log_card_eq_lem, log_card_eq_lem]; ring
  rw [sum_congr rfl fun b _ => h b, ← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum,
    Finset.sum_fiberwise]

theorem le_of_log_card_lem_4 (hD : D.aux_sym_8606 ε γ₀) {κ : ℝ} (ha : ∀ j, Real.log (Fintype.card (Dc j)) ≤
    Real.log (Fintype.card aux_sym_9049) + (Real.log (Fintype.card aux_sym_1288) - κ) * D.γ j / D.aux_sym_272 j) (i : D.C) :
    κ * n * D.sumDef_127 i ≤ (auxDef_7017 u θ φ x₀).aux_decl_754 i := by
  dsimp only [AuxNs5457.aux_decl_754, auxDef_7017]
  rw [log_card_eq_lem, log_card_eq_lem, AuxNs6751.sumDef_127, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [log_card_eq_lem]
  have hL := hD.aux_sym_8964 j
  have h1 : D.aux_sym_272 j * Real.log (Fintype.card (Dc j)) ≤
      D.aux_sym_272 j * Real.log (Fintype.card aux_sym_9049) + (Real.log (Fintype.card aux_sym_1288) - κ) * D.γ j := by
    have := mul_le_mul_of_nonneg_left (ha j) hL.le
    rwa [mul_add, mul_div_assoc', mul_div_cancel_left₀ _ hL.ne'] at this
  nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n)]

end aux_sym_3100

theorem aux_sym_6130 (y : V → AuxNs119) (V' : Type) [Fintype V'] [DecidableEq V'] (y' : V' → aux_decl_649 y) :
    F.g (Subtype.val ∘ y') ≤ Flat.aux_sym_9435 y := by
  rcases isEmpty_or_nonempty V' with hV | hV
  · rw [AuxStruct18.g, F.aux_sym_10984 _ _ fun u => isEmptyElim u, zero_div]
    exact aux_sym_7701 y
  · refine (F.aux_le_lem_1953 _).trans ?_
    have hb := (Set.finite_range y).isBounded
    rw [aux_eq_lem_11216, aux_eq_lem_11216, ← convex_eq_lem_2 hb]
    exact aux_le_lem_2406 (by rintro _ ⟨v, rfl⟩; exact (y' v).2) (isBounded_convexHull.2 hb)

theorem sum_ne_zero_of_convex_lem {T : AuxStruct302 B Z W V X} {y : V → AuxNs119} (h0 : T ≠ 0) (hy : 0 < Flat.aux_sym_9435 y)
    (hD : D.aux_sym_8606 ε γ₀)
    (hγ : 0 < γ₀) (hR : ∀ b, D.aux_sym_31 b ⊆ aux_decl_649 y) {κ e₀ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ (t : D.J → Set.Icc (0 : ℝ) 1) (ψ : AuxNs5882 (aux_decl_649 y) B (Flat.aux_sym_9435 y)),
      aux_sym_7570 F (fun b => convexHull ℝ (D.aux_sym_3301 (fun j => t j) b)) ψ →
        e₀ + κ * auxDef_8751 D (fun j => t j) ≤ ψ.val T (aux_sym_2401 y)) {ε' : ℝ} (hε' : 0 < ε') :
    ∃ n > 0, ∃ t : AuxNs5457 D (Fin n → Z) (Fin n → W), t.aux_sym_1333 (T.aux_sym_9569 n) ≠ 0 ∧
      (∀ i, κ * n * D.sumDef_127 i ≤ t.aux_decl_754 i) ∧
      ∑ b, t.aux_decl_60 b + n * (e₀ - ε') ≤ F.val (aux_sym_2072 (t.aux_sym_1333 (T.aux_sym_9569 n)) (D.auxDef_5393 y)) := by
  have hc : Convex ℝ (aux_decl_649 y) := convex_convexHull ℝ _
  obtain ⟨v₀⟩ : Nonempty V := by
    by_contra aux_sym_8036
    rw [not_nonempty_iff] at aux_sym_8036
    have : Flat.aux_sym_9435 y = 0 := by simp [Flat.aux_sym_9435]
    linarith
  obtain ⟨l₀, hl₀⟩ :=
    aux_lem_2351 F hD hc hR hγ hy T (aux_sym_2401 y) hκ (by positivity : (0 : ℝ) < ε' / 3) h
  obtain ⟨l, h_step_17229, hl⟩ := ((eventually_gt_atTop 0).and ((Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (max κ (l₀ : ℝ)))).exists
  obtain ⟨h_step_3707, h_step_3776⟩ : κ ≤ Real.log l ∧ (l₀ : ℝ) ≤ Real.log l := max_le_iff.1 hl
  obtain ⟨ρ, hρ, h_step_42511⟩ :=
    exists_pos_mul_lt (by positivity : (0 : ℝ) < ε' / 3) (∑ j, (D.aux_sym_272 j + Real.log l))
  obtain ⟨m, hm0, hm, d, hd⟩ := log_le_lem_240 hD h_step_3707 hρ
  have : Nonempty (Fin l) := ⟨⟨0, h_step_17229⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  have : ∀ j, Nonempty (Fin (d j)) := fun j => ⟨⟨0, (hd j).1⟩⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨ψ, hψ, aux_sym_1515⟩ := aux_le_lem_8235 F.toAuxStruct18 Subtype.val hy
    (fun V' _ _ y' => aux_sym_6130 F y V' y') (aux_sym_2401 y v₀)
    (aux_ne_zero_lem_273 D (Fin l) (Fin m) (fun j => Fin (d j)) h0)
    (Sum.map (aux_sym_4719 hD hc hR (aux_sym_2401 y)) id)
    (Real.log l * ∑ b, aux_sym_8658 (D.aux_sym_31 b) + Real.log m * ∑ j, D.aux_sym_272 j + (e₀ - ε')) (by
      intro n u θ φ hn hφ aux_sym_8036
      obtain ⟨x₀, -⟩ := Function.ne_iff.1 aux_sym_8036
      rw [funext (aux_lem_14888 T (aux_sym_4719 hD hc hR (aux_sym_2401 y)) u θ hφ x₀)] at aux_sym_8036 ⊢
      refine ((F.le_of_prod_lem_5 Sum.inl _ ((auxDef_7017 u θ φ x₀).aux_sym_1333 (T.aux_sym_9569 n)) (fun _ _ => 1)
        (auxDef_7173 u θ φ x₀) (fun z => by simp) _).trans_eq (congrArg (fun p => F.val (aux_sym_2072 _ p))
        (aux_eq_lem_5388 hD hc hR (aux_sym_2401 y)))).trans ((hcon n hn (auxDef_7017 u θ φ x₀)
        (fun h => aux_sym_8036 (by rw [h]; rfl)) fun i => le_of_log_card_lem_4 u θ φ x₀ hD
        (fun j => by simpa only [Fintype.card_fin] using (hd j).2.2) i).le.trans_eq ?_)
      rw [log_card_lem_16]
      simp only [Fintype.card_fin]
      ring)
  have aux_sym_9549 : (ψ.aux_sym_254 Sum.inl).AuxNs652 F.toAuxStruct18 Subtype.val id := fun S z => hψ S z
  obtain ⟨t, ht⟩ := sum_le_of_log_card_lem F hD hc hR hy h0 (aux_sym_2401 y) (aux_sym_1288 := Fin l) (aux_sym_9049 := Fin m)
    (Dc := fun j => Fin (d j)) (by rw [Fintype.card_fin]) (by rw [Fintype.card_fin]) h_step_3707 hρ
    (fun j => by rw [Fintype.card_fin]; exact (hd j).2.1) hm ψ hψ
  linarith [hl₀ t (ψ.aux_sym_254 Sum.inl) aux_sym_9549, mul_le_mul_of_nonneg_right h_step_3776
    (sum_nonneg fun b (_ : b ∈ univ) => aux_le_lem_6842 F hD hc hR hγ aux_sym_9549 t b)]

theorem aux_eq_lem_2992 (T : AuxStruct302 B Z W V X) (n q : ℕ) (z : B → Fin n → Fin q → Z) (w : B → Fin n → Fin q → W)
    (x : ∀ v, Fin n → Fin q → X v) : (T.aux_sym_9569 q).aux_sym_9569 n z w x = T.aux_sym_9569 (n * q)
      (fun b => ((Equiv.curry _ _ Z).symm.trans (finProdFinEquiv.arrowCongr (.refl Z))) (z b))
      (fun b k => w b (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
      fun v k => x v (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
  simp only [AuxStruct302.aux_sym_9569]
  rw [← (finProdFinEquiv (m := n) (n := q)).prod_comp, Fintype.prod_prod_type]
  simp

end aux_sym_4249.AuxNs65.AuxNs2354
