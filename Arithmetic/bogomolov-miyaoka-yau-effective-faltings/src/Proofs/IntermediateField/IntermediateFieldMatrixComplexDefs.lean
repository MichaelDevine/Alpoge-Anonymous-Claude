import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixInjective
import Proofs.General.AuxModule65

noncomputable section

namespace aux_sym_5167.aux_sym_7037

open Module AuxNs6291 IntermediateField AuxNs5946 AuxNs6225 AuxNs6225.AuxStruct29 AuxNs6225.AuxNs96 IntermediateFieldMvpolyNs38
open AuxNs6225.aux_sym_170 (auxDef_245)
open scoped Classical

namespace AuxNs1044

structure aux_sym_5591 where
  (g n n₀ n₁ N s M : ℕ)

instance : AuxNs32 aux_sym_5591 := ⟨fun π => π.g + π.n + π.n₀ + π.n₁ + π.N + π.s + π.M⟩

theorem aux_sym_939 {P : Type} [AuxNs32 P] {ρ : P → aux_sym_5591} (h : AuxNs5212 ρ) : (AuxNs5212 fun π => (ρ π).g) ∧ (AuxNs5212 fun π => (ρ π).n) ∧
    (AuxNs5212 fun π => (ρ π).n₀) ∧ (AuxNs5212 fun π => (ρ π).n₁) ∧ (AuxNs5212 fun π => (ρ π).N) ∧ (AuxNs5212 fun π => (ρ π).s) ∧
    AuxNs5212 fun π => (ρ π).M := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact h.aux_lem_20965 fun π => by simp only [sz, id]; omega

theorem aux_le_lem_4215 {n₀ n₁ : ℕ} (w : aux_decl_303 n₀ n₁) : w.1 ≤ 2 * n₀ + n₁ + 2 := by
  have := w.2
  simp only [aux_decl_303, Finset.mem_insert, Finset.mem_singleton] at this
  omega

theorem aux_lem_19719 {P : Type} [AuxNs32 P] (n₀ n₁ : P → ℕ) : AuxNs1384 fun π => aux_decl_303 (n₀ π) (n₁ π) :=
  ⟨fun _ => inferInstance, (AuxNs5212.const 5).aux_sym_224 fun π => by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]; exact Finset.card_le_five⟩

theorem aux_lem_29340 {P : Type} [AuxNs32 P] {n₀ n₁ : P → ℕ} (h₀ : AuxNs5212 n₀) (h₁ : AuxNs5212 n₁)
    (w : ∀ π, aux_decl_303 (n₀ π) (n₁ π)) : AuxNs5212 fun π => (w π).1 :=
  AuxNs5212.aux_sym_224 (g := fun π => 2 * n₀ π + n₁ π + 2) (by fun_prop) fun π => aux_le_lem_4215 (w π)

theorem aux_lem_11016 {P : Type} [AuxNs32 P] {g n₀ n₁ : P → ℕ} (hg : AuxNs5212 g) (h₀ : AuxNs5212 n₀) (h₁ : AuxNs5212 n₁) :
    AuxNs1384 fun π => AuxNs5070 (g π) (n₀ π) (n₁ π) := by
  refine (aux_lem_19719 n₀ n₁).aux_decl_341 (.fin ?_)
  have := aux_lem_29340 (P := Σ π, aux_decl_303 (n₀ π) (n₁ π)) (h₀.comp (.aux_decl_341 .id')) (h₁.comp (.aux_decl_341 .id')) fun p => p.2
  exact ((AuxNs5212.const 2).mul this).aux_sym_60.mul (hg.comp (.aux_decl_341 .id')).aux_sym_60

abbrev aux_sym_384 (π : aux_sym_5591) : Type := Box π.n ⊕ Fin π.s ⊕ Fin π.M ⊕ AuxNs5070 π.g π.n₀ π.n₁ × Fin π.M

def AuxNs17 (π : aux_sym_5591) {k K : Type} [Field k] [Field K] [Algebra k K] (y : aux_sym_384 π → k) (X : Frame k K)
    (f : AuxNs5070 π.g π.n₀ π.n₁ → K) : Prop := auxDef_12222 π.N X (fun i => y (.inr (.inl i))) ∧ ∃ Q,
  auxDef_6023 X (fun i => y (.inr (.inl i))) π.N (fun j => y (.inr (.inr (.inl j)))) Q ∧
    ∀ t, y (.inr (.inr (.inr t))) = (Q t.2).val (f t.1)

def AuxNs5983 (π : aux_sym_5591) (y : aux_sym_384 π → ℂ) (C : AuxNs3853) : Prop := ∃ X e,
  AuxNs177 π.g π.n₀ π.n₁ π.N π.N C.z X (fun i => y (.inr (.inl i))) e ∧ AuxNs17 π y X fun j => e j.1 j.2

theorem of_complex_lem_224 (aux_sym_9502 : aux_decl_471) (wl : aux_decl_592) (Γ : AuxStruct121) (ρ : Γ.P → aux_sym_5591) (y : ∀ π, Γ.X π → aux_sym_384 (ρ π) → ℂ) (C)
    (h : AuxNs5212 ρ) (hy : AuxNs3301 Γ (fun π => aux_sym_384 (ρ π)) y) (hC : AuxNs4528 Γ C) :
    AuxNs111 Γ fun π x => AuxNs5983 (ρ π) (y π x) (C π x) := by
  obtain ⟨hg, -, h₀, h₁, hN, hs, hM⟩ := aux_sym_939 h
  refine wl.aux_sym_9617 (R := fun π x X f => AuxNs17 (ρ π) (y π x) X f) hC hs (aux_sym_60 hy fun _ i => .inr (.inl i)) hg h₀ h₁ hN
    fun Γ' τ X e hX he _ => ?_
  have p : aux_decl_755 Γ' (τ.aux_decl_235 C) X _ _ := ⟨hC.pull τ, hX, hs.comp τ.aux_sym_939, aux_sym_60 (hy.pull τ) fun _ i => .inr (.inl i)⟩
  refine aux_sym_9502.defs.and (wl.exact p (hN.comp τ.aux_sym_939)) (aux_sym_9502.pl.ex p.cur (.fin (hM.comp τ.aux_sym_939)) fun Γ'' υ Q hQ => ?_)
  have t := τ.aux_sym_939.comp υ.aux_sym_939
  have hy' := (hy.pull τ).pull υ
  exact aux_sym_9502.defs.and (aux_lem_21150 aux_sym_9502 wl (pull p υ) (hN.comp t) (hM.comp t) (aux_sym_60 hy' fun _ j => .inr (.inr (.inl j))) hQ)
    (aux_eq_lem_11022 aux_sym_9502 (p.cur.pull υ) (aux_lem_11016 (hg.comp t) (h₀.comp t) (h₁.comp t)) (.fin (hM.comp t))
      (aux_sym_60 hy' fun _ j => .inr (.inr (.inr j))) hQ (he.pull υ))

theorem aux_lem_21901 (aux_sym_4077 : AuxNs324) (π : aux_sym_5591) (C : AuxNs3853) : AuxNs397 .inl fun y => AuxNs5983 π y C := fun c => by
  obtain ⟨r1, r2⟩ := aux_sym_4077 ℂ C.K C.z π.g π.n₀ π.n₁ π.N π.s
  refine (r1.biUnion fun X _ => (r2 X).1.biUnion fun b _ => ((r2 X).2 b).biUnion fun f _ =>
    (aux_lem_169 (aux_sym_7090 X b π.N) π.M).image fun Q => (Sum.elim c (Sum.elim b (Sum.elim (fun j => (Q j).val X.x)
      fun t => (Q t.2).val (f t.1))) : aux_sym_384 π → ℂ)).mono ?_
  rintro y ⟨⟨X, e, h1, h2, Q, h3, h4⟩, rfl⟩
  obtain ⟨j, l, l', -, -, hx⟩ := h1.x
  refine Set.mem_biUnion (x := X) ⟨j, l, l', hx⟩ (Set.mem_biUnion h2 (Set.mem_biUnion ⟨e, h1, rfl⟩ ⟨Q, h3.1, ?_⟩))
  funext v
  rcases v with t | t | t | t
  exacts [rfl, rfl, (h3.2 t).symm, (h4 t).symm]

def aux_sym_10433 (π : aux_sym_5591) (τ : AuxNs147 (aux_sym_384 π)) : ℝ := ⨆ w : aux_decl_303 π.n₀ π.n₁,
  auxDef_245 τ.v (Matrix.of fun i j => τ.φ (.inr (.inr (.inr (⟨w, i⟩, j)))))
    (wt τ.v (fun i => τ.φ (.inr (.inl i))) (fun j => τ.φ (.inr (.inr (.inl j)))) w)

theorem aux_lem_18530 (aux_sym_9502 : aux_decl_471) (mm : matrixDef_182) (aux_sym_10673 : auxDef_3977) : aux_sym_87 aux_sym_384 aux_sym_10433 := by
  refine (aux_sym_9502.mon.many (aux_lem_19719 aux_sym_5591.n₀ aux_sym_5591.n₁) fun P _ ρ h w => ?_).1
  obtain ⟨hg, -, h₀, h₁, -, hs, hM⟩ := aux_sym_939 h
  have hw := aux_lem_29340 h₀ h₁ w
  exact (mm P (fun π => aux_sym_384 (ρ π)) (fun π => Fin (ρ π).M) (fun π => dim (ρ π).g (w π)) _ _
    (((AuxNs5212.const 2).mul hw).aux_sym_60.mul hg.aux_sym_60) (.fin hM) (fun P' _ υ _ j => aux_sym_9502.alg.atom _) fun P' _ υ t j =>
      aux_sym_10673 P' (fun π => aux_sym_384 (ρ (υ π))) _ _ (fun π => w (υ π)) (fun _ i => .inr (.inl i)) (fun _ i => .inr (.inr (.inl i)))
        j (hs.comp t) (hw.comp t)).2.1

theorem aux_sym_3679 (aux_sym_4070 : aux_sym_170.AuxNs263) (aux_sym_6979 : AuxNs395) {K : Type} [Field K] [Algebra aux_sym_7787 K] [AuxNs699 aux_sym_7787 K]
    {X : Frame aux_sym_7787 K} {s L w M r : ℕ} {b : Fin s → aux_sym_7787} {Q : Fin M → aux_sym_9762 aux_sym_7787 K} {f : Fin r → K} (hb : AuxNs364 X b)
    (hw : 0 < w) (hL : AuxNs3805 X s w L) (hQ : Set.range Q = aux_sym_7090 X b L) (hf : AuxNs146 X w f) {v : AbsoluteValue aux_sym_7787 ℝ}
    (aux_sym_6589 : IsNonarchimedean v) (hu : v (L.factorial : aux_sym_7787) = 1) {m : ℝ} (hm : 0 < m)
    (h : m * auxDef_245 v (aux_sym_5600 Q f) (wt v b (fun j => (Q j).val X.x) w) ≤ 1) : aux_sym_7087 v X b w f (-Real.log m) := by
  refine ⟨hf.2, fun c => ?_⟩
  obtain ⟨p1, -, p2⟩ := aux_sym_6979 aux_sym_7787 K X s b hb L w M Q r f hw hL hQ (AuxNs146.aux_sym_208 hf)
  have pos (j) : 0 < wt v b (fun j => (Q j).val X.x) w j := by
    obtain ⟨c, h, h'⟩ := (p2 v).1 j
    exact h' ▸ v.pos h
  have le : auxDef_245 v (aux_sym_5600 Q f) (wt v b (fun j => (Q j).val X.x) w) ≤ Real.exp (-Real.log m) := by
    rwa [Real.exp_neg, Real.exp_log hm, ← one_div, le_div_iff₀' hm]
  obtain ⟨d1, d2⟩ := (aux_sym_4070.aux_sym_3781 aux_sym_7787 (Fin M) _ v _ _ aux_sym_6589 fun j => ((p2 v).1 j).imp fun _ h => h.2).1
    (((aux_sym_4070.aux_sym_6674 aux_sym_7787 (Fin M) _ (aux_sym_5600 Q f)).2 v _ fun j => (pos j).le).2.2.2.2 (p1 hf.1) pos) c
  rw [(p2 v).2 aux_sym_6589 hu c]
  exact ⟨d1.trans (mul_le_mul_of_nonneg_right le (Real.iSup_nonneg fun j => mul_nonneg (v.nonneg _) (pos j).le)),
    d2.trans (mul_le_mul_of_nonneg_right le (Real.iSup_nonneg fun j => v.nonneg _))⟩

end AuxNs1044

open AuxNs1044 in
theorem aux_sym_5347 : auxDef_1325 := by
  intro ⟨k, _, aux_sym_2124, hp, aux_sym_4070, sp⟩ aux_sym_9502 wl aux_sym_4077 ⟨c, aux_sym_6077, aux_sym_4494⟩ en li mm aux_sym_10673
  have re := aux_sym_7686 k.aux_sym_5632 aux_sym_2124.aux_sym_3699
  have aux_sym_6979 := aux_lem_20349 k.aux_sym_5632 aux_sym_2124.aux_sym_8556 re (aux_lem_5027 k.aux_sym_5632 aux_sym_2124 re)
    (aux_lem_23599 k.aux_sym_5632 aux_sym_2124 aux_sym_2124.aux_sym_8986 (aux_lem_2065 aux_sym_2124.poly) re)
  have aux_sym_5026 := aux_lem_28764 sp (aux_lem_19644 aux_sym_4070.aux_sym_6674 (aux_lem_26790 k.aux_sym_5632 aux_sym_2124.aux_sym_3699 re) (aux_lem_24244 k.aux_sym_5632 aux_sym_2124 aux_sym_2124.aux_sym_8986 re))
    (aux_lem_29739 sp)
  obtain ⟨-, aux_sym_5630, -, -, -, aux_sym_7758, -⟩ := aux_sym_939 (P := aux_sym_5591) .id'
  obtain ⟨d, aux_sym_5344⟩ := aux_decl_403 aux_sym_9502 wl (V := aux_sym_384) aux_sym_5630 (fun _ => .inl) (fun _ t => t) AuxNs5983 (of_complex_lem_224 aux_sym_9502 wl) (aux_lem_21901 aux_sym_4077)
  obtain ⟨c₁, t₁, h₁⟩ := aux_sym_9502.height aux_sym_5591 aux_sym_384 _ _ _ (aux_lem_9109 aux_sym_5630) d aux_sym_5344 (fun π => Fin π.s)
    (fun π τ i => τ.φ (.inr (.inl i))) ⟨.fin aux_sym_7758, aux_sym_9502.alg.atom _⟩
  obtain ⟨c₂, t₂, h₂⟩ := aux_sym_9502.clear aux_sym_5591 aux_sym_384 _ _ _ (aux_lem_9109 aux_sym_5630) d aux_sym_5344 _ (aux_lem_18530 aux_sym_9502 mm aux_sym_10673)
  obtain ⟨B, aux_sym_1948, aux_sym_8287, hB⟩ := (t₁.aux_decl_221.aux_lem_30031 t₂.aux_lem_90).bound
  refine ⟨fun p => c p.2, fun p => B (p.1 + p.2.1 + p.2.2.1 + p.2.2.2 + c p.2 + c p.2 +
    c p.2 * c p.2 * (c p.2 + 1) * c p.2), by fun_prop, by fun_prop, fun g n n₀ n₁ hg h₀ h₁' =>
      ⟨_, _, rfl, rfl, Nat.cast_nonneg _, fun F K _ _ _ _ _ _ C hK => ?_⟩⟩
  obtain ⟨X, s, b, e, hex, hf⟩ := aux_sym_4494 K C.z C.G g n n₀ n₁ _ C.aux_sym_3472 hK hg h₀ h₁' le_rfl
  simp only
  set N := c (n, n₀, n₁)
  obtain ⟨M, hM, Q, hQ⟩ := en aux_sym_7787 K X s b hf.branch N
  obtain ⟨σ, C', j, X', h_step_34343, hz, hx, hl, hσ, hm, he⟩ := li K C.z X C.aux_sym_3472.1
  have hX : ∀ᶠ _ : Unit in (pure () : Ultrafilter Unit), X'.x = j X.x := .of_forall fun _ => hx
  let π : aux_sym_5591 := ⟨g, n, n₀, n₁, N, s, M⟩
  let y : aux_sym_384 π → aux_sym_7787 := Sum.elim (fun t => C.G.coeff (box t)) (Sum.elim b (Sum.elim (fun j => (Q j).val X.x)
    fun t => (Q t.2).val (e t.1.1 t.1.2)))
  obtain ⟨_, e1, e2, aux_sym_7858⟩ := ((aux_lem_29739 sp _ _ _ _ _ _ _ _ hl X (fun _ => X') _ hX hσ g n₀ n₁ N N C.z s b e hf).and
    ((eventually_eq_lem_30 sp hl hσ (X := fun _ => X') hX hQ).and (eventually_eq_lem_34 hσ (X := fun _ => X') hX Q))).exists
  have hR : ∃ C₁ : AuxNs3853, C₁.AuxNs6552 (2 * n) ∧ AuxNs400 (fun t => (σ ∘ y) (.inl t)) C₁.z ∧ AuxNs5983 π (σ ∘ y) C₁ :=
    ⟨C', (hm n _ (aux_decl_200 C.aux_sym_3472)).2, (hm n _ (aux_decl_200 C.aux_sym_3472)).1, X', fun w i => j (e w i), hz ▸ e1, he N s b hex,
      fun i => h_step_34343 (Q i), ⟨e2, fun i => (congrFun aux_sym_7858 i).symm⟩,
        fun t => (hσ.val (Q t.2) (e t.1.1 t.1.2)).exists.choose_spec.symm⟩
  obtain ⟨r1, r2⟩ := aux_sym_5026 n F K C g n₀ n₁ N N X s b e hf fun i => (hex i).imp_left fun ⟨m, _, h⟩ => ⟨m, h⟩
  obtain ⟨u1, aux_sym_8753⟩ := coeff_le_lem_28 hp C (box (n := n))
  have hc := hf.card
  have hA : (c₁ π : ℝ) + |c₂ π| ≤ B (g + n + n₀ + n₁ + N + N + N * N * (N + 1) * N) := by
    refine (le_abs_self _).trans ((hB π).trans (Nat.cast_le.2 (aux_sym_8287 ?_)))
    have : s * s * (N + 1) * aux_sym_377 X ≤ N * N * (N + 1) * N := by gcongr <;> omega
    show g + n + n₀ + n₁ + N + s + M ≤ _
    omega
  have le (A : ℝ) (hC : A ≤ c₁ π + |c₂ π|) : A * (ht (y ∘ .inl) + 1) ≤
      B (g + n + n₀ + n₁ + N + N + N * N * (N + 1) * N) * (C.H + 1) :=
    mul_le_mul (hC.trans hA) (add_le_add_left aux_sym_8753 1) (add_nonneg u1 zero_le_one) (Nat.cast_nonneg _)
  obtain ⟨m, m1, aux_sym_1112, aux_sym_9946⟩ := h₂ π σ y hR F fun t => C.rat _
  refine ⟨N, X, s, b, e, hf, hf.branch, hc, hf.ne, r1, r2,
    (h₁ π σ y .trivial hR).1.trans (le _ (le_add_of_nonneg_right (abs_nonneg _))), m, m1,
    aux_sym_1112.trans (mul_le_mul_of_nonneg_left (le _ ((le_abs_self _).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))))
      (Nat.cast_nonneg _)), fun v aux_sym_6589 hu w hw => ?_⟩
  have hw' := aux_le_lem_923 h₀ h₁' hw
  refine aux_sym_3679 aux_sym_4070 aux_sym_6979 hf.branch (by omega) (hf.aux_sym_3124.1.mono hw'.2) hQ (hf.basis w hw).1 aux_sym_6589 hu
    (v.pos (Nat.cast_ne_zero.2 m1)) (le_trans (mul_le_mul_of_nonneg_left ?_ (v.nonneg _)) (aux_sym_9946 v aux_sym_6589))
  exact le_ciSup (f := fun w : aux_decl_303 n₀ n₁ => auxDef_245 v (aux_sym_5600 Q (e w)) (wt v b (fun j => (Q j).val X.x) w))
    (Set.finite_range _).bddAbove ⟨w, hw⟩

end aux_sym_5167.aux_sym_7037
