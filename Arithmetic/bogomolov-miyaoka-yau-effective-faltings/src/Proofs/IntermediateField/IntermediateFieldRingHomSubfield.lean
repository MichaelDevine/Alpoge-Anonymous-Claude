import Proofs.IntermediateField.IntermediateFieldMatrixSubmodule12

noncomputable section

namespace aux_sym_5167.aux_sym_7037

open Module AuxNs6291 IntermediateField AuxNs5946 AuxNs6225 AuxNs6225.AuxStruct29 AuxNs6225.AuxNs96 IntermediateFieldMvpolyNs38 AuxNs6225.AuxNs1402.AuxNs77
open AuxNs6225.aux_sym_170 (aux_sym_7835)
open scoped Classical

namespace AuxNs1238

def complexDef_598 (π : aux_sym_5591) (y : aux_sym_384 π → ℂ) : Prop :=
  ∃ C : AuxNs3853, C.AuxNs6552 (2 * π.n) ∧ AuxNs400 (fun t => y (.inl (.inl t))) C.z ∧ AuxNs5983 π y C

theorem aux_decl_264 (aux_sym_7413 : aux_sym_170.AuxNs263) {g s M : ℕ} (z : aux_sym_2427 aux_sym_7787 g s M) : (∃ Z V, AuxNs4428 Z (fun v => z.aux_sym_3360 v) V) ∧
    (∃ Z V, AuxNs4428 Z (fun v => z.aux_sym_5474 v) V) ∧ ∃ Z V, AuxNs4428 Z (fun v => z.aux_sym_204 v) V := by
  obtain ⟨t₁, t₂, t₃⟩ := z.aux_lem_180 aux_sym_7413 (aux_lem_879 aux_sym_7413 (aux_lem_10065 aux_sym_7413))
  have h {f} (hf : aux_sym_170.AuxNs3956 ⊤ f) := (eventually_exists_lem_3 aux_sym_7413 (U := pure ()) (φ := fun _ => RingHom.id aux_sym_7787) (a := Empty.elim)
    (AuxNs5148.of_ring_hom_filter_lem _ (B := fun _ => aux_sym_7787) fun _ => RingHom.id aux_sym_7787)
    (have := AlgebraicClosure.isAlgebraic ℚ; Algebra.IsAlgebraic.tower_top (K := ℚ) _) hf).exists.choose_spec
  exact ⟨h t₁, h t₂, h t₃⟩

theorem le (aux_sym_9748 : AuxStruct3) (aux_sym_9502 : aux_decl_471) (wl : aux_decl_592) (aux_sym_4077 : AuxNs324) (tt : auxDef_13817) (aux_sym_6979 : AuxNs395) (n₁ n₂ n₃ : ℕ → ℤ)
    (t₁ : AuxNs5212 fun g => (n₁ g : ℝ)) (t₂ : AuxNs5212 fun g => (n₂ g : ℝ)) (t₃ : AuxNs5212 fun g => (n₃ g : ℝ))
    (h : ∀ (L : Subfield ℂ) (t : ℂ), AuxNs311 L t → ∀ (g s M N : ℕ) (C : AuxNs3853) (D : AuxNs6173 ℂ C.K g s M), D.aux_sym_7050 N →
      AuxNs46 (fun β : aux_sym_3292 L t => D.aux_sym_10417.aux_sym_204 (aux_sym_7835 β.1)) → 0 ≤ n₁ g * aux_sym_181 (fun β : aux_sym_3292 L t => D.aux_sym_10417.aux_sym_3360 (aux_sym_7835 β.1)) +
        n₂ g * aux_sym_181 (fun β : aux_sym_3292 L t => D.aux_sym_10417.aux_sym_5474 (aux_sym_7835 β.1)) + n₃ g * aux_sym_181 fun β : aux_sym_3292 L t => D.aux_sym_10417.aux_sym_204 (aux_sym_7835 β.1)) :
    ∃ C : aux_sym_5591 → ℝ, AuxNs5212 C ∧ ∀ π, 0 < π.ε → ∀ (σ : aux_sym_7787 →+* ℂ) (y : aux_sym_384 π → aux_sym_7787), complexDef_598 π (σ ∘ y) →
      ∀ Z₁ Z₂ Z₃ V₁ V₂ V₃, AuxNs4428 Z₁ (fun v => ((aux_decl_51 π).map y).aux_sym_3360 v) V₁ →
        AuxNs4428 Z₂ (fun v => ((aux_decl_51 π).map y).aux_sym_5474 v) V₂ → AuxNs4428 Z₃ (fun v => ((aux_decl_51 π).map y).aux_sym_204 v) V₃ →
          -(π.ε * ht (y ∘ .inl) + C π) ≤ n₁ π.g * V₁ + n₂ π.g * V₂ + n₃ π.g * V₃ := by
  obtain ⟨k, -, aux_sym_2124, hp, aux_sym_7413, -⟩ := aux_sym_9748
  obtain ⟨tg, aux_sym_5630, -, aux_sym_7758, aux_sym_4872, h_step_22221⟩ := aux_sym_939 (P := aux_sym_5591) .id'
  obtain ⟨d, aux_sym_5344⟩ := aux_decl_403 aux_sym_9502 wl (V := aux_sym_384) aux_sym_5630 (fun _ => .inl) (fun _ => .inl) AuxNs5983 (of_complex_lem_224 aux_sym_9502 wl) (aux_lem_21901 aux_sym_6979 aux_sym_4077)
  obtain ⟨u₁, aux_sym_2424, u₃⟩ := tt aux_sym_5591 aux_sym_384 _ _ _ aux_decl_51 tg aux_sym_7758 aux_sym_4872
  have aux_sym_10448 {f} (hf : AuxNs3956 aux_sym_384 f) {n : ℕ → ℤ} (t : AuxNs5212 fun g => (n g : ℝ)) : AuxNs3956 aux_sym_384 fun π τ => n π.g * f π τ :=
    aux_sym_9502.trop.smul (fun _ => 1) hf (t.comp tg) (.const 1) fun π => ⟨one_ne_zero, n π.g, by simp⟩
  obtain ⟨C, aux_sym_2812, hC⟩ := aux_sym_9502.transfer aux_sym_5591 aux_sym_384 _ _ _ ((aux_lem_9109 aux_sym_5630).aux_sym_39 (.fin aux_sym_7758)) d aux_sym_5344 _ aux_sym_5591.ε
    (aux_sym_9502.trop.add (aux_sym_9502.trop.add (aux_sym_10448 u₁ t₁) (aux_sym_10448 aux_sym_2424 t₂)) (aux_sym_10448 u₃ t₃)) h_step_22221
  refine ⟨C, aux_sym_2812, fun π hε σ y hy Z₁ Z₂ Z₃ V₁ V₂ V₃ a₁ a₂ a₃ => ?_⟩
  obtain ⟨E, _, _, _, T, hE, aux_sym_5944⟩ := aux_lem_23551 hp (Finset.univ.image y ∪ (Z₁ ∪ Z₂ ∪ Z₃))
  obtain ⟨-, s1, s2, -⟩ := aux_lem_28959 aux_sym_2124.aux_sym_8556 hp E T
  obtain ⟨b₁, c₁⟩ := a₁ E T fun x hx => aux_sym_5944 x (by simp [hx])
  obtain ⟨b₂, c₂⟩ := a₂ E T fun x hx => aux_sym_5944 x (by simp [hx])
  obtain ⟨b₃, c₃⟩ := a₃ E T fun x hx => aux_sym_5944 x (by simp [hx])
  have h1 := (hC π hε (fun L t hB x ⟨C, _, _, X, e, hf, Q, hQ⟩ => by
    obtain ⟨D, ok, e, -⟩ := hQ.aux_sym_6944 hf
    obtain ⟨h₁, h₂, h₃⟩ := D.aux_sym_10417.aux_lem_180 aux_sym_7413 (aux_lem_879 aux_sym_7413 (aux_lem_10065 aux_sym_7413))
    have tr := aux_sym_7413.trop ℂ ⊤
    have m := (k.fld_761.mean L ℂ t hB).fld_1035
    have aux_sym_2891 := (aux_sym_7413.aux_sym_5298 ℂ L ℂ t hB (RingHom.id ℂ)).1 ⊤
    have e1 := m.add _ _ (aux_sym_2891 _ (tr.add _ _ (tr.int _ (n₁ π.g) h₁) (tr.int _ (n₂ π.g) h₂))) (aux_sym_2891 _ (tr.int _ (n₃ π.g) h₃))
    have e2 := m.add _ _ (aux_sym_2891 _ (tr.int _ (n₁ π.g) h₁)) (aux_sym_2891 _ (tr.int _ (n₂ π.g) h₂))
    simp only [e]
    exact (h L t hB _ _ _ _ C D ok (aux_sym_2891 _ h₃)).trans_eq (e1.trans (congrArg₂ _ (e2.trans (congrArg₂ _
      (m.smul (n₁ π.g) _ (aux_sym_2891 _ h₁)) (m.smul (n₂ π.g) _ (aux_sym_2891 _ h₂)))) (m.smul (n₃ π.g) _ (aux_sym_2891 _ h₃)))).symm) σ y hy E T
    fun c => aux_sym_5944 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ c)))).2
  obtain ⟨d1, d2, -⟩ := s1 _ _ (s2 _ (n₁ π.g) b₁).1 (s2 _ (n₂ π.g) b₂).1
  rw [(s1 _ _ d1 (s2 _ (n₃ π.g) b₃).1).2.1, d2, (s2 _ (n₁ π.g) b₁).2, (s2 _ (n₂ π.g) b₂).2, (s2 _ (n₃ π.g) b₃).2,
    c₁, c₂, c₃] at h1
  exact le_of_mul_le_mul_left (by linarith) hE

theorem aux_sym_249 (aux_sym_9748 : AuxStruct3) (aux_sym_9502 : aux_decl_471) (h_step_53197 : auxDef_9735) (aux_sym_6817 : AuxNs1402.auxDef_11391) (aux_sym_8840 : AuxNs1402.AuxNs1902) (aux_sym_9982 : AuxNs1402.AuxNs73) (wl : aux_decl_592)
    (aux_sym_4077 : AuxNs324) (en : auxDef_12389) (li : Lift) (tt : auxDef_13817) : ∃ B : ℕ → ℕ, AuxNs5212 B ∧ ∀ (g n N s : ℕ) (A₀ ε : ℝ), 0 < ε →
      ∀ c : AuxNs230 g n N s A₀, AuxStruct21 g (33 * N ^ 2) c.X c.b
        (ε * ht c.a + B (g + n + N + N + N * N * (33 * N ^ 2 + 1) * N + sz ε⁻¹)) := by
  have ⟨k, no, aux_sym_2124, hp, aux_sym_7413, sp⟩ := aux_sym_9748
  have re := aux_sym_7686 k.aux_sym_5632 aux_sym_2124.aux_sym_3699
  have aux_sym_6979 := aux_lem_20349 k.aux_sym_5632 aux_sym_2124.aux_sym_8556 re (aux_lem_5027 k.aux_sym_5632 aux_sym_2124 re)
    (aux_lem_23599 k.aux_sym_5632 aux_sym_2124 aux_sym_2124.aux_sym_8986 (aux_lem_2065 aux_sym_2124.poly) re)
  have aux_sym_6786 := aux_lem_28959 aux_sym_2124.aux_sym_8556 hp
  have aux_sym_10943 := aux_lem_12040 k.aux_sym_5632 aux_sym_2124.aux_sym_3699 aux_sym_7413.aux_sym_6674
  obtain ⟨C₁, t₁, h₁⟩ := le aux_sym_9748 aux_sym_9502 wl aux_sym_4077 tt aux_sym_6979 (fun g => 4 - 5 * g) (fun g => g) (fun _ => 0)
    (by push_cast; fun_prop) (by push_cast; fun_prop) (.const _) fun L t hB g s M N C D ok aux_sym_2891 =>
      (aux_sym_3431 k h_step_53197 aux_sym_7413 sp re aux_sym_6979 aux_sym_9982 hB ok no (aux_lem_17219 k.fld_761 h_step_53197 aux_sym_7413 aux_sym_6979) aux_sym_6817 aux_sym_2891).1
  obtain ⟨C₂, t₂, h₂⟩ := le aux_sym_9748 aux_sym_9502 wl aux_sym_4077 tt aux_sym_6979 (fun g => -(2 * g + 1)) (fun g => 2 * g + 1) (fun g => 1 - g)
    (by push_cast; fun_prop) (by push_cast; fun_prop) (by push_cast; fun_prop) fun L t hB g s M N C D ok aux_sym_2891 =>
      (aux_sym_3431 k h_step_53197 aux_sym_7413 sp re aux_sym_6979 aux_sym_9982 hB ok no (aux_lem_17219 k.fld_761 h_step_53197 aux_sym_7413 aux_sym_6979) aux_sym_6817 aux_sym_2891).2
  obtain ⟨B, aux_sym_1948, aux_sym_8287, hB⟩ := (t₁.aux_lem_18262 t₂).bound
  refine ⟨B, aux_sym_1948, fun g n N s A₀ ε hε c => ?_⟩
  have hf := c.fixed
  have aux_sym_4494 := aux_sym_3124 hf.card
  obtain ⟨M, hM, Q, hQ⟩ := en aux_sym_7787 c.K c.X s c.b hf.branch (33 * N ^ 2)
  obtain ⟨⟨_, b₁⟩, hw⟩ := aux_lem_44 sp c.X hf.aux_sym_2928 hf.low.1
  have nm := aux_lem_26300 aux_sym_7413.aux_sym_6674 aux_sym_6979
  obtain ⟨σ₁, A₁, f₁, d₁⟩ := aux_lem_11435 hf.branch one_pos (aux_sym_4494.mono (by omega)) hQ nm b₁
  obtain ⟨σ₂, A₂, f₂, d₂⟩ := aux_lem_11435 hf.branch two_pos (aux_sym_4494.mono (by omega)) hQ nm (hw 2 le_rfl).choose_spec
  obtain ⟨σ₃, A₃, f₃, d₃⟩ := aux_lem_11435 hf.branch (by omega) (aux_sym_4494.mono (by omega)) hQ nm (hw 7 (by omega)).choose_spec
  obtain ⟨σ₄, A₄, f₄, h_step_25487⟩ := aux_lem_11435 hf.branch (by omega) (aux_sym_4494.mono (by omega)) hQ nm (hw 17 (by omega)).choose_spec
  let π : aux_sym_5591 := ⟨g, n, N, s, M, ε, σ₁, σ₂, σ₃, σ₄⟩
  let y : aux_sym_384 π → aux_sym_7787 :=
    Sum.elim c.a (Sum.elim (fun j => (Q j).val c.X.x) (Sum.elim (Sum.elim A₁ A₂) (Sum.elim A₃ A₄)))
  obtain ⟨σ, C', j, X', h_step_34343, hz, hx, hl, hσ, hm, -⟩ := li c.K c.C.z c.X c.C.aux_sym_3472.1
  have hX : ∀ᶠ _ : Unit in (pure () : Ultrafilter Unit), X'.x = j c.X.x := .of_forall fun _ => hx
  obtain ⟨_, e1, e2, aux_sym_7858⟩ := ((aux_lem_29739 sp _ _ _ _ _ _ _ _ hl c.X (fun _ => X') _ hX hσ g 2 2 N N c.C.z s c.b c.e hf).and
    ((eventually_eq_lem_30 sp hl hσ (X := fun _ => X') hX hQ).and (eventually_eq_lem_34 hσ (X := fun _ => X') hX Q))).exists
  have hg : 2 ≤ aux_sym_2928 aux_sym_7787 c.K := hf.low.1.trans_eq hf.aux_sym_2928.symm
  have hR : complexDef_598 π (σ ∘ y) := ⟨C', (hm n _ (aux_decl_200 c.C.aux_sym_3472)).2, (hm n _ (aux_decl_200 c.C.aux_sym_3472)).1, X',
    fun w i => j (c.e w i), hz ▸ e1, fun i => h_step_34343 (Q i), ⟨e2, fun i => (congrFun aux_sym_7858 i).symm⟩,
    ⟨_, d₁.lift one_pos sp hx hl hσ hg⟩, ⟨_, d₂.lift two_pos sp hx hl hσ hg⟩, ⟨_, d₃.lift (by omega) sp hx hl hσ hg⟩,
    _, h_step_25487.lift (by omega) sp hx hl hσ hg⟩
  obtain ⟨D, ok, e, aux_sym_4936⟩ := AuxNs17.aux_sym_6944 (π := π) (y := y) hf ⟨⟨hQ, fun _ => rfl⟩, ⟨_, d₁⟩, ⟨_, d₂⟩, ⟨_, d₃⟩, _, h_step_25487⟩
  obtain ⟨⟨Z₁, V₁, a₁⟩, ⟨Z₂, V₂, a₂⟩, Z₃, V₃, a₃⟩ := aux_decl_264 aux_sym_7413 ((aux_decl_51 π).map y)
  have c1 : -(ε * ht c.a + C₁ π) ≤ (4 - 5 * g : ℤ) * V₁ + (g : ℤ) * V₂ + (0 : ℤ) * V₃ :=
    h₁ π hε σ y hR _ _ _ _ _ _ a₁ a₂ a₃
  have c2 : -(ε * ht c.a + C₂ π) ≤ (-(2 * g + 1) : ℤ) * V₁ + (2 * g + 1 : ℤ) * V₂ + (1 - g : ℤ) * V₃ :=
    h₂ π hε σ y hR _ _ _ _ _ _ a₁ a₂ a₃
  push_cast at c1 c2
  have hA : max (C₁ π) (C₂ π) ≤ B (g + n + N + N + N * N * (33 * N ^ 2 + 1) * N + sz ε⁻¹) := by
    refine (le_abs_self _).trans ((hB π).trans (Nat.cast_le.2 (aux_sym_8287 ?_)))
    have hc := hf.card
    have : s * s * (33 * N ^ 2 + 1) * aux_sym_377 c.X ≤ N * N * (33 * N ^ 2 + 1) * N := by gcongr <;> omega
    show g + n + N + s + M + sz ε⁻¹ ≤ _
    omega
  rw [e] at a₁ a₂ a₃
  rw [← aux_sym_4936, show c.b = D.b from congrArg aux_sym_2427.b e]
  refine ⟨V₁, V₂, V₃, Z₃, ⟨_, _, Z₁, ok.one.1, ok.one.2, fun E _ _ _ T aux_sym_5944 => ?_⟩,
    ⟨_, _, Z₂, ok.aux_sym_1413.1, ok.aux_sym_1413.2, fun E _ _ _ T aux_sym_5944 => ?_⟩, by linarith [le_max_left (C₁ π) (C₂ π)],
    by linarith [le_max_right (C₁ π) (C₂ π)], fun E _ _ _ T S y aux_sym_5944 hy => ?_⟩
  · exact Eq.trans (congrArg _ (funext fun v => congrArg (fun x => -Real.log x) (aux_sym_10943 aux_sym_7787 _ _ s _ ok.branch _ 1 M _ _ _
      one_pos (ok.aux_sym_3124.mono (by omega)) ok.aux_sym_7090 (AuxNs146.aux_sym_208 ok.one) v))) (a₁ E T aux_sym_5944).2
  · exact Eq.trans (congrArg _ (funext fun v => congrArg (fun x => -Real.log x) (aux_sym_10943 aux_sym_7787 _ _ s _ ok.branch _ 2 M _ _ _
      two_pos (ok.aux_sym_3124.mono (by omega)) ok.aux_sym_7090 (AuxNs146.aux_sym_208 ok.aux_sym_1413) v))) (a₂ E T aux_sym_5944).2
  · exact (Finset.sum_le_sum fun v aux_sym_6589 => aux_le_lem_7716 k.aux_sym_5632 re aux_sym_6979 aux_sym_7413.aux_sym_6674 aux_sym_10943 sp aux_sym_8840 ok _ ((aux_sym_6786 E T).1 v) (hy v aux_sym_6589)).trans
      ((sum_le_of_number_field_place_lem T (a₃ E T aux_sym_5944).1 (fun _ => le_max_left _ _) S).trans_eq (a₃ E T aux_sym_5944).2)

end AuxNs1238

theorem aux_sym_5604 : auxDef_11564 := by
  intro aux_sym_9748 aux_sym_9502 h_step_53197 aux_sym_6817 aux_sym_8840 aux_sym_9982 wl aux_sym_4077 en li tt ⟨c, c₀, aux_sym_6077, t₀, hS⟩
  obtain ⟨B, aux_sym_1948, hB⟩ := AuxNs1238.aux_sym_249 aux_sym_9748 aux_sym_9502 h_step_53197 aux_sym_6817 aux_sym_8840 aux_sym_9982 wl aux_sym_4077 en li tt
  have hp := aux_sym_9748.place
  have aux_sym_1530 : AuxNs5212 fun p : ℕ × ℕ × AuxNs4607 => p.2.2.val⁻¹ := .aux_lem_8761 (by fun_prop)
  refine ⟨fun p => c (p.1, p.2, 2, 2), fun p => c₀ (p.1, p.2, 2, 2), fun p => p.2.2.val + B (p.1 + p.2.1 +
    c (p.1, p.2.1, 2, 2) + c (p.1, p.2.1, 2, 2) + c (p.1, p.2.1, 2, 2) * c (p.1, p.2.1, 2, 2) *
      (33 * c (p.1, p.2.1, 2, 2) ^ 2 + 1) * c (p.1, p.2.1, 2, 2) + sz (((((p.2.1 + 1) * (p.2.1 + 1) +
        c (p.1, p.2.1, 2, 2) : ℕ) : ℝ) * (c₀ (p.1, p.2.1, 2, 2) + 1) + 1) * p.2.2.val⁻¹)), by fun_prop, by fun_prop,
    AuxNs5212.aux_lem_30031 (by fun_prop) (aux_sym_1948.comp (AuxNs5212.add (by fun_prop) (AuxNs5212.aux_lem_9962 (by fun_prop) aux_sym_1530).size)).aux_decl_221,
    fun g n hg => ?_⟩
  obtain ⟨N, A₀, hN, h₀, hA, hS⟩ := hS g n 2 2 hg le_rfl le_rfl
  refine ⟨N, A₀, hN, h₀, fun ε hε => ⟨_, rfl, fun F K _ _ _ _ _ _ C hK => ?_⟩⟩
  simp only [← hN, ← h₀]
  obtain ⟨L, X, s, b, e, hf, aux_sym_10448⟩ := hS F K C hK
  set κ : ℝ := (((n + 1) * (n + 1) + N : ℕ) : ℝ) * (A₀ + 1) with hκ
  have h_step_18868 : 0 ≤ κ := by positivity
  let z : AuxNs230 g n N s A₀ := ⟨F, K, C, X, b, e, hf.top, aux_sym_10448.height⟩
  have h1 := hB g n N s A₀ (ε / (κ + 1)) (by positivity) z
  rw [inv_div, div_eq_mul_inv (κ + 1)] at h1
  have h3 : 0 ≤ C.H := aux_sym_6339 hp _
  have h4 := aux_lem_10118 hp (aux_lem_28959 aux_sym_9748.val.aux_sym_8556 hp) _ z.a ((A₀ + 1) * (C.H + 1)) (by
    rintro (t | t)
    · exact ((aux_sym_7452 hp (fun t => C.G.coeff (box t)) t).trans (coeff_le_lem_28 hp C box).2).trans (by nlinarith)
    · exact ((aux_sym_7452 hp b t).trans aux_sym_10448.height).trans (by nlinarith))
  replace h4 : ht z.a ≤ κ * (C.H + 1) := by
    rw [hκ, mul_assoc]
    refine h4.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (by positivity))
    simpa using le_of_add_le_right aux_sym_10448.card
  have h5 : ε / (κ + 1) * ht z.a ≤ ε * (C.H + 1) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left (h4.trans (by nlinarith)) hε.le
  obtain ⟨V₁, V₂, V₃, Z, h1, h2, h3, h4, h5⟩ := h1.mono (add_le_add_left h5 _)
  refine ⟨X, s, b, V₁, V₂, Z, ⟨aux_sym_10448.branch, ⟨aux_sym_10448.branch.inj, aux_sym_10448.ne, aux_sym_10448.aux_sym_940⟩, aux_sym_10448.rat.1, aux_sym_10448.card⟩, aux_sym_10448.height, h1, h2,
    by linarith, fun E _ _ _ T S y aux_sym_5944 hy => ?_⟩
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast hg
  refine (mul_le_mul_of_nonneg_left (h5 E T S y aux_sym_5944 hy) (by linarith)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

end aux_sym_5167.aux_sym_7037
