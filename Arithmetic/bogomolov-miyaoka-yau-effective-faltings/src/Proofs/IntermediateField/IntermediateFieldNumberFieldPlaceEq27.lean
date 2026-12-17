import Proofs.Matrix.MatrixDetSubmodule27
import Proofs.General.AuxModule65

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs1402.AuxNs77

open Module AuxNs6291 aux_sym_170 AuxNs96 AuxStruct29 AuxNs5946 Filter IntermediateField NumberField
open scoped Classical

variable {g s M N : ℕ}

theorem AuxNs6173.eventually_eq_lem_2 (sp : AuxNs96.AuxNs263) {I : Type} {U : Ultrafilter I} {k₀ F₀ k : Type} {F : I → Type} [Field k₀]
    [Field F₀] [Algebra k₀ F₀] [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] [AuxNs699 k₀ F₀]
    [∀ i, AuxNs699 k (F i)] {φ : I → k₀ → k} {Φ : ∀ i, F₀ → F i} (hl : AuxNs6770 U φ Φ) {σ : ∀ i, aux_sym_9762 k₀ F₀ → aux_sym_9762 k (F i)}
    (hσ : aux_sym_2941 U φ Φ σ) {X : ∀ i, Frame k (F i)} {D : AuxNs6173 k₀ F₀ g s M} (hX : ∀ᶠ i in U, (X i).x = Φ i D.X.x)
    (h : D.aux_sym_7050 N) : ∀ᶠ i in U, (D.push (X i) (φ i) (Φ i) (σ i)).aux_sym_7050 N ∧
      (D.push (X i) (φ i) (Φ i) (σ i)).aux_sym_10417 = D.aux_sym_10417.map (φ i) := by
  have aux_sym_6762 (w) := (sp.aux_sym_4531 I U k₀ F₀ k F φ Φ hl D.X X σ hX hσ w).2 (h.aux_sym_2928 ▸ h.two)
  filter_upwards [aux_eq_lem_617 hσ D.Q D.f₁, aux_eq_lem_617 hσ D.Q D.f₂, aux_eq_lem_617 hσ D.Q D.p, aux_eq_lem_617 hσ D.Q fun j => D.X.D (D.p j),
    aux_eq_lem_617 hσ D.Q D.q, eventually_eq_lem_34 hσ hX D.Q, hX,
    eventually_all.mpr fun j => sp.deriv I U k₀ F₀ k F φ Φ hl D.X (fun i => (X i).D) (D.p j),
    (sp.canon I U k₀ F₀ k F φ Φ hl D.X X σ hX hσ).2.2, (sp.aux_sym_1088 I U k₀ F₀ k F φ Φ hl D.X X σ hX hσ s D.b).1,
    eventually_eq_lem_30 sp hl hσ hX h.aux_sym_7090, aux_lem_3395 sp hl hX, aux_sym_6762 1 (by omega) _ _ h.one, aux_sym_6762 2 (by omega) _ _ h.aux_sym_1413,
    aux_sym_6762 7 (by omega) _ _ h.p, aux_sym_6762 17 (by omega) _ _ h.q] with i h1 h2 h3 h4 h5 aux_sym_10106 h7 h_step_21241 h_step_256 h_step_42554 h_step_11541 h12 h13 h_step_24143 h_step_8262 h_step_17156
  simp only [← h7, (X i).hD, mul_one] at h_step_21241
  refine ⟨⟨h.two, h_step_256.trans h.aux_sym_2928, h_step_42554.mpr h.branch, h_step_11541, ?_, h13, h_step_24143, h_step_8262, h_step_17156⟩, ?_⟩
  · have := h.aux_sym_3124
    simp only [AuxNs3805, ← h12] at this
    exact this
  · simp only [AuxNs6173.aux_sym_10417, AuxNs6173.push, aux_sym_2427.map, h1, h2, h3, h5, aux_sym_10106, h_step_21241, h4]

def AuxNs4428 (Z : Finset aux_sym_7787) (y : AbsoluteValue aux_sym_7787 ℝ → ℝ) (V : ℝ) : Prop := AuxNs9.numberFieldDef_25 fun E _ _ _ =>
  ∀ T : Ext E, (∀ a ∈ Z, AuxStruct101 E a) → auxDef_241 T y ∧ T.aux_sym_134 y = finrank ℚ E * V

section aux_sym_10109

variable (aux_sym_7413 : aux_sym_170.AuxNs263) {I : Type} {U : Filter I} {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
  {φ : I → K → aux_sym_7787} {κ : Type} [Finite κ] {a : κ → K} (hφ : AuxNs5148 U (B := fun _ => aux_sym_7787) φ)
  (ha : Algebra.IsAlgebraic (adjoin ℚ (Set.range a)) K)
include aux_sym_7413 hφ ha

theorem eventually_exists_lem_3 {f : AuxNs147 K → ℝ} (hf : AuxNs3956 ⊤ f) : ∀ᶠ i in U, ∃ Z V, AuxNs4428 Z (fun v => f ⟨aux_sym_7787, φ i, v⟩) V := by
  obtain ⟨S, T, -, -, hS, hT, h⟩ := hf
  filter_upwards [aux_sym_7413.totals I U K φ κ a hφ ha S T hS hT _ h] with i hi
  exact ⟨(S ∪ T).image (φ i), _, fun E _ _ _ T' aux_sym_5944 => hi E T' fun c hc => aux_sym_5944 _ (Finset.mem_image_of_mem _ hc)⟩

theorem aux_sym_8785 (ad : ValuationNormNnrealStruct) (hp : AuxNs9.AuxNs1230) (aux_sym_6786 : finrankLogSumDef) {f₁ f₂ f₃ : AuxNs147 K → ℝ} (h₁ : AuxNs3956 ⊤ f₁)
    (h₂ : AuxNs3956 ⊤ f₂) (h₃ : AuxNs3956 ⊤ f₃) (n₁ n₂ n₃ : ℤ)
    (h : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t → ∀ i : K →+* Ω,
      0 ≤ n₁ * aux_sym_181 (fun b : aux_sym_3292 L t => f₁ ⟨Ω, i, aux_sym_7835 b.1⟩) + n₂ * aux_sym_181 (fun b : aux_sym_3292 L t => f₂ ⟨Ω, i, aux_sym_7835 b.1⟩) +
        n₃ * aux_sym_181 fun b : aux_sym_3292 L t => f₃ ⟨Ω, i, aux_sym_7835 b.1⟩) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ᶠ i in U, ∀ Z₁ Z₂ Z₃ V₁ V₂ V₃, AuxNs4428 Z₁ (fun v => f₁ ⟨aux_sym_7787, φ i, v⟩) V₁ →
      AuxNs4428 Z₂ (fun v => f₂ ⟨aux_sym_7787, φ i, v⟩) V₂ → AuxNs4428 Z₃ (fun v => f₃ ⟨aux_sym_7787, φ i, v⟩) V₃ →
        -(ε * ht (fun t => φ i (a t)) + C) ≤ n₁ * V₁ + n₂ * V₂ + n₃ * V₃ := by
  have tr := aux_sym_7413.trop K ⊤
  obtain ⟨C, Z, -, hC⟩ := aux_sym_7413.transfer I U K φ κ a hφ ha ⊤ _
    (tr.add _ _ (tr.add _ _ (tr.int _ n₁ h₁) (tr.int _ n₂ h₂)) (tr.int _ n₃ h₃)) (fun L Ω _ _ _ t hB i => by
      have m := (ad.mean L Ω t hB).fld_1035
      have aux_sym_2891 := (aux_sym_7413.aux_sym_5298 K L Ω t hB i).1 ⊤
      have e1 := m.add _ _ (aux_sym_2891 _ (tr.add _ _ (tr.int _ n₁ h₁) (tr.int _ n₂ h₂))) (aux_sym_2891 _ (tr.int _ n₃ h₃))
      have e2 := m.add _ _ (aux_sym_2891 _ (tr.int _ n₁ h₁)) (aux_sym_2891 _ (tr.int _ n₂ h₂))
      exact (h L Ω t hB i).trans_eq (e1.trans (congrArg₂ _ (e2.trans (congrArg₂ _ (m.smul n₁ _ (aux_sym_2891 _ h₁))
        (m.smul n₂ _ (aux_sym_2891 _ h₂)))) (m.smul n₃ _ (aux_sym_2891 _ h₃)))).symm) ε hε
  refine ⟨C, hC.mono fun i hi Z₁ Z₂ Z₃ V₁ V₂ V₃ a₁ a₂ a₃ => ?_⟩
  obtain ⟨E, _, _, _, T, hE, aux_sym_5944⟩ := aux_lem_23551 hp (Z.image (φ i) ∪ (Z₁ ∪ Z₂ ∪ Z₃))
  obtain ⟨-, s1, s2, -⟩ := aux_sym_6786 E T
  obtain ⟨b₁, c₁⟩ := a₁ E T fun x hx => aux_sym_5944 x (by simp [hx])
  obtain ⟨b₂, c₂⟩ := a₂ E T fun x hx => aux_sym_5944 x (by simp [hx])
  obtain ⟨b₃, c₃⟩ := a₃ E T fun x hx => aux_sym_5944 x (by simp [hx])
  have h1 := (hi E T fun c hc => aux_sym_5944 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hc))).2
  obtain ⟨d1, d2, -⟩ := s1 _ _ (s2 _ n₁ b₁).1 (s2 _ n₂ b₂).1
  rw [(s1 _ _ d1 (s2 _ n₃ b₃).1).2.1, d2, (s2 _ n₁ b₁).2, (s2 _ n₂ b₂).2, (s2 _ n₃ b₃).2, c₁, c₂, c₃] at h1
  exact le_of_mul_le_mul_left (by linarith) hE

end aux_sym_10109

theorem sum_le_of_number_field_place_lem {E : Type} [Field E] [NumberField E] [Algebra E aux_sym_7787] (T : Ext E)
    {y : AbsoluteValue aux_sym_7787 ℝ → ℝ} (h : auxDef_241 T y) (h0 : ∀ v, 0 ≤ y v) (S : Finset (FinitePlace E)) :
    ∑ v ∈ S, y (T.fin v) ≤ T.aux_sym_134 y := by
  rw [Ext.aux_sym_134, finsum_eq_sum_of_support_subset (s := S ∪ h.toFinset) _ fun v aux_sym_6589 =>
    Finset.mem_coe.mpr (Finset.mem_union_right _ ((Set.Finite.mem_toFinset h).mpr aux_sym_6589))]
  exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ => h0 _).trans
    (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (h0 _)))

def AuxStruct21 (g N : ℕ) {K : Type} [Field K] [Algebra aux_sym_7787 K] (X : Frame aux_sym_7787 K) (b : Fin s → aux_sym_7787) (A : ℝ) : Prop :=
  ∃ (V₁ V₂ V₃ : ℝ) (Z : Finset aux_sym_7787), aux_sym_6503 X b N 1 V₁ ∧ aux_sym_6503 X b N 2 V₂ ∧ 4 * (g - 1) * V₁ ≤ g * (V₂ - V₁) + A ∧
    (g - 1) * V₃ ≤ (2 * g + 1) * (V₂ - V₁) + A ∧ AuxNs9.numberFieldDef_25 fun E _ _ _ => ∀ (T : Ext E)
      (S : Finset (FinitePlace E)) (y : FinitePlace E → ℝ), (∀ a ∈ Z, AuxStruct101 E a) →
        (∀ v ∈ S, AuxNs397 g (T.fin v) X b N (y v)) → ∑ v ∈ S, y v ≤ finrank ℚ E * V₃

theorem AuxStruct21.mono {K : Type} [Field K] [Algebra aux_sym_7787 K] {X : Frame aux_sym_7787 K} {b : Fin s → aux_sym_7787} {A A' : ℝ}
    (h : AuxStruct21 g N X b A) (hA : A ≤ A') : AuxStruct21 g N X b A' := by
  obtain ⟨V₁, V₂, V₃, Z, h1, h2, h3, h4, h5⟩ := h
  exact ⟨V₁, V₂, V₃, Z, h1, h2, by linarith, by linarith, h5⟩

structure AuxNs230 (g n N s : ℕ) (A₀ : ℝ) : Type 1 where
  (F K : Type)
  [i₁ : Field F]
  [i₂ : Algebra F aux_sym_7787]
  [i₃ : Field K]
  [i₄ : Algebra aux_sym_7787 K]
  [i₅ : AuxNs699 aux_sym_7787 K]
  C : AuxNs1909 F K n
  X : Frame aux_sym_7787 K
  b : Fin s → aux_sym_7787
  e : ∀ w, Fin (dim g w) → K
  fixed : AuxNs177 g 2 2 N N C.z X b e
  hb : ht b ≤ A₀ * (C.H + 1)

attribute [instance] AuxNs230.i₁ AuxNs230.i₂ AuxNs230.i₃ AuxNs230.i₄ AuxNs230.i₅

variable {n : ℕ} {A₀ : ℝ}

def AuxNs230.a (c : AuxNs230 g n N s A₀) : (Fin (n + 1) × Fin (n + 1)) ⊕ Fin s → aux_sym_7787 :=
  Sum.elim (fun t => c.C.G.coeff (box t)) c.b

variable (k : AuxStruct41) (no : auxDef_12150) (aux_sym_2124 : Val.AuxNs263) (hp : AuxNs9.AuxNs1230) (aux_sym_7413 : aux_sym_170.AuxNs263) (sp : AuxNs96.AuxNs263)
  (h_step_53197 : auxDef_9735) (aux_sym_6817 : auxDef_11391) (aux_sym_8840 : AuxNs1902) (aux_sym_9982 : AuxNs73)
include k no aux_sym_2124 hp aux_sym_7413 sp h_step_53197 aux_sym_6817 aux_sym_8840 aux_sym_9982

theorem aux_lem_12 (U : Ultrafilter ℕ) (c : ℕ → AuxNs230 g n N s A₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ᶠ i in U, AuxStruct21 g (33 * N ^ 2) (c i).X (c i).b (ε * ht (c i).a + C) := by
  have re := aux_sym_7686 k.aux_sym_5632 aux_sym_2124.aux_sym_3699
  have aux_sym_6979 := aux_lem_20349 k.aux_sym_5632 aux_sym_2124.aux_sym_8556 re (aux_lem_5027 k.aux_sym_5632 aux_sym_2124 re)
    (aux_lem_23599 k.aux_sym_5632 aux_sym_2124 aux_sym_2124.aux_sym_8986 (aux_lem_2065 aux_sym_2124.poly) re)
  have aux_sym_6786 := aux_lem_28959 aux_sym_2124.aux_sym_8556 hp
  have aux_sym_10943 := aux_lem_12040 k.aux_sym_5632 aux_sym_2124.aux_sym_3699 aux_sym_7413.aux_sym_6674
  obtain ⟨k₀, F₀, _, _, _, _, _, φ, Φ, z₀, a₀, hl, -, hz, halg⟩ := sp.aux_sym_7923 ℕ U aux_sym_7787 (fun i => (c i).K)
    (fun i => (c i).C.z) (fun i => (c i).C.G) n _ (fun t i => (c i).a t) (fun i => (c i).C.aux_sym_3472) fun μ h0 h1 => by
      obtain ⟨t, rfl⟩ := aux_eq_lem_11249 μ h0 h1
      exact ⟨.inl t, fun _ => rfl⟩
  have : IsAlgClosed k₀ := AuxNs699.fld_78 F₀
  have he : ∀ᶠ i in U, (fun j => Φ i (z₀ j)) = (c i).C.z ∧ (fun j => φ i (a₀ (.inr j))) = (c i).b ∧
      (fun t => φ i (a₀ t)) = (c i).a := hz.mono fun i h => ⟨funext h.1, funext fun j => h.2 _, funext h.2⟩
  obtain ⟨X₀, e₀, hf, hx⟩ := aux_lem_33361 k.aux_sym_5632 sp (aux_lem_19644 aux_sym_7413.aux_sym_6674 (aux_lem_26790 k.aux_sym_5632 aux_sym_2124.aux_sym_3699 re)
    (aux_lem_24244 k.aux_sym_5632 aux_sym_2124 aux_sym_2124.aux_sym_8986 re)) ℕ U k₀ F₀ aux_sym_7787 _ φ Φ hl g 2 2 N N z₀ s (fun j => a₀ (.inr j))
    (fun i => (c i).X) (fun i => (c i).e) (he.mono fun i h => by rw [h.1, h.2.1]; exact (c i).fixed)
  obtain ⟨σ, hσ⟩ := sp.aux_sym_7738 ℕ U k₀ F₀ aux_sym_7787 _ φ Φ hl
  obtain ⟨M, Q, hQ⟩ := aux_lem_11596 k.aux_sym_5632 aux_sym_2124.aux_sym_3699 k₀ F₀ X₀ s _ hf.branch (33 * N ^ 2)
  obtain ⟨⟨f₁, h₁⟩, hw⟩ := aux_lem_44 sp X₀ hf.aux_sym_2928 hf.low.1
  obtain ⟨f₂, h₂⟩ := hw 2 le_rfl
  obtain ⟨p, h₇⟩ := hw 7 (by omega)
  obtain ⟨q, h_step_10071⟩ := hw 17 (by omega)
  let D : AuxNs6173 k₀ F₀ g s M := ⟨X₀, fun j => a₀ (.inr j), Q, f₁, f₂, p, q⟩
  have hD : D.aux_sym_7050 (33 * N ^ 2) := ⟨hf.low.1, hf.aux_sym_2928, hf.branch, hQ,
    le_trans (aux_lem_19692 hf.card 32).1 (by nlinarith [Nat.le_mul_self N]), h₁, h₂, h₇, h_step_10071⟩
  obtain ⟨t₁, t₂, t₃⟩ := D.aux_sym_10417.aux_lem_180 aux_sym_7413 (aux_lem_879 aux_sym_7413 (aux_lem_10065 aux_sym_7413))
  have base (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω) (hB : AuxNs311 L t) (i : k₀ →+* Ω) :
      ∃ (F : Type) (_ : Field F) (_ : Algebra Ω F) (_ : AuxNs699 Ω F) (D' : AuxNs6173 Ω F g s M), D'.aux_sym_7050 (33 * N ^ 2) ∧
        D'.aux_sym_10417 = D.aux_sym_10417.map i := by
    have := hB.closed
    obtain ⟨F', _, _, _, j, hl⟩ := (sp.extend k₀ F₀).1 Ω i
    obtain ⟨X, hX⟩ := sp.frames _ _ k₀ F₀ Ω _ _ _ hl D.X
    obtain ⟨σ, hσ⟩ := sp.aux_sym_7738 _ _ k₀ F₀ Ω _ _ _ hl
    obtain ⟨x, h⟩ := (AuxNs6173.eventually_eq_lem_2 sp hl hσ hX hD).exists
    exact ⟨F', _, _, inferInstance, _, h⟩
  obtain ⟨C₁, hC₁⟩ := aux_sym_8785 aux_sym_7413 hl.const halg k.fld_761 hp aux_sym_6786 t₁ t₂ t₃ (4 - 5 * g) g 0 (fun L Ω _ _ _ t hB i => by
    obtain ⟨F, _, _, _, D', h1, h2⟩ := base L Ω t hB i
    have := aux_sym_3431 k h_step_53197 aux_sym_7413 sp re aux_sym_6979 aux_sym_9982 hB h1 no (aux_lem_17219 k.fld_761 h_step_53197 aux_sym_7413 aux_sym_6979) aux_sym_6817
    rw [h2] at this
    exact (this ((aux_sym_7413.aux_sym_5298 k₀ L Ω t hB i).1 ⊤ _ t₃)).1) hε
  obtain ⟨C₂, hC₂⟩ := aux_sym_8785 aux_sym_7413 hl.const halg k.fld_761 hp aux_sym_6786 t₁ t₂ t₃ (-(2 * g + 1)) (2 * g + 1) (1 - g)
    (fun L Ω _ _ _ t hB i => by
      obtain ⟨F, _, _, _, D', h1, h2⟩ := base L Ω t hB i
      have := aux_sym_3431 k h_step_53197 aux_sym_7413 sp re aux_sym_6979 aux_sym_9982 hB h1 no (aux_lem_17219 k.fld_761 h_step_53197 aux_sym_7413 aux_sym_6979) aux_sym_6817
      rw [h2] at this
      exact (this ((aux_sym_7413.aux_sym_5298 k₀ L Ω t hB i).1 ⊤ _ t₃)).2) hε
  refine ⟨max C₁ C₂, ?_⟩
  filter_upwards [hC₁, hC₂, he, eventually_exists_lem_3 aux_sym_7413 hl.const halg t₁, eventually_exists_lem_3 aux_sym_7413 hl.const halg t₂, eventually_exists_lem_3 aux_sym_7413 hl.const halg t₃,
    AuxNs6173.eventually_eq_lem_2 sp hl hσ (D := D) (hx.mono fun _ h => h.1) hD]
    with i c1 c2 h ⟨Z₁, V₁, a₁⟩ ⟨Z₂, V₂, a₂⟩ ⟨Z₃, V₃, a₃⟩ ⟨ok, e⟩
  replace c1 := c1 _ _ _ _ _ _ a₁ a₂ a₃
  replace c2 := c2 _ _ _ _ _ _ a₁ a₂ a₃
  rw [h.2.2] at c1 c2
  push_cast at c1 c2
  simp only [← e] at a₁ a₂ a₃
  rw [← h.2.1]
  refine ⟨V₁, V₂, V₃, Z₃, ⟨_, _, Z₁, ok.one.1, ok.one.2, fun E _ _ _ T aux_sym_5944 => ?_⟩,
    ⟨_, _, Z₂, ok.aux_sym_1413.1, ok.aux_sym_1413.2, fun E _ _ _ T aux_sym_5944 => ?_⟩, by linarith [le_max_left C₁ C₂],
    by linarith [le_max_right C₁ C₂], fun E _ _ _ T S y aux_sym_5944 hy => ?_⟩
  · exact Eq.trans (congrArg _ (funext fun v => congrArg (fun x => -Real.log x) (aux_sym_10943 aux_sym_7787 _ _ s _ ok.branch _ 1 M _ _ _
      one_pos (ok.aux_sym_3124.mono (by omega)) ok.aux_sym_7090 (AuxNs146.aux_sym_208 ok.one) v))) (a₁ E T aux_sym_5944).2
  · exact Eq.trans (congrArg _ (funext fun v => congrArg (fun x => -Real.log x) (aux_sym_10943 aux_sym_7787 _ _ s _ ok.branch _ 2 M _ _ _
      two_pos (ok.aux_sym_3124.mono (by omega)) ok.aux_sym_7090 (AuxNs146.aux_sym_208 ok.aux_sym_1413) v))) (a₂ E T aux_sym_5944).2
  · exact (Finset.sum_le_sum fun v aux_sym_6589 => aux_le_lem_7716 k.aux_sym_5632 re aux_sym_6979 aux_sym_7413.aux_sym_6674 aux_sym_10943 sp aux_sym_8840 ok _ ((aux_sym_6786 E T).1 v) (hy v aux_sym_6589)).trans
      ((sum_le_of_number_field_place_lem T (a₃ E T aux_sym_5944).1 (fun _ => le_max_left _ _) S).trans_eq (a₃ E T aux_sym_5944).2)

theorem aux_sym_250 (hA : 0 ≤ A₀) {ε : ℝ} (hε : 0 < ε) (s : ℕ) :
    ∃ A : ℝ, ∀ c : AuxNs230 g n N s A₀, AuxStruct21 g (33 * N ^ 2) c.X c.b (ε * c.C.H + A) := by
  by_contra hc
  push Not at hc
  choose c hc using fun i : ℕ => hc (ε + i)
  set κ : ℝ := Fintype.card ((Fin (n + 1) × Fin (n + 1)) ⊕ Fin s) * (A₀ + 1) with hκ
  have h_step_18868 : 0 ≤ κ := by positivity
  obtain ⟨C, hC⟩ := aux_lem_12 k no aux_sym_2124 hp aux_sym_7413 sp h_step_53197 aux_sym_6817 aux_sym_8840 aux_sym_9982 (hyperfilter ℕ) c (ε := ε / (κ + 1)) (by positivity)
  obtain ⟨i, h1, h2⟩ := (hC.and (aux_lem_13779 C)).exists
  have h3 : 0 ≤ (c i).C.H := aux_sym_6339 hp _
  have h4 := aux_lem_10118 hp (aux_lem_28959 aux_sym_2124.aux_sym_8556 hp) _ (c i).a ((A₀ + 1) * ((c i).C.H + 1)) (by
    rintro (t | t)
    · exact ((aux_sym_7452 hp (fun t => (c i).C.G.coeff (box t)) t).trans (coeff_le_lem_28 hp (c i).C box).2).trans (by nlinarith)
    · exact ((aux_sym_7452 hp (c i).b t).trans (c i).hb).trans (by nlinarith))
  rw [← mul_assoc, ← hκ] at h4
  have h5 : ε / (κ + 1) * ht (c i).a ≤ ε * ((c i).C.H + 1) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left (h4.trans (by nlinarith)) hε.le
  exact hc i (h1.mono (by linarith))

theorem _root_.aux_sym_5167.AuxNs6225.AuxNs1402.aux_sym_864 : numberFieldFinrankFinsetDef_5 := by
  intro g n hg
  have re := aux_sym_7686 k.aux_sym_5632 aux_sym_2124.aux_sym_3699
  have aux_sym_1403 := aux_lem_19644 aux_sym_7413.aux_sym_6674 (aux_lem_26790 k.aux_sym_5632 aux_sym_2124.aux_sym_3699 re) (aux_lem_24244 k.aux_sym_5632 aux_sym_2124 aux_sym_2124.aux_sym_8986 re)
  obtain ⟨N, A₀, hA, hS⟩ := aux_sym_7159 hp aux_sym_7413 sp (aux_lem_21250 sp (aux_lem_28412 k.aux_sym_5632 k.fld_2115) aux_sym_1403) (aux_lem_29739 sp)
    (aux_lem_28764 sp aux_sym_1403 (aux_lem_29739 sp)) (aux_sym_5008 aux_sym_7413 sp (aux_lem_20349 k.aux_sym_5632 aux_sym_2124.aux_sym_8556 re (aux_lem_5027 k.aux_sym_5632 aux_sym_2124 re)
      (aux_lem_23599 k.aux_sym_5632 aux_sym_2124 aux_sym_2124.aux_sym_8986 (aux_lem_2065 aux_sym_2124.poly) re)) (aux_lem_11596 k.aux_sym_5632 aux_sym_2124.aux_sym_3699)
      (aux_lem_879 aux_sym_7413 (aux_lem_10065 aux_sym_7413)) (aux_lem_29739 sp)) g n 2 2 hg le_rfl le_rfl
  refine ⟨N, A₀, fun ε hε => ?_⟩
  choose A h using aux_sym_250 (g := g) (n := n) (N := N) k no aux_sym_2124 hp aux_sym_7413 sp h_step_53197 aux_sym_6817 aux_sym_8840 aux_sym_9982 hA hε
  obtain ⟨B, hB⟩ := ((Set.finite_Iic N).image A).bddAbove
  refine ⟨B, fun F K _ _ _ _ _ _ C hK => ?_⟩
  obtain ⟨L, X, s, b, e, hf, aux_sym_10448⟩ := hS F K C hK
  obtain ⟨V₁, V₂, V₃, Z, h1, h2, h3, h4, h5⟩ := (h s ⟨F, K, C, X, b, e, hf.top, aux_sym_10448.height⟩).mono
    (add_le_add_right (hB ⟨s, le_of_add_le_right aux_sym_10448.card, rfl⟩) _)
  refine ⟨X, s, b, V₁, V₂, Z, ⟨aux_sym_10448.branch, ⟨aux_sym_10448.branch.inj, aux_sym_10448.ne, aux_sym_10448.aux_sym_940⟩, aux_sym_10448.rat.1, aux_sym_10448.card⟩, aux_sym_10448.height, h1, h2,
    by simpa [add_assoc] using h3, fun E _ _ _ T S y aux_sym_5944 hy => ?_⟩
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast hg
  refine (mul_le_mul_of_nonneg_left (h5 E T S y aux_sym_5944 hy) (by linarith)).trans ?_
  rw [mul_left_comm, add_assoc]
  exact mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)

end aux_sym_5167.AuxNs6225.AuxNs1402.AuxNs77
