import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly71
import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHomMem3

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxStruct29.aux_sym_4585

open Module AuxNs6291 IntermediateField aux_sym_170 AuxNs96 Filter AuxNs5946 Val
open scoped Classical NNReal

open NumberField

structure AuxNs230 (g n n₀ n₁ N L₁ J m s r n' : ℕ) (A₀ : ℝ) (p : Fin n' → MvPolynomial (Fin s) ℤ) : Type 1 where
  (F K E : Type)
  [i₁ : Field F]
  [i₂ : Algebra F aux_sym_7787]
  [i₃ : Field K]
  [i₄ : Algebra aux_sym_7787 K]
  [i₅ : AuxNs699 aux_sym_7787 K]
  [i₆ : Field E]
  [i₇ : NumberField E]
  [h_step_30932 : Algebra E aux_sym_7787]
  C : AuxNs1909 F K n
  X : Frame aux_sym_7787 K
  b : Fin s → aux_sym_7787
  e : ∀ w, Fin (dim g w) → K
  u : Fin r → Fin s → aux_sym_7787
  T : Ext E
  c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) aux_sym_7787
  q : Fin g → aux_sym_7787
  (h V y l : ℝ)
  fixed : AuxNs177 g n₀ n₁ N N C.z X b e
  hb : ht b ≤ A₀ * (C.H + 1)
  aux_sym_3390 : mvpolyLinIndepAevalDef p b u
  hc : ∀ ν, q ν ≠ 0 ∧ ∀ w ∈ aux_decl_303 n₀ n₁, (c ν w).det ≠ 0 ∧ ∀ i, ht (c ν w i) ≤ h
  hq : ht q ≤ h
  hu : ∀ a, ht (u a) ≤ h
  upper : ∀ A M M' M₁ σ σ' σ₁ f f₁ Q Q' Q₁,
    ∀ D : aux_sym_2482 aux_sym_7787 K ⟨g, n₀, n₁, A, m, s, r, M, M', M₁, N, N * m * N + N, L₁, σ, σ', σ₁⟩,
      D = ⟨X, b, u, q, fun ν w i => ∑ j, c ν w i j • e w j, f, f₁, Q, Q', Q₁⟩ → D.aux_sym_7050 →
        D.aux_sym_373.auxDef_76 (algebraMap E aux_sym_7787).fieldRange ∧ (auxDef_241 T (fun v => D.aux_sym_373.auxDef_11054 J v) →
          T.aux_sym_134 (fun v => D.aux_sym_373.auxDef_11054 J v) + l ≤ m * (m - 1) / 2 * y + finrank ℚ E * V)

attribute [instance] AuxNs230.i₁ AuxNs230.i₂ AuxNs230.i₃ AuxNs230.i₄ AuxNs230.i₅ AuxNs230.i₆ AuxNs230.i₇ AuxNs230.h_step_30932

abbrev AuxNs5963 (g n n₀ n₁ s r : ℕ) : Type := (Fin (n + 1) × Fin (n + 1)) ⊕ Fin s ⊕ (Fin r × Fin s) ⊕ Fin g ⊕
  (Σ x : Fin g × aux_decl_303 n₀ n₁, Fin (dim g x.2) × Fin (dim g x.2))

variable {g n n₀ n₁ N L₁ J m s r n' : ℕ} {A₀ : ℝ} {p : Fin n' → MvPolynomial (Fin s) ℤ}

def AuxNs230.a (c : AuxNs230 g n n₀ n₁ N L₁ J m s r n' A₀ p) : AuxNs5963 g n n₀ n₁ s r → aux_sym_7787 :=
  Sum.elim (fun t => c.C.G.coeff (box t)) <| Sum.elim c.b <| Sum.elim (fun t => c.u t.1 t.2) <| Sum.elim c.q
    fun t => c.c t.1.1 t.1.2 t.2.1 t.2.2

theorem AuxNs230.aux_sym_9416 (hp : AuxNs9.AuxNs1230) (hj : AuxNs404) (hA : 0 ≤ A₀) (c : AuxNs230 g n n₀ n₁ N L₁ J m s r n' A₀ p) :
    0 ≤ c.h ∧ 0 ≤ c.C.H ∧ ht c.a ≤ Fintype.card (AuxNs5963 g n n₀ n₁ s r) * ((A₀ + 1) * (c.C.H + 1 + c.h)) := by
  have h0 : 0 ≤ c.h := (aux_sym_6339 hp _).trans c.hq
  have h1 : 0 ≤ c.C.H := aux_sym_6339 hp _
  have h2 : 0 ≤ A₀ * (c.C.H + 1) := by positivity
  have h3 : 0 ≤ A₀ * c.h := by positivity
  refine ⟨h0, h1, hj _ _ _ ?_⟩
  rintro (t | t | t | t | t)
  · have := (aux_sym_7452 hp (fun t => c.C.G.coeff (box t)) t).trans (coeff_le_lem_28 hp c.C box).2
    exact this.trans (by nlinarith)
  · exact ((aux_sym_7452 hp c.b t).trans c.hb).trans (by nlinarith)
  · exact ((aux_sym_7452 hp (c.u t.1) t.2).trans (c.hu t.1)).trans (by nlinarith)
  · exact ((aux_sym_7452 hp c.q t).trans c.hq).trans (by nlinarith)
  · exact ((aux_sym_7452 hp (c.c t.1.1 t.1.2 t.2.1) t.2.2).trans (((c.hc t.1.1).2 _ t.1.2.2).2 _)).trans (by nlinarith)

theorem aux_lem_12 (sp : AuxNs96.AuxNs263) (ta : AuxNs332) (aux_sym_6762 : eventuallyDef_10) (aux_sym_9570 : AuxNs29) (aux_sym_10764 : aux_sym_10408) (bu : AuxNs5669) {A : ℕ}
    (hn : linearMapDef_91 g n₀ n₁ A) (hm : 2 ≤ m) (hL : (N + 1) ^ 2 ≤ L₁) (U : Ultrafilter ℕ)
    (c : ℕ → AuxNs230 g n n₀ n₁ N L₁ J m s r n' A₀ p) (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, ∀ᶠ i in U,
      (c i).l ≤ m * (m - 1) / 2 * (c i).y + finrank ℚ (c i).E * ((c i).V + (ε * ht (c i).a + C)) := by
  obtain ⟨k₀, F₀, _, _, _, _, _, φ, Φ, z₀, a₀, hl, -, hz, halg⟩ := sp.aux_sym_7923 ℕ U aux_sym_7787 (fun i => (c i).K)
    (fun i => (c i).C.z) (fun i => (c i).C.G) n (AuxNs5963 g n n₀ n₁ s r) (fun t i => (c i).a t) (fun i => (c i).C.aux_sym_3472)
    fun μ h0 h1 => by
      obtain ⟨t, rfl⟩ := aux_eq_lem_11249 μ h0 h1
      exact ⟨.inl t, fun _ => rfl⟩
  have : IsAlgClosed k₀ := AuxNs699.fld_78 F₀
  let b₀ : Fin s → k₀ := fun j => a₀ (.inr (.inl j))
  let u₀ : Fin r → Fin s → k₀ := fun a j => a₀ (.inr (.inr (.inl (a, j))))
  let q₀ : Fin g → k₀ := fun ν => a₀ (.inr (.inr (.inr (.inl ν))))
  let c₀ : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) k₀ := fun ν w i j =>
    if h : w ∈ aux_decl_303 n₀ n₁ then a₀ (.inr (.inr (.inr (.inr ⟨(ν, ⟨w, h⟩), (i, j)⟩)))) else 0
  have he : ∀ᶠ i in U, (fun j => Φ i (z₀ j)) = (c i).C.z ∧ (fun j => φ i (b₀ j)) = (c i).b ∧
      (fun a j => φ i (u₀ a j)) = (c i).u ∧ (fun ν => φ i (q₀ ν)) = (c i).q ∧ (fun t => φ i (a₀ t)) = (c i).a ∧
      ∀ ν, ∀ w ∈ aux_decl_303 n₀ n₁, (c₀ ν w).map (φ i) = (c i).c ν w := hz.mono fun i h =>
    ⟨funext h.1, funext fun j => h.2 _, funext fun a => funext fun j => h.2 _, funext fun ν => h.2 _, funext h.2,
      fun ν w hw => by ext x y; simp only [c₀, dif_pos hw]; exact h.2 _⟩
  obtain ⟨X₀, e₀, hf, hx⟩ := aux_sym_10764 ℕ U k₀ F₀ aux_sym_7787 _ φ Φ hl g n₀ n₁ N N z₀ s b₀ (fun i => (c i).X) (fun i => (c i).e)
    (he.mono fun i h => by rw [h.1, h.2.1]; exact (c i).fixed)
  obtain ⟨h_step_43158, hσ⟩ := sp.aux_sym_7738 ℕ U k₀ F₀ aux_sym_7787 _ φ Φ hl
  obtain ⟨M, M', M₁, σ, σ', σ₁, f, f₁, Q, Q', Q₁, hD⟩ := bu k₀ F₀ g n₀ n₁ m s r N N _ L₁ z₀ X₀ b₀ e₀ u₀ hf hm
    (aux_lem_19692 hf.card m).1 ((aux_lem_19692 hf.card m).2 _ hL) A q₀ c₀ fun ν => by
      refine ⟨fun h0 => ?_, fun w hw h0 => ?_⟩
      · obtain ⟨i, h1, h2⟩ := (he.and hl.const.aux_sym_256).exists
        exact ((c i).hc ν).1 (by rw [← congrFun h1.2.2.2.1 ν, h0, h2])
      · obtain ⟨i, h1, h2, h3⟩ := (he.and (hl.const.aux_sym_256.and (hl.const.det (c₀ ν w)))).exists
        exact (((c i).hc ν).2 w hw).1 (by rw [← h1.2.2.2.2.2 ν w hw, ← h3, h0, h2])
  set D₀ : aux_sym_2482 k₀ F₀ ⟨g, n₀, n₁, A, m, s, r, M, M', M₁, N, N * m * N + N, L₁, σ, σ', σ₁⟩ :=
    ⟨X₀, b₀, u₀, q₀, fun ν w i => ∑ j, c₀ ν w i j • e₀ w j, f, f₁, Q, Q', Q₁⟩ with h_step_19176
  have hG : ∀ᶠ i in U, ∀ ν, ∀ w ∈ aux_decl_303 n₀ n₁, ∀ x,
      Φ i (∑ j, c₀ ν w x j • e₀ w j) = ∑ j, φ i (c₀ ν w x j) • Φ i (e₀ w j) :=
    eventually_all.mpr fun ν => (eventually_all_finset _).mpr fun w _ => eventually_all.mpr fun x => AuxNs6770.aux_sym_113 hl _ _
  have key : ∀ᶠ i in U, (D₀.aux_sym_373.map (φ i)).auxDef_76 (algebraMap (c i).E aux_sym_7787).fieldRange ∧
      (auxDef_241 (c i).T (fun v => (D₀.aux_sym_373.map (φ i)).auxDef_11054 J v) → (c i).T.aux_sym_134 (fun v => (D₀.aux_sym_373.map (φ i)).auxDef_11054 J v) + (c i).l ≤
        m * (m - 1) / 2 * (c i).y + finrank ℚ (c i).E * (c i).V) := by
    filter_upwards [aux_sym_6762 ℕ U k₀ F₀ aux_sym_7787 _ φ Φ hl X₀ (fun i => (c i).X) h_step_43158 (hx.mono fun _ h => h.1) hσ _ D₀ rfl hD, he, hx,
      hG] with i h1 h2 h3 h4
    obtain ⟨h5, aux_sym_10106⟩ := (D₀.push (c i).X (φ i) (Φ i) (h_step_43158 i)).swap (fun ν w x => ∑ j, (c i).c ν w x j • (c i).e w j)
      (fun ν w hw => funext fun x => by
        refine Eq.trans ?_ (h4 ν w hw x).symm
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← h2.2.2.2.2.2 ν w hw, h3.2 w hw j]
        rfl) h1.1
    rw [← h1.2, ← aux_sym_10106]
    refine (c i).upper A M M' M₁ σ σ' σ₁ (fun j => Φ i (f j)) (fun j => Φ i (f₁ j)) (fun j => h_step_43158 i (Q j))
      (fun j => h_step_43158 i (Q' j)) (fun j => h_step_43158 i (Q₁ j)) _ ?_ h5
    rw [← h2.2.1, ← h2.2.2.1, ← h2.2.2.2.1]
    rfl
  have htan : mvpolyLinIndepAevalDef p b₀ u₀ := by
    obtain ⟨i, h1, h2⟩ := (he.and ((ta k₀ s r n' p b₀ u₀).2 ℕ aux_sym_7787 U φ hl.const)).exists
    exact h2.mp (by rw [h1.2.1, h1.2.2.1]; exact (c i).aux_sym_3390)
  obtain ⟨C, Z, aux_sym_5944, hC⟩ := aux_sym_9570 ℕ U k₀ φ _ a₀ hl.const halg _ F₀ D₀ J n' p _ hD hn htan
    (aux_sym_25.of_eventually_lem_7 hl.const (fun i => (algebraMap (c i).E aux_sym_7787).fieldRange) _ (key.mono fun _ h => h.1)) ε hε
  refine ⟨C, ?_⟩
  filter_upwards [hC, key, he, (eventually_all_finset Z).mpr fun x hx => (hl.const.eventually_iff_of_subfield_lem _ x).mp (aux_sym_5944 hx)]
    with i h1 h2 h3 h4
  obtain ⟨h5, aux_sym_10106⟩ := h1 (c i).E (c i).T h4
  have h7 := h2.2 h5
  rw [h3.2.2.2.2.1] at aux_sym_10106
  linarith

theorem finish (hp : AuxNs9.AuxNs1230) (sp : AuxNs96.AuxNs263) (ta : AuxNs332) (aux_sym_6762 : eventuallyDef_10) (aux_sym_9570 : AuxNs29) (h_step_27279 : AuxNs404)
    (aux_sym_9863 : auxDef_5947) (aux_sym_10764 : aux_sym_10408) (bu : AuxNs5669) (aux_sym_741 : AuxNs339) : AuxNs182 := by
  intro g n n₀ n₁ A N L₁ J m s n' A₀ ε p hA hn hm hε
  by_cases hL : (N + 1) ^ 2 ≤ L₁
  swap
  · exact ⟨0, fun F K _ _ _ _ _ _ C L X b e r u f₁ Z V _ h => absurd h hL⟩
  have main : ∃ A₂ : ℝ, ∀ c : AuxNs230 g n n₀ n₁ N L₁ J m s (s - n') n' A₀ p,
      c.l ≤ m * (m - 1) / 2 * c.y + finrank ℚ c.E * (c.V + ε * (c.C.H + 1) + A₂ + ε * c.h) := by
    by_contra hc
    push Not at hc
    choose c hc using fun i : ℕ => hc i
    set κ : ℝ := Fintype.card (AuxNs5963 g n n₀ n₁ s (s - n')) * (A₀ + 1) with hκ
    have h_step_18868 : 0 ≤ κ := by positivity
    obtain ⟨C, hC⟩ := aux_lem_12 sp ta aux_sym_6762 aux_sym_9570 aux_sym_10764 bu hn hm hL (hyperfilter ℕ) c (ε / (κ + 1)) (by positivity)
    obtain ⟨i, h1, h2⟩ := (hC.and (aux_lem_13779 C)).exists
    obtain ⟨h3, h4, h5⟩ := (c i).aux_sym_9416 hp h_step_27279 hA
    rw [← mul_assoc, ← hκ] at h5
    have aux_sym_10106 : ε / (κ + 1) * ht (c i).a ≤ ε * ((c i).C.H + 1 + (c i).h) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
      exact mul_le_mul_of_nonneg_left (h5.trans (by nlinarith)) hε.le
    have h7 : (finrank ℚ (c i).E : ℝ) * ((c i).V + (ε / (κ + 1) * ht (c i).a + C)) ≤
        finrank ℚ (c i).E * ((c i).V + ε * ((c i).C.H + 1) + i + ε * (c i).h) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [hc i]
  obtain ⟨A₂, h⟩ := main
  refine ⟨A₂, fun F K _ _ _ _ _ _ C L X b e r u f₁ Z V hf _ hV hb hs f h_step_26873 => ?_⟩
  obtain rfl : r = s - n' := by have := hs.1; omega
  have aux_sym_2060 : AuxNs146 X m f := by
    obtain ⟨-, -, h3⟩ := sp.dim aux_sym_7787 K X m (hf.aux_sym_2928 ▸ hf.low.1)
    refine ⟨linearIndependent_iff_card_eq_finrank_span.mpr ?_, h_step_26873⟩
    rw [Set.finrank, h_step_26873, h3 hm, hf.aux_sym_2928, Fintype.card_fin]
  obtain ⟨Z', hZ'⟩ := aux_sym_741 aux_sym_7787 K g n₀ n₁ m s _ N N _ L₁ C.z X b e u hf.top hm (aux_lem_19692 hf.card m).1
    ((aux_lem_19692 hf.card m).2 _ hL) f f₁ aux_sym_2060 hV.1
  refine ⟨Z' ∪ Z, fun E _ _ _ T c q h' y l aux_sym_5944 hc hq hu hy hl hvol hinf hfin => ?_⟩
  refine h ⟨F, K, E, C, X, b, e, u, T, fun ν w i j => up (c ν w i j), fun ν => up (q ν), h', V, T.aux_sym_134 y, T.aux_sym_134 l,
    hf.top, hb, hs, fun ν => ⟨by simpa using (hc ν).1, fun w hw => ⟨?_, ((hc ν).2 w hw).2⟩⟩, hq, hu, ?_⟩
  · have := (algebraMap E aux_sym_7787).map_det (c ν w)
    exact fun h0 => ((hc ν).2 w hw).1 ((map_eq_zero _).mp (this.trans h0))
  · intro A M M' M₁ σ σ' σ₁ f' f₁' Q Q' Q₁ D hD h_step_22432
    obtain ⟨h1, h2, h3⟩ := hZ' (algebraMap E aux_sym_7787).fieldRange (fun a ha => aux_sym_5944 a (Finset.mem_union_left _ ha)) A _ _
      M M' M₁ σ σ' σ₁ f' f₁' Q Q' Q₁ (fun ν => ⟨_, rfl⟩) (fun ν w i j => ⟨_, rfl⟩) D hD h_step_22432
    subst hD
    have h4 := aux_sym_9863 E T ⟨g, n₀, n₁, A, m, s, s - n', M, M', M₁, N, N * m * N + N, L₁, σ, σ', σ₁⟩ K _ N J f f₁ Z V y l h_step_22432
      le_rfl aux_sym_2060 hV (fun a ha => aux_sym_5944 a (Finset.mem_union_right _ ha)) (fun i j => RingHom.mem_fieldRange.mp (h2 i j))
      fun i j => RingHom.mem_fieldRange.mp (h3 i j)
    exact ⟨h1, h4 ⟨⟨hy, hl⟩, hvol, hinf, hfin⟩⟩

end aux_sym_5167.AuxNs6225.AuxStruct29.aux_sym_4585
