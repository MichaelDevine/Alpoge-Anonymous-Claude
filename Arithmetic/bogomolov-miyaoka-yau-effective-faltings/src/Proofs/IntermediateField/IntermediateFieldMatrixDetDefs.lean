import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix38
import Proofs.IntermediateField.IntermediateFieldDerivationFinrankNe

noncomputable section

namespace aux_sym_5167.aux_sym_7037.AuxNs5350

open Module AuxNs6291 IntermediateField AuxNs5946 AuxNs6225 AuxNs6225.AuxStruct29 AuxNs6225.AuxNs96
open scoped Classical

structure AuxNs4901 (Γ : AuxStruct121) (C : ∀ π, Γ.X π → AuxNs3853) (S : Γ.P → AuxNs38) (D : ∀ π x, aux_sym_2482 ℂ (C π x).K (S π)) :
    Prop where
  shape : AuxNs5212 S
  aux_sym_2918 : aux_decl_755 Γ C (fun π x => (D π x).X) (fun π => (S π).s) fun π x => (D π x).b
  u : AuxNs3301 Γ (fun π => Fin (S π).r × Fin (S π).s) fun π x j => (D π x).u j.1 j.2
  q : AuxNs3301 Γ (fun π => Fin (S π).g) fun π x => (D π x).q
  G : AuxNs5427 Γ C (fun π => Fin (S π).g × AuxNs5070 (S π).g (S π).n₀ (S π).n₁) fun π x j => (D π x).G j.1 j.2.1 j.2.2
  f : AuxNs5427 Γ C (fun π => Fin (dim (S π).g (S π).m)) fun π x => (D π x).f
  f₁ : AuxNs5427 Γ C (fun π => Fin (S π).g) fun π x => (D π x).f₁
  Q : AuxNs6653 Γ C (fun π => Fin (S π).M) fun π x => (D π x).Q
  Q' : AuxNs6653 Γ C (fun π => Fin (S π).M') fun π x => (D π x).Q'
  Q₁ : AuxNs6653 Γ C (fun π => Fin (S π).M₁) fun π x => (D π x).Q₁

variable {Γ Γ' : AuxStruct121} {C : ∀ π, Γ.X π → AuxNs3853} {S : Γ.P → AuxNs38} {D : ∀ π x, aux_sym_2482 ℂ (C π x).K (S π)}

theorem aux_lem_26052 {X s b} (h : aux_decl_755 Γ C X s b) (ρ : Hom Γ' Γ) : aux_decl_755 Γ' (ρ.aux_decl_235 C)
    (fun π x => X (ρ.par π) (ρ.pt x)) (fun π => s (ρ.par π)) fun π x => b (ρ.par π) (ρ.pt x) :=
  ⟨h.cur.pull ρ, h.x.pull ρ, h.card.comp ρ.aux_sym_939, h.aux_sym_8060.pull ρ⟩

theorem AuxNs4901.pull (h : AuxNs4901 Γ C S D) (ρ : Hom Γ' Γ) :
    AuxNs4901 Γ' (ρ.aux_decl_235 C) (fun π => S (ρ.par π)) fun π x => D (ρ.par π) (ρ.pt x) :=
  ⟨h.shape.comp ρ.aux_sym_939, aux_lem_26052 h.aux_sym_2918 ρ, h.u.pull ρ, h.q.pull ρ, h.G.pull ρ, h.f.pull ρ, h.f₁.pull ρ, h.Q.pull ρ,
    h.Q'.pull ρ, h.Q₁.pull ρ⟩

theorem AuxNs4901.aux_sym_6188 (aux_sym_9502 : aux_decl_471) (h : AuxNs4901 Γ C S D) (w : Γ.P → ℕ) (hw : ∀ π, w π ∈ aux_decl_303 (S π).n₀ (S π).n₁) :
    AuxNs3301 Γ (fun π => aux_sym_10343 (S π) (w π)) fun π x t => aux_sym_5600 (D π x).Q ((D π x).G t.1 (w π)) t.2.1 t.2.2 :=
  .intro fun _ ρ j => (aux_sym_9502.pl.val (h.aux_sym_2918.cur.pull ρ) (h.Q.aux_lem_373 ρ fun π => (j π).2.2)
    (h.G.aux_lem_373 ρ fun π => ((j π).1, ⟨⟨w _, hw _⟩, (j π).2.1⟩)) :)

theorem aux_lem_4250 (aux_sym_9502 : aux_decl_471) (h : AuxNs4528 Γ C) {r M : Γ.P → ℕ} {Q f} (hQ : AuxNs6653 Γ C (fun π => Fin (M π)) Q)
    (hf : AuxNs5427 Γ C (fun π => Fin (r π)) f) :
    AuxNs3301 Γ (fun π => Fin (r π) × Fin (M π)) fun π x t => aux_sym_5600 (Q π x) (f π x) t.1 t.2 :=
  .intro fun _ ρ j => (aux_sym_9502.pl.val (h.pull ρ) (hQ.aux_lem_373 ρ fun π => (j π).2) (hf.aux_lem_373 ρ fun π => (j π).1) :)

theorem eq_of_matrix_complex_lem_43 (aux_sym_9502 : aux_decl_471) {r M : Γ.P → ℕ} (hr : AuxNs5212 r) {V : ∀ π, Γ.X π → Matrix (Fin (r π)) (Fin (M π)) ℂ}
    (h : AuxNs3301 Γ (fun π => Fin (r π) × Fin (M π)) fun π x t => V π x t.1 t.2) (σ : ∀ π, Fin (r π) → Fin (M π)) :
    AuxNs111 Γ fun π x => (V π x).submatrix id (σ π) = 1 := by
  refine (aux_sym_9502.defs.fld_1068 (R := fun π x (j : Fin (r π) × Fin (r π)) => V π x j.1 (σ π j.2) = if j.1 = j.2 then 1 else 0)
    ((AuxNs1384.fin hr).aux_decl_100 (.fin hr)) fun _ ρ j => aux_sym_9502.aux_sym_8752.eq (h.aux_lem_373 ρ fun π => ((j π).1, σ _ (j π).2))
      (aux_sym_9502.aux_sym_8752.ite (aux_sym_9502.defs.pure fun π => (j π).1 = (j π).2) aux_sym_9502.aux_sym_8752.one aux_sym_9502.aux_sym_8752.zero)).congr fun π x => ?_
  simp only [← Matrix.ext_iff, Matrix.submatrix_apply, id, Matrix.one_apply, Prod.forall]

theorem AuxNs4901.aux_decl_7 (aux_sym_9502 : aux_decl_471) (wl : aux_decl_592) (h : AuxNs4901 Γ C S D) : AuxNs111 Γ fun π x => (D π x).aux_sym_7050 := by
  obtain ⟨g, n₀, n₁, m, s, r, M, M', M₁, L, L', L₁⟩ := aux_decl_453 h.shape
  have hE := h.aux_sym_6188 aux_sym_9502 (fun π => 2 * (S π).n₀ + (S π).n₁ + 1) fun π => (aux_lem_21222 _ _).2.2.2.2
  have aux_sym_8294 : AuxNs5212 fun π => dim (S π).g (2 * (S π).n₀ + (S π).n₁ + 1) := aux_lem_14150 g (by fun_prop)
  have c1 : AuxNs111 Γ fun π x => ∀ ν, (D π x).q ν ≠ 0 :=
    aux_sym_9502.defs.fld_1068 (.fin g) fun _ ρ j => aux_sym_9502.aux_sym_8752.ne (h.q.aux_lem_373 ρ j) aux_sym_9502.aux_sym_8752.zero
  have c2 : AuxNs111 Γ fun π x => ∀ ν, (((D π x).aux_decl_164 ν).E.submatrix id (S π).σ).det ≠ 0 :=
    aux_sym_9502.defs.fld_1068 (.fin g) fun _ ρ j => aux_sym_9502.aux_sym_8752.ne (aux_sym_9502.aux_sym_8752.det (aux_sym_8294.comp ρ.aux_sym_939) (.intro fun _ ρ' i =>
      ((hE.pull ρ).aux_lem_373 ρ' fun π => (j _, (i π).1, (S _).σ (i π).2) :))) aux_sym_9502.aux_sym_8752.zero
  have aux_sym_10146 : AuxNs111 Γ fun π x => ∀ t : Fin (S π).g × aux_decl_303 (S π).n₀ (S π).n₁,
      AuxNs146 (D π x).X t.2 ((D π x).G t.1 t.2) :=
    aux_sym_9502.defs.fld_1068 ((AuxNs1384.fin g).aux_decl_100 (aux_lem_19719 _ _)) fun _ ρ j =>
      have hw := aux_lem_29340 (n₀.comp ρ.aux_sym_939) (n₁.comp ρ.aux_sym_939) fun π => (j π).2.2
      wl.basis (aux_lem_26052 h.aux_sym_2918 ρ) hw (aux_lem_14150 (g.comp ρ.aux_sym_939) hw) (.intro fun _ ρ' i =>
        ((h.G.pull ρ).aux_lem_373 ρ' fun π => ((j _).1, ⟨(j _).2, i π⟩) :))
  have d := aux_sym_9502.defs
  refine (d.and (d.pure fun π => 2 ≤ (S π).g ∧ 2 ≤ (S π).n₀ ∧ 2 ≤ (S π).n₁ ∧ 2 ≤ (S π).m) <|
    d.and (aux_sym_9502.pl.aux_sym_2928 h.aux_sym_2918.cur g) <| d.and (wl.branch h.aux_sym_2918) <|
    d.and (d.and (wl.aux_sym_7090 h.aux_sym_2918 L M h.Q) <| d.and (wl.aux_sym_7090 h.aux_sym_2918 L' M' h.Q') (wl.aux_sym_7090 h.aux_sym_2918 L₁ M₁ h.Q₁)) <|
    d.and (d.and (wl.aux_sym_3124 (w := fun π => 2 * (S π).n₀ + (S π).n₁ + 1) h.aux_sym_2918 L) <|
      d.and (wl.aux_sym_3124 (w := fun π => (S π).m) h.aux_sym_2918 L') (wl.aux_sym_3124 (w := fun _ => 1) h.aux_sym_2918 L₁)) <|
    d.and (d.and c1 <| d.and c2 aux_sym_10146) <|
    d.and (d.and (wl.basis h.aux_sym_2918 m (aux_lem_14150 g m) h.f) (wl.basis h.aux_sym_2918 (.const 1) g h.f₁)) <|
    d.and (eq_of_matrix_complex_lem_43 aux_sym_9502 (aux_lem_14150 g m) (aux_lem_4250 aux_sym_9502 h.aux_sym_2918.cur h.Q' h.f) fun π => (S π).σ')
      (eq_of_matrix_complex_lem_43 aux_sym_9502 g (aux_lem_4250 aux_sym_9502 h.aux_sym_2918.cur h.Q₁ h.f₁) fun π => (S π).σ₁)).congr fun π x => ?_
  exact ⟨fun o => ⟨o.low, o.aux_sym_2928, o.branch, o.aux_sym_7090, o.aux_sym_3124, ⟨fun ν => (o.cell ν).1, fun ν => (o.cell ν).2.1,
    fun t => (o.cell t.1).2.2 _ t.2.2⟩, o.basis, o.unit⟩, fun ⟨h1, h2, h3, h4, h5, aux_sym_10106, h7, h_step_21241⟩ =>
    ⟨h1, h2, h3, h4, h5, fun ν => ⟨aux_sym_10106.1 ν, aux_sym_10106.2.1 ν, fun w hw => aux_sym_10106.2.2 (ν, ⟨w, hw⟩)⟩, h7, h_step_21241⟩⟩

theorem AuxNs4901.aux_sym_271 (aux_sym_9502 : aux_decl_471) (wl : aux_decl_592) (h : AuxNs4901 Γ C S D) (ok : ∀ π x, (D π x).aux_sym_7050) :
    AuxNs3301 Γ (fun π => AuxStruct7 (S π)) fun π x => aux_sym_271 (D π x).aux_sym_373 := by
  have w (π) := aux_lem_21222 (S π).n₀ (S π).n₁
  have hB : AuxNs3301 Γ (fun π => aux_sym_10343 (S π) (S π).n₀) fun π x t => ((D π x).aux_decl_164 t.1).B' t.2.1 t.2.2 :=
    .intro fun _ ρ j => (aux_sym_9502.pl.val (h.aux_sym_2918.cur.pull ρ) (h.Q.aux_lem_373 ρ fun π => (j π).2.2) (aux_sym_9502.fn.aux_sym_1508
      (X := fun π x => (D (ρ.par π) (ρ.pt x)).X) (h.aux_sym_2918.cur.pull ρ) (h.aux_sym_2918.x.pull ρ)
      (h.G.aux_lem_373 ρ fun π => ((j π).1, ⟨⟨_, (w _).2.1⟩, (j π).2.1⟩))) :)
  have hp : AuxNs3301 Γ (fun π => Fin (S π).g × Fin (S π).r × Fin (dim (S π).g 2)) fun π x t =>
      ((D π x).aux_decl_164 t.1).p t.2.1 t.2.2 :=
    .intro fun _ ρ j => (wl.pair (u := fun π x => (D (ρ.par π) (ρ.pt x)).u (j π).2.1) (aux_lem_26052 h.aux_sym_2918 ρ)
      (.intro fun _ ρ' i => ((h.u.pull ρ).aux_lem_373 ρ' fun π => ((j _).2.1, i π) :))
      (h.G.aux_lem_373 ρ fun π => ((j π).1, ⟨⟨_, (w _).1⟩, (j π).2.2⟩))
      fun π x => ⟨(ok _ _).branch, AuxNs146.aux_sym_208 (((ok _ _).cell _).2.2 2 (w _).1) _⟩ :)
  have hx {M : Γ.P → ℕ} {Q} (hQ : AuxNs6653 Γ C (fun π => Fin (M π)) Q) :
      AuxNs3301 Γ (fun π => Fin (M π)) fun π x j => (Q π x j).val (D π x).X.x :=
    .intro fun _ ρ j => (aux_sym_9502.pl.val (h.aux_sym_2918.cur.pull ρ) (hQ.aux_lem_373 ρ j) (h.aux_sym_2918.x.pull ρ) :)
  have t := aux_sym_9502.aux_sym_8752
  exact (t.elim (t.elim h.q <| t.elim (h.aux_sym_6188 aux_sym_9502 _ fun π => (w π).1) <| t.elim (h.aux_sym_6188 aux_sym_9502 _ fun π => (w π).2.1) <|
    t.elim hB <| t.elim (h.aux_sym_6188 aux_sym_9502 _ fun π => (w π).2.2.1) <| t.elim (h.aux_sym_6188 aux_sym_9502 _ fun π => (w π).2.2.2.1) <|
    t.elim (h.aux_sym_6188 aux_sym_9502 _ fun π => (w π).2.2.2.2) hp) <| t.elim h.aux_sym_2918.aux_sym_8060 <| t.elim h.u <| t.elim (hx h.Q) <|
    t.elim (hx h.Q') <| t.elim (hx h.Q₁) <| t.elim (aux_lem_4250 aux_sym_9502 h.aux_sym_2918.cur h.Q' h.f)
      (aux_lem_4250 aux_sym_9502 h.aux_sym_2918.cur h.Q₁ h.f₁) :)

theorem AuxNs4901.both (aux_sym_9502 : aux_decl_471) (wl : aux_decl_592) (h : AuxNs4901 Γ C S D) {t} (ht : AuxNs3301 Γ (fun π => AuxStruct7 (S π)) t) :
    AuxNs111 Γ fun π x => (D π x).aux_sym_7050 ∧ t π x = AuxNs5350.aux_sym_271 (D π x).aux_sym_373 :=
  aux_sym_9502.defs.fld_28 (h.aux_decl_7 aux_sym_9502 wl) fun _ ρ ok => (aux_sym_9502.defs.fld_1068 (aux_lem_31426 (h.pull ρ).shape)
    (R := fun π x i => t (ρ.par π) (ρ.pt x) i = AuxNs5350.aux_sym_271 (D (ρ.par π) (ρ.pt x)).aux_sym_373 i) fun _ ρ' j =>
      aux_sym_9502.aux_sym_8752.eq ((ht.pull ρ).aux_lem_373 ρ' j) (((h.pull ρ).aux_sym_271 aux_sym_9502 wl ok).aux_lem_373 ρ' j)).congr fun _ _ => funext_iff

variable {n : Γ.P → ℕ} {c : ∀ π, Γ.X π → aux_sym_311 (S π) (n π) → ℂ} {t : ∀ π, Γ.X π → AuxStruct7 (S π) → ℂ}
  {X : ∀ π x, Frame ℂ (C π x).K} {e : ∀ π x w, Fin (dim (S π).g w) → (C π x).K}

theorem aux_lem_25500 (hc : AuxNs3301 Γ (fun π => aux_sym_311 (S π) (n π)) c) :
    AuxNs3301 Γ (fun π => Fin (S π).s) fun π x => aux_sym_8060 (c π x) :=
  .intro fun _ ρ j => (hc.aux_lem_373 ρ fun π => .inr (.inl (j π)) :)

theorem aux_lem_7510 (hc : AuxNs3301 Γ (fun π => aux_sym_311 (S π) (n π)) c) :
    AuxNs3301 Γ (fun π => Fin (S π).r × Fin (S π).s) fun π x j => auxDef_1581 (c π x) j.1 j.2 :=
  .intro fun _ ρ j => (hc.aux_lem_373 ρ fun π => .inr (.inr (.inl (j π))) :)

theorem aux_lem_23172 (aux_sym_9502 : aux_decl_471) (hC : AuxNs4528 Γ C) (hS : AuxNs5212 S) (hc : AuxNs3301 Γ (fun π => aux_sym_311 (S π) (n π)) c)
    (hX : AuxNs3672 Γ C fun π x => (X π x).x)
    (he : AuxNs5427 Γ C (fun π => AuxNs5070 (S π).g (S π).n₀ (S π).n₁) fun π x j => e π x j.1 j.2) {f Q}
    (hf : AuxNs5427 Γ C (fun π => Fin (dim (S π).g (S π).m) ⊕ Fin (S π).g) f)
    (hQ : AuxNs6653 Γ C (fun π => Fin (S π).M ⊕ Fin (S π).M' ⊕ Fin (S π).M₁) Q) :
    AuxNs4901 Γ C S fun π x => aux_sym_10990 (c π x) (X π x) (e π x) (f π x) (Q π x) := by
  have p := aux_decl_453 hS
  refine ⟨hS, ⟨hC, hX, p.s, aux_lem_25500 hc⟩, aux_lem_7510 hc,
    .intro fun _ ρ j => (hc.aux_lem_373 ρ fun π => .inr (.inr (.inr (.inl (j π)))) :), .intro fun _ ρ j => ?_,
    .intro fun _ ρ j => (hf.aux_lem_373 ρ fun π => .inl (j π) :), .intro fun _ ρ j => (hf.aux_lem_373 ρ fun π => .inr (j π) :),
    .intro fun _ ρ j => (hQ.aux_lem_373 ρ fun π => .inl (j π) :), .intro fun _ ρ j => (hQ.aux_lem_373 ρ fun π => .inr (.inl (j π)) :),
    .intro fun _ ρ j => (hQ.aux_lem_373 ρ fun π => .inr (.inr (j π)) :)⟩
  have hw := aux_lem_29340 (p.n₀.comp ρ.aux_sym_939) (p.n₁.comp ρ.aux_sym_939) fun π => (j π).2.1.2
  refine (aux_sym_9502.fn.sum (J := fun π => Fin (dim (S (ρ.par π)).g (j π).2.1)) (φ := fun π x i =>
    c (ρ.par π) (ρ.pt x) (.inr (.inr (.inr (.inr ⟨((j π).1, (j π).2.1), ((j π).2.2, i)⟩)))) •
      e (ρ.par π) (ρ.pt x) (j π).2.1 i) (hC.pull ρ) (.fin (aux_lem_14150 (p.g.comp ρ.aux_sym_939) hw))
    (.intro fun _ ρ' i => (aux_sym_9502.fn.smul ((hC.pull ρ).pull ρ') ((hc.pull ρ).aux_lem_373 ρ' fun π =>
      .inr (.inr (.inr (.inr ⟨((j _).1, (j _).2.1), ((j _).2.2, i π)⟩))))
      ((he.pull ρ).aux_lem_373 ρ' fun π => ⟨(j _).2.1, i π⟩) :))).congr fun π x => ?_
  simp only [aux_sym_10990, aux_sym_7737, dite_eq_left (j π).2.1.2]

theorem aux_lem_1376 (aux_sym_9502 : aux_decl_471) (wl : aux_decl_592) (hC : AuxNs4528 Γ C) (hS : AuxNs5212 S) (hc : AuxNs3301 Γ (fun π => aux_sym_311 (S π) (n π)) c)
    (ht : AuxNs3301 Γ (fun π => AuxStruct7 (S π)) t) (hX : AuxNs3672 Γ C fun π x => (X π x).x)
    (he : AuxNs5427 Γ C (fun π => AuxNs5070 (S π).g (S π).n₀ (S π).n₁) fun π x j => e π x j.1 j.2) :
    AuxNs111 Γ fun π x => Core (c π x) (X π x) (e π x) (t π x) := by
  obtain ⟨g, -, -, m, -, -, M, M', M₁, -, -, -⟩ := aux_decl_453 hS
  obtain ⟨d, aux_sym_7125, hd⟩ := hX.1
  refine aux_sym_9502.fn.ex (fun π => (S π).m * (2 * (S π).g + 2 * d π)) hC (by fun_prop) (fun π x f hf => ⟨f, ?_, hf⟩)
    fun _ ρ f hf => aux_sym_9502.pl.ex (hC.pull ρ) (((AuxNs1384.fin M).aux_sym_39 ((AuxNs1384.fin M').aux_sym_39 (.fin M₁))).comp ρ.aux_sym_939)
      fun _ ρ' Q hQ => ?_
  · obtain ⟨Q, o, -⟩ := hf
    have h1 : aux_sym_7568 ℂ (X π x).x ≤ d π := hd π x
    have h2 := o.low.2.2.2
    have h3 (w) := (aux_sym_9502.form ℂ (C π x).K).form (X π x) w
    rw [o.aux_sym_2928] at h3
    rintro (i | i)
    · exact (h3 _ _ (AuxNs146.aux_sym_208 o.basis.1 i)).trans (Nat.mul_le_mul_left _ (by omega))
    · exact (h3 _ _ (AuxNs146.aux_sym_208 o.basis.2 i)).trans (Nat.mul_le_mul (by omega) (by omega))
  · exact ((aux_lem_23172 (X := fun π x => X (ρ.par (ρ'.par π)) (ρ.pt (ρ'.pt x)))
      (e := fun π x => e (ρ.par (ρ'.par π)) (ρ.pt (ρ'.pt x))) aux_sym_9502 ((hC.pull ρ).pull ρ')
      ((hS.comp ρ.aux_sym_939).comp ρ'.aux_sym_939) ((hc.pull ρ).pull ρ') ((hX.pull ρ).pull ρ') ((he.pull ρ).pull ρ') (hf.pull ρ')
      hQ).both aux_sym_9502 wl ((ht.pull ρ).pull ρ') :)

theorem aux_lem_22827 (aux_sym_9502 : aux_decl_471) (wl : aux_decl_592) (hC : AuxNs4528 Γ C) (hS : AuxNs5212 S) (hn : AuxNs5212 n)
    (hc : AuxNs3301 Γ (fun π => aux_sym_311 (S π) (n π)) c) (ht : AuxNs3301 Γ (fun π => AuxStruct7 (S π)) t) :
    AuxNs111 Γ fun π x => aux_sym_7508 (c π x) (t π x) (C π x).z := by
  have p := aux_decl_453 hS
  refine aux_sym_9502.defs.and (wl.model hC hn (.intro fun _ ρ j => (hc.aux_lem_373 ρ fun π => .inl (j π) :)))
    ((wl.aux_sym_9617 (R := fun π x X f => Core (c π x) X (aux_sym_84 f) (t π x)) hC p.s (aux_lem_25500 hc) p.g p.n₀ p.n₁ p.L
      fun _ ρ X e hX he _ => ?_).congr fun π x => by simp only [aux_eq_lem_12404])
  exact (aux_lem_1376 (X := X) (e := e) aux_sym_9502 wl (hC.pull ρ) (hS.comp ρ.aux_sym_939) (hc.pull ρ) (ht.pull ρ) hX he).congr
    fun π x => by rw [aux_eq_lem_12404]

end aux_sym_5167.aux_sym_7037.AuxNs5350
