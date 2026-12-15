import Proofs.ArtinGalois.ArtinGaloisNs2430ComplexAnalyticNs196
import Proofs.ArtinGalois.Data2ArtinGaloisNe

noncomputable section

namespace Arithmetic2.EffectiveForm.ArtinGaloisNs2430

open Module CoreArithmeticNs3662 IntermediateField DynamicalSetting Parshin Parshin.Data2 Parshin.CoreArithmeticNs48
open scoped Classical

structure ArtinGaloisNs2238 (Γ : ComplexAnalyticNs64) (C : ∀ π, Γ.X π → ArtinGaloisNs1732) (S : Γ.P → WittSubspaceNs8) (D : ∀ π x, SchemesCurvesNs262 ℂ (C π x).K (S π)) :
    Prop where
  shape : ArtinGaloisNs2378 S
  convexMeasureDef_234 : ArtinGaloisStruct368 Γ C (fun π x => (D π x).X) (fun π => (S π).s) fun π x => (D π x).b
  u : PolynomialRingsNs1110 Γ (fun π => Fin (S π).r × Fin (S π).s) fun π x j => (D π x).u j.1 j.2
  q : PolynomialRingsNs1110 Γ (fun π => Fin (S π).g) fun π x => (D π x).q
  G : ArtinGaloisNs2468 Γ C (fun π => Fin (S π).g × ArtinGaloisNs2320 (S π).g (S π).n₀ (S π).n₁) fun π x j => (D π x).G j.1 j.2.1 j.2.2
  f : ArtinGaloisNs2468 Γ C (fun π => Fin (dim (S π).g (S π).m)) fun π x => (D π x).f
  f₁ : ArtinGaloisNs2468 Γ C (fun π => Fin (S π).g) fun π x => (D π x).f₁
  Q : ArtinGaloisNs3060 Γ C (fun π => Fin (S π).M) fun π x => (D π x).Q
  Q' : ArtinGaloisNs3060 Γ C (fun π => Fin (S π).M') fun π x => (D π x).Q'
  Q₁ : ArtinGaloisNs3060 Γ C (fun π => Fin (S π).M₁) fun π x => (D π x).Q₁

variable {Γ Γ' : ComplexAnalyticNs64} {C : ∀ π, Γ.X π → ArtinGaloisNs1732} {S : Γ.P → WittSubspaceNs8} {D : ∀ π x, SchemesCurvesNs262 ℂ (C π x).K (S π)}

theorem artin_galois_eq_lem_8222 {X s b} (h : ArtinGaloisStruct368 Γ C X s b) (ρ : Hom Γ' Γ) : ArtinGaloisStruct368 Γ' (ρ.sumDef_12 C)
    (fun π x => X (ρ.par π) (ρ.pt x)) (fun π => s (ρ.par π)) fun π x => b (ρ.par π) (ρ.pt x) :=
  ⟨h.cur.pull ρ, h.x.pull ρ, h.card.comp ρ.core_arithmetic_prop_of_prime_lem_8, h.matrix_linear_nonempty_lem_12.pull ρ⟩

theorem ArtinGaloisNs2238.pull (h : ArtinGaloisNs2238 Γ C S D) (ρ : Hom Γ' Γ) :
    ArtinGaloisNs2238 Γ' (ρ.sumDef_12 C) (fun π => S (ρ.par π)) fun π x => D (ρ.par π) (ρ.pt x) :=
  ⟨h.shape.comp ρ.core_arithmetic_prop_of_prime_lem_8, artin_galois_eq_lem_8222 h.convexMeasureDef_234 ρ, h.u.pull ρ, h.q.pull ρ, h.G.pull ρ, h.f.pull ρ, h.f₁.pull ρ, h.Q.pull ρ,
    h.Q'.pull ρ, h.Q₁.pull ρ⟩

theorem ArtinGaloisNs2238.artinGaloisDef_934 (normSumDef_16 : tensorLiouvilleDef_22) (h : ArtinGaloisNs2238 Γ C S D) (w : Γ.P → ℕ) (hw : ∀ π, w π ∈ convex_measure_le_of_zmod_lem (S π).n₀ (S π).n₁) :
    PolynomialRingsNs1110 Γ (fun π => ComplexAnalyticNs196 (S π) (w π)) fun π x t => val_prod_le_lem (D π x).Q ((D π x).G t.1 (w π)) t.2.1 t.2.2 :=
  .intro fun _ ρ j => (normSumDef_16.pl.val (h.convexMeasureDef_234.cur.pull ρ) (h.Q.core_arithmetic_exists_lem_24 ρ fun π => (j π).2.2)
    (h.G.core_arithmetic_exists_lem_24 ρ fun π => ((j π).1, ⟨⟨w _, hw _⟩, (j π).2.1⟩)) :)

theorem artin_galois_eq_lem_1282 (normSumDef_16 : tensorLiouvilleDef_22) (h : ConvexMeasureNs1422 Γ C) {r M : Γ.P → ℕ} {Q f} (hQ : ArtinGaloisNs3060 Γ C (fun π => Fin (M π)) Q)
    (hf : ArtinGaloisNs2468 Γ C (fun π => Fin (r π)) f) :
    PolynomialRingsNs1110 Γ (fun π => Fin (r π) × Fin (M π)) fun π x t => val_prod_le_lem (Q π x) (f π x) t.1 t.2 :=
  .intro fun _ ρ j => (normSumDef_16.pl.val (h.pull ρ) (hQ.core_arithmetic_exists_lem_24 ρ fun π => (j π).2) (hf.core_arithmetic_exists_lem_24 ρ fun π => (j π).1) :)

theorem artin_galois_eq_of_matrix_lem_22 (normSumDef_16 : tensorLiouvilleDef_22) {r M : Γ.P → ℕ} (hr : ArtinGaloisNs2378 r) {V : ∀ π, Γ.X π → Matrix (Fin (r π)) (Fin (M π)) ℂ}
    (h : PolynomialRingsNs1110 Γ (fun π => Fin (r π) × Fin (M π)) fun π x t => V π x t.1 t.2) (σ : ∀ π, Fin (r π) → Fin (M π)) :
    PolynomialRingsNs30 Γ fun π x => (V π x).submatrix id (σ π) = 1 := by
  refine (normSumDef_16.defs.prop_fld_812 (R := fun π x (j : Fin (r π) × Fin (r π)) => V π x j.1 (σ π j.2) = if j.1 = j.2 then 1 else 0)
    ((FewOptimal.fin hr).sum_prod_mem_of_mvpoly_poly_lem (.fin hr)) fun _ ρ j => normSumDef_16.core_arithmetic_eq_lem_20320.eq (h.core_arithmetic_exists_lem_24 ρ fun π => ((j π).1, σ _ (j π).2))
      (normSumDef_16.core_arithmetic_eq_lem_20320.ite (normSumDef_16.defs.pure fun π => (j π).1 = (j π).2) normSumDef_16.core_arithmetic_eq_lem_20320.one normSumDef_16.core_arithmetic_eq_lem_20320.zero)).congr fun π x => ?_
  simp only [← Matrix.ext_iff, Matrix.submatrix_apply, id, Matrix.one_apply, Prod.forall]

theorem ArtinGaloisNs2238.IsAnalyticLtPred (normSumDef_16 : tensorLiouvilleDef_22) (wl : IsWittSubspaceExistsPred86) (h : ArtinGaloisNs2238 Γ C S D) : PolynomialRingsNs30 Γ fun π x => (D π x).MatrixLinearNs1792 := by
  obtain ⟨g, n₀, n₁, m, s, r, M, M', M₁, L, L', L₁⟩ := core_arithmetic_eq_lem_304 h.shape
  have hE := h.artinGaloisDef_934 normSumDef_16 (fun π => 2 * (S π).n₀ + (S π).n₁ + 1) fun π => (witt_subspace_le_lem_868 _ _).2.2.2.2
  have finrank_submodule_exists_of_card_zmod_lem : ArtinGaloisNs2378 fun π => dim (S π).g (2 * (S π).n₀ + (S π).n₁ + 1) := artin_galois_mem_lem_582 g (by fun_prop)
  have c1 : PolynomialRingsNs30 Γ fun π x => ∀ ν, (D π x).q ν ≠ 0 :=
    normSumDef_16.defs.prop_fld_812 (.fin g) fun _ ρ j => normSumDef_16.core_arithmetic_eq_lem_20320.ne (h.q.core_arithmetic_exists_lem_24 ρ j) normSumDef_16.core_arithmetic_eq_lem_20320.zero
  have c2 : PolynomialRingsNs30 Γ fun π x => ∀ ν, (((D π x).abelianHeightsDef_4 ν).E.submatrix id (S π).σ).det ≠ 0 :=
    normSumDef_16.defs.prop_fld_812 (.fin g) fun _ ρ j => normSumDef_16.core_arithmetic_eq_lem_20320.ne (normSumDef_16.core_arithmetic_eq_lem_20320.det (finrank_submodule_exists_of_card_zmod_lem.comp ρ.core_arithmetic_prop_of_prime_lem_8) (.intro fun _ ρ' i =>
      ((hE.pull ρ).core_arithmetic_exists_lem_24 ρ' fun π => (j _, (i π).1, (S _).σ (i π).2) :))) normSumDef_16.core_arithmetic_eq_lem_20320.zero
  have matrix_linear_eq_lem_12938 : PolynomialRingsNs30 Γ fun π x => ∀ t : Fin (S π).g × convex_measure_le_of_zmod_lem (S π).n₀ (S π).n₁,
      LinearRecurrenceNs4 (D π x).X t.2 ((D π x).G t.1 t.2) :=
    normSumDef_16.defs.prop_fld_812 ((FewOptimal.fin g).sum_prod_mem_of_mvpoly_poly_lem (card_eq_lem_410 _ _)) fun _ ρ j =>
      have hw := artin_galois_eq_lem_9276 (n₀.comp ρ.core_arithmetic_prop_of_prime_lem_8) (n₁.comp ρ.core_arithmetic_prop_of_prime_lem_8) fun π => (j π).2.2
      wl.basis (artin_galois_eq_lem_8222 h.convexMeasureDef_234 ρ) hw (artin_galois_mem_lem_582 (g.comp ρ.core_arithmetic_prop_of_prime_lem_8) hw) (.intro fun _ ρ' i =>
        ((h.G.pull ρ).core_arithmetic_exists_lem_24 ρ' fun π => ((j _).1, ⟨(j _).2, i π⟩) :))
  have d := normSumDef_16.defs
  refine (d.and (d.pure fun π => 2 ≤ (S π).g ∧ 2 ≤ (S π).n₀ ∧ 2 ≤ (S π).n₁ ∧ 2 ≤ (S π).m) <|
    d.and (normSumDef_16.pl.genus h.convexMeasureDef_234.cur g) <| d.and (wl.branch h.convexMeasureDef_234) <|
    d.and (d.and (wl.measurableDef_6 h.convexMeasureDef_234 L M h.Q) <| d.and (wl.measurableDef_6 h.convexMeasureDef_234 L' M' h.Q') (wl.measurableDef_6 h.convexMeasureDef_234 L₁ M₁ h.Q₁)) <|
    d.and (d.and (wl.coreArithmeticDef_826 (w := fun π => 2 * (S π).n₀ + (S π).n₁ + 1) h.convexMeasureDef_234 L) <|
      d.and (wl.coreArithmeticDef_826 (w := fun π => (S π).m) h.convexMeasureDef_234 L') (wl.coreArithmeticDef_826 (w := fun _ => 1) h.convexMeasureDef_234 L₁)) <|
    d.and (d.and c1 <| d.and c2 matrix_linear_eq_lem_12938) <|
    d.and (d.and (wl.basis h.convexMeasureDef_234 m (artin_galois_mem_lem_582 g m) h.f) (wl.basis h.convexMeasureDef_234 (.const 1) g h.f₁)) <|
    d.and (artin_galois_eq_of_matrix_lem_22 normSumDef_16 (artin_galois_mem_lem_582 g m) (artin_galois_eq_lem_1282 normSumDef_16 h.convexMeasureDef_234.cur h.Q' h.f) fun π => (S π).σ')
      (artin_galois_eq_of_matrix_lem_22 normSumDef_16 g (artin_galois_eq_lem_1282 normSumDef_16 h.convexMeasureDef_234.cur h.Q₁ h.f₁) fun π => (S π).σ₁)).congr fun π x => ?_
  exact ⟨fun o => ⟨o.low, o.genus, o.branch, o.measurableDef_6, o.coreArithmeticDef_826, ⟨fun ν => (o.cell ν).1, fun ν => (o.cell ν).2.1,
    fun t => (o.cell t.1).2.2 _ t.2.2⟩, o.basis, o.unit⟩, fun ⟨h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98⟩ =>
    ⟨h1, h2, h3, h4, h5, fun ν => ⟨core_arithmetic_eq_lem_23628.1 ν, core_arithmetic_eq_lem_23628.2.1 ν, fun w hw => core_arithmetic_eq_lem_23628.2.2 (ν, ⟨w, hw⟩)⟩, h7, h_dvd_hyp_98⟩⟩

theorem ArtinGaloisNs2238.artinGaloisDef_50 (normSumDef_16 : tensorLiouvilleDef_22) (wl : IsWittSubspaceExistsPred86) (h : ArtinGaloisNs2238 Γ C S D) (ok : ∀ π x, (D π x).MatrixLinearNs1792) :
    PolynomialRingsNs1110 Γ (fun π => CoreArithmeticNs30 (S π)) fun π x => artinGaloisDef_50 (D π x).abelian_heights_le_lem_14 := by
  have w (π) := witt_subspace_le_lem_868 (S π).n₀ (S π).n₁
  have hB : PolynomialRingsNs1110 Γ (fun π => ComplexAnalyticNs196 (S π) (S π).n₀) fun π x t => ((D π x).abelianHeightsDef_4 t.1).B' t.2.1 t.2.2 :=
    .intro fun _ ρ j => (normSumDef_16.pl.val (h.convexMeasureDef_234.cur.pull ρ) (h.Q.core_arithmetic_exists_lem_24 ρ fun π => (j π).2.2) (normSumDef_16.fn.deriv_sum_eq_of_coeff_lem
      (X := fun π x => (D (ρ.par π) (ρ.pt x)).X) (h.convexMeasureDef_234.cur.pull ρ) (h.convexMeasureDef_234.x.pull ρ)
      (h.G.core_arithmetic_exists_lem_24 ρ fun π => ((j π).1, ⟨⟨_, (w _).2.1⟩, (j π).2.1⟩))) :)
  have hp : PolynomialRingsNs1110 Γ (fun π => Fin (S π).g × Fin (S π).r × Fin (dim (S π).g 2)) fun π x t =>
      ((D π x).abelianHeightsDef_4 t.1).p t.2.1 t.2.2 :=
    .intro fun _ ρ j => (wl.pair (u := fun π x => (D (ρ.par π) (ρ.pt x)).u (j π).2.1) (artin_galois_eq_lem_8222 h.convexMeasureDef_234 ρ)
      (.intro fun _ ρ' i => ((h.u.pull ρ).core_arithmetic_exists_lem_24 ρ' fun π => ((j _).2.1, i π) :))
      (h.G.core_arithmetic_exists_lem_24 ρ fun π => ((j π).1, ⟨⟨_, (w _).1⟩, (j π).2.2⟩))
      fun π x => ⟨(ok _ _).branch, LinearRecurrenceNs4.convex_measure_mem_lem_12 (((ok _ _).cell _).2.2 2 (w _).1) _⟩ :)
  have hx {M : Γ.P → ℕ} {Q} (hQ : ArtinGaloisNs3060 Γ C (fun π => Fin (M π)) Q) :
      PolynomialRingsNs1110 Γ (fun π => Fin (M π)) fun π x j => (Q π x j).val (D π x).X.x :=
    .intro fun _ ρ j => (normSumDef_16.pl.val (h.convexMeasureDef_234.cur.pull ρ) (hQ.core_arithmetic_exists_lem_24 ρ j) (h.convexMeasureDef_234.x.pull ρ) :)
  have t := normSumDef_16.core_arithmetic_eq_lem_20320
  exact (t.elim (t.elim h.q <| t.elim (h.artinGaloisDef_934 normSumDef_16 _ fun π => (w π).1) <| t.elim (h.artinGaloisDef_934 normSumDef_16 _ fun π => (w π).2.1) <|
    t.elim hB <| t.elim (h.artinGaloisDef_934 normSumDef_16 _ fun π => (w π).2.2.1) <| t.elim (h.artinGaloisDef_934 normSumDef_16 _ fun π => (w π).2.2.2.1) <|
    t.elim (h.artinGaloisDef_934 normSumDef_16 _ fun π => (w π).2.2.2.2) hp) <| t.elim h.convexMeasureDef_234.matrix_linear_nonempty_lem_12 <| t.elim h.u <| t.elim (hx h.Q) <|
    t.elim (hx h.Q') <| t.elim (hx h.Q₁) <| t.elim (artin_galois_eq_lem_1282 normSumDef_16 h.convexMeasureDef_234.cur h.Q' h.f)
      (artin_galois_eq_lem_1282 normSumDef_16 h.convexMeasureDef_234.cur h.Q₁ h.f₁) :)

theorem ArtinGaloisNs2238.both (normSumDef_16 : tensorLiouvilleDef_22) (wl : IsWittSubspaceExistsPred86) (h : ArtinGaloisNs2238 Γ C S D) {t} (ht : PolynomialRingsNs1110 Γ (fun π => CoreArithmeticNs30 (S π)) t) :
    PolynomialRingsNs30 Γ fun π x => (D π x).MatrixLinearNs1792 ∧ t π x = ArtinGaloisNs2430.artinGaloisDef_50 (D π x).abelian_heights_le_lem_14 :=
  normSumDef_16.defs.prop_fld_24 (h.IsAnalyticLtPred normSumDef_16 wl) fun _ ρ ok => (normSumDef_16.defs.prop_fld_812 (artin_galois_eq_lem_9930 (h.pull ρ).shape)
    (R := fun π x i => t (ρ.par π) (ρ.pt x) i = ArtinGaloisNs2430.artinGaloisDef_50 (D (ρ.par π) (ρ.pt x)).abelian_heights_le_lem_14 i) fun _ ρ' j =>
      normSumDef_16.core_arithmetic_eq_lem_20320.eq ((ht.pull ρ).core_arithmetic_exists_lem_24 ρ' j) (((h.pull ρ).artinGaloisDef_50 normSumDef_16 wl ok).core_arithmetic_exists_lem_24 ρ' j)).congr fun _ _ => funext_iff

variable {n : Γ.P → ℕ} {c : ∀ π, Γ.X π → WittSubspaceNs64 (S π) (n π) → ℂ} {t : ∀ π, Γ.X π → CoreArithmeticNs30 (S π) → ℂ}
  {X : ∀ π x, Frame ℂ (C π x).K} {e : ∀ π x w, Fin (dim (S π).g w) → (C π x).K}

theorem artin_galois_eq_lem_8006 (hc : PolynomialRingsNs1110 Γ (fun π => WittSubspaceNs64 (S π) (n π)) c) :
    PolynomialRingsNs1110 Γ (fun π => Fin (S π).s) fun π x => matrix_linear_nonempty_lem_12 (c π x) :=
  .intro fun _ ρ j => (hc.core_arithmetic_exists_lem_24 ρ fun π => .inr (.inl (j π)) :)

theorem artin_galois_eq_lem_2314 (hc : PolynomialRingsNs1110 Γ (fun π => WittSubspaceNs64 (S π) (n π)) c) :
    PolynomialRingsNs1110 Γ (fun π => Fin (S π).r × Fin (S π).s) fun π x j => matrixDef_128 (c π x) j.1 j.2 :=
  .intro fun _ ρ j => (hc.core_arithmetic_exists_lem_24 ρ fun π => .inr (.inr (.inl (j π))) :)

theorem artin_galois_eq_lem_7236 (normSumDef_16 : tensorLiouvilleDef_22) (hC : ConvexMeasureNs1422 Γ C) (hS : ArtinGaloisNs2378 S) (hc : PolynomialRingsNs1110 Γ (fun π => WittSubspaceNs64 (S π) (n π)) c)
    (hX : ArtinGaloisNs1644 Γ C fun π x => (X π x).x)
    (he : ArtinGaloisNs2468 Γ C (fun π => ArtinGaloisNs2320 (S π).g (S π).n₀ (S π).n₁) fun π x j => e π x j.1 j.2) {f Q}
    (hf : ArtinGaloisNs2468 Γ C (fun π => Fin (dim (S π).g (S π).m) ⊕ Fin (S π).g) f)
    (hQ : ArtinGaloisNs3060 Γ C (fun π => Fin (S π).M ⊕ Fin (S π).M' ⊕ Fin (S π).M₁) Q) :
    ArtinGaloisNs2238 Γ C S fun π x => matrix_linear_eq_lem_14106 (c π x) (X π x) (e π x) (f π x) (Q π x) := by
  have p := core_arithmetic_eq_lem_304 hS
  refine ⟨hS, ⟨hC, hX, p.s, artin_galois_eq_lem_8006 hc⟩, artin_galois_eq_lem_2314 hc,
    .intro fun _ ρ j => (hc.core_arithmetic_exists_lem_24 ρ fun π => .inr (.inr (.inr (.inl (j π)))) :), .intro fun _ ρ j => ?_,
    .intro fun _ ρ j => (hf.core_arithmetic_exists_lem_24 ρ fun π => .inl (j π) :), .intro fun _ ρ j => (hf.core_arithmetic_exists_lem_24 ρ fun π => .inr (j π) :),
    .intro fun _ ρ j => (hQ.core_arithmetic_exists_lem_24 ρ fun π => .inl (j π) :), .intro fun _ ρ j => (hQ.core_arithmetic_exists_lem_24 ρ fun π => .inr (.inl (j π)) :),
    .intro fun _ ρ j => (hQ.core_arithmetic_exists_lem_24 ρ fun π => .inr (.inr (j π)) :)⟩
  have hw := artin_galois_eq_lem_9276 (p.n₀.comp ρ.core_arithmetic_prop_of_prime_lem_8) (p.n₁.comp ρ.core_arithmetic_prop_of_prime_lem_8) fun π => (j π).2.1.2
  refine (normSumDef_16.fn.sum (J := fun π => Fin (dim (S (ρ.par π)).g (j π).2.1)) (φ := fun π x i =>
    c (ρ.par π) (ρ.pt x) (.inr (.inr (.inr (.inr ⟨((j π).1, (j π).2.1), ((j π).2.2, i)⟩)))) •
      e (ρ.par π) (ρ.pt x) (j π).2.1 i) (hC.pull ρ) (.fin (artin_galois_mem_lem_582 (p.g.comp ρ.core_arithmetic_prop_of_prime_lem_8) hw))
    (.intro fun _ ρ' i => (normSumDef_16.fn.smul ((hC.pull ρ).pull ρ') ((hc.pull ρ).core_arithmetic_exists_lem_24 ρ' fun π =>
      .inr (.inr (.inr (.inr ⟨((j _).1, (j _).2.1), ((j _).2.2, i π)⟩))))
      ((he.pull ρ).core_arithmetic_exists_lem_24 ρ' fun π => ⟨(j _).2.1, i π⟩) :))).congr fun π x => ?_
  simp only [matrix_linear_eq_lem_14106, polynomial_rings_prop_of_matrix_det_lem_6, dite_eq_left (j π).2.1.2]

theorem artin_galois_eq_lem_378 (normSumDef_16 : tensorLiouvilleDef_22) (wl : IsWittSubspaceExistsPred86) (hC : ConvexMeasureNs1422 Γ C) (hS : ArtinGaloisNs2378 S) (hc : PolynomialRingsNs1110 Γ (fun π => WittSubspaceNs64 (S π) (n π)) c)
    (ht : PolynomialRingsNs1110 Γ (fun π => CoreArithmeticNs30 (S π)) t) (hX : ArtinGaloisNs1644 Γ C fun π x => (X π x).x)
    (he : ArtinGaloisNs2468 Γ C (fun π => ArtinGaloisNs2320 (S π).g (S π).n₀ (S π).n₁) fun π x j => e π x j.1 j.2) :
    PolynomialRingsNs30 Γ fun π x => Core (c π x) (X π x) (e π x) (t π x) := by
  obtain ⟨g, -, -, m, -, -, M, M', M₁, -, -, -⟩ := core_arithmetic_eq_lem_304 hS
  obtain ⟨d, mvpolyPolyIdealDef_142, hd⟩ := hX.1
  refine normSumDef_16.fn.ex (fun π => (S π).m * (2 * (S π).g + 2 * d π)) hC (by fun_prop) (fun π x f hf => ⟨f, ?_, hf⟩)
    fun _ ρ f hf => normSumDef_16.pl.ex (hC.pull ρ) (((FewOptimal.fin M).core_arithmetic_prop_lem_8 ((FewOptimal.fin M').core_arithmetic_prop_lem_8 (.fin M₁))).comp ρ.core_arithmetic_prop_of_prime_lem_8)
      fun _ ρ' Q hQ => ?_
  · obtain ⟨Q, o, -⟩ := hf
    have h1 : mvpolyPolyDef_1002 ℂ (X π x).x ≤ d π := hd π x
    have h2 := o.low.2.2.2
    have h3 (w) := (normSumDef_16.form ℂ (C π x).K).form (X π x) w
    rw [o.genus] at h3
    rintro (i | i)
    · exact (h3 _ _ (LinearRecurrenceNs4.convex_measure_mem_lem_12 o.basis.1 i)).trans (Nat.mul_le_mul_left _ (by omega))
    · exact (h3 _ _ (LinearRecurrenceNs4.convex_measure_mem_lem_12 o.basis.2 i)).trans (Nat.mul_le_mul (by omega) (by omega))
  · exact ((artin_galois_eq_lem_7236 (X := fun π x => X (ρ.par (ρ'.par π)) (ρ.pt (ρ'.pt x)))
      (e := fun π x => e (ρ.par (ρ'.par π)) (ρ.pt (ρ'.pt x))) normSumDef_16 ((hC.pull ρ).pull ρ')
      ((hS.comp ρ.core_arithmetic_prop_of_prime_lem_8).comp ρ'.core_arithmetic_prop_of_prime_lem_8) ((hc.pull ρ).pull ρ') ((hX.pull ρ).pull ρ') ((he.pull ρ).pull ρ') (hf.pull ρ')
      hQ).both normSumDef_16 wl ((ht.pull ρ).pull ρ') :)

theorem artin_galois_eq_lem_7120 (normSumDef_16 : tensorLiouvilleDef_22) (wl : IsWittSubspaceExistsPred86) (hC : ConvexMeasureNs1422 Γ C) (hS : ArtinGaloisNs2378 S) (hn : ArtinGaloisNs2378 n)
    (hc : PolynomialRingsNs1110 Γ (fun π => WittSubspaceNs64 (S π) (n π)) c) (ht : PolynomialRingsNs1110 Γ (fun π => CoreArithmeticNs30 (S π)) t) :
    PolynomialRingsNs30 Γ fun π x => ArtinGaloisNs2186 (c π x) (t π x) (C π x).z := by
  have p := core_arithmetic_eq_lem_304 hS
  refine normSumDef_16.defs.and (wl.model hC hn (.intro fun _ ρ j => (hc.core_arithmetic_exists_lem_24 ρ fun π => .inl (j π) :)))
    ((wl.artin_galois_prop_lem_2728 (R := fun π x X f => Core (c π x) X (artinGaloisDef_14 f) (t π x)) hC p.s (artin_galois_eq_lem_8006 hc) p.g p.n₀ p.n₁ p.L
      fun _ ρ X e hX he _ => ?_).congr fun π x => by simp only [artin_galois_eq_lem_7806])
  exact (artin_galois_eq_lem_378 (X := X) (e := e) normSumDef_16 wl (hC.pull ρ) (hS.comp ρ.core_arithmetic_prop_of_prime_lem_8) (hc.pull ρ) (ht.pull ρ) hX he).congr
    fun π x => by rw [artin_galois_eq_lem_7806]

end Arithmetic2.EffectiveForm.ArtinGaloisNs2430
