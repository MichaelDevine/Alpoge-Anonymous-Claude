import Proofs.ArtinGalois.ArtinGaloisNs1816Box
import Proofs.ArtinGalois.MatrixLinearNs28ArtinGaloisEventually

noncomputable section

namespace Arithmetic2.EffectiveForm.ArtinGaloisNs482

open Module CoreArithmeticNs3662 IntermediateField DynamicalSetting Parshin Parshin.Data2 Parshin.CoreArithmeticNs48 ArtinGaloisNs1816 Parshin.AbelianHeightsNs112.MatrixLinearNs28
open scoped Classical

abbrev WittSubspaceNs122 (r M : ℕ) : Type := Fin r × Fin M ⊕ Fin r × Fin M

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {r M : ℕ}

def Dual (X : Frame k K) (Q : Fin M → Place k K) (w : ℕ) (σ : Fin r → Fin M) (A : WittSubspaceNs122 r M → k) (f : Fin r → K) :
    Prop := LinearRecurrenceNs4 X w f ∧ (∀ t : Fin r × Fin r, A (.inl (t.1, σ t.2)) = (if t.1 = t.2 then 1 else 0 : ℕ)) ∧
  (∀ t, A (.inl t) = (Q t.2).val (f t.1)) ∧ ∀ t, A (.inr t) = (Q t.2).val (X.D (f t.1))

variable {X : Frame k K} {Q : Fin M → Place k K} {w : ℕ} {σ : Fin r → Fin M} {A A' : WittSubspaceNs122 r M → k} {f f' : Fin r → K}

theorem Dual.tensor_liouville_prop_lem_2 (h : Dual X Q w σ A f) : (val_prod_le_lem Q f).submatrix id σ = 1 := by
  ext i j
  refine (h.2.2.1 (i, σ j)).symm.trans ((h.2.1 (i, j)).trans ?_)
  simp [Matrix.one_apply]

variable [MatrixLinearNs232 k K] {s L : ℕ} {b : Fin s → k} (hb : MatrixLinearNs118 X b) (hw : 0 < w) (hL : ConvexMeasureNs1206 X s w L)
  (hQ : Set.range Q = measurableDef_6 X b L)
include hb hw hL hQ

theorem Dual.convex_measure_mem_lem_14 (core_arithmetic_eq_lem_16174 : PointBounds) (h : Dual X Q w σ A f) (h' : Dual X Q w σ A' f') : A = A' := by
  choose g hg using fun i => (Submodule.mem_span_range_iff_exists_fun k).1 (h.1.2 ▸ LinearRecurrenceNs4.convex_measure_mem_lem_12 h'.1 i)
  have e := ((core_arithmetic_eq_lem_16174 k K X s b hb L w M Q r f hw hL hQ (LinearRecurrenceNs4.convex_measure_mem_lem_12 h.1)).2.1 r (.of g)).1
  simp only [Matrix.of_apply, hg] at e
  have e1 : Matrix.of g = 1 := by
    rw [← h'.tensor_liouville_prop_lem_2, e, Matrix.submatrix_mul _ _ id id σ Function.bijective_id, h.tensor_liouville_prop_lem_2]
    simp
  obtain rfl : f = f' := funext fun i => by
    have this (j : Fin r) : g i j = if i = j then 1 else 0 := (congrFun (congrFun e1 i) j).trans Matrix.one_apply
    simp [← hg i, this]
  funext t
  rcases t with t | t
  exacts [(h.2.2.1 t).trans (h'.2.2.1 t).symm, (h.2.2.2 t).trans (h'.2.2.2 t).symm]

theorem polynomial_rings_eq_lem_2502 (no : Data2.PolynomialRingsNs74) (h : LinearRecurrenceNs4 X w f) : ∃ (σ : Fin r → Fin M) (A : WittSubspaceNs122 r M → k) (f : Fin r → K),
    Dual X Q w σ A f := by
  obtain ⟨σ, f, h1, h2⟩ := (no k K X s b hb L w M Q r f hw hL hQ (LinearRecurrenceNs4.convex_measure_mem_lem_12 h) h).1
  refine ⟨σ, Sum.elim (fun t => (Q t.2).val (f t.1)) fun t => (Q t.2).val (X.D (f t.1)), f, h1, fun t => ?_,
    fun _ => rfl, fun _ => rfl⟩
  refine (congrFun (congrFun h2 t.1) t.2).trans ?_
  simp [Matrix.one_apply]

omit hb hL hQ in
theorem Dual.lift (sp : CoreArithmeticNs48.CoreArithmeticNs134) {k' K' : Type} [Field k'] [Field K'] [Algebra k' K'] [MatrixLinearNs232 k' K']
    {φ : k →+* k'} {j : K →+* K'} {X' : Frame k' K'} {pl : Place k K → Place k' K'} (hx : X'.x = j X.x)
    (hl : MatrixLinearNs2860 (pure () : Ultrafilter Unit) (F := fun _ => K') (fun _ => φ) fun _ => j)
    (hσ : PolynomialRingsNs660 (pure () : Ultrafilter Unit) (F := fun _ => K') (fun _ => φ) (fun _ => j) fun _ => pl)
    (hg : 2 ≤ genus k K) (h : Dual X Q w σ A f) :
    Dual X' (fun i => pl (Q i)) w σ (fun t => φ (A t)) fun i => j (f i) := by
  have val (P) (u : K) : (pl P).val (j u) = φ (P.val u) := (hσ.val P u).exists.choose_spec
  have deriv_sum_eq_of_coeff_lem (u : K) : X'.D (j u) = j (X.D u) := by
    have : X'.D (j u) = j (X.D u) * X'.D (j X.x) :=
      (sp.deriv _ _ _ _ _ _ _ _ hl X (fun _ => X'.D) u).exists.choose_spec
    rwa [← hx, X'.hD, mul_one] at this
  exact ⟨((sp.forms _ _ _ _ _ _ _ _ hl X (fun _ => X') _ (.of_forall fun _ => hx) hσ w).2 hg hw r f
    h.1).exists.choose_spec,
      fun t => by simp only [h.2.1 t, map_natCast], fun t => by simp only [h.2.2.1 t, val],
      fun t => by simp only [h.2.2.2 t, deriv_sum_eq_of_coeff_lem, val]⟩

end

theorem artin_galois_exists_lem_34 (normSumDef_16 : tensorLiouvilleDef_22) (wl : IsWittSubspaceExistsPred86) {Γ : ComplexAnalyticNs64} {C X s b} {r M : Γ.P → ℕ} (w : ℕ) {A Q}
    (σ : ∀ π, Fin (r π) → Fin (M π)) (h : ArtinGaloisStruct368 Γ C X s b) (hr : ArtinGaloisNs2378 r) (hM : ArtinGaloisNs2378 M)
    (hA : PolynomialRingsNs1110 Γ (fun π => WittSubspaceNs122 (r π) (M π)) A) (hQ : ArtinGaloisNs3060 Γ C (fun π => Fin (M π)) Q) :
    PolynomialRingsNs30 Γ fun π x => ∃ f, Dual (X π x) (Q π x) w (σ π) (A π x) f := by
  obtain ⟨g, tg, hg⟩ := normSumDef_16.fn.val_fld_1770 h.cur
  obtain ⟨e, core_arithmetic_eq_lem_17194, he⟩ := h.x.1
  refine normSumDef_16.fn.ex (W := fun π => Fin (r π)) (R := fun π x f => Dual (X π x) (Q π x) w (σ π) (A π x) f)
    (fun π => w * (2 * g π + 2 * e π)) h.cur (by fun_prop) (fun π x f hf => ⟨f, fun i => ?_, hf⟩) fun Γ' ρ f hf => ?_
  · refine ((normSumDef_16.form ℂ _).form _ w _ (LinearRecurrenceNs4.convex_measure_mem_lem_12 hf.1 i)).trans ?_
    have := hg π x
    have := he π x
    gcongr
  have p := pull h ρ
  have fr := FewOptimal.fin (hr.comp ρ.core_arithmetic_prop_of_prime_lem_8)
  have combinatoricsGraphDef_404 := FewOptimal.fin (hM.comp ρ.core_arithmetic_prop_of_prime_lem_8)
  refine normSumDef_16.defs.and (wl.basis p (.const w) (hr.comp ρ.core_arithmetic_prop_of_prime_lem_8) hf) (normSumDef_16.defs.and
    (normSumDef_16.defs.prop_fld_812 (fr.sum_prod_mem_of_mvpoly_poly_lem fr) fun Γ'' υ t => normSumDef_16.core_arithmetic_eq_lem_20320.eq ((hA.pull ρ).core_arithmetic_exists_lem_24 υ fun π => .inl ((t π).1, σ _ (t π).2))
      (normSumDef_16.core_arithmetic_eq_lem_20320.nat ((ArtinGaloisNs2378.const 1).core_arithmetic_le_lem_78 fun π => by split_ifs <;> simp)))
    (normSumDef_16.defs.and (artin_galois_eq_lem_6928 normSumDef_16 p.cur fr combinatoricsGraphDef_404 (core_arithmetic_prop_lem_12 (hA.pull ρ) fun _ t => .inl t) (hQ.pull ρ) hf)
      (artin_galois_eq_lem_6928 normSumDef_16 (f := fun π x i => (X _ (ρ.pt x)).D (f π x i)) p.cur fr combinatoricsGraphDef_404 (core_arithmetic_prop_lem_12 (hA.pull ρ) fun _ t => .inr t)
        (hQ.pull ρ) (ArtinGaloisNs2468.intro fun Γ'' υ i => normSumDef_16.fn.deriv_sum_eq_of_coeff_lem (p.cur.pull υ) (p.x.pull υ) (hf.core_arithmetic_exists_lem_24 υ i)))))

structure ConvexMeasureNs1122 where
  (g n N s M : ℕ)
  ε : ℝ
  σ₁ : Fin g → Fin M
  σ₂ : Fin (dim g 2) → Fin M
  σ₃ : Fin (dim g 7) → Fin M
  σ₄ : Fin (dim g 17) → Fin M

instance : PolynomialRingsNs10 ConvexMeasureNs1122 := ⟨fun π => π.g + π.n + π.N + π.s + π.M + sz π.ε⁻¹⟩

theorem artin_galois_eq_lem_5652 (π : ConvexMeasureNs1122) : sz π = π.g + π.n + π.N + π.s + π.M + sz π.ε⁻¹ := rfl

theorem core_arithmetic_prop_of_prime_lem_8 {P : Type} [PolynomialRingsNs10 P] {ρ : P → ConvexMeasureNs1122} (h : ArtinGaloisNs2378 ρ) : (ArtinGaloisNs2378 fun π => (ρ π).g) ∧ (ArtinGaloisNs2378 fun π => (ρ π).n) ∧
    (ArtinGaloisNs2378 fun π => (ρ π).N) ∧ (ArtinGaloisNs2378 fun π => (ρ π).s) ∧ (ArtinGaloisNs2378 fun π => (ρ π).M) ∧ ArtinGaloisNs2378 fun π => (ρ π).ε⁻¹ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact h.polynomial_rings_eq_lem_4632 fun π => by simp only [artin_galois_eq_lem_5652, artin_galois_eq_lem_2354]; omega

abbrev ConvexMeasureNs106 (π : ConvexMeasureNs1122) : Type := (Box π.n ⊕ Fin π.s) ⊕ Fin π.M ⊕ (WittSubspaceNs122 π.g π.M ⊕ WittSubspaceNs122 (dim π.g 2) π.M) ⊕
  WittSubspaceNs122 (dim π.g 7) π.M ⊕ WittSubspaceNs122 (dim π.g 17) π.M

def core_arithmetic_le_lem_6 (π : ConvexMeasureNs1122) : AbelianHeightsNs136 (ConvexMeasureNs106 π) π.g π.s π.M := ⟨fun i => .inl (.inr i), fun j => .inr (.inl j),
  .of fun i j => .inr (.inr (.inl (.inl (.inl (i, j))))), .of fun i j => .inr (.inr (.inl (.inr (.inl (i, j))))),
  .of fun i j => .inr (.inr (.inr (.inl (.inl (i, j))))), .of fun i j => .inr (.inr (.inr (.inl (.inr (i, j))))),
  .of fun i j => .inr (.inr (.inr (.inr (.inl (i, j)))))⟩

section
variable (π : ConvexMeasureNs1122) {k K : Type} [Field k] [Field K] [Algebra k K] (y : ConvexMeasureNs106 π → k) (X : Frame k K)

def ConvexMeasureNs6 (Q : Fin π.M → Place k K) : Prop :=
  IsWittSubspaceExistsPred130 X (fun i => y (.inl (.inr i))) (33 * π.N ^ 2) (fun j => y (.inr (.inl j))) Q ∧
    (∃ f, Dual X Q 1 π.σ₁ (fun t => y (.inr (.inr (.inl (.inl t))))) f) ∧
    (∃ f, Dual X Q 2 π.σ₂ (fun t => y (.inr (.inr (.inl (.inr t))))) f) ∧
    (∃ f, Dual X Q 7 π.σ₃ (fun t => y (.inr (.inr (.inr (.inl t))))) f) ∧
    ∃ f, Dual X Q 17 π.σ₄ (fun t => y (.inr (.inr (.inr (.inr t))))) f

variable {π y X}

theorem coreArithmeticDef_826 {s N : ℕ} (h : deg_ne_lem X + s ≤ N) : ConvexMeasureNs1206 X s 32 (33 * N ^ 2) :=
  le_trans (artin_galois_le_lem_2206 h 32).1 (by nlinarith [Nat.le_mul_self N])

theorem ConvexMeasureNs6.convex_measure_eq_lem_4656 {z e Q} (hf : ArtinGaloisNs22 π.g 2 2 π.N π.N z X (fun i => y (.inl (.inr i))) e) (h : ConvexMeasureNs6 π y X Q) :
    ∃ D : ArtinGaloisNs2840 k K π.g π.s π.M, D.MatrixLinearNs1792 (33 * π.N ^ 2) ∧ (core_arithmetic_le_lem_6 π).map y = D.tensor_liouville_eq_lem_910 ∧ D.X = X := by
  obtain ⟨h0, ⟨f₁, h₁⟩, ⟨f₂, h₂⟩, ⟨f₃, h₃⟩, f₄, h₄⟩ := h
  refine ⟨⟨X, _, Q, f₁, f₂, f₃, f₄⟩, ⟨hf.low.1, hf.genus, hf.branch, h0.1, coreArithmeticDef_826 hf.card, h₁.1, h₂.1, h₃.1, h₄.1⟩, ?_, rfl⟩
  simp only [core_arithmetic_le_lem_6, AbelianHeightsNs136.map, ArtinGaloisNs2840.tensor_liouville_eq_lem_910, AbelianHeightsNs136.mk.injEq, true_and]
  exact ⟨funext h0.2, Matrix.ext fun i j => h₁.2.2.1 (i, j), Matrix.ext fun i j => h₂.2.2.1 (i, j),
    Matrix.ext fun i j => h₃.2.2.1 (i, j), Matrix.ext fun i j => h₃.2.2.2 (i, j), Matrix.ext fun i j => h₄.2.2.1 (i, j)⟩

end

def CoreArithmeticNs3494 (π : ConvexMeasureNs1122) (y : ConvexMeasureNs106 π → ℂ) (C : ArtinGaloisNs1732) : Prop := ∃ X e,
  ArtinGaloisNs22 π.g 2 2 π.N π.N C.z X (fun i => y (.inl (.inr i))) e ∧ ∃ Q, ConvexMeasureNs6 π y X Q

theorem artin_galois_eq_lem_2620 (normSumDef_16 : tensorLiouvilleDef_22) (wl : IsWittSubspaceExistsPred86) (Γ : ComplexAnalyticNs64) (ρ : Γ.P → ConvexMeasureNs1122) (y : ∀ π, Γ.X π → ConvexMeasureNs106 (ρ π) → ℂ) (C)
    (h : ArtinGaloisNs2378 ρ) (hy : PolynomialRingsNs1110 Γ (fun π => ConvexMeasureNs106 (ρ π)) y) (hC : ConvexMeasureNs1422 Γ C) :
    PolynomialRingsNs30 Γ fun π x => CoreArithmeticNs3494 (ρ π) (y π x) (C π x) := by
  obtain ⟨hg, -, hN, hs, hM, -⟩ := core_arithmetic_prop_of_prime_lem_8 h
  refine wl.artin_galois_prop_lem_2728 (n₀ := fun _ => 2) (n₁ := fun _ => 2) (R := fun π x X _ => ∃ Q, ConvexMeasureNs6 (ρ π) (y π x) X Q) hC hs
    (core_arithmetic_prop_lem_12 hy fun _ i => .inl (.inr i)) hg (.const 2) (.const 2) hN fun Γ' τ X e hX he _ => ?_
  have p : ArtinGaloisStruct368 Γ' (τ.sumDef_12 C) X _ _ := ⟨hC.pull τ, hX, hs.comp τ.core_arithmetic_prop_of_prime_lem_8, core_arithmetic_prop_lem_12 (hy.pull τ) fun _ i => .inl (.inr i)⟩
  refine normSumDef_16.pl.ex p.cur (.fin (hM.comp τ.core_arithmetic_prop_of_prime_lem_8)) fun Γ'' υ Q hQ => ?_
  have t := τ.core_arithmetic_prop_of_prime_lem_8.comp υ.core_arithmetic_prop_of_prime_lem_8
  have hy' := (hy.pull τ).pull υ
  have p' := pull p υ
  have d (w : ℕ) := (ArtinGaloisNs2378.const (2 * w - 1)).mul (ArtinGaloisNs2378.core_arithmetic_prop_lem_12 (g := fun _ => 1) (hg.comp t))
  exact normSumDef_16.defs.and (artin_galois_eq_lem_6630 normSumDef_16 wl p' ((ArtinGaloisNs2378.const 33).mul ((hN.comp t).pow (.const 2))) (hM.comp t)
    (core_arithmetic_prop_lem_12 hy' fun _ j => .inr (.inl j)) hQ) <| normSumDef_16.defs.and
    (artin_galois_exists_lem_34 normSumDef_16 wl 1 _ p' (hg.comp t) (hM.comp t) (core_arithmetic_prop_lem_12 hy' fun _ t => .inr (.inr (.inl (.inl t)))) hQ) <| normSumDef_16.defs.and
    (artin_galois_exists_lem_34 normSumDef_16 wl 2 _ p' (d 2) (hM.comp t) (core_arithmetic_prop_lem_12 hy' fun _ t => .inr (.inr (.inl (.inr t)))) hQ) <| normSumDef_16.defs.and
    (artin_galois_exists_lem_34 normSumDef_16 wl 7 _ p' (d 7) (hM.comp t) (core_arithmetic_prop_lem_12 hy' fun _ t => .inr (.inr (.inr (.inl t)))) hQ)
    (artin_galois_exists_lem_34 normSumDef_16 wl 17 _ p' (d 17) (hM.comp t) (core_arithmetic_prop_lem_12 hy' fun _ t => .inr (.inr (.inr (.inr t)))) hQ)

theorem artin_galois_eq_lem_6858 (core_arithmetic_eq_lem_16174 : PointBounds) (sum_le_lem_556 : ArtinGaloisNs68) (π : ConvexMeasureNs1122) (C : ArtinGaloisNs1732) : CoreArithmeticNs198 .inl fun y => CoreArithmeticNs3494 π y C := fun c => by
  have one (X : Frame ℂ C.K) (Q) : {y | (∃ e, ArtinGaloisNs22 π.g 2 2 π.N π.N C.z X (fun i => c (.inr i)) e) ∧ ConvexMeasureNs6 π y X Q ∧
      y ∘ .inl = c}.Subsingleton := by
    rintro y ⟨⟨e, hf⟩, ⟨h0, ⟨_, h₁⟩, ⟨_, h₂⟩, ⟨_, h₃⟩, _, h₄⟩, rfl⟩ y' ⟨-, ⟨h_deriv_hyp_28, ⟨_, h₁'⟩, ⟨_, h₂'⟩, ⟨_, h₃'⟩, _, h_step_hyp_36200⟩, hc⟩
    have artin_galois_mem_lem_526 := coreArithmeticDef_826 hf.card
    funext v
    rcases v with t | t | (t | t) | t | t
    exacts [(congrFun hc t).symm, (h0.2 t).trans (h_deriv_hyp_28.2 t).symm,
      congrFun (h₁.convex_measure_mem_lem_14 hf.branch (by omega) (artin_galois_mem_lem_526.mono (by omega)) h0.1 core_arithmetic_eq_lem_16174 h₁') t,
      congrFun (h₂.convex_measure_mem_lem_14 hf.branch (by omega) (artin_galois_mem_lem_526.mono (by omega)) h0.1 core_arithmetic_eq_lem_16174 h₂') t,
      congrFun (h₃.convex_measure_mem_lem_14 hf.branch (by omega) (artin_galois_mem_lem_526.mono (by omega)) h0.1 core_arithmetic_eq_lem_16174 h₃') t,
      congrFun (h₄.convex_measure_mem_lem_14 hf.branch (by omega) (artin_galois_mem_lem_526.mono (by omega)) h0.1 core_arithmetic_eq_lem_16174 h_step_hyp_36200) t]
  refine ((sum_le_lem_556 ℂ C.K C.z π.g 2 2 π.N π.s).1.biUnion fun X _ =>
    (core_arithmetic_le_lem_40 (measurableDef_6 X (fun i => c (.inr i)) (33 * π.N ^ 2)) π.M).biUnion fun Q _ => (one X Q).countable).mono ?_
  rintro y ⟨⟨X, e, h1, Q, h2⟩, rfl⟩
  obtain ⟨j, l, l', -, -, hx⟩ := h1.x
  exact Set.mem_biUnion (x := X) ⟨j, l, l', hx⟩ (Set.mem_biUnion (x := Q) h2.1.1 ⟨⟨e, h1⟩, h2, rfl⟩)

end Arithmetic2.EffectiveForm.ArtinGaloisNs482
