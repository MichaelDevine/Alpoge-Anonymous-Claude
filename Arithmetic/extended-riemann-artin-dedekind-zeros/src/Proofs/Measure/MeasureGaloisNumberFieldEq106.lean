module

public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.General.AuxModule153
public import Proofs.Measure.MeasureGaloisNumberField5
public import Proofs.Galois.GaloisNumberFieldSubmoduleEq
public import Proofs.NumberField.NumberFieldNnrealLe3
public import Proofs.Measure.MeasureGaloisNumberField217
public import Proofs.Measure.MeasurableMeasureGalois2
public import Proofs.Measure.MeasurableMeasureGalois3
public import Proofs.Measure.MeasureLinIndepZmodEq2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs1539
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


private theorem aux_eq_lem_9746 {h : AuxStruct6 L} {c : FinsetStruct h.toExt} {p : aux_sym_360 L} (S : AuxNs2966 h c p) (g : aux_sym_4202 aux_sym_247)
    (y : h.W.M.F) : S.aux_sym_27 (g • y) = g • S.aux_sym_27 y := by
  refine aux_sym_6440.aux_eq_lem_550 (D := Set.univ) dense_univ fun a _ => ?_
  show (aux_sym_6440.aux_decl_211 _ _ _ _).step a = (aux_sym_3844.aux_decl_926 (S.aux_sym_4719.hom g) (S.aux_sym_4719.aux_sym_6360 g Unit) (aux_sym_6440.aux_decl_211 _ _ _ _)).step a
  rw [aux_sym_6440.aux_sym_824, AuxStruct53.aux_eq_lem_22, AuxStruct53.aux_sym_4406, aux_sym_3844.aux_eq_lem_13902, aux_sym_6440.aux_sym_824]
  exact S.aux_sym_510 g (y.step a)

private theorem aux_eq_lem_14846 {h : AuxStruct6 L} {c : FinsetStruct h.toExt} {p : aux_sym_360 L} (S : AuxNs2966 h c p) (g : aux_sym_4202 aux_sym_247)
    (z : S.R.F) : aux_sym_2804 (g • z) = aux_sym_2804 z := by
  have h0 : g • (0 : S.R.F) = 0 := aux_sym_3844.aux_eq_zero_lem_1355 (S.aux_sym_4719.hom g) (S.aux_sym_4719.aux_sym_6360 g Unit)
  unfold aux_sym_2804
  conv_lhs => rw [← h0]
  exact _root_.dist_smul g z 0

private theorem aux_eq_lem_11918 {h : AuxStruct6 L} {c : FinsetStruct h.toExt} {p : aux_sym_360 L} (S : AuxNs2966 h c p) (g : aux_sym_4202 aux_sym_247)
    (z z' : S.R.F) : aux_sym_6129 (g • z) (g • z') = aux_sym_6129 z z' := by
  unfold aux_sym_6129
  rw [aux_eq_lem_14846, aux_eq_lem_14846, _root_.dist_smul]

omit [NumberField L] [IsGalois ℚ L] in
private theorem eq_of_finset_lem_102 (A : AuxStruct53 L) {σ : Type} (g : aux_sym_4202 aux_sym_247) (s : Finset σ) (u : σ → A.M.F) :
    g • aux_sym_4518 s u = aux_sym_4518 s fun i => g • u i := by
  unfold aux_sym_4518
  induction s.toList with
  | nil => simp only [List.map_nil, List.foldr_nil]; rw [AuxStruct53.aux_eq_lem_22, AuxStruct53.aux_sym_4690]
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [AuxStruct53.aux_eq_lem_22, AuxStruct53.aux_eq_lem_10995, ← AuxStruct53.aux_eq_lem_22, ← AuxStruct53.aux_eq_lem_22, ih]

open Classical in
theorem aux_sym_8187 (hH : AuxNs305.expNnrealDef_4 L) : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → AuxNs2220 L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, aux_sym_1797 → aux_sym_8728 E.w.D (q z))
      (τ τ' : L ≃ₐ[ℚ] L) (j₁ j₂ : ℕ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.AuxNs232 m r₁ F → E.AuxNs232 m r₂ F' → E.algHomDef_125 (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.AuxNs421 m (r₁ + r₂) Q →
      E.AuxNs421 m (r₁ + r₂) (Q * E.Υ ^ 2) → E.AuxNs421 m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, aux_sym_7570 E.w E.sc m (q z)) → E.auxDef_4480 X → j₁ < E.aux_sym_7328 → j₂ < E.aux_sym_7328 →
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j₁ (F i τ j₁ + 1)) →
      F' (j + 1) = Function.update (F' j) τ' (Function.update (F' j τ') j₂ (F' j τ' j₂ + 1)) →
      ¬ RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    (E.w.auxDef_6287 1 (X x) fun o => (0 : 𝓞 L) * E.w.algHomDef_175 1 (X y) o) = X x ∧ ∀ u : 𝓞 L,
      aux_sym_2804 (E.S.aux_sym_27 (E.finsetDef_88 (fun z => E.aux_sym_205 (F (t z).1)) q (Function.update X x (E.w.auxDef_6287 1 (X x) fun o => u * E.w.algHomDef_175 1 (X y) o)))) = aux_sym_2804 (E.S.aux_sym_27 (E.finsetDef_88 (fun z => E.aux_sym_205 (F (t z).1)) q X)) ∧
      aux_sym_2804 (E.S.aux_sym_27 (E.finsetDef_88 (fun z => E.aux_sym_205 (F' (t z).2)) q (Function.update X x (E.w.auxDef_6287 1 (X x) fun o => u * E.w.algHomDef_175 1 (X y) o)))) = aux_sym_2804 (E.S.aux_sym_27 (E.finsetDef_88 (fun z => E.aux_sym_205 (F' (t z).2)) q X)) ∧
      aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 (fun z => E.aux_sym_205 (F (t z).1)) q (Function.update X x (E.w.auxDef_6287 1 (X x) fun o => u * E.w.algHomDef_175 1 (X y) o)))) (E.S.aux_sym_27 (E.finsetDef_88 (fun z => E.aux_sym_205 (F' (t z).2)) q (Function.update X x (E.w.auxDef_6287 1 (X x) fun o => u * E.w.algHomDef_175 1 (X y) o)))) =
        aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 (fun z => E.aux_sym_205 (F (t z).1)) q X)) (E.S.aux_sym_27 (E.finsetDef_88 (fun z => E.aux_sym_205 (F' (t z).2)) q X)) := by
  intro κ
  refine ⟨0, ?_⟩
  intro E _ ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ _ hm1 _ hmn _ hF hF' _ hxy _ _ ht _ _ _ _ _ _ h_step_12497 aux_sym_5952 _ _
    _ _ _
  refine ⟨?_, fun u => ?_⟩
  · funext o
    simp only [zero_mul, auxDef_3892, aux_eq_zero_lem_1679, add_zero]
  let b := E.w.aux_decl_33 1
  let Φ : (∀ z, aux_sym_8728 E.w.D (q z)) ≃ (∀ z, aux_sym_8728 E.w.D (q z)) :=
    { toFun := fun v => Function.update v x (v x + zmodDef_268 b (q x) (u * aux_sym_1850 b (v y)))
      invFun := fun v => Function.update v x (v x - zmodDef_268 b (q x) (u * aux_sym_1850 b (v y)))
      left_inv := fun v => by
        funext z
        by_cases hz : z = x
        · subst hz; simp [Function.update_of_ne (Ne.symm hxy)]
        · simp [Function.update_of_ne hz]
      right_inv := fun v => by
        funext z
        by_cases hz : z = x
        · subst hz; simp [Function.update_of_ne (Ne.symm hxy)]
        · simp [Function.update_of_ne hz] }
  set X' := Function.update X x (E.w.auxDef_6287 1 (X x) fun o => u * E.w.algHomDef_175 1 (X y) o) with hX'
  have hW : (fun o z => X' z o) = fun o => Φ (fun z => X z o) := by
    funext o z
    by_cases hz : z = x
    · subst hz; simp [X', Φ, auxDef_3892, b]
    · simp [X', Φ, Function.update_of_ne hz]
  have hJ' : AuxNs2909 (fun o z => X' z o) := by
    rw [hW]; exact aux_sym_1069.aux_lem_17925 aux_sym_5952 Φ
  obtain ⟨g, hg⟩ := AuxNs2909.conj aux_sym_5952 hJ'
  have h_step_5611 : ∀ z, aux_decl_574 g (X z) = X' z := fun z => by
    funext o
    exact congrFun (congrFun hg o) z
  have hU : ∀ z, AuxNs2909 (X z) := (aux_iff_lem_1763.1 aux_sym_5952).1
  have hsum : ∀ a : ι → aux_sym_4209 L, (∀ z, AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m (a z)) → E.finsetDef_88 a q X' = g • E.finsetDef_88 a q X := by
    intro a ha
    unfold AuxNs3964.finsetDef_88
    rw [eq_of_finset_lem_102]
    congr 1
    funext z
    rw [← h_step_5611 z]
    exact (E.ℛ.eqv (ha z) (h_step_12497 z) g (X z) (hU z)).symm
  have h_step_6903 : ∀ f : AuxNs2220 L, (∀ τ j, f τ j ≤ m) → AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m (E.aux_sym_205 f) := fun f hf =>
    ⟨hm1, hmn, E.g, E.aux_sym_7415, E.fld_2971, AuxNs3630.aux_sym_7704 E hf⟩
  have h1 := hsum (fun z => E.aux_sym_205 (F (t z).1)) fun z => h_step_6903 _ (hF.2.2 _ (ht z).1)
  have h2 := hsum (fun z => E.aux_sym_205 (F' (t z).2)) fun z => h_step_6903 _ (hF'.2.2 _ (ht z).2)
  rw [h1, h2, aux_eq_lem_9746, aux_eq_lem_9746, aux_eq_lem_14846, aux_eq_lem_14846, aux_eq_lem_11918]
  exact ⟨rfl, rfl, rfl⟩

end aux_sym_10207.AuxNs3964.AuxNs1539

end
