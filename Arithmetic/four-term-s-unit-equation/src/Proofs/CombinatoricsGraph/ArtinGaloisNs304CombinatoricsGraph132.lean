import Proofs.CoreArithmetic.ArtinGaloisNs304StarCoreArithmeticNe
import Proofs.CoreArithmetic.ArtinGaloisNs304SumNeZero

noncomputable section
namespace Arithmetic2.ArtinGaloisNs304
open Arithmetic2.CoreArithmeticNs2070 Classical
namespace CombinatoricsGraphNs606

section CoreArithmeticNs3330
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {A : MatrixLinearNs52 l D} {j : A.I}
  (Q : CoreArithmeticNs2422 (A.c j))
local notation "K" => PadicAlgCl p

def combinatoricsGraphDef_132 (x : Q.V) : NormNormStruct4 A j x.1.1 x.1.2 (IsCoreArithmeticExistsPred22 Q.Z x.1.2) :=
  (core_arithmetic_nonempty_of_prime_norm_lem A j x.2.2.2.1 _ (Q.norm_eq_zero_lem_4 x) fun _ _ h => by rw [IsCoreArithmeticExistsPred22, IsCoreArithmeticExistsPred22, norm_le_lem_684 h]).some
abbrev CoreArithmeticNs3878 : Type := Σ x : Q.V, (combinatoricsGraphDef_132 Q x).S.Dir
def CoreArithmeticNs3786 (e e' : CoreArithmeticNs3878 Q) : Prop := e.2 = (combinatoricsGraphDef_132 Q e.1).top ∧ Q.IsCombinatoricsGraphIffPred6 e.1.1.2 e'.1.1.2 ∧
  ‖e.1.1.1 - e'.1.1.1‖ ≤ ‖e'.1.1.2‖ ∧ e'.2 = (combinatoricsGraphDef_132 Q e'.1).deriv_norm_integral_le_lem_2 e.1.1.1

theorem combinatorics_graph_prop_lem_162 (x : Q.V) : CombinatoricsGraphNs12 (A.c j) x.1.1 x.1.2 true ∧
    SchemesCurvesNs40 A j x.1.1 x.1.2 true ((combinatoricsGraphDef_132 Q x).S.w (combinatoricsGraphDef_132 Q x).top) := by
  have h := ((combinatoricsGraphDef_132 Q x).side (combinatoricsGraphDef_132 Q x).top).1
  rw [(combinatoricsGraphDef_132 Q x).prop_fld_96] at h
  have a := x.2.2.2.1
  exact ⟨⟨a.1, a.2.1, by simpa using ⟨a.2.2.1, by simpa using a.2.2.2.le⟩⟩, by simpa using h⟩

theorem combinatorics_graph_eq_lem_4442 (x : Q.V) (d : (combinatoricsGraphDef_132 Q x).S.Dir) (hd : d ≠ (combinatoricsGraphDef_132 Q x).top) :
    IsCoreArithmeticExistsPred22 Q.Z x.1.2 ((combinatoricsGraphDef_132 Q x).matrix_linear_eq_lem_3254 d) = (combinatoricsGraphDef_132 Q x).matrix_linear_eq_lem_3254 d ∧ CombinatoricsGraphNs12 (A.c j) ((combinatoricsGraphDef_132 Q x).matrix_linear_eq_lem_3254 d) x.1.2 false ∧
    SchemesCurvesNs40 A j ((combinatoricsGraphDef_132 Q x).matrix_linear_eq_lem_3254 d) x.1.2 false ((combinatoricsGraphDef_132 Q x).S.w d) := by
  obtain ⟨h1, h2⟩ := (combinatoricsGraphDef_132 Q x).all d hd
  have e := ((combinatoricsGraphDef_132 Q x).norm_ne_fld _ h1).2
  rw [← h2] at e
  have a := x.2.2.2.1
  refine ⟨e.symm, ⟨e ▸ (Q.norm_eq_zero_lem_4 x _ h1).2, a.2.1, ?_⟩, by simpa [hd] using ((combinatoricsGraphDef_132 Q x).side d).1⟩
  rw [if_neg Bool.false_ne_true]
  exact ⟨a.2.2.1.le, move a.2.2.2 (by rwa [norm_sub_rev])⟩

theorem combinatorics_graph_ne_lem_42 {e e' : CoreArithmeticNs3878 Q} (h : CoreArithmeticNs3786 Q e e') : e'.2 ≠ (combinatoricsGraphDef_132 Q e'.1).top ∧ (combinatoricsGraphDef_132 Q e'.1).matrix_linear_eq_lem_3254 e'.2 = e.1.1.1 := by
  have := (combinatoricsGraphDef_132 Q e'.1).norm_ne_fld _ h.2.2.1
  rw [Q.norm_eq_zero_lem_2 e.1 h.2.1, ← h.2.2.2] at this
  exact this

theorem combinatorics_graph_eq_zero_lem_536 (x : Q.V) (h : x.1.1 = 0) :
    (combinatoricsGraphDef_132 Q x).deriv_norm_integral_le_lem_2 0 ≠ (combinatoricsGraphDef_132 Q x).top ∧ (combinatoricsGraphDef_132 Q x).matrix_linear_eq_lem_3254 ((combinatoricsGraphDef_132 Q x).deriv_norm_integral_le_lem_2 0) = 0 := by
  have hm : (0 : K) ∈ Q.Z ∩ IsNormAbsLtPred 0 x.1.2 := ⟨Q.zero, core_arithmetic_mem_lem_398 x.2.2.2.1.2.1⟩
  have := (combinatoricsGraphDef_132 Q x).norm_ne_fld 0 (by simp [h])
  rwa [IsCoreArithmeticExistsPred22, if_pos ⟨0, hm⟩, norm_eq_zero_lem_34 hm] at this

theorem convexMeasureDef_898 (hc : A.c j ≠ 0) (x : Q.V) (h : x.1.1 = 0) (d : (combinatoricsGraphDef_132 Q x).S.Dir) (hd : (combinatoricsGraphDef_132 Q x).matrix_linear_eq_lem_3254 d = 0) :
    TensorRestricts (combinatoricsGraphDef_132 Q x).S d ∧ A.drop (j, (combinatoricsGraphDef_132 Q x).matrix_linear_eq_lem_3254 d) ((combinatoricsGraphDef_132 Q x).S.w d) ≤ 0 := by
  refine ⟨core_arithmetic_prop_lem_1006 A j hc (h ▸ x.2.2.2.1) _ d (by rw [(combinatoricsGraphDef_132 Q x).polynomial_rings_lt_lem_158, h]) (hd ▸ ((combinatoricsGraphDef_132 Q x).side d).1), ?_⟩
  by_cases e : d = (combinatoricsGraphDef_132 Q x).top
  · subst e
    rw [(combinatoricsGraphDef_132 Q x).prop_fld_96]
    exact (CombinatoricsGraphCutNs2 A j (combinatorics_graph_prop_lem_162 Q x).1 (combinatorics_graph_prop_lem_162 Q x).2).2.2.2 rfl
  · exact (CombinatoricsGraphCutNs2 A j (combinatorics_graph_eq_lem_4442 Q x d e).2.1 (combinatorics_graph_eq_lem_4442 Q x d e).2.2).2.2.1 hc hd

theorem combinatorics_graph_exists_of_norm_lem (x : Q.V) (h : ∃ g ∈ Q.G, ‖x.1.2‖ < ‖g‖) : ∃ e', CoreArithmeticNs3786 Q ⟨x, (combinatoricsGraphDef_132 Q x).top⟩ e' := by
  obtain ⟨g, hg, hn⟩ := Q.InjSurjStruct _ h
  obtain ⟨y, e, hy⟩ := Q.norm_le_lem_6 x.2.1 hg (x.2.2.2.1.2.2.2.trans_le (max_le_max le_rfl hn.1.le))
  exact ⟨⟨y, (combinatoricsGraphDef_132 Q y).deriv_norm_integral_le_lem_2 x.1.1⟩, rfl, e ▸ hn, e ▸ hy, rfl⟩

theorem artin_galois_exists_lem_20 (base : Set F) (T : A.I × K → Set F) (T' : K → Set F) (hT : ∀ a, T (j, a) ⊆ T' a)
    (hq : ∀ a, ∀ g ∈ base, ∀ h ∈ base, h / g ∈ T' a)
    (IsConvexMeasureExistsPred82 : ∀ a, ArtinGaloisNs846 (A.c j) a → (∃ g ∈ base, IsPolynomialRingsIffPred48 ((A.H j).u a g) ≠ 0) → a ∈ Q.Z)
    (hL : ∀ a ∈ Q.Z, ∀ σ w' ρ w, CombinatoricsGraphNs12 (A.c j) a σ false → SchemesCurvesNs40 A j a σ false w' → CombinatoricsGraphNs12 (A.c j) a ρ true →
      SchemesCurvesNs40 A j a ρ true w → Q.IsCombinatoricsGraphIffPred6 ρ σ → CoreArithmeticNs2200 (T' a) w w')
    (hE : ∀ a ∈ Q.Z, ∀ σ w', CombinatoricsGraphNs12 (A.c j) a σ false → SchemesCurvesNs40 A j a σ false w' → ArtinGaloisNs846 (A.c j) a →
      (¬ ∃ g ∈ Q.G, ‖g‖ < ‖σ‖) → A.IsCoreArithmeticExistsPred140 (T' a) (j, a) w') : Nonempty (ArtinGaloisNs1844 A base T j) := by
  obtain ⟨coreArithmeticDef_1672, t0, mkPlacedTensor, core_arithmetic_eq_lem_19620⟩ := Q.top
  obtain ⟨xl, convexMeasureDef_642, ln, IsSubmoduleAbsExistsPred58⟩ := Q.low
  have mono : ∀ {a w w'}, CoreArithmeticNs2200 (T' a) w w' → CoreArithmeticNs2200 (T (j, a)) w w' :=
    fun ⟨len, h1, h2⟩ => ⟨len, h1, fun g hg => h2 g (hT _ hg)⟩
  have h_step_hyp_33010 : ∀ {a w}, A.IsCoreArithmeticExistsPred140 (T' a) (j, a) w → A.IsCoreArithmeticExistsPred140 (T (j, a)) (j, a) w :=
    fun h => ⟨h.1, fun g hg => h.2 g (hT _ hg)⟩
  have IsInjLePred4 : ∀ e e', CoreArithmeticNs3786 Q e e' → (combinatoricsGraphDef_132 Q e.1).matrix_linear_eq_lem_3254 e.2 = (combinatoricsGraphDef_132 Q e'.1).matrix_linear_eq_lem_3254 e'.2 ∧
      CoreArithmeticNs2200 (T (j, (combinatoricsGraphDef_132 Q e.1).matrix_linear_eq_lem_3254 e.2)) ((combinatoricsGraphDef_132 Q e.1).S.w e.2) ((combinatoricsGraphDef_132 Q e'.1).S.w e'.2) := by
    rintro ⟨x, d⟩ e' h
    obtain rfl : d = (combinatoricsGraphDef_132 Q x).top := h.1
    obtain ⟨h1, h2⟩ := combinatorics_graph_ne_lem_42 Q h
    have h3 := (combinatorics_graph_eq_lem_4442 Q e'.1 e'.2 h1).2
    rw [h2] at h3 ⊢
    dsimp only
    rw [(combinatoricsGraphDef_132 Q x).prop_fld_96]
    exact ⟨rfl, mono (hL _ x.2.1 _ _ _ _ h3.1 h3.2 (combinatorics_graph_prop_lem_162 Q x).1 (combinatorics_graph_prop_lem_162 Q x).2 h.2.1)⟩
  have zmodDef_122 : ∀ e e', CoreArithmeticNs3786 Q e e' → e.1.1.1 = 0 → e'.1.1.1 = 0 := fun e e' h h0 =>
    Q.polynomial_rings_eq_zero_of_mvpoly_poly_lem _ (by simpa [h0] using h.2.2.1)
  have core_arithmetic_eq_lem_14220 : ∀ a ∈ Q.Z, ArtinGaloisNs846 (A.c j) a → ∃ e : CoreArithmeticNs3878 Q, (combinatoricsGraphDef_132 Q e.1).matrix_linear_eq_lem_3254 e.2 = a ∧
      A.IsCoreArithmeticExistsPred140 (T' a) (j, a) ((combinatoricsGraphDef_132 Q e.1).S.w e.2) := by
    intro a ha hi
    obtain ⟨matrixLinearDef_936, h0, -⟩ := Q.matrix_linear_mem_of_mvpoly_poly_lem_134
    obtain ⟨g, hg, hn⟩ := Q.InjSurjStruct 0 ⟨matrixLinearDef_936, h0, by simpa using (Q.sum_mem_of_ideal_lem_10 matrixLinearDef_936 h0).1⟩
    obtain ⟨x, e, hx⟩ := Q.norm_le_lem_6 ha hg (hi.2.elim (fun h => lt_max_of_lt_right (h ▸ hn.1)) lt_max_of_lt_left)
    subst e
    obtain ⟨h1, h2⟩ := (combinatoricsGraphDef_132 Q x).norm_ne_fld a hx
    have hm : a ∈ Q.Z ∩ IsCoreArithmeticLtPred24 a 0 := ⟨ha, core_arithmetic_ne_zero_lem_492 _ _⟩
    have h3 : IsCoreArithmeticExistsPred22 Q.Z x.1.2 a = a := by
      rw [IsCoreArithmeticExistsPred22, Q.IsSubmoduleIffPred ha hn, if_pos ⟨a, hm⟩]
      simpa [IsCoreArithmeticLtPred24, sub_eq_zero] using (core_arithmetic_eq_zero_lem_968 ⟨a, hm⟩).2
    have h4 := (combinatorics_graph_eq_lem_4442 Q x _ h1).2
    rw [h2, h3] at h4
    exact ⟨⟨x, (combinatoricsGraphDef_132 Q x).deriv_norm_integral_le_lem_2 a⟩, h2.trans h3, hE a ha _ _ h4.1 h4.2 hi
      fun ⟨g', h', h''⟩ => hn.2 g' h' ⟨by simpa using (Q.sum_mem_of_ideal_lem_10 g' h').1, h''⟩⟩
  refine ⟨{
    V := Q.V
    finite := Q.convex_measure_eq_of_measurable_lem
    S := fun x => (combinatoricsGraphDef_132 Q x).S
    src := fun e => (j, (combinatoricsGraphDef_132 Q e.1).matrix_linear_eq_lem_3254 e.2)
    convex_measure_eq_lem_4730 := ?_
    Edge := fun e e' => CoreArithmeticNs3786 Q e e' ∨ CoreArithmeticNs3786 Q e' e
    symm := fun _ _ h => h.symm
    edge := ?_
    port := fun b => match b with
      | true => ⟨coreArithmeticDef_1672, (combinatoricsGraphDef_132 Q coreArithmeticDef_1672).top⟩
      | false => ⟨xl, (combinatoricsGraphDef_132 Q xl).deriv_norm_integral_le_lem_2 0⟩
    prop_fld_382 := ?_
    link := ?_
    kinds := ?_
    conn := ?_
    core := fun x => A.c j ≠ 0 ∧ x.1.1 = 0
    up := fun x => (combinatoricsGraphDef_132 Q x).top
    coreArithmeticDef_2112 := fun x b => if b then (combinatoricsGraphDef_132 Q x).top else (combinatoricsGraphDef_132 Q x).deriv_norm_integral_le_lem_2 0
    height := fun x => (Q.G.filter fun g => ‖g‖ < ‖x.1.2‖).card
    side := ?_
    prop_fld_1640 := ?_
    IsCardSumLePred6 := ?_
    full := ?_
    marks := ?_ }⟩
  · rintro ⟨x, d⟩
    by_cases e : d = (combinatoricsGraphDef_132 Q x).top
    · subst e
      have h := CombinatoricsGraphCutNs2 A j (combinatorics_graph_prop_lem_162 Q x).1 (combinatorics_graph_prop_lem_162 Q x).2
      refine ⟨?_, ((combinatoricsGraphDef_132 Q x).side _).2, ?_⟩ <;> dsimp only <;> rw [(combinatoricsGraphDef_132 Q x).prop_fld_96]
      exacts [h.1, h.2.1]
    · have h := CombinatoricsGraphCutNs2 A j (combinatorics_graph_eq_lem_4442 Q x d e).2.1 (combinatorics_graph_eq_lem_4442 Q x d e).2.2
      exact ⟨h.1, ((combinatoricsGraphDef_132 Q x).side _).2, h.2.1⟩
  · rintro e e' (h | h)
    · exact ⟨Prod.ext rfl (IsInjLePred4 e e' h).1, (IsInjLePred4 e e' h).2⟩
    · exact ⟨Prod.ext rfl (IsInjLePred4 e' e h).1.symm, (IsInjLePred4 e' e h).1 ▸ combinatorics_graph_prop_lem_1062 (IsInjLePred4 e' e h).2⟩
  · rintro (_ | _)
    · exact Prod.ext rfl (combinatorics_graph_eq_zero_lem_536 Q xl convexMeasureDef_642).2
    · exact Prod.ext rfl ((combinatoricsGraphDef_132 Q coreArithmeticDef_1672).prop_fld_96.trans t0)
  · rintro (_ | _) hb w hw
    · have h := (combinatorics_graph_eq_lem_4442 Q xl _ (combinatorics_graph_eq_zero_lem_536 Q xl convexMeasureDef_642).1).2
      rw [(combinatorics_graph_eq_zero_lem_536 Q xl convexMeasureDef_642).2] at h
      exact mono (hL 0 Q.zero _ _ _ _ h.1 h.2 ⟨Or.inr rfl, hb rfl, by simpa using (A.H j).thin⟩
        (combinatorics_graph_prop_lem_846 A j hw) ln)
    · have h := combinatorics_graph_prop_lem_162 Q coreArithmeticDef_1672
      exact combinatorics_graph_prop_lem_1062 (mono (hL 0 Q.zero 1 w _ _ ⟨Or.inr rfl, one_ne_zero, by simpa using (A.H j).thin⟩
        (combinatorics_graph_prop_lem_846 A j hw) (t0 ▸ h.1) (t0 ▸ h.2) mkPlacedTensor))
  · rintro ⟨x, d⟩
    by_cases e : d = (combinatoricsGraphDef_132 Q x).top
    · subst e
      by_cases h : ∃ g ∈ Q.G, ‖x.1.2‖ < ‖g‖
      · obtain ⟨e', h'⟩ := combinatorics_graph_exists_of_norm_lem Q x h
        exact Or.inl ⟨e', Or.inl h'⟩
      · obtain rfl := core_arithmetic_eq_lem_19620 x h
        exact Or.inr (Or.inl ⟨true, by simp, rfl⟩)
    obtain ⟨s1, s2, witt_subspace_eq_lem_2272⟩ := combinatorics_graph_eq_lem_4442 Q x d e
    obtain ⟨a1, a2⟩ := (combinatoricsGraphDef_132 Q x).all d e
    by_cases coeff_ne_zero_of_val_lem : (Q.Z ∩ IsNormAbsLtPred ((combinatoricsGraphDef_132 Q x).matrix_linear_eq_lem_3254 d) x.1.2).Nonempty
    swap
    · refine Or.inr (Or.inr (Or.inl (CombinatoricsGraphCutNs4 A j base s2 witt_subspace_eq_lem_2272 fun a ha => ?_)))
      have hi := core_arithmetic_prop_of_norm_lem_16 x.2.2.2.1 a1 (fun h => coeff_ne_zero_of_val_lem ⟨0, Q.zero, h⟩) ha
      exact ⟨hi, fun g hg => by_contra fun h => coeff_ne_zero_of_val_lem ⟨a, IsConvexMeasureExistsPred82 a hi ⟨g, hg, h⟩, ha⟩⟩
    rw [IsCoreArithmeticExistsPred22, if_pos coeff_ne_zero_of_val_lem] at s1
    have hz : (combinatoricsGraphDef_132 Q x).matrix_linear_eq_lem_3254 d ∈ Q.Z := s1 ▸ (core_arithmetic_eq_zero_lem_968 coeff_ne_zero_of_val_lem).1
    have inner : ¬ ArtinGaloisNs846 (A.c j) ((combinatoricsGraphDef_132 Q x).matrix_linear_eq_lem_3254 d) → (∀ g ∈ Q.G, ¬ (‖A.c j‖ < ‖g‖ ∧ ‖g‖ < ‖x.1.2‖)) →
        A.c j ≠ 0 ∧ (⟨x, d⟩ : CoreArithmeticNs3878 Q) = ⟨xl, (combinatoricsGraphDef_132 Q xl).deriv_norm_integral_le_lem_2 0⟩ := by
      intro hi hg
      have matrix_linear_eq_lem_4104 : (combinatoricsGraphDef_132 Q x).matrix_linear_eq_lem_3254 d = 0 := (Q.ok _ hz).resolve_left hi
      have x0 : x.1.1 = 0 := Q.polynomial_rings_eq_zero_of_mvpoly_poly_lem x (by simpa [matrix_linear_eq_lem_4104] using a1)
      obtain rfl := IsSubmoduleAbsExistsPred58 x x0 ⟨by simpa [x0] using x.2.2.2.1.2.2.2, hg⟩
      rw [matrix_linear_eq_lem_4104] at a2
      exact ⟨fun h => hi ⟨by simp [matrix_linear_eq_lem_4104], Or.inl h⟩, by rw [← a2]⟩
    by_cases hb : ∃ g ∈ Q.G, ‖g‖ < ‖x.1.2‖
    · obtain ⟨g, hg, hn⟩ := Q.IsPolynomialRingsLePred _ hb
      by_cases hc : ‖A.c j‖ < max ‖(combinatoricsGraphDef_132 Q x).matrix_linear_eq_lem_3254 d‖ ‖g‖
      · rw [Q.IsSubmoduleIffPred hz hn] at s1
        exact Or.inl ⟨⟨⟨(_, g), hz, hg, ⟨Q.ok _ hz, (Q.sum_mem_of_ideal_lem_10 g hg).1, (Q.sum_mem_of_ideal_lem_10 g hg).2, hc⟩, s1⟩, (combinatoricsGraphDef_132 Q _).top⟩,
          Or.inr ⟨rfl, hn, a1, a2⟩⟩
      · have h := inner (fun hi => hc (hi.2.elim (fun h => lt_max_of_lt_right (by simpa [h] using (Q.sum_mem_of_ideal_lem_10 g hg).1))
          lt_max_of_lt_left)) fun g' h' h'' =>
            hn.2 g' h' ⟨((le_max_right _ _).trans (not_lt.1 hc)).trans_lt h''.1, h''.2⟩
        exact Or.inr (Or.inl ⟨false, fun _ => h.1, h.2⟩)
    · by_cases hi : ArtinGaloisNs846 (A.c j) ((combinatoricsGraphDef_132 Q x).matrix_linear_eq_lem_3254 d)
      · exact Or.inr (Or.inr (Or.inr (h_step_hyp_33010 (hE _ hz _ _ s2 witt_subspace_eq_lem_2272 hi hb))))
      · have h := inner hi fun g' h' h'' => hb ⟨g', h', h''.2⟩
        exact Or.inr (Or.inl ⟨false, fun _ => h.1, h.2⟩)
  · intro x
    induction hn : (Q.G.filter fun g => ‖x.1.2‖ < ‖g‖).card using Nat.strong_induction_on generalizing x with
    | _ n ih =>
      by_cases h : ∃ g ∈ Q.G, ‖x.1.2‖ < ‖g‖
      · obtain ⟨e', h'⟩ := combinatorics_graph_exists_of_norm_lem Q x h
        refine (ih _ (hn ▸ Finset.card_lt_card ⟨fun g hg => ?_, fun hs => ?_⟩) e'.1 rfl).tail
          ⟨e'.2, _, Or.inr h'⟩
        · rw [Finset.mem_filter] at hg ⊢
          exact ⟨hg.1, h'.2.1.1.trans hg.2⟩
        · exact lt_irrefl _ (Finset.mem_filter.1 (hs (Finset.mem_filter.2 ⟨e'.1.2.2.1, h'.2.1.1⟩))).2
      · obtain rfl := core_arithmetic_eq_lem_19620 x h
        exact Relation.ReflTransGen.refl
  · rintro e e' (h | h)
    · by_cases hc : A.c j ≠ 0 ∧ e.1.1.1 = 0
      · have h0 := convexMeasureDef_898 Q hc.1 e.1 hc.2 e.2 (by rw [h.1, (combinatoricsGraphDef_132 Q e.1).prop_fld_96, hc.2])
        exact Or.inr (Or.inr ⟨hc, ⟨hc.1, zmodDef_122 e e' h hc.2⟩, h0.1, h0.2, true, h.1⟩)
      · exact Or.inr (Or.inl ⟨hc, h.1⟩)
    · by_cases hc : A.c j ≠ 0 ∧ e'.1.1.1 = 0
      · have h0 := convexMeasureDef_898 Q hc.1 e.1 (zmodDef_122 e' e h hc.2) e.2 ((combinatorics_graph_ne_lem_42 Q h).2.trans hc.2)
        exact Or.inr (Or.inr ⟨⟨hc.1, zmodDef_122 e' e h hc.2⟩, hc, h0.1, h0.2, false, by simpa [hc.2] using h.2.2.2⟩)
      · refine Or.inl ⟨hc, h.1, Finset.card_lt_card ⟨fun g hg => ?_, fun hs => ?_⟩⟩
        · rw [Finset.mem_filter] at hg ⊢
          exact ⟨hg.1, hg.2.trans h.2.1.1⟩
        · exact lt_irrefl _ (Finset.mem_filter.1 (hs (Finset.mem_filter.2 ⟨e'.1.2.2.1, h.2.1.1⟩))).2
  · rintro (_ | _) hb
    · have h0 := convexMeasureDef_898 Q (hb rfl) xl convexMeasureDef_642 _ (combinatorics_graph_eq_zero_lem_536 Q xl convexMeasureDef_642).2
      rw [(combinatorics_graph_eq_zero_lem_536 Q xl convexMeasureDef_642).2] at h0
      exact Or.inr ⟨hb rfl, ⟨hb rfl, convexMeasureDef_642⟩, h0.1, h0.2, false, rfl⟩
    · by_cases hc : A.c j = 0
      · exact Or.inl ⟨fun h => h.1 hc, rfl⟩
      · have h0 := convexMeasureDef_898 Q hc coreArithmeticDef_1672 t0 _ ((combinatoricsGraphDef_132 Q coreArithmeticDef_1672).prop_fld_96.trans t0)
        rw [(combinatoricsGraphDef_132 Q coreArithmeticDef_1672).prop_fld_96.trans t0] at h0
        exact Or.inr ⟨hc, ⟨hc, t0⟩, h0.1, h0.2, true, rfl⟩
  · intro x _
    dsimp only
    rw [(combinatoricsGraphDef_132 Q x).prop_fld_96]
    exact (CombinatoricsGraphCutNs2 A j (combinatorics_graph_prop_lem_162 Q x).1 (combinatorics_graph_prop_lem_162 Q x).2).2.2.2 rfl
  · intro g hg h hh a hi h0
    obtain ⟨h1, h2⟩ := core_arithmetic_ne_zero_lem_732 _ ((A.H j).place a hi).1.1 g h h0
    obtain ⟨e, -, he⟩ := core_arithmetic_eq_lem_14220 a (IsConvexMeasureExistsPred82 a hi (h2.elim (fun h' => ⟨g, hg, h'⟩) fun h' => ⟨h, hh, h'⟩)) hi
    have h3 := not_le.1 fun h' => h1 ((he.2 _ (hq a g hg h hh)).2.1 h')
    rw [map_div₀] at h3
    refine ⟨e.1, e.2, not_le.1 fun h' => absurd h3 (not_lt.2 (div_le_one_of_le₀ h' zero_le'))⟩
  · intro a hi h
    obtain ⟨e, h1, h2⟩ := core_arithmetic_eq_lem_14220 a (IsConvexMeasureExistsPred82 a hi h) hi
    exact ⟨e, Prod.ext rfl h1, h_step_hyp_33010 h2⟩

theorem combinatorics_graph_nonempty_lem (A : MatrixLinearNs52 l D) (base : Set F) (T : A.I × K → Set F) (hb : base.Finite)
    (hT : ∀ s, (T s).Finite) (j : A.I) : Nonempty (ArtinGaloisNs1844 A base T j) := by
  choose R hR hR' using fun a => norm_ne_zero_lem_92 A j a (T (j, a) ∪ Set.image2 (· / ·) base base)
    ((hT _).union (hb.image2 _ hb))
  have IsConvexMeasureExistsPred82 := (CombinatoricsGraphCutNs A j base hb).insert 0
  obtain ⟨G, g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩ := norm_exists_lem_38 (A.c j) (A.H j).thin _
    ((IsConvexMeasureExistsPred82.biUnion fun a _ => hR a).union (IsConvexMeasureExistsPred82.image2 (· - ·) IsConvexMeasureExistsPred82))
  have ok : ∀ z ∈ insert 0 {a | ArtinGaloisNs846 (A.c j) a ∧ ∃ g ∈ base, IsPolynomialRingsIffPred48 ((A.H j).u a g) ≠ 0}, ArtinGaloisNs846 (A.c j) z ∨ z = 0 :=
    fun z hz => hz.elim Or.inr fun h => Or.inl h.1
  refine artin_galois_exists_lem_20 ⟨_, G, IsConvexMeasureExistsPred82, Set.mem_insert _ _, ok, g1, g2, coreArithmeticDef_2204, fun z hz z' hz' coeff_ne_zero_of_val_lem => artin_galois_eq_lem_10278 _
    (Or.inr (Set.mem_image2_of_mem hz hz')) (sub_ne_zero.2 coeff_ne_zero_of_val_lem) ((det_eq_lem_342 z 0 z').trans_lt (max_lt
      (by simpa using val_lt_of_irred_lem (ok z hz)) (by simpa using val_lt_of_irred_lem (ok z' hz'))))⟩ base T _
    (fun _ => Set.subset_union_left) (fun a g hg h hh => Or.inr (Set.mem_image2_of_mem hh hg))
    (fun a hi h => Or.inr ⟨hi, h⟩) ?_ ?_
  · intro a ha σ w' ρ w d1 s1 d2 s2 hn
    refine (hR' a σ w' d1 s1).1 ρ w d2 s2 hn.1 fun r hr h => ?_
    have h1 : ‖σ‖ ≤ 1 := by have := d1.2.2; rw [if_neg Bool.false_ne_true] at this; exact this.1
    obtain ⟨g, hg, e⟩ := artin_galois_eq_lem_10278 r (Or.inl (Set.mem_biUnion ha hr))
      (norm_pos_iff.1 ((norm_nonneg ρ).trans_lt h.1)) (h.2.trans_le h1)
    exact hn.2 g hg (e ▸ h)
  · intro a ha σ w' d1 s1 hi hn
    refine (hR' a σ w' d1 s1).2 hi fun r hr h0 => not_lt.1 fun h => ?_
    have h1 : ‖σ‖ ≤ 1 := by have := d1.2.2; rw [if_neg Bool.false_ne_true] at this; exact this.1
    obtain ⟨g, hg, e⟩ := artin_galois_eq_lem_10278 r (Or.inl (Set.mem_biUnion ha hr)) h0 (h.trans_le h1)
    exact hn ⟨g, hg, e ▸ h⟩
end CoreArithmeticNs3330

end CombinatoricsGraphNs606

end Arithmetic2.ArtinGaloisNs304
