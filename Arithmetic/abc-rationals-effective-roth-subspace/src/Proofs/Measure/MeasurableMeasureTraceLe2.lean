import Proofs.Measure.MeasureMvpolyTrace
import Proofs.Measure.MeasurableMeasureSubalgebraIff
import Proofs.Submodule.SubmoduleAlgHomSubalgebra
import Proofs.LinearMap.LinearMapTendstoNhdsLe
import Proofs.Matrix.MatrixLinearMapRingHom11
import Proofs.Measure.MeasureMatrixFilterEq

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.AuxNs6095
open aux_sym_4249 aux_sym_4249.aux_sym_3844 aux_sym_4249.AuxStruct26 aux_sym_4249.AuxNs4096.AuxNs5507

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {Ω : aux_sym_3844.{0} (aux_sym_7328 p)} {κ : ℝ}

private theorem aux_le_lem_5506 (X : AuxStruct92 p Ω j κ) {E F : Set (AuxNs34 B)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (h : E ⊆ F) : X.C.cell E ≤ X.C.cell F :=
  X.C.aux_le_lem_9417 hE hF h.eventuallyLE

private theorem le_of_measurable_lem_17 (X : AuxStruct92 p Ω j κ) (P : aux_sym_5591) {E F : Set (AuxNs34 B)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (h : E ∩ P.aux_sym_7723 ⊆ F) : X.aux_sym_79 P (X.C.cell E) ≤ X.aux_sym_79 P (X.C.cell F) := by
  have hM : MeasurableSet (P.aux_sym_2331 : Set (AuxNs34 B)) := P.measurable_lem_72
  have hK := hM.diff P.measurable_lem_13
  rw [SubmoduleAlgHomNs3.aux_iff_lem_1004, AuxStruct92.M, AuxStruct92.AuxNs187, ← X.C.measurable_fld_2 _ _ hE hM,
    ← X.C.measurable_fld_2 _ _ hF hM, ← X.C.measurable_fld_5 _ _ (hF.inter hM) hK]
  refine aux_le_lem_5506 X (hE.inter hM) ((hF.inter hM).union hK) fun ω hω => ?_
  by_cases hR : ω ∈ P.aux_sym_7723
  exacts [Or.inl ⟨h ⟨hω.1, hR⟩, hω.2⟩, Or.inr ⟨hω.2, hR⟩]

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem measurable_eq_lem_2 [Finite B] (P : aux_sym_5591) (D : ℕ) (H : Set (B → ℕ)) :
    MeasurableSet {ω : AuxNs34 B | ∃ h ∈ H, ∀ β, AuxStruct92.aux_sym_242 (p := p) P D ω β = h β} := by
  have m : Measurable (AuxStruct92.aux_sym_242 (p := p) P D : AuxNs34 B → B → ℤ) :=
    Measurable.of_eval fun β => (((measurable_pi_apply β).fst).mul_const _).floor.const_sub _
  exact m (MeasurableSet.of_discrete (s := {k | ∃ h ∈ H, ∀ β, k β = (h β : ℤ)}))

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem aux_eq_lem_13653 (P : aux_sym_5591) (D : ℕ) {ω : AuxNs34 B} (hω : ω ∈ P.aux_sym_7723) :
    ∃ h : B → ℕ, ∀ β, AuxStruct92.aux_sym_242 (p := p) P D ω β = h β := by
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ D := by positivity
  refine ⟨fun β => (AuxStruct92.aux_sym_242 (p := p) P D ω β).toNat, fun β => ?_⟩
  have aux_sym_6589 := hω.1 β
  have hx := hω.2 β
  simp only [aux_sym_4028] at aux_sym_6589
  have : ⌊(ω β).1 * (p : ℝ) ^ D⌋ ≤ ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ :=
    Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [aux_sym_6589.2, hx.1]) hq)
  simp only [AuxStruct92.aux_sym_242]
  omega

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem aux_lt_lem_154 (P : aux_sym_5591) (D : ℕ) {ω : AuxNs34 B} {β : B} {h : ℕ}
    (e : AuxStruct92.aux_sym_242 (p := p) P D ω β = h) : |P.y ω β * (p : ℝ) ^ D - h| < 1 := by
  have e' : ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ : ℝ) - ⌊(ω β).1 * (p : ℝ) ^ D⌋) = h := by
    simpa only [AuxStruct92.aux_sym_242, Int.cast_sub, Int.cast_natCast] using congrArg ((↑) : ℤ → ℝ) e
  rw [← e', aux_sym_5591.y, sub_mul, abs_lt]
  constructor <;> linarith [Int.floor_le ((P.A + P.Δ) * (p : ℝ) ^ D),
    Int.lt_floor_add_one ((P.A + P.Δ) * (p : ℝ) ^ D), Int.floor_le ((ω β).1 * (p : ℝ) ^ D),
    Int.lt_floor_add_one ((ω β).1 * (p : ℝ) ^ D)]

omit [Fintype B] [DecidableEq B] in
private theorem aux_le_lem_10154 (D : ℕ) {d : B → ℕ} {β : B} {h c : ℕ}
    (l : h * p ^ j β ≤ d β + c * p ^ j β) :
    (h : ℝ) ≤ AuxNs4096.AuxNs5507.aux_sym_8177 p j D d β * (p : ℝ) ^ D + c := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e : (AuxNs4096.AuxNs5507.aux_sym_8177 p j D d β * (p : ℝ) ^ D + c) * (p : ℝ) ^ j β =
      d β + c * (p : ℝ) ^ j β := by
    rw [AuxNs4096.AuxNs5507.aux_sym_8177, pow_add]
    field_simp
  refine le_of_mul_le_mul_right ?_ (pow_pos hp (j β))
  rw [e]
  exact_mod_cast l

omit [Fintype B] [DecidableEq B] in
private theorem aux_le_lem_7766 (P : aux_sym_5591) {D s : ℕ} (hs : s ≤ p ^ D) {ω : AuxNs34 B} {β : B} {h : ℕ}
    {d : B → ℕ} (e : AuxStruct92.aux_sym_242 (p := p) P D ω β = h)
    (l : h * p ^ j β ≤ d β + s ∧ d β ≤ h * p ^ j β + s) :
    |P.y ω β - AuxNs4096.AuxNs5507.aux_sym_8177 p j D d β| ≤ 2 := by
  have hp : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
  have hq : (1 : ℝ) ≤ (p : ℝ) ^ D := one_le_pow₀ hp
  have hj : (0 : ℝ) < (p : ℝ) ^ j β := by positivity
  have hs' : (s : ℝ) ≤ (p : ℝ) ^ D := by exact_mod_cast hs
  have low : (h : ℝ) ≤ AuxNs4096.AuxNs5507.aux_sym_8177 p j D d β * (p : ℝ) ^ D + s :=
    aux_le_lem_10154 D (l.1.trans (Nat.add_le_add_left
      (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _)) _))
  have high : AuxNs4096.AuxNs5507.aux_sym_8177 p j D d β * (p : ℝ) ^ D ≤ h + (p : ℝ) ^ D := by
    have e : AuxNs4096.AuxNs5507.aux_sym_8177 p j D d β * (p : ℝ) ^ D * (p : ℝ) ^ j β = d β := by
      rw [AuxNs4096.AuxNs5507.aux_sym_8177, pow_add]
      field_simp
    refine le_of_mul_le_mul_right ?_ hj
    rw [e]
    have : d β ≤ (h + p ^ D) * p ^ j β :=
      l.2.trans (add_mul h _ _ ▸ Nat.add_le_add_left
        (hs.trans (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _))) _)
    exact_mod_cast this
  have := abs_lt.1 (aux_lt_lem_154 P D e)
  rw [abs_le]
  constructor <;> refine le_of_mul_le_mul_right ?_ (zero_lt_one.trans_le hq) <;>
    nlinarith [this.1, this.2]

namespace AuxNs4154
variable {M : aux_sym_3844.{0} (aux_sym_7328 p)} {c s : ℕ} {w : AuxNs218 M j c} {η : ℝ} (g : AuxNs4154 w s η)

omit [Fintype B] in
private theorem aux_lem_201 : Monotone g.lift := fun S S' h => by
  rw [← inf_eq_left, ← g.lift_inf, inf_eq_left.2 h]

omit [Fintype B] in
private theorem aux_eq_lem_192 : g.lift ⊥ = ⊥ :=
  aux_sym_7861.aux_eq_lem_16269 (L := g.N.Sub Unit) (((g.length ⊥).2).trans_eq (by rw [aux_eq_zero_lem_1398, mul_zero]))
end AuxNs4154

private theorem aux_le_lem_3444 (X : AuxStruct92 p Ω j κ) (P : aux_sym_5591) (S : Ω.Sub Unit) : aux_sym_6360 (X.aux_sym_79 P S) ≤ 1 := by
  have top : aux_sym_6360 (⊤ : Ω.Sub Unit) = 1 := by
    rw [← X.C.fld_1812, ← aux_eq_lem_4150, X.C.measurable_fld_7 _ .univ, X.law, probReal_univ]
  have h₁ : aux_sym_6360 (S ⊓ X.M P) ≤ aux_sym_6360 (⊤ : Ω.Sub Unit) := aux_sym_4351.monotone le_top
  have h₂ : 0 ≤ aux_sym_6360 (S ⊓ X.AuxNs187 P) := ENNReal.toReal_nonneg
  rw [SubmoduleAlgHomNs3.aux_lem_26527]
  linarith

private theorem sum_eq_of_finset_lem_30 (T : Finset B) (ω : AuxNs34 B) : aux_sym_378 (aux_sym_4076 T) 0 ω = ∑ β ∈ T, (ω β).1 := by
  simp [aux_sym_378, aux_sym_4076, apply_ite ((↑) : ℝ≥0 → ℝ), ite_mul]

section Module
variable {X : AuxStruct92 p Ω j κ} {P : aux_sym_5591} {D c s : ℕ} {η : ℝ} {w : AuxNs218 (X.aux_sym_5046 P) j (c + 1)}
  (g : AuxNs4154 w s η)
  (hw : ∀ H : Set (B → ℕ),
    w.G.aux_sym_60 H = X.aux_sym_79 P (X.C.cell {ω | ∃ h ∈ H, ∀ β, AuxStruct92.aux_sym_242 (p := p) P D ω β = h β}))

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem measurable_le_lem_3 [Finite B] (d : B → ℕ) :
    MeasurableSet (P.aux_sym_7723 ∩ {ω : AuxNs34 B | ∀ β, |P.y ω β - AuxNs4096.AuxNs5507.aux_sym_8177 p j D d β| ≤ 2}) := by
  have := Fintype.ofFinite B
  refine P.measurable_lem_13.inter ?_
  rw [Set.ofPred_forall]
  exact .iInter fun β =>
    measurableSet_le (((measurable_pi_apply β).comp P.measurable_lem_156).sub_const _).abs
      measurable_const

include hw

private theorem le_of_measurable_lem_16 {H : Set (B → ℕ)} {F : Set (AuxNs34 B)} (hF : MeasurableSet F)
    (h : {ω | ∃ h ∈ H, ∀ β, AuxStruct92.aux_sym_242 (p := p) P D ω β = h β} ∩ P.aux_sym_7723 ⊆ F) :
    w.G.aux_sym_60 H ≤ X.aux_sym_79 P (X.C.cell F) :=
  (hw H).trans_le (le_of_measurable_lem_17 X P (measurable_eq_lem_2 P D H) hF h)

private theorem aux_le_lem_224 (hs : s ≤ p ^ D) (d : B → ℕ) :
    g.a.G.aux_sym_60 {d} ≤
      g.lift (X.aux_sym_79 P (X.C.cell
        (P.aux_sym_7723 ∩ {ω | ∀ β, |P.y ω β - AuxNs4096.AuxNs5507.aux_sym_8177 p j D d β| ≤ 2}))) := by
  refine (g.le_lift d).trans (g.aux_lem_201 (le_of_measurable_lem_16 hw (measurable_le_lem_3 d) ?_))
  rintro ω ⟨⟨h, hh, e⟩, hω⟩
  exact ⟨hω, fun β => aux_le_lem_7766 P hs (e β) (hh β)⟩

private theorem le_of_measurable_lem_12 (hs : s ≤ p ^ D) (E : Set (AuxNs34 B)) (hE : MeasurableSet E) :
    g.lift (X.aux_sym_79 P (X.C.cell E)) ≤
      g.a.G.aux_sym_60 {d | ∃ ω ∈ E ∩ P.aux_sym_7723, ∀ β, |P.y ω β - AuxNs4096.AuxNs5507.aux_sym_8177 p j D d β| ≤ 2} := by
  have cover : X.aux_sym_79 P (X.C.cell E) ≤
      w.G.aux_sym_60 {h | ∃ ω ∈ E ∩ P.aux_sym_7723, ∀ β, AuxStruct92.aux_sym_242 (p := p) P D ω β = h β} := by
    rw [hw]
    refine le_of_measurable_lem_17 X P hE (measurable_eq_lem_2 P D _) fun ω hω => ?_
    obtain ⟨h, e⟩ := aux_eq_lem_13653 (p := p) P D hω.2
    exact ⟨h, ⟨ω, hω, e⟩, e⟩
  refine (g.aux_lem_201 cover).trans ((g.lift_le _).trans (g.a.G.aux_le_lem_365 ?_))
  rintro d ⟨h, ⟨ω, hω, e⟩, hd⟩ -
  exact ⟨ω, hω, fun β => aux_le_lem_7766 P hs (e β) (hd β)⟩

private theorem aux_le_lem_8733 (hs : s ≤ p ^ D) (d : B → ℕ) (hd : g.a.G.π d ≠ 0) (β : B) :
    AuxNs4096.AuxNs5507.aux_sym_8177 p j D d β ≤ P.R + P.Δ + 2 := by
  by_contra! hβ
  have empty : P.aux_sym_7723 ∩ {ω : AuxNs34 B | ∀ β, |P.y ω β - AuxNs4096.AuxNs5507.aux_sym_8177 p j D d β| ≤ 2} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω ⟨hω, aux_sym_3679⟩ => ?_
    have h₁ := (abs_le.1 (aux_sym_3679 β)).1
    have h₂ := (hω.1 β).1
    simp only [aux_sym_5591.y, aux_sym_4028] at h₁ h₂
    linarith [(hω.2 β).2]
  have := aux_le_lem_224 g hw hs d
  rw [empty, X.C.aux_eq_lem_8136, AuxStruct92.aux_sym_79, aux_eq_lem_7548, AuxNs4154.aux_eq_lem_192, le_bot_iff, AuxNs3239.aux_sym_60,
    AuxNs3239.aux_eq_lem_14439, AuxNs6302.aux_iff_lem_1954] at this
  exact hd this

private theorem le_of_finset_sum_lem_20 (u : AuxNs4275 X D c) (hs : s + 1 ≤ p ^ D) (hc : c ≤ p ^ D)
    (hU : ∀ ξ S, S ≤ X.M P → (X.aux_sym_79 P S).linearMapDef_4 (w.U ξ).1 = X.aux_sym_79 P (S.linearMapDef_4 (u.U ξ).1))
    (z : B → ℤ) (T : Finset B) (d : B → ℕ) (a : ℝ)
    (ha : a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - AuxNs4096.AuxNs5507.aux_sym_8177 p j D d β)) :
    (g.a.G.aux_sym_60 {d}).linearMapDef_4 (aux_sym_2167 g.a.T (AuxNs4096.aux_sym_9450.wittDef_21 p (aux_sym_7328 p) z)) ≤
      g.lift (X.aux_sym_79 P (X.Y z (aux_sym_4076 T) 0 a)) := by
  have hq : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have hs' : (s : ℝ) + 1 ≤ (p : ℝ) ^ D := by exact_mod_cast hs
  have hc' : (c : ℝ) ≤ (p : ℝ) ^ D := by exact_mod_cast hc
  rcases T.eq_empty_or_nonempty with rfl | hT
  · have : X.Y z (aux_sym_4076 ∅) 0 a = ⊤ := by
      rw [X.fix z _ _ a fun β => by simp [aux_sym_4076], X.aux_sym_6181, ← X.C.fld_1812]
      exact congrArg _ (Set.eq_univ_of_forall fun ω => by simpa [sum_eq_of_finset_lem_30] using ha)
    rw [this, AuxStruct92.aux_sym_79, aux_eq_lem_11935, g.lift_top]
    exact le_top
  have hM : MeasurableSet (P.aux_sym_2331 : Set (AuxNs34 B)) := P.measurable_lem_72
  have hL : MeasurableSet {ω : AuxNs34 B | a + c / (p : ℝ) ^ D ≤ aux_sym_378 (aux_sym_4076 T) 0 ω} :=
    measurableSet_le measurable_const (measurable_of_nnreal_lem_3 _ _)
  have cover : w.G.aux_sym_60 {h | ∀ β, h β * p ^ j β ≤ d β + s} ≤
      X.aux_sym_79 P (X.M P ⊓ X.Y 0 (aux_sym_4076 T) 0 (a + c / (p : ℝ) ^ D)) := by
    have cut : X.M P ⊓ X.Y 0 (aux_sym_4076 T) 0 (a + c / (p : ℝ) ^ D) =
        X.C.cell (P.aux_sym_2331 ∩ {ω | a + c / (p : ℝ) ^ D ≤ aux_sym_378 (aux_sym_4076 T) 0 ω}) := by
      rw [X.aux_sym_6181]
      exact (X.C.measurable_fld_2 _ _ hM hL).symm
    rw [cut]
    refine le_of_measurable_lem_16 hw (hM.inter hL) ?_
    rintro ω ⟨⟨h, hh, e⟩, hω⟩
    refine ⟨fun β => ⟨(hω.1 β).1, (hω.2 β).1⟩, ?_⟩
    have hz : ∀ β, P.A + P.Δ - 3 - AuxNs4096.AuxNs5507.aux_sym_8177 p j D d β + 1 ≤ (ω β).1 := fun β => by
      have h₁ := (abs_lt.1 (aux_lt_lem_154 P D (e β))).2
      have h₂ : (h β : ℝ) ≤ AuxNs4096.AuxNs5507.aux_sym_8177 p j D d β * (p : ℝ) ^ D + s :=
        aux_le_lem_10154 D ((hh β).trans (Nat.add_le_add_left
          (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _)) _))
      have h₃ : P.y ω β ≤ AuxNs4096.AuxNs5507.aux_sym_8177 p j D d β + 1 :=
        le_of_mul_le_mul_right (by nlinarith) hq
      simp only [aux_sym_5591.y] at h₃
      linarith
    have sum := Finset.sum_le_sum fun β (_ : β ∈ T) => hz β
    have card : (1 : ℝ) ≤ T.card := Nat.one_le_cast.2 hT.card_pos
    have small : (c : ℝ) / (p : ℝ) ^ D ≤ 1 := (div_le_one hq).2 hc'
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at sum
    rw [Set.mem_ofPred_eq, sum_eq_of_finset_lem_30]
    linarith
  refine (g.move _ d).trans (g.aux_lem_201 ((AuxNs6302.aux_le_lem_3456 _ cover).trans ?_))
  rw [hU _ _ inf_le_left]
  refine (auxDef_14174 _ Unit).mono
    ((AuxNs6302.aux_le_lem_3456 _ inf_le_right).trans ((u.pt z T _).trans_eq ?_))
  rw [add_sub_cancel_right]
end Module

theorem aux_lem_27796 : auxDef_6885 := by
  intro aux_sym_3054 trace p _ B _ _ j Ω κ X P c η hη
  obtain ⟨s, hs⟩ := aux_sym_3054 p B j (c + 1) η hη
  filter_upwards [eventually_ge_atTop (s + c + 1)] with D hD u
  have pow : D ≤ p ^ D := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  have hs1 : s + 1 ≤ p ^ D := by omega
  have hs0 : s ≤ p ^ D := by omega
  have hc : c ≤ p ^ D := by omega
  obtain ⟨w, hw, hU⟩ := aux_lem_6461 u P
  obtain ⟨g⟩ := hs _ w
  have aux_sym_6678 := trace p B j Ω κ X P D w.G hw
  exact ⟨{
    N := g.N
    a := g.a
    L := {
      lift S := g.lift (X.aux_sym_79 P S)
      mono := g.aux_lem_201.comp (auxDef_14174 (X.aux_le_lem_6520 P) Unit).mono
      lift_inf S S' h := by
        rw [← g.lift_inf, AuxStruct92.aux_sym_79, aux_eq_lem_16121 _ ((Sub.aux_eq_lem_16223 _).trans_le h)]
      fld_2696 S := congrArg g.lift (SubmoduleAlgHomNs3.aux_eq_lem_6125 _ S)
      length S := by
        rw [← SubmoduleAlgHomNs3.aux_lem_26527 (X.aux_le_lem_6520 P)]
        have h₁ := g.length (X.aux_sym_79 P S)
        have h₂ := aux_le_lem_3444 X P S
        have h₃ : 0 ≤ aux_sym_6360 (X.aux_sym_79 P S) := ENNReal.toReal_nonneg
        constructor <;> nlinarith
      aux_sym_6678 S hS := g.aux_sym_6678 _ (aux_sym_6678 S hS)
      top := aux_le_lem_8733 g hw hs0
      le_lift := aux_le_lem_224 g hw hs0
      lift_le := le_of_measurable_lem_12 g hw hs0 }
    move := le_of_finset_sum_lem_20 g hw u hs1 hc hU }⟩

end aux_sym_5167.AuxNs6095
