import Proofs.WittVector.WittMvpolyMatrix32

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 aux_sym_4249.AuxNs4096 aux_sym_4249.AuxNs4096.AuxNs5507 aux_sym_3844 AuxStruct26

namespace AuxNs3243
variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : aux_sym_3844.{0} (aux_sym_7328 p)} {κ : ℝ}

omit [Fintype B] [DecidableEq B] in
private theorem measurable_lem_154 (β : B) : Measurable fun ω : AuxNs34 B => (ω β).1 := (measurable_pi_apply β).fst

private theorem le_of_measurable_lem_17 (X : AuxStruct92 p Ω j κ) (P : aux_sym_5591) {E F : Set (AuxNs34 B)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (h : E ∩ P.aux_sym_7723 ⊆ F) : X.aux_sym_79 P (X.C.cell E) ≤ X.aux_sym_79 P (X.C.cell F) := by
  have hM : MeasurableSet (P.aux_sym_2331 : Set (AuxNs34 B)) := P.measurable_lem_72
  have hK := hM.diff P.measurable_lem_13
  rw [SubmoduleAlgHomNs3.aux_iff_lem_1004, AuxStruct92.M, AuxStruct92.AuxNs187, ← X.C.measurable_fld_2 _ _ hE hM, ← X.C.measurable_fld_2 _ _ hF hM,
    ← X.C.measurable_fld_5 _ _ (hF.inter hM) hK]
  refine X.C.aux_le_lem_9417 (hE.inter hM) ((hF.inter hM).union hK) (Filter.Eventually.of_forall fun ω hω => ?_)
  by_cases hR : ω ∈ P.aux_sym_7723
  exacts [Or.inl ⟨h ⟨hω.1, hR⟩, hω.2⟩, Or.inr ⟨hω.2, hR⟩]

variable (p) in
private def aux_decl_154 (P : aux_sym_5591) (D : ℕ) (H : Set (B → ℕ)) : Set (AuxNs34 B) :=
  {ω | ∃ h ∈ H, ∀ β, AuxStruct92.aux_sym_242 (p := p) P D ω β = h β}

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurable_lem_168 (P : aux_sym_5591) (D : ℕ) (H : Set (B → ℕ)) : MeasurableSet (aux_decl_154 p P D H) := by
  have m : Measurable (AuxStruct92.aux_sym_242 (p := p) P D : AuxNs34 B → B → ℤ) :=
    Measurable.of_eval fun β => ((measurable_lem_154 β).mul_const _).floor.const_sub _
  exact m (MeasurableSet.of_discrete (s := {k | ∃ h ∈ H, ∀ β, k β = (h β : ℤ)}))

variable (p B) in
private def finsetDef_369 (P : aux_sym_5591) (D : ℕ) : Finset (B → ℕ) := Fintype.piFinset fun _ =>
  Finset.range ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - ⌊(P.A - P.R) * (p : ℝ) ^ D⌋).toNat + 1)

omit [Fact p.Prime] in
private theorem aux_mem_lem_1285 (P : aux_sym_5591) (D : ℕ) {ω : AuxNs34 B} (hω : ω ∈ P.aux_sym_7723) :
    ω ∈ aux_decl_154 p P D (finsetDef_369 B p P D) := by
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ D := by positivity
  have aux_sym_5639 : ∀ β, ⌊(P.A - P.R) * (p : ℝ) ^ D⌋ ≤ ⌊(ω β).1 * (p : ℝ) ^ D⌋ ∧
      ⌊(ω β).1 * (p : ℝ) ^ D⌋ ≤ ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ := fun β => by
    have aux_sym_6589 := hω.1 β
    have hx := hω.2 β
    simp only [aux_sym_4028] at aux_sym_6589
    exact ⟨Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [aux_sym_6589.1, hx.2]) hq),
      Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [aux_sym_6589.2, hx.1]) hq)⟩
  refine ⟨fun β => (AuxStruct92.aux_sym_242 (p := p) P D ω β).toNat, Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun β => ?_),
    fun β => ?_⟩
  · have := aux_sym_5639 β
    rw [Finset.mem_range, AuxStruct92.aux_sym_242]
    omega
  · have := aux_sym_5639 β
    simp only [AuxStruct92.aux_sym_242]
    omega

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem aux_lt_lem_779 (P : aux_sym_5591) (D : ℕ) {ω : AuxNs34 B} {β : B} {h : ℕ} (e : AuxStruct92.aux_sym_242 (p := p) P D ω β = h) :
    |P.y ω β * (p : ℝ) ^ D - h| < 1 := by
  have e' : ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ : ℝ) - ⌊(ω β).1 * (p : ℝ) ^ D⌋) = h := by
    simpa only [AuxStruct92.aux_sym_242, Int.cast_sub, Int.cast_natCast] using congrArg ((↑) : ℤ → ℝ) e
  rw [← e', aux_sym_5591.y, sub_mul, abs_lt]
  constructor <;> linarith [Int.floor_le ((P.A + P.Δ) * (p : ℝ) ^ D), Int.lt_floor_add_one ((P.A + P.Δ) * (p : ℝ) ^ D),
    Int.floor_le ((ω β).1 * (p : ℝ) ^ D), Int.lt_floor_add_one ((ω β).1 * (p : ℝ) ^ D)]

omit [Fintype B] [DecidableEq B] in
private theorem aux_le_lem_6042 (D : ℕ) {d : B → ℕ} {β : B} {h c : ℕ} (l : h * p ^ j β ≤ d β + c * p ^ j β) :
    (h : ℝ) ≤ AuxNs5507.aux_sym_8177 p j D d β * (p : ℝ) ^ D + c := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e : (AuxNs5507.aux_sym_8177 p j D d β * (p : ℝ) ^ D + c) * (p : ℝ) ^ j β = d β + c * (p : ℝ) ^ j β := by
    rw [AuxNs5507.aux_sym_8177, pow_add]
    field_simp
  refine le_of_mul_le_mul_right ?_ (pow_pos hp (j β))
  rw [e]
  exact_mod_cast l

omit [Fintype B] [DecidableEq B] in
private theorem aux_le_lem_7572 (P : aux_sym_5591) {D s : ℕ} (hs : s ≤ p ^ D) {ω : AuxNs34 B} {β : B} {h : ℕ} {d : B → ℕ}
    (e : AuxStruct92.aux_sym_242 (p := p) P D ω β = h) (l : h * p ^ j β ≤ d β ∧ d β ≤ h * p ^ j β + s) :
    |P.y ω β - AuxNs5507.aux_sym_8177 p j D d β| ≤ 2 := by
  have hp : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
  have hq : (1 : ℝ) ≤ (p : ℝ) ^ D := one_le_pow₀ hp
  have hj : (0 : ℝ) < (p : ℝ) ^ j β := by positivity
  have low : (h : ℝ) ≤ AuxNs5507.aux_sym_8177 p j D d β * (p : ℝ) ^ D := by
    simpa using aux_le_lem_6042 (j := j) (c := 0) D (l.1.trans (Nat.le_add_right _ _))
  have high : AuxNs5507.aux_sym_8177 p j D d β * (p : ℝ) ^ D ≤ h + (p : ℝ) ^ D := by
    have e : AuxNs5507.aux_sym_8177 p j D d β * (p : ℝ) ^ D * (p : ℝ) ^ j β = d β := by
      rw [AuxNs5507.aux_sym_8177, pow_add]
      field_simp
    refine le_of_mul_le_mul_right ?_ hj
    rw [e]
    have : d β ≤ (h + p ^ D) * p ^ j β :=
      l.2.trans (add_mul h _ _ ▸ Nat.add_le_add_left
        (hs.trans (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _))) _)
    exact_mod_cast this
  have := abs_lt.1 (aux_lt_lem_779 P D e)
  rw [abs_le]
  constructor <;> refine le_of_mul_le_mul_right ?_ (zero_lt_one.trans_le hq) <;> nlinarith [this.1, this.2]

section Lift
variable {M : aux_sym_3844.{0} (aux_sym_7328 p)} {c s : ℕ} {w : AuxNs218 M j c} {η : ℝ} (g : AuxNs2314 w s η)
omit [Fintype B] in
private theorem aux_lem_201 : Monotone g.lift := fun S S' h => by
  rw [← inf_eq_left, ← g.lift_inf, inf_eq_left.2 h]

omit [Fintype B] in
private theorem aux_eq_lem_192 : g.lift ⊥ = ⊥ :=
  aux_sym_7861.aux_eq_lem_16269 (L := g.N.Sub Unit) ((g.aux_sym_5371 ⊥).trans_eq (by rw [aux_eq_zero_lem_1398, mul_zero]))
end Lift

private theorem aux_le_lem_4024 (X : AuxStruct92 p Ω j κ) (P : aux_sym_5591) (S : Ω.Sub Unit) : aux_sym_6360 (X.aux_sym_79 P S) ≤ 1 := by
  have top : aux_sym_6360 (⊤ : Ω.Sub Unit) = 1 := by
    rw [← X.C.fld_1812, ← aux_eq_lem_4150, X.C.measurable_fld_7 _ .univ, X.law, probReal_univ]
  have h₁ : aux_sym_6360 (S ⊓ X.M P) ≤ aux_sym_6360 (⊤ : Ω.Sub Unit) := aux_sym_4351.monotone le_top
  have h₂ : 0 ≤ aux_sym_6360 (S ⊓ X.AuxNs187 P) := ENNReal.toReal_nonneg
  rw [SubmoduleAlgHomNs3.aux_lem_26527]
  linarith

private theorem sum_eq_of_finset_lem_20 (T : Finset B) (ω : AuxNs34 B) : aux_sym_378 (aux_sym_4076 T) 0 ω = ∑ β ∈ T, (ω β).1 := by
  simp [AuxNs5507.aux_sym_378, AuxNs5507.aux_sym_4076, apply_ite ((↑) : ℝ≥0 → ℝ), ite_mul]

section Window
variable {X : AuxStruct92 p Ω j κ} {P : aux_sym_5591} {D c s : ℕ} {η : ℝ} {w : AuxNs218 (X.aux_sym_5046 P) j (c + 1)} (g : AuxNs2314 w s η)
  (hw : ∀ H : Set (B → ℕ),
    w.G.aux_sym_60 H = X.aux_sym_79 P (X.C.cell {ω | ∃ h ∈ H, ∀ β, AuxStruct92.aux_sym_242 (p := p) P D ω β = h β}))

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurable_le_lem_3 (d : B → ℕ) :
    MeasurableSet (P.aux_sym_7723 ∩ {ω : AuxNs34 B | ∀ β, |P.y ω β - AuxNs5507.aux_sym_8177 p j D d β| ≤ 2}) := by
  refine P.measurable_lem_13.inter ?_
  rw [Set.ofPred_forall]
  exact .iInter fun β =>
    measurableSet_le (((measurable_pi_apply β).comp P.measurable_lem_156).sub_const _).abs measurable_const

include hw
private theorem le_of_measurable_lem_13 {H : Set (B → ℕ)} {F : Set (AuxNs34 B)} (hF : MeasurableSet F)
    (h : aux_decl_154 p P D H ∩ P.aux_sym_7723 ⊆ F) : w.G.aux_sym_60 H ≤ X.aux_sym_79 P (X.C.cell F) :=
  (hw H).trans_le (le_of_measurable_lem_17 X P (measurable_lem_168 P D H) hF h)

private theorem aux_le_lem_3082 (hs : s ≤ p ^ D) (d : B → ℕ) :
    g.a.G.aux_sym_60 {d} ≤ g.lift (X.aux_sym_79 P (X.C.cell (P.aux_sym_7723 ∩ {ω | ∀ β, |P.y ω β - AuxNs5507.aux_sym_8177 p j D d β| ≤ 2}))) := by
  refine (g.aux_sym_6609 d).trans (aux_lem_201 g (le_of_measurable_lem_13 hw (measurable_le_lem_3 d) ?_))
  rintro ω ⟨⟨h, hh, e⟩, hω⟩
  exact ⟨hω, fun β => aux_le_lem_7572 P hs (e β) (hh β)⟩

private theorem le_of_measurable_lem (hs : s ≤ p ^ D) (E : Set (AuxNs34 B)) (hE : MeasurableSet E) : g.lift (X.aux_sym_79 P (X.C.cell E)) ≤
    g.a.G.aux_sym_60 {d | ∃ ω ∈ E ∩ P.aux_sym_7723, ∀ β, |P.y ω β - AuxNs5507.aux_sym_8177 p j D d β| ≤ 2} := by
  have cover : X.aux_sym_79 P (X.C.cell E) ≤ w.G.aux_sym_60 {h | ∃ ω ∈ E ∩ P.aux_sym_7723, ∀ β, AuxStruct92.aux_sym_242 (p := p) P D ω β = h β} := by
    rw [hw]
    refine le_of_measurable_lem_17 X P hE (measurable_lem_168 (B := B) P D _) fun ω hω => ?_
    obtain ⟨h, -, e⟩ := aux_mem_lem_1285 (p := p) P D hω.2
    exact ⟨h, ⟨ω, hω, e⟩, e⟩
  refine (aux_lem_201 g cover).trans ((g.aux_sym_4507 _).trans (g.a.G.aux_le_lem_365 ?_))
  rintro d ⟨h, ⟨ω, hω, e⟩, hd⟩ -
  exact ⟨ω, hω, fun β => aux_le_lem_7572 P hs (e β) (hd β)⟩

private theorem aux_le_lem_2053 (hs : s ≤ p ^ D) (d : B → ℕ) (hd : g.a.G.π d ≠ 0) (β : B) :
    AuxNs5507.aux_sym_8177 p j D d β ≤ P.R + P.Δ + 2 := by
  by_contra! hβ
  have empty : P.aux_sym_7723 ∩ {ω : AuxNs34 B | ∀ β, |P.y ω β - AuxNs5507.aux_sym_8177 p j D d β| ≤ 2} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω ⟨hω, aux_sym_3679⟩ => ?_
    have h₁ := (abs_le.1 (aux_sym_3679 β)).1
    have h₂ := (hω.1 β).1
    simp only [aux_sym_5591.y, aux_sym_4028] at h₁ h₂
    linarith [(hω.2 β).2]
  have := aux_le_lem_3082 g hw hs d
  rw [empty, X.C.aux_eq_lem_8136, AuxStruct92.aux_sym_79, aux_eq_lem_7548, aux_eq_lem_192 g, le_bot_iff, AuxNs5507.AuxNs3239.aux_sym_60, AuxNs5507.AuxNs3239.aux_eq_lem_14439,
    AuxNs6302.aux_iff_lem_1954] at this
  exact hd this

private theorem le_of_finset_sum_lem_15 (u : AuxNs4275 X D c) (hc : c + 2 ≤ p ^ D)
    (hU : ∀ ξ S, S ≤ X.M P → (X.aux_sym_79 P S).linearMapDef_4 (w.U ξ).1 = X.aux_sym_79 P (S.linearMapDef_4 (u.U ξ).1))
    (x : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p)) {T : Finset B} (hT : T.Nonempty) {Y : ℝ → Ω.Sub Unit}
    (hY : ∀ a, (X.Y 0 (aux_sym_4076 T) 0 a).linearMapDef_4 (u.U x).1 ≤ Y (a - c / (p : ℝ) ^ D))
    (d : B → ℕ) (a : ℝ) (ha : a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - AuxNs5507.aux_sym_8177 p j D d β)) :
    (g.a.G.aux_sym_60 {d}).linearMapDef_4 (aux_sym_2167 g.a.T x) ≤ g.lift (X.aux_sym_79 P (Y a)) := by
  have hq : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have hc' : (c : ℝ) + 2 ≤ (p : ℝ) ^ D := by exact_mod_cast hc
  have hM : MeasurableSet (P.aux_sym_2331 : Set (AuxNs34 B)) := P.measurable_lem_72
  have hL : MeasurableSet {ω : AuxNs34 B | a + c / (p : ℝ) ^ D ≤ aux_sym_378 (aux_sym_4076 T) 0 ω} :=
    measurableSet_le measurable_const (measurable_of_nnreal_lem_3 _ _)
  have cover : w.G.aux_sym_60 {h | ∀ β, h β * p ^ j β ≤ d β + (c + 1) * p ^ j β} ≤
      X.aux_sym_79 P (X.M P ⊓ X.Y 0 (aux_sym_4076 T) 0 (a + c / (p : ℝ) ^ D)) := by
    have cut : X.M P ⊓ X.Y 0 (aux_sym_4076 T) 0 (a + c / (p : ℝ) ^ D) =
        X.C.cell (P.aux_sym_2331 ∩ {ω | a + c / (p : ℝ) ^ D ≤ aux_sym_378 (aux_sym_4076 T) 0 ω}) := by
      rw [X.aux_sym_6181]
      exact (X.C.measurable_fld_2 _ _ hM hL).symm
    rw [cut]
    refine le_of_measurable_lem_13 hw (hM.inter hL) ?_
    rintro ω ⟨⟨h, hh, e⟩, hω⟩
    refine ⟨fun β => ⟨(hω.1 β).1, (hω.2 β).1⟩, ?_⟩
    have hz : ∀ β, P.A + P.Δ - 3 - AuxNs5507.aux_sym_8177 p j D d β + 1 ≤ (ω β).1 := fun β => by
      have h₁ := (abs_lt.1 (aux_lt_lem_779 P D (e β))).2
      have h₂ := aux_le_lem_6042 (j := j) D (hh β)
      have h₃ : P.y ω β ≤ AuxNs5507.aux_sym_8177 p j D d β + 1 := le_of_mul_le_mul_right (by push_cast at h₂; nlinarith) hq
      simp only [aux_sym_5591.y] at h₃
      linarith
    have sum := Finset.sum_le_sum fun β (_ : β ∈ T) => hz β
    have card : (1 : ℝ) ≤ T.card := Nat.one_le_cast.2 hT.card_pos
    have small : (c : ℝ) / (p : ℝ) ^ D ≤ 1 := (div_le_one hq).2 (by linarith)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at sum
    rw [Set.mem_ofPred_eq, sum_eq_of_finset_lem_20]
    linarith
  refine (g.move _ d).trans (aux_lem_201 g ((AuxNs6302.aux_le_lem_3456 _ cover).trans ?_))
  rw [hU _ _ inf_le_left]
  refine (auxDef_14174 _ Unit).mono ((AuxNs6302.aux_le_lem_3456 _ inf_le_right).trans ((hY _).trans_eq ?_))
  rw [add_sub_cancel_right]

private theorem le_of_finset_sum_lem_13 (u : AuxNs4275 X D c) (hc : c + 2 ≤ p ^ D)
    (hU : ∀ ξ S, S ≤ X.M P → (X.aux_sym_79 P S).linearMapDef_4 (w.U ξ).1 = X.aux_sym_79 P (S.linearMapDef_4 (u.U ξ).1))
    (z : B → ℤ) (T : Finset B) (d : B → ℕ) (a : ℝ) (ha : a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - AuxNs5507.aux_sym_8177 p j D d β)) :
    (g.a.G.aux_sym_60 {d}).linearMapDef_4 (aux_sym_2167 g.a.T (aux_sym_9450.wittDef_21 p (aux_sym_7328 p) z)) ≤ g.lift (X.aux_sym_79 P (X.Y z (aux_sym_4076 T) 0 a)) := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · have : X.Y z (aux_sym_4076 ∅) 0 a = ⊤ := by
      rw [X.fix z _ _ a fun β => by simp [aux_sym_4076], X.aux_sym_6181, ← X.C.fld_1812]
      exact congrArg _ (Set.eq_univ_of_forall fun ω => by simpa [sum_eq_of_finset_lem_20] using ha)
    rw [this, AuxStruct92.aux_sym_79, aux_eq_lem_11935, g.lift_top]
    exact le_top
  exact le_of_finset_sum_lem_15 g hw u hc hU _ hT (u.pt z T) d a ha
end Window

end AuxNs3243

open AuxNs3243 in
theorem aux_lem_11616 : AuxNs3243 := by
  intro p _ B _ _ j Ω κ X P hP c
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left hP.ε_pos).1 (by linarith [hP.aux_sym_7269])
  have hη : 0 < P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B) := by
    have := hP.ε_pos
    have := hP.r_pos
    positivity
  obtain ⟨s, hs⟩ := aux_exists_lem_496 (p := p) j (c + 1) hη
  filter_upwards [eventually_ge_atTop s, eventually_ge_atTop (c + 2)] with D h_step_33768 h_step_36264 u
  have pow : D ≤ p ^ D := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  obtain ⟨w, hw, hU⟩ := aux_lem_6461 u P
  obtain ⟨g⟩ := hs _ w
  refine ⟨{
    N := g.N
    a := g.a
    lift S := g.lift (X.aux_sym_79 P S)
    mono := (aux_lem_201 g).comp (auxDef_14174 (X.aux_le_lem_6520 P) Unit).mono
    lift_inf S S' h := by rw [← g.lift_inf, AuxStruct92.aux_sym_79, aux_eq_lem_16121 _ ((Sub.aux_eq_lem_16223 _).trans_le h)]
    fld_2696 S := congrArg g.lift (SubmoduleAlgHomNs3.aux_eq_lem_6125 _ S)
    lift_top := by rw [AuxStruct92.aux_sym_79, aux_eq_lem_11935, g.lift_top]
    fld_1967 S := (SubmoduleAlgHomNs3.aux_lem_26527 _ S).ge.trans (g.fld_1967 _)
    aux_sym_5371 S := by
      rw [← SubmoduleAlgHomNs3.aux_lem_26527 (X.aux_le_lem_6520 P)]
      refine (g.aux_sym_5371 _).trans ?_
      nlinarith [aux_le_lem_4024 X P S]
    top := aux_le_lem_2053 g hw (h_step_33768.trans pow)
    aux_sym_4615 := aux_le_lem_3082 g hw (h_step_33768.trans pow)
    aux_sym_10040 := le_of_measurable_lem g hw (h_step_33768.trans pow)
    move := le_of_finset_sum_lem_13 g hw u (h_step_36264.trans pow) hU }, ?_⟩
  intro x T Y hT hY d a ha
  exact le_of_finset_sum_lem_15 g hw u (h_step_36264.trans pow) hU x hT hY d a ha

end aux_sym_5167.aux_sym_10058
