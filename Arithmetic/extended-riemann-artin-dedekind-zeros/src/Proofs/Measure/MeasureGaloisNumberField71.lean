module

public import Proofs.Measure.MeasureGaloisNumberFieldEq30
public import Proofs.Measure.MeasurableMeasureGalois2
public import Proofs.Measure.MeasureGaloisNumberFieldEq24
public import Proofs.General.Log25
public import Proofs.Measure.MeasureGaloisNumberField82

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs205.MeasureGaloisNs107
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def algHomExpNnrealDef_2 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (c₁ cH : ℕ) : Prop :=
  ∀ (w : AuxNs1686 L) (β : L ≃ₐ[ℚ] L) (sc : AuxStruct286) (g : aux_sym_6503), w.AuxNs5751 cH sc g sc.T →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], AuxNs5949 sc.n a → g.AuxNs4445 a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ q → (q : ℝ) ≤ Real.exp sc.T →
      Nonempty (w.AuxStruct96 sc.ω β q sc.n a (sc.T ^ cH) (g.β * sc.T ^ cH) (sc.T ^ c₁)⁻¹ (sc.T ^ (4 * c₁ + 4))⁻¹
        (sc.T ^ c₁)⁻¹)

structure AuxStruct10 (w : AuxNs1686 L) (sc : AuxStruct286) (c cH c'' c' : ℕ) (B : ℝ) : Prop where
  hc : 1 ≤ c
  aux_sym_5686 : 100 ≤ sc.T
  aux_sym_5715 : w.aux_sym_9065 ^ 10 ≤ sc.T
  thin : w.AuxNs1736 sc.ω ⌊sc.lo⌋₊ (sc.T ^ cH)⁻¹
  fld_1650 : sc.lo = (⌊sc.lo⌋₊ : ℝ)
  aux_sym_3345 : sc.Y ≤ 2 * sc.lo
  fld_802 : 1 ≤ B
  fld_1514 : B ^ c' ≤ sc.lo
  fld_2631 : (B * sc.T) ^ c' ≤ sc.ω.Λ
  aux_sym_3761 : sc.e = (sc.T ^ c)⁻¹
  τ_eq : sc.τ = (sc.T ^ c'')⁻¹
  aux_sym_6103 : sc.G = B * sc.T ^ c''
  aux_sym_1661 : 2 * cH + 5 * c + 50 ≤ c''
  hc' : 21 * (c'' + c) ≤ c'

section
variable {w : AuxNs1686 L} {sc : AuxStruct286} {c cH c'' c' : ℕ} {B : ℝ}

theorem AuxStruct10.aux_lem_451 (S : AuxStruct10 w sc c cH c'' c' B) :
    (1 : ℝ) ≤ Fintype.card w.D ∧ (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065 ∧ w.aux_sym_9065 ≤ sc.T := by
  have aux_sym_1538 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_2
  have hdc : (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065 := w.card_le_lem_138
  have hc1 : 1 ≤ w.aux_sym_9065 := aux_sym_1538.trans hdc
  refine ⟨aux_sym_1538, hdc, le_trans ?_ S.aux_sym_5715⟩
  calc w.aux_sym_9065 = w.aux_sym_9065 ^ 1 := (pow_one _).symm
    _ ≤ w.aux_sym_9065 ^ 10 := pow_le_pow_right₀ hc1 (by norm_num)

theorem alg_hom_card_eq_lem_7 (w : AuxNs1686 L) : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
  rw [w.finrank_card_eq_lem, ← Nat.card_eq_fintype_card]
  exact IsGalois.card_aut_eq_finrank ℚ L

theorem aux_le_lem_1442 (S : AuxStruct10 w sc c cH c'' c' B) {m : ℕ} {a : aux_sym_4209 L} (ht : AuxNs5212 w sc c B m a) :
    ∃ g : aux_sym_6503, w.AuxNs5751 cH (AuxStruct286.depth sc m) g (AuxStruct286.depth sc m).T ∧ g.β ≤ B ∧ g.β * sc.T ≤ B ∧
      aux_sym_4209.aux_sym_7508 g m a := by
  obtain ⟨-, -, g, ⟨⟨⟨-, h_step_37521⟩, hW⟩, -⟩, h_step_47962, h_step_23016⟩ := ht
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [S.aux_sym_5686]
  have h_step_45916 := g.fld_2271
  have h_step_40225 : cH ≤ c'' := by have := S.aux_sym_1661; omega
  have h_step_4775 : cH ≤ c' := by have := S.hc'; have := S.aux_sym_1661; omega
  have h_step_3022 : g.β ≤ B := le_trans (le_mul_of_one_le_right h_step_45916.le aux_sym_9572) h_step_47962
  have h_step_16801 : 0 ≤ g.β * sc.T := by positivity
  have aux_sym_5406 : (g.β * sc.T) ^ cH ≤ B ^ c' :=
    (pow_le_pow_left₀ h_step_16801 h_step_47962 cH).trans (pow_le_pow_right₀ S.fld_802 h_step_4775)
  have h_step_49283 : sc.T ^ c'' ≤ g.β := by
    rw [S.τ_eq] at h_step_37521
    have := (inv_le_inv₀ h_step_45916 (by positivity)).1 h_step_37521
    simpa using this
  refine ⟨g, ⟨⟨hW.1, hW.2.1, (pow_le_pow_right₀ aux_sym_9572 h_step_40225).trans h_step_49283, aux_sym_5406.trans S.fld_1514,
    aux_sym_5406.trans ((pow_le_pow_left₀ (by linarith [S.fld_802]) (le_mul_of_one_le_right (by linarith [S.fld_802]) aux_sym_9572) c').trans
      S.fld_2631), S.fld_1650, S.thin.aux_decl_403, S.aux_sym_3345⟩, S.thin, S.aux_sym_5715⟩, h_step_3022, h_step_47962, h_step_23016⟩

end

section
variable {w : AuxNs1686 L} {sc : AuxStruct286} {c cH c'' c' : ℕ} {B : ℝ}

theorem nonempty_of_alg_hom_lem {c₁ : ℕ} (h_step_39626 : algHomExpNnrealDef_2 L c₁ cH) (S : AuxStruct10 w sc c cH c'' c' B) {m q : ℕ} [NeZero q]
    {a : aux_sym_4209 L} (ht : AuxNs5212 w sc c B m a) (hq : aux_sym_7570 w sc m q) (β : L ≃ₐ[ℚ] L) :
    Nonempty (w.AuxStruct96 sc.ω β q (AuxStruct286.depth sc m).n (a β) (sc.T ^ cH) (B * sc.T ^ cH) (sc.T ^ c₁)⁻¹
      (sc.T ^ (4 * c₁ + 4))⁻¹ (sc.T ^ c₁)⁻¹) := by
  obtain ⟨g, hW, h_step_47962, h_step_18335, h_step_23016⟩ := aux_le_lem_1442 S ht
  have hn : (AuxStruct286.depth sc m).n = m := AuxStruct286.aux_eq_lem_8452 ht.1 ht.2.1
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [S.aux_sym_5686]
  have aux_sym_2439 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hlo : (g.β * sc.T) ^ cH ≤ sc.lo := by
    have h_step_4775 : cH ≤ c' := by have := S.hc'; have := S.aux_sym_1661; omega
    exact (pow_le_pow_left₀ (by positivity [g.fld_2271]) h_step_18335 cH).trans
      ((pow_le_pow_right₀ S.fld_802 h_step_4775).trans S.fld_1514)
  have h_step_51285 : sc.Y ^ (AuxStruct286.depth sc m).n * (g.β * (AuxStruct286.depth sc m).T) ^ cH ≤ q := by
    rw [hn]
    show sc.Y ^ m * (g.β * sc.T) ^ cH ≤ q
    rcases le_or_gt (sc.Y ^ m) 0 with hY | hY
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hY (by positivity [g.fld_2271])) aux_sym_2439.le
    · exact le_trans (mul_le_mul_of_nonneg_left hlo hY.le) hq.1
  have aux_sym_4200 : (q : ℝ) ≤ Real.exp (AuxStruct286.depth sc m).T := by
    show (q : ℝ) ≤ Real.exp sc.T
    have h_step_46413 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q))
    have aux_sym_1538 := (AuxStruct10.aux_lem_451 S).1
    have aux_sym_5417 : Real.log q ≤ sc.T := le_trans (le_mul_of_one_le_left h_step_46413 aux_sym_1538) hq.2
    calc (q : ℝ) = Real.exp (Real.log q) := (Real.exp_log aux_sym_2439).symm
      _ ≤ Real.exp sc.T := Real.exp_le_exp.2 aux_sym_5417
  have hst : AuxNs5949 (AuxStruct286.depth sc m).n (a β) := by rw [hn]; exact (h_step_23016 β).1
  obtain ⟨J⟩ := h_step_39626 w β (AuxStruct286.depth sc m) g hW (a β) q hst (h_step_23016 β).2.1 (h_step_23016 β).2.2 h_step_51285 aux_sym_4200
  obtain ⟨J', -⟩ := aux_sym_9833.Field.AuxNs305.AuxNs1686.AuxStruct96.mono w (R' := sc.T ^ cH) (B' := B * sc.T ^ cH)
    (e' := (sc.T ^ c₁)⁻¹) (τ' := (sc.T ^ (4 * c₁ + 4))⁻¹) (ε' := (sc.T ^ c₁)⁻¹) J le_rfl
    (mul_le_mul_of_nonneg_right h_step_47962 (by positivity)) le_rfl le_rfl le_rfl
  exact ⟨J'⟩

def aux_sym_8606 (w : AuxNs1686 L) (sc : AuxStruct286) (c : ℕ) (B : ℝ) (a : aux_sym_4209 L) (q : ℕ) : Prop :=
  ∃ m, AuxNs5212 w sc c B m a ∧ aux_sym_7570 w sc m q

open Classical in
def aux_sym_3864 {c₁ : ℕ} (h_step_39626 : algHomExpNnrealDef_2 L c₁ cH) (S : AuxStruct10 w sc c cH c'' c' B) {a : aux_sym_4209 L} {q : ℕ} [NeZero q]
    (h : aux_sym_8606 w sc c B a q) (β : L ≃ₐ[ℚ] L) :
    w.AuxStruct96 sc.ω β q (AuxStruct286.depth sc (Nat.find h)).n (a β) (sc.T ^ cH) (B * sc.T ^ cH) (sc.T ^ c₁)⁻¹
      (sc.T ^ (4 * c₁ + 4))⁻¹ (sc.T ^ c₁)⁻¹ :=
  Classical.choice (nonempty_of_alg_hom_lem h_step_39626 S (Nat.find_spec h).1 (Nat.find_spec h).2 β)

open Classical in
def aux_sym_3555 {c₁ : ℕ} (h_step_39626 : algHomExpNnrealDef_2 L c₁ cH) (S : AuxStruct10 w sc c cH c'' c' B) (a : aux_sym_4209 L) (q : ℕ) [NeZero q]
    (X : aux_sym_1797 → aux_sym_8728 w.D q) : w.W.M.F :=
  if h : aux_sym_8606 w sc c B a q then aux_sym_4518 Finset.univ fun β => if a β = 0 then 0 else (aux_sym_3864 h_step_39626 S h β).Y X else 0

open Classical in
theorem aux_le_lem_61 {a : aux_sym_4209 L} {q m : ℕ} (h : aux_sym_8606 w sc c B a q) (ht : AuxNs5212 w sc c B m a) (hq : aux_sym_7570 w sc m q) :
    (AuxStruct286.depth sc (Nat.find h)).n ≤ (AuxStruct286.depth sc m).n := by
  classical
  have h0 := Nat.find_spec h
  rw [AuxStruct286.aux_eq_lem_8452 h0.1.1 h0.1.2.1, AuxStruct286.aux_eq_lem_8452 ht.1 ht.2.1]
  exact Nat.find_min' h ⟨ht, hq⟩

open Classical in
theorem of_alg_hom_lem_122 {a : aux_sym_4209 L} {q : ℕ} (h : aux_sym_8606 w sc c B a q) (β : L ≃ₐ[ℚ] L) :
    AuxNs5949 (AuxStruct286.depth sc (Nat.find h)).n (a β) := by
  classical
  have h0 := Nat.find_spec h
  rw [AuxStruct286.aux_eq_lem_8452 h0.1.1 h0.1.2.1]
  obtain ⟨-, -, g, -, -, h_step_23016⟩ := h0.1
  exact (h_step_23016 β).1

end

section
variable {w : AuxNs1686 L} {sc : AuxStruct286} {c cH c'' c' : ℕ} {B : ℝ} (h_step_39626 : algHomExpNnrealDef_2 L (c + 10) cH)
  (S : AuxStruct10 w sc c cH c'' c' B)

theorem aux_sym_6136 {m q : ℕ} {a : aux_sym_4209 L} (ht : AuxNs5212 w sc c B m a) (hq : aux_sym_7570 w sc m q) : aux_sym_8606 w sc c B a q :=
  ⟨m, ht, hq⟩

open Classical in
theorem aux_lem_6856 {a : aux_sym_4209 L} {q : ℕ} [NeZero q] (h : aux_sym_8606 w sc c B a q) (X : aux_sym_1797 → aux_sym_8728 w.D q) :
    aux_sym_3555 h_step_39626 S a q X = aux_sym_4518 Finset.univ fun β => if a β = 0 then 0 else (aux_sym_3864 h_step_39626 S h β).Y X := by
  simp only [aux_sym_3555, dif_pos h]

theorem aux_sym_6490 {m q : ℕ} [NeZero q] {a : aux_sym_4209 L} (ht : AuxNs5212 w sc c B m a) (hq : aux_sym_7570 w sc m q) :
    Eqv (aux_sym_3555 h_step_39626 S a q) := by
  classical
  have h := aux_sym_6136 ht hq
  intro g E hE
  rw [aux_lem_6856 h_step_39626 S h, aux_lem_6856 h_step_39626 S h, aux_sym_4249.aux_sym_1256.eq_of_finset_lem_52]
  congr 1
  funext β
  split_ifs
  · exact aux_sym_4249.aux_sym_1256.aux_sym_9332 g
  · exact (aux_sym_3864 h_step_39626 S h β).eqv g E hE

theorem aux_sym_6980 {m q : ℕ} [NeZero q] {a : aux_sym_4209 L} (X : aux_sym_1797 → aux_sym_8728 w.D q) (ht : AuxNs5212 w sc c B m a)
    (hq : aux_sym_7570 w sc m q) (hX : AuxNs2909 X) : AuxNs3846 (aux_sym_3555 h_step_39626 S a q X) := by
  classical
  have h := aux_sym_6136 ht hq
  rw [aux_lem_6856 h_step_39626 S h]
  refine aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1103.aux_lem_13750 w _ fun β _ => ?_
  split_ifs
  · haveI := w.aux_lem_6289
    exact aux_sym_4249.aux_sym_1256.aux_sym_4366.aux_sym_610
  · exact (aux_sym_3864 h_step_39626 S h β).aux_sym_3123 X hX

theorem aux_sym_5263 {m q : ℕ} [NeZero q] {a : aux_sym_4209 L} (X : aux_sym_1797 → aux_sym_8728 w.D q) (ht : AuxNs5212 w sc c B m a)
    (hq : aux_sym_7570 w sc m q) (hX : AuxNs2909 X) : aux_sym_34 X (aux_sym_3555 h_step_39626 S a q X) := by
  classical
  have h := aux_sym_6136 ht hq
  rw [aux_lem_6856 h_step_39626 S h]
  refine aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1103.aux_lem_6628 w _ fun β _ => ?_
  split_ifs
  · exact fun g _ => aux_sym_4249.aux_sym_1256.aux_sym_9332 g
  · exact (aux_sym_3864 h_step_39626 S h β).fix X hX

theorem aux_sym_10835 {m q : ℕ} [NeZero q] {a : aux_sym_4209 L} (X : aux_sym_1797 → aux_sym_8728 w.D q) (ht : AuxNs5212 w sc c B m a)
    (hq : aux_sym_7570 w sc m q) (hX : AuxNs2909 X) : w.aux_sym_49 (aux_sym_3555 h_step_39626 S a q X) sc.G sc.G (sc.e / sc.T ^ 2) := by
  classical
  have h := aux_sym_6136 ht hq
  rw [aux_lem_6856 h_step_39626 S h]
  obtain ⟨aux_sym_1538, hdc, h_step_14040⟩ := S.aux_lem_451
  have hT := S.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  let x : (L ≃ₐ[ℚ] L) → w.W.M.F := fun β => if a β = 0 then 0 else (aux_sym_3864 h_step_39626 S h β).Y X
  have hx0 : ∀ β ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), (x β).aux_sym_181 = 0 := fun β _ => by
    simp only [x]
    split_ifs
    · exact aux_sym_6440.aux_sym_8397
    · exact aux_sym_9833.Field.AuxNs305.AuxNs1686.AuxStruct96.aux_sym_181 w _ hX
  have hx : ∀ β ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)),
      w.aux_sym_49 (x β) (sc.T ^ cH) (B * sc.T ^ cH) (sc.T ^ (c + 10))⁻¹ := fun β _ => by
    simp only [x]
    split_ifs
    · exact MeasureGaloisNs180.aux_lem_28580 w (by positivity) (by have := S.fld_802; positivity) (by positivity)
    · exact (aux_sym_3864 h_step_39626 S h β).approx X hX
  obtain ⟨hΛ, hR, hH, he⟩ := LogNs5.log_le_lem_585 (aux_sym_9054 := Fintype.card w.D) hT S.fld_802 rfl aux_sym_1538 hdc h_step_14040
    S.aux_sym_1661 S.hc' S.fld_2631
  obtain ⟨h1, -⟩ := w.dist_log_le_of_nnreal_lem_2 (Finset.univ : Finset (L ≃ₐ[ℚ] L)) (N := Fintype.card w.D)
    (by rw [Finset.card_univ, alg_hom_card_eq_lem_7]) w.card_le_lem_2 x (fun _ => 1) sc.ω S.thin.aux_sym_1790 (e₁ := 1) hx0 hx
    (fun _ _ => le_rfl) (one_le_pow₀ aux_sym_9572) (by have := S.fld_802; positivity) (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ aux_sym_9572)) one_pos rfl hΛ
  simp only [one_smul] at h1
  rw [S.aux_sym_6103, S.aux_sym_3761]
  exact aux_sym_9833.Field.AuxNs305.AuxNs1686.aux_sym_49.mono w h1 hR hH he

theorem aux_sym_2736 (q : ℕ) [NeZero q] (X : aux_sym_1797 → aux_sym_8728 w.D q) : aux_sym_3555 h_step_39626 S (0 : aux_sym_4209 L) q X = 0 := by
  classical
  unfold aux_sym_3555
  split_ifs with h
  · exact aux_sym_4249.aux_sym_1256.AuxNs2796.eq_zero_of_finset_lem_6 fun β _ => if_pos rfl
  · rfl

end

end aux_sym_10207.AuxNs205.MeasureGaloisNs107
