import Proofs.Metric.DistLogFinset2
import Proofs.Measure.MeasureMatrixDet9
import Proofs.Measure.MeasureFilterDistEqZero2
import Proofs.Measure.MeasureFilterContinuousEq
import Proofs.Finset.FinsetIff2
import Proofs.ZMod.ZmodExpLog
import Proofs.Measure.MeasurableMeasureZmod11
import Proofs.Measure.MeasurableMeasureZmod10

noncomputable section

namespace aux_sym_4781.AuxNs6801

open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020

def auxDef_13831 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → auxDef_3536) (w : zmodDef_201 A n σ) (y : A.M.F) (e p m : ℝ) (e' p' m' : ℝ),
      AuxNs1308 S Z w y e p m → e ≤ e' → p' ≤ p → m ≤ m' → AuxNs1308 S Z w y e' p' m'

theorem aux_lem_9148 : auxDef_13831 := by
  intro A d n S σ _ _ Z w y e p m e' p' m' h he hp hm
  obtain ⟨B, hB, h⟩ := h
  exact ⟨B, hB.trans hm, fun P hP h_step_55255 E hE => (h P hP h_step_55255 E ⟨hE.1, hE.2.trans hp⟩).trans he⟩

def auxDef_3482 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → auxDef_3536) (w : zmodDef_201 A n σ) (y : A.M.F) (e p m : ℝ), AuxNs1308 S Z w y e p m →
      AuxNs1308 S Z (fun P E => (w P E).aux_sym_2728) y.aux_sym_2728 e p m

theorem aux_lem_33062 : auxDef_3482 := by
  intro A d n S σ _ _ Z w y e p m h
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP h_step_55255 E hE => ?_⟩
  rw [aux_sym_1256.Lift.aux_eq_lem_12875]
  exact (aux_sym_6440.dist_le_lem_184 (show aux_sym_4249.aux_sym_127 ((A.res P).M.Sub Unit) = 1 from (A.res P).mass) _ _).trans
    (h P hP h_step_55255 E hE)

def auxDef_4743 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → auxDef_3536) (w : zmodDef_201 A n σ) (y : A.M.F) (e p m : ℝ) (Z' : σ → auxDef_3536) (π :
          ℝ),
      AuxNs1308 S Z w y e p m → auxDef_8549 Z Z' π → AuxNs1308 S Z' w y e (p - π) m

theorem aux_lem_12800 : auxDef_4743 := by
  intro A d n S σ _ _ Z w y e p m Z' π h hoff
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP h_step_55255 E hE => h P hP h_step_55255 E ?_⟩
  simpa using aux_lem_28465 _ Z' Z E (p - π) π hE (aux_lem_31508 Z Z' π hoff)

def distDef_12 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → auxDef_3536) (w : zmodDef_201 A n σ) (y : A.M.F) (e p m : ℝ) (y' : A.M.F) (e' : ℝ),
      AuxNs1308 S Z w y e p m → dist y' y ≤ e' → AuxNs1308 S Z w y' (e + e') p m

theorem aux_lem_2695 : distDef_12 := by
  intro A d n S σ _ _ Z w y e p m y' e' h hy
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP h_step_55255 E hE => ?_⟩
  have h_step_23599 : dist (A.auxDef_6224 P y') (A.auxDef_6224 P y) ≤ dist y' y := by
    simpa using (aux_sym_279.aux_lem_20003 P).dist_le_mul y' y
  linarith [dist_triangle (A.auxDef_6224 P y') (A.auxDef_6224 P y) (w P E), h P hP h_step_55255 E hE]

def distDef_24 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → auxDef_3536) (w : zmodDef_201 A n σ) (y : A.M.F) (e p m : ℝ) (w' : zmodDef_201 A n σ) (e' :
          ℝ),
      AuxNs1308 S Z w y e p m →
    (∀ P ∈ S.aux_sym_5528, ∀ E, AuxNs2909 (fun ω α => E α ω) → dist (w P E) (w' P E) ≤ e') →
        AuxNs1308 S Z w' y (e + e') p m

theorem aux_lem_29700 : distDef_24 := by
  intro A d n S σ _ _ Z w y e p m w' e' h hw
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP h_step_55255 E hE => ?_⟩
  linarith [dist_triangle (A.auxDef_6224 P y) (w P E) (w' P E), h P hP h_step_55255 E hE, hw P hP E hE.1]

def distDef_5 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → auxDef_3536) (w : zmodDef_201 A n σ) (y : A.M.F) (e p m : ℝ), AuxNs1308 S Z w y e p m →
      auxDef_9306 S w → (∀ α, Loc (Z α)) →
    S.AuxNs6862 m fun P => ∀ (g : aux_sym_4202) E, AuxNs2068 ((P : ℕ) ^ n) (auxDef_14037 g Z) E p →
        dist (A.auxDef_6224 P (g • y)) (w P E) ≤ e

theorem aux_lem_16243 : distDef_5 := by
  intro A d n S σ _ _ Z w y e p m h hw hL
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP h_step_55255 g E hE => ?_⟩
  have aux_sym_5944 : auxDef_14037 g⁻¹ (auxDef_14037 g Z) = Z := funext
      fun α => aux_sym_1256.AuxNs811.aux_eq_lem_7773 g (Z α)
  have h_step_42058 : AuxNs2068 ((P : ℕ) ^ n) Z (fun α => aux_decl_574 g⁻¹ (E α)) p := by
    simpa [aux_sym_5944] using aux_lem_27181 _ (auxDef_14037 g Z) E p hE (fun α => (hL α).aux_decl_574 g) g⁻¹
  have h_step_266 : (fun α => aux_decl_574 g (aux_decl_574 g⁻¹ (E α))) = E := funext fun α => by
    simpa using aux_sym_1256.AuxNs811.aux_eq_lem_7773 g⁻¹ (E α)
  have key := hw P hP (fun α => aux_decl_574 g⁻¹ (E α)) g h_step_42058.1
  rw [h_step_266] at key
  have h_step_23599 : A.auxDef_6224 P (g • y) = g • A.auxDef_6224 P y := aux_sym_279.aux_lem_31005 P g y
  rw [← key, h_step_23599, _root_.dist_smul]
  exact h P hP h_step_55255 _ h_step_42058

def auxDef_6734 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → auxDef_3536) (w : zmodDef_201 A n σ) (y : A.M.F) (e p m : ℝ) (g : aux_sym_4202), AuxNs1308 S Z w y e
          p m →
      auxDef_9306 S w → (∀ α, Loc (Z α)) → AuxNs1308 S (auxDef_14037 g Z) w (g • y) e p m

theorem aux_lem_2338 : auxDef_6734 := by
  intro A d n S σ _ _ Z w y e p m g h hw hL
  obtain ⟨B, hB, h⟩ := aux_lem_16243 S Z w y e p m h hw hL
  exact ⟨B, hB, fun P hP h_step_55255 E hE => h P hP h_step_55255 g E hE⟩

def zmodDef_245 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ] (Z : σ → auxDef_3536) (Y : τ → auxDef_3536) (v :
          zmodDef_201 A n τ)
      (y : A.M.F) (e p m m' : ℝ)
    (Φ : ∀ P : Nat.Primes, (σ → ZMod ((P : ℕ) ^ n)) →+ (τ → ZMod ((P : ℕ) ^ n))),
    AuxNs1308 S Y v y e p m →
    S.AuxNs6862 m' (fun P => Function.Surjective (Φ P) ∧
      ∀ ω, Φ P (fun α => (Z α ω : ZMod ((P : ℕ) ^ n))) = fun β => (Y β ω : ZMod ((P : ℕ) ^ n))) →
    AuxNs1308 S Z (fun P E => v P fun β ω => Φ P (fun α => E α ω) β) y e p (m + m')

theorem aux_lem_1247 : zmodDef_245 := by
  intro A d n S σ _ _ τ _ _ Z Y v y e p m m' Φ h hΦ
  refine aux_lem_28398 S _ _ _ _ (aux_lem_5786 S _ _ _ _ h hΦ) le_rfl fun P _ hP E hE => ?_
  exact hP.1 _ (aux_lem_6226 _ Z E p Y (Φ P) hE hP.2.1 hP.2.2)

def auxDef_3381 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → auxDef_3536) (w : zmodDef_201 A n σ) (y : A.M.F) (e p m : ℝ) (f : A.M.F → A.M.F)
      (aux_sym_6520 : ∀ P : Nat.Primes, (A.res P).M.F → (A.res P).M.F),
    (∀ P ∈ S.aux_sym_5528, LipschitzWith 1 (aux_sym_6520 P)) → (∀ P ∈ S.aux_sym_5528, ∀ x, A.auxDef_6224 P (f x) = aux_sym_6520 P (A.auxDef_6224 P
        x)) →
    AuxNs1308 S Z w y e p m → AuxNs1308 S Z (fun P E => aux_sym_6520 P (w P E)) (f y) e p m

theorem aux_lem_1665 : auxDef_3381 := by
  intro A d n S σ _ _ Z w y e p m f aux_sym_6520 hL hc h
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP h_step_55255 E hE => ?_⟩
  rw [hc P hP]
  exact ((hL P hP).dist_le_mul _ _).trans (by simpa using h P hP h_step_55255 E hE)

def auxDef_8828 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → auxDef_3536) (w : zmodDef_201 A n σ) (y : A.M.F) (e p m : ℝ) (w' : zmodDef_201 A n σ) (y' :
          A.M.F)
      (e' m' : ℝ),
    AuxNs1308 S Z w y e p m → AuxNs1308 S Z w' y' e' p m' → S.AuxNs4488 y → S.AuxNs4488 y' →
    AuxNs1308 S Z
        (fun P E => w P E ⊞₂ w' P E) (y ⊞₂ y') (e + e' + S.auxDef_9810) p (m + m' + S.auxDef_1307)

theorem aux_lem_12975 : auxDef_8828 := by
  intro A d n S σ _ _ Z w y e p m w' y' e' m' h h' hy hy'
  refine aux_lem_28398 S _ _ _ _ (aux_lem_5786 S _ _ _ _ (aux_lem_5786 S _ _ _ _ h h')
    (aux_lem_21663 S y y' hy hy')) le_rfl fun P _ ⟨⟨hw, hw'⟩, ht⟩ E hE => ?_
  linarith [hw E hE, hw' E hE, ht.2.1, dist_lem_19 (A.auxDef_6224 P y) (A.auxDef_6224 P y') (w P E) (w' P E),
    dist_triangle (A.auxDef_6224 P (y ⊞₂ y')) (A.auxDef_6224 P y ⊞₂ A.auxDef_6224 P y') (w P E ⊞₂ w' P E)]

def distCardDef : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → auxDef_3536) (w : zmodDef_201 A n σ) (y : A.M.F) (e p m : ℝ) (w' : zmodDef_201 A n σ) (y' :
          A.M.F)
      (e' m' m'' : ℝ),
    AuxNs1308 S Z w y e p m → AuxNs1308 S Z w' y' e' p m' → S.AuxNs4488 y → S.AuxNs4488 y' → aux_decl_738 S Z p m'' →
    m + m' + m'' + S.auxDef_1307 < S.aux_sym_5528.card →
    ∃ P ∈ S.aux_sym_5528, ∃ E, AuxNs2909
        (fun ω α => E α ω) ∧ |dist y y' - dist (w P E) (w' P E)| ≤ e + e' + S.auxDef_9810

theorem aux_lem_18781 : distCardDef := by
  intro A d n S σ _ _ Z w y e p m w' y' e' m' m'' h h' hy hy' aux_sym_5944 hlt
  obtain ⟨P, hP, ⟨⟨hw, hw'⟩, ⟨E, hE⟩⟩, ht⟩ := aux_lem_20892 S _ _
    (aux_lem_5786 S _ _ _ _ (aux_lem_5786 S _ _ _ _ (aux_lem_5786 S _ _ _ _ h h') aux_sym_5944)
      (aux_lem_21663 S y y' hy hy')) hlt
  have h_step_23599 : dist (A.auxDef_6224 P y) (A.auxDef_6224 P y') ≤ dist y y' := by
    simpa using (aux_sym_279.aux_lem_20003 P).dist_le_mul y y'
  refine ⟨P, hP, E, hE.1, abs_le.2 ⟨?_, ?_⟩⟩ <;>
  linarith [hw E hE, hw' E hE, ht.2.2.1,
    dist_triangle4 (w P E) (A.auxDef_6224 P y) (A.auxDef_6224 P y') (w' P E),
    dist_triangle4 (A.auxDef_6224 P y) (w P E) (w' P E) (A.auxDef_6224 P y'), dist_comm (w P E) (A.auxDef_6224 P y),
    dist_comm (w' P E) (A.auxDef_6224 P y')]

end aux_sym_4781.AuxNs6801
