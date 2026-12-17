import Mathlib
import Proofs.Weierstrass.WeierstrassDerivationMvpoly
import Proofs.Derivation.DerivationMvpolyPolyNe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.aux_sym_6392.AuxNs6063

open aux_sym_8266.aux_sym_6392 aux_sym_8266.aux_sym_6392.Z MvPolynomial

noncomputable section

section Basic

variable {l : ℂ} (Λ : AuxNs420 l)

theorem eq_of_complex_lem_743 (v w : Fin 4 → ℂ) (b : aux_sym_7951) : Λ.aux_sym_3308 v (Λ.aux_sym_3308 w b) = Λ.aux_sym_3308 w (Λ.aux_sym_3308 v b) := by
  have h := congrArg (fun D : Derivation ℂ aux_sym_7951 aux_sym_7951 => D b) (AuxNs1058.of_complex_lem_83 Λ v w)
  simp only [Derivation.commutator_apply] at h
  exact sub_eq_zero.mp h

theorem aux_lem_14961 (v w : Fin 4 → ℂ) : Λ.aux_sym_3308 (v - w) = Λ.aux_sym_3308 v - Λ.aux_sym_3308 w := by
  have : v - w = v + (-1 : ℂ) • w := by rw [neg_one_smul, sub_eq_add_neg]
  rw [this, Z.aux_lem_16951, Z.aux_eq_lem_14524, neg_one_smul, sub_eq_add_neg]

theorem aux_eq_lem_6225 (i : Fin 4) : Λ.aux_sym_2286 i (aux_sym_1878 i) = 2 * aux_sym_5721 i := by
  have h := AuxNs1058.mvpoly_poly_eq_lem_26 Λ i (Fin.castAdd 4 i)
  rw [Pi.single_eq_same, Pi.single_apply, if_neg (AuxNs1058.aux_ne_lem_237 i i)] at h
  simpa [aux_sym_1878] using h

theorem poly_aeval_eq_lem_35 (i : Fin 4) :
    Λ.aux_sym_2286 i (aux_sym_5721 i) = Polynomial.aeval (aux_sym_1878 i) (Polynomial.derivative (Λ.aux_sym_3081 i)) := by
  have h := AuxNs1058.mvpoly_poly_eq_lem_26 Λ i (Fin.natAdd 4 i)
  rw [Pi.single_eq_same, Pi.single_apply,
    if_neg (fun e => AuxNs1058.aux_ne_lem_237 i i e.symm)] at h
  simpa [aux_sym_5721] using h

theorem poly_aeval_eq_zero_lem_5 (k i : Fin 4) :
    Λ.aux_sym_2286 k (aux_sym_5721 i ^ 2 - Polynomial.aeval (aux_sym_1878 i) (Λ.aux_sym_3081 i)) = 0 := by
  rw [map_sub, Derivation.leibniz_pow, Derivation.map_aeval]
  by_cases h : k = i
  · subst h
    rw [aux_eq_lem_6225, poly_aeval_eq_lem_35]
    simp only [smul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  · rw [AuxNs1058.aux_eq_zero_lem_709 Λ h, AuxNs1058.aux_eq_zero_lem_921 Λ h]
    simp

theorem poly_aeval_eq_zero_of_complex_lem_3 (v : Fin 4 → ℂ) (i : Fin 4) :
    Λ.aux_sym_3308 v (aux_sym_5721 i ^ 2 - Polynomial.aeval (aux_sym_1878 i) (Λ.aux_sym_3081 i)) = 0 := by
  have key : ∀ t : Finset (Fin 4),
      (∑ k ∈ t, v k • Λ.aux_sym_2286 k) (aux_sym_5721 i ^ 2 - Polynomial.aeval (aux_sym_1878 i) (Λ.aux_sym_3081 i)) = 0 := by
    intro t
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert j t hj ih =>
      rw [Finset.sum_insert hj, Derivation.add_apply, Derivation.smul_apply, ih, poly_aeval_eq_zero_lem_5]
      simp
  exact key Finset.univ

theorem aux_lem_5750 {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (auxDef_222 J) V)
    (x : Fin 4 → ℂ) : proj h x ∈ auxDef_222 J ∧ x - proj h x ∈ V := by
  refine ⟨by simp [proj], ?_⟩
  have := Submodule.projection_add_projection_eq_self h x
  have h2 : x - proj h x = V.projection (auxDef_222 J) h.symm x := by
    rw [sub_eq_iff_eq_add, add_comm]
    exact this.symm
  rw [h2]
  simp

theorem eq_of_complex_lem_1023 (x la : Fin 4 → ℂ) (hla : la ∈ Λ.aux_sym_2064) : Λ.aux_sym_18 (x + la) = Λ.aux_sym_18 x := by
  have hl : ∀ i, la i ∈ (Λ.aux_sym_7739 i).lattice := fun i =>
    hla i (Set.mem_univ i)
  unfold AuxNs420.aux_sym_18
  funext k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · simp only [Fin.addCases_left, AuxNs420.aux_decl_281, Pi.add_apply]
    rw [PeriodPair.weierstrassP_add_coe (Λ.aux_sym_7739 i) (x i) ⟨la i, hl i⟩]
  · simp only [Fin.addCases_right, AuxNs420.complexDef_3, Pi.add_apply]
    rw [PeriodPair.derivWeierstrassP_add_coe (Λ.aux_sym_7739 i) (x i) ⟨la i, hl i⟩]

theorem mvpoly_aeval_eq_zero_of_ideal_lem (h_step_31821 : idealComplexDef_13) (p : Ideal aux_sym_7951) {J : Finset (Fin 4)}
    (h : IsCompl (auxDef_222 J) (Stab Λ p)) (z la : Fin 4 → ℂ) (hla : la ∈ Λ.aux_sym_2064) (hz : z ∈ aux_sym_4529 Λ p)
    (hf : complexDef_528 Λ (z + proj h la)) : ∀ b ∈ p, MvPolynomial.aeval (Λ.aux_sym_18 (z + proj h la)) b = 0 := by
  obtain ⟨_, aux_sym_6589⟩ := aux_lem_5750 h la
  set v := la - proj h la with h_step_46596
  have hl : ∀ i, la i ∈ (Λ.aux_sym_7739 i).lattice := fun i =>
    hla i (Set.mem_univ i)
  have e : z + proj h la = (z + -v) + la := by
    rw [h_step_46596]
    abel
  have hfin : complexDef_528 Λ (z + -v) := by
    intro i hi
    apply hf i
    rw [e]
    exact (Λ.aux_sym_7739 i).lattice.add_mem hi (hl i)
  have hmem := h_step_31821 l Λ p z (-v) hz (Submodule.neg_mem _ aux_sym_6589) hfin
  intro b hb
  rw [e, eq_of_complex_lem_1023 Λ _ _ hla]
  exact hmem.2 b hb

end Basic

section aux_sym_8238

variable {l : ℂ} (Λ : AuxNs420 l)

def aux_sym_387 (ws : List (Bool × (Fin 4 → ℂ))) (b : aux_sym_7951) : aux_sym_7951 :=
  ws.foldl (fun acc x => Λ.aux_sym_3308 x.2 acc) b

def aux_sym_4293 (ws : List (Bool × (Fin 4 → ℂ))) : ℕ := ws.countP (fun x => x.1)

def AuxNs91 (V W : Submodule ℂ (Fin 4 → ℂ)) (ws : List (Bool × (Fin 4 → ℂ))) : Prop :=
  ∀ x ∈ ws, (x.1 = true → x.2 ∈ W) ∧ (x.1 = false → x.2 ∈ V)

theorem eq_of_list_lem_134 (x : Bool × (Fin 4 → ℂ)) (ws : List (Bool × (Fin 4 → ℂ))) (b : aux_sym_7951) :
    aux_sym_387 Λ (x :: ws) b = aux_sym_387 Λ ws (Λ.aux_sym_3308 x.2 b) := rfl

theorem aux_eq_lem_1380 (b : aux_sym_7951) : aux_sym_387 Λ [] b = b := rfl

theorem eq_of_complex_list_lem_2 (x : Bool × (Fin 4 → ℂ)) (ws : List (Bool × (Fin 4 → ℂ))) :
    aux_sym_4293 (x :: ws) = aux_sym_4293 ws + if x.1 then 1 else 0 := by
  unfold aux_sym_4293
  rw [List.countP_cons]

theorem aux_eq_lem_5425 (ws : List (Bool × (Fin 4 → ℂ))) (a b : aux_sym_7951) :
    aux_sym_387 Λ ws (a + b) = aux_sym_387 Λ ws a + aux_sym_387 Λ ws b := by
  induction ws generalizing a b with
  | nil => rfl
  | cons x ws ih => rw [eq_of_list_lem_134, eq_of_list_lem_134, eq_of_list_lem_134, map_add, ih]

theorem aux_eq_lem_140 (ws : List (Bool × (Fin 4 → ℂ))) (c : ℂ) (b : aux_sym_7951) :
    aux_sym_387 Λ ws (c • b) = c • aux_sym_387 Λ ws b := by
  induction ws generalizing b with
  | nil => rfl
  | cons x ws ih => rw [eq_of_list_lem_134, eq_of_list_lem_134, Derivation.map_smul, ih]

theorem aux_eq_zero_lem_1081 (ws : List (Bool × (Fin 4 → ℂ))) : aux_sym_387 Λ ws 0 = 0 := by
  simpa using aux_eq_lem_140 Λ ws 0 0

theorem eq_of_complex_list_lem_3 (ws : List (Bool × (Fin 4 → ℂ))) (v : Fin 4 → ℂ) (b : aux_sym_7951) :
    aux_sym_387 Λ ws (Λ.aux_sym_3308 v b) = Λ.aux_sym_3308 v (aux_sym_387 Λ ws b) := by
  induction ws generalizing b with
  | nil => rfl
  | cons x ws ih => rw [eq_of_list_lem_134, eq_of_list_lem_134, eq_of_complex_lem_743, ih]

variable (p : Ideal aux_sym_7951) (V W : Submodule ℂ (Fin 4 → ℂ))

theorem aux_lem_29827 (ws : List (Bool × (Fin 4 → ℂ))) (hws : AuxNs91 V W ws) :
    ∀ (t : ℕ) (c b : aux_sym_7951), (∀ ws', AuxNs91 V W ws' → aux_sym_4293 ws' ≤ t → aux_sym_387 Λ ws' b ∈ p) →
      aux_sym_4293 ws ≤ t → aux_sym_387 Λ ws (c * b) ∈ p := by
  induction ws with
  | nil =>
    intro t c b hb _
    exact p.mul_mem_left c (hb [] (fun x hx => absurd hx List.not_mem_nil) (Nat.zero_le _))
  | cons x ws ih =>
    intro t c b hb hc
    have h_step_1305 : AuxNs91 V W ws := fun y hy => hws y (List.mem_cons_of_mem _ hy)
    have hx := hws x List.mem_cons_self
    rw [eq_of_complex_list_lem_2] at hc
    rw [eq_of_list_lem_134, Derivation.leibniz, smul_eq_mul, smul_eq_mul, aux_eq_lem_5425]
    refine p.add_mem ?_ ?_
    · refine ih h_step_1305 (t - if x.1 then 1 else 0) c (Λ.aux_sym_3308 x.2 b) (fun ws' aux_sym_6589 aux_sym_7077 => ?_) (by omega)
      rw [← eq_of_list_lem_134]
      refine hb (x :: ws') (fun y hy => ?_) ?_
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact hx
        · exact aux_sym_6589 y hy
      · rw [eq_of_complex_list_lem_2]
        omega
    · rw [mul_comm]
      exact ih h_step_1305 t (Λ.aux_sym_3308 x.2 c) b hb (by omega)

def aux_sym_8813 (t : ℕ) : Ideal aux_sym_7951 where
  carrier := {b | ∀ ws, AuxNs91 V W ws → aux_sym_4293 ws ≤ t → aux_sym_387 Λ ws b ∈ p}
  add_mem' := by
    intro a b ha hb ws aux_sym_6589 hc
    rw [aux_eq_lem_5425]
    exact p.add_mem (ha ws aux_sym_6589 hc) (hb ws aux_sym_6589 hc)
  zero_mem' := by
    intro ws _ _
    rw [aux_eq_zero_lem_1081]
    exact p.zero_mem
  smul_mem' := by
    intro c b hb ws aux_sym_6589 hc
    exact aux_lem_29827 Λ p V W ws aux_sym_6589 _ c b hb hc

theorem aux_iff_lem_1727 {t : ℕ} {b : aux_sym_7951} :
    b ∈ aux_sym_8813 Λ p V W t ↔ ∀ ws, AuxNs91 V W ws → aux_sym_4293 ws ≤ t → aux_sym_387 Λ ws b ∈ p := Iff.rfl

theorem aux_mem_lem_2600 {t : ℕ} {b : aux_sym_7951} (hb : b ∈ aux_sym_8813 Λ p V W t) : b ∈ p :=
  hb [] (fun x hx => absurd hx List.not_mem_nil) (Nat.zero_le _)

theorem aux_mem_lem_2350 {t t' : ℕ} (h_step_36891 : t' ≤ t) {b : aux_sym_7951} (hb : b ∈ aux_sym_8813 Λ p V W t) :
    b ∈ aux_sym_8813 Λ p V W t' :=
  fun ws aux_sym_6589 hc => hb ws aux_sym_6589 (hc.trans h_step_36891)

theorem mem_of_complex_lem_126 {t : ℕ} {v : Fin 4 → ℂ} (aux_sym_6589 : v ∈ V) {b : aux_sym_7951} (hb : b ∈ aux_sym_8813 Λ p V W t) :
    Λ.aux_sym_3308 v b ∈ aux_sym_8813 Λ p V W t := by
  intro ws hws hc
  rw [← eq_of_list_lem_134 Λ (false, v)]
  refine hb _ (fun y hy => ?_) (by rw [eq_of_complex_list_lem_2]; simpa using hc)
  rcases List.mem_cons.mp hy with rfl | hy
  · exact ⟨fun h => absurd h (by simp), fun _ => aux_sym_6589⟩
  · exact hws y hy

theorem mem_of_complex_lem_107 {t : ℕ} {w : Fin 4 → ℂ} (hw : w ∈ W) {b : aux_sym_7951} (hb : b ∈ aux_sym_8813 Λ p V W (t + 1)) :
    Λ.aux_sym_3308 w b ∈ aux_sym_8813 Λ p V W t := by
  intro ws hws hc
  rw [← eq_of_list_lem_134 Λ (true, w)]
  refine hb _ (fun y hy => ?_) (by rw [eq_of_complex_list_lem_2]; simpa using hc)
  rcases List.mem_cons.mp hy with rfl | hy
  · exact ⟨fun _ => hw, fun h => absurd h (by simp)⟩
  · exact hws y hy

end aux_sym_8238

section h_step_9989

variable {l : ℂ} (Λ : AuxNs420 l)

theorem mem_of_ideal_complex_lem (p : Ideal aux_sym_7951) {J : Finset (Fin 4)} (h : IsCompl (auxDef_222 J) (Stab Λ p)) {t : ℕ}
    {x : Fin 4 → ℂ} (hx : x ∈ Λ.auxDef_13256.map (proj h)) {b : aux_sym_7951}
    (hb : b ∈ aux_sym_8813 Λ p (Stab Λ p) Λ.auxDef_13256 (t + 1)) : Λ.aux_sym_3308 x b ∈ aux_sym_8813 Λ p (Stab Λ p) Λ.auxDef_13256 t := by
  obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hx
  have e : proj h w = w - (w - proj h w) := by abel
  rw [e, aux_lem_14961, Derivation.sub_apply]
  exact Submodule.sub_mem _ (mem_of_complex_lem_107 Λ p _ _ hw hb)
    (aux_mem_lem_2350 Λ p _ _ (Nat.le_succ t) (mem_of_complex_lem_126 Λ p _ _ (aux_lem_5750 h w).2 hb))

def aux_sym_5458 (F : MvPolynomial (Fin 4) ℂ) (s : ℕ) : Submodule ℂ aux_sym_7951 :=
  Submodule.span ℂ {b | ∃ κ : Fin 2 → ℕ, κ 0 + κ 1 ≤ s ∧ b = Λ.aux_sym_7216 κ (mvpolyAlgHomComplexDef_14 F)}

theorem complex_eq_lem_549 {w : Fin 4 → ℂ} (hw : w ∈ Λ.auxDef_13256) :
    ∃ c0 c1 : ℂ, w = c0 • Λ.aux_sym_3055 + c1 • Λ.aux_sym_2416 := by
  obtain ⟨c, rfl⟩ := hw
  refine ⟨c 0, c 1, ?_⟩
  funext k
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, AuxNs420.aux_sym_3055, AuxNs420.aux_sym_2416,
    mul_comm]

theorem aux_eq_lem_5887 (κ : Fin 2 → ℕ) (b : aux_sym_7951) :
    Λ.aux_sym_3308 Λ.aux_sym_3055 (Λ.aux_sym_7216 κ b) = Λ.aux_sym_7216 ![κ 0 + 1, κ 1] b := by
  simp only [AuxNs420.aux_sym_7216, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [Function.iterate_succ_apply']

theorem aux_eq_lem_11853 (κ : Fin 2 → ℕ) (b : aux_sym_7951) :
    Λ.aux_sym_3308 Λ.aux_sym_2416 (Λ.aux_sym_7216 κ b) = Λ.aux_sym_7216 ![κ 0, κ 1 + 1] b := by
  have hc : Function.Commute (Λ.aux_sym_3308 Λ.aux_sym_2416) (Λ.aux_sym_3308 Λ.aux_sym_3055) := fun x => eq_of_complex_lem_743 Λ _ _ x
  simp only [AuxNs420.aux_sym_7216, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [(hc.iterate_right (κ 0)) _, Function.iterate_succ_apply']

theorem mem_of_mvpoly_complex_lem_17 (F : MvPolynomial (Fin 4) ℂ) (s : ℕ) {w : Fin 4 → ℂ} (hw : w ∈ Λ.auxDef_13256) {b : aux_sym_7951}
    (hb : b ∈ aux_sym_5458 Λ F s) : Λ.aux_sym_3308 w b ∈ aux_sym_5458 Λ F (s + 1) := by
  obtain ⟨c0, c1, rfl⟩ := complex_eq_lem_549 Λ hw
  have hle : aux_sym_5458 Λ F s ≤ (aux_sym_5458 Λ F (s + 1)).comap (Λ.aux_sym_3308 (c0 • Λ.aux_sym_3055 + c1 • Λ.aux_sym_2416)).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨κ, hκ, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    show Λ.aux_sym_3308 (c0 • Λ.aux_sym_3055 + c1 • Λ.aux_sym_2416) (Λ.aux_sym_7216 κ (mvpolyAlgHomComplexDef_14 F)) ∈ aux_sym_5458 Λ F (s + 1)
    rw [Z.aux_lem_16951, Z.aux_eq_lem_14524, Z.aux_eq_lem_14524, Derivation.add_apply, Derivation.smul_apply,
      Derivation.smul_apply, aux_eq_lem_5887, aux_eq_lem_11853]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
      (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
    · exact ⟨_, by simp; omega, rfl⟩
    · exact ⟨_, by simp; omega, rfl⟩
  exact hle hb

theorem aux_sym_1526 (F : MvPolynomial (Fin 4) ℂ) (p : Ideal aux_sym_7951) {s N : ℕ} (hsN : s ≤ N)
    (hp : aux_sym_7276 Λ F N ≤ p) {b : aux_sym_7951} (hb : b ∈ aux_sym_5458 Λ F s) : b ∈ p := by
  have : aux_sym_5458 Λ F s ≤ p.restrictScalars ℂ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨κ, hκ, rfl⟩
    exact hp (Ideal.mem_sup_right (Ideal.subset_span ⟨κ, hκ.trans hsN, rfl⟩))
  exact this hb

theorem le_of_mvpoly_ideal_lem_15 (F : MvPolynomial (Fin 4) ℂ) (p : Ideal aux_sym_7951) (N : ℕ) (hp : aux_sym_7276 Λ F N ≤ p)
    (ws : List (Bool × (Fin 4 → ℂ))) (hws : AuxNs91 (Stab Λ p) Λ.auxDef_13256 ws) :
    ∀ (t s : ℕ) (b : aux_sym_7951), aux_sym_4293 ws ≤ t → b ∈ aux_sym_5458 Λ F s → s + t + 1 ≤ N → aux_sym_387 Λ ws b ∈ p := by
  induction ws with
  | nil => intro t s b _ hb hst; exact aux_sym_1526 Λ F p (by omega) hp hb
  | cons x ws ih =>
    intro t s b hc hb hst
    have h_step_1305 : AuxNs91 (Stab Λ p) Λ.auxDef_13256 ws := fun y hy => hws y (List.mem_cons_of_mem _ hy)
    have hx := hws x List.mem_cons_self
    rw [eq_of_complex_list_lem_2] at hc
    rw [eq_of_list_lem_134]
    cases hx1 : x.1 with
    | true =>
      rw [hx1] at hc
      simp only [if_true] at hc
      exact ih h_step_1305 (t - 1) (s + 1) _ (by omega) (mem_of_mvpoly_complex_lem_17 Λ F s (hx.1 hx1) hb) (by omega)
    | false =>
      rw [hx1] at hc
      rw [eq_of_complex_list_lem_3]
      exact (hx.2 hx1) _ (ih h_step_1305 t s b (by simpa using hc) hb hst)

theorem le_of_mvpoly_ideal_lem_4 (F : MvPolynomial (Fin 4) ℂ) (p : Ideal aux_sym_7951) (T' r : ℕ) (hT : 1 ≤ T')
    (hp : aux_sym_7276 Λ F ((r + 1) * T') ≤ p) : aux_sym_7276 Λ F (r * T') ≤ aux_sym_8813 Λ p (Stab Λ p) Λ.auxDef_13256 (T' - 1) := by
  refine sup_le ?_ ?_
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩ ws _ _
    cases ws with
    | nil => exact hp (Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩))
    | cons x ws => rw [eq_of_list_lem_134, poly_aeval_eq_zero_of_complex_lem_3, aux_eq_zero_lem_1081]; exact p.zero_mem
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨κ, hκ, rfl⟩ ws hws hc
    refine le_of_mvpoly_ideal_lem_15 Λ F p _ hp ws hws (T' - 1) (r * T') _ hc
      (Submodule.subset_span ⟨κ, hκ, rfl⟩) ?_
    rw [add_mul, one_mul]
    omega

theorem le_of_ideal_complex_lem (p : Ideal aux_sym_7951) {J : Finset (Fin 4)} (h : IsCompl (auxDef_222 J) (Stab Λ p))
    {x : Fin 4 → ℂ} (k : ℕ) (hx : 0 < k → x ∈ Λ.auxDef_13256.map (proj h)) :
    ∀ (t : ℕ) (b : aux_sym_7951), k ≤ t → b ∈ aux_sym_8813 Λ p (Stab Λ p) Λ.auxDef_13256 t →
      (⇑(Λ.aux_sym_3308 x))^[k] b ∈ aux_sym_8813 Λ p (Stab Λ p) Λ.auxDef_13256 (t - k) := by
  induction k with
  | zero => intro t b _ hb; simpa using hb
  | succ k ih =>
    intro t b hk hb
    rw [Function.iterate_succ_apply']
    have h1 := ih (fun aux_sym_6142 => hx (Nat.succ_pos k)) t b (by omega) hb
    have e : t - k = (t - (k + 1)) + 1 := by omega
    rw [e] at h1
    exact mem_of_ideal_complex_lem Λ p h (hx (Nat.succ_pos k)) h1

theorem sum_le_of_ideal_complex_lem (p : Ideal aux_sym_7951) {J : Finset (Fin 4)} (h : IsCompl (auxDef_222 J) (Stab Λ p)) {m : ℕ}
    (u : Fin m → Fin 4 → ℂ) (μ : Fin m →₀ ℕ)
    (hu : ∀ j, 0 < μ j → u j ∈ Λ.auxDef_13256.map (proj h)) (L : List (Fin m)) :
    ∀ (t : ℕ) (b : aux_sym_7951), (L.map μ).sum ≤ t → b ∈ aux_sym_8813 Λ p (Stab Λ p) Λ.auxDef_13256 t →
      (L.foldr (fun j g => (⇑(Λ.aux_sym_3308 (u j)))^[μ j] ∘ g) id) b ∈
        aux_sym_8813 Λ p (Stab Λ p) Λ.auxDef_13256 (t - (L.map μ).sum) := by
  induction L with
  | nil => intro t b _ hb; simpa using hb
  | cons j L ih =>
    intro t b hs hb
    simp only [List.map_cons, List.sum_cons] at hs ⊢
    simp only [List.foldr_cons, Function.comp_apply]
    have h1 := ih t b (by omega) hb
    have h2 := le_of_ideal_complex_lem Λ p h (μ j) (hu j) _ _ (by omega) h1
    have e : t - (L.map μ).sum - μ j = t - (μ j + (L.map μ).sum) := by omega
    rwa [e] at h2

def finsetDef_410 {m : ℕ} (w : Fin m → ℕ) (N : ℕ) : Ideal (MvPowerSeries (Fin m) ℂ) where
  carrier := {f | ∀ d, Finsupp.weight w d < N → MvPowerSeries.coeff d f = 0}
  add_mem' := by
    intro a b ha hb d hd
    rw [map_add, ha d hd, hb d hd, add_zero]
  zero_mem' := by
    intro d _
    simp
  smul_mem' := by
    intro c f hf d hd
    classical
    rw [smul_eq_mul, MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have : Finsupp.weight w x.2 < N := by
      refine lt_of_le_of_lt ?_ hd
      rw [← hx, map_add]
      exact Nat.le_add_left _ _
    rw [hf _ this, mul_zero]

end h_step_9989

end

end aux_sym_8266.aux_sym_6392.AuxNs6063

namespace aux_sym_8266.aux_sym_6392

open aux_sym_8266.aux_sym_6392.Z aux_sym_8266.aux_sym_6392.AuxNs6063

theorem aux_lem_5921 (h_step_31821 : idealComplexDef_13) : mvpolyIdealComplexDef_43 := by
  intro l Λ F T' r p J h Γ p1 m u hp hu hΓ γ hγ f hf
  rcases Nat.eq_zero_or_pos T' with hT | hT
  · subst hT
    simp
  have hle : mvpolyIdealComplexDef Λ F (r * T') p J Γ p1 u γ ≤ finsetDef_410 (wt (sig Λ h) T') T' := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨z, b, hz, hb, rfl⟩ d hd
    obtain ⟨la, hla, h_step_39314⟩ := hΓ γ hγ
    have hw : Finsupp.weight (wt (sig Λ h) T') d = ∑ j, d j * wt (sig Λ h) T' j := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype]
      · simp [smul_eq_mul]
      · intro i; simp
    have hsupp : ∀ j, 0 < d j → (j : ℕ) < sig Λ h := by
      intro j hj
      by_contra hn
      have h1 : d j * wt (sig Λ h) T' j ≤ ∑ j, d j * wt (sig Λ h) T' j :=
        Finset.single_le_sum (f := fun j => d j * wt (sig Λ h) T' j) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ j)
      have h2 : wt (sig Λ h) T' j = T' := by simp [wt, hn]
      rw [h2] at h1
      have : T' ≤ d j * T' := Nat.le_mul_of_pos_left T' hj
      omega
    have hsum : ((List.finRange m).map d).sum ≤ T' - 1 := by
      rw [← Fin.sum_univ_def]
      have : ∑ j, d j = ∑ j, d j * wt (sig Λ h) T' j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rcases Nat.eq_zero_or_pos (d j) with h0 | h0
        · simp [h0]
        · simp [wt, hsupp j h0]
      omega
    have h_step_53993 := le_of_mvpoly_ideal_lem_4 Λ F p T' r hT hp hb
    have h_step_33896 := sum_le_of_ideal_complex_lem Λ p h u d (fun j hj => hu j (hsupp j hj)) (List.finRange m) (T' - 1)
      b hsum h_step_53993
    have aux_sym_6647 := mvpoly_aeval_eq_zero_of_ideal_lem Λ h_step_31821 p h z la hla hz.1 (by rw [h_step_39314]; exact (hz.2.2 γ hγ).1)
      _ (aux_mem_lem_2600 Λ p _ _ h_step_33896)
    rw [h_step_39314] at aux_sym_6647
    show (∏ j, ((d j).factorial : ℂ))⁻¹ *
      (MvPolynomial.aeval (Λ.aux_sym_18 (z + γ))).toRingHom (derivationComplexListDef (fun j => Λ.aux_sym_3308 (u j)) d b) = 0
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, derivationComplexListDef]
    rw [aux_sym_6647, mul_zero]
  exact MvPowerSeries.nat_le_weightedOrder _ (hle hf)

end aux_sym_8266.aux_sym_6392

