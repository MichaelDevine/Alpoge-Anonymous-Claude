import Proofs.Measure.MeasureMvpolyTrace
import Proofs.LinearMap.LinearMapTendstoEventuallyIff
import Proofs.General.AuxLeLemmas25

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.AuxNs6095
open aux_sym_4249 aux_sym_4249.aux_sym_3844 aux_sym_4249.AuxStruct26
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_sym_7328 AuxNs34 aux_sym_8265 AuxNs3239 AuxStruct92 aux_sym_5591 aux_sym_10603 aux_sym_4028)
open aux_sym_4249.AuxNs4096.aux_sym_9450 (aux_sym_384)

private theorem aux_le_lem_9392 {L : Type*} [aux_sym_7861 L] {V V' Y T E Z : L} (hV : IsCompl V V')
    (hY : Y = Y ⊓ V ⊔ Y ⊓ V') (hE : E ≤ V) (aux_sym_5944 : Z ≤ Y ⊔ V' ⊔ T) :
    val (E ⊓ Z) ≤ val (E ⊓ Y) + val T := by
  have cut : V ⊓ (Y ⊔ V') ≤ Y := by
    have h : Y ⊔ V' ≤ Y ⊓ V ⊔ V' :=
      sup_le (hY.le.trans (sup_le_sup_left inf_le_right _)) le_sup_right
    refine (inf_le_inf_left V h).trans ?_
    rw [inf_comm, sup_inf_assoc_of_le _ inf_le_right, hV.symm.inf_eq_bot, sup_bot_eq]
    exact inf_le_left
  have h₁ : val (E ⊓ Z) ≤ val (E ⊓ (Y ⊔ V' ⊔ T)) := AuxStruct315.aux_sym_5520 (inf_le_inf_left E aux_sym_5944)
  have h₂ := AuxStruct315.aux_le_lem_2061 E (le_sup_left : Y ⊔ V' ≤ Y ⊔ V' ⊔ T)
  have h₃ := AuxStruct315.aux_sym_4634 (Y ⊔ V') T
  have h₄ := aux_sym_7861.aux_sym_10201 ((Y ⊔ V') ⊓ T)
  have h₅ : val (E ⊓ (Y ⊔ V')) ≤ val (E ⊓ Y) :=
    AuxStruct315.aux_sym_5520 (le_inf inf_le_left ((inf_le_inf_right _ hE).trans cut))
  linarith

private theorem measurable_lem_134 {B Ω : Type} [Finite B] [MeasurableSpace Ω] {q : B → Ω → Prop}
    (h : ∀ β, MeasurableSet {ω | q β ω}) : MeasurableSet {ω | ∀ β, q β ω} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter h

section h_step_13309
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

private theorem poly_aeval_eq_of_coeff_lem {g : M.toAuxStruct26.subalgebraDef_25} {f : Polynomial K} (hf : f.coeff 0 = 1) {n : ℕ}
    {A : M.Sub Unit} (hA : A ≤ Sub.linearMapComapDef_2 (g ^ n) ⊥) :
    aux_sym_6360 (A.linearMapDef_4 (Polynomial.aeval g f) : M.Sub Unit) = aux_sym_6360 A := by
  have aux_sym_1175 : IsCoprime f Polynomial.X := ⟨1, -f.divX, by
    have h := Polynomial.X_mul_divX_add f
    rw [hf, Polynomial.C_1] at h
    linear_combination -h⟩
  obtain ⟨a, b, hab⟩ := aux_sym_1175.pow_right (n := n)
  have one : Polynomial.aeval g a * Polynomial.aeval g f + Polynomial.aeval g b * g ^ n = 1 := by
    simpa using congrArg (Polynomial.aeval g) hab
  have bot : A ⊓ Sub.linearMapComapDef_2 (Polynomial.aeval g f) ⊥ = ⊥ := by
    refine le_bot_iff.1 ((Sub.aux_eq_lem_13938 _).ge.trans ?_)
    rw [← one]
    refine (Sub.aux_le_lem_6401 _ _ _).trans (sup_le ?_ ?_) <;> rw [Sub.aux_eq_lem_2636] <;>
      refine (Sub.aux_le_lem_3456 _ ((Sub.aux_lem_23800 _).l_le ?_)).trans (Sub.aux_eq_lem_4588 _).le
    exacts [inf_le_right, inf_le_left.trans hA]
  rw [aux_eq_lem_3533 (Polynomial.aeval g f) A, bot, aux_eq_zero_lem_1398, add_zero]

private theorem poly_aeval_le_lem_5 {g : M.toAuxStruct26.subalgebraDef_25} (f : Polynomial K) {n : ℕ} {A B : M.Sub Unit}
    (hA : A ≤ Sub.linearMapComapDef_2 (g ^ n) ⊥) (h : ∀ i ≤ n, A.linearMapDef_4 (g ^ i) ≤ B) :
    A.linearMapDef_4 (Polynomial.aeval g f) ≤ B := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Sub.sum_le_of_finset_lem_125 fun i _ => (Sub.aux_le_lem_2718 _ _ _).trans ?_
  rcases le_total i n with hi | hi
  · exact h i hi
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [pow_add, Sub.aux_eq_lem_2636]
    exact ((Sub.aux_le_lem_3456 _ ((Sub.aux_lem_23800 _).l_le hA)).trans (Sub.aux_eq_lem_4588 _).le).trans bot_le

private theorem poly_aeval_le_lem {g : M.toAuxStruct26.subalgebraDef_25} (f : Polynomial K) {A : M.Sub Unit}
    (hA : A.linearMapDef_4 g ≤ A) : A.linearMapDef_4 (Polynomial.aeval g f) ≤ A := by
  have pow : ∀ i : ℕ, A.linearMapDef_4 (g ^ i) ≤ A := by
    intro i
    induction i with
    | zero => rw [pow_zero, Sub.aux_eq_lem_13938]
    | succ i ih =>
      rw [pow_succ, Sub.aux_eq_lem_2636]
      exact (Sub.aux_le_lem_3456 _ hA).trans ih
  rw [Polynomial.aeval_eq_sum_range]
  exact Sub.sum_le_of_finset_lem_125 fun i _ => (Sub.aux_le_lem_2718 _ _ _).trans (pow i)

private theorem aux_le_lem_9109 {ι : Type} {G : AuxNs3239 M ι} {S : M.Sub Unit} (hS : G.AuxNs427 S)
    (s : Set ι) : S.linearMapDef_4 (G.aux_sym_297 s) ≤ S := by
  classical
  unfold AuxNs3239.aux_sym_297 Finsupp.sum
  refine Sub.sum_le_of_finset_lem_125 fun i _ => ?_
  dsimp only
  split_ifs
  · exact hS i
  · exact (Sub.aux_sym_7480 S).trans_le bot_le
private theorem poly_aeval_eq_of_coeff_lem_3 {ι : Type} {G : AuxNs3239 M ι} {H U : Set ι} (hdisj : Disjoint H U)
    {g : M.toAuxStruct26.subalgebraDef_25} (hU : (G.aux_sym_60 U).linearMapDef_4 g ≤ G.aux_sym_60 U)
    (h_step_5967 : (G.aux_sym_60 (H ∪ U)).linearMapDef_4 g ≤ G.aux_sym_60 (H ∪ U))
    {f : Polynomial K} (hf : f.coeff 0 = 1) {h : ℕ} {A : M.Sub Unit} (h_step_10372 : A ≤ G.aux_sym_60 H)
    (hA : A ≤ Sub.linearMapComapDef_2 (g ^ h) ⊥) :
    aux_sym_6360 A = aux_sym_6360 ((A.linearMapDef_4 (Polynomial.aeval g f)).linearMapDef_4 (G.aux_sym_297 H)) := by
  set F := Polynomial.aeval g f with hF
  have aux_sym_617 : ∀ s, G.aux_sym_297 s * G.aux_sym_297 s = G.aux_sym_297 s := fun s => by rw [G.aux_eq_lem_1168, Set.inter_self]
  set B := A ⊓ Sub.linearMapComapDef_2 (G.aux_sym_297 H * F) ⊥ with hB
  have h_step_49234 : B.linearMapDef_4 F ≤ G.aux_sym_60 U := by
    rw [Sub.aux_iff_lem_1027]
    intro x hx
    have h₁ := poly_aeval_le_lem f h_step_5967
      ⟨x, (inf_le_left.trans (h_step_10372.trans (G.aux_le_lem_365 fun t ht _ => Or.inl ht))) hx, rfl⟩
    have h₂ : (G.aux_sym_297 H).1 (F.1 (x ())) = 0 := congrFun (Sub.aux_sym_334.1 (Sub.aux_iff_lem_262.1 hx.2)) ()
    change _ ∈ (Sub.linearMapDef_4 (G.aux_sym_297 (H ∪ U)) ⊤).1 at h₁
    change _ ∈ (Sub.linearMapDef_4 (G.aux_sym_297 U) ⊤).1
    rw [Sub.aux_iff_lem_651 (aux_sym_617 _)] at h₁ ⊢
    rintro ⟨⟩
    have h₃ := h₁ ()
    rw [G.aux_eq_lem_8747 hdisj] at h₃
    change (G.aux_sym_297 H).1 (F.1 (x ())) + (G.aux_sym_297 U).1 (F.1 (x ())) = F.1 (x ()) at h₃
    rw [h₂, zero_add] at h₃
    exact h₃
  have aux_sym_1175 : IsCoprime f Polynomial.X := ⟨1, -f.divX, by
    have e₀ := Polynomial.X_mul_divX_add f
    rw [hf, Polynomial.C_1] at e₀
    linear_combination -e₀⟩
  obtain ⟨u, w, huw⟩ := aux_sym_1175.pow_right (n := h)
  have one : Polynomial.aeval g u * F + Polynomial.aeval g w * g ^ h = 1 := by
    simpa [hF] using congrArg (Polynomial.aeval g) huw
  have h_step_50523 : B ≤ G.aux_sym_60 U := by
    refine (Sub.aux_eq_lem_13938 B).ge.trans ?_
    rw [← one]
    refine (Sub.aux_le_lem_6401 _ _ _).trans (sup_le ?_ ?_) <;> rw [Sub.aux_eq_lem_2636]
    · exact (Sub.aux_le_lem_3456 _ h_step_49234).trans (poly_aeval_le_lem u hU)
    · exact (Sub.aux_le_lem_3456 _ ((Sub.aux_lem_23800 _).l_le (inf_le_left.trans hA))).trans
        ((Sub.aux_eq_lem_4588 _).trans_le bot_le)
  have hB0 : B = ⊥ := by
    have h₁ := le_inf (inf_le_left.trans h_step_10372) h_step_50523
    rwa [← G.aux_eq_lem_242, hdisj.inter_eq, G.aux_eq_lem_150, le_bot_iff] at h₁
  have h₁ := aux_eq_lem_3533 (G.aux_sym_297 H * F) A
  rwa [← hB, hB0, aux_eq_zero_lem_1398, add_zero, Sub.aux_eq_lem_2636] at h₁
end h_step_13309

section AuxNs4561
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ}

private theorem aux_eq_lem_1943 (t : aux_sym_384 dep → ℕ) (β β' : aux_sym_384 dep) (i : ℕ) :
    auxDef_8919 p (t + Pi.single β (p ^ β.1.2 * i)) β' =
      auxDef_8919 p t β' + if β' = β then (i : ℝ) else 0 := by
  unfold auxDef_8919
  rcases eq_or_ne β' β with rfl | h
  · have hp : (p : ℝ) ^ β'.1.2 ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    simp only [Pi.add_apply, Pi.single_eq_same, ite_true]
    push_cast
    field_simp
  · simp [h]

private theorem aux_eq_lem_3817 (Z : AuxStruct160 p dep) (β : aux_sym_384 dep) (k : ℕ) (t : aux_sym_384 dep → ℕ) :
    Z.ν β ^ k * Z.G.π t = Z.G.π (t + Pi.single β k) * Z.ν β ^ k := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_assoc, Z.aux_sym_8187, ← mul_assoc, ih, mul_assoc, ← pow_succ, add_assoc,
      ← Pi.single_add, add_comm 1 k]

private theorem aux_le_lem_2537 (Z : AuxStruct160 p dep) (β : aux_sym_384 dep) (i : ℕ)
    {H H' : Set (aux_sym_384 dep → ℕ)} (h : ∀ t ∈ H, ∀ t' : aux_sym_384 dep → ℕ,
      (∀ β', auxDef_8919 p t' β' = auxDef_8919 p t β' + if β' = β then (i : ℝ) else 0) → t' ∈ H') :
    (Z.G.aux_sym_60 H).linearMapDef_4 ((Z.ν β ^ p ^ β.1.2) ^ i) ≤ Z.G.aux_sym_60 H' := by
  rw [← pow_mul]
  refine (Z.G.aux_le_lem_7076 (φ := (· + Pi.single β (p ^ β.1.2 * i))) (fun t => ?_) H).trans
    (Z.G.aux_le_lem_365 ?_)
  · conv_lhs => rw [← Z.G.idem t, ← mul_assoc, aux_eq_lem_3817]
  · rintro _ ⟨t, ht, rfl⟩ -
    exact h t ht _ (aux_eq_lem_1943 t β · i)
end AuxNs4561


theorem aux_lem_8819 : auxDef_664 := by
  intro scale len p _ ι _ _ dep n a e σ S I β hβ
  set b := Fintype.card (aux_sym_384 dep)
  set P := aux_sym_161 b n a e σ
  obtain ⟨h_step_27241, h_step_14679, -, h_step_6970, -, -, -, -⟩ := scale b n a e σ P S.sizes rfl
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast S.sizes.blocks
  have ha : 3 ≤ a := S.sizes.tail.1
  have hA : P.A = n * a * σ := rfl
  set h := ⌈P.N⌉₊
  have hhN : (h : ℝ) < P.N + 1 := Nat.ceil_lt_add_one (by linarith)
  have aux_sym_8602 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hσ : 0 < σ := by linarith
  have hn : (β.1.2 : ℝ) + 1 ≤ n := by
    have h₁ := β.2
    have h₂ := (S.depth β.1.1).2
    exact_mod_cast (by omega : β.1.2 + 1 ≤ n)
  have hn1 : (1 : ℝ) ≤ n := by linarith [Nat.cast_nonneg (α := ℝ) β.1.2]
  set q := p ^ β.1.2
  obtain ⟨f, aux_sym_706, hf⟩ := S.Z.last β
  set g := S.Z.ν β ^ q with hg
  set F := Polynomial.aeval g f
  set H : Set (aux_sym_384 dep → ℕ) := {t | ∀ β', auxDef_8919 p t β' - (if β' ∈ I then (h : ℝ) else 0) ∈
    Set.Ico (P.Δ + 3) (2 * P.Δ + 3)}
  set U : Set (aux_sym_384 dep → ℕ) := {t | (∀ β' ≠ β, auxDef_8919 p t β' - (if β' ∈ I then (h : ℝ) else 0) ∈
    Set.Ico (P.Δ + 3) (2 * P.Δ + 3)) ∧ 2 * P.Δ + 3 ≤ auxDef_8919 p t β}
  have h_step_44769 : ∀ t ∈ H, auxDef_8919 p t β ∈ Set.Ico (P.Δ + 3) (2 * P.Δ + 3) := fun t ht => by
    simpa [hβ] using ht β
  have hdisj : Disjoint H U :=
    Set.disjoint_left.2 fun t ht hu => by linarith [(h_step_44769 t ht).2, hu.2]
  set V := S.Z.G.aux_sym_60 H ⊓ Sub.linearMapComapDef_2 (S.Z.ν β ^ (q * h)) ⊥
  have aux_sym_5181 : V ≤ Sub.linearMapComapDef_2 (g ^ h) ⊥ := by rw [hg, ← pow_mul]; exact inf_le_right
  have h_step_37990 : V ≤ S.Z.G.aux_sym_60 H := inf_le_left
  have h_step_27764 : (S.Z.G.aux_sym_60 U).linearMapDef_4 g ≤ S.Z.G.aux_sym_60 U := by
    have := aux_le_lem_2537 S.Z.toAuxStruct160 β 1 (H := U) (H' := U) fun t ht t' ht' => by
      refine ⟨fun β' aux_sym_8036 => ?_, ?_⟩
      · simp only [ht' β', aux_sym_8036, ↓reduceIte, add_zero]
        exact ht.1 β' aux_sym_8036
      · simp only [ht' β, ↓reduceIte, Nat.cast_one]
        linarith [ht.2]
    rwa [pow_one] at this
  have h_step_5967 : (S.Z.G.aux_sym_60 (H ∪ U)).linearMapDef_4 g ≤ S.Z.G.aux_sym_60 (H ∪ U) := by
    have := aux_le_lem_2537 S.Z.toAuxStruct160 β 1 (H := H ∪ U) (H' := H ∪ U) fun t ht t' ht' => by
      have other : ∀ β' ≠ β, auxDef_8919 p t' β' = auxDef_8919 p t β' := fun β' aux_sym_8036 => by
        simp only [ht' β', aux_sym_8036, ↓reduceIte, add_zero]
      have top : auxDef_8919 p t' β = auxDef_8919 p t β + 1 := by
        simp only [ht' β, ↓reduceIte, Nat.cast_one]
      rcases ht with ht | ht
      · by_cases hlt : auxDef_8919 p t' β < 2 * P.Δ + 3
        · refine Or.inl fun β' => ?_
          rcases eq_or_ne β' β with rfl | aux_sym_8036
          · simp only [hβ, ↓reduceIte, sub_zero]
            exact ⟨by linarith [(h_step_44769 t ht).1], hlt⟩
          · rw [other β' aux_sym_8036]
            exact ht β'
        · exact Or.inr ⟨fun β' aux_sym_8036 => (other β' aux_sym_8036).symm ▸ ht β', not_lt.1 hlt⟩
      · exact Or.inr ⟨fun β' aux_sym_8036 => (other β' aux_sym_8036).symm ▸ ht.1 β' aux_sym_8036, by linarith [ht.2]⟩
    rwa [pow_one] at this
  have step₁ : aux_sym_6360 V = aux_sym_6360 ((V.linearMapDef_4 F).linearMapDef_4 (S.Z.G.aux_sym_297 H)) :=
    poly_aeval_eq_of_coeff_lem_3 hdisj h_step_27764 h_step_5967 aux_sym_706 h_step_37990 aux_sym_5181
  set a' := P.A - P.Δ - 9 with ha'
  set a₀ := P.A - P.Δ - h - 6 with ha₀
  set aux_sym_5393 := S.X.Y (Pi.single β (p ^ β.1.2)) (Pi.single β 1) 0 a'
  set Ξ := S.X.Ξ β (a₀ + a')
  set E := P.aux_sym_7723 ∩ {ω : AuxNs34 (aux_sym_384 dep) | a₀ ≤ (ω β).1}
  set h_step_15585 := P.aux_sym_7723 ∩ {ω : AuxNs34 (aux_sym_384 dep) | ∀ β', P.y ω β' - (if β' ∈ I then (h : ℝ) else 0) ∈
    Set.Icc P.Δ (2 * P.Δ + 6)}
  set T := {ω : AuxNs34 (aux_sym_384 dep) | ∃ β', P.R ≤ (ω β').2} with hT
  have aux_sym_9425 : MeasurableSet (P.aux_sym_7723 : Set (AuxNs34 (aux_sym_384 dep))) := P.measurable_lem_13
  have aux_sym_6655 : MeasurableSet (P.aux_sym_2331 : Set (AuxNs34 (aux_sym_384 dep))) := P.measurable_lem_72
  have aux_sym_6617 : MeasurableSet (P.auxDef_3263 : Set (AuxNs34 (aux_sym_384 dep))) := P.measurable_lem_81
  have aux_sym_7331 : MeasurableSet {ω : AuxNs34 (aux_sym_384 dep) | a₀ ≤ (ω β).1} :=
    measurableSet_le measurable_const (by fun_prop)
  have aux_sym_6829 : MeasurableSet E := aux_sym_9425.inter aux_sym_7331
  have my := P.measurable_lem_156 (B := aux_sym_384 dep)
  have h_step_470 : ∀ β', Measurable fun ω : AuxNs34 (aux_sym_384 dep) => P.y ω β' :=
    fun β' => (measurable_pi_apply β').comp my
  have h_step_22300 : MeasurableSet h_step_15585 :=
    aux_sym_9425.inter (measurable_lem_134 fun β' => (h_step_470 β').sub_const _ measurableSet_Icc)
  have h_step_35011 : ∀ τ : aux_sym_384 dep → ℝ,
      MeasurableSet (P.aux_sym_7723 ∩ {ω : AuxNs34 (aux_sym_384 dep) | ∀ β', |P.y ω β' - τ β'| ≤ 3}) :=
    fun τ => aux_sym_9425.inter (measurable_lem_134 fun β' =>
      measurableSet_le (continuous_abs.measurable.comp ((h_step_470 β').sub_const _)) measurable_const)
  have aux_sym_4469 : MeasurableSet T := by
    rw [hT, Set.ofPred_exists]
    exact MeasurableSet.iUnion fun β' => measurableSet_le measurable_const (by fun_prop)
  have h_step_15841 : P.aux_sym_7723 ⊆ (P.aux_sym_2331 : Set (AuxNs34 (aux_sym_384 dep))) := fun ω hω β' => ⟨(hω.1 β').1, (hω.2 β').1⟩
  have h_step_45233 : S.X.C.cell E ≤ S.X.M P :=
    S.X.C.aux_le_lem_9417 aux_sym_6829 aux_sym_6655 (LE.le.eventuallySubset (Set.inter_subset_left.trans h_step_15841))
  set W := V.linearMapDef_4 F
  set aux_sym_1614 := S.Z.L.lift Ξ
  have hWY : W ≤ S.Z.L.lift aux_sym_5393 := by
    refine (Sub.aux_le_lem_3456 _ h_step_37990).trans (S.Z.G.aux_le_lem_7720 fun t ht => hf t a' ?_)
    linarith [(h_step_44769 t ht).2]
  have h_step_25124 : W ≤ S.Z.L.lift (S.X.C.cell E) := by
    refine poly_aeval_le_lem_5 f aux_sym_5181 fun i hi => ?_
    refine (Sub.aux_le_lem_3456 _ h_step_37990).trans ((aux_le_lem_2537 S.Z.toAuxStruct160 β i
      (H' := {t' | ∃ t ∈ H, ∀ β',
        auxDef_8919 p t' β' = auxDef_8919 p t β' + if β' = β then (i : ℝ) else 0})
      fun t ht t' ht' => ⟨t, ht, ht'⟩).trans (S.Z.G.aux_lem_490 fun t' ht' => ?_))
    obtain ⟨t, ht, ht'⟩ := ht'
    refine (S.Z.L.le_lift t').trans (S.Z.L.mono (S.X.C.aux_le_lem_9417 (h_step_35011 _) aux_sym_6829
      (LE.le.eventuallySubset fun ω hω => ⟨hω.1, ?_⟩)))
    have h₁ := (abs_le.1 (hω.2 β)).2
    simp only [ht' β, ↓reduceIte, aux_sym_5591.y] at h₁
    have h₂ := (h_step_44769 t ht).2
    have h₃ : (i : ℝ) ≤ h := by exact_mod_cast hi
    change a₀ ≤ (ω β).1
    linarith
  have h_step_50761 : S.X.AuxNs187 P ≤ S.X.C.cell P.auxDef_3263ᶜ ⊔ S.X.C.cell T := by
    rw [← S.X.C.measurable_fld_5 _ _ aux_sym_6617.compl aux_sym_4469]
    refine S.X.C.aux_le_lem_9417 (aux_sym_6655.diff aux_sym_9425) (aux_sym_6617.compl.union aux_sym_4469)
      (LE.le.eventuallySubset fun ω hω => ?_)
    by_contra h_step_22505
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not, hT, Set.mem_ofPred_eq, not_exists,
      not_le] at h_step_22505
    exact hω.2 ⟨h_step_22505.1, fun β' => ⟨(hω.1 β').2, h_step_22505.2 β'⟩⟩
  have keep : aux_sym_5393 = aux_sym_5393 ⊓ S.X.C.cell P.auxDef_3263 ⊔ aux_sym_5393 ⊓ S.X.C.cell P.auxDef_3263ᶜ :=
    S.X.aux_sym_4770 β a' {v | ∀ β', P.A ≤ v β' ∧ v β' < P.A + P.Δ} (measurable_lem_134 fun β' =>
      (measurableSet_le measurable_const (measurable_pi_apply β')).inter
        (measurableSet_lt (measurable_pi_apply β') measurable_const))
  set Q := S.X.C.cell E ⊓ (aux_sym_5393 ⊓ S.X.M P ⊔ S.X.AuxNs187 P)
  have h_step_10494 : Q ≤ S.X.M P := inf_le_left.trans h_step_45233
  have h_step_34362 : aux_sym_6360 Q ≤ aux_sym_6360 (S.X.C.cell E ⊓ aux_sym_5393) + aux_sym_6360 (S.X.C.cell T) :=
    aux_le_lem_9392 (S.X.C.of_measurable_lem_54 aux_sym_6617) keep
      (S.X.C.aux_le_lem_9417 aux_sym_6829 aux_sym_6617 (LE.le.eventuallySubset fun ω hω => hω.1.1))
      (by rw [sup_assoc]; exact sup_le_sup inf_le_left h_step_50761)
  have aux_sym_8858 : aux_sym_6360 (S.X.C.cell T) = (aux_sym_8265 (aux_sym_10603 dep) (σ ^ 2)).real T := by
    rw [← aux_sym_3844.aux_eq_lem_4150, S.X.C.measurable_fld_7 T aux_sym_4469, S.X.law]
  have h_step_25626 : S.X.C.cell E ⊓ aux_sym_5393 ≤ Q ⊓ Ξ :=
    le_inf (le_inf inf_le_left (le_sup_of_le_left (le_inf inf_le_right (inf_le_left.trans h_step_45233))))
      ((inf_le_inf_right _
        (S.X.C.aux_le_lem_9417 aux_sym_6829 aux_sym_7331 (LE.le.eventuallySubset Set.inter_subset_right))).trans
          (S.X.inf_le β a₀ a'))
  have aux_sym_7741 : aux_sym_6360 W - aux_sym_6360 (W ⊓ aux_sym_1614) ≤ (aux_sym_8265 (aux_sym_10603 dep) (σ ^ 2)).real T + 1 / (4 * σ) := by
    have h_step_25255 : W ≤ S.Z.L.lift Q := by
      have h₁ := le_inf h_step_25124 hWY
      rwa [← S.Z.L.fld_2696 aux_sym_5393, ← S.Z.L.lift_inf _ _ le_sup_right] at h₁
    have m₁ := aux_eq_lem_14465 W aux_sym_1614
    have m₂ := aux_eq_lem_14465 (S.Z.L.lift Q) aux_sym_1614
    have m₃ := aux_le_lem_1915 (sup_le_sup_right h_step_25255 aux_sym_1614)
    have m₄ := aux_le_lem_1915 (le_inf (S.Z.L.mono inf_le_left) (S.Z.L.mono inf_le_right) :
      S.Z.L.lift (Q ⊓ Ξ) ≤ S.Z.L.lift Q ⊓ aux_sym_1614)
    have h_step_46514 := (len p (aux_sym_384 dep) (aux_sym_10603 dep) S.Ω S.Z.N (σ ^ 2) (1 / (4 * σ)) 3 S.X.toAuxStruct92 P S.Z.G
      (auxDef_8919 p) S.Z.L Q (Q ⊓ Ξ) h_step_10494).2 inf_le_left
    have h_step_18031 := aux_le_lem_1915 h_step_25626
    linarith
  have h_step_15388 : aux_sym_6360 (aux_sym_1614 ⊓ S.Z.G.aux_sym_60 H) ≤
      Real.exp (-(a - 1) ^ 2 / 4) * (aux_sym_8265 (aux_sym_10603 dep) (σ ^ 2)).real h_step_15585 + 1 / (4 * σ) := by
    have h_step_45991 : S.Z.G.aux_sym_60 H ≤ S.Z.L.lift (S.X.C.cell h_step_15585) := by
      refine S.Z.G.aux_lem_490 fun t ht => (S.Z.L.le_lift t).trans (S.Z.L.mono (S.X.C.aux_le_lem_9417
        (h_step_35011 _) h_step_22300 (LE.le.eventuallySubset fun ω hω => ⟨hω.1, fun β' => ?_⟩)))
      have h₁ := abs_le.1 (hω.2 β')
      have h₂ := ht β'
      exact ⟨by linarith [h₂.1], by linarith [h₂.2]⟩
    have h_step_33877 : S.X.AuxNs187 P ≤ S.X.C.cell h_step_15585ᶜ :=
      S.X.C.aux_le_lem_9417 (aux_sym_6655.diff aux_sym_9425) h_step_22300.compl (LE.le.eventuallySubset fun ω hω h_step_22505 => hω.2 h_step_22505.1)
    set S₂ := S.X.C.cell h_step_15585 ⊓ (Ξ ⊓ S.X.M P ⊔ S.X.AuxNs187 P) with hS₂
    have h₁ : aux_sym_1614 ⊓ S.Z.G.aux_sym_60 H ≤ S.Z.L.lift S₂ := by
      rw [hS₂, S.Z.L.lift_inf _ _ le_sup_right, S.Z.L.fld_2696]
      exact le_inf (inf_le_right.trans h_step_45991) inf_le_left
    have h₂ := (Set.mem_Icc.1 (S.Z.L.length S₂)).2
    have h₃ : aux_sym_6360 S₂ ≤ aux_sym_6360 (S.X.C.cell h_step_15585 ⊓ Ξ) + aux_sym_6360 (⊥ : S.Ω.Sub Unit) :=
      aux_le_lem_9392 (S.X.C.of_measurable_lem_54 h_step_22300) (S.X.aux_sym_10934 β _ h_step_15585 h_step_22300) le_rfl
        (sup_le (inf_le_left.trans (le_sup_left.trans le_sup_left))
          (h_step_33877.trans (le_sup_right.trans le_sup_left)))
    rw [aux_eq_zero_lem_1398, add_zero] at h₃
    have h₄ := S.X.tail β h_step_15585 (a₀ + a') ((a - 1) * σ) h_step_22300 (mul_nonneg (by linarith) hσ.le)
      fun ω hω => by
      obtain ⟨h_step_4125, hy⟩ := hω
      have h_step_52303 := hy β
      simp only [hβ, ↓reduceIte, sub_zero, aux_sym_5591.y, Set.mem_Icc] at h_step_52303
      have aux_sym_6589 := (h_step_4125.1 β).2
      simp only [aux_sym_4028] at aux_sym_6589
      have aux_sym_5952 : (aux_sym_10603 dep β : ℝ) = β.1.2 := rfl
      rw [aux_sym_5952]
      have h_step_35628 : (0 : ℝ) ≤ β.1.2 := Nat.cast_nonneg _
      have hJ1 : (0 : ℝ) < β.1.2 + 1 := by linarith
      suffices (β.1.2 * (ω β).1 + (ω β).2) / (β.1.2 + 1) ≤ a₀ + a' - (a - 1) * σ - (ω β).1 by
        linarith
      rw [div_le_iff₀ hJ1]
      have hQ : 0 ≤ 2 * P.Δ + h + 15 + (a - 1) * σ := by
        linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ a - 1) hσ.le]
      have p₁ : 0 ≤ (n - (β.1.2 + 1)) * (2 * P.Δ + h + 15 + (a - 1) * σ) :=
        mul_nonneg (by linarith) hQ
      have p₂ : 0 ≤ (n - 1) * (σ - 2 * P.Δ - h - 15) := mul_nonneg (by linarith) (by linarith)
      have p₃ : 0 ≤ (2 * β.1.2 + 1) * (n * a * σ - (ω β).1) :=
        mul_nonneg (by linarith) (by linarith)
      have lin : (ω β).2 ≤ σ - 2 * P.Δ - h - 15 := by linarith
      rw [ha₀, ha', hA]
      linear_combination p₁ + p₂ + p₃ + lin
    rw [S.X.law] at h₄
    have aux_sym_4200 : -((a - 1) * σ) ^ 2 / (4 * σ ^ 2) = -(a - 1) ^ 2 / 4 := by
      have := hσ.ne'
      field_simp
    rw [aux_sym_4200] at h₄
    have h₅ := aux_le_lem_1915 h₁
    have h₆ := aux_le_lem_9167 (S₂ ⊓ S.X.AuxNs187 P)
    have h₇ := aux_le_lem_1915 (inf_le_left : S₂ ⊓ S.X.M P ≤ S₂)
    have h₈ := aux_le_lem_1915 (inf_comm (S.X.C.cell h_step_15585) Ξ ▸ le_rfl : S.X.C.cell h_step_15585 ⊓ Ξ ≤ S.X.C.cell h_step_15585 ⊓ Ξ)
    linarith
  have hη : 1 / (4 * σ) + 1 / (4 * σ) = 1 / (2 * σ) := by
    have := hσ.ne'
    field_simp
    ring
  have e₁ := aux_eq_lem_3533 (S.Z.G.aux_sym_297 H) W
  have e₂ := aux_eq_lem_3533 (S.Z.G.aux_sym_297 H) (W ⊓ aux_sym_1614)
  have e₃ := aux_le_lem_1915 (inf_le_inf_right (Sub.linearMapComapDef_2 (S.Z.G.aux_sym_297 H) ⊥) (inf_le_left : W ⊓ aux_sym_1614 ≤ W))
  have e₄ : (W ⊓ aux_sym_1614).linearMapDef_4 (S.Z.G.aux_sym_297 H) ≤ aux_sym_1614 ⊓ S.Z.G.aux_sym_60 H :=
    le_inf ((Sub.aux_le_lem_3456 _ inf_le_right).trans
      (aux_le_lem_9109 (S.Z.L.aux_sym_6678 _ (S.X.aux_sym_10934 β _)) H)) (Sub.aux_le_lem_3456 _ le_top)
  have e₅ := aux_le_lem_1915 e₄
  have e₆ := aux_le_lem_9167 (W ⊓ aux_sym_1614 ⊓ Sub.linearMapComapDef_2 (S.Z.G.aux_sym_297 H) ⊥)
  rw [step₁]
  linarith

end aux_sym_5167.AuxNs6095
