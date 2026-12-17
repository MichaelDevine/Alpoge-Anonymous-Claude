import Proofs.Metric.ZmodCoprimeDistEq
import Proofs.Finset.NnrealFinsetCardLe16
import Proofs.Finset.ExpNnrealFinsetEq2
import Proofs.Metric.DistExpNnreal
import Proofs.General.LogEnnrealNnreal2

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4781.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167
open aux_sym_5167.G (aux_sym_788 AuxStruct196)
open aux_sym_4249.AuxNs4096 (aux_sym_7815)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_decl_877)

private theorem aux_le_lem_7228 {L : Type*} [Lattice L] [AuxStruct315 L] (a a' b b' : L) :
    AuxStruct315.aux_decl_247 (a ⊔ a') (b ⊔ b') ≤ AuxStruct315.aux_decl_247 a b + AuxStruct315.aux_decl_247 a' b' := by
  have right := AuxStruct315.aux_le_lem_9554 a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [AuxStruct315.aux_le_lem_7107 (a ⊔ a') (b ⊔ a') (b ⊔ b'), AuxStruct315.aux_le_lem_9554 a b a']

private theorem aux_le_lem_6183 {L : Type*} [Lattice L] [AuxStruct315 L] (a a' b b' : L) :
    AuxStruct315.aux_decl_247 (a ⊓ a') (b ⊓ b') ≤ AuxStruct315.aux_decl_247 a b + AuxStruct315.aux_decl_247 a' b' := by
  have right := AuxStruct315.aux_le_lem_9678 a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [AuxStruct315.aux_le_lem_7107 (a ⊓ a') (b ⊓ a') (b ⊓ b'), AuxStruct315.aux_le_lem_9678 a b a']

private theorem aux_le_lem_5470 {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {K : AuxNs3387 d n}
    (h : K.AuxNs6394) {c c' : ℕ} (hc : c + c' ≤ K.Q ^ 9) :
    2 * (((c : ℝ) + c') * K.D₀) / (1 / (K.Q : ℝ) ^ 60) ≤ K.μ := by
  have hc' : (c : ℝ) + c' ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hc
  have h_step_8693 := h.aux_le_lem_5181 (i := 9) (j := 20) (by norm_num)
  have hQ := h.aux_lt_lem_170 60
  have hη : K.level.η * K.μ ≤ K.μ / (K.Q : ℝ) ^ 60 := by
    rw [div_eq_mul_one_div, mul_comm K.μ]
    exact mul_le_mul_of_nonneg_right h.trace.2 h.aux_le_lem_9047
  have hμ : (K.Q : ℝ) ^ 20 * K.D₀ * (K.Q : ℝ) ^ 60 ≤ K.μ :=
    (le_div_iff₀ hQ).1 (h.aux_sym_5341.2.2.trans hη)
  have h2 : 2 * (((c : ℝ) + c') * K.D₀) ≤ (K.Q : ℝ) ^ 20 * K.D₀ := by
    nlinarith [h.aux_lt_lem_780, h.aux_lt_lem_170 9]
  rw [div_div_eq_mul_div, div_one]
  exact (mul_le_mul_of_nonneg_right h2 hQ.le).trans hμ

namespace AuxNs97
variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : AuxNs3387 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : AuxNs97 K dep τ}

theorem AuxNs1308.mono (h : K.AuxNs6394) (hs : NnrealCardStruct K dep τ) {T : A.M.Sub Unit}
    {U : zmodDef_171 A n (AuxStruct196 dep)} {ϱ h_step_25787 : ℝ} {c c' : ℕ} (hT : a.AuxNs1308 T U ϱ c)
    (h_step_2350 : ϱ ≤ h_step_25787) (hc : c ≤ c') : a.AuxNs1308 T U h_step_25787 c' := by
  obtain ⟨-, -, -, -, -, -, -, hmono, -⟩ := aux_lem_15950
  obtain ⟨h_step_51267, aux_sym_3391, aux_sym_4469⟩ := hT
  have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
  exact ⟨h_step_51267, aux_sym_3391.trans (mul_le_mul_of_nonneg_right hc' h.aux_lt_lem_780.le),
    hmono K.level _ _ _ _ aux_sym_4469 (mul_le_mul_of_nonneg_right hc' h.aux_le_lem_9047)
      fun P _ hP => ⟨hP.1, fun E hE => (hP.2 E hE).trans h_step_2350⟩⟩

private theorem AuxNs1308.aux_lem_213 (h : K.AuxNs6394) {T T' : A.M.Sub Unit}
    {U U' : zmodDef_171 A n (AuxStruct196 dep)} {ϱ h_step_25787 : ℝ} {c c' : ℕ} (hT : a.AuxNs1308 T U ϱ c)
    (hT' : a.AuxNs1308 T' U' h_step_25787 c') (hc : c + c' ≤ K.Q ^ 9) :
    a.AuxNs1308 (T ⊔ T') (fun P E => U P E ⊔ U' P E) (ϱ + h_step_25787 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1) ∧
      a.AuxNs1308 (T ⊓ T') (fun P E => U P E ⊓ U' P E) (ϱ + h_step_25787 + 1 / (K.Q : ℝ) ^ 60)
        (c + c' + 1) := by
  obtain ⟨-, -, -, -, -, -, -, hmono, hand, -, -, -, hsum, -⟩ := aux_lem_15950
  obtain ⟨-, -, hI, -, -, -, -, hR, -⟩ := AuxNs4896.aux_lem_22433
  obtain ⟨h_step_51267, aux_sym_3391, aux_sym_4469⟩ := hT
  obtain ⟨h_step_21062, h_step_47367, h_step_5355⟩ := hT'
  obtain ⟨-, hi, h_step_5877, h_step_16171⟩ := hI A d T T' h_step_51267 h_step_21062
  have hD := h.aux_lt_lem_780
  have h_step_45035 : ∀ s : Finset Nat.Primes,
      ∑ P ∈ s, A.auxDef_9267 P T T' * Real.log (P : ℕ) ≤ ((c : ℝ) + c') * K.D₀ := by
    intro s
    have le : ∑ P ∈ s, Real.log (P : ℕ) * A.auxDef_9267 P T T' ≤
        ∑' P : Nat.Primes, Real.log (P : ℕ) * A.auxDef_9267 P T T' :=
      (aux_sym_4249.AuxNs6456.log_lem_21 d h_step_51267 h_step_21062).sum_le_tsum s
        fun P _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    unfold AuxNs4896.logSumDef_32 at hi
    simp only [mul_comm (A.auxDef_9267 _ T T')]
    linarith
  have aux_sym_6263 := hsum K.level (fun P => A.auxDef_9267 P T T') _ (1 / (K.Q : ℝ) ^ 60)
    (fun _ => ENNReal.toReal_nonneg) (by have := h.aux_lt_lem_170 60; positivity) h_step_45035
  have h_step_113 := hand K.level _ _ _ _ (hand K.level _ _ _ _ aux_sym_4469 h_step_5355) aux_sym_6263
  have h_step_40890 : (c : ℝ) * K.μ + c' * K.μ + 2 * (((c : ℝ) + c') * K.D₀) / (1 / (K.Q : ℝ) ^ 60) ≤
      ((c + c' + 1 : ℕ) : ℝ) * K.μ := by
    push_cast; linarith [aux_le_lem_5470 h hc]
  refine ⟨⟨aux_sym_279.aux_lem_28282 h_step_51267 h_step_21062, ?_, hmono K.level _ _ _ _ h_step_113 h_step_40890
      fun P _ hP => ⟨hP.1.1.1, fun E hE => ?_⟩⟩,
    ⟨aux_sym_279.aux_lem_2807 h_step_51267 h_step_21062, ?_, hmono K.level _ _ _ _ h_step_113 h_step_40890
      fun P _ hP => ⟨hP.1.1.1, fun E hE => ?_⟩⟩⟩
  · push_cast; linarith
  · linarith [(hR A d P T T' h_step_51267 h_step_21062).1, aux_le_lem_7228 (A.red P T) (A.red P T') (U P E) (U' P E),
      AuxStruct315.aux_le_lem_7107 (A.red P (T ⊔ T')) (A.red P T ⊔ A.red P T') (U P E ⊔ U' P E),
      hP.1.1.2 E hE, hP.1.2.2 E hE, hP.2]
  · push_cast; linarith
  · linarith [(hR A d P T T' h_step_51267 h_step_21062).2, aux_le_lem_6183 (A.red P T) (A.red P T') (U P E) (U' P E),
      AuxStruct315.aux_le_lem_7107 (A.red P (T ⊓ T')) (A.red P T ⊓ A.red P T') (U P E ⊓ U' P E),
      hP.1.1.2 E hE, hP.1.2.2 E hE, hP.2]

theorem AuxNs1308.aux_decl_213 (h : K.AuxNs6394) (hs : NnrealCardStruct K dep τ) {T T' : A.M.Sub Unit}
    {U U' : zmodDef_171 A n (AuxStruct196 dep)} {ϱ h_step_25787 : ℝ} {c c' : ℕ} (hT : a.AuxNs1308 T U ϱ c)
    (hT' : a.AuxNs1308 T' U' h_step_25787 c') (hc : c + c' ≤ K.Q ^ 9) :
    a.AuxNs1308 (T ⊔ T') (fun P E => U P E ⊔ U' P E) (ϱ + h_step_25787 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1) :=
  (hT.aux_lem_213 h hT' hc).1

theorem AuxNs1308.aux_decl_208 (h : K.AuxNs6394) (hs : NnrealCardStruct K dep τ) {T T' : A.M.Sub Unit}
    {U U' : zmodDef_171 A n (AuxStruct196 dep)} {ϱ h_step_25787 : ℝ} {c c' : ℕ} (hT : a.AuxNs1308 T U ϱ c)
    (hT' : a.AuxNs1308 T' U' h_step_25787 c') (hc : c + c' ≤ K.Q ^ 9) :
    a.AuxNs1308 (T ⊓ T') (fun P E => U P E ⊓ U' P E) (ϱ + h_step_25787 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1) :=
  (hT.aux_lem_213 h hT' hc).2

private theorem AuxNs1308.eval_lem_18 (h : K.AuxNs6394) (hs : NnrealCardStruct K dep τ) {α : Type}
    (f : α → A.M.Sub Unit) (U : α → zmodDef_171 A n (AuxStruct196 dep)) (ϱ : ℝ) (c : ℕ) (x : aux_sym_7815 α)
    (hx : x.AuxNs366 fun i => a.AuxNs1308 (f i) (U i) ϱ c) (hw : aux_decl_877 x * (c + 1) ≤ K.Q ^ 9) :
    a.AuxNs1308 (x.eval f) (fun P E => x.eval fun i => U i P E)
      (aux_decl_877 x * ϱ + ((aux_decl_877 x : ℝ) - 1) * (1 / (K.Q : ℝ) ^ 60)) (aux_decl_877 x * (c + 1) - 1) := by
  induction x with
  | atom i => exact AuxNs1308.mono h hs hx (by simp [aux_decl_877]) (by simp [aux_decl_877])
  | sup x y ihx ihy | inf x y ihx ihy =>
    have hwx := Nat.mul_le_mul_right (c + 1) (AuxNs4096.AuxNs5507.aux_le_lem_5951 x)
    have hwy := Nat.mul_le_mul_right (c + 1) (AuxNs4096.AuxNs5507.aux_le_lem_5951 y)
    change (aux_decl_877 x + aux_decl_877 y) * (c + 1) ≤ _ at hw
    rw [add_mul] at hw
    have hXY := (ihx hx.1 (by omega)).aux_lem_213 h (ihy hx.2 (by omega)) (by omega)
    first
    | refine hXY.1.mono h hs (le_of_eq ?_) (le_of_eq ?_)
    | refine hXY.2.mono h hs (le_of_eq ?_) (le_of_eq ?_)
    · simp only [aux_decl_877]; push_cast; ring
    · simp only [aux_decl_877]; rw [add_mul]; omega

theorem AuxNs1308.eval (h : K.AuxNs6394) (hs : NnrealCardStruct K dep τ) {α : Type}
    (f : α → A.M.Sub Unit) (U : α → zmodDef_171 A n (AuxStruct196 dep)) (ϱ : ℝ) (c : ℕ) (x : aux_sym_7815 α)
    (hx : x.AuxNs366 fun i => a.AuxNs1308 (f i) (U i) ϱ c) (hw : aux_decl_877 x * (c + 1) ≤ K.Q ^ 9) :
    a.AuxNs1308 (x.eval f) (fun P E => x.eval fun i => U i P E)
      (aux_decl_877 x * (ϱ + 1 / (K.Q : ℝ) ^ 60)) (aux_decl_877 x * (c + 1)) := by
  refine (AuxNs1308.eval_lem_18 h hs f U ϱ c x hx hw).mono h hs ?_ (Nat.sub_le _ _)
  have : (1 : ℝ) ≤ aux_decl_877 x := by exact_mod_cast AuxNs4096.AuxNs5507.aux_le_lem_5951 x
  have : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 60 := by positivity
  nlinarith

theorem AuxNs1308.aux_le_lem_6806 (h : K.AuxNs6394) (hs : NnrealCardStruct K dep τ)
    {T T' : A.M.Sub Unit} {U : zmodDef_171 A n (AuxStruct196 dep)} {ϱ h_step_25787 : ℝ} {c c' : ℕ}
    (hT : a.AuxNs1308 T U ϱ c) (hT' : a.AuxNs1308 T' U h_step_25787 c') (hc : c + c' ≤ K.Q ^ 9) :
    AuxStruct315.aux_decl_247 T T' ≤ 2 * (ϱ + h_step_25787 + 1 / (K.Q : ℝ) ^ 60) := by
  obtain ⟨⟨-, -, B₁, hB₁, h₁⟩, ⟨-, -, B₂, hB₂, h₂⟩⟩ := hT.aux_lem_213 h hT' hc
  obtain ⟨B₃, h_step_1611, h₃⟩ := (AuxNs3387.of_card_lem_104 (Z' := a.frame) h 1 a.aux_sym_662 (fun α => (a.size α).2)
    (card_le_lem_233 h hs).2.2).2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hmono, -⟩ :=
    aux_lem_26229
  have h2 : ((c + c' + 1 : ℕ) : ℝ) * 2 ≤ (K.Q : ℝ) ^ 60 := by
    have := h.aux_le_lem_8804 (i := 9) (j := 60) (by norm_num)
    have := h.aux_le_lem_542 9
    exact_mod_cast (by omega : (c + c' + 1) * 2 ≤ K.Q ^ 60)
  obtain ⟨P, h_step_42658, h_step_55255⟩ : ∃ P ∈ K.level.aux_sym_5528, P ∉ B₁ ∪ B₂ ∪ B₃ := by
    by_contra! aux_sym_8036
    have hcard : (K.level.aux_sym_5528.card : ℝ) ≤ B₁.card + B₂.card + B₃.card := by
      have := (Finset.card_le_card fun P hP => aux_sym_8036 P hP).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      exact_mod_cast this
    linarith [h.aux_sym_7415, mul_le_mul_of_nonneg_right h2 h.aux_le_lem_9047]
  obtain ⟨E, hE⟩ := h₃ P h_step_42658 fun hB => h_step_55255 (by simp [hB])
  have h_step_42058 := hmono ((P : ℕ) ^ n) a.frame E (10 * K.π) (90 * K.π) hE (by linarith [h.aux_sym_10912.1])
  have hd₁ := (h₁ P h_step_42658 fun hB => h_step_55255 (by simp [hB])).2 E h_step_42058
  have hd₂ := (h₂ P h_step_42658 fun hB => h_step_55255 (by simp [hB])).2 E h_step_42058
  simp only [sup_idem, inf_idem] at hd₁ hd₂
  have v₁ := AuxStruct315.aux_le_lem_3476 (A.red P (T ⊔ T')) (U P E)
  have v₂ := AuxStruct315.aux_le_lem_3476 (A.red P (T ⊓ T')) (U P E)
  rw [show AuxStruct315.val (A.red P (T ⊔ T')) = AuxStruct315.val (T ⊔ T') from A.aux_sym_9838 P _, abs_le] at v₁
  rw [show AuxStruct315.val (A.red P (T ⊓ T')) = AuxStruct315.val (T ⊓ T') from A.aux_sym_9838 P _, abs_le] at v₂
  change AuxStruct315.val (T ⊔ T') - AuxStruct315.val (T ⊓ T') ≤ _
  linarith [v₁.1, v₁.2, v₂.1, v₂.2]

private theorem AuxNs117.nnreal_lem_33 (h : K.AuxNs6394) (V : a.AuxNs117) {g : aux_sym_4202} {z : ι → ℤ}
    {s t : aux_sym_788 dep → ℝ≥0} (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hoff : auxDef_8549 (auxDef_14037 g a.frame) (G.aux_sym_53 dep z a.frame) K.π) :
    K.AuxNs6121 (G.aux_sym_53 dep z a.frame) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.rep s t)
      ((1 : ℕ) * K.auxDef_10380 52) 90 1 := by
  have := (((V.rep_spec s t hst).2.1.smul h g a.aux_sym_662.1).aux_lem_20695 (i := 99) h hoff).mono h
    (h.aux_le_lem_2386 (by norm_num : 52 ≤ 60)) (by norm_num : 90 ≤ 99) le_rfl
  simpa using this

private theorem AuxNs117.of_nnreal_lem_201 (h : K.AuxNs6394) (hs : NnrealCardStruct K dep τ)
    (V : a.AuxNs117) {g : aux_sym_4202} {z : ι → ℤ} {s t : aux_sym_788 dep → ℝ≥0} (l : ℤ) (hw : nnrealDef_17 s t)
    (hy : K.AuxNs6121 (G.aux_sym_53 dep z a.frame) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.rep s t)
      ((1 : ℕ) * K.auxDef_10380 52) 90 1) :
    a.AuxNs1308 (AuxNs4466.auxDef_12378 A g ((V.rep s t).step l)) (a.nnrealDef_164 z s t l) (1 / (K.Q : ℝ)
        ^ 32) 3 :=
  (a.of_nnreal_lem_402 h hs 1 1 z s t (g • V.rep s t) l l 0 one_pos hw hy (by simp)).mono h hs
    (by simp) le_rfl

theorem AuxNs117.le_of_nnreal_lem_81 (h : K.AuxNs6394) (hs : NnrealCardStruct K dep τ) (V : a.AuxNs117)
    (g : aux_sym_4202) (z : ι → ℤ) (s t : aux_sym_788 dep → ℝ≥0) (l : ℤ) (hw : nnrealDef_17 s t)
    (hoff : auxDef_8549 (auxDef_14037 g a.frame) (G.aux_sym_53 dep z a.frame) K.π) :
    a.AuxNs1308 (AuxNs4466.auxDef_12378 A g ((V.rep s t).step l)) (a.nnrealDef_164 z s t l) (1 / (K.Q : ℝ)
        ^ 32) 3 ∧
      (s ≤ t → a.AuxNs1308 (AuxNs4466.auxDef_12378 A g ((V.rep s t).step l)) (a.nnrealDef_164 0 s t l)
        (1 / (K.Q : ℝ) ^ 32) 3) := by
  have hy := V.nnreal_lem_33 h hw.1 hoff
  refine ⟨V.of_nnreal_lem_201 h hs l hw hy, fun hle => V.of_nnreal_lem_201 h hs l hw ?_⟩
  exact (AuxNs3387.iff_of_nnreal_lem_3 _ 0 s t _ _ _ _ _ fun β => Or.inr rfl).2
    ((AuxNs3387.iff_of_nnreal_lem_3 _ z s t _ _ _ _ _ fun β => Or.inl (hle β)).1 hy)

theorem AuxNs117.aux_lem_13113 (h : K.AuxNs6394) (hs : NnrealCardStruct K dep τ) (V : a.AuxNs117)
    (x : G.AuxNs470 dep (ι → ℤ)) (hx : a.auxDef_10619 x) :
    a.AuxNs1308 (V.auxDef_2123 x) (V.auxDef_9433 x) (1 / (K.Q : ℝ) ^ 32) 3 ∧
      a.AuxNs1308 (V.auxDef_2123 x) (a.nnrealDef_164 x.y x.s x.t (x.β * K.auxDef_5095)) (5 / (K.Q : ℝ) ^ 4)
        3 := by
  have hoff := a.aux_sym_3615 x.y hx.1
  refine ⟨(V.le_of_nnreal_lem_81 h hs _ x.y x.s x.t _ hx.2 hoff).1, ?_⟩
  have h_step_3053 := V.fld_888 x.s x.t x.β
  have hl : |((V.level x.s x.t x.β : ℤ) : ℝ) / ((1 : ℕ) : ℝ) - x.β * K.auxDef_5095| ≤
      2 * K.auxDef_10380 4 := by
    rw [Nat.cast_one, div_one, abs_le]
    constructor <;> linarith [h_step_3053.1, h_step_3053.2]
  have hT := a.of_nnreal_lem_402 h hs 1 1 x.y x.s x.t _ _ _ _ one_pos hx.2
    (V.nnreal_lem_33 h hx.2.1 hoff) hl
  refine hT.mono h hs ?_ le_rfl
  have e : 2 * (2 * K.auxDef_10380 4) / K.auxDef_482 = 4 / (K.Q : ℝ) ^ 4 := by
    rw [AuxNs3387.aux_eq_lem_1283]
    field_simp [h.aux_lt_lem_508.ne', (h.aux_lt_lem_170 4).ne']
    ring
  have h32 : 1 / (K.Q : ℝ) ^ 32 ≤ 1 / (K.Q : ℝ) ^ 4 :=
    one_div_le_one_div_of_le (h.aux_lt_lem_170 4) (h.aux_le_lem_3917 (by norm_num))
  rw [e]
  linarith [show 1 / (K.Q : ℝ) ^ 4 + 4 / (K.Q : ℝ) ^ 4 = 5 / (K.Q : ℝ) ^ 4 by ring]

end AuxNs97

end aux_sym_4781.AuxStruct286
