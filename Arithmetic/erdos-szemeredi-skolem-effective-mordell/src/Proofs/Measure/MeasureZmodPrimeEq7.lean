module
public import Proofs.Metric.ZmodPrimeDist4
public import Proofs.ZMod.ZmodPrimeNnreal4
public import Proofs.Topology.PrimeTendstoNhdsEq3

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs2241
open aux_sym_10020 aux_sym_1256
variable {p : ℕ} [Fact p.Prime]

section h_step_22411
variable {γ γ' : ℝ → ℝ≥0} {η l : ℝ}

theorem eq_of_nnreal_lem_179 (γ γ' : ℝ → ℝ≥0) : integralPrimeNnrealDef p γ γ' = integralPrimeNnrealDef p γ' γ := by simp only [integralPrimeNnrealDef, mul_comm]
theorem eq_zero_of_nnreal_lem_2 (γ : ℝ → ℝ≥0) : integralPrimeNnrealDef p γ 0 = 0 := by simp [integralPrimeNnrealDef]
theorem sum_eq_of_nnreal_finset_lem {ι : Type} {s : Finset ι} {f : ι → ℝ → ℝ≥0} (hγ : aux_sym_8188 p γ) (hf : ∀ i ∈ s, aux_sym_8188 p (f i)) :
    integralPrimeNnrealDef p γ (∑ i ∈ s, f i) = ∑ i ∈ s, integralPrimeNnrealDef p γ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eq_zero_of_nnreal_lem_2]
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, aux_sym_8188 p (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, eq_of_nnreal_lem_165 (hf a (Finset.mem_insert_self a s)).1 (aux_sym_8188.aux_sym_39 hs).1 hγ.1,
      ih hs]

abbrev aux_sym_2084 (η l : ℝ) : ℝ → ℝ≥0 := (lo η l).toNNReal • aux_sym_6937 η l

omit [Fact p.Prime] in
theorem aux_le_lem_260 (h : aux_sym_1256.aux_sym_5591 p η l) : l / 2 ≤ lo η l := by
  rw [lo]
  nlinarith [h.aux_sym_2271, h.aux_sym_1247]
theorem aux_eq_lem_11042 (h : aux_sym_1256.aux_sym_5591 p η l) : integralPrimeNnrealDef p (aux_sym_2084 η l) (aux_sym_2084 η l) = lo η l ^ 2 * aux_sym_197 η := by
  have aux_sym_3434 : 0 ≤ lo η l := by linarith [aux_le_lem_260 h, h.aux_sym_1247]
  rw [← h.integral_eq_lem_21.1, ← MeasureTheory.integral_const_mul, integralPrimeNnrealDef]
  refine congrArg _ (funext fun μ => ?_)
  by_cases hμ : μ ∈ aux_sym_3054 η l <;> simp [aux_sym_6937, hμ, aux_sym_3434, pow_two]
theorem aux_eq_zero_lem_1867 {l' : ℝ} (h : aux_sym_231 η l ≤ lo η l') : integralPrimeNnrealDef p (aux_sym_2084 η l) (aux_sym_2084 η l') = 0 := by
  refine MeasureTheory.integral_eq_zero_of_ae (.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ aux_sym_3054 η l
  · simp [aux_sym_6937, show μ ∉ aux_sym_3054 η l' from fun h' => (h'.1.trans hμ.2).not_ge h]
  · simp [aux_sym_6937, hμ]
theorem sum_of_finset_lem_7 {Λ : Finset ℝ} (h : AuxNs4970.AuxNs5211 p η Λ) (hI : ∀ l ∈ Λ, aux_sym_3054 η l ⊆ aux_decl_165 p) :
    integralPrimeNnrealDef p (∑ l ∈ Λ, aux_sym_2084 η l) (∑ l ∈ Λ, aux_sym_2084 η l) = ∑ l ∈ Λ, integralPrimeNnrealDef p (aux_sym_2084 η l) (aux_sym_2084 η l) := by
  have pf : ∀ l ∈ Λ, aux_sym_8188 p (aux_sym_2084 η l) := fun l hl => (aux_lem_17675 (hI l hl)).smul _
  rw [sum_eq_of_nnreal_finset_lem (aux_sym_8188.aux_sym_39 pf) pf]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [eq_of_nnreal_lem_179, sum_eq_of_nnreal_finset_lem (pf l hl) pf]
  refine Finset.sum_eq_single_of_mem l hl fun l' hl' ne => ?_
  rcases ne.lt_or_gt with lt | lt
  · rw [eq_of_nnreal_lem_179, aux_eq_zero_lem_1867 (h.aux_sym_9193 l' hl' l hl lt)]
  · exact aux_eq_zero_lem_1867 (h.aux_sym_9193 l hl l' hl' lt)
theorem aux_le_lem_7829 {U : Set ℝ} (h : aux_sym_3054 η l ⊆ U) : aux_sym_2084 η l ≤ aux_sym_9676 U := fun μ => by
  by_cases hμ : μ ∈ aux_sym_3054 η l
  · simpa [aux_sym_6937, aux_sym_9676, hμ, h hμ] using Real.toNNReal_le_toNNReal hμ.1.le
  · simp [aux_sym_6937, hμ]
theorem aux_le_lem_4976 (h : aux_sym_1256.aux_sym_5591 p η l) {t : ℝ} (ht : 0 < t) (aux_sym_799 : t ≤ 1) (hη : η ≤ t ^ 2) :
    √(2 * (η * l) ^ 2 * aux_sym_197 η) ≤ 4 * t * integralPrimeNnrealDef p (aux_sym_2084 η l) (aux_sym_2084 η l) ∧
      2 * (η * l) ^ 2 * aux_sym_197 η ≤ 8 * t * integralPrimeNnrealDef p (aux_sym_2084 η l) (aux_sym_2084 η l) := by
  have aux_sym_5940 := h.aux_sym_5940
  have aux_sym_3484 : 0 ≤ aux_sym_197 η := by linarith [h.aux_sym_5122.1]
  have aux_sym_8482 := aux_le_lem_260 h
  have one : 1 ≤ lo η l ^ 2 := one_le_pow₀ (by linarith [h.aux_sym_1247])
  have sq : l ^ 2 ≤ 4 * lo η l ^ 2 := by nlinarith [h.aux_sym_1247]
  rw [aux_eq_lem_11042 h]
  have low : η / 2 ≤ lo η l ^ 2 * aux_sym_197 η := h.aux_sym_5122.1.trans (le_mul_of_one_le_left aux_sym_3484 one)
  have err : 2 * (η * l) ^ 2 * aux_sym_197 η ≤ 8 * η ^ 2 * (lo η l ^ 2 * aux_sym_197 η) := by
    nlinarith [mul_le_mul_of_nonneg_left sq (mul_nonneg (sq_nonneg η) aux_sym_3484)]
  generalize lo η l ^ 2 * aux_sym_197 η = P at low err
  have P0 : 0 ≤ P := by linarith
  have h_step_46791 : η ≤ t := hη.trans (by nlinarith)
  refine ⟨Real.sqrt_le_iff.2 ⟨by positivity, err.trans ?_⟩, err.trans (mul_le_mul_of_nonneg_right ?_ P0)⟩
  · have : η ^ 2 ≤ t ^ 2 * (2 * P) := by rw [pow_two η]; exact mul_le_mul hη (by linarith) aux_sym_5940.le (sq_nonneg t)
    nlinarith [mul_le_mul_of_nonneg_right this P0]
  · nlinarith [h.aux_sym_2271]
end h_step_22411

variable {W : zmodPrimeDef_17 p} {D : AuxNs413 W} [W.IsDense] (S : aux_sym_10109 D) {γ γ' : ℝ → ℝ≥0} {n : ℕ}

theorem aux_lem_4759 {A B : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 (aux_sym_352 A B)) : ∃ ℒ : Set W.M.F, AuxNs938 ℒ ∧
    (∀ {γ j}, aux_sym_8188 p γ → j ≤ n → S.G γ n j A ∈ ℒ ∧ S.G γ n j B ∈ ℒ) ∧
    ∀ {γ γ' j j'}, aux_sym_8188 p γ → aux_sym_8188 p γ' → j ≤ n → j' ≤ n → aux_sym_6129 (S.G γ n j A) (S.G γ' n j' B) = 0 := by
  have two : AuxNs2909 fun ω α => ![A, B] α ω := by
    convert hE.comp (aux_lem_18682 (finTwoArrowEquiv _).symm) using 3 with ω α
    fin_cases α <;> rfl
  obtain ⟨ℒ, flat, mem, -, aux_sym_8686⟩ := S.eq_zero_of_zmod_lem_25 two
  have gen : ∀ {γ j} (E : aux_sym_1797 → ZMod (p ^ n)), aux_sym_8188 p γ → j ≤ n → Cone (S.aux_sym_1281 n E) (S.G γ n j E) :=
    fun E hγ hj => .gen (.inl ⟨_, _, hγ, hj, rfl⟩)
  exact ⟨ℒ, flat, fun hγ hj => ⟨mem 0 _ (gen A hγ hj), mem 1 _ (gen B hγ hj)⟩,
    fun hγ hγ' hj hj' => aux_sym_8686 0 1 _ _ Fin.zero_ne_one (gen A hγ hj) (gen B hγ' hj')⟩

theorem of_zmod_lem_235 (hγ : aux_sym_8188 p γ) (hγ' : aux_sym_8188 p γ') {j j' : ℕ} (hj : j ≤ n) (hj' : j' ≤ n) {A B : aux_sym_1797 → ZMod (p ^ n)}
    (hE : AuxNs2909 (aux_sym_352 A B)) : S.G (γ + γ') n j A ⊞₂ S.G (γ + γ') n j' B =
      (S.G γ n j A ⊞₂ S.G γ n j' B) ⊞₂ (S.G γ' n j A ⊞₂ S.G γ' n j' B) := by
  obtain ⟨ℒ, flat, mem, -⟩ := aux_lem_4759 S hE
  obtain ⟨hA, hB, -⟩ := aux_sym_3104.1 hE
  rw [S.aux_eq_lem_12250 hγ hγ' hj hA, S.aux_eq_lem_12250 hγ hγ' hj' hB,
    flat.aux_eq_lem_10110 (mem hγ hj).1 (mem hγ' hj).1 (mem hγ hj').2 (mem hγ' hj').2]

theorem le_of_zmod_lem_11 (hγ : aux_sym_8188 p γ) {j : ℕ} (hj : j ≤ n) {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E) {u : W.M.F}
    (hu : AuxNs3134 u) : 0 ≤ aux_sym_6129 u (S.G γ n j E) :=
  (aux_le_lem_4315 (S.aux_sym_10068 hγ hj) (S.aux_sym_5971 hγ hγ le_rfl le_rfl hj) hE hu).trans_eq (aux_sym_876 _ _)

variable {m : ℕ} {X Y : aux_sym_1797 → ZMod (p ^ (m + 1))}

abbrev aux_sym_5491 (γ : ℝ → ℝ≥0) (X Y : aux_sym_1797 → ZMod (p ^ (m + 1))) : OnePoint (aux_sym_7932 p) → W.M.F :=
  zmodDef_14 (S.G γ (m + 1) (m + 1)) (S.G γ (m + 1) m) X Y
abbrev aux_sym_3952 (γ : ℝ → ℝ≥0) (X Y : aux_sym_1797 → ZMod (p ^ (m + 1))) : OnePoint (aux_sym_7932 p) → W.M.F :=
  auxDef_9347 (S.G γ (m + 1) (m + 1)) (S.G γ (m + 1) m) X Y
abbrev aux_sym_7955 (γ : ℝ → ℝ≥0) (X Y : aux_sym_1797 → ZMod (p ^ (m + 1))) (s : ZMod p) : W.M.F :=
  zmodDef_269 (S.G γ (m + 1) (m + 1)) (S.G γ (m + 1) m) X Y s

variable (hE : AuxNs2909 (aux_sym_352 X Y))
include hE

omit [W.IsDense] in
theorem aux_lem_3356 : AuxNs2909 (aux_sym_352 (fun ω => X ω + Y ω) Y) := by simpa only [one_mul] using AuxNs4970.of_zmod_lem_22 hE 1

theorem aux_eq_lem_1610 (hγ : aux_sym_8188 p γ) (hγ' : aux_sym_8188 p γ') (v) : aux_sym_5491 S (γ + γ') X Y v = aux_sym_5491 S γ X Y v ⊞₂ aux_sym_5491 S γ' X Y v := by
  obtain ⟨hX, hY, -⟩ := aux_sym_3104.1 hE
  simp only [aux_sym_5491, zmodDef_14]
  rw [← aux_eq_lem_15731, of_zmod_lem_235 S hγ hγ' le_rfl m.le_succ (aux_lem_3356 hE), S.aux_eq_lem_12250 hγ hγ' le_rfl hX,
    S.aux_eq_lem_12250 hγ hγ' le_rfl hY]
theorem aux_eq_lem_11639 (hγ : aux_sym_8188 p γ) (hγ' : aux_sym_8188 p γ') (v) : aux_sym_3952 S (γ + γ') X Y v = aux_sym_3952 S γ X Y v ⊞₂ aux_sym_3952 S γ' X Y v := by
  obtain ⟨hS, hY, -⟩ := aux_sym_3104.1 (aux_lem_3356 hE)
  simp only [aux_sym_3952, auxDef_9347]
  rw [← aux_eq_lem_15731, of_zmod_lem_235 S hγ hγ' le_rfl m.le_succ hE, S.aux_eq_lem_12250 hγ hγ' le_rfl hS, S.aux_eq_lem_12250 hγ hγ' le_rfl hY]

omit [W.IsDense] in
theorem aux_lem_5286 {P : W.M.F → Prop} (box : ∀ x y, P x → P y → P (x ⊞₂ y))
    (h : ∀ j ≤ m + 1, ∀ E, AuxNs2909 E → auxDef_10189 E (aux_sym_352 X Y) → P (S.G γ (m + 1) j E)) (v) :
    P (aux_sym_5491 S γ X Y v) ∧ P (aux_sym_3952 S γ X Y v) := by
  obtain ⟨hX, hY, -⟩ := aux_sym_3104.1 hE
  have x := h _ le_rfl X hX fun _ _ e => congrArg Prod.fst e
  have y := fun j hj => h j hj Y hY fun _ _ e => congrArg Prod.snd e
  have s := h _ le_rfl _ (aux_sym_3104.1 (aux_lem_3356 hE)).1 fun _ _ e =>
    congrArg (fun a : ZMod (p ^ (m + 1)) × ZMod (p ^ (m + 1)) => a.1 + a.2) e
  exact ⟨aux_lem_14422 x (box _ _ s (y _ m.le_succ)) (y _ le_rfl) v, aux_lem_14422 (box _ _ x (y _ m.le_succ)) s (y _ le_rfl) v⟩

theorem aux_lem_6044 (hγ : aux_sym_8188 p γ) (v) : aux_sym_34 (aux_sym_352 X Y) (aux_sym_5491 S γ X Y v) ∧ aux_sym_34 (aux_sym_352 X Y) (aux_sym_3952 S γ X Y v) :=
  aux_lem_5286 S hE (fun x y hx hy => (aux_lem_5172 _).1.box x hx y hy)
    (fun _ hj _ h_step_42058 fn => ((S.aux_sym_10068 hγ hj).eqv.aux_sym_35 h_step_42058).mono fn) v
theorem aux_le_lem_6692 (hγ : aux_sym_8188 p γ) {u : W.M.F} (hu : AuxNs3134 u) (v) :
    0 ≤ aux_sym_6129 u (aux_sym_5491 S γ X Y v) ∧ 0 ≤ aux_sym_6129 u (aux_sym_3952 S γ X Y v) :=
  aux_lem_5286 S hE (P := fun x => 0 ≤ aux_sym_6129 u x) (fun x y hx hy => (add_nonneg hx hy).trans (aux_lem_27896 u x y))
    (fun _ hj _ h_step_42058 _ => le_of_zmod_lem_11 S hγ hj h_step_42058 hu) v

theorem aux_le_lem_7065 (hγ : aux_sym_8188 p γ) (hγ' : aux_sym_8188 p γ') (le : γ ≤ γ') :
    aux_sym_2804 (aux_sym_48 p (auxDef_8627 p) (aux_sym_5491 S γ X Y)) ^ 2 ≤ aux_sym_6129 (aux_sym_48 p (auxDef_8627 p) (aux_sym_5491 S γ X Y)) (aux_sym_48 p (auxDef_8627 p) (aux_sym_5491 S γ' X Y)) ∧
    aux_sym_2804 (aux_sym_48 p (auxDef_8627 p) (aux_sym_3952 S γ X Y)) ^ 2 ≤ aux_sym_6129 (aux_sym_48 p (auxDef_8627 p) (aux_sym_3952 S γ X Y)) (aux_sym_48 p (auxDef_8627 p) (aux_sym_3952 S γ' X Y)) := by
  have aux_sym_5108 : aux_sym_8188 p (γ' - γ) := hγ'.aux_sym_60 hγ.1.1
  have split : γ' = γ + (γ' - γ) := funext fun μ => (add_tsub_cancel_of_le (le μ)).symm
  constructor
  · refine le_of_finset_lem_60 p (r := aux_sym_5491 S (γ' - γ) X Y) (fun v _ => ?_) fun v _ s => ?_
    · rw [← aux_eq_lem_1610 S hE hγ aux_sym_5108, ← split]
    · exact ((aux_le_lem_6692 S hE aux_sym_5108 ((of_prime_finset_lem_2 (fun v _ => (aux_lem_6044 S hE hγ v).1) s).aux_lem_32935 hE.1) v).1).trans_eq
        (aux_sym_876 _ _)
  · refine le_of_finset_lem_60 p (r := aux_sym_3952 S (γ' - γ) X Y) (fun v _ => ?_) fun v _ s => ?_
    · rw [← aux_eq_lem_11639 S hE hγ aux_sym_5108, ← split]
    · exact ((aux_le_lem_6692 S hE aux_sym_5108 ((of_prime_finset_lem_2 (fun v _ => (aux_lem_6044 S hE hγ v).2) s).aux_lem_32935 hE.1) v).2).trans_eq
        (aux_sym_876 _ _)

theorem eq_of_zmod_lem_135 (hγ : aux_sym_8188 p γ) (hγ' : aux_sym_8188 p γ') (s : ZMod p) :
    aux_sym_6129 (aux_sym_7955 S γ X Y s) (aux_sym_7955 S γ' X Y s) = (8 * m + 5) * integralPrimeNnrealDef p γ γ' := by
  have h_step_42058 := AuxNs4970.of_zmod_lem_22 hE (s.val : ZMod (p ^ (m + 1)))
  have frame : ∀ {γ}, aux_sym_8188 p γ → S.G γ (m + 1) (m + 1) X ⊞₂ S.G γ (m + 1) (m + 1) Y =
      S.G γ (m + 1) (m + 1) (fun ω => X ω + (s.val : ZMod (p ^ (m + 1))) * Y ω) ⊞₂ S.G γ (m + 1) (m + 1) Y :=
    fun hγ => by simpa only [pow_zero, one_mul] using (S.zmod_lem_141 (i := 0) hγ le_rfl le_rfl le_rfl s.val X Y hE).symm
  obtain ⟨ℒ, flat, mem, aux_sym_8686⟩ := aux_lem_4759 S h_step_42058
  obtain ⟨hA, hY, -⟩ := aux_sym_3104.1 h_step_42058
  simp only [aux_sym_7955, zmodDef_269]
  rw [frame hγ, frame hγ']
  generalize (fun ω => X ω + (s.val : ZMod (p ^ (m + 1))) * Y ω) = A at *
  have right : ∀ {z}, z ∈ ℒ → ∀ {γ}, aux_sym_8188 p γ → aux_sym_6129 z ((S.G γ (m + 1) (m + 1) A ⊞₂ S.G γ (m + 1) (m + 1) Y) ⊞₂
      (S.G γ (m + 1) (m + 1) A ⊞₂ S.G γ (m + 1) m Y)) = 2 * aux_sym_6129 z (S.G γ (m + 1) (m + 1) A) +
        aux_sym_6129 z (S.G γ (m + 1) (m + 1) Y) + aux_sym_6129 z (S.G γ (m + 1) m Y) := fun hz _ hγ => by
    obtain ⟨a, b⟩ := mem hγ le_rfl
    have c := (mem hγ m.le_succ).2
    rw [flat.add _ (flat.box _ a _ b) _ (flat.box _ a _ c) _ hz, flat.add _ a _ b _ hz, flat.add _ a _ c _ hz]
    ring
  obtain ⟨a, b⟩ := mem hγ le_rfl
  have c := (mem hγ m.le_succ).2
  rw [right (flat.box _ (flat.box _ a _ b) _ (flat.box _ a _ c)) hγ', aux_sym_876 _ (S.G γ' _ _ A),
    aux_sym_876 _ (S.G γ' _ (m + 1) Y), aux_sym_876 _ (S.G γ' _ m Y), right (mem hγ' le_rfl).1 hγ, right (mem hγ' le_rfl).2 hγ,
    right (mem hγ' m.le_succ).2 hγ, aux_sym_8686 hγ' hγ le_rfl le_rfl, aux_sym_8686 hγ' hγ le_rfl m.le_succ,
    aux_sym_876 (S.G γ' _ (m + 1) Y) (S.G γ _ _ A), aux_sym_876 (S.G γ' _ m Y) (S.G γ _ _ A), aux_sym_8686 hγ hγ' le_rfl le_rfl,
    aux_sym_8686 hγ hγ' le_rfl m.le_succ, S.gram _ _ _ _ _ _ hγ' hγ le_rfl le_rfl hA,
    S.gram _ _ _ _ _ _ hγ' hγ le_rfl le_rfl hY, S.gram _ _ _ _ _ _ hγ' hγ le_rfl m.le_succ hY,
    S.gram _ _ _ _ _ _ hγ' hγ m.le_succ le_rfl hY, S.gram _ _ _ _ _ _ hγ' hγ m.le_succ m.le_succ hY,
    min_self, min_self, min_eq_right m.le_succ, min_eq_left m.le_succ, eq_of_nnreal_lem_179 γ' γ]
  push_cast
  ring

theorem eq_of_zmod_lem_121 (hγ : aux_sym_8188 p γ) (s : ZMod p) : aux_sym_2804 (aux_sym_7955 S γ X Y s) ^ 2 = (8 * m + 5) * integralPrimeNnrealDef p γ γ := by
  rw [← aux_sym_2604, eq_of_zmod_lem_135 S hE hγ hγ]
theorem dist_eq_of_zmod_lem_2 (hγ : aux_sym_8188 p γ) (hγ' : aux_sym_8188 p γ') (s : ZMod p) :
    dist (aux_sym_7955 S γ X Y s) (aux_sym_7955 S γ' X Y s) ^ 2 = (8 * m + 5) * aux_decl_804 p γ γ' := by
  rw [dist_lem, eq_of_zmod_lem_121 S hE hγ, eq_of_zmod_lem_121 S hE hγ', eq_of_zmod_lem_135 S hE hγ hγ', aux_eq_lem_16321 hγ.1 hγ'.1]
  ring
theorem eq_of_zmod_lem_238 (hγ : aux_sym_8188 p γ) (hγ' : aux_sym_8188 p γ') (s : ZMod p) :
    aux_sym_7955 S (γ + γ') X Y s = aux_sym_7955 S γ X Y s ⊞₂ aux_sym_7955 S γ' X Y s := by
  have sum := hγ.add hγ'
  have norm : aux_sym_2804 (aux_sym_7955 S γ X Y s ⊞₂ aux_sym_7955 S γ' X Y s) ^ 2 = (8 * m + 5) * integralPrimeNnrealDef p (γ + γ') (γ + γ') := by
    rw [aux_eq_lem_15214, eq_of_zmod_lem_121 S hE hγ, eq_of_zmod_lem_121 S hE hγ', eq_of_zmod_lem_135 S hE hγ hγ', eq_of_nnreal_lem_165 hγ.1 hγ'.1 sum.1,
      eq_of_nnreal_lem_179 (γ + γ') γ, eq_of_nnreal_lem_179 (γ + γ') γ', eq_of_nnreal_lem_165 hγ.1 hγ'.1 hγ.1, eq_of_nnreal_lem_165 hγ.1 hγ'.1 hγ'.1, eq_of_nnreal_lem_179 γ' γ]
    ring
  refine aux_eq_lem_16131 ((sq_le_sq₀ (aux_sym_6881 _) (aux_sym_6881 _)).1 ?_) ?_
  · rw [norm, eq_of_zmod_lem_121 S hE sum]
  · rw [norm, eq_of_zmod_lem_135 S hE sum hγ, eq_of_zmod_lem_135 S hE sum hγ', eq_of_nnreal_lem_165 hγ.1 hγ'.1 sum.1, mul_add]
theorem sum_le_of_zmod_nnreal_lem_5 {ι : Type} {t : Finset ι} {f : ι → ℝ → ℝ≥0} (hf : ∀ i ∈ t, aux_sym_8188 p (f i)) (s : ZMod p) (u : W.M.F) :
    ∑ i ∈ t, aux_sym_6129 u (aux_sym_7955 S (f i) X Y s) ≤ aux_sym_6129 u (aux_sym_7955 S (∑ i ∈ t, f i) X Y s) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have zero := eq_of_zmod_lem_121 S hE aux_sym_8188.aux_sym_256 s
    rw [eq_zero_of_nnreal_lem_2, mul_zero, pow_eq_zero_iff two_ne_zero, aux_iff_lem_479] at zero
    rw [Finset.sum_empty, Finset.sum_empty, zero, aux_eq_zero_lem_235]
  | insert a t ha ih =>
    have ht : ∀ i ∈ t, aux_sym_8188 p (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, eq_of_zmod_lem_238 S hE (hf a (Finset.mem_insert_self a t)) (aux_sym_8188.aux_sym_39 ht)]
    exact (add_le_add le_rfl (ih ht)).trans (aux_lem_27896 ..)

end aux_sym_4249.AuxNs4096.AuxNs2241
