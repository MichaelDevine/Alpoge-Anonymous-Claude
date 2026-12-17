module
public import Proofs.Metric.ZmodPrimeDist35
public import Proofs.ZMod.ZmodPrimeNnreal50
public import Proofs.Topology.PrimeTendstoEventuallyEq4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs4096.AuxNs2241
open _root_.aux_sym_4249
open aux_sym_10020 aux_sym_1256
variable {p : ℕ} [Fact p.Prime]

section h_step_22411
variable {γ γ' : ℝ → ℝ≥0} {η l : ℝ}

theorem eq_of_nnreal_lem_179 (γ γ' : ℝ → ℝ≥0) : integralPrimeNnrealDef p γ γ' = integralPrimeNnrealDef p γ' γ := by
  simp only [integralPrimeNnrealDef, mul_comm]

theorem eq_zero_of_nnreal_lem_2 (γ : ℝ → ℝ≥0) : integralPrimeNnrealDef p γ 0 = 0 := by
  simp [integralPrimeNnrealDef]

theorem sum_eq_of_nnreal_finset_lem {ι : Type} {s : Finset ι} {f : ι → ℝ → ℝ≥0} (hγ : aux_sym_8188 p γ)
    (hf : ∀ i ∈ s, aux_sym_8188 p (f i)) : integralPrimeNnrealDef p γ (∑ i ∈ s, f i) = ∑ i ∈ s, integralPrimeNnrealDef p γ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eq_zero_of_nnreal_lem_2]
  | insert a s ha ih =>
    rw [Finset.forall_mem_insert] at hf
    rw [Finset.sum_insert ha, Finset.sum_insert ha, eq_of_nnreal_lem_165 hf.1.1 (aux_sym_8188.aux_sym_39 hf.2).1 hγ.1, ih hf.2]

abbrev aux_sym_2084 (η l : ℝ) : ℝ → ℝ≥0 := (lo η l).toNNReal • aux_sym_6937 η l

omit [Fact p.Prime] in
theorem aux_le_lem_260 (h : aux_sym_1256.aux_sym_5591 p η l) : l / 2 ≤ lo η l := by
  unfold lo
  nlinarith [h.aux_decl_269, h.aux_sym_2271]

theorem aux_eq_lem_11042 (h : aux_sym_1256.aux_sym_5591 p η l) :
    integralPrimeNnrealDef p (aux_sym_2084 η l) (aux_sym_2084 η l) = lo η l ^ 2 * aux_sym_197 η := by
  have aux_sym_3434 : 0 ≤ lo η l := le_trans (by linarith [h.aux_decl_269]) (aux_le_lem_260 h)
  have e : ∀ μ, (aux_sym_2084 η l μ : ℝ) * aux_sym_2084 η l μ = lo η l ^ 2 * (aux_sym_6937 η l μ : ℝ) := fun μ => by
    by_cases hμ : μ ∈ aux_sym_3054 η l <;> simp [aux_sym_6937, hμ, Real.coe_toNNReal _ aux_sym_3434, sq]
  simp only [integralPrimeNnrealDef, e, MeasureTheory.integral_const_mul, h.integral_eq_lem_21.1]

theorem aux_eq_zero_lem_1867 {l' : ℝ} (h : aux_sym_231 η l ≤ lo η l') : integralPrimeNnrealDef p (aux_sym_2084 η l) (aux_sym_2084 η l') = 0 := by
  have e : ∀ μ, (aux_sym_2084 η l μ : ℝ) * aux_sym_2084 η l' μ = 0 := fun μ => by
    by_cases hμ : μ ∈ aux_sym_3054 η l
    · have : μ ∉ aux_sym_3054 η l' := fun h' => lt_irrefl μ ((hμ.2.trans_le h).trans h'.1)
      simp [aux_sym_6937, this]
    · simp [aux_sym_6937, hμ]
  unfold integralPrimeNnrealDef
  rw [MeasureTheory.integral_congr_ae (.of_forall e), MeasureTheory.integral_zero]

theorem sum_of_finset_lem_7 {Λ : Finset ℝ} (h : AuxNs4970.AuxNs5211 p η Λ) (hI : ∀ l ∈ Λ, aux_sym_3054 η l ⊆ aux_decl_165 p) :
    integralPrimeNnrealDef p (∑ l ∈ Λ, aux_sym_2084 η l) (∑ l ∈ Λ, aux_sym_2084 η l) =
      ∑ l ∈ Λ, integralPrimeNnrealDef p (aux_sym_2084 η l) (aux_sym_2084 η l) := by
  have pf : ∀ l ∈ Λ, aux_sym_8188 p (aux_sym_2084 η l) := fun l hl => (aux_lem_17675 (hI l hl)).smul _
  rw [sum_eq_of_nnreal_finset_lem (aux_sym_8188.aux_sym_39 pf) pf]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [eq_of_nnreal_lem_179, sum_eq_of_nnreal_finset_lem (pf l hl) pf]
  refine Finset.sum_eq_single l (fun l' hl' ne => ?_) (absurd hl)
  rcases lt_or_gt_of_ne ne with lt | lt
  · rw [eq_of_nnreal_lem_179]
    exact aux_eq_zero_lem_1867 (h.aux_sym_9193 l' hl' l hl lt)
  · exact aux_eq_zero_lem_1867 (h.aux_sym_9193 l hl l' hl' lt)

theorem aux_le_lem_7829 {U : Set ℝ} (h : aux_sym_3054 η l ⊆ U) : aux_sym_2084 η l ≤ aux_sym_9676 U := by
  intro μ
  by_cases hμ : μ ∈ aux_sym_3054 η l
  · simp [aux_sym_6937, aux_sym_9676, hμ, h hμ]
    exact Real.toNNReal_le_toNNReal hμ.1.le
  · simp [aux_sym_6937, hμ]

theorem aux_le_lem_4976 (h : aux_sym_1256.aux_sym_5591 p η l) {t : ℝ} (ht : 0 < t) (aux_sym_799 : t ≤ 1) (hη : η ≤ t ^ 2) :
    √(2 * (η * l) ^ 2 * aux_sym_197 η) ≤ 4 * t * integralPrimeNnrealDef p (aux_sym_2084 η l) (aux_sym_2084 η l) ∧
      2 * (η * l) ^ 2 * aux_sym_197 η ≤ 8 * t * integralPrimeNnrealDef p (aux_sym_2084 η l) (aux_sym_2084 η l) := by
  rw [aux_eq_lem_11042 h]
  have aux_sym_5940 := h.aux_sym_5940
  have aux_sym_2271 := h.aux_sym_2271
  have aux_sym_1247 := h.aux_decl_269
  have hw : 2 * η / 3 ≤ aux_sym_197 η := by
    have := Real.one_sub_inv_le_log_of_pos
      (div_pos (by linarith) (by linarith) : 0 < (1 + η / 2) / (1 - η / 4))
    have key : (1 - η / 4) / (1 + η / 2) ≤ 1 - 2 * η / 3 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    rw [inv_div] at this
    unfold aux_sym_197
    linarith
  have hL : 15 / 16 * l ≤ lo η l := by unfold lo; nlinarith
  set L := lo η l
  have hl : l ^ 2 ≤ 2 * L ^ 2 := by nlinarith
  have h_step_7480 : η * η ≤ t ^ 2 * η := mul_le_mul_of_nonneg_right hη aux_sym_5940.le
  have aux_sym_6643 : 0 ≤ aux_sym_197 η := by linarith
  refine ⟨Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩, ?_⟩
  · calc _ = η * η * l ^ 2 * (2 * aux_sym_197 η) := by ring
      _ ≤ t ^ 2 * (3 / 2 * aux_sym_197 η) * (2 * L ^ 2) * (2 * aux_sym_197 η) := by gcongr; nlinarith
      _ ≤ _ := by
        nlinarith [mul_nonneg (by positivity :      0 ≤ t ^ 2 * L ^ 2 * aux_sym_197 η ^ 2)
          (by nlinarith : 0 ≤ 16 * L ^ 2 - 6)]
  · have := mul_le_mul hl (by nlinarith : η * η ≤ t / 4) (by positivity) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right this aux_sym_6643]
end h_step_22411

variable {W : zmodPrimeDef_17 p} {D : AuxNs413 W} [W.IsDense] (S : aux_sym_10109 D) {γ γ' : ℝ → ℝ≥0} {n : ℕ}

omit [W.IsDense] in
private theorem aux_sym_6586 {ℒ : Set W.M.F} (h : AuxNs938 ℒ) {a b c d : W.M.F} (ha : a ∈ ℒ) (hb : b ∈ ℒ)
    (hc : c ∈ ℒ) (hd : d ∈ ℒ) : (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) := by
  rw [h.aux_lem_58 ha hb (h.box _ hc _ hd), ← h.aux_lem_58 hb hc hd, aux_sym_7494 b c, h.aux_lem_58 hc hb hd,
    ← h.aux_lem_58 ha hc (h.box _ hb _ hd)]

theorem aux_lem_4759 {A B : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 (aux_sym_352 A B)) :
    ∃ ℒ : Set W.M.F, AuxNs938 ℒ ∧
    (∀ {γ j}, aux_sym_8188 p γ → j ≤ n → S.G γ n j A ∈ ℒ ∧ S.G γ n j B ∈ ℒ) ∧
    ∀ {γ γ' j j'}, aux_sym_8188 p γ → aux_sym_8188 p γ' → j ≤ n → j' ≤ n →
      aux_sym_6129 (S.G γ n j A) (S.G γ' n j' B) = 0 := by
  have two : AuxNs2909 fun ω α => ![A, B] α ω := by
    convert hE.comp (aux_lem_18682 (finTwoArrowEquiv _).symm) using 1
    funext ω α
    fin_cases α <;> rfl
  obtain ⟨ℒ, flat, mem, -, aux_sym_8686⟩ := S.eq_zero_of_zmod_lem_25 two
  exact ⟨ℒ, flat, fun hγ hj => ⟨mem 0 _ (.gen (.inl ⟨_, _, hγ, hj, rfl⟩)),
    mem 1 _ (.gen (.inl ⟨_, _, hγ, hj, rfl⟩))⟩, fun hγ hγ' hj hj' =>
    aux_sym_8686 0 1 _ _ (by decide) (.gen (.inl ⟨_, _, hγ, hj, rfl⟩)) (.gen (.inl ⟨_, _, hγ', hj', rfl⟩))⟩

theorem of_zmod_lem_235 (hγ : aux_sym_8188 p γ) (hγ' : aux_sym_8188 p γ') {j j' : ℕ} (hj : j ≤ n) (hj' : j' ≤ n)
    {A B : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 (aux_sym_352 A B)) :
    S.G (γ + γ') n j A ⊞₂ S.G (γ + γ') n j' B =
      (S.G γ n j A ⊞₂ S.G γ n j' B) ⊞₂ (S.G γ' n j A ⊞₂ S.G γ' n j' B) := by
  obtain ⟨aux_sym_9707, h_step_51756, -⟩ := aux_sym_3104.1 hE
  obtain ⟨ℒ, flat, mem, -⟩ := aux_lem_4759 S hE
  rw [S.aux_eq_lem_12250 hγ hγ' hj aux_sym_9707, S.aux_eq_lem_12250 hγ hγ' hj' h_step_51756]
  exact aux_sym_6586 flat (mem hγ hj).1 (mem hγ' hj).1 (mem hγ hj').2 (mem hγ' hj').2

theorem le_of_zmod_lem_11 (hγ : aux_sym_8188 p γ) {j : ℕ} (hj : j ≤ n) {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E)
    {u : W.M.F} (hu : AuxNs3134 u) : 0 ≤ aux_sym_6129 u (S.G γ n j E) := by
  rw [aux_sym_876]
  exact aux_le_lem_4315 (S.aux_sym_10068 hγ hj) (S.aux_sym_5971 hγ hγ le_rfl le_rfl hj) hE hu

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
private theorem zmod_lem_101 (c : ℕ) :
    AuxNs2909 (aux_sym_352 (fun ω => X ω + (c : ZMod (p ^ (m + 1))) * Y ω) Y) := by
  simpa using AuxNs4970.aux_lem_15142 hE 1 c

omit [W.IsDense] in
theorem aux_lem_3356 : AuxNs2909 (aux_sym_352 (fun ω => X ω + Y ω) Y) := by
  simpa using zmod_lem_101 hE 1

theorem aux_eq_lem_1610 (hγ : aux_sym_8188 p γ) (hγ' : aux_sym_8188 p γ') (v) :
    aux_sym_5491 S (γ + γ') X Y v = aux_sym_5491 S γ X Y v ⊞₂ aux_sym_5491 S γ' X Y v := by
  obtain ⟨h_step_15480, h_step_16412, -⟩ := aux_sym_3104.1 hE
  simp only [aux_sym_5491, zmodDef_14]
  rw [of_zmod_lem_235 S hγ hγ' le_rfl m.le_succ (aux_lem_3356 hE), S.aux_eq_lem_12250 hγ hγ' le_rfl h_step_15480,
    S.aux_eq_lem_12250 hγ hγ' le_rfl h_step_16412, aux_eq_lem_15731]

theorem aux_eq_lem_11639 (hγ : aux_sym_8188 p γ) (hγ' : aux_sym_8188 p γ') (v) :
    aux_sym_3952 S (γ + γ') X Y v = aux_sym_3952 S γ X Y v ⊞₂ aux_sym_3952 S γ' X Y v := by
  obtain ⟨-, h_step_16412, -⟩ := aux_sym_3104.1 hE
  simp only [aux_sym_3952, auxDef_9347]
  rw [of_zmod_lem_235 S hγ hγ' le_rfl m.le_succ hE,
    S.aux_eq_lem_12250 hγ hγ' le_rfl (aux_sym_3104.1 (aux_lem_3356 hE)).1, S.aux_eq_lem_12250 hγ hγ' le_rfl h_step_16412, aux_eq_lem_15731]

omit [W.IsDense] in
theorem aux_lem_5286 {P : W.M.F → Prop} (box : ∀ x y, P x → P y → P (x ⊞₂ y))
    (h : ∀ j ≤ m + 1, ∀ E, AuxNs2909 E → auxDef_10189 E (aux_sym_352 X Y) → P (S.G γ (m + 1) j E)) (v) :
    P (aux_sym_5491 S γ X Y v) ∧ P (aux_sym_3952 S γ X Y v) := by
  obtain ⟨h_step_15480, h_step_16412, -⟩ := aux_sym_3104.1 hE
  have top := h (m + 1) le_rfl
  have low := h m m.le_succ Y h_step_16412 fun _ _ e => congrArg Prod.snd e
  have tX := top X h_step_15480 fun _ _ e => congrArg Prod.fst e
  have aux_sym_4655 := top Y h_step_16412 fun _ _ e => congrArg Prod.snd e
  have aux_sym_569 := top _ (aux_sym_3104.1 (aux_lem_3356 hE)).1 fun _ _ e => by
    simp only [aux_sym_352, Prod.mk.injEq] at e
    simp only [e.1, e.2]
  exact ⟨aux_lem_14422 tX (box _ _ aux_sym_569 low) aux_sym_4655 v, aux_lem_14422 (box _ _ tX low) aux_sym_569 aux_sym_4655 v⟩

theorem aux_lem_6044 (hγ : aux_sym_8188 p γ) (v) :
    aux_sym_34 (aux_sym_352 X Y) (aux_sym_5491 S γ X Y v) ∧ aux_sym_34 (aux_sym_352 X Y) (aux_sym_3952 S γ X Y v) :=
  aux_lem_5286 S hE (P := fun x => aux_sym_34 (aux_sym_352 X Y) x) (fun _ _ hx hy => (aux_lem_5172 _).1.box _ hx _ hy)
    (fun _ hj _ h_step_42058 f => ((S.aux_sym_10068 hγ hj).eqv.aux_sym_35 h_step_42058).mono f) v

theorem aux_le_lem_6692 (hγ : aux_sym_8188 p γ) {u : W.M.F} (hu : AuxNs3134 u) (v) :
    0 ≤ aux_sym_6129 u (aux_sym_5491 S γ X Y v) ∧ 0 ≤ aux_sym_6129 u (aux_sym_3952 S γ X Y v) :=
  aux_lem_5286 S hE (P := fun x => 0 ≤ aux_sym_6129 u x)
    (fun _ _ hx hy => (aux_le_lem_1637 u).1.box _ hx _ hy)
    (fun _ hj _ h_step_42058 _ => le_of_zmod_lem_11 S hγ hj h_step_42058 hu) v

theorem aux_le_lem_7065 (hγ : aux_sym_8188 p γ) (hγ' : aux_sym_8188 p γ') (le : γ ≤ γ') :
    aux_sym_2804 (aux_sym_48 p (auxDef_8627 p) (aux_sym_5491 S γ X Y)) ^ 2 ≤
      aux_sym_6129 (aux_sym_48 p (auxDef_8627 p) (aux_sym_5491 S γ X Y)) (aux_sym_48 p (auxDef_8627 p) (aux_sym_5491 S γ' X Y)) ∧
    aux_sym_2804 (aux_sym_48 p (auxDef_8627 p) (aux_sym_3952 S γ X Y)) ^ 2 ≤
      aux_sym_6129 (aux_sym_48 p (auxDef_8627 p) (aux_sym_3952 S γ X Y)) (aux_sym_48 p (auxDef_8627 p) (aux_sym_3952 S γ' X Y)) := by
  have hd := hγ'.aux_sym_60 hγ.1.1
  have sum : γ + (γ' - γ) = γ' := funext fun μ => add_tsub_cancel_of_le (le μ)
  refine ⟨le_of_finset_lem_60 p (r := aux_sym_5491 S (γ' - γ) X Y) (fun v _ => ?_) fun v _ s => ?_,
    le_of_finset_lem_60 p (r := aux_sym_3952 S (γ' - γ) X Y) (fun v _ => ?_) fun v _ s => ?_⟩
  · rw [← aux_eq_lem_1610 S hE hγ hd, sum]
  · rw [aux_sym_876]
    exact (aux_le_lem_6692 S hE hd ((of_prime_finset_lem_2 (fun v _ => (aux_lem_6044 S hE hγ v).1) s).aux_lem_32935 hE.1) v).1
  · rw [← aux_eq_lem_11639 S hE hγ hd, sum]
  · rw [aux_sym_876]
    exact (aux_le_lem_6692 S hE hd ((of_prime_finset_lem_2 (fun v _ => (aux_lem_6044 S hE hγ v).2) s).aux_lem_32935 hE.1) v).2

private theorem zmod_eq_lem_64 (hγ : aux_sym_8188 p γ) (s : ZMod p) :
    aux_sym_7955 S γ X Y s = (S.G γ (m + 1) (m + 1) (fun ω => X ω + (s.val : ZMod (p ^ (m + 1))) * Y ω) ⊞₂
      S.G γ (m + 1) (m + 1) Y) ⊞₂
      (S.G γ (m + 1) (m + 1) (fun ω => X ω + (s.val : ZMod (p ^ (m + 1))) * Y ω) ⊞₂
        S.G γ (m + 1) m Y) := by
  have sh := S.zmod_lem_141 (i := 0) hγ le_rfl le_rfl (by omega) (s.val : ZMod (p ^ (m + 1))) X Y hE
  rw [pow_zero, one_mul] at sh
  simp only [aux_sym_7955, zmodDef_269]
  rw [← sh]

theorem eq_of_zmod_lem_135 (hγ : aux_sym_8188 p γ) (hγ' : aux_sym_8188 p γ') (s : ZMod p) :
    aux_sym_6129 (aux_sym_7955 S γ X Y s) (aux_sym_7955 S γ' X Y s) = (8 * m + 5) * integralPrimeNnrealDef p γ γ' := by
  obtain ⟨aux_sym_9707, h_step_16412, -⟩ := aux_sym_3104.1 (zmod_lem_101 hE s.val)
  obtain ⟨ℒ, flat, mem, aux_sym_8686⟩ := aux_lem_4759 S (zmod_lem_101 hE s.val)
  have aux_sym_10139 : ∀ {x y z w}, x ∈ ℒ → y ∈ ℒ → z ∈ ℒ → w ∈ ℒ →
      aux_sym_6129 (x ⊞₂ y) (z ⊞₂ w) = aux_sym_6129 x z + aux_sym_6129 x w + aux_sym_6129 y z + aux_sym_6129 y w := by
    intro x y z w hx hy hz hw
    rw [flat.add _ hz _ hw _ (flat.box _ hx _ hy), aux_sym_876 _ z, aux_sym_876 _ w,
      flat.add _ hx _ hy _ hz, flat.add _ hx _ hy _ hw, aux_sym_876 z, aux_sym_876 z, aux_sym_876 w, aux_sym_876 w]
    ring
  obtain ⟨aux_sym_9440, aux_sym_9404⟩ := mem hγ le_rfl
  obtain ⟨-, aux_sym_9701⟩ := mem hγ m.le_succ
  obtain ⟨ma', mb'⟩ := mem hγ' le_rfl
  obtain ⟨-, mc'⟩ := mem hγ' m.le_succ
  rw [zmod_eq_lem_64 S hE hγ, zmod_eq_lem_64 S hE hγ', aux_sym_10139 (flat.box _ aux_sym_9440 _ aux_sym_9404) (flat.box _ aux_sym_9440 _ aux_sym_9701)
    (flat.box _ ma' _ mb') (flat.box _ ma' _ mc'), aux_sym_10139 aux_sym_9440 aux_sym_9404 ma' mb', aux_sym_10139 aux_sym_9440 aux_sym_9404 ma' mc',
    aux_sym_10139 aux_sym_9440 aux_sym_9701 ma' mb', aux_sym_10139 aux_sym_9440 aux_sym_9701 ma' mc', aux_sym_876 (S.G γ _ _ Y), aux_sym_876 (S.G γ _ m Y),
    aux_sym_8686 hγ hγ' le_rfl le_rfl, aux_sym_8686 hγ hγ' le_rfl m.le_succ, aux_sym_8686 hγ' hγ le_rfl le_rfl,
    aux_sym_8686 hγ' hγ le_rfl m.le_succ]
  have g := fun {j j' E} hj hj' (h_step_42058 : AuxNs2909 E) => S.gram γ γ' (m + 1) j j' E hγ hγ' hj hj' h_step_42058
  simp only [aux_sym_10109.G, g le_rfl le_rfl aux_sym_9707, g le_rfl le_rfl h_step_16412, g le_rfl m.le_succ h_step_16412,
    g m.le_succ le_rfl h_step_16412, g m.le_succ m.le_succ h_step_16412, min_self, min_eq_right m.le_succ,
    min_eq_left m.le_succ]
  push_cast
  ring

theorem eq_of_zmod_lem_121 (hγ : aux_sym_8188 p γ) (s : ZMod p) : aux_sym_2804 (aux_sym_7955 S γ X Y s) ^ 2 = (8 * m + 5) * integralPrimeNnrealDef p γ γ := by
  rw [← aux_sym_2604, eq_of_zmod_lem_135 S hE hγ hγ s]

theorem dist_eq_of_zmod_lem_2 (hγ : aux_sym_8188 p γ) (hγ' : aux_sym_8188 p γ') (s : ZMod p) :
    dist (aux_sym_7955 S γ X Y s) (aux_sym_7955 S γ' X Y s) ^ 2 = (8 * m + 5) * aux_decl_804 p γ γ' := by
  have e := eq_of_zmod_lem_135 S hE hγ hγ' s
  have n1 := eq_of_zmod_lem_121 S hE hγ s
  have aux_sym_6544 := eq_of_zmod_lem_121 S hE hγ' s
  rw [aux_sym_6129] at e
  rw [aux_eq_lem_16321 hγ.1 hγ'.1]
  linarith

theorem eq_of_zmod_lem_238 (hγ : aux_sym_8188 p γ) (hγ' : aux_sym_8188 p γ') (s : ZMod p) :
    aux_sym_7955 S (γ + γ') X Y s = aux_sym_7955 S γ X Y s ⊞₂ aux_sym_7955 S γ' X Y s := by
  obtain ⟨aux_sym_9707, h_step_16412, -⟩ := aux_sym_3104.1 (zmod_lem_101 hE s.val)
  obtain ⟨ℒ, flat, mem, -⟩ := aux_lem_4759 S (zmod_lem_101 hE s.val)
  obtain ⟨aux_sym_9440, aux_sym_9404⟩ := mem hγ le_rfl
  obtain ⟨-, aux_sym_9701⟩ := mem hγ m.le_succ
  obtain ⟨ma', mb'⟩ := mem hγ' le_rfl
  obtain ⟨-, mc'⟩ := mem hγ' m.le_succ
  rw [zmod_eq_lem_64 S hE (hγ.add hγ'), zmod_eq_lem_64 S hE hγ, zmod_eq_lem_64 S hE hγ', S.aux_eq_lem_12250 hγ hγ' le_rfl aux_sym_9707,
    S.aux_eq_lem_12250 hγ hγ' le_rfl h_step_16412, S.aux_eq_lem_12250 (n := m + 1) hγ hγ' m.le_succ h_step_16412,
    aux_sym_6586 flat aux_sym_9440 ma' aux_sym_9404 mb', aux_sym_6586 flat aux_sym_9440 ma' aux_sym_9701 mc']
  exact aux_sym_6586 flat (flat.box _ aux_sym_9440 _ aux_sym_9404) (flat.box _ ma' _ mb') (flat.box _ aux_sym_9440 _ aux_sym_9701)
    (flat.box _ ma' _ mc')

theorem sum_le_of_zmod_nnreal_lem_5 {ι : Type} {t : Finset ι} {f : ι → ℝ → ℝ≥0} (hf : ∀ i ∈ t, aux_sym_8188 p (f i))
    (s : ZMod p) (u : W.M.F) :
    ∑ i ∈ t, aux_sym_6129 u (aux_sym_7955 S (f i) X Y s) ≤ aux_sym_6129 u (aux_sym_7955 S (∑ i ∈ t, f i) X Y s) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have := eq_of_zmod_lem_121 S hE aux_sym_8188.aux_sym_256 s
    rw [eq_zero_of_nnreal_lem_2, mul_zero, sq_eq_zero_iff, aux_sym_2804, dist_eq_zero] at this
    simp [this, aux_sym_6129, aux_sym_2804]
  | insert a t ha ih =>
    rw [Finset.forall_mem_insert] at hf
    rw [Finset.sum_insert ha, Finset.sum_insert ha, eq_of_zmod_lem_238 S hE hf.1 (aux_sym_8188.aux_sym_39 hf.2)]
    linarith [ih hf.2, aux_lem_27896 u (aux_sym_7955 S (f a) X Y s) (aux_sym_7955 S (∑ i ∈ t, f i) X Y s)]

end aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs4096.AuxNs2241
