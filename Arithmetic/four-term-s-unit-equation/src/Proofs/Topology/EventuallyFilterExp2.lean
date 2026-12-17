module

public import Proofs.Topology.TendstoEventuallyNhdsEqZero
public import Proofs.Finset.FinsetCardSumDefs3

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249.AuxNs289

variable {P Z Ω : Type} [Fintype Ω]

noncomputable def aux_sym_181 (F : AuxStruct18 P) (w : Ω → ℝ) (σ : Ω → Z → P) (x : AuxNs835 (P ⊕ Z)) : ℝ :=
  ∑ ω, w ω * (F.aux_sym_254 (Sum.elim id (σ ω))).val x

variable (F : AuxStruct18 P) {w : Ω → ℝ} (σ : Ω → Z → P)

theorem aux_le_lem_423 (hw : ∀ ω, 0 ≤ w ω) (x : AuxNs835 (P ⊕ Z)) : 0 ≤ aux_sym_181 F w σ x :=
  sum_nonneg fun ω _ => mul_nonneg (hw ω) (AuxStruct18.aux_sym_189 _ x)

section finite
variable [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z]

theorem aux_eq_lem_11732 (x : AuxNs835 (P ⊕ Z)) : aux_sym_181 F w σ (aux_sym_2072 (push x.y x.T) id) = aux_sym_181 F w σ x :=
  sum_congr rfl fun ω _ => congrArg (w ω * ·) ((F.aux_sym_254 (Sum.elim id (σ ω))).push' x.y x.T id)

theorem aux_eq_lem_7021 {X Y : P ⊕ Z → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) :
    aux_sym_181 F w σ (aux_sym_2072 (aux_sym_6806 S T) id) = aux_sym_181 F w σ (aux_sym_2072 S id) + aux_sym_181 F w σ (aux_sym_2072 T id) := by
  simp only [aux_sym_181, ← sum_add_distrib, ← mul_add]
  exact sum_congr rfl fun ω _ => congrArg (w ω * ·) (AuxStruct18.mul _ S T id hS hT)

theorem aux_eq_zero_lem_1801 : aux_sym_181 F w σ (aux_sym_2072 (fun _ : P ⊕ Z → Unit => 1) id) = 0 := by
  refine sum_eq_zero fun ω _ => ?_
  have := (F.aux_sym_254 (Sum.elim id (σ ω))).aux_sym_303 (A := Unit) (id : P ⊕ Z → P ⊕ Z)
  have e : finset_aux (A := Unit) (univ : Finset (P ⊕ Z)) = fun _ => 1 := funext fun z => by simp [finset_aux]
  rw [e, Fintype.card_unit, Nat.cast_one, Real.log_one, mul_zero] at this
  rw [this, mul_zero]

theorem aux_le_lem_7432 [Inhabited P] {X : Type} [Fintype X] (f : Z → X → ℚ) (W : (P ⊕ Z → X) → ℚ) (s : Z → P) :
    F.val (aux_sym_2072 (aux_sym_360.aux_sym_4629 f W) id) ≤ F.val (aux_sym_2072 W (Sum.elim id s)) := by
  refine le_trans ?_ (F.aux_sym_81 (S := aux_sym_360.aux_sym_4565 Z (aux_sym_360.aux_sym_4629 f W)) (aux_lem_19757 f W) (Sum.elim id s))
  exact F.le_of_prod_lem_5 (Sum.elim id s) (aux_sym_360.aux_sym_4629 f W) (aux_sym_360.aux_sym_4565 Z (aux_sym_360.aux_sym_4629 f W)) (fun _ _ => 1) (fun _ a => a)
    (fun z => by rw [prod_const_one, one_mul]; rfl) id

theorem le_of_sum_lem_21 [Inhabited P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) {X : Type} [Fintype X]
    (f : Z → X → ℚ) (W : (P ⊕ Z → X) → ℚ) : F.val (aux_sym_2072 (aux_sym_360.aux_sym_4629 f W) id) ≤ aux_sym_181 F w σ (aux_sym_2072 W id) :=
  calc F.val (aux_sym_2072 (aux_sym_360.aux_sym_4629 f W) id) = ∑ ω, w ω * F.val (aux_sym_2072 (aux_sym_360.aux_sym_4629 f W) id) := by rw [← sum_mul, hw1, one_mul]
    _ ≤ _ := sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (aux_le_lem_7432 F f W (σ                               ω)) (hw ω)

def expDef_61 (w : Ω → ℝ) (G : ℝ) : Set (aux_sym_6343.aux_decl_822 ℚ (P ⊕ Z) × ℝ) :=
  {b | 0 < b.2 ∧ (b.1.f ≠ 0 → Real.exp (aux_sym_181 F w σ (aux_sym_2072 b.1.f id) / G) ≤ b.2)}

theorem of_sum_lem_23 [Inhabited P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) {G : ℝ} (hG : 0 < G) :
    AuxNs377 (F.aux_sym_2522 id G) (expDef_61 F σ w G) where
  one := ⟨one_pos, fun _ => by
    show Real.exp (aux_sym_181 F w σ (aux_sym_2072 (fun _ : P ⊕ Z → Unit => 1) id) / G) ≤ 1
    rw [aux_eq_zero_lem_1801, zero_div, Real.exp_zero]⟩
  mul b hb b' hb' := ⟨mul_pos hb.1 hb'.1, fun h => by
    have h₁ : b.1.f ≠ 0 := fun e => h (funext fun z => mul_eq_zero_of_left (congrFun e _) _)
    have h₂ : b'.1.f ≠ 0 := fun e => h (funext fun z => mul_eq_zero_of_right _ (congrFun e _))
    show Real.exp (aux_sym_181 F w σ (aux_sym_2072 (aux_sym_6806 b.1.f b'.1.f) id) / G) ≤ b.2 * b'.2
    rw [aux_eq_lem_7021 F σ h₁ h₂, add_div, Real.exp_add]
    exact mul_le_mul (hb.2 h₁) (hb'.2 h₂) (Real.exp_pos _).le hb.1.le⟩
  pos b hb := hb.1
  le b hb f := by
    unfold AuxStruct18.aux_sym_2522
    split_ifs with h
    · exact hb.1.le
    · have h₁ : b.1.f ≠ 0 := fun e => h (funext fun x => by simp [aux_sym_360.aux_sym_4629, e])
      exact (Real.exp_le_exp.2 (div_le_div_of_nonneg_right (le_of_sum_lem_21 F σ hw hw1 f _) hG.le)).trans (hb.2 h₁)

omit [Fintype Z] [DecidableEq Z] in
theorem log_eq_lem_11 {G : ℝ} (hG : 0 < G) (x : AuxNs835 P) :
    G * Real.log (F.aux_sym_2522 id G (aux_sym_6343.aux_sym_5630 (push x.y x.T))) = F.val x := by
  have hx : F.val (aux_sym_2072 (push x.y x.T) id) = F.val x := F.push' x.y x.T id
  unfold AuxStruct18.aux_sym_2522
  split_ifs with h
  · have h' : push x.y x.T = 0 := h
    rw [← hx, h', F.zero, Real.log_zero, mul_zero]
  · rw [Real.log_exp, mul_div_cancel₀ _ hG.ne', hx]

theorem aux_le_lem_3282 [Inhabited P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) :
    ∃ G : AuxStruct18 (P ⊕ Z), G.aux_sym_254 Sum.inl = F ∧ ∀ x, G.val x ≤ aux_sym_181 F w σ x := by
  have hs : 0 < F.g (id : P → P) + 1 := by linarith [F.aux_sym_342 (id : P → P)]
  obtain ⟨φ, hφ, hu, aux_sym_6075⟩ := (of_sum_lem_23 F σ hw hw1 hs).aux_lem_27574 (F.aux_lem_1186 id (by linarith) hs)
  obtain ⟨G, hG⟩ := AuxStruct18.log_eq_lem_22 hφ
  refine ⟨G.aux_sym_226 _ hs.le, AuxStruct18.ext (funext fun x => ?_), fun x => ?_⟩
  · rw [← log_eq_lem_11 F hs x, ← aux_sym_6075]
    exact congrArg (_ * ·) (hG _)
  · by_cases hT : x.T = 0
    · have : G.val x = 0 := (congrArg (fun T => G.val (aux_sym_2072 T x.y)) hT).trans (G.zero _)
      rw [AuxStruct18.aux_eq_lem_1466, this, mul_zero]
      exact aux_le_lem_423 F σ hw x
    · obtain ⟨t, ht⟩ := Function.ne_iff.1 (aux_ne_zero_lem_129 hT x.y)
      have hle := hu (aux_sym_6343.aux_sym_5630 (push x.y x.T), Real.exp (aux_sym_181 F w σ (aux_sym_2072 (push x.y x.T) id) / (F.g id + 1)))
        ⟨Real.exp_pos _, fun _ => le_rfl⟩
      rw [AuxStruct18.aux_eq_lem_1466, hG, ← le_div_iff₀' hs, ← aux_eq_lem_11732,
        Real.log_le_iff_le_exp (one_pos.trans_le (hφ.aux_sym_95 _ t ht))]
      exact hle

end finite

structure AuxNs5177 (w : Ω → ℝ) (𝒞 : ∀ {Q : Type}, AuxStruct18 Q → Prop) : Prop where
  comap : ∀ {Q Q' : Type} {F : AuxStruct18 Q} (f : Q' → Q), 𝒞 F → 𝒞 (F.aux_sym_254 f)
  ext : ∀ {P Z : Type} [Fintype P] [DecidableEq P] [Inhabited P] [Fintype Z] [DecidableEq Z] (F : AuxStruct18 P)
    (σ : Ω → Z → P), 𝒞 F → ∃ G : AuxStruct18 (P ⊕ Z), 𝒞 G ∧ G.aux_sym_254 Sum.inl = F ∧ ∀ x, G.val x ≤ aux_sym_181 F w σ x

theorem AuxNs5177.aux_decl_365 [Nonempty P] {𝒞 : ∀ {Q : Type}, AuxStruct18 Q → Prop} (h𝒞 : AuxNs5177 w 𝒞) (hF : 𝒞 F)
    (s : Finset (P ⊕ Z)) : ∃ G : AuxStruct18 (P ⊕ Z), 𝒞 G ∧
      (∀ x : AuxNs835 P, (∀ v, .inl (x.y v) ∈ s) → (G.aux_sym_254 Sum.inl).val x = F.val x) ∧
      ∀ x : AuxNs835 (P ⊕ Z), (∀ v, x.y v ∈ s) → G.val x ≤ aux_sym_181 F w σ x := by
  classical
  inhabit P
  let A := Option s.toLeft ⊕ Ω × s.toRight
  let ι : A → P := Sum.elim (fun o => o.elim default Subtype.val) fun q => σ q.1 q.2
  let ρ : P → A := fun p => .inl (if h : p ∈ s.toLeft then some ⟨p, h⟩ else none)
  let τ : P ⊕ Z → A ⊕ s.toRight := Sum.elim (fun p => .inl (ρ p))
    fun z => if h : z ∈ s.toRight then .inr ⟨z, h⟩ else .inl default
  have hρ : ∀ p, .inl p ∈ s → ι (ρ p) = p := fun p hp => by simp [ι, ρ, hp]
  obtain ⟨G, hmem, hG, hle⟩ := h𝒞.ext (F.aux_sym_254 ι) (fun ω (z : s.toRight) => (.inr (ω, z) : A)) (h𝒞.comap ι hF)
  refine ⟨G.aux_sym_254 τ, h𝒞.comap τ hmem, fun x hx => ?_, fun x hx => ?_⟩
  · have e : ι ∘ ρ ∘ x.y = x.y := funext fun v => hρ _ (hx v)
    calc ((G.aux_sym_254 τ).aux_sym_254 Sum.inl).val x = (G.aux_sym_254 Sum.inl).val (aux_sym_2072 x.T (ρ ∘ x.y)) := rfl
      _ = F.val (aux_sym_2072 x.T (ι ∘ ρ ∘ x.y)) := by rw [hG]; rfl
      _ = F.val x := by rw [e]
  · refine (hle (aux_sym_2072 x.T (τ ∘ x.y))).trans (le_of_eq (sum_congr rfl fun ω _ => ?_))
    have e : ι ∘ Sum.elim id (fun z : s.toRight => (.inr (ω, z) : A)) ∘ τ ∘ x.y = Sum.elim id (σ ω) ∘ x.y := by
      funext v
      have aux_sym_6589 := hx v
      simp only [Function.comp]
      rcases hy : x.y v with p | z <;> rw [hy] at aux_sym_6589
      · exact hρ p aux_sym_6589
      · simp [ι, τ, aux_sym_6589]
    exact congrArg (fun y => w ω * F.val (aux_sym_2072 x.T y)) e

theorem eventually_filter_mem_lem_2 {Q : Type} (x : AuxNs835 Q) : ∀ᶠ s : Finset Q in atTop, ∀ v, x.y v ∈ s := by
  classical
  filter_upwards [eventually_ge_atTop (univ.image x.y)] with s hs v
  exact hs (mem_image_of_mem _ (mem_univ v))

theorem AuxNs5177.aux_lem_12 [Nonempty P] {𝒞 : ∀ {Q : Type}, AuxStruct18 Q → Prop} (h𝒞 : AuxNs5177 w 𝒞) (hmem : 𝒞 F) :
    ∃ G : AuxStruct18 (P ⊕ Z), (∀ O, (∀ H : AuxStruct18 (P ⊕ Z), 𝒞 H → H.AuxNs462 O) → G.AuxNs462 O) ∧ G.aux_sym_254 Sum.inl = F ∧
      ∀ x, G.val x ≤ aux_sym_181 F w σ x := by
  classical
  choose H hH hF hle using h𝒞.aux_decl_365 F σ hmem
  let 𝒰 : Ultrafilter (Finset (P ⊕ Z)) := Ultrafilter.of atTop
  have h𝒰 : (𝒰 : Filter (Finset (P ⊕ Z))) ≤ atTop := Ultrafilter.of_le _
  have aux_sym_398 : ∀ x, ∀ᶠ s in (𝒰 : Filter (Finset (P ⊕ Z))), (H s).val x ≤ aux_sym_181 F w σ x := fun x =>
    ((eventually_filter_mem_lem_2 x).filter_mono h𝒰).mono fun s hs => hle s x hs
  obtain ⟨G, hG, aux_sym_3024⟩ := AuxStruct18.tendsto_nhds_exists_lem_6 𝒰 H fun p q => ⟨_, (aux_sym_398 _).mono fun s hs =>
    div_le_div_of_nonneg_right hs (Real.log_nonneg one_le_two)⟩
  refine ⟨G, fun O h => aux_sym_3024 O (.of_forall fun s => h _ (hH s)), AuxStruct18.ext (funext fun x => ?_),
    fun x => le_of_tendsto (hG x) (aux_sym_398 x)⟩
  refine tendsto_nhds_unique (hG (aux_sym_2072 x.T (Sum.inl ∘ x.y))) (tendsto_const_nhds.congr' ?_)
  exact ((eventually_filter_mem_lem_2 (aux_sym_2072 x.T (Sum.inl ∘ x.y))).filter_mono h𝒰).mono fun s hs => (hF s x hs).symm

theorem le_of_sum_lem_30 [Nonempty P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) :
    ∃ G : AuxStruct18 (P ⊕ Z), G.aux_sym_254 Sum.inl = F ∧ ∀ x, G.val x ≤ aux_sym_181 F w σ x :=
  have all : AuxNs5177 w fun _ => True :=
    ⟨fun _ _ => trivial, fun F σ _ => (aux_le_lem_3282 F σ hw hw1).imp fun _ h => ⟨trivial, h⟩⟩
  (all.aux_lem_12 F σ trivial).imp fun _ h => h.2

theorem le_of_sum_lem_7 [IsEmpty P] (hw1 : ∑ ω, w ω = 1) : ∃ G : AuxStruct18 (P ⊕ Z), (∀ O, F.AuxNs462 O → G.AuxNs462 O) ∧
    G.aux_sym_254 Sum.inl = F ∧ ∀ x, G.val x ≤ aux_sym_181 F w σ x := by
  rcases isEmpty_or_nonempty Ω with h_step_54887 | ⟨⟨h_step_36316⟩⟩
  · simp at hw1
  refine ⟨F.aux_sym_254 (Sum.elim id (σ h_step_36316)), fun O h => AuxStruct18.AuxNs462.aux_sym_254 h _, AuxStruct18.ext rfl, fun x => le_of_eq ?_⟩
  rw [← one_mul (AuxStruct18.val _ x), ← hw1, sum_mul]
  exact sum_congr rfl fun ω _ => congrArg (fun y => w ω * F.val (aux_sym_2072 x.T y)) (Subsingleton.elim ..)

theorem le_of_sum_lem_6 [IsEmpty P] (hw1 : ∑ ω, w ω = 1) :
    ∃ G : AuxStruct18 (P ⊕ Z), G.aux_sym_254 Sum.inl = F ∧ ∀ x, G.val x ≤ aux_sym_181 F w σ x :=
  (le_of_sum_lem_7 F σ hw1).imp fun _ h => h.2

end aux_sym_4249.AuxNs289
