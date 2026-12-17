module

public import Proofs.Topology.TendstoEventuallyNhdsEqZero3
public import Proofs.Finset.FinsetCardDefs3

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

theorem aux_eq_lem_11732 (x : AuxNs835 (P ⊕ Z)) : aux_sym_181 F w σ (aux_sym_2072 (push x.y x.T) id) = aux_sym_181 F w σ x := by
  simp only [aux_sym_181, AuxStruct18.push']; rfl

theorem aux_eq_lem_7021 {X Y : P ⊕ Z → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
    {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) :
    aux_sym_181 F w σ (aux_sym_2072 (aux_sym_6806 S T) id) = aux_sym_181 F w σ (aux_sym_2072 S id) + aux_sym_181 F w σ (aux_sym_2072 T id) := by
  simp only [aux_sym_181, ← sum_add_distrib, ← mul_add]
  exact sum_congr rfl fun ω _ => by rw [AuxStruct18.mul _ S T id hS hT]

theorem aux_eq_zero_lem_1801 : aux_sym_181 F w σ (aux_sym_2072 (fun _ : P ⊕ Z → Unit => 1) id) = 0 := by
  have : (fun _ : P ⊕ Z → Unit => (1 : ℚ)) = finset_aux (A := Unit) univ :=
    funext fun z => by simp [finset_aux]
  simp [aux_sym_181, this, AuxStruct18.aux_sym_303]

theorem aux_le_lem_7432 [Inhabited P] {X : Type} [Fintype X] (f : Z → X → ℚ) (W : (P ⊕ Z → X) → ℚ)
    (s : Z → P) : F.val (aux_sym_2072 (aux_sym_360.aux_sym_4629 f W) id) ≤ F.val (aux_sym_2072 W (Sum.elim id s)) :=
  (F.le_of_prod_lem_5 (Sum.elim id s) _ (aux_sym_360.aux_sym_4565 Z (aux_sym_360.aux_sym_4629 f W)) (fun _ _ => 1) (fun _ x => x)
    (fun z => by simp [aux_sym_360.aux_sym_4565]) id).trans (F.aux_sym_81 (aux_lem_19757 f W) _)

def expDef_61 (w : Ω → ℝ) (G : ℝ) : Set (aux_sym_6343.aux_decl_822 ℚ (P ⊕ Z) × ℝ) :=
  {b | 0 < b.2 ∧ (b.1.f ≠ 0 → Real.exp (aux_sym_181 F w σ (aux_sym_2072 b.1.f id) / G) ≤ b.2)}

theorem of_sum_lem_23 [Inhabited P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) {G : ℝ} (hG : 0 < G) :
    AuxNs377 (F.aux_sym_2522 id G) (expDef_61 F σ w G) where
  one := ⟨one_pos, fun _ => by
    show Real.exp (aux_sym_181 F w σ (aux_sym_2072 (fun _ : P ⊕ Z → Unit => (1 : ℚ)) id) / G) ≤ 1
    rw [aux_eq_zero_lem_1801, zero_div, Real.exp_zero]⟩
  mul a ha b hb := by
    refine ⟨mul_pos ha.1 hb.1, fun h => ?_⟩
    change aux_sym_6343.aux_sym_6806 a.1.f b.1.f ≠ 0 at h
    have h1 : a.1.f ≠ 0 := fun e => h (funext fun z => by simp [aux_sym_6343.aux_sym_6806, e])
    have h2 : b.1.f ≠ 0 := fun e => h (funext fun z => by simp [aux_sym_6343.aux_sym_6806, e])
    change Real.exp (aux_sym_181 F w σ (aux_sym_2072 (aux_sym_6806 a.1.f b.1.f) id) / G) ≤ a.2 * b.2
    rw [aux_eq_lem_7021 F σ h1 h2, add_div, Real.exp_add]
    exact mul_le_mul (ha.2 h1) (hb.2 h2) (Real.exp_pos _).le ha.1.le
  pos b hb := hb.1
  le b hb f := by
    unfold AuxStruct18.aux_sym_2522
    split_ifs with h0
    · exact hb.1.le
    have hW : b.1.f ≠ 0 := fun e => h0 (funext fun x => by simp [aux_sym_360.aux_sym_4629, e])
    refine le_trans (Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ hG.le)) (hb.2 hW)
    calc F.val (aux_sym_2072 (aux_sym_360.aux_sym_4629 f b.1.f) id) = ∑ ω, w ω * F.val (aux_sym_2072 (aux_sym_360.aux_sym_4629 f b.1.f) id) := by
          rw [← sum_mul, hw1, one_mul]
      _ ≤ aux_sym_181 F w σ (aux_sym_2072 b.1.f id) :=
          sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (aux_le_lem_7432 F f b.1.f (σ ω)) (hw ω)

omit [Fintype Z] [DecidableEq Z] in
theorem log_eq_lem_11 {G : ℝ} (hG : 0 < G) (x : AuxNs835 P) :
    G * Real.log (F.aux_sym_2522 id G (aux_sym_6343.aux_sym_5630 (push x.y x.T))) = F.val x := by
  have e : F.val (aux_sym_2072 (push x.y x.T) id) = F.val x := F.push' x.y x.T id
  unfold AuxStruct18.aux_sym_2522
  split_ifs with h
  · change push x.y x.T = 0 at h
    rw [Real.log_zero, mul_zero, ← e, h, F.zero]
  · rw [Real.log_exp, mul_div_cancel₀ _ hG.ne']; exact e

theorem aux_le_lem_3282 [Inhabited P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) :
    ∃ G : AuxStruct18 (P ⊕ Z), G.aux_sym_254 Sum.inl = F ∧ ∀ x, G.val x ≤ aux_sym_181 F w σ x := by
  obtain ⟨s, hg, hs⟩ : ∃ s, F.g (id : P → P) ≤ s ∧ 0 < s :=
    ⟨_, le_add_of_nonneg_right zero_le_one, by linarith [F.aux_sym_342 (id : P → P)]⟩
  obtain ⟨φ, h', hb, aux_sym_6075⟩ := (of_sum_lem_23 F σ hw hw1 hs).aux_lem_27574 (F.aux_lem_1186 id hg hs)
  obtain ⟨H, hH⟩ := AuxStruct18.log_eq_lem_22 h'
  refine ⟨H.aux_sym_226 s hs.le, AuxStruct18.ext (funext fun x => ?_), fun x => ?_⟩
  · show s * H.val _ = F.val x
    rw [hH]
    exact (congrArg (fun r => s * Real.log r) (aux_sym_6075 (aux_sym_6343.aux_sym_5630 (push x.y x.T)))).trans
      (log_eq_lem_11 F hs x)
  show s * H.val x ≤ _
  rw [hH x]
  by_cases hT : x.T = 0
  · have : push x.y x.T = 0 := funext fun z => by simp [push, hT]
    rw [this, h'.zero, Real.log_zero, mul_zero]
    exact aux_le_lem_423 F σ hw x
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (aux_ne_zero_lem_129 hT x.y)
  have h1 := h'.aux_sym_95 _ t ht
  have := hb (aux_sym_6343.aux_sym_5630 (push x.y x.T), Real.exp (aux_sym_181 F w σ x / s))
    ⟨Real.exp_pos _, fun _ => (congrArg (fun m => Real.exp (m / s)) (aux_eq_lem_11732 F σ x)).le⟩
  rw [← le_div_iff₀' hs, Real.log_le_iff_le_exp (by linarith)]
  exact this

end finite

structure AuxNs5177 (w : Ω → ℝ) (𝒞 : ∀ {Q : Type}, AuxStruct18 Q → Prop) : Prop where
  comap : ∀ {Q Q' : Type} {F : AuxStruct18 Q} (f : Q' → Q), 𝒞 F → 𝒞 (F.aux_sym_254 f)
  ext : ∀ {P Z : Type} [Fintype P] [DecidableEq P] [Inhabited P] [Fintype Z] [DecidableEq Z]
    (F : AuxStruct18 P) (σ : Ω → Z → P), 𝒞 F →
      ∃ G : AuxStruct18 (P ⊕ Z), 𝒞 G ∧ G.aux_sym_254 Sum.inl = F ∧ ∀ x, G.val x ≤ aux_sym_181 F w σ x

theorem AuxNs5177.aux_decl_365 [Nonempty P] {𝒞 : ∀ {Q : Type}, AuxStruct18 Q → Prop} (h𝒞 : AuxNs5177 w 𝒞)
    (hF : 𝒞 F) (s : Finset (P ⊕ Z)) : ∃ G : AuxStruct18 (P ⊕ Z), 𝒞 G ∧
      (∀ x : AuxNs835 P, (∀ v, .inl (x.y v) ∈ s) → (G.aux_sym_254 Sum.inl).val x = F.val x) ∧
      ∀ x : AuxNs835 (P ⊕ Z), (∀ v, x.y v ∈ s) → G.val x ≤ aux_sym_181 F w σ x := by
  classical
  let ρ : P → Option s.toLeft := fun p => if h : .inl p ∈ s then some ⟨p, mem_toLeft.2 h⟩ else none
  let ι : Option s.toLeft ⊕ Ω × s.toRight → P :=
    Sum.elim (fun o => o.elim (Classical.arbitrary P) (·.1)) fun q => σ q.1 q.2.1
  let τ : P ⊕ Z → (Option s.toLeft ⊕ Ω × s.toRight) ⊕ s.toRight :=
    Sum.elim (fun p => .inl (.inl (ρ p)))
    fun z => if h : .inr z ∈ s then .inr ⟨z, mem_toRight.2 h⟩ else .inl (.inl none)
  obtain ⟨G, hG, h1, h2⟩ := h𝒞.ext (F.aux_sym_254 ι) (fun ω z => .inr (ω, z)) (h𝒞.comap ι hF)
  refine ⟨G.aux_sym_254 τ, h𝒞.comap τ hG, fun x hx => ?_, fun x hx => ?_⟩
  · refine (congrArg (fun K : AuxStruct18 _ => K.val {x with y := fun v => .inl (ρ (x.y v))}) h1).trans
      (congrArg (fun y => F.val {x with y := y}) (funext fun v => ?_))
    simp [ι, ρ, hx v]
  refine (h2 _).trans_eq (sum_congr rfl fun ω _ =>
    congrArg (w ω * ·) (congrArg (fun y => F.val {x with y := y}) (funext fun v => ?_)))
  have := hx v
  dsimp only [Function.comp_apply]
  generalize x.y v = u at this ⊢
  cases u <;> simp [ι, ρ, τ, this]

theorem eventually_filter_mem_lem_2 {Q : Type} (x : AuxNs835 Q) : ∀ᶠ s : Finset Q in atTop, ∀ v, x.y v ∈ s := by
  classical
  exact (eventually_ge_atTop (univ.image x.y)).mono fun s hs v =>
    hs (mem_image_of_mem _ (mem_univ v))

theorem AuxNs5177.aux_lem_12 [Nonempty P] {𝒞 : ∀ {Q : Type}, AuxStruct18 Q → Prop} (h𝒞 : AuxNs5177 w 𝒞)
    (hmem : 𝒞 F) : ∃ G : AuxStruct18 (P ⊕ Z), (∀ O, (∀ H : AuxStruct18 (P ⊕ Z), 𝒞 H → H.AuxNs462 O) → G.AuxNs462 O) ∧
      G.aux_sym_254 Sum.inl = F ∧ ∀ x, G.val x ≤ aux_sym_181 F w σ x := by
  choose aux_sym_4881 hC hA hB using h𝒞.aux_decl_365 F σ hmem
  let 𝒰 := Ultrafilter.of (atTop : Filter (Finset (P ⊕ Z)))
  have aux_sym_398 : ∀ x : AuxNs835 (P ⊕ Z), ∀ᶠ s in (𝒰 : Filter (Finset (P ⊕ Z))), ∀ v, x.y v ∈ s :=
    fun x => Ultrafilter.of_le _ (eventually_filter_mem_lem_2 x)
  obtain ⟨G, hG, hMod⟩ := AuxStruct18.tendsto_nhds_exists_lem_6 𝒰 aux_sym_4881 fun p q =>
    ⟨_, (aux_sym_398 (aux_sym_2072 (finset_aux (A := Bool) (univ : Finset (Fin 2))) ![p, q])).mono fun s hs =>
      div_le_div_of_nonneg_right (hB s _ hs) (Real.log_nonneg one_le_two)⟩
  refine ⟨G, fun O hO => hMod O (.of_forall fun i => hO _ (hC i)), AuxStruct18.ext (funext fun x => ?_),
    fun x => le_of_tendsto (hG x) ((aux_sym_398 x).mono fun s hs => hB s x hs)⟩
  exact tendsto_nhds_unique (hG _)
    (tendsto_const_nhds.congr' ((aux_sym_398 {x with y := Sum.inl ∘ x.y}).mono fun s hs =>
      (hA s x hs).symm))

theorem le_of_sum_lem_30 [Nonempty P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) :
    ∃ G : AuxStruct18 (P ⊕ Z), G.aux_sym_254 Sum.inl = F ∧ ∀ x, G.val x ≤ aux_sym_181 F w σ x :=
  let ⟨G, _, h⟩ := AuxNs5177.aux_lem_12 (𝒞 := fun _ => True) F σ
    ⟨fun _ _ => trivial, fun F σ _ => (aux_le_lem_3282 F σ hw hw1).imp fun _ h => ⟨trivial, h⟩⟩ trivial
  ⟨G, h⟩

theorem le_of_sum_lem_7 [IsEmpty P] (hw1 : ∑ ω, w ω = 1) : ∃ G : AuxStruct18 (P ⊕ Z),
    (∀ O, F.AuxNs462 O → G.AuxNs462 O) ∧ G.aux_sym_254 Sum.inl = F ∧ ∀ x, G.val x ≤ aux_sym_181 F w σ x := by
  obtain ⟨h_step_36316, -, -⟩ := exists_ne_zero_of_sum_ne_zero (hw1.trans_ne one_ne_zero)
  have key : ∀ (f g : P ⊕ Z → P) x, (F.aux_sym_254 f).val x = (F.aux_sym_254 g).val x :=
    fun f g x => congrArg (fun y => F.val {x with y := y}) (Subsingleton.elim _ _)
  refine ⟨F.aux_sym_254 (Sum.elim id (σ h_step_36316)), fun O h => h.aux_sym_254 _,
    AuxStruct18.ext (funext fun x => congrArg (fun y => F.val {x with y := y}) (Subsingleton.elim _ _)),
    fun x => ?_⟩
  rw [aux_sym_181, ← one_mul ((F.aux_sym_254 _).val x), ← hw1, sum_mul]
  exact (sum_congr rfl fun ω _ => congrArg (w ω * ·) (key _ _ x)).le

theorem le_of_sum_lem_6 [IsEmpty P] (hw1 : ∑ ω, w ω = 1) :
    ∃ G : AuxStruct18 (P ⊕ Z), G.aux_sym_254 Sum.inl = F ∧ ∀ x, G.val x ≤ aux_sym_181 F w σ x :=
  (le_of_sum_lem_7 F σ hw1).imp fun _ h => h.2

end aux_sym_4249.AuxNs289
