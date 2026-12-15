module

public import Proofs.CoreArithmetic.PlaquetteModelsMatrixLinearNs2886Part2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

def absDef {α : Type} [Fintype α] (p : α → Prop) : ℕ := #{x | p x}
lemma card_le_lem_1030 {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] : absDef p = #{x | p x} := by
  unfold absDef; congr
lemma sum_eq_lem_294 {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    absDef p = ∑ x, if p x then 1 else 0 := by
  rw [card_le_lem_1030, card_filter]
lemma card_exists_lem_102 {α : Type} [Fintype α] (p : α → Prop) [Fintype {x // p x}] :
    absDef p = card {x // p x} := by
  rw [absDef, Fintype.card_of_subtype] <;> simp
lemma core_arithmetic_le_lem_2048 {α β : Type} [Fintype α] [Fintype β] {p : α → Prop} {q : β → Prop} (f : β → α)
    (h : ∀ a, p a → ∃ b, q b ∧ f b = a) : absDef p ≤ absDef q :=
  card_le_card_of_surjOn f fun a ha => by simpa using h a (by simpa using ha)
@[simp] lemma core_arithmetic_eq_zero_lem_552 {α : Type} [Fintype α] : absDef (fun _ : α => True) = card α := by
  simp [absDef]
@[simp] lemma core_arithmetic_exists_lem_992 {α : Type} [Fintype α] : absDef (fun _ : α => False) = 0 := by
  simp [absDef]
lemma core_arithmetic_exists_lem_588 {α β : Type} (x : α ⊕ β) : (∃ a, x = .inl a) ∨ ∃ b, x = .inr b := by
  cases x <;> simp

structure CoreArithmeticNs2594 where
  W : Type
  [core_arithmetic_le_lem_4728 : Fintype W] [core_arithmetic_le_lem_2850 : Zero W]
  ArtinGaloisNs1958 : ∀ Λ : Type, ((Λ → W) → ConvexMeasureNs1494) → Prop
  core_arithmetic_eq_lem_22754 : ∀ {Λ Λ' f}, ArtinGaloisNs1958 Λ f → ∀ r : Λ → Option Λ', ArtinGaloisNs1958 Λ' fun a => f fun i => (r i).elim 0 a
  eq : ∀ {Λ} (i j : Λ), ArtinGaloisNs1958 Λ fun a => propIndicator (a i = a j)
  IsAbelianHeightsLePred24 : ∀ {Λ} (c : ConvexMeasureNs1494), c = 0 ∨ c = 1 → ArtinGaloisNs1958 Λ fun _ => c
attribute [instance] CoreArithmeticNs2594.core_arithmetic_le_lem_4728 CoreArithmeticNs2594.core_arithmetic_le_lem_2850
variable {𝓦 : CoreArithmeticNs2594} {Λ Λ' ι V P J : Type} [Fintype V] {N N' : ℕ} {en : P → Bool → V}
  {n n' : P → ℕ} {g g' : (V → Λ → 𝓦.W) → ConvexMeasureNs1494}
lemma CoreArithmeticNs2594.comp {f} (h : 𝓦.ArtinGaloisNs1958 Λ f) (r : Λ → Λ') : 𝓦.ArtinGaloisNs1958 Λ' fun a => f fun i => a (r i) :=
  𝓦.core_arithmetic_eq_lem_22754 h (some ∘ r)

def convexMeasureDef_4 (en : P → Bool → V) (k : P ⊕ V) (v : V) : Prop :=
  k.elim (fun p => ∃ b, en p b = v) (· = v)
def CoreArithmeticNs3162 (N : ℕ) (en : P → Bool → V) (n : P → ℕ) (g : (V → Λ → 𝓦.W) → ConvexMeasureNs1494) : Prop :=
  ∃ (Θ C : Type) (_ : Fintype Θ) (_ : Fintype C) (k : Θ → P ⊕ V) (h : C → V)
    (A : C → (Λ ⊕ Θ → 𝓦.W) → ConvexMeasureNs1494),
    card Θ + card C ≤ N ∧ (∀ p, absDef (k · = .inl p) ≤ n p) ∧ (∀ c, 𝓦.ArtinGaloisNs1958 _ (A c)) ∧
    (∀ c x θ θ', (∀ t, convexMeasureDef_4 en (k t) (h c) → θ t = θ' t) →
      A c (Sum.elim x θ) = A c (Sum.elim x θ')) ∧
    ∀ x, g x = ∑ θ : Θ → 𝓦.W, ∏ c, A c (Sum.elim (x (h c)) θ)

lemma CoreArithmeticNs3162.mono (h : CoreArithmeticNs3162 N en n g) (hc : N ≤ N') (hn : ∀ p, n p ≤ n' p) : CoreArithmeticNs3162 N' en n' g :=
  let ⟨Θ, C, i, i', k, hh, A, h1, h2, h3⟩ := h
  ⟨Θ, C, i, i', k, hh, A, h1.trans hc, fun p => (h2 p).trans (hn p), h3⟩
lemma CoreArithmeticNs3162.congr (h : CoreArithmeticNs3162 N en n g) (e : ∀ x, g' x = g x) : CoreArithmeticNs3162 N en n g' :=
  let ⟨Θ, C, i, i', k, hh, A, h1, h2, h3, h4, h5⟩ := h
  ⟨Θ, C, i, i', k, hh, A, h1, h2, h3, h4, fun x => (e x).trans (h5 x)⟩
lemma CoreArithmeticNs3162.sum_prod_mem_of_mvpoly_poly_lem [Fintype ι] {g : ι → (V → Λ → 𝓦.W) → ConvexMeasureNs1494} {n : ι → P → ℕ} {N : ι → ℕ}
    (h : ∀ i, CoreArithmeticNs3162 (N i) en (n i) (g i)) :
    CoreArithmeticNs3162 (∑ i, N i) en (fun p => ∑ i, n i p) fun x => ∏ i, g i x := by
  unfold CoreArithmeticNs3162 at h
  choose Θ C _ _ k hh A h1 h2 h3 h4 h5 using h
  refine ⟨Σ i, Θ i, Σ i, C i, inferInstance, inferInstance, fun t => k t.1 t.2,
    fun c => hh c.1 c.2, fun c a => A c.1 c.2 (a ∘ Sum.map id (Sigma.mk c.1)), ?_, fun p => ?_,
    fun c => CoreArithmeticNs2594.comp (h3 c.1 c.2) _, fun c x θ θ' e => ?_, fun x => ?_⟩
  · simpa [← sum_add_distrib] using sum_le_sum fun i _ => h1 i
  · simp only [sum_eq_lem_294, Fintype.sum_sigma] at h2 ⊢; exact sum_le_sum fun i _ => h2 i p
  · simp only [Sum.elim_comp_map, Function.comp_id]; exact h4 _ _ x _ _ fun t ht => e ⟨_, t⟩ ht
  · simp only [h5, Fintype.prod_sigma, ← sum_prod_eq_lem_34, Sum.elim_comp_map, Function.comp_id]; rfl
lemma CoreArithmeticNs3162.mul (h : CoreArithmeticNs3162 N en n g) (h' : CoreArithmeticNs3162 N' en n' g') :
    CoreArithmeticNs3162 (N + N') en (fun p => n p + n' p) fun x => g x * g' x := by
  refine ((CoreArithmeticNs3162.sum_prod_mem_of_mvpoly_poly_lem (ι := Bool) (N := fun b => cond b N N') (n := fun b => cond b n n')
    (g := fun b => cond b g g') fun b => ?_).mono (by simp)
    fun p => by simp).congr fun x => by simp
  cases b; exacts [h', h]
lemma CoreArithmeticNs3162.core_arithmetic_eq_lem_236 (v : V) {f : (Λ → 𝓦.W) → ConvexMeasureNs1494} (h : 𝓦.ArtinGaloisNs1958 _ f) : CoreArithmeticNs3162 1 en n fun x => f (x v) := by
  exact ⟨Empty, Unit, inferInstance, inferInstance, nofun, fun _ => v, fun _ a => f (a ∘ .inl),
    by simp, fun p => by simp [absDef], fun _ => CoreArithmeticNs2594.comp h _, fun _ _ _ _ _ => rfl, fun x => by simp⟩
lemma CoreArithmeticNs3162.core_arithmetic_eq_of_sum_lem_78 [Fintype Λ'] {g : (V → Λ ⊕ Λ' → 𝓦.W) → ConvexMeasureNs1494} (h : CoreArithmeticNs3162 N en n g) (hm : Λ' → V) :
    CoreArithmeticNs3162 (card Λ' + N) en n fun x => ∑ y : Λ' → 𝓦.W,
      g fun v => Sum.elim (x v) fun l => if hm l = v then y l else 0 := by
  obtain ⟨Θ, C, _, _, k, hh, A, h1, h2, h3, h4, h5⟩ := h
  let R (c : C) : (Λ ⊕ Λ') ⊕ Θ → Option (Λ ⊕ (Λ' ⊕ Θ)) := Sum.elim (Sum.elim (some ∘ .inl)
    fun l => if hm l = hh c then some (.inr (.inl l)) else none) (some ∘ .inr ∘ .inr)
  have hR (c x θ) : A c (fun i => (R c i).elim 0 (Sum.elim x θ)) =
      A c (Sum.elim (Sum.elim x fun l => if hm l = hh c then θ (.inl l) else 0) (θ ∘ .inr)) :=
    congrArg (A c) (funext fun i => by
      rcases i with (l | l) | t <;> simp [R] <;> split_ifs <;> rfl)
  refine ⟨Λ' ⊕ Θ, C, inferInstance, inferInstance, Sum.elim (fun l => .inr (hm l)) k, hh,
    fun c a => A c fun i => (R c i).elim 0 a, by simp; omega, fun p => ?_,
    fun c => 𝓦.core_arithmetic_eq_lem_22754 (h3 c) (R c), fun c x θ θ' hθ => ?_, fun x => ?_⟩
  · exact (core_arithmetic_le_lem_2048 Sum.inr fun t ht => by cases t <;> simp_all).trans (h2 p)
  · beta_reduce; rw [hR, hR, show (fun l => if hm l = hh c then θ (.inl l) else 0) =
      fun l => if hm l = hh c then θ' (.inl l) else 0 from funext fun l => by
        split_ifs with hl; exacts [hθ (.inl l) hl, rfl]]
    exact h4 c _ _ _ fun s hs => hθ (.inr s) hs
  · rw [sum_eq_lem_2580]; simp only [h5, hR, Sum.elim_inl, Sum.elim_comp_inr]
lemma CoreArithmeticNs3162.split {P' : Type} [Fintype P'] {m : ℕ} {e : Bool → V} {n' : P' → ℕ}
    (h : CoreArithmeticNs3162 N (fun _ : Unit => e) (fun _ => m) g) (hm : m ≤ ∑ p, n' p) :
    CoreArithmeticNs3162 N (fun _ : P' => e) n' g := by
  obtain ⟨Θ, C, _, _, k, hh, A, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := {t // k t = .inl ()})
    (β := Σ p, Fin (n' p)) (by simpa [← card_exists_lem_102] using (h2 ()).trans hm)
  refine ⟨Θ, C, _, _, fun t => if ht : k t = .inl () then .inl (f ⟨t, ht⟩).1
    else .inr ((k t).elim (fun _ => e false) id), hh, A, h1, fun p => ?_, h3,
    fun c x θ θ' hθ => h4 c x θ θ' fun t ht => hθ t ?_, h5⟩
  on_goal 2 => cases h : k t <;> simpa [convexMeasureDef_4, h] using ht
  refine (core_arithmetic_le_lem_2048 (q := fun s : {t // k t = .inl ()} => (f s).1 = p) Subtype.val
    fun t ht => ?_).trans ?_
  · by_cases h : k t = .inl () <;> simp [h] at ht
    exact ⟨⟨t, h⟩, ht, rfl⟩
  · unfold absDef
    refine (card_le_card_of_injOn f (t := univ.map ⟨Sigma.mk p, sigma_mk_injective⟩)
      (fun s hs => ?_) f.injective.injOn).trans (by simp)
    obtain rfl : (f s).1 = p := by simpa using hs
    exact mem_map.2 ⟨(f s).2, mem_univ _, rfl⟩

def CoreArithmeticNs2910 (𝓦 : CoreArithmeticNs2594) (N : ℕ) (en : P → Bool → V) (n : P → ℕ) (a b : J → V) : Prop :=
  ∀ (Λ : Type) (cl h_mem_hyp_4370 : J → Λ),
    CoreArithmeticNs3162 N en n fun x : V → Λ → 𝓦.W => propIndicator (∀ j, x (a j) (cl j) = x (b j) (h_mem_hyp_4370 j))
variable {a b c : J → V} [Fintype J]
lemma CoreArithmeticNs2910.mono (h : CoreArithmeticNs2910 𝓦 N en n a b) (hc : N ≤ N') (hn : ∀ p, n p ≤ n' p) :
    CoreArithmeticNs2910 𝓦 N' en n' a b :=
  fun Λ cl h_mem_hyp_4370 => (h Λ cl h_mem_hyp_4370).mono hc hn
lemma CoreArithmeticNs2910.trans (h : CoreArithmeticNs2910 𝓦 N en n a b) (h' : CoreArithmeticNs2910 𝓦 N' en n' b c) :
    CoreArithmeticNs2910 𝓦 (card J + (N + N')) en (fun p => n p + n' p) a c := by
  intro Λ cl h_mem_hyp_4370
  refine (((h (Λ ⊕ J) (.inl ∘ cl) .inr).mul (h' (Λ ⊕ J) .inr (.inl ∘ h_mem_hyp_4370))).core_arithmetic_eq_of_sum_lem_78 b).congr
    fun x => ?_
  simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr, ↓reduceIte, tensor_liouville_eq_zero_lem_10]
  exact (sum_eq_lem_2162 (fun y hy j => (hy.1 j).trans (hy.2 j)) fun hp =>
    ⟨fun j => x (a j) (cl j), ⟨fun j => rfl, hp⟩, fun y hy => funext fun j => (hy.1 j).symm⟩).symm
lemma CoreArithmeticNs2910.core_arithmetic_eq_lem_258 (k : J → Option P)
    (hk : ∀ j, (k j).elim (a j = b j) fun p => ∃ o o', en p o = a j ∧ en p o' = b j) :
    CoreArithmeticNs2910 𝓦 (3 * card J) en (fun p => absDef (k · = some p)) a b := by
  intro Λ cl h_mem_hyp_4370
  refine ⟨J, J × Bool, inferInstance, inferInstance, fun j => (k j).elim (.inr (a j)) .inl,
    fun c => if c.2 then a c.1 else b c.1,
    fun c y => propIndicator (y (.inl (if c.2 then cl c.1 else h_mem_hyp_4370 c.1)) = y (.inr c.1)),
    by simp; omega,
    fun p => core_arithmetic_le_lem_2048 id fun j hj => ⟨j, by cases h : k j <;> simp_all, rfl⟩, fun c => 𝓦.eq _ _,
    fun c x θ θ' hθ => ?_, fun x => ?_⟩
  · obtain ⟨j, o⟩ := c
    refine congrArg (fun w => propIndicator (x (if o then cl j else h_mem_hyp_4370 j) = w)) (hθ j ?_)
    beta_reduce
    cases h : k j <;> have := hk j <;>
      simp only [h, Option.elim_none, Option.elim_some] at this ⊢
    · cases o <;> simp [convexMeasureDef_4, this]
    · obtain ⟨u, u', hu, hu'⟩ := this
      cases o; exacts [⟨u', hu'⟩, ⟨u, hu⟩]
  · simp only [Sum.elim_inl, Sum.elim_inr, prod_eq_lem_438]
    exact (sum_eq_lem_2162 (fun θ hθ j => (hθ (j, true)).trans (hθ (j, false)).symm) fun hp =>
      ⟨fun j => x (a j) (cl j), fun ⟨j, o⟩ => by cases o; exacts [(hp j).symm, rfl],
        fun θ hθ => funext fun j => (hθ (j, true)).symm⟩).symm

def CoreArithmeticNs1002 {U C : Type} [Fintype U] [Fintype C] {z : ℕ} (N : ℕ) (en : P → Bool → V) (n : P → ℕ)
    (g : (V → Λ → 𝓦.W) → ConvexMeasureNs1494) (cl : P × Fin z → U) (lv : V → U → Prop)
    (op : V → C → (Λ ⊕ U → 𝓦.W) → ConvexMeasureNs1494) : Prop :=
  (∀ v c, 𝓦.ArtinGaloisNs1958 _ (op v c)) ∧ ∑ v, (absDef (lv v) + absDef (op v · ≠ 1)) ≤ N ∧
    ∀ x, g x = ∑ y : V → U → 𝓦.W, (∏ v, propIndicator (∀ u, ¬ lv v u → y v u = 0) *
      ∏ c, op v c (Sum.elim (x v) (y v))) * propIndicator (PolynomialRingsNs712 en n fun v s => y v (cl s))

lemma CoreArithmeticNs3162.core_arithmetic_eq_zero_lem_8 [Fintype P] {z Z : ℕ} (h : CoreArithmeticNs3162 N en n g) (hn : ∀ p, n p ≤ z) (IsConvexMeasureExistsPred82 : N ≤ Z) :
    ∃ lv, ∃ op : V → Fin Z → _,
      CoreArithmeticNs1002 (U := P × Fin z ⊕ Fin Z) (card V * N) en n g Sum.inl lv op := by
  haveI : Val := Val.witt_subspace_exists_lem_2
  obtain ⟨Θ, C, _, _, k, hh, A, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Θ) (β := Fin Z) (by simp; omega)
  obtain ⟨f'⟩ := Function.Embedding.nonempty_of_card_le (α := C) (β := Fin Z) (by simp; omega)
  have hr (t p) (ht : k t = .inl p) : artinGaloisDef_56 (k · = .inl p) t < n p :=
    (abs_lt_lem_484 (S := (k · = .inl p)) ht).trans_le (h2 p)
  let e (t : Θ) : P × Fin z ⊕ Fin Z := (k t).elim (fun p =>
    if h : artinGaloisDef_56 (k · = .inl p) t < n p then .inl (p, ⟨_, h.trans_le (hn p)⟩) else .inr (f t))
    fun _ => .inr (f t)
  have he : e.Injective := fun t t' h => by
    rcases ht : k t with p | p <;> rcases ht' : k t' with q | q <;>
      simp [e, ht, ht', hr] at h
    · obtain ⟨rfl, h⟩ := h; exact tensor_liouville_lt_lem_4 (S := (k · = .inl p)) ht ht' h
    · exact h
  let ho t := (k t).elim (en · true) id
  have h_eq_hyp_534 (t) : convexMeasureDef_4 en (k t) (ho t) := by
    cases h : k t <;> simp [convexMeasureDef_4, ho, h]
  let lv v s := ∃ t, e t = s ∧ convexMeasureDef_4 en (k t) v
  let Y (θ : Θ → 𝓦.W) v s := if lv v s then Function.extend e θ 0 s else 0
  have h_le_hyp_11368 (θ t v) (hi : convexMeasureDef_4 en (k t) v) : Y θ v (e t) = θ t :=
    (if_pos (show lv v (e t) from ⟨t, rfl, hi⟩)).trans (he.extend_apply ..)
  let op (v : V) := Function.extend f' (fun c => if hh c = v then fun a => A c (a ∘ Sum.map id e)
    else fun _ => 1) fun _ _ => (1 : ConvexMeasureNs1494)
  refine ⟨lv, op, fun v c' => ?_, (sum_le_card_nsmul univ _ N fun v _ => ?_).trans (by simp),
    fun x => ?_⟩
  · simp only [op, Function.extend_def]
    split_ifs <;> first | exact 𝓦.IsAbelianHeightsLePred24 1 (.inr rfl) | exact CoreArithmeticNs2594.comp (h3 _) (Sum.map id e)
  · refine (add_le_add (core_arithmetic_le_lem_2048 e (q := fun _ => True) fun s ⟨t, hs, _⟩ => ⟨t, trivial, hs⟩)
      (core_arithmetic_le_lem_2048 f' (q := fun _ => True) fun c' hc => ?_)).trans (by simpa using h1)
    simp only [op, Function.extend_def] at hc
    split_ifs at hc with h <;> first | exact ⟨_, trivial, h.choose_spec⟩ | exact (hc rfl).elim
  rw [h5]
  refine Fintype.sum_of_injective Y (fun θ θ' h => funext fun t => by
    simpa only [h_le_hyp_11368 _ _ _ (h_eq_hyp_534 t)] using congrFun (congrFun h (ho t)) (e t)) _ _
    (fun y hy => ?_) fun θ => ?_
  · by_contra coeff_ne_zero_of_val_lem
    have hG : PolynomialRingsNs712 en n fun v s => y v (Sum.inl s) :=
      prod_eq_lem_388 (K := ConvexMeasureNs1494) fun h0 => coeff_ne_zero_of_val_lem (mul_eq_zero_of_right _ h0)
    refine hy ⟨fun t => y (ho t) (e t), funext fun v => funext fun s => ?_⟩
    by_cases hs : lv v s
    · obtain ⟨t, rfl, hi⟩ := hs
      rw [h_le_hyp_11368 _ _ _ hi]
      rcases h : k t with p | p <;> simp only [convexMeasureDef_4, ho, h, Sum.elim_inl,
        Sum.elim_inr, id] at hi ⊢
      · obtain ⟨_ | _, rfl⟩ := hi <;> simp only [e, h, Sum.elim_inl, dif_pos (hr _ _ h)]
        exact (hG p _ (hr _ _ h)).symm
      · rw [hi]
    · exact (if_neg hs).trans (prod_eq_lem_388 (p := ∀ u, ¬ lv v u → y v u = 0) (K := ConvexMeasureNs1494) (fun h0 =>
        coeff_ne_zero_of_val_lem (mul_eq_zero_of_left (prod_eq_zero (mem_univ v) (by rw [h0, zero_mul])) _)) s hs).symm
  · have hG : PolynomialRingsNs712 en n fun v s => Y θ v (Sum.inl s) := fun p j _ => by
      refine if_congr ⟨fun ⟨t, h, _⟩ => ⟨t, h, ?_⟩, fun ⟨t, h, _⟩ => ⟨t, h, ?_⟩⟩ rfl rfl <;>
        cases ht : k t <;> simp [e, ht, hr] at h <;> simp [convexMeasureDef_4, ht, h]
    have hD (v) : (propIndicator (∀ u, ¬ lv v u → Y θ v u = 0) : ConvexMeasureNs1494) = 1 := core_arithmetic_eq_zero_lem_194 fun u hu => if_neg hu
    simp only [core_arithmetic_eq_zero_lem_194 hG, hD, mul_one, one_mul, op]; rw [prod_comm]
    refine Fintype.prod_of_injective f' f'.injective _ _
      (fun c' hc => prod_eq_one fun v _ => by simp only [Function.extend_apply' _ _ _ hc])
      fun c => ?_
    simp only [f'.injective.extend_apply, ite_apply, Fintype.prod_ite_eq,
      Sum.elim_comp_map, Function.comp_id]
    exact h4 c _ θ _ fun t ht => (h_le_hyp_11368 θ t _ ht).symm
end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
