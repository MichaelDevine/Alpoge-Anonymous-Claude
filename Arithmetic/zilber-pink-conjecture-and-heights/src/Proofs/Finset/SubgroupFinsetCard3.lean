import Mathlib
set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.B.aux_sym_6119
open Set Pointwise

variable {G A : Type} [Group G] [MulAction G A]
section
variable (C S : Set A → Prop) (K : ℕ → Set A → Prop)
def aux_sym_5898 (W : Set A) : Prop := C W ∧ W.Nonempty ∧ ∀ Y Z, C Y → C Z → W ⊆ Y ∪ Z → W ⊆ Y ∨ W ⊆ Z
def aux_sym_78 (W : Set A) : Set ℕ := {m | ∃ c : Fin (m + 1) → Set A, StrictMono c ∧ ∀ i, aux_sym_5898 C (c i) ∧ c i ⊆ W}
def aux_sym_3724 (W : Set A) : ℤ := (sInf {m | ∃ Y, S Y ∧ W ⊆ Y ∧ sSup (aux_sym_78 C Y) = m} : ℕ) - ((sSup (aux_sym_78 C W) : ℕ) : ℤ)
def AuxNs231 (V W : Set A) : Prop := aux_sym_5898 C W ∧ W ⊆ V ∧ ∀ W', aux_sym_5898 C W' → W ⊂ W' → W' ⊆ V → aux_sym_3724 C S W < aux_sym_3724 C S W'
def aux_sym_3506 (F : ℕ → ℕ) : Prop := ∀ V, C V → (∃ δ, K δ V) ∧ ∀ δ, K δ V → {W | AuxNs231 C S V W}.Finite ∧ {W | AuxNs231 C S V W}.ncard ≤ F δ ∧
  ∀ W, AuxNs231 C S V W → ∃ Z, K (F δ) Z ∧ Maximal (fun Y => aux_sym_5898 C Y ∧ Y ⊆ Z) W
structure aux_sym_9729 : Prop where
  aux_sym_5653 : ∀ {δ V}, K δ V → C V
  aux_sym_3549 : ∀ {V}, C V → ∃ δ, K δ V
  km : ∀ {δ δ' V}, δ ≤ δ' → K δ V → K δ' V
end
def aux_sym_6407 (Λ : Subgroup G) (W : Set A) : Set A := {y | ∃ γ ∈ Λ, ∃ y' ∈ W, y = γ • y'}
structure aux_sym_3604 (Λ : Subgroup G) (T : Finset G) (j : ℕ) (C C' S S' : Set A → Prop) (K K' : ℕ → Set A → Prop) : Prop where
  c : aux_sym_9729 C K
  c' : aux_sym_9729 C' K'
  emp : C ∅
  un : ∀ Y Z, C Y → C Z → C (Y ∪ Z)
  wf : ∀ 𝒞 : Set (Set A), 𝒞.Nonempty → (∀ Y ∈ 𝒞, C Y) → ∃ Y, Minimal (· ∈ 𝒞) Y
  t : ∀ t ∈ T, t ∈ Λ
  fin : ∀ γ ∈ Λ, ∃ t ∈ T, ∀ Y, C Y → γ • Y = t • Y
  aux_sym_2730 : ∀ {δ V}, K' δ V → K δ V
  aux_sym_5736 : ∀ {δ} {𝒱 : Set (Set A)}, 𝒱.Nonempty → (∀ V ∈ 𝒱, K δ V) → K δ (⋂₀ 𝒱)
  aux_sym_5702 : ∀ {δ V}, K δ V → (∀ γ ∈ Λ, K δ (γ • V)) ∧ K' (j * δ) (aux_sym_6407 Λ V)
  inv : ∀ {V}, C' V → aux_sym_6407 Λ V ⊆ V
  sp : ∀ Y, S' Y ↔ ∃ Y₀, S Y₀ ∧ Y = aux_sym_6407 Λ Y₀
  aux_sym_6198 : ∀ {Y}, S Y → C Y ∧ ∀ γ ∈ Λ, S (γ • Y)
variable {Λ : Subgroup G} {T : Finset G} {j δ : ℕ} {C C' S S' : Set A → Prop} {K K' : ℕ → Set A → Prop} {V W W' Y Z : Set A} {γ : G} {F F' : ℕ → ℕ}
theorem aux_sym_3506.mono (c : aux_sym_9729 C K) (h : aux_sym_3506 C S K F) (l : ∀ δ, F δ ≤ F' δ) : aux_sym_3506 C S K F' := fun V a => ⟨(h V a).1, fun δ b =>
  have := (h V a).2 δ b; ⟨this.1, this.2.1.trans (l δ), fun W o => (this.2.2 W o).imp fun _ z => ⟨c.km (l δ) z.1, z.2⟩⟩⟩
theorem aux_subset_lem_210 : W ⊆ aux_sym_6407 Λ W := fun x h => ⟨1, one_mem _, x, h, (one_smul _ _).symm⟩
theorem aux_subset_lem_170 (h : W ⊆ Y) : aux_sym_6407 Λ W ⊆ aux_sym_6407 Λ Y := fun _ ⟨γ, a, y, b, e⟩ => ⟨γ, a, y, h b, e⟩
theorem aux_sym_2610 (g : γ ∈ Λ) : aux_sym_6407 Λ (γ • W) = aux_sym_6407 Λ W := Subset.antisymm (by
  rintro _ ⟨μ, a, _, ⟨y, b, rfl⟩, rfl⟩; exact ⟨μ * γ, mul_mem a g, y, b, (mul_smul _ _ _).symm⟩) (by
  rintro _ ⟨μ, a, y, b, rfl⟩; exact ⟨μ * γ⁻¹, mul_mem a (inv_mem g), _, smul_mem_smul_set b, by simp [mul_smul]⟩)
theorem aux_eq_lem_17 {t : G} (e : aux_sym_6407 Λ Y ⊆ Y) (u : t⁻¹ * γ ∈ Λ) : γ • Y = t • Y := by
  rw [← mul_inv_cancel_left t γ, mul_smul]
  exact congrArg _ (((aux_subset_lem_210.trans_eq (aux_sym_2610 u)).trans e).antisymm (subset_smul_set_iff.2 ((aux_subset_lem_210.trans_eq (aux_sym_2610 (inv_mem u))).trans e)))
namespace aux_sym_3604
variable (q : aux_sym_3604 Λ T j C C' S S' K K')
include q
theorem aux_sym_741 (g : γ ∈ Λ) (h : C Y) : C (γ • Y) := (q.c.aux_sym_3549 h).elim fun _ k => q.c.aux_sym_5653 ((q.aux_sym_5702 k).1 γ g)
theorem co (h : C Y) : C' (aux_sym_6407 Λ Y) := (q.c.aux_sym_3549 h).elim fun _ k => q.c'.aux_sym_5653 (q.aux_sym_5702 k).2
theorem aux_sym_135 (h : C' Y) : C Y := (q.c'.aux_sym_3549 h).elim fun _ k => q.c.aux_sym_5653 (q.aux_sym_2730 k)
theorem aux_decl_329 (h : C Y) (k : C Z) : C (Y ∩ Z) := by
  obtain ⟨a, h⟩ := q.c.aux_sym_3549 h
  obtain ⟨b, k⟩ := q.c.aux_sym_3549 k
  rw [← sInter_pair]
  exact q.c.aux_sym_5653 (q.aux_sym_5736 (δ := max a b) (insert_nonempty _ _) (by
    rintro _ (rfl | rfl); exacts [q.c.km (le_max_left a b) h, q.c.km (le_max_right a b) k]))
theorem aux_sym_10991 (w : aux_sym_5898 C W) (h : C Y) (l : W ⊆ aux_sym_6407 Λ Y) : ∃ t ∈ T, W ⊆ t • Y := by
  classical
  have : ∀ s ⊆ T, C (⋃ t ∈ s, t • Y) ∧ (W ⊆ ⋃ t ∈ s, t • Y → ∃ t ∈ T, W ⊆ t • Y) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using ⟨q.emp, fun e => (w.2.1.ne_empty e).elim⟩
    | insert a s _ ih =>
      intro m
      rw [Finset.insert_subset_iff] at m
      rw [Finset.set_biUnion_insert]
      have c := q.aux_sym_741 (q.t a m.1) h
      exact ⟨q.un _ _ c (ih m.2).1, fun l => (w.2.2 _ _ c (ih m.2).1 l).elim (fun l => ⟨a, m.1, l⟩) (ih m.2).2⟩
  refine (this T subset_rfl).2 (l.trans ?_)
  rintro _ ⟨γ, g, y, b, rfl⟩
  obtain ⟨t, m, e⟩ := q.fin γ g
  exact mem_biUnion m (e Y h ▸ smul_mem_smul_set b)
theorem aux_sym_6944 (g : γ ∈ Λ) (h : C Y) (l : Y ⊆ γ • Y) : γ • Y ⊆ Y := by
  obtain ⟨_, ⟨μ, m, rfl⟩, k⟩ := q.wf ((· • Y) '' (Λ : Set G)) ⟨_, γ, g, rfl⟩ (by rintro _ ⟨μ, m, rfl⟩; exact q.aux_sym_741 m h)
  have := k ⟨μ * γ⁻¹, mul_mem m (inv_mem g), mul_smul _ _ _⟩ (smul_set_mono (subset_smul_set_iff.1 l))
  exact smul_set_subset_iff_subset_inv_smul_set.2 (smul_set_subset_smul_set_iff.1 this)
theorem aux_lem_3552 (g : γ ∈ Λ) (w : aux_sym_5898 C W) : aux_sym_5898 C (γ • W) := ⟨q.aux_sym_741 g w.1, w.2.1.smul_set, fun Y Z a b l => by
  simp only [smul_set_subset_iff_subset_inv_smul_set, smul_set_union] at l ⊢
  exact w.2.2 _ _ (q.aux_sym_741 (inv_mem g) a) (q.aux_sym_741 (inv_mem g) b) l⟩
theorem sbo (w : aux_sym_5898 C W) : aux_sym_5898 C' (aux_sym_6407 Λ W) := ⟨q.co w.1, w.2.1.mono aux_subset_lem_210, fun _ _ a b l =>
  (w.2.2 _ _ (q.aux_sym_135 a) (q.aux_sym_135 b) (aux_subset_lem_210.trans l)).imp (fun l => (aux_subset_lem_170 l).trans (q.inv a)) fun l => (aux_subset_lem_170 l).trans (q.inv b)⟩
theorem inj (w : aux_sym_5898 C W') (h : C W) (l : W ⊆ W') (o : aux_sym_6407 Λ W' ⊆ aux_sym_6407 Λ W) : W' ⊆ W :=
  (q.aux_sym_10991 w h (aux_subset_lem_210.trans o)).elim fun t k => k.2.trans (q.aux_sym_6944 (q.t t k.1) h (l.trans k.2))
theorem aux_sym_117 (w : aux_sym_5898 C W') (h : C W) (l : W ⊂ W') : aux_sym_6407 Λ W ⊂ aux_sym_6407 Λ W' := ⟨aux_subset_lem_170 l.1, fun o => l.2 (q.inj w h l.1 o)⟩
theorem aux_sym_158 (w : aux_sym_5898 C' W) : ∃ Y, aux_sym_5898 C Y ∧ aux_sym_6407 Λ Y = W := by
  obtain ⟨Y, ⟨a, rfl⟩, m⟩ := q.wf {Y | C Y ∧ aux_sym_6407 Λ Y = W} ⟨W, q.aux_sym_135 w.1, (q.inv w.1).antisymm aux_subset_lem_210⟩ fun _ => And.left
  have k : ∀ Z, C Z → aux_sym_6407 Λ Y ⊆ aux_sym_6407 Λ (Y ∩ Z) → Y ⊆ Z := fun Z c l =>
    (m ⟨q.aux_decl_329 a c, (aux_subset_lem_170 inter_subset_left).antisymm l⟩ inter_subset_left).trans inter_subset_right
  refine ⟨Y, ⟨a, w.2.1.elim fun _ ⟨_, _, y, b, _⟩ => ⟨y, b⟩, fun Z Z' c c' l =>
    (w.2.2 _ _ (q.co (q.aux_decl_329 a c)) (q.co (q.aux_decl_329 a c')) ?_).imp (k Z c) (k Z' c')⟩, rfl⟩
  exact fun _ ⟨γ, g, y, b, e⟩ => (l b).imp (fun z => ⟨γ, g, y, ⟨b, z⟩, e⟩) fun z => ⟨γ, g, y, ⟨b, z⟩, e⟩
theorem aux_sym_9054 (w : aux_sym_5898 C' W) (h : C Y) (l : W ⊆ aux_sym_6407 Λ Y) : ∃ y, aux_sym_5898 C y ∧ y ⊆ Y ∧ aux_sym_6407 Λ y = W := by
  obtain ⟨y, a, rfl⟩ := q.aux_sym_158 w
  obtain ⟨t, m, b⟩ := q.aux_sym_10991 a h (aux_subset_lem_210.trans l)
  exact ⟨_, q.aux_lem_3552 (inv_mem (q.t t m)) a, subset_smul_set_iff.1 b, aux_sym_2610 (inv_mem (q.t t m))⟩
theorem aux_lem_19808 (h : C Y) : aux_sym_78 C' (aux_sym_6407 Λ Y) = aux_sym_78 C Y := by
  have : ∀ n (d : Fin n → Set A) Y, C Y → Monotone d → (∀ i, aux_sym_5898 C' (d i) ∧ d i ⊆ aux_sym_6407 Λ Y) →
      ∃ c : Fin n → Set A, Monotone c ∧ ∀ i, (aux_sym_5898 C (c i) ∧ c i ⊆ Y) ∧ aux_sym_6407 Λ (c i) = d i := fun n => by
    induction n with
    | zero => exact fun d _ _ m _ => ⟨d, m, fun i => i.elim0⟩
    | succ n ih =>
      intro d Y h m s
      obtain ⟨y, a, b, e⟩ := q.aux_sym_9054 (s (.last n)).1 h (s _).2
      obtain ⟨c, c1, c2⟩ := ih (d ∘ Fin.castSucc) y a.1 (m.comp Fin.strictMono_castSucc.monotone) fun i => ⟨(s _).1, e ▸ m (Fin.le_last _)⟩
      refine ⟨Fin.snoc c y, fun i l k => ?_, fun i => ?_⟩
      · induction l using Fin.lastCases <;> induction i using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exacts [le_rfl, (c2 _).1.2, absurd k (Fin.castSucc_lt_last _).not_ge, c1 (Fin.castSucc_le_castSucc_iff.1 k)]
      · induction i using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exacts [⟨⟨a, b⟩, e⟩, ⟨⟨(c2 _).1.1, (c2 _).1.2.trans b⟩, (c2 _).2⟩]
  refine Subset.antisymm (fun m ⟨d, a, b⟩ => ?_) fun m ⟨c, a, b⟩ =>
    ⟨fun i => aux_sym_6407 Λ (c i), fun i l k => q.aux_sym_117 (b l).1 (b i).1.1 (a k), fun i => ⟨q.sbo (b i).1, aux_subset_lem_170 (b i).2⟩⟩
  obtain ⟨c, c1, c2⟩ := this _ d Y h a.monotone b
  exact ⟨c, c1.strictMono_of_injective fun i l e => a.injective (by rw [← (c2 i).2, e, (c2 l).2]), fun i => (c2 i).1⟩
theorem aux_lem_29336 (w : aux_sym_5898 C W) : aux_sym_3724 C' S' (aux_sym_6407 Λ W) = aux_sym_3724 C S W := by
  rw [aux_sym_3724, aux_sym_3724, q.aux_lem_19808 w.1]
  congr 3
  refine Subset.antisymm ?_ fun m ⟨Y, a, b, e⟩ => ⟨_, (q.sp _).2 ⟨Y, a, rfl⟩, aux_subset_lem_170 b, by rwa [q.aux_lem_19808 (q.aux_sym_6198 a).1]⟩
  rintro _ ⟨_, a', b, rfl⟩
  obtain ⟨Y, a, rfl⟩ := (q.sp _).1 a'
  obtain ⟨t, m, b⟩ := q.aux_sym_10991 w (q.aux_sym_6198 a).1 (aux_subset_lem_210.trans b)
  exact ⟨_, (q.aux_sym_6198 a).2 t (q.t t m), b, by rw [← q.aux_lem_19808 (q.aux_sym_741 (q.t t m) (q.aux_sym_6198 a).1), aux_sym_2610 (q.t t m)]⟩
theorem aux_sym_1352 (k : K δ V) {B : Finset G} (l : B ⊆ T) (n : B.Nonempty) : K δ (⋂₀ ((· • V) '' (B : Set G))) :=
  q.aux_sym_5736 (n.to_set.image _) (by rintro _ ⟨t, m, rfl⟩; exact (q.aux_sym_5702 k).1 t (q.t t (l m)))
theorem aux_sym_110 (k : K δ V) (w : aux_sym_5898 C W) (l : W ⊆ V) : ∃ B ⊆ T, B.Nonempty ∧ W ⊆ ⋂₀ ((· • V) '' (B : Set G)) ∧
    ∀ Y, aux_sym_5898 C' Y → aux_sym_6407 Λ W ⊆ Y → Y ⊆ aux_sym_6407 Λ (⋂₀ ((· • V) '' (B : Set G))) → ∃ y, aux_sym_5898 C y ∧ W ⊆ y ∧ y ⊆ V ∧ aux_sym_6407 Λ y = Y := by
  classical
  have a : ∀ γ ∈ Λ, W ⊆ γ • V → γ • V ∈ (· • V) '' (T.filter (W ⊆ · • V) : Set G) := fun γ g l => (q.fin γ g).elim fun t m =>
    ⟨t, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨m.1, m.2 V (q.c.aux_sym_5653 k) ▸ l⟩), (m.2 V (q.c.aux_sym_5653 k)).symm⟩
  have o := a 1 (one_mem _) (by rwa [one_smul])
  have n : (T.filter (W ⊆ · • V)).Nonempty := o.imp fun _ => And.left
  have c := q.c.aux_sym_5653 (q.aux_sym_1352 k (Finset.filter_subset _ _) n)
  refine ⟨_, Finset.filter_subset _ _, n, subset_sInter (by rintro _ ⟨t, m, rfl⟩; exact (Finset.mem_filter.1 m).2), fun Y s b d => ?_⟩
  obtain ⟨y, aux_sym_2778, rfl⟩ := q.aux_sym_158 s
  obtain ⟨t, m, e⟩ := q.aux_sym_10991 w aux_sym_2778.1 (aux_subset_lem_210.trans b)
  obtain ⟨μ, m', e'⟩ := q.aux_sym_10991 (q.aux_lem_3552 (q.t t m) aux_sym_2778) c (aux_subset_lem_210.trans ((aux_sym_2610 (q.t t m)).trans_subset d))
  refine ⟨_, q.aux_lem_3552 (q.t t m) aux_sym_2778, e, e'.trans ((q.aux_sym_6944 (q.t μ m') c (subset_smul_set_iff.2 (subset_sInter ?_))).trans
    ((sInter_subset_of_mem o).trans_eq (one_smul _ _))), aux_sym_2610 (q.t t m)⟩
  rintro _ ⟨u, z, rfl⟩
  rw [← subset_smul_set_iff, ← mul_smul]
  exact sInter_subset_of_mem (a _ (mul_mem (q.t μ m') (q.t u (Finset.mem_filter.1 z).1))
    (((e.trans e').trans (smul_set_mono (sInter_subset_of_mem ⟨u, z, rfl⟩))).trans_eq (mul_smul _ _ _).symm))
theorem up (aux_sym_7167 : 0 < j) (h : aux_sym_3506 C S K F) : aux_sym_3506 C' S' K' fun δ => j * F δ := fun V v => ⟨q.c'.aux_sym_3549 v, fun δ k => by
  obtain ⟨h1, h2, h3⟩ := (h V (q.aux_sym_135 v)).2 δ (q.aux_sym_2730 k)
  have l : {W | AuxNs231 C' S' V W} ⊆ aux_sym_6407 Λ '' {W | AuxNs231 C S V W} := fun W o => by
    obtain ⟨y, a, rfl⟩ := q.aux_sym_158 o.1
    exact ⟨y, ⟨a, aux_subset_lem_210.trans o.2.1, fun W' b c d => q.aux_lem_29336 a ▸ q.aux_lem_29336 b ▸ o.2.2 _ (q.sbo b) (q.aux_sym_117 b a.1 c) ((aux_subset_lem_170 d).trans (q.inv v))⟩, rfl⟩
  refine ⟨(h1.image _).subset l, (((ncard_le_ncard l (h1.image _)).trans (ncard_image_le h1)).trans h2).trans (Nat.le_mul_of_pos_left _ aux_sym_7167),
    fun W o => ?_⟩
  obtain ⟨y, a, rfl⟩ := l o
  obtain ⟨Z, z, m⟩ := h3 y a
  obtain ⟨B, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := q.aux_sym_110 z a.1 m.1.2
  refine ⟨_, (q.aux_sym_5702 (q.aux_sym_1352 z aux_sym_8407 aux_sym_6691)).2, ⟨o.1, aux_subset_lem_170 aux_sym_5404⟩, fun Y c d => ?_⟩
  obtain ⟨u, u1, aux_sym_8753, aux_sym_10939, rfl⟩ := aux_sym_9087 Y c.1 d c.2
  exact aux_subset_lem_170 (m.2 ⟨u1, aux_sym_10939⟩ aux_sym_8753)⟩
theorem aux_decl_44 (h : aux_sym_3506 C' S' K' F) : aux_sym_3506 C S K fun δ => 2 ^ T.card * (T.card * F (j * δ)) := fun V v => ⟨q.c.aux_sym_3549 v, fun δ k => by
  classical
  have H := fun B l n => have := (q.aux_sym_5702 (q.aux_sym_1352 (B := B) k l n)).2; (h _ (q.c'.aux_sym_5653 this)).2 _ this
  have a : ∀ W, AuxNs231 C S V W → ∃ B ⊆ T, B.Nonempty ∧ AuxNs231 C' S' (aux_sym_6407 Λ (⋂₀ ((· • V) '' (B : Set G)))) (aux_sym_6407 Λ W) := fun W o => by
    obtain ⟨B, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := q.aux_sym_110 k o.1 o.2.1
    refine ⟨B, aux_sym_8407, aux_sym_6691, q.sbo o.1, aux_subset_lem_170 aux_sym_5404, fun Y c d e => ?_⟩
    obtain ⟨u, u1, aux_sym_8753, aux_sym_10939, rfl⟩ := aux_sym_9087 Y c d.1 e
    rw [q.aux_lem_29336 o.1, q.aux_lem_29336 u1]
    exact o.2.2 u u1 ⟨aux_sym_8753, fun z => d.2 (aux_subset_lem_170 z)⟩ aux_sym_10939
  choose! f f1 f2 using fun W => q.aux_sym_158 (W := W)
  choose! s hs using fun B l n => (H B l n).1.exists_finset_coe
  have l : {W | AuxNs231 C S V W} ⊆ (T.powerset.filter (·.Nonempty)).biUnion fun B => T.image₂ (fun t W => t • f W) (s B) := fun W o => by
    obtain ⟨B, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := a W o
    obtain ⟨t, m, e⟩ := q.aux_sym_10991 o.1 (f1 _ aux_sym_5404.1).1 (aux_subset_lem_210.trans_eq (f2 _ aux_sym_5404.1).symm)
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨B, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 aux_sym_8407, aux_sym_6691⟩, Finset.mem_image₂.2 ⟨t, m, _,
      (hs B aux_sym_8407 aux_sym_6691).ge aux_sym_5404, (q.inj (q.aux_lem_3552 (q.t t m) (f1 _ aux_sym_5404.1)) o.1.1 e ((aux_sym_2610 (q.t t m)).trans (f2 _ aux_sym_5404.1)).subset).antisymm e⟩⟩)
  refine ⟨(Finset.finite_toSet _).subset l, ((ncard_le_ncard l).trans_eq (ncard_coe_finset _)).trans ((Finset.card_biUnion_le_card_mul _ _ _ fun B m =>
    (Finset.card_image₂_le _ _ _).trans (Nat.mul_le_mul_left _ ?_)).trans (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans_eq
      (Finset.card_powerset T)))), fun W o => ?_⟩
  · rw [Finset.mem_filter, Finset.mem_powerset] at m
    rw [← ncard_coe_finset, hs B m.1 m.2]
    exact (H B m.1 m.2).2.1
  obtain ⟨B, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := a W o
  obtain ⟨Z, z, m⟩ := (H B aux_sym_8407 aux_sym_6691).2.2 _ aux_sym_5404
  exact ⟨Z, q.c.km ((Nat.le_mul_of_pos_left _ (aux_sym_6691.mono aux_sym_8407).card_pos).trans (Nat.le_mul_of_pos_left _ (by positivity))) (q.aux_sym_2730 z),
    ⟨o.1, aux_subset_lem_210.trans m.1.2⟩, fun Y c d => q.inj c.1 o.1.1 d (m.2 ⟨q.sbo c.1, (aux_subset_lem_170 c.2).trans (q.inv (q.c'.aux_sym_5653 z))⟩ (aux_subset_lem_170 d))⟩⟩
end aux_sym_3604

theorem aux_sym_216 {H Γ Λ : Subgroup G} {T T' : Finset G} (h : ∀ γ ∈ H, ∃ t ∈ T, t⁻¹ * γ ∈ Γ) (h' : ∀ γ ∈ H, ∃ t ∈ T', t⁻¹ * γ ∈ Λ) :
    ∃ (N : Subgroup G) (U : Finset G), N ≤ Γ ∧ N ≤ Λ ∧ (∀ γ ∈ H, ∀ β ∈ N, γ * β * γ⁻¹ ∈ N) ∧ U.card ≤ (T.card * T'.card).factorial ∧
      ∀ γ ∈ H, ∃ t ∈ U, t⁻¹ * γ ∈ N := by
  classical
  let P := (Γ ⊓ Λ).subgroupOf H
  choose! r r1 r2 using h
  choose! r' h_step_2610 h_step_5276 using h'
  have i : Function.Injective fun x : H ⧸ P => ((⟨_, r1 _ x.out.2⟩, ⟨_, h_step_2610 _ x.out.2⟩) : T × T') := fun x y e => by
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at e
    rw [← x.out_eq', ← y.out_eq', QuotientGroup.eq]
    exact ⟨by simpa [e.1, mul_assoc] using mul_mem (inv_mem (r2 _ x.out.2)) (r2 _ y.out.2),
      by simpa [e.2, mul_assoc] using mul_mem (inv_mem (h_step_5276 _ x.out.2)) (h_step_5276 _ y.out.2)⟩
  have := Fintype.ofInjective _ i
  let φ := MulAction.toPermHom H (H ⧸ P)
  have l : φ.ker.map H.subtype ≤ Γ ⊓ Λ := Subgroup.map_le_iff_le_comap.2 (P.normalCore_eq_ker ▸ P.normalCore_le)
  refine ⟨_, Finset.univ.image fun σ => (Function.invFun φ σ).1, l.trans inf_le_left, l.trans inf_le_right, ?_, Finset.card_image_le.trans ?_,
    fun γ g => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (φ ⟨γ, g⟩)), (Function.invFun φ (φ ⟨γ, g⟩))⁻¹ * ⟨γ, g⟩, ?_, rfl⟩⟩
  · rintro γ g _ ⟨β, b, rfl⟩
    exact ⟨_, φ.normal_ker.conj_mem β b ⟨γ, g⟩, rfl⟩
  · rw [Finset.card_univ, Fintype.card_perm]
    exact Nat.factorial_le (by simpa using Fintype.card_le_of_injective _ i)
  · show φ _ = 1
    rw [map_mul, map_inv, Function.invFun_eq (f := φ) ⟨_, rfl⟩, inv_mul_cancel]
end aux_sym_4729.B.aux_sym_6119
