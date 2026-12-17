import Proofs.Finset.SubgroupFinsetCard3

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.B.aux_sym_6119
open Set Pointwise
variable {G A ι : Type} [Group G] {Λ Γ H : Subgroup G} {T T' : Finset G} {j j' δ m : ℕ}

theorem card_le_lem_244 (h : ∀ γ ∈ Λ, ∃ t ∈ T, t⁻¹ * γ ∈ Γ) : ∃ (Q : Type) (_ : Fintype Q) (o : Q → G), Fintype.card Q ≤ T.card ∧
    (Γ.subgroupOf Λ).index = Fintype.card Q ∧ (∀ q, o q ∈ Λ) ∧ (∀ μ ∈ Λ, ∃ q, (o q)⁻¹ * μ ∈ Γ) ∧ ∀ q q', (o q)⁻¹ * o q' ∈ Γ → q = q' := by
  have k : ∀ q q' : Λ ⧸ Γ.subgroupOf Λ, (q.out.1)⁻¹ * q'.out.1 ∈ Γ → q = q' := fun q q' e =>
    (QuotientGroup.out_eq' q).symm.trans ((QuotientGroup.eq.2 (by exact e)).trans (QuotientGroup.out_eq' q'))
  choose t t1 t2 using fun q : Λ ⧸ Γ.subgroupOf Λ => h _ q.out.2
  have i : Function.Injective fun q => (⟨t q, t1 q⟩ : T) := fun q q' e => k q q' (by
    have := mul_mem (inv_mem (t2 q)) (t2 q')
    rwa [← show t q = t q' from congrArg Subtype.val e, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this)
  let _ := Fintype.ofInjective _ i
  exact ⟨_, inferInstance, fun q : Λ ⧸ Γ.subgroupOf Λ => q.out.1, (Fintype.card_le_of_injective _ i).trans_eq (Fintype.card_coe T),
    Nat.card_eq_fintype_card, fun q => q.out.2, fun μ u => ⟨QuotientGroup.mk ⟨μ, u⟩, (QuotientGroup.eq.1
      (QuotientGroup.out_eq' (QuotientGroup.mk ⟨μ, u⟩ : Λ ⧸ Γ.subgroupOf Λ)) :)⟩, k⟩
theorem aux_sym_10405 (a : Γ ≤ H) (b : Λ ≤ H) (n : ∀ γ ∈ H, ∀ β ∈ Λ, γ * β * γ⁻¹ ∈ Λ) :
    ∃ P, Γ ≤ P ∧ Λ ≤ P ∧ P ≤ H ∧ ∀ μ ∈ P, ∃ β ∈ Λ, ∃ γ ∈ Γ, μ = β * γ :=
  ⟨⟨⟨⟨{μ | ∃ β ∈ Λ, ∃ γ ∈ Γ, μ = β * γ}, by
      rintro _ _ ⟨β, u, γ, v, rfl⟩ ⟨β', u', γ', v', rfl⟩
      exact ⟨_, mul_mem u (n γ (a v) β' u'), _, mul_mem v v', by group⟩⟩, 1, one_mem _, 1, one_mem _, (one_mul 1).symm⟩, by
      rintro _ ⟨β, u, γ, v, rfl⟩
      exact ⟨_, n _ (a (inv_mem v)) _ (inv_mem u), _, inv_mem v, by group⟩⟩,
    fun γ v => ⟨1, one_mem _, γ, v, (one_mul γ).symm⟩, fun β u => ⟨β, u, 1, one_mem _, (mul_one β).symm⟩, by
      rintro _ ⟨β, u, γ, v, rfl⟩
      exact mul_mem (b u) (a v), fun _ => id⟩
def finsetIUnionIInterDef [Fintype ι] (f : ι → Set A) (m : ℕ) : Set A := ⋃ B ∈ (Finset.univ : Finset ι).powersetCard m, ⋂₀ (f '' (B : Set ι))
theorem finset_card_iff_lem_8 [Fintype ι] {f : ι → Set A} {x : A} : x ∈ finsetIUnionIInterDef f m ↔ ∃ B : Finset ι, B.card = m ∧ ∀ i ∈ B, x ∈ f i := by simp [finsetIUnionIInterDef]
theorem aux_mem_lem_1916 [Fintype ι] {f : ι → Set A} {x x' : A} (R : ι → ι → Prop) (a : ∀ i, x ∈ f i → ∃ i', R i i' ∧ x' ∈ f i')
    (b : ∀ i₁ i₂ i', R i₁ i' → R i₂ i' → i₁ = i₂) (h : x ∈ finsetIUnionIInterDef f m) : x' ∈ finsetIUnionIInterDef f m := by
  classical
  obtain ⟨B, rfl, k⟩ := finset_card_iff_lem_8.1 h
  choose! φ p q using a
  exact finset_card_iff_lem_8.2 ⟨B.image φ, Finset.card_image_of_injOn fun i u i' v e => b _ _ _ (p i (k i u)) (e ▸ p i' (k i' v)),
    Finset.forall_mem_image.2 fun i u => q i (k i u)⟩
variable [MulAction G A] {C C' C₁ S S' S₁ : Set A → Prop} {K K' K₁ : ℕ → Set A → Prop} {V W Y Z y : Set A}
theorem aux_lem_18765 (l : Γ ≤ Λ) : aux_sym_6407 Γ W ⊆ aux_sym_6407 Λ W := fun _ ⟨γ, a, b⟩ => ⟨γ, l a, b⟩
namespace aux_sym_3604
variable (q : aux_sym_3604 Λ T j C C' S S' K K')
include q
theorem i_union_mem_of_finset_lem (s : Finset ι) {f : ι → Set A} (h : ∀ i ∈ s, C (f i)) :
    C (⋃ i ∈ s, f i) ∧ ∀ W, aux_sym_5898 C W → W ⊆ ⋃ i ∈ s, f i → ∃ i ∈ s, W ⊆ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using q.emp, fun W w l => absurd (by simpa using l) w.2.1.ne_empty⟩
  | insert a s _ i =>
    obtain ⟨c, k⟩ := i fun i m => h i (Finset.mem_insert_of_mem m)
    have m := Finset.mem_insert_self a s
    rw [Finset.set_biUnion_insert]
    exact ⟨q.un _ _ (h a m) c, fun W w l => (w.2.2 _ _ (h a m) c l).elim (fun l => ⟨a, m, l⟩) fun l =>
      (k W w l).imp fun _ u => ⟨Finset.mem_insert_of_mem u.1, u.2⟩⟩
theorem aux_lem_586 (w : aux_sym_5898 C y) (c : aux_sym_5898 C' Y) (l : y ⊆ Y) : ∃ u, aux_sym_5898 C u ∧ y ⊆ u ∧ aux_sym_6407 Λ u = Y := by
  obtain ⟨u, a, rfl⟩ := q.aux_sym_158 c
  obtain ⟨t, m, g⟩ := q.aux_sym_10991 w a.1 l
  exact ⟨_, q.aux_lem_3552 (q.t t m) a, g, aux_sym_2610 (q.t t m)⟩
theorem aux_sym_79 (w : aux_sym_5898 C y) (c : aux_sym_5898 C Y) (e : aux_sym_6407 Λ y = aux_sym_6407 Λ Y) : ∃ t ∈ T, y = t • Y := (q.aux_sym_10991 w c.1 (aux_subset_lem_210.trans_eq e)).imp fun t k =>
  ⟨k.1, k.2.antisymm (q.inj (q.aux_lem_3552 (q.t t k.1) c) w.1 k.2 ((aux_sym_2610 (q.t t k.1)).trans e.symm).subset)⟩
theorem lift (v : C' V) (o : AuxNs231 C' S' V W) : ∃ y, AuxNs231 C S V y ∧ aux_sym_6407 Λ y = W := by
  obtain ⟨y, a, rfl⟩ := q.aux_sym_158 o.1
  exact ⟨y, ⟨a, aux_subset_lem_210.trans o.2.1, fun W' b c d => q.aux_lem_29336 a ▸ q.aux_lem_29336 b ▸ o.2.2 _ (q.sbo b) (q.aux_sym_117 b a.1 c) ((aux_subset_lem_170 d).trans (q.inv v))⟩, rfl⟩
theorem aux_sym_218 (w : aux_sym_5898 C y) (l : IsLeast {Y | S Y ∧ y ⊆ Y} Z) : IsLeast {Y | S' Y ∧ aux_sym_6407 Λ y ⊆ Y} (aux_sym_6407 Λ Z) :=
  ⟨⟨(q.sp _).2 ⟨_, l.1.1, rfl⟩, aux_subset_lem_170 l.1.2⟩, fun Y ⟨a, b⟩ => by
    obtain ⟨Y₀, c, rfl⟩ := (q.sp _).1 a
    obtain ⟨t, h, g⟩ := q.aux_sym_10991 w (q.aux_sym_6198 c).1 (aux_subset_lem_210.trans b)
    exact (aux_subset_lem_170 (l.2 ⟨(q.aux_sym_6198 c).2 t (q.t t h), g⟩)).trans_eq (aux_sym_2610 (q.t t h))⟩
theorem aux_sym_878 {f : ι → Set A} (k : ∀ i, K δ (f i)) {B : Finset ι} (n : 0 < B.card) : K δ (⋂₀ (f '' (B : Set ι))) :=
  q.aux_sym_5736 ((Finset.card_pos.1 n).to_set.image _) (by rintro _ ⟨i, -, rfl⟩; exact k i)
theorem opt [Fintype ι] {f : ι → Set A} (k : ∀ i, K δ (f i)) (i₀ : ι) (o : AuxNs231 C S (f i₀) y) (v : ∀ m, aux_sym_6407 Λ (finsetIUnionIInterDef f m) ⊆ finsetIUnionIInterDef f m) :
    ∃ m, 0 < m ∧ m ≤ Fintype.card ι ∧ AuxNs231 C' S' (finsetIUnionIInterDef f m) (aux_sym_6407 Λ y) := by
  classical
  obtain ⟨B₀, b₀⟩ : ∃ B₀ : Finset ι, ∀ i, i ∈ B₀ ↔ y ⊆ f i := ⟨Finset.univ.filter (y ⊆ f ·), by simp⟩
  have n := Finset.card_pos.2 ⟨i₀, (b₀ _).2 o.2.1⟩
  refine ⟨B₀.card, n, B₀.card_le_univ, q.sbo o.1, (aux_subset_lem_170 fun x h => finset_card_iff_lem_8.2 ⟨B₀, rfl, fun i m => (b₀ i).1 m h⟩).trans (v _),
    fun Y c d e => ?_⟩
  obtain ⟨u, u1, g, rfl⟩ := q.aux_lem_586 o.1 c (aux_subset_lem_210.trans d.1)
  obtain ⟨B, b, l⟩ := (q.i_union_mem_of_finset_lem _ fun B b => q.c.aux_sym_5653 (q.aux_sym_878 k (n.trans_eq (Finset.mem_powersetCard.1 b).2.symm))).2 _ u1 (aux_subset_lem_210.trans e)
  obtain rfl : B = B₀ := Finset.eq_of_subset_of_card_le (fun i h => (b₀ i).2 (g.trans (l.trans (sInter_subset_of_mem ⟨i, h, rfl⟩))))
    (Finset.mem_powersetCard.1 b).2.ge
  rw [q.aux_lem_29336 o.1, q.aux_lem_29336 u1]
  exact o.2.2 _ u1 ⟨g, fun z => d.2 (aux_subset_lem_170 z)⟩ (l.trans (sInter_subset_of_mem ⟨i₀, (b₀ _).2 o.2.1, rfl⟩))
theorem comp (p : aux_sym_3604 Γ T' j' C C₁ S S₁ K K₁) (w : aux_sym_5898 C y) (le : Γ ≤ Λ) (z : ∀ Y, C₁ Y → Y ⊆ Z → aux_sym_6407 Λ Y ⊆ Z)
    (h : Maximal (fun Y => aux_sym_5898 C' Y ∧ Y ⊆ Z) (aux_sym_6407 Λ y)) : Maximal (fun Y => aux_sym_5898 C₁ Y ∧ Y ⊆ Z) (aux_sym_6407 Γ y) :=
  ⟨⟨p.sbo w, (aux_lem_18765 le).trans h.1.2⟩, fun Y c d => by
    obtain ⟨u, u1, g, rfl⟩ := p.aux_lem_586 w c.1 (aux_subset_lem_210.trans d)
    exact aux_subset_lem_170 (q.inj u1 w.1 g (h.2 ⟨q.sbo u1, (aux_subset_lem_170 aux_subset_lem_210).trans (z _ c.1.1 c.2)⟩ (aux_subset_lem_170 g)))⟩
theorem aux_sym_4293 {𝒪 : Set (Set A)} {U : ℕ → Set A} {c ω : ℕ}
    (a : ∀ W ∈ 𝒪, ∃ y, aux_sym_5898 C y ∧ aux_sym_6407 Γ y = W ∧ ∃ m ∈ Finset.Icc 1 c, AuxNs231 C' S' (U m) (aux_sym_6407 Λ y))
    (h : ∀ m ∈ Finset.Icc 1 c, {W | AuxNs231 C' S' (U m) W}.Finite ∧ {W | AuxNs231 C' S' (U m) W}.ncard ≤ ω) :
    𝒪.Finite ∧ 𝒪.ncard ≤ c * (T.card * ω) := by
  classical
  choose! f f1 f2 using fun W => q.aux_sym_158 (W := W)
  choose! s hs using fun m l => (h m l).1.exists_finset_coe
  have l : 𝒪 ⊆ (Finset.Icc 1 c).biUnion fun m => T.image₂ (fun t W => aux_sym_6407 Γ (t • f W)) (s m) := fun W o => by
    obtain ⟨y, w, rfl, m, b, e⟩ := a W o
    obtain ⟨t, u, g⟩ := q.aux_sym_79 w (f1 _ e.1) (f2 _ e.1).symm
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨m, b, Finset.mem_image₂.2 ⟨t, u, _, (hs m b).ge e, congrArg _ g.symm⟩⟩)
  refine ⟨(Finset.finite_toSet _).subset l, ((ncard_le_ncard l).trans_eq (ncard_coe_finset _)).trans
    ((Finset.card_biUnion_le_card_mul _ _ (T.card * ω) fun m b => (Finset.card_image₂_le _ _ _).trans (Nat.mul_le_mul_left _ ?_)).trans_eq
      (by simp))⟩
  rw [← ncard_coe_finset, hs m b]
  exact (h m b).2
end aux_sym_3604
end aux_sym_4729.B.aux_sym_6119
