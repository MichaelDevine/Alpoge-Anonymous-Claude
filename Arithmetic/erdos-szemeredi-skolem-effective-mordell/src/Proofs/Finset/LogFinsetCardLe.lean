module

public import Proofs.Finset.FinsetOptionSumEq
public import Proofs.Topology.FilterLogFinsetEq2
import Proofs.Topology.FilterLogFinset

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs1794
open aux_sym_10314 AuxNs4565
open Flat (aux_sym_9435)

theorem log_finset_le_lem_53 {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (F : Flat)
    {Γ I : Type} [Group Γ] [Fintype I] [DecidableEq I] [MulAction Γ I] [MulAction.IsPretransitive Γ I]
    (ρ : ∀ v, Γ →* Equiv.Perm (X v)) {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0)
    (hT : ∀ g x, T (fun v => ρ v g (x v)) = T x) {wt : ∀ v, X v → ℝ} (hw : ∀ v g x, wt v (ρ v g x) = wt v x)
    (S : Finset V) (hS : ∀ v ∉ S, ∀ x a, T (Function.update x v a) = T x) (hS' : ∀ v ∉ S, ∀ a, wt v a = 0)
    {u : V} (hu : u ∈ S) (c : ∀ v, X v → I) (hc : ∀ g x, c u (ρ u g x) = g • c u x) (y : V → AuxNs119) (q : V) :
    (auxDef_11793 F.toAuxStruct18 y).auxDef_2674 T wt + ((aux_sym_9435 fun v : (insert q S : Finset V) => y v) - aux_sym_9435 fun v : S => y v) *
      Real.log (Fintype.card I) ≤ (auxDef_11793 F.toAuxStruct18 y).auxDef_2674 (finsetDef_320 {u} q c T) fun v a => wt v a.1 := by
  have aux_sym_3753 {Y : V → Type} {J : Type} (R : (∀ v, Y v) → ℚ) (d : ∀ v, Y v → J) :
      ∀ x, R x ≠ 0 → ∀ v ∈ ({u} : Finset V), ∀ v' ∈ ({u} : Finset V), d v (x v) = d v' (x v') := by
    intro x _ v aux_sym_6589 v' hv'
    rw [mem_singleton.1 aux_sym_6589, mem_singleton.1 hv']
  rw [← le_sub_iff_add_le]
  refine AuxNs2581.aux_le_lem_8511 _ h0 _ fun n τ hτ => ?_
  set b : V → ℝ := fun v => ∑ a, wt v a * τ v a
  have hres : AuxNs451 (aux_decl_365 (fun _ a => a) T n τ) (aux_sym_23 T wt n b) := by
    refine aux_lem_9178 (fun v a => AuxNs1568 a (τ v)) (fun _ a => a) (fun z hz => ?_) fun z hz => (aux_ne_zero_lem_631 hz).1
    rw [aux_sym_760, ite_eq_left hz, aux_sym_23, ite_eq_left fun v => (hz v).sum_lem_2 (wt v)]
  have h_step_26491 := hres.aux_sym_356 hτ
  have : MulAction.IsPretransitive (Fin n → Γ) (Fin n → I) := ⟨fun ω ω' =>
    ⟨fun i => (MulAction.exists_smul_eq Γ (ω i) (ω' i)).choose,
      funext fun i => (MulAction.exists_smul_eq Γ (ω i) (ω' i)).choose_spec⟩⟩
  let ρ' (v : V) : (Fin n → Γ) →* Equiv.Perm (Fin n → X v) :=
    MonoidHom.mk' (fun g => Equiv.piCongrRight fun i => ρ v (g i)) fun g g' => by ext x i; simp
  let c' (v : V) (a : Fin n → X v) (i : Fin n) : I := c v (a i)
  have h1 := log_finset_le_lem_30 F ρ' (aux_sym_23 T wt n b) h_step_26491 (fun g x => by simp [aux_sym_23, aux_sym_9569, ρ', hT, hw]) S
    (fun v aux_sym_6589 x a => ?_) hu c' (fun g x => funext fun i => hc (g i) (x i)) y q
  · have h2 := (auxDef_11793 F.toAuxStruct18 y).le_of_sum_lem_16 ((aux_lem_3499 (singleton_nonempty u) (aux_sym_3753 T c) q).aux_sym_356 h0)
      (fun v a => wt v a.1)
      ((aux_lem_3499 (c := c') (singleton_nonempty u) (aux_sym_3753 _ c') q).aux_sym_356 h_step_26491)
      (fun v a => ∑ i, wt v (a.1 i) = b v) (fun _ a i => (a.1 i, a.2 i))
      (fun z hz => by
        rw [aux_lem_8874]
        simp only [finsetDef_320, aux_sym_23, hz, implies_true, ite_true, c'])
      (fun z hz => (ite_ne_right_iff.1 (ite_ne_right_iff.1 hz).2).1) (w := ∑ v, b v)
      fun z hz => (sum_congr rfl fun v _ => (ite_ne_right_iff.1 (ite_ne_right_iff.1 hz).2).1 v).ge
    have h3 := F.aux_sym_81 hres y
    have h4 : sumDef_80 wt τ = ∑ v, b v := rfl
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h1
    simp only [aux_eq_lem_4486] at h2 ⊢
    linarith
  · have hwt (v' : V) : ∑ i, wt v' (Function.update x v a v' i) = ∑ i, wt v' (x v' i) := by
      by_cases h : v' = v
      · subst h
        simp only [hS' v' aux_sym_6589]
      · rw [Function.update_of_ne h]
    have h_step_38512 (i : Fin n) : T (fun v' => Function.update x v a v' i) = T fun v' => x v' i := by
      rw [← hS v aux_sym_6589 (fun v' => x v' i) (a i)]
      exact congrArg T (funext fun v' => Function.apply_update (fun v' (w : Fin n → X v') => w i) x v a v')
    simp only [aux_sym_23, aux_sym_9569, hwt, h_step_38512]

variable (F : Flat) (a : aux_sym_10314) {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (v₀ : a.V) (c : a.X v₀ → M)
  (q : Q → AuxNs119)

open Classical in
def finsetDef_224 (D : Finset Q) (z : ∀ v, (a.aux_sym_5038 v₀ c q).X v) : ℚ :=
  if ∀ p ∈ D, z (.inr p) = c (z (.inl v₀)) then a.T fun v => z (.inl v) else 0

def aux_sym_9061 (S : Finset a.V) (D : Finset Q) : Finset (a.aux_sym_5038 v₀ c q).V := S.disjSum D

theorem aux_eq_lem_10015 (z : ∀ v, (a.aux_sym_5038 v₀ c q).X v) : (a.aux_sym_5038 v₀ c q).aux_decl_350 z = a.aux_decl_350 fun v => z (.inl v) := by
  have : (a.aux_sym_5038 v₀ c q).aux_decl_350 z = ∑ v : a.V ⊕ Q, (a.aux_sym_5038 v₀ c q).wt v (z v) + a.aux_sym_6643 := rfl
  rw [this, Fintype.sum_sum_type]
  exact congrArg (· + a.aux_sym_6643) ((congrArg _ sum_const_zero).trans (add_zero _))

theorem aux_eq_lem_6609 : finsetDef_224 a v₀ c q univ = (a.aux_sym_5038 v₀ c q).T := by
  classical
  funext z
  exact if_congr ⟨fun h p => h p (mem_univ p), fun h p _ => h p⟩ rfl rfl

open Classical in
theorem eq_of_finset_lem_149 (D : Finset Q) (p : Q) (z : ∀ v, (a.aux_sym_5038 v₀ c q).X v) : finsetDef_224 a v₀ c q (insert p D) z =
    if z (.inr p) = c (z (.inl v₀)) then finsetDef_224 a v₀ c q D z else 0 :=
  (if_congr (forall_mem_insert ..) rfl rfl).trans (ite_and ..)

theorem eq_of_finset_lem_97 (S : Finset a.V) (D : Finset Q) (p : Q) :
    aux_sym_9061 a v₀ c q S (insert p D) = insert (.inr p) (aux_sym_9061 a v₀ c q S D) := by
  ext (v | v)
  · exact inl_mem_disjSum.trans ⟨fun h => mem_insert_of_mem (inl_mem_disjSum.2 h),
      fun h => (mem_insert.1 h).elim (fun h => nomatch h) inl_mem_disjSum.1⟩
  · exact inr_mem_disjSum.trans (mem_insert.trans <| Iff.symm <| mem_insert.trans <|
      or_congr Sum.inr_injective.eq_iff inr_mem_disjSum)

theorem eq_of_finset_lem_21 (S : Finset a.V) :
    (aux_sym_9435 fun v : aux_sym_9061 a v₀ c q S ∅ => (a.aux_sym_5038 v₀ c q).y v) = aux_sym_9435 fun v : S => a.y v := by
  refine aux_eq_lem_2359 _ _ (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨⟨v | v, aux_sym_6589⟩, rfl⟩
    · exact ⟨⟨v, inl_mem_disjSum.1 aux_sym_6589⟩, rfl⟩
    · exact absurd (inr_mem_disjSum.1 aux_sym_6589) (notMem_empty v)
  · rintro _ ⟨v, rfl⟩
    exact ⟨⟨.inl v, inl_mem_disjSum.2 v.2⟩, rfl⟩

theorem of_finset_lem_189 (S : Finset a.V) :
    (aux_sym_9435 fun v : aux_sym_9061 a v₀ c q S univ => (a.aux_sym_5038 v₀ c q).y v) = aux_sym_9435 (Sum.elim (fun v : S => a.y v) q) := by
  refine aux_eq_lem_2359 _ _ (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨⟨v | v, aux_sym_6589⟩, rfl⟩
    · exact ⟨.inl ⟨v, inl_mem_disjSum.1 aux_sym_6589⟩, rfl⟩
    · exact ⟨.inr v, rfl⟩
  · rintro _ ⟨v | v, rfl⟩
    · exact ⟨⟨.inl v, inl_mem_disjSum.2 v.2⟩, rfl⟩
    · exact ⟨⟨.inr v, inr_mem_disjSum.2 (mem_univ v)⟩, rfl⟩

theorem of_finset_lem_195 (D : Finset Q) (m₀ : ∀ p ∉ D, M) :
    a.AuxNs57 ((a.aux_sym_5038 v₀ c q).auxDef_7188 (finsetDef_224 a v₀ c q D)) := by
  classical
  refine AuxNs57.aux_lem_14324 ⟨a.V ⊕ Q, Sum.elim a.y q, .inl, id, fun _ => rfl, fun _ => rfl,
    Sum.rec (fun v x x' => x' (.inl v) = x v) fun p _ x' => ∀ hp : p ∉ D, x' (.inr p) = m₀ p hp, ?_⟩
    (fun x x' hx' hA => ?_) (fun x x₁ x₂ h₁ h₂ hA₁ hA₂ => ?_) fun x hx => ?_
  · rintro (v | p) x₁ x₂ x₁' x₂' h h'
    · exact congrArg₂ Eq (h' _ rfl) (h _ rfl)
    · exact congrArg (fun m : M => ∀ hp : p ∉ D, m = m₀ p hp) (h' _ rfl)
  · obtain rfl : (fun v => x' (.inl v)) = x := funext fun v => hA (.inl v)
    exact ⟨(ite_eq_left (ite_ne_right_iff.1 hx').1).symm, (aux_eq_lem_10015 a v₀ c q x').ge⟩
  · funext o
    rcases o with v | p
    · exact (hA₁ (.inl v)).trans (hA₂ (.inl v)).symm
    · by_cases hp : p ∈ D
      · exact ((ite_ne_right_iff.1 h₁).1 p hp).trans <| Eq.trans
          (congrArg c ((hA₁ (.inl v₀)).trans (hA₂ (.inl v₀)).symm)) ((ite_ne_right_iff.1 h₂).1 p hp).symm
      · exact (hA₁ (.inr p) hp).trans (hA₂ (.inr p) hp).symm
  · refine ⟨Sum.rec x fun p => if hp : p ∈ D then c (x v₀) else m₀ p hp,
      ite_ne_right_iff.2 ⟨fun p hp => dite_eq_left hp, hx⟩, ?_⟩
    rintro (v | p)
    · exact rfl
    · exact fun hp => dite_eq_right hp

theorem ne_zero_of_finset_lem_5 (h0 : a.T ≠ 0) (D : Finset Q) : finsetDef_224 a v₀ c q D ≠ 0 :=
  let ⟨x, _⟩ := Function.ne_iff.1 h0
  AuxNs57.aux_sym_356 (of_finset_lem_195 a v₀ c q D fun _ _ => c (x v₀)) h0

theorem aux_lem_18141 : a.AuxNs57 (a.aux_sym_5038 v₀ c q) := by
  have := of_finset_lem_195 a v₀ c q univ fun p hp => absurd (mem_univ p) hp
  rwa [aux_eq_lem_6609] at this

theorem aux_lem_32881 : ((a.aux_sym_5038 v₀ c q).auxDef_7188 (finsetDef_224 a v₀ c q ∅)).AuxNs57 a :=
  AuxNs57.aux_lem_31278 (a := (a.aux_sym_5038 v₀ c q).auxDef_7188 (finsetDef_224 a v₀ c q ∅)) Sum.inl (fun _ => rfl) (fun _ _ => True)
    (fun _ x => x) (fun _ _ => ite_eq_left (by simp)) (fun _ _ _ => trivial) fun z _ => (aux_eq_lem_10015 a v₀ c q z).le

def finsetDef_244 (D : Finset Q) : ℝ := ((a.aux_sym_5038 v₀ c q).auxDef_7188 (finsetDef_224 a v₀ c q D)).aux_sym_9299 F

theorem aux_eq_lem_2517 (h0 : a.T ≠ 0) : finsetDef_244 F a v₀ c q ∅ = a.aux_sym_9299 F :=
  let ⟨x, _⟩ := Function.ne_iff.1 h0
  le_antisymm (AuxNs57.aux_le_lem_319 F (aux_lem_32881 a v₀ c q) (ne_zero_of_finset_lem_5 a v₀ c q h0 ∅))
    (AuxNs57.aux_le_lem_319 F (of_finset_lem_195 a v₀ c q ∅ fun _ _ => c (x v₀)) h0)

theorem aux_eq_lem_2054 : finsetDef_244 F a v₀ c q univ = (a.aux_sym_5038 v₀ c q).aux_sym_9299 F := by
  rw [finsetDef_244, aux_eq_lem_6609]
  rfl

variable (c : ∀ v, a.X v → M)

def auxDef_15 : ∀ v, (a.aux_sym_5038 v₀ (c v₀) q).X v → M := Sum.rec c fun _ m => m

theorem log_card_le_of_finset_lem_28 (h0 : a.T ≠ 0) (S : Finset a.V) (hc : ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v))
    (h₀ : v₀ ∈ S) (D : Finset Q) (p : Q) : finsetDef_244 F a v₀ (c v₀) q (insert p D) ≤ finsetDef_244 F a v₀ (c v₀) q D +
      ((aux_sym_9435 fun v : aux_sym_9061 a v₀ (c v₀) q S (insert p D) => (a.aux_sym_5038 v₀ (c v₀) q).y v) -
        aux_sym_9435 fun v : aux_sym_9061 a v₀ (c v₀) q S D => (a.aux_sym_5038 v₀ (c v₀) q).y v) * Real.log (Fintype.card M) := by
  classical
  have hv₀ : Sum.inl v₀ ∈ aux_sym_9061 a v₀ (c v₀) q S D := inl_mem_disjSum.2 h₀
  have aux_sym_9320 (z) (hz : finsetDef_224 a v₀ (c v₀) q D z ≠ 0) :
      ∀ u ∈ aux_sym_9061 a v₀ (c v₀) q S D, auxDef_15 a v₀ q c u (z u) = c v₀ (z (.inl v₀)) := by
    rintro (u | u) hu
    · exact hc _ (ite_ne_right_iff.1 hz).2 u (inl_mem_disjSum.1 hu) v₀ h₀
    · exact (ite_ne_right_iff.1 hz).1 u (inr_mem_disjSum.1 hu)
  have h1 := log_finset_le_lem_59 F.toAuxStruct18 (ne_zero_of_finset_lem_5 a v₀ (c v₀) q h0 D) (a.aux_sym_5038 v₀ (c v₀) q).y (a.aux_sym_5038 v₀ (c v₀) q).wt
    _ ⟨_, hv₀⟩ (auxDef_15 a v₀ q c) (fun z hz u hu v aux_sym_6589 => (aux_sym_9320 z hz u hu).trans (aux_sym_9320 z hz v aux_sym_6589).symm) (.inr p)
  have h2 := (auxDef_11793 F.toAuxStruct18 (a.aux_sym_5038 v₀ (c v₀) q).y).aux_le_lem_5154
    (T := finsetDef_320 (aux_sym_9061 a v₀ (c v₀) q S D) (.inr p) (auxDef_15 a v₀ q c) (finsetDef_224 a v₀ (c v₀) q D))
    (fun v x => (x, auxDef_15 a v₀ q c v x)) (fun z => ?_) (ne_zero_of_finset_lem_5 a v₀ (c v₀) q h0 (insert p D))
    (ws := (a.aux_sym_5038 v₀ (c v₀) q).wt) (wt := fun v x => (a.aux_sym_5038 v₀ (c v₀) q).wt v x.1) fun _ _ => le_rfl
  · rw [aux_eq_lem_6618, aux_eq_lem_6618, ← eq_of_finset_lem_97] at h1
    exact (add_le_add_left (h2.trans h1) a.aux_sym_6643).trans_eq (add_right_comm ..)
  · rw [eq_of_finset_lem_149]
    by_cases hz : finsetDef_224 a v₀ (c v₀) q D z = 0
    · simp only [finsetDef_320, hz, ite_self]
    · exact if_congr ⟨fun h u hu => (aux_sym_9320 z hz u hu).trans h.symm, fun h => (h _ hv₀).symm⟩ rfl rfl

theorem log_card_le_of_finset_lem_4 (h0 : a.T ≠ 0) (S : Finset a.V) (hc : ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v))
    (h₀ : v₀ ∈ S) : (a.aux_sym_5038 v₀ (c v₀) q).aux_sym_9299 F ≤ a.aux_sym_9299 F +
      (aux_sym_9435 (Sum.elim (fun v : S => a.y v) q) - aux_sym_9435 fun v : S => a.y v) * Real.log (Fintype.card M) := by
  have key (D : Finset Q) : finsetDef_244 F a v₀ (c v₀) q D ≤ a.aux_sym_9299 F +
      ((aux_sym_9435 fun v : aux_sym_9061 a v₀ (c v₀) q S D => (a.aux_sym_5038 v₀ (c v₀) q).y v) - aux_sym_9435 fun v : S => a.y v) *
        Real.log (Fintype.card M) := by
    induction D using Finset.induction_on with
    | empty => rw [aux_eq_lem_2517 F a v₀ _ q h0, eq_of_finset_lem_21, sub_self, zero_mul, add_zero]
    | insert p D _ ih => linarith [log_card_le_of_finset_lem_28 F a v₀ q c h0 S hc h₀ D p]
  simpa only [aux_eq_lem_2054, of_finset_lem_189] using key univ

section
variable {Γ : Type} [Group Γ] [MulAction Γ M] [MulAction.IsPretransitive Γ M] (ρ : ∀ v, Γ →* Equiv.Perm (a.X v))
  (h0 : a.T ≠ 0) (hT : ∀ g x, a.T (fun v => ρ v g (x v)) = a.T x) (hw : ∀ v g x, a.wt v (ρ v g x) = a.wt v x)
  (hc : ∀ g x, c v₀ (ρ v₀ g x) = g • c v₀ x)
include h0 hT hw hc

theorem log_card_le_of_finset_lem_10 (D : Finset Q) {p : Q} (hp : p ∉ D) : finsetDef_244 F a v₀ (c v₀) q D +
    ((aux_sym_9435 fun v : aux_sym_9061 a v₀ (c v₀) q univ (insert p D) => (a.aux_sym_5038 v₀ (c v₀) q).y v) -
      aux_sym_9435 fun v : aux_sym_9061 a v₀ (c v₀) q univ D => (a.aux_sym_5038 v₀ (c v₀) q).y v) * Real.log (Fintype.card M) ≤
    finsetDef_244 F a v₀ (c v₀) q (insert p D) := by
  classical
  have hoff : ∀ v ∉ aux_sym_9061 a v₀ (c v₀) q univ D, ∃ p' ∉ D, v = .inr p' := by
    rintro (v | v) aux_sym_6589
    · exact absurd (inl_mem_disjSum.2 (mem_univ v)) aux_sym_6589
    · exact ⟨v, fun h => aux_sym_6589 (inr_mem_disjSum.2 h), rfl⟩
  have hD := ne_zero_of_finset_lem_5 a v₀ (c v₀) q h0 D
  let ρ' : ∀ v, Γ →* Equiv.Perm ((a.aux_sym_5038 v₀ (c v₀) q).X v) := Sum.rec ρ fun _ => MulAction.toPermHom Γ M
  have h1 := log_finset_le_lem_53 F ρ' hD (fun g z => ?_) (wt := (a.aux_sym_5038 v₀ (c v₀) q).wt)
    (Sum.rec hw fun _ _ _ => rfl) (aux_sym_9061 a v₀ (c v₀) q univ D) (fun v aux_sym_6589 z m => ?_) (fun v aux_sym_6589 m => ?_)
    (inl_mem_disjSum.2 (mem_univ v₀)) (auxDef_15 a v₀ q c) hc (a.aux_sym_5038 v₀ (c v₀) q).y (.inr p)
  · have h2 := (auxDef_11793 F.toAuxStruct18 (a.aux_sym_5038 v₀ (c v₀) q).y).aux_le_lem_5154 (X := fun v => (a.aux_sym_5038 v₀ (c v₀) q).X v × M)
      (S := finsetDef_320 {.inl v₀} (.inr p) (auxDef_15 a v₀ q c) (finsetDef_224 a v₀ (c v₀) q D))
      (T := finsetDef_224 a v₀ (c v₀) q (insert p D))
      (Sum.rec (fun _ x => x.1) fun p' x => if p' = p then x.2 else x.1) (fun z => ?_)
      ((aux_lem_3499 (singleton_nonempty _) (fun x _ v aux_sym_6589 v' hv' => by
        rw [mem_singleton.1 aux_sym_6589, mem_singleton.1 hv']) _).aux_sym_356 hD)
      (ws := fun v x => (a.aux_sym_5038 v₀ (c v₀) q).wt v x.1) (wt := (a.aux_sym_5038 v₀ (c v₀) q).wt)
      (Sum.rec (fun _ _ => le_rfl) fun _ _ => le_rfl)
    · rw [← eq_of_finset_lem_97] at h1
      exact (add_right_comm ..).trans_le (add_le_add_left (h1.trans h2) a.aux_sym_6643)
    · rw [eq_of_finset_lem_149]
      refine if_congr ?_ (if_congr (forall₂_congr fun p' hp' => Eq.congr_left ?_) rfl rfl) rfl
      · exact (forall_congr' fun u => imp_congr_left mem_singleton).trans <| forall_eq.trans <|
          eq_comm.trans (Eq.congr_left (ite_eq_left rfl).symm)
      · exact (ite_eq_right (ne_of_mem_of_not_mem hp' hp)).symm
  · refine if_congr (forall₂_congr fun p' _ => ?_) (hT g _) rfl
    exact (Eq.congr_right (hc g _)).trans (smul_left_cancel_iff g)
  · obtain ⟨p', hp', rfl⟩ := hoff v aux_sym_6589
    refine if_congr (forall₂_congr fun p'' hp'' => Eq.congr ?_ ?_) (congrArg a.T (funext fun v => ?_)) rfl
    · exact Function.update_of_ne (Sum.inr_injective.ne (ne_of_mem_of_not_mem hp'' hp')) ..
    · exact congrArg _ (Function.update_of_ne Sum.inl_ne_inr ..)
    · exact Function.update_of_ne Sum.inl_ne_inr ..
  · obtain ⟨p', -, rfl⟩ := hoff v aux_sym_6589
    rfl

theorem log_card_le_lem_37 : a.aux_sym_9299 F + (aux_sym_9435 (Sum.elim a.y q) - aux_sym_9435 a.y) * Real.log (Fintype.card M) ≤
    (a.aux_sym_5038 v₀ (c v₀) q).aux_sym_9299 F := by
  have e₀ : (aux_sym_9435 fun v : (univ : Finset a.V) => a.y v) = aux_sym_9435 a.y :=
    aux_eq_lem_2359 _ _ (by ext; simp)
  have e₁ : aux_sym_9435 (Sum.elim (fun v : (univ : Finset a.V) => a.y v) q) = aux_sym_9435 (Sum.elim a.y q) :=
    aux_eq_lem_2359 _ _ (by ext; simp)
  have key (D : Finset Q) : a.aux_sym_9299 F +
      ((aux_sym_9435 fun v : aux_sym_9061 a v₀ (c v₀) q univ D => (a.aux_sym_5038 v₀ (c v₀) q).y v) - aux_sym_9435 a.y) *
        Real.log (Fintype.card M) ≤ finsetDef_244 F a v₀ (c v₀) q D := by
    induction D using Finset.induction_on with
    | empty => rw [aux_eq_lem_2517 F a v₀ _ q h0, eq_of_finset_lem_21, e₀, sub_self, zero_mul, add_zero]
    | insert p D hp ih => linarith [log_card_le_of_finset_lem_10 F a v₀ q c ρ h0 hT hw hc D hp]
  simpa only [aux_eq_lem_2054, of_finset_lem_189, e₁] using key univ
end

end aux_sym_4249.AuxNs65.AuxNs1794
