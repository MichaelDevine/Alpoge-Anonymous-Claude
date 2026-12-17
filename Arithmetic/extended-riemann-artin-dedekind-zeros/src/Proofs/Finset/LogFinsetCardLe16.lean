module

public import Proofs.Finset.FinsetOptionSumEq4
public import Proofs.Topology.FilterLogFinsetEq5
import Proofs.Topology.FilterLogFinset5

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs1794
open aux_sym_10314 AuxNs4565
open Flat (aux_sym_9435)

theorem log_finset_le_lem_53 {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    (F : Flat) {Γ I : Type} [Group Γ] [Fintype I] [DecidableEq I] [MulAction Γ I]
    [MulAction.IsPretransitive Γ I] (ρ : ∀ v, Γ →* Equiv.Perm (X v)) {T : (∀ v, X v) → ℚ}
    (h0 : T ≠ 0) (hT : ∀ g x, T (fun v => ρ v g (x v)) = T x) {wt : ∀ v, X v → ℝ}
    (hw : ∀ v g x, wt v (ρ v g x) = wt v x) (S : Finset V)
    (hS : ∀ v ∉ S, ∀ x a, T (Function.update x v a) = T x) (hS' : ∀ v ∉ S, ∀ a, wt v a = 0)
    {u : V} (hu : u ∈ S) (c : ∀ v, X v → I) (hc : ∀ g x, c u (ρ u g x) = g • c u x) (y : V → AuxNs119)
    (q : V) : (auxDef_11793 F.toAuxStruct18 y).auxDef_2674 T wt + ((aux_sym_9435 fun v : (insert q S : Finset V) => y v) -
      aux_sym_9435 fun v : S => y v) * Real.log (Fintype.card I) ≤
      (auxDef_11793 F.toAuxStruct18 y).auxDef_2674 (finsetDef_320 {u} q c T) fun v a => wt v a.1 := by
  classical
  rw [← le_sub_iff_add_le]
  refine (auxDef_11793 F.toAuxStruct18 y).aux_le_lem_8511 h0 wt fun n τ hτ => ?_
  set b : V → ℝ := fun v => ∑ l, wt v l * (τ v l : ℝ)
  have h_step_29835 : AuxNs451 (aux_decl_365 (fun _ a => a) T n τ) (aux_sym_23 T wt n b) :=
    aux_lem_9178 (fun v a => AuxNs1568 a (τ v)) (fun _ a => a) (fun x hx => by
      beta_reduce at hx
      have hs : ∀ v, ∑ i, wt v (x v i) = b v := fun v => (hx v).sum_lem_2 (wt v)
      simp [aux_sym_760, aux_sym_23, hx, hs])
      fun x hx => (aux_ne_zero_lem_631 hx).1
  have aux_sym_9176 := h_step_29835.aux_sym_356 hτ
  haveI : MulAction.IsPretransitive (Fin n → Γ) (Fin n → I) :=
    ⟨fun x x' => ⟨_, funext fun i => (MulAction.exists_smul_eq Γ (x i) (x' i)).choose_spec⟩⟩
  have hSn : ∀ v ∉ S, ∀ (x : ∀ v, Fin n → X v) a, aux_sym_23 T wt n b (Function.update x v a) =
      aux_sym_23 T wt n b x := by
    intro v aux_sym_6589 x a
    have hs : ∀ w, ∑ i, wt w (Function.update x v a w i) = ∑ i, wt w (x w i) := fun w => by
      rcases eq_or_ne w v with rfl | h
      · simp [hS' _ aux_sym_6589]
      · rw [Function.update_of_ne h]
    have hp : aux_sym_9569 n T (Function.update x v a) = aux_sym_9569 n T x := prod_congr rfl fun i _ => by
      show T (fun w => Function.update x v a w i) = T fun w => x w i
      rw [show (fun w => Function.update x v a w i) = Function.update (fun w => x w i) v (a i) from
        funext fun w => Function.apply_update (fun w (z : Fin n → X w) => z i) x v a w, hS v aux_sym_6589]
    simp only [aux_sym_23, hs, hp]
  have h2 := log_finset_le_lem_30 F (fun v => MonoidHom.mk' (fun g : Fin n → Γ =>
      Equiv.piCongrRight fun i => ρ v (g i)) fun g g' => by ext; simp [Equiv.Perm.mul_apply])
    (aux_sym_23 T wt n b) aux_sym_9176 (fun g x => by simp [aux_sym_23, aux_sym_9569, hw, hT]) S hSn hu (fun v a i => c v (a i))
    (fun g x => funext fun i => by simp [hc, Pi.smul_apply']) y q
  have hsup : ∀ z, finsetDef_320 {u} q (fun v a i => c v (a i)) (aux_sym_23 T wt n b) z ≠ 0 →
      ∀ v, ∑ i, wt v ((z v).1 i) = b v := fun z hz v => by_contra fun aux_sym_6589 => hz (by
        simp only [finsetDef_320, aux_sym_23]; split_ifs with h1 h2 <;> first | rfl | exact absurd (h2 v) aux_sym_6589)
  have h3 := (auxDef_11793 F.toAuxStruct18 y).le_of_sum_lem_16
    ((aux_lem_3499 (c := c) (singleton_nonempty u) (by simp) q).aux_sym_356 h0) (fun v a => wt v a.1)
    ((aux_lem_3499 (singleton_nonempty u) (by simp) q).aux_sym_356 aux_sym_9176)
    (fun v (z : (Fin n → X v) × (Fin n → I)) => ∑ i, wt v (z.1 i) = b v)
    (fun _ z i => (z.1 i, z.2 i))
    (fun z hz => by
      beta_reduce at hz; rw [aux_lem_8874]; simp [finsetDef_320, aux_sym_23, hz])
    hsup (w := ∑ v, b v) fun z hz => (sum_congr rfl fun v _ => (hsup z hz v).symm).le
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h2
  have h1 := F.toAuxStruct18.aux_sym_81 h_step_29835 y
  simp only [aux_eq_lem_4486] at h3 ⊢
  have h4 : sumDef_80 wt τ = ∑ v, b v := rfl
  linarith

variable (F : Flat) (a : aux_sym_10314) {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (v₀ : a.V)
  (c : a.X v₀ → M)
  (q : Q → AuxNs119)

open Classical in
def finsetDef_224 (D : Finset Q) (z : ∀ v, (a.aux_sym_5038 v₀ c q).X v) : ℚ :=
  if ∀ p ∈ D, z (.inr p) = c (z (.inl v₀)) then a.T fun v => z (.inl v) else 0

def aux_sym_9061 (S : Finset a.V) (D : Finset Q) : Finset (a.aux_sym_5038 v₀ c q).V := S.disjSum D

private theorem eq_of_finset_lem_158 {D : Finset Q} {z : ∀ v, (a.aux_sym_5038 v₀ c q).X v}
    (h : finsetDef_224 a v₀ c q D z ≠ 0) : ∀ p ∈ D, z (.inr p) = c (z (.inl v₀)) :=
  fun p hp => by_contra fun hn => h (by rw [finsetDef_224, if_neg fun h' => hn (h' p hp)])

theorem aux_eq_lem_10015 (z : ∀ v, (a.aux_sym_5038 v₀ c q).X v) :
    (a.aux_sym_5038 v₀ c q).aux_decl_350 z = a.aux_decl_350 fun v => z (.inl v) := by
  unfold aux_sym_10314.aux_decl_350
  congr 1
  exact (Fintype.sum_sum_type _).trans (by simp [aux_sym_10314.aux_sym_5038])

theorem aux_eq_lem_6609 : finsetDef_224 a v₀ c q univ = (a.aux_sym_5038 v₀ c q).T := by
  funext z; simp only [finsetDef_224, aux_sym_10314.aux_sym_5038]; congr 1; simp

open Classical in
theorem eq_of_finset_lem_149 (D : Finset Q) (p : Q) (z : ∀ v, (a.aux_sym_5038 v₀ c q).X v) :
    finsetDef_224 a v₀ c q (insert p D) z =
    if z (.inr p) = c (z (.inl v₀)) then finsetDef_224 a v₀ c q D z else 0 := by
  simp [finsetDef_224, ite_and]

theorem eq_of_finset_lem_97 (S : Finset a.V) (D : Finset Q) (p : Q) :
    aux_sym_9061 a v₀ c q S (insert p D) = insert (.inr p) (aux_sym_9061 a v₀ c q S D) := by
  unfold aux_sym_9061 aux_sym_10314.aux_sym_5038
  ext (v | v) <;> simp

theorem eq_of_finset_lem_21 (S : Finset a.V) :
    (aux_sym_9435 fun v : aux_sym_9061 a v₀ c q S ∅ => (a.aux_sym_5038 v₀ c q).y v) = aux_sym_9435 fun v : S => a.y v :=
  aux_eq_lem_2359 _ _ (by ext; unfold aux_sym_9061 aux_sym_10314.aux_sym_5038; simp [Sum.exists])

theorem of_finset_lem_189 (S : Finset a.V) :
    (aux_sym_9435 fun v : aux_sym_9061 a v₀ c q S univ => (a.aux_sym_5038 v₀ c q).y v) =
      aux_sym_9435 (Sum.elim (fun v : S => a.y v) q) :=
  aux_eq_lem_2359 _ _ (by ext; unfold aux_sym_9061 aux_sym_10314.aux_sym_5038; simp [Sum.exists])

theorem of_finset_lem_195 (D : Finset Q) (m₀ : ∀ p ∉ D, M) :
    a.AuxNs57 ((a.aux_sym_5038 v₀ c q).auxDef_7188 (finsetDef_224 a v₀ c q D)) := by
  refine AuxNs57.aux_lem_14324 ⟨a.V ⊕ Q, Sum.elim a.y q, Sum.inl, id, fun _ => rfl, fun _ => rfl,
    fun z x x' => Sum.elim (fun v => x' (.inl v) = x v)
      (fun p => ∀ hp : p ∉ D, x' (.inr p) = m₀ p hp) z,
    ?_⟩ ?_ ?_ ?_
  · rintro (v | p) x₁ x₂ x₁' x₂' h h'
    · simp [h v rfl, h' (.inl v) rfl]
    · simp [h' (.inr p) rfl]
  · intro x x' h0 hA
    obtain rfl : (fun v => x' (.inl v)) = x := funext fun v => hA (.inl v)
    exact ⟨(if_pos (eq_of_finset_lem_158 a v₀ c q h0)).symm, (aux_eq_lem_10015 a v₀ c q x').ge⟩
  · intro x x₁ x₂ h1 h2 hA1 hA2
    ext (v | p)
    · exact Eq.trans (hA1 (.inl v)) (Eq.symm (hA2 (.inl v)))
    · by_cases hp : p ∈ D
      · rw [eq_of_finset_lem_158 a v₀ c q h1 p hp, eq_of_finset_lem_158 a v₀ c q h2 p hp]
        exact congrArg c (Eq.trans (hA1 (.inl v₀)) (Eq.symm (hA2 (.inl v₀))))
      · exact Eq.trans (hA1 (.inr p) hp) (Eq.symm (hA2 (.inr p) hp))
  · intro x hx
    refine ⟨fun | .inl v => x v | .inr p => if hp : p ∈ D then c (x v₀) else m₀ p hp, ?_, ?_⟩
    · simp only [aux_sym_10314.auxDef_7188]
      rwa [finsetDef_224, if_pos fun p hp => by simp [hp]; rfl]
    · rintro (v | p)
      exacts [rfl, fun hp => dif_neg hp]

theorem ne_zero_of_finset_lem_5 (h0 : a.T ≠ 0) (D : Finset Q) : finsetDef_224 a v₀ c q D ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  refine Function.ne_iff.2 ⟨fun | .inl v => x v | .inr _ => c (x v₀), ?_⟩
  simp [finsetDef_224]
  exact ⟨fun _ _ => rfl, hx⟩

theorem aux_lem_18141 : a.AuxNs57 (a.aux_sym_5038 v₀ c q) := by
  have := of_finset_lem_195 a v₀ c q univ fun p hp => (hp (mem_univ p)).elim
  rwa [aux_eq_lem_6609] at this

def finsetDef_244 (D : Finset Q) : ℝ := ((a.aux_sym_5038 v₀ c q).auxDef_7188 (finsetDef_224 a v₀ c q D)).aux_sym_9299 F

private theorem of_finset_lem_101 (D : Finset Q) : finsetDef_244 F a v₀ c q D =
    (auxDef_11793 F.toAuxStruct18 (a.aux_sym_5038 v₀ c q).y).auxDef_2674 (finsetDef_224 a v₀ c q D) (a.aux_sym_5038 v₀ c q).wt + a.aux_sym_6643 := rfl

theorem aux_eq_lem_2517 (h0 : a.T ≠ 0) : finsetDef_244 F a v₀ c q ∅ = a.aux_sym_9299 F := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  have h1 : ((a.aux_sym_5038 v₀ c q).auxDef_7188 (finsetDef_224 a v₀ c q ∅)).AuxNs57 a :=
    AuxNs57.aux_lem_31278 Sum.inl (fun _ => rfl) (fun _ _ => True) (fun _ x => x)
      (fun z _ => if_pos (by simp))
      (fun _ _ _ => trivial) fun z _ => (aux_eq_lem_10015 a v₀ c q z).le
  exact le_antisymm (AuxNs57.aux_le_lem_319 F h1 (ne_zero_of_finset_lem_5 a v₀ c q h0 ∅))
    (AuxNs57.aux_le_lem_319 F (of_finset_lem_195 a v₀ c q ∅ fun _ _ => c (x v₀)) h0)

theorem aux_eq_lem_2054 : finsetDef_244 F a v₀ c q univ = (a.aux_sym_5038 v₀ c q).aux_sym_9299 F := by
  rw [finsetDef_244, aux_eq_lem_6609]; rfl

variable (c : ∀ v, a.X v → M)

def auxDef_15 : ∀ v, (a.aux_sym_5038 v₀ (c v₀) q).X v → M := Sum.rec c fun _ m => m

theorem log_card_le_of_finset_lem_28 (h0 : a.T ≠ 0) (S : Finset a.V)
    (hc : ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v))
    (h₀ : v₀ ∈ S) (D : Finset Q) (p : Q) :
    finsetDef_244 F a v₀ (c v₀) q (insert p D) ≤ finsetDef_244 F a v₀ (c v₀) q D +
      ((aux_sym_9435 fun v : aux_sym_9061 a v₀ (c v₀) q S (insert p D) => (a.aux_sym_5038 v₀ (c v₀) q).y v) -
        aux_sym_9435 fun v : aux_sym_9061 a v₀ (c v₀) q S D => (a.aux_sym_5038 v₀ (c v₀) q).y v) *
        Real.log (Fintype.card M) := by
  classical
  have h_step_31698 : ∀ z, finsetDef_224 a v₀ (c v₀) q D z ≠ 0 → ∀ u ∈ aux_sym_9061 a v₀ (c v₀) q S D,
      auxDef_15 a v₀ q c u (z u) = c v₀ (z (.inl v₀)) := by
    rintro z hz (v | p') hu
    · exact hc (fun v => z (.inl v)) (fun h' => hz (by rw [finsetDef_224, h', ite_self]))
        v (inl_mem_disjSum.1 hu) v₀ h₀
    · exact eq_of_finset_lem_158 a v₀ (c v₀) q hz p' (inr_mem_disjSum.1 hu)
  have hf : ∀ z, finsetDef_224 a v₀ (c v₀) q (insert p D) z = finsetDef_320 (aux_sym_9061 a v₀ (c v₀) q S D) (.inr p)
      (auxDef_15 a v₀ q c) (finsetDef_224 a v₀ (c v₀) q D) fun v => (z v, auxDef_15 a v₀ q c v (z v)) := by
    intro z
    simp only [eq_of_finset_lem_149, finsetDef_320]
    split_ifs with hA hB hB
    · rfl
    · by_contra hz; exact hB fun u hu => (h_step_31698 z hz u hu).trans hA.symm
    · exact (hA (hB _ (inl_mem_disjSum.2 h₀)).symm).elim
    · rfl
  have h1 := (auxDef_11793 F.toAuxStruct18 (a.aux_sym_5038 v₀ (c v₀) q).y).aux_le_lem_5154
    (fun v x => (x, auxDef_15 a v₀ q c v x)) hf
    (ne_zero_of_finset_lem_5 a v₀ (c v₀) q h0 _) (ws := (a.aux_sym_5038 v₀ (c v₀) q).wt)
    (wt := fun v x => (a.aux_sym_5038 v₀ (c v₀) q).wt v x.1) fun _ _ => le_rfl
  have h2 := AuxNs4565.log_finset_le_lem_59 F.toAuxStruct18 (S := aux_sym_9061 a v₀ (c v₀) q S D) (c := auxDef_15 a v₀ q c)
    (ne_zero_of_finset_lem_5 a v₀ (c v₀) q h0 D) (a.aux_sym_5038 v₀ (c v₀) q).y (a.aux_sym_5038 v₀ (c v₀) q).wt
    ⟨.inl v₀, inl_mem_disjSum.2 h₀⟩
    (fun x hx u hu v aux_sym_6589 => (h_step_31698 x hx u hu).trans (h_step_31698 x hx v aux_sym_6589).symm)
    (.inr p)
  rw [aux_eq_lem_6618 F, aux_eq_lem_6618 F, ← eq_of_finset_lem_97] at h2
  simp only [of_finset_lem_101]
  linarith

theorem log_card_le_of_finset_lem_4 (h0 : a.T ≠ 0) (S : Finset a.V)
    (hc : ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v))
    (h₀ : v₀ ∈ S) : (a.aux_sym_5038 v₀ (c v₀) q).aux_sym_9299 F ≤ a.aux_sym_9299 F +
      (aux_sym_9435 (Sum.elim (fun v : S => a.y v) q) - aux_sym_9435 fun v : S => a.y v) *
      Real.log (Fintype.card M) := by
  rw [← aux_eq_lem_2054, ← of_finset_lem_189 a v₀ (c v₀) q S]
  induction (univ : Finset Q) using Finset.induction_on with
  | empty => rw [aux_eq_lem_2517 F a v₀ _ q h0, eq_of_finset_lem_21]; simp
  | @insert p D _ ih => linarith [log_card_le_of_finset_lem_28 F a v₀ q c h0 S hc h₀ D p]

section
variable {Γ : Type} [Group Γ] [MulAction Γ M] [MulAction.IsPretransitive Γ M]
  (ρ : ∀ v, Γ →* Equiv.Perm (a.X v))
  (h0 : a.T ≠ 0) (hT : ∀ g x, a.T (fun v => ρ v g (x v)) = a.T x)
  (hw : ∀ v g x, a.wt v (ρ v g x) = a.wt v x)
  (hc : ∀ g x, c v₀ (ρ v₀ g x) = g • c v₀ x)
include h0 hT hw hc

theorem log_card_le_of_finset_lem_10 (D : Finset Q) {p : Q} (hp : p ∉ D) : finsetDef_244 F a v₀ (c v₀) q D +
    ((aux_sym_9435 fun v : aux_sym_9061 a v₀ (c v₀) q univ (insert p D) => (a.aux_sym_5038 v₀ (c v₀) q).y v) -
      aux_sym_9435 fun v : aux_sym_9061 a v₀ (c v₀) q univ D => (a.aux_sym_5038 v₀ (c v₀) q).y v) *
      Real.log (Fintype.card M) ≤
    finsetDef_244 F a v₀ (c v₀) q (insert p D) := by
  classical
  have h_step_47806 : ∀ x x' : ∀ v, (a.aux_sym_5038 v₀ (c v₀) q).X v, (∀ v, x (.inl v) = x' (.inl v)) →
      (∀ p ∈ D, x (.inr p) = x' (.inr p)) →
      finsetDef_224 a v₀ (c v₀) q D x = finsetDef_224 a v₀ (c v₀) q D x' := by
    intro x x' h1 h2
    simp +contextual [finsetDef_224, h1, h2]
  let ρ' : ∀ v, Γ →* Equiv.Perm ((a.aux_sym_5038 v₀ (c v₀) q).X v) := fun
    | .inl v => ρ v
    | .inr _ => MulAction.toPermHom Γ M
  let f : ∀ v, (a.aux_sym_5038 v₀ (c v₀) q).X v × M → (a.aux_sym_5038 v₀ (c v₀) q).X v := fun
    | .inl _ => Prod.fst
    | .inr p' => fun x => if p' = p then x.2 else x.1
  have h1 := log_finset_le_lem_53 F ρ' (ne_zero_of_finset_lem_5 a v₀ (c v₀) q h0 D) (fun g x => by
      unfold finsetDef_224
      congr 1
      · refine propext (forall₂_congr fun p' _ => ?_)
        show g • @id M (x (.inr p')) = c v₀ (ρ v₀ g (x (.inl v₀))) ↔ _
        exact (Eq.congr_right (hc g _)).trans (smul_left_cancel_iff g)
      · exact hT g fun v => x (.inl v)) (wt := (a.aux_sym_5038 v₀ (c v₀) q).wt)
    (by rintro (v | _) g x; exacts [hw v g x, rfl]) (aux_sym_9061 a v₀ (c v₀) q univ D)
    (by
      rintro (v | p') aux_sym_6589 x m
      · exact (aux_sym_6589 (inl_mem_disjSum.2 (mem_univ v))).elim
      · exact h_step_47806 _ _ (fun v => Function.update_of_ne Sum.inl_ne_inr _ _) fun p'' hp'' =>
          Function.update_of_ne (fun h => aux_sym_6589 (inr_mem_disjSum.2 (by cases h; exact hp''))) _ _)
    (by rintro (v | _) aux_sym_6589 m; exacts [(aux_sym_6589 (inl_mem_disjSum.2 (mem_univ v))).elim, rfl])
    (inl_mem_disjSum.2 (mem_univ v₀)) (auxDef_15 a v₀ q c) hc (a.aux_sym_5038 v₀ (c v₀) q).y (.inr p)
  have hR := (aux_lem_3499 (c := auxDef_15 a v₀ q c) (singleton_nonempty (Sum.inl v₀))
    (fun _ _ u hu v aux_sym_6589 => by rw [mem_singleton.1 hu, mem_singleton.1 aux_sym_6589]) (.inr p)).aux_sym_356
    (ne_zero_of_finset_lem_5 a v₀ (c v₀) q h0 D)
  have hf : ∀ z, finsetDef_320 {.inl v₀} (.inr p) (auxDef_15 a v₀ q c) (finsetDef_224 a v₀ (c v₀) q D) z =
      finsetDef_224 a v₀ (c v₀) q (insert p D) fun v => f v (z v) := by
    intro z
    rw [eq_of_finset_lem_149, h_step_47806 (fun v => f v (z v)) (fun v => (z v).1) (fun _ => rfl)
      fun p' hp' => if_neg fun h : p' = p => hp (h ▸ hp')]
    simp only [finsetDef_320, auxDef_15, f, eq_self_iff_true, ↓reduceIte]
    exact if_congr ⟨fun h => (h _ (mem_singleton_self _)).symm,
      fun h u hu => by obtain rfl := mem_singleton.1 hu; exact h.symm⟩ rfl rfl
  have h2 := (auxDef_11793 F.toAuxStruct18 (a.aux_sym_5038 v₀ (c v₀) q).y).aux_le_lem_5154 f hf hR
    (ws := fun v x => (a.aux_sym_5038 v₀ (c v₀) q).wt v x.1) (wt := (a.aux_sym_5038 v₀ (c v₀) q).wt)
    (by rintro (v | _) x <;> exact le_rfl)
  rw [← eq_of_finset_lem_97] at h1
  simp only [of_finset_lem_101]
  linarith

theorem log_card_le_lem_37 : a.aux_sym_9299 F + (aux_sym_9435 (Sum.elim a.y q) - aux_sym_9435 a.y) * Real.log (Fintype.card M) ≤
    (a.aux_sym_5038 v₀ (c v₀) q).aux_sym_9299 F := by
  have e1 : aux_sym_9435 (Sum.elim a.y q) = aux_sym_9435 (Sum.elim (fun v : (univ : Finset a.V) => a.y v) q) :=
    aux_eq_lem_2359 _ _ (by ext; simp [Sum.exists])
  have e2 : aux_sym_9435 a.y = aux_sym_9435 fun v : (univ : Finset a.V) => a.y v := aux_eq_lem_2359 _ _ (by ext; simp)
  rw [e1, e2, ← aux_eq_lem_2054, ← of_finset_lem_189 a v₀ (c v₀) q univ]
  induction (univ : Finset Q) using Finset.induction_on with
  | empty => rw [aux_eq_lem_2517 F a v₀ _ q h0, eq_of_finset_lem_21]; simp
  | @insert p D hp ih => linarith [log_card_le_of_finset_lem_10 F a v₀ q c ρ h0 hT hw hc D hp]
end

end aux_sym_4249.AuxNs65.AuxNs1794
