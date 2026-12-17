import Proofs.IntermediateField.IntermediateFieldMvpolyComplex3
import Proofs.Computability.Computable27
import Proofs.Derivation.DerivationMvpolyPoly17

set_option autoImplicit false
noncomputable section
namespace AuxNs2186.AuxNs2720.aux_sym_1951
open MvPolynomial hiding funext
open AuxNs891.MeasurableMeasureNs61 (aux_sym_5085 aux_sym_5701 auxDef_5201)
open aux_sym_9017.AuxNs1712 hiding aux_sym_4418 aux_decl_300 aux_sym_6262
variable {k ι : Type} [Field k] [Fintype ι]
def aux_sym_1926 (k ι σ κ : Type) [Field k] (D c : ℕ) : Prop := ∀ (Z : Set (ι → k)) (w : MvPolynomial (ι ⊕ σ) k) (f : κ → MvPolynomial (ι ⊕ σ) k),
  aux_sym_9729 D Z → w.totalDegree ≤ D → (∀ j, (f j).totalDegree ≤ D) → aux_sym_5701 c {z | ∃ x ∈ Z, ∃ s, eval (Sum.elim x s) w ≠ 0 ∧ z = fun j => eval (Sum.elim x s) (f j)}
theorem aux_sym_4418 {σ κ : Type} [Fintype σ] [Fintype κ] {D c : ℕ} (aux_sym_8874 : aux_sym_8252 k (D + 1) c) (l : Fintype.card ι + Fintype.card σ + Fintype.card κ + Fintype.card κ ≤ D + 1) : aux_sym_1926 k ι σ κ D c := by
  intro Z w f aux_sym_5944 hw hf
  have := aux_sym_8874 ((ι ⊕ σ) ⊕ κ) κ ({A : MvPolynomial ι k // A.totalDegree ≤ D ∧ ∀ y ∈ Z, eval y A = 0} ⊕ κ) .inr
    (Sum.elim (fun A => rename (.inl ∘ .inl) A.1) fun j => X (.inr j) - rename .inl (f j)) (rename .inl w) (by simpa only [Fintype.card_sum] using l) (by
      rintro (A | j)
      · exact (totalDegree_rename_le _ _).trans (A.2.1.trans D.le_succ)
      · exact (totalDegree_sub _ _).trans (max_le ((totalDegree_X _).le.trans (Nat.le_add_left _ _))
          ((totalDegree_rename_le _ _).trans ((hf j).trans D.le_succ)))) ((totalDegree_rename_le _ _).trans (hw.trans D.le_succ))
  convert this using 1
  ext z
  constructor
  · rintro ⟨x, hx, s, h0, rfl⟩
    refine ⟨Sum.elim (Sum.elim x s) _, ⟨?_, (eval_rename _ _ _).trans_ne h0⟩, rfl⟩
    rintro (A | j)
    · exact (eval_rename _ _ _).trans (A.2.2 x hx)
    · simp [eval_rename]
  · rintro ⟨v, ⟨h1, h2⟩, rfl⟩
    refine ⟨(v ∘ .inl) ∘ .inl, aux_sym_5944 _ fun A a b => by simpa only [Sum.elim_inl, eval_rename, Function.comp_assoc] using h1 (.inl ⟨A, a, b⟩), (v ∘ .inl) ∘ .inr, ?_⟩
    rw [Sum.elim_comp_inl_inr]
    exact ⟨(eval_rename _ _ _).symm.trans_ne h2, funext fun j => by simpa [eval_rename, sub_eq_zero] using h1 (.inr j)⟩

variable [DecidableEq ι] [IsAlgClosed k] [CharZero k]
theorem aux_decl_300 (u : Finset ι) (p : Set (ι → k) → Prop) (hp : ∀ Z W, W ⊆ Z → p Z → p W) {M e B : ℕ} (he : aux_sym_1926 k ι (ι ⊕ ι) ι M e) (l : M ≤ e) (H : ∀ Z, aux_sym_9729 e Z → p Z → aux_sym_2032 u Z → AuxStruct77 B Z) (c : ℕ) :
    c * 2 ≤ M → ∀ Z R, aux_sym_9729 M Z → p Z → R ≠ 0 → R.totalDegree < c → (∀ x ∈ Z, aux_sym_6886 u x R = 0) → AuxStruct77 (2 ^ c * (B + e + 1)) Z := by
  induction c with
  | zero => exact fun _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ c ih =>
    intro hM Z R aux_sym_5944 h_step_48014 aux_sym_6612 hc hR
    have lb : B + e + 1 ≤ 2 ^ c * (B + e + 1) := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    rw [pow_succ', mul_assoc, two_mul]
    generalize 2 ^ c * (B + e + 1) = aux_sym_10729 at ih lb ⊢
    have sub : ∀ S, S ≠ 0 → S.totalDegree < c → AuxStruct77 aux_sym_10729 {x ∈ Z | aux_sym_6886 u x S = 0} := fun S s0 hS => ih (by omega) _ S
      (fun x hx => ⟨aux_sym_5944 x fun A a b => hx A (by omega) fun y hy => b y hy.1, eq_zero_of_mvpoly_option_lem_4 u (fun y hy => hy.2) fun A a => hx A (by omega)⟩)
      (hp _ _ (fun _ => And.left) h_step_48014) s0 hS fun _ => And.right
    by_cases un : IsUnit R
    · exact .aux_sym_209 fun x hx => (un.map (aux_sym_6886 u x)).ne_zero (hR x hx)
    rcases irreducible_or_factor un with ir | ⟨a, b, ha, hb, rfl⟩
    · by_cases d0 : pderiv none R = 0
      · obtain ⟨q, rfl⟩ := aux_decl_202 d0
        exact (H Z (aux_sym_5944.mono l) h_step_48014 ⟨q, fun z => aux_sym_6612 (by rw [z, map_zero]), hR⟩).mono (by omega)
      have d1 := aux_sym_1508 none R
      have d2 := aux_sym_233 aux_sym_6612 un
      have aux_sym_1771 : aux_sym_9729 e (aux_sym_5085 {x ∈ Z | aux_sym_6886 u x (pderiv none R) ≠ 0}) := by
        have := he Z _ (fun i => X (.inl i)) (aux_sym_5944.mono (by omega)) ((aux_sym_377 _ (aux_le_lem_8601 u (fun i => X (.inl i)) (fun j => X (.inr j))
          (fun _ => (totalDegree_X _).le) fun _ => (totalDegree_X _).le) (pderiv none R)).trans (by omega)) fun _ => (totalDegree_X _).le.trans (by omega)
        simp only [ev, aux_lem_20866, eval_X, Sum.elim_inl, Sum.elim_inr, exists_and_right, ← and_assoc, exists_eq_right', Ne, ← not_forall, ← eval_iff_of_mvpoly_option_lem] at this
        exact fun x hx => this x fun A a b => hx A a fun y hy => hy A b
      have le : aux_sym_5085 {x ∈ Z | aux_sym_6886 u x (pderiv none R) ≠ 0} ⊆ Z := fun x hx => aux_sym_5944 x fun A _ b => hx A fun y hy => b y hy.1
      have g : AuxStruct77 aux_sym_10729 (aux_sym_5085 {x ∈ Z | aux_sym_6886 u x (pderiv none R) ≠ 0}) := by
        by_cases d : aux_sym_2032 u {x ∈ Z | aux_sym_6886 u x (pderiv none R) ≠ 0}
        · exact (H _ aux_sym_1771 (hp _ _ le h_step_48014) (d.imp fun q hq => ⟨hq.1, fun x hx => eq_zero_of_mvpoly_option_lem_4 u hq.2 fun A _ => hx A⟩)).mono (by omega)
        · obtain ⟨⟨x, hx⟩, aux_sym_4725⟩ := aux_sym_4779 u ir.prime (fun x hx => ⟨hR x hx.1, hx.2⟩) d
          refine ⟨{_}, by rw [Set.encard_singleton]; exact Nat.one_le_cast.2 (by omega), Set.sUnion_singleton _, ?_⟩
          rintro _ rfl
          exact ⟨⟨⟨x, fun A a => a x hx⟩, fun A B h => (aux_sym_4725 A B fun y hy => h y fun A a => a y hy).imp (fun a y hy => hy A a) fun a y hy => hy B a⟩,
            aux_sym_1771.mono (by omega)⟩
      convert g.aux_lem_9 (sub _ d0 (by omega)) using 1
      exact Set.Subset.antisymm (fun x hx => (em' _).imp (fun h A a => a x ⟨hx, h⟩) fun h => ⟨hx, h⟩) (Set.union_subset le fun _ => And.left)
    · have a0 := left_ne_zero_of_mul aux_sym_6612
      have aux_sym_3389 := right_ne_zero_of_mul aux_sym_6612
      have d1 := aux_sym_233 a0 ha
      have d2 := aux_sym_233 aux_sym_3389 hb
      rw [totalDegree_mul_of_isDomain a0 aux_sym_3389] at hc
      convert (sub a a0 (by omega)).aux_lem_9 (sub b aux_sym_3389 (by omega)) using 1
      exact Set.Subset.antisymm (fun x hx => (mul_eq_zero.1 ((map_mul _ a b).symm.trans (hR x hx))).imp (And.intro hx) (And.intro hx))
        (Set.union_subset (fun _ => And.left) fun _ => And.left)

theorem aux_sym_6262 {g₀ : ℕ → ℕ} (aux_sym_8874 : ∀ σ, aux_sym_8252 k σ (g₀ σ)) (T n : ℕ) : ∀ δ, 7 * Fintype.card ι + 2 ≤ δ → (aux_sym_4184 g₀)^[n] δ ≤ T → ∀ Z : Set (ι → k), aux_sym_9729 δ Z → {u | ¬ aux_sym_2032 u Z}.ncard < n → AuxStruct77 (aux_sym_2926 T n) Z := by
  induction n with
  | zero => exact fun _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro δ hδ hT Z aux_sym_5944 hn
    have he : aux_sym_1926 k ι (ι ⊕ ι) (Option (ι ⊕ ι)) δ (g₀ (δ + 1)) := aux_sym_4418 (aux_sym_8874 _) (by simp only [Fintype.card_sum, Fintype.card_option]; omega)
    have h_step_48776 : aux_sym_4184 g₀ δ ≤ T := (aux_decl_208 g₀ n _).trans hT
    have aux_sym_2908 : δ + (g₀ (δ + 1) + 1) * 2 ≤ aux_sym_4184 g₀ δ := Nat.le_add_left _ _
    have h2 : aux_sym_1926 k ι (ι ⊕ ι) ι (δ + (g₀ (δ + 1) + 1) * 2) (aux_sym_4184 g₀ δ) := fun Z w f a b d x hx =>
      aux_sym_4418 (aux_sym_8874 _) (by simp only [Fintype.card_sum]; omega) Z w f a b d x fun A q => hx A (q.trans (Nat.le_add_right _ _))
    have hB := fun u : Finset ι => aux_decl_300 u (fun Z : Set (ι → k) => ({v | ¬ aux_sym_2032 v Z} \ {u}).ncard < n)
      (fun Z W l h => lt_of_le_of_lt (Set.ncard_le_ncard (Set.sdiff_subset_sdiff_left fun v (aux_sym_6589 : ¬ aux_sym_2032 v W) (d : aux_sym_2032 v Z) =>
        aux_sym_6589 (d.imp fun _ a => ⟨a.1, fun x hx => a.2 x (l hx)⟩))) h) h2 aux_sym_2908
      (fun Z a b d => ih _ (by omega) hT Z a (lt_of_le_of_lt (Set.ncard_le_ncard (Set.subset_sdiff_singleton Set.Subset.rfl fun z => z d)) b)) (g₀ (δ + 1) + 1) (Nat.le_add_left _ _)
    by_cases d : aux_sym_2032 ∅ Z
    · obtain ⟨c, c0, hc⟩ := d
      refine .aux_sym_209 fun x hx => c0 (Eq.trans ?_ (hc x hx))
      rw [aux_sym_6886, aeval_rename]
      refine (aeval_X_left_apply c).symm.trans (congrArg (aeval · c) (funext ?_))
      rintro (j | j) <;> simp [gen]
    obtain ⟨u, hu, aux_sym_4537⟩ := Set.exists_max_image {u | ¬ aux_sym_2032 u Z} Finset.card (Set.toFinite _) ⟨∅, d⟩
    obtain ⟨R, aux_sym_6612, hR⟩ := rel u fun i hi => by_contra fun a => Nat.not_succ_le_self _ ((Finset.card_insert_of_notMem hi).ge.trans (aux_sym_4537 _ a))
    obtain ⟨z, hz⟩ : ∃ z, eval z R ≠ 0 := by_contra fun a => aux_sym_6612 (MvPolynomial.funext fun z => (not_not.1 (not_exists.1 a z)).trans (map_zero _).symm)
    have := he Z 1 (gen u (fun i => X (.inl i)) fun j => X (.inr j)) aux_sym_5944 (by simp) (fun o => (aux_le_lem_8601 u _ _
      (fun _ => (totalDegree_X _).le) (fun _ => (totalDegree_X _).le) o).trans (by omega)) z
    simp only [aux_lem_20866, eval_X, Sum.elim_inl, Sum.elim_inr] at this
    by_contra g
    refine hz (this (fun A a b => by_contra fun a0 => g ((hB u Z A (aux_sym_5944.mono (by omega)) ?_ (fun z => a0 (by rw [z, map_zero])) (Nat.lt_succ_of_le a) fun x hx =>
      (eval_iff_of_mvpoly_option_lem u x A).2 fun s => b _ ⟨x, hx, s, by simp, rfl⟩).mono (aux_sym_4865 (by omega) h_step_48776 n))) R ?_)
    · exact (Set.ncard_sdiff_singleton_lt_of_mem hu).trans_le (Nat.le_of_lt_succ hn)
    · rintro _ ⟨x, hx, s, -, rfl⟩
      exact (eval_iff_of_mvpoly_option_lem u x R).1 (hR x hx) s

end AuxNs2186.AuxNs2720.aux_sym_1951
namespace AuxNs2186.AuxNs2720
open MvPolynomial
theorem aux_lem_14984 : AuxNs2186.auxDef_7005 := by
  rintro ⟨c, hc, aux_sym_8874⟩
  refine ⟨_, aux_sym_4901 hc, ?_⟩
  rintro σ k _ _ _ N l Z ⟨T, hT, e⟩
  obtain ⟨𝒵, h1, h2, h3⟩ := aux_sym_1951.aux_sym_6262 (fun s => aux_sym_8874 s k) _ (2 ^ σ + 1) (7 * σ + 2) (by rw [Fintype.card_fin]; omega) le_rfl Z
    (fun x hx => e.ge fun A hA => hx A ((hT A hA).trans (by omega)) fun y hy => e.le hy A hA) (Nat.lt_succ_of_le ((Set.ncard_le_card _).trans (by
      rw [Nat.card_eq_fintype_card, Fintype.card_finset, Fintype.card_fin]
      exact Nat.pow_le_pow_right two_pos l)))
  generalize aux_sym_2926 _ _ = B at h1 h3 ⊢
  refine ⟨𝒵, h1, h2, fun W hW => ⟨⟨⟨{A | ∀ y ∈ W, eval y A = 0}, Set.Subset.antisymm (fun x hx => ⟨h2.le ⟨W, hW, hx⟩, fun A hA => hA x hx⟩)
    fun x hx => (h3 W hW).2 x fun A _ hA => hx.2 A hA⟩, (h3 W hW).1⟩, {A | A.totalDegree ≤ B ∧ ∀ y ∈ W, eval y A = 0}, fun A hA => hA.1,
    Set.Subset.antisymm (fun x hx A hA => hA.2 x hx) fun x hx => (h3 W hW).2 x fun A a b => hx A ⟨a, b⟩⟩⟩
end AuxNs2186.AuxNs2720
