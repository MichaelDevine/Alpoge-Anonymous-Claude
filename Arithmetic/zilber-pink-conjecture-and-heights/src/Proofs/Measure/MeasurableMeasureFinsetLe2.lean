module

public import Proofs.General.AuxModule58

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs325
open aux_sym_1069

variable {Γ Δ Θ : Type}

theorem aux_sym_9130 (A : aux_sym_1797 → Prop) : 0 ≤ aux_sym_297 A := aux_sym_1069.aux_sym_9130 A
theorem aux_sym_607 (A : aux_sym_1797 → Prop) : aux_sym_297 A ≤ 1 := aux_sym_1069.aux_sym_607 A
theorem aux_le_lem_3747 {A B : aux_sym_1797 → Prop} (h : ∀ ω, A ω → B ω) : aux_sym_297 A ≤ aux_sym_297 B :=
  measureReal_mono fun ω => h ω
theorem aux_eq_lem_4678 {A B : aux_sym_1797 → Prop} (h : ∀ ω, A ω ↔ B ω) : aux_sym_297 A = aux_sym_297 B := aux_sym_1069.aux_eq_lem_4678 h
theorem aux_eq_zero_lem_490 {A : aux_sym_1797 → Prop} (h : ∀ ω, ¬A ω) : aux_sym_297 A = 0 := aux_eq_zero_lem_86 h
theorem aux_eq_lem_11241 : aux_sym_297 (fun _ => True) = 1 := aux_eq_lem_2827 fun _ => trivial
theorem aux_le_lem_3536 {A B : aux_sym_1797 → Prop} {τ : ℝ} (hB : aux_sym_297 (fun ω => ¬B ω) ≤ τ) (h : ∀ ω, B ω → A ω) :
    aux_sym_297 (fun ω => ¬A ω) ≤ τ :=
  (aux_le_lem_3747 fun ω hA hB => hA (h ω hB)).trans hB
theorem aux_le_lem_2945 {A B C : aux_sym_1797 → Prop} (h : ∀ ω, ¬B ω → ¬C ω → ¬A ω) : aux_sym_297 A ≤ aux_sym_297 B + aux_sym_297 C :=
  (aux_le_lem_3747 (B := fun ω => B ω ∨ C ω) fun ω hA =>
    not_not.1 fun hn => h ω (hn ∘ Or.inl) (hn ∘ Or.inr) hA).trans (measureReal_union_le _ _)
theorem aux_le_lem_2517 (Z Z' : aux_sym_1797 → Γ) (P : Γ → Prop) :
    aux_sym_297 (fun ω => P (Z ω)) ≤ aux_sym_297 (fun ω => P (Z' ω)) + aux_sym_297 fun ω => Z ω ≠ Z' ω :=
  aux_le_lem_2945 fun ω h₁ h₂ h₃ => h₁ (by rwa [← not_not.1 h₂])
theorem aux_le_lem_7304 (Z Z' : aux_sym_1797 → Γ) (P : Γ → Prop) :
    |aux_sym_297 (fun ω => P (Z ω)) - aux_sym_297 fun ω => P (Z' ω)| ≤ aux_sym_297 fun ω => Z ω ≠ Z' ω := by
  have h₁ := aux_le_lem_2517 Z Z' P
  have h₂ := aux_le_lem_2517 Z' Z P
  rw [aux_eq_lem_4678 (B := fun ω => Z ω ≠ Z' ω) fun _ => ne_comm] at h₂
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

theorem aux_sym_9630 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Loc Z) (h' : Loc Z') (f : Γ → Δ → Θ) :
    Loc fun ω => f (Z ω) (Z' ω) := (h.aux_sym_352 h').comp fun c => f c.1 c.2
theorem aux_lem_10750 (c : Γ) : Loc fun _ : aux_sym_1797 => c := ⟨∅, fun _ _ _ => rfl⟩
theorem measurable_lem_141 {A : aux_sym_1797 → Prop} (h : Loc A) : MeasurableSet {ω | A ω} :=
  aux_sym_1069.measurable_lem_141 h
theorem aux_eq_lem_6518 (A : aux_sym_1797 → Prop) {B : aux_sym_1797 → Prop} (hB : Loc B) :
    aux_sym_297 A = aux_sym_297 (fun ω => A ω ∧ B ω) + aux_sym_297 fun ω => A ω ∧ ¬B ω :=
  (measureReal_inter_add_sdiff (s := {ω | A ω}) (measurable_lem_141 hB)).symm
theorem sum_eq_of_finset_lem_107 {A : aux_sym_1797 → Prop} {W : aux_sym_1797 → Γ} (hA : Loc A) (hW : Loc W) {s : Finset Γ}
    (hs : ∀ ω, W ω ∈ s) : aux_sym_297 A = ∑ w ∈ s, aux_sym_297 fun ω => A ω ∧ W ω = w :=
  (sum_eq_of_finset_lem_43 hW hA fun ω _ => hs ω).symm.trans
    (Finset.sum_congr rfl fun _ _ => aux_eq_lem_4678 fun _ => and_comm)
theorem aux_lem_6477 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Loc Z) (h' : Loc Z') :
    ∃ I : Finset aux_sym_247, DependsOn Z (I : Set aux_sym_247) ∧ DependsOn Z' (I : Set aux_sym_247) :=
  finset_exists_lem_9 h h'

theorem aux_lem_29309 {Z : aux_sym_1797 → Γ} (h : Loc Z) : Indep Z fun _ => () := by
  refine ⟨h, aux_lem_10750 (), fun c z => ?_⟩
  rw [aux_eq_lem_2827 (A := fun _ => () = z) fun _ => Subsingleton.elim _ _, mul_one]
  exact aux_eq_lem_4678 fun _ => and_iff_left (Subsingleton.elim _ _)
theorem aux_lem_28188 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} {Y : aux_sym_1797 → Θ} (h : Indep Z Z') (hY : auxDef_10189 Y Z) :
    Indep Y Z' := h.mono hY (aux_lem_22342 Z')
theorem aux_lem_22720 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} {Y : aux_sym_1797 → Θ} (h : Indep Z Z') (hY : auxDef_10189 Y Z') :
    Indep Z Y := h.mono (aux_lem_22342 Z) hY
theorem aux_eq_lem_13949 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Indep Z Z') (P : Γ → Prop) (z : Δ) :
    aux_sym_297 (fun ω => P (Z ω) ∧ Z' ω = z) = aux_sym_297 (fun ω => P (Z ω)) * aux_sym_297 fun ω => Z' ω = z :=
  aux_eq_lem_14729 h P (· = z)
theorem aux_eq_lem_14091 [Fintype Γ] {E : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} (hE : AuxNs2909 E) (h : Indep E Z)
    (P : Δ → Γ → Prop) : aux_sym_297 (fun ω => P (Z ω) (E ω)) = 𝔼 c, aux_sym_297 fun ω => P (Z ω) c := by
  rw [sum_eq_of_finset_lem_107 (aux_sym_9630 h.2.1 hE.1 P) hE.1 (s := Finset.univ) fun _ => Finset.mem_univ _,
    Finset.expect_eq_sum_div_card, Finset.card_univ, Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [aux_eq_lem_4678 (A := fun ω => P (Z ω) (E ω) ∧ E ω = c) (B := fun ω => P (Z ω) c ∧ E ω = c)
    fun ω => and_congr_left fun e => by rw [e], aux_eq_lem_13949 h.symm (fun z => P z c) c, hE.2 c,
    mul_one_div]
open Classical in
theorem aux_eq_lem_7618 [Fintype Γ] {E : aux_sym_1797 → Γ} (hE : AuxNs2909 E) (P : Γ → Prop) :
    aux_sym_297 (fun ω => P (E ω)) = 𝔼 c, if P c then (1 : ℝ) else 0 := by
  rw [aux_eq_lem_14091 hE (aux_lem_29309 hE.1) fun _ c => P c]
  refine Finset.expect_congr rfl fun c _ => ?_
  split_ifs with hc; exacts [aux_eq_lem_2827 fun _ => hc, aux_eq_zero_lem_86 fun _ => hc]
open Classical in
theorem le_of_finset_card_lem_19 [Fintype Γ] {E : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} (hE : AuxNs2909 E) (h : Indep E Z)
    (P : Δ → Γ → Prop) {m : ℝ} (hm : ∀ ω, ((Finset.univ.filter (P (Z ω))).card : ℝ) ≤ m) :
    aux_sym_297 (fun ω => P (Z ω) (E ω)) ≤ m / Fintype.card Γ := by
  obtain ⟨s, hs⟩ := aux_sym_7059 h.2.1
  set t := s.filter fun z => ∃ ω, Z ω = z
  have ht : ∀ ω, Z ω ∈ t := fun ω => Finset.mem_filter.2 ⟨hs ω, ω, rfl⟩
  rw [aux_eq_lem_14091 hE h, Finset.expect_eq_sum_div_card, Finset.card_univ]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [Finset.sum_congr rfl fun c _ => (aux_eq_lem_12531 h.2.1 (fun z => P z c) ht).trans
    (Finset.sum_filter _ _), Finset.sum_comm]
  refine (Finset.sum_le_sum (g := fun z => m * aux_sym_297 fun ω => Z ω = z) fun z hz => ?_).trans_eq
    (by rw [← Finset.mul_sum, sum_eq_lem_669 h.2.1 ht, mul_one])
  obtain ⟨ω, rfl⟩ := (Finset.mem_filter.1 hz).2
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hm ω) (aux_sym_9130 _)

open Classical in
private theorem aux_ne_lem_171 {X : Type} [Fintype X] (k : X → Δ) (f f' : X → Γ) :
    ∃ (e : Equiv.Perm X) (A : Set (Δ × Γ)), (∀ x, k (e x) = k x) ∧
      aux_sym_10343.aux_sym_297 (fun x => f x ≠ f' (e x)) =
        aux_sym_10343.aux_sym_297 (fun x => (k x, f' x) ∈ A) - aux_sym_10343.aux_sym_297 fun x => (k x, f x) ∈ A := by
  let D (e : Equiv.Perm X) := Finset.univ.filter fun x => f x ≠ f' (e x)
  have mem : ∀ e x, x ∈ D e ↔ f x ≠ f' (e x) := fun e x => by simp [D]
  have : Nonempty {e : Equiv.Perm X // ∀ x, k (e x) = k x} := ⟨⟨1, fun _ => rfl⟩⟩
  obtain ⟨⟨e, ke⟩, he⟩ := Finite.exists_min fun e : {e : Equiv.Perm X // ∀ x, k (e x) = k x} =>
    (D e.1).card
  have key : ∀ x ∈ D e, ∀ y ∈ D e, k x = k y → f' (e x) ≠ f y := fun x hx y hy hk eq => by
    refine (he ⟨e * Equiv.swap x y, fun z => ?_⟩).not_gt
      (Finset.card_lt_card ⟨fun z hz => ?_, fun sub => (mem _ y).1 (sub hy) ?_⟩)
    · rw [Equiv.Perm.mul_apply, ke, Equiv.swap_apply_def]
      split_ifs with h₁ h₂ <;> [simp [h₁, hk]; simp [h₂, hk]; rfl]
    · rcases eq_or_ne z x with rfl | hzx
      · exact hx
      rcases eq_or_ne z y with rfl | hzy
      · exact hy
      rwa [mem, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hzx hzy, ← mem] at hz
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, eq]
  let A : Set (Δ × Γ) := (fun x => (k x, f' (e x))) '' (D e : Set X)
  have split : (Finset.univ.filter fun x => (k (e x), f' (e x)) ∈ A) =
      D e ∪ Finset.univ.filter fun x => (k x, f x) ∈ A := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter_univ, ke]
    by_cases hx : x ∈ D e
    · exact iff_of_true ⟨x, hx, rfl⟩ (Or.inl hx)
    · rw [or_iff_right hx, not_not.1 ((mem e x).not.1 hx)]
  have aux_sym_9193 : Disjoint (D e) (Finset.univ.filter fun x => (k x, f x) ∈ A) :=
    Finset.disjoint_left.2 fun x hx hx' =>
      let ⟨y, hy, eq⟩ := (Finset.mem_filter.1 hx').2
      key y hy x hx (congrArg Prod.fst eq) (congrArg Prod.snd eq)
  refine ⟨e, A, ke, ?_⟩
  rw [← aux_eq_lem_14022 e fun x => (k x, f' x) ∈ A, eq_sub_iff_add_eq]
  unfold aux_sym_10343.aux_sym_297
  rw [← add_div, ← Nat.cast_add]; congr 2
  convert (Finset.card_union_of_disjoint aux_sym_9193).symm.trans (congrArg Finset.card split.symm)
open Classical in
theorem aux_le_lem_9096 {Z : aux_sym_1797 → Δ} {V V' : aux_sym_1797 → Γ} (aux_sym_5944 : Loc Z) (hV : Loc V) (hV' : Loc V') {τ : ℝ}
    (h : ∀ A : Set (Δ × Γ), aux_sym_297 (fun ω => (Z ω, V ω) ∈ A) - aux_sym_297 (fun ω => (Z ω, V' ω) ∈ A) ≤ τ) :
    ∃ k : auxDef_4947, aux_decl_574 k Z = Z ∧ aux_sym_297 (fun ω => aux_decl_574 k V' ω ≠ V ω) ≤ τ := by
  obtain ⟨I, hI⟩ := aux_sym_5944.aux_sym_352 (hV.aux_sym_352 hV')
  have aux_sym_5989 : DependsOn Z (I : Set aux_sym_247) := fun _ _ e => congrArg Prod.fst (hI e)
  have aux_sym_3480 : DependsOn V (I : Set aux_sym_247) := fun _ _ e => congrArg (·.2.1) (hI e)
  have h_step_46158 : DependsOn V' (I : Set aux_sym_247) := fun _ _ e => congrArg (·.2.2) (hI e)
  obtain ⟨e, A, ke, he⟩ := aux_ne_lem_171 (fun x => Z (aux_sym_383 I x)) (fun x => V' (aux_sym_383 I x))
    fun x => V (aux_sym_383 I x)
  obtain ⟨g, hg, act⟩ := aux_eq_lem_11958 I e
  let k : auxDef_4947 := ⟨g, I, hg⟩
  have tg : ∀ ω, aux_sym_9859 I (g ω) = e (aux_sym_9859 I ω) := fun ω => funext (act ω)
  have keep : ∀ ω, Z (g ω) = Z ω := fun ω => by rw [← eq_of_finset_lem_437 aux_sym_5989 (g ω), tg, ke, eq_of_finset_lem_437 aux_sym_5989]
  have dep : DependsOn (fun ω => V' ω ≠ V (g ω)) (I : Set aux_sym_247) := fun ω ω' eq => by
    have : aux_sym_9859 I ω = aux_sym_9859 I ω' := funext fun n => eq n n.2
    show (V' ω ≠ V (g ω)) = (V' ω' ≠ V (g ω'))
    rw [h_step_46158 eq, ← eq_of_finset_lem_437 aux_sym_3480 (g ω), ← eq_of_finset_lem_437 aux_sym_3480 (g ω'), tg, tg, this]
  have dA : ∀ W : aux_sym_1797 → Γ, DependsOn W (I : Set aux_sym_247) →
      DependsOn (fun ω => (Z ω, W ω) ∈ A) (I : Set aux_sym_247) :=
    fun W aux_sym_4404 _ _ e => congrArg (· ∈ A) (Prod.ext (aux_sym_5989 e) (aux_sym_4404 e))
  refine ⟨k, funext fun ω => by simpa [k] using (keep (g.symm ω)).symm, ?_⟩
  have eq : (fun ω => aux_decl_574 k V' ω ≠ V ω) = aux_decl_574 k fun ω => V' ω ≠ V (g ω) :=
    funext fun ω => by simp [k]
  refine le_trans (le_of_eq ?_) (h A)
  rw [eq, aux_eq_lem_7317 k ⟨I, dep⟩, eq_of_finset_lem_196 dep, eq_of_finset_lem_196 (dA V aux_sym_3480), eq_of_finset_lem_196 (dA V' h_step_46158), finsetDef_295,
    finsetDef_295, finsetDef_295, ← he]
  exact congrArg aux_sym_10343.aux_sym_297 (funext fun x => by rw [← eq_of_finset_lem_437 aux_sym_3480 (g _), tg, eq_of_finset_lem_205])
theorem aux_lem_21860 [Fintype Γ] [Nonempty Γ] {Z : aux_sym_1797 → Δ} {V : aux_sym_1797 → Γ} (aux_sym_5944 : Loc Z) (hV : Loc V)
    {τ : ℝ} (h : ∀ A : Set (Δ × Γ),
      aux_sym_297 (fun ω => (Z ω, V ω) ∈ A) ≤ (𝔼 c : Γ, aux_sym_297 fun ω => (Z ω, c) ∈ A) + τ) :
    ∃ E : aux_sym_1797 → Γ, AuxNs2909 E ∧ Indep E Z ∧ aux_sym_297 (fun ω => E ω ≠ V ω) ≤ τ := by
  obtain ⟨E₀, u₀, i₀⟩ := aux_lem_9289 Γ aux_sym_5944
  obtain ⟨k, hk, hτ⟩ := aux_le_lem_9096 aux_sym_5944 hV u₀.1 (V' := E₀) (τ := τ) fun A => by
    rw [aux_eq_lem_14091 u₀ i₀ fun z c => (z, c) ∈ A]; linarith [h A]
  exact ⟨aux_decl_574 k E₀, u₀.aux_decl_574 k, hk ▸ i₀.aux_decl_574 k, hτ⟩
theorem aux_le_lem_8576 [Fintype Γ] [Nonempty Γ] {L L' : aux_sym_1797 → Δ} {V E : aux_sym_1797 → Γ} (hL : Loc L)
    (hV : Loc V) (hE : AuxNs2909 E) (hi : Indep E L') : ∃ E' : aux_sym_1797 → Γ, AuxNs2909 E' ∧ Indep E' L ∧
      aux_sym_297 (fun ω => E' ω ≠ V ω) ≤ aux_sym_297 (fun ω => E ω ≠ V ω) + 2 * aux_sym_297 fun ω => L ω ≠ L' ω := by
  refine aux_lem_21860 hL hV fun A => ?_
  have h₁ := aux_le_lem_2517 (fun ω => (L ω, V ω)) (fun ω => (L' ω, E ω)) (· ∈ A)
  have h₂ := aux_le_lem_2945 (A := fun ω => (L ω, V ω) ≠ (L' ω, E ω)) (B := fun ω => L ω ≠ L' ω)
    (C := fun ω => E ω ≠ V ω) fun ω h₁ h₂ h => h (by rw [not_not.1 h₁, not_not.1 h₂])
  have h₃ : aux_sym_297 (fun ω => (L' ω, E ω) ∈ A) ≤
      (𝔼 c : Γ, aux_sym_297 fun ω => (L ω, c) ∈ A) + aux_sym_297 fun ω => L ω ≠ L' ω := by
    rw [aux_eq_lem_14091 hE hi fun z c => (z, c) ∈ A, ← Fintype.expect_const (ι := Γ)
      (aux_sym_297 fun ω => L ω ≠ L' ω), ← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun c _ => (aux_le_lem_2517 L' L fun z => (z, c) ∈ A).trans_eq
      (by rw [aux_eq_lem_4678 (A := fun ω => L' ω ≠ L ω) (B := fun ω => L ω ≠ L' ω) fun _ => ne_comm])
  linarith
theorem finset_le_lem_22 [Fintype Γ] {Z : aux_sym_1797 → Δ} {V E₀ : aux_sym_1797 → Γ} (hV : Loc V) (h₀ : AuxNs2909 E₀)
    (hi : Indep E₀ Z) (I : Finset aux_sym_247) :
    ∃ (E : aux_sym_1797 → Γ) (U : Finset aux_sym_247), Disjoint I U ∧ AuxNs2909 E ∧ Indep E Z ∧
      aux_sym_297 (fun ω => E ω ≠ V ω) ≤ aux_sym_297 (fun ω => E₀ ω ≠ V ω) ∧ auxDef_10189 E (aux_sym_352 (aux_sym_352 Z V) (aux_sym_9859 U)) := by
  have hP : Loc (aux_sym_352 Z V) := hi.2.1.aux_sym_352 hV
  obtain ⟨K, hK⟩ := id hP
  have cond : AuxNs6388 (aux_sym_352 Z V) E₀ (aux_sym_352 Z V) := ⟨hP, h₀.1, hP, fun c z e => by
    by_cases hce : c = e
    · subst hce; rw [mul_comm]; congr 1 <;> exact aux_eq_lem_4678 fun _ => by tauto
    · rw [aux_eq_zero_lem_490 (A := fun ω => aux_sym_352 Z V ω = c ∧ E₀ ω = z ∧ aux_sym_352 Z V ω = e)
        fun ω h => hce (h.1.symm.trans h.2.2), zero_mul,
        aux_eq_zero_lem_490 (A := fun ω => aux_sym_352 Z V ω = c ∧ aux_sym_352 Z V ω = e)
          fun ω h => hce (h.1.symm.trans h.2), zero_mul]⟩
  obtain ⟨g, U, hd, hg, hf⟩ := cond.aux_lem_28708 (aux_lem_22342 _)
    (hK.mono (Finset.coe_subset.2 (Finset.subset_union_left (s₂ := I))))
  have h_step_25692 : aux_decl_574 g Z = Z := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  have hgV : aux_decl_574 g V = V := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  refine ⟨aux_decl_574 g E₀, U, Finset.disjoint_of_subset_left Finset.subset_union_right hd, h₀.aux_decl_574 g,
    h_step_25692 ▸ hi.aux_decl_574 g, le_of_eq ?_, hf⟩
  conv_lhs => rw [← hgV]
  exact aux_eq_lem_7317 g (aux_sym_9630 h₀.1 hV (· ≠ ·))

end aux_sym_4249.aux_sym_1256.AuxNs325
