module

public import Proofs.Measure.MeasureGaloisNumberField172
public import Proofs.Measure.MeasureGaloisNumberFieldLe224
public import Proofs.ZMod.ZmodFinsetCardLe6
public import Proofs.Measure.MeasureZmodDistLe30
public import Proofs.Measure.MeasureGaloisNumberField36

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace aux_sym_10207.AuxNs214.AuxNs1078.MeasureGaloisNs65

open aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem aux_le_lem_3112 {A B : aux_sym_1797 → Prop} (h : ∀ o, A o → B o) : aux_sym_297 A ≤ aux_sym_297 B :=
  measureReal_mono fun o ho => h o ho

theorem aux_le_lem_7950 (A B : aux_sym_1797 → Prop) : aux_sym_297 (fun o => A o ∨ B o) ≤ aux_sym_297 A + aux_sym_297 B :=
  measureReal_union_le {ω | A ω} {ω | B ω}

theorem sum_le_lem_174 {ι : Type} [Fintype ι] (A : ι → aux_sym_1797 → Prop) :
    aux_sym_297 (fun o => ∃ i, A i o) ≤ ∑ i, aux_sym_297 (A i) := by
  have e : {o | ∃ i, A i o} = ⋃ i ∈ (Finset.univ : Finset ι), {o | A i o} := by ext; simp
  unfold aux_sym_297
  rw [e]
  exact measureReal_biUnion_finset_le _ _

theorem eq_of_ring_hom_zmod_lem_6 {O D T : Type} [CommRing O] [Fintype D] [Fintype T] {m : ℕ} (b : Module.Basis D ℤ O)
    (ρ : T → O →+* ZMod m) (x y : D → ZMod m) :
    sumDef_37 b ρ (x + y) = sumDef_37 b ρ x + sumDef_37 b ρ y := by
  funext τ
  simp only [sumDef_37, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem aux_eq_lem_2318 {O D : Type} [CommRing O] [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ O) {n : ℕ}
    (x : aux_sym_8728 D n) (j : D) : b.repr (aux_sym_9833.Field.aux_sym_1850 b x) j = ((x j).val : ℤ) := by
  unfold aux_sym_9833.Field.aux_sym_1850
  rw [map_sum, Finsupp.finset_sum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  simp

theorem aux_le_lem_1090 {O D : Type} [CommRing O] [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ O)
    {n : ℕ} [NeZero n] (x : aux_sym_8728 D n) : finsetDef_86 b (aux_sym_9833.Field.aux_sym_1850 b x) ≤ n := by
  unfold finsetDef_86
  refine Finset.sup_le fun j _ => ?_
  rw [aux_eq_lem_2318, Int.natAbs_natCast]
  exact (ZMod.val_lt (x j)).le

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def aux_sym_7793 (w : AuxNs1686 L) (P : Nat.Primes) (hP : P ∈ w.aux_sym_5458) (n : ℕ) :
    (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod ((P : ℕ) ^ n) :=
  fun τ' => (w.ring_hom_zmod_fld P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')

theorem le_of_alg_hom_zmod_lem_2 (w : AuxNs1686 L) {P : Nat.Primes} (hP : P ∈ w.aux_sym_5458) {n : ℕ} {σ : Type} {q : σ → ℕ}
    {Θ : σ → Type} {dec : (α : σ) → aux_sym_8728 w.D ((P : ℕ) ^ n) × Θ α → aux_sym_8728 w.D (q α)}
    (h_step_31253 : ∀ α e θ j, (((dec α (e, θ) j).val : ℕ) : ZMod ((P : ℕ) ^ n)) = e j)
    {Z : aux_sym_1797 → (α : σ) → aux_sym_8728 w.D (q α)} {F : aux_sym_1797 → σ → aux_sym_8728 w.D ((P : ℕ) ^ n)} {Q : aux_sym_1797 → (α : σ) → Θ α}
    (α : σ) (τ' : L ≃ₐ[ℚ] L) :
    aux_sym_297 (fun o => sumDef_37 (w.aux_decl_33 1) (aux_sym_7793 w P hP n) (F o α) τ' ≠ w.aux_sym_3555 P n (τ' • aux_sym_9833.Field.aux_sym_1850 (w.aux_decl_33 1) (Z o α))) ≤
      aux_sym_297 (fun o => Z o α ≠ dec α (F o α, Q o α)) := by
  refine aux_le_lem_3112 fun o ho heq => ho ?_
  rw [heq, alg_hom_of_zmod_lem w hP n _ (F o α) (h_step_31253 α (F o α) (Q o α)) τ']
  rfl

open Classical in
theorem of_zmod_lem_136 (w : AuxNs1686 L) {P : Nat.Primes} (hP : P ∈ w.aux_sym_5458) {n : ℕ} {σ : Type} [Fintype σ]
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {Θ aux_sym_2771 : σ → Type} [∀ α, Fintype (Θ α)]
    [∀ α, Fintype (aux_sym_2771 α)] {dec : (α : σ) → aux_sym_8728 w.D ((P : ℕ) ^ n) × Θ α → aux_sym_8728 w.D (q α)}
    {aux_sym_10547 : (α : σ) → aux_sym_8728 w.D ((P : ℕ) ^ n) × aux_sym_2771 α → aux_sym_8728 w.D (q' α)}
    (h_step_31253 : ∀ α e θ j, (((dec α (e, θ) j).val : ℕ) : ZMod ((P : ℕ) ^ n)) = e j)
    (h_step_45849 : ∀ α e θ j, (((aux_sym_10547 α (e, θ) j).val : ℕ) : ZMod ((P : ℕ) ^ n)) = e j)
    {Z : aux_sym_1797 → (α : σ) → aux_sym_8728 w.D (q α)} {X' : aux_sym_1797 → (α : σ) → aux_sym_8728 w.D (q' α)}
    {F F' : aux_sym_1797 → σ → aux_sym_8728 w.D ((P : ℕ) ^ n)} {Q : aux_sym_1797 → (α : σ) → Θ α} {Q' : aux_sym_1797 → (α : σ) → aux_sym_2771 α}
    (hU : AuxNs2909 (aux_sym_352 (aux_sym_352 F Q) (aux_sym_352 F' Q'))) {t : ℝ}
    (aux_sym_5944 : ∀ α, aux_sym_297 (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ t)
    (hX : ∀ α, aux_sym_297 (fun o => X' o α ≠ aux_sym_10547 α (F' o α, Q' o α)) ≤ t) :
    w.AuxNs1163 P n t (fun i o => sumDef_37 (w.aux_decl_33 1) (aux_sym_7793 w P hP n)
        (Sum.elim (fun α => F o α) (fun α => F' o α) i.1) i.2)
      (auxDef_9001 w fun γ o => AuxStruct11.auxDef_2921 Z X' γ o) := by
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero n P.2.ne_zero⟩
  obtain ⟨h_step_7463, h_step_18449, hI⟩ := aux_sym_3104.1 hU
  have hP2 : AuxNs2909 (aux_sym_352 F F') := aux_sym_3104.2 ⟨aux_sym_1069.aux_sym_9113 h_step_7463, aux_sym_1069.aux_sym_9113 h_step_18449,
    hI.mono (aux_sym_1069.aux_sym_10186 F Q) (aux_sym_1069.aux_sym_10186 F' Q')⟩
  let aux_sym_3783 : aux_sym_8728 w.D ((P : ℕ) ^ n) ≃ ((L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
    Equiv.ofBijective _ (w.alg_hom_bijective_lem hP n)
  let e : (σ → aux_sym_8728 w.D ((P : ℕ) ^ n)) × (σ → aux_sym_8728 w.D ((P : ℕ) ^ n)) ≃
      ((σ ⊕ σ) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
    (Equiv.sumArrowEquivProdArrow σ σ _).symm.trans
      ((Equiv.arrowCongr (Equiv.refl _) aux_sym_3783).trans (Equiv.curry _ _ _).symm)
  refine ⟨?_, ?_⟩
  · convert aux_sym_1069.aux_lem_17925 hP2 e using 1
    funext o i
    rcases i with ⟨γ | γ, τ'⟩ <;> rfl
  · rintro ⟨γ | γ, τ'⟩
    · exact (le_of_alg_hom_zmod_lem_2 w hP h_step_31253 (Q := Q) γ τ').trans (aux_sym_5944 γ)
    · exact (le_of_alg_hom_zmod_lem_2 w hP h_step_45849 (Q := Q') γ τ').trans (hX γ)

open Classical in
theorem alg_hom_card_le_of_zmod_lem_5 (w : AuxNs1686 L) {P : Nat.Primes} (hP : P ∈ w.aux_sym_5458) {n : ℕ} {σ : Type} [Fintype σ]
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {Θ aux_sym_2771 : σ → Type} [∀ α, Fintype (Θ α)]
    [∀ α, Fintype (aux_sym_2771 α)] {dec : (α : σ) → aux_sym_8728 w.D ((P : ℕ) ^ n) × Θ α → aux_sym_8728 w.D (q α)}
    {aux_sym_10547 : (α : σ) → aux_sym_8728 w.D ((P : ℕ) ^ n) × aux_sym_2771 α → aux_sym_8728 w.D (q' α)}
    (h_step_31253 : ∀ α e θ j, (((dec α (e, θ) j).val : ℕ) : ZMod ((P : ℕ) ^ n)) = e j)
    (h_step_45849 : ∀ α e θ j, (((aux_sym_10547 α (e, θ) j).val : ℕ) : ZMod ((P : ℕ) ^ n)) = e j)
    {Z : aux_sym_1797 → (α : σ) → aux_sym_8728 w.D (q α)} {X' : aux_sym_1797 → (α : σ) → aux_sym_8728 w.D (q' α)} (h_step_24688 : AuxNs2909 (aux_sym_352 Z X'))
    {F F' : aux_sym_1797 → σ → aux_sym_8728 w.D ((P : ℕ) ^ n)} {Q : aux_sym_1797 → (α : σ) → Θ α} {Q' : aux_sym_1797 → (α : σ) → aux_sym_2771 α}
    (hU : AuxNs2909 (aux_sym_352 (aux_sym_352 F Q) (aux_sym_352 F' Q'))) {s s' : σ → ℝ}
    (aux_sym_5944 : ∀ α, aux_sym_297 (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ s α)
    (hX : ∀ α, aux_sym_297 (fun o => X' o α ≠ aux_sym_10547 α (F' o α, Q' o α)) ≤ s' α) :
    (AuxNs2909 fun o (i : σ × (L ≃ₐ[ℚ] L)) => sumDef_37 (w.aux_decl_33 1) (aux_sym_7793 w P hP n) (F o i.1) i.2 +
        sumDef_37 (w.aux_decl_33 1) (aux_sym_7793 w P hP n) (F' o i.1) i.2) ∧
      ∀ α τ', aux_sym_297 (fun o => sumDef_37 (w.aux_decl_33 1) (aux_sym_7793 w P hP n) (F o α) τ' +
          sumDef_37 (w.aux_decl_33 1) (aux_sym_7793 w P hP n) (F' o α) τ' ≠
            w.aux_sym_3555 P n (τ' • aux_sym_9833.Field.aux_sym_1850 (w.aux_decl_33 1) (auxDef_3892 (w.aux_decl_33 1) (Z o α) (aux_sym_9833.Field.aux_sym_1850 (w.aux_decl_33 1) (X' o α))))) ≤
        s α + s' α + (Fintype.card w.D : ℝ) * q' α / q α := by
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero n P.2.ne_zero⟩
  obtain ⟨h_step_7463, h_step_18449, hI⟩ := aux_sym_3104.1 hU
  have h_step_21675 : Indep F' F :=
    (hI.mono (aux_sym_1069.aux_sym_10186 F Q) (aux_sym_1069.aux_sym_10186 F' Q')).symm
  have hsum : AuxNs2909 fun o α => F o α + F' o α := by
    convert (Indep.aux_sym_4519 (aux_sym_1069.aux_sym_9113 h_step_18449) h_step_21675 fun x => Equiv.addLeft x).1 using 1
    funext o
    rfl
  refine ⟨?_, fun α τ' => ?_⟩
  · let aux_sym_3783 : aux_sym_8728 w.D ((P : ℕ) ^ n) ≃ ((L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
      Equiv.ofBijective _ (w.alg_hom_bijective_lem hP n)
    let e : (σ → aux_sym_8728 w.D ((P : ℕ) ^ n)) ≃ (σ × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
      (Equiv.arrowCongr (Equiv.refl σ) aux_sym_3783).trans (Equiv.curry _ _ _).symm
    convert aux_sym_1069.aux_lem_17925 hsum e using 1
    funext o i
    exact (congrFun (eq_of_ring_hom_zmod_lem_6 (w.aux_decl_33 1) (aux_sym_7793 w P hP n) (F o i.1) (F' o i.1)) i.2).symm
  obtain ⟨h_step_1054, -, h_step_2788⟩ := aux_sym_3104.1 h_step_24688
  have h_step_37252 : AuxNs2909 fun o => Z o α := ((aux_iff_lem_1763 (E := fun α o => Z o α)).1 h_step_1054).1 α
  have h_step_23585 : Indep (fun o => Z o α) (fun o => aux_sym_9833.Field.aux_sym_1850 (w.aux_decl_33 1) (X' o α)) :=
    h_step_2788.mono (fun o o' e => congrFun e α) fun o o' e => by rw [e]
  have hw := card_le_lem_85 (w.aux_decl_33 1) h_step_37252 h_step_23585 (B := q' α) fun o => aux_le_lem_1090 (w.aux_decl_33 1) (X' o α)
  have key : ∀ o, Z o α = dec α (F o α, Q o α) → X' o α = aux_sym_10547 α (F' o α, Q' o α) →
      aux_sym_9833.Field.aux_sym_1850 (w.aux_decl_33 1) (auxDef_3892 (w.aux_decl_33 1) (Z o α) (aux_sym_9833.Field.aux_sym_1850 (w.aux_decl_33 1) (X' o α))) =
        aux_sym_9833.Field.aux_sym_1850 (w.aux_decl_33 1) (Z o α) + aux_sym_9833.Field.aux_sym_1850 (w.aux_decl_33 1) (X' o α) →
      sumDef_37 (w.aux_decl_33 1) (aux_sym_7793 w P hP n) (F o α) τ' + sumDef_37 (w.aux_decl_33 1) (aux_sym_7793 w P hP n) (F' o α) τ' =
        w.aux_sym_3555 P n (τ' • aux_sym_9833.Field.aux_sym_1850 (w.aux_decl_33 1) (auxDef_3892 (w.aux_decl_33 1) (Z o α) (aux_sym_9833.Field.aux_sym_1850 (w.aux_decl_33 1) (X' o α)))) := by
    intro o h1 h2 h3
    rw [h3, smul_add, map_add, h1, h2, alg_hom_of_zmod_lem w hP n _ (F o α) (h_step_31253 α _ _) τ',
      alg_hom_of_zmod_lem w hP n _ (F' o α) (h_step_45849 α _ _) τ']
    rfl
  calc _ ≤ aux_sym_297 (fun o => (Z o α ≠ dec α (F o α, Q o α) ∨ X' o α ≠ aux_sym_10547 α (F' o α, Q' o α)) ∨
          aux_sym_9833.Field.aux_sym_1850 (w.aux_decl_33 1) (auxDef_3892 (w.aux_decl_33 1) (Z o α) (aux_sym_9833.Field.aux_sym_1850 (w.aux_decl_33 1) (X' o α))) ≠
            aux_sym_9833.Field.aux_sym_1850 (w.aux_decl_33 1) (Z o α) + aux_sym_9833.Field.aux_sym_1850 (w.aux_decl_33 1) (X' o α)) :=
        aux_le_lem_3112 fun o ho => by
          by_contra hc
          push_neg at hc
          exact ho (key o hc.1.1 hc.1.2 hc.2)
    _ ≤ _ := aux_le_lem_7950 _ _
    _ ≤ _ := add_le_add (aux_le_lem_7950 _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add (aux_sym_5944 α) (hX α)) hw

theorem dist_log_le_of_zmod_lem_2 {K : Type} [Field K] (W : AuxStruct53 K) {O D T : Type} [CommRing O] [Fintype D]
    [DecidableEq D] [Fintype T] {m : ℕ} [NeZero m] (b : Module.Basis D ℤ O) (ρ : T → O →+* ZMod m)
    (hR : Function.Injective (sumDef_37 b ρ)) {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {Θ : σ → Type} [∀ α, Fintype (Θ α)] {Z : aux_sym_1797 → (α : σ) → aux_sym_8728 D (q α)} (h_step_18853 : AuxNs2909 Z)
    {dec : (α : σ) → aux_sym_8728 D m × Θ α → aux_sym_8728 D (q α)} (hinj : ∀ α, Function.Injective (dec α))
    {F : aux_sym_1797 → σ → aux_sym_8728 D m} {Q : aux_sym_1797 → (α : σ) → Θ α} (h_step_7463 : AuxNs2909 (aux_sym_352 F Q)) {s : σ → ℝ}
    (aux_sym_5944 : ∀ α, aux_sym_297 (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ s α) (h₁ : ∑ α, s α ≤ 1) :
    dist (aux_sym_9505 W Z) (aux_sym_9505 W (aux_sym_352 (fun o (i : σ × T) => sumDef_37 b ρ (F o i.1) i.2) Q)) ≤
      2 * aux_sym_406 (∑ α, s α) (Real.log (Fintype.card ((α : σ) → aux_sym_8728 D (q α)))) := by
  have aux_sym_9320 : aux_sym_9505 W (aux_sym_352 (fun o (i : σ × T) => sumDef_37 b ρ (F o i.1) i.2) Q) = aux_sym_9505 W (aux_sym_352 F Q) := by
    refine aux_eq_lem_12077 (fun a c e => ?_) (fun a c e => ?_)
    · have e1 : F a = F c := congrArg Prod.fst e
      have e2 : Q a = Q c := congrArg Prod.snd e
      show (fun i : σ × T => sumDef_37 b ρ (F a i.1) i.2, Q a) = (fun i : σ × T => sumDef_37 b ρ (F c i.1) i.2, Q c)
      rw [e1, e2]
    · obtain ⟨e1, e2⟩ := Prod.mk.inj e
      refine Prod.ext (funext fun α => hR (funext fun τ => ?_)) e2
      exact congrFun e1 (α, τ)
  set G : aux_sym_1797 → (α : σ) → aux_sym_8728 D (q α) := fun o α => dec α (F o α, Q o α) with hG
  have aux_sym_5181 : Setoid.ker (aux_sym_352 F Q) = Setoid.ker G := by
    ext a c
    show (F a, Q a) = (F c, Q c) ↔ G a = G c
    constructor
    · intro e
      simp only [Prod.mk.injEq] at e
      simp only [G, e.1, e.2]
    · intro e
      have e' : ∀ α, (F a α, Q a α) = (F c α, Q c α) := fun α => hinj α (congrFun e α)
      rw [Prod.mk.injEq]
      exact ⟨funext fun α => (Prod.mk.inj (e' α)).1, funext fun α => (Prod.mk.inj (e' α)).2⟩
  have h_step_39879 : aux_sym_9505 W (aux_sym_352 F Q) = aux_sym_9505 W G := by unfold aux_sym_9505; rw [aux_sym_5181]
  rw [aux_sym_9320, h_step_39879]
  have h_step_22934 : Loc G := h_step_7463.1.comp fun x : (σ → aux_sym_8728 D m) × ((α : σ) → Θ α) => fun α => dec α (x.1 α, x.2 α)
  have hr : ∀ Y : aux_sym_1797 → (α : σ) → aux_sym_8728 D (q α), (Set.range Y).ncard ≤ Fintype.card ((α : σ) → aux_sym_8728 D (q α)) :=
    fun Y => (Set.ncard_le_card _).trans Nat.card_eq_fintype_card.le
  have hs0 : 0 ≤ ∑ α, s α := Finset.sum_nonneg fun α _ => (measureReal_nonneg).trans (aux_sym_5944 α)
  refine dist_log_le_lem_18 W h_step_18853.1 h_step_22934 (hr Z) (hr G) hs0 h₁ ?_
  refine le_trans (aux_le_lem_3112 (B := fun o => ∃ α, Z o α ≠ dec α (F o α, Q o α)) fun o ho => ?_)
    ((sum_le_lem_174 _).trans (Finset.sum_le_sum fun α _ => aux_sym_5944 α))
  by_contra hc
  push_neg at hc
  exact ho (funext fun α => hc α)

end aux_sym_10207.AuxNs214.AuxNs1078.MeasureGaloisNs65
