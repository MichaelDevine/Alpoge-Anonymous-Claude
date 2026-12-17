module

public import Proofs.Finset.FinsetSum31

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.aux_sym_340
variable {A ι P : Type} [Fintype ι] [Fintype P]

open Classical in
def aux_sym_240 (a : ι → aux_sym_340 A) (i : ι) (y : ∀ l, (a i).X l) : ∀ o, (aux_sym_7739 a).X o :=
  Option.rec i fun p =>
    Function.update (fun j (l : (a j).L) => (none : Option ((a j).X l))) i (fun l => some (y l))
      p.1 p.2

section emb
variable {a : ι → aux_sym_340 A} {i j : ι} (y : ∀ l, (a i).X l)

open Classical in
theorem aux_sym_8029 (l) : aux_sym_240 a i y (some ⟨i, l⟩) = some (y l) := by
  simp [aux_sym_240]; rfl

open Classical in
theorem aux_lem_28492 (h : j ≠ i) (l) : aux_sym_240 a i y (some ⟨j, l⟩) = none := by
  simp [aux_sym_240, Function.update_of_ne h]; rfl

theorem aux_iff_lem_908 {z : ∀ o, (aux_sym_7739 a).X o} : z = aux_sym_240 a i y ↔
    z none = i ∧ (∀ j l, j ≠ i → z (some ⟨j, l⟩) = none) ∧ ∀ l, z (some ⟨i, l⟩) = some (y l) := by
  refine ⟨by rintro rfl; exact ⟨rfl, fun j l h => aux_lem_28492 y h l, aux_sym_8029 y⟩, fun ⟨h0, h1, h2⟩ => ?_⟩
  funext o
  rcases o with _ | ⟨j, l⟩
  · exact h0
  rcases eq_or_ne j i with rfl | h
  · rw [h2, aux_sym_8029]
  · rw [h1 j l h, aux_lem_28492 y h]

theorem aux_injective_lem_249 : Function.Injective (aux_sym_240 a i) := by
  exact fun y y' h => funext fun l =>
    Option.some_injective _ ((aux_sym_8029 y l).symm.trans ((congrFun h _).trans (aux_sym_8029 y' l)))

theorem aux_eq_lem_4136 : (aux_sym_7739 a).aux_decl_350 (aux_sym_240 a i y) = (a i).aux_decl_350 y := by
  show ∑ o : Option (Σ j, (a j).L), (aux_sym_7739 a).wt o (aux_sym_240 a i y o) + 0 = _
  rw [Fintype.sum_option, Fintype.sum_sigma, sum_eq_single i (fun j _ h => sum_eq_zero fun l _ =>
    (congrArg ((aux_sym_7739 a).wt _) (aux_lem_28492 y h l)).trans rfl) (by simp), add_zero, add_comm]
  exact congrArg₂ (· + ·)
    (sum_congr rfl fun l _ => (congrArg ((aux_sym_7739 a).wt _) (aux_sym_8029 y l)).trans rfl) rfl
end emb

theorem sum_eq_lem_139 (a : ι → aux_sym_340 A) (ω : ι × A) (z) :
    (aux_sym_7739 a).T ω z = ∑ y, aux_sym_4076 (z = aux_sym_240 a ω.1 y) * (a ω.1).T ω.2 y := by
  simp only [aux_iff_lem_908, aux_eq_lem_3210, mul_assoc]
  simp only [aux_sym_7739, aux_sym_10314.aux_sym_1333, aux_eq_lem_3408, mul_sum]

theorem aux_eq_lem_16313 (a : ι → aux_sym_340 A) (i : ι) (ω : A) (y) :
    (aux_sym_7739 a).T (i, ω) (aux_sym_240 a i y) = (a i).T ω y := by
  rw [sum_eq_lem_139]; simp only [aux_injective_lem_249.eq_iff, sum_eq_lem_849]

theorem aux_lem_17536 {a : ι → aux_sym_340 A} {ω : ι × A} {z} (h : (aux_sym_7739 a).T ω z ≠ 0) :
    ∃ y, z = aux_sym_240 a ω.1 y := by
  rw [sum_eq_lem_139] at h
  obtain ⟨y, -, hy⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨y, aux_iff_lem_373.1 (left_ne_zero_of_mul hy)⟩

theorem aux_eq_zero_lem_1158 {a : ι → aux_sym_340 A} {ω : ι × A} {z : ∀ o, (aux_sym_7739 a).X o} (h : z none ≠ ω.1) :
    (aux_sym_7739 a).T ω z = 0 := by
  exact if_neg h

theorem sum_eq_lem_383 [Fintype A] (a : ι → aux_sym_340 A) (f : ι × A → ℚ) (z : ∀ o, (aux_sym_7739 a).X o) :
    ∑ α, f α * (aux_sym_7739 a).T α z = ∑ ω, f (z none, ω) * (aux_sym_7739 a).T (z none, ω) z := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_eq_single (show ι from z none) (fun b _ hb => sum_eq_zero fun ω _ => by
    rw [aux_eq_zero_lem_1158 (ω := (b, ω)) (Ne.symm hb), mul_zero]) fun h => absurd (mem_univ _) h

theorem aux_lem_24871 (a : ι → aux_sym_340 A) (i : ι) :
    (fun z y => aux_sym_4076 (z = aux_sym_240 a i y)) ∈ submonoidDef_5 (aux_sym_7739 a).X (a i).X (aux_sym_7739 a).d (a i).d := by
  refine aux_mem_lem_2255 (aux_sym_7739 a).d (fun o z y => z o = aux_sym_240 a i y o) (fun o x₁ x₂ y₁ y₂ h h' => ?_)
    fun _ _ => funext_iff
  have : aux_sym_240 a i y₁ o = aux_sym_240 a i y₂ o := by
    rcases o with _ | ⟨j, l⟩
    · rfl
    rcases eq_or_ne j i with rfl | hj
    · rw [aux_sym_8029, aux_sym_8029, h' l rfl]
    · rw [aux_lem_28492 _ hj, aux_lem_28492 _ hj]
  dsimp only
  rw [h o rfl, this]

theorem aux_lem_2517 (a : ι → aux_sym_340 A) (i : ι) : ((aux_sym_7739 a).aux_sym_254 (Prod.mk i)).Loc (a i) := by
  exact ⟨_, aux_lem_24871 a i, fun ω z => sum_eq_lem_139 a (i, ω) z, fun ω z y _ h => by
    obtain rfl := aux_iff_lem_373.1 h; exact (aux_eq_lem_4136 y).le⟩

theorem aux_lem_20897 (a : ι → aux_sym_340 A) (i : ι) : (a i).Loc ((aux_sym_7739 a).aux_sym_254 (Prod.mk i)) := by
  refine Loc.aux_lem_191 (P := fun _ => ∀ l, (a i).X l) (fun _ => aux_sym_240 a i) (fun ω => (a i).T ω)
    (fun ω => sum_eq_lem_139 a (i, ω)) (aux_mem_lem_1822 (aux_lem_24871 a i)) (fun ω x => ?_) fun ω x y _ h => ?_
  · simp only [aux_injective_lem_249.eq_iff, sum_eq_lem_27]
  · obtain rfl := aux_injective_lem_249 (aux_iff_lem_373.1 h); exact (aux_eq_lem_4136 _).ge

theorem Loc.of_sum_lem_37 {a : ι → aux_sym_340 A} {e : aux_sym_340 (ι × A)} (n : ∀ i, (∀ l, (a i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, aux_sym_4076 (x = n ω.1 y) * (a ω.1).T ω.2 y)
    (hw : ∀ i y, e.aux_decl_350 (n i y) ≤ (a i).aux_decl_350 y)
    {J : Type} [Finite J] (z : J → AuxNs119) (R : J → (∀ l, e.X l) → (∀ o, (aux_sym_7739 a).X o) → Prop)
    (hR : ∀ j, AuxNs3781 e.d (aux_sym_7739 a).d (z j) (R j))
    (h : ∀ i y x, (∀ j, R j x (aux_sym_240 a i y)) ↔ x = n i y) :
    e.Loc (aux_sym_7739 a) := by
  refine Loc.aux_lem_191 (P := fun ω => ∀ l, (a ω.1).X l) (fun ω => aux_sym_240 a ω.1) (fun ω => (a ω.1).T ω.2)
    (sum_eq_lem_139 a) (aux_mem_lem_2255 z R hR fun _ _ => Iff.rfl) (fun ω x => ?_) fun ω x y _ hK => ?_
  · rw [hT]; simp only [h]
  · obtain rfl := (h _ _ _).1 (aux_iff_lem_373.1 hK); exact (hw _ y).trans (aux_eq_lem_4136 y).ge

theorem aux_lem_4077 (a : ι → aux_sym_340 A) (g : P → ι) :
    ((aux_sym_7739 a).aux_sym_254 (Prod.map g id)).Loc (aux_sym_7739 fun p => a (g p)) := by
  refine Loc.of_sum_lem_37 (fun p => aux_sym_240 a (g p)) (fun ω => sum_eq_lem_139 a _) (fun p y => (aux_eq_lem_4136 y).le)
    (fun j : Option ((Σ p, (a (g p)).L) ⊕ Σ i, (a i).L) =>
      j.elim 0 (Sum.elim (fun q => (a (g q.1)).d q.2) fun q => (a q.1).d q.2))
    (fun j x z => match j with
      | none => x none = g (z none)
      | some (.inl q) => z (some q) = none ∨ x (some ⟨g q.1, q.2⟩) = z (some q)
      | some (.inr q) =>
        x (some q) = none ∨ ∃ p l, (⟨g p, l⟩ : Σ i, (a i).L) = q ∧ z (some ⟨p, l⟩) ≠ none)
    ?_ fun p y x => ?_
  · rintro (_ | ⟨p, l⟩ | ⟨i, l⟩) x₁ x₂ z₁ z₂ hx hz <;> dsimp only
    · rw [hx none rfl, hz none rfl]
    · rw [hz (some ⟨p, l⟩) rfl, hx (some ⟨g p, l⟩) rfl]
    · rw [hx (some ⟨i, l⟩) rfl]
      exact propext (or_congr_right (exists_congr fun p => exists_congr fun l' =>
        and_congr_right fun h => by cases h; rw [hz (some ⟨p, l'⟩) rfl]))
  refine Iff.trans ?_ (aux_iff_lem_908 (z := x) y).symm
  refine ⟨fun H => ⟨H none, fun i l hi => ?_, fun l => ?_⟩, fun ⟨h0, h1, h2⟩ => ?_⟩
  · obtain h | ⟨q, l', he, hn⟩ := H (some (.inr ⟨i, l⟩))
    · exact h
    rcases eq_or_ne q p with rfl | hq
    · exact absurd (congrArg Sigma.fst he).symm hi
    · exact absurd (aux_lem_28492 (a := fun p => a (g p)) y hq l') hn
  · obtain h | h := H (some (.inl ⟨p, l⟩)) <;> rw [aux_sym_8029] at h
    · exact absurd h (Option.some_ne_none _)
    · exact h
  rintro (_ | ⟨q, l⟩ | ⟨i, l⟩)
  · exact h0
  · rcases eq_or_ne q p with rfl | hq
    · exact Or.inr (by rw [aux_sym_8029]; exact h2 l)
    · exact Or.inl (aux_lem_28492 (a := fun p => a (g p)) y hq l)
  · by_cases hi : i = g p
    · subst hi; exact Or.inr ⟨p, l, rfl, by rw [aux_sym_8029]; exact Option.some_ne_none _⟩
    · exact Or.inl (h1 i l hi)

open Classical in
private def aux_sym_357 {Y Y' : Type} (B : Y → Y' → ℚ) (Q : Y × Y' → Prop) : ℚ :=
  if h : ∃ p, Q p then B h.choose.1 h.choose.2 else 0

private def auxDef_5139 (a : ι → aux_sym_340 A) (i : ι) (z : AuxNs119) (x : ∀ o, (aux_sym_7739 a).X o) : Prop :=
  (z = 0 → x none = i) ∧ ∀ l, (a i).d l = z → x (some ⟨i, l⟩) ≠ none

private def AuxNs2574 (a : ι → aux_sym_340 A) (i : ι) (z : AuxNs119) (x : ∀ o, (aux_sym_7739 a).X o) (y : ∀ l, (a i).X l) :
    Prop :=
  ∀ l, (a i).d l = z → x (some ⟨i, l⟩) = some (y l)

private def auxDef_13474 (a : ι → aux_sym_340 A) (i : ι) (z : AuxNs119) (x : ∀ o, (aux_sym_7739 a).X o) : Prop :=
  ∀ l, (a i).d l = z → x (some ⟨i, l⟩) = none

private def auxDef_12934 (a a' : ι → aux_sym_340 A) (i : ι)
    (B : (∀ l, (a i).X l) → (∀ l, (a' i).X l) → ℚ) (z : AuxNs119)
    (x : ∀ o, (aux_sym_7739 a).X o) (x' : ∀ o, (aux_sym_7739 a').X o) : ℚ :=
  aux_sym_4076 (auxDef_5139 a' i z x') * aux_sym_357 B (fun p => AuxNs2574 a i z x p.1 ∧ AuxNs2574 a' i z x' p.2) +
    aux_sym_4076 (¬auxDef_5139 a' i z x') * aux_sym_4076 (auxDef_13474 a i z x)

section factor
variable {a a' : ι → aux_sym_340 A} {i : ι} {B : (∀ l, (a i).X l) → (∀ l, (a' i).X l) → ℚ} {z : AuxNs119}

private theorem aux_eq_lem_13688 {x₁ x₂ : ∀ o, (aux_sym_7739 a).X o} (h : ∀ o, (aux_sym_7739 a).d o = z → x₁ o = x₂ o) :
    auxDef_5139 a i z x₁ = auxDef_5139 a i z x₂ ∧ AuxNs2574 a i z x₁ = AuxNs2574 a i z x₂ ∧
      auxDef_13474 a i z x₁ = auxDef_13474 a i z x₂ := by
  have e : ∀ l, (a i).d l = z → x₁ (some ⟨i, l⟩) = x₂ (some ⟨i, l⟩) := fun l => h (some ⟨i, l⟩)
  have e0 : z = 0 → x₁ none = x₂ none := fun hz => h none hz.symm
  refine ⟨?_, funext fun y => ?_, ?_⟩ <;> simp +contextual only [auxDef_5139, AuxNs2574, auxDef_13474, e, e0]

private theorem aux_lem_32433 : AuxNs3781 (aux_sym_7739 a).d (aux_sym_7739 a').d z (auxDef_12934 a a' i B z) := by
  intro x₁ x₂ x₁' x₂' h h'
  obtain ⟨-, e₁, e₂⟩ := aux_eq_lem_13688 (i := i) h
  obtain ⟨s, e₁', -⟩ := aux_eq_lem_13688 (i := i) h'
  unfold auxDef_12934
  rw [e₁, e₂, s, e₁']

private theorem aux_eq_lem_9152 {j : ι} (hj : i ≠ j) (hz : z = 0 ∨ ∃ l, (a' i).d l = z)
    (x) (y') :
    auxDef_12934 a a' i B z x (aux_sym_240 a' j y') = aux_sym_4076 (auxDef_13474 a i z x) := by
  have hs : ¬auxDef_5139 a' i z (aux_sym_240 a' j y') := fun ⟨h0, h1⟩ =>
    hz.elim (fun hz => hj (h0 hz).symm) fun ⟨l, hl⟩ => h1 l hl (aux_lem_28492 y' hj l)
  rw [auxDef_12934, aux_eq_zero_lem_1474 hs, aux_eq_lem_13159 hs, zero_mul, zero_add, one_mul]

private theorem aux_lem_24882 (x) (y' : ∀ l, (a' i).X l) :
    auxDef_12934 a a' i B z x (aux_sym_240 a' i y') =
    aux_sym_357 B fun p => AuxNs2574 a i z x p.1 ∧ AuxNs2574 a' i z (aux_sym_240 a' i y') p.2 := by
  have hs : auxDef_5139 a' i z (aux_sym_240 a' i y') :=
    ⟨fun _ => rfl, fun l _ => (aux_sym_8029 y' l).trans_ne (Option.some_ne_none _)⟩
  rw [auxDef_12934, aux_eq_lem_13159 hs, aux_eq_zero_lem_1474 (not_not.2 hs), one_mul, zero_mul, add_zero]

private theorem aux_eq_lem_11771 (hB : AuxNs3781 (a i).d (a' i).d z B) (y) (y') :
    auxDef_12934 a a' i B z (aux_sym_240 a i y) (aux_sym_240 a' i y') = B y y' := by
  have h : ∃ p : _ × _, AuxNs2574 a i z (aux_sym_240 a i y) p.1 ∧ AuxNs2574 a' i z (aux_sym_240 a' i y') p.2 :=
    ⟨(y, y'), fun l _ => aux_sym_8029 y l, fun l _ => aux_sym_8029 y' l⟩
  rw [aux_lem_24882, aux_sym_357, dif_pos h]
  exact hB _ _ _ _
    (fun l hl => Option.some_injective _ ((h.choose_spec.1 l hl).symm.trans (aux_sym_8029 y l)))
    fun l hl => Option.some_injective _ ((h.choose_spec.2 l hl).symm.trans (aux_sym_8029 y' l))

private theorem aux_eq_lem_14701 {x} {y'} (h : auxDef_12934 a a' i B z x (aux_sym_240 a' i y') ≠ 0) {l}
    (hl : (a i).d l = z) : ∃ c, x (some ⟨i, l⟩) = some c := by
  rw [aux_lem_24882, aux_sym_357] at h
  split_ifs at h with hp
  · exact ⟨_, hp.choose_spec.1 l hl⟩
  · exact absurd rfl h
end factor

theorem aux_lem_21680 {a a' : ι → aux_sym_340 A} (h : ∀ i, (a i).AuxStruct3 (a' i)) : (aux_sym_7739 a).AuxStruct3 (aux_sym_7739 a') := by
  rintro (_ | ⟨i, l⟩)
  · exact Or.inl rfl
  · exact (h i l).imp id fun ⟨l', h'⟩ => ⟨some ⟨i, l'⟩, h'⟩

theorem aux_lem_25041 {a a' : ι → aux_sym_340 A} (ho : ∀ i, (a i).AuxStruct3 (a' i)) (h : ∀ i, (a i).Loc (a' i)) :
    (aux_sym_7739 a).Loc (aux_sym_7739 a') := by
  classical
  choose K hK hT hw using h
  let Z i := insert 0 (univ.image (a' i).d)
  have aux_sym_5944 : ∀ i l, (a i).d l ∈ Z i := fun i l =>
    mem_insert.2 ((ho i l).imp id fun ⟨l', h⟩ => mem_image.2 ⟨l', mem_univ _, h⟩)
  choose B hB h_step_41356 using fun i => prod_eq_of_finset_lem_11 (hK i) (Z i) (mem_insert_self 0 _) (aux_sym_5944 i)
    fun l => mem_insert_of_mem (mem_image_of_mem _ (mem_univ l))
  let L (x : ∀ o, (aux_sym_7739 a).X o) (x' : ∀ o, (aux_sym_7739 a').X o) :=
    aux_sym_4076 (x none = x' none) * ∏ i, ∏ z ∈ Z i, auxDef_12934 a a' i (B i z) z x x'
  have hE : ∀ i y y', L (aux_sym_240 a i y) (aux_sym_240 a' i y') = K i y y' := fun i y y' => by
    have h0 : aux_sym_240 a i y none = aux_sym_240 a' i y' none := rfl
    dsimp only [L]
    rw [h_step_41356, aux_eq_lem_13159 h0, one_mul,
      prod_eq_single i (fun j _ hj => prod_eq_one fun z hz => ?_) (by simp)]
    · exact prod_congr rfl fun z _ => aux_eq_lem_11771 (hB i z) y y'
    · rw [aux_eq_lem_9152 hj
          ((mem_insert.1 hz).imp id fun h => (mem_image.1 h).imp fun _ h => h.2),
        aux_eq_lem_13159 (show auxDef_13474 a j z (aux_sym_240 a i y) from fun l _ => aux_lem_28492 y hj l)]
  have hL : ∀ i x y', L x (aux_sym_240 a' i y') ≠ 0 → ∃ y, x = aux_sym_240 a i y := fun i x y' hx => by
    simp only [L, mul_ne_zero_iff, prod_ne_zero_iff, aux_iff_lem_373] at hx
    choose y hy using fun l => aux_eq_lem_14701 (hx.2 i (mem_univ i) _ (aux_sym_5944 i l)) rfl
    refine ⟨y, (aux_iff_lem_908 y).2 ⟨hx.1, fun j l hj => ?_, hy⟩⟩
    have := hx.2 j (mem_univ j) _ (aux_sym_5944 j l)
    rw [aux_eq_lem_9152 hj (ho j l)] at this
    exact aux_iff_lem_373.1 this l rfl
  refine Loc.aux_lem_191 (P := fun ω => ∀ l, (a' ω.1).X l) (fun ω => aux_sym_240 a' ω.1)
    (fun ω => (a' ω.1).T ω.2) (sum_eq_lem_139 a') (K := L)
    (aux_mem_lem_371 (AuxNs3781.aux_sym_208 (z := 0) ?_) (prod_mem_of_finset_lem_12 _ fun i _ => prod_mem_of_finset_lem_12 _ fun z _ =>
      (aux_lem_32433 (B := B i z)).aux_sym_208)) ?_ ?_
  · intro x₁ x₂ x₁' x₂' h h'
    dsimp only
    rw [h none rfl, h' none rfl]
  · rintro ⟨i, ω⟩ x
    by_cases hx : ∃ y, x = aux_sym_240 a i y
    · obtain ⟨y, rfl⟩ := hx
      rw [aux_eq_lem_16313, hT i ω y]
      exact sum_congr rfl fun y' _ => by rw [hE]
    · rw [show (aux_sym_7739 a).T (i, ω) x = 0 from by_contra fun h0 => hx (aux_lem_17536 h0)]
      exact (sum_eq_zero fun y' _ => by rw [not_not.1 (mt (hL i x y') hx), zero_mul]).symm
  · rintro ⟨i, ω⟩ x y' hc hx
    obtain ⟨y, rfl⟩ := hL i x y' hx
    exact (aux_eq_lem_4136 y).trans_le ((hw i ω y y' hc ((hE i y y').symm ▸ hx)).trans (aux_eq_lem_4136 y').ge)

theorem aux_lem_32173 {a a' : ι → aux_sym_340 A} (h : ∀ i, (a i).aux_sym_7606 (a' i)) : (aux_sym_7739 a).aux_sym_7606 (aux_sym_7739 a') := by
  exact (aux_lem_11684 (fun _ => AuxNs57.aux_sym_169) h).lift aux_sym_7739 fun _ _ hs => aux_iff_lem_844.2
    ⟨aux_lem_21680 fun i => (aux_iff_lem_844.1 (hs i)).1,
      aux_lem_25041 (fun i => (aux_iff_lem_844.1 (hs i)).1) fun i => (aux_iff_lem_844.1 (hs i)).2⟩

end aux_sym_4249.AuxNs65.aux_sym_340
