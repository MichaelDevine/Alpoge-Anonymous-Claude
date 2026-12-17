module

public import Proofs.Finset.FinsetSum7

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.aux_sym_340
variable {A ι P : Type} [Fintype ι] [Fintype P]

open Classical in
def aux_sym_240 (a : ι → aux_sym_340 A) (i : ι) (y : ∀ l, (a i).X l) : ∀ o, (aux_sym_7739 a).X o :=
  Option.rec i fun p => Function.update (fun j (l : (a j).L) => (none : Option ((a j).X l))) i (fun l => some (y l))
    p.1 p.2

section emb
variable {a : ι → aux_sym_340 A} {i j : ι} (y : ∀ l, (a i).X l)

open Classical in
theorem aux_sym_8029 (l) : aux_sym_240 a i y (some ⟨i, l⟩) = some (y l) :=
  congrFun (Function.update_self (β := fun j => ∀ l : (a j).L, Option ((a j).X l)) i (fun l => some (y l))
    fun _ _ => none) l

open Classical in
theorem aux_lem_28492 (h : j ≠ i) (l) : aux_sym_240 a i y (some ⟨j, l⟩) = none :=
  congrFun (Function.update_of_ne (β := fun j => ∀ l : (a j).L, Option ((a j).X l)) h (fun l => some (y l))
    fun _ _ => none) l

theorem aux_iff_lem_908 {z : ∀ o, (aux_sym_7739 a).X o} : z = aux_sym_240 a i y ↔
    z none = i ∧ (∀ j l, j ≠ i → z (some ⟨j, l⟩) = none) ∧ ∀ l, z (some ⟨i, l⟩) = some (y l) := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun _ l h => aux_lem_28492 y h l, aux_sym_8029 y⟩
  · rintro ⟨h₀, h₁, h₂⟩
    funext o
    rcases o with _ | ⟨j, l⟩
    · exact h₀
    · by_cases h : j = i
      · subst h
        exact (h₂ l).trans (aux_sym_8029 y l).symm
      · exact (h₁ j l h).trans (aux_lem_28492 y h l).symm

theorem aux_injective_lem_249 : Function.Injective (aux_sym_240 a i) := fun y y' h => funext fun l =>
  Option.some.inj ((aux_sym_8029 y l).symm.trans ((congrFun h (some ⟨i, l⟩)).trans (aux_sym_8029 y' l)))

theorem aux_eq_lem_4136 : (aux_sym_7739 a).aux_decl_350 (aux_sym_240 a i y) = (a i).aux_decl_350 y := by
  classical
  have h₁ : ∑ p : Σ j, (a j).L, (aux_sym_7739 a).wt (some p) (aux_sym_240 a i y (some p)) = ∑ l, (a i).wt l (y l) := by
    rw [Fintype.sum_sigma, Fintype.sum_eq_single i fun j h => sum_eq_zero fun l _ => by rw [aux_lem_28492 y h l]; rfl]
    exact sum_congr rfl fun l _ => by rw [aux_sym_8029 y l]; rfl
  refine (add_zero _).trans ((Fintype.sum_option fun o => (aux_sym_7739 a).wt o (aux_sym_240 a i y o)).trans ?_)
  rw [h₁]
  exact add_comm _ _
end emb

theorem sum_eq_lem_139 (a : ι → aux_sym_340 A) (ω : ι × A) (z) :
    (aux_sym_7739 a).T ω z = ∑ y, aux_sym_4076 (z = aux_sym_240 a ω.1 y) * (a ω.1).T ω.2 y := by
  refine (aux_eq_lem_3408 _).trans ((congrArg _ ((aux_eq_lem_3408 _).trans
    (congrArg _ (sum_congr rfl fun _ _ => aux_eq_lem_3408 _)))).trans ?_)
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [aux_iff_lem_908, aux_eq_lem_3210, mul_assoc]
  rfl

theorem aux_eq_lem_16313 (a : ι → aux_sym_340 A) (i : ι) (ω : A) (y) : (aux_sym_7739 a).T (i, ω) (aux_sym_240 a i y) = (a i).T ω y := by
  simp only [sum_eq_lem_139, aux_injective_lem_249.eq_iff, sum_eq_lem_849]

theorem aux_lem_17536 {a : ι → aux_sym_340 A} {ω : ι × A} {z} (h : (aux_sym_7739 a).T ω z ≠ 0) : ∃ y, z = aux_sym_240 a ω.1 y := by
  obtain ⟨y, -, hy⟩ := exists_ne_zero_of_sum_ne_zero (sum_eq_lem_139 a ω z ▸ h)
  exact ⟨y, aux_iff_lem_373.1 (left_ne_zero_of_mul hy)⟩

theorem aux_eq_zero_lem_1158 {a : ι → aux_sym_340 A} {ω : ι × A} {z : ∀ o, (aux_sym_7739 a).X o} (h : z none ≠ ω.1) : (aux_sym_7739 a).T ω z = 0 :=
  not_not.1 fun h' => let ⟨_, hy⟩ := aux_lem_17536 h'; h (hy ▸ rfl)

theorem sum_eq_lem_383 [Fintype A] (a : ι → aux_sym_340 A) (f : ι × A → ℚ) (z : ∀ o, (aux_sym_7739 a).X o) :
    ∑ α, f α * (aux_sym_7739 a).T α z = ∑ ω, f (z none, ω) * (aux_sym_7739 a).T (z none, ω) z := by
  rw [Fintype.sum_prod_type]
  refine Fintype.sum_eq_single (α := ι) (z none) fun i hi => sum_eq_zero fun ω _ => ?_
  rw [aux_eq_zero_lem_1158 hi.symm, mul_zero]

theorem aux_lem_24871 (a : ι → aux_sym_340 A) (i : ι) :
    (fun z y => aux_sym_4076 (z = aux_sym_240 a i y)) ∈ submonoidDef_5 (aux_sym_7739 a).X (a i).X (aux_sym_7739 a).d (a i).d := by
  refine aux_mem_lem_2255 (aux_sym_7739 a).d (fun o z y => z o = aux_sym_240 a i y o) (fun o _ _ y y' h h' => ?_) fun _ _ => funext_iff
  have e : aux_sym_240 a i y o = aux_sym_240 a i y' o := by
    rcases o with _ | ⟨j, l⟩
    · rfl
    · by_cases hj : j = i
      · subst hj
        rw [aux_sym_8029, aux_sym_8029, h' l rfl]
      · rw [aux_lem_28492 y hj, aux_lem_28492 y' hj]
  simp only [e, h o rfl]

theorem aux_lem_2517 (a : ι → aux_sym_340 A) (i : ι) : ((aux_sym_7739 a).aux_sym_254 (Prod.mk i)).Loc (a i) :=
  ⟨_, aux_lem_24871 a i, fun ω z => sum_eq_lem_139 a (i, ω) z, fun _ _ y _ h => (aux_iff_lem_373.1 h).symm ▸ (aux_eq_lem_4136 y).le⟩

theorem aux_lem_20897 (a : ι → aux_sym_340 A) (i : ι) : (a i).Loc ((aux_sym_7739 a).aux_sym_254 (Prod.mk i)) := by
  refine Loc.aux_lem_191 (fun _ => aux_sym_240 a i) (a i).T (fun ω z => sum_eq_lem_139 a (i, ω) z) (aux_mem_lem_1822 (aux_lem_24871 a i))
    (fun ω y => ?_) fun ω y y' _ h => ?_
  · simp only [aux_injective_lem_249.eq_iff, sum_eq_lem_27]
  · obtain rfl : y' = y := aux_injective_lem_249 (aux_iff_lem_373.1 h)
    exact (aux_eq_lem_4136 y').ge

theorem Loc.of_sum_lem_37 {a : ι → aux_sym_340 A} {e : aux_sym_340 (ι × A)} (n : ∀ i, (∀ l, (a i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, aux_sym_4076 (x = n ω.1 y) * (a ω.1).T ω.2 y) (hw : ∀ i y, e.aux_decl_350 (n i y) ≤ (a i).aux_decl_350 y)
    {J : Type} [Finite J] (z : J → AuxNs119) (R : J → (∀ l, e.X l) → (∀ o, (aux_sym_7739 a).X o) → Prop)
    (hR : ∀ j, AuxNs3781 e.d (aux_sym_7739 a).d (z j) (R j)) (h : ∀ i y x, (∀ j, R j x (aux_sym_240 a i y)) ↔ x = n i y) :
    e.Loc (aux_sym_7739 a) := by
  refine Loc.aux_lem_191 (fun ω => aux_sym_240 a ω.1) (fun ω => (a ω.1).T ω.2) (sum_eq_lem_139 a) (aux_mem_lem_2255 z R hR fun _ _ => Iff.rfl)
    (fun ω x => by simp only [hT, h]) fun ω x y _ hx => ?_
  obtain rfl := (h _ _ _).1 (aux_iff_lem_373.1 hx)
  exact (hw _ y).trans (aux_eq_lem_4136 y).ge

theorem aux_lem_4077 (a : ι → aux_sym_340 A) (g : P → ι) : ((aux_sym_7739 a).aux_sym_254 (Prod.map g id)).Loc (aux_sym_7739 fun p => a (g p)) := by
  refine Loc.of_sum_lem_37 (fun p => aux_sym_240 a (g p)) (fun ω => sum_eq_lem_139 a _) (fun _ y => (aux_eq_lem_4136 y).le)
    (J := Option ((Σ p, (a (g p)).L) ⊕ Σ i, (a i).L))
    (fun o => o.elim 0 (Sum.elim (fun q => (a (g q.1)).d q.2) fun q => (a q.1).d q.2))
    (fun o z z' => o.elim (z none = g (z' none)) (Sum.elim
      (fun q => z' (some q) = none ∨ z (some ⟨g q.1, q.2⟩) = z' (some q))
      fun q => z (some q) = none ∨ ∃ q' : Σ p, (a (g p)).L, (⟨g q'.1, q'.2⟩ : Σ i, (a i).L) = q ∧
        z' (some q') ≠ none)) ?_ fun p y z => ⟨fun h => (aux_iff_lem_908 y).2 ⟨h none, fun j l hj => ?_, fun l => ?_⟩, ?_⟩
  · rintro (_ | q | q) z₁ z₂ z₁' z₂' h h'
    · exact congrArg₂ (fun (i : ι) p => i = g p) (h none rfl) (h' none rfl)
    · exact congrArg₂ (fun (c c' : Option _) => c' = none ∨ c = c') (h (some ⟨g q.1, q.2⟩) rfl) (h' (some q) rfl)
    · refine congrArg₂ Or (congrArg (· = none) (h (some q) rfl)) (congrArg Exists (funext fun q' => propext ?_))
      refine and_congr_right fun e => ?_
      subst e
      rw [h' (some q') rfl]
  · refine (h (some (.inr ⟨j, l⟩))).resolve_right ?_
    rintro ⟨⟨p', l'⟩, e, aux_sym_8036⟩
    refine aux_sym_8036 (aux_lem_28492 (a := fun p => a (g p)) y (fun hp => hj ?_) l')
    exact (congrArg Sigma.fst e).symm.trans (congrArg g hp)
  · have e := aux_sym_8029 (a := fun p => a (g p)) y l
    exact ((h (some (.inl ⟨p, l⟩))).resolve_left fun e' => by cases e.symm.trans e').trans e
  · rintro rfl (_ | ⟨p', l⟩ | ⟨j, l⟩)
    · rfl
    · by_cases hp : p' = p
      · subst hp
        exact Or.inr ((aux_sym_8029 y l).trans (aux_sym_8029 (a := fun p => a (g p)) y l).symm)
      · exact Or.inl (aux_lem_28492 (a := fun p => a (g p)) y hp l)
    · by_cases hj : j = g p
      · subst hj
        exact Or.inr ⟨⟨p, l⟩, rfl, fun e => by cases (aux_sym_8029 (a := fun p => a (g p)) y l).symm.trans e⟩
      · exact Or.inl (aux_lem_28492 y hj l)

open Classical in
private def aux_sym_357 {Y Y' : Type} (B : Y → Y' → ℚ) (Q : Y × Y' → Prop) : ℚ :=
  if h : ∃ p, Q p then B h.choose.1 h.choose.2 else 0

private def auxDef_5139 (a : ι → aux_sym_340 A) (i : ι) (z : AuxNs119) (x : ∀ o, (aux_sym_7739 a).X o) : Prop :=
  (z = 0 → x none = i) ∧ ∀ l, (a i).d l = z → x (some ⟨i, l⟩) ≠ none

private def AuxNs2574 (a : ι → aux_sym_340 A) (i : ι) (z : AuxNs119) (x : ∀ o, (aux_sym_7739 a).X o) (y : ∀ l, (a i).X l) : Prop :=
  ∀ l, (a i).d l = z → x (some ⟨i, l⟩) = some (y l)

private def auxDef_13474 (a : ι → aux_sym_340 A) (i : ι) (z : AuxNs119) (x : ∀ o, (aux_sym_7739 a).X o) : Prop :=
  ∀ l, (a i).d l = z → x (some ⟨i, l⟩) = none

private def auxDef_12934 (a a' : ι → aux_sym_340 A) (i : ι) (B : (∀ l, (a i).X l) → (∀ l, (a' i).X l) → ℚ) (z : AuxNs119)
    (x : ∀ o, (aux_sym_7739 a).X o) (x' : ∀ o, (aux_sym_7739 a').X o) : ℚ :=
  aux_sym_4076 (auxDef_5139 a' i z x') * aux_sym_357 B (fun p => AuxNs2574 a i z x p.1 ∧ AuxNs2574 a' i z x' p.2) +
    aux_sym_4076 (¬auxDef_5139 a' i z x') * aux_sym_4076 (auxDef_13474 a i z x)

section factor
variable {a a' : ι → aux_sym_340 A} {i : ι} {B : (∀ l, (a i).X l) → (∀ l, (a' i).X l) → ℚ} {z : AuxNs119}

private theorem aux_eq_lem_13688 {x₁ x₂ : ∀ o, (aux_sym_7739 a).X o} (h : ∀ o, (aux_sym_7739 a).d o = z → x₁ o = x₂ o) :
    auxDef_5139 a i z x₁ = auxDef_5139 a i z x₂ ∧ AuxNs2574 a i z x₁ = AuxNs2574 a i z x₂ ∧ auxDef_13474 a i z x₁ = auxDef_13474 a i z x₂ := by
  have e (c : ∀ l, Option ((a i).X l) → Prop) : (∀ l, (a i).d l = z → c l (x₁ (some ⟨i, l⟩))) ↔
      ∀ l, (a i).d l = z → c l (x₂ (some ⟨i, l⟩)) :=
    forall_congr' fun l => imp_congr_right fun hl => by rw [h (some ⟨i, l⟩) hl]
  exact ⟨propext (and_congr (imp_congr_right fun hz => by rw [h none hz.symm]) (e fun _ c => c ≠ none)),
    funext fun y => propext (e fun l c => c = some (y l)), propext (e fun _ c => c = none)⟩

private theorem aux_lem_32433 : AuxNs3781 (aux_sym_7739 a).d (aux_sym_7739 a').d z (auxDef_12934 a a' i B z) := fun _ _ _ _ h h' => by
  rw [auxDef_12934, auxDef_12934, (aux_eq_lem_13688 h').1, (aux_eq_lem_13688 h').2.1, (aux_eq_lem_13688 h).2.1,
    (aux_eq_lem_13688 h).2.2]

private theorem aux_eq_lem_9152 {j : ι} (hj : i ≠ j) (hz : z = 0 ∨ ∃ l, (a' i).d l = z) (x) (y') :
    auxDef_12934 a a' i B z x (aux_sym_240 a' j y') = aux_sym_4076 (auxDef_13474 a i z x) := by
  have h : ¬auxDef_5139 a' i z (aux_sym_240 a' j y') := fun h =>
    hz.elim (fun hz => hj (h.1 hz).symm) fun ⟨l, hl⟩ => h.2 l hl (aux_lem_28492 y' hj l)
  rw [auxDef_12934, aux_eq_zero_lem_1474 h, aux_eq_lem_13159 h, zero_mul, zero_add, one_mul]

private theorem aux_lem_24882 (x) (y' : ∀ l, (a' i).X l) : auxDef_12934 a a' i B z x (aux_sym_240 a' i y') =
    aux_sym_357 B fun p => AuxNs2574 a i z x p.1 ∧ AuxNs2574 a' i z (aux_sym_240 a' i y') p.2 := by
  have h : auxDef_5139 a' i z (aux_sym_240 a' i y') := ⟨fun _ => rfl, fun l _ e => by cases (aux_sym_8029 y' l).symm.trans e⟩
  rw [auxDef_12934, aux_eq_lem_13159 h, aux_eq_zero_lem_1474 (not_not.2 h), zero_mul, add_zero, one_mul]

private theorem aux_eq_lem_11771 (hB : AuxNs3781 (a i).d (a' i).d z B) (y) (y') :
    auxDef_12934 a a' i B z (aux_sym_240 a i y) (aux_sym_240 a' i y') = B y y' := by
  have h : ∃ p : (∀ l, (a i).X l) × ∀ l, (a' i).X l, AuxNs2574 a i z (aux_sym_240 a i y) p.1 ∧ AuxNs2574 a' i z (aux_sym_240 a' i y') p.2 :=
    ⟨(y, y'), fun l _ => aux_sym_8029 y l, fun l _ => aux_sym_8029 y' l⟩
  refine (aux_lem_24882 _ y').trans ((dite_eq_left h).trans (hB _ _ _ _ (fun l hl => ?_) fun l hl => ?_))
  · exact Option.some.inj ((h.choose_spec.1 l hl).symm.trans (aux_sym_8029 y l))
  · exact Option.some.inj ((h.choose_spec.2 l hl).symm.trans (aux_sym_8029 y' l))

private theorem aux_eq_lem_14701 {x} {y'} (h : auxDef_12934 a a' i B z x (aux_sym_240 a' i y') ≠ 0) {l}
    (hl : (a i).d l = z) : ∃ c, x (some ⟨i, l⟩) = some c := by
  by_contra hc
  exact h ((aux_lem_24882 x y').trans (dite_eq_right fun ⟨p, hp, _⟩ => hc ⟨_, hp l hl⟩))
end factor

theorem aux_lem_21680 {a a' : ι → aux_sym_340 A} (h : ∀ i, (a i).AuxStruct3 (a' i)) : (aux_sym_7739 a).AuxStruct3 (aux_sym_7739 a') := by
  rintro (_ | ⟨i, l⟩)
  · exact Or.inl rfl
  · exact (h i l).imp_right fun ⟨l', hl⟩ => ⟨some ⟨i, l'⟩, hl⟩

theorem aux_lem_25041 {a a' : ι → aux_sym_340 A} (ho : ∀ i, (a i).AuxStruct3 (a' i)) (h : ∀ i, (a i).Loc (a' i)) :
    (aux_sym_7739 a).Loc (aux_sym_7739 a') := by
  classical
  choose K hK hT hw using h
  let Z : ι → Finset AuxNs119 := fun i => insert 0 (univ.image (a' i).d)
  have aux_sym_5944 (i z) : z ∈ Z i ↔ z = 0 ∨ ∃ l, (a' i).d l = z := by simp [Z]
  choose B hB h_step_41356 using fun i => prod_eq_of_finset_lem_11 (hK i) (Z i) ((aux_sym_5944 i 0).2 (Or.inl rfl)) (fun l => (aux_sym_5944 i _).2 (ho i l))
    fun l => (aux_sym_5944 i _).2 (Or.inr ⟨l, rfl⟩)
  let L : (∀ o, (aux_sym_7739 a).X o) → (∀ o, (aux_sym_7739 a').X o) → ℚ := fun x x' =>
    aux_sym_4076 ((x none : ι) = x' none) * ∏ i, ∏ z ∈ Z i, auxDef_12934 a a' i (B i z) z x x'
  have hL : L ∈ submonoidDef_5 (aux_sym_7739 a).X (aux_sym_7739 a').X (aux_sym_7739 a).d (aux_sym_7739 a').d :=
    aux_mem_lem_371 (AuxNs3781.aux_sym_208 (z := 0) fun _ _ _ _ h h' => by rw [h none rfl, h' none rfl])
      (prod_mem_of_finset_lem_12 _ fun i _ => prod_mem_of_finset_lem_12 _ fun z _ => aux_lem_32433.aux_sym_208)
  have h_step_13798 (i y y') : L (aux_sym_240 a i y) (aux_sym_240 a' i y') = K i y y' := by
    refine (congrArg₂ (· * ·) (aux_eq_lem_13159 rfl) (Fintype.prod_eq_single i fun j hj => prod_eq_one fun z hz => ?_)).trans ?_
    · exact (aux_eq_lem_9152 hj ((aux_sym_5944 j z).1 hz) _ _).trans (aux_eq_lem_13159 fun l _ => aux_lem_28492 y hj l)
    · rw [one_mul, h_step_41356]
      exact prod_congr rfl fun z _ => aux_eq_lem_11771 (hB i z) y y'
  have hsupp (i x y') (h : L x (aux_sym_240 a' i y') ≠ 0) : ∃ y, x = aux_sym_240 a i y := by
    have hf (j l) := prod_ne_zero_iff.1 (prod_ne_zero_iff.1 (right_ne_zero_of_mul h) j (mem_univ j)) _
      ((aux_sym_5944 j _).2 (ho j l))
    choose y hy using fun l => aux_eq_lem_14701 (hf i l) rfl
    refine ⟨y, (aux_iff_lem_908 y).2 ⟨aux_iff_lem_373.1 (left_ne_zero_of_mul h), fun j l hj => ?_, hy⟩⟩
    exact aux_iff_lem_373.1 ((aux_eq_lem_9152 hj (ho j l) x y').symm.trans_ne (hf j l)) l rfl
  refine Loc.aux_lem_191 (fun ω => aux_sym_240 a' ω.1) (fun ω => (a' ω.1).T ω.2) (sum_eq_lem_139 a') hL (fun ω x => ?_)
    fun ω x y' h h' => ?_
  · by_cases hx : ∃ y, x = aux_sym_240 a ω.1 y
    · obtain ⟨y, rfl⟩ := hx
      simp only [h_step_13798, ← hT]
      exact aux_eq_lem_16313 a ω.1 ω.2 y
    · rw [not_not.1 (mt aux_lem_17536 hx)]
      exact (sum_eq_zero fun y' _ => by rw [not_not.1 (mt (hsupp _ x y') hx), zero_mul]).symm
  · obtain ⟨y, rfl⟩ := hsupp _ _ _ h'
    rw [aux_eq_lem_4136, aux_eq_lem_4136]
    exact hw _ _ y y' h (h_step_13798 _ y y' ▸ h')

theorem aux_lem_32173 {a a' : ι → aux_sym_340 A} (h : ∀ i, (a i).aux_sym_7606 (a' i)) : (aux_sym_7739 a).aux_sym_7606 (aux_sym_7739 a') :=
  Relation.ReflTransGen.lift aux_sym_7739 (fun _ _ h => aux_iff_lem_844.2 ⟨aux_lem_21680 fun i => (aux_iff_lem_844.1 (h i)).1,
    aux_lem_25041 (fun i => (aux_iff_lem_844.1 (h i)).1) fun i => (aux_iff_lem_844.1 (h i)).2⟩) _ _
    (aux_lem_11684 (r := fun _ => AuxNs57) (fun _ => AuxNs57.aux_sym_169) h)

end aux_sym_4249.AuxNs65.aux_sym_340
