module

public import Proofs.Finset.ExpFinsetSum6
public import Proofs.Convex.ConvexMatrixEuclidean2

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs2244

variable {A B ι κ : Type}

def AuxNs3160 (e : aux_sym_340 A) (ψ : A → ∀ l, e.X l) : Prop :=
  ∀ ω z, e.T ω z = haveI := Classical.propDecidable (z = ψ ω); if z = ψ ω then 1 else 0

theorem aux_lem_30241 {e : aux_sym_340 A} {ψ : A → ∀ l, e.X l} (h1 : ∀ ω, e.T ω (ψ ω) = 1)
    (h0 : ∀ ω z, e.T ω z ≠ 0 → z = ψ ω) : AuxNs3160 e ψ := by
  intro ω z
  split_ifs with hz
  · exact hz ▸ h1 ω
  · exact not_not.1 fun h => hz (h0 ω z h)

theorem AuxNs3160.aux_sym_62 {e : aux_sym_340 A} {ψ : A → ∀ l, e.X l} (h : AuxNs3160 e ψ) (ω : A) : e.T ω (ψ ω) = 1 := by
  rw [h, ite_eq_left rfl]

theorem AuxNs3160.eq {e : aux_sym_340 A} {ψ : A → ∀ l, e.X l} (h : AuxNs3160 e ψ) {ω : A} {z} (hz : e.T ω z ≠ 0) :
    z = ψ ω :=
  not_not.1 fun aux_sym_8036 => hz (by rw [h, ite_eq_right aux_sym_8036])

section tell
variable {e : aux_sym_340 A} {ψ : A → ∀ l, e.X l} {Q : Type} [Fintype Q] (M : Q → Type)
  [∀ p, Fintype (M p)] (aux_sym_5829 : ∀ p, A → M p) (q : Q → AuxNs119)

def auxDef_10357 (ψ : A → ∀ l, e.X l) (ω : A) : ∀ l, (e.aux_decl_346 M aux_sym_5829 q).X l :=
  Sum.rec (ψ ω) fun p => aux_sym_5829 p ω

theorem AuxNs3160.aux_decl_346 (h : AuxNs3160 e ψ) : AuxNs3160 (e.aux_decl_346 M aux_sym_5829 q) (auxDef_10357 M aux_sym_5829 q ψ) := by
  refine aux_lem_30241 (fun ω => (ite_eq_left fun _ => rfl).trans (h.aux_sym_62 ω)) fun ω z hz => ?_
  by_cases hp : ∀ p, z (.inr p) = aux_sym_5829 p ω
  · have e1 := h.eq ((ite_eq_left hp).symm.trans_ne hz)
    funext v
    cases v with
    | inl l => exact congrFun e1 l
    | inr p => exact hp p
  · exact absurd (ite_eq_right hp) hz

theorem aux_eq_lem_15399 (ω : A) : (e.aux_decl_346 M aux_sym_5829 q).aux_decl_350 (auxDef_10357 M aux_sym_5829 q ψ ω) = e.aux_decl_350 (ψ ω) := by
  simp only [aux_sym_340.aux_decl_350]
  erw [Fintype.sum_sum_type]
  simp [aux_sym_340.aux_decl_346, auxDef_10357]
end tell

section aux_sym_7739
variable [Fintype ι] {a : ι → aux_sym_340 A} {ψ : ∀ i, A → ∀ l, (a i).X l}

open Classical in
def optionDef_78 (a : ι → aux_sym_340 A) (ψ : ∀ i, A → ∀ l, (a i).X l) (s : ι × A) : ∀ l, (aux_sym_340.aux_sym_7739 a).X l :=
  Option.rec s.1 fun p => if p.1 = s.1 then some (ψ p.1 s.2 p.2) else none

theorem aux_eq_lem_13190 (i : ι) (ω : A) (l : (a i).L) :
    optionDef_78 a ψ (i, ω) (some ⟨i, l⟩) = some (ψ i ω l) :=
  ite_eq_left rfl

theorem aux_eq_lem_5342 {i j : ι} (h : j ≠ i) (ω : A) (l : (a j).L) :
    optionDef_78 a ψ (i, ω) (some ⟨j, l⟩) = none :=
  ite_eq_right h

theorem aux_lem_30571 (h : ∀ i, AuxNs3160 (a i) (ψ i)) : AuxNs3160 (aux_sym_340.aux_sym_7739 a) (optionDef_78 a ψ) := by
  refine aux_lem_30241 (fun ⟨i, ω⟩ => ?_) fun ⟨i, ω⟩ z hz => ?_
  · refine (ite_eq_left rfl).trans <| (ite_eq_left fun j l hj => aux_eq_lem_5342 hj ω l).trans <|
      (sum_eq_single (ψ i ω) ?_ (by simp)).trans <|
      (ite_eq_left fun l => aux_eq_lem_13190 i ω l).trans ((h i).aux_sym_62 ω)
    refine fun x _ hx => ite_eq_right fun hl => hx (funext fun l => ?_)
    exact (Option.some.inj ((aux_eq_lem_13190 i ω l).symm.trans (hl l))).symm
  · simp only [aux_sym_340.aux_sym_7739, aux_sym_10314.aux_sym_1333] at hz
    split_ifs at hz with h1 h2
    · obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero hz
      have h3 : ∀ l, z (some ⟨i, l⟩) = some (x l) := not_not.1 fun h3 => hx (ite_eq_right h3)
      obtain rfl := (h i).eq ((ite_eq_left h3).symm.trans_ne hx)
      funext o
      rcases o with _ | ⟨j, l⟩
      · exact h1
      · by_cases hj : j = i
        · subst hj
          rw [h3 l, aux_eq_lem_13190]
        · rw [h2 j l hj, aux_eq_lem_5342 hj]
    all_goals exact absurd rfl hz

theorem aux_eq_lem_8924 (i : ι) (ω : A) : (aux_sym_340.aux_sym_7739 a).aux_decl_350 (optionDef_78 a ψ (i, ω)) = (a i).aux_decl_350 (ψ i ω) := by
  simp only [aux_sym_340.aux_decl_350]
  erw [Fintype.sum_option, Fintype.sum_sigma, sum_eq_single i]
  · simp [aux_sym_340.aux_sym_7739, optionDef_78, add_comm]
  · exact fun j _ hj => sum_eq_zero fun y _ =>
      congrArg (fun o => Option.elim o 0 ((a j).wt y)) (aux_eq_lem_5342 hj ω y)
  · exact fun h => absurd (mem_univ i) h

theorem aux_eq_lem_1730 {i : ι} {ω : A} {s' : ι × A} {l : (a i).L}
    (h : optionDef_78 a ψ (i, ω) (some ⟨i, l⟩) = optionDef_78 a ψ s' (some ⟨i, l⟩)) :
    i = s'.1 ∧ ψ i ω l = ψ i s'.2 l := by
  obtain ⟨j, ω'⟩ := s'
  rw [aux_eq_lem_13190] at h
  by_cases hi : i = j
  · subst hi
    rw [aux_eq_lem_13190] at h
    exact ⟨rfl, Option.some.inj h⟩
  · rw [aux_eq_lem_5342 hi] at h
    cases h

theorem aux_eq_lem_13680 {a' : ι → aux_sym_340 A} {ψ' : ∀ i, A → ∀ l, (a' i).X l} {j : ι} {l : (a j).L}
    {l' : (a' j).L} (hl : ∀ ω ω', ψ' j ω l' = ψ' j ω' l' → ψ j ω l = ψ j ω' l) {s s' : ι × A}
    (h : optionDef_78 a' ψ' s (some ⟨j, l'⟩) = optionDef_78 a' ψ' s' (some ⟨j, l'⟩)) :
    optionDef_78 a ψ s (some ⟨j, l⟩) = optionDef_78 a ψ s' (some ⟨j, l⟩) := by
  obtain ⟨i, ω⟩ := s
  obtain ⟨i', ω'⟩ := s'
  by_cases hi : j = i
  · subst hi
    obtain ⟨h1, h2⟩ := aux_eq_lem_1730 h
    dsimp only at h1 h2
    subst h1
    rw [aux_eq_lem_13190, aux_eq_lem_13190, hl _ _ h2]
  · have hi' : j ≠ i' := by
      rintro rfl
      rw [aux_eq_lem_5342 hi, aux_eq_lem_13190] at h
      cases h
    rw [aux_eq_lem_5342 hi, aux_eq_lem_5342 hi']
end aux_sym_7739

section link
variable [Fintype A] [Fintype B] (s : ℝ) {t : aux_sym_340 B} {u : aux_sym_340 A} {χ : B → ∀ l, t.X l}
  {ψ : A → ∀ l, u.X l}

def auxDef_8613 (k : B → A → ℚ) (χ : B → ∀ l, t.X l) (ψ : A → ∀ l, u.X l) (σ : B × A) :
    ∀ v, (aux_sym_307 s t u k).X v :=
  Sum.rec (χ σ.1) (ψ σ.2)

theorem aux_lem_23752 (k : B → A → ℚ) (ht : AuxNs3160 t χ) (hu : AuxNs3160 u ψ) :
    AuxNs1640 (aux_sym_307 s t u k) (fun σ => k σ.1 σ.2) (auxDef_8613 s k χ ψ) := by
  intro z
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun β _ => sum_congr rfl fun α _ => ?_
  have e : z = auxDef_8613 s k χ ψ (β, α) ↔
      (fun l => z (.inl l) : ∀ l, t.X l) = χ β ∧ (fun l => z (.inr l) : ∀ l, u.X l) = ψ α := by
    refine ⟨by rintro rfl; exact ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ => funext fun v => ?_⟩
    cases v with
    | inl l => exact congrFun h1 l
    | inr l => exact congrFun h2 l
  refine (congrArg₂ (fun x y => k β α * x * y) (ht β _) (hu α _)).trans ?_
  by_cases h1 : (fun l => z (.inl l) : ∀ l, t.X l) = χ β
  · by_cases h2 : (fun l => z (.inr l) : ∀ l, u.X l) = ψ α
    · rw [ite_eq_left (e.2 ⟨h1, h2⟩)]
      exact (congrArg₂ (fun x y => k β α * x * y) (ite_eq_left h1) (ite_eq_left h2)).trans (by simp)
    · rw [ite_eq_right fun h => h2 (e.1 h).2]
      exact (congrArg (k β α * _ * ·) (ite_eq_right h2)).trans (mul_zero _)
  · rw [ite_eq_right fun h => h1 (e.1 h).1]
    exact (congrArg (fun x => k β α * x * _) (ite_eq_right h1)).trans (by simp)

theorem aux_eq_lem_432 (k : B → A → ℚ) (σ : B × A) :
    (aux_sym_307 s t u k).aux_decl_350 (auxDef_8613 s k χ ψ σ) = t.aux_decl_350 (χ σ.1) + u.aux_decl_350 (ψ σ.2) := by
  simp only [aux_sym_10314.aux_decl_350, aux_sym_340.aux_decl_350]
  erw [Fintype.sum_sum_type]
  exact add_add_add_comm _ _ _ _
end link

section pair
variable [Fintype A] (s : ℝ) {t u : aux_sym_340 A} {χ : A → ∀ l, t.X l} {ψ : A → ∀ l, u.X l}

def auxDef_9793 (χ : A → ∀ l, t.X l) (ψ : A → ∀ l, u.X l) (ω : A) : ∀ v, (aux_sym_352 s t u).X v :=
  Sum.rec (χ ω) (ψ ω)

open Classical in
theorem aux_lem_1720 (ht : AuxNs3160 t χ) (hu : AuxNs3160 u ψ) :
    AuxNs1640 (aux_sym_352 s t u) (fun _ => 1) (auxDef_9793 s χ ψ) := by
  refine AuxNs1640.up ?_ _
  have h := (aux_lem_23752 s (fun β α => if β = α then 1 else 0) ht hu).aux_decl_105
    (f := fun ω : A => (ω, ω)) (fun _ _ e => congrArg Prod.fst e)
    fun σ hσ => ite_eq_right fun e => hσ ⟨σ.1, Prod.ext rfl e⟩
  have e : (fun σ : A × A => if σ.1 = σ.2 then (1 : ℚ) else 0) ∘ (fun ω => (ω, ω)) = fun _ => 1 :=
    funext fun _ => ite_eq_left rfl
  exact e ▸ h

theorem log_card_lem_13 (ω : A) :
    (aux_sym_352 s t u).aux_decl_350 (auxDef_9793 s χ ψ ω) =
      t.aux_decl_350 (χ ω) + u.aux_decl_350 (ψ ω) - s * Real.log (Fintype.card A) := by
  refine (aux_eq_lem_4311 _ _ _).trans ?_
  rw [sub_eq_add_neg]
  exact congrArg (· + _) (aux_eq_lem_432 s _ (ω, ω))
end pair

section aux_sym_5631
variable [Fintype A] [Fintype ι] [Fintype κ] (s : ℝ) {b : κ → aux_sym_340 A} {a : ι → aux_sym_340 A}
  (m : Matrix κ ι ℚ) {χ : ∀ k, A → ∀ l, (b k).X l} {ψ : ∀ i, A → ∀ l, (a i).X l}

def auxDef_13626 (χ : ∀ k, A → ∀ l, (b k).X l) (ψ : ∀ i, A → ∀ l, (a i).X l) (σ : (κ × ι) × A) :
    ∀ v, (aux_sym_5631 s b a m).X v := Sum.rec (optionDef_78 b χ (σ.1.1, σ.2)) (optionDef_78 a ψ (σ.1.2, σ.2))

open Classical in
theorem aux_lem_1055 (hb : ∀ k, AuxNs3160 (b k) (χ k)) (ha : ∀ i, AuxNs3160 (a i) (ψ i)) :
    AuxNs1640 (aux_sym_5631 s b a m) (fun σ => m σ.1.1 σ.1.2) (auxDef_13626 s m χ ψ) := by
  refine AuxNs1640.up ?_ _
  have h := (aux_lem_23752 s (fun β α => if β.2 = α.2 then m β.1 α.1 else 0) (aux_lem_30571 hb)
    (aux_lem_30571 ha)).aux_decl_105 (f := fun σ : (κ × ι) × A => ((σ.1.1, σ.2), (σ.1.2, σ.2)))
    (fun _ _ e => Prod.ext (Prod.ext (congrArg (·.1.1) e) (congrArg (·.2.1) e))
      (congrArg (·.1.2) e))
    fun σ hσ => ite_eq_right fun e => hσ ⟨((σ.1.1, σ.2.1), σ.1.2), Prod.ext rfl (Prod.ext rfl e)⟩
  have e : (fun σ : (κ × A) × ι × A => if σ.1.2 = σ.2.2 then m σ.1.1 σ.2.1 else 0) ∘
      (fun σ : (κ × ι) × A => ((σ.1.1, σ.2), (σ.1.2, σ.2))) = fun σ => m σ.1.1 σ.1.2 :=
    funext fun _ => ite_eq_left rfl
  exact e ▸ h

theorem log_card_lem_17 (σ : (κ × ι) × A) : (aux_sym_5631 s b a m).aux_decl_350 (auxDef_13626 s m χ ψ σ) =
    (b σ.1.1).aux_decl_350 (χ _ σ.2) + (a σ.1.2).aux_decl_350 (ψ _ σ.2) - s * Real.log (Fintype.card A) := by
  refine (aux_eq_lem_4311 _ _ _).trans ?_
  rw [sub_eq_add_neg]
  refine congrArg (· + _) ((aux_eq_lem_432 s _ ((σ.1.1, σ.2), (σ.1.2, σ.2))).trans ?_)
  rw [aux_eq_lem_8924, aux_eq_lem_8924]

theorem aux_lem_3890 {M : Type} {aux_sym_5829 : A → M} {p : AuxNs119}
    (h : ∀ i, ∃ l, (a i).d l = p ∧ ∀ ω ω', ψ i ω l = ψ i ω' l → aux_sym_5829 ω = aux_sym_5829 ω') :
    AuxNs6446 (aux_sym_5631 s b a m) (auxDef_13626 s m χ ψ) p fun σ => (σ.1.2, aux_sym_5829 σ.2) := by
  intro σ σ' H
  obtain ⟨l, hp, hl⟩ := h σ.1.2
  obtain ⟨e1, e2⟩ := aux_eq_lem_1730 (a := a) (ψ := ψ) (ω := σ.2) (s' := (σ'.1.2, σ'.2)) (l := l)
    (H (.inr (some ⟨σ.1.2, l⟩)) hp)
  exact Prod.ext e1 (hl _ _ e2)

theorem aux_lem_11852 {M : Type} {aux_sym_5829 : A → M} {p : AuxNs119}
    (h : ∀ k, ∃ l, (b k).d l = p ∧ ∀ ω ω', χ k ω l = χ k ω' l → aux_sym_5829 ω = aux_sym_5829 ω') :
    AuxNs6446 (aux_sym_5631 s b a m) (auxDef_13626 s m χ ψ) (p + !₂[0, s]) fun σ => (σ.1.1, aux_sym_5829 σ.2) := by
  intro σ σ' H
  obtain ⟨l, hp, hl⟩ := h σ.1.1
  obtain ⟨e1, e2⟩ := aux_eq_lem_1730 (a := b) (ψ := χ) (ω := σ.2) (s' := (σ'.1.1, σ'.2)) (l := l)
    (H (.inl (some ⟨σ.1.1, l⟩)) (congrArg (· + !₂[0, s]) hp))
  exact Prod.ext e1 (hl _ _ e2)
end aux_sym_5631

end aux_sym_4249.AuxNs65.AuxNs2244
