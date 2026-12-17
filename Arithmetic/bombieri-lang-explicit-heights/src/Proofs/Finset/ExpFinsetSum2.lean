module

public import Proofs.Topology.FilterExpLog

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs2244
open Flat (aux_sym_9435)

variable {S : Type} [Fintype S] {μ : S → ℚ} {a b : aux_sym_10314} {φ : S → ∀ v, a.X v} {ψ : S → ∀ v, b.X v}

def AuxNs1640 (a : aux_sym_10314) (μ : S → ℚ) (φ : S → ∀ v, a.X v) : Prop :=
  ∀ x, a.T x = ∑ s, haveI := Classical.propDecidable (x = φ s); if x = φ s then μ s else 0

def AuxNs6446 (a : aux_sym_10314) (φ : S → ∀ v, a.X v) (p : AuxNs119) {M : Type} (aux_sym_5829 : S → M) : Prop :=
  ∀ s s', (∀ v, a.y v = p → φ s v = φ s' v) → aux_sym_5829 s = aux_sym_5829 s'

theorem AuxNs1640.aux_lem_426 (h : AuxNs1640 a μ φ) {x} (hx : a.T x ≠ 0) : ∃ s, x = φ s := by
  by_contra aux_sym_8036
  push Not at aux_sym_8036
  exact hx (by rw [h x]; exact sum_eq_zero fun s _ => ite_eq_right (aux_sym_8036 s))

theorem aux_lem_29556 (hφ : Function.Injective φ) (h1 : ∀ s, a.T (φ s) = μ s)
    (h0 : ∀ x, a.T x ≠ 0 → ∃ s, x = φ s) : AuxNs1640 a μ φ := fun x => by
  by_cases hx : ∃ s, x = φ s
  · obtain ⟨s, rfl⟩ := hx
    rw [sum_eq_single s (fun s' _ aux_sym_8036 => ite_eq_right fun h => aux_sym_8036 (hφ h).symm) (by simp), ite_eq_left rfl, h1]
  · rw [sum_eq_zero fun s _ => ite_eq_right fun h => hx ⟨s, h⟩]
    exact not_not.1 fun h => hx (h0 x h)

theorem AuxNs1640.up (h : AuxNs1640 a μ φ) (c : ℝ) : AuxNs1640 (a.up c) μ φ := h

theorem AuxNs1640.aux_sym_89 {S' : Type} [Fintype S'] (h : AuxNs1640 a μ φ) (e : S' ≃ S) : AuxNs1640 a (μ ∘ e) (φ ∘ e) := fun x => by
  classical
  rw [h x, ← e.sum_comp]
  rfl

theorem AuxNs1640.aux_decl_105 {S' : Type} [Fintype S'] (h : AuxNs1640 a μ φ) {f : S' → S} (hf : Function.Injective f)
    (h0 : ∀ s ∉ Set.range f, μ s = 0) : AuxNs1640 a (μ ∘ f) (φ ∘ f) := fun x =>
  (h x).trans (Fintype.sum_of_injective f hf _ _ (fun s hs => by rw [h0 s hs, ite_self]) fun _ => rfl).symm

theorem AuxNs1640.aux_eq_zero_lem_1634 [IsEmpty S] (h : AuxNs1640 a μ φ) (F : Flat) (G : ℝ) : a.ex F G = 0 := by
  have : a.T = 0 := funext fun x => by rw [h x]; simp
  simp [aux_sym_10314.ex, this]

theorem aux_eq_lem_4311 (a : aux_sym_10314) (c : ℝ) (x) : (a.up c).aux_decl_350 x = a.aux_decl_350 x + c :=
  (add_assoc _ _ _).symm

open Classical in
def finsetDef_21 (a b : aux_sym_10314) (φ : S → ∀ v, a.X v) (ψ : S → ∀ v, b.X v) : AuxStruct15 ℚ a.X b.X a.y b.y where
  Z := (univ.image a.y ∪ univ.image b.y : Finset AuxNs119)
  place z := z
  p v := ⟨a.y v, by simp⟩
  p' v := ⟨b.y v, by simp⟩
  hp _ := rfl
  hp' _ := rfl
  A z x x' := if ∃ s, (∀ v, a.y v = z → x v = φ s v) ∧ ∀ v, b.y v = z → x' v = ψ s v then 1 else 0
  loc z x₁ x₂ x₁' x₂' h h' := by
    refine if_congr (exists_congr fun s => and_congr ?_ ?_) rfl rfl
    · exact forall_congr' fun v => forall_congr' fun aux_sym_6589 => by rw [h v (Subtype.ext aux_sym_6589)]
    · exact forall_congr' fun v => forall_congr' fun aux_sym_6589 => by rw [h' v (Subtype.ext aux_sym_6589)]

theorem aux_eq_lem_16659 (hk : ∀ v, AuxNs6446 b ψ (a.y v) fun s => φ s v) {x} {s : S}
    (h : ∀ z, (finsetDef_21 a b φ ψ).A z x (ψ s) ≠ 0) : x = φ s := by
  funext v
  have hz := h ((finsetDef_21 a b φ ψ).p v)
  simp only [finsetDef_21, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hz
  obtain ⟨s', h1, h2⟩ := hz
  exact (h1 v rfl).trans (hk v s' s fun u hu => (h2 u hu).symm)

open Classical in
theorem prod_eq_lem_32 (hk : ∀ v, AuxNs6446 b ψ (a.y v) fun s => φ s v) (x) (s : S) :
    ∏ z, (finsetDef_21 a b φ ψ).A z x (ψ s) = if x = φ s then 1 else 0 := by
  split_ifs with hx
  · exact prod_eq_one fun z _ => ite_eq_left ⟨s, fun v _ => congrFun hx v, fun _ _ => rfl⟩
  · by_contra aux_sym_8036
    exact hx (aux_eq_lem_16659 hk fun z => prod_ne_zero_iff.1 aux_sym_8036 z (mem_univ z))

theorem AuxNs1640.aux_sym_4418 (ha : AuxNs1640 a μ φ) (hb : AuxNs1640 b μ ψ) (hk : ∀ v, AuxNs6446 b ψ (a.y v) fun s => φ s v)
    (hw : ∀ s, a.aux_decl_350 (φ s) ≤ b.aux_decl_350 (ψ s)) : a.aux_sym_7606 b := by
  classical
  refine aux_sym_10314.AuxNs57.aux_sym_4418 ⟨finsetDef_21 a b φ ψ, fun x => ?_, fun x x' hx' hA => ?_⟩
  · simp only [hb _, mul_sum]
    rw [ha x, sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_eq_single (ψ s) (fun x' _ aux_sym_8036 => by rw [ite_eq_right aux_sym_8036, mul_zero]) (by simp), prod_eq_lem_32 hk,
      ite_eq_left rfl, ite_mul, one_mul, zero_mul]
    congr
  · obtain ⟨s, rfl⟩ := hb.aux_lem_426 hx'
    rw [aux_eq_lem_16659 hk hA]
    exact hw s

theorem AuxNs1640.aux_lem_7908 (ha : AuxNs1640 a μ φ) (hb : AuxNs1640 b μ ψ) (hk : ∀ v, AuxNs6446 b ψ (a.y v) fun s => φ s v) {c : ℝ}
    (hw : ∀ s, a.aux_decl_350 (φ s) ≤ b.aux_decl_350 (ψ s) + c) (F : Flat) {G : ℝ} (hG : 0 < G) :
    a.ex F G ≤ Real.exp (c / G) * b.ex F G := by
  rw [← aux_sym_10314.aux_eq_lem_1656]
  exact (ha.aux_sym_4418 (hb.up c) hk fun s => (hw s).trans_eq (aux_eq_lem_4311 b c _).symm).aux_lem_7908 F hG

def auxDef_13469 {S' : Type} (a b : aux_sym_10314) (φ : S → ∀ v, a.X v) (ψ : S' → ∀ v, b.X v) (s : S × S') : ∀ v, (a.mul b).X v :=
  Sum.rec (φ s.1) (ψ s.2)

theorem AuxNs1640.mul {S' : Type} [Fintype S'] {ν : S' → ℚ} {ψ : S' → ∀ v, b.X v} (ha : AuxNs1640 a μ φ)
    (hb : AuxNs1640 b ν ψ) : AuxNs1640 (a.mul b) (fun s => μ s.1 * ν s.2) (auxDef_13469 a b φ ψ) := fun x => by
  refine (congrArg₂ (· * ·) (ha _) (hb _)).trans ?_
  rw [sum_mul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => sum_congr rfl fun s' _ => ?_
  by_cases h : x = auxDef_13469 a b φ ψ (s, s')
  · subst h
    exact (congrArg₂ (· * ·) (ite_eq_left rfl) (ite_eq_left rfl)).trans (ite_eq_left rfl).symm
  · rw [ite_eq_right h]
    by_contra aux_sym_8036
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 aux_sym_8036
    refine h (funext ?_)
    rintro (v | v)
    exacts [congrFun (not_not.1 fun h => h1 (ite_eq_right h)) v, congrFun (not_not.1 fun h => h2 (ite_eq_right h)) v]

theorem aux_lem_4857 {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (M : Type) [Fintype M] (y : V → AuxNs119) :
    AuxNs1640 (aux_sym_10314.aux_sym_303 M y) (fun _ : M => 1) fun m _ => m := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine aux_lem_29556 (fun _ _ h => congrFun h v₀) (fun _ => ite_eq_left fun _ _ => rfl) fun x hx => ?_
  refine ⟨x v₀, funext fun v => ?_⟩
  by_contra aux_sym_8036
  exact hx (ite_eq_right fun h => aux_sym_8036 (h v v₀))

variable {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q]

open Classical in
def ext (a : aux_sym_10314) (μ : S → ℚ) (φ : S → ∀ v, a.X v) (aux_sym_5829 : S → M) (q : Q → AuxNs119) : aux_sym_10314 where
  V := a.V ⊕ Q
  X := Sum.rec a.X fun _ => M
  h_step_24426 := Sum.rec a.h_step_24426 fun _ => inferInstance
  T x := ∑ s, haveI := Classical.propDecidable (x = Sum.rec (φ s) fun _ => aux_sym_5829 s)
    if x = Sum.rec (φ s) (fun _ => aux_sym_5829 s) then μ s else 0
  y := Sum.elim a.y q
  wt := Sum.rec a.wt fun _ _ => 0
  aux_sym_6643 := a.aux_sym_6643

def auxDef_10479 (a : aux_sym_10314) (μ : S → ℚ) (φ : S → ∀ v, a.X v) (aux_sym_5829 : S → M) (q : Q → AuxNs119) (s : S) :
    ∀ v, (ext a μ φ aux_sym_5829 q).X v := Sum.rec (φ s) fun _ => aux_sym_5829 s

theorem aux_lem_14794 (aux_sym_5829 : S → M) (q : Q → AuxNs119) : AuxNs1640 (ext a μ φ aux_sym_5829 q) μ (auxDef_10479 a μ φ aux_sym_5829 q) := fun _ => rfl

theorem aux_eq_lem_855 (aux_sym_5829 : S → M) (q : Q → AuxNs119) (s : S) :
    (ext a μ φ aux_sym_5829 q).aux_decl_350 (auxDef_10479 a μ φ aux_sym_5829 q s) = a.aux_decl_350 (φ s) :=
  congrArg (· + a.aux_sym_6643) <| (Fintype.sum_sum_type _).trans <| (congrArg (_ + ·) sum_const_zero).trans (add_zero _)

theorem AuxNs6446.ext {p : AuxNs119} {N : Type} {l : S → N} (h : AuxNs6446 a φ p l) (aux_sym_5829 : S → M) (q : Q → AuxNs119) :
    AuxNs6446 (ext a μ φ aux_sym_5829 q) (auxDef_10479 a μ φ aux_sym_5829 q) p l :=
  fun s s' hs => h s s' fun v aux_sym_6589 => hs (.inl v) aux_sym_6589

theorem aux_sym_5785 (aux_sym_5829 : S → M) (q : Q → AuxNs119) (p : Q) :
    AuxNs6446 (ext a μ φ aux_sym_5829 q) (auxDef_10479 a μ φ aux_sym_5829 q) (q p) aux_sym_5829 :=
  fun _ _ hs => hs (.inr p) rfl

omit [Fintype S] in
theorem aux_sym_7578 (v : a.V) : AuxNs6446 a φ (a.y v) fun s => φ s v := fun _ _ hs => hs v rfl

omit [Fintype S] in
theorem AuxNs6446.mono {p : AuxNs119} {N N' : Type} {l : S → N} {l' : S → N'} (h : AuxNs6446 a φ p l)
    (hl : ∀ s s', l s = l s' → l' s = l' s') : AuxNs6446 a φ p l' := fun s s' hs => hl s s' (h s s' hs)

def auxDef_12377 (a : aux_sym_10314) (φ : S → ∀ v, a.X v) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → AuxNs119) (s : S) :
    ∀ v, (a.aux_sym_5038 v₀ c q).X v := Sum.rec (φ s) fun _ => c (φ s v₀)

theorem AuxNs1640.aux_sym_5038 (h : AuxNs1640 a μ φ) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → AuxNs119) :
    AuxNs1640 (a.aux_sym_5038 v₀ c q) μ (auxDef_12377 a φ v₀ c q) := fun x => by
  classical
  simp only [aux_sym_10314.aux_sym_5038]
  split_ifs with hx
  · refine (h _).trans <| sum_congr rfl fun s _ => if_congr ⟨fun h => funext ?_, fun h => ?_⟩ rfl rfl
    · rintro (v | p)
      exacts [congrFun h v, (hx p).trans (congrArg c (congrFun h v₀))]
    · subst h
      rfl
  · exact (sum_eq_zero fun s _ => ite_eq_right fun h => hx (by subst h; exact fun _ => rfl)).symm

omit [Fintype S] in
theorem aux_eq_lem_10015 (v₀ : a.V) (c : a.X v₀ → M) (q : Q → AuxNs119) (s : S) :
    (a.aux_sym_5038 v₀ c q).aux_decl_350 (auxDef_12377 a φ v₀ c q s) = a.aux_decl_350 (φ s) :=
  congrArg (· + a.aux_sym_6643) <| (Fintype.sum_sum_type _).trans <| (congrArg (_ + ·) sum_const_zero).trans (add_zero _)

end aux_sym_4249.AuxNs65.AuxNs2244
