import Proofs.WittVector.WittMvpolyFinrank2
import Foundations.WittVector.WittMvpolyPoly4

section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs27
open aux_sym_6310

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : aux_sym_6440 S} {α m : ℕ} {γ δ : ℤ}
  {a b : WittVector p S}

omit [Fact p.Prime] in
theorem AuxNs3116.aux_lem_16225 (hΦ : Monotone Φ.F) (ha : AuxNs3116 p Φ α γ m a) {j : ℕ} (hj : j ≤ m) :
    aux_sym_3264 Φ (γ + α * j) j a := fun i hi =>
  hΦ (mul_le_mul_of_nonneg_right (by gcongr) (by positivity)) (ha i (hi.trans hj))

omit [Fact p.Prime] in
theorem AuxNs3116.mono (hΦ : Monotone Φ.F) (ha : AuxNs3116 p Φ α γ m a) (h : γ ≤ δ) :
    AuxNs3116 p Φ α δ m a :=
  fun j hj => hΦ (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (ha j hj)

theorem AuxNs3116.aux_sym_256 : AuxNs3116 p Φ α γ m (0 : WittVector p S) := fun j _ => by
  rw [WittVector.zero_coeff]
  exact zero_mem _

theorem AuxNs3116.add (hΦ : Monotone Φ.F) (ha : AuxNs3116 p Φ α γ m a) (hb : AuxNs3116 p Φ α γ m b) :
    AuxNs3116 p Φ α γ m (a + b) :=
  fun j hj => (aux_sym_3264.add (ha.aux_lem_16225 hΦ hj) (hb.aux_lem_16225 hΦ hj)) j le_rfl

theorem AuxNs3116.aux_sym_191 (hΦ : Monotone Φ.F) (ha : AuxNs3116 p Φ α γ m a) : AuxNs3116 p Φ α γ m (-a) :=
  fun j hj => (aux_sym_3264.aux_sym_191 (ha.aux_lem_16225 hΦ hj)) j le_rfl

theorem AuxNs3116.aux_sym_39 (hΦ : Monotone Φ.F) {ι : Type} {t : Finset ι} {c : ι → WittVector p S}
    (h : ∀ i ∈ t, AuxNs3116 p Φ α γ m (c i)) : AuxNs3116 p Φ α γ m (∑ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact AuxNs3116.aux_sym_256
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add hΦ
        (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

omit [Fact p.Prime] in
theorem AuxNs3116.aux_lem_9899 (hΦ : Monotone Φ.F) (ha : aux_sym_3264 Φ γ m a) : AuxNs3116 p Φ α γ m a :=
  fun j hj => hΦ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (by positivity))
    (ha j hj)

omit [Fact p.Prime] in
theorem AuxNs3116.of_coeff_lem_21 (hΦ : Monotone Φ.F) (ha : aux_sym_3264 Φ γ m a) (h0 : a.coeff 0 = 0) :
    AuxNs3116 p Φ α (γ - α) m a := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [h0]
    exact zero_mem _
  · refine hΦ (mul_le_mul_of_nonneg_right ?_ (by positivity)) (ha j hj)
    have h1 : (1 : ℤ) ≤ j := by exact_mod_cast hj0
    have hα : (0 : ℤ) ≤ α := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 hα]

theorem AuxNs3116.aux_sym_3879 {i : ℕ} {x : S} (hx : x ∈ Φ.F ((γ + α * i) * (p : ℤ) ^ i)) :
    AuxNs3116 p Φ α γ m (WittMvpolyNs16.aux_sym_3879 p i x) := by
  intro j _
  rw [WittMvpolyNs16.coeff_eq_lem_31]
  split_ifs with h
  · subst h
    exact hx
  · exact zero_mem _

theorem AuxNs3116.congr (ha : AuxNs3116 p Φ α γ m a)
    (h : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b) : AuxNs3116 p Φ α γ m b := by
  intro j hj
  have := congrArg (fun x => x.coeff ⟨j, Nat.lt_succ_of_le hj⟩) h
  simp only [WittVector.coeff_truncate] at this
  rw [← this]
  exact ha j hj

theorem AuxNs3116.mul [CharP S p] (hΦ : Monotone Φ.F) (ha : AuxNs3116 p Φ α γ m a)
    (hb : AuxNs3116 p Φ α δ m b) :
    AuxNs3116 p Φ α (γ + δ) m (a * b) := by
  refine AuxNs3116.congr (a := (∑ i ∈ Finset.range (m + 1), WittMvpolyNs16.aux_sym_3879 p i (a.coeff i)) *
    (∑ i ∈ Finset.range (m + 1), WittMvpolyNs16.aux_sym_3879 p i (b.coeff i))) ?_ ?_
  · rw [Finset.sum_mul_sum]
    refine AuxNs3116.aux_sym_39 hΦ fun i hi => AuxNs3116.aux_sym_39 hΦ fun l hl => ?_
    rw [WittMvpolyNs16.aux_eq_lem_15772]
    apply AuxNs3116.aux_sym_3879
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hl' : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have h1 := Φ.pow (ha i hi') (p ^ l)
    have h2 := Φ.pow (hb l hl') (p ^ i)
    convert Φ.mul h1 h2 using 2
    push_cast
    ring
  · rw [map_mul, map_mul, ← WittMvpolyNs16.witt_finset_mem_lem_2, ← WittMvpolyNs16.witt_finset_mem_lem_2]

def wittDef_4 (hΦ : Monotone Φ.F) (α : ℕ) (γ : ℤ) (m : ℕ) : AddSubgroup (WittVector p S) where
  carrier := {a | AuxNs3116 p Φ α γ m a}
  add_mem' ha hb := AuxNs3116.add hΦ ha hb
  zero_mem' := AuxNs3116.aux_sym_256
  neg_mem' ha := AuxNs3116.aux_sym_191 hΦ ha

def wittDef_23 [CharP S p] (hΦ : Monotone Φ.F) (α m : ℕ) : aux_sym_6440 (WittVector p S) where
  F γ := wittDef_4 hΦ α γ m
  one := by
    show AuxNs3116 p Φ α 0 m 1
    exact AuxNs3116.aux_lem_9899 hΦ aux_sym_3264.aux_sym_62
  mul {x y u v} hu aux_sym_6589 := by
    show AuxNs3116 p Φ α (x + y) m (u * v)
    exact AuxNs3116.mul hΦ hu aux_sym_6589

theorem witt_coeff_lt_lem_2 (j : ℕ) (a b : WittVector p S) :
    (a + b).coeff j - a.coeff j - b.coeff j
      = (WittVector.select (· < j) a + WittVector.select (· < j) b).coeff j := by
  classical
  let P : ℕ → Prop := fun l => l < j
  have aux_sym_10991 : ∀ (Q : ℕ → Prop) [DecidablePred Q] (x : WittVector p S) (l : ℕ),
      (WittVector.select Q x).coeff l = if Q l then x.coeff l else 0 := by
    intro Q _ x l
    simp [WittVector.select]
  set c := WittVector.select P a + WittVector.select P b with hc
  set a2 := WittVector.select (fun i => ¬P i) a
  set aux_sym_6691 := WittVector.select (fun i => ¬P i) b
  set c2 := WittVector.select (fun i => ¬P i) c
  have hi : ∀ (x : WittVector p S), ∀ l < j, (WittVector.select (fun i => ¬P i) x).coeff l = 0 := by
    intro x l hl
    rw [aux_sym_10991]
    simp [P, hl]
  have e : a + b = WittVector.select P c + (c2 + (a2 + aux_sym_6691)) := by
    have aux_sym_10896 : WittVector.select P a + a2 = a := WittVector.select_add_select_not P a
    have aux_sym_8738 : WittVector.select P b + aux_sym_6691 = b := WittVector.select_add_select_not P b
    rw [← add_assoc, WittVector.select_add_select_not, hc]
    linear_combination -aux_sym_10896 - aux_sym_8738
  have hab := AuxNs199.coeff_eq_zero_of_witt_lem_2 (hi a) (hi b)
  have hcab := AuxNs199.coeff_eq_zero_of_witt_lem_2 (x := c2) (hi c) hab.1
  rw [e, WittVector.coeff_add_of_disjoint j, hcab.2, hab.2]
  · rw [aux_sym_10991]
    simp only [P, lt_irrefl, ↓reduceIte]
    have h1 : c2.coeff j = c.coeff j := by rw [aux_sym_10991]; simp [P]
    have h2 : a2.coeff j = a.coeff j := by rw [aux_sym_10991]; simp [P]
    have h3 : aux_sym_6691.coeff j = b.coeff j := by rw [aux_sym_10991]; simp [P]
    rw [h1, h2, h3]
    ring
  · intro l
    by_cases hl : l < j
    · exact Or.inr (hcab.1 l hl)
    · left
      rw [aux_sym_10991]
      simp [P, hl]

omit [Fact p.Prime] in
theorem AuxNs3116.witt_lt_lem (hΦ : Monotone Φ.F) (ha : AuxNs3116 p Φ α γ m a) {j : ℕ} (hj : j ≤ m) :
    aux_sym_3264 Φ (γ - α + α * j) j (WittVector.select (· < j) a) := by
  intro l hl
  have aux_sym_10991 : (WittVector.select (· < j) a).coeff l = if l < j then a.coeff l else 0 := by
    simp [WittVector.select]
  rw [aux_sym_10991]
  split_ifs with h
  · refine hΦ (mul_le_mul_of_nonneg_right ?_ (by positivity)) (ha l (hl.trans hj))
    have h1 : (l : ℤ) + 1 ≤ j := by exact_mod_cast h
    have hα : (0 : ℤ) ≤ α := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 hα]
  · exact zero_mem _

theorem AuxNs3116.coeff_mem_lem_21 (hΦ : Monotone Φ.F) (ha : AuxNs3116 p Φ α γ m a)
    (hb : AuxNs3116 p Φ α γ m b) {j : ℕ}
    (hj : j ≤ m) : (a + b).coeff j - a.coeff j - b.coeff j ∈ Φ.F
        ((γ - α + α * j) * (p : ℤ) ^ j) := by
  rw [witt_coeff_lt_lem_2]
  exact (aux_sym_3264.add (ha.witt_lt_lem hΦ hj) (hb.witt_lt_lem hΦ hj)) j le_rfl

theorem AuxNs3116.coeff_sum_mem_of_witt_lem (hΦ : Monotone Φ.F) {ι : Type} (t : Finset ι) (c : ι → WittVector p S)
    (h : ∀ i ∈ t, AuxNs3116 p Φ α γ m (c i)) {j : ℕ} (hj : j ≤ m) :
    (∑ i ∈ t, c i).coeff j - ∑ i ∈ t, (c i).coeff j ∈ Φ.F ((γ - α + α * j) * (p : ℤ) ^ j) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, WittVector.zero_coeff, sub_self]
    exact zero_mem _
  | insert i t hi ih =>
    have hmem : ∀ l ∈ t, AuxNs3116 p Φ α γ m (c l) := fun l hl => h l (Finset.mem_insert_of_mem hl)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have e : (c i + ∑ l ∈ t, c l).coeff j - ((c i).coeff j + ∑ l ∈ t, (c l).coeff j)
        = ((c i + ∑ l ∈ t, c l).coeff j - (c i).coeff j - (∑ l ∈ t, c l).coeff j)
          + ((∑ l ∈ t, c l).coeff j - ∑ l ∈ t, (c l).coeff j) := by ring
    rw [e]
    exact add_mem (AuxNs3116.coeff_mem_lem_21 hΦ (h i (Finset.mem_insert_self _ _)) (AuxNs3116.aux_sym_39 hΦ hmem) hj)
      (ih hmem)

end aux_sym_5167.aux_sym_10678.AuxNs27

theorem aux_sym_5167.aux_sym_10678.AuxNs27.prime_lem_26 : ∀ (p : ℕ) [Fact p.Prime], aux_sym_5167.aux_sym_10678.AuxNs27.wittFinsetCoeffDef p := by
  intro p _ S _ _ Φ α m hΦ
  refine ⟨⟨wittDef_23 hΦ α m, fun γ δ h a ha => AuxNs3116.mono hΦ ha h, fun γ a => Iff.rfl⟩,
    fun γ a ha => ⟨AuxNs3116.aux_lem_9899 hΦ ha, fun h0 => AuxNs3116.of_coeff_lem_21 hΦ ha h0⟩,
    fun γ ι t c hc j _ hjm => AuxNs3116.coeff_sum_mem_of_witt_lem hΦ t c hc hjm⟩

end

end

section

noncomputable section

namespace aux_sym_5167.aux_sym_10678.AuxNs27

namespace AuxNs702

open MvPolynomial aux_sym_6310

section h_step_22373

def auxDef_10403 {S : Type} [Zero S] (step : (ℕ → S) → ℕ → S) (j : ℕ) : S :=
  step (fun k => if _h : k < j then auxDef_10403 step k else 0) j
termination_by j

theorem aux_eq_lem_10471 {S : Type} [Zero S] (step : (ℕ → S) → ℕ → S)
    (aux_sym_5024 : ∀ e e' j, (∀ k < j, e k = e' k) → step e j = step e' j) (j : ℕ) :
    auxDef_10403 step j = step (auxDef_10403 step) j := by
  rw [auxDef_10403]
  exact aux_sym_5024 _ _ _ fun k hk => by simp [hk]

end h_step_22373

section Degree

variable {K : Type} [Field K] {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}

theorem aux_sym_6705 {σ Λ : Type} [CommRing Λ] (i : σ) (Q : MvPolynomial σ Λ) :
    (pderiv i Q).totalDegree ≤ Q.totalDegree := by
  classical
  conv_lhs => rw [Q.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree hb))
  have e := tsub_add_cancel_of_le (tsub_le_self : b - Finsupp.single i 1 ≤ b)
  conv_rhs => rw [← e]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  exact Nat.le_add_left _ _

end Degree

section Basic

theorem coeff_le_of_witt_lem {p : ℕ} {S : Type} [CommRing S] (j n : ℕ) (a : WittVector p S) :
    (AuxNs199.aux_sym_79 j a).coeff n = if n ≤ j then a.coeff n else 0 := rfl

end Basic

section Witt

variable (p : ℕ) {K : Type} [Field K] {R : Type} [CommRing R] [Algebra K R]

variable {s : ℕ}

variable [Fact p.Prime] {H g : ℕ} {Φ : AuxNs6552 K R s H} {y : R} {ξ : Fin s → R}

end Witt

end AuxNs702

end aux_sym_5167.aux_sym_10678.AuxNs27

end

end

section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs27.AuxNs5739
open MvPolynomial aux_sym_6310 aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.aux_sym_10678.AuxNs27

section Weight
variable {p : ℕ}

theorem sum_lem_8 {σ : Type} [Fintype σ] (w : σ → ℕ) (b : σ →₀ ℕ) :
    Finsupp.weight w b = ∑ v, b v * w v := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp only [smul_eq_mul]

theorem finsupp_le_lem_9 {σ : Type} [Fintype σ] {w w' : σ → ℕ} (h : ∀ v, w v ≤ w' v) (b : σ →₀ ℕ) :
    Finsupp.weight w b ≤ Finsupp.weight w' b := by
  rw [sum_lem_8, sum_lem_8]
  exact Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (h v)

theorem aux_le_lem_2944 {s m : ℕ} (i : Fin s) (v : Fin s × Fin m) : aux_sym_1715 p i v ≤ aux_sym_10461 p v := by
  unfold aux_sym_1715 aux_sym_10461
  split_ifs
  · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  · exact Nat.zero_le _

variable [Fact p.Prime]

theorem finsupp_le_lem_6 {s m : ℕ} (b : Fin s × Fin m →₀ ℕ) (v : Fin s × Fin m) :
    b v ≤ Finsupp.weight (aux_sym_10461 p) b := by
  have aux_sym_6589 : 0 < aux_sym_10461 p v := by
    unfold aux_sym_10461
    exact Nat.mul_pos (Nat.succ_pos _) (pow_pos (Fact.out : p.Prime).pos _)
  rw [sum_lem_8]
  calc b v ≤ b v * aux_sym_10461 p v := Nat.le_mul_of_pos_right _ aux_sym_6589
    _ ≤ ∑ u, b u * aux_sym_10461 p u :=
      Finset.single_le_sum (f := fun u => b u * aux_sym_10461 p u) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ v)

theorem finsupp_le_lem_16 (s m N : ℕ) :
    {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (aux_sym_10461 p) b ≤ N}.Finite := by
  refine (Set.finite_range fun f : Fin s × Fin m → Fin (N + 1) =>
    Finsupp.equivFunOnFinite.symm fun v => (f v : ℕ)).subset fun b hb => ?_
  refine ⟨fun v => ⟨b v, Nat.lt_succ_of_le ((finsupp_le_lem_6 b v).trans hb)⟩, ?_⟩
  ext v
  simp

end Weight

section Shell
variable (p : ℕ) [Fact p.Prime] {s m : ℕ} (l : ℕ)

end Shell

section Degree
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {s H : ℕ} (Φ : AuxNs6552 K R s H)

end Degree

section Edge
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {R : Type} [CommRing R]
  [Algebra K R]
  {s H : ℕ} (Φ : AuxNs6552 K R s H)

end Edge

section Frames
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {R : Type} [CommRing R]
  [Algebra K R]
  {s H g m : ℕ} {Φ : AuxNs6552 K R s H} {B : Type} [DecidableEq B] (𝒯 : AuxNs150 p K Φ g B)
  (η : B → Fin m → aux_sym_7179 R s m) (N : ℕ)

end Frames

section auxDef_11387
variable {s m : ℕ}

variable (K : Type) [Field K]

end auxDef_11387

section Arithmetic

end Arithmetic

end aux_sym_5167.aux_sym_10678.AuxNs27.AuxNs5739

end

end

section

namespace aux_sym_5167.aux_sym_10678.AuxNs27

theorem finrank_linear_map_le_of_submodule_lem_2 {K U R ι : Type} [Field K] [AddCommGroup U] [Module K U]
    [Module.Finite K U] [AddCommGroup R] [Module K R] [DecidableEq ι] (st : ι → ℕ)
    (f : ι → U →ₗ[K] R) (W : ι → Submodule K R) (hW : ∀ n, Module.Finite K (W n))
    (hf : ∀ n u, (∀ n', st n' < st n → f n' u = 0) → f n u ∈ W n) (s : Finset ι) :
    (∀ n ∈ s, ∀ n', st n' < st n → n' ∈ s) →
      Module.finrank K U ≤
        Module.finrank K ↥(⨅ n ∈ s, LinearMap.ker (f n)) + ∑ n ∈ s, Module.finrank K (W n) := by
  induction s using Finset.induction_on_max_value st with
  | empty =>
    intro _
    have htop : (⨅ n ∈ (∅ : Finset ι), LinearMap.ker (f n)) = ⊤ :=
      le_antisymm le_top (le_iInf fun n => le_iInf fun h => by simp at h)
    rw [htop, finrank_top]
    exact Nat.le_add_right _ _
  | insert a s ha hmax ih =>
    intro aux_sym_446
    have h_step_42591 : ∀ n ∈ s, ∀ n', st n' < st n → n' ∈ s := by
      intro n hn n' hlt
      rcases Finset.mem_insert.mp (aux_sym_446 n (Finset.mem_insert_of_mem hn) n' hlt) with h | h
      · subst h; exact absurd (hmax n hn) (not_le.mpr hlt)
      · exact h
    have key := ih h_step_42591
    have aux_sym_7472 : ∀ u ∈ ⨅ n ∈ s, LinearMap.ker (f n), f a u ∈ W a := by
      intro u hu
      refine hf a u fun n' hlt => ?_
      rcases Finset.mem_insert.mp (aux_sym_446 a (Finset.mem_insert_self a s) n' hlt) with h | h
      · subst h; exact absurd hlt (lt_irrefl _)
      · simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hu
        exact hu n' h
    haveI := hW a
    let ψ := f a ∘ₗ (⨅ n ∈ s, LinearMap.ker (f n)).subtype
    have hrange : Module.finrank K (LinearMap.range ψ) ≤ Module.finrank K (W a) := by
      apply Submodule.finrank_mono
      rintro _ ⟨u, rfl⟩
      exact aux_sym_7472 u u.2
    have aux_sym_5181 : (LinearMap.ker ψ).map (⨅ n ∈ s, LinearMap.ker (f n)).subtype =
        ⨅ n ∈ insert a s, LinearMap.ker (f n) := by
      rw [LinearMap.ker_comp, Submodule.map_comap_subtype, Finset.iInf_insert]
      exact inf_comm _ _
    have hrn := LinearMap.finrank_range_add_finrank_ker ψ
    have hk : Module.finrank K (LinearMap.ker ψ) =
        Module.finrank K ↥(⨅ n ∈ insert a s, LinearMap.ker (f n)) := by
      rw [← aux_sym_5181, Submodule.finrank_map_subtype_eq]
    rw [Finset.sum_insert ha]
    omega

theorem aux_lem_6922 : ∀ (K : Type) [Field K], finrankSubmoduleLinearMapDef_8 K := by
  intro K _ U R ι _ _ _ _ _ _ st f W hW hf hlt
  classical
  have h := finrank_linear_map_le_of_submodule_lem_2 st f W hW hf Finset.univ
    (fun _ _ _ _ => Finset.mem_univ _)
  have hpos : 0 < Module.finrank K ↥(⨅ n ∈ (Finset.univ : Finset ι), LinearMap.ker (f n)) := by
    omega
  obtain ⟨⟨u, hu⟩, aux_sym_8036⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  refine ⟨u, fun h0 => aux_sym_8036 (Subtype.ext h0), fun n => ?_⟩
  simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hu
  exact hu n (Finset.mem_univ n)

end aux_sym_5167.aux_sym_10678.AuxNs27

end
