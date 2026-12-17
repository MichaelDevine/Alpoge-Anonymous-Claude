import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixDetMem5
import Proofs.Matrix.MatrixFinsetSum

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_3620.AuxNs931
open Finset AuxNs6402 AuxNs6402.A Real
open scoped ContDiff

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : List (aux_sym_6047 ι)} {α D : ℕ}

theorem aux_sym_8131 {κ : Type} (hL : AuxNs423 α L) {F : κ → aux_sym_6047 ι} (hF : ∀ a, aux_sym_10453 (F a) ∧ ∀ j, aux_decl_266 j (F a) ∈ W (F a :: L) ^ α)
    (l : List κ) : AuxNs423 α (l.map F ++ L) := by
  induction l with
  | nil => exact hL
  | cons a l ih => exact ⟨ih, (hF a).1, fun j => aux_sym_60 (List.cons_subset_cons _ (List.subset_append_right ..)) ((hF a).2 j)⟩

omit [DecidableEq ι] in
theorem deriv_eq_lem_11 {u : aux_sym_6047 ι} {h : ℝ → ℝ} {q : ℝ} {x : ι → ℝ} (hu : DifferentiableAt ℝ u x) (hh : HasDerivAt h q (u x))
    (ξ : ι → ℝ) : fderiv ℝ (fun y => h (u y)) x ξ = q * fderiv ℝ u x ξ :=
  DFunLike.congr_fun (hh.comp_hasFDerivAt x hu.hasFDerivAt).fderiv ξ

omit [DecidableEq ι] in
theorem aux_lem_23786 (h : ∀ f ∈ L, ContDiff ℝ ω f) {f : aux_sym_6047 ι} (hf : f ∈ W L ^ D) : ContDiff ℝ ω f := by
  induction hf using Submodule.pow_induction_on_left' with
  | algebraMap c => exact contDiff_const
  | add x y i _ _ a b => exact a.add b
  | mem_mul m hm i x hx a =>
    refine ContDiff.mul ?_ a
    induction hm using Submodule.span_induction with
    | mem g hg =>
      obtain (rfl | ⟨i, rfl⟩) | hg := hg
      exacts [contDiff_const, contDiff_apply .., h g hg]
    | zero => exact contDiff_const
    | add x y _ _ a b => exact a.add b
    | smul c x _ a => exact a.const_smul c

theorem mem_of_deriv_list_lem {κ : Type} (hL : AuxNs423 α L ∧ ∀ f ∈ L, ContDiff ℝ ω f) {u q : κ → aux_sym_6047 ι} {h : ℝ → ℝ} (hu : ∀ a, u a ∈ W L ^ D)
    (hh : ∀ a x, HasDerivAt h (q a x) (u a x) ∧ ContDiffAt ℝ ω h (u a x)) (hq : ∀ a, q a ∈ W ((fun x => h (u a x)) :: L) ^ 2)
    (l : List κ) : AuxNs423 (2 + (D + α)) ((l.map fun a x => h (u a x)) ++ L) ∧
      ∀ f ∈ (l.map fun a x => h (u a x)) ++ L, ContDiff ℝ ω f := by
  have c := (aux_lem_12351.1 ι L α 0).2.2.2.2.2.2.1 hL.1
  have aux_sym_5420 : ∀ a, ContDiff ℝ ω fun x => h (u a x) := fun a =>
    contDiff_iff_contDiffAt.2 fun x => (hh a x).2.comp x (aux_lem_23786 hL.2 (hu a)).contDiffAt
  refine ⟨aux_sym_8131 (c.2.1 _ (by omega)) (fun a => ⟨fun k => (aux_sym_5420 a).of_le le_top, fun j => ?_⟩) l, fun f hf => ?_⟩
  · have n := aux_sym_9531 c.1 (hu a)
    exact Set.mem_of_eq_of_mem (funext fun x => deriv_eq_lem_11 (aux_sym_10453.d n.1 x) (hh a x).1 _)
      (aux_mem_lem_20 (hq a) (aux_sym_60 (List.subset_cons_self ..) (n.2 j)))
  · rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hf
      exact aux_sym_5420 a
    · exact hL.2 f hf

omit [Fintype ι] [DecidableEq ι] in
theorem aux_sym_3055 {f : aux_sym_6047 ι} (h : f ∈ L) : f ∈ W L ^ 1 := (pow_one (W L)).ge (aux_sym_9377 h)
omit [Fintype ι] [DecidableEq ι] in
theorem aux_mem_lem_2033 {κ : Type} [Fintype κ] (F : κ → aux_sym_6047 ι) (a : κ) : F a ∈ univ.toList.map F ++ L :=
  List.mem_append_left _ (List.mem_map_of_mem (mem_toList.2 (mem_univ a)))
omit [Fintype ι] [DecidableEq ι] in
theorem aux_mem_lem_1890 {f : aux_sym_6047 ι} : -(f * f) ∈ W (f :: L) ^ 2 :=
  neg_mem (aux_mem_lem_20 (D := 1) (D' := 1) (aux_sym_3055 List.mem_cons_self) (aux_sym_3055 List.mem_cons_self))
end

theorem deriv_lem_11 {s : ℝ} (h : s ≠ 0) : HasDerivAt (fun s : ℝ => s⁻¹) (-(s⁻¹ * s⁻¹)) s ∧ ContDiffAt ℝ ω (fun s : ℝ => s⁻¹) s :=
  ⟨(hasDerivAt_inv h).congr_deriv (by rw [sq, mul_inv]), contDiffAt_inv ℝ h⟩

def aux_sym_5344 (s : ℝ) : ℝ := 2 / π * arctan s

theorem aux_lt_lem_901 (s : ℝ) : |aux_sym_5344 s| < 1 := by
  rw [aux_sym_5344, abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div, div_lt_one pi_pos]
  linarith [abs_lt.2 ⟨neg_pi_div_two_lt_arctan s, arctan_lt_pi_div_two s⟩]

theorem aux_eq_lem_16363 {u : ℝ} (h : |u| < 1) : aux_sym_5344 (tan (π / 2 * u)) = u := by
  rw [abs_lt] at h
  rw [aux_sym_5344, arctan_tan (by nlinarith [pi_pos]) (by nlinarith [pi_pos])]
  field_simp

theorem aux_eq_lem_8749 {s t : ℝ} (h : aux_sym_5344 s = aux_sym_5344 t) : s = t := arctan_injective (mul_left_cancel₀ (by positivity) h)

abbrev AuxNs2322 (g : ℕ) := {p : Fin g × Fin g // p.1 ≤ p.2}
abbrev AuxStruct232 (g : ℕ) := AuxNs2322 g ⊕ AuxNs2322 g
variable {g : ℕ}

def aux_sym_4166 (p : AuxNs2322 g) : aux_sym_6047 (AuxStruct232 g) := fun t => aux_sym_5344 (t (.inl p))
def aux_sym_344 (i j : Fin g) : aux_sym_6047 (AuxStruct232 g) :=
  if h : i < j then fun t => aux_sym_5344 (t (.inr ⟨(i, j), h.le⟩)) else fun _ => if i = j then 1 else 0
def aux_sym_74 (l : ℕ) : aux_sym_6047 (AuxStruct232 g) :=
  if h : l < g then fun t => 2 + 2 * aux_sym_5344 (t (.inr ⟨(⟨l, h⟩, ⟨l, h⟩), le_rfl⟩)) else fun _ => 1
def aux_sym_2758 (k : ℕ) : aux_sym_6047 (AuxStruct232 g) := ∏ l ∈ range k, aux_sym_74 l
def aux_sym_4684 (k : Fin g) : aux_sym_6047 (AuxStruct232 g) := fun t => (aux_sym_2758 (k + 1) t)⁻¹
def aux_sym_3429 (i j : Fin g) : aux_sym_6047 (AuxStruct232 g) := fun t => aux_sym_7256 (fun a b => aux_sym_344 a b t) (fun k => aux_sym_4684 k t) i j
def AuxNs382 (g : ℕ) : List (aux_sym_6047 (AuxStruct232 g)) := (univ.toList.map fun l t => (1 + t l * t l)⁻¹) ++ []
def AuxNs459 (g : ℕ) : List (aux_sym_6047 (AuxStruct232 g)) := (univ.toList.map fun l t => arctan (t l)) ++ AuxNs382 g
def aux_sym_6390 (g : ℕ) : List (aux_sym_6047 (AuxStruct232 g)) := univ.toList.map aux_sym_4684 ++ AuxNs459 g
def aux_sym_1764 (g : ℕ) : List (aux_sym_6047 (AuxStruct232 g)) := (univ.toList.map fun (p : AuxNs2322 g) t => exp (-(2 * π) * aux_sym_3429 p.1.1 p.1.2 t)) ++ aux_sym_6390 g

theorem aux_eq_lem_1942 (k : ℕ) (t : AuxStruct232 g → ℝ) : aux_sym_2758 (k + 1) t = aux_sym_2758 k t * aux_sym_74 k t := congrFun (prod_range_succ _ k) t

theorem aux_le_lem_8845 (l : ℕ) (t : AuxStruct232 g → ℝ) : 0 < aux_sym_74 l t ∧ aux_sym_74 l t ≤ 4 := by
  unfold aux_sym_74
  split_ifs with h
  · have := abs_lt.1 (aux_lt_lem_901 (t (.inr ⟨(⟨l, h⟩, ⟨l, h⟩), le_rfl⟩)))
    constructor <;> linarith [this.1, this.2]
  · norm_num

theorem aux_lt_lem_476 (k : ℕ) (t : AuxStruct232 g → ℝ) : 0 < aux_sym_2758 k t := by
  induction k with
  | zero => exact one_pos
  | succ k ih => rw [aux_eq_lem_1942]; exact mul_pos ih (aux_le_lem_8845 k t).1

theorem aux_le_lem_9076 {k n : ℕ} (h : k ≤ n) (hn : n ≤ g) (t : AuxStruct232 g → ℝ) : aux_sym_2758 n t ≤ 4 ^ g * aux_sym_2758 k t := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) (aux_lt_lem_476 k t).le)
  clear hn
  induction h with
  | refl => exact le_mul_of_one_le_left (aux_lt_lem_476 k t).le (one_le_pow₀ (by norm_num))
  | step _ ih =>
    rw [aux_eq_lem_1942, pow_succ, mul_right_comm]
    exact mul_le_mul ih (aux_le_lem_8845 _ t).2 (aux_le_lem_8845 _ t).1.le (mul_pos (by positivity) (aux_lt_lem_476 k t)).le

theorem aux_sym_10741 (t : AuxStruct232 g → ℝ) : AuxNs3438 (4 ^ g) fun k => aux_sym_4684 k t :=
  ⟨fun _ => inv_pos.2 (aux_lt_lem_476 _ t), fun i => (le_mul_inv_iff₀ (aux_lt_lem_476 _ t)).2
    ((one_mul _).trans_le ((aux_le_lem_9076 (Nat.zero_le _) i.2 t).trans_eq (mul_one _))), fun _ i h =>
      (le_mul_inv_iff₀ (aux_lt_lem_476 _ t)).2 ((inv_mul_le_iff₀ (aux_lt_lem_476 _ t)).2
        ((aux_le_lem_9076 (Nat.succ_le_succ h) i.2 t).trans_eq (mul_comm _ _)))⟩

theorem aux_lem_1131 {i j : Fin g} (h : j < i) : aux_sym_344 i j = fun _ => 0 := by rw [aux_sym_344, dif_neg h.not_gt, if_neg h.ne']

theorem aux_sym_3790 (t : AuxStruct232 g → ℝ) : AuxNs882 fun a b => aux_sym_344 a b t :=
  ⟨fun i => by simp [aux_sym_344], fun _ _ h => by simp only [aux_lem_1131 h], fun i j => by
    unfold aux_sym_344
    split_ifs
    exacts [(aux_lt_lem_901 _).le, by simp, by simp]⟩

theorem aux_mem_lem_2180 (l : AuxStruct232 g) : (fun t => aux_sym_5344 (t l)) ∈ W (AuxNs459 g) ^ 1 :=
  Submodule.smul_mem _ (2 / π) (aux_sym_3055 (aux_mem_lem_2033 (fun l (t : AuxStruct232 g → ℝ) => arctan (t l)) l))

theorem aux_sym_9694 (i j : Fin g) : aux_sym_344 i j ∈ W (AuxNs459 g) ^ 1 := by
  unfold aux_sym_344
  by_cases h : i < j
  · rw [dif_pos h]; exact aux_mem_lem_2180 _
  · rw [dif_neg h]; exact aux_sym_3826 _

theorem aux_mem_lem_640 (k : ℕ) : aux_sym_2758 k ∈ W (AuxNs459 g) ^ k := by
  induction k with
  | zero => exact aux_sym_3826 1
  | succ k ih =>
    rw [aux_sym_2758, prod_range_succ]
    refine aux_mem_lem_20 ih ?_
    unfold aux_sym_74
    split_ifs
    exacts [add_mem (aux_sym_3826 2) (Submodule.smul_mem _ (2 : ℝ) (aux_mem_lem_2180 _)), aux_sym_3826 1]

theorem sum_eq_lem_179 (i j : Fin g) : aux_sym_3429 i j = ∑ k, aux_sym_4684 k * aux_sym_344 k i * aux_sym_344 k j := funext fun t => by simp [aux_sym_3429, aux_sym_7256]

theorem aux_mem_lem_1597 (i j : Fin g) : aux_sym_3429 i j ∈ W (aux_sym_6390 g) ^ 3 := by
  have h : ∀ a b, aux_sym_344 a b ∈ W (aux_sym_6390 g) ^ 1 := fun a b => aux_sym_60 (List.subset_append_right _ (AuxNs459 g)) (aux_sym_9694 a b)
  have h' : ∀ k, aux_sym_4684 k ∈ W (aux_sym_6390 g) ^ 1 := fun k => aux_sym_3055 (aux_mem_lem_2033 aux_sym_4684 k)
  rw [sum_eq_lem_179]
  exact sum_mem fun k _ => A.aux_mem_lem_20 (A.aux_mem_lem_20 (h' k) (h k i)) (h k j)

theorem aux_mem_lem_912 (g : ℕ) : AuxNs423 (g + 14) (aux_sym_1764 g) ∧ ∀ f ∈ aux_sym_1764 g, ContDiff ℝ ω f := by
  have co : ∀ (L : List (aux_sym_6047 (AuxStruct232 g))) l, (fun t => t l) ∈ W L ^ 1 := fun L l => (pow_one (W L)).ge (aux_lem_6079 l)
  have c1 := mem_of_deriv_list_lem (L := []) (α := 0) (D := 2) (u := fun l (t : AuxStruct232 g → ℝ) => 1 + t l * t l) (h := fun s => s⁻¹)
    ⟨trivial, by simp⟩ (fun l => add_mem (aux_sym_3826 1) (A.aux_mem_lem_20 (co _ l) (co _ l)))
    (fun l t => deriv_lem_11 (by nlinarith [mul_self_nonneg (t l)])) (fun _ => aux_mem_lem_1890) univ.toList
  have c2 := mem_of_deriv_list_lem (L := AuxNs382 g) (q := fun l t => (1 + t l * t l)⁻¹) (h := arctan) c1 (co _)
    (fun l t => ⟨sq (t l) ▸ hasDerivAt_arctan' _, contDiff_arctan.contDiffAt⟩)
    (fun l => up one_le_two (aux_sym_3055 (List.mem_cons_of_mem _ (aux_mem_lem_2033 (fun l (t : AuxStruct232 g → ℝ) => (1 + t l * t l)⁻¹) l))))
    univ.toList
  have aux_sym_10146 := mem_of_deriv_list_lem (L := AuxNs459 g) (D := g) (u := fun k : Fin g => aux_sym_2758 (k + 1)) (h := fun s => s⁻¹) c2
    (fun k => up k.2 (aux_mem_lem_640 _)) (fun _ t => deriv_lem_11 (aux_lt_lem_476 _ t).ne') (fun _ => aux_mem_lem_1890) univ.toList
  have aux_sym_10046 := mem_of_deriv_list_lem (L := aux_sym_6390 g) (u := fun (p : AuxNs2322 g) t => -(2 * π) * aux_sym_3429 p.1.1 p.1.2 t) (h := exp) aux_sym_10146
    (fun p => Submodule.smul_mem _ (-(2 * π)) (aux_mem_lem_1597 _ _)) (fun _ _ => ⟨hasDerivAt_exp _, contDiff_exp.contDiffAt⟩)
    (fun _ => up one_le_two (aux_sym_3055 List.mem_cons_self)) univ.toList
  exact ⟨((aux_lem_12351.1 _ _ _ 0).2.2.2.2.2.2.1 aux_sym_10046.1).2.1 _ (by omega), aux_sym_10046.2⟩

theorem card_le_lem_153 (g : ℕ) : Fintype.card (AuxNs2322 g) ≤ g * g := (Fintype.card_subtype_le _).trans_eq (by simp)

theorem aux_le_lem_453 (g : ℕ) : (aux_sym_1764 g).length ≤ 5 * (g * g) + g := by
  have := card_le_lem_153 g
  simp only [aux_sym_1764, aux_sym_6390, AuxNs459, AuxNs382, List.length_append, List.length_map, length_toList, card_univ, Fintype.card_sum,
    Fintype.card_fin, List.length_nil]
  omega

theorem aux_le_lem_9546 {D : ℕ} : W (AuxNs459 g) ^ D ≤ W (aux_sym_1764 g) ^ D :=
  aux_sym_60 fun _ h => List.mem_append_right _ (List.mem_append_right _ h)

theorem aux_eq_lem_13197 {t t' : AuxStruct232 g → ℝ} (hx : ∀ p, aux_sym_4166 p t = aux_sym_4166 p t') (hy : ∀ i j, i ≤ j → aux_sym_3429 i j t = aux_sym_3429 i j t') : t = t' := by
  have h1 := fun i j hij => (aux_eq_lem_13310 (aux_sym_3790 t) (aux_sym_10741 t).pos (fun _ _ _ => rfl) i j hij).symm.trans
    (aux_eq_lem_13310 (aux_sym_3790 t') (aux_sym_10741 t').pos hy i j hij)
  have h2 : ∀ i, aux_sym_4684 i t = aux_sym_4684 i t' := fun i => by simpa only [(aux_sym_3790 t).one, (aux_sym_3790 t').one, mul_one] using h1 i i le_rfl
  have h3 : ∀ k ≤ g, aux_sym_2758 k t = aux_sym_2758 k t' := fun k hk => by
    cases k with
    | zero => rfl
    | succ k => exact inv_injective (h2 ⟨k, hk⟩)
  funext l
  rcases l with p | ⟨⟨i, j⟩, hij⟩
  · exact aux_eq_lem_8749 (hx p)
  rcases hij.eq_or_lt with e | l
  · obtain rfl : i = j := e
    have h4 := h3 (i + 1) i.2
    rw [aux_eq_lem_1942, aux_eq_lem_1942, h3 i i.2.le, mul_right_inj' (aux_lt_lem_476 _ _).ne', aux_sym_74, dif_pos i.2] at h4
    exact aux_eq_lem_8749 (by linarith)
  · have h4 := h1 i j hij
    rw [h2, mul_right_inj' ((aux_sym_10741 t').pos i).ne', aux_sym_344, dif_pos (show i < j from l)] at h4
    exact aux_eq_lem_8749 h4

theorem aux_le_lem_10317 {ν Y : Fin g → Fin g → ℝ} {d : Fin g → ℝ} {η : ℝ} (X : AuxNs2322 g → ℝ) (hX : ∀ p, |X p| < 1)
    (n1 : ∀ i, ν i i = 1) (aux_sym_6544 : ∀ i j, i < j → |ν i j| ≤ 1 / 2) (d0 : ∀ i, 0 < d i)
    (d1 : ∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 2 * d j) (d2 : ∀ i : Fin g, (i : ℕ) = 0 → 1 / 2 ≤ d i)
    (hη : ∀ i, 8 * η ≤ d i) (h : ∀ i j, i ≤ j → |aux_decl_142 Y i j - d i * ν i j| ≤ η) :
    ∃ t, (∀ p, aux_sym_4166 p t = X p) ∧ (∀ i, aux_sym_4684 i t = aux_decl_142 Y i i) ∧ ∀ i j, i ≤ j → aux_sym_3429 i j t = Y i j := by
  have w : ∀ i, d i - η ≤ aux_decl_142 Y i i ∧ aux_decl_142 Y i i ≤ d i + η := fun i => by
    have := abs_le.1 (h i i le_rfl)
    rw [n1] at this
    constructor <;> linarith [this.1, this.2]
  have aux_sym_6643 : ∀ i, 0 < aux_decl_142 Y i i := fun i => by linarith [(w i).1, hη i, d0 i]
  let D : ℕ → ℝ := fun k => k.casesOn 1 fun k => if h : k < g then aux_decl_142 Y ⟨k, h⟩ ⟨k, h⟩ else 1
  have D1 : ∀ i : Fin g, D (i + 1) = aux_decl_142 Y i i := fun i => dif_pos i.2
  have D2 : ∀ i : Fin g, 0 < D i ∧ D i < 4 * aux_decl_142 Y i i := by
    rintro ⟨_ | k, hk⟩
    · exact ⟨one_pos, show (1 : ℝ) < _ by linarith [(w ⟨0, hk⟩).1, hη ⟨0, hk⟩, d2 ⟨0, hk⟩ rfl]⟩
    · have hk' := Nat.lt_of_succ_lt hk
      rw [show D (⟨k + 1, hk⟩ : Fin g) = _ from D1 ⟨k, hk'⟩]
      exact ⟨aux_sym_6643 _, by linarith [(w ⟨k, hk'⟩).2, (w ⟨k + 1, hk⟩).1, hη ⟨k + 1, hk⟩, d1 ⟨k, hk'⟩ ⟨k + 1, hk⟩ rfl, d0 ⟨k + 1, hk⟩]⟩
  let t : AuxStruct232 g → ℝ := fun l => tan (π / 2 * l.elim X fun p =>
    if p.1.1 = p.1.2 then D p.1.1 / aux_decl_142 Y p.1.1 p.1.1 / 2 - 1 else aux_decl_142 Y p.1.1 p.1.2 / aux_decl_142 Y p.1.1 p.1.1)
  have r : ∀ i : Fin g, aux_sym_74 i t = D i / aux_decl_142 Y i i := fun i => by
    have a := div_pos (D2 i).1 (aux_sym_6643 i)
    have b := (div_lt_iff₀ (aux_sym_6643 i)).2 (D2 i).2
    rw [aux_sym_74, dif_pos i.2]
    simp only [t, Sum.elim_inr, if_true, Fin.eta]
    rw [aux_eq_lem_16363 (abs_lt.2 ⟨by linarith, by linarith⟩)]
    ring
  have e : ∀ k ≤ g, aux_sym_2758 k t = (D k)⁻¹ := fun k hk => by
    induction k with
    | zero => exact inv_one.symm
    | succ k ih =>
      rw [aux_eq_lem_1942, ih (Nat.le_of_succ_le hk), r ⟨k, hk⟩, D1 ⟨k, hk⟩, div_eq_mul_inv, inv_mul_cancel_left₀ (D2 ⟨k, hk⟩).1.ne']
  have e1 : ∀ i, aux_sym_4684 i t = aux_decl_142 Y i i := fun i => by rw [aux_sym_4684, e _ i.2, inv_inv, D1]
  have e2 : ∀ i j, i ≤ j → aux_sym_344 i j t = aux_decl_142 Y i j / aux_decl_142 Y i i := fun i j hij => by
    rcases hij.eq_or_lt with rfl | l
    · rw [div_self (aux_sym_6643 i).ne']; exact (aux_sym_3790 t).one i
    · rw [aux_sym_344, dif_pos l]
      simp only [t, Sum.elim_inr, if_neg l.ne]
      refine aux_eq_lem_16363 ?_
      have a := abs_sub_abs_le_abs_sub (aux_decl_142 Y i j) (d i * ν i j)
      rw [abs_mul, abs_of_pos (d0 i)] at a
      rw [abs_div, abs_of_pos (aux_sym_6643 i), div_lt_one (aux_sym_6643 i)]
      linarith [h i j hij, (w i).1, hη i, d0 i, mul_le_mul_of_nonneg_left (aux_sym_6544 i j l) (d0 i).le]
  refine ⟨t, fun p => aux_eq_lem_16363 (hX p), e1, fun i j hij => ?_⟩
  rw [aux_sym_3429, sum_eq_lem_295 (aux_sym_3790 t), e1, e2 i j hij, mul_div_cancel₀ _ (aux_sym_6643 i).ne', aux_eq_lem_5894, sub_add_eq_add_sub, sub_eq_iff_eq_add, add_right_inj]
  refine sum_congr rfl fun k hk => ?_
  have hk := (mem_Iio.1 hk).le
  rw [e1, e2 k i hk, e2 k j (hk.trans hij), mul_div_cancel₀ _ (aux_sym_6643 k).ne', mul_div_assoc]

theorem deriv_le_lem_2 {t ξ : AuxStruct232 g → ℝ} {Λ : ℝ} (h1 : ∀ i j, |fderiv ℝ (aux_sym_344 i j) t ξ| ≤ Λ)
    (h2 : ∀ k : Fin g, |fderiv ℝ (aux_sym_2758 (k + 1)) t ξ| ≤ Λ) (i j : Fin g) :
    |fderiv ℝ (aux_sym_3429 i j) t ξ| ≤ g * (3 * ((4 ^ g * aux_sym_4684 i t) ^ 2 * Λ)) := by
  have aux_sym_3724 : ∀ {f : aux_sym_6047 (AuxStruct232 g)} {D}, f ∈ W (aux_sym_1764 g) ^ D → DifferentiableAt ℝ f t := fun h =>
    ((aux_lem_23786 (aux_mem_lem_912 g).2 h).differentiable (by simp)) t
  have a := fun a b => aux_sym_3724 (aux_le_lem_9546 (aux_sym_9694 a b))
  have b := fun k => aux_sym_3724 (aux_sym_3055 (List.mem_append_right _ (aux_mem_lem_2033 aux_sym_4684 k)))
  have h_step_25883 := (abs_nonneg _).trans (h1 i j)
  rw [sum_eq_lem_179, fderiv_sum fun k _ => ((b k).mul (a k i)).mul (a k j), ContinuousLinearMap.sum_apply]
  refine sum_le_of_finset_lem_57 _ (by positivity) fun k _ => ?_
  rcases le_or_gt k i with l | l
  · have e := deriv_eq_lem_11 (aux_sym_3724 (aux_le_lem_9546 (aux_mem_lem_640 (k + 1)))) (deriv_lem_11 (aux_lt_lem_476 (k + 1) t).ne').1 ξ
    change fderiv ℝ (aux_sym_4684 k) t ξ = -(aux_sym_4684 k t * aux_sym_4684 k t) * _ at e
    rw [fderiv_mul ((b k).mul (a k i)) (a k j), fderiv_mul (b k) (a k i)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Pi.mul_apply, e]
    have g1 := (aux_sym_10741 t).le k i l
    have g2 := (aux_sym_10741 t).one i
    have aux_sym_6713 := (aux_sym_10741 t).pos k
    generalize 4 ^ g * aux_sym_4684 i t = A at g1 g2 ⊢
    have m : ∀ c u v, 0 ≤ c → c ≤ A ^ 2 → |u| ≤ 1 → |v| ≤ Λ → |c * u * v| ≤ A ^ 2 * Λ := fun c u v c0 hc hu aux_sym_6589 => by
      rw [abs_mul, abs_mul, abs_of_nonneg c0]
      exact mul_le_mul ((mul_le_of_le_one_right c0 hu).trans hc) aux_sym_6589 (abs_nonneg _) (sq_nonneg _)
    have m1 := abs_le.1 (m _ _ _ aux_sym_6713.le (by nlinarith) ((aux_sym_3790 t).le k i) (h1 k j))
    have aux_sym_1112 := abs_le.1 (m _ _ _ aux_sym_6713.le (by nlinarith) ((aux_sym_3790 t).le k j) (h1 k i))
    have aux_sym_9946 := abs_le.1 (m (aux_sym_4684 k t * aux_sym_4684 k t) (aux_sym_344 k i t * aux_sym_344 k j t) _ (mul_self_nonneg _) (by nlinarith)
      ((abs_mul _ _).trans_le ((mul_le_of_le_one_left (abs_nonneg _) ((aux_sym_3790 t).le k i)).trans ((aux_sym_3790 t).le k j))) (h2 k))
    rw [abs_le]
    constructor <;> linarith [m1.1, m1.2, aux_sym_1112.1, aux_sym_1112.2, aux_sym_9946.1, aux_sym_9946.2]
  · rw [aux_lem_1131 l, show aux_sym_4684 k * (fun _ => 0) * aux_sym_344 k j = fun _ => 0 from funext fun _ => by simp]
    simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.zero_apply, abs_zero]
    positivity

open Complex in
theorem exp_lem_11 (u y : ℝ) : cexp (2 * π * I * (aux_sym_5344 u + y * I)) =
    ((1 + I * u) * (1 + I * u) * ((1 + u * u)⁻¹ : ℝ)) * ((1 + I * u) * (1 + I * u) * ((1 + u * u)⁻¹ : ℝ)) *
      (Real.exp (-(2 * π) * y) : ℝ) := by
  have h : cexp (2 * Real.arctan u * I) = (1 + I * u) * (1 + I * u) * ((1 + u * u)⁻¹ : ℝ) := by
    rw [mul_assoc, two_mul, Complex.exp_add, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_arctan, Real.sin_arctan, ← sq u]
    conv_rhs => rw [← Real.sq_sqrt (show 0 ≤ 1 + u ^ 2 by positivity)]
    push_cast; ring
  rw [← h, ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, aux_sym_5344]
  generalize Real.arctan u = a
  have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 pi_ne_zero
  congr 1
  push_cast
  field_simp
  linear_combination (π * y) * I_sq

end aux_sym_3620.AuxNs931
