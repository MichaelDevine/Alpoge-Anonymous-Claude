module

public import Proofs.Finset.ExpLogFinset13
public import Proofs.Topology.PrimeFilterCompactLe2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs4752
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

section auxDef_8751
variable {P : Type}

def auxDef_8751 (F : AuxStruct18 P) (ℓ : ℕ) (G : ℝ) (T : (∀ v, X v) → ℚ) (y : V → P) : ℝ :=
  F.val (aux_sym_2072 T y) - aux_decl_224 F ℓ G T y

variable {F : AuxStruct18 P} {ℓ : ℕ} {G : ℝ} {y : V → P} (hℓ : ℓ.Prime) (hG : F.g y ≤ G) (h_step_41509 : 0 < G)
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
include hℓ hG h_step_41509

theorem aux_eq_lem_8132 (h : AuxNs2333 S T) (hT : T ≠ 0) : auxDef_8751 F ℓ G S y = auxDef_8751 F ℓ G T y := by
  have hS := aux_ne_zero_lem_50 h hT
  rw [auxDef_8751, auxDef_8751, le_antisymm (F.mono _ _ y h.1.aux_sym_81 hS) (F.mono _ _ y h.2.aux_sym_81 hT),
    le_antisymm (aux_lem_29683 hℓ hG h_step_41509 h.1 hS) (aux_lem_29683 hℓ hG h_step_41509 h.2 hT)]

theorem aux_le_lem_7632 (hS : S ≠ 0) (hT : T ≠ 0) (hint : Integral T) :
    auxDef_8751 F ℓ G S y ≤ auxDef_8751 F ℓ G (aux_sym_6806 S T) y := by
  rw [auxDef_8751, auxDef_8751, F.mul S T y hS hT]
  linarith [aux_le_lem_8745 hℓ hG h_step_41509 hS hT, aux_lem_26977 hℓ hG h_step_41509 hint hT]

theorem aux_le_lem_7589 {ι : Type} [Fintype ι] [DecidableEq ι] {z : ι → AuxNs453 V} {w : AuxNs453 V}
    (hw : AuxNs2333 w.aux_sym_4751 (aux_decl_529 fun i => (z i).aux_sym_4751)) (hS : S ≠ 0) (i : ι) :
    auxDef_8751 F ℓ G (aux_sym_6806 S (z i).aux_sym_4751) y ≤ auxDef_8751 F ℓ G (aux_sym_6806 S w.aux_sym_4751) y := by
  have e : AuxNs2333 (aux_decl_529 fun j => (z j).aux_sym_4751)
      (aux_sym_6806 (z i).aux_sym_4751 (aux_decl_529 fun j : {j // j ≠ i} => (z j).aux_sym_4751)) :=
    AuxNs2333.aux_lem_132 (fun _ => Equiv.piSplitAt i _) fun x =>
      Fintype.prod_eq_mul_prod_subtype_ne (fun j => (z j).aux_sym_4751 fun v => x v j) i
  have hi := aux_ne_zero_lem_132 hS (z i).aux_ne_zero_lem_1179
  have hR := aux_ne_zero_lem_475 fun j : {j // j ≠ i} => (z j).aux_ne_zero_lem_1179
  have E := aux_lem_20509 (aux_lem_4201 ⟨AuxNs2818.aux_sym_169 S, AuxNs2818.aux_sym_169 S⟩ (aux_lem_20509 hw e))
    (aux_lem_7170 (aux_lem_8321 S (z i).aux_sym_4751 _))
  rw [aux_eq_lem_8132 hℓ hG h_step_41509 E (aux_ne_zero_lem_132 hi hR)]
  exact aux_le_lem_7632 hℓ hG h_step_41509 hi hR (Integral.aux_decl_529 fun _ => AuxNs453.aux_decl_440 _)

end auxDef_8751

theorem aux_eq_lem_11991 (F G : Flat) (z : AuxNs453 V) (y : V → AuxNs119) :
    F.val (aux_sym_2072 z.aux_sym_4751 y) = G.val (aux_sym_2072 z.aux_sym_4751 y) := by
  rw [AuxNs453.aux_sym_4751, F.aux_decl_529 _ (fun _ => ne_zero_of_finset_lem_31 _), G.aux_decl_529 _ (fun _ => ne_zero_of_finset_lem_31 _)]
  refine sum_congr rfl fun i _ => ?_
  rw [F.log_card_eq_of_finset_lem_3, G.log_card_eq_of_finset_lem_3]
  congr 1
  rcases isEmpty_or_nonempty {v // v ∈ z.S i} with h | h
  · simp only [AuxStruct18.g, F.aux_sym_10984 _ _ fun u => isEmptyElim u, G.aux_sym_10984 _ _ fun u => isEmptyElim u]
  · rw [F.aux_eq_lem_6618, G.aux_eq_lem_6618]

private theorem le_of_eventually_filter_lem_17 {a b c : ℝ} (h : ∀ᶠ n : ℕ in atTop, n * a ≤ n * b + c) :
    a ≤ b := by
  by_contra! hab
  obtain ⟨n, hn, hn'⟩ := (h.and (eventually_gt_atTop ⌈c / (a - b)⌉₊)).exists
  have h1 := (div_lt_iff₀ (sub_pos.2 hab)).1 (Nat.lt_of_ceil_lt hn')
  nlinarith

private theorem aux_le_lem_7574 {D L c : ℝ}
    (h : ∀ κ ∈ Set.Ioo (0 : ℝ) 1, (1 - κ) * (D - κ * L) ≤ c) : D ≤ c :=
  le_of_tendsto
    (((by fun_prop : Continuous fun κ : ℝ => (1 - κ) * (D - κ * L)).tendsto' 0 D
      (by simp)).mono_left nhdsWithin_le_nhds)
    (by filter_upwards [Ioo_mem_nhdsGT one_pos] with κ hκ using h κ hκ)

private theorem aux_lem_25664 {x : ℝ} (hx : 0 ≤ x) :
    ∃ R : ℕ, 0 < R ∧ x ≤ Real.log R ∧ Real.log R ≤ x + Real.log 2 := by
  have hR := Nat.ceil_pos.2 (Real.exp_pos x)
  have hR' : (0 : ℝ) < _ := Nat.cast_pos.2 hR
  refine ⟨_, hR, (Real.le_log_iff_exp_le hR').2 (Nat.le_ceil _), (Real.log_le_iff_le_exp hR').2 ?_⟩
  rw [Real.exp_add, Real.exp_log two_pos]
  linarith [Nat.ceil_lt_add_one (Real.exp_pos x).le, Real.one_le_exp hx]

section oriented
variable {aux_sym_10136 Wo : V → Type} [∀ v, Fintype (aux_sym_10136 v)] [∀ v, Fintype (Wo v)]
  {O : (∀ v, aux_sym_10136 v × Wo v) → ℚ} {y : V → AuxNs119} {ord : V → ℕ} {h_step_565 h j c G : ℝ}

private theorem aux_lem_6679 (n : ℕ) : AuxNs2333 (aux_decl_788 n O) (aux_sym_9569 n O) :=
  AuxNs2333.aux_lem_132 (fun _ => (Equiv.arrowProdEquivProdArrow _ _ _).symm) fun _ => rfl

private theorem aux_eq_lem_2508 (h0 : O ≠ 0) (F : AuxStruct18 AuxNs119) (n : ℕ) :
    F.val (aux_sym_2072 (aux_decl_788 n O) y) = n * F.val (aux_sym_2072 O y) := by
  have hp := aux_sym_9249 h0 n
  rw [← F.pow]
  exact le_antisymm (F.mono _ _ y (aux_lem_6679 n).1.aux_sym_81 (aux_ne_zero_lem_50 (aux_lem_6679 n) hp))
    (F.mono _ _ y (aux_lem_6679 n).2.aux_sym_81 hp)

private theorem aux_lem_6542 {F : AuxStruct18 AuxNs119} (h0 : O ≠ 0) (aux_sym_6897 : 0 < h_step_565)
    (h_step_7003 : AuxNs5263 O y (F.val (aux_sym_2072 O y) - h_step_565) c) {n : ℕ} (hn : 1 ≤ n) :
    AuxNs5263 (aux_decl_788 n O) y (F.val (aux_sym_2072 (aux_decl_788 n O) y) - h_step_565) (n * c) := by
  intro G' hG'
  rw [aux_eq_lem_2508 h0, aux_eq_lem_2508 h0] at hG'
  have h2 : F.val (aux_sym_2072 O y) - h_step_565 ≤ G'.val (aux_sym_2072 O y) := by
    nlinarith [(Nat.one_le_cast.2 hn : (1 : ℝ) ≤ n)]
  exact aux_lem_20628 (fun _ => (Equiv.arrowProdEquivProdArrow _ _ _).symm) (fun _ => rfl)
    (AuxNs3422.aux_sym_9569 h0 (h_step_7003 G' h2) n)

variable (C : MinimalFlatLiouvilleBundle) [Nonempty V] (hO : Integral O) (h0 : O ≠ 0) (hh : AuxNs3219 O ord h)
  (aux_sym_6897 : 0 < h_step_565) (hj : 0 ≤ j) (h_step_7003 : AuxNs5263 O y (C.F.val (aux_sym_2072 O y) - h_step_565) (logCardSumDef Wo - j))
  (hG : Flat.aux_sym_9435 y ≤ G) (h_step_41509 : 0 < G) {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime)
include hO h0 hh aux_sym_6897 hj h_step_7003 hG h_step_41509 hS

private theorem eventually_filter_le_lem_113 {κ η : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 1)
    (hη : Flat.aux_sym_9435 y * Real.log 4 < κ * η) :
    ∀ᶠ n : ℕ in atTop, n * ((1 - κ) * ((∑ ℓ ∈ S, Real.log ℓ * auxDef_8751 C.F.toAuxStruct18 ℓ G O y) -
      κ * ∑ ℓ ∈ S, Real.log ℓ)) ≤
      n * (h + j) + (Real.log 2 + (1 - κ) * η * ∑ ℓ ∈ S, Real.log ℓ) := by
  filter_upwards [(eventually_all_finset S).2 fun ℓ hℓ => aux_ne_zero_lem_4 (F := C.F.toAuxStruct18)
    (hS ℓ hℓ) ((C.F.aux_eq_lem_6618 y).le.trans hG) h_step_41509 hO h0 hκ.1, eventually_ge_atTop 1]
    with n hn hn1
  choose! b U hU using fun ℓ hℓ => hn ℓ hℓ η
  have aux_sym_1384 : ∀ ℓ, AuxNs2333 (fun x : ∀ v, (Fin n → aux_sym_10136 v) × (Fin n → Wo v) =>
      U ℓ fun v => (Equiv.arrowProdEquivProdArrow _ _ _).symm (x v)) (U ℓ) := fun ℓ =>
    AuxNs2333.aux_lem_132 (fun _ => (Equiv.arrowProdEquivProdArrow _ _ _).symm) fun _ => rfl
  obtain ⟨R, hR, hR1, h_step_2433⟩ := aux_lem_25664 (mul_nonneg n.cast_nonneg hj)
  have hc : ∑ v, Real.log (Fintype.card (Fin n → Wo v)) = n * logCardSumDef Wo := by
    simp [logCardSumDef, Fintype.card_fun, Real.log_pow, Finset.mul_sum]
  have key := log_sum_le_of_prime_lem C (T := aux_decl_788 n O) (fun x => hO.aux_sym_9569 n _)
    (aux_ne_zero_lem_50 (aux_lem_6679 n) (aux_sym_9249 h0 n)) y (hh.aux_decl_788 n) aux_sym_6897 (aux_lem_6542 h0 aux_sym_6897 h_step_7003 hn1) hR
    (by rw [hc]; linarith) S hS
    (fun ℓ x => U ℓ fun v => (Equiv.arrowProdEquivProdArrow _ _ _).symm (x v)) b
    (fun ℓ hℓ => ⟨fun x => (hU ℓ hℓ).1 _, fun x => (hU ℓ hℓ).2.1 _, fun aux_sym_8036 =>
      (C.F.mono _ _ y (aux_sym_1384 ℓ).1.aux_sym_81 aux_sym_8036).trans
        (((hU ℓ hℓ).2.2.2 ((aux_sym_1384 ℓ).1.aux_sym_81.aux_sym_356 aux_sym_8036)).trans_eq (by rw [aux_eq_lem_2508 h0]))⟩) hκ hη
  have hsum : n * (∑ ℓ ∈ S, Real.log ℓ * auxDef_8751 C.F.toAuxStruct18 ℓ G O y) -
      n * κ * (∑ ℓ ∈ S, Real.log ℓ) - η * ∑ ℓ ∈ S, Real.log ℓ ≤ ∑ ℓ ∈ S, b ℓ * Real.log ℓ := by
    simp only [mul_sum, ← sum_sub_distrib]
    exact sum_le_sum fun ℓ hℓ => by
      rw [auxDef_8751]
      nlinarith [mul_le_mul_of_nonneg_left (hU ℓ hℓ).2.2.1 (Real.log_natCast_nonneg ℓ)]
  nlinarith [mul_le_mul_of_nonneg_left hsum (sub_nonneg.2 hκ.2.le)]

private theorem log_sum_le_lem_70 : ∑ ℓ ∈ S, Real.log ℓ * auxDef_8751 C.F.toAuxStruct18 ℓ G O y ≤ h + j :=
  aux_le_lem_7574 (L := ∑ ℓ ∈ S, Real.log ℓ) fun κ hκ => le_of_eventually_filter_lem_17 <|
    eventually_filter_le_lem_113 C hO h0 hh aux_sym_6897 hj h_step_7003 hG h_step_41509 hS hκ (η := (Flat.aux_sym_9435 y * Real.log 4 + 1) / κ)
      (by rw [mul_div_cancel₀ _ hκ.1.ne']; linarith)

end oriented

theorem AuxNs469.log_sum_le_lem_64 (C : MinimalFlatLiouvilleBundle) [Nonempty V] {T : (∀ v, X v) → ℚ}
    (hT : Integral T) (h0 : T ≠ 0) {y : V → AuxNs119} {ord : V → ℕ} {h_step_565 h j G : ℝ} (aux_sym_6897 : 0 < h_step_565)
    (hj : 0 ≤ j) (hG : Flat.aux_sym_9435 y ≤ G) (h_step_41509 : 0 < G)
    (aux_sym_6598 : AuxNs469 T y ord h j {F | C.F.val (aux_sym_2072 T y) - h_step_565 ≤ F.val (aux_sym_2072 T y)})
    {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    ∑ ℓ ∈ S, Real.log ℓ * auxDef_8751 C.F.toAuxStruct18 ℓ G T y ≤ h + j := by
  obtain ⟨aux_sym_10136, Wo, _, _, O, h_step_50906, hh, h_step_7003⟩ := aux_sym_6598
  have h_step_6769 := aux_ne_zero_lem_50 h_step_50906 h0
  have aux_sym_1515 : ∀ F' : Flat, F'.val (aux_sym_2072 O y) = F'.val (aux_sym_2072 T y) := fun F' =>
    le_antisymm (F'.mono _ _ y h_step_50906.1.aux_sym_81 h_step_6769) (F'.mono _ _ y h_step_50906.2.aux_sym_81 h0)
  rw [← sum_congr rfl fun (ℓ : ℕ) hℓ => congrArg (Real.log ℓ * ·)
    (aux_eq_lem_8132 (hS ℓ hℓ) ((C.F.aux_eq_lem_6618 y).le.trans hG) h_step_41509 h_step_50906 h0)]
  exact log_sum_le_lem_70 C (h_step_50906.1.aux_decl_440 hT) h_step_6769 hh aux_sym_6897 hj
    (fun G' hG' => h_step_7003 G' (by simpa only [aux_sym_1515, Set.mem_setOf_eq] using hG')) hG h_step_41509 hS

end aux_sym_4249.AuxNs65.AuxNs4752
