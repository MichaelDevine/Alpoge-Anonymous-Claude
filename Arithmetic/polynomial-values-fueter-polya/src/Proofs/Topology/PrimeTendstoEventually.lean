module

public import Proofs.Finset.ExpLogFinset7
public import Proofs.Topology.PrimeFilterCompactLe

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs4752
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

section auxDef_8751
variable {P : Type}

def auxDef_8751 (F : AuxStruct18 P) (ℓ : ℕ) (G : ℝ) (T : (∀ v, X v) → ℚ) (y : V → P) : ℝ := F.val (aux_sym_2072 T y) - aux_decl_224 F ℓ G T y

variable {F : AuxStruct18 P} {ℓ : ℕ} {G : ℝ} {y : V → P} (hℓ : ℓ.Prime) (hG : F.g y ≤ G) (h_step_41509 : 0 < G)
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
include hℓ hG h_step_41509

theorem aux_eq_lem_8132 (h : AuxNs2333 S T) (hT : T ≠ 0) : auxDef_8751 F ℓ G S y = auxDef_8751 F ℓ G T y := by
  rw [auxDef_8751, auxDef_8751, F.congr h,
    le_antisymm (aux_lem_29683 hℓ hG h_step_41509 h.1 (aux_ne_zero_lem_50 h hT)) (aux_lem_29683 hℓ hG h_step_41509 h.2 hT)]

theorem aux_le_lem_7632 (hS : S ≠ 0) (hT : T ≠ 0) (hint : Integral T) :
    auxDef_8751 F ℓ G S y ≤ auxDef_8751 F ℓ G (aux_sym_6806 S T) y := by
  rw [auxDef_8751, auxDef_8751, F.mul _ _ y hS hT]
  linarith [aux_le_lem_8745 hℓ hG h_step_41509 hS hT, aux_lem_26977 hℓ hG h_step_41509 hint hT]

theorem aux_le_lem_7589 {ι : Type} [Fintype ι] [DecidableEq ι] {z : ι → AuxNs453 V} {w : AuxNs453 V}
    (hw : AuxNs2333 w.aux_sym_4751 (aux_decl_529 fun i => (z i).aux_sym_4751)) (hS : S ≠ 0) (i : ι) :
    auxDef_8751 F ℓ G (aux_sym_6806 S (z i).aux_sym_4751) y ≤ auxDef_8751 F ℓ G (aux_sym_6806 S w.aux_sym_4751) y := by
  let r := aux_decl_529 fun k : {k // k ≠ i} => (z k).aux_sym_4751
  have hr : r ≠ 0 := aux_ne_zero_lem_475 fun k => (z k).aux_ne_zero_lem_1179
  have hsplit : AuxNs2333 (aux_decl_529 fun i => (z i).aux_sym_4751) (aux_sym_6806 (z i).aux_sym_4751 r) :=
    AuxNs2333.aux_lem_132 (fun _ => Equiv.piSplitAt i _) fun _ => Fintype.prod_eq_mul_prod_subtype_ne _ i
  have he : AuxNs2333 (aux_sym_6806 (aux_sym_6806 S (z i).aux_sym_4751) r) (aux_sym_6806 S w.aux_sym_4751) := aux_lem_20509 (aux_lem_8321 ..)
    (aux_lem_4201 ⟨AuxNs2818.aux_sym_169 S, AuxNs2818.aux_sym_169 S⟩ (aux_lem_7170 (aux_lem_20509 hw hsplit)))
  rw [← aux_eq_lem_8132 hℓ hG h_step_41509 he (aux_ne_zero_lem_132 hS w.aux_ne_zero_lem_1179)]
  exact aux_le_lem_7632 hℓ hG h_step_41509 (aux_ne_zero_lem_132 hS (z i).aux_ne_zero_lem_1179) hr (Integral.aux_decl_529 fun k => (z k).aux_decl_440)

end auxDef_8751

theorem aux_eq_lem_11991 (F G : Flat) (z : AuxNs453 V) (y : V → AuxNs119) : F.val (aux_sym_2072 z.aux_sym_4751 y) = G.val (aux_sym_2072 z.aux_sym_4751 y) := by
  rw [AuxNs453.aux_sym_4751, F.aux_decl_529 _ fun _ => ne_zero_of_finset_lem_31 _, G.aux_decl_529 _ fun _ => ne_zero_of_finset_lem_31 _]
  refine sum_congr rfl fun i _ => ?_
  rw [F.log_card_eq_of_finset_lem_3, G.log_card_eq_of_finset_lem_3]
  rcases isEmpty_or_nonempty (z.S i) with hS | hS
  · rw [AuxStruct18.g, AuxStruct18.g, F.aux_sym_10984 _ _ fun u => hS.elim u, G.aux_sym_10984 _ _ fun u => hS.elim u]
  · rw [F.aux_eq_lem_6618, G.aux_eq_lem_6618]

private theorem le_of_eventually_filter_lem_17 {a b c : ℝ} (h : ∀ᶠ n : ℕ in atTop, n * a ≤ n * b + c) : a ≤ b := by
  by_contra! hab
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) * (a - b)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 hab)
  obtain ⟨n, h1, h2⟩ := (h.and (hlim.eventually_gt_atTop c)).exists
  linarith

private theorem aux_le_lem_7574 {D L c : ℝ} (h : ∀ κ ∈ Set.Ioo (0 : ℝ) 1, (1 - κ) * (D - κ * L) ≤ c) : D ≤ c := by
  have hlim : Tendsto (fun κ : ℝ => (1 - κ) * (D - κ * L)) (𝓝[>] 0) (𝓝 ((1 - 0) * (D - 0 * L))) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto (by fun_prop) 0)
  simpa using le_of_tendsto hlim (mem_of_superset (Ioo_mem_nhdsGT one_pos) h)

private theorem aux_lem_25664 {x : ℝ} (hx : 0 ≤ x) :
    ∃ R : ℕ, 0 < R ∧ x ≤ Real.log R ∧ Real.log R ≤ x + Real.log 2 := by
  have h1 := Nat.le_ceil (Real.exp x)
  have h2 := (Nat.ceil_lt_add_one (Real.exp_pos x).le).le
  have hpos : (0 : ℝ) < ⌈Real.exp x⌉₊ := (Real.exp_pos x).trans_le h1
  refine ⟨⌈Real.exp x⌉₊, by exact_mod_cast hpos, (Real.le_log_iff_exp_le hpos).2 h1,
    (Real.log_le_iff_le_exp hpos).2 ?_⟩
  rw [Real.exp_add, Real.exp_log two_pos]
  linarith [Real.one_le_exp hx]

section oriented
variable {aux_sym_10136 Wo : V → Type} [∀ v, Fintype (aux_sym_10136 v)] [∀ v, Fintype (Wo v)] {O : (∀ v, aux_sym_10136 v × Wo v) → ℚ}
  {y : V → AuxNs119} {ord : V → ℕ} {h_step_565 h j c G : ℝ}

private def auxDef_5153 (n : ℕ) (v : V) : (Fin n → aux_sym_10136 v) × (Fin n → Wo v) ≃ (Fin n → aux_sym_10136 v × Wo v) :=
  (Equiv.arrowProdEquivProdArrow _ _ _).symm

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (aux_sym_10136 v)] [∀ v, Fintype (Wo v)] in
private theorem aux_eq_lem_8069 (n : ℕ) (x) : aux_decl_788 n O x = aux_sym_9569 n O fun v => auxDef_5153 n v (x v) := rfl

private theorem aux_eq_lem_2508 (F : AuxStruct18 AuxNs119) (n : ℕ) : F.val (aux_sym_2072 (aux_decl_788 n O) y) = n * F.val (aux_sym_2072 O y) := by
  rw [F.congr (AuxNs2333.aux_lem_132 _ (aux_eq_lem_8069 n)), F.pow]

private theorem aux_lem_6542 {F : AuxStruct18 AuxNs119} (h0 : O ≠ 0) (aux_sym_6897 : 0 < h_step_565) (h_step_7003 : AuxNs5263 O y (F.val (aux_sym_2072 O y) - h_step_565) c)
    {n : ℕ} (hn : 1 ≤ n) : AuxNs5263 (aux_decl_788 n O) y (F.val (aux_sym_2072 (aux_decl_788 n O) y) - h_step_565) (n * c) := by
  intro G hG
  refine aux_lem_20628 _ (aux_eq_lem_8069 n) ((h_step_7003 G ?_).aux_sym_9569 h0 n)
  rw [aux_eq_lem_2508, aux_eq_lem_2508] at hG
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  by_contra! hlt
  nlinarith

omit [DecidableEq V] in
private theorem aux_eq_lem_14006 (n : ℕ) : logCardSumDef (fun v => Fin n → Wo v) = n * logCardSumDef Wo := by
  simp [logCardSumDef, mul_sum]

variable (C : MinimalFlatLiouvilleBundle) [Nonempty V] (hO : Integral O) (h0 : O ≠ 0) (hh : AuxNs3219 O ord h) (aux_sym_6897 : 0 < h_step_565)
  (hj : 0 ≤ j) (h_step_7003 : AuxNs5263 O y (C.F.val (aux_sym_2072 O y) - h_step_565) (logCardSumDef Wo - j)) (hG : Flat.aux_sym_9435 y ≤ G) (h_step_41509 : 0 < G)
  {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime)
include hO h0 hh aux_sym_6897 hj h_step_7003 hG h_step_41509 hS

private theorem eventually_filter_le_lem_113 {κ η : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) (hη : Flat.aux_sym_9435 y * Real.log 4 < κ * η) :
    ∀ᶠ n : ℕ in atTop, (1 - κ) * ∑ ℓ ∈ S, Real.log ℓ * (n * (auxDef_8751 C.F.toAuxStruct18 ℓ G O y - κ) - η) ≤
      n * (h + j) + Real.log 2 := by
  have hg : C.F.g y ≤ G := (C.F.aux_eq_lem_6618 y).trans_le hG
  have aux_sym_3246 := (eventually_all_finset S).2 fun ℓ hℓ => AuxNs65.aux_ne_zero_lem_4 (hS ℓ hℓ) hg h_step_41509 hO h0 hκ.1
  filter_upwards [aux_sym_3246, eventually_ge_atTop 1] with n hn hn1
  choose! b U hU h_step_54194 hb aux_sym_1515 using fun ℓ hℓ => hn ℓ hℓ η
  obtain ⟨R, hR, aux_sym_8976, aux_sym_10764⟩ := aux_lem_25664 (mul_nonneg n.cast_nonneg hj)
  have he := AuxNs2333.aux_lem_132 _ (aux_eq_lem_8069 (O := O) n)
  have core := log_sum_le_of_prime_lem C (he.1.aux_decl_440 (hO.aux_sym_9569 n)) (aux_ne_zero_lem_50 he (aux_sym_9249 h0 n)) y (hh.aux_decl_788 n) aux_sym_6897
    (aux_lem_6542 h0 aux_sym_6897 h_step_7003 hn1) hR ((aux_eq_lem_14006 n).trans_le (by linarith)) S hS
    (fun ℓ x => U ℓ fun v => auxDef_5153 n v (x v)) b (η := η)
    (fun ℓ hℓ => ⟨fun _ => hU ℓ hℓ _, fun _ => h_step_54194 ℓ hℓ _, fun aux_sym_8036 => ?_⟩) hκ hη
  · have hsum : ∑ ℓ ∈ S, Real.log ℓ * (n * (auxDef_8751 C.F.toAuxStruct18 ℓ G O y - κ) - η) ≤ ∑ ℓ ∈ S, b ℓ * Real.log ℓ :=
      sum_le_sum fun ℓ hℓ => (mul_le_mul_of_nonneg_left (hb ℓ hℓ) (Real.log_natCast_nonneg ℓ)).trans_eq (mul_comm ..)
    linarith [mul_le_mul_of_nonneg_left hsum (sub_pos.2 hκ.2).le]
  · have hU' : AuxNs2333 (fun x => U ℓ fun v => auxDef_5153 n v (x v)) (U ℓ) := AuxNs2333.aux_lem_132 _ fun _ => rfl
    rw [C.F.congr hU', aux_eq_lem_2508]
    exact aux_sym_1515 ℓ hℓ (hU'.1.aux_sym_81.aux_sym_356 aux_sym_8036)

private theorem log_sum_le_lem_64 : ∑ ℓ ∈ S, Real.log ℓ * auxDef_8751 C.F.toAuxStruct18 ℓ G O y ≤ h + j := by
  refine aux_le_lem_7574 (L := ∑ ℓ ∈ S, Real.log ℓ) fun κ hκ => ?_
  let η := (Flat.aux_sym_9435 y * Real.log 4 + 1) / κ
  have hη : Flat.aux_sym_9435 y * Real.log 4 < κ * η := by
    rw [mul_div_cancel₀ _ hκ.1.ne']
    exact lt_add_one _
  refine le_of_eventually_filter_lem_17 (c := Real.log 2 + (1 - κ) * (η * ∑ ℓ ∈ S, Real.log ℓ))
    ((eventually_filter_le_lem_113 C hO h0 hh aux_sym_6897 hj h_step_7003 hG h_step_41509 hS hκ hη).mono fun n hn => ?_)
  have hsum : ∑ ℓ ∈ S, Real.log ℓ * (n * (auxDef_8751 C.F.toAuxStruct18 ℓ G O y - κ) - η) =
      n * (∑ ℓ ∈ S, Real.log ℓ * auxDef_8751 C.F.toAuxStruct18 ℓ G O y - κ * ∑ ℓ ∈ S, Real.log ℓ) -
        η * ∑ ℓ ∈ S, Real.log ℓ := by
    simp only [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun ℓ _ => by ring
  rw [hsum] at hn
  linarith

end oriented

theorem AuxNs469.log_sum_le_lem_64 (C : MinimalFlatLiouvilleBundle) [Nonempty V] {T : (∀ v, X v) → ℚ} (hT : Integral T)
    (h0 : T ≠ 0) {y : V → AuxNs119} {ord : V → ℕ} {h_step_565 h j G : ℝ} (aux_sym_6897 : 0 < h_step_565) (hj : 0 ≤ j) (hG : Flat.aux_sym_9435 y ≤ G)
    (h_step_41509 : 0 < G) (aux_sym_6598 : AuxNs469 T y ord h j {F | C.F.val (aux_sym_2072 T y) - h_step_565 ≤ F.val (aux_sym_2072 T y)})
    {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime) : ∑ ℓ ∈ S, Real.log ℓ * auxDef_8751 C.F.toAuxStruct18 ℓ G T y ≤ h + j := by
  obtain ⟨aux_sym_10136, Wo, _, _, O, he, hh, h_step_7003⟩ := aux_sym_6598
  have h_step_14893 : AuxNs5263 O y (C.F.val (aux_sym_2072 O y) - h_step_565) (logCardSumDef Wo - j) := fun F hF =>
    h_step_7003 F (by rwa [C.F.congr he, F.congr he] at hF)
  refine le_of_eq_of_le (sum_congr rfl fun ℓ hℓ => ?_)
    (AuxNs4752.log_sum_le_lem_64 C (he.1.aux_decl_440 hT) (aux_ne_zero_lem_50 he h0) hh aux_sym_6897 hj h_step_14893 hG h_step_41509 hS)
  rw [aux_eq_lem_8132 (hS ℓ hℓ) ((C.F.aux_eq_lem_6618 y).trans_le hG) h_step_41509 he h0]

end aux_sym_4249.AuxNs65.AuxNs4752
