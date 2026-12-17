module
public import Proofs.NumberField.NumberFieldPlaceMvpoly108

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem finrank_eq_lem_20 {n : ℕ} (x : Fin n → K) (hx : x ≠ 0) :
    aux_decl_372 x = Height.logHeight x / (Module.finrank ℚ K : ℝ) := by
  rw [aux_decl_372, auxDef_2074, Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hx]
  rfl

private theorem finrank_eq_lem_47 {n : ℕ} (l : Fin n → K) :
    aux_sym_9179 l = Height.logHeight (Fin.cons 1 l : Fin (n + 1) → K) / (Module.finrank ℚ K : ℝ) :=
  finrank_eq_lem_20 _ fun h => one_ne_zero (congrFun h 0)

private theorem aux_le_lem_3861 {n : ℕ} (l : Fin n → K) : 0 ≤ aux_sym_9179 l := by
  rw [finrank_eq_lem_47]
  exact div_nonneg (Height.logHeight_nonneg _) (Nat.cast_nonneg _)

private theorem aux_lem_13828 (t : K) :
    aux_sym_9179 ![t] = Height.logHeight₁ t / (Module.finrank ℚ K : ℝ) := by
  have h : (Fin.cons 1 ![t] : Fin 2 → K) = ![1, t] := rfl
  rw [finrank_eq_lem_47, h, Height.logHeight_swap, ← Height.logHeight₁_eq_logHeight]

private theorem aux_le_lem_3115 {m : ℕ} (x : Fin m → K) (i : Fin m) :
    aux_sym_9179 ![x i] ≤ aux_sym_9179 x := by
  rw [finrank_eq_lem_47, finrank_eq_lem_47]
  have h : (Fin.cons 1 ![x i] : Fin 2 → K) =
      (Fin.cons 1 x : Fin (m + 1) → K) ∘ ![0, i.succ] := by
    funext p
    fin_cases p <;> rfl
  rw [h]
  gcongr
  exact Height.logHeight_comp_le _ _

private theorem sum_le_lem_51 {m : ℕ} (t : Fin m → K) : aux_sym_9179 t ≤ ∑ i, aux_sym_9179 ![t i] := by
  simp only [finrank_eq_lem_47]
  rw [← Finset.sum_div]
  gcongr
  let y : Fin m → Fin 2 → K := fun i => ![1, t i]
  have hy : ∀ i, y i ≠ 0 := fun i h => one_ne_zero (congrFun h 0)
  have key := Height.logHeight_fun_prod_eq hy
  let g : Fin (m + 1) → Fin m → Fin 2 :=
    Fin.cons (fun _ => 0) fun i k => if k = i then 1 else 0
  have hcomp : (Fin.cons 1 t : Fin (m + 1) → K) =
      (fun I : Fin m → Fin 2 => ∏ a, y a (I a)) ∘ g := by
    funext p
    refine Fin.cases ?_ (fun i => ?_) p
    · simp [g, y]
    · simp only [Function.comp_apply, g, Fin.cons_succ]
      rw [Finset.prod_eq_single i (fun k _ hk => by simp [y, hk]) (by simp)]
      simp [y]
  have hsum : ∑ i, Height.logHeight (Fin.cons 1 ![t i] : Fin 2 → K) =
      ∑ a, Height.logHeight (y a) := rfl
  rw [hsum, ← key, hcomp]
  exact Height.logHeight_comp_le _ _

private theorem log_le_lem_384 : 0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have h := Int.one_le_abs (discr_ne_zero K)
  exact_mod_cast h

private theorem log_le_of_place_finset_lem_3 (T : Finset (FinitePlace K)) : 0 ≤ Real.log (placeIdealFinsetDef T) := by
  unfold placeIdealFinsetDef
  rw [← Nat.cast_prod]
  exact Real.log_natCast_nonneg _

theorem aux_lem_30468 (A : ℕ → ℕ → ℕ) : auxDef_4950 A := by
  intro hA K _ _ d hd T r a x I j₀ aux_sym_1391 hx₀ hunit aux_sym_2099 j hj
  obtain ⟨-, aux_sym_8036, hsum, hsub⟩ := aux_sym_2099
  have ha₀ : a j₀ ≠ 0 := left_ne_zero_of_mul (aux_sym_8036 j₀ aux_sym_1391)
  have aux_sym_9303 : 0 ≤ Real.log |(discr K : ℝ)| := log_le_lem_384
  have hL2 : 0 ≤ Real.log (placeIdealFinsetDef T) := log_le_of_place_finset_lem_3 T
  have hS : 0 ≤ ∑ j' ∈ I, aux_sym_9179 ![a j' / a j₀] :=
    Finset.sum_nonneg fun _ _ => aux_le_lem_3861 _
  have h_step_37854 : (0 : ℝ) ≤ (A (I.card - 1) d : ℝ) := Nat.cast_nonneg _
  by_cases h_step_34372 : j = j₀
  · subst h_step_34372
    rw [hx₀, aux_lem_13828, Height.logHeight₁_one, zero_div]
    exact mul_nonneg h_step_37854 (by linarith)
  have hjm : j ∈ I.erase j₀ := Finset.mem_erase.2 ⟨h_step_34372, hj⟩
  set m := I.card - 1
  have aux_sym_7610 : (I.erase j₀).card = m := Finset.card_erase_of_mem aux_sym_1391
  let e : Fin m ≃ ↥(I.erase j₀) := ((I.erase j₀).equivFinOfCardEq aux_sym_7610).symm
  have aux_sym_8919 : ∀ {M : Type} [AddCommMonoid M] (g : Fin r → M),
      ∑ i, g (e i) = ∑ j ∈ I.erase j₀, g j := fun g => by
    rw [← Finset.sum_coe_sort (I.erase j₀)]
    exact e.sum_comp (fun j => g j)
  let a' : Fin m → K := fun i => -(a (e i) / a j₀)
  let x' : Fin m → K := fun i => x (e i)
  have h_step_25630 : ∀ i, placeFinsetDef_5 T (x' i) :=
    fun i => hunit _ (Finset.mem_of_mem_erase (e i).2)
  have h_step_31234 : ∑ j ∈ I.erase j₀, a j * x j = -a j₀ := by
    have h := Finset.add_sum_erase I (fun j => a j * x j) aux_sym_1391
    rw [hsum, hx₀, mul_one] at h
    linear_combination h
  have heq : ∑ i, a' i * x' i = 1 := by
    calc ∑ i, a' i * x' i = ∑ j ∈ I.erase j₀, -(a j / a j₀) * x j :=
          aux_sym_8919 fun j => -(a j / a j₀) * x j
      _ = -(∑ j ∈ I.erase j₀, a j * x j) / a j₀ := by
          rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ = 1 := by rw [h_step_31234, neg_neg, div_self ha₀]
  have h_step_48919 : ∀ J : Finset (Fin m), J.Nonempty → ∑ i ∈ J, a' i * x' i ≠ 0 := by
    intro J aux_sym_5952
    let f : Fin m ↪ Fin r := e.toEmbedding.trans (Function.Embedding.subtype _)
    have h_step_14298 : J.map f ⊆ I.erase j₀ := by
      intro y hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hy
      exact (e i).2
    have hne' := hsub _ (h_step_14298.trans_ssubset (Finset.erase_ssubset aux_sym_1391)) (aux_sym_5952.map)
    rw [Finset.sum_map] at hne'
    have h : ∑ i ∈ J, a' i * x' i = -(∑ i ∈ J, a (f i) * x (f i)) / a j₀ := by
      rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ => by simp only [a', x', f]; simp; ring
    rw [h]
    exact div_ne_zero (neg_ne_zero.2 hne') ha₀
  have hB := hA m d K hd T a' x' h_step_25630 heq h_step_48919
  have ha' : aux_sym_9179 a' ≤ ∑ j' ∈ I, aux_sym_9179 ![a j' / a j₀] := by
    calc aux_sym_9179 a' ≤ ∑ i, aux_sym_9179 ![a' i] := sum_le_lem_51 a'
      _ = ∑ i, aux_sym_9179 ![a (e i) / a j₀] := Finset.sum_congr rfl fun i _ => by
          simp only [a', aux_lem_13828, Height.logHeight₁_neg]
      _ = ∑ j ∈ I.erase j₀, aux_sym_9179 ![a j / a j₀] := aux_sym_8919 fun j => aux_sym_9179 ![a j / a j₀]
      _ ≤ ∑ j' ∈ I, aux_sym_9179 ![a j' / a j₀] :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            fun _ _ _ => aux_le_lem_3861 _
  have hxj : x' (e.symm ⟨j, hjm⟩) = x j := by simp [x']
  calc aux_sym_9179 ![x j] ≤ aux_sym_9179 x' := hxj ▸ aux_le_lem_3115 x' (e.symm ⟨j, hjm⟩)
    _ ≤ (A m d : ℝ) * (1 + aux_sym_9179 a' + Real.log |(discr K : ℝ)| + Real.log (placeIdealFinsetDef T)) := hB
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) h_step_37854

end aux_sym_5167.AuxNs191.AuxNs380
