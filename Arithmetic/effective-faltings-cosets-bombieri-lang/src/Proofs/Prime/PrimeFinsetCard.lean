module
public import Proofs.Topology.PrimeTendstoNhds3

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs3164

open aux_sym_4157 AuxNs3019

namespace AuxNs4627

def finsetDef_339 (x t : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc x (2 * x)).filter
    (fun m => Squarefree m ∧ ∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i))

theorem aux_iff_lem_1704 {x t m : ℕ} :
    m ∈ finsetDef_339 x t ↔
      x ≤ m ∧ m ≤ 2 * x ∧ Squarefree m ∧ ∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i) := by
  unfold finsetDef_339
  simp only [Finset.mem_filter, Finset.mem_Icc, and_assoc]

theorem card_le_lem_65 (x t : ℕ) :
    {m : ℕ | x ≤ m ∧ m ≤ 2 * x ∧ Squarefree m ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i)}.ncard = (finsetDef_339 x t).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, aux_iff_lem_1704]

theorem card_le_lem_359 (x t : ℕ) (hx : 1 ≤ x) : (finsetDef_339 x t).card ≤ 2 * x := by
  have h : finsetDef_339 x t ⊆ Finset.Icc x (2 * x) := fun m hm => by
    rw [aux_iff_lem_1704] at hm
    exact Finset.mem_Icc.2 ⟨hm.1, hm.2.1⟩
  have := Finset.card_le_card h
  rw [Nat.card_Icc] at this
  omega

theorem aux_lt_lem_215 {x t m m' : ℕ} (hm : m ∈ finsetDef_339 x t) (hm' : m' ∈ finsetDef_339 x t)
    (h : m < m') : m + t < m' := by
  rw [aux_iff_lem_1704] at hm hm'
  by_contra hc
  exact hm.2.2.2 (m' - m) (by omega) (by omega) (by rw [Nat.add_sub_cancel' h.le]; exact hm'.2.2.1)

theorem prod_le_of_prime_lem_4 {k : ℕ} (p : Fin k → ℕ) (hp : ∀ j, (p j).Prime) (j : Fin k) :
    p j ≤ ∏ i, p i ^ 2 :=
  (Nat.le_self_pow two_ne_zero (p j)).trans
    (Finset.single_le_prod (fun i _ => Nat.one_le_pow _ _ (hp i).pos) (Finset.mem_univ j))

theorem card_le_of_prime_prod_lem (h_step_46734 : auxDef_14267) (h_step_21670 : primeProdDef_8)
    (hInv : AuxNs3058) (k x₀ t₀ : ℕ)
    (hB : ∀ x t m : ℕ, x₀ ≤ x → t₀ ≤ t → x ≤ m → m ≤ 2 * x →
      (∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i)) →
        ∃ (n : ℕ) (a p : Fin k → ℕ), m < n ∧ n ≤ m + t ∧ (∀ j, a j < 60 * k) ∧
          (∀ j, (p j).Prime) ∧ Function.Injective p ∧ (∀ j, t < 10 * p j) ∧
          ∏ j, p j ^ 2 ≤ x ∧ ∀ j, p j ^ 2 ∣ n + a j)
    (x t : ℕ) (hx₀ : x₀ ≤ x) (hx : 1 ≤ x) (ht₀ : t₀ ≤ t) (ht : 10 ≤ t) :
    ((finsetDef_339 x t).card : ℝ) ≤ 5 * (20 * (60 * k : ℝ)) ^ k * x / (t : ℝ) ^ k := by
  classical
  set S := finsetDef_339 x t
  have h_step_24240 : ∀ m : ℕ, ∃ (n : ℕ) (a p : Fin k → ℕ), m ∈ S →
      m < n ∧ n ≤ m + t ∧ (∀ j, a j < 60 * k) ∧
        (∀ j, (p j).Prime) ∧ Function.Injective p ∧ (∀ j, t < 10 * p j) ∧
        ∏ j, p j ^ 2 ≤ x ∧ ∀ j, p j ^ 2 ∣ n + a j := by
    intro m
    by_cases hm : m ∈ S
    · have hm' := aux_iff_lem_1704.1 hm
      obtain ⟨n, a, p, h⟩ := hB x t m hx₀ ht₀ hm'.1 hm'.2.1 hm'.2.2.2
      exact ⟨n, a, p, fun _ => h⟩
    · exact ⟨0, 0, 0, fun h => absurd h hm⟩
  choose n a p h_step_38922 using h_step_24240
  let T : Finset ℕ := (Finset.Icc 1 x).filter (fun q => t < 10 * q)
  let A : Finset (Fin k → ℕ) := Fintype.piFinset (fun _ => Finset.range (60 * k))
  let P : Finset (Fin k → ℕ) := Fintype.piFinset (fun _ => T)
  have hmaps : ∀ m ∈ S, (a m, p m) ∈ A ×ˢ P := by
    intro m hm
    obtain ⟨-, -, ha, hp, -, htp, aux_sym_8200, -⟩ := h_step_38922 m hm
    refine Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun j => Finset.mem_range.2 (ha j),
      Fintype.mem_piFinset.2 fun j => Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨(hp j).pos, ?_⟩, htp j⟩⟩
    exact (prod_le_of_prime_lem_4 (p m) hp j).trans aux_sym_8200
  have h_step_23817 : ∀ ap ∈ A ×ˢ P,
      ((S.filter (fun m => (a m, p m) = ap)).card : ℝ) ≤ 5 * x / ∏ j, (ap.2 j : ℝ) ^ 2 := by
    rintro ⟨a₀, p₀⟩ -
    set F := S.filter (fun m => (a m, p m) = (a₀, p₀))
    rcases F.eq_empty_or_nonempty with hE | ⟨m₀, hm₀⟩
    · rw [hE, Finset.card_empty, Nat.cast_zero]
      positivity
    obtain ⟨h_step_50743, h_step_48236⟩ := Finset.mem_filter.1 hm₀
    obtain ⟨-, -, -, hp, hinj, -, aux_sym_8200, -⟩ := h_step_38922 m₀ h_step_50743
    simp only [Prod.mk.injEq] at h_step_48236
    rw [h_step_48236.2] at hp hinj aux_sym_8200
    have hQ : 1 ≤ ∏ j, p₀ j ^ 2 := Finset.one_le_prod fun j _ => Nat.one_le_pow _ _ (hp j).pos
    have h_step_40890 : F.card ≤
        {n' : ℕ | x ≤ n' ∧ n' ≤ x + 3 * x ∧ ∀ i, p₀ i ^ 2 ∣ n' + a₀ i}.ncard := by
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard_of_injOn n ?_ ?_
        ((Set.finite_Icc x (x + 3 * x)).subset fun n' hn' => ⟨hn'.1, hn'.2.1⟩)
      · intro m hm
        obtain ⟨h_step_19773, h_step_2717⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hm)
        simp only [Prod.mk.injEq] at h_step_2717
        obtain ⟨hlt, hle, -, -, -, -, -, hdvd⟩ := h_step_38922 m h_step_19773
        have hm' := aux_iff_lem_1704.1 h_step_19773
        have htm := h_step_46734 m t (hx.trans hm'.1) hm'.2.2.2
        refine ⟨by omega, by omega, fun i => ?_⟩
        rw [← h_step_2717.1, ← h_step_2717.2]
        exact hdvd i
      · intro m hm m' hm' hnn
        have h_step_19773 := (Finset.mem_filter.1 (Finset.mem_coe.1 hm)).1
        have h_step_55288 := (Finset.mem_filter.1 (Finset.mem_coe.1 hm')).1
        have h1 := h_step_38922 m h_step_19773
        have h2 := h_step_38922 m' h_step_55288
        rcases lt_trichotomy m m' with hlt | heq | hgt
        · have := aux_lt_lem_215 h_step_19773 h_step_55288 hlt
          omega
        · exact heq
        · have := aux_lt_lem_215 h_step_55288 h_step_19773 hgt
          omega
    have h_step_17762 := h_step_21670 k p₀ a₀ x (3 * x) hp hinj
    have hQx : ((∏ j, p₀ j ^ 2 : ℕ) : ℝ) ≤ x := by exact_mod_cast aux_sym_8200
    have h_step_8187 : (1 : ℝ) ≤ ((∏ j, p₀ j ^ 2 : ℕ) : ℝ) := by exact_mod_cast hQ
    have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
    have h_step_18664 : (0 : ℝ) < ((∏ j, p₀ j ^ 2 : ℕ) : ℝ) := by linarith
    have h_step_7688 : ((3 * x : ℕ) + 1 : ℝ) / ((∏ j, p₀ j ^ 2 : ℕ) : ℝ) + 1 ≤
        5 * x / ((∏ j, p₀ j ^ 2 : ℕ) : ℝ) := by
      rw [div_add_one h_step_18664.ne', div_le_div_iff_of_pos_right h_step_18664]
      push_cast at hQx ⊢
      linarith
    calc (F.card : ℝ) ≤ _ := by exact_mod_cast h_step_40890
      _ ≤ _ := h_step_17762
      _ ≤ _ := h_step_7688
      _ = 5 * x / ∏ j, (p₀ j : ℝ) ^ 2 := by push_cast; rfl
  have hT : ∑ q ∈ T, 1 / (q : ℝ) ^ 2 ≤ 20 / (t : ℝ) := by
    have aux_sym_799 : (1 : ℝ) ≤ (t : ℝ) / 10 := by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast (by omega : 1 * 10 ≤ t)
    have := hInv ((t : ℝ) / 10) aux_sym_799 T fun q hq => by
      have := (Finset.mem_filter.1 hq).2
      rw [div_lt_iff₀ (by norm_num)]
      exact_mod_cast (by omega : t < q * 10)
    calc _ ≤ 2 / ((t : ℝ) / 10) := this
      _ = 20 / (t : ℝ) := by field_simp; ring
  have h_step_49315 : 0 ≤ ∑ q ∈ T, 1 / (q : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have hsum : ∑ ap ∈ A ×ˢ P, 5 * (x : ℝ) / ∏ j, (ap.2 j : ℝ) ^ 2 =
      (60 * k : ℝ) ^ k * (5 * x * (∑ q ∈ T, 1 / (q : ℝ) ^ 2) ^ k) := by
    rw [Finset.sum_product]
    dsimp only
    rw [Finset.sum_const]
    simp only [A, Fintype.card_piFinset, Finset.card_range, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    congr 1
    simp only [div_eq_mul_inv, ← Finset.prod_inv_distrib, ← Finset.mul_sum]
    congr 1
    simp only [P]
    rw [← Finset.prod_univ_sum (t := fun _ => T) (f := fun _ q => ((q : ℝ) ^ 2)⁻¹),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_mul]
  have aux_sym_9449 : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  calc ((S.card : ℕ) : ℝ) = ∑ ap ∈ A ×ˢ P, ((S.filter (fun m => (a m, p m) = ap)).card : ℝ) := by
        rw [Finset.card_eq_sum_card_fiberwise hmaps]
        push_cast
        rfl
    _ ≤ ∑ ap ∈ A ×ˢ P, 5 * (x : ℝ) / ∏ j, (ap.2 j : ℝ) ^ 2 := Finset.sum_le_sum h_step_23817
    _ = (60 * k : ℝ) ^ k * (5 * x * (∑ q ∈ T, 1 / (q : ℝ) ^ 2) ^ k) := hsum
    _ ≤ (60 * k : ℝ) ^ k * (5 * x * (20 / t) ^ k) := by gcongr
    _ = 5 * (20 * (60 * k : ℝ)) ^ k * x / (t : ℝ) ^ k := by
        rw [div_pow, mul_pow (20 : ℝ)]
        field_simp

end AuxNs4627

open AuxNs4627 in
theorem aux_lem_10063 : AuxNs4627 := by
  intro hB h_step_46734 h_step_21670 hInv k hk
  obtain ⟨x₀, t₀, hB⟩ := hB k hk
  refine ⟨max (2 * ((max t₀ 10 : ℕ) : ℝ) ^ k) (5 * (20 * (60 * k : ℝ)) ^ k), max x₀ 1, ?_⟩
  intro x t hx ht
  have hx1 : 1 ≤ x := le_of_max_le_right hx
  rw [card_le_lem_65]
  have h_step_12154 : (0 : ℝ) < (t : ℝ) ^ k := by
    have : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
    positivity
  have h_step_51443 : (0 : ℝ) ≤ x := by positivity
  by_cases h_step_36891 : max t₀ 10 ≤ t
  · calc _ ≤ 5 * (20 * (60 * k : ℝ)) ^ k * x / (t : ℝ) ^ k :=
          card_le_of_prime_prod_lem h_step_46734 h_step_21670 hInv k x₀ t₀ hB x t (le_of_max_le_left hx) hx1
            (le_of_max_le_left h_step_36891) (le_of_max_le_right h_step_36891)
      _ ≤ _ := by gcongr; exact le_max_right _ _
  · have hc : ((finsetDef_339 x t).card : ℝ) ≤ 2 * x := by
      exact_mod_cast card_le_lem_359 x t hx1
    have aux_sym_3163 : (t : ℝ) ^ k ≤ ((max t₀ 10 : ℕ) : ℝ) ^ k := by
      gcongr
      exact_mod_cast (by omega : t ≤ max t₀ 10)
    calc _ ≤ (2 * x : ℝ) := hc
      _ ≤ 2 * ((max t₀ 10 : ℕ) : ℝ) ^ k * x / (t : ℝ) ^ k := by
          rw [le_div_iff₀ h_step_12154]
          nlinarith
      _ ≤ _ := by gcongr; exact le_max_left _ _

end aux_sym_5167.AuxNs3164
