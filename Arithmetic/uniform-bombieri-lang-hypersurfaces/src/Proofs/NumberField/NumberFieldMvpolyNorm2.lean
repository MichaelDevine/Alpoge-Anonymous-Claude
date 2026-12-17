module
public import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq23

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs3594
open aux_sym_4157 MvPolynomial NumberField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : aux_sym_9536 g y x) (hg : g ≤ g') : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans hg, hb.2.trans (Nat.pow_le_pow_right two_pos hg)⟩, he⟩

private theorem aux_sym_9024 {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hP : auxDef_4018 g P T) : P.n ≤ g := by
  have h1 := Fintype.card_le_of_injective T fun a b h => hP.2.1.injective (congrArg P.x h)
  simp only [Fintype.card_fin] at h1
  obtain ⟨j, -⟩ := P.proper
  have h2 := hP.1
  have h3 := j.pos
  omega

private theorem aux_le_lem_5722 {L : Type} [Field L] (O : ValuationSubring L) {c : L}
    (hc : c ≠ 0) (h : c⁻¹ ∈ O) : 1 ≤ O.valuation c := by
  have h1 := (O.valuation_le_one_iff _).2 h
  have h2 : O.valuation c * O.valuation c⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  calc 1 = O.valuation c * O.valuation c⁻¹ := h2.symm
    _ ≤ O.valuation c * 1 := by gcongr
    _ = O.valuation c := mul_one _

private theorem of_sum_lem_9 {ι : Type} {g : ℕ} (s : ι →₀ ℕ) (hs : (s.sum fun _ e => e) ≤ g) :
    aux_sym_388 g (monomial s (1 : ℤ)) := by
  classical
  refine ⟨by rw [totalDegree_monomial s one_ne_zero]; exact hs, ?_⟩
  simp only [support_monomial, one_ne_zero, ite_false, Finset.sum_singleton, coeff_monomial, ite_true,
    Int.natAbs_one]
  exact Nat.one_le_two_pow

private theorem aux_sym_290 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) : z.val 0 = 0 := by
  unfold AuxStruct13.val
  split_ifs
  · exact map_zero z.φ
  · rfl

private theorem aux_le_lem_6726 {F : Type} [Field F] [NumberField F] (hl : AuxNs1230) (w : aux_sym_9762 F) {N N' : ℕ+}
    (h : N ∣ N') : w.bound N ≤ w.bound N' := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨-, h2, -⟩ := hl F
  rw [(h2 w N k).2.1]
  have h1 := (h2 w N k).1
  have hk := (h2 w k N).1
  nlinarith

theorem norm_le_of_number_field_lem_3 {G : ℕ → ℕ} (hl : AuxNs1230) (hG : aux_sym_8606 G) (hS : AuxNs32.AuxNs263 G) (hT : auxDef_11788 G)
    {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {q s m : ℕ} {t : Fin q → Fin s → P.K} {a : Fin q → P.K}
    {σ : Fin (P.n + 1) → P.K} (hP : auxDef_4018 g P T) (hs : s ≤ g) (hm : m ≤ g)
    (ht : ∀ i j, aux_sym_9536 g (P.x ∘ T) (t i j)) (ha : ∀ i, aux_sym_9536 g (P.x ∘ T) (a i))
    (hσ : ∀ l, aux_sym_9536 g (P.x ∘ T) (σ l))
    (h_step_6366 : ∀ i (O : ValuationSubring P.K), AuxNs711 O (t i) → ∀ l, σ l * a i ^ m ∈ O)
    {F : Type} [Field F] [NumberField F] (z : AuxStruct13 P.K F) (hz : auxDef_12161 (G (G (g + 1))) (P.x ∘ T) z)
    (w : aux_sym_9762 F) (i : Fin q) (hw : ∀ j, w.norm (z.val (t i j)) ≤ w.bound (aux_decl_18 g)) (l : Fin (P.n + 1)) :
    w.norm (z.val (σ l * a i ^ m)) ≤ w.bound (aux_decl_18 (G (G (g + 1)))) := by
  classical
  obtain ⟨hN, hB, -⟩ := hl F
  set e := G (g + 1) with he
  have aux_sym_1561 : g + 1 < e := hG.aux_sym_117 (g + 1)
  have heG : e < G e := hG.aux_sym_117 e
  by_cases hb : σ l * a i ^ m = 0
  · rw [hb, aux_sym_290, ((hN w 0 0).2.2.2.1).2 rfl]
    exact zero_le_one.trans (hB w _ 1).1
  let E : AuxNs1828 := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := hP.2.1 }
  have hτ : Fintype.card E.τ ≤ e := by
    change Fintype.card (Fin P.n) ≤ e
    rw [Fintype.card_fin]
    have := aux_sym_9024 hP
    omega
  let v : Fin 2 → P.K := ![σ l, a i]
  have aux_sym_6589 : ∀ k, aux_sym_9536 (g + 1) E.y (v k) := by
    intro k
    fin_cases k
    · exact aux_sym_10705 (hσ l) (Nat.le_succ g)
    · exact aux_sym_10705 (ha i) (Nat.le_succ g)
  let d : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 m
  have hd : (d.sum fun _ e => e) ≤ g + 1 := by
    simp only [d]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
      Finsupp.sum_single_index rfl]
    omega
  have hden : aeval v (monomial d (1 : ℤ)) = σ l * a i ^ m := by
    simp [d, v, aeval_monomial, Finsupp.prod_add_index', pow_add, Finsupp.prod_single_index]
  have aux_sym_3753 : aux_sym_388 (g + 1) (1 : MvPolynomial (Fin 2) ℤ) := by
    rw [← C_1, C_apply]
    exact of_sum_lem_9 0 (by simp)
  have aux_sym_8683 := (hS.2.1 E (g + 1) (Fin 2)).1 v
  have h_step_16393 : aux_sym_9536 e E.y (σ l * a i ^ m) :=
    aux_sym_8683 _ aux_sym_6589 ⟨monomial d 1, 1, of_sum_lem_9 d hd, aux_sym_3753, by rw [map_one]; exact one_ne_zero,
      by rw [map_one, one_mul, hden]⟩
  have h_step_45370 : aux_sym_9536 e E.y (σ l * a i ^ m)⁻¹ :=
    aux_sym_8683 _ aux_sym_6589 ⟨1, monomial d 1, aux_sym_3753, of_sum_lem_9 d hd, by rw [hden]; exact hb,
      by rw [hden, mul_inv_cancel₀ hb, map_one]⟩
  have hFa : E.AuxStruct302 e (t i) :=
    ⟨hτ, by rw [Fintype.card_fin]; omega, fun j => aux_sym_10705 (ht i j) (by omega)⟩
  have h_step_9688 : E.AuxStruct302 e (fun _ : Fin 1 => (σ l * a i ^ m)⁻¹) :=
    ⟨hτ, by rw [Fintype.card_fin]; omega, fun _ => h_step_45370⟩
  have aux_sym_1515 : ∀ O : ValuationSubring E.K, AuxNs711 O (t i) →
      ∃ j : Fin 1, 1 ≤ O.valuation ((fun _ : Fin 1 => (σ l * a i ^ m)⁻¹) j) := fun O hO =>
    ⟨0, aux_le_lem_5722 O (inv_ne_zero hb) (by rw [inv_inv]; exact h_step_6366 i O hO l)⟩
  have h_step_9040 : ∀ j, w.norm (z.val (t i j)) ≤ w.bound (aux_decl_18 e) := fun j =>
    (hw j).trans (aux_le_lem_6726 hl w (PNat.dvd_iff.2 (Nat.factorial_dvd_factorial (by omega))))
  obtain ⟨-, hT'⟩ := hT E e (Fin s) (Fin 1) (t i) _ hFa h_step_9688 aux_sym_1515 F z w hz h_step_9040
  have hmem : σ l * a i ^ m ∈ z.A := aux_mem_lem_1526 z hz heG.le h_step_16393
  have h_step_25680 : (σ l * a i ^ m)⁻¹ ∈ z.A := aux_mem_lem_1526 z hz heG.le h_step_45370
  obtain ⟨hinv, aux_sym_8036⟩ := aux_sym_63 z hmem h_step_25680 hb
  rw [hinv, (hN w _ 0).2.1] at hT'
  have hpos : 0 < w.norm (z.val (σ l * a i ^ m)) :=
    lt_of_le_of_ne (hN w _ 0).2.2.1 fun h => aux_sym_8036 (((hN w _ 0).2.2.2.1).1 h.symm)
  rwa [← div_eq_mul_inv, one_le_div hpos] at hT'

end aux_sym_5167.AuxNs416.AuxNs3594
