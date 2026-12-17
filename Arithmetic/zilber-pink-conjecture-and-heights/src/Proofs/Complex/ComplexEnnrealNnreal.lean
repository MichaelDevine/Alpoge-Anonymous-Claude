import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixDet14

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_2662.B.ComplexEnnrealNs

open scoped NNReal ENNReal

noncomputable section

def aux_sym_377 {aux_sym_4414 : Type} [Fintype aux_sym_4414] (f : aux_sym_4414 →₀ ℕ) : ℕ := ∑ j, f j

theorem aux_lem_25787 {aux_sym_4414 : Type} [Fintype aux_sym_4414] (f g : aux_sym_4414 →₀ ℕ) : aux_sym_377 (f + g) = aux_sym_377 f + aux_sym_377 g := by
  simp [aux_sym_377, Finset.sum_add_distrib]

def sum_aux {aux_sym_4414 : Type} {r : ℕ} (χ : Fin r → ℕ) (b : Fin r → aux_sym_4414 →₀ ℕ) : aux_sym_4414 →₀ ℕ := ∑ i, χ i • b i

theorem aux_eq_zero_lem_1826 {aux_sym_4414 : Type} {r : ℕ} (b : Fin r → aux_sym_4414 →₀ ℕ) : sum_aux 0 b = 0 := by
  simp [sum_aux]

theorem aux_eq_lem_9668 {aux_sym_4414 : Type} {r : ℕ} (χ : Fin r → ℕ) (b : Fin r → aux_sym_4414 →₀ ℕ) (i : Fin r) :
    sum_aux (χ + Pi.single i 1) b = sum_aux χ b + b i := by
  simp only [sum_aux, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [Pi.single_eq_of_ne hk]) (by simp)]
  simp

def complexProdDef_4 {r : ℕ} (lam : Fin r → ℂ) (χ : Fin r → ℕ) : ℂ := ∏ i, lam i ^ χ i

theorem eq_of_complex_lem_609 {r : ℕ} (lam : Fin r → ℂ) : complexProdDef_4 lam 0 = 1 := by
  simp [complexProdDef_4]

theorem eq_of_complex_lem_585 {r : ℕ} (lam : Fin r → ℂ) (χ : Fin r → ℕ) (i : Fin r) :
    complexProdDef_4 lam (χ + Pi.single i 1) = complexProdDef_4 lam χ * lam i := by
  simp only [complexProdDef_4, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single i (fun k _ hk => by simp [Pi.single_eq_of_ne hk]) (by simp)]
  simp

theorem aux_eq_lem_2634 {σ : Type} [Fintype σ] (x : σ → ℂ) (a b : σ →₀ ℕ) :
    aux_sym_2662.B.aux_decl_790 x (a + b) = aux_sym_2662.B.aux_decl_790 x a * aux_sym_2662.B.aux_decl_790 x b := by
  simp [aux_sym_2662.B.aux_decl_790, pow_add, Finset.prod_mul_distrib]

theorem aux_eq_lem_11168 {aux_sym_4414 : Type} {ℓ : ℕ} (κ : aux_sym_4414 → Fin ℓ → ℚ) (a b : aux_sym_4414 →₀ ℕ) :
    aux_sym_2662.F.aux_sym_10288 κ (a + b) = aux_sym_2662.F.aux_sym_10288 κ a + aux_sym_2662.F.aux_sym_10288 κ b := by
  unfold aux_sym_2662.F.aux_sym_10288
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ m n => by simp [add_smul])

theorem aux_lem_10779 {aux_sym_4414 : Type} [Finite aux_sym_4414] (lt : (aux_sym_4414 →₀ ℕ) → (aux_sym_4414 →₀ ℕ) → Prop)
    [IsStrictTotalOrder (aux_sym_4414 →₀ ℕ) lt] (aux_sym_1264 : ∀ a b c, lt a b → lt (a + c) (b + c))
    (h0 : ∀ b, b ≠ 0 → lt 0 b) : WellFounded lt := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨f, hf⟩ => ?_⟩
  have hdesc : ∀ m k, lt (f (m + k + 1)) (f m) := by
    intro m k
    induction k with
    | zero => simpa using hf m
    | succ k ih => exact _root_.trans (hf (m + k + 1)) ih
  obtain ⟨m, n, hmn, hle⟩ := (wellQuasiOrdered_le (α := aux_sym_4414 →₀ ℕ)) f
  obtain ⟨d, hd⟩ := exists_add_of_le hle
  have hlt : lt (f n) (f m) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hmn
    rw [hk]
    exact hdesc m k
  by_cases aux_sym_6653 : d = 0
  · rw [aux_sym_6653, add_zero] at hd
    rw [hd] at hlt
    exact irrefl _ hlt
  · have h1 := aux_sym_1264 0 d (f m) (h0 d aux_sym_6653)
    rw [zero_add, add_comm, ← hd] at h1
    exact irrefl _ (_root_.trans h1 hlt)

theorem aux_lem_5915 {aux_sym_4414 : Type} [Finite aux_sym_4414] (E : Set (aux_sym_4414 →₀ ℕ)) :
    ∃ G : Finset (aux_sym_4414 →₀ ℕ), (∀ g ∈ G, g ∈ E) ∧ ∀ b ∈ E, ∃ g ∈ G, g ≤ b := by
  classical
  have hfin : {m | Minimal (· ∈ E) m}.Finite :=
    WellQuasiOrderedLE.finite_of_isAntichain
      (fun a ha b hb hab hle => hab (le_antisymm hle (hb.2 ha.1 hle)))
  refine ⟨hfin.toFinset, fun g hg => ((hfin.mem_toFinset).1 hg).1, fun b hb => ?_⟩
  obtain ⟨g, hgb, hg⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ E) b hb
  exact ⟨g, (hfin.mem_toFinset).2 hg, hgb⟩

theorem complex_sum_le_lem {aux_sym_4414 : Type} [Fintype aux_sym_4414] {r : ℕ} (lt : (aux_sym_4414 →₀ ℕ) → (aux_sym_4414 →₀ ℕ) → Prop)
    (hwf : WellFounded lt) (aux_sym_1264 : ∀ a b c, lt a b → lt (a + c) (b + c))
    (E : Set (aux_sym_4414 →₀ ℕ)) (bs bs' : Fin r → aux_sym_4414 →₀ ℕ) (hgen : ∀ b ∈ E, ∃ i, bs i ≤ b)
    (hlt : ∀ i, lt (bs' i) (bs i)) (b : aux_sym_4414 →₀ ℕ) :
    ∃ (χ : Fin r → ℕ) (aux_sym_3389 : aux_sym_4414 →₀ ℕ), aux_sym_3389 ∉ E ∧ b + sum_aux χ bs' = aux_sym_3389 + sum_aux χ bs ∧
      aux_sym_377 b ≤ aux_sym_377 aux_sym_3389 + (∑ i, aux_sym_377 (bs i)) * ∑ i, χ i ∧
      ∀ (ν : aux_sym_4414 → ℂ) (lam : Fin r → ℂ), (∀ i, aux_sym_2662.B.aux_decl_790 ν (bs i) = lam i * aux_sym_2662.B.aux_decl_790 ν (bs' i)) →
        aux_sym_2662.B.aux_decl_790 ν b = complexProdDef_4 lam χ * aux_sym_2662.B.aux_decl_790 ν aux_sym_3389 := by
  induction b using hwf.induction with
  | _ b ih =>
  by_cases hb : b ∈ E
  · obtain ⟨i, hi⟩ := hgen b hb
    obtain ⟨δ, hδ⟩ := exists_add_of_le hi
    have hc : lt (bs' i + δ) b := by
      rw [hδ]
      exact aux_sym_1264 _ _ δ (hlt i)
    obtain ⟨χ, aux_sym_3389, aux_sym_989, aux_sym_8526, aux_sym_8921, h_step_16576⟩ := ih (bs' i + δ) hc
    refine ⟨χ + (Pi.single i 1 : Fin r → ℕ), aux_sym_3389, aux_sym_989, ?_, ?_, ?_⟩
    · rw [aux_eq_lem_9668, aux_eq_lem_9668, hδ]
      calc bs i + δ + (sum_aux χ bs' + bs' i) = (bs' i + δ + sum_aux χ bs') + bs i := by abel
        _ = (aux_sym_3389 + sum_aux χ bs) + bs i := by rw [aux_sym_8526]
        _ = aux_sym_3389 + (sum_aux χ bs + bs i) := by abel
    · have e1 : aux_sym_377 b = aux_sym_377 (bs i) + aux_sym_377 δ := by rw [hδ]; exact aux_lem_25787 _ _
      have e2 : aux_sym_377 (bs' i + δ) = aux_sym_377 (bs' i) + aux_sym_377 δ := aux_lem_25787 _ _
      have aux_sym_7858 : aux_sym_377 (bs i) ≤ ∑ k, aux_sym_377 (bs k) :=
        Finset.single_le_sum (f := fun k => aux_sym_377 (bs k)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have aux_sym_755 : ∑ k, (χ + (Pi.single i 1 : Fin r → ℕ)) k = ∑ k, χ k + 1 := by
        simp [Finset.sum_add_distrib]
      rw [aux_sym_755, mul_add, mul_one]
      generalize (∑ k, aux_sym_377 (bs k)) * ∑ k, χ k = t at *
      generalize ∑ k, aux_sym_377 (bs k) = C at *
      omega
    · intro ν lam hrel
      rw [eq_of_complex_lem_585, hδ, aux_eq_lem_2634, hrel i, mul_assoc, ← aux_eq_lem_2634, h_step_16576 ν lam hrel]
      ring
  · refine ⟨0, b, hb, by simp [aux_eq_zero_lem_1826], by simp, fun ν lam _ => by simp [eq_of_complex_lem_609]⟩

def finsuppDef_55 {Y aux_sym_4414 : Type} [Finite aux_sym_4414] (γ : Y ⊕ aux_sym_4414 →₀ ℕ) : aux_sym_4414 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => γ (Sum.inr j))

def finsuppDef_23 {Y aux_sym_4414 : Type} [Finite Y] [Finite aux_sym_4414] {r : ℕ} (aux_sym_4076 : (aux_sym_4414 →₀ ℕ) → Fin r → ℕ)
    (h_step_16613 : (aux_sym_4414 →₀ ℕ) → aux_sym_4414 →₀ ℕ) (γ : Y ⊕ aux_sym_4414 →₀ ℕ) : Y ⊕ (Fin r ⊕ aux_sym_4414) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm
    (Sum.elim (fun y => γ (Sum.inl y)) (Sum.elim (aux_sym_4076 (finsuppDef_55 γ)) (fun j => h_step_16613 (finsuppDef_55 γ) j)))

def complexCoeffDef_2 {σ τ : Type} (e : (σ →₀ ℕ) → (τ →₀ ℕ)) (Φ : MvPowerSeries σ ℂ) : MvPowerSeries τ ℂ :=
  Function.extend e (fun γ => MvPowerSeries.coeff γ Φ) 0

theorem coeff_eq_of_complex_lem_6 {σ τ : Type} {e : (σ →₀ ℕ) → (τ →₀ ℕ)} (he : Function.Injective e)
    (Φ : MvPowerSeries σ ℂ) (γ : σ →₀ ℕ) :
    MvPowerSeries.coeff (e γ) (complexCoeffDef_2 e Φ) = MvPowerSeries.coeff γ Φ := by
  rw [MvPowerSeries.coeff_apply]
  exact he.extend_apply _ _ _

theorem coeff_eq_zero_of_complex_lem_2 {σ τ : Type} (e : (σ →₀ ℕ) → (τ →₀ ℕ)) (Φ : MvPowerSeries σ ℂ)
    (γ' : τ →₀ ℕ) (h : ¬ ∃ γ, e γ = γ') : MvPowerSeries.coeff γ' (complexCoeffDef_2 e Φ) = 0 := by
  rw [MvPowerSeries.coeff_apply]
  unfold complexCoeffDef_2
  rw [Function.extend_apply' _ _ _ h]
  rfl

theorem aux_eq_lem_10520 {Y aux_sym_4414 : Type} [Finite Y] [Finite aux_sym_4414] {r : ℕ} (aux_sym_4076 : (aux_sym_4414 →₀ ℕ) → Fin r → ℕ)
    (h_step_16613 : (aux_sym_4414 →₀ ℕ) → aux_sym_4414 →₀ ℕ) (γ : Y ⊕ aux_sym_4414 →₀ ℕ) :
    aux_sym_2662.B.finsuppDef_5 (finsuppDef_23 aux_sym_4076 h_step_16613 γ) = h_step_16613 (finsuppDef_55 γ) := by
  ext j
  simp only [aux_sym_2662.B.finsuppDef_5, Finsupp.snd_sumFinsuppEquivProdFinsupp]
  rfl


theorem aux_injective_lem_108 {Y aux_sym_4414 : Type} [Fintype Y] [Fintype aux_sym_4414] {r : ℕ} (aux_sym_4076 : (aux_sym_4414 →₀ ℕ) → Fin r → ℕ)
    (h_step_16613 : (aux_sym_4414 →₀ ℕ) → aux_sym_4414 →₀ ℕ) (bs bs' : Fin r → aux_sym_4414 →₀ ℕ)
    (aux_sym_8526 : ∀ b, b + sum_aux (aux_sym_4076 b) bs' = h_step_16613 b + sum_aux (aux_sym_4076 b) bs) :
    Function.Injective (finsuppDef_23 (Y := Y) aux_sym_4076 h_step_16613) := by
  intro h_step_37974 h_step_44019 h
  have hY : ∀ y, h_step_37974 (Sum.inl y) = h_step_44019 (Sum.inl y) := fun y => DFunLike.congr_fun h (Sum.inl y)
  have h_step_34581 : aux_sym_4076 (finsuppDef_55 h_step_37974) = aux_sym_4076 (finsuppDef_55 h_step_44019) :=
    funext fun i => DFunLike.congr_fun h (Sum.inr (Sum.inl i))
  have aux_sym_989 : h_step_16613 (finsuppDef_55 h_step_37974) = h_step_16613 (finsuppDef_55 h_step_44019) :=
    Finsupp.ext fun j => DFunLike.congr_fun h (Sum.inr (Sum.inr j))
  have h_step_13830 : finsuppDef_55 h_step_37974 = finsuppDef_55 h_step_44019 := by
    have h1 := aux_sym_8526 (finsuppDef_55 h_step_37974)
    have h2 := aux_sym_8526 (finsuppDef_55 h_step_44019)
    rw [h_step_34581, aux_sym_989, ← h2] at h1
    exact add_right_cancel h1
  ext k
  rcases k with y | j
  · exact hY y
  · exact DFunLike.congr_fun h_step_13830 j

theorem ennreal_nnreal_eq_lem_15 {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (α : σ →₀ ℕ) :
    aux_sym_2662.B.wt ρ α = ((∏ i, ρ i ^ α i : ℝ≥0) : ℝ≥0∞) := by
  simp [aux_sym_2662.B.wt]

theorem aux_sym_6537 {Y aux_sym_4414 : Type} [Fintype Y] [Fintype aux_sym_4414] {r : ℕ} (aux_sym_4076 : (aux_sym_4414 →₀ ℕ) → Fin r → ℕ)
    (h_step_16613 : (aux_sym_4414 →₀ ℕ) → aux_sym_4414 →₀ ℕ) (C : ℕ)
    (aux_sym_8921 : ∀ b, aux_sym_377 b ≤ aux_sym_377 (h_step_16613 b) + C * ∑ i, aux_sym_4076 b i)
    (aux_sym_9724 : Y ⊕ aux_sym_4414 → ℝ≥0) (s : ℝ≥0) (hs1 : s ≤ 1) (hs : ∀ k, s ≤ aux_sym_9724 k) (γ : Y ⊕ aux_sym_4414 →₀ ℕ) :
    aux_sym_2662.B.wt (Sum.elim (fun _ : Y => s) (Sum.elim (fun _ : Fin r => s ^ C) (fun _ : aux_sym_4414 => s)))
      (finsuppDef_23 aux_sym_4076 h_step_16613 γ) ≤ aux_sym_2662.B.wt aux_sym_9724 γ := by
  rw [ennreal_nnreal_eq_lem_15, ennreal_nnreal_eq_lem_15, ENNReal.coe_le_coe]
  have hd := aux_sym_8921 (finsuppDef_55 γ)
  have e1 : (∏ k, (Sum.elim (fun _ : Y => s) (Sum.elim (fun _ : Fin r => s ^ C) (fun _ : aux_sym_4414 => s)) k)
      ^ (finsuppDef_23 aux_sym_4076 h_step_16613 γ k)) =
      s ^ (∑ a, γ (Sum.inl a) + (C * ∑ i, aux_sym_4076 (finsuppDef_55 γ) i + aux_sym_377 (h_step_16613 (finsuppDef_55 γ)))) := by
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
      pow_add, pow_add, pow_mul]
    rfl
  have e2 : (∏ k, s ^ γ k) = s ^ (∑ a, γ (Sum.inl a) + aux_sym_377 (finsuppDef_55 γ)) := by
    rw [Finset.prod_pow_eq_pow_sum, Fintype.sum_sum_type]
    rfl
  rw [e1]
  calc s ^ (∑ a, γ (Sum.inl a) + (C * ∑ i, aux_sym_4076 (finsuppDef_55 γ) i + aux_sym_377 (h_step_16613 (finsuppDef_55 γ))))
      ≤ s ^ (∑ a, γ (Sum.inl a) + aux_sym_377 (finsuppDef_55 γ)) :=
        pow_le_pow_of_le_one (zero_le) hs1 (by omega)
    _ = ∏ k, s ^ γ k := e2.symm
    _ ≤ ∏ k, aux_sym_9724 k ^ γ k :=
        Finset.prod_le_prod₀ (fun _ _ => zero_le) (fun k _ => pow_le_pow_left₀ (zero_le) (hs k) _)

theorem eq_of_complex_lem_1073 {Y aux_sym_4414 : Type} [Fintype Y] [Fintype aux_sym_4414] {r : ℕ} (aux_sym_4076 : (aux_sym_4414 →₀ ℕ) → Fin r → ℕ)
    (h_step_16613 : (aux_sym_4414 →₀ ℕ) → aux_sym_4414 →₀ ℕ) (y : Y → ℂ) (lam : Fin r → ℂ) (ν : aux_sym_4414 → ℂ) (γ : Y ⊕ aux_sym_4414 →₀ ℕ)
    (hm : aux_sym_2662.B.aux_decl_790 ν (finsuppDef_55 γ) = complexProdDef_4 lam (aux_sym_4076 (finsuppDef_55 γ)) * aux_sym_2662.B.aux_decl_790 ν (h_step_16613 (finsuppDef_55 γ))) :
    aux_sym_2662.B.aux_decl_790 (Sum.elim y (Sum.elim lam ν)) (finsuppDef_23 aux_sym_4076 h_step_16613 γ) = aux_sym_2662.B.aux_decl_790 (Sum.elim y ν) γ := by
  have h1 : aux_sym_2662.B.aux_decl_790 (Sum.elim y ν) γ = (∏ a, y a ^ γ (Sum.inl a)) * aux_sym_2662.B.aux_decl_790 ν (finsuppDef_55 γ) := by
    simp only [aux_sym_2662.B.aux_decl_790, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]; rfl
  have h2 : aux_sym_2662.B.aux_decl_790 (Sum.elim y (Sum.elim lam ν)) (finsuppDef_23 aux_sym_4076 h_step_16613 γ) =
      (∏ a, y a ^ γ (Sum.inl a)) * (complexProdDef_4 lam (aux_sym_4076 (finsuppDef_55 γ)) * aux_sym_2662.B.aux_decl_790 ν (h_step_16613 (finsuppDef_55 γ))) := by
    simp only [aux_sym_2662.B.aux_decl_790, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, complexProdDef_4]; rfl
  rw [h1, h2, hm]

theorem prod_le_of_nnreal_lem_2 {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : ι → ℝ≥0) (k : ι) :
    ∏ i, min 1 (ρ i) ≤ ρ k := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  have hp : ∏ x ∈ Finset.univ.erase k, min 1 (ρ x) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => zero_le) (fun _ _ => min_le_left _ _)
  calc min 1 (ρ k) * ∏ x ∈ Finset.univ.erase k, min 1 (ρ x) ≤ min 1 (ρ k) * 1 := by gcongr
    _ ≤ ρ k := by rw [mul_one]; exact min_le_right _ _

end

end aux_sym_2662.B.ComplexEnnrealNs

namespace aux_sym_2662.B

open scoped NNReal ENNReal

theorem aux_lem_13430 : aux_sym_2662.B.aux_sym_5329 := by
  intro Y aux_sym_4414 _ _ ℓ lt hlt aux_sym_1264 h0 κ
  have := hlt
  classical
  have hwf := ComplexEnnrealNs.aux_lem_10779 lt aux_sym_1264 h0
  let E : Set (aux_sym_4414 →₀ ℕ) := {b | ∃ b', lt b' b ∧ aux_sym_2662.F.aux_sym_10288 κ b' = aux_sym_2662.F.aux_sym_10288 κ b}
  obtain ⟨G, hGE, hG⟩ := ComplexEnnrealNs.aux_lem_5915 E
  let bs : Fin G.card → aux_sym_4414 →₀ ℕ := fun i => (G.equivFin.symm i : aux_sym_4414 →₀ ℕ)
  have h_step_11674 : ∀ i, ∃ b', lt b' (bs i) ∧ aux_sym_2662.F.aux_sym_10288 κ b' = aux_sym_2662.F.aux_sym_10288 κ (bs i) :=
    fun i => hGE _ (G.equivFin.symm i).2
  choose bs' h_step_26888 using h_step_11674
  have hgen : ∀ b ∈ E, ∃ i, bs i ≤ b := by
    intro b hb
    obtain ⟨g, hg, hgb⟩ := hG b hb
    exact ⟨G.equivFin ⟨g, hg⟩, by simpa [bs] using hgb⟩
  have hdist : ∀ aux_sym_8407 aux_sym_6691, aux_sym_8407 ∉ E → aux_sym_6691 ∉ E → aux_sym_2662.F.aux_sym_10288 κ aux_sym_8407 = aux_sym_2662.F.aux_sym_10288 κ aux_sym_6691 → aux_sym_8407 = aux_sym_6691 := by
    intro aux_sym_8407 aux_sym_6691 h1 h2 hk
    refine Std.Trichotomous.trichotomous (r := lt) aux_sym_8407 aux_sym_6691 ?_ ?_
    · intro h
      apply h2
      simp only [E, Set.mem_ofPred_eq]
      exact ⟨aux_sym_8407, h, hk⟩
    · intro h
      apply h1
      simp only [E, Set.mem_ofPred_eq]
      exact ⟨aux_sym_6691, h, hk.symm⟩
  refine ⟨G.card, bs, bs', fun i => ⟨(h_step_26888 i).1, (h_step_26888 i).2.symm⟩, ?_⟩
  intro Φ hΦ
  choose aux_sym_4076 h_step_16613 h_step_25741 aux_sym_8526 aux_sym_8921 h_step_16576 using
    ComplexEnnrealNs.complex_sum_le_lem lt hwf aux_sym_1264 E bs bs' hgen (fun i => (h_step_26888 i).1)
  have he : Function.Injective (ComplexEnnrealNs.finsuppDef_23 (Y := Y) aux_sym_4076 h_step_16613) := ComplexEnnrealNs.aux_injective_lem_108 aux_sym_4076 h_step_16613 bs bs' aux_sym_8526
  have hr : ∀ h_step_32211, MvPowerSeries.coeff h_step_32211 (ComplexEnnrealNs.complexCoeffDef_2 (ComplexEnnrealNs.finsuppDef_23 (Y := Y) aux_sym_4076 h_step_16613) Φ) ≠ 0 →
      ∃ a, ComplexEnnrealNs.finsuppDef_23 (Y := Y) aux_sym_4076 h_step_16613 a = h_step_32211 := by
    intro h_step_32211 h
    by_contra hn
    exact h (ComplexEnnrealNs.coeff_eq_zero_of_complex_lem_2 _ Φ h_step_32211 hn)
  refine ⟨ComplexEnnrealNs.complexCoeffDef_2 (ComplexEnnrealNs.finsuppDef_23 (Y := Y) aux_sym_4076 h_step_16613) Φ, ?_, ?_, ?_⟩
  · rw [aux_sym_2662.B.complexNnrealDef, Set.mem_ofPred_eq] at hΦ ⊢
    obtain ⟨aux_sym_9724, hpos, hfin⟩ := hΦ
    obtain ⟨s, hs0, hs1, hs⟩ : ∃ s : ℝ≥0, 0 < s ∧ s ≤ 1 ∧ ∀ k, s ≤ aux_sym_9724 k :=
      ⟨_, Finset.prod_pos (fun k _ => lt_min one_pos (hpos k)),
        Finset.prod_le_one₀ (fun _ _ => zero_le) (fun _ _ => min_le_left _ _),
        ComplexEnnrealNs.prod_le_of_nnreal_lem_2 aux_sym_9724⟩
    refine ⟨Sum.elim (fun _ : Y => s) (Sum.elim (fun _ : Fin G.card => s ^ (∑ i, ComplexEnnrealNs.aux_sym_377 (bs i)))
      (fun _ : aux_sym_4414 => s)), ?_, ?_⟩
    · intro k
      rcases k with y | i | j
      · exact hs0
      · exact pow_pos hs0 _
      · exact hs0
    · refine lt_of_le_of_lt ?_ hfin
      unfold aux_sym_2662.B.coeffSumDef_14
      rw [← he.tsum_eq]
      · refine ENNReal.tsum_le_tsum fun γ => ?_
        rw [ComplexEnnrealNs.coeff_eq_of_complex_lem_6 he]
        have hw := ComplexEnnrealNs.aux_sym_6537 aux_sym_4076 h_step_16613 _ aux_sym_8921 aux_sym_9724 s hs1 hs γ
        gcongr
      · intro γ' hγ'
        by_contra hn
        apply hγ'
        simp [ComplexEnnrealNs.coeff_eq_zero_of_complex_lem_2 _ Φ γ' hn]
  · intro γ γ' h1 h2 hk
    obtain ⟨a, rfl⟩ := hr γ h1
    obtain ⟨a', rfl⟩ := hr γ' h2
    rw [ComplexEnnrealNs.aux_eq_lem_10520, ComplexEnnrealNs.aux_eq_lem_10520] at hk ⊢
    exact hdist _ _ (h_step_25741 _) (h_step_25741 _) hk
  · refine ⟨1, one_pos, le_rfl, 0, ?_⟩
    intro y lam ν _ _ _ hrel
    unfold aux_sym_2662.B.ev aux_sym_2662.B.aux_sym_6737
    rw [← he.tsum_eq]
    · refine tsum_congr fun γ => ?_
      rw [ComplexEnnrealNs.coeff_eq_of_complex_lem_6 he, ComplexEnnrealNs.eq_of_complex_lem_1073 aux_sym_4076 h_step_16613 y lam ν γ (h_step_16576 _ ν lam hrel)]
    · intro γ' hγ'
      by_contra hn
      apply hγ'
      simp [ComplexEnnrealNs.coeff_eq_zero_of_complex_lem_2 _ Φ γ' hn]

end aux_sym_2662.B
