import Proofs.Measure.MeasureMvpolyLinIndep

noncomputable section

open Set Filter

namespace aux_sym_5167.aux_sym_7962.aux_sym_116
open AuxNs5459 (AuxStruct22)

private lemma sum_lem_259 {X : Type} {B : Fin 3 → X → ℝ} {α ψ κ : X → ℝ} {c : ℝ} (h₀ : B 0 = α) (h₁ : B 1 = ψ)
    (h₂ : B 2 = κ + c • α) (z : Fin 3 → ℝ) :
    ∑ i, z i • B i = (z 0 + c * z 2) • α + z 1 • ψ + z 2 • κ := by
  rw [Fin.sum_univ_three, h₀, h₁, h₂]
  funext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma sum_eq_lem_697 {X ι : Type} [Fintype ι] [DecidableEq ι] (B : ι → X → ℝ) (z : ι → ℝ) (i : ι)
    (t : ℝ) : ∑ j, (z + Pi.single i t : ι → ℝ) j • B j = ∑ j, z j • B j + t • B i := by
  simp [Pi.single_apply, add_smul, Finset.sum_add_distrib]

theorem aux_lem_6757 : AuxNs4169 := by
  intro l aux_sym_1624 aux_sym_8654 aux_sym_10674 aux_sym_8082 aux_sym_9955 aux_sym_5803 aux_sym_4093 dual aux_sym_1577 core aux_sym_7847 limit n
    d X _ U y κ b h_step_18435 hopen h_step_36678 hind hcan ε hε
  have h_step_37212 := h_step_18435.1
  obtain ⟨c₁, hc₁⟩ := hcan.free
  have hfα : U.AuxNs670 U.α := (l.aux_sym_11016 _ X U h_step_37212).2.2.2.2.2.2.1
  have h_step_29611 : U.AuxNs670 (aux_sym_18 y) := (aux_sym_1577 _ _ X U y h_step_37212 h_step_36678).1
  have h_step_6903 : ∀ φ, U.AuxNs670 φ → U.AuxNs627 φ := fun φ h => Submodule.subset_span h
  have h_step_7082 : U.AuxNs627 κ := by
    have h : κ = (κ + (c₁ : ℝ) • U.α) - (c₁ : ℝ) • U.α := by simp
    unfold aux_sym_2191.AuxNs627 at *
    rw [h]
    exact sub_mem (h_step_6903 _ hc₁) (Submodule.smul_mem _ _ (h_step_6903 _ hfα))
  have h_step_34149 : ∀ a b c : ℝ, U.AuxNs627 (a • U.α + b • aux_sym_18 y + c • κ) := by
    intro a b c
    have h1 := h_step_6903 _ hfα
    have h2 := h_step_6903 _ h_step_29611
    unfold aux_sym_2191.AuxNs627 at *
    exact add_mem (add_mem (Submodule.smul_mem _ a h1) (Submodule.smul_mem _ b h2)) (Submodule.smul_mem _ c h_step_7082)
  have hF : ∀ a b c a' b' c' : ℝ, a = a' → b = b' → c = c' →
      a • U.α + b • aux_sym_18 y + c • κ = a' • U.α + b' • aux_sym_18 y + c' • κ := by
    rintro a b c _ _ _ rfl rfl rfl; rfl
  obtain ⟨B, hB⟩ : ∃ B : Fin 3 → X → ℝ, B = ![U.α, aux_sym_18 y, κ + (c₁ : ℝ) • U.α] := ⟨_, rfl⟩
  have hB₀ : B 0 = U.α := by simp [hB]
  have hB₁ : B 1 = aux_sym_18 y := by simp [hB]
  have hB₂ : B 2 = κ + (c₁ : ℝ) • U.α := by simp [hB]
  have h_step_20745 : ∀ i, U.AuxNs670 (B i) := by
    intro i
    fin_cases i
    · simpa [hB₀] using hfα
    · simpa [hB₁] using h_step_29611
    · simpa [hB₂] using hc₁
  have hsum := sum_lem_259 hB₀ hB₁ hB₂
  have h_step_52917 : ∀ z : Fin 3 → ℝ, U.AuxNs627 (∑ i, z i • B i) := fun z => by rw [hsum]; exact h_step_34149 _ _ _
  obtain ⟨v, aux_sym_6589⟩ : ∃ v : (Fin 3 → ℝ) → ℝ, v = fun z => U.aux_sym_10069 (∑ i, z i • B i) := ⟨_, rfl⟩
  have h_step_14446 : LocallyLipschitz v := aux_sym_6589 ▸ (aux_sym_4093 n X (Fin 3) U B h_step_18435 fun i => h_step_6903 _ (h_step_20745 i)).1
  have aux_sym_2555 : ∀ z, 0 ≤ v z := fun z => by rw [aux_sym_6589]; exact (aux_sym_1624 n X U _ h_step_18435 (h_step_52917 z)).1
  have hhom : ∀ s > (0 : ℝ), ∀ z, v (s • z) = s ^ (n + 1) * v z := by
    intro s hs z
    have h : ∑ i, (s • z) i • B i = s • ∑ i, z i • B i := by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
    simp only [aux_sym_6589, h]
    exact (aux_sym_1624 n X U _ h_step_18435 (h_step_52917 z)).2.1 s hs
  have h_step_15124 : aux_decl_860 U y κ := by
    unfold aux_decl_860
    exact ⟨h_step_18435, hopen, h_step_36678, ⟨b, hind⟩, hcan⟩
  obtain ⟨c, hc⟩ := aux_sym_7847 n d X U y κ h_step_15124
  have hderiv : ∀ x, 0 < v x → DifferentiableAt ℝ v x →
      0 ≤ fderiv ℝ v x (![-(c₁ : ℝ), 0, 1] - (2 : ℝ) • ![0, 1 / 2, 0]) := by
    intro x hx hdx
    refine limit n c v x ![-(c₁ : ℝ), 0, 1] ![0, 1 / 2, 0] (2 * n + 4) h_step_14446.continuous hx hdx hhom ?_
    intro w ε' hε' hpos
    rw [aux_sym_6589] at hpos
    obtain ⟨V', l', hl', h_step_11335, h_step_17524⟩ := aux_sym_9955 n X U _ h_step_18435 (h_step_52917 _) hpos ε' hε'
    obtain ⟨aux_sym_4028, h_step_51869⟩ : ∃ aux_sym_4028 : ℤ × ℤ × ℤ, aux_sym_4028 = (w 0 + c₁ * w 2, w 1, w 2) := ⟨_, rfl⟩
    obtain ⟨aux_sym_5049, hvc⟩ : ∃ aux_sym_5049 : ℤ × ℤ × ℤ, aux_sym_5049 = aux_sym_4028 + ((c : ℤ), 0, 0) := ⟨_, rfl⟩
    have h_step_50466 : ∀ u : ℤ × ℤ × ℤ,
        U.aux_sym_113 y κ u = (u.1 : ℝ) • U.α + (u.2.1 : ℝ) • aux_sym_18 y + (u.2.2 : ℝ) • κ := fun u => rfl
    have e₀ : ∑ i, ((fun i => (w i : ℝ)) - Pi.single 0 ε' : Fin 3 → ℝ) i • B i + ε' • U.α = U.aux_sym_113 y κ aux_sym_4028 := by
      rw [hsum, h_step_50466]; funext x; simp [h_step_51869]; ring
    have aux_sym_8790 : ∑ i, (fun i => (w i : ℝ)) i • B i = U.aux_sym_113 y κ aux_sym_4028 := by
      rw [hsum, h_step_50466]; funext x; simp [h_step_51869]
    have h_step_8823 : ∑ i, ((fun i => (w i : ℝ)) + Pi.single 0 (c : ℝ) : Fin 3 → ℝ) i • B i = U.aux_sym_113 y κ aux_sym_5049 := by
      rw [hsum, h_step_50466]
      refine hF _ _ _ _ _ _ ?_ ?_ ?_ <;> simp [hvc, h_step_51869]
      ring
    rw [e₀] at h_step_11335
    have h_step_21097 : (0 : ℝ) < l' := by exact_mod_cast hl'
    obtain ⟨V, h_step_54947, h_step_39125⟩ := hc aux_sym_4028 V' l' hl' h_step_11335
    rw [← hvc] at h_step_54947
    obtain ⟨⟨J, aux_sym_5952⟩, -⟩ := id h_step_54947
    have h_step_6745 := (l.change _ X U V J h_step_18435 aux_sym_5952).2.2.1
    have hH := (aux_sym_8654 n X V aux_sym_5952.1).1
    have h_step_45747 : U.AuxNs627 ((c₁ : ℝ) • U.α) := by
      have := h_step_6903 _ hfα
      unfold aux_sym_2191.AuxNs627 at *
      exact Submodule.smul_mem _ _ this
    have aux_sym_8713 : (![-(c₁ : ℝ), 0, 1] ⬝ᵥ fun i => (n + 1 : ℝ) * V.aux_sym_8850 (B i)) / (n + 1) = V.aux_sym_8850 κ := by
      have aux_sym_4595 := (hH U.α (h_step_6745 _ (h_step_6903 _ hfα))).2.1 c₁
      have aux_sym_1264 := (hH κ (h_step_6745 _ h_step_7082)).2.2 _ (h_step_6745 _ h_step_45747)
      simp only [dotProduct, Fin.sum_univ_three, hB₀, hB₂, aux_sym_1264, aux_sym_4595]
      simp
      field_simp
      ring
    refine ⟨V.aux_sym_377, V'.aux_sym_377 / l' ^ (n + 1), (n + 1) * V'.aux_sym_8850 U.α / l' ^ n,
      fun i => (n + 1 : ℝ) * V.aux_sym_8850 (B i), ?_, fun t => ?_, h_step_39125, fun i t => ?_, ?_⟩
    · rw [aux_sym_6589, le_div_iff₀ (by positivity), mul_comm]
      exact h_step_17524
    · refine (aux_sym_8082 n X U V' (U.aux_sym_113 y κ aux_sym_4028) U.α l' t h_step_18435 (h_step_34149 _ _ _) hfα h_step_21097 h_step_11335).trans_eq ?_
      rw [aux_sym_6589]; dsimp only; rw [sum_eq_lem_697, aux_sym_8790, hB₀]
    · have h := aux_sym_8082 n X U V (U.aux_sym_113 y κ aux_sym_5049) (B i) 1 t h_step_18435 (h_step_34149 _ _ _) (h_step_20745 i) one_pos
        (by rwa [one_smul])
      simp only [one_pow, div_one] at h
      refine h.trans_eq ?_
      rw [aux_sym_6589]; dsimp only; rw [sum_eq_lem_697, h_step_8823]
    · intro M η hη
      obtain ⟨R, ha, hb', hcc⟩ := core n d M X U V y κ aux_sym_5049 h_step_15124 h_step_54947 η hη
      refine ⟨R, fun m hm => ?_, fun m hm => ?_, fun m hm => ?_⟩
      · rw [aux_sym_8713]; exact ha m hm
      · simpa only [hB₀] using hb' m hm
      · refine (hcc m hm).trans_eq ?_
        rw [aux_sym_6589]; dsimp only; congr 2
        rw [hsum, h_step_50466]
        refine Eq.trans (b := ((m : ℝ) * aux_sym_5049.1) • U.α + ((m : ℝ) * aux_sym_5049.2.1 - 1 / 2) • aux_sym_18 y +
          (1 + (m : ℝ) * aux_sym_5049.2.2) • κ) ?_ (hF _ _ _ _ _ _ ?_ ?_ ?_)
        · funext x; simp; ring
        all_goals simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        all_goals simp [hvc, h_step_51869]
        ring
  obtain ⟨aux_sym_8921, h_step_33790, -⟩ := aux_sym_10674 n X U h_step_18435
  have h_step_29273 := aux_sym_5803 (Fin 3) v _ h_step_14446 aux_sym_2555 hderiv (Pi.single 0 1)
  have hpos : ∀ t > (0 : ℝ), 0 < U.aux_sym_10069 (U.α + t • (κ - aux_sym_18 y)) := by
    intro t ht
    have h := h_step_29273 t ht.le
    have e₁ : v (Pi.single 0 1) = U.aux_sym_10069 U.α := by
      rw [aux_sym_6589]; dsimp only; rw [hsum]; congr 1; funext x; simp
    have e₂ : v (Pi.single 0 1 + t • (![-(c₁ : ℝ), 0, 1] - (2 : ℝ) • ![0, 1 / 2, 0])) =
        U.aux_sym_10069 (U.α + t • (κ - aux_sym_18 y)) := by
      rw [aux_sym_6589]; dsimp only; rw [hsum]; congr 1; funext x; simp; ring
    rw [e₁, e₂, h_step_33790] at h
    exact lt_of_lt_of_le (by exact_mod_cast aux_sym_8921) h
  have h_step_53964 : U.AuxNs627 (κ - aux_sym_18 y) := by
    convert h_step_34149 0 (-1) 1 using 1
    funext x; simp; ring
  exact dual n X U (κ - aux_sym_18 y) h_step_18435 h_step_53964 (Or.inl hpos) ε hε

end aux_sym_5167.aux_sym_7962.aux_sym_116
