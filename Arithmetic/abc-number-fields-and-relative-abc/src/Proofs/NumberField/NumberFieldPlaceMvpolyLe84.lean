import Proofs.WittVector.WittNumberFieldPlace23
import Proofs.NumberField.NumberFieldMvpolyFinrankEq19
import Proofs.WittVector.WittNumberFieldPlaceMem

noncomputable section
namespace aux_sym_5167.AuxNs1036
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module aux_sym_5167.V aux_sym_5167.V.AuxNs391
  aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_349
open aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.aux_sym_5681
open aux_sym_5167.V.aux_sym_309 (specialize AuxNs5676 aux_sym_311 auxDef_230)
open aux_sym_5167.V.aux_sym_7037 (aux_sym_388 numberFieldSumDef_3)
open aux_sym_4157 (ht)
open Fintype (card)

private theorem aux_le_lem_3525 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem le_of_number_field_lem_17 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : aux_sym_4393 x ≤
    aux_sym_2211 x := by
  have h := ((aux_sym_5167.V.aux_sym_309.aux_lem_23513 F).2 x 0).2.2.2.2.2.2.1
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold aux_sym_4393
  rw [div_le_iff₀ hd]
  linarith

private theorem eq_of_mvpoly_option_lem_2 {γ ι φ μ S : Type} [CommRing S] (c : Option γ → S)
    (x : Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2) → S) (j : μ)
    (P : MvPolynomial (Option γ ⊕ aux_sym_311 ι φ) ℤ) :
    aux_sym_636 c x (rename (aux_sym_268 j) P) = aux_sym_636 c
        (Sum.elim (fun o => x (.inl o)) fun v => x (.inr (j, v))) P := by
  simp only [aux_sym_636, coe_eval₂Hom, eval₂_rename]
  congr 1
  funext v
  rcases v with o | o | v <;> rfl

theorem number_field_place_ne_zero_of_mvpoly_lem_2 (aux_sym_7170 : numberFieldDef_42) (denominator : AuxNs866)
    (aux_sym_8186 : aux_sym_7037.AuxNs3435)
    {aux_sym_5294 aux_sym_7260 aux_sym_1905 : ℕ → ℕ} (input : mvpolyPrimeFinsetDef_2 aux_sym_5294) (formula : numberFieldMvpolyRingHomDef_12 aux_sym_7260)
    (merge : AuxNs3439.numberFieldPlaceFinrankDef_58 aux_sym_1905)
    {γ ι ζ φ μ κ : Type} [Fintype γ] [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ] [DecidableEq μ]
        [Fintype κ]
    [Nonempty μ] (𝒜 : AuxNs5089 γ ι ζ φ μ κ) (n k len h_step_857 g₀ aux_sym_8722 aux_sym_10031 B B' H : ℕ) (P : ℝ) (aux_sym_425 : ℕ → μ)
    (den cof : μ → MvPolynomial (Option γ ⊕ aux_sym_311 ι φ) ℤ)
    (num : μ → auxDef_230 ζ φ → MvPolynomial (Option γ ⊕ aux_sym_311 ι φ) ℤ)
    (ρ' : κ → MvPolynomial (Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ℤ) (hn : 0 < n)
    (hchain : ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c, 𝒜.wittSubmoduleAlgHomDef p n k len aux_sym_425 c)
    (hpres : ∀ j, AuxNs5676 (𝒜.AuxNs334 j) (n * k) 0 (den j) (cof j) (num j))
    (h_step_39170 : ∀ (R : Type) [CommRing R] (c' : Option γ → R)
        (x : Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2) → R) (c : γ → R)
      (t : ι → R), (∀ a, c' (some a) = c' none * c a) →
          (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
      ∀ i, aux_sym_636 c' x (ρ' i) = (c' none * x (.inl none)) ^ h_step_857 * aux_sym_636 c t (𝒜.ρ i))
    (h_step_13974 : n + k + card φ + card μ ≤ h_step_857) (h_step_25980 : 𝒜.AuxNs32 h_step_857)
    (h_step_10843 : ∀ j, aux_sym_388 h_step_857 (den j) ∧ aux_sym_388 h_step_857 (cof j) ∧ ∀ l, aux_sym_388 h_step_857 (num j l))
    (h_step_28050 : aux_sym_5294 h_step_857 ≤ aux_sym_8722)
    (hyL : n + len + card (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) + card
        (μ × auxDef_230 ζ φ) + card κ ≤ aux_sym_10031)
    (hyg : aux_sym_10031 ≤ aux_sym_8722) (hden : aux_sym_388 aux_sym_8722 (∏ j, rename (aux_sym_268 j) (den j)))
    (hnum : ∀ l : μ × auxDef_230 ζ φ, aux_sym_388 aux_sym_8722
      (rename (aux_sym_268 l.1) (num l.1 l.2) * ∏ j ∈ Finset.univ.erase l.1, rename (aux_sym_268 j) (den j)))
    (h_step_46986 : ∀ i, aux_sym_388 aux_sym_8722 (ρ' i)) (hB : aux_sym_7260 aux_sym_10031 = B) (hB1 : 1 ≤ B)
    (hg₀ : card ζ + card φ + n * k ≤ g₀) (hH : H ≤ g₀) (hN : 4 * aux_sym_1905 g₀ + 4 ≤ aux_sym_8722)
    (h_step_22207 : k < aux_sym_8722) (h_step_4235 : card γ + 2 ≤ aux_sym_8722) (h_step_14728 : card ι * k + 2 ≤ aux_sym_8722) (hBB' : B ≤ B')
    (hP : 3 * ((aux_sym_8722 : ℝ) + 2) ^ B ≤ P)
    (h_step_13691 : ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (c : γ → F) (t : ι → F), 1 ≤ J →
      (∀ a, ht (c a) ≤ J) → (∀ l, ht (t l) ≤ k * J) → aux_sym_636 c t 𝒜.D ≠ 0 →
      (∀ j f i, ht (aux_sym_636 c t (𝒜.z j f i) / aux_sym_636 c t 𝒜.D) ≤ H * J) ∧
        ∀ j f, ht (aux_sym_636 c t (𝒜.β j f) / aux_sym_636 c t 𝒜.D) ≤ H * J) :
    ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (c : γ → F) (t : ι → F)
        (a : μ → InfinitePlace F → φ)
      (b : μ → FinitePlace F → φ), P * (AuxNs108.aux_decl_136 c + numberFieldFinrankLogDef_10 B' F) ≤ J →
          (∀ l, ht (t l) ≤ k * J) →
      aux_sym_636 c t 𝒜.D ≠ 0 → (∀ j f, aux_sym_636 c t (𝒜.β j f) ≠ 0) → (∀ i, aux_sym_636 c t (𝒜.ρ i) = 0) →
      (∀ j (w : InfinitePlace F) i, w (aux_sym_636 c t (𝒜.z j (a j w) i) / aux_sym_636 c t 𝒜.D) ≤ 1) →
      (∀ j (w : FinitePlace F) i, w (aux_sym_636 c t (𝒜.z j (b j w) i) / aux_sym_636 c t 𝒜.D) ≤ 1) →
      ¬ ∀ i < len, finrank ℚ F * J ≤
        numberFieldPlaceLogDef_2 (fun f => aux_sym_636 c t (𝒜.β (aux_sym_425 i) f) / aux_sym_636 c t 𝒜.D) (a (aux_sym_425 i))
            (b (aux_sym_425 i)) := by
  classical
  subst hB
  obtain ⟨N, h_step_41074, h_step_17317⟩ := merge ζ φ (n * k) g₀ (H : ℝ) hg₀ (by exact_mod_cast hH)
  intro F _ _ J c t a b aux_sym_5952 h_step_36891 hD hβ hρ hinf hfin horder
  have house := aux_sym_5167.V.aux_sym_309.aux_lem_23513
  have h_step_40677 : ∀ x : 𝓞 F, 0 ≤ aux_sym_2211 x := fun x => ((house F).2 x 0).2.2.2.1
  have inj := IsFractionRing.injective (𝓞 F) F
  have aux_sym_8036 : ∀ {u : 𝓞 F}, u ≠ 0 → algebraMap (𝓞 F) F u ≠ 0 :=
    fun hu h => hu (inj (by rw [h, map_zero]))
  have aux_sym_6653 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hs1 : 1 ≤ numberFieldFinrankLogDef_10 B' F := ((aux_sym_7170 F).2 B').1
  have hfE : aux_sym_7889 F ≤ numberFieldFinrankLogDef_10 B' F := by
    rw [← (aux_sym_7170 F).1]; exact ((aux_sym_7170 F).2 1).2.2 _ (hB1.trans hBB')
  have h_step_29764 : 1 ≤ aux_sym_7889 F := by rw [← (aux_sym_7170 F).1]; exact ((aux_sym_7170 F).2 1).1
  have hsB : numberFieldFinrankLogDef_10 (aux_sym_7260 aux_sym_10031) F ≤ numberFieldFinrankLogDef_10 B' F := ((aux_sym_7170 F).2 _).2.2 _ hBB'
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ((aux_sym_8722 : ℝ) + 2) ^ aux_sym_7260 aux_sym_10031 := ⟨_, rfl⟩
  have h_step_32170 : (0 : ℝ) ≤ aux_sym_8722 := Nat.cast_nonneg aux_sym_8722
  have h_step_10104 : (aux_sym_8722 : ℝ) + 2 ≤ Q := by
    rw [hQ]; exact le_self_pow₀ (by linarith) (by omega)
  have h_step_17208 : 0 < Q := by linarith
  have hN' : 4 * (N : ℝ) + 4 ≤ aux_sym_8722 := by
    have : 4 * N + 4 ≤ aux_sym_8722 := by omega
    exact_mod_cast this
  have h_step_1239 : 0 ≤ ∑ x, ht (c x) := Finset.sum_nonneg fun x _ => aux_le_lem_3525 _
  have h_step_15177 : AuxNs108.aux_decl_136 c = 1 + ∑ x, ht (c x) := rfl
  have hPQ : 3 * Q * (AuxNs108.aux_decl_136 c + numberFieldFinrankLogDef_10 B' F) ≤ J :=
    le_trans (mul_le_mul_of_nonneg_right (hQ ▸ hP) (by linarith)) aux_sym_5952
  have hQs : 2 * numberFieldFinrankLogDef_10 B' F ≤ Q * numberFieldFinrankLogDef_10 B' F :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h_step_14648 : 2 * AuxNs108.aux_decl_136 c ≤ Q * AuxNs108.aux_decl_136 c :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hJ1 : 1 ≤ J := by linarith
  have h_step_35628 : 0 < J := by linarith
  have h_step_45943 : aux_sym_7889 F ≤ J := by linarith
  have h_step_40760 : Q * (∑ x, ht (c x) + 2 * aux_sym_7889 F) ≤ J := by
    have h1 : Q * ∑ x, ht (c x) ≤ Q * AuxNs108.aux_decl_136 c :=
      mul_le_mul_of_nonneg_left (by linarith) h_step_17208.le
    have h2 : Q * aux_sym_7889 F ≤ Q * numberFieldFinrankLogDef_10 B' F := mul_le_mul_of_nonneg_left hfE h_step_17208.le
    linarith
  have h_step_19005 : Q * numberFieldFinrankLogDef_10 (aux_sym_7260 aux_sym_10031) F ≤ J := by
    have h1 : Q * numberFieldFinrankLogDef_10 (aux_sym_7260 aux_sym_10031) F ≤ Q * numberFieldFinrankLogDef_10 B' F := mul_le_mul_of_nonneg_left hsB h_step_17208.le
    linarith
  have aux_sym_2075 : ∀ x : ℝ, Q * x ≤ J → x ≤ 1 / Q * J := fun x h => by
    rw [one_div_mul_eq_div, le_div_iff₀' h_step_17208]; exact h
  have h_step_30987 : ∑ x, ht (c x) + 2 * aux_sym_7889 F ≤ 1 / Q * J := aux_sym_2075 _ h_step_40760
  have h_step_15598 : ∀ x, ht (c x) ≤ J := fun x => by
    have h1 : ht (c x) ≤ ∑ x, ht (c x) :=
      Finset.single_le_sum (fun y _ => aux_le_lem_3525 (c y)) (Finset.mem_univ x)
    linarith
  have hcg : ∑ x, ht (c x) + 2 * aux_sym_7889 F ≤ aux_sym_8722 * J := by
    have h1 : 1 / Q * J ≤ J := by
      rw [one_div_mul_eq_div, div_le_iff₀ h_step_17208]
      have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ Q by linarith) h_step_35628.le
      linarith
    have h2 : 1 * J ≤ aux_sym_8722 * J := mul_le_mul_of_nonneg_right (by linarith) h_step_35628.le
    linarith
  have h12 : 12 * (N * aux_sym_7889 F) ≤ J := by
    have h1 : 4 * (N : ℝ) * aux_sym_7889 F ≤ Q * aux_sym_7889 F :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h2 : Q * aux_sym_7889 F ≤ Q * numberFieldFinrankLogDef_10 B' F := mul_le_mul_of_nonneg_left hfE h_step_17208.le
    linarith
  have h_step_18732 : (N : ℝ) * J ≤ aux_sym_8722 * J := mul_le_mul_of_nonneg_right (by linarith) h_step_35628.le
  have h_step_31856 : 1 / (aux_sym_8722 : ℝ) * J ≤ J / 4 := by
    rw [one_div_mul_eq_div, div_le_div_iff₀ (by linarith) (by norm_num)]
    exact mul_le_mul_of_nonneg_left (by linarith) h_step_35628.le
  obtain ⟨aux_sym_9701, aux_sym_3429, h_step_50380, h_step_45883, hyc⟩ := denominator F γ Finset.univ c
  obtain ⟨mt, aux_sym_6810, h_step_4016, h_step_51083, aux_sym_5826⟩ := denominator F ι Finset.univ t
  have h_step_20935 : ∑ l ∈ Finset.univ, ht (t l) + 2 * aux_sym_7889 F ≤ aux_sym_8722 * J := by
    have hSt : ∑ l ∈ Finset.univ, ht (t l) ≤ card ι * (k * J) :=
      calc ∑ l ∈ Finset.univ, ht (t l) ≤ ∑ _l : ι, (k : ℝ) * J := Finset.sum_le_sum fun l _ => h_step_36891 l
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h_step_25712 : (card ι : ℝ) * k + 2 ≤ aux_sym_8722 := by exact_mod_cast h_step_14728
    have h1 := mul_le_mul_of_nonneg_right h_step_25712 h_step_35628.le
    linarith
  obtain ⟨hz, h_step_51269⟩ := h_step_13691 F J c t hJ1 h_step_15598 h_step_36891 hD
  have hm := fun j : μ => h_step_17317 F J (fun f i => aux_sym_636 c t (𝒜.z j f i) / aux_sym_636 c t 𝒜.D)
    (fun f => aux_sym_636 c t (𝒜.β j f) / aux_sym_636 c t 𝒜.D) (a j) (b j) h_step_45943 (hz j)
    (fun f => ⟨div_ne_zero (hβ j f) hD, h_step_51269 j f⟩) (hfin j) (hinf j)
  choose nn ww aux_sym_6666 gg aux_sym_604 aux_sym_10006 h_step_2101 h_step_45478 h_step_4163 h_step_13601 using hm
  have h_step_12390 : ∀ j, 0 ≤ h_step_45478 j ∧ 0 ≤ h_step_4163 j := fun j => by
    obtain ⟨h_step_36821, hyg, -, -, -, -, -, -, -, hS0, -, -⟩ := h_step_13601 j
    obtain ⟨aux_sym_1305, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
    exact ⟨(h_step_40677 _).trans (h_step_36821 aux_sym_1305 true).2.1, (h_step_40677 _).trans (hyg aux_sym_1305).1⟩
  let cs : Option γ → 𝓞 F := fun o => o.elim aux_sym_9701 aux_sym_3429
  let aux_sym_5578 : (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × auxDef_230 ζ φ → 𝓞 F := Sum.elim
    (Sum.elim (fun o => o.elim mt aux_sym_6810)
      (fun q => Sum.elim
        (fun r => if r.2 = 2 then aux_sym_6666 q.1 r.1 else if r.2 =
            3 then gg q.1 r.1 else nn q.1 r.1 (decide (r.2 = 1)))
        (fun r => if r = 0 then aux_sym_604 q.1 else aux_sym_10006 q.1) q.2))
    (fun l => l.2.elim (h_step_2101 l.1) fun r => ww l.1 r.1 r.2.1 r.2.2)
  let τ : (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × auxDef_230 ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (aux_sym_8722 : ℝ))
      (fun q => Sum.elim
        (fun r => if r.2 = 2 then h_step_4163 q.1 / J else if r.2 = 3 then (aux_sym_8722 : ℝ) else h_step_45478 q.1 / J)
        (fun r => if r = 0 then (aux_sym_8722 : ℝ) else aux_sym_2211 (aux_sym_10006 q.1) / J) q.2))
    (fun l => l.2.elim (aux_sym_8722 : ℝ) fun _ => h_step_45478 l.1 / J)
  let xj : μ → aux_sym_311 ι φ → 𝓞 F := fun j =>
    Sum.elim (fun o => aux_sym_5578 (.inl (.inl o))) fun v => aux_sym_5578 (.inl (.inr (j, v)))
  have h_step_2030 : ∀ j P, aux_sym_636 cs (aux_sym_5578 ∘ Sum.inl) (rename (aux_sym_268 j) P) = aux_sym_636 cs (xj j) P :=
    fun j P => eq_of_mvpoly_option_lem_2 cs _ j P
  have aux_sym_9871 : ∀ j, aux_sym_636 cs (xj j) (den j) ≠ 0 ∧
      ∀ o, aux_sym_636 cs (xj j) (den j) * aux_sym_5578 (.inr (j, o)) = aux_sym_636 cs (xj j) (num j o) := by
    intro j
    obtain ⟨h_step_36821, hyg, h_step_20257, h_step_55386, h_step_23455, h_step_19085, aux_sym_7333, h_step_29749, h_step_27654, hS0, aux_sym_8526, hnorm⟩ := h_step_13601 j
    have hxd : ∀ f s, xj j (aux_sym_311.aux_decl_360 f s) = nn j f s := by intro f s; cases s <;> rfl
    have hx2 : ∀ f, xj j (.inr (.inl (f, 2))) = aux_sym_6666 j f := fun f => rfl
    have hx3 : ∀ f, xj j (.inr (.inl (f, 3))) = gg j f := fun f => rfl
    have hP := (hpres j F (fun o => algebraMap (𝓞 F) F (cs o))
        (fun v => algebraMap (𝓞 F) F (xj j v))).2 c t 0
      (fun g => (hyc g (Finset.mem_univ _)).1) (fun l => (aux_sym_5826 l (Finset.mem_univ _)).1)
      (by simp [mvpolyPolyEvalDef_14, AuxNs5089.AuxNs334])
    simp only [AuxNs5089.AuxNs334, mvpolyPolyEvalDef_14, Polynomial.eval₂_C] at hP
    obtain ⟨h_step_13888, -, h_step_16068⟩ := hP
    have h_step_18403 := fun r s => aux_sym_5167.V.aux_sym_309.AuxNs5739.sum_prod_lem_33 (n * k)
      (fun v => algebraMap (𝓞 F) F (xj j v)) (aux_sym_636 c t 𝒜.D) (fun f => aux_sym_636 c t (𝒜.β j f)) hD
          (hβ j) r s
    have hS : ∑ f, algebraMap (𝓞 F) F (xj j (.inr (.inl (f, 2)))) *
        algebraMap (𝓞 F) F (xj j (aux_sym_311.aux_decl_360 f true)) ^ (n * k) /
          (aux_sym_636 c t (𝒜.β j f) / aux_sym_636 c t 𝒜.D) =
        ∑ f, (aux_sym_6666 j f : F) * nn j f true ^ (n * k) / (aux_sym_636 c t (𝒜.β j f) / aux_sym_636 c t 𝒜.D) := by
      simp only [hx2, hxd]
      try rfl
    have aux_sym_6639 : ∑ f, algebraMap (𝓞 F) F (xj j (.inr (.inl (f, 3)))) *
        algebraMap (𝓞 F) F (xj j (aux_sym_311.aux_decl_360 f false)) ^ (n * k) /
          (aux_sym_636 c t (𝒜.β j f) / aux_sym_636 c t 𝒜.D) =
        ∑ f, (gg j f : F) * nn j f false ^ (n * k) / (aux_sym_636 c t (𝒜.β j f) / aux_sym_636 c t 𝒜.D) := by
      simp only [hx3, hxd]
      try rfl
    have aux_sym_8200 : ∏ f, aux_sym_636 c t (𝒜.β j f) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f _ => hβ j f
    have hunit : IsUnit (aux_sym_636 (fun o => algebraMap (𝓞 F) F (cs o))
        (fun v => algebraMap (𝓞 F) F (xj j v)) (den j)) := by
      refine h_step_13888.mpr ⟨?_, ?_, isUnit_iff_ne_zero.mpr hD, fun f =>
          isUnit_iff_ne_zero.mpr (hβ j f),
        ?_, ?_, ?_⟩
      · exact isUnit_iff_ne_zero.mpr (aux_sym_8036 h_step_50380)
      · exact isUnit_iff_ne_zero.mpr (aux_sym_8036 h_step_4016)
      · intro f s
        rw [hxd]
        exact isUnit_iff_ne_zero.mpr (aux_sym_8036 (h_step_36821 f s).1)
      · intro r
        fin_cases r
        · exact isUnit_iff_ne_zero.mpr (aux_sym_8036 h_step_23455)
        · exact isUnit_iff_ne_zero.mpr (aux_sym_8036 aux_sym_7333)
      · rw [h_step_18403, hS]
        exact isUnit_iff_ne_zero.mpr (mul_ne_zero aux_sym_8200 hS0)
    have hden : algebraMap (𝓞 F) F (aux_sym_636 cs (xj j) (den j)) =
        aux_sym_636 (fun o => algebraMap (𝓞 F) F (cs o)) (fun v => algebraMap (𝓞 F) F (xj j v))
            (den j) :=
      aux_sym_5167.V.aux_sym_309.AuxNs5739.alg_hom_of_number_field_mvpoly_lem _ _ _
    have hrel := (h_step_16068 hunit (fun l => algebraMap (𝓞 F) F (aux_sym_5578 (.inr (j, l))))).mpr
        ⟨fun f s i => by
        change aux_sym_636 c t 𝒜.D * algebraMap (𝓞 F) F (ww j f s i) = _
        have hw : algebraMap (𝓞 F) F (ww j f s i) = algebraMap (𝓞 F) F (nn j f s) *
            (aux_sym_636 c t (𝒜.z j f i) / aux_sym_636 c t 𝒜.D) := ((h_step_36821 f s).2.2 i).1
        rw [hxd, hw]
        field_simp, by
        rw [h_step_18403, h_step_18403, hS, aux_sym_6639]
        change algebraMap (𝓞 F) F (aux_sym_10006 j) * _ =
          algebraMap (𝓞 F) F (aux_sym_604 j) * (_ + algebraMap (𝓞 F) F (h_step_2101 j) * _)
        linear_combination (∏ f, aux_sym_636 c t (𝒜.β j f)) * aux_sym_8526⟩
    refine ⟨fun h0 => hunit.ne_zero (by rw [← hden, h0, map_zero]), fun o => inj ?_⟩
    rw [map_mul, hden, aux_sym_5167.V.aux_sym_309.AuxNs5739.alg_hom_of_number_field_mvpoly_lem]
    exact hrel o
  have aux_sym_2202 : NumberFieldMvpolyStruct (∏ j, rename (aux_sym_268 j) (den j))
      (fun l : μ × auxDef_230 ζ φ => rename (aux_sym_268 l.1) (num l.1 l.2) * ∏ j ∈ Finset.univ.erase l.1,
        rename (aux_sym_268 j) (den j)) aux_sym_8722 (aux_sym_7260 aux_sym_10031) (1 / ((aux_sym_8722 : ℝ) + 2) ^ aux_sym_7260 aux_sym_10031) J cs aux_sym_5578 τ aux_sym_9701 := by
    rw [← hQ]
    refine ⟨aux_sym_2075 _ h_step_19005, ?_, ?_, ?_, ?_, ⟨h_step_50380, (le_of_number_field_lem_17 aux_sym_9701).trans (h_step_45883.trans hcg)⟩⟩
    · intro o
      cases o with
      | none => exact h_step_45883.trans h_step_30987
      | some g => exact (hyc g (Finset.mem_univ _)).2.trans h_step_30987
    · rintro ((o | ⟨j, ⟨f, r⟩ | r⟩) | ⟨j, o⟩)
      · cases o with
        | none => exact ⟨h_step_51083.trans h_step_20935, le_rfl⟩
        | some l => exact ⟨(aux_sym_5826 l (Finset.mem_univ _)).2.trans h_step_20935, le_rfl⟩
      · obtain ⟨h_step_36821, hyg, h_step_20257, h_step_55386, -⟩ := h_step_13601 j
        fin_cases r
        · refine ⟨?_, ?_⟩
          · change aux_sym_2211 (nn j f false) ≤ h_step_45478 j / J * J
            rw [div_mul_cancel₀ _ h_step_35628.ne']; exact (h_step_36821 f false).2.1
          · change h_step_45478 j / J ≤ aux_sym_8722
            rw [div_le_iff₀ h_step_35628]; exact h_step_20257.trans h_step_18732
        · refine ⟨?_, ?_⟩
          · change aux_sym_2211 (nn j f true) ≤ h_step_45478 j / J * J
            rw [div_mul_cancel₀ _ h_step_35628.ne']; exact (h_step_36821 f true).2.1
          · change h_step_45478 j / J ≤ aux_sym_8722
            rw [div_le_iff₀ h_step_35628]; exact h_step_20257.trans h_step_18732
        · refine ⟨?_, ?_⟩
          · change aux_sym_2211 (aux_sym_6666 j f) ≤ h_step_4163 j / J * J
            rw [div_mul_cancel₀ _ h_step_35628.ne']; exact (hyg f).1
          · change h_step_4163 j / J ≤ aux_sym_8722
            rw [div_le_iff₀ h_step_35628]; exact h_step_55386.trans h_step_18732
        · refine ⟨?_, le_rfl⟩
          change aux_sym_2211 (gg j f) ≤ aux_sym_8722 * J
          exact (hyg f).2.trans h_step_18732
      · obtain ⟨-, -, -, -, -, h_step_19085, -, h_step_29749, -⟩ := h_step_13601 j
        fin_cases r
        · refine ⟨?_, le_rfl⟩
          change aux_sym_2211 (aux_sym_604 j) ≤ aux_sym_8722 * J
          exact h_step_19085.trans h_step_18732
        · refine ⟨?_, ?_⟩
          · change aux_sym_2211 (aux_sym_10006 j) ≤ aux_sym_2211 (aux_sym_10006 j) / J * J
            rw [div_mul_cancel₀ _ h_step_35628.ne']
          · change aux_sym_2211 (aux_sym_10006 j) / J ≤ aux_sym_8722
            rw [div_le_iff₀ h_step_35628]
            exact (h_step_29749.trans (mul_le_mul_of_nonneg_left h_step_45943 (Nat.cast_nonneg N))).trans h_step_18732
      · obtain ⟨h_step_36821, -, h_step_20257, -, -, -, -, -, h_step_27654, -⟩ := h_step_13601 j
        cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          change aux_sym_2211 (h_step_2101 j) ≤ aux_sym_8722 * J
          exact h_step_27654.trans h_step_18732
        | some q =>
          obtain ⟨f, s, i⟩ := q
          refine ⟨?_, ?_⟩
          · change aux_sym_2211 (ww j f s i) ≤ h_step_45478 j / J * J
            rw [div_mul_cancel₀ _ h_step_35628.ne']; exact ((h_step_36821 f s).2.2 i).2
          · change h_step_45478 j / J ≤ aux_sym_8722
            rw [div_le_iff₀ h_step_35628]; exact h_step_20257.trans h_step_18732
    · rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => by rw [h_step_2030]; exact (aux_sym_9871 j).1
    · rintro ⟨j, o⟩
      change aux_sym_636 cs (aux_sym_5578 ∘ Sum.inl) (∏ j, rename (aux_sym_268 j) (den j)) * aux_sym_5578 (.inr (j, o)) =
        aux_sym_636 cs (aux_sym_5578 ∘ Sum.inl) (rename (aux_sym_268 j) (num j o) * ∏ j' ∈ Finset.univ.erase j,
          rename (aux_sym_268 j') (den j'))
      rw [map_prod, map_mul, map_prod,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      simp only [h_step_2030]
      rw [mul_right_comm, (aux_sym_9871 j).2 o]
  have h_step_10766 : ∀ i, aux_sym_636 cs (aux_sym_5578 ∘ Sum.inl) (ρ' i) = 0 := by
    intro i
    apply inj
    have h := h_step_39170 F (fun g => algebraMap (𝓞 F) F (cs g))
        (fun l => algebraMap (𝓞 F) F ((aux_sym_5578 ∘ Sum.inl) l)) c t
      (fun g => (hyc g (Finset.mem_univ _)).1) (fun l => (aux_sym_5826 l (Finset.mem_univ _)).1) i
    rw [aux_sym_5167.V.aux_sym_309.AuxNs5739.alg_hom_of_number_field_mvpoly_lem, h, hρ i, mul_zero, map_zero]
  have hγ : ∀ i < len, 0 ≤ aux_sym_2211 (aux_sym_10006 (aux_sym_425 i)) / J + h_step_4163 (aux_sym_425 i) / J + ((n * k : ℕ) : ℝ) *
      (h_step_45478 (aux_sym_425 i) / J) ∧
      (aux_sym_2211 (aux_sym_10006 (aux_sym_425 i)) / J + h_step_4163 (aux_sym_425 i) / J + ((n * k : ℕ) : ℝ) * (h_step_45478 (aux_sym_425 i) / J) + 1 / aux_sym_8722) * J ≤
        aux_sym_4393 (aux_sym_5578 (.inl (.inr (aux_sym_425 i, .inr 0)))) := by
    intro i hi
    obtain ⟨-, -, -, -, -, -, -, h_step_29749, -, -, -, hnorm⟩ := h_step_13601 (aux_sym_425 i)
    refine ⟨add_nonneg (add_nonneg (div_nonneg (h_step_40677 _) h_step_35628.le) (div_nonneg (h_step_12390 _).2 h_step_35628.le))
      (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (h_step_12390 _).1 h_step_35628.le)), ?_⟩
    change _ ≤ aux_sym_4393 (aux_sym_604 (aux_sym_425 i))
    have aux_sym_1338 : J ≤ numberFieldPlaceLogDef_2 (fun f => aux_sym_636 c t (𝒜.β (aux_sym_425 i) f) / aux_sym_636 c t 𝒜.D) (a (aux_sym_425 i))
        (b (aux_sym_425 i)) /
        finrank ℚ F := by
      rw [le_div_iff₀ aux_sym_6653]; linarith only [horder i hi]
    have expand : (aux_sym_2211 (aux_sym_10006 (aux_sym_425 i)) / J + h_step_4163 (aux_sym_425 i) / J + ((n * k : ℕ) : ℝ) *
        (h_step_45478 (aux_sym_425 i) / J) + 1 / aux_sym_8722) * J =
        aux_sym_2211 (aux_sym_10006 (aux_sym_425 i)) + h_step_4163 (aux_sym_425 i) + ((n * k : ℕ) : ℝ) * h_step_45478 (aux_sym_425 i) + 1 / aux_sym_8722 * J := by
      rw [add_mul, add_mul, add_mul, div_mul_cancel₀ _ h_step_35628.ne', div_mul_cancel₀ _ h_step_35628.ne',
          mul_assoc,
        div_mul_cancel₀ _ h_step_35628.ne']
    refine expand.trans_le ?_
    have h1 : h_step_4163 (aux_sym_425 i) + ((n * k : ℕ) : ℝ) * h_step_45478 (aux_sym_425 i) + J - N * aux_sym_7889 F ≤
        aux_sym_4393 (aux_sym_604 (aux_sym_425 i)) := by
      linarith only [hnorm, aux_sym_1338]
    linarith only [h1, h_step_29749, h12, h_step_31856, h_step_35628]
  refine formula (Option γ) (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) (μ × auxDef_230 ζ φ) κ _ _ ρ'
    (fun a => .inr (aux_sym_425 a, .inr 0)) n len aux_sym_10031 aux_sym_8722 hn hyL hyg hden hnum h_step_46986 F J
    (fun a => aux_sym_2211 (aux_sym_10006 (aux_sym_425 a)) / J + h_step_4163 (aux_sym_425 a) / J + ((n * k : ℕ) : ℝ) * (h_step_45478 (aux_sym_425 a) / J)) cs aux_sym_5578
        τ aux_sym_9701 aux_sym_2202
    h_step_10766 hγ ?_
  intro p _ s hp hsN
  have hu : s aux_sym_9701 * ↑hsN.unit⁻¹ = 1 := hsN.mul_val_inv
  have h_step_37944 : ∀ g, (s ∘ cs) (some g) = (s ∘ cs) none * (↑hsN.unit⁻¹ * s (aux_sym_3429 g)) := fun g => by
    change s (aux_sym_3429 g) = s aux_sym_9701 * (↑hsN.unit⁻¹ * s (aux_sym_3429 g))
    rw [← mul_assoc, hu, one_mul]
  exact input γ ι ζ φ μ κ 𝒜 n k len h_step_857 aux_sym_425 den cof num ρ' hn hpres h_step_13974 h_step_25980 h_step_10843 h_step_39170 p
      (s ∘ cs) _ h_step_37944
    (hchain p (h_step_22207.trans hp) _) τ (fun j => h_step_45478 j / J) (fun j => h_step_4163 j / J)
    (fun j => ⟨div_nonneg (h_step_12390 j).1 h_step_35628.le, fun f =>
        ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩⟩)
    aux_sym_8722 h_step_28050

end aux_sym_5167.AuxNs1036
