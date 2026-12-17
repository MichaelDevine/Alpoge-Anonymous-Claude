module
public import Proofs.Measure.MeasurableMeasureIntegralLe34
public import Proofs.Measure.MeasurableMeasureIntegralLe40

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.MeasureIntegralNs28

open aux_sym_9833 aux_sym_9833.Cone aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033 aux_sym_10207.AuxNs124

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}

private theorem aux_lem_2049 {Γ ι : Type} {T : aux_sym_1797 → Γ} (f : ι → W.M.F) (hf : ∀ j, aux_sym_34 T (f j)) :
    ∀ l : List ι, aux_sym_34 T ((l.map f).foldr (· ⊞₂ ·) 0)
  | [] => (aux_lem_5172 T).1.zero
  | a :: l => (aux_lem_5172 T).1.box _ (hf a) _ (aux_lem_2049 f hf l)

private theorem list_le_lem_20 {Γ ι : Type} {T : aux_sym_1797 → Γ} (hT : Loc T) (η : aux_sym_3096 p W.M)
    (h_step_13645 : ∀ u : W.M.F, AuxNs3134 u → 0 ≤ aux_sym_6129 (AuxNs4528.aux_sym_2745 _ u) η) (s : OnePoint (aux_sym_7932 p)) (f : ι → W.M.F)
    (hf : ∀ j, aux_sym_34 T (f j)) (j₀ : ι) :
    ∀ l : List ι, j₀ ∈ l → AuxNs4528.aux_sym_281 s (f j₀) η ≤ AuxNs4528.aux_sym_281 s ((l.map f).foldr (· ⊞₂ ·) 0) η
  | [], h => absurd h List.not_mem_nil
  | a :: l, h => by
    simp only [List.map_cons, List.foldr_cons]
    by_cases ha : a = j₀
    · subst ha
      have hb := AuxNs4528.aux_le_lem_10053 η s (f a) ((l.map f).foldr (· ⊞₂ ·) 0)
      have h0 := h_step_13645 _ (aux_sym_34.aux_lem_32935 (aux_lem_2049 f hf l) hT)
      linarith
    · have hl : j₀ ∈ l := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm ha
        · exact h
      have ih := list_le_lem_20 hT η h_step_13645 s f hf j₀ l hl
      rw [aux_sym_10020.aux_sym_7494]
      have hb := AuxNs4528.aux_le_lem_10053 η s ((l.map f).foldr (· ⊞₂ ·) 0) (f a)
      have h0 := h_step_13645 _ (aux_sym_34.aux_lem_32935 (hf a) hT)
      linarith

private theorem finset_le_lem {Γ ι : Type} [Fintype ι] {T : aux_sym_1797 → Γ} (hT : Loc T) (η : aux_sym_3096 p W.M)
    (h_step_13645 : ∀ u : W.M.F, AuxNs3134 u → 0 ≤ aux_sym_6129 (AuxNs4528.aux_sym_2745 _ u) η) (s : OnePoint (aux_sym_7932 p)) (f : ι → W.M.F)
    (hf : ∀ j, aux_sym_34 T (f j)) (j₀ : ι) {e : W.M.F} (he : AuxNs3134 e) :
    AuxNs4528.aux_sym_281 s (f j₀) η ≤ AuxNs4528.aux_sym_281 s (aux_sym_4518 Finset.univ f ⊞₂ e) η := by
  have h1 : AuxNs4528.aux_sym_281 s (f j₀) η ≤ AuxNs4528.aux_sym_281 s (aux_sym_4518 Finset.univ f) η :=
    list_le_lem_20 hT η h_step_13645 s f hf j₀ _ (Finset.mem_toList.2 (Finset.mem_univ _))
  have h2 := AuxNs4528.aux_le_lem_10053 η s (aux_sym_4518 Finset.univ f) e
  have h3 := h_step_13645 e he
  linarith

private theorem sum_le_of_zmod_finset_lem_8 (N : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → W.M.F) (u : W.M.F)
    (s : OnePoint (ZMod p)) : ∑ w ∈ N, aux_sym_6129 (z w) u ≤ aux_sym_6129 (aux_sym_312 p N z s) u := by
  have h1 := sum_le_of_zmod_lem_3 N z u
  have h2 := AuxNs4528.aux_le_lem_412 (AuxNs4528.aux_sym_2745 _ u) (aux_sym_8794 N z) (aux_sym_138 (K := aux_sym_7932 p) p s)
  rw [AuxNs4528.aux_eq_lem_12057, eq_of_zmod_lem_134] at h2
  rw [aux_sym_10020.aux_sym_876 (aux_sym_312 p N z s) u]
  linarith

private theorem aux_lem_26341 {ι : Type} [Fintype ι] [DecidableEq ι] {G : aux_sym_1797 → ι → ZMod (p ^ n)} (h : AuxNs2909 G)
    (i : ι) : AuxNs2909 fun ω => G ω i :=
  h.comp (aux_lem_30302 (Pi.evalAddMonoidHom (fun _ : ι => ZMod (p ^ n)) i) fun x => ⟨fun _ => x, rfl⟩)

private theorem of_zmod_lem_159 {ι : Type} [Fintype ι] [DecidableEq ι] {G G' : aux_sym_1797 → ι → ZMod (p ^ n)}
    (h : AuxNs2909 (aux_sym_352 G G')) (i : ι) : AuxNs2909 (aux_sym_352 (fun ω => G ω i) fun ω => G' ω i) :=
  h.comp (aux_lem_30302 ((Pi.evalAddMonoidHom (fun _ : ι => ZMod (p ^ n)) i).prodMap
    (Pi.evalAddMonoidHom (fun _ : ι => ZMod (p ^ n)) i)) fun x => ⟨(fun _ => x.1, fun _ => x.2), rfl⟩)

private theorem aux_lem_5839 {Γ Δ Θ : Type} {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} {T : aux_sym_1797 → Θ} (h : auxDef_10189 Z Z')
    (h' : auxDef_10189 Z' T) : auxDef_10189 Z T :=
  fun ω ω' e => h ω ω' (h' ω ω' e)

private theorem of_zmod_nnreal_lem_71 {Γ : Type} {T : aux_sym_1797 → Γ} {a c : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hc : AuxNs5949 n c)
    {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (hT : auxDef_10189 (aux_sym_352 E₁ E₂) T) (v : OnePoint (ZMod p)) :
    aux_sym_34 T (zmodNnrealDef_14 S n a c E₁ E₂ v) := by
  obtain ⟨hu, hf, -⟩ := aux_lem_14401 (p := p) hE v
  have h1 : aux_sym_34 T (zmodPrimeNnrealDef_6 S n a (aux_sym_4010 E₁ E₂ v)) :=
    (aux_sym_9833.AuxNs2231.of_zmod_nnreal_lem_41 S ha (aux_sym_1069.aux_sym_9113 hu)).mono
      (aux_lem_5839 (aux_lem_5839 (aux_sym_1069.aux_sym_10186 _ _) hf) hT)
  have h2 : aux_sym_34 T (zmodPrimeNnrealDef_6 S n c (aux_sym_8286 E₁ E₂ v)) :=
    (aux_sym_9833.AuxNs2231.of_zmod_nnreal_lem_41 S hc (aux_sym_1069.aux_sym_10511 hu)).mono
      (aux_lem_5839 (aux_lem_5839 (aux_sym_1069.aux_sym_2975 _ _) hf) hT)
  exact (aux_lem_5172 T).1.box _ h1 _ h2

open Classical in
private theorem zmod_card_le_of_nnreal_lem_2 (hW : auxDef_5356) {a c : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hc : AuxNs5949 n c)
    (hac : ∀ m, ∀ μ ∈ aux_decl_165 p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (aux_sym_4153 : ∀ m μ, a m μ ≤ 1)
    {lo hi : ℝ≥0} (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : (hi : ℝ) ≤ 19 / 10 * lo)
    (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi) {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
    (N : Finset (OnePoint (ZMod p))) {σ : ℝ≥0} (hσ : σ ≤ lo)
    (hp : 16 * (n : ℝ) ^ 2 * (N.card + 2) * hi ≤ p) (z : OnePoint (ZMod p) → W.M.F)
    (hz : ∀ v ∈ N, ∀ η' : aux_sym_3096 p W.M, (∀ u : W.M.F, AuxNs3134 u → 0 ≤ aux_sym_6129 (AuxNs4528.aux_sym_2745 _ u) η') →
      AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p v) (zmodNnrealDef_14 S n (σ • a) (σ • c) E₁ E₂ v) η' ≤
        AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p v) (z v) η')
    (v₀ : ZMod p) (hv₀ : (v₀ : OnePoint (ZMod p)) ∉ N)
    (hz₀ : ∀ η' : aux_sym_3096 p W.M, (∀ u : W.M.F, AuxNs3134 u → 0 ≤ aux_sym_6129 (AuxNs4528.aux_sym_2745 _ u) η') →
      AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p (v₀ : OnePoint (ZMod p)))
          (zmodNnrealDef_14 S n (auxDef_5939 n fun _ => lo) 0 E₁ E₂ (v₀ : OnePoint (ZMod p))) η' ≤
        AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p (v₀ : OnePoint (ZMod p))) (z v₀) η')
    (s : OnePoint (ZMod p))
    (h_step_7629 : 8 * √(n : ℝ) * aux_sym_2804 (aux_sym_312 p (insert (v₀ : OnePoint (ZMod p)) N) z s) ≤ p) :
    N.card * σ * primeNnrealDef_5 p n a c - integralPrimeNnrealDef_4 p n a c + lo * aux_sym_127 p n a - 2 ≤
      aux_sym_6129 (aux_sym_312 p (insert (v₀ : OnePoint (ZMod p)) N) z s) (zmodNnrealDef_14 S n a c E₁ E₂ s) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hl : zmodNnrealDef_14 S 0 a c E₁ E₂ s = 0 := by
      unfold zmodNnrealDef_14 aux_sym_5829
      rw [aux_sym_9833.Cone.AuxNs1555.eq_zero_of_zmod_nnreal_lem_10, aux_sym_9833.Cone.AuxNs1555.eq_zero_of_zmod_nnreal_lem_10, aux_sym_4274]
    rw [hl]
    simp [primeNnrealDef_5, integralPrimeNnrealDef_4, aux_decl_156, aux_sym_9833.Cone.aux_sym_127]
  · have hcard : (insert (v₀ : OnePoint (ZMod p)) N).card = N.card + 1 := Finset.card_insert_of_notMem hv₀
    have hp' : 16 * (n : ℝ) ^ 2 * ((insert (v₀ : OnePoint (ZMod p)) N).card + 1) * hi ≤ p := by
      rw [hcard]
      push_cast
      linarith
    obtain ⟨aux_sym_10603, h_step_9721⟩ : ∃ aux_sym_10603 : OnePoint (ZMod p) → Fin 3,
        ∀ v, aux_sym_10603 v = if v = (v₀ : OnePoint (ZMod p)) then 1 else 0 := ⟨_, fun _ => rfl⟩
    have hz' : ∀ v ∈ insert (v₀ : OnePoint (ZMod p)) N, ∀ η' : aux_sym_3096 p W.M,
        (∀ u : W.M.F, AuxNs3134 u → 0 ≤ aux_sym_6129 (AuxNs4528.aux_sym_2745 _ u) η') →
        AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p v) (zmodNnrealDef_14 S n (aux_sym_10207.AuxNs124.MeasurableMeasureNs68.nnrealDef_91 n σ lo hi a (aux_sym_10603 v))
          (aux_sym_10207.AuxNs124.MeasurableMeasureNs68.nnrealDef_228 σ c (aux_sym_10603 v)) E₁ E₂ v) η' ≤ AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p v) (z v) η' := by
      intro v aux_sym_6589
      rcases Finset.mem_insert.1 aux_sym_6589 with rfl | h_step_54789
      · rw [h_step_9721, if_pos rfl]
        exact hz₀
      · have aux_sym_8036 : v ≠ (v₀ : OnePoint (ZMod p)) := fun h => hv₀ (h ▸ h_step_54789)
        rw [h_step_9721, if_neg aux_sym_8036]
        exact hz v h_step_54789
    have h := aux_sym_10207.AuxNs3042.integral_finset_le_of_zmod_lem_2 S hW ha hc hac aux_sym_4153 hσ hlo hlh hhi hsupp hE hn
      (insert (v₀ : OnePoint (ZMod p)) N) aux_sym_10603 hp' z hz' s h_step_7629
    rw [Finset.sum_insert hv₀] at h
    have hs : ∑ v ∈ N, aux_sym_10207.AuxNs124.MeasurableMeasureNs68.integralPrimeNnrealDef_2 p n σ lo hi a c (aux_sym_10603 v) =
        ∑ _v ∈ N, aux_sym_10207.AuxNs124.MeasurableMeasureNs68.integralPrimeNnrealDef_2 p n σ lo hi a c 0 :=
      Finset.sum_congr rfl fun v h_step_54789 => by
        rw [h_step_9721, if_neg (fun h : v = (v₀ : OnePoint (ZMod p)) => hv₀ (h ▸ h_step_54789))]
    have h0 : aux_sym_10207.AuxNs124.MeasurableMeasureNs68.integralPrimeNnrealDef_2 p n σ lo hi a c 0 = σ * primeNnrealDef_5 p n a c := rfl
    have h1 : aux_sym_10207.AuxNs124.MeasurableMeasureNs68.integralPrimeNnrealDef_2 p n σ lo hi a c (aux_sym_10603 (v₀ : OnePoint (ZMod p))) =
        lo * aux_sym_127 p n a := by
      rw [h_step_9721, if_pos rfl]
      rfl
    have h2 : ∑ m ∈ Finset.range n, ∫ μ in aux_decl_165 p, ((a m μ : ℝ) - c m μ) * μ ∂measureEnnrealDef p = integralPrimeNnrealDef_4 p n a c := rfl
    rw [hs, Finset.sum_const, nsmul_eq_mul, h0, h1, h2] at h
    linarith

open Classical in
theorem zmod_finset_le_of_nnreal_lem_5 (hW : auxDef_5356) {Pl h_step_43816 : Type} [Fintype Pl] [Fintype h_step_43816]
    {a c : Pl → ℕ → ℝ → ℝ≥0} {d : h_step_43816 → ℕ → ℝ → ℝ≥0}
    (ha : ∀ π, AuxNs5949 n (a π)) (hc : ∀ π, AuxNs5949 n (c π)) (hd : ∀ i, AuxNs5949 n (d i))
    (hac : ∀ π m, ∀ μ ∈ aux_decl_165 p, c π m μ ≤ a π m μ ∧ a π (m + 1) μ ≤ c π m μ)
    (aux_sym_4153 : ∀ π m μ, a π m μ ≤ 1) (aux_sym_1538 : ∀ i m μ, d i m μ ≤ 1)
    {lo hi : ℝ≥0} (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : (hi : ℝ) ≤ 19 / 10 * lo)
    (hsupp : ∀ π m μ, a π m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi)
    (h_step_44251 : ∀ i m μ, d i m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi)
    (E₁ E₂ : Pl → aux_sym_1797 → ZMod (p ^ n)) (F : h_step_43816 → aux_sym_1797 → ZMod (p ^ n))
    (hE : AuxNs2909 fun o => ((fun π => E₁ π o), (fun π => E₂ π o), (fun i => F i o)))
    (N : Finset (OnePoint (ZMod p))) (h_step_45899 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    {σ : ℝ≥0} (hσ : σ ≤ lo)
    (hp : 16 * (n : ℝ) ^ 2 * (N.card + 2) * hi ≤ p) (z : OnePoint (ZMod p) → W.M.F)
    (hz : ∀ v ∈ N, ∃ e : W.M.F, AuxNs3134 e ∧
      z v = aux_sym_4518 Finset.univ (Sum.elim (fun π => zmodNnrealDef_14 S n (σ • a π) (σ • c π) (E₁ π) (E₂ π) v)
        (fun i => zmodPrimeNnrealDef_6 S n (σ • d i) (F i))) ⊞₂ e)
    (v₀ : ZMod p) (hv₀ : (v₀ : OnePoint (ZMod p)) ∉ N)
    (hz₀ : ∃ e : W.M.F, AuxNs3134 e ∧
      z v₀ = aux_sym_4518 Finset.univ (fun π => zmodNnrealDef_14 S n (auxDef_5939 n fun _ => lo) 0 (E₁ π) (E₂ π) v₀) ⊞₂ e)
    (s : OnePoint (ZMod p)) (hs : s ∉ insert (v₀ : OnePoint (ZMod p)) N)
    (h_step_7629 : 8 * √(n : ℝ) * aux_sym_2804 (aux_sym_312 p (insert (v₀ : OnePoint (ZMod p)) N) z s) ≤ p) :
    N.card * σ * (∑ π, primeNnrealDef_5 p n (a π) (c π) + ∑ i, aux_decl_156 p n (d i) (d i)) - ∑ π, integralPrimeNnrealDef_4 p n (a π) (c π) +
        lo * ∑ π, aux_sym_127 p n (a π) - 2 * Fintype.card Pl ≤
      aux_sym_6129 (aux_sym_312 p (insert (v₀ : OnePoint (ZMod p)) N) z s)
        (aux_sym_4518 Finset.univ (Sum.elim (fun π => zmodNnrealDef_14 S n (a π) (c π) (E₁ π) (E₂ π) s)
          (fun i => zmodPrimeNnrealDef_6 S n (d i) (F i)))) := by
  classical
  have hT : Loc fun o => ((fun π => E₁ π o), (fun π => E₂ π o), (fun i => F i o)) := hE.1
  obtain ⟨h_step_43301, h_step_39719, h_step_23585⟩ := (aux_sym_3104 (E := fun o π => E₁ π o)
    (E' := aux_sym_352 (fun o π => E₂ π o) fun o i => F i o)).1 hE
  have h_step_6070 : AuxNs2909 fun o π => E₂ π o := aux_sym_1069.aux_sym_9113 h_step_39719
  have h_step_50695 : AuxNs2909 fun o i => F i o := aux_sym_1069.aux_sym_10511 h_step_39719
  have hAB : AuxNs2909 (aux_sym_352 (fun o π => E₁ π o) fun o π => E₂ π o) :=
    aux_sym_3104.2 ⟨h_step_43301, h_step_6070, h_step_23585.mono (aux_sym_1069.aux_lem_22342 _) (aux_sym_1069.aux_sym_10186 _ _)⟩
  have aux_sym_4540 : ∀ π, AuxNs2909 (aux_sym_352 (E₁ π) (E₂ π)) := fun π => of_zmod_lem_159 hAB π
  have aux_sym_9513 : ∀ i, AuxNs2909 (F i) := fun i => aux_lem_26341 h_step_50695 i
  have h_step_39577 : ∀ π, auxDef_10189 (aux_sym_352 (E₁ π) (E₂ π))
      (fun o => ((fun π => E₁ π o), (fun π => E₂ π o), (fun i => F i o))) := by
    intro π ω ω' h
    simp only [Prod.mk.injEq] at h
    show (E₁ π ω, E₂ π ω) = (E₁ π ω', E₂ π ω')
    rw [show E₁ π ω = E₁ π ω' from congrFun h.1 π, show E₂ π ω = E₂ π ω' from congrFun h.2.1 π]
  have h_step_9488 : ∀ i, auxDef_10189 (F i) (fun o => ((fun π => E₁ π o), (fun π => E₂ π o), (fun i => F i o))) := by
    intro i ω ω' h
    simp only [Prod.mk.injEq] at h
    exact congrFun h.2.2 i
  have h_step_18726 : AuxNs5949 n (0 : ℕ → ℝ → ℝ≥0) :=
    ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  have hbl : AuxNs5949 n (auxDef_5939 n fun _ => lo) := AuxNs2527.MeasurableMeasureNs73.of_nnreal_lem_123 n lo
  have aux_sym_5768 : ∀ (v : OnePoint (ZMod p)) j, aux_sym_34 (fun o => ((fun π => E₁ π o), (fun π => E₂ π o), (fun i => F i o)))
      (Sum.elim (fun π => zmodNnrealDef_14 S n (σ • a π) (σ • c π) (E₁ π) (E₂ π) v)
        (fun i => zmodPrimeNnrealDef_6 S n (σ • d i) (F i)) j) := by
    intro v j
    rcases j with π | i
    · exact of_zmod_nnreal_lem_71 S (aux_sym_9833.AuxNs2231.of_nnreal_lem_350 σ (ha π)) (aux_sym_9833.AuxNs2231.of_nnreal_lem_350 σ (hc π)) (aux_sym_4540 π)
        (h_step_39577 π) v
    · exact (aux_sym_9833.AuxNs2231.of_zmod_nnreal_lem_41 S (aux_sym_9833.AuxNs2231.of_nnreal_lem_350 σ (hd i)) (aux_sym_9513 i)).mono (h_step_9488 i)
  have aux_sym_7366 : ∀ π, aux_sym_34 (fun o => ((fun π => E₁ π o), (fun π => E₂ π o), (fun i => F i o)))
      (zmodNnrealDef_14 S n (auxDef_5939 n fun _ => lo) 0 (E₁ π) (E₂ π) (v₀ : OnePoint (ZMod p))) :=
    fun π => of_zmod_nnreal_lem_71 S hbl h_step_18726 (aux_sym_4540 π) (h_step_39577 π) _
  have aux_sym_3472 : ∀ π, (N.card : ℝ) * σ * primeNnrealDef_5 p n (a π) (c π) - integralPrimeNnrealDef_4 p n (a π) (c π) +
      lo * aux_sym_127 p n (a π) - 2 ≤
      aux_sym_6129 (aux_sym_312 p (insert (v₀ : OnePoint (ZMod p)) N) z s) (zmodNnrealDef_14 S n (a π) (c π) (E₁ π) (E₂ π) s) := by
    intro π
    refine zmod_card_le_of_nnreal_lem_2 S hW (ha π) (hc π) (hac π) (aux_sym_4153 π) hlo hlh hhi (hsupp π) (aux_sym_4540 π) N
      hσ hp z ?_ v₀ hv₀ ?_ s h_step_7629
    · intro v aux_sym_6589 η' aux_sym_7039
      obtain ⟨e, he, h_step_35465⟩ := hz v aux_sym_6589
      rw [h_step_35465]
      exact finset_le_lem hT η' aux_sym_7039 _ _ (aux_sym_5768 v) (Sum.inl π) he
    · intro η' aux_sym_7039
      obtain ⟨e, he, h_step_35465⟩ := hz₀
      rw [h_step_35465]
      exact finset_le_lem hT η' aux_sym_7039 _ _ aux_sym_7366 π he
  have idle : ∀ i, (N.card : ℝ) * σ * aux_decl_156 p n (d i) (d i) ≤
      aux_sym_6129 (aux_sym_312 p (insert (v₀ : OnePoint (ZMod p)) N) z s) (zmodPrimeNnrealDef_6 S n (d i) (F i)) := by
    intro i
    have hu : AuxNs3134 (zmodPrimeNnrealDef_6 S n (d i) (F i)) :=
      aux_sym_34.aux_lem_32935 (aux_sym_9833.AuxNs2231.of_zmod_nnreal_lem_41 S (hd i) (aux_sym_9513 i)) (aux_sym_9513 i).1
    have hsum := sum_le_of_zmod_finset_lem_8 (insert (v₀ : OnePoint (ZMod p)) N) z (zmodPrimeNnrealDef_6 S n (d i) (F i)) s
    rw [Finset.sum_insert hv₀] at hsum
    have hpos : ∀ {a' : ℕ → ℝ → ℝ≥0} {E : aux_sym_1797 → ZMod (p ^ n)}, AuxNs5949 n a' → AuxNs2909 E →
        0 ≤ aux_sym_6129 (zmodPrimeNnrealDef_6 S n (d i) (F i)) (zmodPrimeNnrealDef_6 S n a' E) := fun ha' h_step_42058 => by
      rw [aux_sym_10020.aux_sym_876]
      exact aux_lem_3482 S ha' h_step_42058 hu
    have h_step_39849 : ∀ {a' c' : ℕ → ℝ → ℝ≥0}, AuxNs5949 n a' → AuxNs5949 n c' → ∀ v π,
        0 ≤ aux_sym_6129 (zmodPrimeNnrealDef_6 S n (d i) (F i)) (zmodNnrealDef_14 S n a' c' (E₁ π) (E₂ π) v) := by
      intro a' c' ha' hc' v π
      obtain ⟨h_step_40779, -, -⟩ := aux_lem_14401 (p := p) (aux_sym_4540 π) v
      have h1 := aux_sym_10020.aux_lem_27896 (zmodPrimeNnrealDef_6 S n (d i) (F i)) (zmodPrimeNnrealDef_6 S n a' (aux_sym_4010 (E₁ π) (E₂ π) v))
        (zmodPrimeNnrealDef_6 S n c' (aux_sym_8286 (E₁ π) (E₂ π) v))
      have h2 := hpos ha' (aux_sym_1069.aux_sym_9113 h_step_40779)
      have h3 := hpos hc' (aux_sym_1069.aux_sym_10511 h_step_40779)
      exact le_trans (by linarith) h1
    have aux_sym_10268 : ∀ w ∈ N, (σ : ℝ) * aux_decl_156 p n (d i) (d i) ≤ aux_sym_6129 (z w) (zmodPrimeNnrealDef_6 S n (d i) (F i)) := by
      intro w hw
      obtain ⟨e, he, h_step_35465⟩ := hz w hw
      rw [h_step_35465, aux_sym_10020.aux_sym_876]
      have h1 := aux_sym_10020.aux_lem_27896 (zmodPrimeNnrealDef_6 S n (d i) (F i)) (aux_sym_4518 Finset.univ
        (Sum.elim (fun π => zmodNnrealDef_14 S n (σ • a π) (σ • c π) (E₁ π) (E₂ π) w)
          (fun i => zmodPrimeNnrealDef_6 S n (σ • d i) (F i)))) e
      have h2 := aux_sym_4249.aux_sym_1256.sum_lem_175 (zmodPrimeNnrealDef_6 S n (d i) (F i)) Finset.univ
        (Sum.elim (fun π => zmodNnrealDef_14 S n (σ • a π) (σ • c π) (E₁ π) (E₂ π) w)
          (fun i => zmodPrimeNnrealDef_6 S n (σ • d i) (F i)))
      rw [Fintype.sum_sum_type] at h2
      simp only [Sum.elim_inl, Sum.elim_inr] at h2
      have h3 : 0 ≤ aux_sym_6129 (zmodPrimeNnrealDef_6 S n (d i) (F i)) e := aux_lem_3482 S (hd i) (aux_sym_9513 i) he
      have h4 : 0 ≤ ∑ π, aux_sym_6129 (zmodPrimeNnrealDef_6 S n (d i) (F i)) (zmodNnrealDef_14 S n (σ • a π) (σ • c π) (E₁ π) (E₂ π) w) :=
        Finset.sum_nonneg fun π _ =>
          h_step_39849 (aux_sym_9833.AuxNs2231.of_nnreal_lem_350 σ (ha π)) (aux_sym_9833.AuxNs2231.of_nnreal_lem_350 σ (hc π)) w π
      have h5 : aux_sym_6129 (zmodPrimeNnrealDef_6 S n (d i) (F i)) (zmodPrimeNnrealDef_6 S n (σ • d i) (F i)) ≤
          ∑ i', aux_sym_6129 (zmodPrimeNnrealDef_6 S n (d i) (F i)) (zmodPrimeNnrealDef_6 S n (σ • d i') (F i')) :=
        Finset.single_le_sum (f := fun i' => aux_sym_6129 (zmodPrimeNnrealDef_6 S n (d i) (F i)) (zmodPrimeNnrealDef_6 S n (σ • d i') (F i')))
          (fun i' _ => hpos (aux_sym_9833.AuxNs2231.of_nnreal_lem_350 σ (hd i')) (aux_sym_9513 i')) (Finset.mem_univ i)
      have aux_sym_10106 : aux_sym_6129 (zmodPrimeNnrealDef_6 S n (d i) (F i)) (zmodPrimeNnrealDef_6 S n (σ • d i) (F i)) = σ * aux_decl_156 p n (d i) (d i) := by
        rw [aux_lem_17964 S (hd i) σ (aux_sym_9513 i), aux_sym_10020.eq_of_nnreal_lem_359, aux_eq_lem_13245 S (hd i) (hd i) (aux_sym_9513 i)]
      linarith
    have aux_sym_9549 : 0 ≤ aux_sym_6129 (z v₀) (zmodPrimeNnrealDef_6 S n (d i) (F i)) := by
      obtain ⟨e, he, h_step_35465⟩ := hz₀
      rw [h_step_35465, aux_sym_10020.aux_sym_876]
      have h1 := aux_sym_10020.aux_lem_27896 (zmodPrimeNnrealDef_6 S n (d i) (F i)) (aux_sym_4518 Finset.univ
        (fun π => zmodNnrealDef_14 S n (auxDef_5939 n fun _ => lo) 0 (E₁ π) (E₂ π) (v₀ : OnePoint (ZMod p)))) e
      have h2 := aux_sym_4249.aux_sym_1256.sum_lem_175 (zmodPrimeNnrealDef_6 S n (d i) (F i)) Finset.univ
        (fun π => zmodNnrealDef_14 S n (auxDef_5939 n fun _ => lo) 0 (E₁ π) (E₂ π) (v₀ : OnePoint (ZMod p)))
      have h3 : 0 ≤ aux_sym_6129 (zmodPrimeNnrealDef_6 S n (d i) (F i)) e := aux_lem_3482 S (hd i) (aux_sym_9513 i) he
      have h4 : 0 ≤ ∑ π, aux_sym_6129 (zmodPrimeNnrealDef_6 S n (d i) (F i))
          (zmodNnrealDef_14 S n (auxDef_5939 n fun _ => lo) 0 (E₁ π) (E₂ π) (v₀ : OnePoint (ZMod p))) :=
        Finset.sum_nonneg fun π _ => h_step_39849 hbl h_step_18726 _ π
      linarith
    have hN := Finset.sum_le_sum aux_sym_10268
    rw [Finset.sum_const, nsmul_eq_mul] at hN
    linarith
  have h_step_7688 := aux_sym_4249.aux_sym_1256.sum_lem_175 (aux_sym_312 p (insert (v₀ : OnePoint (ZMod p)) N) z s) Finset.univ
    (Sum.elim (fun π => zmodNnrealDef_14 S n (a π) (c π) (E₁ π) (E₂ π) s) (fun i => zmodPrimeNnrealDef_6 S n (d i) (F i)))
  rw [Fintype.sum_sum_type] at h_step_7688
  simp only [Sum.elim_inl, Sum.elim_inr] at h_step_7688
  have hP := Finset.sum_le_sum fun π (_ : π ∈ Finset.univ) => aux_sym_3472 π
  have hI := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => idle i
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hP hI
  linarith

end aux_sym_10207.AuxNs124.MeasureIntegralNs28
