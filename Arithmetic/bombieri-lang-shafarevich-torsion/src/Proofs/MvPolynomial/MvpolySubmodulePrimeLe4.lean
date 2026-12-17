module
public import Proofs.MvPolynomial.MvpolyPrimeComputable

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167

private theorem aux_le_lem_1564 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type}
    [CommRing K] {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') : submoduleDef_45 p dep K ω γ ≤ submoduleDef_45 p dep K ω γ' :=
  fun _ hQ => aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hQ a ha).trans h

private theorem of_prime_lem_147 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n : ℕ)
    {k k' : ℕ} (hk : k ≤ k') (r : aux_sym_3628 p κ (AuxStruct4 K fun _ : ι => n)) (τ : ι → ℝ) {γ γ' : ℕ → ℝ}
    (hγ : ∀ j, γ j ≤ γ' j) (U : ℕ → φ → AuxStruct4 K fun _ : ι => n) :
    ∀ j, null p K n k r τ γ U j ≤ null p K n k' r τ γ' U j
  | 0 => le_rfl
  | j + 1 => by
    have hk' : submoduleDef_45 p (fun _ : ι => n) K 1 k ≤ submoduleDef_45 p (fun _ : ι => n) K 1 k' :=
      aux_le_lem_1564 (by exact_mod_cast hk)
    have h0 : aux_sym_8787 p K n k r ≤ aux_sym_8787 p K n k' r := by
      unfold aux_sym_8787
      exact Submodule.map_mono (inf_le_inf_left _ (aux_le_lem_1564 (by exact_mod_cast hk)))
    have ih := of_prime_lem_147 p K n hk r τ hγ U j
    simp only [null]
    exact sup_le_sup ih (inf_le_inf (inf_le_inf hk' (aux_le_lem_1564 (hγ j)))
      (iInf_mono fun f => mul_le_mul' (sup_le_sup (sup_le_sup le_rfl h0) ih) hk'))

private theorem aux_mem_lem_2213 (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (u : ι) :
    aux_sym_2528 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) (X u) ∈
      submoduleDef_45 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) 1 1 := by
  classical
  have := Fintype.ofFinite ι
  have h := mem_of_mvpoly_lem_114 (p := p) (dep := fun _ : ι => 2) (K := aux_sym_1256.aux_sym_7932 p)
    (fun _ => by norm_num) (isHomogeneous_X (aux_sym_1256.aux_sym_7932 p) u)
  exact aux_sym_6919.2 fun a ha => by rw [aux_iff_lem_956.1 h a ha]; norm_num

private theorem mvpoly_lem_280 {ι : Type} (K Q : ℕ) (hK : 1 ≤ K) {J : ℝ} (aux_sym_5952 : 0 ≤ J) (u : ι) :
    AuxNs296 K Q J (X u : MvPolynomial ι ℤ) := by
  classical
  refine ⟨(totalDegree_X u).le.trans hK, fun m => ?_⟩
  rw [coeff_X]
  split_ifs <;> simpa [aux_sym_17] using aux_sym_5952

private theorem aux_le_lem_1096 {x : ℤ} {N : ℕ} (h : |x| ≤ N) : aux_sym_17 x ≤ N := by
  have h1 : |(x : ℝ)| ≤ N := by rw [← Int.cast_abs]; exact_mod_cast h
  unfold aux_sym_17
  calc Real.log (max 1 |(x : ℝ)|) ≤ max 1 |(x : ℝ)| - 1 :=
        Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos (le_max_left _ _))
    _ ≤ N := by
      rcases le_total 1 |(x : ℝ)| with h2 | h2
      · rw [max_eq_right h2]; linarith
      · rw [max_eq_left h2]; simp

private theorem aux_lem_29778 {ι : Type} [Fintype ι] [DecidableEq ι] {V : AuxNs426 ι}
    {N N' : ℕ} (h : V.AuxNs597 N) (hN : N ≤ N') : V.AuxNs597 N' :=
  ⟨h.1.trans hN, fun i => ⟨(h.2.1 i).1.trans hN,
      fun a => ((h.2.1 i).2 a).trans (by exact_mod_cast hN)⟩,
    h.2.2.1.trans hN, fun a => (h.2.2.2 a).trans (by exact_mod_cast hN)⟩

private def auxDef_287 (T k₁ : ℕ → ℕ → ℕ) (N : ℕ) : ℕ := N + 1 + T N (N + 1) + k₁ N (N + 1)

private def auxDef_5322 (C₀ : ℕ → ℕ) (T k₁ : ℕ → ℕ → ℕ) (N n : ℕ) : ℕ :=
  (C₀ (auxDef_287 T k₁ N) + 1) * (n + 1) + 1

private def auxDef_2581 (T k₁ p₀ : ℕ → ℕ → ℕ) (C₀ p₁ : ℕ → ℕ) (k' : ℕ → ℕ → ℕ) (N n : ℕ) : ℕ :=
  N + k' (auxDef_287 T k₁ N) (auxDef_5322 C₀ T k₁ N n) + auxDef_5322 C₀ T k₁ N n + p₀ N (N + 1) +
    p₁ (auxDef_287 T k₁ N) + 2 * N + 2

private def aux_sym_5428 (B : ℕ → ℕ) (T k₁ p₀ : ℕ → ℕ → ℕ) (C₀ p₁ : ℕ → ℕ)
    (k' : ℕ → ℕ → ℕ) (N n : ℕ) : ℕ :=
  B (auxDef_2581 T k₁ p₀ C₀ p₁ k' N n) * (N + 1) + 1

private theorem computable_lem_80 {B : ℕ → ℕ} {T k₁ p₀ k' : ℕ → ℕ → ℕ}
    {C₀ p₁ : ℕ → ℕ} (aux_sym_519 : Computable B) (aux_sym_10075 : Computable₂ T) (h_step_24789 : Computable₂ k₁)
    (h_step_38450 : Computable₂ p₀) (h_step_39249 : Computable C₀) (h_step_1041 : Computable p₁) (h_step_25497 : Computable₂ k') :
    Computable₂ (aux_sym_5428 B T k₁ p₀ C₀ p₁ k') := by
  have hN : Computable fun q : ℕ × ℕ => q.1 := Computable.fst
  have hn : Computable fun q : ℕ × ℕ => q.2 := Computable.snd
  have hN1 : Computable fun q : ℕ × ℕ => q.1 + 1 := aux_sym_10502 hN (aux_sym_435 1)
  have hS : Computable fun q : ℕ × ℕ => auxDef_287 T k₁ q.1 :=
    aux_sym_10502 (aux_sym_10502 hN1 (aux_sym_10075.comp hN hN1)) (h_step_24789.comp hN hN1)
  have ha : Computable fun q : ℕ × ℕ => auxDef_5322 C₀ T k₁ q.1 q.2 :=
    aux_sym_10502 (aux_sym_828 (aux_sym_10502 (h_step_39249.comp hS) (aux_sym_435 1)) (aux_sym_10502 hn (aux_sym_435 1))) (aux_sym_435 1)
  have hK : Computable fun q : ℕ × ℕ => auxDef_2581 T k₁ p₀ C₀ p₁ k' q.1 q.2 :=
    aux_sym_10502 (aux_sym_10502 (aux_sym_10502 (aux_sym_10502 (aux_sym_10502 (aux_sym_10502 hN (h_step_25497.comp hS ha)) ha) (h_step_38450.comp hN hN1))
      (h_step_1041.comp hS)) (aux_sym_828 (aux_sym_435 2) hN)) (aux_sym_435 2)
  exact aux_sym_10502 (aux_sym_828 (aux_sym_519.comp hK) hN1) (aux_sym_435 1)

theorem aux_lem_3525 : computableDef_86 := by
  intro B aux_sym_519 h_step_9538 h_step_32369 h_step_9196
  obtain ⟨T, k₁, p₀, aux_sym_10075, h_step_24789, h_step_38450, aux_sym_5952⟩ := h_step_32369
  obtain ⟨C₀, p₁, k', h_step_39249, h_step_1041, h_step_25497, hT⟩ := h_step_9196
  refine ⟨aux_sym_5428 B T k₁ p₀ C₀ p₁ k',
    computable_lem_80 aux_sym_519 aux_sym_10075 h_step_24789 h_step_38450 h_step_39249 h_step_1041 h_step_25497, ?_⟩
  intro ι _ _ V N k n hprim hV hk h_step_47642 J z τ u γ M hJ₀ hτ hz hzu hγ hM h_step_43959 h_step_19980 hP
  set N' := auxDef_287 T k₁ N with hN'
  set a := auxDef_5322 C₀ T k₁ N n with ha
  set K := auxDef_2581 T k₁ p₀ C₀ p₁ k' N n with hK
  have h_step_38925 : N' = N + 1 + T N (N + 1) + k₁ N (N + 1) := rfl
  have h_step_39045 : a = (C₀ N' + 1) * (n + 1) + 1 := rfl
  have h_step_23840 : K = N + k' N' a + a + p₀ N (N + 1) + p₁ N' + 2 * N + 2 := rfl
  have h_step_16030 : ((aux_sym_5428 B T k₁ p₀ C₀ p₁ k' N n : ℕ) : ℝ) = (B K : ℝ) * (N + 1) + 1 := by
    simp only [aux_sym_5428, hK]; push_cast; ring
  rw [h_step_16030] at hJ₀
  have ha0 : 0 < a := by omega
  have hcard : Fintype.card ι ≤ N := hV.1
  have h_step_35103 : Fintype.card V.dependent ≤ N := by
    rw [Fintype.card_coe]; exact (Finset.card_le_univ _).trans hcard
  set C : ℝ := (C₀ N' : ℝ) with hC
  have h_step_11216 : C + 1 ≤ a * (1 / (n + 1 : ℝ)) := by
    rw [h_step_39045, mul_one_div, le_div_iff₀ (by positivity)]
    push_cast
    nlinarith
  have aux_sym_6804 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ B K := Nat.cast_nonneg _
  have h_step_29197 : (B K : ℝ) ≤ J := by nlinarith
  have h_step_7765 : (B K : ℝ) * N ≤ J := by nlinarith
  have hJ1 : 1 ≤ J := by nlinarith
  have h_step_35628 : 0 < J := by linarith
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have hQ := h_step_9538 ι V.dependent Unit 2 1 K (by omega) (by omega) (by simp; omega) (by norm_num)
    (by omega) (by omega)
  by_contra hlt
  push Not at hlt
  have h_step_26619 : ∀ i, AuxNs296 K (B K) J (V.eqn i) ∧ eval z (V.eqn i) = 0 := by
    intro i
    refine ⟨⟨(hV.2.1 i).1.trans (by omega), fun m => ?_⟩, hz i⟩
    calc (B K : ℝ) * aux_sym_17 ((V.eqn i).coeff m) ≤ B K * N :=
          mul_le_mul_of_nonneg_left (aux_le_lem_1096 ((hV.2.1 i).2 m)) hB0
      _ ≤ J := h_step_7765
  have h_step_51943 : aux_sym_17 (z u) ≤ J / 4 := by
    have := (hτ u).1
    have := (hτ u).2.2
    nlinarith
  have h_step_28292 : a * γ + C + 1 / (K : ℝ) ≤ a * (aux_sym_17 (z u) / J) := by
    have h1 : γ + 1 / (n + 1 : ℝ) < aux_sym_17 (z u) / J := by rw [lt_div_iff₀ h_step_35628]; exact hlt
    have h2 : 1 / (K : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hK1
    have h3 : (a : ℝ) * (γ + 1 / (n + 1 : ℝ)) ≤ a * (aux_sym_17 (z u) / J) :=
      mul_le_mul_of_nonneg_left h1.le (Nat.cast_nonneg _)
    nlinarith
  obtain ⟨p, hp, h_step_41104, h_step_19372, h_step_30039⟩ := hQ J z V.eqn (fun _ _ => X u) (fun _ _ => a) τ
    (fun _ => a * γ + C) M h_step_29197 (fun l => ⟨(hτ l).1, (hτ l).2.2⟩) h_step_26619
    (fun j _ => ⟨fun _ => ⟨mvpoly_lem_280 K (B K) (by omega) h_step_35628.le u, show a ≤ K by omega,
        by simpa using hzu, by simpa using h_step_51943⟩, fun x y h => (h (Subsingleton.elim x y)).elim,
      by positivity, by simpa using h_step_28292⟩)
    hM (h_step_19980.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show k ≤ K by omega)) h_step_35628.le))
  have h_step_16300 : (k : ℝ) ≤ N := by exact_mod_cast h_step_47642
  obtain ⟨P, R, h_step_13890, h_step_52766, h_step_6470, hPz, hPR⟩ := hP p (by omega) h_step_41104
  have hA : P - aux_sym_2528 p _ _ (X u) * R ∈
      submoduleDef_45 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) 1 ((N + 1 : ℕ) : ℝ) := by
    refine Submodule.sub_mem _ (aux_le_lem_1564 (by push_cast; linarith) h_step_13890) ?_
    exact aux_le_lem_1564 (by push_cast; linarith) (aux_sym_3570 (aux_mem_lem_2213 p u) h_step_52766)
  obtain ⟨B', hB', h_step_55090⟩ := aux_sym_5952 ι V N (N + 1) hprim hV p (by omega) _ hA fun S _ _ x hx => by
    rw [map_sub, hPR S x hx, sub_self]
  have hΔ : ¬ (p : ℤ) ∣ eval z V.Δ := fun h => h_step_41104 (h.trans h_step_43959)
  obtain ⟨P', hP', h_step_30181⟩ := hT ι V N' N (T N (N + 1)) (k₁ N (N + 1))
    (aux_lem_29778 hV (by omega)) (by omega) (by omega) (by omega) a ha0 p
    (max_lt (by omega) (by omega)) τ (fun l => ⟨(hτ l).2.1, by linarith [(hτ l).2.2]⟩)
    u γ P R B' (aux_le_lem_1564 (by exact_mod_cast h_step_47642) h_step_13890) (aux_le_lem_1564 (by exact_mod_cast h_step_47642) h_step_52766)
    h_step_6470 hB' h_step_55090 z hz hΔ hPz
  apply h_step_30181
  apply h_step_30039
  have hmono := of_prime_lem_147 p (aux_sym_1256.aux_sym_7932 p) 2 (show k' N' a ≤ K by omega) (V.aux_decl_31 p) τ
    (γ := fun _ => a * γ + (C₀ N' : ℝ)) (γ' := fun _ => a * γ + C) (fun _ => le_rfl)
    (fun _ (_ : Unit) => aux_sym_2528 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) (X u) ^ a) 1 hP'
  simp only [map_X]
  exact hmono

end aux_sym_5167.aux_sym_6953
