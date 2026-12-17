module
public import Proofs.MvPolynomial.MvpolyMatrixDetDefs2

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167

private theorem aux_le_lem_8631 (x : ℤ) : 0 ≤ aux_sym_17 x := Real.log_nonneg (le_max_left _ _)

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
  have := Fintype.ofFinite ι
  classical
  have h := mem_of_mvpoly_lem_114 (p := p) (dep := fun _ : ι => 2) (K := aux_sym_1256.aux_sym_7932 p)
    (fun _ => by norm_num) (isHomogeneous_X (aux_sym_1256.aux_sym_7932 p) u)
  exact aux_sym_6919.2 fun a ha => by rw [aux_iff_lem_956.1 h a ha]; norm_num

private theorem mvpoly_lem_280 {ι : Type} (K Q : ℕ) (hK : 1 ≤ K) {J : ℝ} (aux_sym_5952 : 0 ≤ J) (u : ι) :
    AuxNs296 K Q J (X u : MvPolynomial ι ℤ) := by
  classical
  refine ⟨(totalDegree_X u).le.trans hK, fun m => ?_⟩
  rw [coeff_X]
  split_ifs <;> simpa [aux_sym_17] using aux_sym_5952

theorem aux_lem_21786 : auxDef_10822 := by
  intro h_step_9538 h_step_32369 h_step_9196 ι _ _ V k hk η hη
  obtain ⟨T, k₁, p₀, aux_sym_5952⟩ := h_step_32369 ι V (k + 1)
  obtain ⟨C₀, p₁, hT⟩ := h_step_9196 ι V (k + 1) T k₁
  set C : ℝ := max C₀ 0 with hC
  set a : ℕ := ⌈(C + 1) / η⌉₊ + 1 with ha
  have ha0 : 0 < a := Nat.succ_pos _
  have h_step_11216 : C + 1 ≤ a * η := by
    have h1 : (C + 1) / η ≤ a := by
      rw [ha]; push_cast; exact (Nat.le_ceil _).trans (by linarith)
    rwa [div_le_iff₀ hη] at h1
  obtain ⟨k', hk'⟩ := hT a ha0
  set D : ℕ := ∑ i, (V.eqn i).totalDegree with hD
  set K : ℕ := k + k' + a + p₀ + p₁ + Fintype.card ι + Fintype.card V.dependent + D + 2 with h_step_23840
  obtain ⟨J₀', Q, hQ⟩ := h_step_9538 ι V.dependent Unit 2 1 K (by omega) (by omega)
    (by simp; omega) (by norm_num) (by omega) (by omega)
  set L : ℝ := ∑ i, ∑ m ∈ (V.eqn i).support, aux_sym_17 ((V.eqn i).coeff m) with hL
  have h_step_14704 : 0 ≤ L := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun m _ => aux_le_lem_8631 _
  refine ⟨max (max (J₀' : ℝ) (Q * L)) 1, ?_⟩
  intro J z τ u γ M hJ₀ hτ hz hzu hγ hM h_step_43959 h_step_19980 hP
  have hJ1 : 1 ≤ J := (le_max_right _ _).trans hJ₀
  have h_step_35628 : 0 < J := by linarith
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  by_contra hlt
  push Not at hlt
  have h_step_26619 : ∀ i, AuxNs296 K Q J (V.eqn i) ∧ eval z (V.eqn i) = 0 := by
    intro i
    refine ⟨⟨?_, fun m => ?_⟩, hz i⟩
    · have : (V.eqn i).totalDegree ≤ D :=
        Finset.single_le_sum (f := fun i => (V.eqn i).totalDegree) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      omega
    · have hm : aux_sym_17 ((V.eqn i).coeff m) ≤ L := by
        by_cases hm : m ∈ (V.eqn i).support
        · calc aux_sym_17 ((V.eqn i).coeff m) ≤ ∑ m ∈ (V.eqn i).support, aux_sym_17 ((V.eqn i).coeff m) :=
                Finset.single_le_sum (f := fun m => aux_sym_17 ((V.eqn i).coeff m))
                  (fun _ _ => aux_le_lem_8631 _) hm
            _ ≤ L := Finset.single_le_sum
                (f := fun i => ∑ m ∈ (V.eqn i).support, aux_sym_17 ((V.eqn i).coeff m))
                (fun _ _ => Finset.sum_nonneg fun _ _ => aux_le_lem_8631 _) (Finset.mem_univ i)
        · rw [notMem_support_iff.1 hm]; simpa [aux_sym_17] using h_step_14704
      calc (Q : ℝ) * aux_sym_17 ((V.eqn i).coeff m) ≤ Q * L :=
            mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
        _ ≤ J := (le_max_right _ _).trans ((le_max_left _ _).trans hJ₀)
  have h_step_51943 : aux_sym_17 (z u) ≤ J / 4 := by
    have := (hτ u).1
    have := (hτ u).2.2
    nlinarith
  have h_step_28292 : a * γ + C + 1 / (K : ℝ) ≤ a * (aux_sym_17 (z u) / J) := by
    have h1 : γ + η < aux_sym_17 (z u) / J := by rw [lt_div_iff₀ h_step_35628]; exact hlt
    have h2 : 1 / (K : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hK1
    have h3 : (a : ℝ) * (γ + η) ≤ a * (aux_sym_17 (z u) / J) :=
      mul_le_mul_of_nonneg_left h1.le (Nat.cast_nonneg _)
    nlinarith
  obtain ⟨p, hp, h_step_41104, h_step_19372, h_step_30039⟩ := hQ J z V.eqn (fun _ _ => X u) (fun _ _ => a) τ
    (fun _ => a * γ + C) M ((le_max_left _ _).trans ((le_max_left _ _).trans hJ₀))
    (fun l => ⟨(hτ l).1, (hτ l).2.2⟩) h_step_26619
    (fun j _ => ⟨fun _ => ⟨mvpoly_lem_280 K Q (by omega) h_step_35628.le u, show a ≤ K by omega, by simpa using hzu,
        by simpa using h_step_51943⟩, fun x y h => (h (Subsingleton.elim x y)).elim,
      by positivity, by simpa using h_step_28292⟩)
    hM (h_step_19980.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show k ≤ K by omega)) h_step_35628.le))
  obtain ⟨P, R, h_step_13890, h_step_52766, h_step_6470, hPz, hPR⟩ := hP p (by omega) h_step_41104
  have hA : P - aux_sym_2528 p _ _ (X u) * R ∈ submoduleDef_45 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) 1 (k + 1 : ℕ) := by
    refine Submodule.sub_mem _ (aux_le_lem_1564 (by push_cast; linarith) h_step_13890) ?_
    exact aux_le_lem_1564 (by push_cast; linarith) (aux_sym_3570 (aux_mem_lem_2213 p u) h_step_52766)
  obtain ⟨B, hB, h_step_54538⟩ := aux_sym_5952 p (by omega) _ hA fun S _ _ x hx => by
    rw [map_sub, hPR S x hx, sub_self]
  have hΔ : ¬ (p : ℤ) ∣ eval z V.Δ := fun h => h_step_41104 (h.trans h_step_43959)
  obtain ⟨P', hP', h_step_30181⟩ := hk' p (by omega) τ (fun l => ⟨(hτ l).2.1, by linarith [(hτ l).2.2]⟩)
    u γ P R B (aux_le_lem_1564 (by push_cast; linarith) h_step_13890)
    (aux_le_lem_1564 (by push_cast; linarith) h_step_52766) h_step_6470 hB h_step_54538 z hz hΔ hPz
  apply h_step_30181
  apply h_step_30039
  have hmono := of_prime_lem_147 p (aux_sym_1256.aux_sym_7932 p) 2 (show k' ≤ K by omega) (V.aux_decl_31 p) τ
    (γ := fun _ => a * γ + C₀) (γ' := fun _ => a * γ + C)
    (fun _ => by linarith [le_max_left C₀ 0])
    (fun _ (_ : Unit) => aux_sym_2528 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) (X u) ^ a) 1 hP'
  simp only [map_X]
  exact hmono

end aux_sym_5167.aux_sym_6953
