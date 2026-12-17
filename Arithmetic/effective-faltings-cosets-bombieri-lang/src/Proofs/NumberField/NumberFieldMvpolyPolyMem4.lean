module
public import Proofs.Galois.GaloisNumberFieldMvpoly6

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs5246
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_5167.aux_sym_10678.Core

namespace NumberFieldMvpolyNs9

theorem aux_sym_3449 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {ω : ι → ℝ} {γ γ' : ℝ}
    {Q : AuxStruct4 K dep} (hQ : Q ∈ submoduleDef_45 p dep K ω γ) (h : γ ≤ γ') : Q ∈ submoduleDef_45 p dep K ω γ' :=
  fun _ ha => le_trans (hQ ha) h

theorem aux_lem_178 {σ : Type} {κ κ' m : ℕ} {J : ℝ} {t : σ → ℚ} (h : AuxNs297 κ m J t) (hκ : κ ≤ κ') :
    AuxNs297 κ' m J t := by
  obtain ⟨H, hH, ⟨aux_sym_8921, aux_sym_8282⟩, aux_sym_398⟩ := h
  exact ⟨H, hH, ⟨aux_sym_8921.trans hκ, aux_sym_8282⟩, aux_sym_398⟩

theorem mvpoly_lem_274 {γ ι ι' S : Type} [CommRing S] (c : γ → ℤ) (e : ι → ι') (x : ι' → S) :
    (aux_sym_3563 c x).comp (rename (Sum.map id e) : MvPolynomial (γ ⊕ ι) ℤ →ₐ[ℤ] MvPolynomial (γ ⊕ ι') ℤ).toRingHom =
      aux_sym_3563 c (fun i => x (e i)) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [aux_sym_3563]
  · rintro (g | i) <;> simp [aux_sym_3563]

theorem mvpoly_alg_hom_of_poly_lem_4 {γ ι ι' S : Type} [CommRing S] (c : γ → ℤ) (e : ι → ι') (x : ι' → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    aux_sym_7206 c x Θ (a.map (rename (Sum.map id e) : MvPolynomial (γ ⊕ ι) ℤ →ₐ[ℤ] MvPolynomial (γ ⊕ ι') ℤ).toRingHom) =
      aux_sym_7206 c (fun i => x (e i)) Θ a := by
  rw [aux_sym_7206, Polynomial.eval₂_map, mvpoly_lem_274, aux_sym_7206]

theorem mvpoly_alg_hom_eq_of_poly_lem_2 {γ ι ι' S : Type} [CommRing S] (c : γ → ℤ) (e : ι → ι') (x : ι' → S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    (a.map (rename (Sum.map id e) : MvPolynomial (γ ⊕ ι) ℤ →ₐ[ℤ] MvPolynomial (γ ⊕ ι') ℤ).toRingHom).map
      (aux_sym_3563 c x) = a.map (aux_sym_3563 c fun i => x (e i)) := by
  rw [Polynomial.map_map, mvpoly_lem_274]

theorem aux_eq_zero_lem_301 {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) (Θ : S) : aux_sym_7206 c x Θ 0 = 0 := by
  simp [aux_sym_7206]

theorem eq_of_mvpoly_lem_251 {γ ι L : Type} [Field L] [CharZero L] (c : γ → ℤ) (t : ι → ℚ)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : aux_sym_3563 c (fun i => ((t i : ℚ) : L)) P = ((aux_sym_3563 c t P : ℚ) : L) := by
  have h : (Rat.castHom L).comp (aux_sym_3563 c t) = aux_sym_3563 c (fun i => ((t i : ℚ) : L)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [aux_sym_3563]
    · rintro (g | i) <;> simp [aux_sym_3563]
  exact (RingHom.congr_fun h P).symm

theorem aux_eq_lem_6481 {L : Type} [Field L] {u : L} (hu : u ≠ 0) (z : ℤ) :
    u ^ z = u ^ z.toNat / u ^ (-z).toNat := by
  conv_lhs => rw [← Int.toNat_sub_toNat_neg z]
  rw [zpow_sub₀ hu, zpow_natCast, zpow_natCast]

theorem le_of_prime_lem_80 {q : ℕ} [Fact q.Prime] {v z : ℤ} {x : ℚ} (aux_sym_6589 : v ≠ 0)
    (hq : ¬ (q : ℤ) ∣ v) (hz : (z : ℚ) = v * x) : 0 ≤ padicValRat q x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have h_step_18726 : z ≠ 0 := by
    rintro rfl
    simp [aux_sym_6589, hx] at hz
  have hx' : x = z / v := by
    rw [hz]
    field_simp
  rw [hx', padicValRat.div (by exact_mod_cast h_step_18726) (by exact_mod_cast aux_sym_6589), padicValRat.of_int,
    padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hq]
  simp

theorem log_sum_le_of_finset_lem_33 (hM : logFinsetSumDef_21) {v : ℤ} (aux_sym_6589 : v ≠ 0) {Ps : Finset Nat.Primes}
    (hPs : ∀ q : Nat.Primes, q ∈ Ps ↔ ((q : ℕ) : ℤ) ∣ v) : ∑ q ∈ Ps, Real.log (q : ℕ) ≤ aux_sym_17 v := by
  obtain ⟨Ps', -, h_step_32190, hsum, -, -⟩ := hM Unit v (fun _ => ()) (fun _ => 0) aux_sym_6589 (fun _ _ => Nat.zero_le _)
  have hP : Ps' = Ps := Finset.ext fun q => (h_step_32190 q).trans (hPs q).symm
  rw [← hP, ← hsum]
  refine Finset.sum_le_sum fun q hq => ?_
  haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
  have h1 : 1 ≤ padicValInt q v :=
    one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.mpr aux_sym_6589) (Int.natCast_dvd.mp ((h_step_32190 q).mp hq))
  have aux_sym_5417 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  calc Real.log (q : ℕ) = 1 * Real.log (q : ℕ) := (one_mul _).symm
    _ ≤ (padicValInt q v : ℝ) * Real.log (q : ℕ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h1) aux_sym_5417

theorem aux_lem_15594 {γ Φ B : Type} {s A l c W D₀ : ℕ} {𝓜 : AuxNs400 γ s Φ B} {𝒜 : optionDef_135 γ Φ B s A}
    (h : mvpolyPolyAlgHomDef_33 𝓜 l c W D₀ 𝒜) {cp : γ → ℤ} (hH : 𝓜.AuxNs1608 cp) : 𝒜.AuxNs1608 cp := by
  obtain ⟨-, hW, hnone, hsome, aux_sym_398⟩ := h
  intro S _ x Θ hD h_step_30850
  obtain ⟨hD', -⟩ := aux_sym_398 cp S x Θ
  have hdl := (hD'.mp hD).1
  rw [hW, mvpoly_alg_hom_of_poly_lem_4] at h_step_30850
  obtain ⟨aux_sym_2511, hinv, -⟩ := hH S (fun i => x (.inl i)) Θ
    (fun f => ↑hdl.unit⁻¹ * aux_sym_7206 cp (fun i => x (.inl i)) Θ (𝓜.el f)) hdl h_step_30850
    (fun f => by rw [← mul_assoc, hdl.mul_val_inv, one_mul])
  refine ⟨?_, ?_⟩
  · rw [hW, Polynomial.derivative_map, mvpoly_alg_hom_of_poly_lem_4]
    exact aux_sym_2511
  · rintro f (_ | i)
    · rw [(hnone f).1, (hnone f).2, aux_eq_zero_lem_301]
      simp [aux_sym_7206]
    · rw [(hsome f i).1, (hsome f i).2, mvpoly_alg_hom_of_poly_lem_4, mvpoly_alg_hom_of_poly_lem_4]
      exact (hinv _).2

theorem eq_zero_of_number_field_lem_10 {γ Φ B : Type} {s A l c W D₀ : ℕ} {𝓜 : AuxNs400 γ s Φ B} {𝒜 : optionDef_135 γ Φ B s A}
    (h : mvpolyPolyAlgHomDef_33 𝓜 l c W D₀ 𝒜) (cp : γ → ℤ) (t : Fin s → ℚ) (a : AuxNs2085 B s A × Bool → ℚ)
    {L : Type} [Field L] [NumberField L] (ϑ : L) (hdl : aux_sym_3563 cp (fun i => ((t i : ℚ) : L)) 𝓜.dl ≠ 0)
    (ha : ∀ n, a n ≠ 0) (f : AuxNs2085 B s A) :
    (∀ P : L → Prop, ((∀ y, P ((a (f, true) : L) * 𝓜.val cp t ϑ y)) ∧ P (a (f, true) : L) ∧
        P (a (f, false) : L) ∧ ∀ i, P ((a (f, false) : L) ^ (f.aux_decl_961 i + f.aux_decl_401) * 𝓜.val cp t ϑ (𝓜.inv (𝓜.fr f.1 i))) ∧
          P (𝓜.val cp t ϑ (𝓜.fr f.1 i) * (a (f, false) : L) ^ (-f.aux_decl_961 i))) →
      (∀ i, P (𝒜.aux_sym_5721 cp (Sum.elim t a) ϑ f i)) ∧ ∀ i, P (𝒜.aux_sym_529 cp (Sum.elim t a) ϑ f i)) ∧
    𝒜.aux_decl_460 cp (Sum.elim t a) ϑ f =
      𝓜.val cp t ϑ (𝓜.aux_sym_4184 f.1) ^ l / ((a (f, true) : L) ^ D₀ * (a (f, false) : L) ^ f.sumDef_49 l c W) ∧
    𝒜.aux_sym_1878 cp (Sum.elim t a) ϑ f none = 0 ∧
    ∀ i, 𝒜.aux_sym_1878 cp (Sum.elim t a) ϑ f (some i) = aux_sym_3563 cp (fun i => ((t i : ℚ) : L)) 𝓜.dl * 𝓜.val cp t ϑ (𝓜.fr f.1 i) := by
  obtain ⟨-, -, hnone, hsome, aux_sym_398⟩ := h
  obtain ⟨hD, hf⟩ := aux_sym_398 cp L (aux_sym_9507.aux_sym_283 (Sum.elim t a) L) ϑ
  obtain ⟨h1, h2, h3, h4, h5, aux_sym_10106⟩ := hf f
  have hu : ((a (f, false) : ℚ) : L) ≠ 0 := Rat.cast_ne_zero.mpr (ha _)
  have hϖ : ((a (f, true) : ℚ) : L) ≠ 0 := Rat.cast_ne_zero.mpr (ha _)
  have hD0 : aux_sym_3563 cp (aux_sym_9507.aux_sym_283 (Sum.elim t a) L) 𝒜.D ≠ 0 :=
    (hD.mpr ⟨isUnit_iff_ne_zero.mpr hdl, fun n => isUnit_iff_ne_zero.mpr (Rat.cast_ne_zero.mpr (ha n))⟩).ne_zero
  simp only [aux_sym_9507.aux_sym_283, Sum.elim_inl, Sum.elim_inr] at h1 h2 h3 h4 h5 aux_sym_10106 hD0
  have hxi : ∀ i, 𝒜.aux_sym_1878 cp (Sum.elim t a) ϑ f (some i) = aux_sym_7206 cp (fun i => ((t i : ℚ) : L)) ϑ (𝓜.el (𝓜.fr f.1 i)) := by
    intro i
    rw [aux_sym_9507.aux_sym_1878, (hsome f i).2, mvpoly_alg_hom_of_poly_lem_4]
    rfl
  have hy1 : ∀ y, 𝒜.aux_sym_5721 cp (Sum.elim t a) ϑ f (.inl y) = (a (f, true) : L) * 𝓜.val cp t ϑ y := by
    intro y
    simp only [aux_sym_9507.aux_sym_5721, aux_sym_9507.aux_sym_283, AuxNs400.val]
    rw [div_eq_iff hD0]
    field_simp
    linear_combination h1 y
  have hy2 : 𝒜.aux_sym_5721 cp (Sum.elim t a) ϑ f (.inr (.inl ())) = (a (f, true) : L) := by
    simp only [aux_sym_9507.aux_sym_5721, aux_sym_9507.aux_sym_283]
    rw [div_eq_iff hD0, h2]
    ring
  have h_step_40754 : ∀ i, 𝒜.aux_sym_5721 cp (Sum.elim t a) ϑ f (.inr (.inr i)) =
      (a (f, false) : L) ^ (f.aux_decl_961 i + f.aux_decl_401) * 𝓜.val cp t ϑ (𝓜.inv (𝓜.fr f.1 i)) := by
    intro i
    simp only [aux_sym_9507.aux_sym_5721, aux_sym_9507.aux_sym_283, AuxNs400.val]
    rw [aux_eq_lem_6481 hu, div_eq_iff hD0]
    field_simp
    linear_combination h3 i
  have aux_sym_10234 : 𝒜.aux_sym_529 cp (Sum.elim t a) ϑ f none = (a (f, false) : L) := by
    simp only [aux_sym_9507.aux_sym_529, aux_sym_9507.aux_sym_1878, (hnone f).2, aux_eq_zero_lem_301, aux_sym_9507.aux_sym_283]
    rw [div_eq_iff hD0, h5]
    ring
  have hz2 : ∀ i, 𝒜.aux_sym_529 cp (Sum.elim t a) ϑ f (some i) =
      𝓜.val cp t ϑ (𝓜.fr f.1 i) * (a (f, false) : L) ^ (-f.aux_decl_961 i) := by
    intro i
    rw [aux_sym_9507.aux_sym_529, hxi]
    simp only [aux_sym_9507.aux_sym_283, AuxNs400.val]
    rw [aux_eq_lem_6481 hu, neg_neg, div_eq_iff hD0]
    field_simp
    linear_combination aux_sym_10106 i (aux_sym_7206 cp (fun i => ((t i : ℚ) : L)) ϑ (𝓜.el (𝓜.fr f.1 i)))
  refine ⟨fun P hP => ⟨?_, ?_⟩, ?_, ?_, fun i => ?_⟩
  · rintro (y | ⟨⟩ | i)
    · rw [hy1]
      exact hP.1 y
    · rw [hy2]
      exact hP.2.1
    · rw [h_step_40754]
      exact (hP.2.2.2 i).1
  · rintro (_ | i)
    · rw [aux_sym_10234]
      exact hP.2.2.1
    · rw [hz2]
      exact (hP.2.2.2 i).2
  · simp only [aux_sym_9507.aux_decl_460, aux_sym_9507.aux_sym_283, AuxNs400.val]
    rw [div_pow, div_div, eq_div_iff (mul_ne_zero (pow_ne_zero _ hdl) (mul_ne_zero (pow_ne_zero _ hϖ)
      (pow_ne_zero _ hu))), div_mul_eq_mul_div, div_eq_iff hD0]
    linear_combination h4
  · simp only [aux_sym_9507.aux_sym_1878, (hnone f).2, aux_eq_zero_lem_301]
  · rw [hxi, AuxNs400.val]
    field_simp

theorem aux_sym_2026 (J X h_step_13110 : ℝ) (k k' l D₀ c s C₁ W A dg : ℕ) (hk : 0 < k)
    (hl : l = k * ((2 * D₀ + c + s + 3) * C₁ + 3)) (hk' : 1 ≤ k') (h_step_35628 : 0 ≤ J)
    (h_step_34892 : (D₀ : ℝ) + W + A * dg ^ 2 ≤ J) (hE : (A : ℝ) * h_step_13110 ≤ J) (hX : J / k ≤ X) :
    J / k' ≤ l * X - (2 * (D₀ : ℝ) + c + s + 3) * ((C₁ : ℝ) * J) - D₀ - W - A * (h_step_13110 + (dg : ℝ) ^ 2) := by
  have aux_sym_6142 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have h_step_27728 : (k : ℝ) * (J / k) = J := by field_simp
  have h_step_43164 : (l : ℝ) * (J / k) ≤ l * X := mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg _)
  have h_step_17263 : (l : ℝ) * (J / k) = (2 * (D₀ : ℝ) + c + s + 3) * ((C₁ : ℝ) * J) + 3 * J := by
    calc (l : ℝ) * (J / k) = ((2 * (D₀ : ℝ) + c + s + 3) * C₁ + 3) * ((k : ℝ) * (J / k)) := by
          rw [hl]
          push_cast
          ring
      _ = _ := by
          rw [h_step_27728]
          ring
  have h_step_2074 : J / k' ≤ J := div_le_self h_step_35628 (by exact_mod_cast hk')
  have hA : (A : ℝ) * (h_step_13110 + (dg : ℝ) ^ 2) = A * h_step_13110 + A * dg ^ 2 := by ring
  linarith

end NumberFieldMvpolyNs9

open NumberFieldMvpolyNs9 in
theorem aux_lem_22745 : auxDef_1242 := by
  intro h_step_6701 hCF aux_sym_10652 h_step_27643 hM h_step_39131
  intro γ Φ B _ _ _ s 𝓜 k hs hk
  obtain ⟨c, D₀, hc, h_step_5138⟩ := hCF γ Φ B s 𝓜 hs
  obtain ⟨C₁, J₁, h_step_55733⟩ := aux_sym_10652 γ Φ B s 𝓜 k hk
  set l : ℕ := k * ((2 * D₀ + c + s + 3) * C₁ + 3) with hl
  set W : ℕ := 2 ^ l * s * (l + c) + c with hW
  set dg : ℕ := k + 1 + 𝓜.W.natDegree + ∑ f, (𝓜.mp f).natDegree with aux_sym_4448
  obtain ⟨C, h_step_12733⟩ := h_step_39131 dg (2 ^ l + 1) (Nat.succ_pos _)
  set A : ℕ := W + C * (4 * W + 1) with hA
  set k' : ℕ := k + 2 * C₁ + 1 + 2 * 2 ^ l + A + D₀ + 4 * W with hk'
  have h_step_30850 : 0 < W := Nat.lt_of_lt_of_le hc (Nat.le_add_left _ _)
  choose 𝒜 h_step_56063 h𝒜 using fun aux_sym_4494 : AuxNs2085 B s A => h_step_6701 γ Φ B s A l c W D₀ 𝓜 aux_sym_4494
  have h_step_48627 : ∀ aux_sym_4494, (𝒜 aux_sym_4494).W.natDegree ≤ dg := by
    intro aux_sym_4494
    obtain ⟨-, h_step_34266, -, -, -⟩ := h𝒜 aux_sym_4494
    rw [h_step_34266]
    exact Polynomial.natDegree_map_le.trans (by omega)
  have h_step_12467 : ∀ aux_sym_4494 f i, ((𝒜 aux_sym_4494).aux_sym_7331 f i).natDegree ≤ dg := by
    intro aux_sym_4494 f i
    obtain ⟨-, -, hnone, hsome, -⟩ := h𝒜 aux_sym_4494
    rcases i with _ | i
    · rw [(hnone f).1, Polynomial.natDegree_X]
      omega
    · rw [(hsome f i).1]
      refine Polynomial.natDegree_map_le.trans ?_
      have := Finset.single_le_sum (f := fun g => (𝓜.mp g).natDegree) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (𝓜.fr f.1 i))
      omega
  choose h_step_45292 h_step_22161 using fun aux_sym_4494 => h_step_12733 γ (Fin s) (AuxNs2085 B s A × Bool) (Φ ⊕ Unit ⊕ Fin s) (Option (Fin s))
    (AuxNs2085 B s A) (𝒜 aux_sym_4494) (4 * W) k' (by omega) (h_step_48627 aux_sym_4494) (h_step_12467 aux_sym_4494)
  refine ⟨∑ aux_sym_4494, h_step_45292 aux_sym_4494, fun m => ?_⟩
  choose h_step_27614 aux_sym_6353 h_step_23533 using fun aux_sym_4494 => h_step_22161 aux_sym_4494 m
  refine ⟨J₁ + D₀ + W + A * dg ^ 2 + 1 + ∑ aux_sym_4494, h_step_27614 aux_sym_4494, A + 1 + ∑ aux_sym_4494, aux_sym_6353 aux_sym_4494, ?_⟩
  intro J cp t E aux_sym_5952 hQ h_step_752 ht hdl hsep hE h_step_4984 L _ _ _ ϑ w β τ βi hcard h_step_22876 h_step_53728 h_step_4185 hw h_step_9445
  have aux_sym_2101 : ∀ x : ℤ, 0 ≤ aux_sym_17 x := fun x => Real.log_nonneg (le_max_left _ _)
  have h_step_45966 : ∀ aux_sym_4494, h_step_27614 aux_sym_4494 ≤ J₁ + D₀ + W + A * dg ^ 2 + 1 + ∑ aux_sym_4494, h_step_27614 aux_sym_4494 := fun aux_sym_4494 =>
    (Finset.single_le_sum (f := h_step_27614) (fun _ _ => Nat.zero_le _) (Finset.mem_univ aux_sym_4494)).trans (Nat.le_add_left _ _)
  have h_step_12739 : ∀ aux_sym_4494, aux_sym_6353 aux_sym_4494 ≤ A + 1 + ∑ aux_sym_4494, aux_sym_6353 aux_sym_4494 := fun aux_sym_4494 =>
    (Finset.single_le_sum (f := aux_sym_6353) (fun _ _ => Nat.zero_le _) (Finset.mem_univ aux_sym_4494)).trans (Nat.le_add_left _ _)
  have hJ' : (D₀ : ℝ) + W + A * dg ^ 2 + J₁ + 1 ≤ J := by
    refine le_trans ?_ aux_sym_5952
    push_cast
    have : (0 : ℝ) ≤ ∑ aux_sym_4494, (h_step_27614 aux_sym_4494 : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  have hpos : (0 : ℝ) ≤ D₀ + W + A * dg ^ 2 := by positivity
  have h_step_1345 : (0 : ℝ) ≤ J₁ := Nat.cast_nonneg _
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have h_step_35628 : (0 : ℝ) ≤ J := by linarith
  have hJ₁ : (J₁ : ℝ) ≤ J := by linarith
  have h_step_34892 : (D₀ : ℝ) + W + A * dg ^ 2 ≤ J := by linarith
  have h_step_8187 : (1 : ℝ) ≤ ((A + 1 + ∑ aux_sym_4494, aux_sym_6353 aux_sym_4494 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ A + 1 + ∑ aux_sym_4494, aux_sym_6353 aux_sym_4494 by omega)
  have h_step_43385 : (A : ℝ) ≤ ((A + 1 + ∑ aux_sym_4494, aux_sym_6353 aux_sym_4494 : ℕ) : ℝ) := by exact_mod_cast (show A ≤ A + 1 + ∑ aux_sym_4494, aux_sym_6353 aux_sym_4494 by omega)
  have h_step_10857 : ∀ g, aux_sym_17 (cp g) ≤ J := fun g =>
    le_trans (by simpa using mul_le_mul_of_nonneg_right h_step_8187 (aux_sym_2101 (cp g))) (hQ g)
  have h_step_6701 : (A : ℝ) * aux_sym_17 E ≤ J := (mul_le_mul_of_nonneg_right h_step_43385 (aux_sym_2101 E)).trans h_step_4984
  have hkk' : (k : ℝ) ≤ k' := by exact_mod_cast (show k ≤ k' by omega)
  have h_step_45326 : (C₁ : ℝ) ≤ k' := by exact_mod_cast (show C₁ ≤ k' by omega)
  have h_step_22126 : 2 * (C₁ : ℝ) + 1 ≤ k' := by exact_mod_cast (show 2 * C₁ + 1 ≤ k' by omega)
  have h_step_44546 : aux_sym_3563 cp (fun i => ((t i : ℚ) : L)) 𝓜.dl ≠ 0 := by
    rw [eq_of_mvpoly_lem_251]
    exact_mod_cast hdl
  obtain ⟨-, hinv, aux_sym_5102, -, -⟩ := h_step_752 L (fun i => ((t i : ℚ) : L)) ϑ (𝓜.val cp t ϑ)
    (isUnit_iff_ne_zero.mpr h_step_44546) h_step_4185 (fun f => by rw [AuxNs400.val]; field_simp)
  have h_step_3760 : ∀ y, 𝓜.val cp t ϑ y ≠ 0 := fun y => left_ne_zero_of_mul_eq_one (hinv y).1
  obtain ⟨v, aux_sym_10642, h_step_4865, h_step_38622⟩ := h_step_55733 J cp t L ϑ hJ₁ h_step_10857 h_step_752 ht hdl h_step_4185
  obtain ⟨a, Ps, cls, aux_sym_4494, ha, hPs, h_step_22216, hfi, hineq⟩ := h_step_27643 Φ B s A l c W D₀ (C * (4 * W + 1)) dg L
    (𝓜.val cp t ϑ) 𝓜.inv 𝓜.fr 𝓜.aux_sym_4184 w β τ βi v E ((C₁ : ℝ) * J) hs h_step_30850 le_rfl aux_sym_10642 hE h_step_4865
    (fun y => ⟨(hinv y).1, (h_step_38622 y).1, (h_step_38622 y).2 τ⟩) hw
  beta_reduce at h_step_22216 hfi hineq
  obtain ⟨h_step_36781, h_step_34266, hnone, hsome, -⟩ := h𝒜 aux_sym_4494
  have h_step_27226 := fun f => eq_zero_of_number_field_lem_10 (h𝒜 aux_sym_4494) cp t a ϑ h_step_44546 (fun n => (ha n).1) f
  have hif : ∀ f : AuxNs2085 B s A, (if (𝒜 aux_sym_4494).aux_sym_6848 f then (C : ℝ) * (((4 * W : ℕ) : ℝ) + 1) else 0) =
      if f.2.1 = 0 then 0 else ((C * (4 * W + 1) : ℕ) : ℝ) := by
    intro f
    cases hb : (𝒜 aux_sym_4494).aux_sym_6848 f
    · simp [(h_step_36781 f).mp hb]
    · have : f.2.1 ≠ 0 := fun h0 => by simp [(h_step_36781 f).mpr h0] at hb
      simp [this]
  refine aux_lem_178 (h_step_23533 aux_sym_4494 J cp (Sum.elim t a) 1 ?_ ?_ (aux_lem_15594 (h𝒜 aux_sym_4494) h_step_752) ?_ ?_ ?_ one_ne_zero ?_
    L ϑ Ps cls w τ (hcard.trans (by omega)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    (Finset.single_le_sum (f := h_step_45292) (fun _ _ => Nat.zero_le _) (Finset.mem_univ aux_sym_4494))
  · exact (by exact_mod_cast h_step_45966 aux_sym_4494 : (h_step_27614 aux_sym_4494 : ℝ) ≤ _).trans aux_sym_5952
  · exact fun g => (mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_12739 aux_sym_4494) (aux_sym_2101 _)).trans (hQ g)
  · rintro (i | n)
    · exact (ht i).trans (mul_le_mul_of_nonneg_right hkk' h_step_35628)
    · have h2 := (ha n).2
      have h3 := mul_le_mul_of_nonneg_right h_step_22126 h_step_35628
      simp only [Sum.elim_inr]
      linarith
  · obtain ⟨-, -, -, -, aux_sym_398⟩ := h𝒜 aux_sym_4494
    obtain ⟨hD, -⟩ := aux_sym_398 cp ℚ (Sum.elim t a) 0
    exact (hD.mpr ⟨isUnit_iff_ne_zero.mpr hdl, fun n => isUnit_iff_ne_zero.mpr (ha n).1⟩).ne_zero
  · rintro f (_ | i)
    · rw [(hnone f).1, Polynomial.map_X]
      exact Polynomial.separable_X
    · rw [(hsome f i).1, mvpoly_alg_hom_eq_of_poly_lem_2]
      exact hsep _
  · exact (le_of_eq (by simp [aux_sym_17] : aux_sym_17 1 = 0)).trans (mul_nonneg (Nat.cast_nonneg _) h_step_35628)
  · rw [h_step_34266, mvpoly_alg_hom_eq_of_poly_lem_2]
    exact h_step_22876
  · rintro f (_ | i)
    · rw [(hnone f).1, Polynomial.map_X]
      exact Polynomial.Splits.X
    · rw [(hsome f i).1, mvpoly_alg_hom_eq_of_poly_lem_2]
      exact h_step_53728 _
  · rw [h_step_34266, mvpoly_alg_hom_of_poly_lem_4]
    exact h_step_4185
  · intro f
    rw [(h_step_27226 f).2.1]
    exact div_ne_zero (pow_ne_zero _ (h_step_3760 _))
      (mul_ne_zero (pow_ne_zero _ (Rat.cast_ne_zero.mpr (ha _).1)) (pow_ne_zero _ (Rat.cast_ne_zero.mpr (ha _).1)))
  · intro q hq i
    haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
    have hint : IsIntegral ℤ ((((v : ℚ) * t i : ℚ)) : L) := by
      have := (h_step_38622 (𝓜.fr 𝓜.root i)).1
      rw [aux_sym_5102 i] at this
      rw [Rat.cast_mul, Rat.cast_intCast]
      exact this
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp
      ((isIntegral_algHom_iff (x := (v : ℚ) * t i) ((Algebra.ofId ℚ L).restrictScalars ℤ)
        (algebraMap ℚ L).injective).mp (by simpa using hint))
    exact le_of_prime_lem_80 aux_sym_10642 (fun h => hq ((hPs q).mpr h)) (by simpa using hz)
  · exact (log_sum_le_of_finset_lem_33 hM aux_sym_10642 hPs).trans (h_step_4865.trans (mul_le_mul_of_nonneg_right h_step_45326 h_step_35628))
  · intro q hq
    obtain ⟨hβ, aux_sym_6767, h_step_20624⟩ := h_step_22216 q hq
    have hyz := (h_step_27226 (cls q)).1 (fun y => (w q).valuation L y ≤ 1) aux_sym_6767
    refine ⟨(hw q).1, hyz.1, hyz.2, fun hc0 => ?_⟩
    obtain ⟨hδ, h_step_42058⟩ := h_step_20624 ((h_step_36781 (cls q)).mp hc0)
    refine ⟨hδ, ?_⟩
    rintro (_ | j) g hg
    · rw [(h_step_27226 (cls q)).2.2.1, map_zero]
    · rw [(h_step_27226 (cls q)).2.2.2 j, hβ, eq_of_mvpoly_lem_251, map_mul, map_ratCast, (hw q).2 h_step_42058 j g hg]
  · rw [h_step_56063 aux_sym_4494]
    intro i
    have hn := ((h_step_27226 aux_sym_4494).1 (fun y => ‖τ y‖ ≤ 1) hfi).1 i
    beta_reduce at hn
    rw [max_eq_left hn, Real.log_one, mul_zero]
    exact h_step_35628
  · rw [h_step_56063 aux_sym_4494]
    intro i
    have hn := ((h_step_27226 aux_sym_4494).1 (fun y => ‖τ y‖ ≤ 1) hfi).2 i
    beta_reduce at hn
    rw [max_eq_left hn, Real.log_one, mul_zero]
    exact h_step_35628
  · rw [h_step_56063 aux_sym_4494]
    simp only [fun f => (h_step_27226 f).2.1, hif]
    refine le_trans ?_ hineq
    exact aux_sym_2026 J _ (aux_sym_17 E) k k' l D₀ c s C₁ W A dg hk hl (by omega) h_step_35628 h_step_34892 h_step_6701 h_step_9445
  · intro p _ hp _
    obtain ⟨Q₀, R, h_step_17208, h_step_21559, hR⟩ := h_step_5138 l A (𝒜 aux_sym_4494) (h𝒜 aux_sym_4494) cp h_step_752 p (by omega) (by omega)
    refine ⟨Q₀, R, h_step_17208, aux_sym_3449 h_step_21559 (by exact_mod_cast (show 4 * W ≤ k' by omega)), fun f =>
      ⟨aux_sym_3449 (hR f).1 (by exact_mod_cast (show D₀ + 4 * W ≤ k' by omega)), (hR f).2.1, (hR f).2.2⟩⟩

end aux_sym_5167.aux_sym_10678.AuxNs5246
