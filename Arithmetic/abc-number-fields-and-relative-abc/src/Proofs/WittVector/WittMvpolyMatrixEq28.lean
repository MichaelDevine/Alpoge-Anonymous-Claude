import Proofs.WittVector.WittMvpolyMatrix91
import Proofs.WittVector.WittMvpolyMatrix79
import Proofs.WittVector.WittMvpolyPoly86

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536)
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)

private lemma finsupp_sum_lem {p : ℕ} {n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (I : aux_sym_87 fun _ : κ => n) :
    ∑ k, aux_sym_8248 p I k = Finsupp.weight (fun v : aux_sym_384 fun _ : κ => n => p ^ v.1.2) I := by
  simp only [aux_sym_8248, Finsupp.weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [smul_eq_mul, Finset.sum_ite_eq]

private lemma finsupp_eq_of_prime_lem_5 {p m : ℕ} [Fact p.Prime] {ζ : Type} (b : aux_sym_87 fun _ : ζ => m + 1) :
    aux_sym_377 p 1 b * (p : ℝ) ^ m = (Finsupp.weight (fun v : aux_sym_384 fun _ : ζ => m + 1 => p ^ v.1.2) b :
            ℕ) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [aux_sym_3308, Pi.one_apply, one_mul, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  field_simp
  ring

private lemma finsupp_le_lem_2 {p m Γ : ℕ} {κ : Type} (hΓ : 2 * m + 2 ≤ Γ)
    (I : aux_sym_87 fun _ : κ => m + 1) :
    2 * Finsupp.weight (fun v : aux_sym_384 fun _ : κ => m + 1 => p ^ v.1.2) I ≤ index p m Γ I := by
  simp only [index, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have aux_sym_6589 : v.1.2 < m + 1 := v.2
  have : 2 ≤ Γ - 2 * v.1.2 := by omega
  simp only [smul_eq_mul]
  calc 2 * (I v * p ^ v.1.2) = I v * (p ^ v.1.2 * 2) := by ring
    _ ≤ I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)

private lemma finsupp_mem_of_witt_matrix_lem (hS : aux_sym_280.wittPrimeDef_11) {p : ℕ} [Fact p.Prime] {m : ℕ}
    {K S ι κ η : Type}
    [Field K] [CharP K p] [CommRing S] [Algebra K S] [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {w : η → WittVector p S} {C : ℕ} (v : Matrix ι κ (WittVector p S))
    (aux_sym_6589 : ∀ l a, AuxNs1362 p K (m + 1) w (C : ℕ) (v l a)) (I : aux_sym_87 fun _ : κ => m + 1)
    (M : AuxNs536 K (m + 1) (ι × κ)) (hM : ∀ b ∈ M.support, ∀ k, ∑ i, aux_sym_8248 p b (i, k) = aux_sym_8248 p I k) :
    ev K _ (fun q => v q.1 q.2) M ∈ submoduleDef_114 p K (m + 1) w
      (C * ((Finsupp.weight (fun z : aux_sym_384 fun _ : κ => m + 1 => p ^ z.1.2) I : ℕ) /
          (p : ℝ) ^ m)) := by
  have aux_sym_6094 : (0 : ℝ) < (p : ℝ) ^ m := by
    have := (Fact.out : p.Prime).pos; positivity
  have aux_sym_8921 : M ∈ submoduleDef_45 p (fun _ : ι × κ => m + 1) K 1
      ((Finsupp.weight (fun z : aux_sym_384 fun _ : κ => m + 1 => p ^ z.1.2) I : ℕ) / (p : ℝ) ^ m) := by
    rw [submoduleDef_45, mem_restrictSupport_iff]
    intro b hb
    have h1 := finsupp_eq_of_prime_lem_5 (p := p) (m := m) b
    have h2 : Finsupp.weight (fun z : aux_sym_384 fun _ : ι × κ => m + 1 => p ^ z.1.2) b =
        Finsupp.weight (fun z : aux_sym_384 fun _ : κ => m + 1 => p ^ z.1.2) I := by
      rw [← finsupp_sum_lem, ← finsupp_sum_lem, Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => hM b hb k
    change aux_sym_377 p 1 b ≤ _
    rw [le_div_iff₀ aux_sym_6094, h1, h2]
  have hmem : ev K _ (fun q => v q.1 q.2) M ∈ submoduleDef_114 p K (m + 1) (fun q : ι × κ => v q.1 q.2)
      ((Finsupp.weight (fun z : aux_sym_384 fun _ : κ => m + 1 => p ^ z.1.2) I : ℕ) / (p : ℝ) ^ m) :=
    Submodule.mem_map_of_mem aux_sym_8921
  exact (hS p K (m + 1) η S w).2.2.2.2.2.2.2 (ι × κ) _ C _ (fun q => aux_sym_6589 q.1 q.2) hmem

private lemma aux_lem_4412 (hS : aux_sym_280.wittPrimeDef_11) {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    [CharP K p] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {a : ℝ}
    {z : S} (hz : z ∈ submoduleDef_114 p K n w a) (r : ℕ) : z ^ r ∈ submoduleDef_114 p K n w (r * a) := by
  induction r with
  | zero => simpa using (hS p K n η S w).2.1
  | succ r ih =>
    rw [pow_succ]
    have := (hS p K n η S w).2.2.1 _ _ _ _ ih hz
    convert this using 2
    push_cast
    ring

private lemma coeff_mem_of_witt_prime_lem_2 (hS : aux_sym_280.wittPrimeDef_11) {p : ℕ} [Fact p.Prime] {m : ℕ} {K : Type}
    [Field K]
    [CharP K p] {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {c : ℕ}
    {a : WittVector p S} (h : AuxNs1362 p K (m + 1) w (c : ℕ) a) (r : ℕ) :
    a.coeff 0 ^ (r * p ^ m) ∈ submoduleDef_114 p K (m + 1) w ((r * c : ℕ) : ℝ) := by
  have h0 := aux_lem_4412 hS (h 0 (Nat.succ_pos m)) (r * p ^ m)
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  convert h0 using 2
  push_cast
  field_simp
  ring

theorem aux_lem_17758 : auxDef_9833 := by
  intro hS hL hId h_step_54536 p _ m Γ θ D k c ε N δ K S ι κ η _ _ _ _ _ _ Q e x u' t u u₁ y v w h_step_10179 hu₁
  classical
  obtain ⟨hΓ, hk, -, -, hδ, -, -, aux_sym_6589, hu, -, hy⟩ := h_step_10179
  have hδ1 : δ ≤ 1 := by rcases hδ with h | h <;> omega
  have aux_sym_6094 : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h_step_14950 : (0 : ℝ) < (p : ℝ) ^ m := by exact_mod_cast aux_sym_6094
  have hn2 : 2 ≤ (θ + 1) * p ^ m + 1 := by
    have : 1 * p ^ m ≤ (θ + 1) * p ^ m := Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix (Option ι) κ (WittVector p S), ∀ o a, Y o a = y (o, a) :=
    ⟨fun o a => y (o, a), fun _ _ => rfl⟩
  have h_step_27127 : v = wittMatrixOptionDef p x u₁ e δ * Y := by
    ext l a
    rw [Matrix.mul_apply, Fintype.sum_option]
    simp only [wittMatrixOptionDef, Option.elim_none, Option.elim_some, hY, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have key : v l a = x l * y (some l, a) * (u * u₁) + u₁ * (e l : WittVector p S) * x l * y
        (none, a) := by
      have h1 : v l a = u₁ * (u * v l a) := by rw [← mul_assoc, mul_comm u₁ u, hu₁, one_mul]
      rw [h1, aux_sym_6589 l a]
      ring
    rw [key, hu₁, mul_one]
    rcases hδ with ⟨rfl, -⟩ | ⟨rfl, h0⟩
    · push_cast
      ring
    · rw [h0]
      push_cast
      ring
  obtain ⟨aux_sym_9774, h_step_20100, h_step_3569⟩ := hL p m Γ K (Option ι) κ (by omega)
  have h_step_2226 : ∀ J' I, ev K _ (fun q => Y q.1 q.2) (aux_sym_9774 J' I) ≠ 0 → index p m Γ J' ≤
      index p m Γ I := by
    intro J' I h
    have aux_sym_8036 : aux_sym_9774 J' I ≠ 0 := fun h0 => h (by rw [h0, map_zero])
    obtain ⟨b, hb⟩ : (aux_sym_9774 J' I).support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (by rwa [Ne, MvPolynomial.support_eq_empty])
    have := (h_step_20100 J' I b hb).2.2
    omega
  have h_step_34286 : ∀ J J', (ev K _ (aux_sym_2457 p m u₁ e δ ((θ + 1) * p ^ m + 1)) (monomial J 1)).coeff
      J' ≠ 0 →
      index p m Γ J ≤ index p m Γ J' := by
    intro J J' h
    obtain ⟨h1, -⟩ := h_step_54536 p m Γ δ ((θ + 1) * p ^ m + 1) K S ι e u u₁ J J' hΓ hδ1 hn2 hu₁
    exact h1 h
  have hWr : ∀ I : aux_sym_87 fun _ : κ => m + 1, index p m Γ I < (θ + 1) * p ^ m →
      ((Finsupp.weight (fun z : aux_sym_384 fun _ : κ => m + 1 => p ^ z.1.2) I : ℕ) : ℝ) / (p : ℝ) ^ m ≤
          θ + 1 := by
    intro I hI
    have := finsupp_le_lem_2 (p := p) hΓ I
    rw [div_le_iff₀ h_step_14950]
    have hle : Finsupp.weight (fun z : aux_sym_384 fun _ : κ => m + 1 => p ^ z.1.2) I ≤
        (θ + 1) * p ^ m := by omega
    exact_mod_cast hle
  refine ⟨fun J I => if index p m Γ I < (θ + 1) * p ^ m then
    ∑ J' ∈ (aux_sym_6637 p m x (wittMatrixOptionDef p x u₁ e δ) Q).support,
      (ev K _ (aux_sym_2457 p m u₁ e δ ((θ + 1) * p ^ m + 1)) (monomial J 1)).coeff J' *
        ev K _ (fun q => Y q.1 q.2) (aux_sym_9774 J' I) else 0, ?_, ?_, ?_, ?_⟩
  · intro I hI
    rw [h_step_27127, (h_step_3569 S Y I).1 ι x _ Q]
    simp only [if_pos hI, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J' _ => ?_
    by_cases h2 : ev K _ (fun q => Y q.1 q.2) (aux_sym_9774 J' I) = 0
    · simp [h2]
    · have hle := h_step_2226 J' I h2
      rw [hId p m Γ δ ((θ + 1) * p ^ m + 1) K S ι Q e x u₁ J' hΓ (by omega), Finset.sum_mul]
      exact Finset.sum_congr rfl fun J _ => by ring
  · intro J I h
    simp only at h
    split_ifs at h with hI
    · obtain ⟨J', -, aux_sym_8036⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp aux_sym_8036
      exact (h_step_34286 _ _ h1).trans (h_step_2226 _ _ h2)
    · exact absurd rfl h
  · intro J I a ha
    simp only
    split_ifs with hI
    swap
    · rw [mul_zero]; exact Submodule.zero_mem _
    rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun J' _ => ?_
    by_cases h2 : ev K _ (fun q => Y q.1 q.2) (aux_sym_9774 J' I) = 0
    · rw [h2, mul_zero, mul_zero]; exact Submodule.zero_mem _
    have hle := h_step_2226 J' I h2
    obtain ⟨-, hP⟩ := h_step_54536 p m Γ δ ((θ + 1) * p ^ m + 1) K S ι e u u₁ J J' hΓ hδ1 hn2 hu₁
    have hP1 := hP ((θ + 1) * p ^ m) (by omega)
    have aux_sym_2075 : ((((θ + 1) * p ^ m : ℕ) : ℝ) / (p : ℝ) ^ m) = θ + 1 := by
      push_cast
      field_simp
    rw [aux_sym_2075, show δ * ((θ + 1) * p ^ m) = δ * (θ + 1) * p ^ m by ring] at hP1
    have h_step_5868 := (hS p K (m + 1) η S w).2.2.2.2.2.2.2 Unit (fun _ => u) c _ (fun _ => hu.1) hP1
    obtain ⟨u₁', h_step_11465, h_step_39742⟩ := hu.2
    have h_step_42899 : u₁ = u₁' := by
      calc u₁ = u₁ * (u * u₁') := by rw [h_step_11465, mul_one]
        _ = (u * u₁) * u₁' := by ring
        _ = u₁' := by rw [hu₁, one_mul]
    have h_step_38285 : AuxNs1362 p K (m + 1) w (c : ℕ) u₁ := by rw [h_step_42899]; exact h_step_39742
    have hb := coeff_mem_of_witt_prime_lem_2 hS h_step_38285 (δ * (θ + 1))
    have aux_sym_989 : u.coeff 0 * u₁.coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, hu₁, WittVector.one_coeff_zero]
    have hM₁ : (ev K _ (aux_sym_2457 p m u₁ e δ ((θ + 1) * p ^ m + 1)) (monomial J 1)).coeff J' =
        u₁.coeff 0 ^ (δ * (θ + 1) * p ^ m) * (u.coeff 0 ^ (δ * (θ + 1) * p ^ m) *
          (ev K _ (aux_sym_2457 p m u₁ e δ ((θ + 1) * p ^ m + 1)) (monomial J 1)).coeff J') := by
      rw [← mul_assoc, ← mul_pow, mul_comm (u₁.coeff 0), aux_sym_989, one_pow, one_mul]
    have h_step_2566 := (hS p K (m + 1) η S w).2.2.1 _ _ _ _ hb h_step_5868
    rw [← hM₁] at h_step_2566
    have h_step_53988 := finsupp_mem_of_witt_matrix_lem (m := m) (w := w) (C := c) hS Y
      (fun o a => by rw [hY]; exact hy _) I (aux_sym_9774 J' I) fun b hb k => (h_step_20100 J' I b hb).2.1 k
    have hua := coeff_mem_of_witt_prime_lem_2 hS hu.1 a
    have aux_sym_3246 := (hS p K (m + 1) η S w).2.2.1 _ _ _ _ hua
      ((hS p K (m + 1) η S w).2.2.1 _ _ _ _ h_step_2566 h_step_53988)
    refine (hS p K (m + 1) η S w).1 ?_ aux_sym_3246
    have hW := hWr I hI
    have hX : 2 ≤ c + k + 2 := by omega
    have aux_sym_1276 : a * c + δ * (θ + 1) * c + c * (θ + 1) + c * (θ + 1) ≤ (c + k + 2) ^ 5 := by
      have h_step_20721 : δ * (θ + 1) ≤ θ + 1 := by
        calc δ * (θ + 1) ≤ 1 * (θ + 1) := Nat.mul_le_mul_right _ hδ1
          _ = θ + 1 := one_mul _
      have h1 : a * c ≤ (c + k + 2) * (c + k + 2) := Nat.mul_le_mul (by omega) (by omega)
      have h2 : δ * (θ + 1) * c ≤ (c + k + 2) * (c + k + 2) := Nat.mul_le_mul (by omega) (by omega)
      have h3 : c * (θ + 1) ≤ (c + k + 2) * (c + k + 2) := Nat.mul_le_mul (by omega) (by omega)
      have h4 : 4 ≤ (c + k + 2) ^ 3 :=
        calc 4 ≤ 2 ^ 3 := by norm_num
          _ ≤ (c + k + 2) ^ 3 := Nat.pow_le_pow_left hX 3
      calc a * c + δ * (θ + 1) * c + c * (θ + 1) + c * (θ + 1)
          ≤ 4 * ((c + k + 2) * (c + k + 2)) := by omega
        _ ≤ (c + k + 2) ^ 3 * ((c + k + 2) * (c + k + 2)) := Nat.mul_le_mul_right _ h4
        _ = (c + k + 2) ^ 5 := by ring
    have h_step_37944 : (c : ℝ) * (((Finsupp.weight (fun z : aux_sym_384 fun _ : κ => m + 1 => p ^ z.1.2) I :
        ℕ) : ℝ) /
        (p : ℝ) ^ m) ≤ (c : ℝ) * (θ + 1) := mul_le_mul_of_nonneg_left hW (by positivity)
    have h_step_31322 : ((a * c + δ * (θ + 1) * c + c * (θ + 1) + c * (θ + 1) : ℕ) : ℝ) ≤
        (((c + k + 2) ^ 5 : ℕ) : ℝ) := by exact_mod_cast aux_sym_1276
    push_cast at h_step_31322 h_step_37944 ⊢
    linarith
  · intro J I hJI
    simp only
    split_ifs with hI
    swap
    · rw [mul_zero]; exact Submodule.zero_mem _
    rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun J' _ => ?_
    by_cases h2 : ev K _ (fun q => Y q.1 q.2) (aux_sym_9774 J' I) = 0
    · rw [h2, mul_zero, mul_zero]; exact Submodule.zero_mem _
    have hle := h_step_2226 J' I h2
    obtain ⟨-, hP⟩ := h_step_54536 p m Γ δ ((θ + 1) * p ^ m + 1) K S ι e u u₁ J J' hΓ hδ1 hn2 hu₁
    have hP1 := hP (p ^ m) (by omega)
    have aux_sym_2075 : (((p ^ m : ℕ) : ℝ) / (p : ℝ) ^ m) = 1 := by
      push_cast
      exact div_self (ne_of_gt h_step_14950)
    rw [aux_sym_2075] at hP1
    set F := Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y with hF
    have hgen := (hS p K (m + 1) _ S F).2.2.2.1
    have huF : AuxNs1362 p K (m + 1) F ((1 : ℕ) : ℝ) u := by
      simpa [hF] using hgen (Sum.inl (Sum.inl none))
    have h_step_50015 := (hS p K (m + 1) _ S F).2.2.2.2.2.2.2 Unit (fun _ => u) 1 _ (fun _ => huF) hP1
    have h_step_32864 := finsupp_mem_of_witt_matrix_lem (m := m) (w := F) (C := 1) hS Y
      (fun o a => by rw [hY]; simpa [hF] using hgen (Sum.inr (o, a))) I (aux_sym_9774 J' I)
      fun b hb k => (h_step_20100 J' I b hb).2.1 k
    have aux_sym_3246 := (hS p K (m + 1) _ S F).2.2.1 _ _ _ _ h_step_50015 h_step_32864
    rw [← mul_assoc]
    refine (hS p K (m + 1) _ S F).1 ?_ aux_sym_3246
    have hW := hWr I hI
    have aux_sym_1276 : θ + 2 ≤ (k + 2) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (k + 2))
    have h_step_31322 : ((θ + 2 : ℕ) : ℝ) ≤ (((k + 2) ^ 5 : ℕ) : ℝ) := by exact_mod_cast aux_sym_1276
    push_cast at h_step_31322 ⊢
    linarith

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)

namespace AuxNs6299

variable {p : ℕ} [Fact p.Prime] {K S η : Type} [Field K] [CommRing S] [Algebra K S] {n : ℕ}
  {w : η → WittVector p S}

theorem aux_lem_8859 {r r' : ℝ} (h : r ≤ r') : submoduleDef_114 p K n w r ≤ submoduleDef_114 p K n w r' :=
  Submodule.map_mono fun _ hQ => aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hQ a ha).trans h

theorem aux_mem_lem_2056 : (1 : S) ∈ submoduleDef_114 p K n w 0 := by
  have h := aux_mem_lem_1507 (Submodule.zero_mem (submoduleDef_45 p (fun _ : η => n) K 1 0)) 0
  rw [pow_zero, Nat.cast_zero, zero_mul] at h
  exact ⟨1, h, map_one (ev K _ w)⟩

theorem aux_mem_lem_1003 {r r' : ℝ} {y z : S} (hy : y ∈ submoduleDef_114 p K n w r)
    (hz : z ∈ submoduleDef_114 p K n w r') :
    y * z ∈ submoduleDef_114 p K n w (r + r') := by
  obtain ⟨Q, hQ, rfl⟩ := hy
  obtain ⟨R, hR, rfl⟩ := hz
  exact ⟨Q * R, aux_sym_3570 hQ hR, map_mul (ev K _ w) Q R⟩

variable (p K n w)

def mvpolySubmoduleCoeffDef_4 (σ : Type) (r : ℝ) : Submodule K (MvPolynomial σ S) where
  carrier := {g | ∀ I, g.coeff I ∈ submoduleDef_114 p K n w r}
  add_mem' := fun hg hh I => by
    simpa [AddMonoidAlgebra.coeff_add] using Submodule.add_mem _ (hg I) (hh I)
  zero_mem' := fun I => by simp [AddMonoidAlgebra.coeff_zero]
  smul_mem' := fun a g hg I => by rw [coeff_smul]; exact Submodule.smul_mem _ a (hg I)

variable {p K n w} {σ : Type}

theorem aux_le_lem_1007 {r r' : ℝ} (h : r ≤ r') : mvpolySubmoduleCoeffDef_4 p K n w σ r ≤ mvpolySubmoduleCoeffDef_4 p K n w σ r' :=
  fun _ hg I => aux_lem_8859 h (hg I)

theorem mvpoly_mem_lem_34 : (1 : MvPolynomial σ S) ∈ mvpolySubmoduleCoeffDef_4 p K n w σ 0 := fun I => by
  classical
  rw [coeff_one]
  split_ifs
  · exact aux_mem_lem_2056
  · exact Submodule.zero_mem _

omit [Fact p.Prime] in
theorem mvpoly_mem_lem_16 {r : ℝ} {s : S} (hs : s ∈ submoduleDef_114 p K n w r) :
    (C s : MvPolynomial σ S) ∈ mvpolySubmoduleCoeffDef_4 p K n w σ r :=
  fun I => by
    classical
    rw [coeff_C]
    split_ifs
    · exact hs
    · exact Submodule.zero_mem _

theorem mvpoly_mem_lem_17 (v : σ) : (X v : MvPolynomial σ S) ∈ mvpolySubmoduleCoeffDef_4 p K n w σ 0 := fun I => by
  classical
  rw [coeff_X]
  split_ifs
  · exact aux_mem_lem_2056
  · exact Submodule.zero_mem _

theorem mem_of_mvpoly_lem_89 {r r' : ℝ} {g h : MvPolynomial σ S} (hg : g ∈ mvpolySubmoduleCoeffDef_4 p K n w σ r)
    (hh : h ∈ mvpolySubmoduleCoeffDef_4 p K n w σ r') : g * h ∈ mvpolySubmoduleCoeffDef_4 p K n w σ (r + r') := fun I => by
  classical
  rw [coeff_mul]
  exact Submodule.sum_mem _ fun x _ => aux_mem_lem_1003 (hg x.1) (hh x.2)

theorem mem_of_mvpoly_lem_37 {r : ℝ} {g : MvPolynomial σ S} (hg : g ∈ mvpolySubmoduleCoeffDef_4 p K n w σ r) (k : ℕ) :
    g ^ k ∈ mvpolySubmoduleCoeffDef_4 p K n w σ (k * r) := by
  induction k with
  | zero => simpa using mvpoly_mem_lem_34
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mem_of_mvpoly_lem_89 ih hg

theorem sum_prod_mem_of_mvpoly_lem_5 {ι : Type} (s : Finset ι) (g : ι → MvPolynomial σ S) (r : ι → ℝ)
    (hg : ∀ i ∈ s, g i ∈ mvpolySubmoduleCoeffDef_4 p K n w σ (r i)) : ∏ i ∈ s,
        g i ∈ mvpolySubmoduleCoeffDef_4 p K n w σ (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvpoly_mem_lem_34
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mem_of_mvpoly_lem_89 (hg i (Finset.mem_insert_self i s))
      (ih fun i' hi' => hg i' (Finset.mem_insert_of_mem hi'))

theorem aeval_mem_of_mvpoly_lem_17 {τ : Type} (F : MvPolynomial τ ℤ) (f : τ → MvPolynomial σ S)
    (wt : τ → ℕ) {D : ℕ}
    (t : ℝ) (hF : IsWeightedHomogeneous wt F D)
    (hf : ∀ v ∈ F.vars, f v ∈ mvpolySubmoduleCoeffDef_4 p K n w σ (wt v * t)) :
    aeval f F ∈ mvpolySubmoduleCoeffDef_4 p K n w σ (D * t) := by
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [eq_intCast, ← zsmul_eq_mul]
  refine zsmul_mem ?_ _
  have aux_sym_8200 := sum_prod_mem_of_mvpoly_lem_5 a.support (fun i => f i ^ a i) (fun i => a i * (wt i * t))
    fun i hi => mem_of_mvpoly_lem_37 (hf i ((mem_vars_iff_mem_support i).2 ⟨a, ha, hi⟩)) (a i)
  refine aux_le_lem_1007 (le_of_eq ?_) aux_sym_8200
  rw [← hF (mem_support_iff.mp ha), Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [smul_eq_mul, Nat.cast_mul]
  ring

variable (p K n w σ)

def AuxNs896 (N c : ℕ) (t : ℝ) (A : WittVector p (MvPolynomial σ S)) : Prop :=
  ∀ j < N, A.coeff j ∈ mvpolySubmoduleCoeffDef_4 p K n w σ ((c * p ^ j : ℕ) * t)

variable {p K n w σ}

theorem AuxNs896.add {N c : ℕ} {t : ℝ} {A B : WittVector p (MvPolynomial σ S)}
    (hA : AuxNs896 p K n w σ N c t A)
    (hB : AuxNs896 p K n w σ N c t B) : AuxNs896 p K n w σ N c t (A + B) := fun j hj => by
  rw [WittVector.add_coeff]
  refine aeval_mem_of_mvpoly_lem_17 _ _ _ t (aux_sym_5167.aux_sym_10678.AuxNs3439.Loc.witt_lem_51 p c j) ?_
  rintro ⟨b, i⟩ aux_sym_6589
  have hi : i < N := lt_of_lt_of_le (Finset.mem_range.1
      (Finset.mem_product.1 (WittVector.wittAdd_vars p j aux_sym_6589)).2)
    (Nat.succ_le_of_lt hj)
  fin_cases b
  · simpa [aux_sym_5167.aux_sym_10678.AuxNs3439.Loc.aux_sym_2299] using hA i hi
  · simpa [aux_sym_5167.aux_sym_10678.AuxNs3439.Loc.aux_sym_2299] using hB i hi

theorem AuxNs896.mul {N c : ℕ} {t : ℝ} {A B : WittVector p (MvPolynomial σ S)}
    (hA : AuxNs896 p K n w σ N c t A)
    (hB : AuxNs896 p K n w σ N 0 t B) : AuxNs896 p K n w σ N c t (A * B) := fun j hj => by
  rw [WittVector.mul_coeff]
  have h := aux_sym_5167.aux_sym_10678.AuxNs3439.Loc.witt_lem_29 p c 0 j
  rw [add_zero] at h
  refine aeval_mem_of_mvpoly_lem_17 _ _ _ t h ?_
  rintro ⟨b, i⟩ aux_sym_6589
  have hi : i < N := lt_of_lt_of_le (Finset.mem_range.1
      (Finset.mem_product.1 (WittVector.wittMul_vars p j aux_sym_6589)).2)
    (Nat.succ_le_of_lt hj)
  fin_cases b
  · simpa [aux_sym_5167.aux_sym_10678.AuxNs3439.Loc.aux_sym_2299] using hA i hi
  · simpa [aux_sym_5167.aux_sym_10678.AuxNs3439.Loc.aux_sym_2299] using hB i hi

theorem AuxNs896.aux_sym_39 {N c : ℕ} {t : ℝ} {ι : Type} (s : Finset ι)
    (A : ι → WittVector p (MvPolynomial σ S))
    (hA : ∀ i ∈ s, AuxNs896 p K n w σ N c t (A i)) : AuxNs896 p K n w σ N c t (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro j _
    rw [Finset.sum_empty, WittVector.zero_coeff]
    exact Submodule.zero_mem _
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hA i (Finset.mem_insert_self i s)).add
        (ih fun i' hi' => hA i' (Finset.mem_insert_of_mem hi'))

end AuxNs6299

open AuxNs6299 in
theorem aux_sym_3914 : AuxNs6299 := by
  intro p _ m c d K S ι κ η _ _ _ _ _ x ν w Q I hQ hx hν
  classical
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = p / p ^ (m + 1) := ⟨_, rfl⟩
  have aux_sym_5060 : ∀ (a : WittVector p S) (c' : ℕ), AuxNs1362 p K (m + 1) w c' a →
      AuxNs896 p K (m + 1) w (aux_sym_384 fun _ : κ => m + 1) (m + 1) c' t (WittVector.map C a) := by
    intro a c' ha j hj
    have e : ((c' * p ^ j : ℕ) : ℝ) * t = c' * p ^ (j + 1) / p ^ (m + 1) := by
      rw [ht]; push_cast; ring
    rw [WittVector.map_coeff, e]
    exact mvpoly_mem_lem_16 (ha j hj)
  have huni : ∀ k, AuxNs896 p K (m + 1) w (aux_sym_384 fun _ : κ => m + 1) (m + 1) 0 t
      (aux_sym_3790 p (fun _ : κ => m + 1) S k) := by
    intro k j hj
    simp only [aux_sym_3790, WittVector.coeff_mk, hj, ↓reduceDIte]
    simpa using mvpoly_mem_lem_17 (p := p) (K := K) (n := m + 1) (w := w) _
  have hX : ∀ l, AuxNs896 p K (m + 1) w (aux_sym_384 fun _ : κ => m + 1) (m + 1) c t
      (WittVector.map C (x l) + ∑ k, WittVector.map C (ν l k) * aux_sym_3790 p (fun _ : κ => m + 1) S k) :=
          fun l =>
    (aux_sym_5060 _ _ (hx l)).add (AuxNs896.aux_sym_39 _ _ fun k _ => (aux_sym_5060 _ _ (hν l k)).mul (huni k))
  suffices h : aux_sym_6637 p m x ν Q ∈ mvpolySubmoduleCoeffDef_4 p K (m + 1) w (aux_sym_384 fun _ : κ => m + 1)
      ((c * d : ℕ) : ℝ) from h I
  unfold aux_sym_6637 ev
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  have aux_sym_8200 := sum_prod_mem_of_mvpoly_lem_5 a.support _ (fun v => a v * ((c * p ^ v.1.2 : ℕ) * t))
    fun v _ => mem_of_mvpoly_lem_37 (hX v.1.1 v.1.2 v.2) (a v)
  refine aux_le_lem_1007 ?_ aux_sym_8200
  have aux_sym_8921 := aux_sym_6919.1 hQ a ha
  calc ∑ v ∈ a.support, (a v : ℝ) * ((c * p ^ v.1.2 : ℕ) * t) = c * aux_sym_377 p 1 a := by
        rw [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [ht]
        simp only [aux_sym_3308, Pi.one_apply, Nat.cast_mul, Nat.cast_pow]
        ring
    _ ≤ c * d := mul_le_mul_of_nonneg_left aux_sym_8921 (Nat.cast_nonneg c)
    _ = ((c * d : ℕ) : ℝ) := by push_cast; ring

end aux_sym_5167.AuxNs1036

end
