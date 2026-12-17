import Proofs.MvPolynomial.MvpolyDetLinearMap3
import Proofs.MvPolynomial.MvpolySubmoduleLinearMapLe2

open MvPolynomial Finsupp
noncomputable section
namespace aux_sym_5167.aux_sym_9444
open aux_sym_4249.AuxNs4096.aux_sym_9450

private theorem mem_of_mvpoly_lem_39 {σ K : Type} [Field K] {S : Set σ} {y : σ} {F : MvPolynomial σ K}
    (hF : F ∈ supported K S) (h : ∀ a ∈ F.support, a y = 0) : F ∈ supported K (S \ {y}) := by
  classical
  rw [MvPolynomial.mem_supported] at hF ⊢
  intro x hx
  refine ⟨hF hx, fun hxy => ?_⟩
  rw [Set.mem_singleton_iff] at hxy
  subst hxy
  obtain ⟨a, ha, hxa⟩ := (mem_vars_iff_mem_support x).1 hx
  exact (Finsupp.mem_support_iff.1 hxa) (h a ha)

private theorem le_of_prime_lem_79 {p : ℕ} [Fact p.Prime] {r n : ℕ} {v y : aux_sym_384 (auxDef_2553 r n)} (aux_sym_6589 : v.1.2 = 0)
    (hy : y.1.2 ≠ 0) : (p : ℝ) * aux_sym_3308 p v ≤ aux_sym_3308 p y := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  simp only [aux_sym_3308, auxDef_2553, aux_sym_6589, zero_add, pow_one]
  rw [← mul_div_assoc, ← pow_two]
  gcongr
  all_goals first | exact hp | omega

private theorem le_of_prime_lem_65 {p : ℕ} [Fact p.Prime] {r n : ℕ} {y : aux_sym_384 (auxDef_2553 r n)} {a : aux_sym_87 (auxDef_2553 r n)}
    (ha : a y ≠ 0) : aux_sym_3308 p y ≤ aux_sym_377 p 1 a := by
  have h := aux_lem_25787 (p := p) 1 (Finsupp.single y (a y)) (a.erase y)
  rw [Finsupp.single_add_erase, aux_sym_9444.finsupp_eq_lem_38] at h
  have h1 : (1 : ℝ) ≤ a y := by exact_mod_cast Nat.one_le_iff_ne_zero.2 ha
  have h2 := aux_sym_9444.aux_le_lem_1892 (p := p) (a.erase y)
  have h3 := aux_lt_lem_377 (p := p) y
  nlinarith

theorem aux_lem_3964 : auxDef_3135 := by
  intro aux_sym_1508 dvd two ext pow h_step_55448 h_step_48314 aux_sym_2375 p _ K _ _ _ r m S y Q c γ δ e hS hy hQ hδ h_step_36383 he hp h_step_31735
  classical
  by_contra hnot
  let M : Submonoid (AuxStruct4 K (auxDef_2553 r (m + 1))) :=
    { carrier := {x | x ∈ supported K (S \ {y}) ∧ x ≠ 0}
      mul_mem' := fun ha hb => ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2 hb.2⟩
      one_mem' := ⟨one_mem _, one_ne_zero⟩ }
  have hdisj : Disjoint (aux_sym_7393 p (c + 2 * δ) Q : Set (AuxStruct4 K (auxDef_2553 r (m + 1)))) M :=
    Set.disjoint_left.2 fun x hx h_step_42628 => hnot ⟨x, hx, h_step_42628.2, h_step_42628.1⟩
  obtain ⟨q, hq, h_step_53014, h_step_44009⟩ := Ideal.exists_le_prime_disjoint _ M hdisj
  have hout : ∀ x ∈ q, x ∈ supported K (S \ {y}) → x = 0 := fun x hx hxS => by
    by_contra h0
    exact Set.disjoint_left.1 h_step_44009 hx ⟨hxS, h0⟩
  obtain ⟨ρ, R, hρ, h_step_12408, hRS, h_step_25421, h_step_51560⟩ := pow p K r m S Q c γ δ e hS hQ hδ h_step_36383 he h_step_31735
  have h_step_13923 : idealPrimeDef_5 p q (ρ * δ) R := by
    refine h_step_55448 p K r (m + 1) q Q R (c + δ) δ ρ hρ ?_ h_step_25421
    have hc : (c + δ + δ : ℝ) = c + 2 * δ := by ring
    rw [hc]
    exact h_step_53014
  have h_step_31068 : R ∈ submoduleDef_45 p _ K 1 (p * (ρ * δ)) := by
    set N := Sᶜ.ncard
    have key : γ * N.factorial * e ^ N ≤ p * δ :=
      calc γ * N.factorial * e ^ N ≤ (e * δ) * (N.factorial * e ^ N) := by
            rw [mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
        _ = δ * (N.factorial * e ^ (N + 1)) := by ring
        _ ≤ δ * p := Nat.mul_le_mul_left _ hp
        _ = p * δ := by ring
    have aux_sym_4918 : γ * N.factorial * e ^ N * ρ ≤ p * (ρ * δ) :=
      calc γ * N.factorial * e ^ N * ρ ≤ p * δ * ρ := Nat.mul_le_mul_right _ key
        _ = p * (ρ * δ) := by ring
    have h_step_1707 : ((γ * N.factorial * e ^ N * ρ : ℕ) : ℝ) ≤ p * (ρ * δ) := by exact_mod_cast aux_sym_4918
    exact aux_sym_6919.2 fun a ha => (aux_sym_6919.1 h_step_51560 a ha).trans h_step_1707
  obtain ⟨F, h_step_48329, h_step_41516, h_step_4494⟩ := h_step_48314 p K r (m + 1) q R (ρ * δ) hq h_step_12408 h_step_31068 h_step_13923
  have hF0 : F ≠ 0 := h_step_48329.ne_zero
  have h_step_49295 : F ∈ supported K S := dvd _ K S F R h_step_12408 hRS h_step_41516
  have aux_sym_8036 : F.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hF0)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h_step_11503 : F ∈ q := by
    obtain ⟨a, ha⟩ := aux_sym_8036
    have h := h_step_4494 a ha 0 (by
      rw [aux_sym_9444.aux_lem_3835]
      exact div_nonneg (aux_sym_9444.aux_le_lem_1892 a) hp0.le)
    rwa [aux_lem_13119, Module.End.one_apply] at h
  obtain ⟨a, ha, hay⟩ : ∃ a ∈ F.support, a y ≠ 0 := by
    by_contra h
    push Not at h
    exact hF0 (hout F h_step_11503 (mem_of_mvpoly_lem_39 h_step_49295 h))
  obtain ⟨v, aux_sym_10642, h_step_41509⟩ := aux_sym_2375 p K r (m + 1) F h_step_48329
  set G := D p K (Finsupp.single v 1) F with hG
  have h_step_37899 : aux_sym_377 p 1 (Finsupp.single v 1) = aux_sym_3308 p v := by
    rw [aux_sym_9444.finsupp_eq_lem_38, Nat.cast_one, one_mul]
  have h_step_17067 : G ∈ q := by
    refine h_step_4494 a ha _ ?_
    rw [h_step_37899, le_div_iff₀ hp0, mul_comm]
    exact (le_of_prime_lem_79 aux_sym_10642 hy).trans (le_of_prime_lem_65 hay)
  have h_step_39906 : G ∈ supported K S := aux_sym_1508 p K r (m + 1) S hS _ F h_step_49295
  have h_step_52251 : ¬ F ∣ G := by
    rintro ⟨H, hH⟩
    obtain ⟨a₁, ha₁, ht⟩ := Finset.exists_mem_eq_sup' aux_sym_8036 (aux_sym_377 p 1)
    have h_step_25088 : F ∈ submoduleDef_45 p _ K 1 (F.support.sup' aux_sym_8036 (aux_sym_377 p 1)) :=
      aux_sym_6919.2 fun b hb => Finset.le_sup' (aux_sym_377 p 1) hb
    have h_step_51441 := aux_mem_lem_2196 (Finsupp.single v 1) h_step_25088
    have h_step_8519 : H ≠ 0 := by
      rintro rfl
      exact h_step_41509 (by rw [hH, mul_zero])
    obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 h_step_8519)
    obtain ⟨d, hd, hle⟩ := (ext _ K (fun u => (1 : Fin r → ℝ) u.1.1 * aux_sym_3308 p u) F H a₁ ha₁ b hb).2
    change aux_sym_377 p 1 a₁ + aux_sym_377 p 1 b ≤ aux_sym_377 p 1 d at hle
    rw [← hH] at hd
    have h_step_27260 := aux_sym_6919.1 h_step_51441 d hd
    rw [h_step_37899, ht] at h_step_27260
    have := aux_sym_9444.aux_le_lem_1892 (p := p) b
    have := aux_lt_lem_377 (p := p) v
    linarith
  obtain ⟨H, h_step_48716, h_step_8519, h_step_8873⟩ := two _ K S y F G h_step_48329 h_step_49295 h_step_39906 h_step_52251
  have h_step_16007 : H ∈ q := (Ideal.span_le.2 (by
    rw [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨h_step_11503, h_step_17067⟩)) h_step_48716
  exact h_step_8519 (hout H h_step_16007 h_step_8873)

end aux_sym_5167.aux_sym_9444
