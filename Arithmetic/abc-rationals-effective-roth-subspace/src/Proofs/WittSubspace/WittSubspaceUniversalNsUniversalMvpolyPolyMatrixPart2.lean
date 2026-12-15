import Proofs.WittSubspace.WittSubspaceNs138DefsPrime202
import Proofs.WittSubspace.WittSubspaceDegreeNsDegreeWittSubspaceLt
import Proofs.WittSubspace.ExplicitBoundsWittSubspaceNs514
import Proofs.WittSubspace.ExplicitBoundsVanishingWittSubspaceWitt

section

noncomputable section

namespace ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138.WittSubspaceUniversalNs

open MvPolynomial WittJetPolynomials PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 PolynomialRingsNs1930.WittSubspaceDegreeNs
  PolynomialRingsNs1930.WittSubspaceDegreeNs.WittSubspaceDegreeNs2

section ConvexMeasureNs280

variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p] {s : ℕ}

def mvpolyPolyMatrixDef_120 (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) :
    Matrix (Fin s) (Fin s) (MvPolynomial (Fin s) K) :=
  Matrix.of fun i l => (pderiv l (f i)).map (WittVector.constantCoeff (p := p) (R := K))

variable {F : Type} [Field F] [Algebra (MvPolynomial (Fin s) K) F] [Algebra K F]
  [IsScalarTower K (MvPolynomial (Fin s) K) F]

def mvpolyPolyDef_290 (m k : ℕ) (l : Fin s) : WittSubspaceNs940.mvpolyPolyDef_128 F s m := if h : k < m then X (l, ⟨k, h⟩)
    else 0

def wittMvpolyPolyDef_64 (m : ℕ) (e : ℕ → Fin s → WittSubspaceNs940.mvpolyPolyDef_128 F s m) (l : Fin s) : WittVector p
    (WittSubspaceNs940.mvpolyPolyDef_128 F s m) :=
  WittSubspaceNs940.IsWittAbsLtPred p (C (algebraMap _ F (X l : MvPolynomial (Fin s) K)))
      fun k : Fin m => e k l

def wittMvpolyPolyDef_70 (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (k : ℕ) (i l : Fin s) : F :=
  ((algebraMap _ F (mvpolyPolyMatrixDef_120 p f).det)⁻¹ * algebraMap _ F ((mvpolyPolyMatrixDef_120 p f).adjugate i l)) ^ p ^ (k + 1)

def wittMvpolyDef (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (m : ℕ)
    (e : ℕ → Fin s → WittSubspaceNs940.mvpolyPolyDef_128 F s m) (k : ℕ) (i : Fin s) : WittSubspaceNs940.mvpolyPolyDef_128 F
        s m :=
  ∑ l, C (wittMvpolyPolyDef_70 p f k i l) * (mvpolyPolyDef_290 m k l -
    (eval₂ (IsAbelianHeightsLePred24 p K (WittSubspaceNs940.mvpolyPolyDef_128 F s m))
        (fun l' => MatrixLinearNs62.mvpoly_poly_eq_lem_4 k (wittMvpolyPolyDef_64 (K := K) p m e l')) (f l)).coeff (k + 1))

def IsMvpolyPolyPrimeLtPred6 (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (m : ℕ) : ℕ → Fin s →
    WittSubspaceNs940.mvpolyPolyDef_128 F s m :=
  WittSubspaceDegreeNs.WittSubspaceDegreeNs2.IsWittSubspaceLtPred44 (wittMvpolyDef p f m)

omit [Fact p.Prime] [CharP K p] [Algebra K F] [IsScalarTower K (MvPolynomial (Fin s) K) F] in
theorem witt_subspace_prop_lem_172 (m : ℕ) {e e' : ℕ → Fin s → WittSubspaceNs940.mvpolyPolyDef_128 F s m} {k : ℕ}
    (h : ∀ n < k, e n = e' n) (l : Fin s) :
    MatrixLinearNs62.mvpoly_poly_eq_lem_4 k (wittMvpolyPolyDef_64 (K := K) p m e l) = MatrixLinearNs62.mvpoly_poly_eq_lem_4 k (wittMvpolyPolyDef_64 (K := K) p m e' l) := by
  refine WittVector.ext fun n => ?_
  rw [WittSubspaceDegreeNs.WittSubspaceDegreeNs2.coeff_le_of_witt_lem, WittSubspaceDegreeNs.WittSubspaceDegreeNs2.coeff_le_of_witt_lem]
  split_ifs with hn
  · rcases n with _ | n
    · rfl
    · change (if h : n < m then e (⟨n, h⟩ : Fin m) l else 0) =
        (if h : n < m then e' (⟨n, h⟩ : Fin m) l else 0)
      split_ifs with hm
      · exact congrFun (h n (by omega)) l
      · rfl
  · rfl

omit [CharP K p] [IsScalarTower K (MvPolynomial (Fin s) K) F] in
theorem witt_subspace_prop_of_witt_mvpoly_lem_80 (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (m k : ℕ) :
    IsMvpolyPolyPrimeLtPred6 (F := F) p f m k = wittMvpolyDef p f m (IsMvpolyPolyPrimeLtPred6 p f m) k := by
  unfold IsMvpolyPolyPrimeLtPred6
  refine WittSubspaceDegreeNs.WittSubspaceDegreeNs2.witt_subspace_eq_lem_2248 _ (fun e e' k h => ?_) k
  unfold wittMvpolyDef
  have ht : (fun l' => MatrixLinearNs62.mvpoly_poly_eq_lem_4 k (wittMvpolyPolyDef_64 (K := K) p m e l')) =
      fun l' => MatrixLinearNs62.mvpoly_poly_eq_lem_4 k (wittMvpolyPolyDef_64 (K := K) p m e' l') :=
    funext (witt_subspace_prop_lem_172 p m h)
  rw [ht]

omit [CharP K p] in
theorem witt_subspace_prop_of_mono_lem_4 {S : Type} [CommRing S] [CharP S p] [Algebra K S] (Ψ : FilteredRingGrading S)
    (h_mono_hyp_14 : Monotone Ψ.F) (hc : ∀ r : K, algebraMap K S r ∈ Ψ.F 0) (κ α β g : ℕ)
    (P : MvPolynomial (Fin s) (WittVector p K)) (hP : P.totalDegree ≤ g)
    (b : Fin s → WittVector p S)
    (j : ℕ) (polynomial_rings_eq_lem_496 : ∀ l, (b l).coeff 0 ∈ Ψ.F κ)
    (hb : ∀ l n, 1 ≤ n → n ≤ j → (b l).coeff n ∈ Ψ.F ((α * n - β : ℤ) * (p : ℤ) ^ n))
    (hbz : ∀ l n, j < n → (b l).coeff n = 0) (μ : ℤ) (h1 : (κ * g : ℤ) ≤ μ)
    (h2 : (κ * g - α + α * (j + 1) : ℤ) ≤ μ) (h3 : (κ * g - 2 * β + α * (j + 1) : ℤ) ≤ μ) :
    (eval₂ (IsAbelianHeightsLePred24 p K S) b P).coeff (j + 1) ∈ Ψ.F (μ * (p : ℤ) ^ (j + 1)) := by
  classical
  have ball : ∀ a : ℕ, ∃ Φ : FilteredRingGrading (WittVector p S), Monotone Φ.F ∧
      ∀ γ w, w ∈ Φ.F γ ↔ WittSubspaceNs514 p Ψ a γ (j + 1) w := fun a =>
    ⟨wittMonoDef p h_mono_hyp_14 a (j + 1), mono_prop_lem_16 h_mono_hyp_14, fun _ _ => witt_subspace_iff_of_mono_lem h_mono_hyp_14⟩
  obtain ⟨Ψ₁, h_step_hyp_39252, h_eq_hyp_8462⟩ := ball α
  obtain ⟨h_eq_hyp_2736, h_step_hyp_49588, h_step_hyp_21684⟩ := ball 0
  have hp : (0 : ℤ) ≤ (p : ℤ) := Int.natCast_nonneg p
  have h_step_hyp_54992 : ∀ (γ : ℤ) w, LinearRecurrenceNs54 Ψ γ (j + 1) w → w ∈ Ψ₁.F γ :=
    fun γ w h => (h_eq_hyp_8462 γ w).2 (WittSubspaceNs514.prime_mono_coeff_eq_zero_lem h_mono_hyp_14 h)
  have h_step_hyp_45884 : ∀ (γ : ℤ) w, LinearRecurrenceNs54 Ψ γ (j + 1) w → w ∈ h_eq_hyp_2736.F γ :=
    fun γ w h => (h_step_hyp_21684 γ w).2 (WittSubspaceNs514.prime_mono_coeff_eq_zero_lem h_mono_hyp_14 h)
  have shift : ∀ (γ : ℤ) w, LinearRecurrenceNs54 Ψ γ (j + 1) w → w.coeff 0 = 0 → w ∈ Ψ₁.F (γ - α) :=
    fun γ w h h0 => (h_eq_hyp_8462 _ w).2 (WittSubspaceNs514.witt_subspace_prop_of_mono_coeff_lem h_mono_hyp_14 h h0)
  have h_step_hyp_3922 : ∀ (γ : ℤ) w, w ∈ h_eq_hyp_2736.F γ → LinearRecurrenceNs54 Ψ γ (j + 1) w := fun γ w h k hk => by
    simpa using (h_step_hyp_21684 γ w).1 h k hk
  have h_step_hyp_48504 : ∀ (γ : ℤ) (t : S), t ∈ Ψ.F γ → LinearRecurrenceNs54 Ψ γ (j + 1) (WittVector.teichmuller p t) := by
    intro γ t ht k _
    rcases k with _ | k
    · simpa using ht
    · simp
  have hcst : ∀ r : WittVector p K, LinearRecurrenceNs54 Ψ 0 (j + 1) (IsAbelianHeightsLePred24 p K S r) := by
    intro r k _
    rw [zero_mul, IsAbelianHeightsLePred24, WittVector.map_coeff]
    exact hc _
  set c := IsAbelianHeightsLePred24 p K S with h_step_hyp_13634
  have hc₁ : ∀ r, c r ∈ Ψ₁.F 0 := fun r => h_step_hyp_54992 0 _ (hcst r)
  have hc₀ : ∀ r, c r ∈ h_eq_hyp_2736.F 0 := fun r => h_step_hyp_45884 0 _ (hcst r)
  obtain ⟨a, ha⟩ : ∃ a : Fin s → WittVector p S,
      ∀ o, a o = WittVector.teichmuller p ((b o).coeff 0) := ⟨_, fun _ => rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : Fin s → WittVector p S, ∀ o,
      h o = WittVector.mk p fun k => if k = 0 then 0 else (b o).coeff k := ⟨_, fun _ => rfl⟩
  have h_step_hyp_33212 : ∀ o, b o = a o + h o := by
    intro o
    refine WittVector.ext fun k => ?_
    rw [WittVector.coeff_add_of_disjoint k (a o) (h o) ?_]
    · rcases k with _ | k
      · simp [ha, hh]
      · simp [ha, hh]
    · intro n
      rcases n with _ | n
      · right; simp [hh]
      · left; simp [ha]
  have ha₁ : ∀ o, a o ∈ Ψ₁.F ((κ : ℕ) : ℤ) := fun o => by
    rw [ha]; exact h_step_hyp_54992 _ _ (h_step_hyp_48504 _ _ (polynomial_rings_eq_lem_496 o))
  have ha₀ : ∀ o, a o ∈ h_eq_hyp_2736.F ((κ : ℕ) : ℤ) := fun o => by
    rw [ha]; exact h_step_hyp_45884 _ _ (h_step_hyp_48504 _ _ (polynomial_rings_eq_lem_496 o))
  have hh₁ : ∀ o, h o ∈ Ψ₁.F (-((β : ℕ) : ℤ)) := by
    intro o
    refine (h_eq_hyp_8462 _ _).2 fun k _ => ?_
    rw [hh]
    simp only [WittVector.coeff_mk]
    split_ifs with core_arithmetic_exists_lem_758
    · exact zero_mem _
    · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
      by_cases hnj : n + 1 ≤ j
      · convert hb o (n + 1) (by omega) hnj using 2
        push_cast; ring
      · rw [hbz o (n + 1) (by omega)]
        exact zero_mem _
  obtain ⟨hPa, h_eq_hyp_310⟩ := deriv_sum_mem_of_mvpoly_poly_lem_4 c Ψ₁ κ β g a h P h_step_hyp_39252 hc₁
    (fun o => ⟨ha₁ o, hh₁ o⟩) hP
  have h_step_hyp_59432 : ∀ Q : MvPolynomial (Fin s) (WittVector p K), Q.totalDegree ≤ g →
      eval₂ c a Q ∈ h_eq_hyp_2736.F ((κ * g : ℕ) : ℤ) := fun Q hQ =>
    (deriv_sum_mem_of_mvpoly_poly_lem_4 c h_eq_hyp_2736 κ 0 g a 0 Q
      h_step_hyp_49588 hc₀ (fun o => ⟨ha₀ o, by simp⟩) hQ).1
  obtain ⟨tt, h_ne_hyp_304⟩ : ∃ tt : Fin s → WittVector p S, ∀ o,
      tt o = WittVector.teichmuller p ((eval₂ c a (pderiv o P)).coeff 0) := ⟨_, fun _ => rfl⟩
  have h_step_hyp_27410 : ∀ o, (pderiv o P).totalDegree ≤ g :=
      fun o => (WittSubspaceDegreeNs.WittSubspaceDegreeNs2.deriv_tot_deg_le_of_mvpoly_poly_lem_30 o P).trans hP
  have h_step_hyp_21928 : ∀ o, LinearRecurrenceNs54 Ψ ((κ * g : ℕ) : ℤ) (j + 1) (tt o) := fun o => by
    rw [h_ne_hyp_304]; exact h_step_hyp_48504 _ _ (by simpa using h_step_hyp_3922 _ _ (h_step_hyp_59432 _ (h_step_hyp_27410 o)) 0 (Nat.zero_le _))
  have hd : ∀ o, eval₂ c a (pderiv o P) - tt o ∈ Ψ₁.F (((κ * g : ℕ) : ℤ) - α) := by
    intro o
    refine shift _ _ (h_step_hyp_3922 _ _ (sub_mem (h_step_hyp_59432 _ (h_step_hyp_27410 o)) (h_step_hyp_45884 _ _ (h_step_hyp_21928 o)))) ?_
    change WittVector.constantCoeff (p := p) (eval₂ c a (pderiv o P) - tt o) = 0
    rw [map_sub, h_ne_hyp_304]
    exact sub_eq_zero.2 rfl
  obtain ⟨abs_exists_lem_108, hp1, hp2, hp3, h_le_hyp_6776⟩ : ∃ abs_exists_lem_108 : Bool × Option (Fin s) → WittVector p S,
      abs_exists_lem_108 (false, none) = eval₂ c a P ∧
      abs_exists_lem_108 (true, none) = eval₂ c (a + h) P - eval₂ c a P - ∑ o, eval₂ c a (pderiv o P) * h o ∧
      (∀ o, abs_exists_lem_108 (false, some o) = tt o * h o) ∧
      (∀ o, abs_exists_lem_108 (true, some o) = (eval₂ c a (pderiv o P) - tt o) * h o) :=
    ⟨fun x => Option.elim x.2
      (cond x.1 (eval₂ c (a + h) P - eval₂ c a P - ∑ o, eval₂ c a (pderiv o P) * h o)
        (eval₂ c a P))
      (fun o => cond x.1 ((eval₂ c a (pderiv o P) - tt o) * h o) (tt o * h o)),
      rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  have hsum : eval₂ c (a + h) P = ∑ x, abs_exists_lem_108 x := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_option (fun coreArithmeticDef_730 => abs_exists_lem_108 (true, coreArithmeticDef_730)),
      Fintype.sum_option (fun coreArithmeticDef_730 => abs_exists_lem_108 (false, coreArithmeticDef_730)), hp1, hp2]
    simp only [hp3, h_le_hyp_6776]
    have e1 : ∑ o, eval₂ c a (pderiv o P) * h o =
        ∑ o, tt o * h o + ∑ o, (eval₂ c a (pderiv o P) - tt o) * h o := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun o _ => by ring
    linear_combination e1
  have h_eq_hyp_3734 : (((κ * g : ℕ) : ℤ)) = (κ * g : ℤ) := by push_cast; ring
  have h_ne_zero_hyp_1696 : (0 : ℤ) ≤ β := Int.natCast_nonneg β
  have hα0 : (0 : ℤ) ≤ α := Int.natCast_nonneg α
  have hball : ∀ x ∈ (Finset.univ : Finset (Bool × Option (Fin s))),
      ExplicitBounds.WittSubspaceNs514 p Ψ α ((κ * g : ℕ) : ℤ) (j + 1) (abs_exists_lem_108 x) := by
    rintro ⟨_ | _, _ | o⟩ _
    · rw [hp1]; exact (h_eq_hyp_8462 _ _).1 hPa
    · rw [hp3]
      exact (h_eq_hyp_8462 _ _).1 (h_step_hyp_39252 (by linarith) (Ψ₁.mul (h_step_hyp_54992 _ _ (h_step_hyp_21928 o)) (hh₁ o)))
    · rw [hp2]; exact (h_eq_hyp_8462 _ _).1 (h_step_hyp_39252 (by linarith) h_eq_hyp_310)
    · rw [h_le_hyp_6776]; exact (h_eq_hyp_8462 _ _).1 (h_step_hyp_39252 (by linarith) (Ψ₁.mul (hd o) (hh₁ o)))
  have h_eq_hyp_1168 := WittSubspaceNs514.coeff_sum_mem_of_witt_mono_lem h_mono_hyp_14 Finset.univ abs_exists_lem_108 hball le_rfl
  have core_arithmetic_eq_of_matrix_lem_476 : ∀ (γ : ℤ) w, w ∈ Ψ₁.F γ → γ + α * ((j + 1 : ℕ) : ℤ) ≤ μ →
      w.coeff (j + 1) ∈ Ψ.F (μ * (p : ℤ) ^ (j + 1)) := by
    intro γ w hw hγ
    exact h_mono_hyp_14 (mul_le_mul_of_nonneg_right hγ (pow_nonneg hp _)) ((h_eq_hyp_8462 γ w).1 hw (j + 1) le_rfl)
  have h_step_hyp_40776 : ∀ x, (abs_exists_lem_108 x).coeff (j + 1) ∈ Ψ.F (μ * (p : ℤ) ^ (j + 1)) := by
    rintro ⟨_ | _, _ | o⟩
    · rw [hp1]
      have h0 := h_step_hyp_3922 _ _ (h_step_hyp_59432 P hP) (j + 1) le_rfl
      exact h_mono_hyp_14 (mul_le_mul_of_nonneg_right (by rw [h_eq_hyp_3734]; exact h1) (pow_nonneg hp _)) h0
    · rw [hp3, h_ne_hyp_304, WittJetPolynomials.witt_teichmuller_coeff_eq_lem_30, hh]
      simp [hbz o (j + 1) (by omega)]
    · rw [hp2]; exact core_arithmetic_eq_of_matrix_lem_476 _ _ h_eq_hyp_310 (by push_cast at h3 ⊢; linarith)
    · rw [h_le_hyp_6776]; exact core_arithmetic_eq_of_matrix_lem_476 _ _ (Ψ₁.mul (hd o) (hh₁ o)) (by push_cast at h2 ⊢; linarith)
  have hle : (((κ * g : ℕ) : ℤ) - α + α * ((j + 1 : ℕ) : ℤ)) * (p : ℤ) ^ (j + 1) ≤
      μ * (p : ℤ) ^ (j + 1) :=
    mul_le_mul_of_nonneg_right (by push_cast at h2 ⊢; linarith) (pow_nonneg hp _)
  have h_sum_hyp_240 : (∑ x, abs_exists_lem_108 x).coeff (j + 1) - ∑ x, (abs_exists_lem_108 x).coeff (j + 1) +
      ∑ x, (abs_exists_lem_108 x).coeff (j + 1) ∈ Ψ.F (μ * (p : ℤ) ^ (j + 1)) :=
    add_mem (h_mono_hyp_14 hle h_eq_hyp_1168) (sum_mem fun x _ => h_step_hyp_40776 x)
  rw [sub_add_cancel] at h_sum_hyp_240
  rw [show b = a + h from funext h_step_hyp_33212, hsum]
  exact h_sum_hyp_240

omit [CharP K p] [IsScalarTower K (MvPolynomial (Fin s) K) F] in
theorem witt_subspace_prop_of_witt_mvpoly_lem_58 (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (g : ℕ)
    (hf : ∀ i, (f i).totalDegree ≤ g) (m : ℕ) [CharP (WittSubspaceNs940.mvpolyPolyDef_128 F s m) p] (Ψ : FilteredRingGrading
        (WittSubspaceNs940.mvpolyPolyDef_128 F s m))
    (h_mono_hyp_14 : Monotone Ψ.F) (hc : ∀ r : K, algebraMap K (WittSubspaceNs940.mvpolyPolyDef_128 F s m) r ∈ Ψ.F 0) (κ α
        β τ : ℕ)
    (h0 : ∀ l, C (algebraMap _ F (X l : MvPolynomial (Fin s) K)) ∈ Ψ.F κ)
    (hM : ∀ k i l, C (wittMvpolyPolyDef_70 p f k i l) ∈ Ψ.F (τ * (p : ℤ) ^ (k + 1)))
    (hY : ∀ k l, k < m → mvpolyPolyDef_290 m k l ∈ Ψ.F ((α * (k + 1) - β - τ : ℤ) * (p : ℤ) ^ (k + 1)))
    (hα : κ * g + β + τ ≤ α) (hβ : κ * g + τ ≤ β) :
    ∀ k < m, ∀ i, IsMvpolyPolyPrimeLtPred6 p f m k i ∈ Ψ.F ((α * (k + 1) - β : ℤ) * (p : ℤ) ^ (k + 1)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk i
  have h_le_hyp_3620 : (κ * g + β + τ : ℤ) ≤ α := by exact_mod_cast hα
  have h_le_hyp_1136 : (κ * g + τ : ℤ) ≤ β := by exact_mod_cast hβ
  have core_arithmetic_exists_lem_758 : (0 : ℤ) ≤ k := Int.natCast_nonneg k
  have hα0 : (0 : ℤ) ≤ α := Int.natCast_nonneg α
  rw [witt_subspace_prop_of_witt_mvpoly_lem_80, wittMvpolyDef]
  have hsplit : ((α * (k + 1) - β : ℤ)) * (p : ℤ) ^ (k + 1) =
      (τ : ℤ) * (p : ℤ) ^ (k + 1) + (α * (k + 1) - β - τ : ℤ) * (p : ℤ) ^ (k + 1) := by ring
  rw [hsplit]
  refine sum_mem fun l _ => Ψ.mul (hM k i l) (sub_mem (hY k l hk) ?_)
  refine witt_subspace_prop_of_mono_lem_4 p Ψ h_mono_hyp_14 hc κ α β g (f l) (hf l) _ k ?_ ?_ ?_ _ ?_ ?_ ?_
  · intro l'
    rw [WittSubspaceDegreeNs.WittSubspaceDegreeNs2.coeff_le_of_witt_lem, ite_eq_left_of_eq_true _ _ (eq_true (Nat.zero_le k))]
    exact h0 l'
  · intro l' n hn1 hnk
    rw [WittSubspaceDegreeNs.WittSubspaceDegreeNs2.coeff_le_of_witt_lem, ite_eq_left_of_eq_true _ _ (eq_true hnk)]
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have h_lt_hyp_1920 : n' < m := by omega
    have e : (wittMvpolyPolyDef_64 (K := K) p m (IsMvpolyPolyPrimeLtPred6 (F := F) p f m) l').coeff (n' + 1) =
        IsMvpolyPolyPrimeLtPred6 (F := F) p f m n' l' := by
      change (if h : n' < m then IsMvpolyPolyPrimeLtPred6 p f m ((⟨n', h⟩ : Fin m) : ℕ) l' else 0) = _
      simp only [h_lt_hyp_1920, dite_true]
    rw [e]
    convert ih n' (by omega) h_lt_hyp_1920 l' using 2
    push_cast
    ring
  · intro l' n hn
    rw [WittSubspaceDegreeNs.WittSubspaceDegreeNs2.coeff_le_of_witt_lem, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  · nlinarith
  · linarith
  · linarith

end ConvexMeasureNs280

section Universal

variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p] {s : ℕ}

omit [CharP K p] in
theorem witt_coeff_eq_of_mvpoly_lem {A σ : Type} [CommRing A] [Algebra K A] (x : σ → WittVector p A)
    (P : MvPolynomial σ (WittVector p K)) :
    (WittSubspaceNs940.wittMvpolyPolyDef_6 p K x P).coeff 0 =
      aeval (fun l => (x l).coeff 0) (P.map (WittVector.constantCoeff (p := p) (R := K))) := by
  change WittVector.constantCoeff (p := p) (eval₂ (WittVector.map (algebraMap K A)) x P) = _
  rw [eval₂_comp_left, aeval_def, eval₂_map]
  congr 1

omit [CharP K p] in
theorem witt_eq_of_mvpoly_lem_50 {A B σ : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (ψ : A →ₐ[K] B) (x : σ → WittVector p A) (P : MvPolynomial σ (WittVector p K)) :
    WittVector.map (ψ : A →+* B) (WittSubspaceNs940.wittMvpolyPolyDef_6 p K x P) =
      WittSubspaceNs940.wittMvpolyPolyDef_6 p K (fun l => WittVector.map (ψ : A →+* B) (x l)) P := by
  change WittVector.map _ (eval₂ _ x P) = eval₂ _ _ P
  rw [eval₂_comp_left]
  congr 1
  refine RingHom.ext fun r => WittVector.ext fun n => ?_
  simp [WittVector.map_coeff]

theorem sum_eq_of_matrix_lem_144 {L : Type} [Field L] [CharP L p] (n : ℕ) (d : L) (hd : d ≠ 0)
    (A J : Matrix (Fin s) (Fin s) L) (h_dvd_hyp_154 : A * J = d • 1) (z : Fin s → L) (i : Fin s) :
    ∑ l, (d⁻¹ * A i l) ^ p ^ n * ∑ l', J l l' ^ p ^ n * z l' = z i := by
  classical
  have key : ∀ l', ∑ l, (d⁻¹ * A i l) ^ p ^ n * J l l' ^ p ^ n = if i = l' then 1 else 0 := by
    intro l'
    have e1 : ∑ l, (d⁻¹ * A i l) ^ p ^ n * J l l' ^ p ^ n =
        (∑ l, d⁻¹ * A i l * J l l') ^ p ^ n := by
      rw [sum_pow_char_pow]
      exact Finset.sum_congr rfl fun l _ => (mul_pow _ _ _).symm
    have e2 : ∑ l, d⁻¹ * A i l * J l l' = d⁻¹ * (A * J) i l' := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [e1, e2, h_dvd_hyp_154, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs
    · rw [mul_one, inv_mul_cancel₀ hd, one_pow]
    · rw [mul_zero, mul_zero, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  calc ∑ l, (d⁻¹ * A i l) ^ p ^ n * ∑ l', J l l' ^ p ^ n * z l'
      = ∑ l', (∑ l, (d⁻¹ * A i l) ^ p ^ n * J l l' ^ p ^ n) * z l' := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = z i := by simp [key]

theorem witt_subspace_lt_of_witt_mvpoly_lem (f : Fin s → MvPolynomial (Fin s) (WittVector p K))
    {F : Type} [Field F] [Algebra (MvPolynomial (Fin s) K) F] [Algebra K F]
    [IsScalarTower K (MvPolynomial (Fin s) K) F]
    {L : Type} [Field L] [Algebra K L] (h_step_hyp_42084 : F →+* L) (x : Fin s → WittVector p L)
    (h_step_hyp_12420 : ∀ a : MvPolynomial (Fin s) K, h_step_hyp_42084 (algebraMap _ F a) = aeval (fun l => (x l).coeff 0) a)
    (hΔ : aeval (fun l => (x l).coeff 0) (mvpolyPolyMatrixDef_120 p f).det ≠ 0) (m : ℕ) :
    ∀ k < m, ∀ i, eval₂ h_step_hyp_42084
        (fun v : Fin s × Fin m => (WittSubspaceNs940.wittMvpolyPolyDef_6 p K x (f v.1)).coeff (v.2 + 1))
      (IsMvpolyPolyPrimeLtPred6 (F := F) p f m k i) = (x i).coeff (k + 1) := by
  classical
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  set y : Fin s × Fin m → L := fun v => (WittSubspaceNs940.wittMvpolyPolyDef_6 p K x (f v.1)).coeff (v.2 + 1) with hy
  set φ : WittSubspaceNs940.mvpolyPolyDef_128 F s m →+* L := eval₂Hom h_step_hyp_42084 y with hφ
  have h_step_hyp_4032 : ∀ Q, eval₂ h_step_hyp_42084 y Q = φ Q := fun Q => rfl
  have h_step_hyp_47476 : ∀ r, φ (C r) = h_step_hyp_42084 r := fun r => eval₂_C _ _ _
  have h_step_hyp_15812 : ∀ v, φ (X v) = y v := fun v => eval₂_X _ _ _
  have h_step_hyp_18098 : ∀ r : K, h_step_hyp_42084 (algebraMap K F r) = algebraMap K L r := by
    intro r
    rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin s) K) F, h_step_hyp_12420,
      MvPolynomial.algebraMap_eq, aeval_C]
  have mvpoly_poly_coeff_eq_lem_106 : ∀ w : WittVector p K, WittVector.map φ (IsAbelianHeightsLePred24 p K (WittSubspaceNs940.mvpolyPolyDef_128 F s m) w) =
      IsAbelianHeightsLePred24 p K L w := by
    intro w
    refine WittVector.ext fun n => ?_
    rw [IsAbelianHeightsLePred24, IsAbelianHeightsLePred24, WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff,
      MvPolynomial.algebraMap_apply, h_step_hyp_47476, h_step_hyp_18098]
  set polynomial_rings_eq_lem_1186 : MvPolynomial (Fin s) K →+* L := (aeval fun l => (x l).coeff 0).toRingHom with h_ne_zero_hyp_1598
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk i
  rw [h_step_hyp_4032]
  have h_step_hyp_48690 : ∀ l', MatrixLinearNs62.mvpoly_poly_eq_lem_4 k (x l') =
      WittVector.map φ (MatrixLinearNs62.mvpoly_poly_eq_lem_4 k (wittMvpolyPolyDef_64 (K := K) p m (IsMvpolyPolyPrimeLtPred6 (F := F) p f m) l')) := by
    intro l'
    refine WittVector.ext fun n => ?_
    rw [WittVector.map_coeff, WittSubspaceDegreeNs.WittSubspaceDegreeNs2.coeff_le_of_witt_lem, WittSubspaceDegreeNs.WittSubspaceDegreeNs2.coeff_le_of_witt_lem]
    split_ifs with hn
    · rcases n with _ | n
      · change (x l').coeff 0 = φ (C (algebraMap _ F (X l' : MvPolynomial (Fin s) K)))
        rw [h_step_hyp_47476, h_step_hyp_12420, aeval_X]
      · have hnm : n < m := by omega
        change (x l').coeff (n + 1) = φ (if h : n < m then IsMvpolyPolyPrimeLtPred6 (F := F) p f m n l' else 0)
        simp only [hnm, ↓reduceDIte]
        rw [← h_step_hyp_4032, ih n (by omega) hnm l']
    · rw [map_zero]
  have hL := deriv_coeff_eq_of_witt_mvpoly_lem p (IsAbelianHeightsLePred24 p K L) x
  have h_prod_mem_hyp_4 : ∀ l, φ ((eval₂ (IsAbelianHeightsLePred24 p K (WittSubspaceNs940.mvpolyPolyDef_128 F s m))
      (fun l' => MatrixLinearNs62.mvpoly_poly_eq_lem_4 k (wittMvpolyPolyDef_64 (K := K) p m (IsMvpolyPolyPrimeLtPred6 (F := F) p f m) l')) (f l)).coeff (k + 1)) =
      (eval₂ (IsAbelianHeightsLePred24 p K L) (fun l' => MatrixLinearNs62.mvpoly_poly_eq_lem_4 k (x l')) (f l)).coeff (k + 1) := by
    intro l
    rw [← WittVector.map_coeff, eval₂_comp_left]
    congr 2
    · exact RingHom.ext mvpoly_poly_coeff_eq_lem_106
    · funext l'
      exact (h_step_hyp_48690 l').symm
  have matrix_eq_zero_lem_168 : ∀ l l', (eval₂ (IsAbelianHeightsLePred24 p K L) x (pderiv l' (f l))).coeff 0 = polynomial_rings_eq_lem_1186 (mvpolyPolyMatrixDef_120 p f l l') :=
    fun l l' => witt_coeff_eq_of_mvpoly_lem p x _
  have artin_galois_eq_lem_3756 : ∀ l, y (l, ⟨k, hk⟩) -
      (eval₂ (IsAbelianHeightsLePred24 p K L) (fun l' => MatrixLinearNs62.mvpoly_poly_eq_lem_4 k (x l')) (f l)).coeff (k + 1) =
      ∑ l', polynomial_rings_eq_lem_1186 (mvpolyPolyMatrixDef_120 p f l l') ^ p ^ (k + 1) * (x l').coeff (k + 1) := by
    intro l
    have h := hL (f l) k
    simp only [matrix_eq_zero_lem_168] at h
    change (eval₂ (IsAbelianHeightsLePred24 p K L) x (f l)).coeff (k + 1) - _ = _
    rw [h]
    ring
  have h_dvd_hyp_154 : ((mvpolyPolyMatrixDef_120 p f).adjugate.map polynomial_rings_eq_lem_1186) * ((mvpolyPolyMatrixDef_120 p f).map polynomial_rings_eq_lem_1186) = polynomial_rings_eq_lem_1186 (mvpolyPolyMatrixDef_120 p f).det • 1 := by
    have h := congrArg (RingHom.mapMatrix polynomial_rings_eq_lem_1186) (Matrix.adjugate_mul (mvpolyPolyMatrixDef_120 p f))
    rw [map_mul] at h
    refine h.trans ?_
    ext a b
    by_cases hab : a = b <;> simp [hab]
  rw [witt_subspace_prop_of_witt_mvpoly_lem_80, wittMvpolyDef, map_sum]
  have h_abs_hyp_36 : ∀ l, φ (C (wittMvpolyPolyDef_70 p f k i l) * (mvpolyPolyDef_290 m k l -
      (eval₂ (IsAbelianHeightsLePred24 p K (WittSubspaceNs940.mvpolyPolyDef_128 F s m))
        (fun l' => MatrixLinearNs62.mvpoly_poly_eq_lem_4 k (wittMvpolyPolyDef_64 (K := K) p m (IsMvpolyPolyPrimeLtPred6 (F := F) p f m) l'))
        (f l)).coeff (k + 1))) =
      ((polynomial_rings_eq_lem_1186 (mvpolyPolyMatrixDef_120 p f).det)⁻¹ * ((mvpolyPolyMatrixDef_120 p f).adjugate.map polynomial_rings_eq_lem_1186) i l) ^ p ^ (k + 1) *
        ∑ l', ((mvpolyPolyMatrixDef_120 p f).map polynomial_rings_eq_lem_1186) l l' ^ p ^ (k + 1) * (x l').coeff (k + 1) := by
    intro l
    rw [map_mul, map_sub, h_prod_mem_hyp_4, h_step_hyp_47476, mvpolyPolyDef_290]
    simp only [hk, ↓reduceDIte]
    rw [h_step_hyp_15812, artin_galois_eq_lem_3756, wittMvpolyPolyDef_70, map_pow, map_mul, map_inv₀, h_step_hyp_12420, h_step_hyp_12420]
    rfl
  simp only [h_abs_hyp_36]
  exact sum_eq_of_matrix_lem_144 p (k + 1) _ hΔ _ _ h_dvd_hyp_154 _ i

def schemeDef_232 (s : ℕ) : Fin s → WittVector p (MvPolynomial (Fin s × ℕ) K) :=
  fun l => WittVector.mk p fun n => X (l, n)

theorem witt_subspace_prop_of_witt_mvpoly_lem_68 (f : Fin s → MvPolynomial (Fin s) (WittVector p K))
    (hΔ : (mvpolyPolyMatrixDef_120 p f).det ≠ 0) (m : ℕ) (k : ℕ) (hk : k < m) (i : Fin s) :
    letI U := MvPolynomial (Fin s × ℕ) K
    letI F := FractionRing (MvPolynomial (Fin s) K)
    letI L := FractionRing U
    letI ι₀ : MvPolynomial (Fin s) K →+* L :=
      (algebraMap U L).comp (rename fun l : Fin s => (l, 0)).toRingHom
    ∃ hι : Function.Injective ι₀,
      eval₂ (IsFractionRing.lift hι) (fun v : Fin s × Fin m =>
          algebraMap U L ((WittSubspaceNs940.wittMvpolyPolyDef_6 p K (schemeDef_232 p s) (f v.1)).coeff (v.2 + 1)))
        (IsMvpolyPolyPrimeLtPred6 (F := F) p f m k i) = algebraMap U L (X (i, k + 1)) := by
  classical
  have h_eq_hyp_9790 : Function.Injective (rename fun l : Fin s => ((l, 0) : Fin s × ℕ) :
      MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin s × ℕ) K) :=
    rename_injective _ fun a b h => by simpa using congrArg Prod.fst h
  have hι : Function.Injective ((algebraMap (MvPolynomial (Fin s × ℕ) K)
      (FractionRing (MvPolynomial (Fin s × ℕ) K))).comp
      (rename fun l : Fin s => ((l, 0) : Fin s × ℕ)).toRingHom) :=
    (IsFractionRing.injective _ _).comp h_eq_hyp_9790
  refine ⟨hι, ?_⟩
  set U := MvPolynomial (Fin s × ℕ) K
  set L := FractionRing U
  let abelianHeightsDef_238 : Fin s → WittVector p L := fun l => WittVector.map (algebraMap U L) (schemeDef_232 p s l)
  have hx0 : ∀ l, (abelianHeightsDef_238 l).coeff 0 = algebraMap U L (X (l, 0)) := fun l => by
    simp [abelianHeightsDef_238, schemeDef_232, WittVector.map_coeff]
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ a : MvPolynomial (Fin s) K, aeval (fun l => (abelianHeightsDef_238 l).coeff 0) a =
      algebraMap U L (rename (fun l : Fin s => ((l, 0) : Fin s × ℕ)) a) := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C r => rw [aeval_C, rename_C, IsScalarTower.algebraMap_apply K U L]; rfl
    | add a b ha hb => simp [ha, hb]
    | mul_X a l ha =>
      simp only [map_mul, aeval_X, rename_X]
      rw [ha, hx0]
  have h_step_hyp_12420 : ∀ a : MvPolynomial (Fin s) K,
      IsFractionRing.lift hι (algebraMap _ (FractionRing (MvPolynomial (Fin s) K)) a) =
      aeval (fun l => (abelianHeightsDef_238 l).coeff 0) a := by
    intro a
    rw [IsFractionRing.lift_algebraMap, matrix_linear_eq_of_mvpoly_poly_lem_12]
    rfl
  have h_step_hyp_55418 : aeval (fun l => (abelianHeightsDef_238 l).coeff 0) (mvpolyPolyMatrixDef_120 p f).det ≠ 0 := by
    rw [← h_step_hyp_12420]
    exact fun h => hΔ ((injective_iff_map_eq_zero
      (algebraMap _ (FractionRing (MvPolynomial (Fin s) K)))).1
      (IsFractionRing.injective _ _) _ ((map_eq_zero _).1 h))
  have hy : (fun v : Fin s × Fin m =>
      algebraMap U L ((WittSubspaceNs940.wittMvpolyPolyDef_6 p K (schemeDef_232 p s) (f v.1)).coeff (v.2 + 1)))
      = fun v => (WittSubspaceNs940.wittMvpolyPolyDef_6 p K abelianHeightsDef_238 (f v.1)).coeff (v.2 + 1) := by
    funext v
    change _ = (WittSubspaceNs940.wittMvpolyPolyDef_6 p K
        (fun l => WittVector.map ((IsScalarTower.toAlgHom K U L : U →ₐ[K] L) :
      U →+* L) (schemeDef_232 p s l)) (f v.1)).coeff _
    rw [← witt_eq_of_mvpoly_lem_50, WittVector.map_coeff]
    rfl
  rw [hy, witt_subspace_lt_of_witt_mvpoly_lem p f _ abelianHeightsDef_238 h_step_hyp_12420 h_step_hyp_55418 m k hk i]
  change (WittVector.map (algebraMap U L) (schemeDef_232 p s i)).coeff (k + 1) = _
  rw [WittVector.map_coeff]
  rfl

end Universal

end ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138.WittSubspaceUniversalNs
