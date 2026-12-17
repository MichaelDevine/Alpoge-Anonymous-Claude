import Proofs.WittVector.WittMvpolyMatrix61
import Proofs.WittVector.WittMvpolyFinset3
import Proofs.WittVector.WittPrimeFinset3
import Proofs.WittVector.WittMvpolyIdealMem

section

noncomputable section

namespace aux_sym_4781.aux_sym_9190.AuxNs896.AuxNs2144

open MvPolynomial aux_sym_6310 aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_9190.AuxNs351
  aux_sym_9190.AuxNs351.AuxNs702

section AuxNs1114

variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p] {s : ℕ}

def aux_decl_876 (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) :
    Matrix (Fin s) (Fin s) (MvPolynomial (Fin s) K) :=
  Matrix.of fun i l => (pderiv l (f i)).map (WittVector.constantCoeff (p := p) (R := K))

variable {F : Type} [Field F] [Algebra (MvPolynomial (Fin s) K) F] [Algebra K F]
  [IsScalarTower K (MvPolynomial (Fin s) K) F]

def auxDef_2734 (m k : ℕ) (l : Fin s) : aux_sym_8528.mvpolyDef_24 F s m := if h : k < m then X (l, ⟨k, h⟩)
    else 0

def wittMvpolyAlgHomDef_6 (m : ℕ) (e : ℕ → Fin s → aux_sym_8528.mvpolyDef_24 F s m) (l : Fin s) : WittVector p
    (aux_sym_8528.mvpolyDef_24 F s m) :=
  aux_sym_8528.wittDef p (C (algebraMap _ F (X l : MvPolynomial (Fin s) K)))
      fun k : Fin m => e k l

def wittMvpolyMatrixDef_14 (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (k : ℕ) (i l : Fin s) : F :=
  ((algebraMap _ F (aux_decl_876 p f).det)⁻¹ * algebraMap _ F ((aux_decl_876 p f).adjugate i l)) ^ p ^ (k + 1)

def wittMvpolyCoeffDef (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (m : ℕ)
    (e : ℕ → Fin s → aux_sym_8528.mvpolyDef_24 F s m) (k : ℕ) (i : Fin s) : aux_sym_8528.mvpolyDef_24 F
        s m :=
  ∑ l, C (wittMvpolyMatrixDef_14 p f k i l) * (auxDef_2734 m k l -
    (eval₂ (aux_sym_2745 p K (aux_sym_8528.mvpolyDef_24 F s m))
        (fun l' => AuxNs199.aux_sym_79 k (wittMvpolyAlgHomDef_6 (K := K) p m e l')) (f l)).coeff (k + 1))

def wittMvpolyDef_7 (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (m : ℕ) : ℕ → Fin s →
    aux_sym_8528.mvpolyDef_24 F s m :=
  AuxNs351.AuxNs702.auxDef_10403 (wittMvpolyCoeffDef p f m)

omit [Fact p.Prime] [CharP K p] [Algebra K F] [IsScalarTower K (MvPolynomial (Fin s) K) F] in
theorem aux_eq_lem_3082 (m : ℕ) {e e' : ℕ → Fin s → aux_sym_8528.mvpolyDef_24 F s m} {k : ℕ}
    (h : ∀ n < k, e n = e' n) (l : Fin s) :
    AuxNs199.aux_sym_79 k (wittMvpolyAlgHomDef_6 (K := K) p m e l) = AuxNs199.aux_sym_79 k (wittMvpolyAlgHomDef_6 (K := K) p m e' l) := by
  refine WittVector.ext fun n => ?_
  rw [AuxNs351.AuxNs702.coeff_le_of_witt_lem, AuxNs351.AuxNs702.coeff_le_of_witt_lem]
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
theorem eq_of_witt_mvpoly_lem_6 (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (m k : ℕ) :
    wittMvpolyDef_7 (F := F) p f m k = wittMvpolyCoeffDef p f m (wittMvpolyDef_7 p f m) k := by
  unfold wittMvpolyDef_7
  refine AuxNs351.AuxNs702.aux_eq_lem_10471 _ (fun e e' k h => ?_) k
  unfold wittMvpolyCoeffDef
  have ht : (fun l' => AuxNs199.aux_sym_79 k (wittMvpolyAlgHomDef_6 (K := K) p m e l')) =
      fun l' => AuxNs199.aux_sym_79 k (wittMvpolyAlgHomDef_6 (K := K) p m e' l') :=
    funext (aux_eq_lem_3082 p m h)
  rw [ht]

omit [CharP K p] in
theorem aux_sym_7679 {S : Type} [CommRing S] [CharP S p] [Algebra K S] (Ψ : aux_sym_6440 S)
    (h_step_24514 : Monotone Ψ.F) (hc : ∀ r : K, algebraMap K S r ∈ Ψ.F 0) (κ α β g : ℕ)
    (P : MvPolynomial (Fin s) (WittVector p K)) (hP : P.totalDegree ≤ g)
    (b : Fin s → WittVector p S)
    (j : ℕ) (aux_sym_989 : ∀ l, (b l).coeff 0 ∈ Ψ.F κ)
    (hb : ∀ l n, 1 ≤ n → n ≤ j → (b l).coeff n ∈ Ψ.F ((α * n - β : ℤ) * (p : ℤ) ^ n))
    (hbz : ∀ l n, j < n → (b l).coeff n = 0) (μ : ℤ) (h1 : (κ * g : ℤ) ≤ μ)
    (h2 : (κ * g - α + α * (j + 1) : ℤ) ≤ μ) (h3 : (κ * g - 2 * β + α * (j + 1) : ℤ) ≤ μ) :
    (eval₂ (aux_sym_2745 p K S) b P).coeff (j + 1) ∈ Ψ.F (μ * (p : ℤ) ^ (j + 1)) := by
  classical
  have ball : ∀ a : ℕ, ∃ Φ : aux_sym_6440 (WittVector p S), Monotone Φ.F ∧
      ∀ γ w, w ∈ Φ.F γ ↔ AuxNs3116 p Ψ a γ (j + 1) w := fun a =>
    ⟨wittDef_3 p h_step_24514 a (j + 1), aux_mono_lem_69 h_step_24514, fun _ _ => aux_iff_lem_874 h_step_24514⟩
  obtain ⟨Ψ₁, h_step_34692, h_step_48360⟩ := ball α
  obtain ⟨h_step_15726, h_step_43897, h_step_19190⟩ := ball 0
  have hp : (0 : ℤ) ≤ (p : ℤ) := Int.natCast_nonneg p
  have h_step_48682 : ∀ (γ : ℤ) w, aux_sym_3264 Ψ γ (j + 1) w → w ∈ Ψ₁.F γ :=
    fun γ w h => (h_step_48360 γ w).2 (AuxNs3116.aux_lem_9899 h_step_24514 h)
  have h_step_40518 : ∀ (γ : ℤ) w, aux_sym_3264 Ψ γ (j + 1) w → w ∈ h_step_15726.F γ :=
    fun γ w h => (h_step_19190 γ w).2 (AuxNs3116.aux_lem_9899 h_step_24514 h)
  have shift : ∀ (γ : ℤ) w, aux_sym_3264 Ψ γ (j + 1) w → w.coeff 0 = 0 → w ∈ Ψ₁.F (γ - α) :=
    fun γ w h h0 => (h_step_48360 _ w).2 (AuxNs3116.of_coeff_lem_21 h_step_24514 h h0)
  have h_step_3454 : ∀ (γ : ℤ) w, w ∈ h_step_15726.F γ → aux_sym_3264 Ψ γ (j + 1) w := fun γ w h k hk => by
    simpa using (h_step_19190 γ w).1 h k hk
  have h_step_42930 : ∀ (γ : ℤ) (t : S), t ∈ Ψ.F γ → aux_sym_3264 Ψ γ (j + 1) (WittVector.teichmuller p t) := by
    intro γ t ht k _
    rcases k with _ | k
    · simpa using ht
    · simp
  have hcst : ∀ r : WittVector p K, aux_sym_3264 Ψ 0 (j + 1) (aux_sym_2745 p K S r) := by
    intro r k _
    rw [zero_mul, aux_sym_2745, WittVector.map_coeff]
    exact hc _
  set c := aux_sym_2745 p K S with h_step_12036
  have hc₁ : ∀ r, c r ∈ Ψ₁.F 0 := fun r => h_step_48682 0 _ (hcst r)
  have hc₀ : ∀ r, c r ∈ h_step_15726.F 0 := fun r => h_step_40518 0 _ (hcst r)
  obtain ⟨a, ha⟩ : ∃ a : Fin s → WittVector p S,
      ∀ o, a o = WittVector.teichmuller p ((b o).coeff 0) := ⟨_, fun _ => rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : Fin s → WittVector p S, ∀ o,
      h o = WittVector.mk p fun k => if k = 0 then 0 else (b o).coeff k := ⟨_, fun _ => rfl⟩
  have h_step_29263 : ∀ o, b o = a o + h o := by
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
    rw [ha]; exact h_step_48682 _ _ (h_step_42930 _ _ (aux_sym_989 o))
  have ha₀ : ∀ o, a o ∈ h_step_15726.F ((κ : ℕ) : ℤ) := fun o => by
    rw [ha]; exact h_step_40518 _ _ (h_step_42930 _ _ (aux_sym_989 o))
  have hh₁ : ∀ o, h o ∈ Ψ₁.F (-((β : ℕ) : ℤ)) := by
    intro o
    refine (h_step_48360 _ _).2 fun k _ => ?_
    rw [hh]
    simp only [WittVector.coeff_mk]
    split_ifs with aux_sym_6142
    · exact zero_mem _
    · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
      by_cases hnj : n + 1 ≤ j
      · convert hb o (n + 1) (by omega) hnj using 2
        push_cast; ring
      · rw [hbz o (n + 1) (by omega)]
        exact zero_mem _
  obtain ⟨hPa, h_step_1963⟩ := mvpoly_eval_mem_of_ring_hom_lem c Ψ₁ κ β g a h P h_step_34692 hc₁
    (fun o => ⟨ha₁ o, hh₁ o⟩) hP
  have h_step_52584 : ∀ Q : MvPolynomial (Fin s) (WittVector p K), Q.totalDegree ≤ g →
      eval₂ c a Q ∈ h_step_15726.F ((κ * g : ℕ) : ℤ) := fun Q hQ =>
    (mvpoly_eval_mem_of_ring_hom_lem c h_step_15726 κ 0 g a 0 Q
      h_step_43897 hc₀ (fun o => ⟨ha₀ o, by simp⟩) hQ).1
  obtain ⟨tt, h_step_36891⟩ : ∃ tt : Fin s → WittVector p S, ∀ o,
      tt o = WittVector.teichmuller p ((eval₂ c a (pderiv o P)).coeff 0) := ⟨_, fun _ => rfl⟩
  have h_step_24241 : ∀ o, (pderiv o P).totalDegree ≤ g :=
      fun o => (AuxNs351.AuxNs702.aux_sym_6705 o P).trans hP
  have h_step_19390 : ∀ o, aux_sym_3264 Ψ ((κ * g : ℕ) : ℤ) (j + 1) (tt o) := fun o => by
    rw [h_step_36891]; exact h_step_42930 _ _ (by simpa using h_step_3454 _ _ (h_step_52584 _ (h_step_24241 o)) 0 (Nat.zero_le _))
  have hd : ∀ o, eval₂ c a (pderiv o P) - tt o ∈ Ψ₁.F (((κ * g : ℕ) : ℤ) - α) := by
    intro o
    refine shift _ _ (h_step_3454 _ _ (sub_mem (h_step_52584 _ (h_step_24241 o)) (h_step_40518 _ _ (h_step_19390 o)))) ?_
    change WittVector.constantCoeff (p := p) (eval₂ c a (pderiv o P) - tt o) = 0
    rw [map_sub, h_step_36891]
    exact sub_eq_zero.2 rfl
  obtain ⟨aux_sym_2433, hp1, hp2, hp3, h_step_24319⟩ : ∃ aux_sym_2433 : Bool × Option (Fin s) → WittVector p S,
      aux_sym_2433 (false, none) = eval₂ c a P ∧
      aux_sym_2433 (true, none) = eval₂ c (a + h) P - eval₂ c a P - ∑ o, eval₂ c a (pderiv o P) * h o ∧
      (∀ o, aux_sym_2433 (false, some o) = tt o * h o) ∧
      (∀ o, aux_sym_2433 (true, some o) = (eval₂ c a (pderiv o P) - tt o) * h o) :=
    ⟨fun x => Option.elim x.2
      (cond x.1 (eval₂ c (a + h) P - eval₂ c a P - ∑ o, eval₂ c a (pderiv o P) * h o)
        (eval₂ c a P))
      (fun o => cond x.1 ((eval₂ c a (pderiv o P) - tt o) * h o) (tt o * h o)),
      rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  have hsum : eval₂ c (a + h) P = ∑ x, aux_sym_2433 x := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_option (fun aux_sym_2701 => aux_sym_2433 (true, aux_sym_2701)),
      Fintype.sum_option (fun aux_sym_2701 => aux_sym_2433 (false, aux_sym_2701)), hp1, hp2]
    simp only [hp3, h_step_24319]
    have e1 : ∑ o, eval₂ c a (pderiv o P) * h o =
        ∑ o, tt o * h o + ∑ o, (eval₂ c a (pderiv o P) - tt o) * h o := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun o _ => by ring
    linear_combination e1
  have h_step_21145 : (((κ * g : ℕ) : ℤ)) = (κ * g : ℤ) := by push_cast; ring
  have h_step_45916 : (0 : ℤ) ≤ β := Int.natCast_nonneg β
  have hα0 : (0 : ℤ) ≤ α := Int.natCast_nonneg α
  have hball : ∀ x ∈ (Finset.univ : Finset (Bool × Option (Fin s))),
      aux_sym_4781.AuxNs3116 p Ψ α ((κ * g : ℕ) : ℤ) (j + 1) (aux_sym_2433 x) := by
    rintro ⟨_ | _, _ | o⟩ _
    · rw [hp1]; exact (h_step_48360 _ _).1 hPa
    · rw [hp3]
      exact (h_step_48360 _ _).1 (h_step_34692 (by linarith) (Ψ₁.mul (h_step_48682 _ _ (h_step_19390 o)) (hh₁ o)))
    · rw [hp2]; exact (h_step_48360 _ _).1 (h_step_34692 (by linarith) h_step_1963)
    · rw [h_step_24319]; exact (h_step_48360 _ _).1 (h_step_34692 (by linarith) (Ψ₁.mul (hd o) (hh₁ o)))
  have h_step_6688 := AuxNs3116.coeff_sum_mem_of_witt_lem h_step_24514 Finset.univ aux_sym_2433 hball le_rfl
  have aux_sym_5807 : ∀ (γ : ℤ) w, w ∈ Ψ₁.F γ → γ + α * ((j + 1 : ℕ) : ℤ) ≤ μ →
      w.coeff (j + 1) ∈ Ψ.F (μ * (p : ℤ) ^ (j + 1)) := by
    intro γ w hw hγ
    exact h_step_24514 (mul_le_mul_of_nonneg_right hγ (pow_nonneg hp _)) ((h_step_48360 γ w).1 hw (j + 1) le_rfl)
  have h_step_36023 : ∀ x, (aux_sym_2433 x).coeff (j + 1) ∈ Ψ.F (μ * (p : ℤ) ^ (j + 1)) := by
    rintro ⟨_ | _, _ | o⟩
    · rw [hp1]
      have h0 := h_step_3454 _ _ (h_step_52584 P hP) (j + 1) le_rfl
      exact h_step_24514 (mul_le_mul_of_nonneg_right (by rw [h_step_21145]; exact h1) (pow_nonneg hp _)) h0
    · rw [hp3, h_step_36891, aux_sym_6310.witt_coeff_eq_lem_31, hh]
      simp [hbz o (j + 1) (by omega)]
    · rw [hp2]; exact aux_sym_5807 _ _ h_step_1963 (by push_cast at h3 ⊢; linarith)
    · rw [h_step_24319]; exact aux_sym_5807 _ _ (Ψ₁.mul (hd o) (hh₁ o)) (by push_cast at h2 ⊢; linarith)
  have hle : (((κ * g : ℕ) : ℤ) - α + α * ((j + 1 : ℕ) : ℤ)) * (p : ℤ) ^ (j + 1) ≤
      μ * (p : ℤ) ^ (j + 1) :=
    mul_le_mul_of_nonneg_right (by push_cast at h2 ⊢; linarith) (pow_nonneg hp _)
  have h_step_38792 : (∑ x, aux_sym_2433 x).coeff (j + 1) - ∑ x, (aux_sym_2433 x).coeff (j + 1) +
      ∑ x, (aux_sym_2433 x).coeff (j + 1) ∈ Ψ.F (μ * (p : ℤ) ^ (j + 1)) :=
    add_mem (h_step_24514 hle h_step_6688) (sum_mem fun x _ => h_step_36023 x)
  rw [sub_add_cancel] at h_step_38792
  rw [show b = a + h from funext h_step_29263, hsum]
  exact h_step_38792

omit [CharP K p] [IsScalarTower K (MvPolynomial (Fin s) K) F] in
theorem lt_of_witt_mvpoly_lem (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (g : ℕ)
    (hf : ∀ i, (f i).totalDegree ≤ g) (m : ℕ) [CharP (aux_sym_8528.mvpolyDef_24 F s m) p] (Ψ : aux_sym_6440
        (aux_sym_8528.mvpolyDef_24 F s m))
    (h_step_24514 : Monotone Ψ.F) (hc : ∀ r : K, algebraMap K (aux_sym_8528.mvpolyDef_24 F s m) r ∈ Ψ.F 0) (κ α
        β τ : ℕ)
    (h0 : ∀ l, C (algebraMap _ F (X l : MvPolynomial (Fin s) K)) ∈ Ψ.F κ)
    (hM : ∀ k i l, C (wittMvpolyMatrixDef_14 p f k i l) ∈ Ψ.F (τ * (p : ℤ) ^ (k + 1)))
    (hY : ∀ k l, k < m → auxDef_2734 m k l ∈ Ψ.F ((α * (k + 1) - β - τ : ℤ) * (p : ℤ) ^ (k + 1)))
    (hα : κ * g + β + τ ≤ α) (hβ : κ * g + τ ≤ β) :
    ∀ k < m, ∀ i, wittMvpolyDef_7 p f m k i ∈ Ψ.F ((α * (k + 1) - β : ℤ) * (p : ℤ) ^ (k + 1)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk i
  have h_step_13146 : (κ * g + β + τ : ℤ) ≤ α := by exact_mod_cast hα
  have h_step_4118 : (κ * g + τ : ℤ) ≤ β := by exact_mod_cast hβ
  have aux_sym_6142 : (0 : ℤ) ≤ k := Int.natCast_nonneg k
  have hα0 : (0 : ℤ) ≤ α := Int.natCast_nonneg α
  rw [eq_of_witt_mvpoly_lem_6, wittMvpolyCoeffDef]
  have hsplit : ((α * (k + 1) - β : ℤ)) * (p : ℤ) ^ (k + 1) =
      (τ : ℤ) * (p : ℤ) ^ (k + 1) + (α * (k + 1) - β - τ : ℤ) * (p : ℤ) ^ (k + 1) := by ring
  rw [hsplit]
  refine sum_mem fun l _ => Ψ.mul (hM k i l) (sub_mem (hY k l hk) ?_)
  refine aux_sym_7679 p Ψ h_step_24514 hc κ α β g (f l) (hf l) _ k ?_ ?_ ?_ _ ?_ ?_ ?_
  · intro l'
    rw [AuxNs351.AuxNs702.coeff_le_of_witt_lem, ite_eq_left_of_eq_true _ _ (eq_true (Nat.zero_le k))]
    exact h0 l'
  · intro l' n hn1 hnk
    rw [AuxNs351.AuxNs702.coeff_le_of_witt_lem, ite_eq_left_of_eq_true _ _ (eq_true hnk)]
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have h_step_46523 : n' < m := by omega
    have e : (wittMvpolyAlgHomDef_6 (K := K) p m (wittMvpolyDef_7 (F := F) p f m) l').coeff (n' + 1) =
        wittMvpolyDef_7 (F := F) p f m n' l' := by
      change (if h : n' < m then wittMvpolyDef_7 p f m ((⟨n', h⟩ : Fin m) : ℕ) l' else 0) = _
      simp only [h_step_46523, dite_true]
    rw [e]
    convert ih n' (by omega) h_step_46523 l' using 2
    push_cast
    ring
  · intro l' n hn
    rw [AuxNs351.AuxNs702.coeff_le_of_witt_lem, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  · nlinarith
  · linarith
  · linarith

end AuxNs1114

section Universal

variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p] {s : ℕ}

omit [CharP K p] in
theorem witt_coeff_of_mvpoly_lem {A σ : Type} [CommRing A] [Algebra K A] (x : σ → WittVector p A)
    (P : MvPolynomial σ (WittVector p K)) :
    (aux_sym_8528.wittMvpolyRingHomDef p K x P).coeff 0 =
      aeval (fun l => (x l).coeff 0) (P.map (WittVector.constantCoeff (p := p) (R := K))) := by
  change WittVector.constantCoeff (p := p) (eval₂ (WittVector.map (algebraMap K A)) x P) = _
  rw [eval₂_comp_left, aeval_def, eval₂_map]
  congr 1

omit [CharP K p] in
theorem witt_of_mvpoly_alg_hom_lem {A B σ : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (ψ : A →ₐ[K] B) (x : σ → WittVector p A) (P : MvPolynomial σ (WittVector p K)) :
    WittVector.map (ψ : A →+* B) (aux_sym_8528.wittMvpolyRingHomDef p K x P) =
      aux_sym_8528.wittMvpolyRingHomDef p K (fun l => WittVector.map (ψ : A →+* B) (x l)) P := by
  change WittVector.map _ (eval₂ _ x P) = eval₂ _ _ P
  rw [eval₂_comp_left]
  congr 1
  refine RingHom.ext fun r => WittVector.ext fun n => ?_
  simp [WittVector.map_coeff]

theorem sum_eq_of_matrix_lem_38 {L : Type} [Field L] [CharP L p] (n : ℕ) (d : L) (hd : d ≠ 0)
    (A J : Matrix (Fin s) (Fin s) L) (h_step_37372 : A * J = d • 1) (z : Fin s → L) (i : Fin s) :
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
    rw [e1, e2, h_step_37372, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs
    · rw [mul_one, inv_mul_cancel₀ hd, one_pow]
    · rw [mul_zero, mul_zero, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  calc ∑ l, (d⁻¹ * A i l) ^ p ^ n * ∑ l', J l l' ^ p ^ n * z l'
      = ∑ l', (∑ l, (d⁻¹ * A i l) ^ p ^ n * J l l' ^ p ^ n) * z l' := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = z i := by simp [key]

theorem coeff_eval_lt_of_witt_lem (f : Fin s → MvPolynomial (Fin s) (WittVector p K))
    {F : Type} [Field F] [Algebra (MvPolynomial (Fin s) K) F] [Algebra K F]
    [IsScalarTower K (MvPolynomial (Fin s) K) F]
    {L : Type} [Field L] [Algebra K L] (h_step_37119 : F →+* L) (x : Fin s → WittVector p L)
    (h_step_10959 : ∀ a : MvPolynomial (Fin s) K, h_step_37119 (algebraMap _ F a) = aeval (fun l => (x l).coeff 0) a)
    (hΔ : aeval (fun l => (x l).coeff 0) (aux_decl_876 p f).det ≠ 0) (m : ℕ) :
    ∀ k < m, ∀ i, eval₂ h_step_37119
        (fun v : Fin s × Fin m => (aux_sym_8528.wittMvpolyRingHomDef p K x (f v.1)).coeff (v.2 + 1))
      (wittMvpolyDef_7 (F := F) p f m k i) = (x i).coeff (k + 1) := by
  classical
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  set y : Fin s × Fin m → L := fun v => (aux_sym_8528.wittMvpolyRingHomDef p K x (f v.1)).coeff (v.2 + 1) with hy
  set φ : aux_sym_8528.mvpolyDef_24 F s m →+* L := eval₂Hom h_step_37119 y with hφ
  have h_step_3547 : ∀ Q, eval₂ h_step_37119 y Q = φ Q := fun Q => rfl
  have h_step_41970 : ∀ r, φ (C r) = h_step_37119 r := fun r => eval₂_C _ _ _
  have h_step_13949 : ∀ v, φ (X v) = y v := fun v => eval₂_X _ _ _
  have h_step_15997 : ∀ r : K, h_step_37119 (algebraMap K F r) = algebraMap K L r := by
    intro r
    rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin s) K) F, h_step_10959,
      MvPolynomial.algebraMap_eq, aeval_C]
  have aux_sym_5060 : ∀ w : WittVector p K, WittVector.map φ (aux_sym_2745 p K (aux_sym_8528.mvpolyDef_24 F s m) w) =
      aux_sym_2745 p K L w := by
    intro w
    refine WittVector.ext fun n => ?_
    rw [aux_sym_2745, aux_sym_2745, WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff,
      MvPolynomial.algebraMap_apply, h_step_41970, h_step_15997]
  set aux_sym_2052 : MvPolynomial (Fin s) K →+* L := (aeval fun l => (x l).coeff 0).toRingHom with h_step_43690
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk i
  rw [h_step_3547]
  have h_step_43093 : ∀ l', AuxNs199.aux_sym_79 k (x l') =
      WittVector.map φ (AuxNs199.aux_sym_79 k (wittMvpolyAlgHomDef_6 (K := K) p m (wittMvpolyDef_7 (F := F) p f m) l')) := by
    intro l'
    refine WittVector.ext fun n => ?_
    rw [WittVector.map_coeff, AuxNs351.AuxNs702.coeff_le_of_witt_lem, AuxNs351.AuxNs702.coeff_le_of_witt_lem]
    split_ifs with hn
    · rcases n with _ | n
      · change (x l').coeff 0 = φ (C (algebraMap _ F (X l' : MvPolynomial (Fin s) K)))
        rw [h_step_41970, h_step_10959, aeval_X]
      · have hnm : n < m := by omega
        change (x l').coeff (n + 1) = φ (if h : n < m then wittMvpolyDef_7 (F := F) p f m n l' else 0)
        simp only [hnm, ↓reduceDIte]
        rw [← h_step_3547, ih n (by omega) hnm l']
    · rw [map_zero]
  have hL := mvpoly_coeff_of_witt_lem p (aux_sym_2745 p K L) x
  have h_step_12352 : ∀ l, φ ((eval₂ (aux_sym_2745 p K (aux_sym_8528.mvpolyDef_24 F s m))
      (fun l' => AuxNs199.aux_sym_79 k (wittMvpolyAlgHomDef_6 (K := K) p m (wittMvpolyDef_7 (F := F) p f m) l')) (f l)).coeff (k + 1)) =
      (eval₂ (aux_sym_2745 p K L) (fun l' => AuxNs199.aux_sym_79 k (x l')) (f l)).coeff (k + 1) := by
    intro l
    rw [← WittVector.map_coeff, eval₂_comp_left]
    congr 2
    · exact RingHom.ext aux_sym_5060
    · funext l'
      exact (h_step_43093 l').symm
  have aux_sym_5952 : ∀ l l', (eval₂ (aux_sym_2745 p K L) x (pderiv l' (f l))).coeff 0 = aux_sym_2052 (aux_decl_876 p f l l') :=
    fun l l' => witt_coeff_of_mvpoly_lem p x _
  have aux_sym_4173 : ∀ l, y (l, ⟨k, hk⟩) -
      (eval₂ (aux_sym_2745 p K L) (fun l' => AuxNs199.aux_sym_79 k (x l')) (f l)).coeff (k + 1) =
      ∑ l', aux_sym_2052 (aux_decl_876 p f l l') ^ p ^ (k + 1) * (x l').coeff (k + 1) := by
    intro l
    have h := hL (f l) k
    simp only [aux_sym_5952] at h
    change (eval₂ (aux_sym_2745 p K L) x (f l)).coeff (k + 1) - _ = _
    rw [h]
    ring
  have h_step_37372 : ((aux_decl_876 p f).adjugate.map aux_sym_2052) * ((aux_decl_876 p f).map aux_sym_2052) = aux_sym_2052 (aux_decl_876 p f).det • 1 := by
    have h := congrArg (RingHom.mapMatrix aux_sym_2052) (Matrix.adjugate_mul (aux_decl_876 p f))
    rw [map_mul] at h
    refine h.trans ?_
    ext a b
    by_cases hab : a = b <;> simp [hab]
  rw [eq_of_witt_mvpoly_lem_6, wittMvpolyCoeffDef, map_sum]
  have h_step_12338 : ∀ l, φ (C (wittMvpolyMatrixDef_14 p f k i l) * (auxDef_2734 m k l -
      (eval₂ (aux_sym_2745 p K (aux_sym_8528.mvpolyDef_24 F s m))
        (fun l' => AuxNs199.aux_sym_79 k (wittMvpolyAlgHomDef_6 (K := K) p m (wittMvpolyDef_7 (F := F) p f m) l'))
        (f l)).coeff (k + 1))) =
      ((aux_sym_2052 (aux_decl_876 p f).det)⁻¹ * ((aux_decl_876 p f).adjugate.map aux_sym_2052) i l) ^ p ^ (k + 1) *
        ∑ l', ((aux_decl_876 p f).map aux_sym_2052) l l' ^ p ^ (k + 1) * (x l').coeff (k + 1) := by
    intro l
    rw [map_mul, map_sub, h_step_12352, h_step_41970, auxDef_2734]
    simp only [hk, ↓reduceDIte]
    rw [h_step_13949, aux_sym_4173, wittMvpolyMatrixDef_14, map_pow, map_mul, map_inv₀, h_step_10959, h_step_10959]
    rfl
  simp only [h_step_12338]
  exact sum_eq_of_matrix_lem_38 p (k + 1) _ hΔ _ _ h_step_37372 _ i

def aux_decl_903 (s : ℕ) : Fin s → WittVector p (MvPolynomial (Fin s × ℕ) K) :=
  fun l => WittVector.mk p fun n => X (l, n)

theorem of_witt_mvpoly_lem_18 (f : Fin s → MvPolynomial (Fin s) (WittVector p K))
    (hΔ : (aux_decl_876 p f).det ≠ 0) (m : ℕ) (k : ℕ) (hk : k < m) (i : Fin s) :
    letI U := MvPolynomial (Fin s × ℕ) K
    letI F := FractionRing (MvPolynomial (Fin s) K)
    letI L := FractionRing U
    letI ι₀ : MvPolynomial (Fin s) K →+* L :=
      (algebraMap U L).comp (rename fun l : Fin s => (l, 0)).toRingHom
    ∃ hι : Function.Injective ι₀,
      eval₂ (IsFractionRing.lift hι) (fun v : Fin s × Fin m =>
          algebraMap U L ((aux_sym_8528.wittMvpolyRingHomDef p K (aux_decl_903 p s) (f v.1)).coeff (v.2 + 1)))
        (wittMvpolyDef_7 (F := F) p f m k i) = algebraMap U L (X (i, k + 1)) := by
  classical
  have h_step_55918 : Function.Injective (rename fun l : Fin s => ((l, 0) : Fin s × ℕ) :
      MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin s × ℕ) K) :=
    rename_injective _ fun a b h => by simpa using congrArg Prod.fst h
  have hι : Function.Injective ((algebraMap (MvPolynomial (Fin s × ℕ) K)
      (FractionRing (MvPolynomial (Fin s × ℕ) K))).comp
      (rename fun l : Fin s => ((l, 0) : Fin s × ℕ)).toRingHom) :=
    (IsFractionRing.injective _ _).comp h_step_55918
  refine ⟨hι, ?_⟩
  set U := MvPolynomial (Fin s × ℕ) K
  set L := FractionRing U
  let aux_sym_2846 : Fin s → WittVector p L := fun l => WittVector.map (algebraMap U L) (aux_decl_903 p s l)
  have hx0 : ∀ l, (aux_sym_2846 l).coeff 0 = algebraMap U L (X (l, 0)) := fun l => by
    simp [aux_sym_2846, aux_decl_903, WittVector.map_coeff]
  have aux_sym_398 : ∀ a : MvPolynomial (Fin s) K, aeval (fun l => (aux_sym_2846 l).coeff 0) a =
      algebraMap U L (rename (fun l : Fin s => ((l, 0) : Fin s × ℕ)) a) := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C r => rw [aeval_C, rename_C, IsScalarTower.algebraMap_apply K U L]; rfl
    | add a b ha hb => simp [ha, hb]
    | mul_X a l ha =>
      simp only [map_mul, aeval_X, rename_X]
      rw [ha, hx0]
  have h_step_10959 : ∀ a : MvPolynomial (Fin s) K,
      IsFractionRing.lift hι (algebraMap _ (FractionRing (MvPolynomial (Fin s) K)) a) =
      aeval (fun l => (aux_sym_2846 l).coeff 0) a := by
    intro a
    rw [IsFractionRing.lift_algebraMap, aux_sym_398]
    rfl
  have h_step_49070 : aeval (fun l => (aux_sym_2846 l).coeff 0) (aux_decl_876 p f).det ≠ 0 := by
    rw [← h_step_10959]
    exact fun h => hΔ ((injective_iff_map_eq_zero
      (algebraMap _ (FractionRing (MvPolynomial (Fin s) K)))).1
      (IsFractionRing.injective _ _) _ ((map_eq_zero _).1 h))
  have hy : (fun v : Fin s × Fin m =>
      algebraMap U L ((aux_sym_8528.wittMvpolyRingHomDef p K (aux_decl_903 p s) (f v.1)).coeff (v.2 + 1)))
      = fun v => (aux_sym_8528.wittMvpolyRingHomDef p K aux_sym_2846 (f v.1)).coeff (v.2 + 1) := by
    funext v
    change _ = (aux_sym_8528.wittMvpolyRingHomDef p K
        (fun l => WittVector.map ((IsScalarTower.toAlgHom K U L : U →ₐ[K] L) :
      U →+* L) (aux_decl_903 p s l)) (f v.1)).coeff _
    rw [← witt_of_mvpoly_alg_hom_lem, WittVector.map_coeff]
    rfl
  rw [hy, coeff_eval_lt_of_witt_lem p f _ aux_sym_2846 h_step_10959 h_step_49070 m k hk i]
  change (WittVector.map (algebraMap U L) (aux_decl_903 p s i)).coeff (k + 1) = _
  rw [WittVector.map_coeff]
  rfl

end Universal

end aux_sym_4781.aux_sym_9190.AuxNs896.AuxNs2144
