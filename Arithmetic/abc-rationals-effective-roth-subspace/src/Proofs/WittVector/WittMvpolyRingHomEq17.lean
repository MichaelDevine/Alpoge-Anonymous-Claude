import Proofs.WittVector.WittMvpolyRingHomLe2
import Proofs.MvPolynomial.MvpolySubmodulePrime15
import Proofs.WittVector.WittPrimeFinset3
import Proofs.Derivation.DerivationMvpolyRingHom7

noncomputable section

namespace aux_sym_4781.AuxNs3761

open MvPolynomial aux_sym_6310

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

section Ball

variable {S : Type} [CommRing S] {Φ : aux_sym_6440 S} {α m : ℕ}

private theorem aux_sym_8870 (w : WittVector p S) :
    WittVector.teichmuller p (w.coeff 0) + aux_decl_783 p 0 (fun k => w.coeff (k + 1)) = w := by
  ext n
  rw [WittVector.coeff_add_of_disjoint]
  · rcases n with _ | n
    · simp [coeff_eq_lem_55]
    · rw [WittVector.teichmuller_coeff_pos _ _ _ n.succ_pos, aux_sym_1673, zero_add]
  · rintro (_ | n)
    · exact Or.inr (coeff_eq_lem_55 _ _)
    · exact Or.inl (WittVector.teichmuller_coeff_pos _ _ _ n.succ_pos)

private theorem coeff_sum_mem_of_witt_lem_2 (hΦ : Monotone Φ.F) {ι : Type} (t : Finset ι)
    (c : ι → WittVector p S) {γ τ : ℤ} {j : ℕ} (hj : j ≤ m)
    (h : ∀ i ∈ t, AuxNs3116 p Φ α γ m (c i)) (hc : ∀ i ∈ t, (c i).coeff j ∈ Φ.F τ)
    (hτ : (γ - α + α * j) * (p : ℤ) ^ j ≤ τ) : (∑ i ∈ t, c i).coeff j ∈ Φ.F τ := by
  simpa using add_mem (hΦ hτ (AuxNs3116.coeff_sum_mem_of_witt_lem hΦ t c h hj)) (sum_mem hc)

private theorem mvpoly_eval_of_witt_lem [CharP S p] (hΦ : Monotone Φ.F) {Λ σ : Type} [CommRing Λ]
    [Fintype σ] (c : Λ →+* WittVector p S) (hc : ∀ x, AuxNs3116 p Φ α 0 m (c x)) {κ δ g : ℕ}
    {a h : σ → WittVector p S} (ha : ∀ i, AuxNs3116 p Φ α κ m (a i))
    (hh : ∀ i, AuxNs3116 p Φ α (-(δ : ℤ)) m (h i)) (P : MvPolynomial σ Λ) (hP : P.totalDegree ≤ g) :
    AuxNs3116 p Φ α ((κ * g : ℕ) : ℤ) m (eval₂ c a P) ∧
      AuxNs3116 p Φ α ((κ * g : ℕ) - 2 * (δ : ℤ)) m
        (eval₂ c (a + h) P - eval₂ c a P - ∑ i, eval₂ c a (pderiv i P) * h i) := by
  simp only [← aux_iff_lem_874 (p := p) hΦ] at *
  exact mvpoly_eval_mem_of_ring_hom_lem c _ κ δ g a h P (aux_mono_lem_69 hΦ) hc
    (fun i => ⟨ha i, hh i⟩) hP

end Ball

section AuxNs5434

variable {R : Type} [CommRing R] [Algebra K R] {s H m g : ℕ} {Φ : aux_sym_8528.FinrankSubmoduleStruct K R s
    H} {y : R}
  {ξ : Fin s → R}

private theorem coeff_mem_lem_64 [CharP (aux_sym_8528.mvpolyDef_24 R s m) p] (E :
    aux_sym_8528.AuxNs5180 p K Φ g y ξ) {α : ℕ}
    (hα : 8 * g ≤ α) {Ψ : aux_sym_6440 (aux_sym_8528.mvpolyDef_24 R s m)} (hΨ : Monotone Ψ.F)
    (h_step_45121 : ∀ (D : ℕ) r, r ∈ Φ.space D → C r ∈ Ψ.F D)
    (h_step_31809 : ∀ v : Fin s × Fin m,
      X v ∈ Ψ.F ((α * ((v.2 : ℕ) + 1) - auxDef_8027 g E.i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
    {j : ℕ} (hj : j < m)
    (ih : ∀ k < j, auxDef_3198 p m E k ∈ Ψ.F ((α * (k + 1) - 3 * g : ℤ) * (p : ℤ) ^ (k + 1))) :
    (aux_sym_8528.wittMvpolyEvalDef_6 p K (aux_sym_3654 p m y ξ j (auxDef_3198 p m E)) E.P).coeff (j + 1) ∈
      Ψ.F ((α * (j + 1) - 5 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
  classical
  set z := aux_sym_3654 p m y ξ j (auxDef_3198 p m E)
  set a : Option (Fin s) → WittVector p (aux_sym_8528.mvpolyDef_24 R s m) :=
    fun o => WittVector.teichmuller p ((z o).coeff 0) with h_step_6211
  set h : Option (Fin s) → WittVector p (aux_sym_8528.mvpolyDef_24 R s m) :=
    fun o => aux_decl_783 p 0 (fun k => (z o).coeff (k + 1)) with h_step_20419
  have hz : z = a + h := funext fun o => (aux_sym_8870 (z o)).symm
  have h_step_18726 : ∀ o, (z o).coeff 0 = C (o.elim y ξ) := by rintro (_ | i) <;> rfl
  have hα' : (8 * g : ℤ) ≤ α := by exact_mod_cast hα
  set τ : ℤ := (α * (j + 1) - 5 * g : ℤ) * (p : ℤ) ^ (j + 1)
  have hle : ∀ x : ℤ, x ≤ α * (j + 1) - 5 * g → x * (p : ℤ) ^ (j + 1) ≤ τ :=
    fun x hx => mul_le_mul_of_nonneg_right hx (by positivity)
  have hjm : j + 1 ≤ m := hj
  have hc : ∀ α' x, AuxNs3116 p Ψ α' 0 m (aux_sym_2745 p K (aux_sym_8528.mvpolyDef_24 R s m) x) := by
    intro α' x k _
    rw [aux_sym_2745, WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    exact hΨ (by positivity) (h_step_45121 0 _ (alg_hom_mem_lem_48 Φ _))
  have ha : ∀ α' o, AuxNs3116 p Ψ α' ((1 : ℕ) : ℤ) m (a o) := by
    rintro α' o (_ | k) _
    · simp only [h_step_6211, WittVector.teichmuller_coeff_zero, h_step_18726]
      have : o.elim y ξ ∈ Φ.space 1 := by rcases o with _ | i; exacts [E.mem.1, E.mem.2.1 i]
      simpa using h_step_45121 1 _ this
    · rw [h_step_6211, WittVector.teichmuller_coeff_pos _ _ _ k.succ_pos]; exact zero_mem _
  have hh : ∀ o, AuxNs3116 p Ψ α (-((3 * g : ℕ) : ℤ)) m (h o) := by
    rintro o (_ | k) hk
    · exact zero_mem _
    rw [h_step_20419, aux_sym_1673]
    rcases o with _ | i
    · change aux_sym_6673 j (auxDef_3198 p m E) k ∈ _
      by_cases hkj : k < j
      · rw [aux_sym_6673, ite_eq_left hkj]; exact hΨ (le_of_eq (by push_cast; ring)) (ih k hkj)
      · rw [aux_sym_6673, ite_eq_right hkj]; exact zero_mem _
    · change aux_sym_6673 j (aux_sym_2296 m R i) k ∈ _
      by_cases hkj : k < j
      · rw [aux_sym_6673, ite_eq_left hkj, aux_sym_2296, dite_eq_left (by omega)]
        refine hΨ ?_ (h_step_31809 (i, ⟨k, by omega⟩))
        have : (3 * g : ℤ) ≤ auxDef_8027 g E.i₀ i := by
          unfold auxDef_8027; split_ifs <;> push_cast <;> omega
        push_cast
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      · rw [aux_sym_6673, ite_eq_right hkj]; exact zero_mem _
  have h_step_10693 : ∀ o, (h o).coeff (j + 1) = 0 := by
    rintro (_ | i) <;> simp [h_step_20419, aux_sym_1673, z, aux_sym_3654, aux_sym_6673]
  have h_step_38128 : E.P.totalDegree ≤ g := E.mvpoly_fld.le
  have aux_sym_8921 : ∀ o, (pderiv o E.P).totalDegree ≤ g :=
    fun o => (aux_sym_6705 o E.P).trans h_step_38128
  have hI : ∀ Q : MvPolynomial (Option (Fin s)) (WittVector p K), Q.totalDegree ≤ g →
      aux_sym_3264 Ψ (g : ℤ) m (aux_sym_8528.wittMvpolyEvalDef_6 p K a Q) := by
    intro Q hQ k hk
    have := (mvpoly_eval_of_witt_lem hΨ (α := 0) (aux_sym_2745 p K (aux_sym_8528.mvpolyDef_24 R s m)) (hc 0) (κ := 1)
        (δ := 0)
      (h := 0) (ha 0) (fun _ => AuxNs3116.aux_sym_256) Q hQ).1 k hk
    simpa [aux_sym_8528.wittMvpolyEvalDef_6] using this
  have h_step_10330 : (aux_sym_8528.wittMvpolyEvalDef_6 p K a E.P).coeff 0 = 0 := by
    rw [coeff_eq_of_witt_mvpoly_lem (IsScalarTower.toAlgHom K R (aux_sym_8528.mvpolyDef_24 R s m)) a
        (fun o => o.elim y ξ)
      (fun o => by simp [h_step_6211, h_step_18726, MvPolynomial.algebraMap_eq]) E.P, E.aux_sym_8031, map_zero]
  have hPa : AuxNs3116 p Ψ α ((g : ℤ) - α) m (aux_sym_8528.wittMvpolyEvalDef_6 p K a E.P) :=
    AuxNs3116.of_coeff_lem_21 hΨ (hI _ h_step_38128) h_step_10330
  set b : Option (Fin s) → WittVector p (aux_sym_8528.mvpolyDef_24 R s m) :=
      fun o => aux_sym_8528.wittMvpolyEvalDef_6 p K a (pderiv o E.P)
  set tb : Option (Fin s) → WittVector p (aux_sym_8528.mvpolyDef_24 R s m) :=
    fun o => WittVector.teichmuller p ((b o).coeff 0) with h_step_47781
  set vb : Option (Fin s) → WittVector p (aux_sym_8528.mvpolyDef_24 R s m) :=
    fun o => aux_decl_783 p 0 (fun k => (b o).coeff (k + 1)) with h_step_35139
  have aux_sym_8993 : ∀ o, AuxNs3116 p Ψ α (g : ℤ) m (tb o) := by
    refine fun o => AuxNs3116.aux_lem_9899 hΨ ?_
    rintro (_ | k) hk
    · simpa [h_step_47781] using hI _ (aux_sym_8921 o) 0 (Nat.zero_le _)
    · rw [h_step_47781, WittVector.teichmuller_coeff_pos _ _ _ k.succ_pos]; exact zero_mem _
  have hvb : ∀ o, AuxNs3116 p Ψ α ((g : ℤ) - α) m (vb o) := by
    refine fun o => AuxNs3116.of_coeff_lem_21 hΨ ?_ (coeff_eq_lem_55 _ _)
    rintro (_ | k) hk
    · rw [h_step_35139, coeff_eq_lem_55]; exact zero_mem _
    · rw [h_step_35139, aux_sym_1673]; exact hI _ (aux_sym_8921 o) (k + 1) hk
  set rem := eval₂ (aux_sym_2745 p K (aux_sym_8528.mvpolyDef_24 R s m)) (a + h) E.P - eval₂ (aux_sym_2745 p K
      (aux_sym_8528.mvpolyDef_24 R s m)) a E.P -
    ∑ o, eval₂ (aux_sym_2745 p K (aux_sym_8528.mvpolyDef_24 R s m)) a (pderiv o E.P) * h o
  have hR : AuxNs3116 p Ψ α ((1 * g : ℕ) - 2 * ((3 * g : ℕ) : ℤ)) m rem :=
    (mvpoly_eval_of_witt_lem hΨ (aux_sym_2745 p K (aux_sym_8528.mvpolyDef_24 R s m)) (hc α) (ha α) hh E.P h_step_38128).2
  have hsplit : aux_sym_8528.wittMvpolyEvalDef_6 p K z E.P = aux_sym_8528.wittMvpolyEvalDef_6 p K a E.P + ∑ o, tb o * h o + ∑ o,
      vb o * h o + rem := by
    have e : ∀ o, eval₂ (aux_sym_2745 p K (aux_sym_8528.mvpolyDef_24 R s m)) a (pderiv o E.P) * h o = tb o * h
        o + vb o * h o :=
      fun o => by rw [← add_mul]; exact congrArg (· * h o) (aux_sym_8870 (b o)).symm
    simp only [rem, e, Finset.sum_add_distrib, hz, aux_sym_8528.wittMvpolyEvalDef_6]
    abel
  have h2 : AuxNs3116 p Ψ α ((g : ℤ) + -((3 * g : ℕ) : ℤ)) m (∑ o, tb o * h o) :=
    AuxNs3116.aux_sym_39 hΨ fun o _ => (aux_sym_8993 o).mul hΨ (hh o)
  have h3 : AuxNs3116 p Ψ α ((g : ℤ) - α + -((3 * g : ℕ) : ℤ)) m (∑ o, vb o * h o) :=
    AuxNs3116.aux_sym_39 hΨ fun o _ => (hvb o).mul hΨ (hh o)
  have c2 : (∑ o, tb o * h o).coeff (j + 1) ∈ Ψ.F τ := by
    refine coeff_sum_mem_of_witt_lem_2 hΨ _ _ hjm (fun o _ => (aux_sym_8993 o).mul hΨ (hh o)) (fun o _ => ?_)
      (hle _ (by push_cast; linarith))
    rw [h_step_47781, witt_coeff_eq_lem_31, h_step_10693, mul_zero]; exact zero_mem _
  have aux_sym_10146 : (∑ o, vb o * h o).coeff (j + 1) ∈ Ψ.F τ :=
    hΨ (hle _ (by push_cast; linarith)) (h3 (j + 1) hjm)
  rw [hsplit]
  have := coeff_sum_mem_of_witt_lem_2 hΨ (Finset.univ : Finset (Fin 4))
    ![aux_sym_8528.wittMvpolyEvalDef_6 p K a E.P, ∑ o, tb o * h o, ∑ o, vb o * h o, rem] (γ := (g : ℤ)) hjm
    (by
      intro i _
      fin_cases i
      · exact hPa.mono hΨ (by linarith)
      · exact h2.mono hΨ (by push_cast; linarith)
      · exact h3.mono hΨ (by push_cast; linarith)
      · exact hR.mono hΨ (by push_cast; linarith))
    (by
      intro i _
      fin_cases i
      · exact hΨ (hle _ (by push_cast; linarith)) (hPa (j + 1) hjm)
      · exact c2
      · exact aux_sym_10146
      · exact hΨ (hle _ (by push_cast; linarith)) (hR (j + 1) hjm))
    (hle _ (by push_cast; linarith))
  simpa [Fin.sum_univ_four, add_assoc] using this

private theorem aux_mem_lem_1345 [CharP (aux_sym_8528.mvpolyDef_24 R s m) p] (E : aux_sym_8528.AuxNs5180 p K
    Φ g y ξ) {α : ℕ}
    (hα : 8 * g ≤ α) {Ψ : aux_sym_6440 (aux_sym_8528.mvpolyDef_24 R s m)} (hΨ : Monotone Ψ.F)
    (h_step_45121 : ∀ (D : ℕ) r, r ∈ Φ.space D → C r ∈ Ψ.F D)
    (h_step_31809 : ∀ v : Fin s × Fin m,
      X v ∈ Ψ.F ((α * ((v.2 : ℕ) + 1) - auxDef_8027 g E.i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
    (hg : 0 < g) (j : ℕ) (hj : j < m) :
    C (E.mvpolyOptionDef_17 ^ p ^ (j + 1)) * auxDef_3198 p m E j ∈
        Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) ∧
      auxDef_3198 p m E j ∈ Ψ.F ((α * (j + 1) - 3 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
  induction j using Nat.strong_induction_on with
  | _ j IH =>
  have hT := coeff_mem_lem_64 E hα hΨ h_step_45121 h_step_31809 hj fun k hk => (IH k hk (by omega)).2
  have aux_sym_8119 : ∀ o, mvpolyDef_165 p E o ∈ Φ.space (g - 1) := fun o =>
    Φ.mono (by have := aux_sym_6705 o E.P; have := E.mvpoly_fld; omega)
      (mvpoly_mem_of_witt_lem Φ p (by rintro (_ | i); exacts [E.mem.1, E.mem.2.1 i]) _)
  have hw : -E.u' ∈ Φ.space 1 := neg_mem E.mem.2.2.2
  have h_step_19339 : E.mvpolyOptionDef_17 * E.u = -E.u' := by
    have := E.mvpoly_option_fld
    simp only [aux_sym_8528.AuxNs5180.mvpolyOptionDef_17]
    linear_combination (-E.u') * this
  set q := p ^ (j + 1) with h_step_34025
  set S := ∑ i, C (mvpolyDef_165 p E (some i) ^ q) * aux_sym_2296 m R i j
  set T := (aux_sym_8528.wittMvpolyEvalDef_6 p K (aux_sym_3654 p m y ξ j (auxDef_3198 p m E)) E.P).coeff (j + 1)
  have key : C (E.mvpolyOptionDef_17 ^ q) * auxDef_3198 p m E j = -(C ((-E.u') ^ q) * S + C ((-E.u') ^
      q) * T) := by
    rw [aux_eq_lem_4222, coeffSumDef_9, ← h_step_19339, mul_pow, map_mul]; ring
  have hS : C ((-E.u') ^ q) * S ∈ Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
    rw [Finset.mul_sum]
    refine sum_mem fun i _ => ?_
    rw [← mul_assoc, ← map_mul, ← mul_pow, aux_sym_2296, dite_eq_left hj]
    by_cases hi : i = E.i₀
    · subst hi
      have h1 : -E.u' * mvpolyDef_165 p E (some E.i₀) = -1 := by
        have := E.h_step_50482; simp only [mvpolyDef_165]; linear_combination -this
      rw [h1]
      refine hΨ (le_of_eq ?_) (Ψ.mul (h_step_45121 _ _ (aux_mem_lem_2779 Φ (neg_mem Φ.one_mem) q)) (h_step_31809 _))
      simp [auxDef_8027]
    · have hC := h_step_45121 _ _ (aux_mem_lem_2779 Φ
        (Φ.mono (show 1 + (g - 1) ≤ 4 * g by omega) (Φ.mul_mem hw (aux_sym_8119 (some i)))) q)
      refine hΨ (le_of_eq ?_) (Ψ.mul hC (h_step_31809 _))
      simp only [auxDef_8027, ite_eq_right hi, h_step_34025]; push_cast; ring
  have h_step_73 : C ((-E.u') ^ q) * T ∈ Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
    refine hΨ ?_ (Ψ.mul (h_step_45121 _ _ (aux_mem_lem_2779 Φ hw q)) hT)
    have hg' : (1 : ℤ) ≤ g := by exact_mod_cast hg
    have hq : (0 : ℤ) ≤ (p : ℤ) ^ (j + 1) := by positivity
    rw [h_step_34025]; push_cast; nlinarith
  have h1 : C (E.mvpolyOptionDef_17 ^ q) * auxDef_3198 p m E j ∈
      Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
    rw [key]; exact neg_mem (add_mem hS h_step_73)
  refine ⟨h1, ?_⟩
  have e : auxDef_3198 p m E j = C (E.mvpolyOptionDef_6 ^ q) * (C (E.mvpolyOptionDef_17 ^ q) * auxDef_3198 p
      m E j) := by
    rw [← mul_assoc, ← map_mul, ← mul_pow, aux_eq_lem_6484, one_pow, map_one, one_mul]
  rw [e]
  refine hΨ (le_of_eq ?_) (Ψ.mul (h_step_45121 _ _ (aux_mem_lem_2779 Φ (aux_mem_lem_2201 E hg) q)) h1)
  rw [h_step_34025]; push_cast; ring

end AuxNs5434

theorem witt_alg_hom_eq_zero_lem {s g H m : ℕ} {R : Type} [CommRing R] [Algebra K R] {Φ :
    aux_sym_8528.FinrankSubmoduleStruct K R s H}
    {y : R} {ξ : Fin s → R} (E : aux_sym_8528.AuxNs5180 p K Φ g y ξ) (hg : 0 < g) :
    ∃ η : Fin m → aux_sym_8528.mvpolyDef_24 R s m,
      (∀ α ≥ 8 * g, ∀ j : Fin m, coeffDef_2 p K Φ g α E.i₀
        ((α * ((j : ℕ) + 1) - 4 * g : ℤ) * (p : ℤ) ^ ((j : ℕ) + 1))
        (C (E.mvpolyOptionDef_17 ^ p ^ ((j : ℕ) + 1)) * η j)) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (Y : WittVector p A)
        (x : Fin s → WittVector p A), Y.coeff 0 = f y → (∀ i, (x i).coeff 0 = f (ξ i)) →
        (∀ j ≤ m, (aux_sym_8528.wittMvpolyEvalDef_6 p K (fun o : Option (Fin s) => o.elim Y x) E.P).coeff j = 0) →
        ∀ j : Fin m, Y.coeff ((j : ℕ) + 1) =
          eval₂ f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) (η j) := by
  refine ⟨fun j => auxDef_3198 p m E j, fun α hα j => ?_, fun A _ _ f Y x hY hx hP j =>
    coeff_eval_le_of_witt_lem E f Y x hY hx hP (j + 1) j.isLt j (Nat.lt_succ_self _)⟩
  rw [← aux_iff_lem_230]
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton (aux_sym_8528.mvpolyDef_24 R s m) :=
      ⟨fun a b => by ext; exact Subsingleton.elim _ _⟩
    rw [Subsingleton.elim (C _ * _) 0]
    exact zero_mem _
  have : CharP (aux_sym_8528.mvpolyDef_24 R s m) p := charP_of_injective_algebraMap' K p
  exact (aux_mem_lem_1345 E hα (aux_mono_lem_30 Φ m g α E.i₀) (aux_mem_lem_1399 Φ m g α E.i₀)
    (aux_mem_lem_2746 Φ m g α E.i₀) hg j j.isLt).1

end aux_sym_4781.AuxNs3761
