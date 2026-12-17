module
public import Proofs.WittVector.WittMvpolyFinrank

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_10678.AuxNs27

namespace AuxNs702

open MvPolynomial aux_sym_6310

section h_step_22373

def auxDef_10403 {S : Type} [Zero S] (step : (ℕ → S) → ℕ → S) (j : ℕ) : S :=
  step (fun k => if _h : k < j then auxDef_10403 step k else 0) j
termination_by j

theorem aux_eq_lem_10471 {S : Type} [Zero S] (step : (ℕ → S) → ℕ → S)
    (aux_sym_5024 : ∀ e e' j, (∀ k < j, e k = e' k) → step e j = step e' j) (j : ℕ) :
    auxDef_10403 step j = step (auxDef_10403 step) j := by
  rw [auxDef_10403]
  exact aux_sym_5024 _ _ _ fun k hk => by simp [hk]

end h_step_22373

section Degree

variable {K : Type} [Field K] {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}

theorem aux_mem_lem_2779 (Φ : AuxNs6552 K R s H) {x : R} {a : ℕ} (hx : x ∈ Φ.F a) (n : ℕ) :
    x ^ n ∈ Φ.F (n * a) := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih => rw [pow_succ, add_mul, one_mul]; exact Φ.mul ih hx

theorem eval_mem_of_mvpoly_ring_hom_lem_4 (Φ : AuxNs6552 K R s H) {Λ σ : Type} [CommRing Λ] (c : Λ →+* R)
    (hc : ∀ r, c r ∈ Φ.F 0) (x : σ → R) (hx : ∀ v, x v ∈ Φ.F 1) {Q : MvPolynomial σ Λ} {d : ℕ}
    (hQ : Q.totalDegree ≤ d) : eval₂ c x Q ∈ Φ.F d := by
  classical
  rw [eval₂_eq]
  refine Submodule.sum_mem _ fun b hb => ?_
  have aux_sym_8200 : ∀ t : Finset σ, ∏ v ∈ t, x v ^ b v ∈ Φ.F (∑ v ∈ t, b v) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using Φ.one
    | insert v t aux_sym_6589 ih =>
      rw [Finset.prod_insert aux_sym_6589, Finset.sum_insert aux_sym_6589]
      simpa using Φ.mul (aux_mem_lem_2779 Φ (hx v) (b v)) ih
  have hle : ∑ v ∈ b.support, b v ≤ d := (le_totalDegree hb).trans hQ
  exact Φ.mono hle (by simpa using Φ.mul (hc (Q.coeff b)) (aux_sym_8200 b.support))

theorem aux_sym_6705 {σ Λ : Type} [CommRing Λ] (i : σ) (Q : MvPolynomial σ Λ) :
    (pderiv i Q).totalDegree ≤ Q.totalDegree := by
  classical
  conv_lhs => rw [Q.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree hb))
  have e := tsub_add_cancel_of_le (tsub_le_self : b - Finsupp.single i 1 ≤ b)
  conv_rhs => rw [← e]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  exact Nat.le_add_left _ _

end Degree

section Basic

theorem coeff_eq_of_witt_mvpoly_lem (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {R : Type} [CommRing R]
    [Algebra K R] {A σ : Type} [CommRing A] [Algebra K A] (f : R →ₐ[K] A)
    (b : σ → WittVector p A) (x : σ → R) (hb : ∀ v, (b v).coeff 0 = f (x v))
    (Q : MvPolynomial σ (WittVector p K)) : (aux_sym_1036 p K b Q).coeff 0 = f (aux_sym_8264 p K x Q) := by
  change WittVector.constantCoeff (eval₂ (aux_sym_2745 p K A) b Q) = f.toRingHom (eval₂ _ x Q)
  rw [eval₂_comp_left, eval₂_comp_left]
  congr 1
  · ext r
    show (WittVector.map (algebraMap K A) r).coeff 0 = f (algebraMap K R (r.coeff 0))
    rw [WittVector.map_coeff, AlgHom.commutes]
  · funext v
    exact hb v

theorem coeff_le_of_witt_lem {p : ℕ} {S : Type} [CommRing S] (j n : ℕ) (a : WittVector p S) :
    (AuxNs199.aux_sym_79 j a).coeff n = if n ≤ j then a.coeff n else 0 := rfl

end Basic

section Witt

variable (p : ℕ) {K : Type} [Field K] {R : Type} [CommRing R] [Algebra K R]

variable {s : ℕ}

def aux_sym_3654 (y : R) (ξ : Fin s → R) (m : ℕ) (e : ℕ → aux_sym_7179 R s m) (o : Option (Fin s)) :
    WittVector p (aux_sym_7179 R s m) :=
  o.elim (aux_sym_317 p (C y) fun k : Fin m => e k) fun i => aux_sym_317 p (C (ξ i)) fun k => X (i, k)

theorem coeff_eq_of_option_lem_2 (y : R) (ξ : Fin s → R) (m : ℕ) (e : ℕ → aux_sym_7179 R s m) (o : Option (Fin s)) :
    (aux_sym_3654 p y ξ m e o).coeff 0 = C (o.elim y ξ) := by
  rcases o with _ | i <;> rfl

theorem coeff_eq_lem_79 (y : R) (ξ : Fin s → R) {m : ℕ} (e : ℕ → aux_sym_7179 R s m) {n : ℕ}
    (hn : n < m) : (aux_sym_3654 p y ξ m e none).coeff (n + 1) = e n := by
  show (if h : n < m then e (⟨n, h⟩ : Fin m) else 0) = e n
  simp [hn]

theorem coeff_eq_lem_189 (y : R) (ξ : Fin s → R) {m : ℕ} (e : ℕ → aux_sym_7179 R s m) (i : Fin s)
    {n : ℕ} (hn : n < m) : (aux_sym_3654 p y ξ m e (some i)).coeff (n + 1) = X (i, ⟨n, hn⟩) := by
  show (if h : n < m then (X (i, ⟨n, h⟩) : aux_sym_7179 R s m) else 0) = _
  simp [hn]

theorem eq_of_option_lem_94 (y : R) (ξ : Fin s → R) {m : ℕ} {e e' : ℕ → aux_sym_7179 R s m} {j : ℕ}
    (h : ∀ k < j, e k = e' k) (o : Option (Fin s)) :
    AuxNs199.aux_sym_79 j (aux_sym_3654 p y ξ m e o) = AuxNs199.aux_sym_79 j (aux_sym_3654 p y ξ m e' o) := by
  rcases o with _ | i
  · refine WittVector.ext fun n => ?_
    rw [coeff_le_of_witt_lem, coeff_le_of_witt_lem]
    split_ifs with hn
    · rcases n with _ | n
      · rfl
      · show (if h : n < m then e (⟨n, h⟩ : Fin m) else 0) =
          (if h : n < m then e' (⟨n, h⟩ : Fin m) else 0)
        split_ifs with hm
        · exact h n (by omega)
        · rfl
    · rfl
  · rfl

variable [Fact p.Prime] {H g : ℕ} {Φ : AuxNs6552 K R s H} {y : R} {ξ : Fin s → R}

def mvpolyCoeffOptionDef (E : AuxNs419 p K Φ g y ξ) (m : ℕ) (e : ℕ → aux_sym_7179 R s m) (j : ℕ) : aux_sym_7179 R s m :=
  -C (E.u ^ p ^ (j + 1)) *
    (∑ i, C (aux_sym_8264 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some i) E.P) ^ p ^ (j + 1)) *
        (aux_sym_3654 p y ξ m e (some i)).coeff (j + 1) +
      (aux_sym_1036 p K (fun o => AuxNs199.aux_sym_79 j (aux_sym_3654 p y ξ m e o)) E.P).coeff (j + 1))

def auxDef_10898 (E : AuxNs419 p K Φ g y ξ) (m : ℕ) : ℕ → aux_sym_7179 R s m :=
  auxDef_10403 (mvpolyCoeffOptionDef p E m)

theorem aux_eq_lem_10494 (E : AuxNs419 p K Φ g y ξ) (m : ℕ) (e e' : ℕ → aux_sym_7179 R s m) (j : ℕ)
    (h : ∀ k < j, e k = e' k) : mvpolyCoeffOptionDef p E m e j = mvpolyCoeffOptionDef p E m e' j := by
  unfold mvpolyCoeffOptionDef
  have ht : (fun o => AuxNs199.aux_sym_79 j (aux_sym_3654 p y ξ m e o)) = fun o => AuxNs199.aux_sym_79 j (aux_sym_3654 p y ξ m e' o) :=
    funext (eq_of_option_lem_94 p y ξ h)
  rw [ht]
  rfl

theorem aux_eq_lem_5851 (E : AuxNs419 p K Φ g y ξ) (m j : ℕ) :
    auxDef_10898 p E m j = mvpolyCoeffOptionDef p E m (auxDef_10898 p E m) j :=
  aux_eq_lem_10471 _ (aux_eq_lem_10494 p E m) j

theorem aux_sym_7679 (hW : wittFinsetCoeffDef p) (hT : mvpolyRingHomEvalDef_12) [CharP R p] (E : AuxNs419 p K Φ g y ξ)
    {α : ℕ} (hα : 8 * g ≤ α) (hg : 0 < g) {m : ℕ} (Ψ : aux_sym_6440 (aux_sym_7179 R s m)) (h_step_24514 : Monotone Ψ.F)
    (hC : ∀ (D : ℕ) r, r ∈ Φ.F D → C r ∈ Ψ.F D)
    (hX : ∀ v : Fin s × Fin m, X v ∈
      Ψ.F ((α * ((v.2 : ℕ) + 1) - auxDef_8027 g E.i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
    (e : ℕ → aux_sym_7179 R s m) {j : ℕ} (hj : j < m)
    (he : ∀ k < j, e k ∈ Ψ.F ((α * (k + 1) - 3 * g : ℤ) * (p : ℤ) ^ (k + 1))) :
    (aux_sym_1036 p K (fun o => AuxNs199.aux_sym_79 j (aux_sym_3654 p y ξ m e o)) E.P).coeff (j + 1) ∈
      Ψ.F ((α * (j + 1) - 4 * g - 1 : ℤ) * (p : ℤ) ^ (j + 1)) := by
  classical
  obtain ⟨⟨Ψ₁, h_step_34692, h_step_48360⟩, hI₁, h_step_49203⟩ := hW (aux_sym_7179 R s m) Ψ α (j + 1) h_step_24514
  obtain ⟨⟨h_step_15726, h_step_43897, h_step_19190⟩, hI₀, -⟩ := hW (aux_sym_7179 R s m) Ψ 0 (j + 1) h_step_24514
  have hp : (0 : ℤ) ≤ (p : ℤ) := Int.natCast_nonneg p
  have h_step_48682 : ∀ (γ : ℤ) w, aux_sym_3264 Ψ γ (j + 1) w → w ∈ Ψ₁.F γ := fun γ w h => (h_step_48360 γ w).2 (hI₁ γ w h).1
  have h_step_40518 : ∀ (γ : ℤ) w, aux_sym_3264 Ψ γ (j + 1) w → w ∈ h_step_15726.F γ := fun γ w h => (h_step_19190 γ w).2 (hI₀ γ w h).1
  have shift : ∀ (γ : ℤ) w, aux_sym_3264 Ψ γ (j + 1) w → w.coeff 0 = 0 → w ∈ Ψ₁.F (γ - α) :=
    fun γ w h h0 => (h_step_48360 _ w).2 ((hI₁ γ w h).2 h0)
  have h_step_3454 : ∀ (γ : ℤ) w, w ∈ h_step_15726.F γ → aux_sym_3264 Ψ γ (j + 1) w := fun γ w h k hk => by
    simpa using (h_step_19190 γ w).1 h k hk
  have h_step_42930 : ∀ (γ : ℤ) (t : aux_sym_7179 R s m), t ∈ Ψ.F γ →
      aux_sym_3264 Ψ γ (j + 1) (WittVector.teichmuller p t) := by
    intro γ t ht k _
    rcases k with _ | k
    · simpa using ht
    · simp
  have hcst : ∀ r : WittVector p K, aux_sym_3264 Ψ 0 (j + 1) (aux_sym_2745 p K (aux_sym_7179 R s m) r) := by
    intro r k _
    rw [zero_mul, aux_sym_2745, WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    have hr : algebraMap K R (r.coeff k) ∈ Φ.F 0 := by
      rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ Φ.one
    simpa using hC 0 _ hr
  have hc₁ : ∀ r, aux_sym_2745 p K (aux_sym_7179 R s m) r ∈ Ψ₁.F 0 := fun r => h_step_48682 0 _ (hcst r)
  have hc₀ : ∀ r, aux_sym_2745 p K (aux_sym_7179 R s m) r ∈ h_step_15726.F 0 := fun r => h_step_40518 0 _ (hcst r)
  obtain ⟨a, ha⟩ : ∃ a : Option (Fin s) → WittVector p (aux_sym_7179 R s m),
      ∀ o, a o = WittVector.teichmuller p (C (o.elim y ξ)) := ⟨_, fun _ => rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : Option (Fin s) → WittVector p (aux_sym_7179 R s m), ∀ o,
      h o = WittVector.mk p fun k => if k = 0 then 0 else (AuxNs199.aux_sym_79 j (aux_sym_3654 p y ξ m e o)).coeff k :=
    ⟨_, fun _ => rfl⟩
  have h_step_29263 : ∀ o, AuxNs199.aux_sym_79 j (aux_sym_3654 p y ξ m e o) = a o + h o := by
    intro o
    refine WittVector.ext fun k => ?_
    rw [WittVector.coeff_add_of_disjoint k (a o) (h o) ?_]
    · rcases k with _ | k
      · simp [ha, hh, coeff_le_of_witt_lem, coeff_eq_of_option_lem_2]
      · simp [ha, hh]
    · intro n
      rcases n with _ | n
      · right; simp [hh]
      · left; simp [ha]
  have aux_sym_9197 : ∀ o : Option (Fin s), C (o.elim y ξ) ∈ Ψ.F ((1 : ℕ) : ℤ) := by
    rintro (_ | i)
    · exact hC 1 y E.mem.1
    · exact hC 1 (ξ i) (E.mem.2.1 i)
  have ha₁ : ∀ o, a o ∈ Ψ₁.F ((1 : ℕ) : ℤ) := fun o => by
    rw [ha]; exact h_step_48682 _ _ (h_step_42930 _ _ (aux_sym_9197 o))
  have ha₀ : ∀ o, a o ∈ h_step_15726.F ((1 : ℕ) : ℤ) := fun o => by
    rw [ha]; exact h_step_40518 _ _ (h_step_42930 _ _ (aux_sym_9197 o))
  have h_step_31342 : ∀ (i : Fin s) (n : ℕ) (hn : n < m), (X (i, ⟨n, hn⟩) : aux_sym_7179 R s m) ∈
      Ψ.F ((α * (n + 1) - 3 * g : ℤ) * (p : ℤ) ^ (n + 1)) := by
    intro i n hn
    have hx := hX (i, ⟨n, hn⟩)
    dsimp only at hx
    refine h_step_24514 (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp _)) hx
    have : (3 * g : ℤ) ≤ (auxDef_8027 g E.i₀ i : ℤ) := by
      unfold auxDef_8027; split_ifs <;> push_cast <;> omega
    linarith
  have hh₁ : ∀ o, h o ∈ Ψ₁.F (-((3 * g : ℕ) : ℤ)) := by
    intro o
    refine (h_step_48360 _ _).2 fun k _ => ?_
    rw [hh]
    simp only [WittVector.coeff_mk]
    split_ifs with aux_sym_6142
    · exact zero_mem _
    · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
      rw [coeff_le_of_witt_lem]
      split_ifs with hnj
      · have hnm : n < m := by omega
        rcases o with _ | i
        · rw [coeff_eq_lem_79           p y ξ e hnm]
          convert he n (by omega) using 2
          push_cast; ring
        · rw [coeff_eq_lem_189           p y ξ e i hnm]
          convert h_step_31342 i n hnm using 2
          push_cast; ring
      · exact zero_mem _
  set c := aux_sym_2745 p K (aux_sym_7179 R s m) with h_step_12036
  have h_step_13146 : (8 * g : ℤ) ≤ α := by exact_mod_cast hα
  have h_step_25692 : (1 : ℤ) ≤ g := by exact_mod_cast hg
  have hg1 : ((g - 1 : ℕ) : ℤ) = g - 1 := by omega
  have h_step_44127 : ((1 * (g - 1) : ℕ) : ℤ) = g - 1 := by omega
  have h3g : ((3 * g : ℕ) : ℤ) = 3 * g := by push_cast; ring
  have aux_sym_8921 : E.P.totalDegree ≤ g - 1 := by have := E.deg; omega
  obtain ⟨-, h_step_1963⟩ := hT (WittVector p K) (WittVector p (aux_sym_7179 R s m)) (Option (Fin s)) c Ψ₁ 1 (3 * g)
    (g - 1) a h E.P h_step_34692 hc₁ (fun o => ⟨ha₁ o, hh₁ o⟩) aux_sym_8921
  have h_step_52584 : ∀ Q : MvPolynomial (Option (Fin s)) (WittVector p K), Q.totalDegree ≤ g - 1 →
      eval₂ c a Q ∈ h_step_15726.F ((g - 1 : ℕ) : ℤ) := by
    intro Q hQ
    have h1 := (hT (WittVector p K) (WittVector p (aux_sym_7179 R s m)) (Option (Fin s)) c h_step_15726 1 0 (g - 1) a 0 Q
      h_step_43897 hc₀ (fun o => ⟨ha₀ o, by simp⟩) hQ).1
    rwa [one_mul] at h1
  have hP0 : (eval₂ c a E.P).coeff 0 = 0 := by
    have h1 := coeff_eq_of_witt_mvpoly_lem p (IsScalarTower.toAlgHom K R (aux_sym_7179 R s m)) a (fun o => o.elim y ξ)
      (fun o => by rw [ha]; simp [MvPolynomial.algebraMap_eq]) E.P
    rw [E.zero, map_zero] at h1
    exact h1
  have hPa : eval₂ c a E.P ∈ Ψ₁.F (((g - 1 : ℕ) : ℤ) - α) :=
    shift _ _ (h_step_3454 _ _ (h_step_52584 E.P aux_sym_8921)) hP0
  obtain ⟨tt, h_step_36891⟩ : ∃ tt : Option (Fin s) → WittVector p (aux_sym_7179 R s m), ∀ o,
      tt o = WittVector.teichmuller p ((eval₂ c a (pderiv o E.P)).coeff 0) := ⟨_, fun _ => rfl⟩
  have h_step_24241 : ∀ o, (pderiv o E.P).totalDegree ≤ g - 1 := fun o =>
    (aux_sym_6705 o E.P).trans aux_sym_8921
  have h_step_19390 : ∀ o, aux_sym_3264 Ψ ((g - 1 : ℕ) : ℤ) (j + 1) (tt o) := fun o => by
    rw [h_step_36891]; exact h_step_42930 _ _ (by simpa using h_step_3454 _ _ (h_step_52584 _ (h_step_24241 o)) 0 (Nat.zero_le _))
  have hd : ∀ o, eval₂ c a (pderiv o E.P) - tt o ∈ Ψ₁.F (((g - 1 : ℕ) : ℤ) - α) := by
    intro o
    refine shift _ _ (h_step_3454 _ _ (sub_mem (h_step_52584 _ (h_step_24241 o)) (h_step_40518 _ _ (h_step_19390 o)))) ?_
    show WittVector.constantCoeff (p := p) (eval₂ c a (pderiv o E.P) - tt o) = 0
    rw [map_sub, h_step_36891]
    exact sub_eq_zero.2 rfl
  obtain ⟨aux_sym_2433, hp1, hp2, hp3, h_step_24319⟩ : ∃ aux_sym_2433 : Bool × Option (Option (Fin s)) → WittVector p (aux_sym_7179 R s m),
      aux_sym_2433 (false, none) = eval₂ c a E.P ∧
      aux_sym_2433 (true, none) = eval₂ c (a + h) E.P - eval₂ c a E.P - ∑ o, eval₂ c a (pderiv o E.P) * h o ∧
      (∀ o, aux_sym_2433 (false, some o) = tt o * h o) ∧
      (∀ o, aux_sym_2433 (true, some o) = (eval₂ c a (pderiv o E.P) - tt o) * h o) :=
    ⟨fun x => Option.elim x.2
      (cond x.1 (eval₂ c (a + h) E.P - eval₂ c a E.P - ∑ o, eval₂ c a (pderiv o E.P) * h o)
        (eval₂ c a E.P))
      (fun o => cond x.1 ((eval₂ c a (pderiv o E.P) - tt o) * h o) (tt o * h o)),
      rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  have hsum : eval₂ c (a + h) E.P = ∑ x, aux_sym_2433 x := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_option (fun aux_sym_2701 => aux_sym_2433 (true, aux_sym_2701)),
      Fintype.sum_option (fun aux_sym_2701 => aux_sym_2433 (false, aux_sym_2701)), hp1, hp2]
    simp only [hp3, h_step_24319]
    have e1 : ∑ o, eval₂ c a (pderiv o E.P) * h o =
        ∑ o, tt o * h o + ∑ o, (eval₂ c a (pderiv o E.P) - tt o) * h o := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun o _ => by ring
    linear_combination e1
  have hball : ∀ x ∈ (Finset.univ : Finset (Bool × Option (Option (Fin s)))),
      AuxNs3116 p Ψ α (-(2 * g : ℤ)) (j + 1) (aux_sym_2433 x) := by
    rintro ⟨_ | _, _ | o⟩ _
    · rw [hp1]; exact (h_step_48360 _ _).1 (h_step_34692 (by linarith) hPa)
    · rw [hp3]
      exact (h_step_48360 _ _).1 (h_step_34692 (by linarith) (Ψ₁.mul (h_step_48682 _ _ (h_step_19390 o)) (hh₁ o)))
    · rw [hp2]; exact (h_step_48360 _ _).1 (h_step_34692 (by linarith) h_step_1963)
    · rw [h_step_24319]; exact (h_step_48360 _ _).1 (h_step_34692 (by linarith) (Ψ₁.mul (hd o) (hh₁ o)))
  have h_step_6688 := h_step_49203 (-(2 * g : ℤ)) _ Finset.univ aux_sym_2433 hball (j + 1) (by omega) le_rfl
  have aux_sym_5807 : ∀ (γ : ℤ) w, w ∈ Ψ₁.F γ → γ ≤ -(4 * g : ℤ) - 1 →
      w.coeff (j + 1) ∈ Ψ.F ((α * (j + 1) - 4 * g - 1 : ℤ) * (p : ℤ) ^ (j + 1)) := by
    intro γ w hw hγ
    refine h_step_24514 (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp _)) ((h_step_48360 γ w).1 hw (j + 1) le_rfl)
    push_cast; linarith
  have h_step_36023 : ∀ x, (aux_sym_2433 x).coeff (j + 1) ∈
      Ψ.F ((α * (j + 1) - 4 * g - 1 : ℤ) * (p : ℤ) ^ (j + 1)) := by
    rintro ⟨_ | _, _ | o⟩
    · rw [hp1]; exact aux_sym_5807 _ _ hPa (by linarith)
    · rw [hp3, h_step_36891, aux_sym_6310.witt_coeff_eq_lem_31]
      simp [hh, coeff_le_of_witt_lem]
    · rw [hp2]; exact aux_sym_5807 _ _ h_step_1963 (by linarith)
    · rw [h_step_24319]; exact aux_sym_5807 _ _ (Ψ₁.mul (hd o) (hh₁ o)) (by linarith)
  have hle : ((-(2 * g : ℤ)) - α + α * ((j + 1 : ℕ) : ℤ)) * (p : ℤ) ^ (j + 1) ≤
      (α * (j + 1) - 4 * g - 1 : ℤ) * (p : ℤ) ^ (j + 1) :=
    mul_le_mul_of_nonneg_right (by push_cast; linarith) (pow_nonneg hp _)
  have h_step_38792 : (∑ x, aux_sym_2433 x).coeff (j + 1) - ∑ x, (aux_sym_2433 x).coeff (j + 1) + ∑ x, (aux_sym_2433 x).coeff (j + 1) ∈
      Ψ.F ((α * (j + 1) - 4 * g - 1 : ℤ) * (p : ℤ) ^ (j + 1)) :=
    add_mem (h_step_24514 hle h_step_6688) (sum_mem fun x _ => h_step_36023 x)
  rw [sub_add_cancel] at h_step_38792
  show (eval₂ c (fun o => AuxNs199.aux_sym_79 j (aux_sym_3654 p y ξ m e o)) E.P).coeff (j + 1) ∈ _
  rw [show (fun o => AuxNs199.aux_sym_79 j (aux_sym_3654 p y ξ m e o)) = a + h from funext h_step_29263, hsum]
  exact h_step_38792

theorem aux_mem_lem_73 (hW : wittFinsetCoeffDef p) (hT : mvpolyRingHomEvalDef_12) [CharP R p] (E : AuxNs419 p K Φ g y ξ)
    (hg : 0 < g) {α : ℕ} (hα : 8 * g ≤ α) {m : ℕ} (Ψ : aux_sym_6440 (aux_sym_7179 R s m)) (h_step_24514 : Monotone Ψ.F)
    (hC : ∀ (D : ℕ) r, r ∈ Φ.F D → C r ∈ Ψ.F D)
    (hX : ∀ v : Fin s × Fin m, X v ∈
      Ψ.F ((α * ((v.2 : ℕ) + 1) - auxDef_8027 g E.i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
    (j : ℕ) (hj : j < m) :
    C (E.M' ^ p ^ (j + 1)) * auxDef_10898 p E m j ∈
      Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  have hp : (0 : ℤ) ≤ (p : ℤ) := Int.natCast_nonneg p
  have hc0 : ∀ r, ((algebraMap K R).comp (WittVector.constantCoeff (p := p) (R := K))) r ∈ Φ.F 0 := by
    intro r
    rw [RingHom.comp_apply, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ Φ.one
  have aux_sym_2202 : ∀ o : Option (Fin s), o.elim y ξ ∈ Φ.F 1 := by
    rintro (_ | i)
    exacts [E.mem.1, E.mem.2.1 i]
  have aux_sym_8921 : E.P.totalDegree ≤ g - 1 := by have := E.deg; omega
  have h_step_28935 : ∀ o, aux_sym_8264 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv o E.P) ∈ Φ.F (g - 1) :=
    fun o => eval_mem_of_mvpoly_ring_hom_lem_4 Φ _ hc0 _ aux_sym_2202 ((aux_sym_6705 o E.P).trans aux_sym_8921)
  have hg' : 1 + (g - 1) = g := by omega
  have hM : E.M ∈ Φ.F g := by
    have := Φ.mul E.mem.2.2.1 (h_step_28935 (some E.i₀))
    rw [hg'] at this
    exact neg_mem this
  have h_step_24407 : E.M * E.M' = 1 := by
    simp only [AuxNs419.M, AuxNs419.M']
    linear_combination
      (E.u' * aux_sym_8264 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some E.i₀) E.P)) * E.hu + E.hu'
  have he : ∀ k < j, auxDef_10898 p E m k ∈ Ψ.F ((α * (k + 1) - 3 * g : ℤ) * (p : ℤ) ^ (k + 1)) := by
    intro k hk
    have h3 := Ψ.mul (hC _ _ (aux_mem_lem_2779 Φ hM (p ^ (k + 1)))) (ih k hk (by omega))
    rw [← mul_assoc, ← map_mul, ← mul_pow, h_step_24407, one_pow, map_one, one_mul] at h3
    refine h_step_24514 (le_of_eq ?_) h3
    push_cast; ring
  have hr := aux_sym_7679 p hW hT E hα hg Ψ h_step_24514 hC hX (auxDef_10898 p E m) hj he
  have h_step_2030 : E.M' ^ p ^ (j + 1) * E.u ^ p ^ (j + 1) = (-E.u') ^ p ^ (j + 1) := by
    rw [← mul_pow]
    congr 1
    simp only [AuxNs419.M']
    linear_combination (-E.u') * E.hu
  rw [aux_eq_lem_5851, mvpolyCoeffOptionDef, ← mul_assoc, mul_neg, ← map_mul, h_step_2030,
    mul_add (-C ((-E.u') ^ p ^ (j + 1))), Finset.mul_sum]
  refine add_mem (sum_mem fun i _ => ?_) ?_
  · rw [coeff_eq_lem_189 p y ξ _ i hj, neg_mul, ← mul_assoc, ← map_mul, ← mul_pow]
    refine neg_mem ?_
    have hx := hX (i, ⟨j, hj⟩)
    dsimp only at hx
    by_cases hi : i = E.i₀
    · have h1 : -E.u' * aux_sym_8264 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some i) E.P) = -1 := by
        rw [hi, neg_mul, E.hu']
      rw [h1]
      have h_step_45546 : auxDef_8027 g E.i₀ i = 4 * g := by simp [auxDef_8027, hi]
      rw [h_step_45546] at hx
      refine h_step_24514 (le_of_eq ?_) (Ψ.mul (hC _ _ (aux_mem_lem_2779 Φ (neg_mem Φ.one) (p ^ (j + 1)))) hx)
      push_cast; ring
    · have h1 : -E.u' * aux_sym_8264 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some i) E.P) ∈ Φ.F g := by
        have := Φ.mul (neg_mem E.mem.2.2.2) (h_step_28935 (some i))
        rwa [hg'] at this
      have h_step_7191 : auxDef_8027 g E.i₀ i = 8 * g := by simp [auxDef_8027, hi]
      rw [h_step_7191] at hx
      refine h_step_24514 ?_ (Ψ.mul (hC _ _ (aux_mem_lem_2779 Φ h1 (p ^ (j + 1)))) hx)
      push_cast
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ g by positivity) (pow_nonneg hp (j + 1))]
  · rw [neg_mul]
    refine neg_mem (h_step_24514 (le_of_eq ?_)
      (Ψ.mul (hC _ _ (aux_mem_lem_2779 Φ (neg_mem E.mem.2.2.2) (p ^ (j + 1)))) hr))
    push_cast; ring

theorem coeff_eval_eq_of_witt_lem_7 [CharP K p] (hL : wittMvpolyRingHomDef_7 p) (E : AuxNs419 p K Φ g y ξ) {m : ℕ} {A : Type}
    [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (Y : WittVector p A) (x : Fin s → WittVector p A)
    (hY : Y.coeff 0 = f y) (hx : ∀ i, (x i).coeff 0 = f (ξ i))
    (hrel : ∀ j ≤ m, (aux_sym_1036 p K (fun o : Option (Fin s) => o.elim Y x) E.P).coeff j = 0)
    (j : ℕ) (hj : j < m) :
    Y.coeff (j + 1) = eval₂ f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) (auxDef_10898 p E m j) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  obtain ⟨φ, hφ⟩ : ∃ φ : aux_sym_7179 R s m →+* A,
      φ = eval₂Hom f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) := ⟨_, rfl⟩
  have h_step_3547 : ∀ Q, eval₂ f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) Q = φ Q := by
    intro Q; rw [hφ, coe_eval₂Hom]
  have h_step_41970 : ∀ r, φ (C r) = f r := fun r => by rw [← h_step_3547, eval₂_C]; rfl
  have h_step_13949 : ∀ v, φ (X v) = (x v.1).coeff ((v.2 : ℕ) + 1) := fun v => by rw [← h_step_3547, eval₂_X]
  have aux_sym_5060 : ∀ w : WittVector p K, WittVector.map φ (aux_sym_2745 p K (aux_sym_7179 R s m) w) = aux_sym_2745 p K A w := by
    intro w; refine WittVector.ext fun n => ?_
    rw [aux_sym_2745, aux_sym_2745, WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff,
      MvPolynomial.algebraMap_apply, h_step_41970, AlgHom.commutes]
  have aux_sym_989 : ∀ o : Option (Fin s), (o.elim Y x).coeff 0 = f (o.elim y ξ) := by
    rintro (_ | i)
    exacts [hY, hx i]
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  have h_step_43093 : ∀ o, AuxNs199.aux_sym_79 j (o.elim Y x) =
      WittVector.map φ (AuxNs199.aux_sym_79 j (aux_sym_3654 p y ξ m (auxDef_10898 p E m) o)) := by
    intro o; refine WittVector.ext fun n => ?_
    rw [WittVector.map_coeff, coeff_le_of_witt_lem, coeff_le_of_witt_lem]
    split_ifs with hn
    · rcases n with _ | n
      · rw [coeff_eq_of_option_lem_2, h_step_41970, aux_sym_989]
      · have hnm : n < m := by omega
        rcases o with _ | i
        · rw [coeff_eq_lem_79           p y ξ _ hnm, ← h_step_3547]
          exact ih n (by omega) hnm
        · rw [coeff_eq_lem_189           p y ξ _ i hnm, h_step_13949]
          rfl
    · rw [map_zero]
  have aux_sym_8385 := hL (WittVector p K) A (Option (Fin s)) (aux_sym_2745 p K A) (fun o => o.elim Y x) E.P j
  beta_reduce at aux_sym_8385
  rw [show (eval₂ (aux_sym_2745 p K A) (fun o => o.elim Y x) E.P).coeff (j + 1) = 0 from hrel (j + 1) hj] at aux_sym_8385
  have aux_sym_6778 : eval₂ (aux_sym_2745 p K A) (fun o => AuxNs199.aux_sym_79 j (o.elim Y x)) E.P = WittVector.map φ
      (eval₂ (aux_sym_2745 p K (aux_sym_7179 R s m)) (fun o => AuxNs199.aux_sym_79 j (aux_sym_3654 p y ξ m (auxDef_10898 p E m) o)) E.P) := by
    rw [eval₂_comp_left]
    congr 1
    · exact (RingHom.ext aux_sym_5060).symm
    · funext o; exact h_step_43093 o
  have h_step_21305 : ∀ o, (eval₂ (aux_sym_2745 p K A) (fun o => o.elim Y x) (pderiv o E.P)).coeff 0 =
      f (aux_sym_8264 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv o E.P)) := fun o =>
    coeff_eq_of_witt_mvpoly_lem p f _ _ aux_sym_989 _
  rw [aux_sym_6778, WittVector.map_coeff, Fintype.sum_option] at aux_sym_8385
  simp only [h_step_21305, Option.elim_none, Option.elim_some] at aux_sym_8385
  have hq : (f E.u * f (aux_sym_8264 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv none E.P))) ^
      p ^ (j + 1) = 1 := by
    rw [← map_mul, E.hu, map_one, one_pow]
  rw [aux_eq_lem_5851, mvpolyCoeffOptionDef, h_step_3547]
  unfold aux_sym_1036
  simp only [map_mul, map_neg, map_add, map_sum, map_pow, h_step_41970]
  simp only [coeff_eq_lem_189 p y ξ _ _ hj, h_step_13949]
  linear_combination (-(f E.u) ^ p ^ (j + 1)) * aux_sym_8385 + (-Y.coeff (j + 1)) * hq

end Witt

end AuxNs702

open MvPolynomial AuxNs702 in
theorem prime_lem_17 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], AuxNs1111 p K := by
  intro p _ K _ _ hW hT hL hC s g H m R _ _ Φ y ξ E hg
  refine ⟨fun j => auxDef_10898 p E m j, fun α hα j => ?_, fun A _ _ f Y x hY hx hrel j =>
    coeff_eval_eq_of_witt_lem_7 p hL E f Y x hY hx hrel j j.2⟩
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro b
    refine ⟨fun _ => Subsingleton.elim _ _, ?_⟩
    convert zero_mem (Φ.F _) using 2
  have : CharP R p := charP_of_injective_algebraMap (algebraMap K R).injective p
  obtain ⟨Ψ, h_step_24514, hΨ, h_step_45121, h_step_31809⟩ := hC s H m g α R Φ E.i₀
  exact (hΨ _ _).1 (aux_mem_lem_73 p hW hT E hg hα Ψ h_step_24514 h_step_45121 h_step_31809 j j.2)

end aux_sym_5167.aux_sym_10678.AuxNs27
