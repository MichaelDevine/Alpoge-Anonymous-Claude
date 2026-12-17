import Proofs.MvPolynomial.MvpolyAlgHomPrime3
import Proofs.WittVector.WittMvpolyRingHom49

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10514
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

namespace WittMvpolyNs7

section gen
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

theorem aux_eq_lem_11231 (ω₁ ω₂ : ι → ℝ) (a : aux_sym_87 dep) :
    aux_sym_377 p (fun l => ω₁ l + ω₂ l) a = aux_sym_377 p ω₁ a + aux_sym_377 p ω₂ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [aux_sym_377]
  | add a b ha hb => rw [aux_lem_25787, aux_lem_25787, aux_lem_25787, ha, hb]; ring
  | single v c => simp only [aux_sym_377, Finsupp.weight_single, nsmul_eq_mul]; ring

theorem finsupp_eq_of_finset_lem_4 [DecidableEq ι] {n : ℕ} (hn : ∀ l, dep l ≤ n) (T : Finset ι) (a : aux_sym_87 dep) :
    aux_sym_377 p (aux_sym_5845 T) a = (Finsupp.weight (aux_sym_6278 p n T) a : ℝ) * p / (p : ℝ) ^ n := by
  have h := finsupp_eq_of_finset_lem_6 (p := p) hn T a
  have hp : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) n
  rw [h]; field_simp

theorem aux_lem_9123 {S : Type} [CommRing S] [Algebra K S] (Φ : aux_sym_6310.aux_sym_6440 S)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) (u : aux_sym_384 dep → ℤ) (z : aux_sym_3628 p ι S)
    (hz : ∀ v : aux_sym_384 dep, (z v.1.1).coeff v.1.2 ∈ Φ.F (u v)) (a : aux_sym_87 dep) :
    ev K dep z (monomial a 1) ∈ Φ.F (Finsupp.weight u a) :=
  aux_sym_6310.aux_sym_6440.aeval_of_mvpoly_lem Φ hK u _ _ _ (fun v _ => hz v) fun b hb => by
    rw [Finset.mem_singleton.1 (support_monomial_subset hb)]

theorem mem_of_mvpoly_lem_45 {σ : Type} (w : σ → ℕ) (P : MvPolynomial σ K) :
    P ∈ (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K fun v => -(w v : ℤ)).F 0 := aux_sym_6310.finsupp_iff_of_mvpoly_lem_3.2 fun a _ => by
  simp only [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_nonpos fun v _ => by simp [smul_eq_mul]; positivity
end gen

section aux_sym_7837
variable {σ : Type}
theorem finsupp_eq_lem_23 (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => -(w v : ℤ)) a = -(Finsupp.weight w a : ℤ) := by
  rw [← aux_sym_6310.finsupp_eq_lem_164]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_neg_distrib]
theorem finsupp_eq_lem_65 (c : ℤ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => c * (w v : ℤ)) a = c * (Finsupp.weight w a : ℤ) := by
  rw [← aux_sym_6310.finsupp_eq_lem_164]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]
end aux_sym_7837

section listDef_82
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s : ℕ} (p : ℕ) [Fact p.Prime]

def auxDef_536 (κ : Type) (n : ℕ) : Bool × κ → ℕ := fun _ => n

variable {p} in
theorem aux_le_lem_7780 (hn : 0 < n) (l : aux_sym_6157 ι κ φ s) : aux_sym_2524 ι κ φ n s l ≤ n := by
  unfold aux_sym_2524; split <;> omega

variable (φ s) in
def mvpolyAevalDef_35 (ρ : κ → MvPolynomial ι ℤ) : aux_sym_3628 p (Bool × κ) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ φ n s)) := fun aux_sym_10091 =>
  if aux_sym_10091.1 then aeval (fun m => aux_sym_3790 p (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) (.inl m)) (ρ aux_sym_10091.2) -
      aux_sym_3790 p (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) (.inr (.inl aux_sym_10091.2))
  else aux_sym_3790 p (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) (.inr (.inl aux_sym_10091.2))

theorem finset_lem_4 {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (l : τ) (hl : dep l = n) (m : ℕ) :
    aux_sym_6310.aux_sym_3264 (auxDef_1737 p dep (aux_sym_1256.aux_sym_7932 p) n Finset.univ) 1 m (aux_sym_3790 p dep (aux_sym_1256.aux_sym_7932 p) l) := by
  have h := mem_of_finset_lem_39 (p := p) (K := aux_sym_1256.aux_sym_7932 p) (dep := dep) (n := n) Finset.univ l m
  simpa [hl] using h

theorem finset_of_mvpoly_lem_6 {k : ℕ} (hk : 1 ≤ k) (ρ : κ → MvPolynomial ι ℤ) (hρ : ∀ c, (ρ c).totalDegree ≤ k)
    (aux_sym_10091 : Bool × κ) (m : ℕ) :
    aux_sym_6310.aux_sym_3264 (auxDef_1737 p (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) n Finset.univ) (k : ℤ) m (mvpolyAevalDef_35 φ s p ρ aux_sym_10091) := by
  have hm : Monotone (auxDef_1737 p (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) n Finset.univ).F := aux_sym_6310.aux_mono_lem_153 _
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hy := (finset_lem_4 (τ := aux_sym_6157 ι κ φ s) (dep := aux_sym_2524 ι κ φ n s) p (.inr (.inl aux_sym_10091.2)) rfl m).mono hm hk'
  unfold mvpolyAevalDef_35
  split_ifs
  · have hr := AuxNs4345.aeval_of_witt_mvpoly_lem_2 hm zero_le_one
      (fun l => finset_lem_4 (τ := aux_sym_6157 ι κ φ s) (dep := aux_sym_2524 ι κ φ n s) p (.inl l) rfl m) (hρ aux_sym_10091.2)
    rw [sub_eq_add_neg]
    exact (hr.aux_lem_439 (by ring)).add hy.aux_sym_191
  · exact hy
end listDef_82

section split
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]

variable (κ) in
def aux_sym_990 : Finset (Bool × κ) := Finset.univ.filter fun aux_sym_10091 => aux_sym_10091.1 = false
variable (κ) in
def aux_sym_991 : Finset (Bool × κ) := Finset.univ.filter fun aux_sym_10091 => aux_sym_10091.1 = true

theorem coeff_eq_lem_57 {τ : Type} {dep : τ → ℕ} (l : τ) {j : ℕ} (hj : j < dep l) :
    (aux_sym_3790 p dep (aux_sym_1256.aux_sym_7932 p) l).coeff j = X (⟨(l, j), hj⟩ : aux_sym_384 dep) := by
  simp only [aux_sym_3790, WittVector.coeff_mk]; exact dif_pos hj

theorem coeff_eq_zero_lem_41 {τ : Type} {dep : τ → ℕ} (l : τ) {j : ℕ} (hj : ¬ j < dep l) :
    (aux_sym_3790 p dep (aux_sym_1256.aux_sym_7932 p) l).coeff j = 0 := by
  simp only [aux_sym_3790, WittVector.coeff_mk]; exact dif_neg hj

theorem finset_lem_78 {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (l : τ) (hl : dep l = n) (m : ℕ) :
    aux_sym_6310.aux_sym_3264 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 (aux_sym_1256.aux_sym_7932 p) fun v : aux_sym_384 dep => -(aux_sym_6278 p n Finset.univ v : ℤ)) (-1) m
      (aux_sym_3790 p dep (aux_sym_1256.aux_sym_7932 p) l) := by
  intro j _
  by_cases hj : j < dep l
  · rw [coeff_eq_lem_57 p l hj]
    have hw : -1 * (p : ℤ) ^ j = -(aux_sym_6278 p n Finset.univ (⟨(l, j), hj⟩ : aux_sym_384 dep) : ℤ) := by
      simp [aux_sym_6278, hl]
    rw [hw]; exact aux_sym_6310.aux_mem_lem_2527 _ _

  · rw [coeff_eq_zero_lem_41 p l hj]; exact zero_mem _

theorem coeff_mem_of_mvpoly_lem_14 (ρ : κ → MvPolynomial ι ℤ) (v : aux_sym_384 (auxDef_536 κ n)) :
    (mvpolyAevalDef_35 φ s p ρ v.1.1).coeff v.1.2 ∈
      (aux_sym_6310.mvpolyFinsetFinsuppDef_3 (aux_sym_1256.aux_sym_7932 p) fun w : aux_sym_384 (aux_sym_2524 ι κ φ n s) =>
        -(aux_sym_6278 p n (aux_sym_7994 (ι := ι) (φ := φ) (s := s) κ) w : ℤ)).F (-(aux_sym_6278 p n (aux_sym_990 κ) v : ℤ)) := by
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  dsimp only
  cases b
  · have hj' : j < aux_sym_2524 ι κ φ n s (.inr (.inl c)) := hj
    have hc : (mvpolyAevalDef_35 φ s p ρ (false, c)).coeff j = X (⟨(.inr (.inl c), j), hj'⟩ : aux_sym_384 (aux_sym_2524 ι κ φ n s)) :=
      coeff_eq_lem_57 p (dep := aux_sym_2524 ι κ φ n s) (.inr (.inl c)) hj'
    have h1 : (false, c) ∈ aux_sym_990 κ := by simp [aux_sym_990]
    have h2 : (.inr (.inl c) : aux_sym_6157 ι κ φ s) ∈ aux_sym_7994 (ι := ι) (φ := φ) (s := s) κ := by simp [aux_sym_7994]
    have hw : (aux_sym_6278 p n (aux_sym_990 κ) (⟨((false, c), j), hj⟩ : aux_sym_384 (auxDef_536 κ n)) : ℤ) =
        aux_sym_6278 p n (aux_sym_7994 (ι := ι) (φ := φ) (s := s) κ) (⟨(.inr (.inl c), j), hj'⟩ : aux_sym_384 (aux_sym_2524 ι κ φ n s)) := by
      simp only [aux_sym_6278]; rw [if_pos h1, if_pos h2]; rfl
    rw [hc, hw]; exact aux_sym_6310.aux_mem_lem_2527 _ _
  · have hw : (aux_sym_6278 p n (aux_sym_990 κ) (⟨((true, c), j), hj⟩ : aux_sym_384 (auxDef_536 κ n)) : ℤ) = 0 := by simp [aux_sym_6278, aux_sym_990]
    rw [hw]; exact mem_of_mvpoly_lem_45 _ _

theorem aux_mono_lem_84 {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (T : Finset τ)
    (y : aux_sym_3628 p τ (aux_sym_1256.aux_sym_7932 p)) : Monotone (ringHomFinsetComapDef dep (aux_sym_1256.aux_sym_7932 p) n T y).F :=
  fun _ _ h _ hP => AddSubgroup.mem_comap.2 (aux_sym_6310.aux_mono_lem_153 _ h (AddSubgroup.mem_comap.1 hP))

theorem mem_of_finset_lem_58 {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (T : Finset τ)
    (y : aux_sym_3628 p τ (aux_sym_1256.aux_sym_7932 p)) (P : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) dep) : P ∈ (ringHomFinsetComapDef dep (aux_sym_1256.aux_sym_7932 p) n T y).F 0 :=
  AddSubgroup.mem_comap.2 (mem_of_mvpoly_lem_45 _ _)

variable {p} in
theorem coeff_mem_of_mvpoly_lem_21 (hn : 0 < n) {k : ℕ} (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (g : ι → Fin (aux_sym_1120 ι n s k + 1)) (v : aux_sym_384 (auxDef_536 κ n)) :
    (mvpolyAevalDef_35 φ s p ρ v.1.1).coeff v.1.2 ∈
      (ringHomFinsetComapDef (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) n (aux_sym_6772 (ι := ι) (φ := φ) κ i)
        (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_5721 (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))).F
        (-(aux_sym_6278 p n (aux_sym_991 κ) v : ℤ)) := by
  set y := wittDef_21 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_5721 (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))) with hy
  have h_step_24723 := aux_mono_lem_84 p (n := n) (dep := aux_sym_2524 ι κ φ n s) (aux_sym_6772 (ι := ι) (φ := φ) κ i) y
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  dsimp only
  cases b
  · have hw : (aux_sym_6278 p n (aux_sym_991 κ) (⟨((false, c), j), hj⟩ : aux_sym_384 (auxDef_536 κ n)) : ℤ) = 0 := by simp [aux_sym_6278, aux_sym_991]
    rw [hw]; exact mem_of_finset_lem_58 p _ _ _
  · have hU : ∀ l : aux_sym_6157 ι κ φ s, l ∈ aux_sym_6772 (ι := ι) (φ := φ) κ i → aux_sym_2524 ι κ φ n s l = n →
        aux_sym_6310.aux_sym_3264 (ringHomFinsetComapDef (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) n (aux_sym_6772 (ι := ι) (φ := φ) κ i) y) (-1) (n - 1)
          (aux_sym_3790 p (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) l -
            aux_sym_3628.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ φ n s)) y l) := fun l hl hd => by
      have h := ring_hom_mem_of_finset_lem (p := p) (K := aux_sym_1256.aux_sym_7932 p) (dep := aux_sym_2524 ι κ φ n s) (n := n)
        (aux_sym_6772 (ι := ι) (φ := φ) κ i) y l (m := n - 1) (by rw [hd]; omega)
      simpa [hl, hd] using h
    have aux_sym_5060 : ∀ l, aux_sym_3628.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ φ n s)) y l =
        ((aux_sym_5721 (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l : ℤ) : WittVector p _) := fun l => by
      simp [aux_sym_3628.map, hy, wittDef_21]
    have h3 : aeval (fun m => aux_sym_3628.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ φ n s)) y (.inl m)) (ρ c) =
        aux_sym_3628.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ φ n s)) y (.inr (.inl c)) := by
      have e1 : (fun m => aux_sym_3628.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ φ n s)) y (.inl m)) =
          wittDef_21 p _ (fun m => aux_sym_5721 (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) (.inl m)) :=
        funext fun m => aux_sym_5060 (.inl m)
      rw [e1, AuxNs4345.witt_aeval_eq_of_mvpoly_lem_2, aux_sym_5060]
      rfl
    have hsub := AuxNs4345.aeval_of_witt_mvpoly_lem h_step_24723 (by norm_num : (-1 : ℤ) ≤ 0)
      (c := fun m => aux_sym_3628.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ φ n s)) y (.inl m))
      (u := fun m => aux_sym_3790 p (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) (.inl m))
      (fun m => by rw [aux_sym_5060]; exact AuxNs4345.witt_lem_18 _)
      (fun m => hU (.inl m) (by simp [aux_sym_6772]) rfl) (ρ c)
    have hE : aux_sym_6310.aux_sym_3264 (ringHomFinsetComapDef (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) n (aux_sym_6772 (ι := ι) (φ := φ) κ i) y) (-1) (n - 1)
        (mvpolyAevalDef_35 φ s p ρ (true, c)) := by
      have e : mvpolyAevalDef_35 φ s p ρ (true, c) =
          (aeval (fun m => aux_sym_3790 p (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) (.inl m)) (ρ c) -
            aeval (fun m => aux_sym_3628.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ φ n s)) y (.inl m)) (ρ c)) +
          -(aux_sym_3790 p (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) (.inr (.inl c)) -
            aux_sym_3628.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ φ n s)) y (.inr (.inl c))) := by
        show aeval (fun m => aux_sym_3790 p (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) (.inl m)) (ρ c) -
          aux_sym_3790 p (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) (.inr (.inl c)) = _
        rw [h3]; ring
      rw [e]; exact hsub.add (hU _ (by simp [aux_sym_6772]) rfl).aux_sym_191
    have hw : (-(aux_sym_6278 p n (aux_sym_991 κ) (⟨((true, c), j), hj⟩ : aux_sym_384 (auxDef_536 κ n)) : ℤ)) = -1 * (p : ℤ) ^ j := by
      simp [aux_sym_6278, aux_sym_991, auxDef_536]
    rw [hw]; exact hE j (by have : j < n := hj; omega)
end split

section h_step_11824
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]

variable (κ n) in
def aux_sym_8658 : aux_sym_3628 p κ (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_536 κ n)) := fun c =>
  aux_sym_3790 p (auxDef_536 κ n) (aux_sym_1256.aux_sym_7932 p) (false, c) + aux_sym_3790 p (auxDef_536 κ n) (aux_sym_1256.aux_sym_7932 p) (true, c)

theorem finset_finsupp_lem (B : aux_sym_87 (fun _ : κ => n)) (a : aux_sym_87 (auxDef_536 κ n))
    (ha : a ∈ (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : κ => n) (aux_sym_8658 κ n p) (monomial B 1)).support) :
    Finsupp.weight (aux_sym_6278 p n (Finset.univ : Finset (Bool × κ))) a =
      Finsupp.weight (aux_sym_6278 p n (Finset.univ : Finset κ)) B := by
  have hK : ∀ (u : aux_sym_384 (auxDef_536 κ n) → ℤ) (c : aux_sym_1256.aux_sym_7932 p),
      algebraMap (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_536 κ n)) c ∈ (aux_sym_6310.mvpolyFinsetFinsuppDef_3 (aux_sym_1256.aux_sym_7932 p) u).F 0 :=
    fun u c => by rw [MvPolynomial.algebraMap_eq]; exact aux_sym_6310.aux_mem_lem_2219 _ c
  apply le_antisymm
  · have hV : ∀ c m, aux_sym_6310.aux_sym_3264 (auxDef_1737 p (auxDef_536 κ n) (aux_sym_1256.aux_sym_7932 p) n Finset.univ) 1 m (aux_sym_8658 κ n p c) :=
      fun c m => (finset_lem_4 p (τ := Bool × κ) (dep := auxDef_536 κ n) (false, c) rfl m).add
        (finset_lem_4 p (τ := Bool × κ) (dep := auxDef_536 κ n) (true, c) rfl m)
    have h := aux_lem_9123 (auxDef_1737 p (auxDef_536 κ n) (aux_sym_1256.aux_sym_7932 p) n Finset.univ) (hK _)
      (fun v : aux_sym_384 (fun _ : κ => n) => (aux_sym_6278 p n Finset.univ v : ℤ)) (aux_sym_8658 κ n p) (fun v => by
        have h1 := hV v.1.1 v.1.2 v.1.2 le_rfl
        have e : (aux_sym_6278 p n Finset.univ v : ℤ) = 1 * (p : ℤ) ^ v.1.2 := by simp [aux_sym_6278]
        rw [e]; exact h1) B
    have h2 := aux_sym_6310.finsupp_iff_of_mvpoly_lem_3.1 h a ha
    rw [aux_sym_6310.finsupp_eq_lem_164, aux_sym_6310.finsupp_eq_lem_164] at h2
    exact_mod_cast h2
  · have hV : ∀ c m, aux_sym_6310.aux_sym_3264 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 (aux_sym_1256.aux_sym_7932 p) fun v : aux_sym_384 (auxDef_536 κ n) => -(aux_sym_6278 p n Finset.univ v : ℤ))
        (-1) m (aux_sym_8658 κ n p c) :=
      fun c m => (finset_lem_78 p (τ := Bool × κ) (dep := auxDef_536 κ n) (false, c) rfl m).add
        (finset_lem_78 p (τ := Bool × κ) (dep := auxDef_536 κ n) (true, c) rfl m)
    have h := aux_lem_9123 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 (aux_sym_1256.aux_sym_7932 p) fun v : aux_sym_384 (auxDef_536 κ n) => -(aux_sym_6278 p n Finset.univ v : ℤ)) (hK _)
      (fun v : aux_sym_384 (fun _ : κ => n) => -(aux_sym_6278 p n Finset.univ v : ℤ)) (aux_sym_8658 κ n p) (fun v => by
        have h1 := hV v.1.1 v.1.2 v.1.2 le_rfl
        have e : -(aux_sym_6278 p n Finset.univ v : ℤ) = -1 * (p : ℤ) ^ v.1.2 := by simp [aux_sym_6278]
        rw [e]; exact h1) B
    have h2 := aux_sym_6310.finsupp_iff_of_mvpoly_lem_3.1 h a ha
    rw [finsupp_eq_lem_23, finsupp_eq_lem_23] at h2
    exact_mod_cast neg_le_neg_iff.1 h2

theorem aeval_of_mvpoly_lem_80 (ρ : κ → MvPolynomial ι ℤ) (B : aux_sym_87 (fun _ : κ => n)) :
    ev (aux_sym_1256.aux_sym_7932 p) (auxDef_536 κ n) (mvpolyAevalDef_35 φ s p ρ) (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : κ => n) (aux_sym_8658 κ n p) (monomial B 1)) =
      aux_sym_240 (κ := κ) (φ := φ) (s := s) p n (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : κ => n)
        (fun c => aeval (aux_sym_3790 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p)) (ρ c)) (monomial B 1)) := by
  simp only [ev]
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply]
  refine congrArg (fun f => aeval f (monomial B 1)) (funext fun v => ?_)
  obtain ⟨⟨c, j⟩, hj⟩ := v
  have hj' : j < n := hj
  let σ : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_536 κ n) →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ φ n s) :=
    (ev (aux_sym_1256.aux_sym_7932 p) (auxDef_536 κ n) (mvpolyAevalDef_35 (n := n) φ s p ρ) : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_536 κ n) →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ φ n s))
  let ε : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ φ n s) :=
    (aux_sym_240 (ι := ι) (κ := κ) (φ := φ) (s := s) p n : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ φ n s))
  have hb : ∀ b : Bool, WittVector.truncate n (WittVector.map σ (aux_sym_3790 p (auxDef_536 κ n) (aux_sym_1256.aux_sym_7932 p) (b, c))) =
      WittVector.truncate n (mvpolyAevalDef_35 φ s p ρ (b, c)) := fun b =>
    witt_lem_63 (K := aux_sym_1256.aux_sym_7932 p) (dep := auxDef_536 κ n) (mvpolyAevalDef_35 (n := n) φ s p ρ) (b, c)
  have hε : ∀ m, WittVector.map ε (aux_sym_3790 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) m) =
      aux_sym_3790 p (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) (.inl m) := fun m => by
    refine WittVector.ext fun j => ?_
    rw [WittVector.map_coeff]
    by_cases hjm : j < n
    · rw [coeff_eq_lem_57 p (dep := fun _ : ι => n) m hjm,
        coeff_eq_lem_57 p (dep := aux_sym_2524 ι κ φ n s) (.inl m) (show j < aux_sym_2524 ι κ φ n s (.inl m) from hjm)]
      show rename (auxDef_7101 (κ := κ) (φ := φ) (s := s) n)
        (X (⟨(m, j), hjm⟩ : aux_sym_384 (fun _ : ι => n)) : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n)) = _
      exact rename_X _ _
    · rw [coeff_eq_zero_lem_41 p (dep := fun _ : ι => n) m hjm,
        coeff_eq_zero_lem_41 p (dep := aux_sym_2524 ι κ φ n s) (.inl m) (show ¬ j < aux_sym_2524 ι κ φ n s (.inl m) from hjm), map_zero]
  have aux_sym_6778 : WittVector.truncate n (WittVector.map σ (aux_sym_8658 κ n p c)) =
      WittVector.truncate n (WittVector.map ε (aeval (aux_sym_3790 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p)) (ρ c))) := by
    rw [AuxNs4345.aeval_of_mvpoly_lem_11, funext hε, aux_sym_8658, map_add, map_add, hb, hb, ← map_add]
    congr 1
    show aux_sym_3790 p (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) (.inr (.inl c)) +
      (aeval (fun m => aux_sym_3790 p (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) (.inl m)) (ρ c) -
        aux_sym_3790 p (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) (.inr (.inl c))) = _
    ring
  have h := congrArg (TruncatedWittVector.coeff ⟨j, hj'⟩) aux_sym_6778
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff, WittVector.map_coeff] at h
  exact h
end h_step_11824

section mono
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]

theorem finset_mem_of_mvpoly_lem_2 (hn : 0 < n) {k : ℕ} (hk : 1 ≤ k) (ρ : κ → MvPolynomial ι ℤ)
    (hρ : ∀ c, (ρ c).totalDegree ≤ k) (a : aux_sym_87 (auxDef_536 κ n)) :
    ev (aux_sym_1256.aux_sym_7932 p) (auxDef_536 κ n) (mvpolyAevalDef_35 (n := n) φ s p ρ) (monomial a 1) ∈
      submoduleDef_45 p (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) 1 (k * aux_sym_377 p (aux_sym_5845 (Finset.univ : Finset (Bool × κ))) a) := by
  have h := aux_lem_9123 (K := aux_sym_1256.aux_sym_7932 p) (dep := auxDef_536 κ n) (auxDef_1737 p (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) n Finset.univ)
    (fun c => by rw [MvPolynomial.algebraMap_eq]; exact aux_sym_6310.aux_mem_lem_2219 _ c)
    (fun v : aux_sym_384 (auxDef_536 κ n) => (k : ℤ) * (aux_sym_6278 p n Finset.univ v : ℤ)) (mvpolyAevalDef_35 (n := n) φ s p ρ) (fun v => by
      have h1 := (finset_of_mvpoly_lem_6 (φ := φ) (s := s) (n := n) p hk ρ hρ v.1.1 v.1.2) v.1.2 le_rfl
      have e : (k : ℤ) * (aux_sym_6278 p n Finset.univ v : ℤ) = (k : ℤ) * (p : ℤ) ^ v.1.2 := by simp [aux_sym_6278, auxDef_536]
      rw [e]; exact h1) a
  rw [finsupp_eq_lem_65] at h
  refine aux_sym_6919.2 fun b hb => ?_
  have h2 := aux_sym_6310.finsupp_iff_of_mvpoly_lem_3.1 h b hb
  rw [aux_sym_6310.finsupp_eq_lem_164] at h2
  have h3 : (Finsupp.weight (aux_sym_6278 p n (Finset.univ : Finset (aux_sym_6157 ι κ φ s))) b : ℝ) ≤
      k * (Finsupp.weight (aux_sym_6278 p n (Finset.univ : Finset (Bool × κ))) a : ℝ) := by exact_mod_cast h2
  have e1 : aux_sym_377 p (1 : aux_sym_6157 ι κ φ s → ℝ) b = aux_sym_377 p (aux_sym_5845 (Finset.univ : Finset (aux_sym_6157 ι κ φ s))) b := by
    congr 1; funext l; simp [aux_sym_5845]
  rw [e1, finsupp_eq_of_finset_lem_4 (p := p) (dep := aux_sym_2524 ι κ φ n s) (n := n) (aux_le_lem_7780 hn) Finset.univ b, finsupp_eq_of_finset_lem_4 (p := p) (dep := auxDef_536 κ n) (n := n) (fun _ => le_rfl) Finset.univ a]
  have hp : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  calc (Finsupp.weight (aux_sym_6278 p n (Finset.univ : Finset (aux_sym_6157 ι κ φ s))) b : ℝ) * p / (p : ℝ) ^ n
        = (Finsupp.weight (aux_sym_6278 p n (Finset.univ : Finset (aux_sym_6157 ι κ φ s))) b : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by ring
    _ ≤ k * (Finsupp.weight (aux_sym_6278 p n (Finset.univ : Finset (Bool × κ))) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_right h3 hp
    _ = _ := by ring

theorem mem_of_mvpoly_lem_44 (hn : 0 < n) (ρ : κ → MvPolynomial ι ℤ) (a : aux_sym_87 (auxDef_536 κ n)) :
    ev (aux_sym_1256.aux_sym_7932 p) (auxDef_536 κ n) (mvpolyAevalDef_35 (n := n) φ s p ρ) (monomial a 1) ∈
      submoduleDef_52 p (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) (aux_sym_5845 (aux_sym_7994 (ι := ι) (φ := φ) (s := s) κ)) (aux_sym_377 p (aux_sym_5845 (aux_sym_990 κ)) a) := by
  have h := aux_lem_9123 (K := aux_sym_1256.aux_sym_7932 p) (dep := auxDef_536 κ n) (aux_sym_6310.mvpolyFinsetFinsuppDef_3 (aux_sym_1256.aux_sym_7932 p) fun w : aux_sym_384 (aux_sym_2524 ι κ φ n s) =>
      -(aux_sym_6278 p n (aux_sym_7994 (ι := ι) (φ := φ) (s := s) κ) w : ℤ))
    (fun c => by rw [MvPolynomial.algebraMap_eq]; exact aux_sym_6310.aux_mem_lem_2219 _ c)
    (fun v : aux_sym_384 (auxDef_536 κ n) => -(aux_sym_6278 p n (aux_sym_990 κ) v : ℤ)) (mvpolyAevalDef_35 (n := n) φ s p ρ) (coeff_mem_of_mvpoly_lem_14 p ρ) a
  rw [finsupp_eq_lem_23] at h
  refine aux_iff_lem_1923.2 fun b hb => ?_
  have h2 := aux_sym_6310.finsupp_iff_of_mvpoly_lem_3.1 h b hb
  rw [finsupp_eq_lem_23] at h2
  have h3 : (Finsupp.weight (aux_sym_6278 p n (aux_sym_990 κ)) a : ℝ) ≤
      (Finsupp.weight (aux_sym_6278 p n (aux_sym_7994 (ι := ι) (φ := φ) (s := s) κ)) b : ℝ) := by
    exact_mod_cast neg_le_neg_iff.1 h2
  rw [finsupp_eq_of_finset_lem_4 (p := p) (dep := aux_sym_2524 ι κ φ n s) (n := n) (aux_le_lem_7780 hn) _ b, finsupp_eq_of_finset_lem_4 (p := p) (dep := auxDef_536 κ n) (n := n) (fun _ => le_rfl) _ a]
  have hp : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  have := mul_le_mul_of_nonneg_right h3 hp
  calc (Finsupp.weight (aux_sym_6278 p n (aux_sym_990 κ)) a : ℝ) * p / (p : ℝ) ^ n
        = (Finsupp.weight (aux_sym_6278 p n (aux_sym_990 κ)) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by ring
    _ ≤ _ := this
    _ = _ := by ring

variable {p} in
theorem mem_of_mvpoly_lem_103 (hn : 0 < n) {k : ℕ} (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (g : ι → Fin (aux_sym_1120 ι n s k + 1)) (a : aux_sym_87 (auxDef_536 κ n)) :
    aux_sym_79 (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_5721 (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))
             (ev (aux_sym_1256.aux_sym_7932 p) (auxDef_536 κ n) (mvpolyAevalDef_35 (n := n) φ s p ρ) (monomial a 1)) ∈
      submoduleDef_52 p (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) (aux_sym_5845 (aux_sym_6772 (ι := ι) (φ := φ) κ i)) (aux_sym_377 p (aux_sym_5845 (aux_sym_991 κ)) a) := by
  have h := aux_lem_9123 (K := aux_sym_1256.aux_sym_7932 p) (dep := auxDef_536 κ n) (ringHomFinsetComapDef (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) n (aux_sym_6772 (ι := ι) (φ := φ) κ i)
      (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_5721 (s := s) (k := k) n z ρ u (.inr (.inr (i, g))))))
    (fun c => mem_of_finset_lem_58 p _ _ _) (fun v : aux_sym_384 (auxDef_536 κ n) => -(aux_sym_6278 p n (aux_sym_991 κ) v : ℤ)) (mvpolyAevalDef_35 (n := n) φ s p ρ)
    (coeff_mem_of_mvpoly_lem_21 hn z ρ u i g) a
  rw [finsupp_eq_lem_23] at h
  have h' := AddSubgroup.mem_comap.1 h
  refine aux_iff_lem_1923.2 fun b hb => ?_
  have h2 := aux_sym_6310.finsupp_iff_of_mvpoly_lem_3.1 h' b hb
  rw [finsupp_eq_lem_23] at h2
  have h3 : (Finsupp.weight (aux_sym_6278 p n (aux_sym_991 κ)) a : ℝ) ≤
      (Finsupp.weight (aux_sym_6278 p n (aux_sym_6772 (ι := ι) (φ := φ) κ i)) b : ℝ) := by
    exact_mod_cast neg_le_neg_iff.1 h2
  rw [finsupp_eq_of_finset_lem_4 (p := p) (dep := aux_sym_2524 ι κ φ n s) (n := n) (aux_le_lem_7780 hn) _ b, finsupp_eq_of_finset_lem_4 (p := p) (dep := auxDef_536 κ n) (n := n) (fun _ => le_rfl) _ a]
  have hp : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  have := mul_le_mul_of_nonneg_right h3 hp
  calc (Finsupp.weight (aux_sym_6278 p n (aux_sym_991 κ)) a : ℝ) * p / (p : ℝ) ^ n
        = (Finsupp.weight (aux_sym_6278 p n (aux_sym_991 κ)) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by ring
    _ ≤ _ := this
    _ = _ := by ring
end mono

section main
open aux_sym_4249.AuxNs4096 (aux_sym_7815)

theorem mem_of_prime_list_lem_4 {τ V : Type} [Fintype τ] [DecidableEq τ] (p : ℕ) [Fact p.Prime] (dep : τ → ℕ) (N : ℝ)
    (y : V → τ → ℤ) (x₀ : aux_sym_7815 (AuxNs4792 τ V)) (l : List (aux_sym_7815 (AuxNs4792 τ V)))
    {q : aux_sym_8139 p dep (aux_sym_1256.aux_sym_7932 p) N} (h₀ : q ∈ aux_sym_5434 p dep N y x₀) (h : ∀ x ∈ l, q ∈ aux_sym_5434 p dep N y x) :
    q ∈ aux_sym_5434 p dep N y (aux_sym_7815.listDef_3 x₀ l) := by
  induction l with
  | nil => exact h₀
  | cons x l ih =>
    show q ∈ aux_sym_5434 p dep N y x ⊓ aux_sym_5434 p dep N y (aux_sym_7815.listDef_3 x₀ l)
    exact Submodule.mem_inf.2 ⟨h x List.mem_cons_self, ih fun x' hx' => h x' (List.mem_cons_of_mem _ hx')⟩

theorem sum_lem_226 {τ K S : Type} [CommRing K] [CommRing S] [Algebra K S] (σ : MvPolynomial τ K →ₐ[K] S)
    (G : MvPolynomial τ K) (A : S) (P : (τ →₀ ℕ) → Prop) [DecidablePred P] :
    σ G * A = ∑ a ∈ G.support.filter (fun a => ¬ P a), G.coeff a • σ (monomial a 1) * A +
      ∑ a ∈ G.support.filter P, G.coeff a • σ (monomial a 1) * A := by
  rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  conv_lhs => rw [G.as_sum]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show monomial a (G.coeff a) = G.coeff a • monomial a (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul]
end main

end WittMvpolyNs7

open WittMvpolyNs7 in
theorem aux_lem_16457 : mvpolyPrimeCardDef_3 := by
  intro h_step_29002 ι κ φ _ _ _ n s k _ _ _ hn hnk _ z ρ u p _ N y' hρ _ _ hcong i B A aux_sym_2868 hB hA hBN
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  have hω : ∀ (T : Finset (aux_sym_6157 ι κ φ s)) l, 0 ≤ aux_sym_5845 T l := fun T l => by unfold aux_sym_5845; split_ifs <;> norm_num
  have aux_sym_3024 : ∀ v l, aux_sym_5721 (s := s) (k := k) n z ρ u v l ≡ y' v l [ZMOD (p : ℤ) ^ aux_sym_2524 ι κ φ n s l] := fun v l =>
    ((hcong v l).symm).of_dvd (pow_dvd_pow _ (aux_le_lem_7780 hn l))
  rw [← aeval_of_mvpoly_lem_80 p ρ B, sum_lem_226 _ _ A (fun a => auxDef_12410 k s * N < aux_sym_377 p (aux_sym_5845 (aux_sym_990 κ)) a)]
  set G := ev (aux_sym_1256.aux_sym_7932 p) (fun _ : κ => n) (aux_sym_8658 κ n p) (monomial B 1) with hG
  set σ := ev (aux_sym_1256.aux_sym_7932 p) (auxDef_536 κ n) (mvpolyAevalDef_35 (n := n) φ s p ρ) with hσ
  have aux_sym_8921 : ∀ a ∈ G.support, aux_sym_377 p (aux_sym_5845 (Finset.univ : Finset (Bool × κ))) a = aux_sym_377 p 1 B := fun a ha => by
    have e1 : aux_sym_377 p (1 : κ → ℝ) B = aux_sym_377 p (aux_sym_5845 (Finset.univ : Finset κ)) B := by
      congr 1; funext l; simp [aux_sym_5845]
    rw [e1, finsupp_eq_of_finset_lem_4 (p := p) (dep := auxDef_536 κ n) (n := n) (fun _ => le_rfl) _ a,
      finsupp_eq_of_finset_lem_4 (p := p) (dep := fun _ : κ => n) (n := n) (fun _ => le_rfl) _ B, finset_finsupp_lem p B a ha]
  have h_step_50906 : ∀ S : Finset (aux_sym_87 (auxDef_536 κ n)), S ⊆ G.support →
      ∑ a ∈ S, G.coeff a • σ (monomial a 1) * A ∈ aux_sym_8139 p (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) N :=
    fun S hS => Submodule.sum_mem _ fun a ha => by
      have h1 := finset_mem_of_mvpoly_lem_2 (φ := φ) (s := s) p hn hk ρ hρ a
      rw [aux_sym_8921 a (hS ha)] at h1
      have h2 := aux_sym_3570 (Submodule.smul_mem _ (G.coeff a) h1) hA
      exact aux_iff_lem_1151.2 fun b hb => (aux_sym_6919.1 h2 b hb).trans_lt hBN
  have hY : ∑ a ∈ G.support.filter (fun a => auxDef_12410 k s * N < aux_sym_377 p (aux_sym_5845 (aux_sym_990 κ)) a), G.coeff a • σ (monomial a 1) * A ∈
      submoduleComapDef (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) (y' (.inl ())))
        (aux_sym_5845 (aux_sym_7994 (ι := ι) (φ := φ) (s := s) κ)) (auxDef_12410 k s * N) := by
    refine h_step_29002 p (aux_sym_2524 ι κ φ n s) (aux_sym_5721 (s := s) (k := k) n z ρ u (.inl ())) (y' (.inl ())) _ _ (auxDef_12410 k s * N)
      (fun l _ => aux_sym_3024 _ l) subset_rfl ?_
    have h0 : wittDef_21 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_5721 (s := s) (k := k) n z ρ u (.inl ())) = 0 :=
      funext fun l => by simp [wittDef_21, aux_sym_5721]
    rw [h0, aux_eq_lem_5123]
    refine Submodule.sum_mem _ fun a ha => ?_
    have aux_sym_2090 := (Finset.mem_filter.1 ha).2
    have h1 := mem_of_mvpoly_lem_44 (φ := φ) (s := s) p hn ρ a
    have h2 : σ (monomial a 1) ∈ submoduleDef_80 p (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p)
        (aux_sym_5845 (aux_sym_7994 (ι := ι) (φ := φ) (s := s) κ)) (auxDef_12410 k s * N) :=
      aux_iff_lem_549.2 fun b hb => aux_sym_2090.trans_le (aux_iff_lem_1923.1 h1 b hb)
    have h3 := aux_mem_lem_1528 h2 (aux_iff_lem_1923.2 fun b _ => aux_le_lem_931 (hω _) b : A ∈ submoduleDef_52 p _ _ _ 0)
    rw [add_zero] at h3
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  have h_step_27836 : ∀ g : ι → Fin (aux_sym_1120 ι n s k + 1),
      ∑ a ∈ G.support.filter (fun a => ¬ auxDef_12410 k s * N < aux_sym_377 p (aux_sym_5845 (aux_sym_990 κ)) a), G.coeff a • σ (monomial a 1) * A ∈
        submoduleComapDef (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) (y' (.inr (.inr (i, g)))))
          (aux_sym_5845 (aux_sym_6772 (ι := ι) (φ := φ) κ i)) (2 * auxDef_12410 k s * N) := by
    intro g
    refine h_step_29002 p (aux_sym_2524 ι κ φ n s) (aux_sym_5721 (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))) (y' (.inr (.inr (i, g)))) _ _
      (2 * auxDef_12410 k s * N) (fun l _ => aux_sym_3024 _ l) subset_rfl ?_
    refine Submodule.sum_mem _ fun a ha => ?_
    obtain ⟨aux_sym_4153, aux_sym_2090⟩ := Finset.mem_filter.1 ha
    have hsplit : aux_sym_377 p (aux_sym_5845 (Finset.univ : Finset (Bool × κ))) a =
        aux_sym_377 p (aux_sym_5845 (aux_sym_990 κ)) a + aux_sym_377 p (aux_sym_5845 (aux_sym_991 κ)) a := by
      rw [← aux_eq_lem_11231]; congr 1; funext aux_sym_10091
      rcases aux_sym_10091 with ⟨b, c⟩; cases b <;> simp [aux_sym_5845, aux_sym_990, aux_sym_991]
    have hE : 2 * auxDef_12410 k s * N < aux_sym_377 p (aux_sym_5845 (aux_sym_991 κ)) a := by
      have := aux_sym_8921 a aux_sym_4153; push_neg at aux_sym_2090; linarith
    have h1 := mem_of_mvpoly_lem_103 (p := p) (φ := φ) (s := s) hn z ρ u i g a
    have h2 : σ (monomial a 1) ∈ submoduleComapDef (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p)
        (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_5721 (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))
        (aux_sym_5845 (aux_sym_6772 (ι := ι) (φ := φ) κ i)) (2 * auxDef_12410 k s * N) :=
      Submodule.mem_comap.2 (aux_iff_lem_549.2 fun b hb => hE.trans_le (aux_iff_lem_1923.1 h1 b hb))
    have h3 := aux_mem_lem_796 (hω _) h2 A
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  unfold aux_sym_5910
  refine ⟨add_mem (h_step_50906 _ (Finset.filter_subset _ _)) (h_step_50906 _ (Finset.filter_subset _ _)), ?_⟩
  show _ ∈ aux_sym_5434 p (aux_sym_2524 ι κ φ n s) N y' (aux_decl_973 κ n i) ⊔ aux_sym_5434 p (aux_sym_2524 ι κ φ n s) N y' (aux_sym_5747 κ n)
  refine Submodule.mem_sup.2 ⟨⟨_, h_step_50906 _ (Finset.filter_subset _ _)⟩, ?_, ⟨_, h_step_50906 _ (Finset.filter_subset _ _)⟩, hY, rfl⟩
  unfold aux_decl_973
  refine mem_of_prime_list_lem_4 p _ N y' _ _ (h_step_27836 _) fun x hx => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  exact h_step_27836 g

end aux_sym_5167.aux_sym_10514
