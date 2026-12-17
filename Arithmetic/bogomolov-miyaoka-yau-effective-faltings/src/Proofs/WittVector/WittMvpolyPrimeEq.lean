import Proofs.WittVector.WittMvpolyMatrix20

open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450

namespace aux_sym_5167.AuxNs2379

variable {p : ℕ} {K : Type} [Field K] {m : ℕ}

private theorem finsupp_eq_lem_148 {σ : Type} (s : ℤ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => s * (w v : ℤ)) a = s * Finsupp.weight w a := by
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]

private theorem finsupp_eq_lem_110 (b : aux_sym_87 (auxDef_2553 2 (m + 1))) :
    Finsupp.weight (fun v : aux_sym_384 (auxDef_2553 2 (m + 1)) => if v.1 = (0, 0) then 1 else 0) b =
      b ⟨(0, 0), Nat.succ_pos m⟩ := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finset.sum_eq_single ⟨(0, 0), Nat.succ_pos m⟩]
  · simp
  · intro v _ aux_sym_6589
    rw [ite_eq_right_iff.2 fun h => absurd (Subtype.ext h) aux_sym_6589]
    simp
  · intro h
    simp [Finsupp.notMem_support_iff.1 h]

private theorem finsupp_le_of_coeff_lem_3 {u ω : aux_sym_384 (auxDef_2553 2 (m + 1)) → ℤ}
    {z : aux_sym_3628 p (Fin 2) (AuxStruct4 K (auxDef_2553 2 (m + 1)))}
    (hz : ∀ v : aux_sym_384 (auxDef_2553 2 (m + 1)), (z v.1.1).coeff v.1.2 ∈ (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u).F (ω v))
    (a : aux_sym_87 (auxDef_2553 2 (m + 1))) :
    ∀ b ∈ (ev K _ z (monomial a 1)).support, Finsupp.weight u b ≤ Finsupp.weight ω a := by
  refine aux_sym_6310.finsupp_iff_of_mvpoly_lem_3.1 (aux_sym_6310.aux_sym_6440.aeval_of_mvpoly_lem _ (fun r => ?_) ω _ _ _ (fun v _ => hz v) fun b hb => ?_)
  · rw [algebraMap_eq]; exact aux_sym_6310.aux_mem_lem_2219 u r
  · rw [Finset.mem_singleton.1 (support_monomial_subset hb)]

private theorem coeff_eq_lem_175 :
    (aux_sym_3790 p (auxDef_2553 2 (m + 1)) K 0).coeff 0 = (X ⟨(0, 0), Nat.succ_pos m⟩ : AuxStruct4 K (auxDef_2553 2 (m + 1))) := by
  simp [aux_sym_3790]

private theorem coeff_mem_lem_31 {u : aux_sym_384 (auxDef_2553 2 (m + 1)) → ℤ} {c : ℕ → ℤ} (h₀ : 0 ≤ c 0)
    (h : ∀ j (hj : j < m + 1), 0 < j → u ⟨(0, j), hj⟩ ≤ c j) (j : ℕ) :
    (aux_sym_6310.aux_sym_3211 p (aux_sym_3790 p (auxDef_2553 2 (m + 1)) K 0).coeff).coeff j ∈ (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u).F (c j) := by
  simp only [aux_sym_6310.aux_sym_3211, aux_sym_3790, WittVector.coeff_mk]
  split_ifs with h₁ h₂
  · subst h₁; exact aux_sym_6310.aux_mono_lem_153 u h₀ (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u).one
  · exact aux_sym_6310.aux_mono_lem_153 u (h j h₂ (Nat.pos_of_ne_zero h₁)) (aux_sym_6310.aux_mem_lem_2527 u _)
  · exact zero_mem _

private theorem coeff_mem_lem_61 {u : aux_sym_384 (auxDef_2553 2 (m + 1)) → ℤ} {c : ℕ → ℤ}
    (h : ∀ j (hj : j < m + 1), u ⟨(1, j), hj⟩ ≤ c j) (j : ℕ) :
    (aux_sym_3790 p (auxDef_2553 2 (m + 1)) K 1).coeff j ∈ (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u).F (c j) := by
  simp only [aux_sym_3790, WittVector.coeff_mk]
  split_ifs with h₁
  · exact aux_sym_6310.aux_mono_lem_153 u (h j h₁) (aux_sym_6310.aux_mem_lem_2527 u _)
  · exact zero_mem _

private theorem finsupp_le_of_witt_prime_lem [Fact p.Prime] (e : ℕ) {u ω : aux_sym_384 (auxDef_2553 2 (m + 1)) → ℤ}
    (h₀ : ∀ j (hj : j < m + 1),
      (WittVector.teichmuller p (X ⟨(0, 0), Nat.succ_pos m⟩ : AuxStruct4 K (auxDef_2553 2 (m + 1))) *
        aux_sym_6310.aux_sym_3211 p (aux_sym_3790 p (auxDef_2553 2 (m + 1)) K 0).coeff ^ e).coeff j ∈
        (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u).F (ω ⟨(0, j), hj⟩))
    (h₁ : ∀ j (hj : j < m + 1),
      (aux_sym_3790 p (auxDef_2553 2 (m + 1)) K 1).coeff j ∈ (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u).F (ω ⟨(1, j), hj⟩))
    (a : aux_sym_87 (auxDef_2553 2 (m + 1))) :
    ∀ b ∈ (aux_sym_7565 p K m e (monomial a 1)).support, Finsupp.weight u b ≤ Finsupp.weight ω a := by
  rw [aux_sym_7565, coeff_eq_lem_175]
  refine finsupp_le_of_coeff_lem_3 (fun v => ?_) a
  obtain ⟨⟨l, j⟩, hj⟩ := v
  fin_cases l
  · exact h₀ j hj
  · exact h₁ j hj

private theorem le_of_prime_lem_34 [Fact p.Prime] [CharP K p] (s : ℤ) (e : ℕ)
    (a : aux_sym_87 (auxDef_2553 2 (m + 1))) :
    ∀ b ∈ (aux_sym_7565 p K m e (monomial a 1)).support,
      s * b ⟨(0, 0), Nat.succ_pos m⟩ ≤ s * aux_sym_8248 p a 0 := by
  intro b hb
  let u : aux_sym_384 (auxDef_2553 2 (m + 1)) → ℤ := fun v => s * ((if v.1 = (0, 0) then 1 else 0 : ℕ) : ℤ)
  have hW : aux_sym_6310.aux_sym_3264 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u) 0 m (aux_sym_6310.aux_sym_3211 p (aux_sym_3790 p (auxDef_2553 2 (m + 1)) K 0).coeff) :=
    fun j _ =>
      coeff_mem_lem_31 (m := m) (c := fun j => 0 * (p : ℤ) ^ j) (by simp)
        (fun j hj aux_sym_1391 => by simp [u, aux_sym_1391.ne']) j
  have hz := (aux_sym_6310.aux_sym_3264.aux_sym_8355 (m := m) (p := p)
    (aux_sym_6310.aux_mem_lem_2527 (R := K) u ⟨(0, 0), Nat.succ_pos m⟩)).mul
    (hW.pow e)
  have := finsupp_le_of_witt_prime_lem (u := u)
    (ω := fun v => s * ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ)) e
    (fun j hj => by simpa [u] using hz j (Nat.lt_succ_iff.mp hj))
    (fun j hj => by
      simpa [u] using
        coeff_mem_lem_61 (m := m) (u := u) (c := fun _ => 0) (fun j hj => by simp [u]) j)
    a b hb
  rwa [finsupp_eq_lem_148, finsupp_eq_lem_148, finsupp_eq_lem_110] at this

private theorem le_of_prime_lem_68 [Fact p.Prime] [CharP K p] (s : ℤ) (e : ℕ)
    (a : aux_sym_87 (auxDef_2553 2 (m + 1))) :
    ∀ b ∈ (aux_sym_7565 p K m e (monomial a 1)).support, s * aux_sym_8248 p b 1 ≤ s * aux_sym_8248 p a 1 := by
  intro b hb
  let u : aux_sym_384 (auxDef_2553 2 (m + 1)) → ℤ := fun v => s * ((if v.1.1 = 1 then p ^ v.1.2 else 0 : ℕ) : ℤ)
  have hW : aux_sym_6310.aux_sym_3264 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u) 0 m (aux_sym_6310.aux_sym_3211 p (aux_sym_3790 p (auxDef_2553 2 (m + 1)) K 0).coeff) :=
    fun j _ =>
      coeff_mem_lem_31 (m := m) (c := fun j => 0 * (p : ℤ) ^ j) (by simp)
        (fun j hj _ => by simp [u]) j
  have hz := (aux_sym_6310.aux_sym_3264.aux_sym_8355 (m := m) (p := p)
    (aux_sym_6310.aux_mem_lem_2527 (R := K) u ⟨(0, 0), Nat.succ_pos m⟩)).mul
    (hW.pow e)
  have := finsupp_le_of_witt_prime_lem (u := u) (ω := u) e
    (fun j hj => by simpa [u] using hz j (Nat.lt_succ_iff.mp hj))
    (fun j hj => by
      simpa [u] using coeff_mem_lem_61 (m := m) (u := u) (c := fun j => s * (p : ℤ) ^ j)
        (fun j hj => by simp [u]) j) a b hb
  rwa [finsupp_eq_lem_148, finsupp_eq_lem_148] at this

private theorem le_of_prime_lem_52 [Fact p.Prime] [CharP K p] (a : aux_sym_87 (auxDef_2553 2 (m + 1))) :
    ∀ b ∈ (aux_sym_7565 p K m 1 (monomial a 1)).support, aux_sym_8248 p b 0 ≤ 2 * aux_sym_8248 p a 0 := by
  intro b hb
  let u : aux_sym_384 (auxDef_2553 2 (m + 1)) → ℤ := fun v => 1 * ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ)
  have hW : aux_sym_6310.aux_sym_3264 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u) 1 m (aux_sym_6310.aux_sym_3211 p (aux_sym_3790 p (auxDef_2553 2 (m + 1)) K 0).coeff) :=
    fun j _ =>
      coeff_mem_lem_31 (m := m) (c := fun j => 1 * (p : ℤ) ^ j) (by simp)
        (fun j hj _ => by simp [u]) j
  have hz := (aux_sym_6310.aux_sym_3264.aux_sym_8355 (m := m) (p := p)
    (aux_sym_6310.aux_mem_lem_2527 (R := K) u ⟨(0, 0), Nat.succ_pos m⟩)).mul
    (hW.pow 1)
  have := finsupp_le_of_witt_prime_lem (u := u)
    (ω := fun v => 2 * ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ)) 1
    (fun j hj => by
      convert hz j (Nat.lt_succ_iff.mp hj) using 2
      simp [u])
    (fun j hj => by
      simpa [u] using
        coeff_mem_lem_61 (m := m) (u := u) (c := fun _ => 0) (fun j hj => by simp [u]) j)
    a b hb
  rw [finsupp_eq_lem_148, finsupp_eq_lem_148, one_mul] at this
  unfold aux_sym_8248
  exact_mod_cast this

private theorem le_of_prime_lem_2 [Fact p.Prime] [CharP K p] (e : ℕ) (a : aux_sym_87 (auxDef_2553 2 (m + 1))) :
    ∀ b ∈ (aux_sym_7565 p K m e (monomial a 1)).support, finsuppDef_17 p m b ≤ finsuppDef_17 p m a := by
  intro b hb
  let u : aux_sym_384 (auxDef_2553 2 (m + 1)) → ℤ := fun v => ((v.1.2 * p ^ v.1.2 : ℕ) : ℤ)
  have hm := aux_sym_6310.aux_mono_lem_153 (R := K) u
  have hW : aux_sym_6310.AuxNs5581 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u) 0 m (aux_sym_6310.aux_sym_3211 p (aux_sym_3790 p (auxDef_2553 2 (m + 1)) K 0).coeff) :=
    fun j _ =>
      coeff_mem_lem_31 (m := m) (c := fun j => (0 + j) * (p : ℤ) ^ j) (by simp)
        (fun j hj _ => by simp [u]) j
  have hT : aux_sym_6310.AuxNs5581 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u) 0 m
      (WittVector.teichmuller p (X ⟨(0, 0), Nat.succ_pos m⟩ : AuxStruct4 K (auxDef_2553 2 (m + 1)))) :=
    aux_sym_6310.aux_sym_3264.toR hm
      (aux_sym_6310.aux_sym_3264.aux_sym_8355 (by simpa [u] using aux_sym_6310.aux_mem_lem_2527 (R := K) u ⟨(0, 0), Nat.succ_pos m⟩))
  have hz := aux_sym_6310.AuxNs5581.mul hm hT (aux_sym_6310.AuxNs5581.pow hm hW e)
  have := finsupp_le_of_witt_prime_lem (u := u) (ω := u) e
    (fun j hj => by simpa [u] using hz j (Nat.lt_succ_iff.mp hj))
    (fun j hj => coeff_mem_lem_61 (m := m) (u := u) (c := fun j => ((j * p ^ j : ℕ) : ℤ))
      (fun j hj => le_rfl) j) a b hb
  rw [aux_sym_6310.finsupp_eq_lem_164, aux_sym_6310.finsupp_eq_lem_164] at this
  exact_mod_cast this

theorem aux_sym_3483 : primeDef_71 := by
  intro p _ K _ _ m e a
  refine ⟨fun b hb => ⟨?_, ?_, le_of_prime_lem_2 e a b hb⟩, fun b hb => ?_⟩
  · have h₁ := le_of_prime_lem_34 1 e a b hb
    have h₂ := le_of_prime_lem_34 (-1) e a b hb
    omega
  · have h₁ := le_of_prime_lem_68 1 e a b hb
    have h₂ := le_of_prime_lem_68 (-1) e a b hb
    omega
  · have h₁ := le_of_prime_lem_34 1 1 a b hb
    have h₂ := le_of_prime_lem_34 (-1) 1 a b hb
    have h₃ := le_of_prime_lem_52 a b hb
    omega

end aux_sym_5167.AuxNs2379
