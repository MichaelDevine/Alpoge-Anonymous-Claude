import Proofs.WittVector.WittMvpolyFinsetEq
import Proofs.WittVector.WittMvpolyRingHom7

open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450

namespace aux_sym_5167.AuxNs2379

variable {p : ℕ} {K : Type} [Field K] {m : ℕ}

private theorem finsupp_eq_lem_115 (b : aux_sym_87 (auxDef_2553 2 (m + 1))) :
    Finsupp.weight (fun v : aux_sym_384 (auxDef_2553 2 (m + 1)) => if v.1 = (0, 0) then 1 else 0) b =
      b ⟨(0, 0), Nat.succ_pos m⟩ := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finset.sum_eq_single ⟨(0, 0), Nat.succ_pos m⟩]
  · simp
  · intro v _ aux_sym_6589
    rw [ite_eq_right_iff.2 fun h => absurd (Subtype.ext h) aux_sym_6589]
    simp
  · intro h
    simp [Finsupp.notMem_support_iff.1 h]

private theorem coeff_mem_lem_61 {u : aux_sym_384 (auxDef_2553 2 (m + 1)) → ℤ} {c : ℕ → ℤ}
    (hle : ∀ j (hj : j < m + 1), u ⟨(1, j), hj⟩ ≤ c j) (j : ℕ) :
    (aux_sym_3790 p (auxDef_2553 2 (m + 1)) K 1).coeff j ∈ (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u).F (c j) := by
  simp only [aux_sym_3790, WittVector.coeff_mk]
  split_ifs with hj
  · exact aux_sym_6310.aux_mono_lem_153 u (hle j hj) (aux_sym_6310.aux_mem_lem_2527 u _)
  · exact zero_mem _

private theorem witt_coeff_of_prime_lem_3 [Fact p.Prime] (e : ℕ) {u : aux_sym_384 (auxDef_2553 2 (m + 1)) → ℤ} {δ : ℤ}
    (hδ : 0 ≤ δ)
    (hle : ∀ j (hj : j < m + 1), 0 < j → u ⟨(0, j), hj⟩ ≤ δ * (p : ℤ) ^ j) :
    aux_sym_6310.aux_sym_3264 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u) (u ⟨(0, 0), Nat.succ_pos m⟩ + e * δ) m
      (WittVector.teichmuller p (X ⟨(0, 0), Nat.succ_pos m⟩ : AuxStruct4 K (auxDef_2553 2 (m + 1))) *
        aux_sym_6310.aux_sym_3211 p (aux_sym_3790 p (auxDef_2553 2 (m + 1)) K 0).coeff ^ e) :=
  have aux_sym_3753 : aux_sym_6310.aux_sym_3264 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u) δ m (aux_sym_6310.aux_sym_3211 p (aux_sym_3790 p (auxDef_2553 2 (m + 1)) K 0).coeff) :=
    fun j _ => coeff_mem_lem_44 0 (c := fun j => δ * (p : ℤ) ^ j) (by simpa using hδ) hle j
  (aux_sym_6310.aux_sym_3264.aux_sym_8355 (aux_sym_6310.aux_mem_lem_2527 u _)).mul (aux_sym_3753.pow e)

private theorem finsupp_le_of_witt_prime_lem [Fact p.Prime] (e : ℕ) {u ω : aux_sym_384 (auxDef_2553 2 (m + 1)) → ℤ}
    (h_step_35130 : ∀ j (hj : j < m + 1),
      (WittVector.teichmuller p (X ⟨(0, 0), Nat.succ_pos m⟩ : AuxStruct4 K (auxDef_2553 2 (m + 1))) *
        aux_sym_6310.aux_sym_3211 p (aux_sym_3790 p (auxDef_2553 2 (m + 1)) K 0).coeff ^ e).coeff j ∈
        (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u).F (ω ⟨(0, j), hj⟩))
    (h_step_29447 : ∀ j (hj : j < m + 1),
      (aux_sym_3790 p (auxDef_2553 2 (m + 1)) K 1).coeff j ∈ (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u).F (ω ⟨(1, j), hj⟩))
    (a : aux_sym_87 (auxDef_2553 2 (m + 1))) :
    ∀ b ∈ (aux_sym_7565 p K m e (monomial a 1)).support, Finsupp.weight u b ≤ Finsupp.weight ω a := by
  rw [aux_sym_7565, AuxNs5079.coeff_eq_lem_45 (dep := auxDef_2553 2 (m + 1)) (l := 0) (Nat.succ_pos m)]
  refine finsupp_le_of_coeff_lem (fun v => ?_) a
  obtain ⟨⟨l, j⟩, hj⟩ := v
  fin_cases l
  · exact h_step_35130 j hj
  · exact h_step_29447 j hj

private theorem le_of_prime_lem_34 [Fact p.Prime] (s : ℤ) (e : ℕ)
    (a : aux_sym_87 (auxDef_2553 2 (m + 1))) :
    ∀ b ∈ (aux_sym_7565 p K m e (monomial a 1)).support,
      s * b ⟨(0, 0), Nat.succ_pos m⟩ ≤ s * aux_sym_8248 p a 0 := by
  intro b hb
  let u : aux_sym_384 (auxDef_2553 2 (m + 1)) → ℤ := fun v => s * ((if v.1 = (0, 0) then 1 else 0 : ℕ) : ℤ)
  have h_step_35130 := witt_coeff_of_prime_lem_3 (p := p) (K := K) e (u := u) le_rfl fun j _ aux_sym_1391 => by
    simp [u, aux_sym_1391.ne']
  have h_step_39268 := finsupp_le_of_witt_prime_lem (u := u)
    (ω := fun v => s * ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ)) e
    (fun j hj => by simpa [u] using h_step_35130 j (Nat.lt_succ_iff.mp hj))
    (fun j hj => by
      simpa [u] using
        coeff_mem_lem_61 (m := m) (u := u) (c := fun _ => 0) (fun j hj => by simp [u]) j)
    a b hb
  rwa [finsupp_eq_lem_36, finsupp_eq_lem_36, finsupp_eq_lem_115] at h_step_39268

private theorem le_of_prime_lem_4 [Fact p.Prime] (s : ℤ) (e : ℕ)
    (a : aux_sym_87 (auxDef_2553 2 (m + 1))) :
    ∀ b ∈ (aux_sym_7565 p K m e (monomial a 1)).support, s * aux_sym_8248 p b 1 ≤ s * aux_sym_8248 p a 1 := by
  intro b hb
  let u : aux_sym_384 (auxDef_2553 2 (m + 1)) → ℤ := fun v => s * ((if v.1.1 = 1 then p ^ v.1.2 else 0 : ℕ) : ℤ)
  have h_step_35130 := witt_coeff_of_prime_lem_3 (p := p) (K := K) e (u := u) le_rfl fun j _ _ => by simp [u]
  have h_step_39268 := finsupp_le_of_witt_prime_lem (u := u) (ω := u) e
    (fun j hj => by simpa [u] using h_step_35130 j (Nat.lt_succ_iff.mp hj))
    (fun j hj => by
      simpa [u] using coeff_mem_lem_61 (m := m) (u := u) (c := fun j => s * (p : ℤ) ^ j)
        (fun j hj => by simp [u]) j) a b hb
  rwa [finsupp_eq_lem_36, finsupp_eq_lem_36] at h_step_39268

private theorem le_of_prime_lem_37 [Fact p.Prime] (a : aux_sym_87 (auxDef_2553 2 (m + 1))) :
    ∀ b ∈ (aux_sym_7565 p K m 1 (monomial a 1)).support, aux_sym_8248 p b 0 ≤ 2 * aux_sym_8248 p a 0 := by
  intro b hb
  let u : aux_sym_384 (auxDef_2553 2 (m + 1)) → ℤ := fun v => ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ)
  have h_step_35130 := witt_coeff_of_prime_lem_3 (p := p) (K := K) 1 (u := u) zero_le_one fun j _ _ => by simp [u]
  have h_step_39268 := finsupp_le_of_witt_prime_lem (u := u)
    (ω := fun v => 2 * ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ)) 1
    (fun j hj => by simpa [u] using h_step_35130 j (Nat.lt_succ_iff.mp hj))
    (fun j hj => by
      simpa [u] using
        coeff_mem_lem_61 (m := m) (u := u) (c := fun _ => 0) (fun j hj => by simp [u]) j)
    a b hb
  rw [finsupp_eq_lem_36, aux_sym_6310.finsupp_eq_lem_164] at h_step_39268
  unfold aux_sym_8248
  exact_mod_cast h_step_39268

private theorem le_of_prime_lem_47 [Fact p.Prime] [CharP K p] (e : ℕ) (a : aux_sym_87 (auxDef_2553 2 (m + 1))) :
    ∀ b ∈ (aux_sym_7565 p K m e (monomial a 1)).support, finsuppDef_17 p m b ≤ finsuppDef_17 p m a := by
  intro b hb
  let u : aux_sym_384 (auxDef_2553 2 (m + 1)) → ℤ := fun v => ((v.1.2 * p ^ v.1.2 : ℕ) : ℤ)
  have hm := aux_sym_6310.aux_mono_lem_153 (R := K) u
  have aux_sym_3753 : aux_sym_6310.AuxNs5581 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u) 0 m (aux_sym_6310.aux_sym_3211 p (aux_sym_3790 p (auxDef_2553 2 (m + 1)) K 0).coeff) :=
    fun j _ => by
      simpa using coeff_mem_lem_44 (dep := auxDef_2553 2 (m + 1)) 0 (c := fun j => j * (p : ℤ) ^ j)
        (by simp) (fun j hj _ => by simp [u]) j
  have h_step_13405 : aux_sym_6310.AuxNs5581 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K u) 0 m
      (WittVector.teichmuller p (X ⟨(0, 0), Nat.succ_pos m⟩ : AuxStruct4 K (auxDef_2553 2 (m + 1)))) :=
    aux_sym_6310.aux_sym_3264.toR hm
      (aux_sym_6310.aux_sym_3264.aux_sym_8355 (by simpa [u] using aux_sym_6310.aux_mem_lem_2527 (R := K) u ⟨(0, 0), Nat.succ_pos m⟩))
  have h_step_35130 := aux_sym_6310.AuxNs5581.mul hm h_step_13405 (aux_sym_6310.AuxNs5581.pow hm aux_sym_3753 e)
  have h_step_39268 := finsupp_le_of_witt_prime_lem (u := u) (ω := u) e
    (fun j hj => by simpa [u] using h_step_35130 j (Nat.lt_succ_iff.mp hj))
    (fun j hj => coeff_mem_lem_61 (m := m) (u := u) (c := fun j => ((j * p ^ j : ℕ) : ℤ))
      (fun j hj => le_rfl) j) a b hb
  rw [aux_sym_6310.finsupp_eq_lem_164, aux_sym_6310.finsupp_eq_lem_164] at h_step_39268
  exact_mod_cast h_step_39268

theorem aux_sym_3483 : primeDef_71 := by
  intro p _ K _ _ m e a
  refine ⟨fun b hb => ⟨?_, ?_, le_of_prime_lem_47 e a b hb⟩, fun b hb => ?_⟩
  · have hle := le_of_prime_lem_34 1 e a b hb
    have aux_sym_1561 := le_of_prime_lem_34 (-1) e a b hb
    omega
  · have hle := le_of_prime_lem_4 1 e a b hb
    have aux_sym_1561 := le_of_prime_lem_4 (-1) e a b hb
    omega
  ·
    have aux_sym_1561 := le_of_prime_lem_34 (-1) 1 a b hb
    have h_step_50472 := le_of_prime_lem_37 a b hb
    omega

end aux_sym_5167.AuxNs2379
