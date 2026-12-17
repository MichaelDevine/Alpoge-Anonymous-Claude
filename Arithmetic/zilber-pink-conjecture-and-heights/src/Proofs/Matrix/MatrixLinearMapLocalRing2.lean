import Proofs.Matrix.MatrixLinearMapLocalRing
import Proofs.Matrix.MatrixIdealLocalRingDefs
import Proofs.Matrix.MatrixRingHomSubring4
import Proofs.Matrix.MatrixLocalRingSubring
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566.AuxNs3190
open Matrix aux_sym_6671.L aux_sym_10
open aux_sym_7836 (AuxNs4060)
variable {n l : ℕ} {H : AuxNs4060 n l} {Λ Λ' : AuxStruct24 l} {i j : Fin n} {m ε : ℤ} {β β' ν μ q : Fin l → ℤ}
variable (H Λ) in
def AuxNs165 (β : Fin l → ℤ) : Prop := ∃ i j m, AuxNs1361 H i j m β ∧ H.wt i ∈ Λ
theorem AuxNs165.aux_sym_191 (h : AuxNs165 H Λ β) : AuxNs165 H Λ (-β) := let ⟨i, j, m, c, k⟩ := h; ⟨j, i, m, c.symm, aux_mem_lem_1490 c.aux_sym_2786 k⟩
variable (H Λ) in
def aux_sym_2857 : AddSubgroup (Fin l → ℤ) where
  carrier := {q | ∃ s : Multiset (Fin l → ℤ), (∀ β ∈ s, AuxNs165 H Λ β) ∧ s.sum = q}
  zero_mem' := ⟨0, by simp, rfl⟩
  add_mem' := fun ⟨s, a, b⟩ ⟨t, c, d⟩ => ⟨s + t, fun β h => (Multiset.mem_add.1 h).elim (a β) (c β), by rw [Multiset.sum_add, b, d]⟩
  neg_mem' := fun ⟨s, a, b⟩ => ⟨s.map Neg.neg, Multiset.forall_mem_map_iff.2 fun β h => (a β h).aux_sym_191, by
    rw [Multiset.sum_map_neg', b]⟩
theorem AuxNs165.aux_decl_24 (h : AuxNs165 H Λ β) : β ∈ aux_sym_2857 H Λ := ⟨{β}, fun _ k => Multiset.mem_singleton.1 k ▸ h, Multiset.sum_singleton β⟩
variable (σ : Std H)
include σ
theorem eq_zero_of_sum_lem_18 (h : ∑ a, (H.wt a ⬝ᵥ q) ^ 2 = 0) : q = 0 := funext fun k => by
  obtain ⟨a, e⟩ := σ.base.1 k
  have := pow_eq_zero_iff two_ne_zero |>.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h a (Finset.mem_univ a))
  rwa [e, single_one_dotProduct] at this
theorem aux_eq_zero_lem_139 (h : q ∈ aux_sym_2857 H Λ) (k : ∀ i, H.wt i ∈ Λ → H.wt i ⬝ᵥ q = 0) : q = 0 := by
  obtain ⟨s, a, e⟩ := h
  suffices ∑ a, H.wt a ⬝ᵥ s.sum * H.wt a ⬝ᵥ q = 0 from eq_zero_of_sum_lem_18 σ (by simpa only [e, sq] using this)
  refine Multiset.sum_induction (fun y => ∑ a, H.wt a ⬝ᵥ y * H.wt a ⬝ᵥ q = 0) s (fun x y b c => by
    simp only [dotProduct_add, add_mul, Finset.sum_add_distrib, b, c, add_zero]) (by simp) fun β h => ?_
  obtain ⟨i, j, m, c, f⟩ := a β h
  have := c.aux_sym_7140 q
  rw [k i f, mul_zero] at this
  omega
theorem AuxNs165.aux_sym_8801 (c : AuxNs1361 H i j m β) (k : H.wt i ∈ Λ) (h : AuxNs165 H Λ β') : AuxNs165 H Λ (β' - (H.wt i ⬝ᵥ β') • β) := by
  obtain ⟨i', j', m', c', k'⟩ := h
  obtain ⟨a, e⟩ := σ.aux_mem_lem_2390 c ⟨i', rfl⟩
  have a0 : H.wt a ≠ 0 := fun z => c'.aux_sym_231 (by rw [← c.aux_sym_74 (H.wt i'), ← e, z, map_zero])
  obtain ⟨b, r, ν, d⟩ := σ.aux_lem_22895 a0
  refine ⟨a, b, r, ?_, e ▸ σ.aux_mem_lem_2154 (aux_sym_5287 c k) k'⟩
  convert d using 1
  refine dotProduct_eq _ _ fun v => ?_
  have := LinearMap.congr_fun (σ.conj (aux_sym_5287 c k) c' d e) (aux_sym_5566.aux_sym_8801 (H.wt i) β v)
  rw [Module.End.mul_apply, Module.End.mul_apply, c.aux_sym_74, aux_eq_lem_4051 (H.wt i'), map_sub, map_smul, c.aux_sym_74, ← e, aux_eq_lem_4051 (H.wt a),
    sub_right_inj] at this
  rw [dotProduct_comm ν, ← smul_left_injective ℤ a0 this, aux_eq_lem_14259, dotProduct_comm _ v, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, mul_comm]
theorem aux_sym_50 (c : AuxNs1361 H i j m β) (k : H.wt i ∈ Λ) (h : AuxNs165 H Λ β') (f : H.wt i ⬝ᵥ β' < 0) : β + β' = 0 ∨ AuxNs165 H Λ (β + β') := by
  have a := AuxNs165.aux_sym_8801 σ c k h
  obtain ⟨i', j', m', c', k'⟩ := h
  have a' := AuxNs165.aux_sym_8801 σ c' k' ⟨i, j, m, c, k⟩
  have e := c.aux_sym_7140 β'
  have e' := c'.aux_sym_7140 β
  have p := c.aux_sym_233
  have p' := c'.aux_sym_233
  simp only [mul_comm (H.wt _ ⬝ᵥ β')] at e'
  obtain f1 | f1 : H.wt i ⬝ᵥ β' = -1 ∨ H.wt i ⬝ᵥ β' = -2 := by have := c'.aux_sym_2926 i; omega
  · exact Or.inr (by simpa only [f1, neg_smul, one_smul, sub_neg_eq_add, add_comm] using a)
  obtain f2 | f2 : H.wt i' ⬝ᵥ β = -1 ∨ H.wt i' ⬝ᵥ β = -2 := by
    have := c.aux_sym_2926 i'
    have : H.wt i' ⬝ᵥ β < 0 := by_contra fun z => by nlinarith [mul_nonneg p'.le (not_lt.1 z)]
    omega
  · exact Or.inr (by simpa only [f2, neg_smul, one_smul, sub_neg_eq_add] using a')
  refine Or.inl (eq_zero_of_sum_lem_18 σ ?_)
  simp only [dotProduct_add, add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  rw [f1] at e
  rw [f2] at e'
  linarith
theorem aux_eq_lem_13360 (e0 : 0 < ε) (hq : q ∈ aux_sym_2857 H Λ) (a : ∀ i, H.wt i ∈ Λ → |H.wt i ⬝ᵥ ν| ≤ ε ∧ (ε ∣ H.wt i ⬝ᵥ ν → H.wt i ∈ Λ'))
    (b : ∀ i, H.wt i ∈ Λ → |H.wt i ⬝ᵥ μ| ≤ ε) (e : ν = μ + ε • q) : ∃ ω ∈ aux_sym_1475 H Λ', ∀ v, ω v ⬝ᵥ ν = v ⬝ᵥ μ := by
  obtain ⟨s, h, rfl⟩ := hq
  induction hN : s.card using Nat.strong_induction_on generalizing s ν with
  | _ N ih =>
  subst hN
  rcases s.empty_or_exists_mem with rfl | ⟨β, z⟩
  · exact ⟨1, one_mem _, fun v => by simp [e]⟩
  obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem z
  obtain ⟨⟨i, j, m, c, k⟩, h⟩ := Multiset.forall_mem_cons.1 h
  by_cases f : ∃ β' ∈ s, H.wt i ⬝ᵥ β' < 0
  · obtain ⟨β', z', f⟩ := f
    obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem z'
    obtain ⟨h', h⟩ := Multiset.forall_mem_cons.1 h
    rw [Multiset.sum_cons, Multiset.sum_cons, ← add_assoc β] at e
    rcases aux_sym_50 σ c k h' f with g | g
    · exact ih _ (by simp only [Multiset.card_cons]; omega) a s h (by rwa [g, zero_add] at e) rfl
    · exact ih _ (by simp only [Multiset.card_cons]; omega) a _ (Multiset.forall_mem_cons.2 ⟨g, h⟩)
        (by rwa [Multiset.sum_cons]) rfl
  have f1 : H.wt i ⬝ᵥ ν = ε := by
    have p : 0 ≤ H.wt i ⬝ᵥ s.sum := Multiset.sum_induction (fun y => 0 ≤ H.wt i ⬝ᵥ y) s
      (fun x y b c => dotProduct_add _ x y ▸ add_nonneg b c) (dotProduct_zero _).ge fun β' h => not_lt.1 fun z => f ⟨_, h, z⟩
    have := congrArg (H.wt i ⬝ᵥ ·) e
    simp only [Multiset.sum_cons, dotProduct_add, dotProduct_smul, c.two, smul_eq_mul] at this
    nlinarith [abs_le.1 (a i k).1, abs_le.1 (b i k), mul_nonneg e0.le p]
  have f2 : ∀ v, aux_sym_5566.aux_sym_8801 (H.wt i) β v ⬝ᵥ ν = v ⬝ᵥ (ν - ε • β) := fun v => by
    rw [aux_eq_lem_14259, f1, dotProduct_sub, dotProduct_smul, smul_eq_mul, mul_comm]
  obtain ⟨ω, p, r⟩ := ih _ (by simp) (ν := ν - ε • β) (fun d g => by
    obtain ⟨d', g'⟩ := σ.aux_mem_lem_2390 c ⟨d, rfl⟩
    refine ⟨by rw [← f2, ← g']; exact (a d' (g' ▸ σ.aux_mem_lem_2154 (aux_sym_5287 c k) g)).1, fun z => (a d g).2 ?_⟩
    rw [dotProduct_sub, dotProduct_smul] at z
    exact (dvd_sub_left (dvd_mul_right _ _)).1 z) s h (by rw [e, Multiset.sum_cons]; module) rfl
  exact ⟨_, mul_mem (aux_sym_5287 c ((a i k).2 (f1 ▸ dvd_rfl))) p, fun v => (f2 _).trans (r v)⟩
theorem aux_lem_9534 (e0 : 0 < ε) (ν) : ∃ η, ∀ i, |H.wt i ⬝ᵥ (ν - ε • η)| ≤ ε := by
  let f := fun η : Fin l → ℤ => (∑ a, (H.wt a ⬝ᵥ (ν - ε • η)) ^ 2).toNat
  have k : ∀ i, H.wt i ⬝ᵥ (ν - ε • Function.argmin f) ≤ ε := fun i => not_lt.1 fun z => by
    obtain ⟨j, m, β, c⟩ := σ.aux_lem_22895 (aux_sym_3209 (e0.trans z).ne')
    have a := Function.argmin_le f (Function.argmin f + β)
    have b := c.aux_sym_7140 (ν - ε • Function.argmin f)
    rw [Int.toNat_le, Int.toNat_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _), smul_add, ← sub_sub] at a
    generalize ν - ε • Function.argmin f = y at *
    have : ∑ a, (H.wt a ⬝ᵥ (y - ε • β)) ^ 2 = ∑ a, (H.wt a ⬝ᵥ y) ^ 2 - ε * (2 * ∑ a, H.wt a ⬝ᵥ β * H.wt a ⬝ᵥ y) +
        ε ^ 2 * ∑ a, (H.wt a ⬝ᵥ β) ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, dotProduct_sub, dotProduct_smul,
        smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    nlinarith [mul_pos (mul_pos e0 c.aux_sym_233) (sub_pos.2 z)]
  refine ⟨_, fun i => abs_le.2 ⟨?_, k i⟩⟩
  obtain ⟨j, e⟩ := aux_sym_2786 σ i
  have := k j
  rw [aux_eq_lem_16109 e] at this
  omega
omit σ

variable {R : Type} [CommRing R] {A : Subring R} {g g' : aux_sym_5046 n R}
theorem aux_eq_lem_12810 (γ : aux_sym_8465 H A) {ω} (h : ω ∈ aux_sym_1475 H Λ) : ∃ s ∈ G H Λ A, ∃ w, aux_sym_87 H w s ∧ ∀ v, w v = ω v := by
  obtain ⟨s, a, w, b, c⟩ := γ.subring_eq_lem_2 h
  exact ⟨_, aux_sym_5801 γ.two a, w, fun i j f => congrArg Subtype.val (b i j f), LinearMap.congr_fun c⟩
theorem mem_of_ring_hom_subring_lem {R' : Type} [CommRing R'] (φ : R →+* R') (h2 : IsUnit (2 : R)) {A' : Subring R'} (k : ∀ a ∈ A, φ a ∈ A')
    (h : g ∈ G H Λ A) : g.map φ ∈ G H Λ A' :=
  (sup_le (aux_sym_10381 fun ν u p q => show φ.mapMatrix _ ∈ G H Λ A' from aux_sym_10593 φ ν u ▸ aux_sym_10.aux_lem_7219 (aux_mem_lem_1549 ν (k _ p) (k _ q)))
    (aux_sym_2393 fun i a b c d => show φ.mapMatrix _ ∈ G H Λ A' from aux_sym_1708 φ h2 i c ▸ aux_sym_10.aux_mem_lem_2281 a b (k _ d)) :
      T H A ⊔ U H A Λ ≤ (G H Λ A').comap (φ.mapMatrix : aux_sym_5046 n R →+* aux_sym_5046 n R')) h
theorem mem_of_ring_hom_lem_22 {R' : Type} [CommRing R'] (φ : R →+* R') (h2 : IsUnit (2 : R)) {Ψ} (h : g ∈ U H A Ψ) : g.map φ ∈ U H ⊤ Ψ :=
  aux_sym_2393 (M := (U H ⊤ Ψ).comap φ.mapMatrix) (fun i a b c _ => show φ.mapMatrix _ ∈ U H ⊤ Ψ from
    aux_sym_1708 φ h2 i c ▸ aux_sym_10.aux_mem_lem_1901 a b trivial) h
theorem aux_sym_3547 [IsLocalRing A] (γ : aux_sym_8465 H A) (δ : AuxNs1249 H A) (h : g ∈ G H Λ A) (k : ∀ a b, H.wt a ⬝ᵥ ν ≠ H.wt b ⬝ᵥ ν → g a b = 0) :
    g ∈ G H (aux_sym_1389 Λ ν) A := by
  have γ' := (δ.map A.subtype).toAuxStruct77
  have : Nontrivial R := A.subtype_injective.nontrivial
  obtain ⟨u, a, m, b, u', c, e⟩ := δ.aux_sym_187 (fun _ _ => γ.aux_lem_17084 δ) (ν := ν) h fun a b f r _ => by
    rw [k a b (by rw [sub_dotProduct] at f; omega), zero_mul]
    exact zero_ne_one
  obtain ⟨w, d, e'⟩ := aux_lem_11867 γ' a
  have s : ∀ {M : aux_sym_5046 n R}, M ∈ AuxStruct242 H R (aux_sym_1389 Λ ν) → ∀ {y ρ}, y ∈ aux_sym_10408 H Λ A ρ → ρ = ν ∨ ρ = -ν →
      (y - 1) * M ∈ AuxStruct242 H R {v | v ⬝ᵥ ν ≠ 0} ∧ M * (y - 1) ∈ AuxStruct242 H R {v | v ⬝ᵥ ν ≠ 0} := fun p y ρ r t => by
    have := ((aux_sym_4018 γ').1 (aux_mem_lem_297 r)).2
    have z : ∀ v ∈ aux_sym_326 Λ ρ 0, v ⬝ᵥ ν ≠ 0 := fun v f z => by
      rcases t with rfl | rfl <;> simpa [z] using f.2
    exact ⟨aux_mem_lem_1909 this p fun v f w f' => by simpa [add_dotProduct, (aux_iff_lem_1787.1 f').2] using z v f,
      aux_mem_lem_1909 p this fun w f' v f => by simpa [add_dotProduct, (aux_iff_lem_1787.1 f').2] using z v f⟩
  have aux_sym_6713 : g ∈ AuxStruct242 H R (aux_sym_1389 Λ ν) := fun i j f => by_contra fun z => f (aux_iff_lem_1787.2 ⟨by_contra fun y => z (aux_mem_lem_1235 h i j y), by
    rw [sub_dotProduct, sub_eq_zero]; exact by_contra fun y => z (k i j y)⟩)
  have := aux_sym_9410 (sub_mem aux_sym_6713 (aux_mem_lem_1235 b)) (show g - m ∈ AuxStruct242 H R {v | v ⬝ᵥ ν ≠ 0} from by
    convert sub_mem (s (aux_mem_lem_1235 b) c (.inl rfl)).2 (s aux_sym_6713 d (.inr rfl)).1 using 1
    rw [sub_mul, mul_sub, show w * g = m * u' by rw [e, mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e', one_mul]]
    noncomm_ring) fun v f z => z (aux_iff_lem_1787.1 f).2
  exact sub_eq_zero.1 this ▸ b
end aux_sym_6671.aux_sym_5566.AuxNs3190
