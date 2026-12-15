import Proofs.CoreArithmetic.MatrixLinearNs1452MatrixLinearEq
import Proofs.CoreArithmetic.MatrixLinearNs2CombinatoricsGraphNs1016
import Proofs.CoreArithmetic.MatrixLinearNs2CoreArithmeticEqPart2
import Proofs.CoreArithmetic.MatrixLinearNs2ArtinGaloisJoin
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1452.CoreArithmeticNs1874
open Matrix PureShimura.L MatrixLinearNs2
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l : ℕ} {H : ArtinGaloisNs1828 n l} {Λ Λ' : ArtinGaloisFramesNs l} {i j : Fin n} {m ε : ℤ} {β β' ν μ q : Fin l → ℤ}
variable (H Λ) in
def MatrixLinearNs44 (β : Fin l → ℤ) : Prop := ∃ i j m, MatrixLinearNs510 H i j m β ∧ H.wt i ∈ Λ
theorem MatrixLinearNs44.mvpoly_poly_eq_lem_14 (h : MatrixLinearNs44 H Λ β) : MatrixLinearNs44 H Λ (-β) := let ⟨i, j, m, c, k⟩ := h; ⟨j, i, m, c.symm, artin_galois_mem_lem_760 c.matrix_linear_eq_lem_3368 k⟩
variable (H Λ) in
def ArtinGaloisNs842 : AddSubgroup (Fin l → ℤ) where
  carrier := {q | ∃ s : Multiset (Fin l → ℤ), (∀ β ∈ s, MatrixLinearNs44 H Λ β) ∧ s.sum = q}
  zero_mem' := ⟨0, by simp, rfl⟩
  add_mem' := fun ⟨s, a, b⟩ ⟨t, c, d⟩ => ⟨s + t, fun β h => (Multiset.mem_add.1 h).elim (a β) (c β), by rw [Multiset.sum_add, b, d]⟩
  neg_mem' := fun ⟨s, a, b⟩ => ⟨s.map Neg.neg, Multiset.forall_mem_map_iff.2 fun β h => (a β h).mvpoly_poly_eq_lem_14, by
    rw [Multiset.sum_map_neg', b]⟩
theorem MatrixLinearNs44.sumDef (h : MatrixLinearNs44 H Λ β) : β ∈ ArtinGaloisNs842 H Λ := ⟨{β}, fun _ k => Multiset.mem_singleton.1 k ▸ h, Multiset.sum_singleton β⟩
variable (σ : Std H)
include σ
theorem combinatorics_graph_eq_zero_of_sum_lem_16 (h : ∑ a, (H.wt a ⬝ᵥ q) ^ 2 = 0) : q = 0 := funext fun k => by
  obtain ⟨a, e⟩ := σ.base.1 k
  have := pow_eq_zero_iff two_ne_zero |>.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h a (Finset.mem_univ a))
  rwa [e, single_one_dotProduct] at this
theorem combinatorics_graph_eq_zero_lem_34 (h : q ∈ ArtinGaloisNs842 H Λ) (k : ∀ i, H.wt i ∈ Λ → H.wt i ⬝ᵥ q = 0) : q = 0 := by
  obtain ⟨s, a, e⟩ := h
  suffices ∑ a, H.wt a ⬝ᵥ s.sum * H.wt a ⬝ᵥ q = 0 from combinatorics_graph_eq_zero_of_sum_lem_16 σ (by simpa only [e, sq] using this)
  refine Multiset.sum_induction (fun y => ∑ a, H.wt a ⬝ᵥ y * H.wt a ⬝ᵥ q = 0) s (fun x y b c => by
    simp only [dotProduct_add, add_mul, Finset.sum_add_distrib, b, c, add_zero]) (by simp) fun β h => ?_
  obtain ⟨i, j, m, c, f⟩ := a β h
  have := c.sum_eq_lem_1672 q
  rw [k i f, mul_zero] at this
  omega
theorem MatrixLinearNs44.norm_le_lem_972 (c : MatrixLinearNs510 H i j m β) (k : H.wt i ∈ Λ) (h : MatrixLinearNs44 H Λ β') : MatrixLinearNs44 H Λ (β' - (H.wt i ⬝ᵥ β') • β) := by
  obtain ⟨i', j', m', c', k'⟩ := h
  obtain ⟨a, e⟩ := σ.abs_mem_lem_374 c ⟨i', rfl⟩
  have a0 : H.wt a ≠ 0 := fun z => c'.polynomial_rings_prop_lem_12 (by rw [← c.core_arithmetic_le_lem_14 (H.wt i'), ← e, z, map_zero])
  obtain ⟨b, r, ν, d⟩ := σ.matrix_linear_exists_lem_1036 a0
  refine ⟨a, b, r, ?_, e ▸ σ.core_arithmetic_mem_lem_1036 (core_arithmetic_le_lem_3198 c k) k'⟩
  convert d using 1
  refine dotProduct_eq _ _ fun v => ?_
  have := LinearMap.congr_fun (σ.conj (core_arithmetic_le_lem_3198 c k) c' d e) (MatrixLinearNs1452.norm_le_lem_972 (H.wt i) β v)
  rw [Module.End.mul_apply, Module.End.mul_apply, c.core_arithmetic_le_lem_14, core_arithmetic_eq_lem_6166 (H.wt i'), map_sub, map_smul, c.core_arithmetic_le_lem_14, ← e, core_arithmetic_eq_lem_6166 (H.wt a),
    sub_right_inj] at this
  rw [dotProduct_comm ν, ← smul_left_injective ℤ a0 this, core_arithmetic_eq_lem_22156, dotProduct_comm _ v, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, mul_comm]
theorem submoduleSubmoduleDef (c : MatrixLinearNs510 H i j m β) (k : H.wt i ∈ Λ) (h : MatrixLinearNs44 H Λ β') (f : H.wt i ⬝ᵥ β' < 0) : β + β' = 0 ∨ MatrixLinearNs44 H Λ (β + β') := by
  have a := MatrixLinearNs44.norm_le_lem_972 σ c k h
  obtain ⟨i', j', m', c', k'⟩ := h
  have a' := MatrixLinearNs44.norm_le_lem_972 σ c' k' ⟨i, j, m, c, k⟩
  have e := c.sum_eq_lem_1672 β'
  have e' := c'.sum_eq_lem_1672 β
  have p := c.nat_deg_exists_lem_2
  have p' := c'.nat_deg_exists_lem_2
  simp only [mul_comm (H.wt _ ⬝ᵥ β')] at e'
  obtain f1 | f1 : H.wt i ⬝ᵥ β' = -1 ∨ H.wt i ⬝ᵥ β' = -2 := by have := c'.IsMvpolyPolyCardExistsPred10 i; omega
  · exact Or.inr (by simpa only [f1, neg_smul, one_smul, sub_neg_eq_add, add_comm] using a)
  obtain f2 | f2 : H.wt i' ⬝ᵥ β = -1 ∨ H.wt i' ⬝ᵥ β = -2 := by
    have := c.IsMvpolyPolyCardExistsPred10 i'
    have : H.wt i' ⬝ᵥ β < 0 := by_contra fun z => by nlinarith [mul_nonneg p'.le (not_lt.1 z)]
    omega
  · exact Or.inr (by simpa only [f2, neg_smul, one_smul, sub_neg_eq_add] using a')
  refine Or.inl (combinatorics_graph_eq_zero_of_sum_lem_16 σ ?_)
  simp only [dotProduct_add, add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  rw [f1] at e
  rw [f2] at e'
  linarith
theorem combinatorics_graph_exists_of_abs_lem (e0 : 0 < ε) (hq : q ∈ ArtinGaloisNs842 H Λ) (a : ∀ i, H.wt i ∈ Λ → |H.wt i ⬝ᵥ ν| ≤ ε ∧ (ε ∣ H.wt i ⬝ᵥ ν → H.wt i ∈ Λ'))
    (b : ∀ i, H.wt i ∈ Λ → |H.wt i ⬝ᵥ μ| ≤ ε) (e : ν = μ + ε • q) : ∃ ω ∈ coreArithmeticDef_392 H Λ', ∀ v, ω v ⬝ᵥ ν = v ⬝ᵥ μ := by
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
    rcases submoduleSubmoduleDef σ c k h' f with g | g
    · exact ih _ (by simp only [Multiset.card_cons]; omega) a s h (by rwa [g, zero_add] at e) rfl
    · exact ih _ (by simp only [Multiset.card_cons]; omega) a _ (Multiset.forall_mem_cons.2 ⟨g, h⟩)
        (by rwa [Multiset.sum_cons]) rfl
  have f1 : H.wt i ⬝ᵥ ν = ε := by
    have p : 0 ≤ H.wt i ⬝ᵥ s.sum := Multiset.sum_induction (fun y => 0 ≤ H.wt i ⬝ᵥ y) s
      (fun x y b c => dotProduct_add _ x y ▸ add_nonneg b c) (dotProduct_zero _).ge fun β' h => not_lt.1 fun z => f ⟨_, h, z⟩
    have := congrArg (H.wt i ⬝ᵥ ·) e
    simp only [Multiset.sum_cons, dotProduct_add, dotProduct_smul, c.two, smul_eq_mul] at this
    nlinarith [abs_le.1 (a i k).1, abs_le.1 (b i k), mul_nonneg e0.le p]
  have f2 : ∀ v, MatrixLinearNs1452.norm_le_lem_972 (H.wt i) β v ⬝ᵥ ν = v ⬝ᵥ (ν - ε • β) := fun v => by
    rw [core_arithmetic_eq_lem_22156, f1, dotProduct_sub, dotProduct_smul, smul_eq_mul, mul_comm]
  obtain ⟨ω, p, r⟩ := ih _ (by simp) (ν := ν - ε • β) (fun d g => by
    obtain ⟨d', g'⟩ := σ.abs_mem_lem_374 c ⟨d, rfl⟩
    refine ⟨by rw [← f2, ← g']; exact (a d' (g' ▸ σ.core_arithmetic_mem_lem_1036 (core_arithmetic_le_lem_3198 c k) g)).1, fun z => (a d g).2 ?_⟩
    rw [dotProduct_sub, dotProduct_smul] at z
    exact (dvd_sub_left (dvd_mul_right _ _)).1 z) s h (by rw [e, Multiset.sum_cons]; module) rfl
  exact ⟨_, mul_mem (core_arithmetic_le_lem_3198 c ((a i k).2 (f1 ▸ dvd_rfl))) p, fun v => (f2 _).trans (r v)⟩
theorem polynomial_rings_eq_lem_2086 (e0 : 0 < ε) (ν) : ∃ η, ∀ i, |H.wt i ⬝ᵥ (ν - ε • η)| ≤ ε := by
  let f := fun η : Fin l → ℤ => (∑ a, (H.wt a ⬝ᵥ (ν - ε • η)) ^ 2).toNat
  have k : ∀ i, H.wt i ⬝ᵥ (ν - ε • Function.argmin f) ≤ ε := fun i => not_lt.1 fun z => by
    obtain ⟨j, m, β, c⟩ := σ.matrix_linear_exists_lem_1036 (matrix_linear_exists_lem_420 (e0.trans z).ne')
    have a := Function.argmin_le f (Function.argmin f + β)
    have b := c.sum_eq_lem_1672 (ν - ε • Function.argmin f)
    rw [Int.toNat_le, Int.toNat_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _), smul_add, ← sub_sub] at a
    generalize ν - ε • Function.argmin f = y at *
    have : ∑ a, (H.wt a ⬝ᵥ (y - ε • β)) ^ 2 = ∑ a, (H.wt a ⬝ᵥ y) ^ 2 - ε * (2 * ∑ a, H.wt a ⬝ᵥ β * H.wt a ⬝ᵥ y) +
        ε ^ 2 * ∑ a, (H.wt a ⬝ᵥ β) ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, dotProduct_sub, dotProduct_smul,
        smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    nlinarith [mul_pos (mul_pos e0 c.nat_deg_exists_lem_2) (sub_pos.2 z)]
  refine ⟨_, fun i => abs_le.2 ⟨?_, k i⟩⟩
  obtain ⟨j, e⟩ := matrix_linear_eq_lem_3368 σ i
  have := k j
  rw [matrix_linear_eq_zero_lem_1654 e] at this
  omega
omit σ

variable {R : Type} [CommRing R] {A : Subring R} {g g' : CoreArithmeticNs1920 n R}
theorem combinatorics_graph_exists_lem_374 (γ : MatrixLinearNs2206 H A) {ω} (h : ω ∈ coreArithmeticDef_392 H Λ) : ∃ s ∈ G H Λ A, ∃ w, CombinatoricsGraphNs4 H w s ∧ ∀ v, w v = ω v := by
  obtain ⟨s, a, w, b, c⟩ := γ.abs_exists_lem_236 h
  exact ⟨_, matrix_linear_mem_lem_1398 γ.two a, w, fun i j f => congrArg Subtype.val (b i j f), LinearMap.congr_fun c⟩
theorem combinatorics_graph_mem_lem_60 {R' : Type} [CommRing R'] (φ : R →+* R') (h2 : IsUnit (2 : R)) {A' : Subring R'} (k : ∀ a ∈ A, φ a ∈ A')
    (h : g ∈ G H Λ A) : g.map φ ∈ G H Λ A' :=
  (sup_le (polynomial_rings_le_lem_1844 fun ν u p q => show φ.mapMatrix _ ∈ G H Λ A' from convex_measure_eq_of_matrix_lem_154 φ ν u ▸ MatrixLinearNs2.matrix_linear_ne_zero_lem_222 (matrix_linear_ne_zero_lem_494 ν (k _ p) (k _ q)))
    (core_arithmetic_le_lem_1444 fun i a b c d => show φ.mapMatrix _ ∈ G H Λ A' from matrix_eq_lem_446 φ h2 i c ▸ MatrixLinearNs2.matrix_linear_le_lem_2054 a b (k _ d)) :
      T H A ⊔ U H A Λ ≤ (G H Λ A').comap (φ.mapMatrix : CoreArithmeticNs1920 n R →+* CoreArithmeticNs1920 n R')) h
theorem combinatorics_graph_mem_lem_258 {R' : Type} [CommRing R'] (φ : R →+* R') (h2 : IsUnit (2 : R)) {Ψ} (h : g ∈ U H A Ψ) : g.map φ ∈ U H ⊤ Ψ :=
  core_arithmetic_le_lem_1444 (M := (U H ⊤ Ψ).comap φ.mapMatrix) (fun i a b c _ => show φ.mapMatrix _ ∈ U H ⊤ Ψ from
    matrix_eq_lem_446 φ h2 i c ▸ MatrixLinearNs2.matrix_linear_ne_zero_lem_592 a b trivial) h
theorem derivDef_60 [IsLocalRing A] (γ : MatrixLinearNs2206 H A) (δ : CoreArithmeticNs654 H A) (h : g ∈ G H Λ A) (k : ∀ a b, H.wt a ⬝ᵥ ν ≠ H.wt b ⬝ᵥ ν → g a b = 0) :
    g ∈ G H (polynomial_rings_eq_lem_776 Λ ν) A := by
  have γ' := (δ.map A.subtype).toArtinGaloisNs636
  have : Nontrivial R := A.subtype_injective.nontrivial
  obtain ⟨u, a, m, b, u', c, e⟩ := δ.matrix_linear_eq_of_matrix_lem_4 (fun _ _ => γ.core_arithmetic_exists_lem_710 δ) (ν := ν) h fun a b f r _ => by
    rw [k a b (by rw [sub_dotProduct] at f; omega), zero_mul]
    exact zero_ne_one
  obtain ⟨w, d, e'⟩ := combinatorics_graph_eq_lem_2150 γ' a
  have s : ∀ {M : CoreArithmeticNs1920 n R}, M ∈ PolynomialRingsNs1658 H R (polynomial_rings_eq_lem_776 Λ ν) → ∀ {y ρ}, y ∈ CoreArithmeticNs3786 H Λ A ρ → ρ = ν ∨ ρ = -ν →
      (y - 1) * M ∈ PolynomialRingsNs1658 H R {v | v ⬝ᵥ ν ≠ 0} ∧ M * (y - 1) ∈ PolynomialRingsNs1658 H R {v | v ⬝ᵥ ν ≠ 0} := fun p y ρ r t => by
    have := ((core_arithmetic_iff_lem_422 γ').1 (core_arithmetic_mem_lem_164 r)).2
    have z : ∀ v ∈ convex_measure_le_lem_54 Λ ρ 0, v ⬝ᵥ ν ≠ 0 := fun v f z => by
      rcases t with rfl | rfl <;> simpa [z] using f.2
    exact ⟨matrix_abs_lt_lem_56 this p fun v f w f' => by simpa [add_dotProduct, (core_arithmetic_iff_lem_902.1 f').2] using z v f,
      matrix_abs_lt_lem_56 p this fun w f' v f => by simpa [add_dotProduct, (core_arithmetic_iff_lem_902.1 f').2] using z v f⟩
  have matrixLinearDef_936 : g ∈ PolynomialRingsNs1658 H R (polynomial_rings_eq_lem_776 Λ ν) := fun i j f => by_contra fun z => f (core_arithmetic_iff_lem_902.2 ⟨by_contra fun y => z (matrix_linear_mem_lem_1222 h i j y), by
    rw [sub_dotProduct, sub_eq_zero]; exact by_contra fun y => z (k i j y)⟩)
  have := convex_measure_le_lem_3750 (sub_mem matrixLinearDef_936 (matrix_linear_mem_lem_1222 b)) (show g - m ∈ PolynomialRingsNs1658 H R {v | v ⬝ᵥ ν ≠ 0} from by
    convert sub_mem (s (matrix_linear_mem_lem_1222 b) c (.inl rfl)).2 (s matrixLinearDef_936 d (.inr rfl)).1 using 1
    rw [sub_mul, mul_sub, show w * g = m * u' by rw [e, mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e', one_mul]]
    noncomm_ring) fun v f z => z (core_arithmetic_iff_lem_902.1 f).2
  exact sub_eq_zero.1 this ▸ b
end PureShimura.MatrixLinearNs1452.CoreArithmeticNs1874
